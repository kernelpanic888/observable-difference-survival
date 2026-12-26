import BinaryBase

/-!
The forbidden words are the restrictions of coarse policies to active
fine classes. Values away from active blocks do not affect a word.
-/
namespace TMI.Value
variable {X A O P : Type}

def BlockWords (p : O → P) (active : List O) (w : List A) : Prop :=
  ∃ g : P → A, active.map (fun u => g (p u)) = w

theorem block_constant (p : O → P) (active : List O) (last : A) :
    BlockWords p active (List.replicate active.length last) := by
  refine ⟨fun _ => last,?_⟩
  exact List.map_const

theorem block_length {p : O → P} {active : List O} {w : List A}
    (h : BlockWords p active w) : w.length = active.length := by
  obtain ⟨_,rfl⟩ := h
  exact List.length_map _

theorem block_count (p : O → P) (active : List O) (ds : List P) (as : List A) (last : A)
    (nds : ds.Nodup) (cover : ∀ d, d ∈ ds ↔ ∃ u ∈ active, p u = d)
    (na : as.Nodup) (allA : ∀ a, a ∈ as) :
    ExactCount (BlockWords (A := A) p active) (as.length ^ ds.length) := by
  classical
  have count := product_aux (fun _ : P => as) (fun _ => na) ds nds (fun _ => last)
  have size : (ds.map (fun _ => as.length)).prod = as.length ^ ds.length := by
    change (ds.map (Function.const P as.length)).prod = _
    rw [List.map_const,List.prod_replicate_nat]
  rw [size] at count
  apply transport count (fun g => active.map (fun u => g (p u)))
  · intro g g' hg hg' eq
    funext d
    by_cases hd : d ∈ ds
    · obtain ⟨u,hu,rfl⟩ := (cover d).mp hd
      exact List.map_inj_left.mp eq u hu
    · exact (hg.2 d hd).trans (hg'.2 d hd).symm
  · intro w
    constructor
    · rintro ⟨g,rfl⟩
      refine ⟨fun d => if d ∈ ds then g d else last,
        ⟨fun _ _ => allA _,fun d hd => if_neg hd⟩,?_⟩
      apply List.map_congr_left
      intro u hu
      exact if_pos ((cover _).mpr ⟨u,hu,rfl⟩)
    · rintro ⟨g,_,eq⟩
      exact ⟨g,eq⟩


def BlockOption (p : O → P) (z : Log O A) (d : P) (a : A) :=
  ∃ u, p u = d ∧ z u a = none

def BlockGap (p : O → P) (z : Log O A) :=
  ∃ d, HasTwo (fun u => p u = d) ∧ HasTwo (BlockOption p z d)

theorem binary_gap (r : X → O) (p : O → P) (last : A) (onto : ∀ u, ∃ x, r x = u)
    (l : Log X A) (z : Log O A) (binary : BinaryLog l)
    (compress : ∀ u a, z u a = none ↔ MayAt r l u a) :
    (∃ x, LocalGap (InBlock r (p ∘ r) x) (MustAt r l) (MayAt r l)) ↔ BlockGap p z := by
  have empty : ∀ u, ¬∃ a, MustAt r l u a := by
    rintro u ⟨a,ha⟩
    obtain ⟨x,hx⟩ := onto u
    have eq := ha x hx
    rcases binary x a with h|h <;> simp [eq] at h
  have shared : ∀ x a, Shared (InBlock r (p ∘ r) x) (MustAt r l) a :=
    fun _ _ u _ h => False.elim (empty u h)
  have free : ∀ x, FreeAt (InBlock r (p ∘ r) x) (MustAt r l) = (fun u => p u = p (r x)) := by
    intro x
    funext u
    apply propext
    constructor
    · rintro ⟨⟨y,h,rfl⟩,_⟩
      exact h
    · intro h
      obtain ⟨y,hy⟩ := onto u
      exact ⟨⟨y,by simpa [Function.comp,hy] using h,hy⟩,empty u⟩
  have opt : ∀ x, Options (InBlock r (p ∘ r) x) (MustAt r l) (MayAt r l) =
      BlockOption p z (p (r x)) := by
    intro x
    funext a
    simp only [Options,BlockOption,free,compress]
  constructor
  · rintro ⟨x,em | ⟨a,_,hn⟩ | ⟨two,many⟩⟩
    · exact False.elim (em ⟨last,shared x last⟩)
    · exact False.elim (hn (shared x a))
    · rw [free] at two
      rw [opt] at many
      exact ⟨_,two,many⟩
  · rintro ⟨d,two,many⟩
    have preserve := two
    obtain ⟨u,_,hu,_,_⟩ := two
    obtain ⟨x,hx⟩ := onto u
    refine ⟨x,.inr (.inr ?_)⟩
    rw [free,opt,hx,hu]
    exact ⟨preserve,many⟩


theorem single_map (us : List O) (f : O → A) (z : Log O A) :
    SingleWord us (us.map f) z ↔ ∀ u ∈ us, ∀ a, z u a = none ↔ a = f u := by
  induction us with
  | nil => simp [SingleWord]
  | cons u us ih => simp [SingleWord,ih]

theorem block_rich (p : O → P) (u : O) :
    HasTwo (fun v => p v = p u) ↔ ∃ v, p u = p v ∧ u ≠ v := by
  constructor
  · rintro ⟨v,w,hv,hw,ne⟩
    by_cases h : u = v
    · exact ⟨w,hw.symm,h.symm ▸ ne⟩
    · exact ⟨v,hv.symm,h⟩
  · rintro ⟨v,he,ne⟩
    exact ⟨u,v,rfl,he.symm,ne⟩

theorem block_gap_word (p : O → P) (active : List O) (last : A)
    (act : ∀ u, u ∈ active ↔ ∃ v, p u = p v ∧ u ≠ v) (z : Log O A) (ok : RowsOK active z) :
    BlockGap p z ↔ ¬∃ w, BlockWords p active w ∧ SingleWord active w z := by
  classical
  constructor
  · rintro ⟨d,two,a,b,⟨u,hu,ua⟩,⟨v,hv,vb⟩,ne⟩ ⟨_,⟨g,rfl⟩,hw⟩
    have mem : ∀ i, p i = d → i ∈ active := by
      intro i hi
      rw [act,← block_rich,hi]
      exact two
    have sing := (single_map _ _ _).mp hw
    have ea := (sing u (mem u hu) a).mp ua
    have eb := (sing v (mem v hv) b).mp vb
    rw [hu] at ea
    rw [hv] at eb
    exact ne (ea.trans eb.symm)
  · intro hn
    apply Classical.byContradiction
    intro gap
    let g : P → A := fun d =>
      if h : ∃ a, BlockOption p z d a then Classical.choose h else last
    refine hn ⟨_,⟨g,rfl⟩,(single_map _ _ _).mpr ?_⟩
    intro u hu a
    obtain ⟨b,hb⟩ := ok u hu
    have ex : ∃ c, BlockOption p z (p u) c := ⟨b,u,rfl,hb⟩
    have hg : BlockOption p z (p u) (g (p u)) := by
      simpa [g,ex] using Classical.choose_spec ex
    have two := (block_rich p u).mpr ((act u).mp hu)
    have uniq : ∀ i j, BlockOption p z (p u) i → BlockOption p z (p u) j → i = j := by
      intro i j hi hj
      exact Classical.byContradiction fun ne => gap ⟨_,two,i,j,hi,hj,ne⟩
    constructor
    · exact fun ha => uniq _ _ ⟨u,rfl,ha⟩ hg
    · intro ha
      rw [ha,uniq _ _ hg ⟨u,rfl,hb⟩]
      exact hb


theorem block_exact (r : X → O) (p : O → P) (idle active : List O) (last : A)
    (onto : ∀ u, ∃ x, r x = u) (allO : ∀ u, u ∈ idle ++ active)
    (act : ∀ u, u ∈ active ↔ ∃ v, p u = p v ∧ u ≠ v)
    (l : Log X A) (z : Log O A) (binary : BinaryLog l)
    (compress : ∀ u a, z u a = none ↔ MayAt r l u a) :
    (∃ t, Fits l t ∧ Matters r (p ∘ r) t) ↔ RowsOK idle z ∧ WordTest active (BlockWords p active) z := by
  letI : Nonempty A := ⟨last⟩
  have refines : ∀ x y, r x = r y → (p ∘ r) x = (p ∘ r) y := fun _ _ h => congrArg p h
  have ok : CanChoose (MayAt r l) ↔ RowsOK idle z ∧ RowsOK active z := by
    constructor
    · intro good
      have any : ∀ u, ∃ a, z u a = none := by
        intro u
        obtain ⟨a,ha⟩ := good u
        exact ⟨a,(compress u a).mpr ha⟩
      exact ⟨fun u _ => any u,fun u _ => any u⟩
    · rintro ⟨hi,ha⟩ u
      have pick : ∃ a, z u a = none :=
        (List.mem_append.mp (allO u)).elim (hi u) (ha u)
      obtain ⟨a,h⟩ := pick
      exact ⟨a,(compress u a).mp h⟩
  rw [← direct_exact refines,Direct,ok,binary_gap r p last onto l z binary compress]
  constructor
  · rintro ⟨⟨hi,ha⟩,gap⟩
    exact ⟨hi,ha,(block_gap_word p active last act z ha).mp gap⟩
  · rintro ⟨hi,ha,hw⟩
    exact ⟨⟨hi,ha⟩,(block_gap_word p active last act z ha).mpr hw⟩

end TMI.Value
