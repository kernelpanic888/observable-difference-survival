import TreeDefs

namespace TMI.Value
variable {X A Y : Type}

theorem countPlus {S T U : Y → Prop} {n m : Nat}
    (hs : ExactCount S n) (ht : ExactCount T m)
    (disj : ∀ y, S y → T y → False) (same : ∀ y, U y ↔ S y ∨ T y) :
    ExactCount U (n+m) := by
  obtain ⟨xs,nx,mx,rfl⟩ := hs
  obtain ⟨ys,ny,my,rfl⟩ := ht
  refine ⟨xs ++ ys,List.nodup_append.mpr ⟨nx,ny,?_⟩,?_,by simp⟩
  · rintro x hx _ hy rfl
    exact disj x ((mx x).mp hx) ((my x).mp hy)
  · simp only [List.mem_append,mx,my,same,implies_true]

theorem countZero {S : Y → Prop} (h : ∀ y, ¬ S y) : ExactCount S 0 :=
  ⟨[],by simp,fun y => by simp [h y],rfl⟩

def Runs (cs : List (X × A)) (d : LogTree X A) (b : Bool) (e l : Log X A) :=
  BinaryLog l ∧ (∀ x a, (x,a) ∉ cs → l x a = e x a) ∧ logAnswer l d = b ∧
  ∀ c ∈ cs, c ∈ logTrace l d

/- Fix the context outside the remaining coordinates. The offset counts
   ones already consumed. The profile only counts complete traces. -/
def PC (cs : List (X × A)) (d : LogTree X A) (b : Bool) (n offset total : Nat) :=
  ∀ e, BinaryLog e → ExactCount (Runs cs d b e) n ∧
    ∀ l, Runs cs d b e l → holes cs l + offset = total

variable {cs rs : List (X × A)} {d z o : LogTree X A} {b : Bool}
    {n m i t : Nat} {x : X} {a : A}

theorem pcEmpty (no : ∀ e l, ¬ Runs cs d b e l) : PC cs d b 0 i t :=
  fun e _ => ⟨countZero (no e),fun l h => False.elim (no e l h)⟩

theorem pcLeaf (ne : cs ≠ []) (r : Bool) : PC cs (.leaf r) b 0 i t := by
  apply pcEmpty
  intro e l h
  obtain ⟨c,mem⟩ := List.exists_mem_of_ne_nil _ ne
  simpa [logTrace] using h.2.2.2 c mem

theorem pcDone (d : LogTree X A) (ans : ∀ l, logAnswer l d = b) :
    PC [] d b 1 i i := by
  intro e he
  have eq (l) : Runs [] d b e l ↔ l = e := by
    constructor
    · exact fun h => funext (fun x => funext (fun a => h.2.1 x a (by simp)))
    · rintro rfl
      exact ⟨he,by simp,ans _,by simp⟩
  exact ⟨⟨[e],by simp,by simp [eq],rfl⟩,fun _ _ => by simp [holes]⟩

theorem pcPerm (perm : cs.Perm rs) (h : PC cs d b n i t) : PC rs d b n i t := by
  have eq (e : Log X A) : Runs rs d b e = Runs cs d b e := by
    funext l
    simp only [Runs,perm.mem_iff]
  intro e he
  rw [eq]
  obtain ⟨cnt,w⟩ := h e he
  refine ⟨cnt,fun l hl => ?_⟩
  unfold holes
  rw [← (perm.filter _).length_eq]
  exact w l hl

noncomputable def setCell (e : Log X A) (x : X) (a : A) (v : Option Bool) : Log X A := by
  classical
  exact fun y c => if (y,c) = (x,a) then v else e y c

theorem setBinary {e : Log X A} (he : BinaryLog e) {v : Option Bool}
    (hv : v = none ∨ v = some false) : BinaryLog (setCell e x a v) := by
  intro y c
  by_cases eq : (y,c) = (x,a)
  · simpa [setCell,eq] using hv
  · simpa [setCell,eq] using he y c

theorem pcSide (e l : Log X A) (fresh : (x,a) ∉ cs) (v : Option Bool) :
    Runs cs (if v.isNone then o else z) b (setCell e x a v) l ↔
      Runs ((x,a)::cs) (probe x a z o) b e l ∧ l x a = v := by
  have cover : (∀ c ∈ (x,a)::cs, c ∈ logTrace l (probe x a z o)) ↔
      ∀ c ∈ cs, c ∈ logTrace l (if (l x a).isNone then o else z) := by
    simp only [probe,logTrace,List.mem_cons]
    grind
  unfold Runs
  rw [cover]
  simp only [probe,logAnswer]
  constructor
  · rintro ⟨hl,agree,ans,full⟩
    have eq : l x a = v := by simpa [setCell] using agree x a fresh
    rw [eq]
    refine ⟨⟨hl,?_,ans,full⟩,rfl⟩
    intro y c hn
    obtain ⟨ne,nm⟩ := not_or.mp (mt List.mem_cons.mpr hn)
    simpa [setCell,ne] using agree y c nm
  · rintro ⟨⟨hl,agree,ans,full⟩,eq⟩
    subst v
    refine ⟨hl,?_,ans,full⟩
    intro y c hn
    by_cases same : (y,c) = (x,a)
    · cases same
      simp [setCell]
    · simpa [setCell,same] using agree y c (by simp only [List.mem_cons]; grind)

theorem pcProbe (fresh : (x,a) ∉ cs)
    (hz : PC cs z b n i t) (ho : PC cs o b m (i+1) t) :
    PC ((x,a)::cs) (probe x a z o) b (n+m) i t := by
  intro e he
  obtain ⟨cz,wz⟩ := hz (setCell e x a (some false)) (setBinary he (.inr rfl))
  obtain ⟨co,wo⟩ := ho (setCell e x a none) (setBinary he (.inl rfl))
  have side (l) (v) := @pcSide X A cs z o b x a e l fresh v
  refine ⟨countPlus cz co ?_ ?_,?_⟩
  · intro l h k
    exact (by decide : (some false : Option Bool) ≠ none) (((side l (some false)).mp h).2.symm.trans ((side l none).mp k).2)
  · intro l
    change _ ↔ Runs cs (if (some false).isNone then o else z) b _ l ∨
      Runs cs (if (none : Option Bool).isNone then o else z) b _ l
    rw [side,side]
    exact ⟨fun h => (h.1 x a).elim (fun k => .inr ⟨h,k⟩) (fun k => .inl ⟨h,k⟩),
      fun h => h.elim And.left And.left⟩
  · intro l h
    rcases h.1 x a with eq|eq
    · have h' := wo l ((side l none).mpr ⟨h,eq⟩)
      simp [holes,eq] at h' ⊢
      omega
    · simpa [holes,eq] using wz l ((side l (some false)).mpr ⟨h,eq⟩)

theorem pcTight (all : ∀ c, c ∈ cs) (h : ∀ b : Bool, PC cs d b n 0 (t+b.toNat)) :
    TightOn cs d n t := by
  intro b
  let e : Log X A := fun _ _ => none
  have eq : FullBinary cs d b = Runs cs d b e := by
    funext l
    simp [FullBinary,visitsAll,Runs,all]
  rw [eq]
  exact h b e (fun _ _ => .inl rfl)

end TMI.Value
