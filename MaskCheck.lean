import Realize

/-!
Executable specification for grouped input. A list of representatives indexes
the coarse blocks. Its value at x is the list of fine labels in that block.
Feasibility and the local obstruction share the same K and B masks.
The separate trace in ScanCost describes the fused, full-pass implementation.
-/
namespace TMI.Value
variable {X A O P : Type}

def twiceB {α : Type} [DecidableEq α] : List α → Bool
  | [] => false
  | x :: xs => xs.any fun y => decide (x ≠ y)

theorem twice_exact {α : Type} [DecidableEq α] (xs : List α) :
    twiceB xs = true ↔ HasTwo (fun x => x ∈ xs) := by
  cases xs with
  | nil => simp [twiceB,HasTwo]
  | cons x xs =>
    simp only [twiceB,List.any_eq_true,decide_eq_true_eq,HasTwo,List.mem_cons]
    constructor
    · rintro ⟨y,hy,ne⟩
      exact ⟨x,y,.inl rfl,.inr hy,ne⟩
    · rintro ⟨a,b,ha,hb,ab⟩
      by_cases xa : x = a
      · subst a
        exact ⟨b,hb.resolve_left (Ne.symm ab),ab⟩
      · exact ⟨a,ha.resolve_left (Ne.symm xa),xa⟩

def marked (us : List O) (as : List A) (K : O → A → Bool) :=
  us.map fun u => (u,as.any (K u))

def pinned (us : List O) (as : List A) (K : O → A → Bool) :=
  ((marked us as K).filter (fun z => z.2)).map Prod.fst

def loose (us : List O) (as : List A) (K : O → A → Bool) :=
  ((marked us as K).filter (fun z => !z.2)).map Prod.fst

def gapB [DecidableEq O] [DecidableEq A] (us : List O) (as : List A)
    (K B : O → A → Bool) : Bool :=
  let fixed := pinned us as K
  let free := loose us as K
  let shared := fun a => fixed.all fun u => K u a
  let avail := as.filter fun a => free.any fun u => B u a
  !(as.any shared) || (avail.any fun a => !(shared a)) || (twiceB free && twiceB avail)

variable {us : List O} {as : List A} {D : O → Prop}
    {K B : O → A → Prop} {k b : O → A → Bool}

theorem pinned_iff (hu : ∀ u, u ∈ us ↔ D u) (ha : ∀ a, a ∈ as)
    (hk : ∀ u a, k u a = true ↔ K u a) (u : O) :
    u ∈ pinned us as k ↔ D u ∧ ∃ a, K u a := by
  simp [pinned,marked,List.mem_map,hu,List.any_eq_true,ha,hk]
  grind

theorem loose_iff (hu : ∀ u, u ∈ us ↔ D u) (ha : ∀ a, a ∈ as)
    (hk : ∀ u a, k u a = true ↔ K u a) (u : O) :
    u ∈ loose us as k ↔ FreeAt D K u := by
  simp [loose,marked,List.mem_map,hu,List.any_eq_true,ha,hk,FreeAt,← Bool.not_eq_true]
  grind

theorem gapB_exact [DecidableEq O] [DecidableEq A]
    (hu : ∀ u, u ∈ us ↔ D u) (ha : ∀ a, a ∈ as)
    (hk : ∀ u a, k u a = true ↔ K u a) (hb : ∀ u a, b u a = true ↔ B u a) :
    gapB us as k b = true ↔ LocalGap D K B := by
  have si (a : A) :
      ((pinned us as k).all fun u => k u a) = true ↔ Shared D K a := by
    simp only [List.all_eq_true,pinned_iff hu ha hk,hk,Shared,and_imp]
  have ui (a : A) :
      a ∈ (as.filter fun a => (loose us as k).any fun u => b u a) ↔ Options D K B a := by
    simp only [List.mem_filter,ha,true_and,List.any_eq_true,loose_iff hu ha hk,hb,Options]
  simp only [gapB,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true,ha,true_and,si,ui,twice_exact,HasTwo,
    loose_iff hu ha hk,LocalGap,or_assoc]

def knownB (rows : O → List X) (l : Log X A) (u : O) (a : A) :=
  (rows u).all fun y => decide (l y a = some true)

def allowedB (rows : O → List X) (l : Log X A) (u : O) (a : A) :=
  (rows u).all fun y => decide (l y a ≠ some false)

def directB [DecidableEq O] [DecidableEq A] (as : List A) (reps : List X)
    (labels : X → List O) (rows : O → List X) (l : Log X A) : Bool :=
  let lo := knownB rows l
  let hi := allowedB rows l
  (reps.all fun x => (labels x).all fun u => as.any (hi u)) &&
    (reps.any fun x => gapB (labels x) as lo hi)

def certainB (as : List A) (reps : List X) (labels : X → List O)
    (rows : O → List X) (l : Log X A) : Bool :=
  (reps.all fun x => (labels x).all fun u => as.any (knownB rows l u)) &&
    (reps.any fun x => !(as.any fun a => (labels x).all fun u => allowedB rows l u a))

structure Grouped (r : X → O) (p : X → P) (reps : List X)
    (labels : X → List O) (rows : O → List X) : Prop where
  cover : ∀ y, ∃ x ∈ reps, p y = p x
  classes : ∀ x ∈ reps, ∀ u, u ∈ labels x ↔ InBlock r p x u
  contents : ∀ u y, y ∈ rows u ↔ r y = u

variable {r : X → O} {p : X → P} {reps : List X}
    {labels : X → List O} {rows : O → List X}

theorem knownB_iff (g : Grouped r p reps labels rows) (l : Log X A) (u : O) (a : A) :
    knownB rows l u a = true ↔ MustAt r l u a := by
  simp [knownB,List.all_eq_true,g.contents,MustAt]

theorem allowedB_iff (g : Grouped r p reps labels rows) (l : Log X A) (u : O) (a : A) :
    allowedB rows l u a = true ↔ MayAt r l u a := by
  simp [allowedB,List.all_eq_true,g.contents,MayAt]

theorem grouped_all (g : Grouped r p reps labels rows) (Q : O → Prop) :
    (∀ x ∈ reps, ∀ u ∈ labels x, Q u) ↔ ∀ y, Q (r y) := by
  constructor
  · intro h y
    obtain ⟨x,hx,e⟩ := g.cover y
    exact h x hx (r y) ((g.classes x hx _).2 ⟨y,e,rfl⟩)
  · intro h x hx u hu
    obtain ⟨y,_,rfl⟩ := (g.classes x hx u).1 hu
    exact h y

theorem grouped_exists (g : Grouped r p reps labels rows) (Q : (O → Prop) → Prop) :
    (∃ x ∈ reps, Q (InBlock r p x)) ↔ ∃ x, Q (InBlock r p x) := by
  constructor
  · rintro ⟨x,_,h⟩; exact ⟨x,h⟩
  · rintro ⟨y,h⟩
    obtain ⟨x,hx,e⟩ := g.cover y
    have eq : InBlock r p y = InBlock r p x := by
      funext u; simp only [InBlock,e]
    exact ⟨x,hx,eq ▸ h⟩

theorem directB_exact [DecidableEq O] [DecidableEq A] [Nonempty A]
    (fine : ∀ x y, r x = r y → p x = p y) (g : Grouped r p reps labels rows)
    (ha : ∀ a, a ∈ as) (l : Log X A) :
    directB as reps labels rows l = true ↔ ∃ t, Fits l t ∧ Matters r p t := by
  rw [← direct_exact fine]
  simp only [directB,Direct,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    allowedB_iff g,ha,true_and]
  apply and_congr
  · rw [grouped_all g (fun u => ∃ a, MayAt r l u a)]
    constructor
    · intro h u
      by_cases existsRow : ∃ y, r y = u
      · obtain ⟨y,rfl⟩ := existsRow
        exact h y
      · obtain ⟨a⟩ := ‹Nonempty A›
        exact ⟨a,fun y e => False.elim (existsRow ⟨y,e⟩)⟩
    · exact fun h y => h (r y)
  · rw [← grouped_exists g (fun d => LocalGap d (MustAt r l) (MayAt r l))]
    exact exists_congr fun x => and_congr_right fun hx =>
      gapB_exact (g.classes x hx) ha (knownB_iff g l) (allowedB_iff g l)

theorem certainB_exact (fine : ∀ x y, r x = r y → p x = p y)
    (g : Grouped r p reps labels rows) (ha : ∀ a, a ∈ as) (l : Log X A) :
    certainB as reps labels rows l = true ↔ Certified r p l := by
  have lower (u : O) (a : A) : CommonAt r (fill l false) u a ↔ MustAt r l u a := by
    have e (x : X) : fill l false x a = true ↔ l x a = some true := by
      unfold fill; cases l x a <;> simp
    simp only [CommonAt,MustAt,e]
  have upper (u : O) (a : A) : CommonAt r (fill l true) u a ↔ MayAt r l u a := by
    have e (x : X) : fill l true x a = true ↔ l x a ≠ some false := by
      unfold fill; cases l x a <;> simp
    simp only [CommonAt,MayAt,e]
  rw [certificate_iff,loss_block fine]
  simp only [certainB,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.any_eq_true,knownB_iff g,allowedB_iff g,ha,true_and]
  apply and_congr
  · rw [grouped_all g (fun u => ∃ a, MustAt r l u a)]
    change _ ↔ ∀ x, ∃ a, CommonAt r (fill l false) (r x) a
    simp only [lower]
  · rw [← grouped_exists g (fun d => LostAt d (CommonAt r (fill l true)))]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    simp only [LostAt,upper,g.classes x hx]

end TMI.Value
