import LocalTest

/-!
The masks describe the exact image of the whole completion space. This
uses independent unknown cells; the connection with blocks uses refinement.
-/
namespace TMI.Value
variable {X A O P : Type}

def CommonAt (r : X → O) (t : Table X A) (u : O) (a : A) : Prop :=
  ∀ y, r y = u → t y a = true

def MustAt (r : X → O) (l : Log X A) (u : O) (a : A) : Prop :=
  ∀ y, r y = u → l y a = some true

def MayAt (r : X → O) (l : Log X A) (u : O) (a : A) : Prop :=
  ∀ y, r y = u → l y a ≠ some false

def InBlock (r : X → O) (p : X → P) (x : X) (u : O) : Prop :=
  ∃ y, p y = p x ∧ r y = u

def Direct (r : X → O) (p : X → P) (l : Log X A) : Prop :=
  CanChoose (MayAt r l) ∧ ∃ x, LocalGap (InBlock r p x) (MustAt r l) (MayAt r l)

variable {r : X → O} {p : X → P} {l : Log X A} {t : Table X A}

theorem must_may (u : O) (a : A) (h : MustAt r l u a) : MayAt r l u a := by
  intro y hy
  rw [h y hy]
  decide

theorem masks_realizable (r : X → O) (l : Log X A) (S : O → A → Prop) :
    (∃ t, Fits l t ∧ CommonAt r t = S) ↔
      (∀ u a, MustAt r l u a → S u a) ∧ (∀ u a, S u a → MayAt r l u a) := by
  classical
  constructor
  · rintro ⟨t,h,rfl⟩
    constructor
    · exact fun _ a k y hy => h y a true (k y hy)
    · intro u a s y hy e
      exact Bool.noConfusion ((s y hy).symm.trans (h y a false e))
  · rintro ⟨lower,upper⟩
    let t : Table X A := fun y a => (l y a).getD (decide (S (r y) a))
    have fit : Fits l t := by
      intro y a v eq
      simp [t,eq]
    refine ⟨t,fit,?_⟩
    funext u a
    apply propext
    constructor
    · intro all
      apply Classical.byContradiction
      intro hn
      apply hn
      apply lower
      intro y hy
      have v := all y hy
      cases eq : l y a with
      | none => simp [t,eq,hy,hn] at v
      | some b =>
        have bt := (fit y a b eq).symm.trans v
        rw [bt]
    · intro s y hy
      cases eq : l y a with
      | none => simp [t,eq,hy,s]
      | some b =>
        cases b with
        | false => exact False.elim (upper u a s y hy eq)
        | true => exact fit y a true eq

theorem works_mask [Nonempty A] (r : X → O) (t : Table X A) :
    Works r t ↔ CanChoose (CommonAt r t) := by
  classical
  constructor
  · intro w u
    by_cases has : ∃ x, r x = u
    · obtain ⟨x,rfl⟩ := has
      exact w x
    · obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨a,fun x e => False.elim (has ⟨x,e⟩)⟩
  · exact fun h x => h (r x)

theorem coarse_mask (fine : ∀ x y, r x = r y → p x = p y) (t : Table X A) (x : X) (a : A) :
    CommonAt p t (p x) a ↔ ∀ u, InBlock r p x u → CommonAt r t u a := by
  constructor
  · rintro h _ ⟨z,hz,rfl⟩ y hy
    exact h y ((fine y z hy).trans hz)
  · intro h y hy
    exact h (r y) ⟨y,hy,rfl⟩ y rfl

theorem loss_block (fine : ∀ x y, r x = r y → p x = p y) (t : Table X A) :
    ¬ Works p t ↔ ∃ x, LostAt (InBlock r p x) (CommonAt r t) := by
  change (¬ ∀ x, ∃ a, CommonAt p t (p x) a) ↔ _
  simp [coarse_mask fine,LostAt]

theorem direct_exact [Nonempty A] (fine : ∀ x y, r x = r y → p x = p y) (l : Log X A) :
    Direct r p l ↔ ∃ t, Fits l t ∧ Matters r p t := by
  constructor
  · rintro ⟨vi,x,gap⟩
    obtain ⟨S,h,loss⟩ := gap_sufficient must_may vi gap
    obtain ⟨t,fit,eq⟩ := (masks_realizable r l S).2 ⟨h.1,h.2.1⟩
    refine ⟨t,fit,(works_mask r t).2 ?_,(loss_block fine t).2 ⟨x,?_⟩⟩
    · rw [eq]; exact h.2.2
    · rw [eq]; exact loss
  · rintro ⟨t,fit,w,loss⟩
    obtain ⟨x,hx⟩ := (loss_block fine t).1 loss
    obtain ⟨lo,hi⟩ := (masks_realizable r l (CommonAt r t)).1 ⟨t,fit,rfl⟩
    have adm : Admissible (MustAt r l) (MayAt r l) (CommonAt r t) :=
      ⟨lo,hi,(works_mask r t).1 w⟩
    have z := (local_gap_iff (D := InBlock r p x) (K := MustAt r l) must_may).1
      ⟨_,adm,hx⟩
    exact ⟨z.1,x,z.2⟩

theorem direct_policy [Inhabited A] [DecidableEq A]
    (fine : ∀ x y, r x = r y → p x = p y) (l : Log X A) :
    Direct r p l ↔ ∃ f, Matters r p (extendBy r l f) := by
  rw [direct_exact fine,possible_iff_policy]

theorem direct_ambiguous [Nonempty A]
    (fine : ∀ x y, r x = r y → p x = p y) (l : Log X A) :
    (Direct r p l ∧ ¬ Certified r p l) ↔
      (∃ t, Fits l t ∧ Matters r p t) ∧ (∃ t, Fits l t ∧ ¬ Matters r p t) := by
  rw [direct_exact fine]
  simp [Certified]

theorem direct_excluded [Nonempty A]
    (fine : ∀ x y, r x = r y → p x = p y) (l : Log X A) :
    ¬ Direct r p l ↔ ∀ t, Fits l t → ¬ Matters r p t := by
  rw [direct_exact fine]
  simp

end TMI.Value
