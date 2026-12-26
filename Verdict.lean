import Three
namespace TMI.Value
variable {X A O P : Type} [DecidableEq A]

def extendBy (r : X → O) (l : Log X A) (f : O → A) : Table X A :=
  fun x a => (l x a).getD (decide (f (r x) = a))

theorem extends_log (r : X → O) (l : Log X A) (f : O → A) : Fits l (extendBy r l f) := by
  intro x a b h
  simp [extendBy,h]

theorem possible_iff_policy [Inhabited A] (r : X → O) (p : X → P) (l : Log X A) :
    (∃ t, Fits l t ∧ Matters r p t) ↔ ∃ f, Matters r p (extendBy r l f) := by
  classical
  constructor
  · rintro ⟨t,fit,good,bad⟩
    have choices : ∀ o, ∃ a, ∀ x, r x = o → t x a = true := by
      intro o
      by_cases existsRow : ∃ x, r x = o
      · obtain ⟨x,rfl⟩ := existsRow
        exact good x
      · exact ⟨default,fun x h => False.elim (existsRow ⟨x,h⟩)⟩
    let f := fun o => Classical.choose (choices o)
    have ok (x : X) : t x (f (r x)) = true := Classical.choose_spec (choices (r x)) x rfl
    refine ⟨f,?_,?_⟩
    · intro x
      refine ⟨f (r x),?_⟩
      intro y hy
      rw [← hy]
      cases e : l y (f (r y)) with
      | none => simp [extendBy,e]
      | some b => exact (extends_log r l f _ _ _ e).trans ((fit _ _ _ e).symm.trans (ok y))
    · intro w
      apply bad
      intro x
      obtain ⟨a,h⟩ := w x
      refine ⟨a,?_⟩
      intro y hy
      specialize h y hy
      cases e : l y a with
      | none =>
        have eq : f (r y) = a := by simpa [extendBy,e] using h
        rw [← eq]; exact ok y
      | some b => exact (fit _ _ _ e).trans ((extends_log r l f _ _ _ e).symm.trans h)
  · rintro ⟨f,h⟩
    exact ⟨_,extends_log r l f,h⟩

variable [DecidableEq O] [DecidableEq P]
def possibleB (xs : List X) (acts : List A) (fs : List (O → A))
    (r : X → O) (p : X → P) (l : Log X A) :=
  fs.any fun f => worksB xs acts r (extendBy r l f) && !worksB xs acts p (extendBy r l f)

theorem possibleB_exact [Inhabited A] {xs : List X} {acts : List A} {fs : List (O → A)}
    (hx : ∀ x, x ∈ xs) (ha : ∀ a, a ∈ acts) (hf : ∀ f, f ∈ fs)
    (r : X → O) (p : X → P) (l : Log X A) :
    possibleB xs acts fs r p l = true ↔ ∃ t, Fits l t ∧ Matters r p t := by
  rw [possible_iff_policy]
  simp only [possibleB,List.any_eq_true,hf,true_and,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,worksB_iff hx ha,Matters]

theorem ambiguous_exact [Inhabited A] {xs : List X} {acts : List A} {fs : List (O → A)}
    (hx : ∀ x, x ∈ xs) (ha : ∀ a, a ∈ acts) (hf : ∀ f, f ∈ fs)
    (r : X → O) (p : X → P) (l : Log X A) :
    (possibleB xs acts fs r p l && !detect xs acts r p l) = true ↔
      (∃ t, Fits l t ∧ Matters r p t) ∧ (∃ t, Fits l t ∧ ¬ Matters r p t) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,possibleB_exact hx ha hf,
    detect_exact hx ha,Certified]
  simp
end TMI.Value
