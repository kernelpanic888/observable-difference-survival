import TMI.ActivationRelicTwoAxisTime

/-! OD-01. Exact recovery relative to a question and an observation.
A list enumerates the admissible histories. No distribution or prior is assumed. -/
namespace TMI.ObservableDifference
variable {X R S A : Type}

/-- Exact on every admissible history, including those never sampled. -/
def Exact (r : X → R) (q : X → A) : Prop :=
  ∃ d : R → A, ∀ x, d (r x) = q x

def Safe (r : X → R) (q : X → A) : Prop :=
  ∀ x y, r x = r y → q x = q y

theorem safe_of_exact {r : X → R} {q : X → A} (h : Exact r q) : Safe r q := by
  obtain ⟨d,hd⟩ := h
  intro x y e
  exact (hd x).symm.trans ((congrArg d e).trans (hd y))

/-- A concrete decoder. The default affects only unreachable readings for safe channels. -/
def lookup [DecidableEq R] (r : X → R) (q : X → A) (fallback : A) (z : R) :
    List X → A
  | [] => fallback
  | x :: xs => if r x = z then q x else lookup r q fallback z xs

theorem lookup_correct [DecidableEq R] {r : X → R} {q : X → A}
    (h : Safe r q) (fallback : A) (x : X) (xs : List X) (hx : x ∈ xs) :
    lookup r q fallback (r x) xs = q x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [lookup]
    split
    · exact h y x ‹_›
    · rcases List.mem_cons.mp hx with e | e
      · subst y; contradiction
      · exact ih e

theorem exact_iff [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    (r : X → R) (q : X → A) (fallback : A) : Exact r q ↔ Safe r q := by
  exact ⟨safe_of_exact, fun h => ⟨fun z => lookup r q fallback z xs,
    fun x => lookup_correct h fallback x xs (all x)⟩⟩

theorem collision_blocks {r : X → R} {q : X → A} {x y : X}
    (e : r x = r y) (ne : q x ≠ q y) : ¬ Exact r q :=
  fun h => ne (safe_of_exact h x y e)

theorem no_repair (r : X → R) (q : X → A) (loss : ¬ Exact r q) (f : R → S) :
    ¬ Exact (fun x => f (r x)) q := by
  rintro ⟨d,hd⟩
  exact loss ⟨fun z => d (f z), hd⟩

/-- An extra reading has to separate precisely the conflicting pairs left unresolved. -/
theorem repair_iff [DecidableEq R] [DecidableEq S]
    (xs : List X) (all : ∀ x, x ∈ xs) (r : X → R) (s : X → S)
    (q : X → A) (fallback : A) :
    Exact (fun x => (r x, s x)) q ↔
      ∀ x y, r x = r y → q x ≠ q y → s x ≠ s y := by
  rw [exact_iff xs all _ _ fallback]
  constructor
  · intro h x y hr hq hs
    exact hq (h x y (Prod.ext hr hs))
  · intro h x y e
    by_cases hq : q x = q y
    · exact hq
    · exact False.elim (h x y (congrArg Prod.fst e) hq (congrArg Prod.snd e))

/-- One pair, one freely chosen Boolean test on readings. -/
theorem pair_iff [DecidableEq R] (r : X → R) (x y : X) :
    (∃ test : R → Bool, test (r x) ≠ test (r y)) ↔ r x ≠ r y := by
  constructor
  · rintro ⟨test,h⟩ e
    exact h (congrArg test e)
  · intro h
    exact ⟨fun z => decide (r x = z), by simp [h]⟩

/-- For AR-01, a collision in the relic survives every downstream reading. -/
theorem relic_barrier (m : ActivationRelicTwoAxisTime.RelicObservation X R S)
    (q : X → A) (loss : ¬ Exact m.relicOf q) : ¬ Exact m.observe q :=
  no_repair m.relicOf q loss m.readRelic

/-- For ambiguous or noisy readings, exact means correct for every allowed reading. -/
def Robust (possible : X → R → Prop) (q : X → Bool) : Prop :=
  ∃ d : R → Bool, ∀ x z, possible x z → d z = q x

theorem robust_iff (possible : X → R → Prop) (q : X → Bool) :
    Robust possible q ↔ ∀ x y z, possible x z → possible y z → q x = q y := by
  classical
  constructor
  · rintro ⟨d,h⟩ x y z hx hy
    exact (h x z hx).symm.trans (h y z hy)
  · intro h
    refine ⟨fun z => decide (∃ y, possible y z ∧ q y = true), ?_⟩
    intro x z hx
    cases e : q x with
    | true => exact decide_eq_true ⟨x,hx,e⟩
    | false =>
      apply decide_eq_false
      rintro ⟨y,hy,ey⟩
      have eq := h x y z hx hy
      simp [e,ey] at eq
end TMI.ObservableDifference
