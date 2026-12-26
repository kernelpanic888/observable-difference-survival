import TMI.LateConcept

/-! OD-02.2. Only logged features and later readings of the existing sensor.
A trial is an index into a finite archive. The learned test reads the prefix only. -/
namespace TMI.SelfDistinction
open TMI.ObservableDifference TMI.LateConcept
variable {X P R I : Type}

def clash [DecidableEq P] (xs : List X) (p : X → P) (y : X → Bool) : Bool :=
  xs.any fun a => xs.any fun b => decide (p a = p b ∧ y a ≠ y b)

def learn [DecidableEq R] (xs : List X) (r : X → R) (y : X → Bool) (z : R) : Bool :=
  xs.any fun a => decide (r a = z) && y a

def gain [DecidableEq P] [DecidableEq R] (xs : List X) (p : X → P)
    (r : X → R) (y : X → Bool) : Bool := clash xs p y && !(clash xs r y)

def search [DecidableEq P] [DecidableEq R] (xs : List X) (p : X → P)
    (r : X → R) (future : X → I → Bool) (lags : List I) : Option I :=
  lags.find? (fun i => gain xs p r (fun x => future x i))

/-- The extension is a new predicate on old cases, implemented on the trace. -/
def Works (p : X → P) (r : X → R) (y : X → Bool) (f : R → Bool) :=
  Novel p (fun x => f (r x)) ∧ ∀ x, f (r x) = y x

theorem clash_iff [DecidableEq P] (xs : List X) (all : ∀ x, x ∈ xs)
    (p : X → P) (y : X → Bool) : clash xs p y = true ↔ Novel p y := by
  simp [clash,List.any_eq_true,all,Novel]

theorem quiet_iff [DecidableEq P] (xs : List X) (all : ∀ x, x ∈ xs)
    (p : X → P) (y : X → Bool) : clash xs p y = false ↔ Safe p y := by
  rw [← Bool.not_eq_true,clash_iff xs all]
  constructor
  · intro hn a b e
    by_cases h : y a = y b
    · exact h
    · exact False.elim (hn ⟨a,b,e,h⟩)
  · rintro h ⟨a,b,e,ne⟩; exact ne (h a b e)

theorem learned [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    (r : X → R) (y : X → Bool) (ok : Safe r y) (x : X) :
    learn xs r y (r x) = y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [learn,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨a,_,e,h⟩; exact (ok a x e).symm.trans h
  · intro h; exact ⟨x,all x,rfl,h⟩

theorem gain_iff [DecidableEq P] [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    (p : X → P) (r : X → R) (y : X → Bool) :
    gain xs p r y = true ↔ Novel p y ∧ Safe r y := by
  simp only [gain,Bool.and_eq_true,Bool.not_eq_true',clash_iff xs all,quiet_iff xs all]

theorem synthesis [DecidableEq P] [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    (p : X → P) (r : X → R) (y : X → Bool) :
    gain xs p r y = true ↔ Works p r y (learn xs r y) := by
  rw [gain_iff xs all]
  constructor
  · rintro ⟨h,ok⟩
    have e := learned xs all r y ok
    exact ⟨by simpa only [e] using h,e⟩
  · rintro ⟨nov,e⟩
    exact ⟨by simpa only [e] using nov,safe_of_exact ⟨_,e⟩⟩

theorem possible_iff [DecidableEq P] [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    (p : X → P) (r : X → R) (y : X → Bool) :
    gain xs p r y = true ↔ ∃ f, Works p r y f := by
  constructor
  · exact fun h => ⟨_,(synthesis xs all p r y).mp h⟩
  · rintro ⟨f,nov,e⟩
    exact (gain_iff xs all p r y).mpr ⟨by simpa only [e] using nov,safe_of_exact ⟨f,e⟩⟩

theorem search_sound [DecidableEq P] [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    (p : X → P) (r : X → R) (v : X → I → Bool) (lags : List I) {i : I}
    (h : search xs p r v lags = some i) :
    i ∈ lags ∧ Works p r (fun x => v x i) (learn xs r (fun x => v x i)) :=
  ⟨List.mem_of_find?_eq_some h,(synthesis xs all _ _ _).mp (List.find?_some (p := fun j => gain xs p r (fun x => v x j)) (l := lags) (a := i) h)⟩

theorem search_complete [DecidableEq P] [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    (p : X → P) (r : X → R) (v : X → I → Bool) (lags : List I) :
    search xs p r v lags = none ↔ ∀ i ∈ lags, ¬ ∃ f, Works p r (fun x => v x i) f := by
  simp only [search,List.find?_eq_none,possible_iff xs all]

theorem old_impossible {p : X → P} {y : X → Bool} (h : Novel p y) :
    ¬ Exact p y := by
  obtain ⟨a,b,e,ne⟩ := h
  exact collision_blocks e ne

theorem trace_impossible {r : X → R} {y : X → Bool} (h : Novel r y) :
    ¬ ∃ f : R → Bool, ∀ x, f (r x) = y x := old_impossible h

/-- Among extensions retaining p and predicting y, (p, learned bit) is coarsest. -/
theorem coarsest {S : Type} {p : X → P} {r : X → R} {y : X → Bool}
    {f : R → Bool} (h : Works p r y f) (s : X → S) (keep : Safe s p) (predict : Safe s y) :
    Safe s (fun x => (p x,f (r x))) := by
  intro a b e
  exact Prod.ext (keep a b e) ((h.2 a).trans ((predict a b e).trans (h.2 b).symm))

theorem strict {p : X → P} {r : X → R} {y : X → Bool} {f : R → Bool}
    (h : Works p r y f) : ¬ Safe p (fun x => (p x,f (r x))) := by
  obtain ⟨a,b,e,ne⟩ := h.1
  exact fun hs => ne (congrArg Prod.snd (hs a b e))
end TMI.SelfDistinction
