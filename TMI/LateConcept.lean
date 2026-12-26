import TMI.FutureQuestions

/-! OD-02.1. A fixed history, changing records and expanding expressive power.
The analyst can specify g before the observer can express it. -/
namespace TMI.LateConcept
open TMI.ObservableDifference TMI.FutureQuestions
variable {X R P : Type}

def Novel (old : X → P) (g : X → Bool) : Prop :=
  ∃ x y, old x = old y ∧ g x ≠ g y

def Reserve (old : X → P) (r : X → R) : Prop :=
  ∃ x y, old x = old y ∧ r x ≠ r y

/-- Some genuinely new distinction can survive iff the trace separates at least
one old equivalence class. This does not promise a particular future answer. -/
theorem reserve_iff [DecidableEq R] (old : X → P) (r : X → R) :
    (∃ g, Novel old g ∧ Exact r g) ↔ Reserve old r := by
  constructor
  · rintro ⟨g,⟨x,y,h,ne⟩,ex⟩
    exact ⟨x,y,h,fun e => ne (safe_of_exact ex x y e)⟩
  · rintro ⟨x,y,h,ne⟩
    obtain ⟨f,hf⟩ := (pair_iff r x y).mpr ne
    exact ⟨fun z => f (r z),⟨x,y,h,hf⟩,f,fun _ => rfl⟩

theorem no_reserve {old : X → P} {r : X → R} (compressed : Safe old r)
    {g : X → Bool} (new : Novel old g) : ¬ Exact r g := by
  obtain ⟨x,y,e,h⟩ := new
  exact collision_blocks (compressed x y e) h

/-- A new recoverable split needs at least one more code than the old minimum. -/
theorem extra_code {I A : Type} {q : X → I → A} (c : Rows q) {m : Nat}
    (r : X → Fin m) (kept : Exact r q) (extra : Reserve q r) :
    c.rows.length + 1 ≤ m := by
  obtain ⟨x,y,eq,ne⟩ := extra
  obtain ⟨d,h⟩ := kept
  let l := (List.finRange m).erase (r x)
  have bound : c.rows.length ≤ (l.map d).length := by
    apply count_bound _ _ c.unique
    intro p hp
    obtain ⟨a,rfl⟩ := c.realized p hp
    apply List.mem_map.mpr
    by_cases e : r a = r x
    · refine ⟨r y,(List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange _),?_⟩
      exact (h y).trans (eq.symm.trans ((h x).symm.trans ((congrArg d e.symm).trans (h a))))
    · exact ⟨r a,(List.mem_erase_of_ne e).mpr (List.mem_finRange _),h a⟩
  unfold l at bound
  rw [List.length_map,List.length_erase_of_mem (List.mem_finRange _),List.length_finRange] at bound
  have pos := (r x).isLt
  omega

theorem minimal_excludes_novel {I A : Type} {q : X → I → A} (c : Rows q)
    (r : X → Fin c.rows.length) (kept : Exact r q)
    {g : X → Bool} (new : Novel q g) : ¬ Exact r g := by
  intro ex
  have h := extra_code c r kept ((reserve_iff q r).mp ⟨g,new,ex⟩)
  omega

/-- The actual observation need only settle the question on its own fibre. -/
def Settled (r : X → R) (g : X → Bool) (x : X) : Prop :=
  ∀ y, r y = r x → g y = g x

theorem local_iff (r : X → R) (g : X → Bool) (x : X) :
    Settled r g x ↔ ∃ b, ∀ y, r y = r x → g y = b :=
  ⟨fun h => ⟨g x,h⟩,fun ⟨_,h⟩ y e => (h y e).trans (h x rfl).symm⟩

theorem global_iff [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    (r : X → R) (g : X → Bool) :
    Exact r g ↔ ∀ x, Settled r g x := by
  rw [exact_iff xs all r g false]
  exact ⟨fun h x y => h y x,fun h x y => h y x⟩

/-- A time-indexed repertoire of predicates, with optional forgetting in storage. -/
structure Observer (X R : Type) where
  trace : Nat → X → R
  language : Nat → (X → Bool) → Prop

def Born (o : Observer X R) (t : Nat) (g : X → Bool) : Prop :=
  o.language t g ∧ ∀ s, s < t → ¬ o.language s g

def Can (o : Observer X R) (t : Nat) (g : X → Bool) : Prop :=
  o.language t g ∧ Exact (o.trace t) g

def Closed (o : Observer X R) : Prop :=
  ∀ t x y, o.trace t x = o.trace t y → o.trace (t+1) x = o.trace (t+1) y

theorem persists {o : Observer X R} (closed : Closed o) {t u : Nat} (le : t ≤ u)
    {x y : X} (h : o.trace t x = o.trace t y) : o.trace u x = o.trace u y := by
  induction le with
  | refl => exact h
  | step _ ih => exact closed _ x y ih

theorem not_before {o : Observer X R} {t : Nat} {g : X → Bool} (birth : Born o t g)
    {s : Nat} (h : s < t) : ¬ Can o s g := fun a => birth.2 s h a.1

/-- Even if the language is not monotone, the first opportunity is decisive
for ideal exact readout when the trace can only lose information. -/
theorem window [DecidableEq R] (xs : List X) (all : ∀ x, x ∈ xs)
    {o : Observer X R} (closed : Closed o) {t : Nat} {g : X → Bool} (birth : Born o t g) :
    (∃ u, Can o u g) ↔ Safe (o.trace t) g := by
  constructor
  · rintro ⟨u,hu⟩
    have le : t ≤ u := by
      by_cases h : u < t
      · exact False.elim (not_before birth h hu)
      · omega
    exact fun x y e => safe_of_exact hu.2 x y (persists closed le e)
  · intro h
    exact ⟨t,birth.1,(exact_iff xs all _ g false).mpr h⟩

theorem local_window {o : Observer X R} (closed : Closed o)
    {t : Nat} {g : X → Bool} (birth : Born o t g) (x : X) :
    (∃ u, o.language u g ∧ Settled (o.trace u) g x) ↔ Settled (o.trace t) g x := by
  constructor
  · rintro ⟨u,hu,h⟩
    have le : t ≤ u := by
      by_cases earlier : u < t
      · exact False.elim (birth.2 u earlier hu)
      · omega
    exact fun y e => h y (persists closed le e)
  · exact fun h => ⟨t,birth.1,h⟩
end TMI.LateConcept
