import Value
namespace TMI.Value
variable {X A I : Type}

def view (s : I → X → Bool) (m : I → Bool) (x : X) (i : I) := m i && s i x

def Viable (s : I → X → Bool) (t : Table X A) (m : I → Bool) :=
  Works (view s m) t

theorem more {s : I → X → Bool} {t : Table X A} {m n : I → Bool}
    (h : ∀ i, m i = true → n i = true) (w : Viable s t m) : Viable s t n := by
  apply refine_works _ w
  intro x y he
  funext i
  cases hm : m i with
  | false => simp [view,hm]
  | true => simpa [view,hm,h i hm] using congrFun he i

def dropOne [DecidableEq I] (m : I → Bool) (i j : I) := if j = i then false else m j
def full (I : Type) : I → Bool := fun _ => true

def Required (s : I → X → Bool) (t : Table X A) (i : I) :=
  (∃ m, Viable s t m) ∧ ∀ m, Viable s t m → m i = true

def Useful [DecidableEq I] (s : I → X → Bool) (t : Table X A) (i : I) :=
  ∃ m, Viable s t m ∧ ¬ Viable s t (dropOne m i)

theorem required_iff [DecidableEq I] (s : I → X → Bool) (t : Table X A) (i : I) :
    Required s t i ↔ Matters (view s (full I)) (view s (dropOne (full I) i)) t := by
  constructor
  · rintro ⟨⟨m,w⟩,h⟩
    exact ⟨more (n := full I) (fun _ _ => rfl) w,fun v => by
      have := h _ v
      simp [dropOne] at this⟩
  · rintro ⟨w,bad⟩
    refine ⟨⟨full I,w⟩,?_⟩
    intro m v
    cases hi : m i with
    | true => rfl
    | false =>
      apply False.elim
      apply bad
      apply more _ v
      intro j hj
      have h : j ≠ i := by intro e; subst j; simp [hi] at hj
      simp [dropOne,h,full]

theorem required_useful [DecidableEq I] {s : I → X → Bool} {t : Table X A} {i : I}
    (h : Required s t i) : Useful s t i := ⟨full I,(required_iff s t i).mp h⟩

theorem ambiguity {O P : Type} {r : X → O} {p : X → P} {l : Log X A} {u v : Table X A}
    (hu : Fits l u) (hv : Fits l v) (yes : Matters r p u) (no : ¬ Matters r p v) :
    ¬ ∃ d : Log X A → Bool, ∀ t, Fits l t → (d l = true ↔ Matters r p t) := by
  rintro ⟨d,h⟩
  exact no ((h v hv).mp ((h u hu).mpr yes))

def pairLog (x a : Bool) : Option Bool := if x then none else some (!a)
def splitT (x a : Bool) := x == a
def sameT (_x a : Bool) := !a
def blind (_ : Bool) := ()

theorem indistinguishable :
    ¬ ∃ d : Log Bool Bool → Bool, ∀ t, Fits pairLog t →
      (d pairLog = true ↔ Matters id blind t) := by
  apply ambiguity (u := splitT) (v := sameT)
  · intro x a b; cases x <;> cases a <;> cases b <;> decide
  · intro x a b; cases x <;> cases a <;> cases b <;> decide
  · constructor
    · intro x; exact ⟨x,by intro y h; change y = x at h; subst y; simp [splitT]⟩
    · apply (obstruction _ _).mpr
      exact ⟨false,fun a => ⟨!a,rfl,by cases a <;> decide⟩⟩
  · exact fun h => h.2 (fun _ => ⟨false,fun _ _ => rfl⟩)

-- Three observations of four contexts: left, right, and their parity.
abbrev Pair := Bool × Bool
def channels (i : Fin 3) (x : Pair) : Bool :=
  if i = 0 then x.1 else if i = 1 then x.2 else xor x.1 x.2
def parity (x : Pair) (a : Bool) := channels 2 x == a

theorem parity_iff (m : Fin 3 → Bool) :
    Viable channels parity m ↔ m 2 = true ∨ (m 0 = true ∧ m 1 = true) := by
  constructor
  · intro w
    have sep (x y : Pair) (eq : view channels m x = view channels m y) :
        channels 2 x = channels 2 y := by
      obtain ⟨a,h⟩ := w y
      exact (beq_iff_eq.mp (h x eq)).trans (beq_iff_eq.mp (h y rfl)).symm
    cases h2 : m 2 with
    | true => exact Or.inl rfl
    | false =>
      right
      constructor
      · cases h0 : m 0 with
        | true => rfl
        | false =>
          have := sep (false,false) (true,false) (by
            funext i; match i with
            | 0 => simp [view,h0]
            | 1 => rfl
            | 2 => simp [view,h2])
          contradiction
      · cases h1 : m 1 with
        | true => rfl
        | false =>
          have := sep (false,false) (false,true) (by
            funext i; match i with
            | 0 => rfl
            | 1 => simp [view,h1]
            | 2 => simp [view,h2])
          contradiction
  · intro h x
    refine ⟨channels 2 x,?_⟩
    intro y eq
    apply beq_iff_eq.mpr
    rcases h with h | ⟨h0,h1⟩
    · simpa [view,h] using congrFun eq 2
    · have a : y.1 = x.1 := by simpa [view,channels,h0] using congrFun eq 0
      have b : y.2 = x.2 := by simpa [view,channels,h1] using congrFun eq 1
      rw [Prod.ext a b]

theorem alternatives (i : Fin 3) : Useful channels parity i ∧ ¬ Required channels parity i := by
  constructor
  · by_cases hi : i = 2
    · subst i
      refine ⟨fun j => decide (j = 2),?_,?_⟩ <;> rw [parity_iff] <;> decide
    · refine ⟨fun j => decide (j ≠ 2),?_,?_⟩
      · rw [parity_iff]; decide
      · rw [parity_iff]
        have : i = 0 ∨ i = 1 := by omega
        rcases this with h|h <;> subst i <;> decide
  · rw [required_iff]
    intro h
    apply h.2
    change Viable channels parity (dropOne (full _) i)
    rw [parity_iff]
    by_cases hi : i = 2
    · subst i; decide
    · left; simp [dropOne,full,Ne.symm hi]

def partialLog (x : Bool) (a : Fin 3) : Option Bool :=
  if a = 2 && x then none else some (if x then a == 1 else a == 0)

theorem five_suffice : Certified id blind partialLog := by
  apply (detect_exact (xs := [false,true]) (as := [0,1,2]) _ _ _ _ _).mp
  · decide
  · intro x; cases x <;> decide
  · intro a; match a with
    | 0 => decide
    | 1 => decide
    | 2 => decide

theorem undecidable_from_log {O P : Type} {r : X → O} {p : X → P}
    {l : Log X A} {u : Table X A} (hu : Fits l u) (yes : Matters r p u)
    (missing : ¬ Certified r p l) :
    ¬ ∃ d : Log X A → Bool, ∀ t, Fits l t → (d l = true ↔ Matters r p t) := by
  intro hd
  apply missing
  intro v hv
  exact Classical.byContradiction (fun no => ambiguity hu hv yes no hd)

theorem persists {O P : Type} {r : X → O} {p : X → P} {l k : Log X A}
    (h : Certified r p l) (extendsLog : ∀ x a b, l x a = some b → k x a = some b) :
    Certified r p k := by
  intro t ht
  exact h t (fun x a b hb => ht x a b (extendsLog x a b hb))

end TMI.Value
