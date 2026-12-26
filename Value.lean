import TMI.Continuation
namespace TMI.Value
open TMI.Continuation
variable {X A O P : Type}

abbrev Table (X A : Type) := X → A → Bool
def Works (o : X → O) (t : Table X A) :=
  ∀ x, ∃ a, ∀ y, o y = o x → t y a = true

def outcome (g : X → A → Nat) (c : Nat) : Table X A :=
  fun x a => decide (c ≤ g x a)

theorem bridge [Inhabited A] (o : X → O) (g : X → A → Nat) (c e : Nat) (he : 0 < e) :
    Continues o g c e ↔ Works o (outcome g c) := by
  rw [continuation_iff, and_iff_right he]
  constructor
  · intro h x
    obtain ⟨a,ha⟩ := h (o x)
    exact ⟨a,fun y hy => decide_eq_true (ha y hy)⟩
  · intro h z
    by_cases hz : ∃ x, o x = z
    · obtain ⟨x,rfl⟩ := hz
      obtain ⟨a,ha⟩ := h x
      exact ⟨a,fun y hy => of_decide_eq_true (ha y hy)⟩
    · exact ⟨default,fun y hy => False.elim (hz ⟨y,hy⟩)⟩

theorem read_balance (e g c : Nat) (h : 0 < e) :
    e ≤ step e g c ↔ c ≤ g := by
  simp [step, Nat.ne_of_gt h]; omega

def Matters (rich : X → O) (poor : X → P) (t : Table X A) :=
  Works rich t ∧ ¬ Works poor t

theorem loss_iff [Inhabited A] (r : X → O) (p : X → P)
    (g : X → A → Nat) (c e : Nat) (he : 0 < e) :
    Matters r p (outcome g c) ↔ Continues r g c e ∧ ¬ Continues p g c e := by
  rw [bridge r g c e he, bridge p g c e he]; rfl

theorem refine_works {r : X → O} {p : X → P} {t : Table X A}
    (finer : ∀ x y, r x = r y → p x = p y) (h : Works p t) : Works r t := by
  intro x
  obtain ⟨a,ha⟩ := h x
  exact ⟨a,fun y hy => ha y (finer y x hy)⟩

theorem obstruction (p : X → P) (t : Table X A) :
    ¬ Works p t ↔ ∃ x, ∀ a, ∃ y, p y = p x ∧ t y a = false := by
  simp [Works]

abbrev Log (X A : Type) := X → A → Option Bool
def Fits (l : Log X A) (t : Table X A) :=
  ∀ x a b, l x a = some b → t x a = b
def fill (l : Log X A) (b : Bool) : Table X A := fun x a => (l x a).getD b

theorem consistent (l : Log X A) (b : Bool) : Fits l (fill l b) := by
  intro x a v h
  simp [fill,h]

theorem bounds {l : Log X A} {t : Table X A} (h : Fits l t) (o : X → O) :
    (Works o (fill l false) → Works o t) ∧ (Works o t → Works o (fill l true)) := by
  constructor
  · intro w x
    obtain ⟨a,ha⟩ := w x
    refine ⟨a,?_⟩
    intro y hy
    specialize ha y hy
    cases eq : l y a with
    | none => simp [fill,eq] at ha
    | some b => rw [h y a b eq]; simpa [fill,eq] using ha
  · intro w x
    obtain ⟨a,ha⟩ := w x
    refine ⟨a,?_⟩
    intro y hy
    cases eq : l y a with
    | none => simp [fill,eq]
    | some b => simpa [fill,eq] using (h y a b eq).symm.trans (ha y hy)

def Certified (r : X → O) (p : X → P) (l : Log X A) :=
  ∀ t, Fits l t → Matters r p t

theorem certificate_iff (r : X → O) (p : X → P) (l : Log X A) :
    Certified r p l ↔ Works r (fill l false) ∧ ¬ Works p (fill l true) := by
  constructor
  · intro h
    exact ⟨(h _ (consistent l false)).1,(h _ (consistent l true)).2⟩
  · rintro ⟨hr,hp⟩ t ht
    exact ⟨(bounds ht r).1 hr,fun w => hp ((bounds ht p).2 w)⟩

def worksB [DecidableEq O] (xs : List X) (as : List A) (o : X → O) (t : Table X A) :=
  xs.all fun x => as.any fun a => xs.all fun y => decide (o y ≠ o x) || t y a

theorem worksB_iff [DecidableEq O] {xs : List X} {as : List A}
    (hx : ∀ x, x ∈ xs) (ha : ∀ a, a ∈ as) (o : X → O) (t : Table X A) :
    worksB xs as o t = true ↔ Works o t := by
  have rule (u v : Prop) : (¬ u ∨ v) ↔ (u → v) := by grind
  simp [worksB,List.all_eq_true,List.any_eq_true,hx,ha,Works,rule]

def detect [DecidableEq O] [DecidableEq P] (xs : List X) (as : List A)
    (r : X → O) (p : X → P) (l : Log X A) :=
  worksB xs as r (fill l false) && !worksB xs as p (fill l true)

theorem detect_exact [DecidableEq O] [DecidableEq P] {xs : List X} {as : List A}
    (hx : ∀ x, x ∈ xs) (ha : ∀ a, a ∈ as) (r : X → O) (p : X → P) (l : Log X A) :
    detect xs as r p l = true ↔ Certified r p l := by
  rw [certificate_iff, ← worksB_iff hx ha r, ← worksB_iff hx ha p]
  simp [detect]
end TMI.Value
