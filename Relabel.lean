import BinaryBase
namespace TMI.Value
variable {X A : Type}

/- A different involution may be used in each row. This permits moving
   the chosen forbidden word to the last column of every row. -/
def Invol (f : X → A → A) := ∀ x a, f x (f x a) = a

def renameLog (f : X → A → A) (l : Log X A) : Log X A :=
  fun x a => l x (f x a)

def renameTree (f : X → A → A) : LogTree X A → LogTree X A
  | .leaf b => .leaf b
  | .read x a k => .read x (f x a) (fun v => renameTree f (k v))

theorem rename_binary (f : X → A → A) (l : Log X A) (hl : BinaryLog l) :
    BinaryLog (renameLog f l) := fun x a => hl x (f x a)

theorem rename_twice (f : X → A → A) (inv : Invol f) (l : Log X A) :
    renameLog f (renameLog f l) = l := by
  funext x a
  exact congrArg (l x) (inv x a)

theorem rename_answer (f : X → A → A) (d : LogTree X A) (l : Log X A) :
    logAnswer l (renameTree f d) = logAnswer (renameLog f l) d := by
  induction d with
  | leaf => rfl
  | read x a k ih => exact ih (l x (f x a))

def renameCoord (f : X → A → A) (c : X × A) := (c.1, f c.1 c.2)

theorem rename_trace (f : X → A → A) (d : LogTree X A) (l : Log X A) :
    logTrace l (renameTree f d) = (logTrace (renameLog f l) d).map (renameCoord f) := by
  induction d with
  | leaf => rfl
  | read x a k ih => exact congrArg (List.cons (x,f x a)) (ih (l x (f x a)))

theorem rename_visits (f : X → A → A) (inv : Invol f)
    (cs : List (X × A)) (all : ∀ c, c ∈ cs) (d : LogTree X A) (l : Log X A) :
    visitsAll cs (renameTree f d) l = true ↔ visitsAll cs d (renameLog f l) = true := by
  have twice (c : X × A) : renameCoord f (renameCoord f c) = c := by
    simp [renameCoord,inv c.1 c.2]
  simp only [visitsAll,decide_eq_true_eq,rename_trace]
  constructor
  · intro h c _
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (h (renameCoord f c) (all _))
    have same := congrArg (renameCoord f) eq
    rw [twice,twice] at same
    exact same ▸ hq
  · intro h c _
    exact List.mem_map.mpr ⟨renameCoord f c,h _ (all _),twice c⟩

theorem rename_full (f : X → A → A) (inv : Invol f)
    (cs : List (X × A)) (all : ∀ c, c ∈ cs) (d : LogTree X A) (b : Bool) (l : Log X A) :
    FullBinary cs (renameTree f d) b l ↔ FullBinary cs d b (renameLog f l) := by
  have bin : BinaryLog l ↔ BinaryLog (renameLog f l) := by
    refine ⟨rename_binary f l,fun h => ?_⟩
    simpa only [rename_twice f inv] using rename_binary f _ h
  rw [FullBinary,FullBinary,bin,rename_answer,rename_visits f inv cs all]

theorem rename_count (f : X → A → A) (inv : Invol f) (cs : List (X × A))
    (all : ∀ c, c ∈ cs) (d : LogTree X A) (b : Bool) (n : Nat)
    (h : ExactCount (FullBinary cs d b) n) :
    ExactCount (FullBinary cs (renameTree f d) b) n := by
  apply transport h (renameLog f)
  · intro l u _ _ eq
    simpa only [rename_twice f inv] using congrArg (renameLog f) eq
  · intro l
    rw [rename_full f inv cs all]
    constructor
    · exact fun hl => ⟨_,hl,rename_twice f inv l⟩
    · rintro ⟨u,hu,rfl⟩
      rwa [rename_twice f inv]

end TMI.Value
