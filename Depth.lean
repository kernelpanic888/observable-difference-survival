import ExactQueries
import Grouped

namespace TMI.Value
variable {X A O P Y : Type}

/- Answers vary with the task. Cell queries have three branches in both cases. -/
inductive AnswerTree (X A Y : Type) where
  | leaf : Y → AnswerTree X A Y
  | read : X → A → (Option Bool → AnswerTree X A Y) → AnswerTree X A Y

def treeValue (l : Log X A) : AnswerTree X A Y → Y
  | .leaf y => y
  | .read x a k => treeValue l (k (l x a))

def treeTrace (l : Log X A) : AnswerTree X A Y → List (X × A)
  | .leaf _ => []
  | .read x a k => (x,a) :: treeTrace l (k (l x a))

def mergeAnswers (f : Y → Bool) : AnswerTree X A Y → LogTree X A
  | .leaf y => .leaf (f y)
  | .read x a k => .read x a (fun v => mergeAnswers f (k v))

theorem merge_value (f : Y → Bool) (l : Log X A) (d : AnswerTree X A Y) :
    logAnswer l (mergeAnswers f d) = f (treeValue l d) := by
  induction d with
  | leaf => rfl
  | read x a k ih => exact ih (l x a)

theorem merge_trace (f : Y → Bool) (l : Log X A) (d : AnswerTree X A Y) :
    logTrace l (mergeAnswers f d) = treeTrace l d := by
  induction d with
  | leaf => rfl
  | read x a k ih => exact congrArg (List.cons (x,a)) (ih (l x a))

/- The accumulator contains the answers obtained so far. The classifier
   only receives that accumulator at the terminal node. -/
noncomputable def readGrid (g : Log X A → Y) : List (X × A) → Log X A → AnswerTree X A Y
  | [], acc => .leaf (g acc)
  | (x,a)::cs, acc => .read x a (fun v => readGrid g cs (setCell acc x a v))

theorem read_grid_trace (g : Log X A → Y) (cs : List (X × A)) (acc l : Log X A) :
    treeTrace l (readGrid g cs acc) = cs := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨x,a⟩ := c
    exact congrArg (List.cons (x,a)) (ih _)

theorem read_grid_value (g : Log X A → Y) (cs : List (X × A)) (acc l : Log X A)
    (agree : ∀ x a, (x,a) ∉ cs → acc x a = l x a) :
    treeValue l (readGrid g cs acc) = g l := by
  induction cs generalizing acc with
  | nil =>
    have eq : acc = l := funext (fun x => funext (fun a => agree x a (by simp)))
    exact congrArg g eq
  | cons c cs ih =>
    obtain ⟨x,a⟩ := c
    rw [readGrid,treeValue]
    apply ih
    intro y b m
    by_cases same : (y,b) = (x,a)
    · cases same
      simp [setCell]
    · have h := agree y b (by simp only [List.mem_cons]; exact not_or.mpr ⟨same,m⟩)
      simpa only [setCell,if_neg same] using h

/- The upper witness reads each cell once in a fixed order on every
   ternary input. The adversarial input already lies on the binary cube.
   An algorithm that repeats queries must still reach every distinct cell. -/
def ExactDepth (cs : List (X × A)) (Q : Log X A → Y → Prop) (n : Nat) :=
  (∃ d : AnswerTree X A Y, (∀ l, Q l (treeValue l d)) ∧
    ∀ l, treeTrace l d = cs ∧ (treeTrace l d).Nodup ∧ (treeTrace l d).length = n) ∧
  (∀ d : AnswerTree X A Y, (∀ l, Q l (treeValue l d)) →
    ∃ l, BinaryLog l ∧ (∀ c, c ∈ treeTrace l d) ∧ n ≤ (treeTrace l d).length)

theorem depth_by_projection (r : X → O) (q : X → P)
    (fine : ∀ x y, r x = r y → q x = q y)
    (xs : List X) (as : List A) (nx : xs.Nodup) (allX : ∀ x, x ∈ xs)
    (na : as.Nodup) (allA : ∀ a, a ∈ as) (ma : 2 ≤ as.length)
    (h : Nat) (count : ExactCount (Merged r q) h) (strict : 1 ≤ h)
    (Q : Log X A → Y → Prop) (g : Log X A → Y) (spec : ∀ l, Q l (g l))
    (f : Y → Bool) (merge : ∀ l y, Q l y → (f y = true ↔ ∃ t, Fits l t ∧ Matters r q t)) :
    ExactDepth (grid xs as) Q (xs.length * as.length) := by
  have all := gridAll allX allA
  constructor
  · refine ⟨readGrid g (grid xs as) (fun _ _ => none),?_,?_⟩
    · intro l
      rw [read_grid_value _ _ _ l (fun x a he => False.elim (he (all (x,a))))]
      exact spec l
    · intro l
      rw [read_grid_trace]
      exact ⟨rfl,grid_nodup nx na,grid_length xs as⟩
  · intro d hd
    have correct : Solves (fun l => ∃ t, Fits l t ∧ Matters r q t) (mergeAnswers f d) := by
      intro l _
      rw [merge_value]
      exact merge l _ (hd l)
    obtain ⟨l,full,cost⟩ := full_depth r q fine xs as nx allX na allA ma h count strict _ correct true
    have total : ∀ c, c ∈ treeTrace l d := by
      simpa [visitsAll,all,merge_trace] using full.2.2
    rw [← signed_trace_length,merge_trace] at cost
    exact ⟨l,full.1,total,cost⟩


theorem possible_depth (r : X → O) (q : X → P) (fine : ∀ x y, r x = r y → q x = q y)
    (xs : List X) (as : List A) (nx : xs.Nodup) (allX : ∀ x, x ∈ xs)
    (na : as.Nodup) (allA : ∀ a, a ∈ as) (ma : 2 ≤ as.length)
    (h : Nat) (count : ExactCount (Merged r q) h) (strict : 1 ≤ h) :
    ExactDepth (grid xs as) (fun l (b : Bool) => b = true ↔ ∃ t, Fits l t ∧ Matters r q t)
      (xs.length * as.length) := by
  classical
  exact depth_by_projection r q fine xs as nx allX na allA ma h count strict _
    (fun l => decide (∃ t, Fits l t ∧ Matters r q t)) (fun _ => decide_eq_true_eq.to_iff)
    id (fun _ _ ok => ok)

def verdictPossible : Verdict3 → Bool
  | .certain => true
  | .ambiguous => true
  | .excluded => false

theorem verdict_projection (r : X → O) (q : X → P) (l : Log X A) (v : Verdict3)
    (hv : VerdictSpec r q l v) : verdictPossible v = true ↔ ∃ t, Fits l t ∧ Matters r q t := by
  cases v with
  | certain => exact ⟨fun _ => ⟨_,consistent l false,hv _ (consistent l false)⟩,fun _ => rfl⟩
  | ambiguous => exact ⟨fun _ => hv.1,fun _ => rfl⟩
  | excluded =>
    constructor
    · intro bad
      contradiction
    · rintro ⟨t,fit,yes⟩
      exact False.elim (hv t fit yes)

theorem verdict_total (r : X → O) (q : X → P) (l : Log X A) :
    ∃ v, VerdictSpec r q l v := by
  classical
  by_cases cert : Certified r q l
  · exact ⟨.certain,cert⟩
  by_cases yes : ∃ t, Fits l t ∧ Matters r q t
  · exact ⟨.ambiguous,yes,by simpa [Certified] using cert⟩
  · exact ⟨.excluded,fun t fit m => yes ⟨t,fit,m⟩⟩

theorem verdict_depth (r : X → O) (q : X → P) (fine : ∀ x y, r x = r y → q x = q y)
    (xs : List X) (as : List A) (nx : xs.Nodup) (allX : ∀ x, x ∈ xs)
    (na : as.Nodup) (allA : ∀ a, a ∈ as) (ma : 2 ≤ as.length)
    (h : Nat) (count : ExactCount (Merged r q) h) (strict : 1 ≤ h) :
    ExactDepth (grid xs as) (VerdictSpec r q) (xs.length * as.length) :=
  depth_by_projection r q fine xs as nx allX na allA ma h count strict _
    (fun l => Classical.choose (verdict_total r q l))
    (fun l => Classical.choose_spec (verdict_total r q l)) verdictPossible (verdict_projection r q)

end TMI.Value
