import MaskCheck
import ScanCost

/-! The three answers and a bound on the explicit schedule for the same groups.
    The executable specification can recompute masks. The schedule models
    the fused implementation, which keeps masks while reducing each block. -/
namespace TMI.Value
variable {X A O P : Type}

inductive Verdict3 where
  | certain
  | ambiguous
  | excluded
  deriving DecidableEq, Repr

def verdictB [DecidableEq O] [DecidableEq A] (as : List A) (reps : List X)
    (labels : X → List O) (rows : O → List X) (l : Log X A) : Verdict3 :=
  if certainB as reps labels rows l then .certain
  else if directB as reps labels rows l then .ambiguous else .excluded

def VerdictSpec (r : X → O) (p : X → P) (l : Log X A) : Verdict3 → Prop
  | .certain => Certified r p l
  | .ambiguous => (∃ t, Fits l t ∧ Matters r p t) ∧ (∃ t, Fits l t ∧ ¬ Matters r p t)
  | .excluded => ∀ t, Fits l t → ¬ Matters r p t

def groupedRows (reps : List X) (labels : X → List O) (rows : O → List X) :=
  reps.map fun x => (labels x).map rows

variable {r : X → O} {p : X → P} {reps : List X} {as : List A}
    {labels : X → List O} {rows : O → List X}

theorem verdictB_exact [DecidableEq O] [DecidableEq A] [Nonempty A]
    (fine : ∀ x y, r x = r y → p x = p y) (g : Grouped r p reps labels rows)
    (ha : ∀ a, a ∈ as) (l : Log X A) (v : Verdict3) :
    verdictB as reps labels rows l = v ↔ VerdictSpec r p l v := by
  have hc := certainB_exact fine g ha l
  have hp := directB_exact fine g ha l
  have ex : Certified r p l → ∃ t, Fits l t ∧ Matters r p t :=
    fun h => ⟨_,consistent l false,h _ (consistent l false)⟩
  have neg : (¬ Certified r p l) ↔ ∃ t, Fits l t ∧ ¬ Matters r p t := by simp [Certified]
  have no : (¬ ∃ t, Fits l t ∧ Matters r p t) ↔ ∀ t, Fits l t → ¬ Matters r p t := by simp
  cases v <;> simp only [verdictB,VerdictSpec] <;> split <;> try split
  all_goals grind

theorem grouped_nonempty (g : Grouped r p reps labels rows) :
    (∀ b ∈ groupedRows reps labels rows, b ≠ []) ∧
    (∀ c ∈ (groupedRows reps labels rows).flatten, c ≠ []) := by
  constructor
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hb
    have hu := (g.classes x hx (r x)).2 ⟨x,rfl,rfl⟩
    have h := List.mem_map_of_mem (f := rows) hu
    intro he
    rw [he] at h
    contradiction
  · intro c hc
    obtain ⟨b,hb,hc⟩ := List.mem_flatten.1 hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hc
    obtain ⟨y,_,hy⟩ := (g.classes x hx u).1 hu
    have h := (g.contents u y).2 hy
    intro he
    rw [he] at h
    contradiction

theorem grouped_result [DecidableEq O] [DecidableEq A] [Nonempty A]
    (fine : ∀ x y, r x = r y → p x = p y) (g : Grouped r p reps labels rows)
    (ha : ∀ a, a ∈ as) (l : Log X A) (input : List X)
    (perm : (groupedRows reps labels rows).flatten.flatten.Perm input) :
    (∀ v, verdictB as reps labels rows l = v ↔ VerdictSpec r p l v) ∧
      (scanTrace as.length (groupedRows reps labels rows)).length ≤
        6 * input.length * as.length := by
  obtain ⟨hb,hc⟩ := grouped_nonempty g
  exact ⟨verdictB_exact fine g ha l,scan_cost_input _ _ _ perm hb hc⟩

end TMI.Value
