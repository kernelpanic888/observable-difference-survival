import Verdict

/-!
A full-pass cost model for the grouped criterion. Blocks contain fine classes,
fine classes contain row identifiers, and actions are indexed from 0 to m-1.
An event is one visit to an action slot in one phase, with constant work per
slot in a dense representation. A single phase can update two summaries at
once. This counts a schedule, not elapsed time, Python instructions, or the
cost of materializing this reference trace. An implementation may stream it.
-/
namespace TMI.Value
variable {X : Type}

inductive ScanPhase (X : Type) where
  | startBlock
  | startClass
  | readRow (x : X)
  | checkClass
  | mergeClass
  | finishBlock

def scanClassPlan (xs : List X) : List (ScanPhase X) :=
  .startClass :: (xs.map .readRow ++ [.checkClass, .mergeClass])

def scanBlockPlan (cs : List (List X)) : List (ScanPhase X) :=
  .startBlock :: (cs.flatMap scanClassPlan ++ [.finishBlock])

def scanPlan (bs : List (List (List X))) : List (ScanPhase X) :=
  bs.flatMap scanBlockPlan

/-- Each phase visits all m action slots in order. -/
def scanExpand (m : Nat) (phases : List (ScanPhase X)) : List (ScanPhase X × Nat) :=
  phases.flatMap fun phase => (List.range m).map (fun a => (phase, a))

def scanTrace (m : Nat) (bs : List (List (List X))) : List (ScanPhase X × Nat) :=
  scanExpand m (scanPlan bs)

def scanRow : ScanPhase X → Option X
  | .readRow x => some x
  | _ => none

def scanCell (e : ScanPhase X × Nat) : Option (X × Nat) :=
  (scanRow e.1).map (fun x => (x, e.2))

theorem scan_plan_rows (bs : List (List (List X))) :
    (scanPlan bs).filterMap scanRow = bs.flatten.flatten := by
  have one (xs : List X) : (scanClassPlan xs).filterMap scanRow = xs := by
    have rows : (xs.map ScanPhase.readRow).filterMap scanRow = xs := by
      rw [List.filterMap_map]
      exact List.filterMap_some
    simp [scanClassPlan, rows, scanRow]
  have block (cs : List (List X)) :
      (scanBlockPlan cs).filterMap scanRow = cs.flatten := by
    have classes : (cs.flatMap scanClassPlan).filterMap scanRow = cs.flatten := by
      induction cs with
      | nil => rfl
      | cons c cs ih => rw [List.flatMap_cons, List.filterMap_append, one, ih, List.flatten_cons]
    simp [scanBlockPlan, classes, scanRow]
  unfold scanPlan
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.filterMap_append, block, ih,
        List.flatten_cons, List.flatten_append]

/-- Row reads are exactly the rectangular enumeration, including their order. -/
theorem scan_trace_cells (m : Nat) (bs : List (List (List X))) :
    (scanTrace m bs).filterMap scanCell =
      bs.flatten.flatten.flatMap (fun x => (List.range m).map (fun a => (x, a))) := by
  have expand (ps : List (ScanPhase X)) :
      (scanExpand m ps).filterMap scanCell =
        (ps.filterMap scanRow).flatMap (fun x => (List.range m).map (fun a => (x, a))) := by
    unfold scanExpand
    induction ps with
    | nil => rfl
    | cons s ps ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih]
      cases s <;> simp [scanCell, scanRow, Function.comp_def]
  rw [scanTrace, expand, scan_plan_rows]

theorem scan_class_cost (cs : List (List X)) :
    (cs.flatMap scanClassPlan).length = cs.flatten.length + 3 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [scanClassPlan, List.length_cons, List.length_append, List.length_map,
      List.length_nil, List.flatten_cons]
    omega

theorem scan_plan_cost (bs : List (List (List X))) :
    (scanPlan bs).length =
      bs.flatten.flatten.length + 3 * bs.flatten.length + 2 * bs.length := by
  unfold scanPlan
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [scanBlockPlan, List.length_cons, List.length_append, scan_class_cost,
      List.length_nil, List.flatten_cons, List.flatten_append]
    omega

theorem scan_cost_exact (m : Nat) (bs : List (List (List X))) :
    (scanTrace m bs).length =
      (bs.flatten.flatten.length + 3 * bs.flatten.length + 2 * bs.length) * m := by
  have expand (ps : List (ScanPhase X)) : (scanExpand m ps).length = ps.length * m := by
    unfold scanExpand
    induction ps with
    | nil => simp
    | cons s ps ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [scanTrace, expand, scan_plan_cost]

theorem scan_nonempty_count {Y : Type} (ls : List (List Y)) (hn : ∀ l ∈ ls, l ≠ []) :
    ls.length ≤ ls.flatten.length := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons l ls ih =>
    have hpos := List.length_pos_iff.mpr (hn l (by simp))
    have ht := ih (fun x hx => hn x (List.mem_cons_of_mem l hx))
    rw [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- n counts row occurrences. The result even covers a zero-width trace. -/
theorem scan_cost_linear (m : Nat) (bs : List (List (List X)))
    (hb : ∀ b ∈ bs, b ≠ []) (hc : ∀ c ∈ bs.flatten, c ≠ []) :
    (scanTrace m bs).length ≤ 6 * bs.flatten.flatten.length * m := by
  rw [scan_cost_exact]
  have h₁ := scan_nonempty_count bs hb
  have h₂ := scan_nonempty_count bs.flatten hc
  apply Nat.mul_le_mul_right
  omega

/-- If grouping merely reorders the input, the bound uses its original row count. -/
theorem scan_cost_input (m : Nat) (bs : List (List (List X))) (xs : List X)
    (rows : bs.flatten.flatten.Perm xs)
    (hb : ∀ b ∈ bs, b ≠ []) (hc : ∀ c ∈ bs.flatten, c ≠ []) :
    (scanTrace m bs).length ≤ 6 * xs.length * m := by
  rw [← rows.length_eq]
  exact scan_cost_linear m bs hb hc

end TMI.Value
