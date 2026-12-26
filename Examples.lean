import Grouped

/-! Small exhaustive runtime checks of the executable Lean specification.
    The reference enumerates policies on complete tables, then all binary
    completions of each ternary log. It uses no masks or block criterion. -/
namespace ODExamples
open TMI.Value

-- Restricted growth strings, with the first class labelled 0.
def partitions : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (partitions n).flatMap fun p =>
    (List.range (if p.isEmpty then 1 else p.foldl max 0 + 2)).map (fun c => p ++ [c])

def strictPairs (n : Nat) : List (List Nat × List Nat) :=
  let parts := partitions n
  let xs := List.range n
  parts.flatMap fun r => parts.filterMap fun p =>
    if r != p && xs.all (fun x => xs.all fun y =>
        r[x]? != r[y]? || p[x]? == p[y]?) then some (r,p) else none

def logs : Nat → List (List (Option Bool))
  | 0 => [[]]
  | n+1 => (logs n).flatMap fun s => [none :: s, some false :: s, some true :: s]

-- Cell i is bit i of a complete table. Unknowns generate both possibilities.
def completions : List (Option Bool) → List Nat
  | [] => [0]
  | v :: vs => (completions vs).flatMap fun t =>
    match v with
    | none => [2*t,2*t+1]
    | some false => [2*t]
    | some true => [2*t+1]

-- The policy code has one base-m digit per observation class.
def wins (o : List Nat) (m table : Nat) : Bool :=
  let rows := o.zipIdx
  (List.range (m ^ (o.foldl max 0 + 1))).any fun policy =>
    rows.all fun (label,x) =>
      let action := policy / (m ^ label) % m
      table.testBit (x*m + action)

def oracle (truth : Array Bool) (cells : List (Option Bool)) : Verdict3 :=
  let outcomes := (completions cells).map fun t => truth[t]!
  if outcomes.all id then .certain
  else if outcomes.any id then .ambiguous else .excluded

def checkSize (n m pairs certain ambiguous excluded : Nat) : IO Nat := do
  let xs := List.finRange n
  let acts := List.finRange m
  let ps := strictPairs n
  let inputs := logs (n*m)
  if ps.length != pairs || inputs.length != 3 ^ (n*m) then
    throw <| IO.userError s!"Incorrect enumeration for {n} x {m}"
  let mut yes := 0
  let mut mixed := 0
  let mut no := 0
  for (r,p) in ps do
    let fine := fun (x : Fin n) => r[x.val]!
    let coarse := fun (x : Fin n) => p[x.val]!
    let reps := xs.filter fun x => !(xs.any fun y => y.val < x.val && coarse y == coarse x)
    let labels := fun x => ((xs.filter fun y => coarse y == coarse x).map fine).eraseDups
    let rows := fun c => xs.filter fun x => fine x == c
    let truth := ((List.range (2 ^ (n*m))).map fun t => wins r m t && !(wins p m t)).toArray
    for cells in inputs do
      let l : Log (Fin n) (Fin m) := fun x a => cells[x.val*m + a.val]!
      let actual := verdictB acts reps labels rows l
      let expected := oracle truth cells
      if actual != expected then
        throw <| IO.userError s!"Mismatch {n}x{m}, r={r}, p={p}, log={repr cells}: {repr actual} vs {repr expected}"
      match actual with
      | .certain => yes := yes + 1
      | .ambiguous => mixed := mixed + 1
      | .excluded => no := no + 1
  if (yes,mixed,no) != (certain,ambiguous,excluded) then
    throw <| IO.userError s!"Unexpected counts for {n} x {m}: {yes}, {mixed}, {no}"
  IO.println s!"{n}x{m} PASS: strict pairs={ps.length}, {yes+mixed+no} cases ({yes} certain, {mixed} ambiguous, {no} excluded)"
  return yes + mixed + no

end ODExamples

def main : IO Unit := do
  let a ← ODExamples.checkSize 2 2 1 2 29 50
  let b ← ODExamples.checkSize 2 3 1 24 358 347
  let c ← ODExamples.checkSize 3 2 7 84 1783 3236
  if a + b + c != 5913 then throw <| IO.userError "Incomplete runtime suite"
  IO.println s!"Lean verdictB PASS: {a+b+c} comparisons, zero mismatches"
