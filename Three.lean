import Formula
namespace TMI.Value
abbrev Tri := Fin 3
def ts : List Tri := [0,1,2]
def pairs := ts.flatMap fun i => ts.map fun j => fun b : Bool => if b then i else j
def triples := ts.flatMap fun i => ts.flatMap fun j =>
  ts.map fun k => fun x : Tri => if x = 0 then i else if x = 1 then j else k
def cut (i x : Tri) := decide (x = i)
def lump (_ : Tri) := ()

theorem tri_all (i : Tri) : i ∈ ts := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide

theorem pairs_all (f : Bool → Tri) : f ∈ pairs := by
  apply List.mem_flatMap.mpr
  refine ⟨f true,tri_all _,List.mem_map.mpr ⟨f false,tri_all _,?_⟩⟩
  funext b; cases b <;> rfl

theorem triples_all (f : Tri → Tri) : f ∈ triples := by
  apply List.mem_flatMap.mpr
  refine ⟨f 0,tri_all _,List.mem_flatMap.mpr ⟨f 1,tri_all _,List.mem_map.mpr
    ⟨f 2,tri_all _,?_⟩⟩⟩
  funext i; match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

theorem pairs_once : pairs.Nodup := by
  have h : (pairs.map fun f => (f true,f false)).Nodup := by decide
  exact List.Pairwise.imp (fun _ e => by subst_vars; contradiction) (List.pairwise_map.mp h)

theorem triples_once : triples.Nodup := by
  have h : (triples.map fun f => (f 0,f 1,f 2)).Nodup := by decide
  exact List.Pairwise.imp (fun _ e => by subst_vars; contradiction) (List.pairwise_map.mp h)

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def firstCount (i : Tri) := total ts ts pairs [()] (cut i) lump
def secondCount (i : Tri) := total ts ts triples [true,false] id (cut i)
def middleCount := total ts ts triples [()] id lump

theorem first_36 (i : Tri) : firstCount i = 36 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide

theorem second_36 (i : Tri) : secondCount i = 36 := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide

theorem middle_156 : middleCount = 156 := by decide

theorem seven_counts :
    (∀ i, ExactCount (Minimal (A := Tri) (cut i) lump) (firstCount i)) ∧
    (∀ i, ExactCount (Minimal (A := Tri) id (cut i)) (secondCount i)) ∧
    ExactCount (Minimal (A := Tri) id lump) middleCount := by
  have sur : ∀ i b, ∃ x, cut i x = b := by decide
  have u : ∀ d : Unit, d ∈ [()] := by intro d; cases d; decide
  have v : ∀ b : Bool, b ∈ [true,false] := by decide
  have n : ts.Nodup := by decide
  exact ⟨fun i => count_formula _ _ (sur i) ts ts pairs [()] n n pairs_once (by decide)
    tri_all tri_all pairs_all u,
    fun i => count_formula _ _ (fun j => ⟨j,rfl⟩) ts ts triples [true,false] n n triples_once
      (by decide) tri_all tri_all triples_all v,
    count_formula _ _ (fun j => ⟨j,rfl⟩) ts ts triples [()] n n triples_once
      (by decide) tri_all tri_all triples_all u⟩

theorem total_372 :
    (ts.map firstCount).sum + middleCount + (ts.map secondCount).sum = 372 := by
  simp [ts,first_36,second_36,middle_156]
end TMI.Value
