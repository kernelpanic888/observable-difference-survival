import Achieve
import Partition
import LiftTree
import BlockWords
import ParityEval

namespace TMI.Value
variable {X O P A : Type} {r : X → O} {p : O → P}

/- Fine classes are labelled by r and their containing blocks by p.
   All enumerations in a Layout are duplicate-free. -/
def PossibleOn (r : X → O) (p : O → P) (l : Log X A) :=
  ∃ t, Fits l t ∧ Matters r (p ∘ r) t

noncomputable def hardTree (L : Layout r p) (front : List A) (last : A) :=
  liftTree L.rows (compressedTree L.idle L.active front last (BlockWords p L.active))

def cellsOf (L : Layout r p) (as : List A) :=
  grid ((L.idle ++ L.active).flatMap L.rows) as

theorem cells_nodup (L : Layout r p) {as : List A} (na : as.Nodup) :
    (cellsOf L as).Nodup := grid_nodup (layout_nodup L) na

theorem cells_all (L : Layout r p) {as : List A} (allA : ∀ a, a ∈ as) :
    ∀ c, c ∈ cellsOf L as := gridAll (layout_all L) allA

theorem hard_correct (L : Layout r p) (front : List A) (last : A)
    (na : (front ++ [last]).Nodup) (allA : ∀ a, a ∈ front ++ [last]) :
    Solves (PossibleOn r p) (hardTree L front last) := by
  intro l hl
  have onto (u : O) : ∃ x, r x = u := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (L.hne u)
    exact ⟨x,(L.hrows u x).mp hx⟩
  unfold hardTree compressedTree PossibleOn
  rw [lift_answer,idle_exact _ _ allA,play_exact _ _ na allA _ _ (block_constant p L.active last)]
  exact (block_exact r p L.idle L.active last onto L.cover L.act l _
    hl (squeeze_may r L.rows L.hrows l hl)).symm

theorem active_nonempty (L : Layout r p) (strict : 1 ≤ L.ds.length) : L.active ≠ [] := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil L.ds (List.length_pos_iff.mp strict)
  obtain ⟨u,hu,_⟩ := (L.blocks d).mp hd
  exact List.ne_nil_of_mem hu

/- Each complete run of the witness has exactly nm−km+k+b holes. -/
theorem hard_tight (L : Layout r p) (front : List A) (last : A)
    (na : (front ++ [last]).Nodup) (allA : ∀ a, a ∈ front ++ [last])
    (strict : 1 ≤ L.ds.length) :
    let m := (front ++ [last]).length
    let k := (L.idle ++ L.active).length
    let n := ((L.idle ++ L.active).flatMap L.rows).length
    TightOn (cellsOf L (front ++ [last])) (hardTree L front last)
      (m ^ L.ds.length - 1) (n*m-k*m+k) := by
  have size := block_count p L.active L.ds _ last L.nds L.blocks na allA
  have h := compressed_tight L.idle L.active front last _ _ (active_nonempty L strict)
    L.no L.cover na allA size (fun _ hw => block_length hw) (block_constant p L.active last)
  simpa only [cellsOf,hardTree,grid_length] using
    lift_tight r L.rows L.hrows L.hne L.nd _ L.cover _ allA _ _ h

/- The same explicitly defined tree is used before the quantifier over b. -/
theorem hard_simultaneous (L : Layout r p) (front : List A) (last : A)
    (na : (front ++ [last]).Nodup) (allA : ∀ a, a ∈ front ++ [last])
    (strict : 1 ≤ L.ds.length) :
    JointMin (cellsOf L (front ++ [last])) (PossibleOn r p)
      ((front ++ [last]).length ^ L.ds.length - 1) :=
  joint_of_tight (cells_nodup L na) (cells_all L allA)
    (hard_correct L front last na allA) (hard_tight L front last na allA strict)

/- The signed sum is taken directly over the original completion predicate. -/
noncomputable def signedYes (cs : List (X × A)) (nd : cs.Nodup) (all : ∀ c, c ∈ cs)
    (Q : Log X A → Prop) : Int := by
  classical
  exact (((cubeLogs cs nd all).filter (fun l => decide (Q l))).map (cubeSign cs)).sum

theorem signedByTree (cs : List (X × A)) (nd : cs.Nodup) (all : ∀ c, c ∈ cs)
    (Q : Log X A → Prop) (d : LogTree X A) (ok : Solves Q d) :
    signedYes cs nd all Q = ((withAnswer d true (cubeLogs cs nd all)).map (cubeSign cs)).sum := by
  classical
  unfold signedYes withAnswer
  have eq : (cubeLogs cs nd all).filter (fun l => decide (Q l)) =
      (cubeLogs cs nd all).filter (fun l => logAnswer l d == true) := by
    apply List.filter_congr
    intro l hl
    have H := ok l (((cube_logs_spec cs nd all).2.1 l).mp hl)
    exact Bool.eq_iff_iff.mpr (by simp [H])
  rw [eq]

theorem hard_signed_formula (L : Layout r p) (front : List A) (last : A)
    (na : (front ++ [last]).Nodup) (allA : ∀ a, a ∈ front ++ [last])
    (strict : 1 ≤ L.ds.length) (ma : 2 ≤ (front ++ [last]).length) :
    let m := (front ++ [last]).length
    let k := (L.idle ++ L.active).length
    let n := ((L.idle ++ L.active).flatMap L.rows).length
    signedYes (cellsOf L (front ++ [last])) (cells_nodup L na) (cells_all L allA)
      (PossibleOn r p) = (-1 : Int) ^ (m*(n+k)+k) * (1-(m : Int)^L.ds.length) := by
  obtain ⟨c,w⟩ := hard_tight L front last na allA strict true
  dsimp only
  rw [signedByTree _ _ _ _ _ (hard_correct L front last na allA),
      cube_answer_sum _ _ _ _ _ _ _ c w]
  exact parity_eval _ _ _ _ (layout_le L) ma

end TMI.Value
