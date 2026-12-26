import HardInputs
import Forbidden

namespace TMI.Value
variable {X O P A : Type}

/- A block is counted once, even if it merges more than two classes. -/
def Merged (r : X → O) (q : X → P) (d : P) :=
  ∃ x y, q x = d ∧ q y = d ∧ r x ≠ r y

theorem merged_blocks (r : X → O) (p : O → P) (L : Layout r p) (d : P) :
    d ∈ L.ds ↔ Merged r (p ∘ r) d := by
  have rep (u : O) : ∃ x, r x = u := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (L.hne u)
    exact ⟨x,(L.hrows u x).mp hx⟩
  rw [L.blocks]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv,ne⟩ := (L.act u).mp hu
    obtain ⟨x,hx⟩ := rep u
    obtain ⟨y,hy⟩ := rep v
    exact ⟨x,y,by simp [hx],by simp [hy,hv],by simpa [hx,hy] using ne⟩
  · rintro ⟨x,y,hx,hy,ne⟩
    exact ⟨r x,(L.act _).mpr ⟨r y,hx.trans hy.symm,ne⟩,hx⟩

theorem joint_grid {cs rs : List (X × A)} {Q : Log X A → Prop} {N : Nat}
    (hc : ∀ c, c ∈ cs) (hr : ∀ c, c ∈ rs) (h : JointMin cs Q N) : JointMin rs Q N := by
  have eq : FullBinary rs = FullBinary cs := by
    funext d b l
    simp [FullBinary,visitsAll,hc,hr]
  unfold JointMin
  rw [eq]
  exact h

/- No auxiliary layout, prescribed action order, or assumption that
   every possible observation label occurs in the data is required. -/
theorem exact_queries (r : X → O) (q : X → P) (fine : ∀ x y, r x = r y → q x = q y)
    (xs : List X) (as : List A) (allX : ∀ x, x ∈ xs)
    (na : as.Nodup) (allA : ∀ a, a ∈ as) (ma : 2 ≤ as.length)
    (h : Nat) (count : ExactCount (Merged r q) h) (strict : 1 ≤ h) :
    JointMin (grid xs as) (fun l => ∃ t, Fits l t ∧ Matters r q t) (as.length ^ h - 1) := by
  classical
  let U := {u : O // ∃ x, r x = u}
  let s : X → U := fun x => ⟨r x,x,rfl⟩
  let p : U → P := fun u => q (Classical.choose u.property)
  have onto (u : U) : ∃ x, s x = u := by
    obtain ⟨x,hx⟩ := u.property
    exact ⟨x,Subtype.ext hx⟩
  have eq : p ∘ s = q := by
    funext x
    exact fine _ x (Classical.choose_spec (s x).property)
  have kernel (x y : X) : s x = s y ↔ r x = r y :=
    ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  obtain ⟨L⟩ := layout_exists s p xs allX onto
  have mem (d : P) : d ∈ L.ds ↔ Merged r q d := by
    rw [merged_blocks s p L,eq]
    simp only [Merged,Ne,kernel]
  have len := cube_exact_length count L.ds L.nds mem
  have test : PossibleOn (A:=A) s p = (fun l => ∃ t, Fits l t ∧ Matters r q t) := by
    funext l
    simp only [PossibleOn,eq,Matters,Works,kernel]
  have split : ∃ front last, as = front ++ [last] := by
    have ne : as ≠ [] := List.length_pos_iff.mp (by omega)
    exact ⟨_,_,(List.dropLast_concat_getLast ne).symm⟩
  obtain ⟨front,last,rfl⟩ := split
  have main := hard_simultaneous L front last na allA (by omega)
  rw [len,test] at main
  exact joint_grid (cells_all L allA) (gridAll allX allA) main

theorem full_depth (r : X → O) (q : X → P) (fine : ∀ x y, r x = r y → q x = q y)
    (xs : List X) (as : List A) (nx : xs.Nodup) (allX : ∀ x, x ∈ xs)
    (na : as.Nodup) (allA : ∀ a, a ∈ as) (ma : 2 ≤ as.length)
    (h : Nat) (count : ExactCount (Merged r q) h) (strict : 1 ≤ h)
    (d : LogTree X A) (correct : Solves (fun l => ∃ t, Fits l t ∧ Matters r q t) d)
    (b : Bool) :
    ∃ l, FullBinary (grid xs as) d b l ∧ xs.length * as.length ≤ logProbes l d := by
  obtain ⟨n,le,ls,_,cover,size⟩ :=
    (exact_queries r q fine xs as allX na allA ma h count strict).2 d correct b
  have pos := hard_positive as.length h ma strict
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil ls (List.length_pos_iff.mp (by omega))
  have full := (cover l).mp hl
  exact ⟨l,full,by simpa only [grid_length] using
    signed_full_cost _ (grid_nodup nx na) d l full.2.2⟩

end TMI.Value
