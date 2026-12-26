import TMI.ObservableDifference

/-! OD-02. One record before the question is chosen. Zero error, fixed capacity. -/
namespace TMI.FutureQuestions
open TMI.ObservableDifference
variable {X I A B : Type}

/-- The encoder sees only x. A single decoder is correct for every later index. -/
def Fits (q : X → I → A) (m : Nat) : Prop :=
  ∃ r : X → Fin m, ∃ d : Fin m → I → A, ∀ x i, d (r x) i = q x i

theorem profile_iff (r : X → B) (q : X → I → A) :
    (∃ d : B → I → A, ∀ x i, d (r x) i = q x i) ↔ Exact r q := by
  constructor
  · rintro ⟨d,h⟩; exact ⟨d,fun x => funext (h x)⟩
  · rintro ⟨d,h⟩; exact ⟨d,fun x i => congrFun (h x) i⟩

theorem capacity_iff (xs : List X) (all : ∀ x, x ∈ xs) (q : X → I → A)
    (base : I → A) (m : Nat) :
    Fits q m ↔ ∃ r : X → Fin m, ∀ x y, r x = r y → ∀ i, q x i = q y i := by
  unfold Fits
  apply exists_congr
  intro r
  rw [profile_iff, exact_iff xs all r q base]
  exact ⟨fun h x y e => congrFun (h x y e),fun h x y e => funext (h x y e)⟩

/-- Count a list without duplicate entries against any list covering it. -/
theorem count_bound (xs ys : List B) (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have mem := sub a (by simp)
    have h := ih (ys.erase a) tail (by
      intro b hb
      have ne : b ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub b (by simp [hb])))
    have pos : 0 < ys.length := by cases ys <;> simp_all
    rw [List.length_erase_of_mem mem] at h
    simp only [List.length_cons]
    omega

/-- A certificate lists exactly the distinct rows. No equality oracle on functions required. -/
structure Rows (q : X → I → A) where
  rows : List (I → A)
  unique : rows.Nodup
  covers : ∀ x, q x ∈ rows
  realized : ∀ p ∈ rows, ∃ x, q x = p

theorem minimum {q : X → I → A} (c : Rows q) (base : I → A) (m : Nat) :
    Fits q m ↔ c.rows.length ≤ m := by
  constructor
  · rintro ⟨r,d,h⟩
    have b := count_bound c.rows ((List.finRange m).map d) c.unique (by
      intro p hp
      obtain ⟨x,rfl⟩ := c.realized p hp
      exact List.mem_map.mpr ⟨r x,List.mem_finRange _,funext (h x)⟩)
    simpa using b
  · intro hm
    have pick := fun x => List.get_of_mem (c.covers x)
    let idx := fun x => Classical.choose (pick x)
    refine ⟨fun x => Fin.castLE hm (idx x),
      fun z => if h : z.val < c.rows.length then c.rows.get ⟨z.val,h⟩ else base, ?_⟩
    intro x i
    dsimp only
    rw [dif_pos (show (Fin.castLE hm (idx x)).val < c.rows.length from (idx x).isLt)]
    exact congrFun (Classical.choose_spec (pick x)) i

theorem fixed_bits {q : X → I → A} (c : Rows q) (base : I → A) (b : Nat) :
    Fits q (2^b) ↔ c.rows.length ≤ 2^b := minimum c base _

/-- The row certificate exists for every finite enumeration, even with infinite I. -/
theorem rows_exist (xs : List X) (all : ∀ x, x ∈ xs) (q : X → I → A) :
    Nonempty (Rows q) := by
  classical
  have aux : ∀ l : List (I → A), ∃ k : List (I → A), k.Nodup ∧ ∀ p, p ∈ k ↔ p ∈ l := by
    intro l
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons a l ih =>
      obtain ⟨k,nd,h⟩ := ih
      by_cases ha : a ∈ k
      · refine ⟨k,nd,fun p => ?_⟩
        rw [List.mem_cons, ← h]
        exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ ha) id⟩
      · exact ⟨a::k,List.nodup_cons.mpr ⟨ha,nd⟩,by simp [h]⟩
  obtain ⟨k,nd,h⟩ := aux (xs.map q)
  refine ⟨⟨k,nd,fun x => (h _).mpr (List.mem_map.mpr ⟨x,all x,rfl⟩),?_⟩⟩
  intro p hp
  obtain ⟨x,_,e⟩ := List.mem_map.mp ((h p).mp hp)
  exact ⟨x,e⟩

/-- All Boolean questions include the singleton tests. -/
def arbitraryBit (x : X) (f : X → Bool) := f x

theorem all_questions [DecidableEq X] (r : X → B) :
    Exact r arbitraryBit ↔ ∀ x y, r x = r y → x = y := by
  constructor
  · intro h x y e
    apply Classical.byContradiction; intro ne
    have b := congrFun (safe_of_exact h x y e) (fun z => decide (x = z))
    simp [arbitraryBit,ne] at b
  · intro inj
    classical
    refine ⟨fun z => if h : ∃ x, r x = z then arbitraryBit (Classical.choose h)
      else fun _ => false, ?_⟩
    intro x
    dsimp only
    rw [dif_pos (show ∃ y, r y = r x from ⟨x,rfl⟩)]
    exact congrArg arbitraryBit (inj _ _ (Classical.choose_spec (show ∃ y, r y = r x from ⟨x,rfl⟩)))

end TMI.FutureQuestions
