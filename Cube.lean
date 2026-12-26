import SignedLeaves

namespace TMI.Value
variable {X A : Type}

/- The unused third symbol is fixed. On the binary cube this is exactly
   the transposition of an unknown cell and a certified zero. -/
def toggleZero : Option Bool → Option Bool
  | none => some false
  | some false => none
  | some true => some true

noncomputable def toggleCell (c : X × A) (l : Log X A) : Log X A := by
  classical
  exact fun x a => if (x,a) = c then toggleZero (l x a) else l x a

theorem toggle_cell_local (c : X × A) (l : Log X A)
    (x : X) (a : A) (hne : (x,a) ≠ c) :
    l x a = toggleCell c l x a := by
  simp [toggleCell,hne]

theorem toggle_cell_twice (c : X × A) (l : Log X A) :
    toggleCell c (toggleCell c l) = l := by
  funext x a
  by_cases eq : (x,a) = c
  · rcases h : l x a with _|b
    · simp [toggleCell,eq,h,toggleZero]
    · cases b <;> simp [toggleCell,eq,h,toggleZero]
  · simp [toggleCell,eq]

theorem int_sum_fixed {B : Type} (xs : List B) (f : B → Int) (k : Int)
    (fixed : ∀ b, b ∈ xs → f b = k) : (xs.map f).sum = (xs.length : Int) * k := by
  have eq : xs.map f = xs.map (Function.const B k) := List.map_congr_left fixed
  rw [eq,List.map_const,List.sum_replicate_int]

theorem signed_saturated {coords : List (X × A)} {logs : List (Log X A)}
    {sign : Log X A → Int} {flip : X × A → Log X A → Log X A}
    (cube : SignedCube coords logs sign flip) (d : LogTree X A) (b : Bool) (k : Int)
    (fixed : ∀ l, l ∈ logs → logAnswer l d = b → visitsAll coords d l = true → sign l = k) :
    ((withAnswer d b logs).map sign).sum =
      (((withAnswer d b logs).filter (visitsAll coords d)).length : Int) * k := by
  rw [signed_split sign (visitsAll coords d),signed_short_sum cube d b,Int.add_zero]
  apply int_sum_fixed
  intro l hl
  obtain ⟨⟨mem,ans⟩,full⟩ := (show (l ∈ logs ∧ logAnswer l d = b) ∧
    visitsAll coords d l = true by simpa [withAnswer,and_assoc,and_left_comm,and_comm] using hl)
  exact fixed l mem ans full

theorem cube_answer_agreement {logs : List (Log X A)} {d e : LogTree X A}
    (agree : ∀ l, l ∈ logs → logAnswer l e = logAnswer l d) (b : Bool) :
    withAnswer e b logs = withAnswer d b logs := by
  apply List.filter_congr
  intro l mem
  rw [agree l mem]

theorem cube_exact_length {B : Type} {S : B → Prop} {N : Nat}
    (h : ExactCount S N) (xs : List B) (nd : xs.Nodup)
    (mem : ∀ l, l ∈ xs ↔ S l) : xs.length = N := by
  obtain ⟨ys,ny,my,rfl⟩ := h
  exact Nat.le_antisymm
    (lower_list_le xs ys nd (fun l hl => (my l).mpr ((mem l).mp hl)))
    (lower_list_le ys xs ny (fun l hl => (mem l).mpr ((my l).mp hl)))

theorem signed_at_least {coords : List (X × A)} {logs : List (Log X A)}
    {sign : Log X A → Int} {flip : X × A → Log X A → Log X A}
    (cube : SignedCube coords logs sign flip) {d e : LogTree X A} {b : Bool} {N w : Nat}
    (sum : ((withAnswer d b logs).map sign).sum = (N : Int) * (-1 : Int) ^ w)
    (agree : ∀ l, l ∈ logs → logAnswer l e = logAnswer l d) :
    N ≤ ((withAnswer e b logs).filter (visitsAll coords e)).length := by
  have bound := signed_leaf_bound cube e b
  have hs : ((withAnswer e b logs).map sign).sum = (N : Int) * (-1 : Int) ^ w := by
    rw [cube_answer_agreement agree b,sum]
  simpa [hs,Int.natAbs_mul,Int.natAbs_pow] using bound

def BinaryLog (l : Log X A) := ∀ x a, l x a = none ∨ l x a = some false

def holes (coords : List (X × A)) (l : Log X A) :=
  (coords.filter (fun c => (l c.1 c.2).isNone)).length

def cubeSign (coords : List (X × A)) (l : Log X A) : Int := (-1) ^ holes coords l

theorem cube_count (coords : List (X × A)) (nd : coords.Nodup) (all : ∀ c, c ∈ coords) :
    ExactCount (BinaryLog (X := X) (A := A)) (2 ^ coords.length) := by
  let opts : X × A → List (Option Bool) := fun _ => [none, some false]
  have h := product_count opts (by intro i; simp [opts]) coords nd all
  have num : (coords.map (fun i => (opts i).length)).prod = 2 ^ coords.length := by
    change (coords.map (Function.const (X × A) 2)).prod = 2 ^ coords.length
    rw [List.map_const,List.prod_replicate_nat]
  rw [num] at h
  apply transport h (fun g x a => g (x,a))
  · intro g k _ _ eq
    funext c
    exact congrFun (congrFun eq c.1) c.2
  · intro l
    constructor
    · intro hl
      refine ⟨fun c => l c.1 c.2,?_,rfl⟩
      intro c
      simpa [opts] using hl c.1 c.2
    · rintro ⟨g,hg,rfl⟩ x a
      simpa [opts] using hg (x,a)

theorem cube_toggle_closed (c : X × A) (l : Log X A) (hl : BinaryLog l) :
    BinaryLog (toggleCell c l) := by
  intro x a
  by_cases eq : (x,a) = c
  · rcases hl x a with h|h <;> simp [toggleCell,eq,h,toggleZero]
  · rw [← toggle_cell_local c l x a eq]
    exact hl x a

theorem cube_toggle_neg (coords : List (X × A)) (nd : coords.Nodup)
    (c : X × A) (hc : c ∈ coords) (l : Log X A) (hl : BinaryLog l) :
    cubeSign coords (toggleCell c l) = -cubeSign coords l := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hc
  obtain ⟨_,nt,disj⟩ := List.nodup_append.mp nd
  have ns : c ∉ s := fun hs => disj c hs c (by simp) rfl
  have nt' := (List.nodup_cons.mp nt).1
  have rest (xs : List (X × A)) (miss : c ∉ xs) :
      xs.filter (fun i => (toggleCell c l i.1 i.2).isNone) =
        xs.filter (fun i => (l i.1 i.2).isNone) := by
    apply List.filter_congr
    intro i hi
    rw [← toggle_cell_local c l i.1 i.2 (fun eq => miss (eq ▸ hi))]
  unfold cubeSign holes
  simp only [List.filter_append,rest s ns,List.filter_cons,rest t nt']
  rcases hl c.1 c.2 with h|h <;>
    simp [toggleCell,h,toggleZero,← Nat.add_assoc] <;>
    rw [Int.pow_succ,Int.mul_neg_one]
  rw [Int.neg_neg]

def FullBinary (coords : List (X × A)) (d : LogTree X A) (b : Bool) (l : Log X A) :=
  BinaryLog l ∧ logAnswer l d = b ∧ visitsAll coords d l = true

/- Choosing a list, rather than a canonical order, keeps the construction
   independent of an order or decidable equality on the two index types. -/
noncomputable def cubeLogs (coords : List (X × A)) (nd : coords.Nodup)
    (all : ∀ c, c ∈ coords) : List (Log X A) :=
  Classical.choose (cube_count coords nd all)

theorem cube_logs_spec (coords : List (X × A)) (nd : coords.Nodup) (all : ∀ c, c ∈ coords) :
    (cubeLogs coords nd all).Nodup ∧ (∀ l, l ∈ cubeLogs coords nd all ↔ BinaryLog l) ∧
      (cubeLogs coords nd all).length = 2 ^ coords.length :=
  Classical.choose_spec (cube_count coords nd all)

theorem cube_signed (coords : List (X × A)) (nd : coords.Nodup) (all : ∀ c, c ∈ coords) :
    SignedCube coords (cubeLogs coords nd all) (cubeSign coords) toggleCell := by
  obtain ⟨unique,mem,_⟩ := cube_logs_spec coords nd all
  exact ⟨unique,fun _ _ => by simp [cubeSign,Int.natAbs_pow],
    fun c _ l h => (mem _).mpr (cube_toggle_closed c l ((mem l).mp h)),
    fun c _ l _ => toggle_cell_twice c l,
    fun c hc l h => cube_toggle_neg coords nd c hc l ((mem l).mp h),
    fun c _ l _ => toggle_cell_local c l⟩

theorem cube_full_spec (coords : List (X × A)) (nd : coords.Nodup) (all : ∀ c, c ∈ coords)
    (d : LogTree X A) (b : Bool) :
    let full := (withAnswer d b (cubeLogs coords nd all)).filter (visitsAll coords d)
    full.Nodup ∧ ∀ l, l ∈ full ↔ FullBinary coords d b l := by
  obtain ⟨unique,mem,_⟩ := cube_logs_spec coords nd all
  refine ⟨(unique.sublist List.filter_sublist).sublist List.filter_sublist,?_⟩
  intro l
  simp [withAnswer,mem,FullBinary,and_comm]

/- A common sign on all full inputs of an answer makes the absolute-sum
   bound sharp. No restriction is imposed on the order or number of probes. -/
theorem cube_answer_sum (coords : List (X × A)) (nd : coords.Nodup) (all : ∀ c, c ∈ coords)
    (d : LogTree X A) (b : Bool) (N w : Nat)
    (count : ExactCount (FullBinary coords d b) N)
    (fixed : ∀ l, FullBinary coords d b l → holes coords l = w) :
    ((withAnswer d b (cubeLogs coords nd all)).map (cubeSign coords)).sum =
      (N : Int) * (-1 : Int) ^ w := by
  obtain ⟨unique,mem⟩ := cube_full_spec coords nd all d b
  rw [signed_saturated (cube_signed coords nd all) d b ((-1 : Int) ^ w),
      cube_exact_length count _ unique mem]
  intro l m ans full
  have binary := ((cube_logs_spec coords nd all).2.1 l).mp m
  rw [cubeSign,fixed l ⟨binary,ans,full⟩]

theorem cube_optimal (coords : List (X × A)) (nd : coords.Nodup) (all : ∀ c, c ∈ coords)
    (d : LogTree X A) (b : Bool) (N w : Nat)
    (count : ExactCount (FullBinary coords d b) N)
    (fixed : ∀ l, FullBinary coords d b l → holes coords l = w)
    (e : LogTree X A) (agree : ∀ l, BinaryLog l → logAnswer l e = logAnswer l d) :
    ∃ n, N ≤ n ∧ ExactCount (FullBinary coords e b) n := by
  obtain ⟨unique,mem⟩ := cube_full_spec coords nd all e b
  have sum := cube_answer_sum coords nd all d b N w count fixed
  have bound := signed_at_least (cube_signed coords nd all) (e := e) sum
    (fun l h => agree l (((cube_logs_spec coords nd all).2.1 l).mp h))
  exact ⟨_,bound,_,unique,mem,rfl⟩

end TMI.Value
