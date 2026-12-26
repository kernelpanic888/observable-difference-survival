import Lower

namespace TMI.Value
variable {X A B : Type}

/- Cancellation on a finite list, with no counting or measure library. -/
theorem signed_perm_sum {l r : List Int} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem signed_same_sum (f : B → Int) (l r : List B) (nl : l.Nodup) (nr : r.Nodup)
    (same : ∀ b, b ∈ l ↔ b ∈ r) : (l.map f).sum = (r.map f).sum := by
  classical
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => have := same b; simp at this
  | cons b l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nl
    have mem := (same b).mp (by simp)
    rw [signed_perm_sum ((List.perm_cons_erase mem).map f)]
    simp only [List.map_cons,List.sum_cons]
    have eq (a : B) : a ∈ l ↔ a ∈ r.erase b := by
      rw [nr.mem_erase_iff, ← same, List.mem_cons]
      by_cases h : a = b
      · simp [h,fresh]
      · simp [h]
    rw [ih _ tail (nr.erase _) eq]

theorem signed_cancel (xs : List B) (nd : xs.Nodup) (f : B → Int) (p : B → B)
    (hp : ∀ b, b ∈ xs → p b ∈ xs ∧ p (p b) = b ∧ f (p b) = -f b) :
    (xs.map f).sum = 0 := by
  have nm : (xs.map p).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {b c} hb hc ne eq => ne
      (((hp b hb).2.1.symm.trans (congrArg p eq)).trans (hp c hc).2.1)) nd
  have same (b : B) : b ∈ xs ↔ b ∈ xs.map p := by
    rw [List.mem_map]
    constructor
    · intro h
      exact ⟨p b,(hp b h).1,(hp b h).2.1⟩
    · rintro ⟨c,h,rfl⟩
      exact (hp c h).1
  have eq := signed_same_sum f xs _ nd nm same
  have neg (ys : List B) : (ys.map (fun b => -f b)).sum = -(ys.map f).sum := by
    induction ys with
    | nil => rfl
    | cons b ys ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  have eq' : (xs.map p).map f = xs.map (fun b => -f b) := by
    rw [List.map_map]
    exact List.map_congr_left (fun b h => (hp b h).2.2)
  rw [eq',neg] at eq
  omega

theorem signed_split (f : B → Int) (covered : B → Bool) (xs : List B) :
    (xs.map f).sum = ((xs.filter covered).map f).sum +
      ((xs.filter fun b => !covered b).map f).sum := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases h : covered b <;> simp [h,ih] <;> omega

theorem signed_abs_bound (f : B → Int) (xs : List B)
    (unit : ∀ b, b ∈ xs → (f b).natAbs = 1) : (xs.map f).sum.natAbs ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have bound := ih (fun c h => unit c (List.mem_cons_of_mem _ h))
    have head := unit b (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)

/- Repeated probes remain in the trace. Coverage asks for membership of every
   coordinate, not merely a bound on the number of probes. -/
def logTrace (l : Log X A) : LogTree X A → List (X × A)
  | .leaf _ => []
  | .read x a k => (x,a) :: logTrace l (k (l x a))

theorem signed_same_path (l u : Log X A) (d : LogTree X A)
    (agree : ∀ x a, (x,a) ∈ logTrace l d → l x a = u x a) :
    logTrace u d = logTrace l d ∧ logAnswer u d = logAnswer l d := by
  induction d with
  | leaf => exact ⟨rfl,rfl⟩
  | read x a k ih =>
    have h := agree x a (by simp [logTrace])
    have rest := ih (l x a) (fun y b m => agree y b (List.mem_cons_of_mem _ m))
    simp only [logTrace,logAnswer,← h,rest.1,rest.2,and_self]

noncomputable def visitsAll (coords : List (X × A)) (d : LogTree X A) (l : Log X A) : Bool := by
  classical
  exact decide (∀ c, c ∈ coords → c ∈ logTrace l d)

/- Select an unvisited coordinate using only the trace, so the partner
   follows exactly the same path and makes the same selection. -/
noncomputable def missedCell (coords trace : List (X × A)) : Option (X × A) := by
  classical
  exact if h : ∃ c ∈ coords, c ∉ trace then some (Classical.choose h) else none

def partnerBy (flip : X × A → Log X A → Log X A)
    (l : Log X A) : Option (X × A) → Log X A
  | none => l
  | some c => flip c l

theorem signed_missed (coords : List (X × A)) (d : LogTree X A) (l : Log X A)
    (h : visitsAll coords d l = false) :
    ∃ c ∈ coords, c ∉ logTrace l d ∧ missedCell coords (logTrace l d) = some c := by
  classical
  have miss : ∃ c ∈ coords, c ∉ logTrace l d := by
    simpa [visitsAll] using h
  exact ⟨_,(Classical.choose_spec miss).1,(Classical.choose_spec miss).2,
         by simp [missedCell,miss]⟩

/- A finite signed subcube. Only the local action of the coordinate flips
   is needed. The list enumeration and signs are supplied by the caller. -/
structure SignedCube (coords : List (X × A)) (logs : List (Log X A))
    (sign : Log X A → Int) (flip : X × A → Log X A → Log X A) : Prop where
  unique : logs.Nodup
  unit : ∀ l, l ∈ logs → (sign l).natAbs = 1
  closed : ∀ c, c ∈ coords → ∀ l, l ∈ logs → flip c l ∈ logs
  invol : ∀ c, c ∈ coords → ∀ l, l ∈ logs → flip c (flip c l) = l
  neg : ∀ c, c ∈ coords → ∀ l, l ∈ logs → sign (flip c l) = -sign l
  localFlip : ∀ c, c ∈ coords → ∀ l, l ∈ logs →
    ∀ x a, (x,a) ≠ c → l x a = flip c l x a

def withAnswer (d : LogTree X A) (answer : Bool) (logs : List (Log X A)) :=
  logs.filter (fun l => logAnswer l d == answer)

theorem signed_short_sum {coords : List (X × A)} {logs : List (Log X A)}
    {sign : Log X A → Int} {flip : X × A → Log X A → Log X A}
    (cube : SignedCube coords logs sign flip) (d : LogTree X A) (answer : Bool) :
    (((withAnswer d answer logs).filter (fun l => !(visitsAll coords d l))).map sign).sum = 0 := by
  let short := (withAnswer d answer logs).filter (fun l => !(visitsAll coords d l))
  let p := fun l => partnerBy flip l (missedCell coords (logTrace l d))
  have nd : short.Nodup := (cube.unique.sublist List.filter_sublist).sublist List.filter_sublist
  have mem (l) : l ∈ short ↔ (l ∈ logs ∧ logAnswer l d = answer) ∧ visitsAll coords d l = false := by
    simp [short,withAnswer,and_assoc,and_left_comm,and_comm]
  apply signed_cancel short nd sign p
  intro l hl
  obtain ⟨⟨hlog,hans⟩,hshort⟩ := (mem l).mp hl
  obtain ⟨c,hc,miss,pick⟩ := signed_missed coords d l hshort
  have path := signed_same_path l (flip c l) d (by
    intro x a hit
    exact cube.localFlip c hc l hlog x a (fun eq => miss (eq ▸ hit)))
  have eq : p l = flip c l := by simp [p,pick,partnerBy]
  rw [eq]
  refine ⟨(mem _).mpr ⟨⟨cube.closed c hc l hlog,path.2.trans hans⟩,?_⟩,?_,cube.neg c hc l hlog⟩
  · simp [visitsAll] at hshort ⊢
    rw [path.1]
    exact hshort
  · simp only [p,path.1,pick,partnerBy,cube.invol c hc l hlog]

/- For either answer, the absolute signed sum lower-bounds the number
   of inputs with that answer whose path visits every designated cell. -/
theorem signed_leaf_bound {coords : List (X × A)} {logs : List (Log X A)}
    {sign : Log X A → Int} {flip : X × A → Log X A → Log X A}
    (cube : SignedCube coords logs sign flip) (d : LogTree X A) (answer : Bool) :
    ((withAnswer d answer logs).map sign).sum.natAbs ≤
      ((withAnswer d answer logs).filter (visitsAll coords d)).length := by
  rw [signed_split sign (visitsAll coords d),signed_short_sum cube d answer,Int.add_zero]
  apply signed_abs_bound
  intro l h
  exact cube.unit l (List.mem_filter.mp (List.mem_filter.mp h).1).1

theorem signed_trace_length (l : Log X A) (d : LogTree X A) :
    (logTrace l d).length = logProbes l d := by
  induction d with
  | leaf => rfl
  | read x a k ih => simp [logTrace,logProbes,ih,Nat.add_comm]

theorem signed_full_cost (coords : List (X × A)) (nd : coords.Nodup)
    (d : LogTree X A) (l : Log X A) (full : visitsAll coords d l = true) :
    coords.length ≤ logProbes l d := by
  rw [← signed_trace_length]
  simp [visitsAll] at full
  exact lower_list_le _ _ nd (fun ⟨x,a⟩ => full x a)

theorem signed_balance {coords : List (X × A)} {logs : List (Log X A)}
    {sign : Log X A → Int} {flip : X × A → Log X A → Log X A}
    (cube : SignedCube coords logs sign flip) (c : X × A) (hc : c ∈ coords) (d : LogTree X A) :
    ((withAnswer d true logs).map sign).sum = -((withAnswer d false logs).map sign).sum := by
  have zero := signed_cancel logs cube.unique sign (flip c) (fun l h =>
    ⟨cube.closed c hc l h,cube.invol c hc l h,cube.neg c hc l h⟩)
  rw [signed_split sign (fun l => logAnswer l d)] at zero
  simp [withAnswer]
  omega

end TMI.Value
