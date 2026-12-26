import Verdict

namespace TMI.Value
variable {X A B : Type}

/- A complete input belongs to the adversary's family if each column a has
   a prescribed zero at (ban a, a). A row must have some non-forbidden cell.
   A nonconstant ban suffices, even if its image has just two elements. -/
def AllowedInput (ban : A → X) (t : Table X A) :=
  ∀ x a, t x a = true → x ≠ ban a

def RowDone (ban : A → X) (q : List (X × A)) (x : X) :=
  ∀ a, x ≠ ban a → (x,a) ∈ q

def AgreesAt (q : List (X × A)) (t u : Table X A) :=
  ∀ x a, (x,a) ∈ q → t x a = u x a

/- q includes repeated and forbidden queries. t records positive replies,
   with false elsewhere. A row gets its first 1 at its last fresh free cell. -/
def LastReply (ban : A → X) (q : List (X × A)) (t : Table X A) :=
  AllowedInput ban t ∧ ∀ x, (∃ a, t x a = true) ↔ RowDone ban q x

theorem lower_family (ban : A → X) (t : Table X A) (ok : AllowedInput ban t)
    (x₀ : X) :
    Matters id (fun _ : X => ()) t ↔ ∀ x, ∃ a, t x a = true := by
  constructor
  · intro h x
    obtain ⟨a,ha⟩ := h.1 x
    exact ⟨a, ha x rfl⟩
  · intro h
    constructor
    · intro x
      obtain ⟨a,ha⟩ := h x
      exact ⟨a,fun y eq => (show y = x from eq) ▸ ha⟩
    · intro poor
      obtain ⟨a,ha⟩ := poor x₀
      exact ok (ban a) a (ha (ban a) rfl) rfl

theorem lower_start (ban : A → X) (room : ∀ x, ∃ a, x ≠ ban a) :
    LastReply ban [] (fun _ _ => false) := by
  refine ⟨by simp [AllowedInput], ?_⟩
  intro x
  obtain ⟨a,h⟩ := room x
  simp [RowDone]
  exact ⟨a,h⟩

theorem lower_extend {ban : A → X} {q : List (X × A)} {t : Table X A}
    (live : LastReply ban q t) (x : X) (a : A) :
    ∃ u, LastReply ban ((x,a)::q) u ∧ AgreesAt q t u := by
  classical
  let q' := (x,a)::q
  let u : Table X A := fun y b =>
    decide (t y b = true ∨ (y ≠ ban b ∧ (y,b) ∉ q ∧ (y,b) ∈ q' ∧ RowDone ban q' y))
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro y b h
    rcases of_decide_eq_true h with old | fresh
    · exact live.1 y b old
    · exact fresh.1
  · intro y
    constructor
    · rintro ⟨b,hb⟩
      rcases of_decide_eq_true hb with old | fresh
      · exact fun c hc => List.mem_cons_of_mem _ ((live.2 y).mp ⟨b,old⟩ c hc)
      · exact fresh.2.2.2
    · intro h
      by_cases was : RowDone ban q y
      · obtain ⟨b,hb⟩ := (live.2 y).mpr was
        exact ⟨b,decide_eq_true (Or.inl hb)⟩
      · have missing : ∃ b, y ≠ ban b ∧ (y,b) ∉ q := by
          simpa [RowDone] using was
        obtain ⟨b,allowed,fresh⟩ := missing
        exact ⟨b,decide_eq_true (Or.inr ⟨allowed,fresh,h b allowed,h⟩)⟩
  · intro y b mem
    simp [u,mem]

theorem lower_positive {ban : A → X} {q : List (X × A)} {t : Table X A}
    (live : LastReply ban q t) (x₀ : X) :
    ∃ u, AgreesAt q t u ∧ AllowedInput ban u ∧ Matters id (fun _ : X => ()) u := by
  classical
  let u : Table X A := fun x a => decide (t x a = true ∨ (x ≠ ban a ∧ (x,a) ∉ q))
  have ok : AllowedInput ban u := by
    intro x a h
    rcases of_decide_eq_true h with old | fresh
    · exact live.1 x a old
    · exact fresh.1
  refine ⟨u, ?_, ok, (lower_family ban u ok x₀).mpr ?_⟩
  · intro x a mem
    simp [u,mem]
  · intro x
    by_cases done : RowDone ban q x
    · obtain ⟨a,h⟩ := (live.2 x).mpr done
      exact ⟨a,decide_eq_true (Or.inl h)⟩
    · have missing : ∃ a, x ≠ ban a ∧ (x,a) ∉ q := by
        simpa [RowDone] using done
      obtain ⟨a,h⟩ := missing
      exact ⟨a,decide_eq_true (Or.inr h)⟩

theorem lower_indistinguishable {ban : A → X} {q : List (X × A)} {t : Table X A}
    (live : LastReply ban q t) (x : X) (a : A) (allowed : x ≠ ban a)
    (miss : (x,a) ∉ q) :
    ¬ Matters id (fun _ : X => ()) t ∧
    ∃ u, AgreesAt q t u ∧ AllowedInput ban u ∧ Matters id (fun _ : X => ()) u := by
  refine ⟨?_, lower_positive live x⟩
  intro h
  exact miss ((live.2 x).mp ((lower_family ban t live.1 x).mp h x) a allowed)

theorem lower_list_le (xs ys : List B) (nd : xs.Nodup)
    (sub : ∀ b, b ∈ xs → b ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have mem := sub x (by simp)
    have h := ih (ys.erase x) tail (by
      intro b hb
      have ne : b ≠ x := by rintro rfl; exact fresh hb
      exact (List.mem_erase_of_ne ne).mpr (sub b (by simp [hb])))
    rw [List.length_erase_of_mem mem] at h
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem lower_cell_count (ban : A → X) (xs : List X) (acts : List A)
    (nx : xs.Nodup) (na : acts.Nodup) (allX : ∀ x, x ∈ xs) (allA : ∀ a, a ∈ acts) :
    ExactCount (fun c : X × A => c.1 ≠ ban c.2) ((xs.length - 1) * acts.length) := by
  classical
  let S := fun a (c : X × A) => c.2 = a ∧ c.1 ≠ ban a
  have each (a : A) : ExactCount (S a) (xs.length - 1) := by
    have small : ExactCount (fun x => x ≠ ban a) (xs.length - 1) := by
      exact ⟨xs.erase (ban a),nx.erase _,fun x => by
        simp [nx.mem_erase_iff,allX],List.length_erase_of_mem (allX _)⟩
    apply transport small (fun x => (x,a))
    · intro x y _ _ h
      exact congrArg Prod.fst h
    · rintro ⟨x,b⟩
      change b = a ∧ x ≠ ban a ↔ ∃ z, z ≠ ban a ∧ (z,a) = (x,b)
      constructor
      · rintro ⟨rfl,hx⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨z,hz,h⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨rfl,hz⟩
  have count := disjoint_sum S (fun _ => xs.length - 1) each
    (fun _ _ _ h k => h.1.symm.trans k.1) acts na
  rw [const_sum,Nat.mul_comm] at count
  simpa [S,allA] using count

/- Deterministic adaptive cell-query trees. The two branches may use
   completely different queries. Repeated probes count towards the cost. -/
inductive CellTree (X A : Type) where
  | leaf : Bool → CellTree X A
  | read : X → A → (Bool → CellTree X A) → CellTree X A

def probeAnswer (t : Table X A) : CellTree X A → Bool
  | .leaf b => b
  | .read x a k => probeAnswer t (k (t x a))

def probeCost (t : Table X A) : CellTree X A → Nat
  | .leaf _ => 0
  | .read x a k => 1 + probeCost t (k (t x a))

theorem lower_tree_aux (ban : A → X) (x₀ : X) (size : Nat)
    (count : ExactCount (fun c : X × A => c.1 ≠ ban c.2) size)
    (d : CellTree X A) (q : List (X × A)) (t : Table X A)
    (live : LastReply ban q t)
    (correct : ∀ u, AgreesAt q t u → AllowedInput ban u →
      (probeAnswer u d = true ↔ Matters id (fun _ : X => ()) u)) :
    ∃ u, AgreesAt q t u ∧ AllowedInput ban u ∧ size ≤ q.length + probeCost u d := by
  induction d generalizing q t with
  | leaf b =>
    obtain ⟨u,agree,ok,yes⟩ := lower_positive live x₀
    have same : AgreesAt q t t := fun _ _ _ => rfl
    have h : Matters id (fun _ : X => ()) t :=
      (correct t same live.1).mp ((correct u agree ok).mpr yes)
    refine ⟨t,same,live.1,?_⟩
    obtain ⟨cells,nd,mem,len⟩ := count
    simp only [probeCost, Nat.add_zero, ← len]
    apply lower_list_le _ _ nd
    rintro ⟨x,a⟩ hc
    exact (live.2 x).mp ((lower_family ban t live.1 x₀).mp h x) a ((mem _).mp hc)
  | read x a k ih =>
    obtain ⟨v,next,old⟩ := lower_extend live x a
    have prev (u : Table X A) (same : AgreesAt ((x,a)::q) v u) : AgreesAt q t u :=
      fun y b hy => (old y b hy).trans (same y b (List.mem_cons_of_mem _ hy))
    have step (u : Table X A) (same : AgreesAt ((x,a)::q) v u) (ok : AllowedInput ban u) :
        probeAnswer u (k (v x a)) = true ↔ Matters id (fun _ : X => ()) u := by
      rw [same x a (by simp)]
      exact correct u (prev u same) ok
    obtain ⟨u,same,ok,le⟩ := ih (v x a) _ _ next step
    refine ⟨u,prev u same,ok,?_⟩
    rw [probeCost, ← same x a (by simp)]
    rw [List.length_cons] at le
    omega

/- The lower bound already holds on complete tables, so it also applies
   to any procedure for arbitrary incomplete inputs via its restriction. -/
theorem lower_tree (ban : A → X) (x₀ : X) (room : ∀ x, ∃ a, x ≠ ban a)
    (xs : List X) (acts : List A) (nx : xs.Nodup) (na : acts.Nodup)
    (allX : ∀ x, x ∈ xs) (allA : ∀ a, a ∈ acts) (d : CellTree X A)
    (correct : ∀ u, AllowedInput ban u →
      (probeAnswer u d = true ↔ Matters id (fun _ : X => ()) u)) :
    ∃ u, AllowedInput ban u ∧ (xs.length - 1) * acts.length ≤ probeCost u d := by
  obtain ⟨u,_,ok,le⟩ := lower_tree_aux ban x₀ _
    (lower_cell_count ban xs acts nx na allX allA) d [] _ (lower_start ban room)
    (fun u _ => correct u)
  exact ⟨u,ok,by simpa using le⟩

theorem lower_two_rows (i j : X) (ij : i ≠ j) (a b : A) (ab : a ≠ b)
    (xs : List X) (acts : List A) (nx : xs.Nodup) (na : acts.Nodup)
    (allX : ∀ x, x ∈ xs) (allA : ∀ c, c ∈ acts) (d : CellTree X A)
    (correct : ∀ u, probeAnswer u d = true ↔ Matters id (fun _ : X => ()) u) :
    ∃ u, (xs.length - 1) * acts.length ≤ probeCost u d := by
  classical
  let ban : A → X := fun c => if a = c then j else i
  have room (x : X) : ∃ c, x ≠ ban c := by
    by_cases h : x = i
    · exact ⟨a,by simp [ban,h,ij]⟩
    · exact ⟨b,by simp [ban,ab,h]⟩
  obtain ⟨u,_,le⟩ := lower_tree ban i room xs acts nx na allX allA d (fun u _ => correct u)
  exact ⟨u,le⟩

/- Restrict a ternary log-query tree to the two branches corresponding to
   complete entries. Both its answer and its probe count are preserved. -/
inductive LogTree (X A : Type) where
  | leaf : Bool → LogTree X A
  | read : X → A → (Option Bool → LogTree X A) → LogTree X A

def logAnswer (l : Log X A) : LogTree X A → Bool
  | .leaf b => b
  | .read x a k => logAnswer l (k (l x a))

def logProbes (l : Log X A) : LogTree X A → Nat
  | .leaf _ => 0
  | .read x a k => 1 + logProbes l (k (l x a))

def binaryPart : LogTree X A → CellTree X A
  | .leaf b => .leaf b
  | .read x a k => .read x a (fun b => binaryPart (k (some b)))

def givenTable (t : Table X A) : Log X A := fun x a => some (t x a)

theorem lower_restrict (t : Table X A) (d : LogTree X A) :
    probeAnswer t (binaryPart d) = logAnswer (givenTable t) d ∧
    probeCost t (binaryPart d) = logProbes (givenTable t) d := by
  induction d with
  | leaf b => exact ⟨rfl,rfl⟩
  | read x a k ih =>
    obtain ⟨h,c⟩ := ih (some (t x a))
    exact ⟨h,congrArg (fun n => 1 + n) c⟩

theorem lower_possible (i j : X) (ij : i ≠ j) (a b : A) (ab : a ≠ b)
    (xs : List X) (acts : List A) (nx : xs.Nodup) (na : acts.Nodup)
    (allX : ∀ x, x ∈ xs) (allA : ∀ c, c ∈ acts) (d : LogTree X A)
    (correct : ∀ l, logAnswer l d = true ↔ ∃ t, Fits l t ∧ Matters id (fun _ : X => ()) t) :
    ∃ u, (xs.length - 1) * acts.length ≤ logProbes (givenTable u) d := by
  have full (u : Table X A) :
      probeAnswer u (binaryPart d) = true ↔ Matters id (fun _ : X => ()) u := by
    rw [(lower_restrict u d).1,correct]
    constructor
    · rintro ⟨t,fit,h⟩
      have eq : t = u := by
        funext x c
        exact fit x c _ rfl
      exact eq ▸ h
    · exact fun h => ⟨u,by simp [Fits,givenTable],h⟩
  obtain ⟨u,le⟩ := lower_two_rows i j ij a b ab xs acts nx na allX allA (binaryPart d) full
  exact ⟨u,(lower_restrict u d).2 ▸ le⟩

end TMI.Value
