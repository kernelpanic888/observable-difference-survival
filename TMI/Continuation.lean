import TMI.SelfDistinction

/-! OD-02.3. Repeated resource balance against every finite sequence of contexts.
A controller knows the entire past and reserve, but only the current observation.
Income is usable in the same round. Zero is absorbing. -/
namespace TMI.Continuation
open TMI.LateConcept
variable {X O A P R : Type}

abbrev Policy (X O A : Type) := List X → Nat → O → A

def step (e income cost : Nat) := if e = 0 then 0 else e + income - cost

def run (obs : X → O) (income : X → A → Nat) (cost : Nat) (π : Policy X O A)
    (past : List X) (e : Nat) : List X → Nat
  | [] => e
  | x :: xs => run obs income cost π (x :: past)
      (step e (income x (π past e (obs x))) cost) xs

def Continues (obs : X → O) (income : X → A → Nat) (cost e : Nat) :=
  ∃ π : Policy X O A, ∀ xs, 0 < run obs income cost π [] e xs

def Covers (obs : X → O) (income : X → A → Nat) (cost : Nat) :=
  ∀ o, ∃ a, ∀ x, obs x = o → cost ≤ income x a

def Pays (obs : X → O) (income : X → A → Nat) (cost : Nat) (f : O → A) :=
  ∀ x, cost ≤ income x (f (obs x))

theorem covers_iff (obs : X → O) (income : X → A → Nat) (cost : Nat) :
    Covers obs income cost ↔ ∃ f, Pays obs income cost f := by
  constructor
  · intro h
    exact ⟨fun o => Classical.choose (h o),fun x => Classical.choose_spec (h (obs x)) x rfl⟩
  · rintro ⟨f,h⟩ o
    exact ⟨f o,fun x e => e ▸ h x⟩

theorem absorbing (obs : X → O) (income : X → A → Nat) (cost : Nat)
    (π : Policy X O A) (past xs : List X) : run obs income cost π past 0 xs = 0 := by
  induction xs generalizing past with
  | nil => rfl
  | cons x xs ih => simp only [run,step,if_true]; exact ih _

theorem preserves {obs : X → O} {income : X → A → Nat} {cost : Nat} {f : O → A}
    (h : Pays obs income cost f) (past xs : List X) (e : Nat) :
    e ≤ run obs income cost (fun _ _ => f) past e xs := by
  induction xs generalizing past e with
  | nil => exact Nat.le_refl e
  | cons x xs ih =>
    rw [run]
    apply Nat.le_trans _ (ih _ _)
    have := h x
    simp only [step]; split <;> omega

/-- At each step even a fresh action table must lose somewhere. -/
theorem defeats {obs : X → O} {income : X → A → Nat} {cost : Nat}
    (bad : ¬ Covers obs income cost) (π : Policy X O A) (past : List X) (e : Nat) :
    ∃ xs, xs.length ≤ e ∧ run obs income cost π past e xs = 0 := by
  induction e using Nat.strongRecOn generalizing past with
  | ind e ih =>
    by_cases zero : e = 0
    · exact ⟨[],Nat.zero_le _,zero⟩
    have loss : ∃ x, income x (π past e (obs x)) < cost := by
      apply Classical.byContradiction
      intro none
      apply bad
      apply (covers_iff _ _ _).mpr
      exact ⟨π past e,fun x => Nat.le_of_not_gt (fun h => none ⟨x,h⟩)⟩
    obtain ⟨x,hx⟩ := loss
    let next := step e (income x (π past e (obs x))) cost
    have lt : next < e := by unfold next step; split <;> omega
    obtain ⟨xs,hl,h⟩ := ih next lt (x::past)
    exact ⟨x::xs,by rw [List.length_cons]; omega,h⟩

theorem continuation_iff (obs : X → O) (income : X → A → Nat) (cost e : Nat) :
    Continues obs income cost e ↔ 0 < e ∧ Covers obs income cost := by
  constructor
  · rintro ⟨π,h⟩
    refine ⟨h [],?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨xs,_,stop⟩ := defeats bad π [] e
    have := h xs
    omega
  · rintro ⟨pos,ok⟩
    obtain ⟨f,hf⟩ := (covers_iff _ _ _).mp ok
    exact ⟨fun _ _ => f,fun xs => Nat.lt_of_lt_of_le pos (preserves hf [] xs e)⟩

def Need (old : X → P) (trace : X → R) (income : X → A → Nat) (base fee e : Nat) :=
  ¬ Continues old income base e ∧
  Continues (fun x => (old x,trace x)) income (base+fee) e

theorem need_iff (old : X → P) (trace : X → R) (income : X → A → Nat)
    (base fee e : Nat) : Need old trace income base fee e ↔
      0 < e ∧ ¬ Covers old income base ∧
      Covers (fun x => (old x,trace x)) income (base+fee) := by
  rw [Need,continuation_iff,continuation_iff]
  exact ⟨fun h => ⟨h.2.1,fun c => h.1 ⟨h.2.1,c⟩,h.2.2⟩,
    fun h => ⟨fun c => h.2.1 c.2,h.1,h.2.2⟩⟩

/-- Every sufficient current observation must distinguish some formerly merged pair. -/
theorem forced [Inhabited A] {old : X → P} {income : X → A → Nat} {base fee e : Nat}
    (bad : ¬ Continues old income base e) {obs : X → O}
    (good : Continues obs income (base+fee) e) : Reserve old obs := by
  obtain ⟨pos,h⟩ := (continuation_iff _ _ _ _).mp good
  obtain ⟨f,hf⟩ := (covers_iff _ _ _).mp h
  apply Classical.byContradiction
  intro none
  apply bad
  apply (continuation_iff _ _ _ _).mpr
  refine ⟨pos,?_⟩
  intro p
  by_cases hit : ∃ x, old x = p
  · obtain ⟨x,rfl⟩ := hit
    refine ⟨f (obs x),?_⟩
    intro y eq
    have same : obs x = obs y := Classical.byContradiction (fun ne => none ⟨x,y,eq.symm,ne⟩)
    rw [same]
    exact Nat.le_trans (Nat.le_add_right _ _) (hf y)
  · exact ⟨default,fun x eq => False.elim (hit ⟨x,eq⟩)⟩
end TMI.Continuation
