import Channels
namespace TMI.Value
variable {X A O P : Type}

def Witness (r : X → O) (p : X → P) (l : Log X A)
    (f : O → A) (z : X) (g : A → X) :=
  (∀ x, l x (f (r x)) = some true) ∧
  ∀ a, p (g a) = p z ∧ l (g a) a = some false

theorem witness_iff [Inhabited A] (r : X → O) (p : X → P) (l : Log X A) :
    Certified r p l ↔ ∃ f z g, Witness r p l f z g := by
  classical
  rw [certificate_iff,obstruction]
  constructor
  · rintro ⟨pos,z,neg⟩
    have rows : ∀ u, ∃ a, ∀ x, r x = u → l x a = some true := by
      intro u
      by_cases h : ∃ x, r x = u
      · obtain ⟨x,rfl⟩ := h
        obtain ⟨a,ha⟩ := pos x
        refine ⟨a,?_⟩
        intro y hy
        specialize ha y hy
        cases e : l y a <;> simp [fill,e] at ha ⊢
        exact ha
      · exact ⟨default,fun x hx => False.elim (h ⟨x,hx⟩)⟩
    refine ⟨fun u => Classical.choose (rows u),z,fun a => Classical.choose (neg a),
      fun x => Classical.choose_spec (rows (r x)) x rfl,?_⟩
    intro a
    obtain ⟨hp,hf⟩ := Classical.choose_spec (neg a)
    refine ⟨hp,?_⟩
    have aux (v : Option Bool) : v.getD true = false → v = some false := by
      cases v <;> simp
    exact aux _ hf
  · rintro ⟨f,z,g,h,k⟩
    constructor
    · intro x
      refine ⟨f (r x),?_⟩
      intro y hy
      rw [← hy]
      simp [fill,h y]
    · exact ⟨z,fun a => ⟨g a,(k a).1,by simp [fill,(k a).2]⟩⟩

def cell (r : X → O) (f : O → A) (g : A → X) : Sum X A → X × A
  | .inl x => (x,f (r x))
  | .inr a => (g a,a)

theorem distinct_cells {r : X → O} {p : X → P} {l : Log X A}
    {f : O → A} {z : X} {g : A → X} (w : Witness r p l f z g) :
    ∀ i j, cell r f g i = cell r f g j → i = j := by
  have disjoint (x : X) (a : A) : (x,f (r x)) ≠ (g a,a) := by
    intro h
    have eq := congrArg (fun t : X × A => l t.1 t.2) h
    simp [w.1 x,(w.2 a).2] at eq
  intro i j
  cases i with
  | inl x =>
    cases j with
    | inl y => simp [cell] <;> grind
    | inr a => exact fun h => False.elim (disjoint x a h)
  | inr a =>
    cases j with
    | inl x => exact fun h => False.elim (disjoint x a h.symm)
    | inr b => simp [cell] <;> grind

theorem keep_witness [Inhabited A] {r : X → O} {p : X → P} {l k : Log X A}
    {f : O → A} {z : X} {g : A → X} (w : Witness r p l f z g)
    (same : ∀ i, k (cell r f g i).1 (cell r f g i).2 =
      l (cell r f g i).1 (cell r f g i).2) : Certified r p k := by
  exact (witness_iff ..).mpr ⟨f,z,g,fun x => (same (.inl x)).trans (w.1 x),
    fun a => ⟨(w.2 a).1,(same (.inr a)).trans (w.2 a).2⟩⟩
end TMI.Value
