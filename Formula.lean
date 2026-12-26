import Counting
namespace TMI.Value
variable {X A O P : Type} [Inhabited A]
def Sublog (k l : Log X A) := ∀ x a b, k x a = some b → l x a = some b
def Minimal (r : X → O) (p : X → P) (l : Log X A) :=
  Certified r p l ∧ ∀ k, Sublog k l → Certified r p k → k = l

def Valid (r : X → O) (p : X → P) (f : O → A) (d : P) (g : A → X) :=
  ∀ a, p (g a) = d ∧ f (r (g a)) ≠ a

variable [DecidableEq X] [DecidableEq A]
def encode (r : X → O) (f : O → A) (g : A → X) : Log X A :=
  fun x a => if f (r x) = a then some true else if g a = x then some false else none

variable {r : X → O} {p : X → P} {f f' : O → A} {d d' : P} {g g' : A → X}

omit [Inhabited A] in
theorem decode (v : Valid r p f d g) (x : X) (a : A) :
    (encode r f g x a = some true ↔ f (r x) = a) ∧
    (encode r f g x a = some false ↔ g a = x) := by
  have := (v a).2
  unfold encode
  grind

omit [Inhabited A] [DecidableEq X] [DecidableEq A] in
theorem witness_valid {l : Log X A} {z : X} (w : Witness r p l f z g) :
    Valid r p f (p z) g := by
  intro a
  refine ⟨(w.2 a).1,?_⟩
  intro e
  have h := w.1 (g a)
  rw [e,(w.2 a).2] at h
  contradiction

omit [Inhabited A] in
theorem smaller {l : Log X A} {z : X} (w : Witness r p l f z g) :
    Sublog (encode r f g) l := by
  intro x a b h
  cases b with
  | true => rw [← (decode (witness_valid w) x a).1.mp h]; exact w.1 _
  | false => rw [← (decode (witness_valid w) x a).2.mp h]; exact (w.2 a).2

theorem encoded_cert (v : Valid r p f d g) : Certified r p (encode r f g) := by
  apply (witness_iff ..).mpr
  exact ⟨f,g default,g,fun x => (decode v x _).1.mpr rfl,fun a =>
    ⟨(v a).1.trans (v default).1.symm,(decode v _ a).2.mpr rfl⟩⟩

theorem unique_code (sur : ∀ i, ∃ x, r x = i)
    (v : Valid r p f d g) (v' : Valid r p f' d' g')
    (sub : Sublog (encode r f' g') (encode r f g)) :
    f = f' ∧ d = d' ∧ g = g' := by
  have hg : g = g' := by
    funext a
    exact (decode v _ a).2.mp (sub _ _ _ ((decode v' _ a).2.mpr rfl))
  subst g'
  refine ⟨?_,(v default).1.symm.trans (v' default).1,rfl⟩
  funext i
  obtain ⟨x,rfl⟩ := sur i
  exact (decode v x _).1.mp (sub _ _ _ ((decode v' x _).1.mpr rfl))

theorem minimal_iff (sur : ∀ i, ∃ x, r x = i) (l : Log X A) :
    Minimal r p l ↔ ∃ f d g, Valid r p f d g ∧ encode r f g = l := by
  constructor
  · rintro ⟨c,m⟩
    obtain ⟨f,z,g,w⟩ := (witness_iff ..).mp c
    exact ⟨f,p z,g,witness_valid w,m _ (smaller w) (encoded_cert (witness_valid w))⟩
  · rintro ⟨f,d,g,v,rfl⟩
    refine ⟨encoded_cert v,?_⟩
    intro k sub ck
    obtain ⟨f',z,g',w⟩ := (witness_iff ..).mp ck
    have low := smaller w
    obtain ⟨rfl,_,rfl⟩ := unique_code sur v (witness_valid w)
      (fun x a b h => sub x a b (low x a b h))
    funext x a
    have u := sub x a
    have t := low x a
    cases h : k x a <;> cases e : encode r f g x a <;> grind
end TMI.Value

namespace TMI.Value
variable {X A O P : Type} [Inhabited X] [Inhabited A] [DecidableEq X] [DecidableEq A] [DecidableEq P]
def options (xs : List X) (r : X → O) (p : X → P) (f : O → A) (d : P) (a : A) :=
  xs.filter fun x => decide (p x = d ∧ f (r x) ≠ a)

def total (xs : List X) (actions : List A) (fs : List (O → A)) (ds : List P)
    (r : X → O) (p : X → P) :=
  (fs.map fun f => (ds.map fun d =>
    (actions.map fun a => (options xs r p f d a).length).prod).sum).sum

theorem count_formula (r : X → O) (p : X → P) (sur : ∀ i, ∃ x, r x = i)
    (xs : List X) (actions : List A) (fs : List (O → A)) (ds : List P)
    (nx : xs.Nodup) (na : actions.Nodup) (nf : fs.Nodup) (nd : ds.Nodup)
    (ax : ∀ x, x ∈ xs) (aa : ∀ a, a ∈ actions) (af : ∀ f, f ∈ fs) (ad : ∀ d, d ∈ ds) :
    ExactCount (Minimal (A := A) r p) (total xs actions fs ds r p) := by
  let S := fun (f : O → A) (d : P) (l : Log X A) => ∃ g, Valid r p f d g ∧ encode r f g = l
  let n := fun f d => (actions.map fun a => (options xs r p f d a).length).prod
  have one : ∀ f d, ExactCount (S f d) (n f d) := by
    intro f d
    have pr := product_count (options xs r p f d)
      (fun a => List.Pairwise.filter _ nx) actions na aa
    have eq : (fun g : A → X => ∀ a, g a ∈ options xs r p f d a) = Valid r p f d := by
      funext g
      simp [options,ax,Valid]
    rw [eq] at pr
    apply transport pr (encode r f) _ (fun _ => Iff.rfl)
    intro g g' v v' e
    exact (unique_code sur v v' (by rw [e]; exact fun _ _ _ h => h)).2.2
  have block : ∀ f, ExactCount (fun l => ∃ d ∈ ds, S f d l) (ds.map (n f)).sum := by
    intro f
    apply disjoint_sum _ _ (one f) _ _ nd
    rintro d d' _ ⟨g,v,rfl⟩ ⟨g',v',e⟩
    exact (unique_code sur v v' (by rw [e]; exact fun _ _ _ h => h)).2.1
  have eq : Minimal r p = (fun l => ∃ f ∈ fs, ∃ d ∈ ds, S f d l) := by
    funext l
    simp only [minimal_iff sur,af,ad,true_and,S]
  rw [eq]
  apply disjoint_sum _ _ block _ _ nf
  rintro f f' _ ⟨d,_,g,v,rfl⟩ ⟨d',_,g',v',e⟩
  exact (unique_code sur v v' (by rw [e]; exact fun _ _ _ h => h)).1
end TMI.Value
