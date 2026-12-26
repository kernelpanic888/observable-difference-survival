import Verdict

/-!
A direct test for existential loss of the guarantee. No enumeration of functions.
The first layer works with arbitrary labels and sets of actions. An empty
intersection over fixed labels is interpreted relative to the action universe.
-/
namespace TMI.Value
variable {X A O P : Type}

def HasTwo {α : Type} (s : α → Prop) : Prop :=
  ∃ x y, s x ∧ s y ∧ x ≠ y

def FreeAt (D : O → Prop) (K : O → A → Prop) (u : O) : Prop :=
  D u ∧ ¬ ∃ a, K u a

def Shared (D : O → Prop) (K : O → A → Prop) (a : A) : Prop :=
  ∀ u, D u → (∃ b, K u b) → K u a

def Options (D : O → Prop) (K B : O → A → Prop) (a : A) : Prop :=
  ∃ u, FreeAt D K u ∧ B u a

def LocalGap (D : O → Prop) (K B : O → A → Prop) : Prop :=
  (¬ ∃ a, Shared D K a) ∨
  (∃ a, Options D K B a ∧ ¬ Shared D K a) ∨
  (HasTwo (FreeAt D K) ∧ HasTwo (Options D K B))

def CanChoose (B : O → A → Prop) : Prop := ∀ u, ∃ a, B u a

def Admissible (K B S : O → A → Prop) : Prop :=
  (∀ u a, K u a → S u a) ∧ (∀ u a, S u a → B u a) ∧ CanChoose S

def LostAt (D : O → Prop) (S : O → A → Prop) : Prop :=
  ¬ ∃ a, ∀ u, D u → S u a

variable {K B S : O → A → Prop} {D : O → Prop}

-- Necessity. A free label supplies an anchor a. If any other free label
-- cannot use a in S, we have two distinct labels and two distinct options.
theorem gap_necessary (h : Admissible K B S) (bad : LostAt D S) :
    LocalGap D K B := by
  classical
  by_cases noI : ¬ ∃ a, Shared D K a
  · exact Or.inl noI
  obtain ⟨i,hi⟩ := Classical.byContradiction noI
  by_cases hf : ∃ u, FreeAt D K u
  · obtain ⟨u,hu⟩ := hf
    obtain ⟨a,ha⟩ := h.2.2 u
    have opt : Options D K B a := ⟨u,hu,h.2.1 u a ha⟩
    by_cases inside : Shared D K a
    · by_cases miss : ∃ v, FreeAt D K v ∧ ¬ S v a
      · obtain ⟨v,hv,hn⟩ := miss
        obtain ⟨b,hb⟩ := h.2.2 v
        have uv : u ≠ v := fun eq => hn (eq ▸ ha)
        have ab : a ≠ b := fun eq => hn (eq.symm ▸ hb)
        exact Or.inr (Or.inr ⟨⟨u,v,hu,hv,uv⟩,⟨a,b,opt,⟨v,hv,h.2.1 v b hb⟩,ab⟩⟩)
      · exfalso
        refine bad ⟨a,?_⟩
        intro v hv
        by_cases f : ∃ b, K v b
        · exact h.1 v a (inside v hv f)
        · exact Classical.byContradiction fun hn => miss ⟨v,⟨hv,f⟩,hn⟩
    · exact Or.inr (Or.inl ⟨a,opt,inside⟩)
  · exfalso
    refine bad ⟨i,?_⟩
    intro v hv
    have f : ∃ b, K v b := Classical.byContradiction fun hn => hf ⟨v,hv,hn⟩
    exact h.1 v i (hi v hv f)

-- Even if both distinct options came from one label, put one of them
-- opposite an arbitrary allowed action of another free label.
theorem split_options (vi : CanChoose B) (two : HasTwo (FreeAt D K))
    (many : HasTwo (Options D K B)) :
    ∃ u v a b, FreeAt D K u ∧ FreeAt D K v ∧ u ≠ v ∧ B u a ∧ B v b ∧ a ≠ b := by
  classical
  obtain ⟨a,b,⟨u,hu,ua⟩,⟨v,hv,vb⟩,ab⟩ := many
  by_cases uv : u = v
  · subst v
    obtain ⟨i,j,hi,hj,ij⟩ := two
    have extra : ∃ w, FreeAt D K w ∧ u ≠ w := by
      by_cases ui : u = i
      · exact ⟨j,hj,ui.symm ▸ ij⟩
      · exact ⟨i,hi,ui⟩
    obtain ⟨w,hw,uw⟩ := extra
    obtain ⟨c,wc⟩ := vi w
    by_cases ac : a = c
    · subst c
      exact ⟨u,w,b,a,hu,hw,uw,vb,wc,Ne.symm ab⟩
    · exact ⟨u,w,a,c,hu,hw,uw,ua,wc,ac⟩
  · exact ⟨u,v,a,b,hu,hv,uv,ua,vb,ab⟩

def Shrink (K : O → A → Prop) (f : O → A) (u : O) (a : A) : Prop :=
  K u a ∨ ((¬ ∃ b, K u b) ∧ f u = a)

theorem shrink_admissible (sub : ∀ u a, K u a → B u a)
    {f : O → A} (ok : ∀ u, B u (f u)) : Admissible K B (Shrink K f) := by
  classical
  refine ⟨fun _ _ h => .inl h,?_,?_⟩
  · intro u a h
    rcases h with k | ⟨_,rfl⟩
    · exact sub u a k
    · exact ok u
  · intro u
    by_cases h : ∃ b, K u b
    · obtain ⟨b,hb⟩ := h
      exact ⟨b,.inl hb⟩
    · exact ⟨f u,.inr ⟨h,rfl⟩⟩

theorem shrink_shared {f : O → A} {a : A} (ha : ∀ u, D u → Shrink K f u a) :
    Shared D K a := by
  intro u hu h
  exact (ha u hu).resolve_right (fun k => k.1 h)

theorem shrink_choice {f : O → A} {a : A} (ha : ∀ u, D u → Shrink K f u a)
    {u : O} (hu : FreeAt D K u) : f u = a :=
  ((ha u hu.1).resolve_left (fun k => hu.2 ⟨a,k⟩)).2

theorem gap_sufficient (sub : ∀ u a, K u a → B u a) (vi : CanChoose B)
    (gap : LocalGap D K B) : ∃ S, Admissible K B S ∧ LostAt D S := by
  classical
  let f := fun u => Classical.choose (vi u)
  have ok : ∀ u, B u (f u) := fun u => Classical.choose_spec (vi u)
  rcases gap with empty | ⟨a,⟨u,hu,ua⟩,out⟩ | ⟨two,many⟩
  · refine ⟨_,shrink_admissible sub ok,?_⟩
    rintro ⟨a,ha⟩
    exact empty ⟨a,shrink_shared ha⟩
  · let g := fun w => if w = u then a else f w
    have hg : ∀ w, B w (g w) := by
      intro w
      by_cases e : w = u
      · subst w; simpa [g] using ua
      · simpa [g,e] using ok w
    refine ⟨_,shrink_admissible sub hg,?_⟩
    rintro ⟨c,hc⟩
    have eq : a = c := by simpa [g] using shrink_choice hc hu
    exact out (eq.symm ▸ shrink_shared hc)
  · obtain ⟨u,v,a,b,hu,hv,uv,ua,vb,ab⟩ := split_options vi two many
    let g := fun w => if w = u then a else if w = v then b else f w
    have hg : ∀ w, B w (g w) := by
      intro w
      by_cases e : w = u
      · subst w; simpa [g] using ua
      by_cases d : w = v
      · subst w; simpa [g,e] using vb
      · simpa [g,e,d] using ok w
    refine ⟨_,shrink_admissible sub hg,?_⟩
    rintro ⟨c,hc⟩
    have ac : a = c := by simpa [g] using shrink_choice hc hu
    have bc : b = c := by simpa [g,Ne.symm uv] using shrink_choice hc hv
    exact ab (ac.trans bc.symm)

theorem local_gap_iff (sub : ∀ u a, K u a → B u a) :
    (∃ S, Admissible K B S ∧ LostAt D S) ↔ CanChoose B ∧ LocalGap D K B := by
  constructor
  · rintro ⟨S,h,loss⟩
    refine ⟨?_,gap_necessary h loss⟩
    intro u
    obtain ⟨a,ha⟩ := h.2.2 u
    exact ⟨a,h.2.1 u a ha⟩
  · exact fun h => gap_sufficient sub h.1 h.2

end TMI.Value
