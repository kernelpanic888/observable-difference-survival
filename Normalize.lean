import Relabel
namespace TMI.Value
variable {X A : Type}

/- Act independently on the letters indexed by rows. Leaving a possible
   unmatched word suffix untouched makes this a total involution. -/
def renameWord (f : X → A → A) : List X → List A → List A
  | [], w => w
  | _::_, [] => []
  | x::xs, a::w => f x a :: renameWord f xs w

theorem rename_word_length (f : X → A → A) (xs : List X) (w : List A) :
    (renameWord f xs w).length = w.length := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => cases w <;> simp [renameWord,ih]

theorem rename_word_twice (f : X → A → A) (hf : Invol f) (xs : List X) (w : List A) :
    renameWord f xs (renameWord f xs w) = w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => cases w <;> simp [renameWord,hf x,ih]

theorem rename_word_congr (f g : X → A → A) (xs : List X) (w : List A)
    (eq : ∀ x ∈ xs, f x = g x) :
    renameWord f xs w = renameWord g xs w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      rw [renameWord,renameWord,eq x (by simp),ih w (fun y hy => eq y (by simp [hy]))]

noncomputable def exchangeLetters (a b c : A) : A := by
  classical
  exact if c = a then b else if c = b then a else c

theorem exchange_letters_twice (a b c : A) :
    exchangeLetters a b (exchangeLetters a b c) = c := by
  by_cases e : a = b
  · subst b
    by_cases h : c = a <;> simp [exchangeLetters,h]
  · by_cases h : c = a
    · simp [exchangeLetters,h,Ne.symm e]
    · by_cases k : c = b <;> simp [exchangeLetters,h,k,Ne.symm e]

/- Put the chosen word's letter last in each row. Distinct rows can use
   different transpositions without changing the permutation on the tail. -/
theorem normalize_marked (xs : List X) (nd : xs.Nodup) (last : A) (w : List A)
    (len : w.length = xs.length) :
    ∃ f : X → A → A, Invol f ∧ renameWord f xs w = List.replicate xs.length last := by
  classical
  induction xs generalizing w with
  | nil =>
    have : w = [] := List.length_eq_zero_iff.mp len
    exact ⟨fun _ a => a,fun _ _ => rfl,by simp [this,renameWord]⟩
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases w with
    | nil => simp at len
    | cons a w =>
      obtain ⟨g,hg,marked⟩ := ih tail w (by simpa using len)
      let f : X → A → A := fun y => if y = x then exchangeLetters a last else g y
      have agree (y : X) (hy : y ∈ xs) : f y = g y := by
        have ne : y ≠ x := fun e => fresh (e ▸ hy)
        simp [f,ne]
      refine ⟨f,?_,?_⟩
      · intro y b
        by_cases e : y = x
        · simp [f,e,exchange_letters_twice]
        · simp [f,e,hg y]
      · rw [renameWord,rename_word_congr f g xs w agree,marked,List.length_cons,List.replicate_succ]
        simp [f,exchangeLetters]

theorem rename_word_single (f : X → A → A) (hf : Invol f)
    (xs : List X) (w : List A) (l : Log X A) :
    SingleWord xs (renameWord f xs w) (renameLog f l) ↔ SingleWord xs w l := by
  induction xs generalizing w with
  | nil => cases w <;> simp [renameWord,SingleWord]
  | cons x xs ih =>
    cases w with
    | nil => simp [renameWord,SingleWord]
    | cons a w =>
      rw [renameWord,SingleWord,SingleWord,ih]
      have inj (c : A) : f x c = f x a ↔ c = a := by
        constructor
        · intro e
          simpa [hf x] using congrArg (f x) e
        · exact fun e => congrArg (f x) e
      apply and_congr_left
      intro _
      constructor
      · intro h c
        simpa [renameLog,hf x,inj] using h (f x c)
      · intro h c
        change l x (f x c) = none ↔ c = f x a
        rw [h]
        constructor
        · intro e
          simpa [hf x] using congrArg (f x) e
        · rintro rfl
          exact hf x a

theorem rename_word_rows (f : X → A → A) (hf : Invol f) (xs : List X) (l : Log X A) :
    RowsOK xs (renameLog f l) ↔ RowsOK xs l := by
  constructor
  · intro rows x hx
    obtain ⟨a,ha⟩ := rows x hx
    exact ⟨f x a,ha⟩
  · intro rows x hx
    obtain ⟨a,ha⟩ := rows x hx
    exact ⟨f x a,by simp [renameLog,hf x,ha]⟩

theorem normalize_words (xs : List X) (nd : xs.Nodup) (last : A) (B : List A → Prop)
    (N : Nat) (size : ExactCount B N) (len : ∀ w, B w → w.length = xs.length)
    (nonempty : ∃ w, B w) :
    ∃ (f : X → A → A) (C : List A → Prop), Invol f ∧ ExactCount C N ∧
      (∀ w, C w → w.length = xs.length) ∧ C (List.replicate xs.length last) ∧
        (∀ l, WordTest xs C (renameLog f l) ↔ WordTest xs B l) := by
  obtain ⟨w,hw⟩ := nonempty
  obtain ⟨f,hf,marked⟩ := normalize_marked xs nd last w (len w hw)
  let C := fun u => ∃ v, B v ∧ renameWord f xs v = u
  refine ⟨f,C,hf,?_,?_,⟨w,hw,marked⟩,?_⟩
  · apply transport size (renameWord f xs) _ (fun _ => Iff.rfl)
    intro u v _ _ eq
    simpa [rename_word_twice f hf] using congrArg (renameWord f xs) eq
  · rintro _ ⟨v,hv,rfl⟩
    rw [rename_word_length,len v hv]
  · intro l
    unfold WordTest
    rw [rename_word_rows f hf]
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,single⟩
      exact ⟨v,hv,(rename_word_single f hf xs v l).mp single⟩
    · rintro ⟨v,hv,single⟩
      exact ⟨_,⟨v,hv,rfl⟩,(rename_word_single f hf xs v l).mpr single⟩

end TMI.Value
