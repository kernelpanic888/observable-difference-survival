import Achieve
import Normalize

namespace TMI.Value
variable {X A : Type}

/- Column names may be changed independently in each row. This
   transports both the witness and every competitor. -/
theorem joint_rename (cs : List (X × A)) (all : ∀ c, c ∈ cs)
    (Q R : Log X A → Prop) (n : Nat) (f : X → A → A) (inv : Invol f)
    (eq : ∀ l, Q (renameLog f l) ↔ R l) (h : JointMin cs Q n) :
    JointMin cs R n := by
  obtain ⟨⟨d,hd,counts⟩,lower⟩ := h
  constructor
  · refine ⟨renameTree f d,?_,fun b => rename_count f inv cs all d b n (counts b)⟩
    intro l hl
    rw [rename_answer,hd _ (rename_binary f l hl),eq]
  · intro e he b
    have correct : Solves Q (renameTree f e) := by
      intro l hl
      rw [rename_answer,he _ (rename_binary f l hl),← eq,rename_twice f inv]
    obtain ⟨m,le,c⟩ := lower _ correct b
    have twice := rename_count f inv cs all _ b m c
    have same : FullBinary cs (renameTree f (renameTree f e)) b = FullBinary cs e b := by
      funext l
      rw [propext (rename_full f inv cs all _ b l),
          propext (rename_full f inv cs all _ b _),rename_twice f inv]
    rw [same] at twice
    exact ⟨m,le,twice⟩

/- Any nonempty family of forbidden singleton-row patterns. -/
theorem forbidden_words (xs : List X) (front : List A) (last : A)
    (ne : xs ≠ []) (nx : xs.Nodup) (allX : ∀ x, x ∈ xs)
    (na : (front ++ [last]).Nodup) (allA : ∀ a, a ∈ front ++ [last])
    (B : List A → Prop) (N : Nat) (size : ExactCount B N)
    (len : ∀ w, B w → w.length = xs.length) (nonempty : ∃ w, B w) :
    JointMin (grid xs (front ++ [last])) (WordTest xs B) (N-1) := by
  obtain ⟨f,C,inv,count,lengths,mark,eq⟩ := normalize_words xs nx last B N size len nonempty
  have tight := compressed_tight [] xs front last C N ne nx allX na allA count lengths mark
  have ok : Solves (WordTest xs C) (play front last xs [] C) :=
    fun l _ => play_exact front last na allA xs C mark l
  exact joint_rename _ (gridAll allX allA) _ _ _ f inv eq
    (joint_of_tight (grid_nodup nx na) (gridAll allX allA) ok tight)

end TMI.Value
