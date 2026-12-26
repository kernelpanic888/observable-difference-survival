import WordCount
import Idle
import TreeSem

namespace TMI.Value
variable {X A : Type}

/- The predicate is specified independently of the tree. Quantification
   over answers is inside the specification of a single witness. -/
def Solves (Q : Log X A → Prop) (d : LogTree X A) :=
  ∀ l, BinaryLog l → (logAnswer l d = true ↔ Q l)

def JointMin (cs : List (X × A)) (Q : Log X A → Prop) (N : Nat) :=
  (∃ d, Solves Q d ∧ ∀ b, ExactCount (FullBinary cs d b) N) ∧
  (∀ e, Solves Q e → ∀ b, ∃ n, N ≤ n ∧ ExactCount (FullBinary cs e b) n)

theorem sameAnswers {Q : Log X A → Prop} {d e : LogTree X A}
    (hd : Solves Q d) (he : Solves Q e) (l : Log X A) (hl : BinaryLog l) :
    logAnswer l e = logAnswer l d := by
  apply Bool.eq_iff_iff.mpr
  exact (he l hl).trans (hd l hl).symm

theorem joint_of_tight {Q : Log X A → Prop} {d : LogTree X A} {N w : Nat}
    {cs : List (X × A)} (nd : cs.Nodup) (all : ∀ c, c ∈ cs)
    (hd : Solves Q d) (h : TightOn cs d N w) : JointMin cs Q N := by
  refine ⟨⟨d,hd,fun b => (h b).1⟩,?_⟩
  intro e he b
  exact cube_optimal cs nd all d b N _ (h b).1 (h b).2 e (sameAnswers hd he)

theorem gridAll {xs : List X} {as : List A} (hx : ∀ x, x ∈ xs) (ha : ∀ a, a ∈ as) :
    ∀ c, c ∈ grid xs as := by
  rintro ⟨x,a⟩
  exact (grid_mem _ _ _ _).mpr ⟨hx x,ha a⟩

noncomputable def compressedTree (idle active : List X) (front : List A) (last : A)
    (B : List A → Prop) :=
  idlePrefix front last (play front last active [] B) idle

theorem compressed_tight (idle active : List X) (front : List A) (last : A)
    (B : List A → Prop) (N : Nat) (ne : active ≠ [])
    (nr : (idle ++ active).Nodup) (allX : ∀ x, x ∈ idle ++ active)
    (na : (front ++ [last]).Nodup) (allA : ∀ a, a ∈ front ++ [last])
    (size : ExactCount B N) (len : ∀ v, B v → v.length = active.length)
    (marked : B (List.replicate active.length last)) :
    TightOn (grid (idle ++ active) (front ++ [last]))
      (compressedTree idle active front last B) (N-1) (idle ++ active).length := by
  apply pcTight (gridAll allX allA)
  intro b
  have nd := grid_nodup (List.nodup_append.mp nr).2.1 na
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  have hn := List.ne_nil_of_mem ((grid_mem active _ x last).mpr ⟨hx,allA last⟩)
  obtain ⟨n,c,p⟩ := pcPlay front last na allA active [] B b idle.length
    (by simpa using hn) (by simpa using nd)
  have eq := tokenCount active last B len marked size c
  subst n
  apply idle_pc _ _ _ _ _ _ _ _ _ ne (grid_nodup nr na)
  simpa using p

end TMI.Value
