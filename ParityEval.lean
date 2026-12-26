import BinaryBase
namespace TMI.Value

/- On full paths of the constructed tree, accepting inputs have one more
   unknown than rejecting inputs. Removing the resulting minus sign
   leaves two exponents differing by the even offset 2*k*m. -/
theorem parity_eval (n k m h : Nat) (nk : k ≤ n) (ma : 2 ≤ m) :
    (((m^h - 1 : Nat) : Int) * (-1 : Int) ^ (n*m-k*m+k+1)) =
      (-1 : Int) ^ (m*(n+k)+k) * (1-(m : Int)^h) := by
  have shift : m*(n+k)+k = n*m-k*m+k + 2*(k*m) := by
    have le := Nat.mul_le_mul_right m nk
    rw [Nat.mul_add,Nat.mul_comm m n,Nat.mul_comm m k]
    omega
  have even : (-1 : Int) ^ (2*(k*m)) = 1 := by
    rw [Int.pow_mul]
    simp [Int.one_pow]
  have pos : 1 ≤ m^h := Nat.pow_pos (by omega)
  rw [Int.natCast_sub pos,Int.natCast_pow,shift,Int.pow_add _ _ (2*(k*m)),even,
    Int.mul_one,Int.pow_succ,Int.mul_neg_one,Int.mul_neg,Int.mul_comm,
    ← Int.neg_sub ((m : Int)^h) 1,Int.mul_neg]
  rfl

theorem hard_positive (m h : Nat) (ma : 2 ≤ m) (ha : 1 ≤ h) : 0 < m^h - 1 := by
  have gt := Nat.one_lt_pow (n := h) (a := m) (by omega) ma
  omega

end TMI.Value
