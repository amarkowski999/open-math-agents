import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2
import Mathlib

/-!
# Step `H2` of the reduction `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H3.R2`

For `p ≡ 3 (mod 4)` and `Odd e`, write `e = 2 m + 1`: `p ^ e ≡ p * (p ^ 2) ^ m ≡ 3 (mod 4)`
and `3 + 1 ≡ 0`, so `4 ∣ 1 + p ^ e`; the valuation is at least `2` by
`Nat.Prime.pow_dvd_iff_le_factorization`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R2.H2 := by
  rintro p e - - h ⟨j, rfl⟩
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
  have hm : p ^ (2*j+1) % 4 = 3 := by
    simp [← two_mul, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  rw [Nat.dvd_iff_mod_eq_zero]
  norm_num
  omega
