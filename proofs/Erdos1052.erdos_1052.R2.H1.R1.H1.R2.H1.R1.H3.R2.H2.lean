import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R2
-- Credit: @josusanmartin
-- An odd power of a prime that is 3 modulo 4 is 3 modulo 4, so 4 divides 1 + p ^ e.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R2.H2 := by
  rintro p e - - h ⟨j, rfl⟩
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
  have hm : p ^ (2*j+1) % 4 = 3 := by
    simp [← two_mul, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  rw [Nat.dvd_iff_mod_eq_zero]
  norm_num
  omega
