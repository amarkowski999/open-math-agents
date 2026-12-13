import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H1,
-- solved in proofs/Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.lean (LTS 4ddae9a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro q p a hq hq2 hv
  have hd : q ∣ 1 + p ^ a := by
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_dvd h] at hv
  have hz : 1 + (p : ZMod q) ^ a = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).2 hd
  have hm : (p : ZMod q) ^ a = -1 := by linear_combination hz
  dsimp only
  rw [ZMod.natCast_mod]
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hm]
    norm_num
  · intro h
    have he := orderOf_dvd_iff_pow_eq_one.mp h
    have ht : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination hz - he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).1 ht)
    have := hq.two_le
    omega
