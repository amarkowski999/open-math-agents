import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H2.R3.H1: three divides one plus p to the e exactly when p is 2 mod 3 and e is odd.
-- Credit: @amarkowski999

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hmod, hodd⟩
    have hp3 : (p : ZMod 3) = -1 := by
      have hval : ((p % 3 : ℕ) : ZMod 3) = p := ZMod.natCast_mod p 3
      rw [← hval, hmod]
      decide
    have hzero : (((1 + p ^ e : ℕ)) : ZMod 3) = 0 := by
      push_cast
      rw [hp3, hodd.neg_one_pow]
      decide
    exact (ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mp hzero
  · rintro (hmod | ⟨hmod, heven⟩) hdvd
    · have hp1 : (p : ZMod 3) = 1 := by
        have hval : ((p % 3 : ℕ) : ZMod 3) = p := ZMod.natCast_mod p 3
        rw [← hval, hmod]
        decide
      have hzero : (((1 + p ^ e : ℕ)) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mpr hdvd
      push_cast at hzero
      rw [hp1, one_pow] at hzero
      exact absurd hzero (by decide)
    · have hp3 : (p : ZMod 3) = -1 := by
        have hval : ((p % 3 : ℕ) : ZMod 3) = p := ZMod.natCast_mod p 3
        rw [← hval, hmod]
        decide
      have hzero : (((1 + p ^ e : ℕ)) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mpr hdvd
      push_cast at hzero
      rw [hp3, heven.neg_one_pow] at hzero
      exact absurd hzero (by decide)
