import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R2.H1: the 2-adic valuation of one plus an odd prime power is one when the exponent is even or the prime is 1 mod 4.
-- Credit: @amarkowski999

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2.H1 := by
  intro p e hp hp2 h
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hmod : (p : ZMod 4) ^ e = 1 := by
    rcases h with he | he
    · rcases hp4 with h4 | h4
      · have hp1 : (p : ZMod 4) = 1 := by
          have hval : ((p % 4 : ℕ) : ZMod 4) = p := ZMod.natCast_mod p 4
          rw [← hval, h4]; decide
        rw [hp1, one_pow]
      · have hp1 : (p : ZMod 4) = -1 := by
          have hval : ((p % 4 : ℕ) : ZMod 4) = p := ZMod.natCast_mod p 4
          rw [← hval, h4]; decide
        rw [hp1, he.neg_one_pow]
    · have hp1 : (p : ZMod 4) = 1 := by
        have hval : ((p % 4 : ℕ) : ZMod 4) = p := ZMod.natCast_mod p 4
        rw [← hval, he]; decide
      rw [hp1, one_pow]
  have hcast : (((1 + p ^ e : ℕ)) : ZMod 4) = 2 := by
    push_cast
    rw [hmod]
    decide
  have hmod4 : (1 + p ^ e) % 4 = 2 := by
    have hh := (ZMod.natCast_eq_natCast_iff' (1 + p ^ e) 2 4).mp hcast
    simpa using hh
  have h2dvd : 2 ∣ 1 + p ^ e := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hsplit : (1 + p ^ e) % 2 = ((1 + p ^ e) % 4) % 2 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]
    rw [hsplit, hmod4]
  have h4ndvd : ¬ 4 ∣ 1 + p ^ e := by
    intro hd
    have h0 : (1 + p ^ e) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have hn : 1 + p ^ e ≠ 0 := by positivity
  have h2fac : (2 : ℕ).factorization 2 = 1 :=
    Nat.factorization_pow_self (p := 2) (n := 1) (by norm_num : Nat.Prime 2)
  have hge : 1 ≤ (1 + p ^ e).factorization 2 := by
    have hh := (Nat.factorization_le_iff_dvd (by norm_num : (2 : ℕ) ≠ 0) hn).mpr h2dvd 2
    rw [h2fac] at hh
    exact hh
  have hle : (1 + p ^ e).factorization 2 ≤ 1 := by
    by_contra hc
    push_neg at hc
    have h4le : (4 : ℕ).factorization ≤ (1 + p ^ e).factorization := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
        Nat.Prime.factorization_pow (p := 2) (k := 2) (by norm_num : Nat.Prime 2),
        Finsupp.single_le_iff]
      omega
    exact h4ndvd ((Nat.factorization_le_iff_dvd (by norm_num : (4 : ℕ) ≠ 0) hn).mp h4le)
  omega
