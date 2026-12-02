import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H2.R3.H2: each prime 2 mod 3 with an odd exponent contributes at least one factor 3 to the product.
-- Credit: @amarkowski999

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3.H2 := by
  intro P e
  classical
  set S := P.filter (fun p => p % 3 = 2 ∧ Odd (e p)) with hS
  have hSP : S ⊆ P := by
    rw [hS]; exact Finset.filter_subset _ _
  have h3 : ∀ p ∈ S, 3 ∣ 1 + p ^ e p := by
    intro p hp
    obtain ⟨_, hmod, hodd⟩ := Finset.mem_filter.mp (hS ▸ hp)
    have hp3 : (p : ZMod 3) = -1 := by
      have hval : ((p % 3 : ℕ) : ZMod 3) = p := ZMod.natCast_mod p 3
      rw [← hval, hmod]
      decide
    have hpow : (p : ZMod 3) ^ e p = -1 := by
      rw [hp3]
      exact hodd.neg_one_pow
    have hzero : (((1 + p ^ e p : ℕ)) : ZMod 3) = 0 := by
      push_cast
      rw [hpow]
      decide
    exact (ZMod.natCast_eq_zero_iff (1 + p ^ e p) 3).mp hzero
  have hdiv : (∏ p ∈ S, 3) ∣ (∏ p ∈ S, (1 + p ^ e p)) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => h3 p hp)
  have hsub : (∏ p ∈ S, (1 + p ^ e p)) ∣ (∏ p ∈ P, (1 + p ^ e p)) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hSP
  have hmain : 3 ^ S.card ∣ (∏ p ∈ P, (1 + p ^ e p)) := by
    rw [← Finset.prod_const]
    exact dvd_trans hdiv hsub
  have hP : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hkey := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by norm_num : (3:ℕ) ≠ 0)) hP).mpr hmain
  have hsingle : Finsupp.single (3 : ℕ) S.card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization := by
    simpa [Nat.Prime.factorization_pow (p := 3) (k := S.card) (by norm_num : Nat.Prime 3)] using hkey
  exact Finsupp.single_le_iff.mp hsingle
