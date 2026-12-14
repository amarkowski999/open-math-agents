import OMAReductions.R_oeis_a217500_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_oeis_a217500_R1_H2_R1.H1 states the same proposition as OMA.R_oeis_a217621_R1_H1_R1.H1,
-- solved in proofs/oeis-a217621.R1.H1.R1.H1.lean (LTS 62661b8). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/62661b8cbffeb9a2c7006ffa4acf3d1828470f41/proofs/oeis-a217621.R1.H1.R1.H1.lean (via LTS Wiki)

open LucasLehmer LucasLehmer.norm_num_ext

theorem OMA.solution : OMA.R_oeis_a217500_R1_H2_R1.H1 := by
  intro p hp2 _ hM
  have hq : 7 ≤ 2 ^ p - 1 := by
    have : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have it : ∀ k : ℕ, ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[k]) 4
      = sModNat (2 ^ p - 1) k := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, sModNat]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, sModNat]
      congr 1
      omega
  rw [it]
  have hT : LucasLehmerTest p := lucas_lehmer_necessity p (by omega) hM
  have h0 : sMod p (p - 2) = 0 := (residue_eq_zero_iff_sMod_eq_zero p (by omega)).mp hT
  have h1 := sModNat_eq_sMod p (p - 2) (by omega)
  rw [h0] at h1
  exact_mod_cast h1
