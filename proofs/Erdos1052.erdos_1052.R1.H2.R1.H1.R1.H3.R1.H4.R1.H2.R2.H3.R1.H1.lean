import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R1.H1 := by
  intro n _
  exact ⟨pow_padicValNat_dvd, (Nat.factorization_def n Nat.prime_two).symm⟩

