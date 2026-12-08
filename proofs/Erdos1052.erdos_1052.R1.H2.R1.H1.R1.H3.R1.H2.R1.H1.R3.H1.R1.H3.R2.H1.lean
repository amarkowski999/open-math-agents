import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R2

-- Credit: @givanse


/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H4.R1.H3

Hypothesis H3 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H4.R1`: every unitary perfect
number is at least `6`. For `n = 1, …, 5` the proper unitary divisors sum to `0, 1, 1, 1, 1`, never `n`;
each case is closed by `decide`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R2.H1 := by
  rintro n ⟨h, hn⟩
  by_contra hlt
  push_neg at hlt
  interval_cases n <;> revert h <;> decide
