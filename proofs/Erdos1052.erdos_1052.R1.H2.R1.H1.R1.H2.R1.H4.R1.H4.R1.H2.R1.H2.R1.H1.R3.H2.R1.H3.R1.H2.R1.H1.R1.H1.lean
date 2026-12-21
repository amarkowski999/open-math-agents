import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H1_R1.H1,
-- solved in proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R1.H1.R1.H1.lean (LTS 1d8a2e6). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1d8a2e6be9ff5106ce15c7be4bbe5448b03faa5e/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro n hn
  subst n
  norm_num [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors]

