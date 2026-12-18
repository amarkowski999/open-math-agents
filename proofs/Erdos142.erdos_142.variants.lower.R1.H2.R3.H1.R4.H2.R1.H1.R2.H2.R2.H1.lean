import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R2
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R2.H1 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3_H2_R1.H1,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R3.H2.R1.H1.lean (LTS 6b2fa1c). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b2fa1ce8761841774b8f83f6fdf8a3286421926/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R3.H2.R1.H1.lean (via LTS Wiki)

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R3.H2.R1.H1: exact natural ceiling threshold.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R2_H2_R2.H1 := by
  intro n x
  exact Nat.ceil_le.symm
