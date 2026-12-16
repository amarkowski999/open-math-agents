import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2.H1,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R2.H1.lean (LTS f4fb210). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f4fb2106912423fd9ab089458e4a7159306b61ea/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R2.H1.lean (via LTS Wiki)

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R2.H1: exact natural floor bound.
-- Credit: @weed1231
-- Reuses the original rounding proof of weed1231 from PR 99840 with credit.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n x hx
  constructor
  · exact Nat.le_floor
  · intro h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)
