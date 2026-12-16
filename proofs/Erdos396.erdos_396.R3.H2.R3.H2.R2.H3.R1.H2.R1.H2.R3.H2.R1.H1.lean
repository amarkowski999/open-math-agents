import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1.H1 states the same proposition as OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R1.H1,
-- solved in proofs/Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R1.H1.lean (LTS 9157994). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/proofs/Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R1.H1.lean (via LTS Wiki)

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R1
-- Credit: @weed1231
-- Mathlib: Nat.factorization_def.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro p m hp
  exact Nat.factorization_def m hp
