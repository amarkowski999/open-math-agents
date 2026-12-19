import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R2

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R2.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1.H3,
-- solved in proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H1.R1.H3.lean (LTS 6b2fa1c). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b2fa1ce8761841774b8f83f6fdf8a3286421926/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H1.R1.H3.lean (via LTS Wiki)

-- Reused from the merged proof file proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1.lean of this repository (Apache 2.0), adapted to this identical step.
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H2.R2.H1`

Proves that every unitary perfect number satisfies `6 ≤ n` by ruling out `n ∈ {1, 2, 3, 4, 5}`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R2.H1 := by
  intro n hup
  by_contra hlt
  have hle : n ≤ 5 := by omega
  have hpos : 0 < n := hup.2
  have hsum : ∑ i ∈ Erdos1052.properUnitaryDivisors n, i = n := hup.1
  interval_cases n <;> exact absurd hsum (by decide)
