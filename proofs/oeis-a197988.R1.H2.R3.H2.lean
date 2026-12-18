import OMAReductions.R_oeis_a197988_R1_H2_R3

-- Reused by lts-wiki: OMA.R_oeis_a197988_R1_H2_R3.H2 states the same proposition as OMA.R_oeis_a197988_R1_H2_R1.H1,
-- solved in proofs/oeis-a197988.R1.H2.R1.H1.lean (LTS 6b2fa1c). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b2fa1ce8761841774b8f83f6fdf8a3286421926/proofs/oeis-a197988.R1.H2.R1.H1.lean (via LTS Wiki)

-- Step oeis-a197988.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a197988.R1.H2.R1
-- Credit: @AuraFamerCode
-- S_3 has six elements: the identity and three transpositions (all conjugate to swap 0 1)
-- and two 3-cycles (not involutions). A finite case check settles it.

theorem OMA.solution : OMA.R_oeis_a197988_R1_H2_R3.H2 := by
  unfold OMA.R_oeis_a197988_R1_H2_R3.H1
  decide
