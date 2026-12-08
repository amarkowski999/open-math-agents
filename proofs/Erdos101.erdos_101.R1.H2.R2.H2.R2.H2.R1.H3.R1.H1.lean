import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R1.H1
-- Credit: @dogaozden
-- Points with a fixed affine coordinate lie on one line: p = r • v +ᵥ p₀ with r a free coordinate.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[c, 0], !₂[0, 1], fun p hp => ⟨p 1, ?_⟩⟩
  ext i; fin_cases i <;> simp [h p hp]
