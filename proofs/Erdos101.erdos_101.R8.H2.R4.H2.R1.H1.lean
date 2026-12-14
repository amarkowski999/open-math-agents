import OMAReductions.R_Erdos101_erdos_101_R8_H2_R4_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R8_H2_R4_H2_R1.H1 states the same proposition as OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1.H1,
-- solved in proofs/Erdos101.erdos_101.R20.H2.R1.H2.R1.H1.lean (LTS dd7c0d0). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dd7c0d0453f0a398ca3f7129edd4f71425b7d967/proofs/Erdos101.erdos_101.R20.H2.R1.H2.R1.H1.lean (via LTS Wiki)

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R4_H2_R1.H1 := by
  intro c M I w hc hM hIcard hw hsum
  set H := I.filter (fun i => (c / 2) * (M : ℝ) ≤ (w i : ℝ))
  set L := I.filter (fun i => ¬ ((c / 2) * (M : ℝ) ≤ (w i : ℝ)))
  have hsplit : ∑ i ∈ I, (w i : ℝ) = ∑ i ∈ H, (w i : ℝ) + ∑ i ∈ L, (w i : ℝ) := by
    simpa [H, L] using (Finset.sum_filter_add_sum_filter_not I (fun i => (c / 2) * (M : ℝ) ≤ (w i : ℝ))
      (fun i => (w i : ℝ))).symm
  have hH_le : ∑ i ∈ H, (w i : ℝ) ≤ (H.card : ℝ) * (M : ℝ) := by
    calc ∑ i ∈ H, (w i : ℝ)
        ≤ ∑ _i ∈ H, (M : ℝ) := Finset.sum_le_sum (fun i hi => by exact_mod_cast hw i (Finset.mem_filter.mp hi).1)
      _ = (H.card : ℝ) * (M : ℝ) := by simp
  have hL_le : ∑ i ∈ L, (w i : ℝ) ≤ (L.card : ℝ) * ((c / 2) * (M : ℝ)) := by
    calc ∑ i ∈ L, (w i : ℝ)
        ≤ ∑ _i ∈ L, ((c / 2) * (M : ℝ)) := Finset.sum_le_sum (fun i hi => by
          have := (Finset.mem_filter.mp hi).2; linarith)
      _ = (L.card : ℝ) * ((c / 2) * (M : ℝ)) := by simp
  have hLcard : (L.card : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : (L.card : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hL_bound : ∑ i ∈ L, (w i : ℝ) ≤ (c / 2) * (M : ℝ) ^ 3 := by
    calc ∑ i ∈ L, (w i : ℝ)
        ≤ (L.card : ℝ) * ((c / 2) * (M : ℝ)) := hL_le
      _ ≤ (M : ℝ) ^ 2 * ((c / 2) * (M : ℝ)) := mul_le_mul_of_nonneg_right hLcard (by positivity)
      _ = (c / 2) * (M : ℝ) ^ 3 := by ring
  have hkey : (c / 2) * (M : ℝ) ^ 2 * (M : ℝ) ≤ (H.card : ℝ) * (M : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hkey hMpos
