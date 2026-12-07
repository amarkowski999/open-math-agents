import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3.H1 := by
  intro n p j hp hj hc
  have hP : 0 < p ^ j := pow_pos hp.pos j
  have hcarry : p ^ j ≤ n % p ^ j + n % p ^ j := by
    by_contra hle
    have hlt := Nat.lt_of_not_le hle
    have h2n : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
      have := Nat.mod_add_div n (p ^ j)
      linarith
    have hdiv : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
      rw [h2n, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega), zero_add]
    omega
  have hne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hcb : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hp.dvd_iff_one_le_factorization hne, hcb,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < j + 1 + Nat.log p (n + n))]
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨hj, by omega⟩, hcarry⟩
