import OMAReductions.R_oeis_a387947_R3_H2_R1_H2_R1

-- For every m in the interval find odd primes with sum 2m+2.
private def pick (i : ℕ) : ℕ :=
  ((0x02010302012403020103020103020102010f06051503020103020103020102010903020105080302010603020102010f09080906050603020102010102010906050603020102010102010f060509030201050503020101020101050503020101060509030201050b03020109060506030201020106030201020103020106030201020103020103020109030201050803020109030201 : ℕ) >>> (8*i)) % 256

private abbrev P (p : ℕ) := 2 ≤ p ∧ p.minFac = p
private abbrev good (m b : ℕ) :=
  0 < b ∧ 2*b < m ∧ P (2*b+1) ∧ P (2*(m-b)+1)

set_option maxRecDepth 4000 in
private theorem table : ∀ i : Fin 150, good (351+i.val) (pick i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a387947_R3_H2_R1_H2_R1.H1 := by
  intro m hl hu _ _
  have h := table ⟨m-351,by omega⟩
  dsimp only at h
  rw [show 351 + (m-351) = m by omega] at h
  let b := pick (m-351)
  obtain ⟨hb,hm,hq,hp⟩ : good m b := h
  refine ⟨m-2*b, b, by omega, Nat.prime_def_minFac.mpr hq, ?_, by omega, ?_⟩
  · rw [show b + (m-2*b) = m-b by omega]
    exact Nat.prime_def_minFac.mpr hp
  · rw [show 2*b + (m-2*b) = m by omega]
    exact dvd_mul_left _ _
