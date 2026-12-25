import OMAStatements.S_mo_251840

open OMA.S_mo_251840
open scoped BigOperators

private theorem convolution_sum (m n : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ i, m < i → a i = 0) (hb : ∀ j, n < j → b j = 0) :
    (∑ k ∈ Finset.range (m + n + 1), ∑ i ∈ Finset.range (k + 1),
      a i * b (k - i)) =
      (∑ i ∈ Finset.range (m + 1), a i) * (∑ j ∈ Finset.range (n + 1), b j) := by
  let L := m + n + 1
  let f := fun k i : ℕ => if i ≤ k then a i * b (k - i) else 0
  change (∑ k ∈ Finset.range L, ∑ i ∈ Finset.range (k + 1), a i * b (k - i)) = _
  calc
    _ = ∑ k ∈ Finset.range L, ∑ i ∈ Finset.range L, f k i := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      calc
        _ = ∑ i ∈ Finset.range (k + 1), f k i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          simp [f, show i ≤ k by omega]
        _ = _ := by
          apply Finset.sum_subset
          · intro i hi
            simp only [Finset.mem_range] at *
            omega
          · intro i _ hi
            simp only [Finset.mem_range] at hi
            simp [f, show ¬ i ≤ k by omega]
    _ = ∑ i ∈ Finset.range L, ∑ k ∈ Finset.range L, f k i := Finset.sum_comm
    _ = ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range L, f k i := by
      symm
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_range] at *
        dsimp [L]
        omega
      · intro i _ hi
        simp only [Finset.mem_range] at hi
        simp [f, ha i (by omega)]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hL : i + (L - i) = L := by dsimp [L]; omega
      have hs : Finset.range (n + 1) ⊆ Finset.range (L - i) := by
        intro j hj
        simp only [Finset.mem_range] at *
        dsimp [L]
        omega
      rw [← hL, Finset.sum_range_add, Finset.mul_sum]
      have hz : ∑ k ∈ Finset.range i, f k i = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range] at hk
        simp [f, show ¬ i ≤ k by omega]
      rw [hz, zero_add]
      calc
        _ = ∑ j ∈ Finset.range (L - i), a i * b j := by
          apply Finset.sum_congr rfl
          intro j _
          simp [f, show i ≤ i + j by omega]
        _ = _ := by
          symm
          apply Finset.sum_subset hs
          intro j _ hj
          rw [Finset.mem_range] at hj
          simp [hb j (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_251840.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V₁ V₂ W₁ W₂ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hd :
        Module.finrank K (TensorProduct K (V₁ →ₗ[K] V₂) (W₁ →ₗ[K] W₂)) =
        Module.finrank K (TensorProduct K V₁ W₁ →ₗ[K] TensorProduct K V₂ W₂) := by
      simp only [Module.finrank_tensorProduct, Module.finrank_linearMap]
      ac_rfl
    exact ⟨⟨LinearEquiv.ofFinrankEq _ _ hd⟩, hd⟩
  · intro K G H V W _ _ _ _ _ _ _ _ _ ρ₁ ρ₂ g h
    change LinearMap.trace K _ (TensorProduct.map (ρ₁ g) (ρ₂ h)) = _
    exact?
  · intro m n a b
    dsimp only
    intro ha hb
    refine ⟨convolution_sum m n a b ha hb, ?_⟩
    let A := fun i => (-1 : ℤ) ^ i * a i
    let B := fun j => (-1 : ℤ) ^ j * b j
    have hs := convolution_sum m n A B
      (fun i hi => by simp [A, ha i hi]) (fun j hj => by simp [B, hb j hj])
    rw [← hs]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have he : i + (k - i) = k := by omega
    dsimp [A, B]
    rw [← mul_mul_mul_comm, ← pow_add, he]
