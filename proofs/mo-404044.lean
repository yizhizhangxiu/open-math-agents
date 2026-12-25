import OMAStatements.S_mo_404044

open OMA.S_mo_404044
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_404044.main := by
  intro A _ _ I J
  let M : Ideal (reesAlgebra I) :=
    { carrier := {p | ∀ k : ℕ, p.val.coeff k ∈ I ^ k * J}
      zero_mem' := by
        intro k
        change (0 : A[X]).coeff k ∈ I ^ k * J
        rw [coeff_zero]
        exact Ideal.zero_mem _
      add_mem' := by
        intro p q hp hq k
        change (p.val + q.val).coeff k ∈ I ^ k * J
        rw [coeff_add]
        exact Ideal.add_mem _ (hp k) (hq k)
      smul_mem' := by
        intro p q hq k
        change (p.val * q.val).coeff k ∈ I ^ k * J
        rw [coeff_mul]
        apply Ideal.sum_mem
        rintro ⟨i, j⟩ hij
        have h : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [← h, pow_add, Ideal.mul_assoc]
        exact Ideal.mul_mem_mul ((mem_reesAlgebra_iff I p.val).mp p.property i) (hq j) }
  exact ⟨M, fun _ => Iff.rfl, IsNoetherian.noetherian M⟩
