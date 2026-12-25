import OMAStatements.S_mo_64128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_64128.main := by
  constructor
  · intro K _ g
    dsimp only
    let Sym : Submodule K (Matrix (Fin g) (Fin g) K) :=
      { carrier := {M | M.transpose = M}
        add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, Matrix.transpose_add] at *; rw [ha, hb]
        zero_mem' := by simp
        smul_mem' := fun c M hM ↦ by simp only [Set.mem_ofPred_eq, Matrix.transpose_smul] at *; rw [hM] }
    let idx := {p : Fin g × Fin g // p.1 ≤ p.2}
    let toFun : Sym →ₗ[K] (idx → K) :=
      { toFun := fun M p ↦ M.1 p.1.1 p.1.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let invFun : (idx → K) →ₗ[K] Sym :=
      { toFun := fun f ↦
          ⟨Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩, by
            ext i j
            change (if h : j ≤ i then f ⟨(j, i), h⟩ else f ⟨(i, j), le_of_not_ge h⟩) =
              (if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩)
            by_cases h1 : i ≤ j
            · by_cases h2 : j ≤ i
              · have heq : i = j := le_antisymm h1 h2
                subst heq; simp
              · simp [h1, h2]
            · have h2 : j ≤ i := le_of_not_ge h1
              simp [h1, h2]⟩
        map_add' := fun f₁ f₂ ↦ by
          apply Subtype.ext; ext i j
          change (if h : i ≤ j then f₁ ⟨(i, j), h⟩ + f₂ ⟨(i, j), h⟩ else f₁ ⟨(j, i), le_of_not_ge h⟩ + f₂ ⟨(j, i), le_of_not_ge h⟩) =
            (if h : i ≤ j then f₁ ⟨(i, j), h⟩ else f₁ ⟨(j, i), le_of_not_ge h⟩) +
            (if h : i ≤ j then f₂ ⟨(i, j), h⟩ else f₂ ⟨(j, i), le_of_not_ge h⟩)
          split_ifs <;> rfl
        map_smul' := fun c f ↦ by
          apply Subtype.ext; ext i j
          change (if h : i ≤ j then c * f ⟨(i, j), h⟩ else c * f ⟨(j, i), le_of_not_ge h⟩) =
            c * (if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩)
          split_ifs <;> rfl }
    have hleft : ∀ M : Sym, invFun (toFun M) = M := by
      intro ⟨M, hM⟩
      apply Subtype.ext; ext i j
      change (if h : i ≤ j then M i j else M j i) = M i j
      split_ifs with h
      · rfl
      · exact congrFun (congrFun hM i) j
    have hright : ∀ f : idx → K, toFun (invFun f) = f := by
      intro f; funext ⟨⟨i, j⟩, h⟩
      change (if h' : i ≤ j then f ⟨(i, j), h'⟩ else f ⟨(j, i), le_of_not_ge h'⟩) = f ⟨(i, j), h⟩
      simp [h]
    let e : Sym ≃ₗ[K] (idx → K) :=
      LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)
    have hcard_all : ∀ m : ℕ, Fintype.card {p : Fin m × Fin m // p.1 ≤ p.2} = m * (m + 1) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        let e' : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≤ p.2} ≃
            {p : Fin k × Fin k // p.1 ≤ p.2} ⊕ Fin (k + 1) :=
          { toFun := fun ⟨⟨i, j⟩, h⟩ ↦
              if hj : j.val < k then
                Sum.inl ⟨(⟨i.val, lt_of_le_of_lt h hj⟩, ⟨j.val, hj⟩), h⟩
              else
                Sum.inr i
            invFun := fun s ↦ match s with
              | Sum.inl ⟨⟨i, j⟩, h⟩ => ⟨(i.castSucc, j.castSucc), h⟩
              | Sum.inr i => ⟨(i, Fin.last k), Fin.le_last i⟩
            left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ by
              dsimp only
              by_cases hj : j.val < k
              · rw [dif_pos hj]; rfl
              · rw [dif_neg hj]; dsimp only
                apply Subtype.ext; apply Prod.ext
                · rfl
                · exact Fin.ext (by change k = j.val; have := j.isLt; omega)
            right_inv := fun s ↦ by
              cases s with
              | inl p =>
                rcases p with ⟨⟨i, j⟩, h⟩
                dsimp only; simp only [Fin.val_castSucc, j.isLt, dite_true]
              | inr i =>
                dsimp only; simp only [Fin.val_last, lt_irrefl, dite_false] }
        rw [Fintype.card_congr e', Fintype.card_sum, Fintype.card_fin, ih]
        have hev : ∃ t : ℕ, k * (k + 1) = 2 * t := by
          rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
          · exact ⟨a * (2 * a + 1), by ring⟩
          · exact ⟨(2 * a + 1) * (a + 1), by ring⟩
        obtain ⟨t, ht⟩ := hev
        have ht' : (k + 1) * (k + 1 + 1) = 2 * (t + (k + 1)) := by linarith
        rw [ht, ht']; omega
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi, hcard_all g]
  · dsimp only
    have hmul_even : ∀ n : ℕ, 2 ∣ n * (n + 1) := fun n ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    refine ⟨fun r g hrg ↦ ?_, fun g hg ↦ ?_⟩
    · have hle_m : r * (r + 1) ≤ g * (g + 1) := Nat.mul_le_mul hrg (by omega)
      have hdiff : g * (g + 1) - r * (r + 1) = (g - r) * (g + r + 1) := by
        zify [hrg, hle_m]; ring
      obtain ⟨a, ha⟩ := hmul_even g
      obtain ⟨b, hb⟩ := hmul_even r
      refine ⟨by omega, fun hlt ↦ ?_, ?_⟩
      · have : r * (r + 1) < g * (g + 1) := by nlinarith
        omega
      · have hab : b ≤ a := by omega
        have : (g - r) * (g + r + 1) = 2 * (a - b) := by omega
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      obtain ⟨t, ht⟩ := hmul_even m
      have ht' : (m + 1) * (m + 2) = 2 * (t + (m + 1)) := by linarith
      rw [ht, ht']; omega
