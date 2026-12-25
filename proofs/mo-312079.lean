import OMAStatements.S_mo_312079
import Mathlib

open OMA.S_mo_312079

theorem OMA.solution : type_of% @OMA.S_mo_312079.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · -- (1) Central quotient (H x G) / {(1, 1), (c, z)}
    intro H G _ _ c z hc2 hz2 hc_ne hcomm_H hcomm_G
    dsimp only
    have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hc2)
    have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      intro ⟨a, b⟩ hab ⟨h, g⟩
      rcases hab with h1 | h2
      · have ha : a = 1 := congr_arg Prod.fst h1
        have hb : b = 1 := congr_arg Prod.snd h1
        subst ha; subst hb
        left; exact Prod.ext (by change h * 1 * h⁻¹ = 1; group) (by change g * 1 * g⁻¹ = 1; group)
      · have ha : a = c := congr_arg Prod.fst h2
        have hb : b = z := congr_arg Prod.snd h2
        subst ha; subst hb
        right
        exact Prod.ext (by change h * a * h⁻¹ = a; rw [hcomm_H h]; group)
          (by change g * b * g⁻¹ = b; rw [hcomm_G g]; group)
    · intro g₁ g₂ heq
      rw [QuotientGroup.eq] at heq
      change ((1, g₁)⁻¹ * (1, g₂) : H × G) ∈ ({p | p = (1, 1) ∨ p = (c, z)} : Set (H × G)) at heq
      rcases heq with h1 | h2
      · have := congr_arg Prod.snd h1
        simp only [Prod.snd_mul, Prod.snd_inv] at this
        exact inv_mul_eq_one.mp this
      · have := congr_arg Prod.fst h2
        simp only [Prod.fst_mul, Prod.fst_inv, inv_one, mul_one] at this
        exact absurd this.symm hc_ne
    · intro h g
      rw [QuotientGroup.eq]
      change ((h, g)⁻¹ * (c * h, z * g) : H × G) ∈ ({p | p = (1, 1) ∨ p = (c, z)} : Set (H × G))
      right
      exact Prod.ext (by change h⁻¹ * (c * h) = c; rw [show h⁻¹ * (c * h) = h⁻¹ * (h * c) by rw [hcomm_H h]]; group)
        (by change g⁻¹ * (z * g) = z; rw [show g⁻¹ * (z * g) = g⁻¹ * (g * z) by rw [hcomm_G g]]; group)
    · intro h g
      constructor
      · rintro ⟨k, hk⟩
        rw [QuotientGroup.eq] at hk
        change ((h, g)⁻¹ * (1, k) : H × G) ∈ ({p | p = (1, 1) ∨ p = (c, z)} : Set (H × G)) at hk
        rcases hk with h1 | h2
        · have := congr_arg Prod.fst h1
          simp only [Prod.fst_mul, Prod.fst_inv, mul_one] at this
          left; exact inv_eq_one.mp this
        · have := congr_arg Prod.fst h2
          simp only [Prod.fst_mul, Prod.fst_inv, mul_one] at this
          right
          calc h = h⁻¹⁻¹ := (inv_inv h).symm
            _ = c⁻¹ := congr_arg Inv.inv this
            _ = c := hc_inv
      · rintro (rfl | rfl)
        · exact ⟨g, rfl⟩
        · refine ⟨z⁻¹ * g, ?_⟩
          rw [QuotientGroup.eq]
          change ((h, g)⁻¹ * (1, z⁻¹ * g) : H × G) ∈ ({p | p = (1, 1) ∨ p = (h, z)} : Set (H × G))
          right
          exact Prod.ext (by change h⁻¹ * 1 = h; rw [mul_one, hc_inv]) (by
            change g⁻¹ * (z⁻¹ * g) = z
            have hg : g⁻¹ * (z⁻¹ * g) = g⁻¹ * (g * z⁻¹) := by rw [hz_inv, hcomm_G g]
            rw [hg]; simp [hz_inv])
  · -- (2) Spin^c determinant map u |-> u^2
    intro u
    refine ⟨fun h1 => ⟨by rw [norm_pow, h1, one_pow], by ring⟩, ?_⟩
    constructor
    · intro h
      have hfac : (u - 1) * (u + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    · rintro (rfl | rfl) <;> norm_num
