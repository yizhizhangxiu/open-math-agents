import OMAStatements.S_mo_474316
import Mathlib

namespace OMA.P_mo_474316

open OMA.S_mo_474316

private lemma conifold_iff_segre (z : ℂ × ℂ × ℂ × ℂ) :
    conifold z ↔ ∃ x y : ℂ × ℂ, segre x y = z := by
  rcases z with ⟨z1, z2, z3, z4⟩
  constructor
  · intro h
    change z1 * z2 = z3 * z4 at h
    by_cases h1 : z1 ≠ 0
    · refine ⟨(1, z4 / z1), (z1, z3), ?_⟩
      simp only [segre, Prod.mk.injEq]
      refine ⟨by ring, ?_, by ring, ?_⟩
      · field_simp [h1]; linear_combination -h
      · field_simp [h1]
    · push Not at h1
      subst h1
      have h34 : z3 = 0 ∨ z4 = 0 := mul_eq_zero.mp (by simpa using h.symm)
      rcases h34 with rfl | rfl
      · exact ⟨(0, 1), (z4, z2), by simp [segre]⟩
      · exact ⟨(z3, z2), (0, 1), by simp [segre]⟩
  · rintro ⟨⟨x0, x1⟩, ⟨y0, y1⟩, heq⟩
    simp only [segre, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    change (x0 * y0) * (x1 * y1) = (x0 * y1) * (x1 * y0)
    ring

private lemma segre_proj_iff (x₁ y₁ x₂ y₂ : ℂ × ℂ)
    (hx1 : x₁ ≠ 0) (hy1 : y₁ ≠ 0) (hx2 : x₂ ≠ 0) (hy2 : y₂ ≠ 0) :
    (∃ c : ℂ, c ≠ 0 ∧ segre x₂ y₂ = rhoDiag c (segre x₁ y₁)) ↔
      (∃ lam μ : ℂ, lam ≠ 0 ∧ μ ≠ 0 ∧ x₂ = (lam * x₁.1, lam * x₁.2) ∧ y₂ = (μ * y₁.1, μ * y₁.2)) := by
  rcases x₁ with ⟨a0, a1⟩; rcases y₁ with ⟨b0, b1⟩
  rcases x₂ with ⟨c0, c1⟩; rcases y₂ with ⟨d0, d1⟩
  constructor
  · rintro ⟨c, hc, h⟩
    simp only [segre, rhoDiag, Prod.mk.injEq] at h
    rcases h with ⟨h00, h11, h01, h10⟩
    have ha : a0 ≠ 0 ∨ a1 ≠ 0 := by
      by_contra hn; push Not at hn; exact hx1 (Prod.ext hn.1 hn.2)
    have hb : b0 ≠ 0 ∨ b1 ≠ 0 := by
      by_contra hn; push Not at hn; exact hy1 (Prod.ext hn.1 hn.2)
    have hc_ne : c0 ≠ 0 ∨ c1 ≠ 0 := by
      by_contra hn; push Not at hn; exact hx2 (Prod.ext hn.1 hn.2)
    have hd_ne : d0 ≠ 0 ∨ d1 ≠ 0 := by
      by_contra hn; push Not at hn; exact hy2 (Prod.ext hn.1 hn.2)
    rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
    · have h00' : c0 * d0 ≠ 0 := by rw [h00]; exact mul_ne_zero hc (mul_ne_zero ha0 hb0)
      have hc0' : c0 ≠ 0 := left_ne_zero_of_mul h00'
      have hd0' : d0 ≠ 0 := right_ne_zero_of_mul h00'
      refine ⟨c0 / a0, d0 / b0, div_ne_zero hc0' ha0, div_ne_zero hd0' hb0, ?_, ?_⟩
      · apply Prod.ext
        · field_simp [ha0]
        · have : c1 * d0 = c * (a1 * b0) := h10
          have hc_eq : c = (c0 * d0) / (a0 * b0) := by
            field_simp [ha0, hb0]; linear_combination -h00
          rw [hc_eq] at this
          field_simp [ha0, hb0] at this ⊢
          exact this
      · apply Prod.ext
        · field_simp [hb0]
        · have : c0 * d1 = c * (a0 * b1) := h01
          have hc_eq : c = (c0 * d0) / (a0 * b0) := by
            field_simp [ha0, hb0]; linear_combination -h00
          rw [hc_eq] at this
          field_simp [ha0, hb0] at this ⊢
          exact this
    · have h01' : c0 * d1 ≠ 0 := by rw [h01]; exact mul_ne_zero hc (mul_ne_zero ha0 hb1)
      have hc0' : c0 ≠ 0 := left_ne_zero_of_mul h01'
      have hd1' : d1 ≠ 0 := right_ne_zero_of_mul h01'
      refine ⟨c0 / a0, d1 / b1, div_ne_zero hc0' ha0, div_ne_zero hd1' hb1, ?_, ?_⟩
      · apply Prod.ext
        · field_simp [ha0]
        · have hc_eq : c = (c0 * d1) / (a0 * b1) := by
            field_simp [ha0, hb1]; linear_combination -h01
          rw [hc_eq] at h11
          field_simp [ha0, hb1] at h11 ⊢
          exact h11
      · apply Prod.ext
        · have hc_eq : c = (c0 * d1) / (a0 * b1) := by
            field_simp [ha0, hb1]; linear_combination -h01
          rw [hc_eq] at h00
          field_simp [ha0, hb1] at h00 ⊢
          exact h00
        · field_simp [hb1]
    · have h10' : c1 * d0 ≠ 0 := by rw [h10]; exact mul_ne_zero hc (mul_ne_zero ha1 hb0)
      have hc1' : c1 ≠ 0 := left_ne_zero_of_mul h10'
      have hd0' : d0 ≠ 0 := right_ne_zero_of_mul h10'
      refine ⟨c1 / a1, d0 / b0, div_ne_zero hc1' ha1, div_ne_zero hd0' hb0, ?_, ?_⟩
      · apply Prod.ext
        · have hc_eq : c = (c1 * d0) / (a1 * b0) := by
            field_simp [ha1, hb0]; linear_combination -h10
          rw [hc_eq] at h00
          field_simp [ha1, hb0] at h00 ⊢
          exact h00
        · field_simp [ha1]
      · apply Prod.ext
        · field_simp [hb0]
        · have hc_eq : c = (c1 * d0) / (a1 * b0) := by
            field_simp [ha1, hb0]; linear_combination -h10
          rw [hc_eq] at h11
          field_simp [ha1, hb0] at h11 ⊢
          exact h11
    · have h11' : c1 * d1 ≠ 0 := by rw [h11]; exact mul_ne_zero hc (mul_ne_zero ha1 hb1)
      have hc1' : c1 ≠ 0 := left_ne_zero_of_mul h11'
      have hd1' : d1 ≠ 0 := right_ne_zero_of_mul h11'
      refine ⟨c1 / a1, d1 / b1, div_ne_zero hc1' ha1, div_ne_zero hd1' hb1, ?_, ?_⟩
      · apply Prod.ext
        · have hc_eq : c = (c1 * d1) / (a1 * b1) := by
            field_simp [ha1, hb1]; linear_combination -h11
          rw [hc_eq] at h01
          field_simp [ha1, hb1] at h01 ⊢
          exact h01
        · field_simp [ha1]
      · apply Prod.ext
        · have hc_eq : c = (c1 * d1) / (a1 * b1) := by
            field_simp [ha1, hb1]; linear_combination -h11
          rw [hc_eq] at h10
          field_simp [ha1, hb1] at h10 ⊢
          exact h10
        · field_simp [hb1]
  · rintro ⟨lam, μ, hlam, hμ, h1, h2⟩
    simp only [Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
    refine ⟨lam * μ, mul_ne_zero hlam hμ, ?_⟩
    simp only [segre, rhoDiag, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

private lemma complex_exists_sq (w : ℂ) : ∃ z : ℂ, z * z = w := by
  let r : ℝ := ‖w‖
  have hr_sq : r ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    dsimp only [r]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hr_ge_re : |w.re| ≤ r := Complex.abs_re_le_norm w
  have ha_nn : 0 ≤ (r + w.re) / 2 := by linarith [neg_abs_le w.re]
  have hb_nn : 0 ≤ (r - w.re) / 2 := by linarith [le_abs_self w.re]
  let a : ℝ := Real.sqrt ((r + w.re) / 2)
  let b : ℝ := Real.sqrt ((r - w.re) / 2)
  have ha2 : a ^ 2 = (r + w.re) / 2 := Real.sq_sqrt ha_nn
  have hb2 : b ^ 2 = (r - w.re) / 2 := Real.sq_sqrt hb_nn
  have hab2 : (2 * a * b) ^ 2 = w.im ^ 2 := by
    have : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
    rw [this, ha2, hb2]; linarith
  have hab_nn : 0 ≤ 2 * a * b := by positivity
  have hab_eq : 2 * a * b = |w.im| := by
    have h1 : |2 * a * b| = |w.im| := by rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, hab2]
    rwa [abs_of_nonneg hab_nn] at h1
  by_cases him : 0 ≤ w.im
  · refine ⟨⟨a, b⟩, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re]; linarith [ha2, hb2]
    · simp [Complex.mul_im]; rw [abs_of_nonneg him] at hab_eq; linarith
  · refine ⟨⟨a, -b⟩, Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re]; linarith [ha2, hb2]
    · simp [Complex.mul_im]; rw [abs_of_neg (lt_of_not_ge him)] at hab_eq; linarith

end OMA.P_mo_474316

open OMA.P_mo_474316 OMA.S_mo_474316 in
theorem OMA.solution : type_of% @OMA.S_mo_474316.main := by
  refine ⟨?_, conifold_iff_segre, ?_, segre_proj_iff, ?_, ?_, ?_, ?_⟩
  · intro u hu ⟨z1, z2, z3, z4⟩
    refine ⟨fun h => ⟨?_, ?_⟩, fun v => ?_, fun hnorm => ⟨?_, ?_⟩⟩
    · change (u * z1) * (u * z2) = (u * z3) * (u * z4)
      change z1 * z2 = z3 * z4 at h; linear_combination u ^ 2 * h
    · change (u * z1) * (u⁻¹ * z2) = (u * z3) * (u⁻¹ * z4)
      change z1 * z2 = z3 * z4 at h; field_simp [hu]; exact h
    · simp only [rhoDiag, rhoOpp, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · simp only [muDiag, rhoDiag, norm_mul, hnorm, one_mul]
    · simp only [muOpp, rhoOpp, norm_mul, norm_inv, hnorm, inv_one, one_mul]
  · rintro ⟨x0, x1⟩ ⟨y0, y1⟩
    simp only [muDiag, segre, norm_mul, mul_pow]
    ring
  · intro r hr ⟨z1, z2, z3, z4⟩ hcon hmu
    change z1 * z2 = z3 * z4 at hcon
    change ‖z1‖ ^ 2 + ‖z3‖ ^ 2 - ‖z2‖ ^ 2 - ‖z4‖ ^ 2 = r at hmu
    refine ⟨?_, ?_, ?_, fun u hu h1 => by field_simp [hu]⟩
    · by_contra h0; push Not at h0
      have hz1 : z1 = 0 := h0.1
      have hz3 : z3 = 0 := h0.2
      rw [hz1, hz3] at hmu
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, zero_sub] at hmu
      nlinarith [sq_nonneg ‖z2‖, sq_nonneg ‖z4‖]
    · intro h1 h2
      have h4 : z4 ≠ 0 := by
        intro h4z; rw [h4z, mul_zero] at hcon
        exact mul_ne_zero h1 h2 hcon
      field_simp [h1, h4]
      linear_combination -hcon
    · intro h1 h3
      apply Prod.ext
      · field_simp [h1]
      · field_simp [h1]; linear_combination hcon
  · rintro ⟨w1, w2, w3⟩
    constructor
    · intro h
      by_cases h1 : w1 = 0
      · subst h1
        have h3 : w3 = 0 := eq_zero_of_pow_eq_zero (by rw [← h, zero_mul])
        subst h3
        obtain ⟨y, hy⟩ := complex_exists_sq w2
        refine ⟨(0, y), ?_⟩
        simp [veronese, sq, hy]
      · obtain ⟨x, hx⟩ := complex_exists_sq w1
        have hx_ne : x ≠ 0 := fun h0 => h1 (by rw [← hx, h0, zero_mul])
        refine ⟨(x, w3 / x), ?_⟩
        simp only [veronese, Prod.mk.injEq]
        refine ⟨by rw [sq, hx], ?_, by field_simp [hx_ne]⟩
        field_simp [hx_ne]
        rw [show x ^ 2 = w1 by rw [sq, hx]]
        exact h.symm
    · rintro ⟨⟨x0, x1⟩, heq⟩
      simp only [veronese, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      ring
  · rintro ⟨x0, x1⟩ ⟨y0, y1⟩
    constructor
    · intro h
      simp only [veronese, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3⟩
      have hx : x0 = y0 ∨ x0 = -y0 := sq_eq_sq_iff_eq_or_eq_neg.mp h1
      have hy : x1 = y1 ∨ x1 = -y1 := sq_eq_sq_iff_eq_or_eq_neg.mp h2
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl rfl
      · by_cases hx0 : x0 = 0
        · subst hx0; exact Or.inr (Prod.ext (by simp) (by ring))
        · have hy1 : y1 = 0 := by
            have : 2 * (x0 * y1) = 0 := by linear_combination -h3
            exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))).resolve_left hx0
          exact Or.inl (Prod.ext rfl (by simp [hy1]))
      · by_cases hx1 : x1 = 0
        · exact Or.inr (Prod.ext (by ring) (by simp [hx1]))
        · have hy0 : y0 = 0 := by
            have : 2 * (y0 * x1) = 0 := by linear_combination -h3
            exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))).resolve_right hx1
          exact Or.inl (Prod.ext (by simp [hy0]) rfl)
      · exact Or.inr (Prod.ext (by ring) (by ring))
    · rintro (h | h)
      · rw [h]
      · rw [h]; simp [veronese]
  · intro t ht
    simpa [one_div] using hasDerivAt_inv ht
