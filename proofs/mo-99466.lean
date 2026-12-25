import OMAStatements.S_mo_99466
import Mathlib

open OMA.S_mo_99466

private lemma cone_rad_nonneg (r1 r2 θ : ℝ) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) :
    0 ≤ r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos θ := by
  have hc : Real.cos θ ≤ 1 := Real.cos_le_one θ
  nlinarith [sq_nonneg (r1 - r2), mul_nonneg h1 h2]

private lemma euc2_tri (x1 y1 x2 y2 x3 y3 : ℝ) :
    Real.sqrt ((x1 - x3) ^ 2 + (y1 - y3) ^ 2) ≤
      Real.sqrt ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) +
      Real.sqrt ((x2 - x3) ^ 2 + (y2 - y3) ^ 2) := by
  set a := (x1 - x2) ^ 2 + (y1 - y2) ^ 2
  set b := (x2 - x3) ^ 2 + (y2 - y3) ^ 2
  set c := (x1 - x3) ^ 2 + (y1 - y3) ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hcs : ((x1 - x2) * (x2 - x3) + (y1 - y2) * (y2 - y3)) ^ 2 ≤ a * b := by
    have hnn : 0 ≤ ((x1 - x2) * (y2 - y3) - (y1 - y2) * (x2 - x3)) ^ 2 := sq_nonneg _
    dsimp only [a, b]; nlinarith
  have hcross : (x1 - x2) * (x2 - x3) + (y1 - y2) * (y2 - y3) ≤ Real.sqrt a * Real.sqrt b := by
    have hprod : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have hsq : c ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have hexp : c = a + b + 2 * ((x1 - x2) * (x2 - x3) + (y1 - y2) * (y2 - y3)) := by
      dsimp only [a, b, c]; ring
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩

theorem OMA.solution : type_of% @OMA.S_mo_99466.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Cone metric basic axioms
    intro X d r1 r2 lam x1 x2 hnn hsym hdef hr1 hr2 hlam
    have hpos : 0 ≤ coneDist d r1 x1 r2 x2 := Real.sqrt_nonneg _
    have hcomm : coneDist d r1 x1 r2 x2 = coneDist d r2 x2 r1 x1 := by
      unfold coneDist; rw [hsym x1 x2]; congr 1; ring
    have hapex : coneDist d 0 x1 r2 x2 = r2 := by
      unfold coneDist; simp [Real.sqrt_sq hr2]
    have hscale : coneDist d (lam * r1) x1 (lam * r2) x2 = lam * coneDist d r1 x1 r2 x2 := by
      unfold coneDist
      have hrad : (lam * r1) ^ 2 + (lam * r2) ^ 2 -
            2 * (lam * r1) * (lam * r2) * Real.cos (min (d x1 x2) Real.pi) =
          lam ^ 2 * (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos (min (d x1 x2) Real.pi)) := by ring
      rw [hrad, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
    have hdz : coneDist d r1 x1 r2 x2 = 0 ↔ (r1 = 0 ∧ r2 = 0) ∨ (r1 = r2 ∧ x1 = x2) := by
      unfold coneDist
      rw [Real.sqrt_eq_zero (cone_rad_nonneg r1 r2 _ hr1 hr2)]
      constructor
      · intro h0
        have hc_le : Real.cos (min (d x1 x2) Real.pi) ≤ 1 := Real.cos_le_one _
        have hsq0 : (r1 - r2) ^ 2 = 0 := by nlinarith [mul_nonneg hr1 hr2]
        have hreq : r1 = r2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        subst hreq
        by_cases hr0 : r1 = 0
        · exact Or.inl ⟨hr0, hr0⟩
        · right; refine ⟨rfl, ?_⟩
          have hc1 : Real.cos (min (d x1 x2) Real.pi) = 1 := by
            have : r1 ^ 2 * (1 - Real.cos (min (d x1 x2) Real.pi)) = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hr0)
            linarith
          have hmin_mem : min (d x1 x2) Real.pi ∈ Set.Icc 0 Real.pi :=
            ⟨le_min (hnn x1 x2) Real.pi_pos.le, min_le_right _ _⟩
          have hmin0 : min (d x1 x2) Real.pi = 0 := by
            by_contra hne
            have hlt : 0 < min (d x1 x2) Real.pi := lt_of_le_of_ne hmin_mem.1 (Ne.symm hne)
            have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hmin_mem hlt
            rw [Real.cos_zero] at this; linarith
          have hd0 : d x1 x2 = 0 := by
            rcases min_cases (d x1 x2) Real.pi with ⟨hm, _⟩ | ⟨hm, _⟩
            · linarith
            · linarith [Real.pi_pos]
          exact (hdef x1 x2).mp hd0
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · ring
        · rw [(hdef x1 x1).mpr rfl, min_eq_left Real.pi_pos.le, Real.cos_zero]; ring
    exact ⟨hpos, hcomm, hapex, hscale, hdz⟩
  · -- (2) Full triangle inequality on C(X)
    intro X d r1 r2 r3 x1 x2 x3 hnn _ htri hr1 hr2 hr3
    set θ12 : ℝ := min (d x1 x2) Real.pi
    set θ23 : ℝ := min (d x2 x3) Real.pi
    set θ13 : ℝ := min (d x1 x3) Real.pi
    have hθ12_nn : 0 ≤ θ12 := le_min (hnn x1 x2) Real.pi_pos.le
    have hθ23_nn : 0 ≤ θ23 := le_min (hnn x2 x3) Real.pi_pos.le
    have hθ13_nn : 0 ≤ θ13 := le_min (hnn x1 x3) Real.pi_pos.le
    have hθ12_le : θ12 ≤ Real.pi := min_le_right _ _
    have hθ23_le : θ23 ≤ Real.pi := min_le_right _ _
    have hθ13_le : θ13 ≤ Real.pi := min_le_right _ _
    by_cases hsum : Real.pi ≤ θ12 + θ23
    · -- Case 1: θ12 + θ23 ≥ π, use Euclidean realization with angle(p1, p3) = π
      -- Wait: actually simpler! d_C(p1, p3) ≤ r1 + r3, and if θ12+θ23≥π then p1=(-r1,0), p3=(r3,0), p2=(r2 cos(π-θ12), r2 sin(π-θ12))
      have h13_le : coneDist d r1 x1 r3 x3 ≤ r1 + r3 := by
        unfold coneDist
        refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
        have hc : -1 ≤ Real.cos θ13 := Real.neg_one_le_cos θ13
        nlinarith [mul_nonneg hr1 hr3]
      let p1x : ℝ := -r1
      let p1y : ℝ := 0
      let p2x : ℝ := r2 * Real.cos (Real.pi - θ12)
      let p2y : ℝ := r2 * Real.sin (Real.pi - θ12)
      let p3x : ℝ := r3
      let p3y : ℝ := 0
      have hd13 : Real.sqrt ((p1x - p3x) ^ 2 + (p1y - p3y) ^ 2) = r1 + r3 := by
        dsimp only [p1x, p1y, p3x, p3y]
        rw [show (-r1 - r3) ^ 2 + (0 - 0) ^ 2 = (r1 + r3) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hd12 : Real.sqrt ((p1x - p2x) ^ 2 + (p1y - p2y) ^ 2) = coneDist d r1 x1 r2 x2 := by
        unfold coneDist; congr 1
        dsimp only [p1x, p1y, p2x, p2y]
        have hsc := Real.sin_sq_add_cos_sq (Real.pi - θ12)
        rw [Real.cos_pi_sub] at *
        nlinarith
      have hd23 : Real.sqrt ((p2x - p3x) ^ 2 + (p2y - p3y) ^ 2) ≤ coneDist d r2 x2 r3 x3 := by
        unfold coneDist; refine Real.sqrt_le_sqrt ?_
        dsimp only [p2x, p2y, p3x, p3y]
        have hsc := Real.sin_sq_add_cos_sq (Real.pi - θ12)
        have hcle : Real.cos θ23 ≤ Real.cos (Real.pi - θ12) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hθ23_nn, hθ23_le⟩ (by linarith)
        nlinarith [mul_nonneg hr2 hr3]
      calc coneDist d r1 x1 r3 x3 ≤ r1 + r3 := h13_le
        _ = Real.sqrt ((p1x - p3x) ^ 2 + (p1y - p3y) ^ 2) := hd13.symm
        _ ≤ Real.sqrt ((p1x - p2x) ^ 2 + (p1y - p2y) ^ 2) +
              Real.sqrt ((p2x - p3x) ^ 2 + (p2y - p3y) ^ 2) := euc2_tri _ _ _ _ _ _
        _ ≤ coneDist d r1 x1 r2 x2 + coneDist d r2 x2 r3 x3 := by rw [hd12]; linarith
    · -- Case 2: θ12 + θ23 < π, so θ13 ≤ θ12 + θ23 < π
      push Not at hsum
      have hθ13_tri : θ13 ≤ θ12 + θ23 := by
        calc min (d x1 x3) Real.pi ≤ d x1 x3 := min_le_left _ _
          _ ≤ d x1 x2 + d x2 x3 := htri x1 x2 x3
          _ = θ12 + θ23 := by
              have h1 : d x1 x2 ≤ Real.pi := by
                rcases min_cases (d x1 x2) Real.pi with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · linarith
              have h2 : d x2 x3 ≤ Real.pi := by
                rcases min_cases (d x2 x3) Real.pi with ⟨_, h⟩ | ⟨h, _⟩
                · exact h
                · linarith
              dsimp only [θ12, θ23]; rw [min_eq_left h1, min_eq_left h2]
      let p1x : ℝ := r1
      let p1y : ℝ := 0
      let p2x : ℝ := r2 * Real.cos θ12
      let p2y : ℝ := r2 * Real.sin θ12
      let p3x : ℝ := r3 * Real.cos (θ12 + θ23)
      let p3y : ℝ := r3 * Real.sin (θ12 + θ23)
      have hcos_le : Real.cos (θ12 + θ23) ≤ Real.cos θ13 :=
        Real.strictAntiOn_cos.antitoneOn ⟨hθ13_nn, hθ13_le⟩ ⟨by linarith, hsum.le⟩ hθ13_tri
      have hd13 : coneDist d r1 x1 r3 x3 ≤ Real.sqrt ((p1x - p3x) ^ 2 + (p1y - p3y) ^ 2) := by
        unfold coneDist; refine Real.sqrt_le_sqrt ?_
        dsimp only [p1x, p1y, p3x, p3y]
        have hsc := Real.sin_sq_add_cos_sq (θ12 + θ23)
        nlinarith [mul_nonneg hr1 hr3]
      have hd12 : Real.sqrt ((p1x - p2x) ^ 2 + (p1y - p2y) ^ 2) = coneDist d r1 x1 r2 x2 := by
        unfold coneDist; congr 1
        dsimp only [p1x, p1y, p2x, p2y]
        have hsc := Real.sin_sq_add_cos_sq θ12
        nlinarith
      have hd23 : Real.sqrt ((p2x - p3x) ^ 2 + (p2y - p3y) ^ 2) = coneDist d r2 x2 r3 x3 := by
        unfold coneDist; congr 1
        dsimp only [p2x, p2y, p3x, p3y]
        have hsc1 := Real.sin_sq_add_cos_sq θ12
        have hsc2 := Real.sin_sq_add_cos_sq (θ12 + θ23)
        have hsub : Real.cos θ23 = Real.cos (θ12 + θ23) * Real.cos θ12 + Real.sin (θ12 + θ23) * Real.sin θ12 := by
          conv_lhs => rw [show θ23 = (θ12 + θ23) - θ12 by ring]
          rw [Real.cos_sub]
        dsimp only [θ23] at hsc2 hsub ⊢
        linear_combination r2 ^ 2 * hsc1 + r3 ^ 2 * hsc2 + 2 * r2 * r3 * hsub
      calc coneDist d r1 x1 r3 x3
          ≤ Real.sqrt ((p1x - p3x) ^ 2 + (p1y - p3y) ^ 2) := hd13
        _ ≤ Real.sqrt ((p1x - p2x) ^ 2 + (p1y - p2y) ^ 2) +
              Real.sqrt ((p2x - p3x) ^ 2 + (p2y - p3y) ^ 2) := euc2_tri _ _ _ _ _ _
        _ = coneDist d r1 x1 r2 x2 + coneDist d r2 x2 r3 x3 := by rw [hd12, hd23]
  · -- (3) Two distinct metric midpoints on cone over S^1 of circumference pi
    dsimp only
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : ((1 / Real.sqrt 2 : ℝ), Real.pi / 4) ≠ ((1 / Real.sqrt 2 : ℝ), 3 * Real.pi / 4) := by
      intro h; have := congr_arg Prod.snd h; linarith [Real.pi_pos]
    have hd_abs : ∀ a b : ℝ, 0 ≤ b - a → b - a ≤ Real.pi / 2 → circDistPi a b = b - a := by
      intro a b h0 hle; unfold circDistPi
      rw [show |a - b| = b - a by rw [abs_sub_comm, abs_of_nonneg h0], min_eq_left (by linarith)]
    have h_uv : coneDist circDistPi 1 0 1 (Real.pi / 2) = Real.sqrt 2 := by
      unfold coneDist
      rw [hd_abs 0 (Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith),
        sub_zero, min_eq_left (by linarith [Real.pi_pos]), Real.cos_pi_div_two]
      congr 1; ring
    have h_half : ∀ r a b : ℝ, circDistPi a b = Real.pi / 4 →
        coneDist circDistPi 1 a (1 / Real.sqrt 2) b = Real.sqrt 2 / 2 := by
      intro _ a b hcd; unfold coneDist
      rw [hcd, min_eq_left (by linarith [Real.pi_pos]), Real.cos_pi_div_four]
      have hrad : (1 : ℝ) ^ 2 + (1 / Real.sqrt 2) ^ 2 -
            2 * 1 * (1 / Real.sqrt 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2 / 2) ^ 2 := by
        field_simp [hsq2_pos.ne']; nlinarith
      rw [hrad, Real.sqrt_sq (by positivity)]
    have h_half' : ∀ a b : ℝ, circDistPi a b = Real.pi / 4 →
        coneDist circDistPi (1 / Real.sqrt 2) a 1 b = Real.sqrt 2 / 2 := by
      intro a b hcd; unfold coneDist
      rw [hcd, min_eq_left (by linarith [Real.pi_pos]), Real.cos_pi_div_four]
      have hrad : (1 / Real.sqrt 2) ^ 2 + (1 : ℝ) ^ 2 -
            2 * (1 / Real.sqrt 2) * 1 * (Real.sqrt 2 / 2) = (Real.sqrt 2 / 2) ^ 2 := by
        field_simp [hsq2_pos.ne']; nlinarith
      rw [hrad, Real.sqrt_sq (by positivity)]
    have hc1 : circDistPi 0 (Real.pi / 4) = Real.pi / 4 := by
      simpa using hd_abs 0 (Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hc2 : circDistPi (Real.pi / 4) (Real.pi / 2) = Real.pi / 4 := by
      have := hd_abs (Real.pi / 4) (Real.pi / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      linarith
    have hc3 : circDistPi 0 (3 * Real.pi / 4) = Real.pi / 4 := by
      unfold circDistPi
      rw [show |0 - 3 * Real.pi / 4| = 3 * Real.pi / 4 by
            rw [zero_sub, abs_neg, abs_of_pos (by linarith [Real.pi_pos])],
        min_eq_right (by linarith [Real.pi_pos])]
      ring
    have hc4 : circDistPi (3 * Real.pi / 4) (Real.pi / 2) = Real.pi / 4 := by
      unfold circDistPi
      rw [show |3 * Real.pi / 4 - Real.pi / 2| = Real.pi / 4 by
            rw [abs_of_pos (by linarith [Real.pi_pos])]; ring,
        min_eq_left (by linarith [Real.pi_pos])]
    exact ⟨hne, h_uv, h_half 1 _ _ hc1, h_half' _ _ hc2, h_half 1 _ _ hc3, h_half' _ _ hc4⟩
