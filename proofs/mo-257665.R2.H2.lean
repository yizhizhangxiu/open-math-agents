-- Credit: @GusEllerm
import OMAReductions.R_mo_257665_R2

namespace OMA.R_mo_257665_R2

open OMA.S_mo_257665 (Sphere)
open scoped Topology unitInterval

private def yCoord (u : I^(Fin 3)) (i : Fin 3) : ℝ :=
  2 * (u i : ℝ) - 1

private def tMax (u : I^(Fin 3)) : ℝ :=
  max |yCoord u 0| (max |yCoord u 1| |yCoord u 2|)

private def aVal (u : I^(Fin 3)) : ℝ :=
  1 - tMax u

private def sSq (u : I^(Fin 3)) : ℝ :=
  (yCoord u 0) ^ 2 + (yCoord u 1) ^ 2 + (yCoord u 2) ^ 2

private lemma max_div_pos (x y c : ℝ) (hc : 0 < c) :
    max x y / c = max (x / c) (y / c) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hc))]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hc))]

private lemma abs_yCoord_le_one (u : I^(Fin 3)) (i : Fin 3) : |yCoord u i| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ (u i : ℝ) := (u i).2.1
  have h1 : (u i : ℝ) ≤ 1 := (u i).2.2
  rw [yCoord, abs_le]
  constructor <;> linarith

private lemma tMax_le_one (u : I^(Fin 3)) : tMax u ≤ 1 := by
  exact max_le (abs_yCoord_le_one u 0) (max_le (abs_yCoord_le_one u 1) (abs_yCoord_le_one u 2))

private lemma tMax_eq_one_iff (u : I^(Fin 3)) :
    tMax u = 1 ↔ u ∈ Cube.boundary (Fin 3) := by
  have hle : ∀ i : Fin 3, |yCoord u i| ≤ 1 := abs_yCoord_le_one u
  have hmem : u ∈ Cube.boundary (Fin 3) ↔ ∃ i : Fin 3, (u i : ℝ) = 0 ∨ (u i : ℝ) = 1 := by
    change (∃ i : Fin 3, u i = 0 ∨ u i = 1) ↔ _
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact ⟨i, Or.inl (congrArg Subtype.val hi)⟩
      · exact ⟨i, Or.inr (congrArg Subtype.val hi)⟩
    · rintro ⟨i, hi | hi⟩
      · exact ⟨i, Or.inl (Subtype.ext hi)⟩
      · exact ⟨i, Or.inr (Subtype.ext hi)⟩
  rw [hmem]
  have h1 : ∀ i : Fin 3, |yCoord u i| = 1 ↔ (u i : ℝ) = 0 ∨ (u i : ℝ) = 1 := by
    intro i
    have h0 : (0 : ℝ) ≤ (u i : ℝ) := (u i).2.1
    have h1' : (u i : ℝ) ≤ 1 := (u i).2.2
    rw [yCoord, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hmax : tMax u = 1 ↔ |yCoord u 0| = 1 ∨ |yCoord u 1| = 1 ∨ |yCoord u 2| = 1 := by
    unfold tMax
    constructor
    · intro h
      have h0 := hle 0; have h1' := hle 1; have h2 := hle 2
      by_contra hne
      push Not at hne
      have : max |yCoord u 0| (max |yCoord u 1| |yCoord u 2|) < 1 :=
        max_lt (lt_of_le_of_ne h0 hne.1)
          (max_lt (lt_of_le_of_ne h1' hne.2.1) (lt_of_le_of_ne h2 hne.2.2))
      linarith
    · rintro (h | h | h)
      · exact le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2))) (h ▸ le_max_left _ _)
      · exact le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2)))
          (le_trans (h ▸ le_max_left _ _) (le_max_right _ _))
      · exact le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2)))
          (le_trans (h ▸ le_max_right _ _) (le_max_right _ _))
  rw [hmax, h1 0, h1 1, h1 2]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

private lemma denom_pos (u : I^(Fin 3)) : 0 < (aVal u) ^ 2 + sSq u := by
  by_cases ha : aVal u = 0
  · have ht : tMax u = 1 := by unfold aVal at ha; linarith
    have hsq : (tMax u) ^ 2 ≤ sSq u := by
      unfold tMax sSq
      have h0 : |yCoord u 0| ^ 2 = (yCoord u 0) ^ 2 := sq_abs _
      have h1 : |yCoord u 1| ^ 2 = (yCoord u 1) ^ 2 := sq_abs _
      have h2 : |yCoord u 2| ^ 2 = (yCoord u 2) ^ 2 := sq_abs _
      rcases le_total |yCoord u 1| |yCoord u 2| with h12 | h21
      · rw [max_eq_right h12]
        rcases le_total |yCoord u 0| |yCoord u 2| with h02 | h20
        · rw [max_eq_right h02, h2]; nlinarith [sq_nonneg (yCoord u 0), sq_nonneg (yCoord u 1)]
        · rw [max_eq_left h20, h0]; nlinarith [sq_nonneg (yCoord u 1), sq_nonneg (yCoord u 2)]
      · rw [max_eq_left h21]
        rcases le_total |yCoord u 0| |yCoord u 1| with h01 | h10
        · rw [max_eq_right h01, h1]; nlinarith [sq_nonneg (yCoord u 0), sq_nonneg (yCoord u 2)]
        · rw [max_eq_left h10, h0]; nlinarith [sq_nonneg (yCoord u 1), sq_nonneg (yCoord u 2)]
    rw [ht] at hsq
    nlinarith [sq_nonneg (aVal u)]
  · have hs : 0 ≤ sSq u := by
      unfold sSq; positivity
    have ha2 : 0 < (aVal u) ^ 2 := sq_pos_of_ne_zero ha
    linarith

private noncomputable def rVec (u : I^(Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u),
    2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u),
    2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u),
    ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u)
  ]

private lemma norm_rVec (u : I^(Fin 3)) : ‖rVec u‖ = 1 := by
  have hd : (aVal u) ^ 2 + sSq u ≠ 0 := ne_of_gt (denom_pos u)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 4, ‖rVec u i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_four]
    change |2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u)| ^ 2 +
        |2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u)| ^ 2 +
        |2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u)| ^ 2 +
        |((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u)| ^ 2 = 1
    simp only [sq_abs]
    unfold sSq at hd ⊢
    field_simp [hd]
    ring
  rw [hsum, Real.sqrt_one]

private lemma continuous_rVec : Continuous rVec := by
  have hc_y : ∀ i : Fin 3, Continuous (fun u : I^(Fin 3) => yCoord u i) := fun i => by
    unfold yCoord
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  have hc_t : Continuous tMax :=
    (hc_y 0).abs.max ((hc_y 1).abs.max (hc_y 2).abs)
  have hc_a : Continuous aVal := continuous_const.sub hc_t
  have hc_s : Continuous sSq :=
    (((hc_y 0).pow 2).add ((hc_y 1).pow 2)).add ((hc_y 2).pow 2)
  have hc_d : Continuous (fun u : I^(Fin 3) => (aVal u) ^ 2 + sSq u) :=
    (hc_a.pow 2).add hc_s
  have hne : ∀ u : I^(Fin 3), (aVal u) ^ 2 + sSq u ≠ 0 := fun u => ne_of_gt (denom_pos u)
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((continuous_const.mul hc_a).mul (hc_y 0)).div hc_d hne
  · exact ((continuous_const.mul hc_a).mul (hc_y 1)).div hc_d hne
  · exact ((continuous_const.mul hc_a).mul (hc_y 2)).div hc_d hne
  · exact ((hc_a.pow 2).sub hc_s).div hc_d hne

private noncomputable def southPole : Sphere 3 :=
  ⟨WithLp.toLp 2 ![0, 0, 0, -1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    change Real.sqrt (|(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 + |(-1 : ℝ)| ^ 2) = 1
    norm_num⟩

private noncomputable def rMap : C(I^(Fin 3), Sphere 3) :=
  ⟨fun u => ⟨rVec u, mem_sphere_zero_iff_norm.mpr (norm_rVec u)⟩,
    continuous_rVec.subtype_mk _⟩

private lemma rMap_eq_south_iff (u : I^(Fin 3)) :
    rMap u = southPole ↔ u ∈ Cube.boundary (Fin 3) := by
  have hd : 0 < (aVal u) ^ 2 + sSq u := denom_pos u
  have hd0 : (aVal u) ^ 2 + sSq u ≠ 0 := ne_of_gt hd
  constructor
  · intro h
    have h3 : ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = -1 := by
      exact congrArg (fun p : Sphere 3 => p.val 3) h
    have ha0 : aVal u = 0 := by
      have hmul : (aVal u) ^ 2 - sSq u = -((aVal u) ^ 2 + sSq u) := by
        rw [div_eq_iff hd0] at h3; linarith
      have ha2 : (aVal u) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ha2
    have ht1 : tMax u = 1 := by unfold aVal at ha0; linarith
    exact (tMax_eq_one_iff u).mp ht1
  · intro hu
    have ht1 : tMax u = 1 := (tMax_eq_one_iff u).mpr hu
    have ha0 : aVal u = 0 := by unfold aVal; linarith
    apply Subtype.ext
    ext i
    fin_cases i
    · change 2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u) = 0
      simp [ha0]
    · change 2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u) = 0
      simp [ha0]
    · change 2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u) = 0
      simp [ha0]
    · change ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = -1
      have hs0 : sSq u ≠ 0 := by
        have := denom_pos u; rw [ha0] at this; linarith
      rw [ha0]; field_simp [hs0]; ring

private lemma rMap_fib (u v : I^(Fin 3)) (h : rMap u = rMap v) :
    u = v ∨ (u ∈ Cube.boundary (Fin 3) ∧ v ∈ Cube.boundary (Fin 3)) := by
  by_cases hu : u ∈ Cube.boundary (Fin 3)
  · right
    refine ⟨hu, (rMap_eq_south_iff v).mp ?_⟩
    rw [← h]
    exact (rMap_eq_south_iff u).mpr hu
  · left
    have hv : v ∉ Cube.boundary (Fin 3) := by
      intro hv'
      exact hu ((rMap_eq_south_iff u).mp (h.trans ((rMap_eq_south_iff v).mpr hv')))
    have hau : 0 < aVal u := by
      have hle := tMax_le_one u
      have hne : tMax u ≠ 1 := fun ht => hu ((tMax_eq_one_iff u).mp ht)
      unfold aVal; linarith [lt_of_le_of_ne hle hne]
    have hav : 0 < aVal v := by
      have hle := tMax_le_one v
      have hne : tMax v ≠ 1 := fun ht => hv ((tMax_eq_one_iff v).mp ht)
      unfold aVal; linarith [lt_of_le_of_ne hle hne]
    have hdu : (aVal u) ^ 2 + sSq u ≠ 0 := ne_of_gt (denom_pos u)
    have hdv : (aVal v) ^ 2 + sSq v ≠ 0 := ne_of_gt (denom_pos v)
    have hcoord : ∀ k : Fin 4, (rVec u) k = (rVec v) k := fun k =>
      congrArg (fun p : Sphere 3 => p.val k) h
    have h3 : ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) =
        ((aVal v) ^ 2 - sSq v) / ((aVal v) ^ 2 + sSq v) := hcoord 3
    have h1p_u : 1 + ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) =
        2 * (aVal u) ^ 2 / ((aVal u) ^ 2 + sSq u) := by
      field_simp [hdu]; ring
    have h1p_v : 1 + ((aVal v) ^ 2 - sSq v) / ((aVal v) ^ 2 + sSq v) =
        2 * (aVal v) ^ 2 / ((aVal v) ^ 2 + sSq v) := by
      field_simp [hdv]; ring
    have h1p_eq : 2 * (aVal u) ^ 2 / ((aVal u) ^ 2 + sSq u) =
        2 * (aVal v) ^ 2 / ((aVal v) ^ 2 + sSq v) := by
      rw [← h1p_u, ← h1p_v, h3]
    have hratio : ∀ i : Fin 3, yCoord u i / aVal u = yCoord v i / aVal v := by
      intro i
      have hi : 2 * aVal u * yCoord u i / ((aVal u) ^ 2 + sSq u) =
          2 * aVal v * yCoord v i / ((aVal v) ^ 2 + sSq v) := by
        fin_cases i
        · exact hcoord 0
        · exact hcoord 1
        · exact hcoord 2
      have hdiv := congrArg₂ (· / ·) hi h1p_eq
      have hau0 : aVal u ≠ 0 := ne_of_gt hau
      have hav0 : aVal v ≠ 0 := ne_of_gt hav
      have hleft : (2 * aVal u * yCoord u i / ((aVal u) ^ 2 + sSq u)) /
          (2 * (aVal u) ^ 2 / ((aVal u) ^ 2 + sSq u)) = yCoord u i / aVal u := by
        field_simp [hdu, hau0]
      have hright : (2 * aVal v * yCoord v i / ((aVal v) ^ 2 + sSq v)) /
          (2 * (aVal v) ^ 2 / ((aVal v) ^ 2 + sSq v)) = yCoord v i / aVal v := by
        field_simp [hdv, hav0]
      rw [hleft, hright] at hdiv
      exact hdiv
    have habs : ∀ i : Fin 3, |yCoord u i| / aVal u = |yCoord v i| / aVal v := fun i => by
      have := congrArg abs (hratio i)
      rwa [abs_div, abs_div, abs_of_pos hau, abs_of_pos hav] at this
    have htmax_ratio : tMax u / aVal u = tMax v / aVal v := by
      unfold tMax
      rw [max_div_pos _ _ _ hau, max_div_pos _ _ _ hau,
          max_div_pos _ _ _ hav, max_div_pos _ _ _ hav,
          habs 0, habs 1, habs 2]
    have hteq : tMax u = tMax v := by
      have hau0 : aVal u ≠ 0 := ne_of_gt hau
      have hav0 : aVal v ≠ 0 := ne_of_gt hav
      rw [div_eq_div_iff hau0 hav0] at htmax_ratio
      unfold aVal at htmax_ratio
      linarith
    have haeq : aVal u = aVal v := by unfold aVal; linarith
    funext i
    apply Subtype.ext
    have hy : yCoord u i = yCoord v i := by
      have hi := hratio i
      rw [haeq, div_left_inj' (ne_of_gt hav)] at hi
      exact hi
    unfold yCoord at hy
    linarith

private lemma rMap_surj : Function.Surjective rMap := by
  intro q
  have hnorm : (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 + (q.val 3) ^ 2 = 1 := by
    have hn : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
    have hsq := congrArg (fun x : ℝ => x ^ 2) hn
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_four] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  by_cases hq3 : q.val 3 = -1
  · let u0 : I^(Fin 3) := fun _ => ⟨0, by norm_num, by norm_num⟩
    refine ⟨u0, ?_⟩
    have hu0 : u0 ∈ Cube.boundary (Fin 3) := by
      exact ⟨0, Or.inl rfl⟩
    rw [(rMap_eq_south_iff u0).mpr hu0]
    have hq0 : q.val 0 = 0 := by nlinarith
    have hq1 : q.val 1 = 0 := by nlinarith
    have hq2 : q.val 2 = 0 := by nlinarith
    apply Subtype.ext
    ext i
    fin_cases i
    · change (0 : ℝ) = q.val 0; linarith
    · change (0 : ℝ) = q.val 1; linarith
    · change (0 : ℝ) = q.val 2; linarith
    · change (-1 : ℝ) = q.val 3; linarith
  · have hq3_gt : -1 < q.val 3 := by
      have : (q.val 3) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (q.val 0), sq_nonneg (q.val 1), sq_nonneg (q.val 2)]
      have hge : -1 ≤ q.val 3 := by nlinarith
      exact lt_of_le_of_ne hge (Ne.symm hq3)
    have hp : 0 < 1 + q.val 3 := by linarith
    let w : Fin 3 → ℝ := fun i => q.val i.castSucc / (1 + q.val 3)
    let M : ℝ := max |w 0| (max |w 1| |w 2|)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have h1M : 0 < 1 + M := by linarith
    let y : Fin 3 → ℝ := fun i => w i / (1 + M)
    have hy_abs : ∀ i : Fin 3, |y i| ≤ M / (1 + M) := fun i => by
      rw [show y i = w i / (1 + M) from rfl, abs_div, abs_of_pos h1M]
      apply div_le_div_of_nonneg_right _ (le_of_lt h1M)
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hMlt : M / (1 + M) < 1 := by
      rw [div_lt_one h1M]; linarith
    let u : I^(Fin 3) := fun i => ⟨(y i + 1) / 2, by
      have hi := abs_le.mp (le_trans (hy_abs i) (le_of_lt hMlt))
      constructor <;> linarith⟩
    refine ⟨u, ?_⟩
    have hyu : ∀ i : Fin 3, yCoord u i = y i := fun i => by
      simp [yCoord, u]; ring
    have htmax : tMax u = M / (1 + M) := by
      unfold tMax
      rw [hyu 0, hyu 1, hyu 2]
      simp only [y, abs_div, abs_of_pos h1M]
      rw [← max_div_pos _ _ _ h1M, ← max_div_pos _ _ _ h1M]
    have ha : aVal u = 1 / (1 + M) := by
      unfold aVal; rw [htmax]; field_simp [ne_of_gt h1M]; ring
    have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = (1 - q.val 3) / (1 + q.val 3) := by
      simp only [w]
      have h012 : (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 = 1 - (q.val 3) ^ 2 := by linarith
      have hp0 : 1 + q.val 3 ≠ 0 := ne_of_gt hp
      field_simp [hp0]
      change (q.val 0) ^ 2 + (q.val 1) ^ 2 + (q.val 2) ^ 2 = (1 + q.val 3) * (1 - q.val 3)
      nlinarith
    have hssq : sSq u = ((1 - q.val 3) / (1 + q.val 3)) / (1 + M) ^ 2 := by
      unfold sSq
      rw [hyu 0, hyu 1, hyu 2]
      simp only [y]
      have h1M0 : 1 + M ≠ 0 := ne_of_gt h1M
      rw [← hw_sq]
      field_simp [h1M0]
    have hden : (aVal u) ^ 2 + sSq u = (2 / (1 + q.val 3)) / (1 + M) ^ 2 := by
      rw [ha, hssq]
      have h1M0 : 1 + M ≠ 0 := ne_of_gt h1M
      have hp0 : 1 + q.val 3 ≠ 0 := ne_of_gt hp
      field_simp [h1M0, hp0]
      ring
    have h1M0 : 1 + M ≠ 0 := ne_of_gt h1M
    have hp0 : 1 + q.val 3 ≠ 0 := ne_of_gt hp
    apply Subtype.ext
    ext i
    fin_cases i
    · change 2 * aVal u * yCoord u 0 / ((aVal u) ^ 2 + sSq u) = q.val 0
      rw [hden, ha, hyu 0]; simp only [y, w]; field_simp [h1M0, hp0]; rfl
    · change 2 * aVal u * yCoord u 1 / ((aVal u) ^ 2 + sSq u) = q.val 1
      rw [hden, ha, hyu 1]; simp only [y, w]; field_simp [h1M0, hp0]; rfl
    · change 2 * aVal u * yCoord u 2 / ((aVal u) ^ 2 + sSq u) = q.val 2
      rw [hden, ha, hyu 2]; simp only [y, w]; field_simp [h1M0, hp0]; rfl
    · change ((aVal u) ^ 2 - sSq u) / ((aVal u) ^ 2 + sSq u) = q.val 3
      rw [hden, ha, hssq]; field_simp [h1M0, hp0]; ring

end OMA.R_mo_257665_R2

theorem OMA.solution : OMA.R_mo_257665_R2.H2 :=
  ⟨OMA.R_mo_257665_R2.southPole, OMA.R_mo_257665_R2.rMap,
   OMA.R_mo_257665_R2.rMap_surj, OMA.R_mo_257665_R2.rMap_eq_south_iff,
   OMA.R_mo_257665_R2.rMap_fib⟩
