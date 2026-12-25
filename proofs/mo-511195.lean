import OMAStatements.S_mo_511195
import Mathlib

open OMA.S_mo_511195

theorem OMA.solution : type_of% @OMA.S_mo_511195.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Uniqueness of multiplier-1 parabolic cusp (z0 = 1/2, c = 1/4)
    intro c z0
    have hd : deriv (quadF c) z0 = 2 * z0 := by
      unfold quadF
      have h := (hasDerivAt_pow 2 z0).add_const c
      simp [h.deriv]
    rw [hd]; unfold quadF
    constructor
    · rintro ⟨hfix, hder⟩
      have hz : z0 = 1 / 2 := by linear_combination hder / 2
      refine ⟨hz, ?_⟩
      rw [hz] at hfix; linear_combination hfix
    · rintro ⟨rfl, rfl⟩; norm_num
  · -- (2) Conjugacy to Fatou normal form g(w) = w + w^2
    intro w
    refine ⟨by unfold quadR fatouG; ring, by unfold fatouG; ring, ?_⟩
    unfold fatouG
    have h := (hasDerivAt_id' (0 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
    simp [h.deriv]
  · -- (3) Repelling direction w0 > 0 escapes strictly to +infty
    intro w0 hw0
    have hlb : ∀ n : ℕ, w0 + (n : ℝ) * w0 ^ 2 ≤ fatouG^[n] w0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set x := fatouG^[n] w0
        have hpos : w0 ≤ x := by nlinarith [sq_nonneg w0]
        change w0 + ((n + 1 : ℕ) : ℝ) * w0 ^ 2 ≤ x + x ^ 2
        push_cast; nlinarith
    have hmono : StrictMono (fun n : ℕ => fatouG^[n] w0) :=
      strictMono_nat_of_lt_succ fun n => by
        rw [Function.iterate_succ_apply']
        set x := fatouG^[n] w0
        have hpos : 0 < x := lt_of_lt_of_le (by positivity) (hlb n)
        change x < x + x ^ 2
        nlinarith [sq_pos_of_pos hpos]
    have hlim : Filter.Tendsto (fun n : ℕ => fatouG^[n] w0) Filter.atTop Filter.atTop := by
      have hlin : Filter.Tendsto (fun n : ℕ => w0 + (n : ℝ) * w0 ^ 2) Filter.atTop Filter.atTop :=
        ((Filter.Tendsto.atTop_mul_const (sq_pos_of_pos hw0) tendsto_natCast_atTop_atTop).atTop_add
          (tendsto_const_nhds (x := w0))).congr fun n => by ring
      exact Filter.tendsto_atTop_mono hlb hlin
    exact ⟨hmono, hlim⟩
  · -- (4) Attracting Fatou petal -1 < w0 < 0 with exact O(1/n) rate
    intro w0 hgt hlt
    have hstep : ∀ w : ℝ, -1 < w → w < 0 →
        -1 < fatouG w ∧ fatouG w < 0 ∧ w < fatouG w ∧ 1 / (-w) + 1 ≤ 1 / (-fatouG w) :=
      fun w hw1 hw2 => by
        unfold fatouG
        have hgw : w + w ^ 2 = w * (1 + w) := by ring
        have h1w : 0 < 1 + w := by linarith
        have h1w_lt : 1 + w < 1 := by linarith
        have hneg_w : 0 < -w := by linarith
        have hlo : -1 < w + w ^ 2 := by nlinarith [sq_nonneg w]
        have hhi : w + w ^ 2 < 0 := by rw [hgw]; nlinarith
        have hinc : w < w + w ^ 2 := by nlinarith [sq_pos_of_ne_zero (by linarith : w ≠ 0)]
        have hrate : 1 / (-w) + 1 ≤ 1 / (-(w + w ^ 2)) := by
          have hd1 : 0 < -w := hneg_w
          have hd2 : 0 < -(w + w ^ 2) := by linarith
          rw [show 1 / (-w) + 1 = (1 - w) / (-w) by
                have hwne : w ≠ 0 := by linarith
                field_simp [hwne]; ring,
            div_le_div_iff₀ hd1 hd2]
          nlinarith [sq_nonneg w]
        exact ⟨hlo, hhi, hinc, hrate⟩
    have hinv : ∀ n : ℕ, -1 < fatouG^[n] w0 ∧ fatouG^[n] w0 < 0 ∧
        (n : ℝ) + 1 / (-w0) ≤ 1 / (-(fatouG^[n] w0)) := fun n => by
      induction n with
      | zero => simp [hgt, hlt]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨h1, h2, _, h4⟩ := hstep _ ih.1 ih.2.1
        refine ⟨h1, h2, ?_⟩
        push_cast; linarith [ih.2.2]
    have hbd : ∀ n : ℕ, -1 < fatouG^[n] w0 ∧ fatouG^[n] w0 < 0 ∧
        -(fatouG^[n] w0) ≤ 1 / ((n : ℝ) + 1 / (-w0)) := fun n => by
      obtain ⟨h1, h2, h3⟩ := hinv n
      have hpos : 0 < -(fatouG^[n] w0) := by linarith
      have hd_pos : 0 < (n : ℝ) + 1 / (-w0) := by
        have : 0 < 1 / (-w0) := div_pos one_pos (by linarith)
        positivity
      refine ⟨h1, h2, ?_⟩
      rw [le_div_iff₀ hd_pos]
      rw [le_div_iff₀ hpos] at h3
      linarith
    have hmono : StrictMono (fun n : ℕ => fatouG^[n] w0) :=
      strictMono_nat_of_lt_succ fun n => by
        rw [Function.iterate_succ_apply']
        exact (hstep _ (hinv n).1 (hinv n).2.1).2.2.1
    have hlim : Filter.Tendsto (fun n : ℕ => fatouG^[n] w0) Filter.atTop (nhds 0) := by
      have hup : Filter.Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1 / (-w0)))) Filter.atTop (nhds 0) := by
        have htop : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1 / (-w0)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1 / (-w0)))
        simpa [one_div] using (tendsto_inv_atTop_zero.comp htop).neg
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hup tendsto_const_nhds
        (fun n => by linarith [(hbd n).2.2]) (fun n => (hbd n).2.1.le)
    exact ⟨hbd, hmono, hlim⟩
  · -- (5) Real c > 1/4: no fixed point and every orbit escapes to +infty
    intro c hc
    refine ⟨fun x hx => by unfold quadR at hx; nlinarith [sq_nonneg (x - 1 / 2)], fun x0 => ?_⟩
    set δ : ℝ := c - 1 / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hlb : ∀ n : ℕ, x0 + (n : ℝ) * δ ≤ (quadR c)^[n] x0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set x := (quadR c)^[n] x0
        change x0 + ((n + 1 : ℕ) : ℝ) * δ ≤ x ^ 2 + c
        push_cast; dsimp only [δ] at ih ⊢; nlinarith [sq_nonneg (x - 1 / 2)]
    have hlin : Filter.Tendsto (fun n : ℕ => x0 + (n : ℝ) * δ) Filter.atTop Filter.atTop :=
      ((Filter.Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop).atTop_add
        (tendsto_const_nhds (x := x0))).congr fun n => by ring
    exact Filter.tendsto_atTop_mono hlb hlin
