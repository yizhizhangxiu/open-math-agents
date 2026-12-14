import OMAReductions.R_mo_510489_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Perfect

/-!
# Vertical coordinates for normalized graph crescents

The standard comparison region is the triangle above the interval (0,1)
and below min(s,1-s). The coordinate in each vertical fiber is its fractional
height. It can vary rapidly near either vertex, but its product with the
fiber width satisfies a uniform Lipschitz estimate up to the endpoints.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

/-- The point at fraction a of the height h above the lower graph f. -/
noncomputable def graphFiber (f h : ℝ → ℝ) (s a : ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr ⟨s, f s + a * h s⟩

private theorem graphFiber_dist_bounds (f h : ℝ → ℝ) (s a t b : ℝ) :
    let D := dist (graphFiber f h s a) (graphFiber f h t b)
    let V := |(f s + a * h s) - (f t + b * h t)|
    |s - t| ≤ D ∧ V ≤ D ∧ D ≤ |s - t| + V := by
  let z : ℂ := ⟨s, f s + a * h s⟩
  let w : ℂ := ⟨t, f t + b * h t⟩
  dsimp only [graphFiber]
  rw [Complex.orthonormalBasisOneI.repr.isometry.dist_eq, dist_eq_norm]
  exact ⟨Complex.abs_re_le_norm (z - w), Complex.abs_im_le_norm (z - w),
    Complex.norm_le_abs_re_add_abs_im (z - w)⟩

private theorem fiber_vertical_bound (f h : ℝ → ℝ) {s a t b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ h t) :
    |(f s + a * h s) - (f t + b * h t)| ≤
      |f s - f t| + |h s - h t| + |a - b| * h t := by
  calc
    _ = |(f s - f t + a * (h s - h t)) + (a - b) * h t| := by congr 1; ring
    _ ≤ |f s - f t| + |a| * |h s - h t| + |a - b| * h t := by
      exact (abs_add_le ..).trans (by rw [abs_mul, abs_of_nonneg hh]; gcongr; simpa [abs_mul] using abs_add_le (f s - f t) (a * (h s - h t)))
    _ ≤ _ := by rw [abs_of_nonneg ha.1]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) ha.2

private theorem scaled_fiber_difference (f h : ℝ → ℝ) {s a t b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h t) :
    |a - b| * h t ≤
      |(f s + a * h s) - (f t + b * h t)| + |f s - f t| + |h s - h t| := by
  let V := (f s + a * h s) - (f t + b * h t)
  calc
    _ = |(a - b) * h t| := by rw [abs_mul, abs_of_nonneg hh]
    _ = |(V - (f s - f t)) - a * (h s - h t)| := by
      congr 1
      dsimp [V]
      ring
    _ ≤ |V| + |f s - f t| + |a| * |h s - h t| :=
      (abs_sub ..).trans (by rw [abs_mul]; gcongr; exact abs_sub ..)
    _ ≤ _ := by rw [abs_of_nonneg ha.1]; gcongr; exact mul_le_of_le_one_left (abs_nonneg _) ha.2

/-- Comparing the widths of two graph bands bounds the distortion of the
map that keeps horizontal coordinate and fractional height. This estimate
also covers points on opposite boundary graphs and their common tips. -/
theorem graphFiber_dist_le {f h g k : ℝ → ℝ} {F H G K : ℝ≥0} {Q : ℝ}
    (hf : LipschitzOnWith F f interval) (hh : LipschitzOnWith H h interval)
    (hg : LipschitzOnWith G g interval) (hk : LipschitzOnWith K k interval)
    (hQ : 0 ≤ Q) (hwidth : ∀ s ∈ interval, 0 ≤ h s ∧ 0 ≤ k s ∧ h s ≤ Q * k s)
    {s t a b : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) (ha : a ∈ interval) :
    dist (graphFiber f h s a) (graphFiber f h t b) ≤
      (1 + (F:ℝ) + H + Q * (1 + G + K)) * dist (graphFiber g k s a) (graphFiber g k t b) := by
  let D := dist (graphFiber g k s a) (graphFiber g k t b)
  have hsrc := graphFiber_dist_bounds g k s a t b
  have hdst := graphFiber_dist_bounds f h s a t b
  have hsD : |s - t| ≤ D := hsrc.1
  have hL {u : ℝ → ℝ} {L : ℝ≥0} (hu : LipschitzOnWith L u interval) :
      |u s - u t| ≤ (L : ℝ) * D :=
    (show |u s - u t| ≤ (L : ℝ) * |s - t| by simpa only [Real.dist_eq] using hu.dist_le_mul s hs t ht).trans
      (mul_le_mul_of_nonneg_left hsD L.coe_nonneg)
  have hw := hwidth t ht
  have hdiff : |a - b| * k t ≤ (1 + (G:ℝ) + K) * D := by
    have h := scaled_fiber_difference g k (s := s) (t := t) (b := b) ha hw.2.1
    have hv := hsrc.2.1
    change _ ≤ D at hv
    linarith [hL hg, hL hk]
  have hpart : |a - b| * h t ≤ Q * ((1 + (G:ℝ) + K) * D) := calc
    _ ≤ |a - b| * (Q * k t) := mul_le_mul_of_nonneg_left hw.2.2 (abs_nonneg _)
    _ = Q * (|a - b| * k t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hQ
  change _ ≤ _ * D
  have hv := fiber_vertical_bound f h (s := s) (t := t) (b := b) ha hw.1
  linarith [hdst.2.2, hL hf, hL hh]

/-- The standard triangular width. -/
def tentWidth (s : ℝ) : ℝ := min s (1 - s)

private theorem tentWidth_lipschitz : LipschitzWith 1 tentWidth := by
  have hr : LipschitzWith 1 (fun s : ℝ => 1 - s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]
  change LipschitzWith 1 (fun s : ℝ => min s (1 - s))
  simpa [Function.id_def] using LipschitzWith.id.min hr

/-- A single coordinate correspondence works on the closed graph strip and
on its interior. The constants depend on the slopes and relative widths,
and do not involve the smallest vertical fiber near a vertex. -/
theorem graphFiber_tent_bilipschitz {f w : ℝ → ℝ} {F W : ℝ≥0} {q Q : ℝ}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval)
    (hq : 0 < q) (hQ : 0 ≤ Q)
    (width : ∀ s ∈ interval, q * tentWidth s ≤ w s ∧ w s ≤ Q * tentWidth s)
    {s t a b : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) (ha : a ∈ interval) :
    let dt := dist (graphFiber 0 tentWidth s a) (graphFiber 0 tentWidth t b)
    let dw := dist (graphFiber f w s a) (graphFiber f w t b)
    dw ≤ (1 + (F:ℝ) + W + 2 * Q) * dt ∧
      dt ≤ (2 + (1 + (F:ℝ) + W) / q) * dw := by
  have htt (s : ℝ) (hs : s ∈ interval) : 0 ≤ tentWidth s :=
    le_min hs.1 (sub_nonneg.mpr hs.2)
  have hww (s : ℝ) (hs : s ∈ interval) : 0 ≤ w s :=
    (mul_nonneg hq.le (htt s hs)).trans (width s hs).1
  have h₀ : LipschitzOnWith 0 (0 : ℝ → ℝ) interval := (LipschitzWith.const (0:ℝ)).lipschitzOnWith
  have h₁ := graphFiber_dist_le (b := b) hf hw h₀ tentWidth_lipschitz.lipschitzOnWith hQ
    (fun s hs => ⟨hww s hs, htt s hs, (width s hs).2⟩) hs ht ha
  have h₂ := graphFiber_dist_le (b := b) h₀ tentWidth_lipschitz.lipschitzOnWith hf hw
    (inv_nonneg.mpr hq.le) (fun s hs => ⟨htt s hs, hww s hs, by
      rw [← div_eq_inv_mul, le_div_iff₀ hq, mul_comm]
      exact (width s hs).1⟩) hs ht ha
  constructor
  · convert h₁ using 1
    push_cast
    ring
  · convert h₂ using 1
    push_cast
    ring

/-- A graph band with both coordinates ranging over J. Taking J=(0,1)
gives the open band, while J=[0,1] also includes the boundary and tips. -/
def graphBand (J : Set ℝ) (f w : ℝ → ℝ) : Set Plane :=
  {z | ∃ s ∈ J, ∃ a ∈ J, graphFiber f w s a = z}
private noncomputable abbrev xy := Complex.orthonormalBasisOneI.repr.symm

private theorem mem_open_graphBand_iff {f w : ℝ → ℝ} (hw : ∀ s ∈ Ioo (0:ℝ) 1, 0 < w s)
    (z : Plane) : z ∈ graphBand (Ioo 0 1) f w ↔ (xy z).re ∈ Ioo 0 1 ∧
      f (xy z).re < (xy z).im ∧ (xy z).im < f (xy z).re + w (xy z).re := by
  constructor
  · rintro ⟨s, hs, a, ha, rfl⟩
    simp only [graphFiber, xy, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨hs, by linarith [mul_pos ha.1 (hw s hs)],
      by linarith [mul_lt_mul_of_pos_right ha.2 (hw s hs)]⟩
  · rintro ⟨hs, hlo, hhi⟩
    let s := (xy z).re
    let v := (xy z).im
    have hws : 0 < w s := hw s hs
    refine ⟨s, hs, (v - f s) / w s, ⟨div_pos (sub_pos.mpr hlo) hws, (div_lt_one hws).mpr ?_⟩, ?_⟩
    · change v < f s + w s at hhi
      linarith
    · apply xy.injective
      rw [graphFiber, show xy = Complex.orthonormalBasisOneI.repr.symm from rfl,
        LinearIsometryEquiv.symm_apply_apply]
      apply Complex.ext
      · rfl
      · change f s + (v - f s) / w s * w s = v
        rw [div_mul_cancel₀ _ hws.ne']
        ring

private theorem tent_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < tentWidth s :=
  lt_min hs.1 (sub_pos.mpr hs.2)

private theorem mem_triangle (z : Plane) : z ∈ graphBand (Ioo 0 1) 0 tentWidth ↔
    0 < (xy z).im ∧ (xy z).im < (xy z).re ∧ (xy z).im + (xy z).re < 1 := by
  rw [mem_open_graphBand_iff (fun _ hs => tent_pos hs)]
  simp only [Pi.zero_apply, zero_add, tentWidth, lt_min_iff, mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩
  · exact ⟨h₂,h₃.1,by linarith [h₃.2]⟩
  · exact ⟨⟨by linarith,by linarith⟩,h₁,h₂,by linarith⟩

/-- The reference triangle is open and convex, with concentric inner and
outer comparison disks of radii one eighth and one. -/
theorem tentTriangle_sandwich :
    let T := graphBand (Ioo 0 1) 0 tentWidth
    ∃ c : Plane, IsOpen T ∧ Convex ℝ T ∧ ball c (1/8) ⊆ T ∧ T ⊆ ball c 1 := by
  dsimp only
  let c : Plane := xy.symm ⟨1/2,1/4⟩
  let R := Complex.reCLM.comp xy.toContinuousLinearMap
  let I := Complex.imCLM.comp xy.toContinuousLinearMap
  have hset : graphBand (Ioo 0 1) 0 tentWidth =
      {z | 0 < I z} ∩ {z | (I - R) z < 0} ∩ {z | (I + R) z < 1} := by
    ext z
    rw [mem_triangle]
    change _ ↔ (0 < (xy z).im ∧ (xy z).im - (xy z).re < 0) ∧ (xy z).im + (xy z).re < 1
    simp only [sub_lt_zero, and_assoc]
  have hconv : Convex ℝ (graphBand (Ioo 0 1) 0 tentWidth) := by
    rw [hset]
    exact ((convex_halfSpace_gt I.toLinearMap.isLinear 0).inter
      (convex_halfSpace_lt (I - R).toLinearMap.isLinear 0)).inter
        (convex_halfSpace_lt (I + R).toLinearMap.isLinear 1)
  have hcoord (z : Plane) :
      |(xy z).re - 1 / 2| ≤ dist z c ∧ |(xy z).im - 1 / 4| ≤ dist z c ∧
      dist z c ≤ |(xy z).re - 1 / 2| + |(xy z).im - 1 / 4| := by
    rw [← xy.isometry.dist_eq z c, show xy c = ⟨1/2,1/4⟩ from xy.apply_symm_apply _, dist_eq_norm]
    let v : ℂ := xy z - ⟨1/2,1/4⟩
    exact ⟨Complex.abs_re_le_norm v, Complex.abs_im_le_norm v, Complex.norm_le_abs_re_add_abs_im v⟩
  refine ⟨c,?_,hconv,?_,?_⟩
  · rw [hset]
    exact ((isOpen_lt continuous_const I.continuous).inter
      (isOpen_lt (I-R).continuous continuous_const)).inter (isOpen_lt (I+R).continuous continuous_const)
  · intro z hz
    have hd : dist z c < 1 / 8 := hz
    obtain ⟨hr, hi, -⟩ := hcoord z
    rw [mem_triangle]
    have hr' := abs_lt.mp (hr.trans_lt hd)
    have hi' := abs_lt.mp (hi.trans_lt hd)
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro z hz
    obtain ⟨hi, hr, hs⟩ := (mem_triangle z).mp hz
    have h₁ : |(xy z).re - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h₂ : |(xy z).im - 1/4| ≤ 1/4 := abs_le.mpr ⟨by linarith,by linarith⟩
    apply mem_ball.mpr
    linarith [(hcoord z).2.2]
end Mo510489

/-!
# Ambient extension of normalized graph coordinates

At a fixed horizontal coordinate, the extension is affine between the graphs
and is a translation below and above them. Outside the endpoint interval it
uses the corresponding terminal fiber. Clamping onto the closed band gives
a Lipschitz bound which does not deteriorate at a vanishing fiber.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

private noncomputable abbrev basis := Complex.orthonormalBasisOneI.repr
private noncomputable abbrev px (z : Plane) := (basis.symm z).re
private noncomputable abbrev py (z : Plane) := (basis.symm z).im
private noncomputable abbrev pt (s t : ℝ) : Plane := basis ⟨s,t⟩

private theorem pt_x (s t : ℝ) : px (pt s t) = s := by simp only [px, pt, LinearIsometryEquiv.symm_apply_apply]
private theorem pt_y (s t : ℝ) : py (pt s t) = t := by simp only [py, pt, LinearIsometryEquiv.symm_apply_apply]

private theorem pt_dist (s u t v : ℝ) : dist (pt s u) (pt t v) ≤ |s - t| + |u - v| := by
  rw [pt, pt, basis.isometry.dist_eq, dist_eq_norm]
  exact Complex.norm_le_abs_re_add_abs_im ((⟨s,u⟩ : ℂ) - ⟨t,v⟩)

private theorem px_lip : LipschitzWith 1 px := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← basis.symm.isometry.dist_eq x y, dist_eq_norm, Real.norm_eq_abs, px, Complex.sub_re]
    using Complex.abs_re_le_norm (basis.symm x - basis.symm y)

private theorem py_lip : LipschitzWith 1 py := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← basis.symm.isometry.dist_eq x y, dist_eq_norm, Real.norm_eq_abs, py, Complex.sub_im]
    using Complex.abs_im_le_norm (basis.symm x - basis.symm y)

private def clip (t : ℝ) := max 0 (min 1 t)
private theorem clip_mem (t : ℝ) : clip t ∈ interval := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private theorem clip_of_mem {t : ℝ} (ht : t ∈ interval) : clip t = t := by
  rw [clip,min_eq_right ht.2,max_eq_right ht.1]
private theorem clip_lip : LipschitzWith 1 clip := by
  change LipschitzWith 1 (fun t : ℝ => max 0 (min 1 t))
  exact (LipschitzWith.id.const_min 1).const_max 0

private noncomputable def fraction (l w v : ℝ) := clip ((v-l)/w)

/-- Moving between two fibers keeps the fractional position inside and
the displacement from the nearest endpoint outside. -/
private noncomputable def move (l w g h v : ℝ) :=
  g + fraction l w v * h + (v - (l + fraction l w v * w))

private theorem fraction_move {l w g h v : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (he : w = 0 ↔ h = 0) :
    fraction g h (move l w g h v) = fraction l w v := by
  by_cases hw₀ : w = 0
  · simp [fraction,hw₀,he.mp hw₀]
  have hw' := lt_of_le_of_ne hw (Ne.symm hw₀)
  have hh' := lt_of_le_of_ne hh (fun h' => hw₀ (he.mpr h'.symm))
  by_cases hlo : v ≤ l
  · have hv : fraction l w v = 0 := by
      dsimp [fraction,clip]
      have hle : (v-l)/w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) hw
      simp [min_eq_right (hle.trans zero_le_one),max_eq_left hle]
    rw [move,hv,zero_mul,zero_mul,add_zero,add_zero]
    have hle : (g + (v-l) - g)/h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh
    simp only [fraction,clip,min_eq_right (hle.trans zero_le_one),max_eq_left hle]
  · by_cases hhi : l+w ≤ v
    · have hle : 1 ≤ (v-l)/w := (le_div_iff₀ hw').mpr (by linarith)
      have hv : fraction l w v = 1 := by simp [fraction,clip,min_eq_left hle]
      rw [move,hv,one_mul,one_mul]
      have hle' : 1 ≤ (g + h + (v-(l+w)) - g)/h := (le_div_iff₀ hh').mpr (by linarith)
      simp [fraction,clip,min_eq_left hle']
    · have hm : (v-l)/w ∈ interval := ⟨div_nonneg (by linarith) hw, (div_le_one hw').mpr (by linarith)⟩
      have hv : fraction l w v = (v-l)/w := clip_of_mem hm
      rw [move,hv,div_mul_cancel₀ _ hw₀]
      have hzero : v - (l + (v-l)) = 0 := by ring
      rw [hzero,add_zero,fraction,add_sub_cancel_left,mul_div_cancel_right₀ _ hh'.ne']
      exact clip_of_mem hm

private theorem move_inverse {l w g h v : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h)
    (he : w = 0 ↔ h = 0) : move g h l w (move l w g h v) = v := by
  rw [move, fraction_move hw hh he, move]
  ring

private noncomputable def baseX (z : Plane) := clip (px z)
private noncomputable def fracAt (f w : ℝ → ℝ) (z : Plane) :=
  fraction (f (baseX z)) (w (baseX z)) (py z)
private noncomputable def retractBand (f w : ℝ → ℝ) (z : Plane) :=
  graphFiber f w (baseX z) (fracAt f w z)

/-- The explicit plane map. -/
noncomputable def extendGraphFibers (f w g h : ℝ → ℝ) (z : Plane) : Plane :=
  pt (px z) (move (f (baseX z)) (w (baseX z)) (g (baseX z)) (h (baseX z)) (py z))

private theorem extend_inverse {f w g h : ℝ → ℝ}
    (hwidth : ∀ s ∈ interval, 0 ≤ w s ∧ 0 ≤ h s ∧ (w s = 0 ↔ h s = 0)) (z : Plane) :
    extendGraphFibers g h f w (extendGraphFibers f w g h z) = z := by
  simp only [extendGraphFibers, baseX, pt_x, pt_y]
  rw [move_inverse (hwidth _ (clip_mem _)).1 (hwidth _ (clip_mem _)).2.1 (hwidth _ (clip_mem _)).2.2]
  exact basis.apply_symm_apply z

private theorem clamped_height {l w v : ℝ} (hw : 0 ≤ w) :
    l + fraction l w v * w = max l (min (l+w) v) := by
  by_cases hw₀ : w = 0
  · simp [hw₀]
  have hp := lt_of_le_of_ne hw (Ne.symm hw₀)
  by_cases hlo : v ≤ l
  · have hle : (v-l)/w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) hw
    simp [fraction,clip,min_eq_right (hle.trans zero_le_one),max_eq_left hle,
      min_eq_right (show v ≤ l+w by linarith),max_eq_left hlo]
  · by_cases hhi : l+w ≤ v
    · have hle : 1 ≤ (v-l)/w := (le_div_iff₀ hp).mpr (by linarith)
      simp [fraction,clip,min_eq_left hle,min_eq_left hhi,max_eq_right (show l ≤ l+w by linarith)]
    · have hm : (v-l)/w ∈ interval :=
        ⟨div_nonneg (by linarith) hw,(div_le_one hp).mpr (by linarith)⟩
      rw [fraction,clip_of_mem hm,div_mul_cancel₀ _ hw₀,
        min_eq_right (by linarith),max_eq_right (by linarith)]
      ring

private theorem base_lip : LipschitzWith 1 baseX := by
  change LipschitzWith 1 (clip ∘ px)
  simpa only [one_mul] using clip_lip.comp px_lip

private theorem lip_on_base {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f interval) :
    LipschitzWith L (f ∘ baseX) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb : dist (baseX x) (baseX y) ≤ dist x y := by simpa using base_lip.dist_le_mul x y
  exact (hf.dist_le_mul _ (clip_mem _) _ (clip_mem _)).trans (mul_le_mul_of_nonneg_left hb L.coe_nonneg)

private def projectionConstant (F W : ℝ≥0) : ℝ≥0 := 1 + max F (max (F + W) 1)

private theorem retract_lip {f w : ℝ → ℝ} {F W : ℝ≥0} (hf : LipschitzOnWith F f interval)
    (hw : LipschitzOnWith W w interval) (hpos : ∀ s ∈ interval, 0 ≤ w s) :
    LipschitzWith (projectionConstant F W) (retractBand f w) := by
  have hlo := lip_on_base hf
  have hhi := hlo.add (lip_on_base hw)
  have hcl := hlo.max (hhi.min py_lip)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := clamped_height (l := f (baseX x)) (v := py x) (hpos (baseX x) (clip_mem (px x)))
  have hy := clamped_height (l := f (baseX y)) (v := py y) (hpos (baseX y) (clip_mem (px y)))
  have hb : |baseX x - baseX y| ≤ dist x y := by simpa [Real.dist_eq] using base_lip.dist_le_mul x y
  have hv := hcl.dist_le_mul x y
  have hd := pt_dist (baseX x) (f (baseX x) + fracAt f w x * w (baseX x))
    (baseX y) (f (baseX y) + fracAt f w y * w (baseX y))
  change dist (retractBand f w x) (retractBand f w y) ≤ _ at hd
  rw [fracAt,fracAt,hx,hy] at hd
  rw [Real.dist_eq] at hv
  dsimp only [Function.comp_apply] at hv
  change _ ≤ (1 + (max F (max (F + W) 1) : ℝ≥0) : ℝ) * dist x y
  linarith only [hd,hb,hv]

private theorem extend_diff (f w g h : ℝ → ℝ) (z : Plane) :
    extendGraphFibers f w g h z =
      graphFiber g h (baseX z) (fracAt f w z) + (z - retractBand f w z) := by
  apply basis.symm.injective
  rw [map_add,map_sub]
  simp only [extendGraphFibers, graphFiber, retractBand, pt, LinearIsometryEquiv.symm_apply_apply]
  apply Complex.ext
  · simp [px]
  · simp [move,fracAt,py]

private theorem extend_lip {f w g h : ℝ → ℝ} {F W B : ℝ≥0}
    (hf : LipschitzOnWith F f interval) (hw : LipschitzOnWith W w interval)
    (hpos : ∀ s ∈ interval, 0 ≤ w s)
    (hcore : ∀ s ∈ interval, ∀ t ∈ interval, ∀ a ∈ interval, ∀ b ∈ interval,
      dist (graphFiber g h s a) (graphFiber g h t b) ≤
      (B:ℝ) * dist (graphFiber f w s a) (graphFiber f w t b)) :
    LipschitzWith ((B+1) * projectionConstant F W + 1) (extendGraphFibers f w g h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hr := (retract_lip hf hw hpos).dist_le_mul x y
  have hc := hcore (baseX x) (clip_mem _) (baseX y) (clip_mem _)
    (fracAt f w x) (clip_mem _) (fracAt f w y) (clip_mem _)
  change _ ≤ (B:ℝ) * dist (retractBand f w x) (retractBand f w y) at hc
  have hr' := dist_sub_sub_le x (retractBand f w x) y (retractBand f w y)
  rw [extend_diff,extend_diff]
  apply (dist_add_add_le ..).trans
  push_cast
  linarith only [hc,hr,hr',mul_le_mul_of_nonneg_left hr B.coe_nonneg]

private theorem extend_at_fiber {f w g h : ℝ → ℝ} {s a : ℝ} (hs : s ∈ interval)
    (ha : a ∈ interval) (h₀ : w s = 0 → h s = 0) :
    extendGraphFibers f w g h (graphFiber f w s a) = graphFiber g h s a := by
  change pt (px (pt s _)) (move (f (baseX (pt s _))) (w (baseX (pt s _)))
    (g (baseX (pt s _))) (h (baseX (pt s _))) (py (pt s _))) = pt s _
  simp only [baseX, pt_x, pt_y, clip_of_mem hs]
  by_cases hzero : w s = 0
  · simp [move, hzero, h₀ hzero]
  · have he : fraction (f s) (w s) (f s + a*w s) = a := by
      rw [fraction,add_sub_cancel_left,mul_div_cancel_right₀ _ hzero,clip_of_mem ha]
    rw [move,he,sub_self,add_zero]

/-- Normalized graph fiber coordinates extend to a bi-Lipschitz homeomorphism
of the entire plane. The global constants depend only on the slopes and
relative width bounds, including when the minimum width is zero. -/
theorem exists_ambient_bilipschitz_graphBand (F W q Q : ℝ≥0) (hq : 0 < q) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f w : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith W w interval →
      (∀ s ∈ interval, (q:ℝ) * tentWidth s ≤ w s ∧ w s ≤ (Q:ℝ) * tentWidth s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        (∀ s ∈ interval, ∀ a ∈ interval, e (graphFiber 0 tentWidth s a) = graphFiber f w s a) ∧
        ∀ J ⊆ interval, e '' graphBand J 0 tentWidth = graphBand J f w := by
  let B := 1 + F + W + 2*Q
  let N := 2 + (1+F+W)/q
  refine ⟨(B+1)*projectionConstant 0 1+1,(N+1)*projectionConstant F W+1,by positivity,by positivity,?_⟩
  intro f w hf hw hwidth
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h₀ : LipschitzOnWith 0 (0 : ℝ → ℝ) interval := (LipschitzWith.const (0:ℝ)).lipschitzOnWith
  have ht : LipschitzOnWith 1 tentWidth interval := by
    have hr : LipschitzWith 1 (fun s : ℝ => 1-s) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,
        show (1-s) - (1-t) = -(s-t) by ring, abs_neg]
    change LipschitzOnWith 1 (fun t : ℝ => min t (1-t)) interval
    simpa [Function.id_def] using (LipschitzWith.id.min hr).lipschitzOnWith (s := interval)
  have htip (s : ℝ) (hs : s ∈ interval) :
      0 ≤ tentWidth s ∧ 0 ≤ w s ∧ (tentWidth s = 0 ↔ w s = 0) := by
    have ht₀ : 0 ≤ tentWidth s := le_min hs.1 (sub_nonneg.mpr hs.2)
    have hw₀ := (mul_nonneg hq'.le ht₀).trans (hwidth s hs).1
    refine ⟨ht₀,hw₀,?_,?_⟩
    · intro h
      exact le_antisymm (by simpa [h] using (hwidth s hs).2) hw₀
    · intro h
      have hn : (q:ℝ)*tentWidth s ≤ 0 := h ▸ (hwidth s hs).1
      exact le_antisymm (nonpos_of_mul_nonpos_right hn hq') ht₀
  let T := extendGraphFibers 0 tentWidth f w
  let S := extendGraphFibers f w 0 tentWidth
  have hT : LipschitzWith ((B+1)*projectionConstant 0 1+1) T := by
    apply extend_lip h₀ ht (fun s hs => (htip s hs).1)
    intro s hs t ht' a ha b _
    simpa [B] using (graphFiber_tent_bilipschitz (b := b) hf hw hq' Q.coe_nonneg hwidth hs ht' ha).1
  have hS : LipschitzWith ((N+1)*projectionConstant F W+1) S := by
    apply extend_lip hf hw (fun s hs => (htip s hs).2.1)
    intro s hs t ht' a ha b _
    simpa [N] using (graphFiber_tent_bilipschitz (b := b) hf hw hq' Q.coe_nonneg hwidth hs ht' ha).2
  let e : Plane ≃ₜ Plane := {
    toFun := T
    invFun := S
    left_inv := extend_inverse htip
    right_inv := extend_inverse (fun s hs => ⟨(htip s hs).2.1,(htip s hs).1,(htip s hs).2.2.symm⟩)
    continuous_toFun := hT.continuous
    continuous_invFun := hS.continuous }
  have he (s : ℝ) (hs : s ∈ interval) (a : ℝ) (ha : a ∈ interval) :
      e (graphFiber 0 tentWidth s a) = graphFiber f w s a :=
    extend_at_fiber hs ha (htip s hs).2.2.mp
  refine ⟨e,hT,hS,he,?_⟩
  intro J hJ
  ext z
  constructor
  · rintro ⟨_,⟨s,hs,a,ha,rfl⟩,rfl⟩
    exact ⟨s,hs,a,ha,(he s (hJ hs) a (hJ ha)).symm⟩
  · rintro ⟨s,hs,a,ha,rfl⟩
    exact ⟨_,⟨s,hs,a,ha,rfl⟩,he s (hJ hs) a (hJ ha)⟩

end Mo510489

/-!
# The gap between two fixed circular caps

The upper arcs of circles through (0,0) and (1,0), with centers
(1/2,-c), have heights bounded below and above on the scale of the
distance to the nearer vertex. Two distinct fixed caps supply the lower
width bound used for normalized graph pieces.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

noncomputable def circularCapHeight (c s : ℝ) : ℝ :=
  Real.sqrt (c ^ 2 + s * (1 - s)) - c

/-- The graph of the cap lies on the circle with the two stated endpoints. -/
theorem circularCapHeight_circle {s : ℝ} (hs : s ∈ interval) (c : ℝ) :
    (s - 1 / 2) ^ 2 + (circularCapHeight c s + c) ^ 2 = c ^ 2 + 1 / 4 := by
  have hu : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  rw [circularCapHeight, sub_add_cancel, Real.sq_sqrt (by positivity)]
  ring

/-- A lower bound for the gap of two circular arcs sharing both endpoints.
It has linear decay at each vertex. -/
theorem circularCapHeight_sub_lower {a b s : ℝ} (ha : 0 < a) (hab : a < b)
    (hs : s ∈ interval) :
    (b - a) / (2 * (2 * b + 1) ^ 2) * tentWidth s ≤
      circularCapHeight a s - circularCapHeight b s := by
  let u := s * (1 - s)
  have hu : 0 ≤ u := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hu' : u ≤ 1 / 4 := by dsimp [u]; nlinarith [sq_nonneg (s - 1 / 2)]
  have ht : 0 ≤ tentWidth s := le_min hs.1 (sub_nonneg.mpr hs.2)
  have hUt : tentWidth s ≤ 2 * u := by
    dsimp [tentWidth,u]
    by_cases h : s ≤ 1 - s
    · rw [min_eq_left h]
      nlinarith [mul_nonneg hs.1 (show 0 ≤ 1 - 2*s by linarith)]
    · rw [min_eq_right (le_of_lt (not_le.mp h))]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ 2*s - 1 by linarith)]
  let D (c : ℝ) := Real.sqrt (c ^ 2 + u) + c
  have hDa : 0 < D a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ha
  have hDb : 0 < D b := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (ha.trans hab)
  have hid (c : ℝ) (hd : 0 < D c) : circularCapHeight c s = u / D c := by
    apply (eq_div_iff hd.ne').mpr
    dsimp [circularCapHeight,D]
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2 + u by positivity)]
  have hsum : D a + (b-a) ≤ D b := by
    have hle := Real.sqrt_le_sqrt (show a ^ 2 + u ≤ b ^ 2 + u by nlinarith)
    dsimp [D]
    linarith
  have hBound (c : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) : D c ≤ 2*b+1 := by
    have hr : Real.sqrt (c ^ 2 + u) ≤ c + 1 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ c^2+u by positivity), Real.sqrt_nonneg (c^2+u)]
    dsimp [D]
    linarith
  have hp : D a * D b ≤ (2*b+1)^2 := by
    rw [pow_two]
    exact mul_le_mul (hBound a ha.le hab.le) (hBound b (ha.trans hab).le le_rfl) hDb.le (by linarith)
  have he : 0 < 2 * (2*b+1)^2 := by positivity [ha.trans hab]
  rw [hid a hDa, hid b hDb, show u / D a - u / D b = u * (D b - D a) / (D a * D b) by
    field_simp]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ he (mul_pos hDa hDb)]
  calc
    _ ≤ ((b - a) * (2*u)) * (2*b + 1)^2 := by
      gcongr
    _ ≤ (u * (D b - D a)) * (2*(2*b+1)^2) := by
      have h := mul_le_mul_of_nonneg_left (show b-a ≤ D b - D a by linarith) hu
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (2*b+1))]

/-- Endpoint vanishing and a Lipschitz width give the matching upper bound
without any information about derivatives at either tip. -/
theorem width_le_tentWidth {w : ℝ → ℝ} {W : ℝ≥0} (hw : LipschitzOnWith W w interval)
    (h₀ : w 0 = 0) (h₁ : w 1 = 0) {s : ℝ} (hs : s ∈ interval) :
    w s ≤ (W:ℝ) * tentWidth s := by
  have H₀ := hw.dist_le_mul s hs 0 (show (0:ℝ) ∈ interval from ⟨le_rfl,zero_le_one⟩)
  have H₁ := hw.dist_le_mul s hs 1 (show (1:ℝ) ∈ interval from ⟨zero_le_one,le_rfl⟩)
  rw [h₀, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at H₀
  rw [h₁, Real.dist_eq, sub_zero, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at H₁
  dsimp [tentWidth]
  by_cases h : s ≤ 1 - s
  · rw [min_eq_left h]
    exact (le_abs_self _).trans H₀
  · rw [min_eq_right (le_of_lt (not_le.mp h))]
    exact (le_abs_self _).trans H₁
/-- The circle equation bounds the slope of the upper cap, including its
endpoints. -/
theorem circularCapHeight_lipschitz {c : ℝ} (hc : 0 < c) :
    LipschitzOnWith ⟨(2*c)⁻¹, by positivity⟩ (circularCapHeight c) interval := by
  let r (s : ℝ) := Real.sqrt (c^2 + s * (1-s))
  have hsq (s : ℝ) (hs : s ∈ interval) : (r s)^2 = c^2 + s * (1-s) :=
    Real.sq_sqrt (add_nonneg (sq_nonneg c) (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)))
  have hr (s : ℝ) (hs : s ∈ interval) : c ≤ r s := by
    have hn : 0 ≤ r s := Real.sqrt_nonneg _
    nlinarith [hsq s hs, mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have h₁ : |1 - s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.2],by linarith [hs.1,ht.1]⟩
  have h₂ : (r s - r t) * (r s + r t) = (s - t) * (1-s-t) := by
    nlinarith [hsq s hs, hsq t ht]
  have h₃ := congrArg abs h₂
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ r s + r t by linarith [hr s hs, hr t ht])] at h₃
  change |(r s - c) - (r t - c)| ≤ (2*c)⁻¹ * |s - t|
  rw [show (r s - c) - (r t - c) = r s - r t by ring, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ |r s - r t| * (r s + r t) :=
      mul_le_mul_of_nonneg_left (by linarith [hr s hs, hr t ht]) (abs_nonneg _)
    _ = _ := h₃
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) h₁
end Mo510489

/-! # An ambient disk model for the reference triangle -/

namespace Mo510489

open Set Metric
open scoped NNReal Topology
open OMA.S_mo_510489 (Plane)

/-- Quantitative estimate for the radial gauge change. Both convex sets fit
in the closed unit ball, so the denominator controls the Euclidean norm at
every point even though its reciprocal diverges at the origin. -/
private theorem lipschitz_gauge_rescale {s t : Set Plane}
    (hs : Convex ℝ s) (hs₀ : s ∈ 𝓝 0) (ht : Convex ℝ t) (ht₀ : t ∈ 𝓝 0)
    (ht₁ : t ⊆ closedBall 0 1) :
    ∃ L : ℝ≥0, 0 < L ∧ LipschitzWith L (gaugeRescale s t) := by
  obtain ⟨A,hA⟩ := hs.lipschitz_gauge hs₀
  obtain ⟨B,hB⟩ := ht.lipschitz_gauge ht₀
  let R (x : Plane) := gauge s x / gauge t x
  have hlower (x : Plane) : ‖x‖ ≤ gauge t x := by
    simpa only [div_one] using (le_gauge_of_subset_closedBall (x := x) (absorbent_nhds_zero ht₀)
      zero_le_one ht₁)
  have hupper (x : Plane) : gauge s x ≤ A * ‖x‖ := by
    simpa [Real.dist_eq,abs_of_nonneg (gauge_nonneg _)] using hA.dist_le_mul x 0
  have hR₀ (x) : 0 ≤ R x := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  have hR (x) : R x ≤ A := by
    by_cases h : gauge t x = 0
    · simp [R,h]
    · exact (div_le_iff₀ (lt_of_le_of_ne (gauge_nonneg _) (Ne.symm h))).mpr
        ((hupper x).trans (mul_le_mul_of_nonneg_left (hlower x) A.coe_nonneg))
  have hcancel (x : Plane) : R x * gauge t x = gauge s x := by
    by_cases h : gauge t x = 0
    · have hx : x = 0 := norm_eq_zero.mp (le_antisymm (h ▸ hlower x) (norm_nonneg _))
      simp [hx]
    · exact div_mul_cancel₀ _ h
  refine ⟨1+A+A+A*B,by positivity,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hnum : (R x - R y) * gauge t x =
      (gauge s x - gauge s y) + R y * (gauge t y - gauge t x) := by
    linear_combination hcancel x - hcancel y
  have hdiff : |R x - R y| * ‖x‖ ≤ (A + (A:ℝ)*B) * dist x y := calc
    _ ≤ |R x - R y| * gauge t x := mul_le_mul_of_nonneg_left (hlower x) (abs_nonneg _)
    _ = |(R x - R y) * gauge t x| := by rw [abs_mul,abs_of_nonneg (gauge_nonneg _)]
    _ ≤ |gauge s x - gauge s y| + |R y| * |gauge t y - gauge t x| := by
      rw [hnum,← abs_mul]
      exact abs_add_le .. 
    _ ≤ A * dist x y + (A:ℝ) * (B * dist x y) := by
      gcongr
      · simpa [Real.dist_eq] using hA.dist_le_mul x y
      · simpa [abs_of_nonneg (hR₀ y)] using hR y
      · simpa [Real.dist_eq,dist_comm y x] using hB.dist_le_mul y x
    _ = _ := by ring
  have he : gaugeRescale s t x - gaugeRescale s t y =
      (R x - R y) • x + R y • (x - y) := by
    change R x • x - R y • y = _
    rw [sub_smul,smul_sub]
    abel
  calc dist (gaugeRescale s t x) (gaugeRescale s t y)
      = ‖(R x - R y) • x + R y • (x - y)‖ := by rw [dist_eq_norm,he]
    _ ≤ ‖(R x - R y) • x‖ + ‖R y • (x - y)‖ := norm_add_le .. 
    _ ≤ (A + (A:ℝ)*B) * dist x y + A * dist x y := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hR₀ y),← dist_eq_norm]
      exact add_le_add hdiff (mul_le_mul_of_nonneg_right (hR y) dist_nonneg)
    _ ≤ _ := by push_cast; nlinarith only [dist_nonneg (x := x) (y := y)]

/-- A fixed whole-plane bi-Lipschitz chart takes the unit disk onto the open
reference triangle used for normalized Bishop graph pieces. -/
theorem exists_disk_model_tentTriangle :
    ∃ (e : Plane ≃ₜ Plane) (L K : ℝ≥0), 0 < L ∧ 0 < K ∧ LipschitzWith L e ∧
      LipschitzWith K e.symm ∧ e '' ball 0 1 = graphBand (Ioo 0 1) 0 tentWidth := by
  let T := graphBand (Ioo 0 1) 0 tentWidth
  obtain ⟨c,hopen,hconv,hin,hout⟩ := tentTriangle_sandwich
  let j := AffineIsometryEquiv.vaddConst ℝ c
  let s := ball (0 : Plane) 1
  let t := j ⁻¹' T
  have hj : j 0 = c := zero_add _
  have htc : Convex ℝ t := hconv.affine_preimage j.toAffineEquiv.toAffineMap
  have hto : IsOpen t := hopen.preimage j.continuous
  have ht₀ : t ∈ 𝓝 (0 : Plane) := hto.mem_nhds (by
    change j 0 ∈ T
    rw [hj]
    exact hin (mem_ball_self (by norm_num)))
  have ht₁ : t ⊆ closedBall (0 : Plane) 1 := by
    intro z hz
    have h := hout hz
    change dist (j z) c < 1 at h
    rw [← hj,j.isometry.dist_eq] at h
    exact h.le
  have hsc : Convex ℝ s := convex_ball _ _
  have hs₀ : s ∈ 𝓝 (0 : Plane) := ball_mem_nhds _ zero_lt_one
  have hsb := NormedSpace.isVonNBounded_of_isBounded ℝ (s := s) isBounded_ball
  have htb := NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_closedBall.subset ht₁)
  let e := gaugeRescaleHomeomorph s t hsc hs₀ hsb htc ht₀ htb
  obtain ⟨L,hL,hlip⟩ := lipschitz_gauge_rescale hsc hs₀ htc ht₀ ht₁
  obtain ⟨K,hK,hback⟩ := lipschitz_gauge_rescale htc ht₀ hsc hs₀ ball_subset_closedBall
  have hst : e '' s = t := by
    simpa only [isOpen_ball.interior_eq,hto.interior_eq,s] using
      image_gaugeRescaleHomeomorph_interior hsc hs₀ hsb htc ht₀ htb
  let f := e.trans j.toHomeomorph
  refine ⟨f,L,K,hL,hK,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (j (e x)) (j (e y)) ≤ _
    rw [j.isometry.dist_eq]
    exact hlip.dist_le_mul x y
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (j.symm x)) (e.symm (j.symm y)) ≤ _
    exact (hback.dist_le_mul (j.symm x) (j.symm y)).trans_eq (by rw [j.symm.isometry.dist_eq])
  · change (j ∘ e) '' s = T
    rw [image_comp,hst]
    exact image_preimage_eq _ j.surjective

end Mo510489

/-! # Ambient disk models of normalized crescents with a circular upper edge -/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane interval)

/-- The unit disk and all normalized graph bands with the same quantitative
data have whole-plane coordinates with one common pair of Lipschitz bounds. -/
theorem exists_disk_models_of_tent_bounds (F W q Q : ℝ≥0) (hq : 0 < q) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f w : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith W w interval →
      (∀ s ∈ interval, (q:ℝ) * tentWidth s ≤ w s ∧ w s ≤ (Q:ℝ) * tentWidth s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        e '' ball 0 1 = graphBand (Ioo 0 1) f w := by
  obtain ⟨d,A,B,hA,hB,hd,hb,htri⟩ := exists_disk_model_tentTriangle
  obtain ⟨L,K,hL,hK,h⟩ := exists_ambient_bilipschitz_graphBand F W q Q hq
  refine ⟨L*A,B*K,mul_pos hL hA,mul_pos hB hK,?_⟩
  intro f w hf hw hwidth
  obtain ⟨e,he,hi,_,him⟩ := h f w hf hw hwidth
  refine ⟨d.trans e,he.comp hd,hb.comp hi,?_⟩
  change (e ∘ d) '' ball 0 1 = _
  rw [image_comp,htri,him _ Ioo_subset_Icc_self]

/-- The upper edge is a specified circular cap, and the lower Lipschitz graph
stays below a second cap with the same tips. The two radii and the lower
graph's slope suffice to bound the disk charts of all these pieces. -/
theorem exists_disk_models_of_circular_top {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ≥0) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f : ℝ → ℝ, LipschitzOnWith F f interval →
      f 0 = 0 → f 1 = 0 → (∀ s ∈ interval, f s ≤ circularCapHeight b s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        e '' ball 0 1 = graphBand (Ioo 0 1) f (circularCapHeight a - f) := by
  let H : ℝ≥0 := ⟨(2*a)⁻¹,by positivity⟩
  have hq : 0 < (b-a) / (2*(2*b+1)^2) := by positivity [sub_pos.mpr hab,ha.trans hab]
  let q : ℝ≥0 := ⟨_,hq.le⟩
  obtain ⟨L,K,hL,hK,h⟩ := exists_disk_models_of_tent_bounds F (H+F) q (H+F)
    (show 0 < q from hq)
  refine ⟨L,K,hL,hK,?_⟩
  intro f hf h₀ h₁ hcap
  have hw : LipschitzOnWith (H+F) (circularCapHeight a - f) interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have htop := (circularCapHeight_lipschitz ha).dist_le_mul s hs t ht
    have hlo := hf.dist_le_mul s hs t ht
    simp only [Real.dist_eq] at htop hlo ⊢
    change |(circularCapHeight a s - f s) - (circularCapHeight a t - f t)| ≤ _
    rw [show (circularCapHeight a s - f s) - (circularCapHeight a t - f t) =
      (circularCapHeight a s - circularCapHeight a t) - (f s - f t) by ring,NNReal.coe_add,add_mul]
    exact (abs_sub ..).trans (add_le_add htop hlo)
  apply h f _ hf hw
  intro s hs
  refine ⟨(circularCapHeight_sub_lower ha hab hs).trans ?_,width_le_tentWidth hw ?_ ?_ hs⟩
  · exact sub_le_sub_left (hcap s hs) _
  · simp [circularCapHeight,h₀,Real.sqrt_sq ha.le]
  · simp [circularCapHeight,h₁,Real.sqrt_sq ha.le]

end Mo510489

/-!
# Bi-Lipschitz maps under matched changes of pole

If a plane map sends p to q, changing the source and target coordinates
by z ↦ 1/(z-p) and w ↦ 1/(w-q) preserves a global quantitative bound.
The constants depend on the initial bi-Lipschitz distortion alone.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489

private noncomputable def conjugateAt (f : ℂ → ℂ) (p z : ℂ) : ℂ :=
  (f (z⁻¹ + p) - f p)⁻¹

private theorem conjugateAt_lipschitz (f : ℂ ≃ₜ ℂ) (p : ℂ) {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hi : LipschitzWith K f.symm) :
    LipschitzWith (L*K^2) (conjugateAt f p) := by
  let g (z : ℂ) := f (z+p) - f p
  have hg (z t : ℂ) : dist (g z) (g t) ≤ (L:ℝ)*dist z t := by
    simpa only [g,dist_sub_right,dist_add_right] using hf.dist_le_mul (z+p) (t+p)
  have hc (z : ℂ) : ‖z‖ ≤ (K:ℝ)*‖g z‖ := by
    have h := hi.dist_le_mul (f (z+p)) (f p)
    simpa only [Homeomorph.symm_apply_apply,dist_eq_norm,add_sub_cancel_right,g] using h
  have hn {z : ℂ} (hz : z ≠ 0) : g z ≠ 0 := by
    intro he
    have h := congrArg f.symm (sub_eq_zero.mp he)
    simp at h
    exact hz h
  have hratio {z : ℂ} (hz : z ≠ 0) : ‖z‖ / ‖g z‖ ≤ K :=
    (div_le_iff₀ (norm_pos_iff.mpr (hn hz))).mpr (hc z)
  have hLK : (1:ℝ) ≤ (L:ℝ)*K := by
    have h := hg 1 0
    have h₀ : g 0 = 0 := by simp [g]
    rw [h₀,dist_zero_right,dist_zero_right,norm_one,mul_one] at h
    have h' := (hc 1).trans (mul_le_mul_of_nonneg_left h K.coe_nonneg)
    simpa only [norm_one,mul_comm (K:ℝ)] using h'
  have hKL : (K:ℝ) ≤ (L:ℝ)*K^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hLK K.coe_nonneg]
  have hzero (z : ℂ) : ‖conjugateAt f p z‖ ≤ (L:ℝ)*K^2*‖z‖ := by
    by_cases hz : z = 0
    · simp [hz,conjugateAt]
    have hr := hratio (inv_ne_zero hz)
    rw [norm_inv] at hr
    change ‖(g z⁻¹)⁻¹‖ ≤ _
    rw [norm_inv]
    calc
      _ = (‖z‖⁻¹ / ‖g z⁻¹‖) * ‖z‖ := by field_simp [norm_ne_zero_iff.mpr hz]
      _ ≤ (K:ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hKL (norm_nonneg _)
  have h₀ : conjugateAt f p 0 = 0 := by simp [conjugateAt]
  apply LipschitzWith.of_dist_le_mul
  intro z t
  push_cast
  by_cases hz : z = 0
  · simpa only [hz,h₀,dist_zero_left] using hzero t
  by_cases ht : t = 0
  · simpa only [ht,h₀,dist_zero_right] using hzero z
  have hx := inv_ne_zero hz
  have hy := inv_ne_zero ht
  have hnx := norm_pos_iff.mpr (hn hx)
  have hny := norm_pos_iff.mpr (hn hy)
  have hd : dist z⁻¹ t⁻¹ = dist z t * (‖z⁻¹‖ * ‖t⁻¹‖) := by
    rw [dist_inv_inv₀ hz ht,norm_inv,norm_inv]
    ring
  change dist (g z⁻¹)⁻¹ (g t⁻¹)⁻¹ ≤ _
  rw [dist_inv_inv₀ (hn hx) (hn hy)]
  calc
    _ ≤ (L:ℝ)*dist z⁻¹ t⁻¹ / (‖g z⁻¹‖ * ‖g t⁻¹‖) :=
      div_le_div_of_nonneg_right (hg _ _) (by positivity)
    _ = (L:ℝ)*dist z t * ((‖z⁻¹‖/‖g z⁻¹‖)*(‖t⁻¹‖/‖g t⁻¹‖)) := by rw [hd]; ring
    _ ≤ (L:ℝ)*dist z t * ((K:ℝ)*K) := by
      gcongr
      · exact hratio hx
      · exact hratio hy
    _ = _ := by ring

private theorem conjugateAt_inverse (f : ℂ ≃ₜ ℂ) (p z : ℂ) :
    conjugateAt f.symm (f p) (conjugateAt f p z) = z := by
  simp [conjugateAt]

/-- Inversion coordinates with a specified pole. The value assigned to
the pole is zero, which makes the identity below valid there as well. -/
noncomputable def poleInversion (p z : Plane) : Plane :=
  let e := Complex.orthonormalBasisOneI.repr
  e ((e.symm z - e.symm p)⁻¹)

/-- Matched changes of pole produce a global plane homeomorphism with
forward bound L*K² and inverse bound K*L². No diameter or pole clearance
appears in either bound. The last identity transports domains and boundaries. -/
theorem exists_bilipschitz_pole_conjugate (F : Plane ≃ₜ Plane) (p : Plane) {L K : ℝ≥0}
    (hF : LipschitzWith L F) (hI : LipschitzWith K F.symm) :
    ∃ H : Plane ≃ₜ Plane, LipschitzWith (L*K^2) H ∧ LipschitzWith (K*L^2) H.symm ∧
      ∀ z, H (poleInversion p z) = poleInversion (F p) (F z) := by
  let e := Complex.orthonormalBasisOneI.repr
  let f := e.toHomeomorph.trans (F.trans e.symm.toHomeomorph)
  have hf : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (F (e x))) (e.symm (F (e y))) ≤ _
    rw [e.symm.isometry.dist_eq]
    simpa only [e.isometry.dist_eq] using hF.dist_le_mul (e x) (e y)
  have hi : LipschitzWith K f.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (F.symm (e x))) (e.symm (F.symm (e y))) ≤ _
    rw [e.symm.isometry.dist_eq]
    simpa only [e.isometry.dist_eq] using hI.dist_le_mul (e x) (e y)
  let a := e.symm p
  let h : ℂ ≃ₜ ℂ := {
    toFun := conjugateAt f a
    invFun := conjugateAt f.symm (f a)
    left_inv := conjugateAt_inverse f a
    right_inv := fun z => by simpa using conjugateAt_inverse f.symm (f a) z
    continuous_toFun := (conjugateAt_lipschitz f a hf hi).continuous
    continuous_invFun := (conjugateAt_lipschitz f.symm (f a) hi hf).continuous }
  let H := e.symm.toHomeomorph.trans (h.trans e.toHomeomorph)
  refine ⟨H,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e (conjugateAt f a (e.symm x))) (e (conjugateAt f a (e.symm y))) ≤ _
    rw [e.isometry.dist_eq]
    simpa only [e.symm.isometry.dist_eq] using (conjugateAt_lipschitz f a hf hi).dist_le_mul (e.symm x) (e.symm y)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e (conjugateAt f.symm (f a) (e.symm x))) (e (conjugateAt f.symm (f a) (e.symm y))) ≤ _
    rw [e.isometry.dist_eq]
    simpa only [e.symm.isometry.dist_eq] using (conjugateAt_lipschitz f.symm (f a) hi hf).dist_le_mul (e.symm x) (e.symm y)
  · intro z
    change e (conjugateAt f a (e.symm (e ((e.symm z - e.symm p)⁻¹)))) = _
    simp only [e.symm_apply_apply,conjugateAt,inv_inv,a,sub_add_cancel]
    change e ((e.symm (F (e (e.symm z))) - e.symm (F (e (e.symm p))))⁻¹) = _
    simp only [e.apply_symm_apply,poleInversion,e]

end Mo510489

/-!
# The unit disk after inversion about an exterior pole

The image is an ordinary Euclidean disk. Changing its radius only changes
the forward and inverse constants by reciprocal factors.
-/

namespace Mo510489

open Set Metric
open scoped NNReal ComplexConjugate
open OMA.S_mo_510489

private theorem invertedDisk_algebra (p w : ℂ) :
    let d := ‖p‖^2 - 1
    ‖d • w + conj p‖^2 - 1 = d * (‖p*w+1‖^2 - ‖w‖^2) := by
  dsimp only
  simp only [Complex.sq_norm, Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
  ring

private theorem inv_mem_disk_iff {p w : ℂ} (hp : 1 < ‖p‖) (hw : w ≠ 0) :
    ‖w⁻¹ + p‖ < 1 ↔ ‖(‖p‖^2-1) • w + conj p‖ < 1 := by
  have hd : 0 < ‖p‖^2 - 1 := by nlinarith
  have he : ‖w⁻¹+p‖ * ‖w‖ = ‖p*w+1‖ := by
    rw [← norm_mul,add_mul,inv_mul_cancel₀ hw,add_comm]
  have hnorm : ‖w⁻¹+p‖ < 1 ↔ ‖p*w+1‖ < ‖w‖ := by
    calc
      _ ↔ ‖w⁻¹+p‖ * ‖w‖ < 1 * ‖w‖ := (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hw)).symm
      _ ↔ _ := by rw [he,one_mul]
  rw [hnorm]
  have h := invertedDisk_algebra p w
  dsimp only at h
  have hs : ‖p*w+1‖ < ‖w‖ ↔ ‖p*w+1‖^2 - ‖w‖^2 < 0 := by
    rw [sub_neg]; exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  have hs' : ‖(‖p‖^2-1) • w + conj p‖ < 1 ↔ ‖(‖p‖^2-1) • w + conj p‖^2 - 1 < 0 := by
    rw [sub_neg]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg ((‖p‖^2-1) • w + conj p)) zero_le_one).symm
  rw [hs,hs',h]
  constructor
  · exact mul_neg_of_pos_of_neg hd
  · intro hneg
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hd.le hn)) hneg

private theorem complex_inverted_disk {p : ℂ} (hp : 1 < ‖p‖) :
    let d := ‖p‖^2-1
    (fun z : ℂ => (z-p)⁻¹) '' ball 0 1 = ball ((-d⁻¹) • conj p) d⁻¹ := by
  let d := ‖p‖^2-1
  have hd : 0 < d := by dsimp [d]; nlinarith
  have hc (w : ℂ) : w ∈ ball ((-d⁻¹) • conj p) d⁻¹ ↔ ‖d • w + conj p‖ < 1 := by
    rw [mem_ball,dist_eq_norm]
    have he : d • (w - (-d⁻¹) • conj p) = d • w + conj p := by
      rw [smul_sub,smul_smul,mul_neg,mul_inv_cancel₀ hd.ne',neg_one_smul,sub_neg_eq_add]
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    change ‖w - (-d⁻¹) • conj p‖ < d⁻¹ ↔ _
    rw [← one_div,lt_div_iff₀ hd,mul_comm]
  ext w
  change (∃ z ∈ ball (0:ℂ) 1, (z-p)⁻¹ = w) ↔ w ∈ ball ((-d⁻¹) • conj p) d⁻¹
  rw [hc]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hne : z-p ≠ 0 := sub_ne_zero.mpr (fun h => by
      subst z
      exact (lt_asymm hp (mem_ball_zero_iff.mp hz)))
    apply (inv_mem_disk_iff hp (inv_ne_zero hne)).mp
    simpa using mem_ball_zero_iff.mp hz
  · intro h
    have hw : w ≠ 0 := by
      rintro rfl
      exact (not_lt_of_gt hp) (by simpa only [smul_zero,zero_add,Complex.norm_conj] using h)
    exact ⟨w⁻¹+p,mem_ball_zero_iff.mpr ((inv_mem_disk_iff hp hw).mpr h),by simp⟩

/-- For p outside the closed unit disk, inversion about p has center
minus the conjugate of p divided by (norm(p)^2-1), and reciprocal radius. -/
theorem poleInversion_unitDisk {p : Plane} (hp : 1 < ‖p‖) :
    let e := Complex.orthonormalBasisOneI.repr
    let d := ‖p‖^2 - 1
    poleInversion p '' ball 0 1 = ball (e ((-d⁻¹) • conj (e.symm p))) d⁻¹ := by
  let e := Complex.orthonormalBasisOneI.repr
  have hp' : 1 < ‖e.symm p‖ := by simpa only [e.symm.norm_map] using hp
  have hh := congrArg (fun S : Set ℂ => e '' S) (complex_inverted_disk hp')
  have heb (v : ℂ) (r : ℝ) : e '' ball v r = ball (e v) r := e.toIsometryEquiv.image_ball v r
  rw [e.symm.norm_map,heb] at hh
  change poleInversion p '' ball 0 1 = ball (e ((-(‖p‖^2-1)⁻¹) • conj (e.symm p))) (‖p‖^2-1)⁻¹
  rw [← hh,Set.image_image]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨e.symm y,mem_ball_zero_iff.mpr (by simpa only [e.symm.norm_map] using mem_ball_zero_iff.mp hy),rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨e u,mem_ball_zero_iff.mpr (by simpa only [e.norm_map] using mem_ball_zero_iff.mp hu),?_⟩
    change e ((e.symm (e u)-e.symm p)⁻¹) = _
    rw [e.symm_apply_apply]

/-- Boundedness of the inverse image in changed coordinates forces the
pole to be outside the closure of every nonempty open source it acts on.
At a point of the closure one finds arbitrarily large reciprocals. -/
theorem pole_notMem_closure_of_bounded_inversion {U : Set Plane} (hU : IsOpen U) (p : Plane)
    (hb : Bornology.IsBounded (poleInversion p '' U)) : p ∉ closure U := by
  intro hp
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  let m := |M| + 1
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨z,hz,hne,hd⟩ : ∃ z ∈ U, z ≠ p ∧ dist z p < m⁻¹ := by
    by_cases hu : p ∈ U
    · obtain ⟨z,⟨hball,hz⟩,hne⟩ := (accPt_iff_nhds.mp (hU.preperfect p hu))
        _ (ball_mem_nhds p (inv_pos.mpr hm))
      exact ⟨z,hz,hne,hball⟩
    · obtain ⟨z,hz,hball⟩ := Metric.mem_closure_iff.mp hp m⁻¹ (inv_pos.mpr hm)
      exact ⟨z,hz,fun he => hu (he ▸ hz),by simpa only [dist_comm p] using hball⟩
  have hdm := hM _ (mem_image_of_mem _ hz)
  have hval : ‖poleInversion p z‖ = (dist z p)⁻¹ := by
    let e := Complex.orthonormalBasisOneI.repr
    change ‖e ((e.symm z-e.symm p)⁻¹)‖ = _
    rw [e.norm_map,norm_inv,← dist_eq_norm,e.symm.isometry.dist_eq]
  rw [hval] at hdm
  have hd₀ := dist_pos.mpr hne
  have hgt : m < (dist z p)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hd₀,mul_comm]
    exact (lt_div_iff₀ hm).mp (by simpa only [one_div] using hd)
  linarith [le_abs_self M]

/-- An ordinary similarity changes the radius of the unit disk by r. Its
two Lipschitz constants have product exactly one. -/
theorem exists_disk_similarity (c : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ S : Plane ≃ₜ Plane, LipschitzWith ⟨r,hr.le⟩ S ∧ LipschitzWith ⟨r⁻¹,(inv_pos.mpr hr).le⟩ S.symm ∧
      S '' ball 0 1 = ball c r := by
  let S := (Homeomorph.smulOfNeZero (α := Plane) r hr.ne').trans (Homeomorph.addLeft c)
  refine ⟨S,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (c+r • x) (c+r • y) ≤ r * dist x y
    rw [dist_add_left]
    exact (dist_smul_le ..).trans (by rw [Real.norm_eq_abs,abs_of_pos hr])
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (r⁻¹ • (-c+x)) (r⁻¹ • (-c+y)) ≤ r⁻¹ * dist x y
    exact (dist_smul_le ..).trans (by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_add_left])
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change dist (c+r • x) c < r
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
    · intro hz
      refine ⟨r⁻¹ • (z-c),?_,?_⟩
      · apply mem_ball_zero_iff.mpr
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul,div_lt_one hr,← dist_eq_norm]
        exact hz
      · change c + r • (r⁻¹ • (z-c)) = z
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]

/-- A bounded inversion image of a disk model again has a disk model,
with cubed distortion product. Boundedness supplies the exterior-pole
condition, even if the pole is arbitrarily close to the boundary. -/
theorem diskModel_of_bounded_poleInversion (F : Plane ≃ₜ Plane) (p : Plane) {L K : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hF : LipschitzWith L F) (hI : LipschitzWith K F.symm)
    (hb : Bornology.IsBounded (poleInversion (F p) '' (F '' ball 0 1))) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k = (L*K)^3 ∧
      H '' ball 0 1 = poleInversion (F p) '' (F '' ball 0 1) := by
  have hn := pole_notMem_closure_of_bounded_inversion (F.isOpenMap _ isOpen_ball) (F p) hb
  have hp : 1 < ‖p‖ := by
    by_contra! h
    apply hn
    rw [← F.image_closure]
    exact mem_image_of_mem F (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr h)
  let d := ‖p‖^2-1
  have hd : 0 < d := by dsimp [d]; nlinarith
  let r : ℝ≥0 := ⟨d⁻¹,(inv_pos.mpr hd).le⟩
  have hr : 0 < r := by exact_mod_cast inv_pos.mpr hd
  let e := Complex.orthonormalBasisOneI.repr
  let c := e ((-d⁻¹) • conj (e.symm p))
  obtain ⟨S,hS,hJ,hB⟩ := exists_disk_similarity c (inv_pos.mpr hd)
  obtain ⟨G,hG,hN,hpG⟩ := exists_bilipschitz_pole_conjugate F p hF hI
  refine ⟨S.trans G, (L*K^2)*r, r⁻¹*(K*L^2),by positivity,by positivity,?_,?_,?_,?_⟩
  · exact hG.comp hS
  · exact hJ.comp hN
  · calc
      _ = (r*r⁻¹) * (L*K)^3 := by ring
      _ = _ := by rw [mul_inv_cancel₀ hr.ne',one_mul]
  · have hB' : S '' ball 0 1 = poleInversion p '' ball 0 1 :=
      hB.trans (poleInversion_unitDisk hp).symm
    rw [show (S.trans G : Plane → Plane) = G ∘ S from rfl, Set.image_comp G S,hB',image_image,image_image]
    exact image_congr (fun z _ => hpG z)

end Mo510489

/-!
# Disk models of bounded Möbius images of the normalized graph crescents

A non-affine fractional linear map is the composition of a change of pole
and a similarity. Its value at the pole in the totalized field convention
does not affect the model because a bounded image of an open domain has
the pole outside the closure.
-/

namespace Mo510489

open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane interval)

private noncomputable abbrev coord := Complex.orthonormalBasisOneI.repr

/-- A complex fractional linear map in the registered Euclidean coordinates.
Its denominator and determinant conditions are imposed by the theorems. -/
noncomputable def fractionalLinearPlane (a b c d : ℂ) (z : Plane) : Plane :=
  coord ((a * coord.symm z + b) / (c * coord.symm z + d))

private theorem exists_complex_similarity (u v : ℂ) (hv : v ≠ 0) :
    ∃ S : Plane ≃ₜ Plane, LipschitzWith ‖v‖₊ S ∧ LipschitzWith ‖v‖₊⁻¹ S.symm ∧
      ∀ x, S x = coord (u + v * coord.symm x) := by
  let h := (Homeomorph.mulLeft₀ v hv).trans (Homeomorph.addLeft u)
  let S := coord.symm.toHomeomorph.trans (h.trans coord.toHomeomorph)
  refine ⟨S,?_,?_,fun _ => rfl⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (coord (u+v*coord.symm x)) (coord (u+v*coord.symm y)) ≤ ‖v‖ * dist x y
    rw [coord.isometry.dist_eq,dist_add_left,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm,coord.symm.isometry.dist_eq]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (coord (v⁻¹*(-u+coord.symm x))) (coord (v⁻¹*(-u+coord.symm y))) ≤ ‖v‖⁻¹ * dist x y
    rw [coord.isometry.dist_eq,dist_eq_norm,← mul_sub,norm_mul,norm_inv,← dist_eq_norm,dist_add_left,coord.symm.isometry.dist_eq]

private theorem postcompose_disk_similarity (E S : Plane ≃ₜ Plane) {L K R : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hR : 0 < R) (hf : LipschitzWith L E) (hi : LipschitzWith K E.symm)
    (hS : LipschitzWith R S) (hJ : LipschitzWith R⁻¹ S.symm) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k = L*K ∧ H '' ball 0 1 = S '' (E '' ball 0 1) := by
  refine ⟨E.trans S,R*L,K*R⁻¹,mul_pos hR hL,mul_pos hK (inv_pos.mpr hR),hS.comp hf,hi.comp hJ,?_,?_⟩
  · calc
      _ = (R*R⁻¹)*(L*K) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hR.ne',one_mul]
  · exact image_comp S E _

private theorem fractionalLinear_split {a b c d z : ℂ} (hc : c ≠ 0) (hz : z ≠ -d/c) :
    (a*z+b)/(c*z+d) = a/c + ((b*c-a*d)/c^2)*(z - (-d/c))⁻¹ := by
  have hcd : c*z+d ≠ 0 := by
    intro he
    apply hz
    apply (eq_div_iff hc).mpr
    linear_combination he
  have hdiff : z - (-d/c) = (c*z+d)/c := by field_simp; ring
  rw [hdiff, inv_div]
  generalize hden : c*z+d = den
  have hn : den ≠ 0 := hden ▸ hcd
  field_simp [hc, hn]
  rw [← hden]
  ring

/-- Quantitative invariance of disk models under an arbitrary bounded
fractional-linear image. A postcomposition by a similarity cancels from
the distortion product. -/
theorem diskModel_of_bounded_fractionalLinear (E : Plane ≃ₜ Plane) {L K : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hE : LipschitzWith L E) (hJ : LipschitzWith K E.symm)
    (a b c d : ℂ) (hdet : a*d-b*c ≠ 0)
    (hb : Bornology.IsBounded (fractionalLinearPlane a b c d '' (E '' ball 0 1))) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k ≤ max (L*K) ((L*K)^3) ∧
      H '' ball 0 1 = fractionalLinearPlane a b c d '' (E '' ball 0 1) := by
  let V := E '' ball (0:Plane) 1
  let M := fractionalLinearPlane a b c d
  by_cases hc : c = 0
  · subst c
    have hv : a/d ≠ 0 := by
      apply div_ne_zero
      · rintro rfl
        simp at hdet
      · rintro rfl
        simp at hdet
    obtain ⟨S,hS,hI,hseq⟩ := exists_complex_similarity (b/d) (a/d) hv
    obtain ⟨H,l,k,hl,hk,hH,hJ',hprod,himg⟩ := postcompose_disk_similarity E S hL hK
      (nnnorm_pos.mpr hv) hE hJ hS hI
    refine ⟨H,l,k,hl,hk,hH,hJ',hprod.le.trans (le_max_left ..),himg.trans (image_congr ?_)⟩
    intro z _
    rw [hseq,fractionalLinearPlane,zero_mul,zero_add,add_div]
    congr 1
    ring
  · let q := coord (-d/c)
    let v := (b*c-a*d)/c^2
    have hv : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hdet))) (pow_ne_zero _ hc)
    obtain ⟨S,hS,hI,hseq⟩ := exists_complex_similarity (a/c) v hv
    have heq {z : Plane} (hz : z ≠ q) : S (poleInversion q z) = M z := by
      have hz' : coord.symm z ≠ -d/c := fun h => hz (coord.symm.injective (by simpa [q] using h))
      rw [hseq]
      change coord (a/c+v*(coord.symm (coord ((coord.symm z - coord.symm q)⁻¹)))) = _
      rw [coord.symm_apply_apply]
      change coord (a/c+v*(coord.symm z - coord.symm (coord (-d/c)))⁻¹) = _
      rw [coord.symm_apply_apply]
      exact congrArg coord (fractionalLinear_split hc hz').symm
    have hbound : Bornology.IsBounded (poleInversion q '' V) := by
      apply (hI.isBounded_image (hb.union (Bornology.isBounded_singleton (x := S 0)))).subset
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨S (poleInversion q z),?_,S.symm_apply_apply _⟩
      by_cases he : z = q
      · right
        simp [he,poleInversion]
      · left
        rw [heq he]
        exact mem_image_of_mem M hz
    have hp := pole_notMem_closure_of_bounded_inversion (E.isOpenMap _ isOpen_ball) q hbound
    have hset : S '' (poleInversion q '' V) = M '' V := by
      rw [image_image]
      exact image_congr (fun z hz => heq (fun he => hp (he ▸ subset_closure hz)))
    have hbound' : Bornology.IsBounded (poleInversion (E (E.symm q)) '' (E '' ball 0 1)) := by
      simpa only [E.apply_symm_apply] using hbound
    obtain ⟨H,l,k,hl,hk,hH,hN,hprod,himg⟩ :=
      diskModel_of_bounded_poleInversion E (E.symm q) hL hK hE hJ hbound'
    rw [E.apply_symm_apply] at himg
    obtain ⟨H',l',k',hl',hk',hH',hN',hprod',himg'⟩ := postcompose_disk_similarity H S hl hk
      (nnnorm_pos.mpr hv) hH hN hS hI
    refine ⟨H',l',k',hl',hk',hH',hN',(hprod'.trans hprod).le.trans (le_max_right ..),?_⟩
    rw [himg',himg]
    exact hset

/-- One product bound works for all bounded Möbius images of normalized
crescents with the given two fixed cap centers and lower slope bound. -/
theorem exists_disk_models_of_mobius_circular_top {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ f : ℝ → ℝ, LipschitzOnWith F f interval →
      f 0 = 0 → f 1 = 0 → (∀ s ∈ interval, f s ≤ circularCapHeight b s) →
      ∀ α β γ δ : ℂ, α*δ-β*γ ≠ 0 →
        let V := graphBand (Ioo 0 1) f (circularCapHeight a - f)
        Bornology.IsBounded (fractionalLinearPlane α β γ δ '' V) →
        ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
          LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = fractionalLinearPlane α β γ δ '' V := by
  obtain ⟨L,K,hL,hK,hmodels⟩ := exists_disk_models_of_circular_top ha hab F
  refine ⟨max (L*K) ((L*K)^3),(mul_pos hL hK).trans_le (le_max_left ..),?_⟩
  intro f hf h₀ h₁ hcap α β γ δ hdet
  dsimp only
  intro hb
  obtain ⟨E,hE,hJ,hset⟩ := hmodels f hf h₀ h₁ hcap
  rw [← hset] at hb ⊢
  exact diskModel_of_bounded_fractionalLinear E hL hK hE hJ α β γ δ hdet hb

end Mo510489
namespace Mo510489
open Set Metric OMA.S_mo_510489
open scoped NNReal
/-- The geometric description of an individual component after a fractional
linear change of variables. Its lower edge is Lipschitz, has common tips
with the circular top, and lies under the second circular cap. -/
def HasCircularCrescentChart (a b : ℝ) (F : ℝ≥0) (W : Set Plane) : Prop :=
  ∃ (f : ℝ → ℝ) (u v w z : ℂ), LipschitzOnWith F f interval ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ s ∈ interval, f s ≤ circularCapHeight b s) ∧ u*z-v*w ≠ 0 ∧
    fractionalLinearPlane u v w z '' graphBand (Ioo 0 1) f (circularCapHeight a-f) = W
end Mo510489
namespace Mo510489
open Set Metric OMA.S_mo_510489
open scoped NNReal
/-- Uniform model for all bounded circular crescent charts, in precisely
 the form needed to use the positive shell as a connected component. -/
theorem exists_bounded_crescent_disk_model₉ {c d : ℝ} (hc : 0 < c) (hcd : c < d) (K : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ W : Set Plane, Bornology.IsBounded W → HasCircularCrescentChart c d K W →
      ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
        LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = W := by
  obtain ⟨D,hD,hmodel⟩ := exists_disk_models_of_mobius_circular_top hc hcd K
  refine ⟨D,hD,fun W hb hchart => ?_⟩
  obtain ⟨f,a,b,c',d',hf,hf0,hf1,hcap,hdet,he⟩ := hchart
  obtain ⟨H,l,k,hl,hk,hH,hK,hD',him⟩ := hmodel f hf hf0 hf1 hcap a b c' d' hdet (he.symm ▸ hb)
  exact ⟨H,l,k,hl,hk,hH,hK,hD',him.trans he⟩
end Mo510489
theorem OMA.solution : OMA.R_mo_510489_R1_H2_R1.H3 := by
  intro a b ha hab K
  exact Mo510489.exists_bounded_crescent_disk_model₉ ha hab K
