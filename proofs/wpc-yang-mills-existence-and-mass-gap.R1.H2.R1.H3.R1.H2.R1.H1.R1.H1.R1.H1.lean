import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib
section
namespace Y904
open Filter Function MeasureTheory Metric Set
open scoped Topology
noncomputable section
variable {X: Type*} [MeasurableSpace X] {μ: Measure X}
variable {F: ℂ → X → ℂ} {S: Set ℂ}
theorem aux1161
    (hS: IsOpen S) (hF: ∀ x,DifferentiableOn ℂ (F · x) S)
    (hm: ∀ z ∈ S,AEStronglyMeasurable (F z) μ) {c: ℂ} (hc: c ∈ S) :
    AEStronglyMeasurable (fun x => deriv (F · x) c) μ :=by
  obtain ⟨r,hr,hball⟩ :=Metric.mem_nhds_iff.mp (hS.mem_nhds hc)
  let d (n: ℕ): ℝ := (r/2) * ((n: ℝ) + 1)⁻¹
  let w (n: ℕ): ℂ :=c + (d n: ℂ)
  have hp (n: ℕ): 0 < d n:=by unfold d; positivity
  have hn (n: ℕ): w n ≠ c:=by
    simp only [w,ne_eq,add_eq_left,Complex.ofReal_eq_zero]
    exact (hp n).ne'
  have hw (n: ℕ): w n ∈ S:=by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    simp only [w,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp n)]
    have hi: ((n: ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc d n ≤ r/2 * 1:=mul_le_mul_of_nonneg_left hi (by positivity)
         _ < r:=by linarith
  have hd: Tendsto d atTop (𝓝 0):=by
    have hi: Tendsto (fun n: ℕ => ((n: ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa only [mul_zero] using hi.const_mul (r/2)
  have ht: Tendsto w atTop (𝓝[≠] c):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall hn⟩
    have hh:=Complex.continuous_ofReal.continuousAt.tendsto.comp hd
    simpa only [w,Function.comp_def,Complex.ofReal_zero,add_zero] using hh.const_add c
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun n x => slope (F · x) c (w n))
  · intro n
    simp only [slope_def_field,div_eq_mul_inv]
    exact ((hm _ (hw n)).sub (hm c hc)).mul aestronglyMeasurable_const
  · filter_upwards [] with x
    exact (((hF x c hc).differentiableAt (hS.mem_nhds hc)).hasDerivAt.tendsto_slope).comp ht
theorem aux1757
    (hS: IsOpen S) (hF: ∀ x,DifferentiableOn ℂ (F · x) S)
    (hm: ∀ z ∈ S,AEStronglyMeasurable (F z) μ)
    (he: ∀ c ∈ S, ∃ r > 0,Metric.ball c (2*r) ⊆ S ∧
      ∃ B: X → ℝ,Integrable B μ ∧
        ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball c (2*r), ‖F z x‖ ≤ B x) :
    DifferentiableOn ℂ (fun z => ∫ x,F z x ∂μ) S:=by
  intro c hc
  obtain ⟨r,hr,hrs,B,hB,hbound⟩ :=he c hc
  have hr₂: 0 < 2*r:=by positivity
  have hbase: Integrable (F c) μ :=
    hB.mono' (hm c hc) (hbound.mono fun x hx => hx c (Metric.mem_ball_self hr₂))
  have hsub: Metric.ball c r ⊆ S:= (Metric.ball_subset_ball (by linarith)).trans hrs
  have hder: ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball c r,
      HasDerivAt (F · x) (deriv (F · x) z) z :=
    Eventually.of_forall fun x z hz =>
      ((hF x z (hsub hz)).differentiableAt (hS.mem_nhds (hsub hz))).hasDerivAt
  have hest: ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball c r, ‖deriv (F · x) z‖ ≤ B x / r:=by
    filter_upwards [hbound] with x hx z hz
    have hb: Metric.closedBall z r ⊆ Metric.ball c (2*r):=by
      intro p hp
      rw [Metric.mem_ball] at hz ⊢
      rw [Metric.mem_closedBall] at hp
      linarith [dist_triangle p z c]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hF x).diffContOnCl_ball (hb.trans hrs)) (fun p hp => hx p (hb (sphere_subset_closedBall hp)))
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F' :=fun z x => deriv (F · x) z) (Metric.ball_mem_nhds c hr)
    (Filter.Eventually.mono (show ∀ᶠ z in 𝓝 c,z ∈ S from hS.mem_nhds hc) hm) hbase
    (aux1161 hS hF hm hc) hest (hB.div_const r) hder).2.differentiableAt).differentiableWithinAt
end
end Y904
end
section
namespace Y921
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Function MeasureTheory Set
open scoped Topology ContDiff BigOperators
noncomputable section
variable {g: GaugeGroup} {C: WilsonFamily g} (T: Hierarchy C)
def heights (i: Fin 2): ℝ := ![-(1 / 2: ℝ), (1 / 2: ℝ)] i
end
end Y921
end
section
namespace Y902
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Y921
open Filter Function MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section
def makePoint (s: Space) (t: ℝ): Spacetime :=
  WithLp.toLp 2 (Fin.snoc (α :=fun _ => ℝ) s.ofLp t)
@[simp] theorem makePoint_time (s: Space) (t: ℝ): time (makePoint s t) = t:=by
  change Fin.snoc (α :=fun _ => ℝ) s.ofLp t (Fin.last 3) = t
  exact Fin.snoc_last (α :=fun _ => ℝ) _ _
@[simp] theorem makePoint_spatial (s: Space) (t: ℝ): spatial (makePoint s t) = s:=by
  ext i
  change Fin.snoc (α :=fun _ => ℝ) s.ofLp t i.castSucc = s.ofLp i
  exact Fin.snoc_castSucc (α :=fun _ => ℝ) _ _ _
def pointIso: WithLp 2 (Space × ℝ) ≃ₗᵢ[ℝ] Spacetime where
  toFun p:=makePoint p.fst p.snd
  invFun x:=WithLp.toLp 2 (spatial x,time x)
  left_inv p:=by
    change WithLp.toLp 2 (spatial (makePoint p.fst p.snd),time (makePoint p.fst p.snd)) = p
    rw [makePoint_time,makePoint_spatial]
    rfl
  right_inv x:=by
    change WithLp.toLp 2 (Fin.snoc (α :=fun _ => ℝ) (Fin.init x.ofLp) (x.ofLp (Fin.last 3))) = x
    rw [Fin.snoc_init_self,WithLp.toLp_ofLp]
  map_add' p q:=by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α :=fun _ => ℝ) (p.fst.ofLp + q.fst.ofLp) (p.snd+q.snd) (Fin.last 3) = _
      change _ = Fin.snoc (α :=fun _ => ℝ) p.fst.ofLp p.snd (Fin.last 3) + Fin.snoc (α :=fun _ => ℝ) q.fst.ofLp q.snd (Fin.last 3)
      simp only [Fin.snoc_last]
    · simp [makePoint]
  map_smul' c x:=by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α :=fun _ => ℝ) (c • x.fst.ofLp) (c*x.snd) (Fin.last 3) =
        c * Fin.snoc (α :=fun _ => ℝ) x.fst.ofLp x.snd (Fin.last 3)
      simp only [Fin.snoc_last]
    · simp [makePoint]
  norm_map' p:=by
    change ‖makePoint p.fst p.snd‖ = ‖p‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,Fin.sum_univ_castSucc,
      PiLp.norm_sq_eq_of_L2]
    simp only [makePoint,WithLp.ofLp_toLp,Fin.snoc_castSucc,Fin.snoc_last]
def pointEquiv: Space × ℝ ≃ᵐ Spacetime :=
  (MeasurableEquiv.toLp 2 (Space × ℝ)).trans pointIso.toMeasurableEquiv
theorem aux2760: MeasurePreserving pointEquiv :=
  pointIso.measurePreserving.comp (WithLp.volume_preserving_toLp Space ℝ)
end
end Y902
end
section
namespace Y895
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set Function
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 900000 in
theorem tube_open (n: ℕ): IsOpen (Hierarchy.orderedTube n):=by
  have he: Hierarchy.orderedTube n =
      ⋂ i: Fin n, ⋂ j: Fin n,
        if i < j then {z: Fin n → ℂ | (z i).im < (z j).im} else univ:=by
    ext z
    simp only [mem_iInter,Hierarchy.orderedTube,mem_ofPred_eq,StrictMono]
    constructor
    · intro h i j
      split_ifs with hij
      · exact h hij
      · trivial
    · intro h i j hij
      simpa only [if_pos hij,mem_ofPred_eq] using h i j
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  split_ifs
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_univ
set_option maxHeartbeats 900000 in
theorem tube_convex (n: ℕ): Convex ℝ (Hierarchy.orderedTube n):=by
  intro x hx y hy a b ha hb hab i j hij
  have h₁ :=hx hij
  have h₂ :=hy hij
  simp only [Pi.add_apply,Pi.smul_apply,Complex.add_im,Complex.smul_im,smul_eq_mul]
  by_cases hh: 0 < a
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hh)
      (mul_le_mul_of_nonneg_left h₂.le hb)
  · have hB: 0 < b:=by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le ha)
      (mul_lt_mul_of_pos_left h₂ hB)
end
end Y895
end
section
namespace Y911
open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal NNReal
noncomputable section
variable {A: Type*} [MeasurableSpace A]
theorem aux2203
    {f: A → ℝ → ℂ} {S: Set ℝ} (hS: IsOpen S)
    (hm: ∀ t ∈ S,Measurable (fun a => f a t)) {t: ℝ} (ht: t ∈ S)
    (hd: ∀ a,DifferentiableAt ℝ (f a) t) :
    Measurable (fun a => deriv (f a) t):=by
  obtain ⟨r,hr,hsub⟩ :=Metric.mem_nhds_iff.mp (hS.mem_nhds ht)
  let d (n: ℕ): ℝ := (r/2) * ((n: ℝ) + 1)⁻¹
  let w (n: ℕ): ℝ :=t + d n
  have hp (n: ℕ): 0 < d n:=by unfold d; positivity
  have hw (n: ℕ): w n ∈ S:=by
    apply hsub
    rw [Metric.mem_ball,Real.dist_eq]
    simp only [w,add_sub_cancel_left,abs_of_pos (hp n)]
    have hi: ((n: ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc d n ≤ r/2 * 1:=mul_le_mul_of_nonneg_left hi (by positivity)
         _ < r:=by linarith
  have hd0: Tendsto d atTop (𝓝 0):=by
    have hi: Tendsto (fun n: ℕ => ((n: ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa only [mul_zero] using hi.const_mul (r/2)
  have hlim: Tendsto w atTop (𝓝[≠] t):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa only [w,add_zero] using hd0.const_add t
    · exact fun he => (hp n).ne' (add_left_cancel (he.trans (add_zero t).symm))
  apply measurable_of_tendsto_metrizable (f:=fun n a => slope (f a) t (w n))
  · intro n
    simp only [slope]
    exact measurable_const.smul ((hm _ (hw n)).sub (hm t ht))
  · apply tendsto_pi_nhds.mpr
    intro a
    exact (hd a).hasDerivAt.tendsto_slope.comp hlim
theorem aux2206 {S: Set ℝ} (hS: IsOpen S)
    {f: A → ℝ → ℂ} (ha: ∀ a,AnalyticOnNhd ℝ (f a) S)
    (hm: ∀ t ∈ S,Measurable (fun a => f a t)) :
    ∀ n t,t ∈ S → Measurable (fun a => iteratedDeriv n (f a) t):=by
  have han (n: ℕ) (a: A): AnalyticOnNhd ℝ (iteratedDeriv n (f a)) S:=by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using ha a
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  intro n
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hm
  | succ n ih =>
    intro t ht
    simp only [iteratedDeriv_succ]
    exact aux2203 hS ih ht
      (fun a => (han n a t ht).differentiableAt)
theorem aux2201 {R: ℝ}
    {f: A → ℂ → ℂ} (hf: ∀ a,DifferentiableOn ℂ (f a) (Metric.ball 0 R))
    (hm: ∀ t: ℝ, |t| < R → Measurable (fun a => f a (t: ℂ)))
    {z: ℂ} (hz: z ∈ Metric.ball 0 R) :
    Measurable (fun a => f a z):=by
  have hzR: ‖z‖ < R:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
  let r: ℝ≥0:= ⟨(‖z‖ + R)/2,by linarith [norm_nonneg z]⟩
  have hr0: 0 < r:=by exact_mod_cast (show 0 < (‖z‖+R)/2 by linarith [norm_nonneg z])
  have hr: (r: ℝ) < R:=by change (‖z‖+R)/2 < R; linarith
  have hz': z ∈ Metric.eball (0: ℂ) (r: ℝ≥0∞):=by
    rw [Metric.mem_eball,edist_zero_right,enorm_eq_nnnorm]
    exact_mod_cast (show ‖z‖ < (r: ℝ) by change ‖z‖ < (‖z‖+R)/2; linarith)
  let p (a: A):=cauchyPowerSeries (f a) 0 (r: ℝ)
  have hP (a: A): HasFPowerSeriesOnBall (f a) (p a) 0 (r: ℝ≥0∞) :=
    ((hf a).mono (Metric.closedBall_subset_ball hr)).hasFPowerSeriesOnBall hr0
  let S: Set ℝ := {t | |t| < R}
  have hS: IsOpen S:=isOpen_lt continuous_abs continuous_const
  have hR: 0 < R:= (norm_nonneg z).trans_lt hzR
  let gr (a: A) (t: ℝ):=f a (t: ℂ)
  have ha (a: A): AnalyticOnNhd ℝ (gr a) S:=by
    intro t ht
    have hb: (t: ℂ) ∈ Metric.ball 0 R:=by simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real] using (show |t| < R from ht)
    have hA: AnalyticAt ℝ (f a) (Complex.ofRealCLM t) :=
      ((hf a).analyticAt (isOpen_ball.mem_nhds hb)).restrictScalars
    exact hA.comp (Complex.ofRealCLM.analyticAt t)
  have hM (n: ℕ): Measurable (fun a => iteratedDeriv n (gr a) 0) :=
    aux2206 hS ha hm n 0 (by simpa [S] using hR)
  have hCoef (a: A) (n: ℕ) :
      (p a) n (fun _ => (1: ℂ)) = ((n.factorial: ℂ)⁻¹) * iteratedDeriv n (gr a) 0:=by
    let u:=Complex.ofRealCLM
    have he: HasFPowerSeriesOnBall (f a) ((p a).restrictScalars ℝ) (u 0) (r: ℝ≥0∞):=by
      rw [map_zero]
      exact (hP a).restrictScalars
    have hreal:=he.compContinuousLinearMap (u:=u)
    have hD:=hreal.factorial_smul (1: ℝ) n
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hD
    change n.factorial • (p a) n (fun _ => (1: ℂ)) = iteratedDeriv n (gr a) 0 at hD
    rw [nsmul_eq_mul] at hD
    rw [← hD, ← mul_assoc,inv_mul_cancel₀,one_mul]
    exact_mod_cast n.factorial_ne_zero
  have hterm (n: ℕ): Measurable (fun a => (p a) n (fun _ => z)):=by
    have e (a: A): (p a) n (fun _ => z) =
      z^n * ((n.factorial: ℂ)⁻¹ * iteratedDeriv n (gr a) 0):=by
      rw [← hCoef a n]
      have he:= (p a n).map_smul_univ (fun _ => z) (fun _ => (1: ℂ))
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using he
    simp_rw [e]
    exact measurable_const.mul (measurable_const.mul (hM n))
  have hsum (a: A): f a z = ∑' n, (p a) n (fun _ => z):=by
    simpa only [zero_add] using ((hP a).hasSum hz').tsum_eq.symm
  simp_rw [hsum]
  exact Measurable.tsum hterm
end
end Y911
end
section
namespace Y917
open Complex Filter Function Set Metric
open scoped Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 1200000 in
def scalarJet (f: ℂ → ℂ) (n: ℕ): ℂ :=
  (n.factorial: ℂ)⁻¹ * iteratedDeriv n f 0
set_option maxHeartbeats 1200000 in
theorem scalarJet_real {R: ℝ} (hR: 0 < R) (f: ℂ → ℂ) (G: ℝ → ℂ)
    (hf: DifferentiableOn ℂ f (ball 0 R))
    (he: (fun t: ℝ => f (t:ℂ)) =ᶠ[𝓝 0] G) (n: ℕ) :
    scalarJet f n = (n.factorial: ℂ)⁻¹ * iteratedDeriv n G 0:=by
  have h0: (0: ℂ) ∈ ball 0 R:=mem_ball_self hR
  obtain ⟨p,hp⟩ :=hf.analyticAt (isOpen_ball.mem_nhds h0)
  obtain ⟨r,hr⟩ :=hp
  let u:=Complex.ofRealCLM
  have hr': HasFPowerSeriesOnBall f (p.restrictScalars ℝ) (u 0) r:=by
    rw [map_zero]
    exact hr.restrictScalars
  have h1:=hr.factorial_smul (1:ℂ) n
  have h2:= (hr'.compContinuousLinearMap (u:=u)).factorial_smul (1:ℝ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at h1 h2
  change n.factorial • p n (fun _ => (1: ℂ)) =
    iteratedDeriv n (fun t: ℝ => f (t: ℂ)) 0 at h2
  exact congrArg (fun v: ℂ => (n.factorial: ℂ)⁻¹ * v)
    (h1.symm.trans (h2.trans (he.iteratedDeriv_eq n)))
end
end Y917
end
section
namespace Y911
open Y917 MeasureTheory Set Filter Function Complex Metric
open scoped Topology
noncomputable section
variable {A: Type*} [MeasurableSpace A]
set_option maxHeartbeats 1350000 in
theorem aux2202
    {R r: ℝ} (hr: 0 < r) (hrR: r ≤ R) {f: A → ℂ → ℂ}
    (hf: ∀ a,DifferentiableOn ℂ (f a) (ball 0 R))
    (hm: ∀ t: ℝ, |t| < r → Measurable (fun a => f a (t:ℂ)))
    {z: ℂ} (hz: z ∈ ball 0 R) :
    Measurable (fun a => f a z):=by
  let P: Set ℝ := {t | |t| < r}
  have hP: IsOpen P:=isOpen_lt continuous_abs continuous_const
  have hR: 0 < R:=hr.trans_le hrR
  let F (a: A) (t: ℝ):=f a (t:ℂ)
  have hF (a: A): AnalyticOnNhd ℝ (F a) P:=by
    intro t ht
    have hx: (t:ℂ) ∈ ball 0 R:=mem_ball_zero_iff.mpr (by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (show |t| < r from ht).trans_le hrR)
    exact (((hf a).analyticAt (isOpen_ball.mem_nhds hx)).restrictScalars).comp
      (Complex.ofRealCLM.analyticAt t)
  have hM (n: ℕ): Measurable (fun a => iteratedDeriv n (F a) 0) :=
    aux2206 hP hF hm n 0 (by simpa [P] using hr)
  have hJ (n: ℕ): Measurable (fun a => scalarJet (f a) n):=by
    have he (a: A): scalarJet (f a) n =
        (n.factorial:ℂ)⁻¹ * iteratedDeriv n (F a) 0 :=
      scalarJet_real hR _ _ (hf a) (Eventually.of_forall fun _ => rfl) n
    simp_rw [he]
    exact measurable_const.mul (hM n)
  have hterm (n: ℕ): Measurable (fun a => scalarJet (f a) n * z^n) :=
    (hJ n).mul measurable_const
  have hsum (a: A): f a z = ∑' n,scalarJet (f a) n * z^n:=by
    simpa only [scalarJet,sub_zero] using (Complex.taylorSeries_eq_on_ball' hz (hf a)).symm
  simp_rw [hsum]
  exact Measurable.tsum hterm
set_option maxHeartbeats 1350000 in
theorem aux2210 {S: Set ℂ} (hS: IsOpen S) (hC: IsPreconnected S)
    {f: A → ℂ → ℂ} (hf: ∀ a,DifferentiableOn ℂ (f a) S)
    {p: ℂ} (hp: p ∈ S) {r: ℝ} (hr: 0 < r)
    (hm: ∀ z ∈ ball p r,Measurable (fun a => f a z)) :
    ∀ z ∈ S,Measurable (fun a => f a z):=by
  let E: Set ℂ := {z | Measurable (fun a => f a z)}
  let M: Set S:=Subtype.val ⁻¹' interior E
  have hMo: IsOpen M:=isOpen_interior.preimage continuous_subtype_val
  have hMp: (⟨p,hp⟩: S) ∈ M:=mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds p hr) hm)
  have hMc: IsClosed M:=by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hImage: Subtype.val '' M ⊆ interior E:=by
      rintro t ⟨q,hq,he⟩
      rw [← he]
      exact hq
    have hval: ContinuousAt (fun q: S => q.val) z:=continuous_subtype_val.continuousAt
    have hzcl: z.1 ∈ closure (interior E) :=
      closure_mono hImage (mem_closure_image hval hz)
    obtain ⟨R,hR,hRS⟩ :=Metric.mem_nhds_iff.mp (hS.mem_nhds z.2)
    obtain ⟨c,hc,hcE⟩ :=mem_closure_iff.mp hzcl (ball z.1 (R/4)) isOpen_ball
      (mem_ball_self (by positivity))
    obtain ⟨r',hr',hr'E⟩ :=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hcE)
    let d:=min r' (R/2)
    have hd: 0 < d:=lt_min hr' (half_pos hR)
    have hdR: d ≤ R/2:=min_le_right _ _
    have hcR: ball c (R/2) ⊆ S:=by
      intro u hu
      apply hRS
      apply mem_ball.mpr
      have h1:=mem_ball.mp hu
      have h2:=mem_ball.mp hc
      linarith [dist_triangle u c z.1]
    have hFc (a: A) :
        DifferentiableOn ℂ (fun w => f a (c+w)) (ball 0 (R/2)) :=
      (hf a).comp ((differentiable_const c).add differentiable_id).differentiableOn
        (fun w hw => hcR (by simpa [mem_ball,dist_eq_norm,add_sub_cancel_left] using hw))
    have hm' (t: ℝ) (ht: |t| < d): Measurable (fun a => f a (c+(t:ℂ))):=by
      apply hr'E
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
      exact ht.trans_le (min_le_left _ _)
    have hball: ball z.1 (R/4) ⊆ E:=by
      intro u hu
      have hv: u-c ∈ ball (0:ℂ) (R/2):=by
        apply mem_ball_zero_iff.mpr
        rw [← dist_eq_norm]
        have h1:=mem_ball.mp hu
        have h2:=mem_ball.mp hc
        have h3:=dist_triangle u z.1 c
        rw [dist_comm z.1 c] at h3
        linarith
      change Measurable (fun a => f a u)
      simpa only [add_comm c (u-c),sub_add_cancel] using
        aux2202 hd hdR hFc hm' hv
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (ball_mem_nhds _ (by positivity)) hball)
  let: PreconnectedSpace S:=isPreconnected_iff_preconnectedSpace.mp hC
  have he: M = univ:=IsClopen.eq_univ ⟨hMc,hMo⟩ ⟨⟨p,hp⟩,hMp⟩
  intro z hz
  exact interior_subset (show (⟨z,hz⟩: S) ∈ M by rw [he]; exact mem_univ _)
end
end Y911
end
section
namespace Y912
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Y921 Filter Set Function MeasureTheory
open scoped Topology BigOperators InnerProductSpace Distributions
noncomputable section
variable {H: HilbertSpace} {L: FieldLabels} (F: FieldSystem H L)
set_option maxHeartbeats 950000 in
def vectorMultilinear: {n: ℕ} → (Fin n → L.carrier) →
    MultilinearMap ℂ (fun _: Fin n => TestFunction) F.domain
  | 0,_ => MultilinearMap.constOfIsEmpty ℂ (fun _: Fin 0 => TestFunction) F.vacuum
  | n+1,a =>
      let tail:=vectorMultilinear (a ∘ Fin.succ)
      let op: (F.domain →ₗ[ℂ] F.domain) →ₗ[ℂ]
          MultilinearMap ℂ (fun _: Fin n => TestFunction) F.domain :=
        { toFun:=fun E => E.compMultilinearMap tail
          map_add' :=by intro E G; ext x; rfl
          map_smul' :=by intro c E; ext x; rfl }
      LinearMap.uncurryLeft (M:=fun _: Fin (n+1) => TestFunction)
        (op.comp (F.field (a 0)))
set_option maxHeartbeats 950000 in
theorem aux4095 {n: ℕ} (a: Fin n → L.carrier)
    (f: Fin n → TestFunction) :
    vectorMultilinear F a f = F.vector (List.ofFn fun i => (a i,f i)):=by
  induction n with
  | zero => simp [vectorMultilinear,FieldSystem.vector]
  | succ n ih =>
    rw [List.ofFn_succ]
    change F.field (a 0) (f 0) (vectorMultilinear F (a ∘ Fin.succ) (f ∘ Fin.succ)) = _
    rw [ih]
    rfl
set_option maxHeartbeats 950000 in
def vacuumMultilinear {n: ℕ} (a: Fin n → L.carrier) :
    MultilinearMap ℂ (fun _: Fin n => TestFunction) ℂ :=
  ((innerSL ℂ F.vacuum.1).toLinearMap.comp F.domain.subtype).compMultilinearMap
    (vectorMultilinear F a)
set_option maxHeartbeats 950000 in
theorem aux4041 {n: ℕ} (a: Fin n → L.carrier)
    (f: Fin n → TestFunction) :
    vacuumMultilinear F a f = F.vacuumExpectation a f:=by
  change inner ℂ F.vacuum.1 (vectorMultilinear F a f).1 = _
  rw [aux4095]
  rfl
variable {g: GaugeGroup} {C: WilsonFamily g} (T: Hierarchy C)
set_option maxHeartbeats 950000 in
def rawSlice {n: ℕ} (v: Fin n → T.Tag) (height: Fin n → ℝ) (r: ℝ) (x: Points n): ℂ :=
  T.continuation v (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x)
set_option maxHeartbeats 950000 in
theorem aux1378 {n: ℕ} (hRec: T.Reconstructed)
    (v: Fin n → T.Tag) (height: Fin n → ℝ) (h: StrictMono height)
    (f: Fin n → TestFunction)
    (hf: T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) f ≠ 0) :
    ∀ᶠ r: ℝ in 𝓝[>] 0,Integrable (fun x => rawSlice T v height r x * Hierarchy.tensorTest f x):=by
  have hh:= (hRec.boundary v height h f).eventually_ne hf
  exact hh.mono fun r hr => by
    by_contra hn
    exact hr (integral_undef hn)
end
end Y912
end
section
namespace Y911
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Y895 Y902 Y912
open MeasureTheory Set Filter Function Complex Metric
open scoped Topology
noncomputable section
variable {g: GaugeGroup} {C: WilsonFamily g} (T: Hierarchy C)
set_option maxHeartbeats 1400000 in
private theorem aux2921 {n: ℕ} (hR: T.Reconstructed)
    (b: Fin n → T.Tag) {z: Fin n → ℂ}
    (hz: z ∈ Hierarchy.orderedTube n) (hi: ∀ i, (z i).re = 0) :
    Measurable (fun s: Fin n → Space => T.continuation b z s):=by
  let x (s: Fin n → Space): Points n :=
    WithLp.toLp 2 (fun i => makePoint (s i) (z i).im)
  have hcont: Continuous x:=by
    apply (PiLp.continuous_toLp 2 (fun _: Fin n => Spacetime)).comp
    apply continuous_pi
    intro i
    have hm: Continuous (fun p: Space × ℝ => makePoint p.1 p.2) :=
      pointIso.continuous.comp (WithLp.homeomorphProd 2 Space ℝ).symm.continuous
    have hc: Continuous (fun s: Fin n → Space => (s i,(z i).im)) :=
      (continuous_apply i).prodMk continuous_const
    exact hm.comp hc
  have ht (s: Fin n → Space) (i: Fin n): time (x s i) = (z i).im:=makePoint_time _ _
  have hs (s: Fin n → Space): Hierarchy.spatialPoints (x s) = s:=by
    funext i
    exact makePoint_spatial _ _
  have ho (s: Fin n → Space): StrictMono (fun i => time (x s i)):=by
    simpa only [ht] using (show StrictMono (fun i => (z i).im) from hz)
  have hsep (s: Fin n → Space): x s ∈ WilsonFamily.separated n :=
    fun _ _ e => (ho s).injective (congrArg time e)
  have he (s: Fin n → Space): Hierarchy.imaginaryTimes (x s) = z:=by
    funext i
    change (time (x s i):ℂ)*I = z i
    rw [ht]
    simpa only [hi i,Complex.ofReal_zero,zero_add] using Complex.re_add_im (z i)
  have hr (s: Fin n → Space) :
      T.continuation b z s = T.correlation (some T.selected) b (x s):=by
    simpa only [he,hs] using hR.root b (x s) (ho s)
  simp_rw [hr]
  apply Continuous.measurable
  rw [← continuousOn_univ]
  exact (hR.smooth (some T.selected) b).continuousOn.comp hcont.continuousOn (fun s _ => hsep s)
set_option maxHeartbeats 1400000 in
theorem aux3550 {n: ℕ} (hR: T.Reconstructed)
    (b: Fin n → T.Tag) {z: Fin n → ℂ} (hz: z ∈ Hierarchy.orderedTube n) :
    Measurable (fun s: Fin n → Space => T.continuation b z s):=by
  let p (i: Fin n):= ((z i).im:ℂ)*I
  let v (i: Fin n):= ((z i).re:ℂ)
  let L (w: ℂ): Fin n → ℂ :=p+(w*I)•v
  have hL: Differentiable ℂ L:=by unfold L; fun_prop
  let U:=L ⁻¹' (Hierarchy.orderedTube n)
  have hU: IsOpen U:= (tube_open n).preimage hL.continuous
  have hp: p ∈ Hierarchy.orderedTube n:=by
    intro i j hij
    simpa only [p,Complex.mul_I_im,Complex.ofReal_re] using hz hij
  have h0: (0:ℂ) ∈ U:=by
    change L 0 ∈ Hierarchy.orderedTube n
    simpa only [L,zero_mul,zero_smul,add_zero] using hp
  have hLtarget: L (-I) = z:=by
    funext i
    change (z i).im * I + ((-I)*I)*((z i).re:ℂ) = z i
    rw [neg_mul,I_mul_I,neg_neg,one_mul,add_comm]
    exact Complex.re_add_im _
  have h1: -I ∈ U:=by change L (-I) ∈ Hierarchy.orderedTube n; rwa [hLtarget]
  have hC: Convex ℝ U:=by
    intro x hx y hy a d ha hd had
    have hconst: a • p + d • p = p:=by rw [← add_smul,had,one_smul]
    have hcomb: L (a • x+d • y) = a • L x+d • L y:=by
      simp only [L,add_mul,smul_mul_assoc,add_smul,smul_add,smul_assoc]
      conv_lhs => arg 1; rw [← hconst]
      abel
    change L (a • x+d • y) ∈ Hierarchy.orderedTube n
    rw [hcomb]
    exact tube_convex n hx hy ha hd had
  let F (s: Fin n → Space) (w: ℂ):=T.continuation b (L w) s
  have hF (s: Fin n → Space): DifferentiableOn ℂ (F s) U :=
    (hR.analytic _ _).comp hL.differentiableOn (fun _ hz => hz)
  obtain ⟨r,hr,hrU⟩ :=Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  have hreal (t: ℝ) (ht: |t| < r): Measurable (fun s => F s (t:ℂ)):=by
    apply aux2921 T hR b
    · exact hrU (mem_ball_zero_iff.mpr (by simpa [Complex.norm_real,Real.norm_eq_abs] using ht))
    · intro i
      simp [L,p,v,Complex.mul_re,Complex.mul_im]
  have hseed: ∀ w ∈ ball (0:ℂ) r,Measurable (fun s => F s w) :=
    fun _ h => aux2201
      (fun s => (hF s).mono hrU) hreal h
  simpa only [F,hLtarget] using aux2210 hU hC.isPreconnected hF h0 hr hseed (-I) h1
set_option maxHeartbeats 1400000 in
theorem aux983 {n: ℕ} (hR: T.Reconstructed) (b: Fin n → T.Tag) :
    Measurable (fun p: (Hierarchy.orderedTube n) × (Fin n → Space) =>
      T.continuation b p.1.1 p.2):=by
  apply measurable_uncurry_of_continuous_of_measurable
    (u:=fun (z: Hierarchy.orderedTube n) (s: Fin n → Space) => T.continuation b z.1 s)
  · intro s
    rw [← continuousOn_univ]
    exact (hR.analytic _ _).continuousOn.comp continuous_subtype_val.continuousOn (fun z _ => z.2)
  · intro z
    exact aux3550 T hR b z.2
set_option maxHeartbeats 1400000 in
private theorem aux1743 {n: ℕ} (h: Fin n → ℝ) (hh: StrictMono h)
    (t: Ioi (0:ℝ)) (x: Points n) :
    Hierarchy.complexShift t.1 h x ∈ Hierarchy.orderedTube n:=by
  intro i j hij
  simp only [Hierarchy.complexShift,Complex.add_im,Complex.ofReal_im,zero_add,
    Complex.mul_I_im,Complex.ofReal_re]
  exact mul_lt_mul_of_pos_left (hh hij) (show 0 < t.1 from t.2)
set_option maxHeartbeats 1400000 in
theorem aux3002 {n: ℕ} (hR: T.Reconstructed)
    (b: Fin n → T.Tag) (h: Fin n → ℝ) (hh: StrictMono h) :
    Measurable (fun p: Ioi (0:ℝ) × Points n => rawSlice T b h p.1.1 p.2):=by
  let z (p: Ioi (0:ℝ) × Points n): Hierarchy.orderedTube n :=
    ⟨Hierarchy.complexShift p.1.1 h p.2,aux1743 h hh p.1 p.2⟩
  have hZ: Continuous (fun p: Ioi (0:ℝ) × Points n => Hierarchy.complexShift p.1.1 h p.2):=by
    apply continuous_pi
    intro i
    have ht: Continuous (fun p: Ioi (0:ℝ) × Points n => time (p.2 i)) :=
      (PiLp.continuous_apply 2 _ timeAxis).comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
    have hh₀: Continuous (fun p: Ioi (0:ℝ) × Points n => p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    exact (Complex.continuous_ofReal.comp ht).add
      ((Complex.continuous_ofReal.comp (hh₀.mul continuous_const)).mul continuous_const)
  have hz: Measurable z:=hZ.measurable.subtype_mk
  have hs: Continuous (fun p: Ioi (0:ℝ) × Points n => Hierarchy.spatialPoints p.2):=by
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (fun _: Fin 3 => ℝ)).comp
    exact continuous_pi (fun j => (PiLp.continuous_apply 2 _ j.castSucc).comp
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd))
  exact (aux983 T hR b).comp (hz.prodMk hs.measurable)
end
end Y911
end
section
namespace Y912
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Set Filter Function MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section
variable {g: GaugeGroup} {C: WilsonFamily g} (T: Hierarchy C)
set_option maxHeartbeats 1200000 in
private def overwrite {n: ℕ} (S: Finset (Fin n)) (f g: Fin n → TestFunction) :
    Fin n → TestFunction:=fun i => if i ∈ S then g i else f i
set_option maxHeartbeats 1200000 in
private theorem aux3772 {n: ℕ} (f: Fin n → TestFunction)
    (j: Fin n) (g: TestFunction) (z: ℂ) (x: Points n) :
    Hierarchy.tensorTest (Function.update f j (g+z • f j)) x =
      Hierarchy.tensorTest (Function.update f j g) x + z * Hierarchy.tensorTest f x:=by
  let p (i: Fin n):=f i (x i)
  have he (u: TestFunction) :
      (fun i: Fin n => Function.update f j u i (x i)) =
        Function.update p j (u (x j)):=by
    funext i
    by_cases h: i=j
    · subst i; simp
    · simp [Function.update_of_ne h,p]
  unfold Hierarchy.tensorTest
  rw [show (fun i => Function.update f j (g+z • f j) i (x.ofLp i)) =
    Function.update p j ((g+z • f j) (x j)) from he _,show
    (fun i => Function.update f j g i (x.ofLp i)) =
    Function.update p j (g (x j)) from he _]
  change (∏ i,Function.update p j ((g+z • f j) (x j)) i) =
    (∏ i,Function.update p j (g (x j)) i) + z * ∏ i,p i
  rw [Finset.prod_update_of_mem (Finset.mem_univ j),Finset.prod_update_of_mem (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp [smul_eq_mul,p,Finset.sdiff_singleton_eq_erase]
  ring
set_option maxHeartbeats 1200000 in
theorem aux1374 {n: ℕ} (hR: T.Reconstructed)
    (a: Fin n → T.Tag) (h: Fin n → ℝ) (hh: StrictMono h)
    (hw: ∃ f: Fin n → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0)
    (g: Fin n → TestFunction) :
    ∀ᶠ δ: ℝ in 𝓝[>] 0,
      Integrable (fun x => rawSlice T a h δ x * Hierarchy.tensorTest g x):=by
  let W:=vacuumMultilinear T.theory.fields (fun i => T.toLabel (a i).1 (a i).2)
  have help (S: Finset (Fin n)) (f: Fin n → TestFunction) (hf: W f ≠ 0) :
      ∀ᶠ δ: ℝ in 𝓝[>] 0,Integrable
        (fun x => rawSlice T a h δ x * Hierarchy.tensorTest (overwrite S f g) x):=by
    induction S using Finset.induction_on generalizing f with
    | empty =>
      have hh:=aux1378 T hR a h hh f
        (by simpa only [W,aux4041] using hf)
      rw [show overwrite ∅ f g = f by funext i; simp [overwrite]]
      exact hh
    | @insert j S hj ih =>
      let f₀ :=Function.update f j (g j)
      let z: ℂ :=if W f₀ + W f = 0 then 2 else 1
      have hz: W f₀ + z * W f ≠ 0:=by
        by_cases hE: W f₀ + W f = 0
        · have he: W f₀ + (2:ℂ)*W f = W f:=by linear_combination hE
          simpa only [z,if_pos hE,he] using hf
        · simpa only [z,if_neg hE,one_mul] using hE
      let f' :=Function.update f j (g j+z • f j)
      have hf': W f' ≠ 0:=by
        change W (Function.update f j (g j+z • f j)) ≠ 0
        rw [W.map_update_add,W.map_update_smul,Function.update_eq_self,smul_eq_mul]
        exact hz
      have he₁: overwrite S f' g = Function.update (overwrite S f g) j (g j+z • (overwrite S f g) j):=by
        funext i
        by_cases hi: i=j
        · subst i; simp [overwrite,f',hj]
        · simp [overwrite,f',Function.update_of_ne hi]
      have he₀: overwrite (insert j S) f g = Function.update (overwrite S f g) j (g j):=by
        funext i
        by_cases hi: i=j
        · subst i; simp [overwrite]
        · simp [overwrite,Finset.mem_insert,hi]
      filter_upwards [ih f hf,ih f' hf'] with δ hδ hδ'
      apply (hδ'.sub (hδ.const_mul z)).congr
      refine Eventually.of_forall fun x => ?_
      change rawSlice T a h δ x * Hierarchy.tensorTest (overwrite S f' g) x -
        z * (rawSlice T a h δ x * Hierarchy.tensorTest (overwrite S f g) x) =
        rawSlice T a h δ x * Hierarchy.tensorTest (overwrite (insert j S) f g) x
      rw [he₀,he₁,aux3772]
      ring
  obtain ⟨f,hf⟩ :=hw
  have hh' :=help Finset.univ f (by simpa only [W,aux4041] using hf)
  rw [show overwrite Finset.univ f g = g by funext i; simp [overwrite]] at hh'
  exact hh'
end
end Y912
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace YM.Round67
noncomputable section
variable {X E: Type*} [MeasurableSpace X] {μ: Measure X} [AddCommGroup E] [Module ℂ E]
def genuineDomain (P: E →ₗ[ℂ] (X → ℂ)) (μ: Measure X): Submodule ℂ E where
  carrier:= {e | Integrable (P e) μ}
  zero_mem' :=by simp
  add_mem' :=by
    intro a b ha hb
    change Integrable (P (a + b)) μ
    rw [map_add]
    exact (show Integrable (P a) μ from ha).add hb
  smul_mem' :=by
    intro c a ha
    change Integrable (P (c • a)) μ
    rw [map_smul]
    exact (show Integrable (P a) μ from ha).smul c
end
end YM.Round67
end
section
open Set Filter Function
open scoped Topology Classical
namespace YM.Round70
variable {ι E F A: Type*} [Fintype ι]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℂ E] [AddCommGroup F] [Module ℂ F]
theorem aux3768
    (P: MultilinearMap ℂ (fun _: ι => E) F) (V: Submodule ℂ F)
    (h: (interior (P ⁻¹' (V: Set F))).Nonempty) (x: ι → E) :
    P x ∈ V:=by
  obtain ⟨b,hb⟩ :=h
  let mix (S: Finset ι) (u v: ι → E): ι → E :=
    fun i => if i ∈ S then u i else v i
  have he (S: Finset ι): ∀ᶠ t: ℂ in 𝓝 0,
      mix S (fun i => b i + t • x i) b ∈ interior (P ⁻¹' (V: Set F)):=by
    have hc: Continuous fun t: ℂ => mix S (fun i => b i + t • x i) b:=by
      apply continuous_pi
      intro i
      by_cases hi: i ∈ S
      · simp only [mix,hi,if_true]
        exact Continuous.add (f:=fun _: ℂ => b i) (g:=fun t: ℂ => t • x i)
          continuous_const (continuous_id.smul continuous_const)
      · simpa [mix,hi] using (continuous_const: Continuous fun _: ℂ => b i)
    exact (hc.continuousAt.eventually ((isOpen_interior.mem_nhds
      (by simpa [mix,apply_ite] using hb))))
  have hall:=Filter.eventually_all.mpr he
  have hnb: NeBot (𝓝[≠] (0: ℂ)):=Real.punctured_nhds_module_neBot 0
  have hz: ∀ᶠ t: ℂ in 𝓝[≠] 0,t ≠ 0:=self_mem_nhdsWithin
  obtain ⟨t,ht,hne⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and hz).exists
  let u: ι → E:=fun i => t • x i
  have H (S: Finset ι) (y: ι → E)
      (hy: ∀ i ∉ S,y i = b i ∨ y i = b i + u i) :
      P (mix S u y) ∈ V:=by
    induction S using Finset.induction_on generalizing y with
    | empty =>
      let Q: Finset ι :=Finset.univ.filter (fun i => y i = b i + u i)
      have hv: mix ∅ u y = mix Q (fun i => b i + t • x i) b:=by
        funext i
        by_cases hi: y i = b i + u i
        · have hiQ: i ∈ Q:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
          exact (by simpa only [mix,Finset.notMem_empty,if_false,hiQ,if_true] using hi)
        · have h' := (hy i (Finset.notMem_empty _)).resolve_right hi
          have hiQ: i ∉ Q:=fun hh => hi (Finset.mem_filter.mp hh).2
          simpa only [mix,Finset.notMem_empty,if_false,hiQ] using h'
      rw [hv]
      exact (interior_subset (s:=P ⁻¹' (V: Set F))) (ht Q)
    | @insert j S hj ih =>
      let y₁ :=update y j (b j + u j)
      let y₀ :=update y j (b j)
      have heq (z: E): mix S u (update y j z) = update (mix S u y) j z:=by
        funext i
        by_cases hi: i = j
        · subst i; simp [mix,hj]
        · simp [mix,hi]
      have hq: mix (insert j S) u y = update (mix S u y) j (u j):=by
        funext i
        by_cases hi: i = j
        · subst i; simp [mix]
        · simp [mix,hi]
      have hy₁ (i: ι) (hi: i ∉ S): y₁ i = b i ∨ y₁ i = b i + u i:=by
        by_cases hij: i = j
        · subst i; simp [y₁]
        · simpa [y₁,hij] using hy i (by simpa [hij] using hi)
      have hy₀ (i: ι) (hi: i ∉ S): y₀ i = b i ∨ y₀ i = b i + u i:=by
        by_cases hij: i = j
        · subst i; simp [y₀]
        · simpa [y₀,hij] using hy i (by simpa [hij] using hi)
      have hh: P (mix (insert j S) u y) = P (mix S u y₁) - P (mix S u y₀):=by
        rw [hq,show mix S u y₁ = _ from heq _,show mix S u y₀ = _ from heq _,
          ← P.map_update_sub,add_sub_cancel_left]
      rw [hh]
      exact V.sub_mem (ih y₁ hy₁) (ih y₀ hy₀)
  have hu: P u ∈ V:=by simpa [mix] using H Finset.univ b (fun i _ => Or.inl rfl)
  change P (fun i => t • x i) ∈ V at hu
  rw [P.map_smul_univ (fun _ => t),Finset.prod_const,Finset.card_univ] at hu
  simpa [smul_smul,inv_mul_cancel₀ (pow_ne_zero (Fintype.card ι) hne)] using
    V.smul_mem ((t ^ Fintype.card ι)⁻¹) hu
theorem aux881 [BaireSpace (ι → E)]
    (l: Filter A) [l.IsCountablyGenerated]
    (P: A → MultilinearMap ℂ (fun _: ι => E) F) (V: Submodule ℂ F)
    (C: A → ℕ → Set (ι → E)) (hclosed: ∀ a m,IsClosed (C a m))
    (hcover: ∀ a x,P a x ∈ V ↔ ∃ m,x ∈ C a m)
    (hev: ∀ x, ∀ᶠ a in l,P a x ∈ V) :
    ∀ᶠ a in l, ∀ x,P a x ∈ V:=by
  by_contra hbad
  have hb: ∃ᶠ a in l, ¬ ∀ x,P a x ∈ V:=by
    unfold Filter.Frequently
    exact fun hh => hbad (hh.mono fun _ h => Classical.byContradiction h)
  obtain ⟨u,hu,hus⟩ :=exists_seq_forall_of_frequently hb
  have hU: (⋃ j: ℕ × ℕ,C (u j.1) j.2) = univ:=by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n,hn⟩ := (hu.eventually (hev x)).exists
    obtain ⟨m,hm⟩ := (hcover (u n) x).mp hn
    exact ⟨(n,m),hm⟩
  obtain ⟨j,hJ⟩ :=nonempty_interior_of_iUnion_of_closed
    (fun j: ℕ × ℕ => hclosed (u j.1) j.2) hU
  have hs: C (u j.1) j.2 ⊆ (P (u j.1)) ⁻¹' (V: Set F) :=
    fun x hx => (hcover (u j.1) x).mpr ⟨j.2,hx⟩
  exact hus j.1 (aux3768 _ _ (hJ.mono (interior_mono hs)))
end YM.Round70
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace YM.Round70
noncomputable section
variable {ι E X A: Type*} [Fintype ι] [MeasurableSpace X]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℂ E]
def aux2344 (P: MultilinearMap ℂ (fun _: ι => E) (X → ℂ))
    (μ: Measure X) (m: ℕ): Set (ι → E) :=
  {e | ∫⁻ x, ‖P e x‖ₑ ∂μ ≤ (m: ℝ≥0∞)}
omit [Fintype ι] [ContinuousAdd E] [ContinuousSMul ℂ E] in
theorem aux2347 [SequentialSpace (ι → E)]
    (P: MultilinearMap ℂ (fun _: ι => E) (X → ℂ)) (μ: Measure X) (m: ℕ)
    (hm: ∀ e,AEStronglyMeasurable (P e) μ)
    (hc: ∀ x,Continuous fun e => P e x) :
    IsClosed (aux2344 P μ m):=by
  apply IsSeqClosed.isClosed
  intro u y hu hul
  change ∫⁻ x, ‖P y x‖ₑ ∂μ ≤ (m: ℝ≥0∞)
  have hl (x: X): Tendsto (fun n => ‖P (u n) x‖ₑ) atTop (𝓝 ‖P y x‖ₑ) :=
    (((hc x).continuousAt.tendsto.comp hul).enorm)
  calc
    _ = ∫⁻ x,Filter.liminf (fun n => ‖P (u n) x‖ₑ) atTop ∂μ :=
      lintegral_congr fun x => (hl x).liminf_eq.symm
    _ ≤ Filter.liminf (fun n => ∫⁻ x, ‖P (u n) x‖ₑ ∂μ) atTop :=
      lintegral_liminf_le' (fun n => (hm (u n)).aemeasurable.enorm)
    _ ≤ (m: ℝ≥0∞):=liminf_le_of_le (h:=fun _ hb =>
      ((hb.and (Eventually.of_forall hu)).exists).elim fun _ ⟨h₁,h₂⟩ => h₁.trans h₂)
theorem aux2346 [BaireSpace (ι → E)]
    [SequentialSpace (ι → E)] (l: Filter A) [l.IsCountablyGenerated]
    (P: A → MultilinearMap ℂ (fun _: ι => E) (X → ℂ)) (μ: Measure X)
    (hm: ∀ a e,AEStronglyMeasurable (P a e) μ)
    (hc: ∀ a x,Continuous fun e => P a e x)
    (hev: ∀ e, ∀ᶠ a in l,Integrable (P a e) μ) :
    ∀ᶠ a in l, ∀ e,Integrable (P a e) μ :=by
  let Q: (X → ℂ) →ₗ[ℂ] (X → ℂ):=LinearMap.id
  let V:=YM.Round67.genuineDomain Q μ
  change ∀ᶠ a in l, ∀ e,P a e ∈ V
  apply aux881 l P V (fun a => aux2344 (P a) μ)
  · exact fun a m => aux2347 (P a) μ m (hm a) (hc a)
  · intro a e
    change Integrable (P a e) μ ↔ ∃ m: ℕ, ∫⁻ x, ‖P a e x‖ₑ ∂μ ≤ (m: ℝ≥0∞)
    rw [Integrable,hasFiniteIntegral_iff_enorm]
    refine ⟨fun h => ?_,fun ⟨m,hh⟩ => ⟨hm a e,hh.trans_lt (ENNReal.natCast_lt_top m)⟩⟩
    obtain ⟨m,hlt⟩ :=ENNReal.exists_nat_gt (ne_of_lt h.2)
    exact ⟨m,hlt.le⟩
  · exact hev
end
end YM.Round70
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped Topology
namespace YM.Y33
noncomputable section
set_option maxHeartbeats 1200000 in
def prepend {n: ℕ} (p: Spacetime × Points n): Points (n+1) :=
  WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
set_option maxHeartbeats 1200000 in
def prependIso (n: ℕ): WithLp 2 (Spacetime × Points n) ≃ₗᵢ[ℝ] Points (n+1) where
  toFun p:=prepend p.ofLp
  invFun f:=WithLp.toLp 2 (f 0,WithLp.toLp 2 (Fin.tail f.ofLp))
  left_inv p:=by cases p; rfl
  right_inv f:=by
    change WithLp.toLp 2 (Fin.cons (f.ofLp 0) (Fin.tail f.ofLp)) = f
    rw [Fin.cons_self_tail,WithLp.toLp_ofLp]
  map_add' p q:=by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  map_smul' c p:=by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  norm_map' p:=by
    change ‖prepend p.ofLp‖ = ‖p‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,Fin.sum_univ_succ]
    change ‖p.fst‖^2 + (∑ i: Fin n, ‖p.snd i‖^2) = ‖p.fst‖^2 + ‖p.snd‖^2
    rw [PiLp.norm_sq_eq_of_L2 (fun _: Fin n => Spacetime) p.snd]
set_option maxHeartbeats 1200000 in
def prependEquiv (n: ℕ): Spacetime × Points n ≃ᵐ Points (n+1) :=
  (MeasurableEquiv.toLp 2 (Spacetime × Points n)).trans (prependIso n).toMeasurableEquiv
set_option maxHeartbeats 1200000 in
theorem prepend_preserving (n: ℕ): MeasurePreserving (prependEquiv n) :=
  (prependIso n).measurePreserving.comp (WithLp.volume_preserving_toLp Spacetime (Points n))
variable {g: GaugeGroup} {C: WilsonFamily g} (T: Hierarchy C)
end
end YM.Y33
end
section
open Complex Set
namespace YM.Y776
noncomputable section
def box (L η: ℝ):=Icc 0 L ×ℂ Icc (-η) η
def weight (L η: ℝ) (z: ℂ): ℂ :=
  Complex.exp (-(↑(Real.pi / (2 * η)): ℂ) * z) - ↑(Real.exp (-(Real.pi / (2 * η)) * L))
theorem weight_re (L η: ℝ) (z: ℂ) :
    (weight L η z).re =
      Real.exp (-(Real.pi / (2 * η)) * z.re) * Real.cos (Real.pi / (2 * η) * z.im) -
        Real.exp (-(Real.pi / (2 * η)) * L):=by
  simp only [weight,sub_re,exp_re,ofReal_re,neg_mul,neg_re,neg_im,
    re_ofReal_mul,im_ofReal_mul,Real.cos_neg]
theorem edge {L η: ℝ} (hl: 1 < L) (he: 0 < η) {z: ℂ}
    (hz: z ∈ frontier (box L η)) :
    (z.re = 0 ∧ (weight L η z).re ≤ 1) ∨ (weight L η z).re ≤ 0:=by
  rw [box,frontier_reProdIm,frontier_Icc (zero_lt_one.trans hl).le,
    frontier_Icc (neg_lt_self he).le] at hz
  rcases hz with h | h
  · have hπ: Real.pi / (2 * η) * η = Real.pi / 2:=by field_simp
    have hcos: Real.cos (Real.pi / (2 * η) * z.im) = 0:=by
      rcases (show z.im = -η ∨ z.im = η from h.2) with hi | hi
      · rw [hi,mul_neg,Real.cos_neg,hπ,Real.cos_pi_div_two]
      · rw [hi,hπ,Real.cos_pi_div_two]
    right
    rw [weight_re,hcos,mul_zero]
    exact sub_nonpos.mpr (Real.exp_pos _).le
  · rcases (show z.re = 0 ∨ z.re = L from h.1) with hr | hr
    · refine Or.inl ⟨hr, ?_⟩
      rw [weight_re,hr,mul_zero,Real.exp_zero,one_mul]
      exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.cos_le_one _)
    · right
      rw [weight_re,hr]
      exact sub_nonpos.mpr (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))
theorem interior {L η: ℝ} (hl: 1 < L) (he: 0 < η) :
    0 < (weight L η 1).re ∧ (weight L η 1).re < 1:=by
  have hk: 0 < Real.pi / (2 * η):=by positivity
  rw [weight_re,one_re,one_im,mul_zero,Real.cos_zero,mul_one,mul_one]
  constructor
  · apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    nlinarith
  · exact (sub_lt_self _ (Real.exp_pos _)).trans (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk))
end
end YM.Y776
end
section
open Set Complex
namespace YM.Y40
noncomputable section
variable {n: ℕ}
def tube (R: ℝ) (V: Set (Fin n → ℝ)): Set (Fin n → ℂ) :=
  {z | (∀ i, |(z i).re| < R) ∧ (fun i => (z i).im) ∈ V}
def ray (z: Fin n → ℂ) (w: ℂ): Fin n → ℂ :=
  fun i => ((z i).im: ℂ) * I + w * ((z i).re: ℂ)
theorem ray_one (z: Fin n → ℂ): ray z 1 = z:=by
  funext i
  rw [ray,one_mul,add_comm,re_add_im]
theorem ray_left (z: Fin n → ℂ) {w: ℂ} (hw: w.re = 0) :
    ray z w = fun i => ((ray z w i).im: ℂ) * I:=by
  funext i
  have h: (ray z w i).re = 0:=by simp [ray,mul_re,hw]
  simpa only [h,ofReal_zero,zero_add] using (re_add_im (ray z w i)).symm
theorem ray_cont: Continuous (fun p: (Fin n → ℂ) × ℂ => ray p.1 p.2):=by
  apply continuous_pi
  intro i
  unfold ray
  fun_prop
theorem ray_diff (z: Fin n → ℂ): Differentiable ℂ (ray z):=by
  apply differentiable_pi.mpr
  intro i
  unfold ray
  fun_prop
variable {R: ℝ} {V: Set (Fin n → ℝ)}
theorem tube_open (hV: IsOpen V): IsOpen (tube R V):=by
  change IsOpen ({z: Fin n → ℂ | ∀ i, |(z i).re| < R} ∩
    ((fun z: Fin n → ℂ => fun i => (z i).im) ⁻¹' V))
  apply IsOpen.inter
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_re.comp (continuous_apply i)).abs continuous_const
  · exact hV.preimage (continuous_pi fun i => continuous_im.comp (continuous_apply i))
theorem rectangle {K: Set (Fin n → ℂ)} (hV: IsOpen V) (hK: IsCompact K)
    (hs: K ⊆ tube R V) :
    ∃ L η: ℝ,1 < L ∧ 0 < η ∧ ∀ z ∈ K, ∀ w ∈ Y776.box L η,
      ray z w ∈ tube R V:=by
  let f:=fun p: ((Fin n → ℂ) × ℝ) × ℂ => ray p.1.1 ((p.1.2: ℂ) + p.2)
  have hf: Continuous f :=
    ray_cont.comp (continuous_fst.fst.prodMk
      ((continuous_ofReal.comp continuous_fst.snd).add continuous_snd))
  have hbase: (K ×ˢ Icc (0: ℝ) 1) ×ˢ {(0: ℂ)} ⊆ f ⁻¹' tube R V:=by
    rintro ⟨⟨z,t⟩,u⟩ ⟨⟨hz,ht⟩,hu⟩
    obtain ⟨hr,hi⟩ :=hs hz
    have hu': u = 0:=hu
    change ray z ((t: ℂ) + u) ∈ tube R V
    rw [hu',add_zero]
    constructor
    · intro i
      have hre: (ray z t i).re = t * (z i).re:=by simp [ray]
      rw [hre,abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hr i)
    · simpa [ray] using hi
  obtain ⟨U,W,_,hW,hU,h0,hsub⟩ :=generalized_tube_lemma
    (hK.prod isCompact_Icc) isCompact_singleton ((tube_open hV).preimage hf) hbase
  obtain ⟨δ,hδ,hball⟩ :=Metric.mem_nhds_iff.mp (hW.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨1 + δ / 3, δ / 3,by linarith,by positivity, ?_⟩
  intro z hz w hw
  obtain ⟨⟨hlo,hhi⟩,him⟩ :=mem_reProdIm.mp hw
  let t:=min w.re 1
  have ht: t ∈ Icc (0: ℝ) 1:= ⟨le_min hlo zero_le_one,min_le_right _ _⟩
  have hdist: |w.re - t| ≤ δ / 3:=by
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    unfold t
    rcases le_total w.re 1 with h | h
    · rw [min_eq_left h,sub_self]
      positivity
    · rw [min_eq_right h]
      linarith
  have hpert: w - (t: ℂ) ∈ W:=by
    apply hball
    rw [Metric.mem_ball,dist_zero_right]
    apply (norm_le_abs_re_add_abs_im _).trans_lt
    rw [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
    linarith [show |w.im| ≤ δ / 3 from abs_le.mpr him]
  have hm: ray z ((t: ℂ) + (w - (t: ℂ))) ∈ tube R V :=
    hsub (show ((z,t),w - (t: ℂ)) ∈ U ×ˢ W from ⟨hU ⟨hz,ht⟩,hpert⟩)
  rwa [add_sub_cancel] at hm
end
end YM.Y40
end
section
open Filter Function Set
open scoped Topology
namespace YM.Y101
variable {ι E F: Type*} [Fintype ι] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
omit [IsTopologicalAddGroup E] in
theorem at_zero_slot (M: MultilinearMap ℂ (fun _: ι => E) F)
    {C: ℝ} {V: Set (ι → E)} (hv: V ∈ 𝓝 0) (hb: ∀ x ∈ V, ‖M x‖ ≤ C)
    {x: ι → E} (i: ι) (hx: x i = 0): ContinuousAt M x:=by
  classical
  have hne: ∀ᶠ c: ℂ in 𝓝[≠] 0,c ≠ 0:=self_mem_nhdsWithin
  have hd: Tendsto (fun d: ℂ => d • x) (𝓝[≠] 0) (𝓝 0):=by
    have ht: Continuous (fun d: ℂ => d • x):=by fun_prop
    simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:= {(0: ℂ)}ᶜ))
  obtain ⟨d,hd₀,hdV⟩ := (hne.and (hd.eventually (interior_mem_nhds.mpr hv))).exists
  rw [ContinuousAt,M.map_coord_zero i hx]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht: Tendsto (fun c: ℂ => ‖c‖ * C) (𝓝[≠] 0) (𝓝 0):=by
    have hu: Continuous (fun c: ℂ => ‖c‖ * C):=by fun_prop
    simpa using (hu.tendsto 0).mono_left (nhdsWithin_le_nhds (s:= {(0: ℂ)}ᶜ))
  obtain ⟨c,hc,hsmall⟩ := (hne.and (ht.eventually (gt_mem_nhds hε))).exists
  let r:= (c * d ^ (Fintype.card ι - 1))⁻¹
  let A (y: ι → E):=update (d • y) i (r • y i)
  have hA: Continuous A:=by
    unfold A
    fun_prop
  have hAx: A x = d • x:=by
    have he: r • x i = (d • x) i:=by simp [hx]
    unfold A
    rw [he,update_eq_self]
  have hval (y: ι → E): c • M (A y) = M y:=by
    unfold A r
    rw [M.map_update_smul_left,M.map_update_smul,update_eq_self,
      smul_smul,smul_smul,
      mul_inv_cancel₀ (mul_ne_zero hc (pow_ne_zero _ hd₀)),one_smul]
  have hmem: ∀ᶠ y in 𝓝 x,A y ∈ V :=
    hA.continuousAt (mem_interior_iff_mem_nhds.mp (by rw [hAx]; exact hdV))
  filter_upwards [hmem] with y hy
  rw [dist_zero_right, ← hval y,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hb _ hy) (norm_nonneg c)).trans_lt hsmall
theorem continuous (M: MultilinearMap ℂ (fun _: ι => E) F)
    {C: ℝ} {V: Set (ι → E)} (hv: V ∈ 𝓝 0) (hb: ∀ x ∈ V, ‖M x‖ ≤ C) :
    Continuous M:=by
  classical
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hexp: ⇑M = fun y => ∑ s: Finset ι,M (s.piecewise (y - x) x):=by
    funext y
    rw [← M.map_add_univ,sub_add_cancel]
  rw [hexp,ContinuousAt]
  refine tendsto_finsetSum _ fun s _ => ?_
  by_cases hs: s = ∅
  · subst s
    simp only [Finset.piecewise_empty]
    exact tendsto_const_nhds
  obtain ⟨i,hi⟩ :=Finset.nonempty_iff_ne_empty.mpr hs
  let A (y: ι → E):=s.piecewise (y - x) x
  have hA: Continuous A:=by
    apply continuous_pi
    intro j
    by_cases hj: j ∈ s
    · simp only [A,Finset.piecewise,if_pos hj,Pi.sub_apply]
      exact (continuous_apply j).sub continuous_const
    · simp only [A,Finset.piecewise,if_neg hj]
      exact continuous_const
  have hi': A x i = 0:=by simp [A,hi]
  exact (at_zero_slot M hv hb i hi').tendsto.comp (hA.tendsto x)
end YM.Y101
end
section
namespace YM.Y65
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1700000 in
abbrev X (n: ℕ):=Hierarchy.OPEPoints n
end
end YM.Y65
end
section
namespace YM.Y796
open MeasureTheory Filter
open scoped Topology Uniformity
noncomputable section
variable {X E: Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 2400000 in
def jet (r: ℕ) (x: E): (SchwartzMap E ℂ) →ₗ[ℂ] (E [×r]→L[ℝ] ℂ) where
  toFun f:=iteratedFDeriv ℝ r f x
  map_add' f g:=iteratedFDeriv_add_apply (f.smooth r).contDiffAt (g.smooth r).contDiffAt
  map_smul' _c f:=iteratedFDeriv_const_smul_apply (f.smooth r).contDiffAt
end
end YM.Y796
end
section
namespace YM.Y16
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YM.Y65
open MeasureTheory Filter FourierTransform Distribution
open scoped Topology
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
set_option maxHeartbeats 1400000 in
def liftedLabels (a: Fin n → T.Tag): Fin n → T.labels.carrier :=
  fun i => T.toLabel (a i).1 (a i).2
set_option maxHeartbeats 1400000 in
def boundarySample (a: Fin n → T.Tag) (height: Fin n → ℝ) (r: ℝ)
    (f: Fin n → TestFunction): ℂ :=
  ∫ x: Points n,T.continuation a (Hierarchy.complexShift r height x) (Hierarchy.spatialPoints x) *
    Hierarchy.tensorTest f x
end
end YM.Y16
end
section
namespace YM.Y840
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YM.Y65 YM.Y16
open MeasureTheory Metric Filter Set Distribution
open scoped Topology InnerProductSpace
noncomputable section
variable {n: ℕ} {G: GaugeGroup} {C: WilsonFamily G}
set_option maxHeartbeats 3200000 in
def strip (b: ℝ): Set ℂ := {z | 0 < z.im ∧ z.im < b}
set_option maxHeartbeats 3200000 in
def clocks (height: Fin n → ℝ) (q: X n) (z: ℂ): Fin n → ℂ :=
  fun i => (time (q.ofLp i):ℂ)+(height i:ℂ)*z
set_option maxHeartbeats 3200000 in
def original (T: Hierarchy C) (a: Fin n → T.Tag) (height: Fin n → ℝ)
    (z: ℂ) (q: X n): ℂ :=
  T.continuation a (clocks height q z) (Hierarchy.spatialPoints q)
end
end YM.Y840
end
section
namespace YM.Y126
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YM.Y65 YM.Y16
open YM.Y840
open MeasureTheory Filter Set Distribution
open scoped Topology
noncomputable section
variable {n: ℕ} {G: GaugeGroup} {C: WilsonFamily G}
set_option maxHeartbeats 3000000 in
theorem aux3665 (T: Hierarchy C) (a: Fin n → T.Tag)
    (m: ℕ) (height: Fin n → ℝ) (d: ℝ) (hd: 0 < d)
    (h: ContinuousOn (Function.uncurry (T.continuation a))
      ({z: Fin n → ℂ | ∃ r: ℝ,0 < r ∧ r < 1/((m:ℝ)+1) ∧
        ∃ h ∈ Metric.ball height d, (fun i => (z i).im) = r • h} ×ˢ
        (univ: Set (Hierarchy.OPESpacePoints n)))) :
    ContinuousOn (fun z: ℂ × X n => original T a height z.1 z.2)
      (strip (1/((m:ℝ)+1)) ×ˢ univ):=by
  have hc: Continuous (fun p: ℂ × X n => clocks height p.2 p.1):=by
    apply continuous_pi
    intro i
    have ht: Continuous (fun p: ℂ × X n => time (p.2.ofLp i)) :=
      (PiLp.continuous_apply 2 _ timeAxis).comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
    exact (Complex.continuous_ofReal.comp ht).add (continuous_const.mul continuous_fst)
  have hs: Continuous (fun p: ℂ × X n => Hierarchy.spatialPoints p.2):=by
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (fun _: Fin 3 => ℝ)).comp
    exact continuous_pi fun j => (PiLp.continuous_apply 2 _ j.castSucc).comp
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  refine h.comp (hc.prodMk hs).continuousOn ?_
  intro p hp
  refine ⟨⟨p.1.im,hp.1.1,hp.1.2,height,Metric.mem_ball_self hd,?_⟩,Set.mem_univ _⟩
  funext i
  change (clocks height p.2 p.1 i).im = p.1.im * height i
  simp [clocks,mul_comm]
end
end YM.Y126
end
section
namespace YM.Y120
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YM.Y16
open MeasureTheory
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} {n m: ℕ}
set_option maxHeartbeats 2400000 in
def Witness (A: Hierarchy C) (a: Fin n → A.Tag): Prop :=
  ∃ f: Fin n → TestFunction, (∀ i,HasCompactSupport (f i: Spacetime → ℂ)) ∧
    A.theory.fields.vacuumExpectation (liftedLabels A a) f ≠ 0
end
end YM.Y120
end
section
namespace YM.Y203
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YM.Y16
open YM.Y65 YM.Y840
open YM.Y120
open Set Distribution
open scoped InnerProductSpace
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} {n: ℕ}
set_option maxHeartbeats 2700000 in
def WitnessStrips (T: Hierarchy C): Prop :=
  ∀ (k: ℕ) (a: Fin k → T.Tag),Witness T a →
    ∃ (height: Fin k → ℝ) (b: ℝ),StrictMono height ∧ 0 < b ∧
      ContinuousOn (fun z: ℂ × X k => original T a height z.1 z.2) (strip b ×ˢ univ)
end
end YM.Y203
end
section
open MeasureTheory
namespace YM.Y50
variable {n: ℕ}
noncomputable def join (p: (Fin n → ℝ) × (Fin n → ℝ)): Fin n → ℂ :=
  fun i => (p.1 i: ℂ) + (p.2 i: ℂ) * Complex.I
theorem preserving (n: ℕ): MeasurePreserving (join (n:=n)):=by
  have hp:= (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
  have hc: MeasurePreserving (fun (p: Fin n → ℝ × ℝ) i =>
      Complex.measurableEquivRealProd.symm (p i)) :=
    volume_preserving_pi (fun _ => Complex.volume_preserving_equiv_real_prod.symm)
  convert! hc.comp hp using 1
  funext p i
  change join p i = Complex.measurableEquivRealProd.symm (p.1 i,p.2 i)
  apply Complex.ext <;> simp [join]
theorem embedding (n: ℕ): MeasurableEmbedding (join (n:=n)):=by
  apply (preserving n).measurable.measurableEmbedding
  intro p q h
  apply Prod.ext
  · funext i
    simpa [join] using congrArg Complex.re (congrFun h i)
  · funext i
    simpa [join] using congrArg Complex.im (congrFun h i)
theorem integral (f: (Fin n → ℂ) → ℂ) :
    (∫ p: (Fin n → ℝ) × (Fin n → ℝ),f (join p)) = ∫ q,f q :=
  (preserving n).integral_comp (embedding n) f
theorem integrable_iff (f: (Fin n → ℂ) → ℂ) :
    Integrable (fun p => f (join p)) ↔ Integrable f :=
  (preserving n).integrable_comp_emb (embedding n)
end YM.Y50
end
section
open MeasureTheory Metric Filter
namespace YM.Y47
variable {n: ℕ} (μ: Measure ℂ) [IsProbabilityMeasure μ] {R: ℝ}
theorem ae_ball (h: ∀ᵐ z ∂μ,z ∈ closedBall (0: ℂ) R) (hR: 0 < R) :
    ∀ᵐ z ∂Measure.pi (fun _: Fin n => μ),z ∈ closedBall 0 R:=by
  have hall: ∀ᵐ z ∂Measure.pi (fun _: Fin n => μ),
      ∀ i,z i ∈ closedBall (0: ℂ) R :=
    eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ :=fun _: Fin n => μ) (i:=i)).eventually h
  filter_upwards [hall] with z hz
  exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR.le).mpr
    fun i => mem_closedBall_zero_iff.mp (hz i))
theorem cons_mem (hR: 0 < R) {w: ℂ} {z: Fin n → ℂ}
    (hw: w ∈ closedBall 0 R) (hz: z ∈ closedBall 0 R) :
    Fin.cons (α :=fun _ => ℂ) w z ∈ closedBall 0 R:=by
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg hR.le).mpr
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact ⟨mem_closedBall_zero_iff.mp hw,
    (pi_norm_le_iff_of_nonneg hR.le).mp (mem_closedBall_zero_iff.mp hz)⟩
theorem split {f: (Fin (n + 1) → ℂ) → ℂ}
    (hi: Integrable f (Measure.pi (fun _: Fin (n + 1) => μ))) :
    (∫ z,f z ∂Measure.pi (fun _: Fin (n + 1) => μ)) =
      ∫ w, ∫ z,f (Fin.cons w z) ∂Measure.pi (fun _: Fin n => μ) ∂μ :=by
  have mp:= (measurePreserving_piFinSuccAbove (fun _: Fin (n + 1) => μ) 0).symm
  have hp:= (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  rw [← mp.integral_comp' f]
  refine (integral_prod _ hp).trans ?_
  simp only [Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero']
theorem product (h: ∀ᵐ z ∂μ,z ∈ closedBall (0: ℂ) R) (hR: 0 < R)
    (hmean: ∀ f: ℂ → ℂ,DifferentiableOn ℂ f (closedBall (0: ℂ) R) →
      (∫ z,f z ∂μ) = f 0)
    {f: (Fin n → ℂ) → ℂ} (hf: DifferentiableOn ℂ f (closedBall 0 R)) :
    (∫ z,f z ∂Measure.pi (fun _: Fin n => μ)) = f 0:=by
  induction n with
  | zero =>
    exact integral_eq_const (Eventually.of_forall fun z => congrArg f (Subsingleton.elim z 0))
  | succ n ih =>
    have hi: Integrable f (Measure.pi (fun _: Fin (n + 1) => μ)):=by
      rw [← Measure.restrict_eq_self_of_ae_mem (ae_ball μ h hR (n:=n + 1))]
      exact hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    rw [split μ hi]
    let g (w: ℂ):=f (Fin.cons w (0: Fin n → ℂ))
    have hg: DifferentiableOn ℂ g (closedBall 0 R):=by
      apply hf.comp (f:=fun w: ℂ => Fin.cons w (0: Fin n → ℂ))
      · fun_prop
      · exact fun _ hw => cons_mem hR hw (mem_closedBall_self hR.le)
    calc
      _ = ∫ w,g w ∂μ :=by
        apply integral_congr_ae
        filter_upwards [h] with w hw
        apply ih (f:=fun z => f (Fin.cons w z))
        apply hf.comp (f:=fun z: Fin n → ℂ => Fin.cons w z)
        · fun_prop
        · exact fun _ hz => cons_mem hR hw hz
      _ = g 0:=hmean g hg
      _ = f 0:=by
        apply congrArg f
        funext i
        cases i using Fin.cases <;> simp
end YM.Y47
end
section
open MeasureTheory Metric Set
open scoped Real
namespace YM.Y774
theorem angular (u: ℂ → ℂ) (r: ℝ) :
    (∫ θ in Ioo (-π) π,u (circleMap 0 r θ)) = (2 * π) • Real.circleAverage u 0 r:=by
  rw [Real.circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ => u (circleMap 0 r θ)),
    zero_add,show 2 * π + -π = π by ring,smul_inv_smul₀ (by positivity: 2 * π ≠ 0),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]: -π ≤ π),
    restrict_Ioo_eq_restrict_Ioc]
theorem polar {R: ℝ} (hr: 0 < R) {u: ℂ → ℂ}
    (hu: ContinuousOn u (closedBall (0: ℂ) R)) (hs: ∀ z,R ≤ ‖z‖ → u z = 0) :
    (∫ z,u z) = ∫ r in (0: ℝ)..R,r • ((2 * π) • Real.circleAverage u 0 r):=by
  let v (p: ℝ × ℝ):=p.1 • u (circleMap 0 p.1 p.2)
  have hp (p: ℝ × ℝ): Complex.polarCoord.symm p = circleMap 0 p.1 p.2:=by
    simp [Complex.polarCoord_symm_apply,circleMap,Complex.exp_mul_I]
  have hcont: ContinuousOn v (Icc 0 R ×ˢ Icc (-π) π):=by
    apply continuous_fst.continuousOn.smul
    apply hu.comp (f:=fun p: ℝ × ℝ => circleMap 0 p.1 p.2)
    · unfold circleMap
      fun_prop
    · intro p hp'
      rw [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hp'.1.1]
      exact hp'.1.2
  have hi: IntegrableOn v (Ioc 0 R ×ˢ Ioo (-π) π) (volume.prod volume) :=
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target,Measure.volume_eq_prod,
    intervalIntegral.integral_of_le hr.le]
  simp_rw [hp]
  calc
    _ = ∫ p in Ioc 0 R ×ˢ Ioo (-π) π,v p ∂volume.prod volume:=by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioi.prod measurableSet_Ioo)
        (Set.prod_mono Ioc_subset_Ioi_self Set.Subset.rfl)
      intro p h
      have hR: R ≤ p.1:=le_of_not_gt fun hlt => h.2 ⟨⟨h.1.1,hlt.le⟩,h.1.2⟩
      have hn: R ≤ ‖circleMap 0 p.1 p.2‖ :=by
        rw [norm_circleMap_zero]
        exact hR.trans (le_abs_self _)
      simp [hs _ hn]
    _ = _:=by
      rw [setIntegral_prod v hi]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      simp only [v,integral_smul,angular]
theorem mean {R: ℝ} (hr: 0 < R) {g: ℂ → ℝ} (hc: Continuous g)
    (hs: ∀ z,R ≤ ‖z‖ → g z = 0) (hrad: ∀ z w, ‖z‖ = ‖w‖ → g z = g w)
    (hi: ∫ z,g z = 1) {f: ℂ → ℂ}
    (hf: DifferentiableOn ℂ f (closedBall (0: ℂ) R)) :
    ∫ z, (g z: ℂ) * f z = f 0:=by
  have hg: Continuous (fun z => (g z: ℂ)):=Complex.continuous_ofReal.comp hc
  have hs' (u: ℂ → ℂ) (z: ℂ) (hz: R ≤ ‖z‖): (g z: ℂ) * u z = 0:=by
    rw [hs z hz,Complex.ofReal_zero,zero_mul]
  have h0:=polar (u:=fun z => (g z: ℂ) * f 0) hr (hg.continuousOn.mul continuousOn_const)
    (hs' (fun _ => f 0))
  rw [integral_mul_const,integral_complex_ofReal,hi,Complex.ofReal_one,one_mul] at h0
  refine (polar (u:=fun z => (g z: ℂ) * f z) hr
    (hg.continuousOn.mul hf.continuousOn) (hs' f)).trans (Eq.trans ?_ h0.symm)
  rw [intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le hr.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r h
  have hmean: Real.circleAverage f 0 r = f 0:=by
    apply DiffContOnCl.circleAverage
    apply hf.diffContOnCl_ball
    exact closedBall_subset_closedBall (by rw [abs_of_pos h.1]; exact h.2)
  have hradial (u: ℂ → ℂ) :
      Real.circleAverage (fun z => (g z: ℂ) * u z) 0 r =
        (g r: ℂ) • Real.circleAverage u 0 r:=by
    rw [← Real.circleAverage_fun_smul]
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    dsimp only
    rw [hrad z r (by rw [hz,Complex.norm_real,Real.norm_eq_abs]),smul_eq_mul]
  dsimp only
  rw [hradial f,hradial (fun _ => f 0),hmean,Real.circleAverage_const]
end YM.Y774
end
section
open MeasureTheory
open scoped ContDiff
namespace YM.Y771
noncomputable section
theorem exists_bump (X: Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [Measure.IsAddHaarMeasure (volume: Measure X)] {R: ℝ} (hr: 0 < R) :
    ∃ g: X → ℝ,ContDiff ℝ ∞ g ∧ (∀ z,0 ≤ g z) ∧ (∀ z,R ≤ ‖z‖ → g z = 0) ∧
      (∀ z w, ‖z‖ = ‖w‖ → g z = g w) ∧ (∫ z,g z) = 1:=by
  let b (z: X):=Real.smoothTransition (R ^ 2 - ‖z‖ ^ 2)
  have hb: ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hn: 0 ≤ b:=fun _ => Real.smoothTransition.nonneg _
  have hz (z: X) (h: R ≤ ‖z‖): b z = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hr.le h _))
  have hc: HasCompactSupport b:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0: X) R)
    intro z h
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h' => h (hz z h'.le))
  have h₀: b 0 ≠ 0:=by
    apply (Real.smoothTransition.pos_of_pos _).ne'
    rw [norm_zero,zero_pow (by decide: 2 ≠ 0),sub_zero]
    positivity
  have hi: 0 < ∫ z,b z :=
    hb.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn h₀
  refine ⟨fun z => b z / ∫ w,b w,hb.div_const _,fun z => div_nonneg (hn z) hi.le,
    fun z h => by simp only [hz z h,zero_div], ?_, ?_⟩
  · intro z w h
    simp only [b,h]
  · rw [integral_div,div_self hi.ne']
variable {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def rescale (g: X → ℝ) (x: X) (r: ℝ) (z: X): ℝ :=
  (r ^ Module.finrank ℝ X)⁻¹ * g (r⁻¹ • (z - x))
variable [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [Measure.IsAddHaarMeasure (volume: Measure X)]
theorem aux1852 {E: Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g: X → ℝ) (f: X → E) (x: X) {r: ℝ} (hr: 0 < r) :
    (∫ z,rescale g x r z • f z) = ∫ u,g u • f (x + r • u):=by
  let H (u: X):=g u • f (x + r • u)
  have he (z: X): rescale g x r z • f z =
      (r ^ Module.finrank ℝ X)⁻¹ • H (r⁻¹ • (z + -x)):=by
    rw [rescale,mul_smul]
    simp only [H,smul_inv_smul₀ hr.ne', ← sub_eq_add_neg,add_sub_cancel]
  simp_rw [he]
  rw [integral_smul,integral_add_right_eq_self (f:=fun z: X => H (r⁻¹ • z)) (-x),
    Measure.integral_comp_inv_smul_of_nonneg volume H hr.le,
    inv_smul_smul₀ (pow_ne_zero _ hr.ne')]
theorem integral_rescale (g: X → ℝ) (x: X) {r: ℝ} (hr: 0 < r) :
    (∫ z,rescale g x r z) = ∫ z,g z:=by
  simpa using aux1852 g (fun _ => (1: ℝ)) x hr
theorem aux1851 (g: X → ℝ) (hg: (∫ z,g z) = 1)
    (x: X) {r: ℝ} (hr: 0 < r): (∫ z,rescale g x r z) = 1 :=
  (integral_rescale g x hr).trans hg
end
end YM.Y771
end
section
open MeasureTheory Set Filter
namespace YM.Y60
noncomputable section
variable {X: Type*} [MeasureSpace X]
set_option maxHeartbeats 550000 in
def prob (g: X → ℝ): Measure X:=volume.withDensity (fun x => ENNReal.ofReal (g x))
set_option maxHeartbeats 550000 in
theorem apply {g: X → ℝ} (h: Integrable g) (hn: ∀ x,0 ≤ g x)
    {s: Set X} (hs: MeasurableSet s) :
    prob g s = ENNReal.ofReal (∫ x in s,g x):=by
  rw [prob,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal h.integrableOn
    (Eventually.of_forall hn)]
set_option maxHeartbeats 550000 in
theorem probability {g: X → ℝ} (h: Integrable g) (hn: ∀ x,0 ≤ g x)
    (hi: ∫ x,g x = 1): IsProbabilityMeasure (prob g):=by
  constructor
  rw [apply h hn MeasurableSet.univ,setIntegral_univ,hi,ENNReal.ofReal_one]
set_option maxHeartbeats 550000 in
theorem ae {g: X → ℝ} (h: Integrable g) (hn: ∀ x,0 ≤ g x)
    {s: Set X} (hs: MeasurableSet s) (hz: ∀ x ∉ s,g x = 0) :
    ∀ᵐ x ∂prob g,x ∈ s:=by
  rw [ae_iff]
  change prob g sᶜ = 0
  rw [apply h hn hs.compl,show (∫ x in sᶜ,g x) = 0 from
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hz x hx)]
  simp
set_option maxHeartbeats 550000 in
theorem integral {g: X → ℝ} (h: Measurable g) (hn: ∀ x,0 ≤ g x) (f: X → ℂ) :
    (∫ x,f x ∂prob g) = ∫ x, (g x: ℂ) * f x:=by
  unfold prob
  rw [integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (hn x),Complex.real_smul]
set_option maxHeartbeats 550000 in
theorem integrable {g: X → ℝ} (h: Measurable g) (hn: ∀ x,0 ≤ g x) (f: X → ℂ) :
    Integrable f (prob g) ↔ Integrable (fun x => (g x: ℂ) * f x):=by
  unfold prob
  rw [integrable_withDensity_iff_integrable_smul' h.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),Complex.real_smul]
variable [SigmaFinite (volume: Measure X)] {n: ℕ}
set_option maxHeartbeats 550000 in
def density (g: Fin n → X → ℝ) (x: Fin n → X):= ∏ i,g i (x i)
set_option maxHeartbeats 550000 in
theorem pi (g: Fin n → X → ℝ) (h: ∀ i,Integrable (g i))
    (hn: ∀ i x,0 ≤ g i x) (hi: ∀ i, ∫ x,g i x = 1) :
    Measure.pi (fun i => prob (g i)) = prob (density g):=by
  have: ∀ i,IsProbabilityMeasure (prob (g i)):=fun i =>
    probability (h i) (hn i) (hi i)
  refine Measure.pi_eq fun s hs => ?_
  have hd: Integrable (density g) :=
    Integrable.fin_nat_prod (μ :=fun _ => volume) h
  rw [apply hd (fun x => Finset.prod_nonneg fun i _ => hn i (x i))
    (MeasurableSet.univ_pi hs)]
  change ENNReal.ofReal (∫ x, ∏ i,g i (x i)
    ∂(Measure.pi (fun _: Fin n => (volume: Measure X))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi,integral_fin_nat_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hn i))]
  exact Finset.prod_congr rfl fun i _ => (apply (h i) (hn i) (hs i)).symm
end
end YM.Y60
end
section
open MeasureTheory Metric
open scoped ContDiff
namespace YM.Y43
open Y60
noncomputable section
set_option maxHeartbeats 650000 in
def window {n: ℕ} (g: ℂ → ℝ) (u: Fin n → ℂ):= ∏ i,g (u i)
set_option maxHeartbeats 650000 in
theorem law {a: ℝ} (ha: 0 < a) :
    ∃ g: ℂ → ℝ,ContDiff ℝ ∞ g ∧ (∀ u,0 ≤ g u) ∧ (∀ u,a ≤ ‖u‖ → g u = 0) ∧
      ∀ n: ℕ,IsProbabilityMeasure (prob (window (n:=n) g)) ∧
        (∀ᵐ u ∂prob (window (n:=n) g),u ∈ closedBall 0 a) ∧
        ∀ f: (Fin n → ℂ) → ℂ,DifferentiableOn ℂ f (closedBall 0 a) →
          (∫ u,f u ∂prob (window g)) = f 0:=by
  obtain ⟨g,hg,hp,hs,hr,hi⟩ :=Y771.exists_bump ℂ ha
  have hc: HasCompactSupport g:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0: ℂ) a)
    exact fun u hu => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hu (hs u h.le))
  have he: Integrable g:=hg.continuous.integrable_of_hasCompactSupport hc
  have: IsProbabilityMeasure (prob g):=probability he hp hi
  have hm: ∀ᵐ u ∂prob g,u ∈ closedBall 0 a :=
    Y60.ae he hp measurableSet_closedBall
      (fun u hu => hs u (lt_of_not_ge (fun h => hu (mem_closedBall_zero_iff.mpr h))).le)
  have hmean (f: ℂ → ℂ) (hf: DifferentiableOn ℂ f (closedBall 0 a)) :
      (∫ u,f u ∂prob g) = f 0:=by
    rw [Y60.integral hg.continuous.measurable hp]
    exact Y774.mean ha hg.continuous hs hr hi hf
  refine ⟨g,hg,hp,hs,fun n => ?_⟩
  have hpi: prob (window (n:=n) g) = Measure.pi (fun _: Fin n => prob g) :=
    (Y60.pi (fun _: Fin n => g) (fun _ => he) (fun _ => hp) (fun _ => hi)).symm
  rw [hpi]
  exact ⟨inferInstance,Y47.ae_ball _ hm ha,
    fun _ hf => Y47.product _ hm ha hmean hf⟩
end
end YM.Y43
end
section
open MeasureTheory Metric Set
namespace YM.Y94
variable {X: Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ: Measure X} [IsProbabilityMeasure μ] {K: Set X}
set_option maxHeartbeats 650000 in
theorem integrable (hk: IsCompact K) (hm: ∀ᵐ x ∂μ,x ∈ K)
    {f: X → ℂ} (hf: ContinuousOn f K): Integrable f μ :=by
  have h: Integrable f (μ.restrict K):=hf.integrableOn_compact hk
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at h
set_option maxHeartbeats 650000 in
theorem analytic (hk: IsCompact K) (hm: ∀ᵐ x ∂μ,x ∈ K)
    {U: Set ℂ} (ho: IsOpen U) {F: ℂ → X → ℂ}
    (hc: ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (ha: ∀ x,DifferentiableOn ℂ (fun z => F z x) U) :
    DifferentiableOn ℂ (fun z => ∫ x,F z x ∂μ) U:=by
  refine Y904.aux1757
    (F:=F) ho ha ?_ ?_
  · intro z hz
    have hf: ContinuousOn (F z) K :=
      hc.comp (f:=fun x: X => (z,x)) (by fun_prop) (fun _ hx => ⟨hz,hx⟩)
    exact (integrable hk hm hf).aestronglyMeasurable
  · intro c hcU
    obtain ⟨R,hR,hsub⟩ :=Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hcU)
    have hball: ball c (2 * (R / 2)) ⊆ closedBall c R:=by
      rw [mul_div_cancel₀ _ (by norm_num: (2: ℝ) ≠ 0)]
      exact ball_subset_closedBall
    obtain ⟨B,hB⟩ := ((isCompact_closedBall c R).prod hk).exists_bound_of_continuousOn
      (hc.mono (Set.prod_mono hsub (Set.Subset.rfl)))
    refine ⟨R / 2,half_pos hR,hball.trans hsub,fun _ => B,integrable_const B, ?_⟩
    filter_upwards [hm] with x hx z hz
    exact hB (z,x) ⟨hball hz,hx⟩
end YM.Y94
end
section
open MeasureTheory Metric Set
namespace YM.Y99
variable {n: ℕ} {X: Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ: Measure X} [IsProbabilityMeasure μ]
  {ν: Measure (Fin n → ℂ)} [IsProbabilityMeasure ν] {S: Set X}
  {a: ℝ} {z: Fin n → ℂ} {F: (Fin n → ℂ) → X → ℂ}
set_option maxHeartbeats 650000 in
theorem swap (hS: IsCompact S) (hm: ∀ᵐ x ∂μ,x ∈ S)
    (hn: ∀ᵐ u ∂ν,u ∈ closedBall 0 a)
    (hmean: ∀ f: (Fin n → ℂ) → ℂ,DifferentiableOn ℂ f (closedBall 0 a) →
      (∫ u,f u ∂ν) = f 0)
    (hc: ContinuousOn (Function.uncurry F) (closedBall z a ×ˢ S))
    (ha: ∀ x,DifferentiableOn ℂ (fun u => F u x) (closedBall z a)) :
    Integrable (fun u => ∫ x,F (z + u) x ∂μ) ν ∧
      (∫ u, ∫ x,F (z + u) x ∂μ ∂ν) = ∫ x,F z x ∂μ :=by
  have hmap: MapsTo (fun u => z + u) (closedBall 0 a) (closedBall z a):=by
    intro u hu
    simpa [mem_closedBall,dist_eq_norm] using hu
  have hi: Integrable (Function.uncurry (fun u x => F (z + u) x)) (ν.prod μ):=by
    refine Y94.integrable ((isCompact_closedBall 0 a).prod hS) ?_ ?_
    · apply (Measure.ae_prod_mem_iff_ae_ae_mem
        (measurableSet_closedBall.prod hS.measurableSet)).mpr
      exact hn.mono fun _ hu => hm.mono fun _ hx => ⟨hu,hx⟩
    · exact hc.comp (f:=fun p: (Fin n → ℂ) × X => (z + p.1,p.2))
        (by fun_prop) (fun _ hp => ⟨hmap hp.1,hp.2⟩)
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  apply integral_congr_ae
  filter_upwards with x
  have hd: DifferentiableOn ℂ (fun u => F (z + u) x) (closedBall 0 a) :=
    (ha x).comp (by fun_prop) hmap
  simpa only [add_zero] using hmean _ hd
end YM.Y99
end
section
open Set Metric MeasureTheory
open scoped ContDiff
namespace YM.Y48
open Y50 Y43 Y60
noncomputable section
variable {n: ℕ}
set_option maxHeartbeats 800000 in
def slice (g: ℂ → ℝ) (H: (Fin n → ℂ) → ℂ) (z: Fin n → ℂ) (v: Fin n → ℝ) :=
  ∫ u: Fin n → ℝ, (window g (Y50.join (u,v)): ℂ) *
    H (z + Y50.join (u,v))
set_option maxHeartbeats 800000 in
theorem outside {a: ℝ} (ha: 0 < a) {g: ℂ → ℝ} (hs: ∀ w,a ≤ ‖w‖ → g w = 0)
    (H: (Fin n → ℂ) → ℂ) (z: Fin n → ℂ) {v: Fin n → ℝ} (hv: a < ‖v‖) :
    slice g H z v = 0:=by
  obtain ⟨i,hi⟩ :=not_forall.mp (mt (pi_norm_le_iff_of_nonneg ha.le).mpr hv.not_ge)
  have hw (u: Fin n → ℝ): window g (Y50.join (u,v)) = 0:=by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply hs
    refine (le_of_not_ge hi).trans ?_
    simpa [Y50.join] using
      Complex.abs_im_le_norm (Y50.join (u,v) i)
  simp [slice,hw]
set_option maxHeartbeats 800000 in
theorem integrate {g: ℂ → ℝ} (hg: Continuous g) (hp: ∀ u,0 ≤ g u)
    (H: (Fin n → ℂ) → ℂ) (z: Fin n → ℂ)
    (hi: Integrable (fun u => H (z+u)) (prob (window g))) :
    (∫ u,H (z+u) ∂prob (window g)) = ∫ v,slice g H z v:=by
  have hc: Measurable (window (n:=n) g) :=
    (continuous_finsetProd _ fun i _ => hg.comp (continuous_apply i)).measurable
  have hn: ∀ u: Fin n → ℂ,0 ≤ window g u :=
    fun _ => Finset.prod_nonneg fun _ _ => hp _
  have hm:= (Y60.integrable hc hn _).mp hi
  rw [Y60.integral hc hn,← Y50.integral]
  exact integral_prod_symm _ ((Y50.integrable_iff _).mpr hm)
set_option maxHeartbeats 800000 in
theorem bound {X: Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {a: ℝ} (ha: 0 < a) (n: ℕ) :
    ∃ g: ℂ → ℝ,ContDiff ℝ ∞ g ∧ (∀ u,a ≤ ‖u‖ → g u = 0) ∧
      ∀ (F: (Fin n → ℂ) → X → ℂ) (z: Fin n → ℂ) (μ: Measure X)
        [IsProbabilityMeasure μ] (S: Set X),IsCompact S → (∀ᵐ x ∂μ,x ∈ S) →
        ContinuousOn (Function.uncurry F) (closedBall z a ×ˢ S) →
        (∀ x,DifferentiableOn ℂ (fun w => F w x) (closedBall z a)) →
        ∀ B: ℝ, (∀ v: Fin n → ℝ, ‖v‖ ≤ a →
          ‖slice g (fun w => ∫ x,F w x ∂μ) z v‖ ≤ B) →
        ‖∫ x,F z x ∂μ‖ ≤ B * volume.real (closedBall (0: Fin n → ℝ) a):=by
  obtain ⟨g,hg,hp,hs,hl⟩ :=law ha
  obtain ⟨hν,hn,hmean⟩ :=hl n
  refine ⟨g,hg,hs,?_⟩
  intro F z μ hμ S hS hm hc hf B hb
  let H:=fun w => ∫ x,F w x ∂μ
  obtain ⟨hi,he⟩ :=Y99.swap hS hm hn hmean hc hf
  have he': (∫ v,slice g H z v) = ∫ x,F z x ∂μ :=
    (integrate hg.continuous hp H z hi).symm.trans he
  have hsub: Function.support (slice g H z) ⊆ closedBall 0 a :=
    fun _ hv => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hv (outside ha hs H z h))
  rw [← he',← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=closedBall (0: Fin n → ℝ) a) (fun v hv => not_not.mp fun h => hv (hsub h))]
  exact norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    (fun v hv => hb v (mem_closedBall_zero_iff.mp hv))
end
end YM.Y48
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Y902
namespace YM.Y806
noncomputable section
set_option maxHeartbeats 800000 in
def dil (ρ: ℝ): Spacetime →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap {
    toFun:=fun q => pointIso (WithLp.toLp 2 (ρ⁻¹ • spatial q,time q))
    map_add' :=by
      intro p q
      rw [← map_add]
      change pointIso (WithLp.toLp 2 (ρ⁻¹ • (spatial p + spatial q),time p + time q)) = _
      rw [smul_add]
      rfl
    map_smul' :=by
      intro c q
      rw [RingHom.id_apply, ← map_smul]
      change pointIso (WithLp.toLp 2 (ρ⁻¹ • (c • spatial q),c • time q)) = _
      rw [smul_comm ρ⁻¹ c]
      rfl }
set_option maxHeartbeats 800000 in
@[simp] theorem time_dil (ρ: ℝ) (q: Spacetime): time (dil ρ q) = time q :=
  makePoint_time _ _
set_option maxHeartbeats 800000 in
@[simp] theorem spatial_dil (ρ: ℝ) (q: Spacetime) :
    spatial (dil ρ q) = ρ⁻¹ • spatial q :=
  makePoint_spatial _ _
set_option maxHeartbeats 800000 in
theorem point_bound (q: Spacetime): ‖q‖ ≤ |time q| + ‖spatial q‖ :=by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← pointIso.symm.norm_map q,WithLp.prod_norm_sq_eq_of_L2]
  change ‖spatial q‖ ^ 2 + ‖time q‖ ^ 2 ≤ _
  rw [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (time q)) (norm_nonneg (spatial q))]
set_option maxHeartbeats 800000 in
theorem norm {ρ: ℝ} (hr: 0 < ρ): ‖dil ρ‖ ≤ 1 + ρ⁻¹ :=by
  refine (dil ρ).opNorm_le_bound (by positivity) fun q => (point_bound _).trans ?_
  have ht: |time q| ≤ ‖q‖ :=by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le q timeAxis
  have hs: ‖spatial q‖ ≤ ‖q‖ :=
    (WithLp.norm_fst_le Space (pointIso.symm q)).trans_eq (pointIso.symm.norm_map q)
  rw [time_dil,spatial_dil,norm_smul_of_nonneg (inv_nonneg.mpr hr.le),add_mul,one_mul]
  exact add_le_add ht (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hr.le))
end
end YM.Y806
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
namespace YM.Y839
noncomputable section
set_option maxHeartbeats 800000 in
def size (m: ℕ) (f: TestFunction): ℝ :=
  1 + ((Finset.range (m+1) ×ˢ Finset.range (m+1)).sup
    (schwartzSeminormFamily ℂ Spacetime ℂ)) f
set_option maxHeartbeats 800000 in
theorem size_pos (m: ℕ) (f: TestFunction): 0 < size m f:=by
  unfold size
  positivity
set_option maxHeartbeats 800000 in
theorem size_le (m: ℕ) (f: TestFunction) {C: ℝ} (hC: 0 ≤ C)
    (h: ∀ k ≤ m, ∀ d ≤ m,SchwartzMap.seminorm ℂ k d f ≤ C) :
    size m f ≤ 1 + C:=by
  refine add_le_add le_rfl (Seminorm.finset_sup_apply_le hC ?_)
  rintro ⟨k,d⟩ hkd
  obtain ⟨hk,hd⟩ :=Finset.mem_product.mp hkd
  exact h k (Finset.mem_range_succ_iff.mp hk) d (Finset.mem_range_succ_iff.mp hd)
set_option maxHeartbeats 800000 in
theorem dominate {n: ℕ} (B: ℝ) (hB: 0 ≤ B) (S: Fin n → Finset (ℕ × ℕ))
    (r: Fin n → ℝ) (hr: ∀ i,0 < r i) :
    ∃ m₀: ℕ, ∀ m ≥ m₀, ∀ f: Fin n → TestFunction,
      B * (∏ i, (1 + (S i).sup (schwartzSeminormFamily ℂ Spacetime ℂ) (f i)) / r i) ≤
        ((m: ℝ)+1) * ∏ i,size m (f i):=by
  let order (p: ℕ × ℕ):=max p.1 p.2
  let total:=Finset.univ.sup fun i => (S i).sup order
  have hp: 0 < ∏ i,r i:=Finset.prod_pos fun i _ => hr i
  obtain ⟨M,hM⟩ :=exists_nat_gt (B / ∏ i,r i)
  refine ⟨max M total,fun m hm f => ?_⟩
  obtain ⟨hm₁,hm₂⟩ :=max_le_iff.mp hm
  have hsub (i: Fin n): S i ⊆ Finset.range (m+1) ×ˢ Finset.range (m+1):=by
    intro p hpi
    have hi: (S i).sup order ≤ total :=
      Finset.le_sup (f:=fun j => (S j).sup order) (Finset.mem_univ i)
    have hpm: max p.1 p.2 ≤ m :=
      (Finset.le_sup (f:=order) hpi).trans (hi.trans hm₂)
    simpa only [Finset.mem_product,Finset.mem_range_succ_iff] using max_le_iff.mp hpm
  have hfac: B / (∏ i,r i) ≤ (m: ℝ) + 1 :=
    hM.le.trans ((Nat.cast_le.mpr hm₁).trans (le_add_of_nonneg_right zero_le_one))
  rw [Finset.prod_div_distrib, ← mul_div_assoc, ← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hB hp.le) |>.trans
    (mul_le_mul_of_nonneg_right hfac (Finset.prod_nonneg fun i _ => (size_pos m (f i)).le))
  refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
  exact add_le_add le_rfl (Seminorm.le_def.mp (Finset.sup_mono (hsub i)) (f i))
end
end YM.Y839
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Metric
open scoped ContDiff
namespace YM.Y22
set_option maxHeartbeats 800000 in
theorem derivative (g: Spacetime → ℂ) (hg: ContDiff ℝ ∞ g) (a: Spacetime)
    (A: Spacetime →L[ℝ] Spacetime) (c: ℂ) (d: ℕ) (q: Spacetime) :
    ‖iteratedFDeriv ℝ d (fun z => c * g (A (z - a))) q‖ ≤
      ‖c‖ * (‖iteratedFDeriv ℝ d g (A (q - a))‖ * ‖A‖ ^ d):=by
  have hd: (d: ℕ∞ω) ≤ ∞ :=ENat.natCast_le_of_coe_top_le_withTop le_rfl _
  have h: ContDiff ℝ d (g ∘ A):= (hg.of_le hd).comp A.contDiff
  change ‖iteratedFDeriv ℝ d (fun z => c • (g ∘ A) (z - a)) q‖ ≤ _
  rw [iteratedFDeriv_comp_sub (f:=fun z => c • (g ∘ A) z),
    iteratedFDeriv_const_smul_apply' h.contDiffAt,norm_smul,
    A.iteratedFDeriv_comp_right hg (q - a) hd]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ d g (A (q - a))).norm_compContinuousLinearMap_le (fun _ => A)
set_option maxHeartbeats 800000 in
theorem estimate (m: ℕ) (g: Spacetime → ℂ) (hg: ContDiff ℝ ∞ g)
    {M: ℝ} (hM: 0 < M) (hb: ∀ d ≤ m, ∀ x, ‖iteratedFDeriv ℝ d g x‖ ≤ M)
    (a: Spacetime) (A: Spacetime →L[ℝ] Spacetime) (c: ℂ)
    {R: ℝ} (hR: 1 ≤ R) (hs: ∀ q,R < ‖q‖ → c * g (A (q - a)) = 0) :
    ∃ f₀: TestFunction, (∀ q,f₀ q = c * g (A (q - a))) ∧
      Y839.size m f₀ ≤ 1 + R ^ m * ‖c‖ * M * (max 1 ‖A‖) ^ m:=by
  let f (q: Spacetime):=c * g (A (q - a))
  have hf: ContDiff ℝ ∞ f :=
    contDiff_const.mul (hg.comp (A.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hsub: Function.support f ⊆ closedBall 0 R:=by
    intro q hq
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hq (hs q h))
  have hc:=HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hsub
  refine ⟨hc.toSchwartzMap hf,fun _ => rfl,?_⟩
  have hR₀: 0 ≤ R:=zero_le_one.trans hR
  refine Y839.size_le m _ (by positivity) fun k hk d hd =>
    SchwartzMap.seminorm_le_bound ℂ k d _ (by positivity) fun q => ?_
  change ‖q‖ ^ k * ‖iteratedFDeriv ℝ d f q‖ ≤ _
  by_cases hq: ‖q‖ ≤ R
  · have hq': ‖q‖ ^ k ≤ R ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) hq k).trans (pow_le_pow_right₀ hR hk)
    have hA: ‖A‖ ^ d ≤ (max 1 ‖A‖) ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) d).trans
        (pow_le_pow_right₀ (le_max_left _ _) hd)
    rw [mul_assoc,mul_assoc]
    refine mul_le_mul hq' ((derivative g hg a A c d q).trans ?_) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hb d hd _) hA (by positivity) hM.le) (norm_nonneg _)
  · have hz: iteratedFDeriv ℝ d f q = 0:=by
      by_contra hn
      have hq': q ∈ tsupport f:=support_iteratedFDeriv_subset (𝕜 := ℝ) d hn
      exact hq (mem_closedBall_zero_iff.mp (closure_minimal hsub isClosed_closedBall hq'))
    rw [hz,norm_zero,mul_zero]
    positivity
end YM.Y22
end
section
namespace YM.Y833
noncomputable section
set_option maxHeartbeats 800000 in
abbrev B (X: Type*) [NormedAddCommGroup X]:= ↥(Metric.closedBall (0: X) 2)
variable (X: Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
set_option maxHeartbeats 800000 in
def diagonal (k: ℕ): (X [×k]→L[ℝ] ℂ) →ₗ[ℂ] C(B X, ℂ) where
  toFun A:= ⟨fun u => A (fun _ => u.val),
    A.cont.comp (continuous_pi fun _ => continuous_subtype_val)⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
set_option maxHeartbeats 800000 in
@[simp] theorem diagonal_apply (k: ℕ) (A: X [×k]→L[ℝ] ℂ) (u: B X) :
    diagonal X k A u = A (fun _ => u.val):=rfl
set_option maxHeartbeats 800000 in
def space (d: ℕ): Submodule ℂ C(B X, ℂ) :=
  ⨆ k: Fin (d + 1),LinearMap.range (diagonal X k.val)
set_option maxHeartbeats 800000 in
theorem diagonal_mem {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k d: ℕ} (hk: k ≤ d) (A: X [×k]→L[ℝ] ℂ): diagonal X k A ∈ space X d :=
  (le_iSup (fun i: Fin (d + 1) => LinearMap.range (diagonal X i.val))
    ⟨k,Nat.lt_succ_of_le hk⟩: LinearMap.range (diagonal X k) ≤ space X d) ⟨A,rfl⟩
set_option maxHeartbeats 800000 in
instance finite [FiniteDimensional ℝ X] (d: ℕ) :
    FiniteDimensional ℂ (space X d):=by
  have (k: ℕ): FiniteDimensional ℂ (X [×k]→L[ℝ] ℂ):=by
    have: FiniteDimensional ℝ (X [×k]→L[ℝ] ℂ) :=
      FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
        ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
  unfold space
  infer_instance
end
end YM.Y833
end
section
open Metric
open scoped ContDiff
namespace YM.Y831
open Y833
noncomputable section
variable {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
set_option maxHeartbeats 800000 in
def poly (d: ℕ) (f: X → ℂ) (x y: X): ℂ :=
  ∑ k ∈ Finset.range (d + 1), (k.factorial: ℝ)⁻¹ •
    iteratedFDeriv ℝ k f x (fun _ => y)
set_option maxHeartbeats 800000 in
theorem poly_continuous (d: ℕ) (f: X → ℂ) (x: X): Continuous (poly d f x):=by
  apply continuous_finsetSum
  intro k _
  exact (continuous_const (y:= (k.factorial: ℝ)⁻¹)).smul
    ((iteratedFDeriv ℝ k f x).cont.comp (continuous_pi fun _ => continuous_id))
set_option maxHeartbeats 800000 in
theorem poly_mem (d: ℕ) (f: X → ℂ) (x: X) (ε: ℝ) :
    ∃ p: space X d, ∀ u: B X,p.val u = poly d f x (ε • u.val):=by
  let c (k: ℕ): ℂ := (((k.factorial: ℝ)⁻¹ * ε ^ k: ℝ): ℂ)
  let p: C(B X, ℂ):= ∑ k ∈ Finset.range (d + 1),
    c k • diagonal X k (iteratedFDeriv ℝ k f x)
  have hp: p ∈ space X d:=by
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    exact diagonal_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _
  refine ⟨⟨p,hp⟩,fun u => ?_⟩
  simp only [p,ContinuousMap.sum_apply,ContinuousMap.smul_apply,diagonal_apply,poly]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(iteratedFDeriv ℝ k f x).map_smul_univ (fun _ => ε) (fun _ => u.val),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_smul]
  rfl
set_option maxHeartbeats 800000 in
theorem error_open (d: ℕ) (f: X → ℂ) (x: X) (R: ℝ)
    (hf: ContDiffOn ℝ (d + 1) f (closedBall x R)) (M: ℝ)
    (hm: ∀ z ∈ closedBall x R, ‖iteratedFDeriv ℝ (d + 1) f z‖ ≤ M)
    (y: X) (hy: ‖y‖ < R) :
    ‖f (x + y) - poly d f x y‖ ≤ M * R ^ (d + 1):=by
  have ht (t: ℝ) (ht: t ∈ Set.Icc (0: ℝ) 1): x + t • y ∈ ball x R:=by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
  have ha (t: ℝ) (h: t ∈ Set.Icc (0: ℝ) 1): ContDiffAt ℝ (d + 1) f (x + t • y) :=
    hf.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds (ht t h)) ball_subset_closedBall)
  let g (t: ℝ):= (1 - t)^d • iteratedFDeriv ℝ (d + 1) f (x + t • y) (fun _ => y)
  have hi: ‖∫ t in (0: ℝ)..1,g t‖ ≤ M * R ^ (d + 1):=by
    have hbound (t: ℝ) (h: t ∈ Set.uIoc (0: ℝ) 1): ‖g t‖ ≤ M * R ^ (d + 1):=by
      rw [Set.uIoc_of_le zero_le_one] at h
      have h₀ :=sub_nonneg.mpr h.2
      unfold g
      rw [norm_smul_of_nonneg (pow_nonneg h₀ _)]
      refine (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ h₀ (sub_le_self _ h.1.le))).trans ?_
      have hz:=hm _ (ball_subset_closedBall (ht t ⟨h.1.le,h.2⟩))
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
          (m:=fun _ => y) (b:=fun _ => R) hz (fun _ => hy.le))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have he: f (x + y) = poly d f x y + (d.factorial: ℝ)⁻¹ • ∫ t in (0: ℝ)..1,g t :=
    map_add_eq_sum_add_integral_iteratedFDeriv (n:=d) ha
  rw [he,add_sub_cancel_left,norm_smul_of_nonneg (by positivity: 0 ≤ (d.factorial: ℝ)⁻¹)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos d))).trans hi
set_option maxHeartbeats 800000 in
theorem error_closed (d: ℕ) (f: X → ℂ) (x: X) (R: ℝ) (hR: 0 < R)
    (hf: ContDiffOn ℝ (d + 1) f (closedBall x R)) (M: ℝ)
    (hm: ∀ z ∈ closedBall x R, ‖iteratedFDeriv ℝ (d + 1) f z‖ ≤ M)
    (y: X) (hy: ‖y‖ ≤ R) :
    ‖f (x + y) - poly d f x y‖ ≤ M * R ^ (d + 1):=by
  let E (v: X):= ‖f (x + v) - poly d f x v‖
  have hE: Set.MapsTo E (ball 0 R) (Set.Iic (M * R ^ (d + 1))) :=
    fun v hv => error_open d f x R hf M hm v (mem_ball_zero_iff.mp hv)
  have hc: ContinuousOn E (closure (ball 0 R)):=by
    rw [closure_ball _ hR.ne']
    have h: ContinuousOn (fun v => f (x + v)) (closedBall (0: X) R):=by
      refine hf.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_
      intro v hv
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hv
    exact (h.sub (poly_continuous d f x).continuousOn).norm
  have h' :=hE.closure_of_continuousOn hc
  rw [closure_ball _ hR.ne',isClosed_Iic.closure_eq] at h'
  exact h' (mem_closedBall_zero_iff.mpr hy)
set_option maxHeartbeats 800000 in
theorem estimate (d: ℕ) (f: X → ℂ) (x: X) (ε: ℝ) (hε: 0 < ε)
    (hf: ContDiffOn ℝ (d + 1) f (closedBall x (2 * ε))) (M: ℝ)
    (hm: ∀ y ∈ closedBall x (2 * ε), ‖iteratedFDeriv ℝ (d + 1) f y‖ ≤ M) :
    ∃ p: space X d, ∀ u: B X, ‖f (x + ε • u.val) - p.val u‖ ≤ M * (2 * ε) ^ (d + 1):=by
  obtain ⟨p,hp⟩ :=poly_mem d f x ε
  refine ⟨p,fun u => ?_⟩
  rw [hp]
  apply error_closed d f x (2 * ε) (by positivity) hf M hm
  rw [norm_smul_of_nonneg hε.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp u.property) hε.le
end
end YM.Y831
end
section
open Complex Set
namespace YM.Y847
open Y776
noncomputable section
set_option maxHeartbeats 500000 in
theorem bound {L η m M: ℝ} (hl: 1 < L) (he: 0 < η) (hm: 0 < m) (hM: m ≤ M)
    {F: ℂ → ℂ} (ha: DifferentiableOn ℂ F (box L η))
    (hall: ∀ z ∈ box L η, ‖F z‖ ≤ M)
    (hleft: ∀ z ∈ box L η,z.re = 0 → ‖F z‖ ≤ m) :
    ‖F 1‖ ≤ m ^ (weight L η 1).re * M ^ (1 - (weight L η 1).re):=by
  have hpos:=hm.trans_le hM
  let c:=Real.log M - Real.log m
  have hc: 0 ≤ c:=sub_nonneg.mpr (Real.log_le_log hm hM)
  let G:=fun z: ℂ => F z * Complex.exp ((c: ℂ) * weight L η z)
  have hw: Differentiable ℂ (weight L η):=by unfold weight; fun_prop
  have hd: DifferentiableOn ℂ G (box L η) :=
    ha.mul (((hw.const_mul (c: ℂ)).cexp).differentiableOn)
  have hcl: IsClosed (box L η):=isClosed_Icc.reProdIm isClosed_Icc
  have hco: IsCompact (box L η):=isCompact_Icc.reProdIm isCompact_Icc
  have hd': DiffContOnCl ℂ G (box L η) :=
    ⟨hd,by rw [hcl.closure_eq]; exact hd.continuousOn⟩
  have normG (z: ℂ): ‖G z‖ = ‖F z‖ * Real.exp (c * (weight L η z).re):=by
    unfold G
    rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  have hed (z: ℂ) (hz: z ∈ frontier (box L η)): ‖G z‖ ≤ M:=by
    have hb: z ∈ box L η :=hcl.frontier_subset hz
    rw [normG]
    rcases edge hl he hz with ⟨hz0,hz1⟩ | hz0
    · have h1: c * (weight L η z).re ≤ c :=
        mul_le_of_le_one_right hc hz1
      refine (mul_le_mul (hleft z hb hz0) (Real.exp_le_exp.mpr h1)
        (Real.exp_pos _).le hm.le).trans ?_
      unfold c
      rw [Real.exp_sub,Real.exp_log hpos,Real.exp_log hm,
        mul_div_cancel₀ _ hm.ne']
    · exact (mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc hz0))).trans (hall z hb)
  have h1: (1: ℂ) ∈ box L η :=by
    exact mem_reProdIm.mpr ⟨⟨by simp,by simpa using hl.le⟩,by simp [he.le]⟩
  have hm' :=Complex.norm_le_of_forall_mem_frontier_norm_le hco.isBounded hd' hed
    (subset_closure h1)
  rw [normG] at hm'
  refine (le_div_iff₀ (Real.exp_pos _)).mpr hm' |>.trans_eq ?_
  rw [Real.rpow_def_of_pos hm,Real.rpow_def_of_pos hpos,← Real.exp_add]
  conv_lhs => lhs; rw [← Real.exp_log hpos]
  rw [← Real.exp_sub]
  congr 1
  unfold c
  ring
end
end YM.Y847
end
section
open Filter
open scoped Topology
namespace YM.Y783
noncomputable section
set_option maxHeartbeats 500000 in
def gain (θ: ℝ) (N d: ℕ): ℝ := θ * ((d: ℝ) + 1) - (1 - θ) * N
set_option maxHeartbeats 500000 in
def cost (θ: ℝ) (N d: ℕ) (C B: ℝ) (k: ℕ): ℝ :=
  (C * (2: ℝ) ^ (-(k: ℝ) * ((d: ℝ) + 1))) ^ θ *
    (B * (2: ℝ) ^ (k * N)) ^ (1 - θ)
set_option maxHeartbeats 500000 in
theorem choose_order {θ: ℝ} (hθ: 0 < θ) (N: ℕ) :
    ∃ d: ℕ,0 < gain θ N d:=by
  obtain ⟨d,hd⟩ :=exists_nat_gt ((1 - θ) * N / θ)
  refine ⟨d,?_⟩
  unfold gain
  nlinarith [(div_lt_iff₀ hθ).mp hd]
set_option maxHeartbeats 500000 in
theorem cost_eq (θ: ℝ) (N d: ℕ) {C B: ℝ} (hC: 0 < C) (hB: 0 < B) (k: ℕ) :
    cost θ N d C B k =
      C ^ θ * B ^ (1 - θ) * ((2: ℝ) ^ (-gain θ N d)) ^ k:=by
  have h: (0: ℝ) < 2:=by norm_num
  rw [cost,Real.mul_rpow hC.le (by positivity),Real.mul_rpow hB.le (by positivity),
    ← Real.rpow_mul h.le, ← Real.rpow_natCast_mul h.le,mul_mul_mul_comm,
    ← Real.rpow_add h, ← Real.rpow_mul_natCast h.le,Nat.cast_mul]
  refine congrArg (fun t: ℝ => C ^ θ * B ^ (1 - θ) * (2: ℝ) ^ t) ?_
  unfold gain
  ring
variable {X: Type*}
set_option maxHeartbeats 500000 in
theorem tail (f: X → ℂ) (A: ℕ → X → ℂ) {θ C: ℝ} {N d: ℕ}
    (hC: 0 < C) (hd: 0 < gain θ N d) (B: X → ℝ) (hB: ∀ x,0 < B x)
    (hs: ∀ k x, ‖A k x - A (k+1) x‖ ≤ cost θ N d C C k)
    (he: ∀ k x, ‖A k x - f x‖ ≤ cost θ N d C (B x) k) :
    ∀ k x, ‖A k x - f x‖ ≤ C * ((2: ℝ) ^ (-gain θ N d)) ^ k /
      (1 - (2: ℝ) ^ (-gain θ N d)):=by
  let q:= (2: ℝ) ^ (-gain θ N d)
  have hq: q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hd)
  have hp: 0 ≤ q:=Real.rpow_nonneg (by norm_num) _
  intro k x
  have ht: Tendsto (fun j => A j x) atTop (𝓝 (f x)):=by
    have hlim: Tendsto (fun j: ℕ => C ^ θ * (B x) ^ (1 - θ) * q ^ j) atTop (𝓝 0):=by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).const_mul (C ^ θ * (B x) ^ (1 - θ))
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hlim)
    rw [dist_eq_norm]
    exact (he j x).trans_eq (cost_eq θ N d hC (hB x) j)
  have hstep (j: ℕ): dist (A j x) (A (j+1) x) ≤ C * q ^ j:=by
    rw [dist_eq_norm]
    refine (hs j x).trans_eq ?_
    rw [cost_eq θ N d hC hC, ← Real.rpow_add hC,add_sub_cancel,Real.rpow_one]
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_of_tendsto q C hq hstep ht k
set_option maxHeartbeats 500000 in
theorem bound (f: X → ℂ) (A: ℕ → X → ℂ) {θ C: ℝ} {N d: ℕ}
    (hC: 0 < C) (hd: 0 < gain θ N d) (B: X → ℝ) (hB: ∀ x,0 < B x)
    (h0: ∀ x, ‖A 0 x‖ ≤ C)
    (hs: ∀ k x, ‖A k x - A (k+1) x‖ ≤ cost θ N d C C k)
    (he: ∀ k x, ‖A k x - f x‖ ≤ cost θ N d C (B x) k) :
    ∃ K: ℝ, ∀ x, ‖f x‖ ≤ K:=by
  refine ⟨C + C / (1 - (2: ℝ) ^ (-gain θ N d)),fun x => ?_⟩
  have ht:=tail f A hC hd B hB hs he 0 x
  rw [pow_zero,mul_one,← dist_eq_norm] at ht
  calc
    ‖f x‖ = dist 0 (f x):= (dist_zero_left _).symm
    _ ≤ dist 0 (A 0 x) + dist (A 0 x) (f x):=dist_triangle _ _ _
    _ ≤ _:=add_le_add (by rw [dist_zero_left]; exact h0 x) ht
set_option maxHeartbeats 500000 in
theorem bound_of_orders (f: X → ℂ) {θ: ℝ} (hθ: 0 < θ) (N: ℕ)
    (grids: ∀ d: ℕ, ∃ (A: ℕ → X → ℂ) (C: ℝ) (B: X → ℝ),0 < C ∧
      (∀ x,0 < B x) ∧ (∀ x, ‖A 0 x‖ ≤ C) ∧
      (∀ k x, ‖A k x - A (k+1) x‖ ≤ cost θ N d C C k) ∧
      (∀ k x, ‖A k x - f x‖ ≤ cost θ N d C (B x) k)) :
    ∃ K: ℝ, ∀ x, ‖f x‖ ≤ K:=by
  obtain ⟨d,hd⟩ :=choose_order hθ N
  obtain ⟨A,C,B,hC,hB,h0,hs,he⟩ :=grids d
  exact bound f A hC hd B hB h0 hs he
end
end YM.Y783
end
section
namespace YM.Y849
open Y783 Y776
noncomputable section
set_option maxHeartbeats 700000 in
def small (k d: ℕ): ℝ := (2: ℝ) ^ (-(k: ℝ) * ((d: ℝ) + 1))
set_option maxHeartbeats 700000 in
def large (k N: ℕ): ℝ := (2: ℝ) ^ (k * N)
set_option maxHeartbeats 700000 in
theorem small_succ (k d: ℕ): small (k+1) d ≤ small k d:=by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num: (1: ℝ) ≤ 2)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d]
set_option maxHeartbeats 700000 in
theorem small_le (k d N: ℕ): small k d ≤ large k N:=by
  have h₁: small k d ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  exact h₁.trans (one_le_pow₀ (by norm_num))
set_option maxHeartbeats 700000 in
theorem interpolate {L η C B: ℝ} (hl: 1 < L) (he: 0 < η) (hC: 0 < C)
    (hB: C ≤ B) (k d N: ℕ) {F: ℂ → ℂ} (ha: DifferentiableOn ℂ F (box L η))
    (hb: ∀ z ∈ box L η, ‖F z‖ ≤ B * large k N)
    (hs: ∀ z ∈ box L η,z.re = 0 → ‖F z‖ ≤ C * small k d) :
    ‖F 1‖ ≤ cost (weight L η 1).re N d C B k:=by
  have hp: 0 < small k d:=Real.rpow_pos_of_pos (by norm_num) _
  exact Y847.bound hl he (mul_pos hC hp)
    (mul_le_mul hB (small_le k d N) hp.le (hC.le.trans hB)) ha hb hs
set_option maxHeartbeats 700000 in
theorem uniform {X: Type*} {L η: ℝ} (hl: 1 < L) (he: 0 < η)
    (F: X → ℂ → ℂ) (hf: ∀ x,DifferentiableOn ℂ (F x) (box L η)) (N: ℕ)
    (grid: ∀ d: ℕ, ∃ (A: ℕ → X → ℂ → ℂ) (C: ℝ),0 < C ∧
      (∀ k x,DifferentiableOn ℂ (A k x) (box L η)) ∧
      (∀ k x, ∀ z ∈ box L η, ‖A k x z‖ ≤ C * large k N) ∧
      (∀ k x, ∀ z ∈ box L η,z.re = 0 → ‖A k x z - F x z‖ ≤ C * small k d)) :
    ∃ K: ℝ, ∀ x, ‖F x 1‖ ≤ K:=by
  apply bound_of_orders (fun x => F x 1) (interior hl he).1 N
  intro d
  obtain ⟨A,C,hC,ha,hb,hs⟩ :=grid d
  have hbox: IsCompact (box L η):=isCompact_Icc.reProdIm isCompact_Icc
  choose R hR using fun x => hbox.exists_bound_of_continuousOn (hf x).continuousOn
  let D:=C + C * (2: ℝ)^N
  have hp: 0 < D:=by unfold D; positivity
  have hD: C + C ≤ D:=add_le_add le_rfl
    (le_mul_of_one_le_right hC.le (one_le_pow₀ (by norm_num)))
  have hc: C ≤ D:= (le_add_of_nonneg_right hC.le).trans hD
  let B:=fun x => D + |R x|
  have hB (x): D ≤ B x:=le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨fun k x => A k x 1,D,B,hp,fun x => hp.trans_le (hB x),?_,?_,?_⟩
  · intro x
    have h1: (1: ℂ) ∈ box L η :=
      Complex.mem_reProdIm.mpr ⟨⟨by simp,by simpa using hl.le⟩,by simp [he.le]⟩
    exact (hb 0 x 1 h1).trans (by simpa [large] using hc)
  · intro k x
    refine interpolate hl he hp le_rfl k d N ((ha k x).sub (ha (k+1) x)) ?_ ?_
    · intro z hz
      refine (norm_sub_le _ _).trans ((add_le_add (hb k x z hz) (hb (k+1) x z hz)).trans ?_)
      unfold large D
      rw [Nat.succ_mul,pow_add]
      exact le_of_eq (by ring)
    · intro z hz hz0
      have h:= (hs (k+1) x z hz hz0).trans (mul_le_mul_of_nonneg_left (small_succ k d) hC.le)
      have h' :=add_le_add (hs k x z hz hz0) h
      rw [← add_mul] at h'
      rw [Pi.sub_apply,← dist_eq_norm]
      refine (dist_triangle _ (F x z) _).trans ?_
      rw [dist_comm (F x z),dist_eq_norm,dist_eq_norm]
      exact h'.trans (mul_le_mul_of_nonneg_right hD (by unfold small; positivity))
  · intro k x
    refine interpolate hl he hp (hB x) k d N ((ha k x).sub (hf x)) ?_ ?_
    · intro z hz
      have hlarge: 1 ≤ large k N:=one_le_pow₀ (by norm_num)
      have h:= ((hR x z hz).trans (le_abs_self _)).trans
        (le_mul_of_one_le_right (abs_nonneg _) hlarge)
      unfold B
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        ((hb k x z hz).trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hlarge))) h)
    · intro z hz hz0
      exact (hs k x z hz hz0).trans (mul_le_mul_of_nonneg_right hc (by unfold small; positivity))
end
end YM.Y849
end
section
open Metric
open scoped ContDiff
namespace YM.Y834
open Y833
variable {Z X: Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
set_option maxHeartbeats 700000 in
theorem spatial_smooth {F: Z → X → ℂ} (p: Z × X)
    (hf: ContDiffAt ℝ ∞ (Function.uncurry F) p) (n: ℕ) :
    ContDiffAt ℝ ∞ (fun q: Z × X => iteratedFDeriv ℝ n (F q.1) q.2) p:=by
  induction n with
  | zero =>
    exact hf.continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ X ℂ).symm: _ →L[ℝ] X [×0]→L[ℝ] ℂ)
  | succ n ih =>
    have h: ContDiffAt ℝ ∞ (fun q: (Z × X) × X =>
        iteratedFDeriv ℝ n (F q.1.1) q.2) (p,p.2) :=
      ih.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have h': ContDiffAt ℝ ∞ (fun q: Z × X =>
        fderiv ℝ (iteratedFDeriv ℝ n (F q.1)) q.2) p :=
      ContDiffAt.fderiv (f:=fun q: Z × X => iteratedFDeriv ℝ n (F q.1))
        (g:=Prod.snd) h contDiffAt_snd (by simp)
    exact h'.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _: Fin (n + 1) => X) ℂ).symm :
        _ →L[ℝ] X [×(n + 1)]→L[ℝ] ℂ)
set_option maxHeartbeats 700000 in
theorem dyadic (k d: ℕ) :
    ((2: ℝ)⁻¹ ^ k) ^ (d + 1) = Y849.small k d:=by
  unfold Y849.small
  rw [← Nat.cast_succ,Real.rpow_mul_natCast (by norm_num: (0: ℝ) ≤ 2),
    Real.rpow_neg_eq_inv_rpow,Real.rpow_natCast]
variable [FiniteDimensional ℝ X]
set_option maxHeartbeats 700000 in
theorem uniform {K U: Set Z} (hk: IsCompact K) (hs: K ⊆ U) (ho: IsOpen U)
    {F: Z → X → ℂ} (hf: ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ Set.univ))
    (x₀: X) (s: ℝ) (d: ℕ) :
    ∃ M: ℝ,0 < M ∧ ∀ k: ℕ, ∀ ε: ℝ,0 < ε → ε ≤ (2: ℝ)⁻¹ ^ k →
      ∀ z ∈ K, ∀ x ∈ ball x₀ s, ∃ p: space X d, ∀ u: B X,
        ‖F z (x + ε • u.val) - p.val u‖ ≤ M * Y849.small k d:=by
  have hc: ContinuousOn (fun q: Z × X => iteratedFDeriv ℝ (d + 1) (F q.1) q.2)
      (K ×ˢ closedBall x₀ (2 + s)):=by
    intro q hq
    have ha:=hf.contDiffAt ((ho.prod isOpen_univ).mem_nhds
      (show q ∈ U ×ˢ Set.univ from ⟨hs hq.1,Set.mem_univ _⟩))
    exact (spatial_smooth q ha (d + 1)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_closedBall x₀ (2 + s))).exists_bound_of_continuousOn hc
  let L:=max 1 C
  have hL: 0 < L:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L * 2 ^ (d + 1),by positivity,?_⟩
  intro k ε hε hε' z hz x hx
  have h₁: ε ≤ 1:=hε'.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hm (y: X) (hy: y ∈ closedBall x (2 * ε)) :
      ‖iteratedFDeriv ℝ (d + 1) (F z) y‖ ≤ L:=by
    have hy': y ∈ closedBall x₀ (2 + s):=by
      apply mem_closedBall.mpr
      refine (dist_triangle y x x₀).trans (add_le_add ?_ (mem_ball.mp hx).le)
      exact (mem_closedBall.mp hy).trans (mul_le_of_le_one_right (by norm_num) h₁)
    exact (hC (z,y) ⟨hz,hy'⟩).trans (le_max_right _ _)
  have hz': ContDiffOn ℝ (d + 1) (F z) (closedBall x (2 * ε)):=by
    have hd: (d: ℕ∞ω) + 1 ≤ ∞ :=by
      rw [← Nat.cast_succ]
      exact ENat.natCast_le_of_coe_top_le_withTop le_rfl _
    refine (hf.of_le hd).comp
      (f:=fun y: X => (z,y)) (contDiff_const.prodMk contDiff_id).contDiffOn ?_
    exact fun _ _ => ⟨hs hz,Set.mem_univ _⟩
  obtain ⟨p,hp⟩ :=Y831.estimate d (F z) x ε hε hz' L hm
  refine ⟨p,fun u => (hp u).trans ?_⟩
  rw [mul_pow, ← mul_assoc, ← dyadic]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hε' _) (by positivity)
end YM.Y834
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Y902 Metric
open scoped ContDiff
namespace YM.Y809
open Y806
noncomputable section
set_option maxHeartbeats 700000 in
def base (g: ℂ → ℝ) (b: Space → ℝ) (v: ℝ) (q: Spacetime): ℂ :=
  (g ((time q: ℂ) + (v: ℂ) * Complex.I): ℂ) * (b (spatial q): ℂ)
set_option maxHeartbeats 700000 in
def slot (g: ℂ → ℝ) (b: Space → ℝ) (t v: ℝ) (x: Space) (ρ: ℝ) (q: Spacetime): ℂ :=
  (g (((time q - t: ℝ): ℂ) + (v: ℂ) * Complex.I): ℂ) *
    (Y771.rescale b x ρ (spatial q): ℂ)
set_option maxHeartbeats 700000 in
theorem affine (g: ℂ → ℝ) (b: Space → ℝ) (t v: ℝ) (x: Space) (ρ: ℝ) (q: Spacetime) :
    slot g b t v x ρ q = (((ρ ^ Module.finrank ℝ Space)⁻¹: ℝ): ℂ) *
      base g b v (dil ρ (q - makePoint x t)):=by
  have ht: time (q - makePoint x t) = time q - t:=by
    change time q - time (makePoint x t) = _
    rw [makePoint_time]
  have hx: spatial (q - makePoint x t) = spatial q - x:=by
    change spatial q - spatial (makePoint x t) = _
    rw [makePoint_spatial]
  rw [base,slot,time_dil,spatial_dil,ht,hx,Y771.rescale,Complex.ofReal_mul]
  exact mul_left_comm _ _ _
set_option maxHeartbeats 700000 in
theorem smooth {g: ℂ → ℝ} {b: Space → ℝ}
    (hg: ContDiff ℝ ∞ g) (hb: ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (Function.uncurry (base g b)):=by
  have ht: ContDiff ℝ ∞ time :=
    (PiLp.proj 2 (𝕜 := ℝ) (β :=fun _: Axis => ℝ) timeAxis).contDiff
  have hs: ContDiff ℝ ∞ spatial:=by
    apply contDiff_piLp'
    intro i
    exact (PiLp.proj 2 (𝕜 := ℝ) (β :=fun _: Axis => ℝ) i.castSucc).contDiff
  have hz: ContDiff ℝ ∞ (fun p: ℝ × Spacetime =>
      (time p.2: ℂ) + (p.1: ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (ht.comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  exact (Complex.ofRealCLM.contDiff.comp (hg.comp hz)).mul
    (Complex.ofRealCLM.contDiff.comp (hb.comp (hs.comp contDiff_snd)))
set_option maxHeartbeats 700000 in
theorem base_support {a: ℝ} {g: ℂ → ℝ} {b: Space → ℝ}
    (hs: ∀ z,a ≤ ‖z‖ → g z = 0) (ht: ∀ z,1 ≤ ‖z‖ → b z = 0) (v: ℝ) :
    tsupport (base g b v) ⊆ closedBall 0 (a + 1):=by
  refine closure_minimal ?_ isClosed_closedBall
  intro q hq
  have h₁: |time q| ≤ a:=by
    by_contra! h
    have hz:=Complex.abs_re_le_norm ((time q: ℂ) + (v: ℂ) * Complex.I)
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero] at hz
    exact hq (by rw [base,hs _ (h.le.trans hz),Complex.ofReal_zero,zero_mul])
  have h₂: ‖spatial q‖ ≤ 1:=by
    by_contra! h
    exact hq (by rw [base,ht _ h.le,Complex.ofReal_zero,mul_zero])
  exact mem_closedBall_zero_iff.mpr ((point_bound q).trans (add_le_add h₁ h₂))
set_option maxHeartbeats 700000 in
theorem derivatives (m: ℕ) {a: ℝ} (ha: 0 < a) {g: ℂ → ℝ} {b: Space → ℝ}
    (hg: ContDiff ℝ ∞ g) (hs: ∀ z,a ≤ ‖z‖ → g z = 0)
    (hb: ContDiff ℝ ∞ b) (ht: ∀ z,1 ≤ ‖z‖ → b z = 0) :
    ∃ L: ℝ,0 < L ∧ ∀ v: ℝ, |v| ≤ a → ∀ d ≤ m, ∀ q,
      ‖iteratedFDeriv ℝ d (base g b v) q‖ ≤ L:=by
  have hc (d: ℕ): Continuous (fun p: ℝ × Spacetime =>
      iteratedFDeriv ℝ d (base g b p.1) p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (Y834.spatial_smooth p (smooth hg hb).contDiffAt d).continuousAt
  have hk:= (isCompact_closedBall (0: ℝ) a).prod
    (isCompact_closedBall (0: Spacetime) (a + 1))
  choose C hC using fun d => hk.exists_bound_of_continuousOn (hc d).continuousOn
  let L:=a + ∑ d ∈ Finset.range (m + 1), |C d|
  have hL: 0 < L:=by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro v hv d hd q
  by_cases hq: q ∈ closedBall (0: Spacetime) (a + 1)
  · have hv': v ∈ closedBall (0: ℝ) a :=
      mem_closedBall_zero_iff.mpr (by rwa [Real.norm_eq_abs])
    refine (hC d (v,q) ⟨hv',hq⟩).trans ((le_abs_self _).trans ?_)
    exact (Finset.single_le_sum (f:=fun i => |C i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range_succ_iff.mpr hd)).trans (le_add_of_nonneg_left ha.le)
  · have hz: iteratedFDeriv ℝ d (base g b v) q = 0:=by
      by_contra h
      exact hq (base_support hs ht v (support_iteratedFDeriv_subset (𝕜 := ℝ) d h))
    rw [hz,norm_zero]
    exact hL.le
set_option maxHeartbeats 700000 in
theorem estimate (m: ℕ) {a: ℝ} (ha: 0 < a) {g: ℂ → ℝ} {b: Space → ℝ}
    (hg: ContDiff ℝ ∞ g) (hs: ∀ z,a ≤ ‖z‖ → g z = 0)
    (hb: ContDiff ℝ ∞ b) (ht: ∀ z,1 ≤ ‖z‖ → b z = 0) {D: ℝ} (hD: 1 ≤ D) :
    ∃ M: ℝ,0 < M ∧ ∀ t v: ℝ, ∀ x: Space, ∀ ρ: ℝ,0 < ρ → |v| ≤ a →
      (∀ q,D < ‖q‖ → slot g b t v x ρ q = 0) →
      ∃ f: TestFunction, (∀ q,f q = slot g b t v x ρ q) ∧
        Y839.size m f ≤ M * (1 + ρ⁻¹) ^ (Module.finrank ℝ Space + m):=by
  obtain ⟨L,hL,hder⟩ :=derivatives m ha hg hs hb ht
  have hD₀: 0 ≤ D:=zero_le_one.trans hD
  refine ⟨1 + D ^ m * L,by positivity,?_⟩
  intro t v x ρ hρ hv hsup
  let c: ℂ := (((ρ ^ Module.finrank ℝ Space)⁻¹: ℝ): ℂ)
  have hbase: ContDiff ℝ ∞ (base g b v) :=
    (smooth hg hb).comp (contDiff_const.prodMk contDiff_id)
  have hs' (q: Spacetime) (hq: D < ‖q‖) :
      c * base g b v (dil ρ (q - makePoint x t)) = 0 :=
    (affine g b t v x ρ q).symm.trans (hsup q hq)
  obtain ⟨f,hf,hsize⟩ :=Y22.estimate m (base g b v) hbase hL (hder v hv)
    (makePoint x t) (dil ρ) c hD hs'
  refine ⟨f,fun q => (hf q).trans (affine g b t v x ρ q).symm,hsize.trans ?_⟩
  have hc: ‖c‖ = ρ⁻¹ ^ Module.finrank ℝ Space:=by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),inv_pow]
  have ho: 1 ≤ 1 + ρ⁻¹ :=le_add_of_nonneg_right (by positivity)
  have hA: max 1 ‖dil ρ‖ ≤ 1 + ρ⁻¹ :=max_le ho (Y806.norm hρ)
  rw [hc,add_mul,one_mul]
  refine add_le_add (one_le_pow₀ ho) ?_
  rw [pow_add,← mul_assoc,mul_right_comm (D ^ m) _ L]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _)
      (by positivity))
    (pow_le_pow_left₀ (by positivity) hA _) (by positivity) (by positivity)
end
end YM.Y809
end
section
open Filter
open scoped Topology
namespace YM.Y51
variable {Z X: Type*} [TopologicalSpace Z] [TopologicalSpace X]
    {K: Set Z} {s: Set X} {x: X} {F: Z → X → ℂ}
set_option maxHeartbeats 700000 in
theorem small (hK: IsCompact K) (hx: x ∈ s)
    (hc: ContinuousOn (Function.uncurry F) (K ×ˢ s)) {ε: ℝ} (hε: 0 < ε) :
    ∀ᶠ y in 𝓝[s] x, ∀ z ∈ K, ‖F z y - F z x‖ ≤ ε :=by
  have hfix: ContinuousOn (fun p: Z × X => F p.1 x) (K ×ˢ s) :=
    hc.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ hp => ⟨hp.1,hx⟩)
  have hd: ContinuousOn (fun p: Z × X => ‖F p.1 p.2 - F p.1 x‖) (K ×ˢ s) :=
    (hc.sub hfix).norm
  refine hK.induction_on (by simp) ?_ ?_ ?_
  · intro U V hUV hV
    exact hV.mono fun y hy z hz => hy z (hUV hz)
  · intro U V hU hV
    filter_upwards [hU,hV] with y hu hv z hz
    exact hz.elim (hu z) (hv z)
  · intro z hz
    have hn: {p: Z × X | ‖F p.1 p.2 - F p.1 x‖ ≤ ε} ∈ 𝓝[K ×ˢ s] (z,x) :=
      (hd (z,x) ⟨hz,hx⟩).preimage_mem_nhdsWithin (Iic_mem_nhds (by simpa using hε))
    obtain ⟨U,hU,V,hV,hUV⟩ :=mem_nhdsWithin_prod_iff.mp hn
    refine ⟨U,hU,?_⟩
    filter_upwards [hV] with y hy w hw
    exact hUV (show (w,y) ∈ U ×ˢ V from ⟨hw,hy⟩)
set_option maxHeartbeats 700000 in
def Local (F: Z → X → ℂ) (z: Z) (x: X): Prop :=
  ∃ B: ℝ, ∀ᶠ p: Z × X in 𝓝 (z,x), ‖F p.1 p.2‖ ≤ B
set_option maxHeartbeats 700000 in
theorem bounded (hK: IsCompact K) (hb: ∀ z ∈ K,Local F z x) :
    ∃ B: ℝ,0 < B ∧ ∀ᶠ y in 𝓝 x, ∀ z ∈ K, ‖F z y‖ ≤ B:=by
  refine hK.induction_on ⟨1,zero_lt_one,by simp⟩ ?_ ?_ ?_
  · intro U V hUV hV
    obtain ⟨B,hB,h⟩ :=hV
    exact ⟨B,hB,h.mono fun y hy z hz => hy z (hUV hz)⟩
  · intro U V hU hV
    obtain ⟨B,hB,h⟩ :=hU
    obtain ⟨C,_,h'⟩ :=hV
    refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
    filter_upwards [h,h'] with y hy hy' z hz
    exact hz.elim (fun hu => (hy z hu).trans (le_max_left _ _))
      (fun hv => (hy' z hv).trans (le_max_right _ _))
  · intro z hz
    obtain ⟨B,h⟩ :=hb z hz
    obtain ⟨U,hU,V,hV,hUV⟩ :=mem_nhds_prod_iff.mp h
    refine ⟨U,nhdsWithin_le_nhds hU,max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    filter_upwards [hV] with y hy w hw
    have hw': ‖F w y‖ ≤ B:=hUV (show (w,y) ∈ U ×ˢ V from ⟨hw,hy⟩)
    exact hw'.trans (le_max_right _ _)
end YM.Y51
end
section
open Set Filter
open scoped Topology
namespace YM.Y45
open Y40 Y776
noncomputable section
set_option maxHeartbeats 600000 in
theorem tolerance {M ε θ: ℝ} (hM: 0 < M) (hε: 0 < ε) (ht: 0 < θ) :
    ∃ m: ℝ,0 < m ∧ m ≤ M ∧ m ^ θ * M ^ (1 - θ) < ε :=by
  have h:= ((Real.continuousAt_rpow_const (0: ℝ) θ (Or.inr ht.le)).tendsto.mul_const
    (M ^ (1 - θ)))
  rw [Real.zero_rpow ht.ne',zero_mul] at h
  have hp: ∀ᶠ m in 𝓝[>] (0: ℝ),m ^ θ * M ^ (1 - θ) < ε :=
    (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  have ha: ∀ᶠ m in 𝓝[>] (0: ℝ),0 < m:=self_mem_nhdsWithin
  have hb: ∀ᶠ m in 𝓝[>] (0: ℝ),m < M:=nhdsWithin_le_nhds (gt_mem_nhds hM)
  obtain ⟨m,hm,hb',hc⟩ := (ha.and (hb.and hp)).exists
  exact ⟨m,hm,hb'.le,hc⟩
variable {n: ℕ} {X: Type*} [TopologicalSpace X] {R: ℝ} {V: Set (Fin n → ℝ)}
  {F: (Fin n → ℂ) → X → ℂ}
set_option maxHeartbeats 600000 in
def axis (D: Set (Fin n → ℂ)):= {z ∈ D | ∀ i, (z i).re = 0}
set_option maxHeartbeats 600000 in
def Control (F: (Fin n → ℂ) → X → ℂ) (D: Set (Fin n → ℂ)) (l: Filter X) :=
  ∀ K ⊆ D,IsCompact K → ∃ B: ℝ,0 < B ∧ ∀ᶠ y in l, ∀ z ∈ K, ‖F z y‖ ≤ B
set_option maxHeartbeats 600000 in
theorem uniform (hV: IsOpen V)
    (hf: ∀ x,DifferentiableOn ℂ (fun z => F z x) (tube R V))
    (hi: ContinuousOn (Function.uncurry F) (axis (tube R V) ×ˢ univ))
    {x: X} {l: Filter X} (hl: l ≤ 𝓝 x) (hb: Control F (tube R V) l)
    {K: Set (Fin n → ℂ)} (hK: IsCompact K) (hs: K ⊆ tube R V)
    {ε: ℝ} (hε: 0 < ε) :
    ∀ᶠ y in l, ∀ z ∈ K, ‖F z y - F z x‖ < ε :=by
  obtain ⟨L,η,hL,hη,hrect⟩ :=rectangle hV hK hs
  let g:=fun p: (Fin n → ℂ) × ℂ => ray p.1 p.2
  let A:=g '' (K ×ˢ box L η)
  let E:=A ∩ {z | ∀ i, (z i).re = 0}
  have hbox: IsCompact (box L η):=isCompact_Icc.reProdIm isCompact_Icc
  have hA: IsCompact A:= (hK.prod hbox).image ray_cont
  have hsub: A ⊆ tube R V:=by
    rintro _ ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
    exact hrect z hz w hw
  have hE: IsCompact E:=by
    apply hA.inter_right
    rw [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (Complex.continuous_re.comp (continuous_apply i)) continuous_const
  obtain ⟨B,hB,hbd⟩ :=hb A hsub hA
  obtain ⟨C,hC⟩ :=hA.exists_bound_of_continuousOn ((hf x).continuousOn.mono hsub)
  let M:=B + max 0 C
  obtain ⟨m,hm,hm',hsmall⟩ :=tolerance
    (show 0 < M from add_pos_of_pos_of_nonneg hB (le_max_left _ _))
    hε (Y776.interior hL hη).1
  have hed:=Y51.small (F:=F) hE (mem_univ x)
    (hi.mono (prod_mono (fun _ hz => ⟨hsub hz.1,hz.2⟩) (Subset.rfl))) hm
  rw [nhdsWithin_univ] at hed
  filter_upwards [hbd,hed.filter_mono hl] with y hy he z hz
  let f:=fun w => F (ray z w) y - F (ray z w) x
  have hd: DifferentiableOn ℂ f (box L η) :=
    ((hf y).sub (hf x)).comp (ray_diff z).differentiableOn (fun w hw => hrect z hz w hw)
  have ha (w) (hw: w ∈ box L η): ray z w ∈ A :=
    ⟨(z,w),⟨hz,hw⟩,rfl⟩
  have hbig (w) (hw: w ∈ box L η): ‖f w‖ ≤ M :=
    (norm_sub_le _ _).trans (add_le_add (hy _ (ha w hw)) ((hC _ (ha w hw)).trans
      (le_max_right _ _)))
  have hleft (w) (hw: w ∈ box L η) (hw': w.re = 0): ‖f w‖ ≤ m:=by
    refine he _ ⟨ha w hw,fun i => ?_⟩
    simp [ray,Complex.mul_re,hw']
  have h:= (Y847.bound hL hη hm hm' hd hbig hleft).trans_lt hsmall
  simpa only [f,ray_one] using h
end
end YM.Y45
end
section
open Set Metric Filter
open scoped Topology
namespace YM.Y27
variable {Z X: Type*} [TopologicalSpace Z] [MetricSpace X]
set_option maxHeartbeats 600000 in
def level (F: Z → X → ℂ) (D: Set Z) (j: ℕ): Set X :=
  {x | ∀ z ∈ D, ‖F z x‖ ≤ (j: ℝ)}
set_option maxHeartbeats 600000 in
def bad (F: Z → X → ℂ) (D: Set Z): Set X :=
  {x | ∃ z ∈ D, ¬ ∃ B: ℝ, ∀ᶠ p: Z × X in 𝓝 (z,x), ‖F p.1 p.2‖ ≤ B}
variable [CompleteSpace X] {D: Set Z} {F: Z → X → ℂ}
set_option maxHeartbeats 600000 in
theorem patch (hc: ∀ j,IsClosed (level F D j))
    (hcover: ∀ x, ∃ j,x ∈ level F D j) (hne: (bad F D).Nonempty) :
    ∃ (x: X) (r: ℝ) (j: ℕ),x ∈ bad F D ∧ 0 < r ∧
      ball x r ∩ closure (bad F D) ⊆ level F D j:=by
  let K:=closure (bad F D)
  have: CompleteSpace K:=isClosed_closure.completeSpace_coe
  obtain ⟨a,ha⟩ :=hne
  have: Nonempty K:= ⟨⟨a,subset_closure ha⟩⟩
  let A (j: ℕ):= (Subtype.val: K → X) ⁻¹' level F D j
  have hcl (j: ℕ): IsClosed (A j):= (hc j).preimage continuous_subtype_val
  have hcov: ⋃ j,A j = univ:=iUnion_eq_univ_iff.mpr fun y => hcover y.val
  obtain ⟨j,y,hy⟩ :=nonempty_interior_of_iUnion_of_closed hcl hcov
  obtain ⟨s,hs,hsub⟩ :=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨x,hx,hyx⟩ :=Metric.mem_closure_iff.mp y.property (s / 2) (half_pos hs)
  refine ⟨x,s / 2,j,hx,half_pos hs,?_⟩
  rintro w ⟨hw,hwK⟩
  apply hsub (a:= (⟨w,hwK⟩: K))
  change dist w y.val < s
  have hwx: dist w x < s / 2:=hw
  rw [dist_comm y.val] at hyx
  exact (dist_triangle w x y.val).trans_lt (by linarith)
set_option maxHeartbeats 600000 in
theorem bad_empty (hc: ∀ j,IsClosed (level F D j))
    (hcover: ∀ x, ∃ j,x ∈ level F D j)
    (hbound: ∀ (x: X) (r: ℝ) (j: ℕ),x ∈ bad F D → 0 < r →
      ball x r ∩ closure (bad F D) ⊆ level F D j →
      ∀ z ∈ D, ∃ B: ℝ, ∀ᶠ p: Z × X in 𝓝 (z,x), ‖F p.1 p.2‖ ≤ B) :
    bad F D = ∅ :=by
  by_contra hne
  obtain ⟨x,r,j,hx,hr,hsub⟩ :=patch hc hcover (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨z,hz,hbad⟩ :=hx
  exact hbad (hbound x r j ⟨z,hz,hbad⟩ hr hsub z hz)
end YM.Y27
end
section
open Set Filter
open scoped Topology
namespace YM.Y44
open Y40 Y45 Y27
noncomputable section
variable {n: ℕ} {X: Type*} [MetricSpace X] {R: ℝ} {V: Set (Fin n → ℝ)}
  {F: (Fin n → ℂ) → X → ℂ}
set_option maxHeartbeats 600000 in
theorem level_control (j: ℕ) (x: X) :
    Control F (tube R V) (𝓝[level F (tube R V) j] x):=by
  intro K hK _
  refine ⟨(j: ℝ) + 1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy z hz
  exact (hy z (hK hz)).trans (lt_add_one _).le
set_option maxHeartbeats 600000 in
theorem closed (hV: IsOpen V)
    (hf: ∀ x,DifferentiableOn ℂ (fun z => F z x) (tube R V))
    (hi: ContinuousOn (Function.uncurry F) (axis (tube R V) ×ˢ univ)) (j: ℕ) :
    IsClosed (level F (tube R V) j):=by
  apply isClosed_of_closure_subset
  intro x hx z hz
  let s:=level F (tube R V) j
  have: (𝓝[s] x).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht: Tendsto (F z) (𝓝[s] x) (𝓝 (F z x)):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform hV hf hi nhdsWithin_le_nhds (level_control j x)
        isCompact_singleton (singleton_subset_iff.mpr hz) hε] with y hy
    rw [dist_eq_norm]
    exact hy z rfl
  exact isClosed_Iic.mem_of_tendsto ht.norm
    (show ∀ᶠ y in 𝓝[s] x, ‖F z y‖ ∈ Iic (j: ℝ) from
      (eventually_mem_nhdsWithin).mono (fun _ hy => hy z hz))
omit [MetricSpace X] in
set_option maxHeartbeats 600000 in
theorem cover (hK: IsCompact (closure (tube R V)))
    (hf: ∀ x,ContinuousOn (fun z => F z x) (closure (tube R V))) (x: X) :
    ∃ j,x ∈ level F (tube R V) j:=by
  obtain ⟨B,hB⟩ :=hK.exists_bound_of_continuousOn (hf x)
  obtain ⟨j,hj⟩ :=exists_nat_gt B
  exact ⟨j,fun z hz => (hB z (subset_closure hz)).trans hj.le⟩
set_option maxHeartbeats 600000 in
theorem joint (hV: IsOpen V)
    (hf: ∀ x,DifferentiableOn ℂ (fun z => F z x) (tube R V))
    (hi: ContinuousOn (Function.uncurry F) (axis (tube R V) ×ˢ univ))
    {z: Fin n → ℂ} (hz: z ∈ tube R V) {x: X} {l: Filter X}
    (hl: l ≤ 𝓝 x) (hb: Control F (tube R V) l) :
    Tendsto (Function.uncurry F) (𝓝 z ×ˢ l) (𝓝 (F z x)):=by
  obtain ⟨K,hK,hzK,hs⟩ :=exists_compact_subset (tube_open hV) hz
  have hc:= (hf x).continuousOn.continuousAt ((tube_open hV).mem_nhds hz)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd:=half_pos hε
  have ha:= (Metric.tendsto_nhds.mp hc.tendsto _ hd).and
    (show ∀ᶠ w in 𝓝 z,w ∈ K from mem_interior_iff_mem_nhds.mp hzK)
  have hg:=uniform hV hf hi hl hb hK hs hd
  filter_upwards [prod_mem_prod ha hg] with p hp
  refine lt_of_le_of_lt (dist_triangle _ (F p.1 x) _) ?_
  exact (add_lt_add (show dist (Function.uncurry F p) (F p.1 x) < ε/2 by
    rw [dist_eq_norm]; exact hp.2 _ hp.1.2) hp.1.1).trans_eq (add_halves _)
set_option maxHeartbeats 600000 in
theorem outside (hV: IsOpen V)
    (hf: ∀ x,DifferentiableOn ℂ (fun z => F z x) (tube R V))
    (hi: ContinuousOn (Function.uncurry F) (axis (tube R V) ×ˢ univ))
    {z: Fin n → ℂ} (hz: z ∈ tube R V) {x: X} (hx: x ∉ bad F (tube R V)) :
    ContinuousAt (Function.uncurry F) (z,x):=by
  have hb: Control F (tube R V) (𝓝 x):=by
    intro K hs hK
    apply Y51.bounded hK
    exact fun w hw => by_contra fun h => hx ⟨w,hs hw,h⟩
  rw [ContinuousAt,nhds_prod_eq]
  exact joint hV hf hi hz le_rfl hb
end
end YM.Y44
end
section
open Set Metric Filter
open scoped Topology
namespace YM.Y80
open Y40 Y776 Y27 Y849
variable {n: ℕ} {X: Type*}
set_option maxHeartbeats 600000 in
def Grid (F: (Fin n → ℂ) → X → ℂ) (Q: Set X) (K: Set (Fin n → ℂ))
    (L η: ℝ): Prop :=
  ∃ N: ℕ, ∀ d: ℕ, ∃ (A: ℕ → (Fin n → ℂ) → X → ℂ) (C: ℝ),0 < C ∧
    (∀ k x,x ∈ Q → ∀ z ∈ K,DifferentiableOn ℂ (fun w => A k (ray z w) x) (box L η)) ∧
    (∀ k x,x ∈ Q → ∀ z ∈ K, ∀ w ∈ box L η, ‖A k (ray z w) x‖ ≤ C * large k N) ∧
    (∀ k x,x ∈ Q → ∀ z ∈ K, ∀ w ∈ box L η,w.re = 0 →
      ‖A k (ray z w) x - F (ray z w) x‖ ≤ C * small k d)
set_option maxHeartbeats 600000 in
theorem Grid.bound {F: (Fin n → ℂ) → X → ℂ} {D K: Set (Fin n → ℂ)}
    {Q: Set X} {L η: ℝ} (hg: Grid F Q K L η)
    (hf: ∀ x,DifferentiableOn ℂ (fun z => F z x) D)
    (hl: 1 < L) (he: 0 < η) (hr: ∀ z ∈ K, ∀ w ∈ box L η,ray z w ∈ D) :
    ∃ B: ℝ, ∀ z ∈ K, ∀ x ∈ Q, ‖F z x‖ ≤ B:=by
  obtain ⟨N,hN⟩ :=hg
  let G (p: ↥K × ↥Q) (w: ℂ):=F (ray p.1.val w) p.2.val
  have hd (p: ↥K × ↥Q): DifferentiableOn ℂ (G p) (box L η) :=
    (hf p.2.val).comp (ray_diff p.1.val).differentiableOn (hr _ p.1.property)
  have hu: ∃ B: ℝ, ∀ p, ‖G p 1‖ ≤ B:=by
    refine Y849.uniform hl he G hd N ?_
    intro d
    obtain ⟨A,C,hC,ha,hb,hs⟩ :=hN d
    exact ⟨fun k p w => A k (ray p.1.val w) p.2.val,C,hC,
      fun k p => ha k _ p.2.property _ p.1.property,
      fun k p => hb k _ p.2.property _ p.1.property,
      fun k p => hs k _ p.2.property _ p.1.property⟩
  obtain ⟨B,hB⟩ :=hu
  refine ⟨B,fun z hz x hx => ?_⟩
  simpa only [G,ray_one] using hB (⟨z,hz⟩,⟨x,hx⟩)
variable [MetricSpace X]
set_option maxHeartbeats 600000 in
def Patches (F: (Fin n → ℂ) → X → ℂ) (D: Set (Fin n → ℂ)): Prop :=
  ∀ (x: X) (r: ℝ) (j: ℕ),x ∈ bad F D → 0 < r →
    ball x r ∩ closure (bad F D) ⊆ level F D j →
    ∃ s: ℝ,0 < s ∧ ∀ K ⊆ D,IsCompact K → ∀ L η: ℝ,1 < L → 0 < η →
      (∀ z ∈ K, ∀ w ∈ box L η,ray z w ∈ D) → Grid F (ball x s) K L η
set_option maxHeartbeats 600000 in
theorem eliminate [CompleteSpace X] {R: ℝ} {V: Set (Fin n → ℝ)}
    {F: (Fin n → ℂ) → X → ℂ} (hV: IsOpen V)
    (hf: ∀ x,DifferentiableOn ℂ (fun z => F z x) (tube R V))
    (hc: ∀ j,IsClosed (level F (tube R V) j))
    (hcover: ∀ x, ∃ j,x ∈ level F (tube R V) j)
    (hp: Patches F (tube R V)): bad F (tube R V) = ∅ :=by
  refine bad_empty hc hcover ?_
  intro x r j hx hr hj z hz
  obtain ⟨s,hs,hpatch⟩ :=hp x r j hx hr hj
  obtain ⟨K,hK,hzK,hsub⟩ :=exists_compact_subset (tube_open hV) hz
  obtain ⟨L,η,hl,he,hray⟩ :=rectangle hV hK hsub
  obtain ⟨B,hB⟩ := (hpatch K hsub hK L η hl he hray).bound hf hl he hray
  refine ⟨B,?_⟩
  filter_upwards [prod_mem_nhds (mem_interior_iff_mem_nhds.mp hzK)
    (ball_mem_nhds x hs)] with p hp
  exact hB _ hp.1 _ hp.2
end YM.Y80
end
section
open Set Complex Metric
namespace YM.Y842
open Y40
variable {n: ℕ} {R: ℝ} {V: Set (Fin n → ℝ)}
set_option maxHeartbeats 600000 in
theorem compact (h: IsCompact (closure V)): IsCompact (closure (tube R V)):=by
  let K:=Icc (fun _: Fin n => -R) (fun _: Fin n => R)
  let f: ((Fin n → ℝ) × (Fin n → ℝ)) → Fin n → ℂ :=
    fun p i => (p.1 i: ℂ) + (p.2 i: ℂ) * I
  have hf: Continuous f:=by
    apply continuous_pi
    intro i
    unfold f
    fun_prop
  have hK: IsCompact (f '' (K ×ˢ closure V)):= (isCompact_Icc.prod h).image hf
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  rintro z ⟨hr,hi⟩
  refine ⟨(fun i => (z i).re,fun i => (z i).im), ⟨?_,subset_closure hi⟩,?_⟩
  · exact ⟨fun i => (abs_lt.mp (hr i)).1.le,fun i => (abs_lt.mp (hr i)).2.le⟩
  · exact funext fun i => re_add_im (z i)
set_option maxHeartbeats 600000 in
theorem im_mem {z: Fin n → ℂ} (hz: z ∈ closure (tube R V)) :
    (fun i => (z i).im) ∈ closure V:=by
  let f: (Fin n → ℂ) → Fin n → ℝ :=fun w i => (w i).im
  have hf: Continuous f:=continuous_pi fun i => continuous_im.comp (continuous_apply i)
  have hs: tube R V ⊆ f ⁻¹' closure V:=fun _ hw => subset_closure hw.2
  exact closure_minimal hs (isClosed_closure.preimage hf) hz
set_option maxHeartbeats 600000 in
theorem neighborhoods {U: Set (Fin n → ℝ)} (hu: IsOpen U) {z: Fin n → ℂ}
    (hz: (fun i => (z i).im) ∈ U) :
    ∃ (R: ℝ) (V: Set (Fin n → ℝ)),IsOpen V ∧ IsCompact (closure V) ∧
      closure V ⊆ U ∧ z ∈ tube R V:=by
  obtain ⟨s,hs,hsub⟩ :=Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hz)
  refine ⟨‖z‖ + 1,ball (fun i => (z i).im) s,isOpen_ball,?_,
    closure_ball_subset_closedBall.trans hsub,?_,mem_ball_self hs⟩
  · exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  · intro i
    exact ((abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)).trans_lt
      (lt_add_one ‖z‖)
end YM.Y842
end
section
open Set Filter
open scoped Topology
namespace YM.Y49
open Y40 Y45 Y44 Y80
noncomputable section
variable {n: ℕ} {X: Type*} [MetricSpace X] [CompleteSpace X]
  {U: Set (Fin n → ℝ)} {F: (Fin n → ℂ) → X → ℂ}
set_option maxHeartbeats 600000 in
def region (U: Set (Fin n → ℝ)):= {z: Fin n → ℂ | (fun i => (z i).im) ∈ U}
set_option maxHeartbeats 600000 in
theorem sub {R: ℝ} {V: Set (Fin n → ℝ)} (hs: closure V ⊆ U) :
    closure (tube R V) ⊆ region U:=fun _ hz => hs (Y842.im_mem hz)
set_option maxHeartbeats 600000 in
def Grids (F: (Fin n → ℂ) → X → ℂ) (U: Set (Fin n → ℝ)): Prop :=
  ∀ (R: ℝ) (V: Set (Fin n → ℝ)),IsOpen V → IsCompact (closure V) →
    closure V ⊆ U → Patches F (tube R V)
set_option maxHeartbeats 600000 in
theorem joint (ho: IsOpen U)
    (hf: ∀ x,DifferentiableOn ℂ (fun z => F z x) (region U))
    (hi: ContinuousOn (Function.uncurry F) (axis (region U) ×ˢ univ))
    (hg: Grids F U) :
    ContinuousOn (Function.uncurry F) (region U ×ˢ univ):=by
  rintro ⟨z,x⟩ ⟨hz,_⟩
  obtain ⟨R,V,hV,hK,hs,hz'⟩ :=Y842.neighborhoods (z:=z) ho hz
  have hcl: closure (tube R V) ⊆ region U:=sub hs
  have ht: tube R V ⊆ region U:=subset_closure.trans hcl
  have hf' :=fun y => (hf y).mono ht
  have hi': ContinuousOn (Function.uncurry F) (axis (tube R V) ×ˢ univ) :=
    hi.mono (prod_mono (fun _ hw => ⟨ht hw.1,hw.2⟩) (Subset.rfl))
  have hc:=cover (Y842.compact hK)
    (fun y => (hf y).continuousOn.mono hcl)
  have hempty:=eliminate hV hf' (closed hV hf' hi') hc (hg R V hV hK hs)
  exact (outside hV hf' hi' hz' (x:=x) (by rw [hempty]; simp)).continuousWithinAt
end
end YM.Y49
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped ContDiff
namespace YM.Y792
set_option maxHeartbeats 600000 in
theorem smooth (f: ℕ → TestFunction)
    (g: ∀ k: ℕ,Spacetime → (Spacetime [×k]→L[ℝ] ℂ))
    (h: ∀ k: ℕ,TendstoUniformly (fun j => iteratedFDeriv ℝ k (f j)) (g k) atTop) :
    ∃ u: Spacetime → ℂ,ContDiff ℝ ∞ u ∧ ∀ k: ℕ,iteratedFDeriv ℝ k u = g k:=by
  let curry (k: ℕ):=continuousMultilinearCurryLeftEquiv ℝ
    (fun _: Fin (k + 1) => Spacetime) ℂ
  have hd (k: ℕ) (x: Spacetime) :
      HasFDerivAt (g k) (curry k (g (k+1) x)) x:=by
    have hu:= (curry k).isometry.uniformContinuous.comp_tendstoUniformly (h (k+1))
    refine hasFDerivAt_of_tendstoUniformly (f:=fun j => iteratedFDeriv ℝ k (f j))
      hu ?_ (fun y => (h k).tendsto_at y) x
    intro j y
    have hf: Differentiable ℝ (iteratedFDeriv ℝ k (f j)) :=
      ((f j).smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k)
    exact (hf y).hasFDerivAt
  let u:=continuousMultilinearCurryFin0 ℝ Spacetime ℂ ∘ g 0
  have he (k: ℕ): iteratedFDeriv ℝ k u = g k:=by
    induction k with
    | zero =>
      funext x
      rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ Spacetime ℂ).symm_apply_apply (g 0 x)
    | succ k ih =>
      rw [iteratedFDeriv_succ_eq_comp_left,ih]
      funext x
      rw [Function.comp_apply, (hd k x).fderiv]
      exact (curry k).symm_apply_apply (g (k+1) x)
  refine ⟨u,contDiff_of_differentiable_iteratedFDeriv ?_,he⟩
  intro k _
  rw [he]
  exact fun x => (hd k x).differentiableAt
end YM.Y792
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology Uniformity ContDiff
namespace YM.Y785
noncomputable section
set_option maxHeartbeats 600000 in
theorem jet_sub (f g: TestFunction) (n: ℕ) (x: Spacetime) :
    iteratedFDeriv ℝ n (⇑(f - g)) x =
      iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x:=by
  change iteratedFDeriv ℝ n ((f: Spacetime → ℂ) - (g: Spacetime → ℂ)) x = _
  exact iteratedFDeriv_sub_apply (f.smooth n).contDiffAt (g.smooth n).contDiffAt
set_option maxHeartbeats 600000 in
theorem weighted_cauchy {f: ℕ → TestFunction} (hf: CauchySeq f) (k n: ℕ)
    {ε: ℝ} (hε: 0 < ε) :
    ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ x: Spacetime,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f i) x - iteratedFDeriv ℝ n (f j) x‖ < ε :=by
  rw [cauchySeq_iff_tendsto,uniformity_eq_comap_nhds_zero_swapped,tendsto_comap_iff] at hf
  change Tendsto (fun p: ℕ × ℕ => f p.1 - f p.2) atTop (𝓝 0) at hf
  rw [(schwartz_withSeminorms ℝ Spacetime ℂ).tendsto_nhds] at hf
  obtain ⟨N,hN⟩ :=eventually_atTop_prod_self'.mp (hf (k,n) ε hε)
  refine ⟨N,fun i hi j hj x => ?_⟩
  have he: SchwartzMap.seminorm ℝ k n (f i - f j - 0) < ε :=hN i hi j hj
  rw [sub_zero] at he
  rw [← jet_sub]
  exact (SchwartzMap.le_seminorm ℝ k n (f i - f j) x).trans_lt he
set_option maxHeartbeats 600000 in
theorem weighted_limit {f: ℕ → TestFunction} (hf: CauchySeq f) (k n: ℕ)
    (g: Spacetime → (Spacetime [×n]→L[ℝ] ℂ))
    (hg: ∀ x,Tendsto (fun j => iteratedFDeriv ℝ n (f j) x) atTop (𝓝 (g x)))
    {ε: ℝ} (hε: 0 < ε) :
    ∀ᶠ i in atTop, ∀ x: Spacetime,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f i) x - g x‖ ≤ ε :=by
  obtain ⟨N,hN⟩ :=weighted_cauchy hf k n hε
  filter_upwards [eventually_ge_atTop N] with i hi
  intro x
  have ht:= ((tendsto_const_nhds (x:=iteratedFDeriv ℝ n (f i) x)).sub
    (hg x)).norm.const_mul (‖x‖ ^ k)
  exact le_of_tendsto ht (eventually_atTop.mpr ⟨N,fun j hj => (hN i hi j hj x).le⟩)
set_option maxHeartbeats 600000 in
theorem jet_limit {f: ℕ → TestFunction} (hf: CauchySeq f) (n: ℕ) :
    ∃ g: Spacetime → (Spacetime [×n]→L[ℝ] ℂ),
      TendstoUniformly (fun j => iteratedFDeriv ℝ n (f j)) g atTop:=by
  have h (x: Spacetime): CauchySeq (fun j => iteratedFDeriv ℝ n (f j) x):=by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ :=weighted_cauchy hf 0 n hε
    refine ⟨N,fun i hi j hj => ?_⟩
    simpa only [pow_zero,one_mul,dist_eq_norm] using hN i hi j hj x
  choose g hg using fun x => cauchySeq_tendsto_of_complete (h x)
  refine ⟨g,Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  filter_upwards [weighted_limit hf 0 n g hg (half_pos hε)] with i hi
  intro x
  rw [dist_comm,dist_eq_norm]
  simpa only [pow_zero,one_mul] using (hi x).trans_lt (half_lt_self hε)
set_option maxHeartbeats 600000 in
theorem complete: CompleteSpace TestFunction:=by
  let: (𝓤 TestFunction).IsCountablyGenerated:=IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun f hf => ?_
  choose g hg using jet_limit hf
  obtain ⟨u,hu,he⟩ :=Y792.smooth f g hg
  have hd (k n: ℕ): ∃ C: ℝ, ∀ x: Spacetime,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n u x‖ ≤ C:=by
    obtain ⟨i,hi⟩ := (weighted_limit hf k n (g n) (fun x => (hg n).tendsto_at x)
      (show (0: ℝ) < 1 from zero_lt_one)).exists
    refine ⟨SchwartzMap.seminorm ℝ k n (f i) + 1,fun x => ?_⟩
    rw [he]
    have hh:=norm_sub_le (iteratedFDeriv ℝ n (f i) x)
      (iteratedFDeriv ℝ n (f i) x - g n x)
    rw [sub_sub_cancel] at hh
    refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (norm_nonneg x) k)).trans ?_
    rw [mul_add]
    exact add_le_add (SchwartzMap.le_seminorm ℝ k n (f i) x) (hi x)
  let v: TestFunction:= ⟨u,hu,hd⟩
  refine ⟨v, ?_⟩
  rw [(schwartz_withSeminorms ℝ Spacetime ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  filter_upwards [weighted_limit hf k n (g n) (fun x => (hg n).tendsto_at x) (half_pos hε)]
    with i hi
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (f i - v)
    (half_pos hε).le ?_) (half_lt_self hε)
  intro x
  rw [jet_sub]
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f i) x - iteratedFDeriv ℝ n u x‖ ≤ _
  rw [he]
  exact hi x
set_option maxHeartbeats 600000 in
theorem baire (n: ℕ): BaireSpace (Fin n → TestFunction):=by
  let: CompleteSpace TestFunction:=complete
  let: (𝓤 TestFunction).IsCountablyGenerated:=IsUniformAddGroup.uniformity_countably_generated
  let: TopologicalSpace.IsCompletelyPseudoMetrizableSpace TestFunction:=inferInstance
  infer_instance
end
end YM.Y785
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Y912 Function Filter Set MeasureTheory
open scoped Topology Distributions BigOperators
namespace YM.Round70
noncomputable section
set_option maxHeartbeats 600000 in
private def evaluateAt (z: Spacetime): TestFunction →ₗ[ℂ] ℂ where
  toFun f:=f z
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
set_option maxHeartbeats 600000 in
private theorem evaluateAt_cont (z: Spacetime): Continuous (evaluateAt z):=by
  apply continuous_of_continuousAt_zero (evaluateAt z)
  change Tendsto (fun u: TestFunction => u z) (𝓝 0) (𝓝 (0: ℂ))
  rw [Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  let p:=SchwartzMap.seminorm ℂ 0 0 (E:=Spacetime) (F:= ℂ)
  have hp: Continuous p:= (schwartz_withSeminorms ℂ Spacetime ℂ).continuous_seminorm (0,0)
  have hP: ∀ᶠ u: TestFunction in 𝓝 0,p u < ε :=
    hp.continuousAt.eventually (eventually_lt_nhds (by simpa [p] using hε))
  filter_upwards [hP] with u hu
  change dist (u z) 0 < ε
  rw [dist_zero_right]
  exact (SchwartzMap.norm_le_seminorm ℂ u z).trans_lt hu
set_option maxHeartbeats 600000 in
def weightedTensor {n: ℕ} (K: Points n → ℂ) :
    MultilinearMap ℂ (fun _: Fin n => TestFunction) (Points n → ℂ) :=
  MultilinearMap.pi fun x =>
    K x • ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap (fun i => evaluateAt (x i)))
set_option maxHeartbeats 600000 in
theorem aux4188 {n: ℕ} (K: Points n → ℂ)
    (f: Fin n → TestFunction) (x: Points n) :
    weightedTensor K f x = K x * Hierarchy.tensorTest f x:=rfl
set_option maxHeartbeats 600000 in
private theorem aux3759 {n: ℕ} (f: Fin n → TestFunction) :
    Measurable (Hierarchy.tensorTest f):=by
  unfold Hierarchy.tensorTest
  exact Finset.measurable_prod _ fun i _ =>
    (f i).continuous.measurable.comp (PiLp.continuous_apply 2 _ i).measurable
set_option maxHeartbeats 600000 in
theorem aux4189 {n: ℕ} (K: Points n → ℂ) (x: Points n) :
    Continuous (fun f => weightedTensor K f x):=by
  simp only [aux4188,Hierarchy.tensorTest]
  exact continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (evaluateAt_cont (x i)).comp (continuous_apply i))
variable {g: GaugeGroup} {C: WilsonFamily g} (T: Hierarchy C)
set_option maxHeartbeats 600000 in
theorem aux2541 {n: ℕ}
    [BaireSpace (Fin n → TestFunction)] [SequentialSpace (Fin n → TestFunction)]
    (hR: T.Reconstructed) (a: Fin n → T.Tag) (h: Fin n → ℝ) (hh: StrictMono h)
    (hw: ∃ f: Fin n → TestFunction,
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0) :
    ∀ᶠ δ: ℝ in 𝓝[>] 0, ∀ f: Fin n → TestFunction,
      Integrable (fun x => rawSlice T a h δ x * Hierarchy.tensorTest f x):=by
  let K:=fun δ: ℝ => if 0 < δ then rawSlice T a h δ else (fun _ => 0)
  let P:=fun δ => weightedTensor (K δ)
  have hP (δ: ℝ) (f: Fin n → TestFunction) :
      P δ f = fun x => K δ x * Hierarchy.tensorTest f x:=rfl
  have hpos: ∀ᶠ δ: ℝ in 𝓝[>] 0,0 < δ :=self_mem_nhdsWithin
  have hm' (δ: ℝ) (f: Fin n → TestFunction): AEStronglyMeasurable (P δ f) volume:=by
    rw [hP]
    have hK: Measurable (K δ):=by
      by_cases hδ: 0 < δ
      · have hm: Measurable (rawSlice T a h δ) :=
          (Y911.aux3002 T hR a h hh).comp
            ((measurable_const (a:= (⟨δ,hδ⟩: Ioi (0: ℝ)))).prodMk measurable_id)
        simpa only [K,if_pos hδ] using hm
      · simpa only [K,if_neg hδ] using (measurable_const: Measurable fun _: Points n => (0: ℂ))
    exact (hK.mul (aux3759 f)).aestronglyMeasurable
  have hc' (δ: ℝ) (x: Points n): Continuous (fun f => P δ f x) :=
    aux4189 _ _
  have hE (f: Fin n → TestFunction): ∀ᶠ δ: ℝ in 𝓝[>] 0,Integrable (P δ f):=by
    filter_upwards [hpos,aux1374 T hR a h hh hw f]
      with δ hδ hIf
    simpa only [hP,K,if_pos hδ] using hIf
  filter_upwards [hpos,aux2346 (𝓝[>] (0: ℝ)) P volume hm' hc' hE]
    with δ hδ hf f
  simpa only [hP,K,if_pos hδ] using hf f
end
end YM.Round70
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology
open MeasureTheory Y912
namespace YM.Y75
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
set_option maxHeartbeats 500000 in
def Witness (a: Fin n → T.Tag): Prop :=
  ∃ f: Fin n → TestFunction,
    T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f ≠ 0
set_option maxHeartbeats 500000 in
def kernel (a: Fin n → T.Tag) (y: Fin n → ℝ) (q: Points n): ℂ :=
  T.continuation a (fun i => (time (q i): ℂ) + (y i: ℂ) * Complex.I)
    (Hierarchy.spatialPoints q)
set_option maxHeartbeats 500000 in
def Genuine (a: Fin n → T.Tag) (y: Fin n → ℝ): Prop :=
  ∀ f: Fin n → TestFunction,Integrable (fun q => kernel T a y q * Hierarchy.tensorTest f q)
set_option maxHeartbeats 500000 in
theorem tail (hR: T.Reconstructed) (a: Fin n → T.Tag) (hw: Witness T a)
    (h: Fin n → ℝ) (hh: StrictMono h) :
    ∀ᶠ r in 𝓝[>] (0: ℝ),Genuine T a (r • h):=by
  let: BaireSpace (Fin n → TestFunction):=Y785.baire n
  exact Round70.aux2541 T hR a h hh hw
end
end YM.Y75
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Y902
open scoped ContDiff
namespace YM.Y41
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
set_option maxHeartbeats 500000 in
theorem holo (hR: T.Reconstructed) (a: Fin n → T.Tag) (x: Fin n → Space) :
    DifferentiableOn ℂ (fun z => T.continuation a z x)
      {z | StrictMono (fun i => (z i).im)} :=
  hR.analytic a x
set_option maxHeartbeats 500000 in
theorem smooth (hR: T.Reconstructed) (a: Fin n → T.Tag) :
    ContDiffOn ℝ ∞ (fun p: (Fin n → ℝ) × (Fin n → Space) =>
      T.continuation a (fun i => (p.1 i: ℂ) * Complex.I) p.2)
      ({y | StrictMono y} ×ˢ Set.univ):=by
  let q (p: (Fin n → ℝ) × (Fin n → Space)): Points n :=
    WithLp.toLp 2 (fun i => makePoint (p.2 i) (p.1 i))
  have hq: ContDiff ℝ ∞ q:=by
    have hm: ContDiff ℝ ∞ (fun p: Space × ℝ => makePoint p.1 p.2) :=
      (pointIso.toContinuousLinearEquiv.contDiff (n:= ∞)).comp
        (WithLp.contDiff_toLp (p:=2) (𝕜 := ℝ) (n:= ∞) (E:=Space) (F:= ℝ))
    apply contDiff_piLp'
    intro i
    exact hm.comp (((contDiff_apply ℝ Space i).comp contDiff_snd).prodMk
      ((contDiff_apply ℝ ℝ i).comp contDiff_fst))
  have ht (p: (Fin n → ℝ) × (Fin n → Space)) (i: Fin n) :
      time (q p i) = p.1 i:=makePoint_time _ _
  have ho (p: (Fin n → ℝ) × (Fin n → Space)) (hp: StrictMono p.1) :
      StrictMono (fun i => time (q p i)):=by simpa only [ht] using hp
  have hs: Set.MapsTo q ({y | StrictMono y} ×ˢ Set.univ) (WilsonFamily.separated n) :=
    fun p hp _ _ h => (ho p hp.1).injective (congrArg time h)
  apply ((hR.smooth (some T.selected) a).comp hq.contDiffOn hs).congr
  intro p hp
  have hi: Hierarchy.imaginaryTimes (q p) = fun i => (p.1 i: ℂ) * Complex.I:=by
    funext i
    exact congrArg (fun t: ℝ => (t: ℂ) * Complex.I) (ht p i)
  have hx: Hierarchy.spatialPoints (q p) = p.2:=by
    funext i
    exact makePoint_spatial _ _
  have hr:=hR.root a (q p) (ho p hp.1)
  rw [hi,hx] at hr
  exact hr
set_option maxHeartbeats 500000 in
theorem pure (hR: T.Reconstructed) (a: Fin n → T.Tag) :
    ContinuousOn (Function.uncurry (T.continuation a))
      ({z | (∀ i, (z i).re = 0) ∧ StrictMono (fun i => (z i).im)} ×ˢ Set.univ):=by
  let proj (p: (Fin n → ℂ) × (Fin n → Space)):= ((fun i => (p.1 i).im),p.2)
  have hc: Continuous proj :=
    (continuous_pi fun i => Complex.continuous_im.comp
      ((continuous_apply i).comp continuous_fst)).prodMk continuous_snd
  apply ((smooth T hR a).continuousOn.comp hc.continuousOn
    (fun _ hp => ⟨hp.1.2,hp.2⟩)).congr
  intro p hp
  have he: (fun i => ((p.1 i).im: ℂ) * Complex.I) = p.1:=by
    funext i
    simpa only [hp.1.1 i,Complex.ofReal_zero,zero_add] using Complex.re_add_im (p.1 i)
  change T.continuation a p.1 p.2 =
    T.continuation a (fun i => ((p.1 i).im: ℂ) * Complex.I) p.2
  rw [he]
end YM.Y41
end
section
open MeasureTheory
open scoped ENNReal
namespace YM.Y82
noncomputable section
variable {ι E X: Type*} [AddCommGroup E] [Module ℂ E] [MeasurableSpace X]
  (P: MultilinearMap ℂ (fun _: ι => E) (X → ℂ)) (μ: Measure X)
  (hi: ∀ f,Integrable (P f) μ)
set_option maxHeartbeats 500000 in
def lift: MultilinearMap ℂ (fun _: ι => E) (X →₁[μ] ℂ) where
  toFun f:= (hi f).toL1 (P f)
  map_update_add' f i a b:=by
    rw [← Integrable.toL1_add,Integrable.toL1_eq_toL1_iff,P.map_update_add]
  map_update_smul' f i c a:=by
    rw [← Integrable.toL1_smul',Integrable.toL1_eq_toL1_iff,P.map_update_smul]
set_option maxHeartbeats 500000 in
theorem level (m: ℕ) :
    {f | ‖lift P μ hi f‖ ≤ (m: ℝ)} = YM.Round70.aux2344 P μ m:=by
  ext f
  change ‖(hi f).toL1 (P f)‖ ≤ (m: ℝ) ↔ ∫⁻ x, ‖P f x‖ₑ ∂μ ≤ (m: ℝ≥0∞)
  rw [← (hi f).enorm_toL1, ← ofReal_norm, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
set_option maxHeartbeats 500000 in
def form: MultilinearMap ℂ (fun _: ι => E) ℂ :=
  (L1.integralCLM' (μ := μ) (E:= ℂ) ℂ).toLinearMap.compMultilinearMap (lift P μ hi)
set_option maxHeartbeats 500000 in
theorem form_apply (f: ι → E): form P μ hi f = ∫ x,P f x ∂μ :=by
  rw [integral_eq (P f) (hi f),L1.integral_eq' ℂ]
  rfl
set_option maxHeartbeats 500000 in
theorem cont [TopologicalSpace E] (hc: Continuous (lift P μ hi)) :
    Continuous (form P μ hi) :=
  (L1.integralCLM' (μ := μ) (E:= ℂ) ℂ).continuous.comp hc
end
end YM.Y82
end
section
namespace Y903
open Filter Set Function
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem aux3741 {ι A E F: Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype ι]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [BaireSpace (ι → E)] {l: Filter A} [l.IsCountablyGenerated]
    (M: A → MultilinearMap ℂ (fun _: ι => E) F)
    (hM: ∀ a (n: ℕ),IsClosed {x | ‖M a x‖ ≤ (n: ℝ)})
    (hb: ∀ x, ∃ C: ℝ, ∀ᶠ a in l, ‖M a x‖ ≤ C) :
    ∃ (C: ℝ) (V: Set (ι → E)),0 ≤ C ∧ V ∈ 𝓝 0 ∧
      ∀ᶠ a in l, ∀ x ∈ V, ‖M a x‖ ≤ C:=by
  obtain ⟨B,hB⟩ :=l.exists_antitone_basis
  let D (n: ℕ): Set (ι → E):= {x | ∀ a ∈ B n, ‖M a x‖ ≤ (n: ℝ)}
  have hDc (n: ℕ): IsClosed (D n):=by
    simp only [D,ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      hM a n
  have hDu: ⋃ n,D n = univ:=by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨C,hC⟩ :=hb x
    obtain ⟨n,_,hn⟩ :=hB.1.mem_iff.mp hC
    obtain ⟨m,hm⟩ :=exists_nat_ge C
    refine ⟨max n m,fun a ha => (hn (hB.2 (le_max_left _ _) ha)).trans ?_⟩
    exact hm.trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨n,c,hc⟩ :=nonempty_interior_of_iUnion_of_closed hDc hDu
  let mix (S: Finset ι) (x y: ι → E): ι → E:=fun i => if i ∈ S then x i else y i
  let V:= ⋂ S: Finset ι, (fun x => mix S x 0 + c) ⁻¹' interior (D n)
  have hV: V ∈ 𝓝 0:=by
    apply (Filter.iInter_mem.mpr ?_)
    intro S
    have hcont: Continuous fun x: ι → E => mix S x 0 + c:=by
      have hcS: Continuous (fun x: ι → E => mix S x 0):=continuous_pi fun i => by
        by_cases hi: i ∈ S
        · simpa [mix,hi] using (continuous_apply i: Continuous fun x: ι → E => x i)
        · simpa [mix,hi] using (continuous_const: Continuous fun _: ι → E => (0: E))
      exact hcS.add continuous_const
    apply ((isOpen_interior.preimage hcont).mem_nhds _)
    have he: mix S 0 0 + c = c:=by
      have he': mix S 0 0 = 0:=by funext i; simp [mix]
      rw [he',zero_add]
    exact show mix S 0 0 + c ∈ interior (D n) from he.symm ▸ hc
  refine ⟨(2:ℝ)^(Fintype.card ι) * n,V,by positivity,hV,?_⟩
  filter_upwards [hB.1.mem_of_mem (i:=n) trivial] with a ha
  intro x hx
  have H (S: Finset ι) (y: ι → E)
      (hy: ∀ i ∉ S,y i = c i ∨ y i = x i + c i) :
      ‖M a (mix S x y)‖ ≤ (2:ℝ)^S.card * n:=by
    induction S using Finset.induction_on generalizing y with
    | empty =>
      let P: Finset ι :=Finset.univ.filter (fun i => y i = x i + c i)
      have he: mix ∅ x y = mix P x 0 + c:=by
        funext i
        by_cases hi: y i = x i + c i
        · simp [mix,P,hi]
        · have hi' := (hy i (Finset.notMem_empty _)).resolve_right hi
          simp [mix,P,hi']
      have hxP: mix P x 0 + c ∈ D n :=
        interior_subset (mem_iInter.mp hx P)
      rw [he,Finset.card_empty,pow_zero,one_mul]
      exact hxP a ha
    | @insert j S hj ih =>
      let y₁ :=update y j (x j + c j)
      let y₀ :=update y j (c j)
      have he (u: E): mix S x (update y j u) = update (mix S x y) j u:=by
        funext i
        by_cases hi: i = j
        · subst i; simp [mix,hj]
        · simp [mix,hi]
      have hx': mix (insert j S) x y = update (mix S x y) j (x j):=by
        funext i
        by_cases hi: i = j
        · subst i; simp [mix]
        · simp [mix,hi]
      have hy₁ (i: ι) (hi: i ∉ S): y₁ i = c i ∨ y₁ i = x i + c i:=by
        by_cases hij: i = j
        · subst i; simp [y₁]
        · simpa [y₁,hij] using hy i (by simpa [hij] using hi)
      have hy₀ (i: ι) (hi: i ∉ S): y₀ i = c i ∨ y₀ i = x i + c i:=by
        by_cases hij: i = j
        · subst i; simp [y₀]
        · simpa [y₀,hij] using hy i (by simpa [hij] using hi)
      have hsub: M a (mix (insert j S) x y) =
          M a (mix S x y₁) - M a (mix S x y₀):=by
        rw [hx',he,he,← (M a).map_update_sub,add_sub_cancel_right]
      rw [hsub,Finset.card_insert_of_notMem hj,pow_succ]
      exact (norm_sub_le _ _).trans (by nlinarith only [ih y₁ hy₁,ih y₀ hy₀])
  have he: mix Finset.univ x c = x:=by funext i; simp [mix]
  simpa only [he,Finset.card_univ] using H Finset.univ c (fun i _ => Or.inl rfl)
set_option maxHeartbeats 1000000 in
theorem aux3740 {ι A E: Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [BaireSpace (ι → E)] {l: Filter A} [l.IsCountablyGenerated]
    (M: A → MultilinearMap ℂ (fun _: ι => E) ℂ)
    (hM: ∀ a,Continuous (M a))
    (hb: ∀ x, ∃ C: ℝ, ∀ᶠ a in l, ‖M a x‖ ≤ C) :
    ∃ (C: ℝ) (V: Set (ι → E)),0 ≤ C ∧ V ∈ 𝓝 0 ∧
      ∀ᶠ a in l, ∀ x ∈ V, ‖M a x‖ ≤ C:=by
  exact aux3741 M (fun a _ => isClosed_le (hM a).norm continuous_const) hb
end
end Y903
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology
open MeasureTheory Y903
namespace YM.Y801
open Round70
noncomputable section
variable {n: ℕ} (K: Points n → ℂ)
set_option maxHeartbeats 600000 in
theorem slice_cont (hi: ∀ f,Integrable (weightedTensor K f)) :
    Continuous (Y82.lift (weightedTensor K) volume hi):=by
  let: BaireSpace (Fin n → TestFunction):=Y785.baire n
  let M:=Y82.lift (weightedTensor K) volume hi
  have hlev (_: Unit) (m: ℕ): IsClosed {x | ‖M x‖ ≤ (m: ℝ)} :=by
    dsimp only [M]
    rw [Y82.level]
    exact aux2347 _ _ _ (fun f => (hi f).aestronglyMeasurable)
      (aux4189 K)
  obtain ⟨C,V,_,hV,hb⟩ :=aux3741 (l:=pure ()) (fun _: Unit => M)
    hlev (fun x => ⟨‖M x‖,Eventually.of_forall fun _ => le_rfl⟩)
  exact Y101.continuous M hV (by simpa using hb)
set_option maxHeartbeats 600000 in
def signed: MultilinearMap ℂ (fun _: Fin n => TestFunction) ℂ :=by
  classical
  exact if h: ∀ f,Integrable (weightedTensor K f) then
    Y82.form (weightedTensor K) volume h else 0
set_option maxHeartbeats 600000 in
theorem continuous: Continuous (signed K):=by
  classical
  unfold signed
  split
  · next h => exact Y82.cont _ _ h (slice_cont K h)
  · exact continuous_const
set_option maxHeartbeats 600000 in
theorem apply (hi: ∀ f,Integrable (weightedTensor K f)) (f: Fin n → TestFunction) :
    signed K f = ∫ x,K x * Hierarchy.tensorTest f x:=by
  classical
  rw [signed,dif_pos hi,Y82.form_apply]
  rfl
end
end YM.Y801
end
section
namespace Y903
open Filter Set
open scoped Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000 in
theorem aux1519 {ι A E J: Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (p: SeminormFamily ℂ E J) (hp: WithSeminorms p)
    {l: Filter A} (M: A → MultilinearMap ℂ (fun _: ι => E) ℂ)
    {B: ℝ} {V: Set (ι → E)} (hV: V ∈ 𝓝 0)
    (hB: ∀ᶠ a in l, ∀ x ∈ V, ‖M a x‖ ≤ B) :
    ∃ (S: ι → Finset J) (r: ι → ℝ), (∀ i,0 < r i) ∧
      ∀ᶠ a in l, ∀ x: ι → E,
        ‖M a x‖ ≤ B * ∏ i, (1 + (S i).sup p (x i)) / r i:=by
  have hVp: V ∈ Filter.pi (fun _: ι => 𝓝 (0: E)):=by
    simpa only [nhds_pi,Pi.zero_apply] using hV
  obtain ⟨I,_,U,hU,hUV⟩ :=Filter.mem_pi.mp hVp
  have hUi (i: ι):=hp.hasBasis_zero_ball.mem_iff.mp (hU i)
  choose sr hpos hsub using hUi
  let S: ι → Finset J:=fun i => (sr i).1
  let r: ι → ℝ :=fun i => (sr i).2
  refine ⟨S,r,hpos,?_⟩
  filter_upwards [hB] with a ha
  intro x
  let c (i: ι): ℝ := (1 + (S i).sup p (x i)) / r i
  have hc (i: ι): 0 < c i:=div_pos (by positivity) (hpos i)
  let y (i: ι):= ((c i: ℂ)⁻¹) • x i
  have hy: y ∈ V:=by
    apply hUV
    intro i _
    apply hsub i
    rw [Seminorm.mem_ball_zero]
    change (S i).sup p (((c i: ℂ)⁻¹) • x i) < r i
    rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hc i).le,
      ← div_eq_inv_mul,(div_lt_iff₀ (hc i))]
    have he: r i * c i = 1 + (S i).sup p (x i):=by
      change r i * ((1 + (S i).sup p (x i)) / r i) = _
      have hr: r i ≠ 0:=ne_of_gt (hpos i)
      rw [mul_comm (r i),div_mul_cancel₀ _ hr]
    rw [he]
    linarith
  have hx: (fun i => (c i: ℂ) • y i) = x:=by
    funext i
    have hc': (c i: ℂ) ≠ 0:=by exact_mod_cast ne_of_gt (hc i)
    simp [y,smul_smul,hc']
  calc
    ‖M a x‖ = ‖M a (fun i => (c i: ℂ) • y i)‖ :=by rw [hx]
    _ = (∏ i,c i) * ‖M a y‖ :=by
      rw [(M a).map_smul_univ,smul_eq_mul,norm_mul,norm_prod]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by
        rw [Complex.norm_real,Real.norm_of_nonneg (hc i).le]
    _ ≤ _:=by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left (ha y hy)
        (Finset.prod_nonneg fun i _ => (hc i).le)
end
end Y903
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology
open MeasureTheory Y903
namespace YM.Y802
open Y75 Y801
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
set_option maxHeartbeats 600000 in
def Good (a: Fin n → T.Tag) (m: ℕ) (y: Fin n → ℝ): Prop :=
  Genuine T a y ∧ ∀ f: Fin n → TestFunction,
    ‖∫ q,kernel T a y q * Hierarchy.tensorTest f q‖ ≤
      ((m: ℝ) + 1) * ∏ i,Y839.size m (f i)
set_option maxHeartbeats 600000 in
theorem level_tail (hR: T.Reconstructed) (a: Fin n → T.Tag)
    (hw: Witness T a) (h: Fin n → ℝ) (hh: StrictMono h) :
    ∃ m₀: ℕ, ∀ᶠ r in 𝓝[>] (0: ℝ), ∀ m ≥ m₀,Good T a m (r • h):=by
  let: BaireSpace (Fin n → TestFunction):=Y785.baire n
  let M (r: ℝ):=signed (kernel T a (r • h))
  have hg:=Y75.tail T hR a hw h hh
  have hb (f: Fin n → TestFunction): ∃ B: ℝ, ∀ᶠ r in 𝓝[>] (0: ℝ), ‖M r f‖ ≤ B:=by
    let W:=T.theory.fields.vacuumExpectation (fun i => T.toLabel (a i).1 (a i).2) f
    have ht: Tendsto (fun r => M r f) (𝓝[>] (0: ℝ)) (𝓝 W):=by
      refine (hR.boundary a h hh f).congr' ?_
      filter_upwards [hg] with r hr
      exact (Y801.apply _ hr f).symm
    exact ⟨‖W‖ + 1, (ht.norm.eventually (gt_mem_nhds (lt_add_one ‖W‖))).mono
      (fun _ hr => le_of_lt hr)⟩
  obtain ⟨B,V,hB,hV,hBd⟩ :=aux3740 M
    (fun _ => Y801.continuous _) hb
  obtain ⟨S,r,hr,hS⟩ :=aux1519 _ (schwartz_withSeminorms ℂ Spacetime ℂ)
    M hV hBd
  obtain ⟨m₀,hcost⟩ :=Y839.dominate B hB S r hr
  refine ⟨m₀,?_⟩
  filter_upwards [hg,hS] with t ht hbound m hm
  refine ⟨ht,fun f => ?_⟩
  rw [← Y801.apply _ ht f]
  exact (hbound f).trans (hcost m hm f)
end
end YM.Y802
end
section
open Set Metric
namespace YM.Y59
variable {n: ℕ}
set_option maxHeartbeats 600000 in
def cone (m: ℕ) (V: Set (Fin n → ℝ)): Set (Fin n → ℝ) :=
  {y | ∃ r: ℝ,0 < r ∧ r < 1 / ((m: ℝ) + 1) ∧ ∃ h ∈ V,y = r • h}
set_option maxHeartbeats 600000 in
theorem cone_open (m: ℕ) {V: Set (Fin n → ℝ)} (hV: IsOpen V) :
    IsOpen (cone m V):=by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨r,hr,hr',x,hx,rfl⟩
  refine ⟨(fun z => r • z) '' V, ?_,isOpenMap_smul₀ hr.ne' V hV,x,hx,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨r,hr,hr',z,hz,rfl⟩
set_option maxHeartbeats 600000 in
theorem cone_nonempty (m: ℕ) {V: Set (Fin n → ℝ)} (hV: V.Nonempty) :
    (cone m V).Nonempty:=by
  obtain ⟨x,hx⟩ :=hV
  obtain ⟨r,hr,hr'⟩ :=exists_between (show (0: ℝ) < 1 / ((m: ℝ) + 1) by positivity)
  exact ⟨r • x,r,hr,hr',x,hx,rfl⟩
set_option maxHeartbeats 600000 in
theorem dense_level {U: Set (Fin n → ℝ)} (ho: IsOpen U) (hn: U.Nonempty)
    (A: ℕ → Set (Fin n → ℝ)) (h: ∀ x ∈ U, ∃ m,x ∈ A m) :
    ∃ (m: ℕ) (x: Fin n → ℝ) (d: ℝ),0 < d ∧
      closure (ball x d) ⊆ U ∧ ball x d ⊆ closure (A m):=by
  let B (m: ℕ):=Uᶜ ∪ closure (A m)
  have hc: ⋃ m,B m = univ:=by
    apply iUnion_eq_univ_iff.mpr
    intro x
    by_cases hx: x ∈ U
    · obtain ⟨m,hm⟩ :=h x hx
      exact ⟨m,Or.inr (subset_closure hm)⟩
    · exact ⟨0,Or.inl hx⟩
  have hd:=dense_iUnion_interior_of_closed (fun _ => ho.isClosed_compl.union isClosed_closure) hc
  obtain ⟨x,hx,hm⟩ :=hd.inter_open_nonempty U ho hn
  obtain ⟨m,hxm⟩ :=mem_iUnion.mp hm
  obtain ⟨d,hd',hsub⟩ :=Metric.nhds_basis_closedBall.mem_iff.mp
    ((ho.inter isOpen_interior).mem_nhds (show x ∈ U ∩ interior (B m) from ⟨hx,hxm⟩))
  refine ⟨m,x,d,hd',fun _ hy => (hsub (closure_ball_subset_closedBall hy)).1,?_⟩
  intro y hy
  obtain ⟨hu,hb⟩ :=hsub (ball_subset_closedBall hy)
  exact (interior_subset hb: y ∈ B m).resolve_left (not_not.mpr hu)
set_option maxHeartbeats 600000 in
theorem dense_heights {U: Set (Fin n → ℝ)} (ho: IsOpen U) (hn: U.Nonempty)
    (P: ℕ → (Fin n → ℝ) → Prop)
    (h: ∀ x ∈ U, ∃ m: ℕ, ∀ r: ℝ,0 < r → r < 1 / ((m: ℝ) + 1) → P m (r • x)) :
    ∃ (m: ℕ) (x: Fin n → ℝ) (d: ℝ),0 < d ∧ closure (ball x d) ⊆ U ∧
      IsOpen (cone m (ball x d)) ∧ (cone m (ball x d)).Nonempty ∧
      cone m (ball x d) ⊆ closure {y | y ∈ cone m (ball x d) ∧ P m y} :=by
  let A (m: ℕ):= {x | ∀ r: ℝ,0 < r → r < 1 / ((m: ℝ) + 1) → P m (r • x)}
  obtain ⟨m,x,d,hd,hsub,hdense⟩ :=dense_level ho hn A h
  refine ⟨m,x,d,hd,hsub,cone_open m isOpen_ball,cone_nonempty m ⟨x,mem_ball_self hd⟩,?_⟩
  rintro _ ⟨r,hr,hr',u,hu,rfl⟩
  apply _root_.mem_closure_iff.mpr
  intro W hw hw'
  have hf: Continuous (fun z: Fin n → ℝ => r • z):=by fun_prop
  obtain ⟨v,⟨hv,hvw⟩,ha⟩ := _root_.mem_closure_iff.mp (hdense hu)
    (ball x d ∩ (fun z => r • z) ⁻¹' W) (isOpen_ball.inter (hw.preimage hf)) ⟨hu,hw'⟩
  exact ⟨r • v,hvw,⟨r,hr,hr',v,hv,rfl⟩,ha r hr hr'⟩
end YM.Y59
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology
open Set Metric
namespace YM.Y887
open Y75 Y802 Y59
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
  {J: Type*} [Finite J]
set_option maxHeartbeats 650000 in
theorem ordered_open (n: ℕ): IsOpen {h: Fin n → ℝ | StrictMono h} :=by
  have he: {h: Fin n → ℝ | StrictMono h} =
      ⋂ i: Fin n, ⋂ j: Fin n, ⋂ _: i < j, {h: Fin n → ℝ | h i < h j} :=by
    ext h
    simp only [mem_ofPred_eq,mem_iInter,StrictMono]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
set_option maxHeartbeats 650000 in
theorem ordered_cone (m: ℕ) {U: Set (Fin n → ℝ)}
    (hs: U ⊆ {h | StrictMono h}): cone m U ⊆ {h | StrictMono h} :=by
  rintro _ ⟨r,hr,_,x,hx,rfl⟩
  intro i j hij
  exact mul_lt_mul_of_pos_left (show x i < x j from (show StrictMono x from hs hx) hij) hr
set_option maxHeartbeats 650000 in
theorem direction (hR: T.Reconstructed) (a: J → Fin n → T.Tag)
    (hw: ∀ j,Witness T (a j)) (h: Fin n → ℝ) (hh: StrictMono h) :
    ∃ m: ℕ, ∀ r: ℝ,0 < r → r < 1 / ((m: ℝ) + 1) → ∀ j,Good T (a j) m (r • h):=by
  classical
  let: Fintype J:=Fintype.ofFinite J
  choose M hM using fun j => level_tail T hR (a j) (hw j) h hh
  have ht:=eventually_all.mpr hM
  obtain ⟨b,hb,hs⟩ :=mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  obtain ⟨k,hk⟩ :=exists_nat_gt (1 / b)
  let m:=max k (Finset.univ.sup M)
  have hkm: (k: ℝ) ≤ m:=by exact_mod_cast (le_max_left k (Finset.univ.sup M))
  have hmb: 1 / ((m: ℝ)+1) < b:=by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hb).mp (hk.trans (hkm.trans_lt (lt_add_one _)))
  refine ⟨m,fun r hr hr' j => ?_⟩
  exact hs (show r ∈ Ioo 0 b from ⟨hr,hr'.trans hmb⟩) j m
    ((Finset.le_sup (f:=M) (Finset.mem_univ j)).trans (le_max_right _ _))
set_option maxHeartbeats 650000 in
theorem common (hR: T.Reconstructed) (a: J → Fin n → T.Tag)
    (hw: ∀ j,Witness T (a j)) :
    ∃ (m: ℕ) (x: Fin n → ℝ) (d: ℝ),0 < d ∧
      closure (ball x d) ⊆ {h | StrictMono h} ∧
      IsOpen (cone m (ball x d)) ∧ (cone m (ball x d)).Nonempty ∧
      cone m (ball x d) ⊆ {h | StrictMono h} ∧
      cone m (ball x d) ⊆ closure {y | y ∈ cone m (ball x d) ∧ ∀ j,Good T (a j) m y} :=by
  have hn: {h: Fin n → ℝ | StrictMono h}.Nonempty:=by
    refine ⟨fun i => (i.val: ℝ),?_⟩
    intro i j hij
    exact Nat.cast_lt.mpr hij
  obtain ⟨m,x,d,hd,hs,ho,hne,hc⟩ :=dense_heights (ordered_open n) hn
    (fun m y => ∀ j,Good T (a j) m y) (direction T hR a hw)
  exact ⟨m,x,d,hd,hs,ho,hne,ordered_cone m (subset_closure.trans hs),hc⟩
end
end YM.Y887
end
section
open Set MeasureTheory Metric Filter
open scoped Topology
namespace YM.Y52
variable {X Y: Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [TopologicalSpace Y] (μ: Measure X) [IsFiniteMeasureOnCompacts μ]
  {F: Y → X → ℂ} {U: Set Y} {K: Set X}
set_option maxHeartbeats 650000 in
theorem continuous (hK: IsCompact K)
    (hc: ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hs: ∀ y ∈ U, ∀ x ∉ K,F y x = 0) :
    ContinuousOn (fun y => ∫ x,F y x ∂μ) U:=by
  have hI (y: Y) (hy: y ∈ U): IntegrableOn (F y) K μ :=by
    apply ContinuousOn.integrableOn_compact hK
    exact hc.comp (f:=fun x: X => (y,x)) (by fun_prop) (fun _ hx => ⟨hy,hx⟩)
  have hEq (y: Y) (hy: y ∈ U): (∫ x,F y x ∂μ) = ∫ x in K,F y x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hs y hy)).symm
  intro y hy
  apply Metric.continuousWithinAt_iff'.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ :=exists_pos_mul_lt hε (μ.real K)
  obtain ⟨W,hW,hunif⟩: ∃ W ∈ 𝓝[U] y, ∀ p ∈ W, ∀ x ∈ K,dist (F p x) (F y x) < δ :=
    hK.mem_uniformity_of_prod hc hy (dist_mem_uniformity hδ)
  filter_upwards [hW,self_mem_nhdsWithin] with p hp hpU
  rw [dist_eq_norm,hEq p hpU,hEq y hy, ← integral_sub (hI p hpU) (hI y hy)]
  rw [mul_comm] at hsmall
  apply lt_of_le_of_lt _ hsmall
  apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
  intro x hx
  simpa only [dist_eq_norm] using (hunif p hp x hx).le
set_option maxHeartbeats 650000 in
theorem extend (hK: IsCompact K)
    (hc: ContinuousOn (Function.uncurry F) (U ×ˢ K))
    (hs: ∀ y ∈ U, ∀ x ∉ K,F y x = 0)
    {D: Set Y} (hd: U ⊆ closure (U ∩ D)) {B: ℝ}
    (hb: ∀ y ∈ U ∩ D, ‖∫ x,F y x ∂μ‖ ≤ B) :
    ∀ y ∈ U, ‖∫ x,F y x ∂μ‖ ≤ B:=by
  intro y hy
  exact ContinuousWithinAt.closure_le (hd hy)
    (((continuous μ hK hc hs).norm y hy).mono inter_subset_left)
    continuousWithinAt_const hb
end YM.Y52
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology
open MeasureTheory Set
namespace YM.Y886
open Y75 Y802 Y40 Y27
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
  (a: Fin n → T.Tag) {R: ℝ} {V U: Set (Fin n → ℝ)} {m: ℕ}
set_option maxHeartbeats 650000 in
def safe (R: ℝ) (V: Set (Fin n → ℝ)): Set (Points n) :=
  {q | (∀ i, |time (q i)| < R) ∧
    Hierarchy.spatialPoints q ∉ bad (T.continuation a) (tube R V)}
set_option maxHeartbeats 650000 in
def Windows (R: ℝ) (V: Set (Fin n → ℝ)) (m: ℕ): Prop :=
  ∀ (f: Fin n → TestFunction) (K: Set (Points n)),IsCompact K →
    K ⊆ safe T a R V → (∀ q ∉ K,Hierarchy.tensorTest f q = 0) →
      ∀ y ∈ V, ‖∫ q,kernel T a y q * Hierarchy.tensorTest f q‖ ≤
        ((m: ℝ) + 1) * ∏ i,Y839.size m (f i)
set_option maxHeartbeats 650000 in
theorem tensor (f: Fin n → TestFunction): Continuous (Hierarchy.tensorTest f):=by
  unfold Hierarchy.tensorTest
  exact continuous_finsetProd _ fun i _ => (f i).continuous.comp (PiLp.continuous_apply 2 _ i)
set_option maxHeartbeats 650000 in
theorem outside (hR: T.Reconstructed) (ho: IsOpen V)
    (hv: V ⊆ {h | StrictMono h}) :
    ContinuousOn (Function.uncurry (kernel T a)) (V ×ˢ safe T a R V):=by
  let z (p: (Fin n → ℝ) × Points n) :=
    fun i => (time (p.2 i): ℂ) + (p.1 i: ℂ) * Complex.I
  have hc: Continuous z:=by
    apply continuous_pi
    intro i
    have ht: Continuous (fun p: (Fin n → ℝ) × Points n => time (p.2 i)) :=
      (PiLp.continuous_apply 2 _ timeAxis).comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
    exact (Complex.continuous_ofReal.comp ht).add
      ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).mul
        continuous_const)
  have hs: Continuous (fun p: (Fin n → ℝ) × Points n => Hierarchy.spatialPoints p.2):=by
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (fun _: Fin 3 => ℝ)).comp
    exact continuous_pi fun j => (PiLp.continuous_apply 2 _ j.castSucc).comp
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hf:=fun x => (Y41.holo T hR a x).mono
    (show tube R V ⊆ _ from fun _ hw => hv hw.2)
  have hi: ContinuousOn (Function.uncurry (T.continuation a))
      (Y45.axis (tube R V) ×ˢ univ) :=
    (Y41.pure T hR a).mono (fun _ hp => ⟨⟨hp.1.2,hv hp.1.1.2⟩,hp.2⟩)
  intro p hp
  have hz: z p ∈ tube R V:=by
    constructor
    · intro i
      simpa [z] using hp.2.1 i
    · simpa [z] using hp.1
  exact ((Y44.outside ho hf hi hz hp.2.2).comp
    (x:=p) (hc.prodMk hs).continuousAt).continuousWithinAt
set_option maxHeartbeats 650000 in
theorem transfer (hR: T.Reconstructed) (hu: U ⊆ {h | StrictMono h})
    (hd: U ⊆ closure {y | y ∈ U ∧ Good T a m y}) (R: ℝ)
    (ho: IsOpen V) (hv: V ⊆ U): Windows T a R V m:=by
  intro f K hK hs hz
  let F (y) (q):=kernel T a y q * Hierarchy.tensorTest f q
  have hc: ContinuousOn (Function.uncurry F) (V ×ˢ K) :=
    ((outside T a hR ho (hv.trans hu)).mono (prod_mono (Subset.rfl) hs)).mul
      ((tensor f).comp continuous_snd).continuousOn
  have hden: V ⊆ closure (V ∩ {y | Good T a m y}):=by
    intro y hy
    apply mem_closure_iff.mpr
    intro W hW hyW
    obtain ⟨t,⟨ht,hv'⟩,_,hg⟩ :=mem_closure_iff.mp (hd (hv hy))
      (W ∩ V) (hW.inter ho) ⟨hyW,hy⟩
    exact ⟨t,ht,hv',hg⟩
  exact Y52.extend volume hK hc
    (fun _ _ q hq => by simp [F,hz q hq]) hden (fun _ hy => hy.2.2 f)
end
end YM.Y886
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
namespace YM.Y125
noncomputable section
variable {n: ℕ}
set_option maxHeartbeats 1200000 in
def join (p: (Fin n → ℝ) × (Fin n → Space)): Points n :=
  WithLp.toLp 2 (fun i => Y902.makePoint (p.2 i) (p.1 i))
set_option maxHeartbeats 1200000 in
@[simp] theorem time_join (p: (Fin n → ℝ) × (Fin n → Space)) (i: Fin n) :
    time (join p i) = p.1 i:=Y902.makePoint_time _ _
set_option maxHeartbeats 1200000 in
@[simp] theorem space_join (p: (Fin n → ℝ) × (Fin n → Space)) (i: Fin n) :
    spatial (join p i) = p.2 i:=Y902.makePoint_spatial _ _
set_option maxHeartbeats 1200000 in
@[simp] theorem spatialPoints_join (p: (Fin n → ℝ) × (Fin n → Space)) :
    Hierarchy.spatialPoints (join p) = p.2:=funext (space_join p)
set_option maxHeartbeats 1200000 in
theorem continuous (n: ℕ): Continuous (join (n:=n)):=by
  have hp: Continuous (fun p: Space × ℝ => Y902.makePoint p.1 p.2) :=
    Y902.pointIso.continuous.comp (WithLp.homeomorphProd 2 Space ℝ).symm.continuous
  apply (PiLp.continuous_toLp 2 (fun _: Fin n => Spacetime)).comp
  apply continuous_pi
  intro i
  have hi: Continuous (fun p: (Fin n → ℝ) × (Fin n → Space) => (p.2 i,p.1 i)) :=
    ((continuous_apply i).comp continuous_snd).prodMk ((continuous_apply i).comp continuous_fst)
  exact hp.comp hi
set_option maxHeartbeats 1200000 in
theorem embedding (n: ℕ): MeasurableEmbedding (join (n:=n)):=by
  apply (continuous n).measurable.measurableEmbedding
  intro a b hab
  apply Prod.ext
  · funext i
    rw [← time_join a i, ← time_join b i,hab]
  · rw [← spatialPoints_join a, ← spatialPoints_join b,hab]
set_option maxHeartbeats 1200000 in
theorem head_tail (A: Type*) [MeasureSpace A] [SigmaFinite (volume: Measure A)] (n: ℕ) :
    MeasurePreserving (fun z: Fin (n + 1) → A => (z 0,Fin.tail z)):=by
  convert volume_preserving_piFinSuccAbove (fun _: Fin (n + 1) => A) 0 using 1
  funext z
  apply Prod.ext
  · rfl
  · funext i
    change z i.succ = z ((0: Fin (n + 1)).succAbove i)
    rw [Fin.zero_succAbove]
set_option maxHeartbeats 1200000 in
theorem regroup (A B C D: Type*) [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D] [SigmaFinite (volume: Measure A)]
    [SigmaFinite (volume: Measure B)] [SigmaFinite (volume: Measure C)]
    [SigmaFinite (volume: Measure D)] :
    MeasurePreserving (fun p: (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2))):=by
  let a: Measure A:=volume
  let b: Measure B:=volume
  let c: Measure C:=volume
  let d: Measure D:=volume
  have h₁ :=measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc b c d).symm
  have h₃ := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ :=b) (ν :=c)).prod (MeasurePreserving.id d))
  have h₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
set_option maxHeartbeats 1200000 in
theorem volume_empty: (volume: Measure (Points 0)) = Measure.dirac 0:=by
  let e: EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] Points 0 :=
    { toFun:=fun _ => 0
      invFun:=fun _ => 0
      left_inv:=fun _ => Subsingleton.elim _ _
      right_inv:=fun _ => Subsingleton.elim _ _
      map_add' :=fun _ _ => Subsingleton.elim _ _
      map_smul' :=fun _ _ => Subsingleton.elim _ _
      norm_map' :=fun x => by rw [Subsingleton.elim x 0]; exact (norm_zero).trans norm_zero.symm }
  rw [← e.measurePreserving.map_eq,volume_euclideanSpace_eq_dirac,Measure.map_dirac,map_zero]
set_option maxHeartbeats 1200000 in
theorem preserving (n: ℕ): MeasurePreserving (join (n:=n)):=by
  induction n with
  | zero =>
    refine ⟨(continuous 0).measurable,?_⟩
    change Measure.map join ((volume: Measure (Fin 0 → ℝ)).prod
      (volume: Measure (Fin 0 → Space))) = _
    rw [Measure.volume_pi_eq_dirac (0: Fin 0 → ℝ),
      Measure.volume_pi_eq_dirac (0: Fin 0 → Space),Measure.dirac_prod_dirac,
      Measure.map_dirac,volume_empty]
    exact congrArg Measure.dirac (Subsingleton.elim _ _)
  | succ n ih =>
    have hp: MeasurePreserving (fun z: ℝ × Space => Y902.makePoint z.2 z.1) :=
      Y902.aux2760.comp Measure.measurePreserving_swap
    have hs:= (head_tail ℝ n).prod (head_tail Space n)
    have hg:=regroup ℝ (Fin n → ℝ) Space (Fin n → Space)
    have H:= (Y33.prepend_preserving n).comp ((hp.prod ih).comp (hg.comp hs))
    convert H using 1
    · funext p
      ext i
      cases i using Fin.cases <;> rfl
    · rfl
set_option maxHeartbeats 1200000 in
theorem integral (f: Points n → ℂ) :
    (∫ p: (Fin n → ℝ) × (Fin n → Space),f (join p)) = ∫ q,f q :=
  (preserving n).integral_comp (embedding n) f
end
end YM.Y125
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
namespace YM.Y779
open Y75 Y886
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
  (a: Fin n → T.Tag)
set_option maxHeartbeats 1200000 in
theorem integrable (hR: T.Reconstructed) {R: ℝ} {V: Set (Fin n → ℝ)}
    (ho: IsOpen V) (hv: V ⊆ {h | StrictMono h}) {y: Fin n → ℝ} (hy: y ∈ V)
    (f: Fin n → TestFunction) {K: Set (Points n)} (hK: IsCompact K)
    (hs: K ⊆ safe T a R V) (hz: ∀ q ∉ K,Hierarchy.tensorTest f q = 0) :
    Integrable (fun q => kernel T a y q * Hierarchy.tensorTest f q):=by
  have hc: ContinuousOn (kernel T a y) K :=
    (outside T a hR ho hv).comp (f:=fun q: Points n => (y,q))
      (by fun_prop) (fun _ hq => ⟨hy,hs hq⟩)
  have hi:= (hc.mul (tensor f).continuousOn).integrableOn_compact (μ :=volume) hK
  exact hi.integrable_of_forall_notMem_eq_zero fun q hq => by simp [hz q hq]
set_option maxHeartbeats 1200000 in
theorem split (hR: T.Reconstructed) {R: ℝ} {V: Set (Fin n → ℝ)}
    (ho: IsOpen V) (hv: V ⊆ {h | StrictMono h}) {y: Fin n → ℝ} (hy: y ∈ V)
    (f: Fin n → TestFunction) {K: Set (Points n)} (hK: IsCompact K)
    (hs: K ⊆ safe T a R V) (hz: ∀ q ∉ K,Hierarchy.tensorTest f q = 0) :
    (∫ q,kernel T a y q * Hierarchy.tensorTest f q) =
      ∫ t: Fin n → ℝ, ∫ x: Fin n → Space,
        T.continuation a (fun i => (t i: ℂ) + (y i: ℂ) * Complex.I) x *
          Hierarchy.tensorTest f (Y125.join (t,x)):=by
  let H (q: Points n):=kernel T a y q * Hierarchy.tensorTest f q
  have hi: Integrable H:=integrable T a hR ho hv hy f hK hs hz
  have hp: Integrable (H ∘ Y125.join)
      ((volume: Measure (Fin n → ℝ)).prod (volume: Measure (Fin n → Space))) :=
    ((Y125.preserving n).integrable_comp_emb (Y125.embedding n)).mpr hi
  refine (Y125.integral H).symm.trans ((integral_prod _ hp).trans ?_)
  simp only [Function.comp_apply,H,kernel,Y125.time_join,
    Y125.spatialPoints_join]
end YM.Y779
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Metric
open scoped ContDiff
namespace YM.Y812
open Y771
variable {n: ℕ}
set_option maxHeartbeats 1200000 in
noncomputable def window (b: Space → ℝ) (x: Fin n → Space) (ρ: ℝ)
    (y: Fin n → Space): ℝ :=
  ∏ i,rescale b (x i) ρ (y i)
set_option maxHeartbeats 1200000 in
theorem zero {b: Space → ℝ} (hs: ∀ z,1 ≤ ‖z‖ → b z = 0)
    {ρ: ℝ} (hr: 0 < ρ) {x y: Space} (hd: ρ ≤ dist y x) :
    rescale b x ρ y = 0:=by
  have h: 1 ≤ ‖ρ⁻¹ • (y - x)‖ :=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      ← div_eq_inv_mul,one_le_div hr, ← dist_eq_norm]
    exact hd
  rw [rescale,hs _ h,mul_zero]
set_option maxHeartbeats 1200000 in
theorem law {b: Space → ℝ} (hb: ContDiff ℝ ∞ b) (hp: ∀ z,0 ≤ b z)
    (hs: ∀ z,1 ≤ ‖z‖ → b z = 0) (hi: ∫ z,b z = 1)
    (x: Fin n → Space) {ρ: ℝ} (hr: 0 < ρ) :
    Continuous (window b x ρ) ∧ (∀ y,0 ≤ window b x ρ y) ∧
      (∀ y ∉ closedBall x ρ,window b x ρ y = 0) ∧
      IsProbabilityMeasure (Y60.prob (window b x ρ)) ∧
      ∀ᵐ y ∂Y60.prob (window b x ρ),y ∈ closedBall x ρ :=by
  have hc: Continuous (window b x ρ):=by
    unfold window rescale
    apply continuous_finsetProd
    intro i _
    exact continuous_const.mul (hb.continuous.comp (by fun_prop))
  have hn (y): 0 ≤ window b x ρ y:=by
    exact Finset.prod_nonneg fun i _ => mul_nonneg (by positivity) (hp _)
  have hz (y) (hy: y ∉ closedBall x ρ): window b x ρ y = 0:=by
    rw [mem_closedBall,dist_pi_le_iff hr.le,not_forall] at hy
    obtain ⟨i,hi'⟩ :=hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero hs hr (lt_of_not_ge hi').le)
  have hmass: ∫ y,window b x ρ y = 1:=by
    refine (integral_fin_nat_prod_volume_eq_prod (E:=fun _: Fin n => Space)
      (fun i => rescale b (x i) ρ)).trans ?_
    exact Finset.prod_eq_one fun i _ => aux1851 b hi (x i) hr
  have hint: Integrable (window b x ρ):=by
    by_contra h
    exact one_ne_zero (hmass.symm.trans (integral_undef h))
  exact ⟨hc,hn,hz,Y60.probability hint hn hmass,
    Y60.ae hint hn measurableSet_closedBall hz⟩
end YM.Y812
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology
open MeasureTheory Set
namespace YM.Y42
open Y809 Y886 Y75 Y48
noncomputable section
variable {n: ℕ}
set_option maxHeartbeats 850000 in
theorem product (g: ℂ → ℝ) (b: Space → ℝ) (x: Fin n → Space) (ρ: ℝ)
    (z: Fin n → ℂ) (v: Fin n → ℝ) (f: Fin n → TestFunction)
    (hf: ∀ i q,f i q = slot g b (z i).re (v i) (x i) ρ q)
    (u: Fin n → ℝ) (y: Fin n → Space) :
    Hierarchy.tensorTest f (Y125.join (u + (fun i => (z i).re),y)) =
      (Y43.window g (Y50.join (u,v)): ℂ) *
        (Y812.window b x ρ y: ℂ):=by
  simp only [Hierarchy.tensorTest,hf,slot,Y125.time_join,
    Y125.space_join,Pi.add_apply,add_sub_cancel_right,Finset.prod_mul_distrib,
    Y43.window,Y50.join,Y812.window,Complex.ofReal_prod]
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) (a: Fin n → T.Tag)
set_option maxHeartbeats 850000 in
theorem identity (hR: T.Reconstructed) {R: ℝ} {V: Set (Fin n → ℝ)}
    (ho: IsOpen V) (hv: V ⊆ {h | StrictMono h}) {z: Fin n → ℂ} {v: Fin n → ℝ}
    (hy: (fun i => (z i).im + v i) ∈ V) {g: ℂ → ℝ} {b: Space → ℝ}
    {x: Fin n → Space} {ρ: ℝ} (hc: Continuous (Y812.window b x ρ))
    (hp: ∀ y,0 ≤ Y812.window b x ρ y)
    (f: Fin n → TestFunction) (hf: ∀ i q,f i q = slot g b (z i).re (v i) (x i) ρ q)
    {K: Set (Points n)} (hK: IsCompact K) (hs: K ⊆ safe T a R V)
    (hz: ∀ q ∉ K,Hierarchy.tensorTest f q = 0) :
    (∫ q,kernel T a (fun i => (z i).im + v i) q * Hierarchy.tensorTest f q) =
      slice g (fun w => ∫ y,T.continuation a w y
        ∂Y60.prob (Y812.window b x ρ)) z v:=by
  let H (t: Fin n → ℝ):= ∫ y: Fin n → Space,T.continuation a
    (fun i => (t i: ℂ) + (((z i).im + v i: ℝ): ℂ) * Complex.I) y *
      Hierarchy.tensorTest f (Y125.join (t,y))
  rw [Y779.split T a hR ho hv hy f hK hs hz]
  change (∫ t,H t) = _
  rw [← integral_add_right_eq_self H (fun i => (z i).re)]
  unfold slice
  apply integral_congr_ae
  filter_upwards with u
  have he: (fun i => ((u i + (z i).re: ℝ): ℂ) +
        (((z i).im + v i: ℝ): ℂ) * Complex.I) =
      z + Y50.join (u,v):=by
    funext i
    simp only [Pi.add_apply,Y50.join,Complex.ofReal_add,add_mul]
    linear_combination Complex.re_add_im (z i)
  dsimp only [H,Pi.add_apply]
  rw [he,Y60.integral hc.measurable hp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [product g b x ρ z v f hf]
  ring
end
end YM.Y42
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Metric
namespace YM.Y807
set_option maxHeartbeats 850000 in
theorem radius {n: ℕ} (R: ℝ) (x₀: Fin n → Space) (r: ℝ) :
    ∃ D: ℝ,1 ≤ D ∧ ∀ {δ ρ: ℝ} {z: Fin n → ℂ} {x: Fin n → Space}
      {g: ℂ → ℝ} {b: Space → ℝ},
      0 < ρ → (∀ w, δ ≤ ‖w‖ → g w = 0) → (∀ y,1 ≤ ‖y‖ → b y = 0) →
      (∀ i, |(z i).re| + δ < R) → closedBall x ρ ⊆ ball x₀ r →
      ∀ (v: Fin n → ℝ) (i: Fin n) (q: Spacetime),D < ‖q‖ →
        Y809.slot g b (z i).re (v i) (x i) ρ q = 0:=by
  refine ⟨max 1 (R + (r + ‖x₀‖)),le_max_left _ _, ?_⟩
  intro δ ρ z x g b hρ hg hb hz hx v i q hq
  by_cases hs: ρ ≤ dist (spatial q) (x i)
  · rw [Y809.slot,Y812.zero hb hρ hs,Complex.ofReal_zero,mul_zero]
  let y:=Function.update x i (spatial q)
  have hy: y ∈ closedBall x ρ :=by
    rw [mem_closedBall,dist_pi_le_iff hρ.le]
    intro j
    by_cases hj: j = i
    · subst j
      simpa only [y,Function.update_self] using (lt_of_not_ge hs).le
    · simpa only [y,Function.update_of_ne hj,dist_self] using hρ.le
  have hsp: ‖spatial q‖ ≤ r + ‖x₀‖ :=by
    have hy': ‖y‖ ≤ r + ‖x₀‖ :=by
      have h:=norm_add_le (y - x₀) x₀
      rw [sub_add_cancel, ← dist_eq_norm] at h
      exact h.trans (add_le_add (mem_ball.mp (hx hy)).le le_rfl)
    simpa only [y,Function.update_self] using (norm_le_pi_norm y i).trans hy'
  have ht: R < |time q| :=by
    have h:= (le_max_right _ _).trans_lt hq
    exact lt_of_add_lt_add_right (h.trans_le
      ((Y806.point_bound q).trans (add_le_add le_rfl hsp)))
  have htime: δ ≤ |time q - (z i).re| :=by
    have h:=abs_add_le (time q - (z i).re) (z i).re
    rw [sub_add_cancel] at h
    linarith [hz i]
  have hw:=Complex.abs_re_le_norm
    (((time q - (z i).re: ℝ): ℂ) + (v i: ℂ) * Complex.I)
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero] at hw
  rw [Y809.slot,hg _ (htime.trans hw),Complex.ofReal_zero,zero_mul]
end YM.Y807
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Set Metric
namespace YM.Y808
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
  (a: Fin n → T.Tag)
set_option maxHeartbeats 850000 in
theorem rebuild (q: Points n) :
    Y125.join ((fun i => time (q i)),Hierarchy.spatialPoints q) = q:=by
  ext i j
  exact congrArg (fun p: Spacetime => p j) (Y902.pointIso.apply_symm_apply (q i))
set_option maxHeartbeats 850000 in
theorem compact {R δ ρ: ℝ} {V: Set (Fin n → ℝ)}
    {z: Fin n → ℂ} {x: Fin n → Space} {g: ℂ → ℝ} {b: Space → ℝ}
    (hd: 0 < δ) (hr: 0 < ρ) (hg: ∀ w, δ ≤ ‖w‖ → g w = 0)
    (hb: ∀ y,1 ≤ ‖y‖ → b y = 0) (ht: ∀ i, |(z i).re| + δ < R)
    (hx: ∀ y ∈ closedBall x ρ,
      y ∉ Y27.bad (T.continuation a) (Y40.tube R V))
    (v: Fin n → ℝ) (f: Fin n → TestFunction)
    (hf: ∀ i q,f i q = Y809.slot g b (z i).re (v i) (x i) ρ q) :
    ∃ K: Set (Points n),IsCompact K ∧ K ⊆ Y886.safe T a R V ∧
      ∀ q ∉ K,Hierarchy.tensorTest f q = 0:=by
  let t:=fun i => (z i).re
  let K:=closedBall t δ ×ˢ closedBall x ρ
  have hk: IsCompact K:= (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine ⟨Y125.join '' K,hk.image (Y125.continuous n),?_,?_⟩
  · rintro _ ⟨p,⟨hpt,hpx⟩,rfl⟩
    constructor
    · intro i
      rw [Y125.time_join]
      have hdist:= (dist_pi_le_iff hd.le).mp (mem_closedBall.mp hpt) i
      have htri:=dist_triangle (p.1 i) (t i) 0
      rw [Real.dist_0_eq_abs,Real.dist_0_eq_abs] at htri
      exact htri.trans_lt ((add_le_add_left hdist _).trans_lt
        (by rw [add_comm]; exact ht i))
    · rw [Y125.spatialPoints_join]
      exact hx _ hpx
  · intro q hq
    by_contra hn
    have hne (i: Fin n): f i (q i) ≠ 0:=by
      intro he
      exact hn (Finset.prod_eq_zero (Finset.mem_univ i) he)
    apply hq
    refine ⟨_,⟨?_,?_⟩,rebuild q⟩
    · rw [mem_closedBall,dist_pi_le_iff hd.le]
      intro i
      by_contra! hbad
      have hw:=Complex.abs_re_le_norm
        (((time (q i) - (z i).re: ℝ): ℂ) + (v i: ℂ) * Complex.I)
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
        neg_zero,add_zero] at hw
      rw [Real.dist_eq] at hbad
      apply hne i
      rw [hf,Y809.slot,hg _ (hbad.le.trans hw),Complex.ofReal_zero,zero_mul]
    · rw [mem_closedBall,dist_pi_le_iff hr.le]
      intro i
      by_contra! hbad
      change ρ < dist (spatial (q i)) (x i) at hbad
      apply hne i
      rw [hf,Y809.slot,Y812.zero hb hr hbad.le,Complex.ofReal_zero,mul_zero]
end YM.Y808
end
section
namespace YM.Y805
set_option maxHeartbeats 850000 in
theorem growth (n m d: ℕ) {M t: ℝ} (hM: 0 < M) (ht: 0 < t) :
    ∃ B: ℝ,0 < B ∧ ∀ k: ℕ, ∀ f: Fin n → ℝ, (∀ i,0 ≤ f i) →
      (∀ i,f i ≤ M * (1 + (t * (2: ℝ)⁻¹ ^ k)⁻¹) ^ d) →
      ((m: ℝ) + 1) * (∏ i,f i) ≤ B * Y849.large k (d * n):=by
  refine ⟨((m: ℝ) + 1) * (M * (1 + t⁻¹) ^ d) ^ n,by positivity, ?_⟩
  intro k f hn hf
  have hs: 1 + (t * (2: ℝ)⁻¹ ^ k)⁻¹ ≤ (1 + t⁻¹) * 2 ^ k:=by
    rw [mul_inv,inv_pow,inv_inv,add_mul,one_mul]
    exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl
  have hi (i: Fin n): f i ≤ M * ((1 + t⁻¹) * 2 ^ k) ^ d :=
    (hf i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs d) hM.le)
  have hp:=Finset.prod_le_prod (s:=Finset.univ) (fun i _ => hn i) (fun i _ => hi i)
  refine (mul_le_mul_of_nonneg_left hp (by positivity: 0 ≤ (m: ℝ) + 1)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Y849.large,pow_mul,mul_pow]
  exact le_of_eq (by ring)
end YM.Y805
end
section
open Set Metric Complex
namespace YM.Y46
open Y40
variable {n: ℕ} {K: Set (Fin n → ℂ)} {R: ℝ} {V: Set (Fin n → ℝ)}
set_option maxHeartbeats 850000 in
theorem margin (hv: IsOpen V) (hk: IsCompact K) (hs: K ⊆ tube R V) :
    ∃ a: ℝ,0 < a ∧ (∀ z ∈ K,closedBall z (2 * a) ⊆ tube R V) ∧
      (∀ z ∈ K, ∀ v: Fin n → ℝ, ‖v‖ ≤ a → (fun i => (z i).im + v i) ∈ V) ∧
      (∀ z ∈ K, ∀ i, |(z i).re| + a < R):=by
  obtain ⟨d,hd,hsub⟩ :=hk.exists_cthickening_subset_open (tube_open hv) hs
  let a:=d / 2
  have ha: 0 < a:=half_pos hd
  have hb (z: Fin n → ℂ) (hz: z ∈ K): closedBall z (2 * a) ⊆ tube R V:=by
    rw [show 2 * a = d by unfold a; ring]
    exact (closedBall_subset_cthickening hz d).trans hsub
  have hshift (z: Fin n → ℂ) (hz: z ∈ K) (w: Fin n → ℂ) (hw: ‖w‖ ≤ a) :
      z + w ∈ tube R V:=by
    apply hb z hz
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    linarith
  refine ⟨a,ha,hb,?_,?_⟩
  · intro z hz v hnorm
    let w:=fun i => (v i: ℂ) * I
    have hw: ‖w‖ ≤ a:=by
      apply (pi_norm_le_iff_of_nonneg ha.le).mpr
      intro i
      unfold w
      rw [norm_mul,norm_I,mul_one,norm_real]
      exact (norm_le_pi_norm v i).trans hnorm
    simpa [w] using (hshift z hz w hw).2
  · intro z hz i
    let w:=fun _: Fin n => (a: ℂ)
    have hw: ‖w‖ ≤ a:=by
      apply (pi_norm_le_iff_of_nonneg ha.le).mpr
      intro j
      exact le_of_eq ((norm_real a).trans (Real.norm_of_nonneg ha.le))
    have hp:= (hshift z hz w hw).1 i
    have hm:= (hshift z hz (-w) (by rwa [norm_neg])).1 i
    simp only [Pi.add_apply,Pi.neg_apply,add_re,neg_re,w,ofReal_re,abs_lt] at hp hm
    rw [← lt_sub_iff_add_lt,abs_lt]
    constructor <;> linarith
end YM.Y46
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter
open scoped Topology
open MeasureTheory Set Metric
open scoped ContDiff
namespace YM.Y780
open Y48 Y886 Y40 Y27
open Y849
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ} (a: Fin n → T.Tag)
set_option maxHeartbeats 1200000 in
theorem estimate (hR: T.Reconstructed) {R: ℝ} {V: Set (Fin n → ℝ)}
    (ho: IsOpen V) (hv: V ⊆ {h | StrictMono h}) {m: ℕ} (hw: Windows T a R V m)
    {δ: ℝ} (hd: 0 < δ) {g: ℂ → ℝ} {b: Space → ℝ} (hg: ContDiff ℝ ∞ g)
    (hgs: ∀ w, δ ≤ ‖w‖ → g w = 0) (hb: ContDiff ℝ ∞ b)
    (hbs: ∀ y,1 ≤ ‖y‖ → b y = 0) (x₀: Fin n → Space) (r: ℝ)
    {t: ℝ} (ht: 0 < t) :
    ∃ B: ℝ,0 < B ∧ ∀ (k: ℕ) (x: Fin n → Space) (ρ: ℝ),
      ρ = t * (2: ℝ)⁻¹ ^ k →
      closedBall x ρ ⊆ ball x₀ r \ closure (bad (T.continuation a) (tube R V)) →
      Continuous (Y812.window b x ρ) →
      (∀ y,0 ≤ Y812.window b x ρ y) →
      ∀ (z: Fin n → ℂ), (∀ i, |(z i).re| + δ < R) →
      ∀ v: Fin n → ℝ, ‖v‖ ≤ δ → (fun i => (z i).im + v i) ∈ V →
        ‖slice g (fun w => ∫ y,T.continuation a w y
          ∂Y60.prob (Y812.window b x ρ)) z v‖ ≤
            B * large k ((Module.finrank ℝ Space + m) * n):=by
  obtain ⟨D,hD,hbound⟩ :=Y807.radius R x₀ r
  obtain ⟨M,hM,hf⟩ :=Y809.estimate m hd hg hgs hb hbs hD
  obtain ⟨B,hB,hcost⟩ :=Y805.growth n m (Module.finrank ℝ Space + m) hM ht
  refine ⟨B,hB,?_⟩
  intro k x ρ he hx hc hp z hz v hh hy
  have hr: 0 < ρ :=by rw [he]; positivity
  have hs:=hbound hr hgs hbs hz (fun y h => (hx h).1) v
  have hv' (i: Fin n): |v i| ≤ δ :=
    (show ‖v i‖ ≤ ‖v‖ from norm_le_pi_norm v i).trans hh
  choose f hf' hsize using fun i => hf (z i).re (v i) (x i) ρ hr (hv' i) (hs i)
  have hgood: ∀ y ∈ closedBall x ρ,y ∉ bad (T.continuation a) (tube R V) :=
    fun _ h h' => (hx h).2 (subset_closure h')
  obtain ⟨K,hK,hsub,hzero⟩ :=Y808.compact T a hd hr hgs hbs hz hgood v f hf'
  rw [← Y42.identity T a hR ho hv hy hc hp f hf' hK hsub hzero]
  refine (hw f K hK hsub hzero _ hy).trans (hcost k _
    (fun i => (Y839.size_pos m (f i)).le) ?_)
  intro i
  rw [← he]
  exact hsize i
end
end YM.Y780
end
section
namespace YM.Y104
open Y833 Metric Set
variable {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
set_option maxHeartbeats 1200000 in
theorem inner {r: ℝ} (hr: 0 < r) :
    ∃ t: ℝ,0 < t ∧ ∀ u: B X, ∃ v: X, ∀ w ∈ closedBall v t,
      ‖w‖ ≤ 2 ∧ dist w u.val < r:=by
  let t:=min 1 (r / 4)
  have ht: 0 < t:=by unfold t; positivity
  have ht₁: t ≤ 1:=min_le_left _ _
  have ht₂: t ≤ r / 4:=min_le_right _ _
  refine ⟨t,ht,?_⟩
  intro u
  have hu: ‖u.val‖ ≤ 2:=mem_closedBall_zero_iff.mp u.property
  let v:= (1 - t) • u.val
  have hv: ‖v‖ ≤ (1 - t) * 2:=by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht₁)]
    exact mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht₁)
  have hvu: dist v u.val ≤ t * 2:=by
    unfold v
    rw [dist_eq_norm,sub_smul,one_smul,sub_right_comm,sub_self,zero_sub,
      norm_neg,norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left hu ht.le
  refine ⟨v,?_⟩
  intro w hw
  have hwv: dist w v ≤ t:=hw
  constructor
  · rw [← dist_zero_right]
    have hv': dist v 0 ≤ (1 - t) * 2:=by rwa [dist_zero_right]
    exact (dist_triangle w v 0).trans (by linarith)
  · exact (dist_triangle w v u.val).trans_lt (by linarith)
set_option maxHeartbeats 1200000 in
theorem physical {r: ℝ} (hr: 0 < r) :
    ∃ t: ℝ,0 < t ∧ ∀ (u: B X) (x: X) (ε: ℝ),0 < ε →
      ∃ v: X, ∀ y ∈ closedBall v (t * ε),
        ∃ w: B X,dist w u < r ∧ y = x + ε • w.val:=by
  obtain ⟨t,ht,hinner⟩ :=inner (X:=X) hr
  refine ⟨t,ht,?_⟩
  intro u x ε he
  obtain ⟨v,hv⟩ :=hinner u
  refine ⟨x + ε • v,?_⟩
  intro y hy
  let w:= ε⁻¹ • (y - x)
  have heq: ε • w = y - x:=smul_inv_smul₀ he.ne' _
  have hw: w ∈ closedBall v t:=by
    apply mem_closedBall.mpr
    apply (mul_le_mul_iff_right₀ he).mp
    calc
      ε * dist w v = ‖ε • (w - v)‖ :=by
        rw [norm_smul,Real.norm_of_nonneg he.le,dist_eq_norm]
      _ = dist y (x + ε • v):=by rw [smul_sub,heq,dist_eq_norm,sub_add_eq_sub_sub]
      _ ≤ t * ε :=hy
      _ = ε * t:=mul_comm _ _
  obtain ⟨hw₂,hwu⟩ :=hv w hw
  refine ⟨⟨w,mem_closedBall_zero_iff.mpr hw₂⟩,hwu,?_⟩
  change y = x + ε • w
  rw [heq,add_sub_cancel]
set_option maxHeartbeats 1200000 in
theorem patch {r: ℝ} (hr: 0 < r) (x₀: X) :
    ∃ s c: ℝ,0 < s ∧ 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ ball x₀ s,
      ∀ ε: ℝ,0 < ε → ε ≤ c → ∀ u: B X,x + ε • u.val ∈ ball x₀ r:=by
  refine ⟨r / 2,min 1 (r / 4),half_pos hr,by positivity,min_le_left _ _,?_⟩
  intro x hx ε he hec u
  have hu: ‖u.val‖ ≤ 2:=mem_closedBall_zero_iff.mp u.property
  have hstep: dist (x + ε • u.val) x ≤ ε * 2:=by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left hu he.le
  have hε: ε ≤ r / 4:=hec.trans (min_le_right _ _)
  have hdist: dist x x₀ < r / 2:=hx
  exact (dist_triangle _ x x₀).trans_lt (by linarith)
end YM.Y104
end
section
open MeasureTheory Set Metric
namespace YM.Y28
open Y40 Y27 Y849 Y833
noncomputable section
variable {n: ℕ} {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
set_option maxHeartbeats 700000 in
def Averages (F: (Fin n → ℂ) → X → ℂ) (D: Set (Fin n → ℂ)): Prop :=
  ∀ K ⊆ D,IsCompact K → ∀ (x₀: X) (r: ℝ),0 < r →
    ∃ N: ℕ, ∀ t: ℝ,0 < t → ∃ C: ℝ,0 < C ∧
      ∀ (k: ℕ) (v: X),closedBall v (t * (2: ℝ)⁻¹ ^ k) ⊆
          ball x₀ r \ closure (bad F D) →
        ∃ μ: Measure X,IsProbabilityMeasure μ ∧
          (∀ᵐ y ∂μ,y ∈ closedBall v (t * (2: ℝ)⁻¹ ^ k)) ∧
          ∀ z ∈ K, ‖∫ y,F z y ∂μ‖ ≤ C * large k N
variable {F: (Fin n → ℂ) → X → ℂ} {D K: Set (Fin n → ℂ)} {x₀: X} {r: ℝ}
set_option maxHeartbeats 700000 in
theorem select (hK: K ⊆ D) (hc: IsCompact K) (hr: 0 < r)
    (ha: Averages F D) {j: ℕ}
    (hj: ball x₀ r ∩ closure (bad F D) ⊆ level F D j)
    (hg: ∀ z ∈ D, ∀ y ∉ bad F D,ContinuousAt (Function.uncurry F) (z,y))
    (hf: ∀ y,ContinuousOn (fun z => F z y) D) :
    ∃ N: ℕ, ∀ t: ℝ,0 < t → ∃ C: ℝ,0 < C ∧
      ∀ (k: ℕ) (v: X),closedBall v (t * (2: ℝ)⁻¹ ^ k) ⊆ ball x₀ r →
        ∃ (μ: Measure X) (S: Set X),IsProbabilityMeasure μ ∧
          IsCompact S ∧ S ⊆ closedBall v (t * (2: ℝ)⁻¹ ^ k) ∧
          (∀ᵐ y ∂μ,y ∈ S) ∧ ContinuousOn (Function.uncurry F) (D ×ˢ S) ∧
          ∀ z ∈ K, ‖∫ y,F z y ∂μ‖ ≤ C * large k N:=by
  obtain ⟨N,hN⟩ :=ha K hK hc x₀ r hr
  refine ⟨N,fun t ht => ?_⟩
  obtain ⟨C,hC,hball⟩ :=hN t ht
  refine ⟨max C j,hC.trans_le (le_max_left _ _),fun k v hv => ?_⟩
  let S:=closedBall v (t * (2: ℝ)⁻¹ ^ k)
  have hl: 1 ≤ large k N:=one_le_pow₀ (by norm_num)
  by_cases hh: (S ∩ closure (bad F D)).Nonempty
  · obtain ⟨y,hy,hbad⟩ :=hh
    refine ⟨Measure.dirac y,{y},inferInstance,isCompact_singleton,singleton_subset_iff.mpr hy,
      by simp,?_,?_⟩
    · apply ((hf y).comp continuous_fst.continuousOn (fun _ h => h.1)).congr
      intro p hp
      exact congrArg (F p.1) (show p.2 = y from hp.2)
    · intro z hz
      rw [integral_dirac]
      exact (hj ⟨hv hy,hbad⟩ z (hK hz)).trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right (hC.le.trans (le_max_left _ _)) hl))
  · have hs: S ⊆ ball x₀ r \ closure (bad F D) :=
      fun y hy => ⟨hv hy,fun he => hh ⟨y,hy,he⟩⟩
    obtain ⟨μ,hμ,hm,hb⟩ :=hball k v hs
    refine ⟨μ,S,hμ,isCompact_closedBall _ _,Subset.rfl,hm,?_,?_⟩
    · rintro ⟨z,y⟩ ⟨hz,hy⟩
      exact (hg z hz y (fun h => (hs hy).2 (subset_closure h))).continuousWithinAt
    · intro z hz
      exact (hb z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hl))
end
end YM.Y28
end
section
open MeasureTheory Set
namespace YM.Y39
open Y40
variable {n: ℕ} {X: Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ: Measure X} [IsProbabilityMeasure μ] {S: Set X} {D: Set (Fin n → ℂ)}
  {F: (Fin n → ℂ) → X → ℂ}
set_option maxHeartbeats 700000 in
theorem integrable (hk: IsCompact S) (hm: ∀ᵐ x ∂μ,x ∈ S)
    (hc: ContinuousOn (Function.uncurry F) (D ×ˢ S)) {z: Fin n → ℂ} (hz: z ∈ D) :
    Integrable (F z) μ :=by
  apply Y94.integrable hk hm
  exact hc.comp (f:=fun x: X => (z,x)) (by fun_prop) (fun _ hx => ⟨hz,hx⟩)
set_option maxHeartbeats 700000 in
theorem analytic (hk: IsCompact S) (hm: ∀ᵐ x ∂μ,x ∈ S) (ho: IsOpen D)
    (hc: ContinuousOn (Function.uncurry F) (D ×ˢ S))
    (ha: ∀ x,DifferentiableOn ℂ (fun z => F z x) D)
    {z: Fin n → ℂ} {L η: ℝ}
    (hr: ∀ w ∈ Y776.box L η,ray z w ∈ D) :
    DifferentiableOn ℂ (fun w => ∫ x,F (ray z w) x ∂μ) (Y776.box L η):=by
  have hU: IsOpen (ray z ⁻¹' D):=ho.preimage (ray_diff z).continuous
  refine (Y94.analytic (F:=fun w => F (ray z w)) hk hm hU ?_ ?_).mono
    (fun w hw => hr w hw)
  · exact hc.comp (f:=fun p: ℂ × X => (ray z p.1,p.2))
      (((ray_diff z).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨hp.1,hp.2⟩)
  · intro x
    exact (ha x).comp (ray_diff z).differentiableOn (fun _ hw => hw)
end YM.Y39
end
section
open Set Metric
namespace YM.Y102
variable {X: Type*} [MetricSpace X] [CompactSpace X]
set_option maxHeartbeats 700000 in
def Near (x: X) (r: ℝ) (l: C(X, ℂ) →L[ℂ] ℂ): Prop :=
  ∀ (f: C(X, ℂ)) (c: ℂ) (b: ℝ),0 ≤ b →
    (∀ y ∈ ball x r, ‖f y - c‖ ≤ b) → ‖l f - c‖ ≤ b
set_option maxHeartbeats 700000 in
theorem close (P: Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ P]
    {ι: Type*} [Fintype ι] (x: ι → X) (E: P ≃L[ℂ] (ι → ℂ))
    (he: ∀ p: P, ∀ i,E p i = p.val (x i)) {δ: ℝ} (hd: 0 < δ) :
    ∃ r: ℝ,0 < r ∧ ∀ l: ι → C(X, ℂ) →L[ℂ] ℂ, (∀ i,Near (x i) r (l i)) →
      ∃ G: P →L[ℂ] (ι → ℂ), ‖G - E.toContinuousLinearMap‖ < δ ∧
        ∀ p i,G p i = l i p.val:=by
  have: ProperSpace P:=FiniteDimensional.proper ℂ P
  let ev: P × X → ℂ :=fun a => a.1.val a.2
  have heval: Continuous ev :=
    (P.subtypeL.continuous.comp continuous_fst).eval continuous_snd
  have hk: IsCompact (closedBall (0: P) 1 ×ˢ (univ: Set X)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨r,hr,hu⟩ :=Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous heval.continuousOn) (δ / 2) (half_pos hd)
  refine ⟨r,hr,?_⟩
  intro l hl
  let G:=ContinuousLinearMap.pi fun i => (l i).comp P.subtypeL
  refine ⟨G,?_,fun _ _ => rfl⟩
  apply lt_of_le_of_lt _ (half_lt_self hd)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hd).le
  intro p hp
  apply (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr
  intro i
  change ‖l i p.val - E p i‖ ≤ δ / 2
  rw [he p i]
  apply hl i _ _ _ (half_pos hd).le
  intro y hy
  have hp': p ∈ closedBall (0: P) 1:=by simpa only [mem_closedBall,dist_zero_right] using hp.le
  have hdist: dist (p,y) (p,x i) < r:=by rwa [dist_prod_same_left]
  have h:=hu (p,y) ⟨hp',mem_univ _⟩ (p,x i) ⟨hp',mem_univ _⟩ hdist
  rw [dist_eq_norm] at h
  exact h.le
end YM.Y102
end
section
open MeasureTheory Metric
namespace YM.Y105
noncomputable section
variable {X: Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ: Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 700000 in
def average: C(X, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' (μ := μ) (E:= ℂ) ℂ).comp (ContinuousMap.toLp 1 μ ℂ)
set_option maxHeartbeats 700000 in
theorem average_apply (p: C(X, ℂ)): average μ p = ∫ y,p y ∂μ :=by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ p) = _
  rw [← L1.integral_eq' ℂ,L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ p)
set_option maxHeartbeats 700000 in
theorem error {x: X} {r: ℝ} (h: ∀ᵐ y ∂μ,y ∈ ball x r)
    (f: X → ℂ) (p: C(X, ℂ)) (b: ℝ) (hf: Integrable f μ)
    (hb: ∀ y ∈ ball x r, ‖f y - p y‖ ≤ b) :
    ‖(∫ y,f y ∂μ) - average μ p‖ ≤ b:=by
  have hp: Integrable p μ :=memLp_one_iff_integrable.mp (p.memLp μ ℂ)
  rw [average_apply, ← integral_sub hf hp]
  have hle: ∀ᵐ y ∂μ, ‖f y - p y‖ ≤ b:=h.mono hb
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hle
set_option maxHeartbeats 700000 in
theorem near {x: X} {r: ℝ} (h: ∀ᵐ y ∂μ,y ∈ ball x r) :
    Y102.Near x r (average μ):=by
  intro f c b _ hb
  have hf: Integrable f μ :=memLp_one_iff_integrable.mp (f.memLp μ ℂ)
  have he:=error μ h f (ContinuousMap.const X c) b hf hb
  simpa only [average_apply,ContinuousMap.const_apply,integral_const,probReal_univ,
    one_smul] using he
end
end YM.Y105
end
section
open MeasureTheory Metric Set
namespace YM.Y134
open Y833
variable {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
set_option maxHeartbeats 700000 in
theorem push (μ: Measure X) [IsProbabilityMeasure μ] (x: X) {ε r: ℝ}
    (he: 0 < ε) (u: B X)
    (h: ∀ᵐ y ∂μ, ∃ v: B X,dist v u < r ∧ y = x + ε • v.val) :
    ∃ l: C(B X, ℂ) →L[ℂ] ℂ,Y102.Near u r l ∧
      ∀ (f: X → ℂ),Integrable f μ → ∀ (p: C(B X, ℂ)) (b: ℝ),
        (∀ v: B X, ‖f (x + ε • v.val) - p v‖ ≤ b) →
        ‖(∫ y,f y ∂μ) - l p‖ ≤ b:=by
  let K:=closedBall (0: X) 2
  let a (y: X):= ε⁻¹ • (y - x)
  have ha: Measurable a:= (show Continuous a by unfold a; fun_prop).measurable
  have hk (z: X): K.indicator id z ∈ K:=by
    by_cases hz: z ∈ K
    · rwa [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      exact mem_closedBall_self (by norm_num)
  let g: X → B X:=fun y => ⟨K.indicator id (a y),hk (a y)⟩
  have hg: Measurable g :=
    ((measurable_id.indicator measurableSet_closedBall).comp ha).subtype_mk
  have hinv (v: B X): g (x + ε • v.val) = v:=by
    apply Subtype.ext
    change K.indicator id (ε⁻¹ • (x + ε • v.val - x)) = v.val
    rw [add_sub_cancel_left,inv_smul_smul₀ he.ne',indicator_of_mem v.property]
    rfl
  have: IsProbabilityMeasure (μ.map g):=Measure.isProbabilityMeasure_map hg.aemeasurable
  have hball: ∀ᵐ v ∂μ.map g,v ∈ ball u r:=by
    apply (ae_map_iff hg.aemeasurable measurableSet_ball).mpr
    filter_upwards [h] with y hy
    obtain ⟨v,hv,rfl⟩ :=hy
    rw [hinv]
    exact hv
  refine ⟨Y105.average (μ.map g),Y105.near _ hball, ?_⟩
  intro f hf p b hb
  have hp: Integrable p (μ.map g):=memLp_one_iff_integrable.mp (p.memLp _ ℂ)
  have hpg: Integrable (fun y => p (g y)) μ :=hp.comp_measurable hg
  rw [Y105.average_apply,integral_map hg.aemeasurable hp.aestronglyMeasurable,
    ← integral_sub hf hpg]
  have hle: ∀ᵐ y ∂μ, ‖f y - p (g y)‖ ≤ b:=by
    filter_upwards [h] with y hy
    obtain ⟨v,_,rfl⟩ :=hy
    rw [hinv]
    exact hb v
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hle
end YM.Y134
end
section
namespace YM.Y103
variable {X: Type*} [TopologicalSpace X] [CompactSpace X]
set_option maxHeartbeats 700000 in
theorem nodes (P: Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ P] :
    ∃ (x: Fin (Module.finrank ℂ P) → X)
      (E: P ≃L[ℂ] (Fin (Module.finrank ℂ P) → ℂ)),
      ∀ p: P, ∀ i,E p i = p.val (x i):=by
  let ev: X → Module.Dual ℂ P:=fun x =>
    { toFun:=fun p => p.val x
      map_add' :=fun _ _ => rfl
      map_smul' :=fun _ _ => rfl }
  have hsp: Submodule.span ℂ (Set.range ev) = ⊤ :=by
    apply Submodule.span_eq_top_of_ne_zero
    intro p hp
    have hw: ∃ x,p.val x ≠ 0:=by
      by_contra! h
      exact hp (Subtype.ext (ContinuousMap.ext h))
    obtain ⟨x,hx⟩ :=hw
    exact ⟨ev x, ⟨x,rfl⟩,hx⟩
  have hb:=Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range ev)
  have hn: Module.finrank ℂ (Submodule.span ℂ (Set.range ev)) = Module.finrank ℂ P:=by
    rw [hsp,finrank_top,Subspace.dual_finrank_eq]
  rw [hn,hsp] at hb
  obtain ⟨φ,hφ,hspan,hli⟩ :=hb
  choose x hx using hφ
  let b:=Module.Basis.mk hli hspan.ge
  let E:= ((Module.evalEquiv ℂ P).trans b.dualBasis.equivFun).toContinuousLinearEquiv
  refine ⟨x,E, ?_⟩
  intro p i
  change b.dualBasis.equivFun (Module.evalEquiv ℂ P p) i = _
  rw [Module.Basis.dualBasis_equivFun,Module.evalEquiv_apply,Module.Dual.eval_apply]
  have hi: b i = ev (x i):= (Module.Basis.mk_apply hli hspan.ge i).trans (hx i).symm
  rw [hi]
  rfl
end YM.Y103
end
section
open Filter
open scoped Topology
namespace YM.Y106
variable {P: Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [FiniteDimensional ℂ P] {ι: Type*} [Fintype ι]
set_option maxHeartbeats 700000 in
theorem stable (E: P ≃L[ℂ] (ι → ℂ)) (f: P →L[ℂ] ℂ) :
    ∃ δ B: ℝ,0 < δ ∧ 0 < B ∧ ∀ G: P →L[ℂ] (ι → ℂ),
      ‖G - E.toContinuousLinearMap‖ < δ →
      ∃ w: ι → ℂ, (∀ i, ‖w i‖ ≤ B) ∧ ∀ p: P, ∑ i,w i * G p i = f p:=by
  classical
  have: CompleteSpace P:=FiniteDimensional.complete ℂ P
  let A (G: P →L[ℂ] (ι → ℂ)):=f.comp G.inverse
  have hA: ContinuousAt A E.toContinuousLinearMap :=
    continuousAt_const.clm_comp (contDiffAt_map_inverse (n:=1) E).continuousAt
  let B:= ‖A E.toContinuousLinearMap‖ + 1
  have hb: ∀ᶠ G in 𝓝 E.toContinuousLinearMap, ‖A G‖ < B :=
    hA.norm.eventually (eventually_lt_nhds (lt_add_one _))
  have hi: ∀ᶠ G in 𝓝 E.toContinuousLinearMap,G.IsInvertible:=E.nhds
  obtain ⟨δ,hδ,hsub⟩ :=Metric.mem_nhds_iff.mp (hi.and hb)
  refine ⟨δ,B,hδ,by unfold B; positivity,?_⟩
  intro G hG
  obtain ⟨hinv,hbound⟩ :=hsub (show G ∈ Metric.ball E.toContinuousLinearMap δ by
    rwa [Metric.mem_ball,dist_eq_norm])
  refine ⟨fun i => A G (Pi.single i 1),?_,?_⟩
  · intro i
    apply ((A G).le_opNorm (Pi.single i 1)).trans
    simpa only [Pi.norm_single,norm_one,mul_one] using
      (show ‖A G‖ * 1 ≤ B by simpa only [mul_one] using hbound.le)
  · intro p
    have he: ∑ i: ι,G p i • (Pi.single i (1: ℂ): ι → ℂ) = G p:=by
      ext j
      simp [Pi.single_apply,mul_ite]
    calc
      _ = A G (∑ i: ι,G p i • (Pi.single i (1: ℂ): ι → ℂ)):=by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = A G (G p):=congrArg (A G) he
      _ = f p:=congrArg f (hinv.inverse_apply_eq.mpr rfl)
end YM.Y106
end
section
namespace YM.Y107
variable {X: Type*} [MetricSpace X] [CompactSpace X]
set_option maxHeartbeats 700000 in
theorem weights (P: Submodule ℂ C(X, ℂ)) [FiniteDimensional ℂ P] (x: X) :
    ∃ (n: ℕ) (u: Fin n → X) (r B: ℝ),0 < r ∧ 0 < B ∧
      ∀ l: Fin n → C(X, ℂ) →L[ℂ] ℂ, (∀ i,Y102.Near (u i) r (l i)) →
        ∃ w: Fin n → ℂ, (∀ i, ‖w i‖ ≤ B) ∧
          ∀ p: P, ∑ i,w i * l i p.val = p.val x:=by
  obtain ⟨u,E,hE⟩ :=Y103.nodes P
  let f: P →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).comp P.subtypeL
  obtain ⟨δ,B,hδ,hB,hstable⟩ :=Y106.stable E f
  obtain ⟨r,hr,hclose⟩ :=Y102.close P u E hE hδ
  refine ⟨Module.finrank ℂ P,u,r,B,hr,hB, ?_⟩
  intro l hl
  obtain ⟨G,hG,hg⟩ :=hclose l hl
  obtain ⟨w,hw,hp⟩ :=hstable G hG
  refine ⟨w,hw, ?_⟩
  intro p
  have hf: f p = p.val x:=rfl
  simpa only [hg,hf] using hp p
set_option maxHeartbeats 700000 in
theorem bound {n: ℕ} {w a: Fin n → ℂ} {B M: ℝ} (hB: 0 < B)
    (hw: ∀ i, ‖w i‖ ≤ B) (ha: ∀ i, ‖a i‖ ≤ M) :
    ‖∑ i,w i * a i‖ ≤ (n: ℝ) * B * M:=by
  calc
    _ ≤ ∑ _i: Fin n,B * M:=by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hw i) (ha i) (norm_nonneg _) hB.le
    _ = _:=by simp [mul_assoc]
set_option maxHeartbeats 700000 in
theorem error {n: ℕ} {w a b: Fin n → ℂ} {B ε: ℝ} (hB: 0 < B) (he: 0 ≤ ε)
    (hw: ∀ i, ‖w i‖ ≤ B) (ha: ∀ i, ‖a i - b i‖ ≤ ε) {c t: ℂ}
    (hc: ∑ i,w i * b i = c) (ht: ‖t - c‖ ≤ ε) :
    ‖(∑ i,w i * a i) - t‖ ≤ ((n: ℝ) * B + 1) * ε :=by
  have h:=bound (a:=fun i => a i - b i) hB hw ha
  simp only [mul_sub,Finset.sum_sub_distrib,hc] at h
  have hh:=norm_sub_le ((∑ i,w i * a i) - c) (t - c)
  rw [sub_sub_sub_cancel_right] at hh
  calc
    _ ≤ (n: ℝ) * B * ε + |ε| :=hh.trans (add_le_add h (ht.trans (le_abs_self ε)))
    _ = _:=by rw [abs_of_nonneg he,add_mul,one_mul]
end YM.Y107
end
section
open Set Metric
namespace YM.Y781
open Y40 Y776 Y849 Y833 Y102
noncomputable section
variable {n: ℕ} {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
set_option maxHeartbeats 1000000 in
def Samples (F: (Fin n → ℂ) → X → ℂ) (Q: Set X) (K: Set (Fin n → ℂ))
    (L η: ℝ): Prop :=
  ∃ N: ℕ, ∀ r: ℝ,0 < r → ∃ C: ℝ,0 < C ∧
    ∀ k: ℕ, ∀ x ∈ Q, ∃ ε: ℝ,0 < ε ∧ ε ≤ (2: ℝ)⁻¹ ^ k ∧
      ∀ u: B X, ∃ (l: C(B X, ℂ) →L[ℂ] ℂ) (H: (Fin n → ℂ) → ℂ),
        Near u r l ∧
        (∀ z ∈ K,DifferentiableOn ℂ (fun w => H (ray z w)) (box L η)) ∧
        (∀ z ∈ K, ∀ w ∈ box L η, ‖H (ray z w)‖ ≤ C * large k N) ∧
        (∀ z ∈ K, ∀ w ∈ box L η,w.re = 0 →
          ∀ (p: C(B X, ℂ)) (b: ℝ),0 ≤ b →
            (∀ v: B X, ‖F (ray z w) (x + ε • v.val) - p v‖ ≤ b) →
              ‖H (ray z w) - l p‖ ≤ b)
set_option maxHeartbeats 1000000 in
def Taylor (F: (Fin n → ℂ) → X → ℂ) (Q: Set X) (K: Set (Fin n → ℂ))
    (L η: ℝ): Prop :=
  ∀ d: ℕ, ∃ M: ℝ,0 < M ∧ ∀ k: ℕ, ∀ ε: ℝ,0 < ε → ε ≤ (2: ℝ)⁻¹ ^ k →
    ∀ z ∈ K, ∀ w ∈ box L η,w.re = 0 → ∀ x ∈ Q, ∃ p: space X d,
      ∀ v: B X, ‖F (ray z w) (x + ε • v.val) - p.val v‖ ≤ M * small k d
variable {F: (Fin n → ℂ) → X → ℂ} {Q: Set X} {K: Set (Fin n → ℂ)} {L η: ℝ}
set_option maxHeartbeats 1000000 in
theorem grid (hs: Samples F Q K L η) (ht: Taylor F Q K L η) :
    Y80.Grid F Q K L η :=by
  classical
  obtain ⟨N,hN⟩ :=hs
  refine ⟨N,fun d => ?_⟩
  let o: B X:= ⟨0,mem_closedBall_self (by norm_num)⟩
  obtain ⟨j,u,r,B₀,hr,hB,hw⟩ :=Y107.weights (space X d) o
  obtain ⟨M,hM,herr⟩ :=ht d
  obtain ⟨C₀,hC₀,hsamp⟩ :=hN r hr
  let C:=max (j * B₀ * C₀) ((j * B₀ + 1) * M)
  have hC: 0 < C:=lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have one (k: ℕ) (x: X) (hx: x ∈ Q) :
      ∃ A: (Fin n → ℂ) → ℂ,
        (∀ z ∈ K,DifferentiableOn ℂ (fun w => A (ray z w)) (box L η)) ∧
        (∀ z ∈ K, ∀ w ∈ box L η, ‖A (ray z w)‖ ≤ C * large k N) ∧
        (∀ z ∈ K, ∀ w ∈ box L η,w.re = 0 →
          ‖A (ray z w) - F (ray z w) x‖ ≤ C * small k d):=by
    obtain ⟨ε,he,he',ha⟩ :=hsamp k x hx
    choose l H hl hd hb hp using fun i => ha (u i)
    obtain ⟨a,hbnd,hex⟩ :=hw l hl
    refine ⟨fun z => ∑ i,a i * H i z,?_,?_,?_⟩
    · intro z hz
      exact DifferentiableOn.fun_sum fun i _ => (hd i z hz).const_mul _
    · intro z hz w hw'
      refine (Y107.bound (a:=fun i => H i (ray z w)) hB hbnd
        (fun i => hb i z hz w hw')).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold large; positivity)
    · intro z hz w hw' hw0
      obtain ⟨p,hp'⟩ :=herr k ε he he' z hz w hw' hw0 x hx
      have hε: 0 ≤ M * small k d:=by unfold small; positivity
      have heq: ‖F (ray z w) x - p.val o‖ ≤ M * small k d:=by
        simpa only [o,smul_zero,add_zero] using hp' o
      refine (Y107.error (a:=fun i => H i (ray z w))
        (b:=fun i => l i p.val) hB hε hbnd
        (fun i => hp i z hz w hw' hw0 p.val _ hε hp') (hex p) heq).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold small; positivity)
  choose! A hA hB' hC' using one
  exact ⟨fun k z x => A k x z,C,hC,hA,hB',hC'⟩
end
end YM.Y781
end
section
open Set Metric
open scoped ContDiff
namespace YM.Y832
open Y40 Y776 Y781
noncomputable section
variable {n: ℕ} {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
set_option maxHeartbeats 650000 in
theorem edge {F: (Fin n → ℂ) → X → ℂ} {K: Set (Fin n → ℂ)}
    {R L η: ℝ} {V: Set (Fin n → ℝ)} (hv: IsOpen V)
    (hf: ContDiffOn ℝ ∞ (fun p: (Fin n → ℝ) × X =>
        F (fun i => (p.1 i: ℂ) * Complex.I) p.2) (V ×ˢ univ))
    (hk: IsCompact K) (hr: ∀ z ∈ K, ∀ w ∈ box L η,ray z w ∈ tube R V)
    (x₀: X) (s: ℝ): Taylor F (ball x₀ s) K L η :=by
  let g (p: (Fin n → ℂ) × ℂ):=fun i => (ray p.1 p.2 i).im
  have hc: Continuous g:=continuous_pi fun i =>
    Complex.continuous_im.comp ((continuous_apply i).comp ray_cont)
  have hb: IsCompact (box L η):=isCompact_Icc.reProdIm isCompact_Icc
  have hs: g '' (K ×ˢ box L η) ⊆ V:=by
    rintro _ ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
    exact (hr z hz w hw).2
  let f (t: Fin n → ℝ):=F (fun i => (t i: ℂ) * Complex.I)
  intro d
  obtain ⟨M,hM,hm⟩ :=Y834.uniform (F:=f) ((hk.prod hb).image hc)
    hs hv hf x₀ s d
  refine ⟨M,hM,fun k ε he he' z hz w hw hw0 x hx => ?_⟩
  rw [ray_left z hw0]
  exact hm k ε he he' (g (z,w)) ⟨(z,w),⟨hz,hw⟩,rfl⟩ x hx
end
end YM.Y832
end
section
open MeasureTheory Set Metric
open scoped ContDiff
namespace YM.Y26
open Y40 Y27 Y776 Y781 Y28
open Y833 Y80
noncomputable section
variable {n: ℕ} {X: Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {F: (Fin n → ℂ) → X → ℂ} {D K: Set (Fin n → ℂ)} {x₀: X}
  {r s c L η: ℝ}
set_option maxHeartbeats 1100000 in
theorem samples (ho: IsOpen D) (hf: ∀ y,DifferentiableOn ℂ (fun z => F z y) D)
    (hg: ∀ z ∈ D, ∀ y ∉ bad F D,ContinuousAt (Function.uncurry F) (z,y))
    (ha: Averages F D) (hr: 0 < r) {j: ℕ}
    (hj: ball x₀ r ∩ closure (bad F D) ⊆ level F D j)
    (hc: 0 < c) (hc': c ≤ 1) (hp: ∀ x ∈ ball x₀ s, ∀ ε: ℝ,0 < ε → ε ≤ c →
      ∀ u: B X,x + ε • u.val ∈ ball x₀ r)
    (hK: IsCompact K) (hrect: ∀ z ∈ K, ∀ w ∈ box L η,ray z w ∈ D) :
    Samples F (ball x₀ s) K L η :=by
  let A:= (fun p: (Fin n → ℂ) × ℂ => ray p.1 p.2) '' (K ×ˢ box L η)
  have hb: IsCompact (box L η):=isCompact_Icc.reProdIm isCompact_Icc
  have hA: IsCompact A:= (hK.prod hb).image ray_cont
  have hs: A ⊆ D:=by
    rintro _ ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
    exact hrect z hz w hw
  obtain ⟨N,hN⟩ :=Y28.select hs hA hr ha hj hg
    (fun y => (hf y).continuousOn)
  refine ⟨N,fun δ hδ => ?_⟩
  obtain ⟨t,ht,hv⟩ :=Y104.physical (X:=X) hδ
  obtain ⟨C,hC,hsel⟩ :=hN (t * c) (mul_pos ht hc)
  refine ⟨C,hC,fun k x hx => ?_⟩
  let ε :=c * (2: ℝ)⁻¹ ^ k
  have he: 0 < ε :=by unfold ε; positivity
  have hec: ε ≤ c:=mul_le_of_le_one_right hc.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨ε,he,mul_le_of_le_one_left (by positivity) hc',fun u => ?_⟩
  obtain ⟨v,hv'⟩ :=hv u x ε he
  have hsub: closedBall v (t * ε) ⊆ ball x₀ r:=by
    intro y hy
    obtain ⟨p,_,rfl⟩ :=hv' y hy
    exact hp x hx ε he hec p
  have hsel' :=hsel k v
  rw [mul_assoc] at hsel'
  obtain ⟨μ,S,hμ,hS,hSv,hm,hcont,hbound⟩ :=hsel' hsub
  obtain ⟨l,hl,hl'⟩ :=Y134.push μ x he u (hm.mono fun y hy => hv' y (hSv hy))
  refine ⟨l,fun z => ∫ y,F z y ∂μ,hl,fun z hz => ?_,fun z hz w hw => ?_,
    fun z hz w hw _ p b _ he' => ?_⟩
  · exact Y39.analytic hS hm ho hcont hf (hrect z hz)
  · exact hbound _ ⟨(z,w),⟨hz,hw⟩,rfl⟩
  · exact hl' _ (Y39.integrable hS hm hcont (hrect z hz w hw)) p b he'
set_option maxHeartbeats 1100000 in
theorem patches {R: ℝ} {V: Set (Fin n → ℝ)} (hv: IsOpen V)
    (hf: ∀ y,DifferentiableOn ℂ (fun z => F z y) (tube R V))
    (hi: ContinuousOn (Function.uncurry F) (Y45.axis (tube R V) ×ˢ univ))
    (hs: ContDiffOn ℝ ∞ (fun p: (Fin n → ℝ) × X =>
        F (fun i => (p.1 i: ℂ) * Complex.I) p.2) (V ×ˢ univ))
    (ha: Averages F (tube R V)): Patches F (tube R V):=by
  intro x r j _ hr hj
  obtain ⟨s,c,hpos,hc,hc',hp⟩ :=Y104.patch hr x
  refine ⟨s,hpos,fun K _ hk L η _ _ hrect => ?_⟩
  exact grid (samples (tube_open hv) hf
    (fun _ hz _ hy => Y44.outside hv hf hi hz hy)
    ha hr hj hc hc' hp hk hrect) (Y832.edge hv hs hk hrect x s)
end
end YM.Y26
end
section
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set Metric MeasureTheory
open scoped Topology
namespace YM.Y151
open Y75 Y802 Y40 Y886
open Y45 Y849 Y59 Y28
open YM.Y203 YM.Y126
noncomputable section
variable {G: GaugeGroup} {C: WilsonFamily G} (T: Hierarchy C) {n: ℕ}
set_option maxHeartbeats 7000000 in
def SafeAverageEstimate (a: Fin n → T.Tag): Prop :=
  ∀ (m: ℕ) (R: ℝ) (V: Set (Fin n → ℝ)),IsOpen V → IsCompact (closure V) →
    closure V ⊆ {h | StrictMono h} → Windows T a R V m →
      Averages (T.continuation a) (tube R V)
set_option maxHeartbeats 7000000 in
theorem aux3227 (hR: T.Reconstructed) (a: Fin n → T.Tag) :
    SafeAverageEstimate T a:=by
  intro m R V ho _ hcl hw K hsub hk x₀ r _
  have hv: V ⊆ {h | StrictMono h} :=subset_closure.trans hcl
  have hf:=fun y => (Y41.holo T hR a y).mono
    (show tube R V ⊆ _ from fun _ hz => hv hz.2)
  have hi: ContinuousOn (Function.uncurry (T.continuation a)) (axis (tube R V) ×ˢ univ) :=
    (Y41.pure T hR a).mono (fun _ hp => ⟨⟨hp.1.2,hv hp.1.1.2⟩,hp.2⟩)
  obtain ⟨δ,hd,hball,hshift,htime⟩ :=Y46.margin ho hk hsub
  obtain ⟨g,hg,hgs,hmean⟩ :=Y48.bound (X:=Fin n → Space) hd n
  obtain ⟨b,hb,hp,hbs,_,hint⟩ :=Y771.exists_bump Space zero_lt_one
  let N:= (Module.finrank ℝ Space + m) * n
  refine ⟨N,fun t ht => ?_⟩
  obtain ⟨B,hB,hslice⟩ :=Y780.estimate T a hR ho hv hw hd hg hgs hb hbs x₀ r ht
  let vol:=volume.real (closedBall (0: Fin n → ℝ) δ)
  have hvol: 0 ≤ vol:=ENNReal.toReal_nonneg
  refine ⟨B * vol + 1,by positivity,fun k x hx => ?_⟩
  let ρ :=t * (2: ℝ)⁻¹ ^ k
  have hr: 0 < ρ :=by unfold ρ; positivity
  obtain ⟨hc,hn,_,hμ,hm⟩ :=Y812.law hb hp hbs hint x hr
  let μ :=Y60.prob (Y812.window b x ρ)
  refine ⟨μ,hμ,hm,fun z hz => ?_⟩
  have hs: closedBall z δ ⊆ tube R V :=
    (closedBall_subset_closedBall (show δ ≤ 2 * δ by linarith)).trans (hball z hz)
  have hcont: ContinuousOn (Function.uncurry (T.continuation a))
      (closedBall z δ ×ˢ closedBall x ρ):=by
    rintro ⟨w,y⟩ ⟨hw',hy⟩
    exact (Y44.outside ho hf hi (hs hw')
      (x:=y) (fun h => (hx hy).2 (subset_closure h))).continuousWithinAt
  have h:=hmean (T.continuation a) z μ (closedBall x ρ) (isCompact_closedBall _ _) hm hcont
    (fun y => (hf y).mono hs) (B * large k N)
    (fun v he => hslice k x ρ rfl hx hc hn z (htime z hz) v he (hshift z hz v he))
  refine h.trans ?_
  change B * large k N * vol ≤ _
  rw [mul_right_comm B]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by unfold large; positivity)
set_option maxHeartbeats 7000000 in
theorem original_joint_cone (hR: T.Reconstructed) (a: Fin n → T.Tag)
    (hw: Y75.Witness T a) :
    ∃ (m: ℕ) (x: Fin n → ℝ) (d: ℝ),0 < d ∧ StrictMono x ∧
      ContinuousOn (Function.uncurry (T.continuation a))
        (Y49.region (cone m (ball x d)) ×ˢ univ):=by
  obtain ⟨m,x,d,hd,hcl,hopen,_,hOrd,hDense⟩ :=
    Y887.common T hR (fun _: Unit => a) (fun _ => hw)
  let U:=cone m (ball x d)
  have hDenseGood: U ⊆ closure {y | y ∈ U ∧ Good T a m y} :=
    hDense.trans (closure_mono fun _ hy => ⟨hy.1,hy.2 ()⟩)
  refine ⟨m,x,d,hd,hcl (subset_closure (mem_ball_self hd)),?_⟩
  apply Y49.joint hopen
  · exact fun s => (Y41.holo T hR a s).mono (fun _ hz => hOrd hz)
  · exact (Y41.pure T hR a).mono
      (fun _ hp => ⟨⟨hp.1.2,hOrd hp.1.1⟩,hp.2⟩)
  · intro R V hv hk hs
    have h₁ :=subset_closure.trans hs
    have h₂ :=h₁.trans hOrd
    have hwin:=Y886.transfer T a hR hOrd hDenseGood R hv h₁
    exact Y26.patches hv
      (fun s => (Y41.holo T hR a s).mono (fun _ hz => h₂ hz.2))
      ((Y41.pure T hR a).mono (fun _ hp => ⟨⟨hp.1.2,h₂ hp.1.1.2⟩,hp.2⟩))
      ((Y41.smooth T hR a).mono (prod_mono h₂ Subset.rfl))
      (aux3227 T hR a m R V hv hk (hs.trans hOrd) hwin)
set_option maxHeartbeats 7000000 in
theorem aux4244 (hR: T.Reconstructed): WitnessStrips T:=by
  intro n a ha
  have hw: Y75.Witness T a:=by
    obtain ⟨f,_,hf⟩ :=ha
    exact ⟨f,hf⟩
  obtain ⟨m,height,d,hd,hh,h⟩ :=original_joint_cone T hR a hw
  exact ⟨height,1/((m:ℝ)+1),hh,by positivity,
    aux3665 T a m height d hd h⟩
end
end YM.Y151
end
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro g C T hr
  exact YM.Y151.aux4244 T hr
