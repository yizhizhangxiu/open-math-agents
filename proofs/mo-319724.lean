import OMAStatements.S_mo_319724
import Mathlib

open OMA.S_mo_319724 MvPolynomial

private lemma eval_lift3 {K : Type*} [Field K] (r : Fin 4 → K) (G : MvPolynomial (Fin 3) K) :
    eval r (lift3 G) = eval (forgetW r) G := by
  unfold lift3 forgetW
  exact eval_rename Fin.castSucc r G

private lemma homog_eval_smul {K : Type*} [Field K] {n d : ℕ}
    {G : MvPolynomial (Fin n) K} (hG : G.IsHomogeneous d) (c : K) (p : Fin n → K) :
    eval (c • p) G = c ^ d * eval p G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hdeg : ∑ i : Fin n, s i = d := by
    have h := hG (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  have hprod : ∏ i : Fin n, (c • p) i ^ s i = c ^ d * ∏ i : Fin n, p i ^ s i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma homog_eval_zero {K : Type*} [Field K] {n d : ℕ}
    {G : MvPolynomial (Fin n) K} (hG : G.IsHomogeneous d) (hd : 1 ≤ d) :
    eval (0 : Fin n → K) G = 0 := by
  have h := homog_eval_smul hG 0 (0 : Fin n → K)
  simpa [zero_pow (by omega : d ≠ 0)] using h

private lemma lift3_apply {K : Type*} [Field K] (G : MvPolynomial (Fin 3) K) :
    lift3 G = rename Fin.castSucc G := rfl

private lemma pderiv_lift3_castSucc {K : Type*} [Field K] (i : Fin 3) (G : MvPolynomial (Fin 3) K) :
    pderiv i.castSucc (lift3 G) = lift3 (pderiv i G) := by
  simp only [lift3_apply]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz, map_add,
      hp]
    simp only [pderiv_X, smul_eq_mul, map_mul, rename_X]
    by_cases h : j = i
    · subst h; simp
    · have hne : j.castSucc ≠ i.castSucc := fun heq => h (Fin.castSucc_injective 3 heq)
      simp [h, hne]

private lemma pderiv_lift3_last {K : Type*} [Field K] (G : MvPolynomial (Fin 3) K) :
    pderiv (3 : Fin 4) (lift3 G) = 0 := by
  simp only [lift3_apply]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    rw [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X]
    have hne : j.castSucc ≠ (3 : Fin 4) := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    simp [hne]

private lemma pderiv_X3_eq {K : Type*} [Field K] (i : Fin 4) :
    pderiv i (X 3 : MvPolynomial (Fin 4) K) = if i = 3 then 1 else 0 := by
  rw [pderiv_X]
  by_cases h : i = 3
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma forgetW_qPt (K : Type*) [Field K] : forgetW (qPt K) = 0 := by
  funext i; fin_cases i <;> simp [forgetW, qPt]

private lemma homog_pderiv_isHomog {K : Type*} [Field K] {n d : ℕ}
    {G : MvPolynomial (Fin n) K} (hG : G.IsHomogeneous d) (j : Fin n) :
    (pderiv j G).IsHomogeneous (d - 1) := by
  rw [G.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro s hs
  have hdeg : Finsupp.weight (1 : Fin n → ℕ) s = d := hG (mem_support_iff.mp hs)
  rw [pderiv_monomial]
  intro t ht
  rw [coeff_monomial] at ht
  split_ifs at ht with heq
  · subst heq
    have hsj : 1 ≤ s j := by
      by_contra h0
      have : s j = 0 := by omega
      simp [this] at ht
    have hwt : Finsupp.weight (1 : Fin n → ℕ) (s - Finsupp.single j 1) +
        Finsupp.weight (1 : Fin n → ℕ) (Finsupp.single j 1) =
        Finsupp.weight (1 : Fin n → ℕ) s := by
      rw [← map_add]; congr 1; ext k
      by_cases hk : k = j
      · subst hk; simp; omega
      · simp [hk]
    have h1 : Finsupp.weight (1 : Fin n → ℕ) (Finsupp.single j 1) = 1 := by
      simp [Finsupp.weight_apply]
    omega
  · exact (ht rfl).elim

private lemma pderiv_triple_castSucc {K : Type*} [Field K]
    (F3 F4 : MvPolynomial (Fin 3) K) (i : Fin 3) :
    pderiv i.castSucc (tripleQuartic F3 F4) =
      X 3 * lift3 (pderiv i F3) + lift3 (pderiv i F4) := by
  unfold tripleQuartic
  rw [map_add, Derivation.leibniz, pderiv_X3_eq,
      if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega),
      pderiv_lift3_castSucc, pderiv_lift3_castSucc]
  simp [smul_eq_mul]

private lemma pderiv_triple_last {K : Type*} [Field K]
    (F3 F4 : MvPolynomial (Fin 3) K) :
    pderiv (3 : Fin 4) (tripleQuartic F3 F4) = lift3 F3 := by
  unfold tripleQuartic
  rw [map_add, Derivation.leibniz, pderiv_X3_eq, if_pos rfl,
      pderiv_lift3_last, pderiv_lift3_last]
  simp [smul_eq_mul]

private lemma isHomog_lift3 {K : Type*} [Field K] {d : ℕ}
    {G : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous d) :
    (lift3 G).IsHomogeneous d := by
  rw [lift3_apply, G.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro s hs
  have hdeg : Finsupp.weight (1 : Fin 3 → ℕ) s = d := hG (mem_support_iff.mp hs)
  rw [rename_monomial]
  apply isHomogeneous_monomial
  have hwt : Finsupp.weight (1 : Fin 4 → ℕ) (s.mapDomain Fin.castSucc) =
      Finsupp.weight (1 : Fin 3 → ℕ) s := by
    simp [Finsupp.weight_apply, Finsupp.sum_mapDomain_index]
  rw [Finsupp.degree_eq_weight_one]
  exact hwt.trans hdeg

theorem OMA.solution : type_of% @OMA.S_mo_319724.main := by
  intro K _ F3 F4 hF3 hF4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tripleQuartic
    exact ((isHomogeneous_X K (3 : Fin 4)).mul (isHomog_lift3 hF3)).add (isHomog_lift3 hF4)
  · unfold tripleQuartic
    rw [map_add, map_mul, eval_lift3, eval_lift3, forgetW_qPt,
        homog_eval_zero hF3 (by omega), homog_eval_zero hF4 (by omega)]
    simp
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change eval (qPt K) (pderiv (3 : Fin 4) (tripleQuartic F3 F4)) = 0
      rw [pderiv_triple_last, eval_lift3, forgetW_qPt, homog_eval_zero hF3 (by omega)]
    · rw [pderiv_triple_castSucc, map_add, map_mul, eval_lift3, eval_lift3, forgetW_qPt,
          homog_eval_zero (homog_pderiv_isHomog hF3 j) (by omega),
          homog_eval_zero (homog_pderiv_isHomog hF4 j) (by omega)]
      simp
  · intro i j
    refine Fin.lastCases ?_ (fun j0 => ?_) j
    · change eval (qPt K) (pderiv i (pderiv (3 : Fin 4) (tripleQuartic F3 F4))) = 0
      rw [pderiv_triple_last]
      refine Fin.lastCases ?_ (fun i0 => ?_) i
      · change eval (qPt K) (pderiv (3 : Fin 4) (lift3 F3)) = 0
        rw [pderiv_lift3_last, map_zero]
      · rw [pderiv_lift3_castSucc, eval_lift3, forgetW_qPt,
            homog_eval_zero (homog_pderiv_isHomog hF3 i0) (by omega)]
    · rw [pderiv_triple_castSucc]
      refine Fin.lastCases ?_ (fun i0 => ?_) i
      · change eval (qPt K) (pderiv (3 : Fin 4) (X 3 * lift3 (pderiv j0 F3) + lift3 (pderiv j0 F4))) = 0
        rw [map_add, Derivation.leibniz, pderiv_X3_eq, if_pos rfl,
            pderiv_lift3_last, pderiv_lift3_last]
        simp only [smul_eq_mul, mul_one, mul_zero, zero_add, add_zero,
            eval_lift3, forgetW_qPt,
            homog_eval_zero (homog_pderiv_isHomog hF3 j0) (by omega)]
      · rw [map_add, Derivation.leibniz, pderiv_X3_eq,
            if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega),
            pderiv_lift3_castSucc, pderiv_lift3_castSucc]
        simp only [smul_eq_mul, mul_zero, add_zero,
            map_add, map_mul, eval_lift3, eval_lift3, forgetW_qPt,
            homog_eval_zero (homog_pderiv_isHomog (homog_pderiv_isHomog hF3 j0) i0) (by omega),
            homog_eval_zero (homog_pderiv_isHomog (homog_pderiv_isHomog hF4 j0) i0) (by omega)]
  · intro p hp
    have hfw : forgetW (projInv F3 F4 p) = eval p F3 • p := by
      funext i; fin_cases i <;> simp [forgetW, projInv, mul_comm]
    have hF3_img : eval (forgetW (projInv F3 F4 p)) F3 = eval p F3 ^ 4 := by
      rw [hfw, homog_eval_smul hF3]; ring
    have hF4_img : eval (forgetW (projInv F3 F4 p)) F4 = eval p F3 ^ 4 * eval p F4 := by
      rw [hfw, homog_eval_smul hF4]
    refine ⟨?_, hF3_img, by rw [hF3_img]; exact pow_ne_zero 4 hp, hfw⟩
    unfold tripleQuartic
    rw [map_add, map_mul, eval_lift3, eval_lift3, hF3_img, hF4_img, eval_X]
    change (-eval p F4) * eval p F3 ^ 4 + eval p F3 ^ 4 * eval p F4 = 0
    ring
  · intro r hr hF3r
    unfold tripleQuartic at hr
    rw [map_add, map_mul, eval_lift3, eval_lift3, eval_X] at hr
    have hneg : -eval (forgetW r) F4 = eval (forgetW r) F3 * r 3 := by
      linear_combination -hr
    funext i
    fin_cases i
    · simp [projInv, forgetW, mul_comm]
    · simp [projInv, forgetW, mul_comm]
    · simp [projInv, forgetW, mul_comm]
    · simp only [projInv, hneg, Pi.smul_apply, smul_eq_mul]
      rfl
  · intro r t hr
    have hfw : forgetW ![r 0, r 1, r 2, t] = forgetW r := by
      funext i; fin_cases i <;> simp [forgetW]
    rw [eval_lift3, hfw, ← eval_lift3]
    exact hr
  · intro F2 p hF2 w1 w2 w3 F h1 h2 h3
    have hev : ∀ w : K, eval ![p 0, p 1, p 2, w] F =
        eval p F2 * w ^ 2 + eval p F3 * w + eval p F4 := by
      intro w
      have hfw : forgetW ![p 0, p 1, p 2, w] = p := by
        funext i; fin_cases i <;> simp [forgetW]
      simp only [F, map_add, map_mul, map_pow, eval_lift3, hfw, eval_X]
      change w ^ 2 * eval p F2 + w * eval p F3 + eval p F4 = _
      ring
    rw [hev] at h1 h2 h3
    by_contra hne
    push Not at hne
    obtain ⟨h12, h13, h23⟩ := hne
    have hs1 : (w1 - w2) * (eval p F2 * (w1 + w2) + eval p F3) = 0 := by
      linear_combination h1 - h2
    have hs2 : (w1 - w3) * (eval p F2 * (w1 + w3) + eval p F3) = 0 := by
      linear_combination h1 - h3
    have he1 : eval p F2 * (w1 + w2) + eval p F3 = 0 :=
      (mul_eq_zero.mp hs1).resolve_left (sub_ne_zero.mpr h12)
    have he2 : eval p F2 * (w1 + w3) + eval p F3 = 0 :=
      (mul_eq_zero.mp hs2).resolve_left (sub_ne_zero.mpr h13)
    have hdiff : eval p F2 * (w2 - w3) = 0 := by linear_combination he1 - he2
    exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hF2))
