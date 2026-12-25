import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2

/-
Proof of `wp-for-which-number-fields-does-hilbert-s-tenth-problem-hold.R1.H2.R2.H2`:
Computable polynomial compiler over the ring of integers `𝓞 K` of any number field `K`.
Combines an input polynomial `Q(x)` with `n` copies of the fixed restriction polynomial
`P(x_i, y_i)` using `u^2 - p * v^2 = 0 ↔ u = 0 ∧ v = 0` for a prime `p > |discr(basis)|`.
-/

-- Credit: @GusEllerm

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2

open scoped BigOperators NumberField Matrix
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold

-- ============================================================================
-- Section 1: Existence of a prime p with no square root in K (via discriminant)
-- ============================================================================

private lemma not_isUnit_prime_in_OK (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    ¬ IsUnit (p : 𝓞 K) := by
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  have hmul : (p : 𝓞 K) * (u.inv : 𝓞 K) = 1 := by
    rw [← hu_eq]
    exact u.val_inv
  have hK : ((p : ℚ) : K) * ((u.inv : 𝓞 K) : K) = 1 := by
    have h1 := congrArg (algebraMap (𝓞 K) K) hmul
    simpa using h1
  have hinv_eq : ((u.inv : 𝓞 K) : K) = algebraMap ℚ K ((p : ℚ)⁻¹) := by
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_right (by simpa using hK)
  have hintK : IsIntegral ℤ (algebraMap ℚ K ((p : ℚ)⁻¹)) := by
    rw [← hinv_eq]
    exact (u.inv : 𝓞 K).2
  have hintQ : IsIntegral ℤ ((p : ℚ)⁻¹) :=
    (isIntegral_algebraMap_iff (RingHom.injective (algebraMap ℚ K))).mp hintK
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  have hz' : (z : ℚ) = (p : ℚ)⁻¹ := by simpa using hz
  have hzp : (z : ℚ) * (p : ℚ) = 1 := by
    rw [hz', inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero)]
  have hzp' : z * (p : ℤ) = 1 := by exact_mod_cast hzp
  have hdvd : (p : ℤ) ∣ 1 := ⟨z, by linarith⟩
  have hle : p ≤ 1 := Nat.le_of_dvd one_pos (Int.ofNat_dvd.mp hdvd)
  exact absurd hle (not_le.mpr hp.one_lt)

private lemma discr_basis_ne_zero (K : Type) [Field K] [NumberField K] (degree : ℕ)
    (basis : Module.Basis (Fin degree) ℤ (𝓞 K)) :
    Algebra.discr ℤ basis ≠ 0 := by
  let b0 := NumberField.RingOfIntegers.basis K
  have h0 : Algebra.discr ℤ b0 ≠ 0 := NumberField.discr_ne_zero K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = degree := by
    have h1 := Module.finrank_eq_card_basis b0
    have h2 := Module.finrank_eq_card_basis basis
    rw [Fintype.card_fin] at h2
    omega
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin degree := Fintype.equivFinOfCardEq hcard
  let b1 : Module.Basis (Fin degree) ℤ (𝓞 K) := b0.reindex e
  have h1 : Algebra.discr ℤ b1 ≠ 0 := by
    simpa [b1, Module.Basis.coe_reindex, Algebra.discr_reindex] using h0
  -- Use traceMatrix change of basis directly
  let P : Matrix (Fin degree) (Fin degree) ℤ := b1.toMatrix basis
  let Q : Matrix (Fin degree) (Fin degree) ℤ := basis.toMatrix b1
  have hPQ : P * Q = 1 := b1.toMatrix_mul_toMatrix_flip basis
  have hdetP : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have htm_eq : Algebra.traceMatrix ℤ basis = Pᵀ * Algebra.traceMatrix ℤ b1 * P := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    have hi : basis i = ∑ a : Fin degree, P a i • b1 a := by
      simpa [P, Module.Basis.toMatrix_apply] using (b1.sum_repr (basis i)).symm
    have hj : basis j = ∑ b : Fin degree, P b j • b1 b := by
      simpa [P, Module.Basis.toMatrix_apply] using (b1.sum_repr (basis j)).symm
    conv_lhs => rw [hi, hj]
    rw [Finset.sum_mul, map_sum]
    simp_rw [Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hdiscr_eq : Algebra.discr ℤ basis = P.det * P.det * Algebra.discr ℤ b1 := by
    rw [Algebra.discr_def, Algebra.discr_def, htm_eq, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    ring
  rw [hdiscr_eq]
  have hPne : P.det ≠ 0 := fun h => by rw [h, zero_mul] at hdetP; exact zero_ne_one hdetP
  exact mul_ne_zero (mul_ne_zero hPne hPne) h1

private lemma exists_prime_no_sqrt (K : Type) [Field K] [NumberField K] (degree : ℕ)
    (basis : Module.Basis (Fin degree) ℤ (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ ∀ u v : 𝓞 K, u ^ 2 - (p : 𝓞 K) * v ^ 2 = 0 ↔ u = 0 ∧ v = 0 := by
  have hdiscr_ne : Algebra.discr ℤ basis ≠ 0 := discr_basis_ne_zero K degree basis
  obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes ((Algebra.discr ℤ basis).natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, fun u v => ?_⟩
  constructor
  · intro heq
    by_cases hv : v = 0
    · subst hv
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero] at heq
      exact ⟨eq_zero_of_pow_eq_zero heq, rfl⟩
    · exfalso
      have hvK : (v : K) ≠ 0 := fun h => hv (Subtype.ext h)
      have huv : ((u : K) / (v : K)) ^ 2 = (p : K) := by
        have h1 : (u : K) ^ 2 - (p : K) * (v : K) ^ 2 = 0 := by
          have := congrArg (algebraMap (𝓞 K) K) heq
          simpa using this
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hvK)]
        exact sub_eq_zero.mp h1
      have hint : IsIntegral ℤ ((u : K) / (v : K)) := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.C (p : ℤ), Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
        simp [huv]
      let α : 𝓞 K := ⟨(u : K) / (v : K), hint⟩
      have hαsq : α ^ 2 = (p : 𝓞 K) := Subtype.ext (by push_cast [α]; exact huv)
      have hnotdvd : ¬ (p : 𝓞 K) ∣ α := by
        rintro ⟨β, hβ⟩
        have h1 : (p : 𝓞 K) * 1 = (p : 𝓞 K) * ((p : 𝓞 K) * β ^ 2) := by
          calc (p : 𝓞 K) * 1 = α ^ 2 := by rw [mul_one, hαsq]
            _ = ((p : 𝓞 K) * β) ^ 2 := by rw [hβ]
            _ = (p : 𝓞 K) * ((p : 𝓞 K) * β ^ 2) := by ring
        have hp_ne : (p : 𝓞 K) ≠ 0 := by
          intro h
          have : (p : K) = 0 := by simpa using congrArg (algebraMap (𝓞 K) K) h
          exact (Nat.cast_ne_zero.mpr hp.ne_zero) this
        have hmul1 : (p : 𝓞 K) * β ^ 2 = 1 := (mul_left_cancel₀ hp_ne h1).symm
        have hunit : IsUnit (p : 𝓞 K) :=
          ⟨⟨(p : 𝓞 K), β ^ 2, hmul1, by rw [mul_comm]; exact hmul1⟩, rfl⟩
        exact not_isUnit_prime_in_OK K hp hunit
      let c : Fin degree → ℤ := basis.equivFun α
      have hα_eq : α = ∑ i : Fin degree, c i • basis i := by
        simpa [c] using (basis.sum_equivFun α).symm
      let cv : Fin degree → ZMod p := fun i => (c i : ZMod p)
      have hcv_ne : cv ≠ 0 := by
        intro h0
        apply hnotdvd
        have hdiv : ∀ i, (p : ℤ) ∣ c i := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p).mp (congrFun h0 i)
        refine ⟨∑ i : Fin degree, (c i / (p : ℤ)) • basis i, ?_⟩
        rw [hα_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (p : ℤ) * (c i / (p : ℤ)) = c i := Int.mul_ediv_cancel' (hdiv i)
        have hpz : (p : 𝓞 K) = ((p : ℤ) : 𝓞 K) := by simp
        rw [hpz, ← zsmul_eq_mul, smul_smul, hi]
      have htrace_zero : ∀ j : Fin degree,
          ((Algebra.trace ℤ (𝓞 K) (α * basis j) : ℤ) : ZMod p) = 0 := by
        intro j
        let L : 𝓞 K →ₗ[ℤ] 𝓞 K := Algebra.lmul ℤ (𝓞 K) (α * basis j)
        let M : Matrix (Fin degree) (Fin degree) ℤ := LinearMap.toMatrix basis basis L
        have htr : Algebra.trace ℤ (𝓞 K) (α * basis j) = M.trace := by
          rw [Algebra.trace_apply, ← LinearMap.trace_eq_matrix_trace ℤ basis]
        have htr_map : ((M.trace : ℤ) : ZMod p) = (M.map (Int.castRingHom (ZMod p))).trace := by
          simp [Matrix.trace, Matrix.diag]
        rw [htr, htr_map]
        let Mp : Matrix (Fin degree) (Fin degree) (ZMod p) := M.map (Int.castRingHom (ZMod p))
        have hsq0 : Mp ^ 2 = 0 := by
          have hL2 : L ^ 2 = (p : ℤ) • Algebra.lmul ℤ (𝓞 K) (basis j ^ 2) := by
            apply LinearMap.ext
            intro x
            change (α * basis j) * ((α * basis j) * x) = (p : ℤ) • (basis j ^ 2 * x)
            have : (α * basis j) * ((α * basis j) * x) = α ^ 2 * (basis j ^ 2 * x) := by ring
            rw [this, hαsq, zsmul_eq_mul]
            simp
          have hM2 : M ^ 2 = (p : ℤ) • LinearMap.toMatrix basis basis (Algebra.lmul ℤ (𝓞 K) (basis j ^ 2)) := by
            dsimp only [M]
            rw [sq, ← LinearMap.toMatrix_mul, ← sq, hL2, map_smul]
          ext a b
          have hpow : (Mp ^ 2) a b = (Int.castRingHom (ZMod p)) ((M ^ 2) a b) := by
            have := RingHom.map_pow (Int.castRingHom (ZMod p)).mapMatrix M 2
            simpa [Mp] using congrFun (congrFun this.symm a) b
          rw [hpow, hM2, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast,
            CharP.cast_eq_zero, zero_mul, Matrix.zero_apply]
        exact (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hsq0⟩).eq_zero
      let Tm : Matrix (Fin degree) (Fin degree) (ZMod p) :=
        (Algebra.traceMatrix ℤ basis).map (Int.castRingHom (ZMod p))
      have hvec0 : Matrix.vecMul cv Tm = 0 := by
        ext j
        change (∑ i : Fin degree, cv i * Tm i j) = 0
        have hsum : Algebra.trace ℤ (𝓞 K) (α * basis j) =
            ∑ i : Fin degree, c i * Algebra.trace ℤ (𝓞 K) (basis i * basis j) := by
          rw [hα_eq, Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_mul_assoc, map_smul, smul_eq_mul]
        have hcast := congrArg (Int.castRingHom (ZMod p)) hsum
        rw [map_sum] at hcast
        simp only [map_mul, eq_intCast] at hcast
        simpa [cv, Tm, Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← hcast] using
          htrace_zero j
      have hdet0 : Tm.det = 0 := by
        by_contra hdet
        have hunit : IsUnit Tm.det := isUnit_iff_ne_zero.mpr hdet
        have h0 : cv = 0 := by
          have := congrArg (fun w => Matrix.vecMul w Tm⁻¹) hvec0
          rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv Tm hunit,
            Matrix.vecMul_one] at this
          exact this
        exact hcv_ne h0
      have hdvd_discr : (p : ℤ) ∣ Algebra.discr ℤ basis := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Algebra.discr_def]
        have hm := RingHom.map_det (Int.castRingHom (ZMod p)) (Algebra.traceMatrix ℤ basis)
        exact hm.trans hdet0
      have hle : p ≤ (Algebra.discr ℤ basis).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hdiscr_ne) (Int.ofNat_dvd_left.mp hdvd_discr)
      omega
  · rintro ⟨rfl, rfl⟩
    ring

-- ============================================================================
-- Section 2: Primrec arithmetic on ℤ (via Denumerable.int / Equiv.intEquivNat)
-- ============================================================================

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

private def encodeAddNat (a b : ℕ) : ℕ :=
  if a % 2 == 0 then
    if b % 2 == 0 then 2 * (a / 2 + b / 2)
    else if b / 2 + 1 ≤ a / 2 then 2 * (a / 2 - (b / 2 + 1))
    else 2 * (b / 2 - a / 2) + 1
  else
    if b % 2 == 0 then
      if a / 2 + 1 ≤ b / 2 then 2 * (b / 2 - (a / 2 + 1))
      else 2 * (a / 2 - b / 2) + 1
    else 2 * (a / 2 + b / 2 + 1) + 1

private def encodeMulNat (a b : ℕ) : ℕ :=
  let na := if a % 2 == 0 then a / 2 else a / 2 + 1
  let nb := if b % 2 == 0 then b / 2 else b / 2 + 1
  let prod := na * nb
  if prod == 0 then 0
  else if a % 2 == b % 2 then 2 * prod
  else 2 * (prod - 1) + 1

private lemma encode_int_add (x y : ℤ) :
    Encodable.encode (x + y) = encodeAddNat (Encodable.encode x) (Encodable.encode y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      rw [encode_int_ofNat, encode_int_ofNat]
      change Encodable.encode (Int.ofNat (m + n)) = _
      rw [encode_int_ofNat]
      unfold encodeAddNat
      have hm : 2 * m % 2 = 0 := by omega
      have hn : 2 * n % 2 = 0 := by omega
      simp only [hm, hn, beq_self_eq_true, ↓reduceIte]
      omega
    | negSucc n =>
      rw [encode_int_ofNat, encode_int_negSucc]
      unfold encodeAddNat
      have hm : 2 * m % 2 = 0 := by omega
      have hn : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdm : 2 * m / 2 = m := by omega
      have hdn : (2 * n + 1) / 2 = n := by omega
      simp only [hm, hn, beq_self_eq_true, beq_iff_eq, ↓reduceIte, hdm, hdn]
      by_cases h : n + 1 ≤ m
      · have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [heq, encode_int_ofNat, if_pos h]
      · have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [heq, encode_int_negSucc, if_neg h]
  | negSucc m =>
    cases y with
    | ofNat n =>
      rw [encode_int_negSucc, encode_int_ofNat]
      unfold encodeAddNat
      have hm : (2 * m + 1) % 2 ≠ 0 := by omega
      have hn : 2 * n % 2 = 0 := by omega
      have hdm : (2 * m + 1) / 2 = m := by omega
      have hdn : 2 * n / 2 = n := by omega
      simp only [hm, hn, beq_self_eq_true, beq_iff_eq, ↓reduceIte, hdm, hdn]
      by_cases h : m + 1 ≤ n
      · have heq : Int.negSucc m + Int.ofNat n = Int.ofNat (n - (m + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [heq, encode_int_ofNat, if_pos h]
      · have heq : Int.negSucc m + Int.ofNat n = Int.negSucc (m - n) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [heq, encode_int_negSucc, if_neg h]
    | negSucc n =>
      rw [encode_int_negSucc, encode_int_negSucc]
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [heq, encode_int_negSucc]
      unfold encodeAddNat
      have hm : (2 * m + 1) % 2 ≠ 0 := by omega
      have hn : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdm : (2 * m + 1) / 2 = m := by omega
      have hdn : (2 * n + 1) / 2 = n := by omega
      simp only [hm, hn, beq_iff_eq, ↓reduceIte, hdm, hdn]

private lemma encode_int_mul (x y : ℤ) :
    Encodable.encode (x * y) = encodeMulNat (Encodable.encode x) (Encodable.encode y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      rw [encode_int_ofNat, encode_int_ofNat]
      have heq : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := by simp
      rw [heq, encode_int_ofNat]
      unfold encodeMulNat
      have hm : 2 * m % 2 = 0 := by omega
      have hn : 2 * n % 2 = 0 := by omega
      have hdm : 2 * m / 2 = m := by omega
      have hdn : 2 * n / 2 = n := by omega
      simp only [hm, hn, beq_self_eq_true, ↓reduceIte, hdm, hdn]
      by_cases h0 : m * n = 0
      · simp [h0]
      · simp [h0]
    | negSucc n =>
      rw [encode_int_ofNat, encode_int_negSucc]
      unfold encodeMulNat
      have hm : 2 * m % 2 = 0 := by omega
      have hn : (2 * n + 1) % 2 = 1 := by omega
      have hdm : 2 * m / 2 = m := by omega
      have hdn : (2 * n + 1) / 2 = n := by omega
      simp only [hm, hn, hdm, hdn]
      by_cases h0 : m = 0
      · subst h0
        have h0eq : Int.ofNat 0 * Int.negSucc n = Int.ofNat 0 := by simp
        rw [h0eq, encode_int_ofNat]
        simp
      · have hp0 : m * (n + 1) ≠ 0 := Nat.mul_ne_zero h0 (Nat.succ_ne_zero n)
        have heq : Int.ofNat m * Int.negSucc n = Int.negSucc (m * (n + 1) - 1) := by
          have : (Int.ofNat m * Int.negSucc n : ℤ) = -((m * (n + 1) : ℕ) : ℤ) := by
            simp [Int.negSucc_eq]
            ring
          omega
        rw [heq, encode_int_negSucc]
        simp [hp0]
  | negSucc m =>
    cases y with
    | ofNat n =>
      rw [encode_int_negSucc, encode_int_ofNat]
      unfold encodeMulNat
      have hm : (2 * m + 1) % 2 = 1 := by omega
      have hn : 2 * n % 2 = 0 := by omega
      have hdm : (2 * m + 1) / 2 = m := by omega
      have hdn : 2 * n / 2 = n := by omega
      simp only [hm, hn, hdm, hdn]
      by_cases h0 : n = 0
      · subst h0
        have h0eq : Int.negSucc m * Int.ofNat 0 = Int.ofNat 0 := by simp
        rw [h0eq, encode_int_ofNat]
        simp
      · have hp0 : (m + 1) * n ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero m) h0
        have heq : Int.negSucc m * Int.ofNat n = Int.negSucc ((m + 1) * n - 1) := by
          have : (Int.negSucc m * Int.ofNat n : ℤ) = -(((m + 1) * n : ℕ) : ℤ) := by
            simp [Int.negSucc_eq]
            ring
          omega
        rw [heq, encode_int_negSucc]
        simp [hp0]
    | negSucc n =>
      rw [encode_int_negSucc, encode_int_negSucc]
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        simp [Int.negSucc_eq]
        ring
      rw [heq, encode_int_ofNat]
      unfold encodeMulNat
      have hm : (2 * m + 1) % 2 = 1 := by omega
      have hn : (2 * n + 1) % 2 = 1 := by omega
      have hdm : (2 * m + 1) / 2 = m := by omega
      have hdn : (2 * n + 1) / 2 = n := by omega
      have hp0 : (m + 1) * (n + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.succ_ne_zero n)
      simp [hm, hn, hdm, hdn, hp0]

private lemma primrec_encodeAddNat : Primrec₂ encodeAddNat := by
  have hmod : Primrec (fun n : ℕ => n % 2) := Primrec.nat_mod.comp .id (.const 2)
  have hdiv : Primrec (fun n : ℕ => n / 2) := Primrec.nat_div.comp .id (.const 2)
  have h2mul : Primrec (fun n : ℕ => 2 * n) := Primrec.nat_mul.comp (.const 2) .id
  have h2m1 : Primrec (fun n : ℕ => 2 * n + 1) := Primrec.nat_add.comp h2mul (.const 1)
  have hevA : PrimrecPred (fun p : ℕ × ℕ => p.1 % 2 = 0) :=
    Primrec.eq.comp (hmod.comp .fst) (.const 0)
  have hevB : PrimrecPred (fun p : ℕ × ℕ => p.2 % 2 = 0) :=
    Primrec.eq.comp (hmod.comp .snd) (.const 0)
  have hdA : Primrec (fun p : ℕ × ℕ => p.1 / 2) := hdiv.comp .fst
  have hdB : Primrec (fun p : ℕ × ℕ => p.2 / 2) := hdiv.comp .snd
  have h1 : Primrec (fun p : ℕ × ℕ => 2 * (p.1 / 2 + p.2 / 2)) :=
    h2mul.comp (Primrec.nat_add.comp hdA hdB)
  have h2 : Primrec (fun p : ℕ × ℕ =>
      if p.2 / 2 + 1 ≤ p.1 / 2 then 2 * (p.1 / 2 - (p.2 / 2 + 1)) else 2 * (p.2 / 2 - p.1 / 2) + 1) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.nat_add.comp hdB (.const 1)) hdA)
      (h2mul.comp (Primrec.nat_sub.comp hdA (Primrec.nat_add.comp hdB (.const 1))))
      (h2m1.comp (Primrec.nat_sub.comp hdB hdA))
  have h3 : Primrec (fun p : ℕ × ℕ =>
      if p.1 / 2 + 1 ≤ p.2 / 2 then 2 * (p.2 / 2 - (p.1 / 2 + 1)) else 2 * (p.1 / 2 - p.2 / 2) + 1) :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.nat_add.comp hdA (.const 1)) hdB)
      (h2mul.comp (Primrec.nat_sub.comp hdB (Primrec.nat_add.comp hdA (.const 1))))
      (h2m1.comp (Primrec.nat_sub.comp hdA hdB))
  have h4 : Primrec (fun p : ℕ × ℕ => 2 * (p.1 / 2 + p.2 / 2 + 1) + 1) :=
    h2m1.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hdA hdB) (.const 1))
  exact (Primrec.ite hevA (Primrec.ite hevB h1 h2) (Primrec.ite hevB h3 h4)).of_eq fun p => by
    simp [encodeAddNat]

private lemma primrec_encodeMulNat : Primrec₂ encodeMulNat := by
  have hmod : Primrec (fun n : ℕ => n % 2) := Primrec.nat_mod.comp .id (.const 2)
  have hdiv : Primrec (fun n : ℕ => n / 2) := Primrec.nat_div.comp .id (.const 2)
  have hna : Primrec (fun n : ℕ => if n % 2 = 0 then n / 2 else n / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp hmod (.const 0)) hdiv (Primrec.nat_add.comp hdiv (.const 1))
  have hprod : Primrec (fun p : ℕ × ℕ =>
      (if p.1 % 2 = 0 then p.1 / 2 else p.1 / 2 + 1) *
      (if p.2 % 2 = 0 then p.2 / 2 else p.2 / 2 + 1)) :=
    Primrec.nat_mul.comp (hna.comp .fst) (hna.comp .snd)
  have hres := Primrec.ite (Primrec.eq.comp hprod (.const 0)) (.const 0)
    (Primrec.ite (Primrec.eq.comp (hmod.comp .fst) (hmod.comp .snd))
      (Primrec.nat_mul.comp (.const 2) hprod)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hprod (.const 1))) (.const 1)))
  exact hres.of_eq fun p => by simp [encodeMulNat]

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  rw [Primrec₂, ← Primrec.encode_iff]
  exact (primrec_encodeAddNat.comp (Primrec.encode.comp .fst) (Primrec.encode.comp .snd)).of_eq
    fun p => (encode_int_add p.1 p.2).symm

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  rw [Primrec₂, ← Primrec.encode_iff]
  exact (primrec_encodeMulNat.comp (Primrec.encode.comp .fst) (Primrec.encode.comp .snd)).of_eq
    fun p => (encode_int_mul p.1 p.2).symm

private lemma primrec_finset_sum_int {α ι : Type*} [Primcodable α] (s : Finset ι)
    (f : ι → α → ℤ) (hf : ∀ i ∈ s, Primrec (f i)) :
    Primrec (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Primrec.const (0 : ℤ)
  | insert i s hi ih =>
    have h1 : Primrec (f i) := hf i (Finset.mem_insert_self i s)
    have h2 : Primrec (fun a => ∑ j ∈ s, f j a) :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact (primrec_int_add.comp h1 h2).of_eq fun a => by
      rw [Finset.sum_insert hi]

private lemma primrec_fin_pi {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    {f : α → Fin n → σ} (h : ∀ i, Primrec (fun a => f a i)) : Primrec f :=
  Primrec.fin_curry.mpr ((Primrec.fin_curry₁.mpr h).comp .snd .fst)

-- ============================================================================
-- Section 3: Polynomial list operations, evaluation, and Primrec proofs
-- ============================================================================

private abbrev Monomial (d : ℕ) := List ℕ × (Fin d → ℤ)
private abbrev Poly (d : ℕ) := List (Monomial d)

private noncomputable def evalPoly {K : Type} [Field K] [NumberField K] {d : ℕ}
    (basis : Module.Basis (Fin d) ℤ (𝓞 K)) (N : ℕ) (poly : Poly d) (x : Fin N → 𝓞 K) : 𝓞 K :=
  (poly.map (fun m =>
    basis.equivFun.symm m.2 * ∏ i : Fin N, x i ^ m.1.getD i.val 0)).sum

private def zerosList (m : ℕ) : List ℕ :=
  (List.range m).map (fun _ => 0)

private lemma zerosList_length (m : ℕ) : (zerosList m).length = m := by
  simp [zerosList]

private lemma zerosList_getD (m k : ℕ) : (zerosList m).getD k 0 = 0 := by
  unfold zerosList
  by_cases h : k < m
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp h]

private lemma primrec_zerosList : Primrec zerosList :=
  Primrec.list_map Primrec.list_range (Primrec.const 0)

private def addExp (N : ℕ) (e₁ e₂ : List ℕ) : List ℕ :=
  (List.range N).map (fun k => e₁.getD k 0 + e₂.getD k 0)

private lemma addExp_length (N : ℕ) (e₁ e₂ : List ℕ) : (addExp N e₁ e₂).length = N := by
  simp [addExp]

private lemma addExp_getD (N : ℕ) (e₁ e₂ : List ℕ) {k : ℕ} (hk : k < N) :
    (addExp N e₁ e₂).getD k 0 = e₁.getD k 0 + e₂.getD k 0 := by
  simp [addExp, List.getD_eq_getElem?_getD, hk]

private lemma primrec_addExp : Primrec (fun p : ℕ × List ℕ × List ℕ => addExp p.1 p.2.1 p.2.2) :=
  Primrec.list_map (Primrec.list_range.comp .fst)
    (Primrec.nat_add.comp
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd)
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd))

private def mulCoeff {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ) (a b : Fin d → ℤ) : Fin d → ℤ :=
  fun t => ∑ i : Fin d, ∑ j : Fin d, a i * b j * struct i j t

private lemma primrec_mulCoeff {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ) :
    Primrec₂ (mulCoeff struct) := by
  rw [Primrec₂]
  refine primrec_fin_pi fun t => ?_
  refine primrec_finset_sum_int Finset.univ _ fun i _ => ?_
  refine primrec_finset_sum_int Finset.univ _ fun j _ => ?_
  have ha : Primrec (fun p : (Fin d → ℤ) × (Fin d → ℤ) => p.1 i) :=
    Primrec.fin_app.comp .fst (.const i)
  have hb : Primrec (fun p : (Fin d → ℤ) × (Fin d → ℤ) => p.2 j) :=
    Primrec.fin_app.comp .snd (.const j)
  exact primrec_int_mul.comp (primrec_int_mul.comp ha hb) (.const (struct i j t))

private lemma eval_mulCoeff {K : Type} [Field K] [NumberField K] {d : ℕ}
    (basis : Module.Basis (Fin d) ℤ (𝓞 K)) (a b : Fin d → ℤ) :
    basis.equivFun.symm (mulCoeff (fun i j => basis.equivFun (basis i * basis j)) a b) =
      basis.equivFun.symm a * basis.equivFun.symm b := by
  apply basis.equivFun.injective
  ext t
  simp only [LinearEquiv.apply_symm_apply, mulCoeff]
  have ha : basis.equivFun.symm a = ∑ i : Fin d, a i • basis i := by
    rw [Module.Basis.equivFun_symm_apply]
  have hb : basis.equivFun.symm b = ∑ j : Fin d, b j • basis j := by
    rw [Module.Basis.equivFun_symm_apply]
  rw [ha, hb, Finset.sum_mul, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

private def mulPoly {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ)
    (N : ℕ) (p q : Poly d) : Poly d :=
  p.flatMap (fun m₁ => q.map (fun m₂ => (addExp N m₁.1 m₂.1, mulCoeff struct m₁.2 m₂.2)))

private lemma mulPoly_len {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ)
    (N : ℕ) (p q : Poly d) :
    ∀ m ∈ mulPoly struct N p q, m.1.length = N := by
  intro m hm
  simp only [mulPoly, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨m₁, _, m₂, _, rfl⟩ := hm
  exact addExp_length N m₁.1 m₂.1

private lemma evalPoly_append {K : Type} [Field K] [NumberField K] {d : ℕ}
    (basis : Module.Basis (Fin d) ℤ (𝓞 K)) (N : ℕ) (p q : Poly d) (x : Fin N → 𝓞 K) :
    evalPoly basis N (p ++ q) x = evalPoly basis N p x + evalPoly basis N q x := by
  simp [evalPoly]

private lemma evalPoly_mulPoly {K : Type} [Field K] [NumberField K] {d : ℕ}
    (basis : Module.Basis (Fin d) ℤ (𝓞 K)) (N : ℕ) (p q : Poly d) (x : Fin N → 𝓞 K) :
    evalPoly basis N (mulPoly (fun i j => basis.equivFun (basis i * basis j)) N p q) x =
      evalPoly basis N p x * evalPoly basis N q x := by
  induction p with
  | nil => simp [evalPoly, mulPoly]
  | cons m₁ p ih =>
    simp only [mulPoly, List.flatMap_cons] at ih ⊢
    rw [evalPoly_append, ih]
    simp only [evalPoly, List.map_cons, List.sum_cons, add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp
    | cons m₂ q ihq =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ihq]
      congr 1
      rw [eval_mulCoeff]
      have hprod : (∏ i : Fin N, x i ^ (addExp N m₁.1 m₂.1).getD i.val 0) =
          (∏ i : Fin N, x i ^ m₁.1.getD i.val 0) * (∏ i : Fin N, x i ^ m₂.1.getD i.val 0) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [addExp_getD N m₁.1 m₂.1 i.isLt, pow_add]
      rw [hprod]
      ring

private def scalePoly {d : ℕ} (k : ℤ) (p : Poly d) : Poly d :=
  p.map (fun m => (m.1, fun t => k * m.2 t))

private lemma scalePoly_len {d : ℕ} (k : ℤ) (N : ℕ) (p : Poly d)
    (hp : ∀ m ∈ p, m.1.length = N) :
    ∀ m ∈ scalePoly k p, m.1.length = N := by
  intro m hm
  simp only [scalePoly, List.mem_map] at hm
  obtain ⟨m', hm', rfl⟩ := hm
  exact hp m' hm'

private lemma evalPoly_scalePoly {K : Type} [Field K] [NumberField K] {d : ℕ}
    (basis : Module.Basis (Fin d) ℤ (𝓞 K)) (N : ℕ) (k : ℤ) (p : Poly d) (x : Fin N → 𝓞 K) :
    evalPoly basis N (scalePoly k p) x = (k : 𝓞 K) * evalPoly basis N p x := by
  induction p with
  | nil => simp [evalPoly, scalePoly]
  | cons m p ih =>
    simp only [evalPoly, scalePoly, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih]
    congr 1
    have hc : basis.equivFun.symm (fun t => k * m.2 t) = (k : 𝓞 K) * basis.equivFun.symm m.2 := by
      have : (fun t => k * m.2 t) = k • m.2 := rfl
      rw [this, map_smul, zsmul_eq_mul]
    rw [hc, mul_assoc]

private def combinePoly {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ) (c : ℤ)
    (N : ℕ) (p q : Poly d) : Poly d :=
  mulPoly struct N p p ++ scalePoly (-c) (mulPoly struct N q q)

private lemma combinePoly_len {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ) (c : ℤ)
    (N : ℕ) (p q : Poly d) :
    ∀ m ∈ combinePoly struct c N p q, m.1.length = N := by
  intro m hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact mulPoly_len struct N p p m h1
  · exact scalePoly_len (-c) N _ (mulPoly_len struct N q q) m h2

private lemma primrec_mulPoly {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ) :
    Primrec (fun a : ℕ × Poly d × Poly d => mulPoly struct a.1 a.2.1 a.2.2) := by
  unfold mulPoly
  refine Primrec.list_flatMap (Primrec.fst.comp .snd) ?_
  refine Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp .fst)) ?_
  refine Primrec.pair ?_ ?_
  · exact primrec_addExp.comp
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp .fst))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp .fst)) (Primrec.fst.comp .snd)))
  · exact (primrec_mulCoeff struct).comp
      (Primrec.snd.comp (Primrec.snd.comp .fst)) (Primrec.snd.comp .snd)

private lemma primrec_scalePoly {d : ℕ} (k : ℤ) : Primrec (scalePoly (d := d) k) := by
  unfold scalePoly
  refine Primrec.list_map .id ?_
  refine Primrec.pair (Primrec.fst.comp .snd) ?_
  refine primrec_fin_pi fun t => ?_
  exact primrec_int_mul.comp (.const k) (Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const t))

private lemma primrec_combinePoly {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ) (c : ℤ) :
    Primrec (fun a : ℕ × Poly d × Poly d => combinePoly struct c a.1 a.2.1 a.2.2) := by
  unfold combinePoly
  have hp2 : Primrec (fun a : ℕ × Poly d × Poly d => mulPoly struct a.1 a.2.1 a.2.1) :=
    (primrec_mulPoly struct).comp (Primrec.pair .fst (Primrec.pair (Primrec.fst.comp .snd) (Primrec.fst.comp .snd)))
  have hq2 : Primrec (fun a : ℕ × Poly d × Poly d => mulPoly struct a.1 a.2.2 a.2.2) :=
    (primrec_mulPoly struct).comp (Primrec.pair .fst (Primrec.pair (Primrec.snd.comp .snd) (Primrec.snd.comp .snd)))
  exact Primrec.list_append.comp hp2 ((primrec_scalePoly (-c)).comp hq2)

-- ============================================================================
-- Section 4: Compiling input and P copies into a single PolynomialInput degree
-- ============================================================================

private def isValidInput (input : PolynomialInput 1) : Bool :=
  input.2.foldl (fun acc m => acc && decide (m.1.length = input.1)) true

private lemma isValidInput_eq_true (input : PolynomialInput 1) :
    isValidInput input = true ↔ ∀ m ∈ input.2, m.1.length = input.1 := by
  unfold isValidInput
  have hfold : ∀ (l : List (Monomial 1)) (init : Bool),
      l.foldl (fun acc m => acc && decide (m.1.length = input.1)) init = true ↔
        init = true ∧ ∀ m ∈ l, m.1.length = input.1 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons m l ih =>
      intro init
      simp only [List.foldl_cons, ih, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
        forall_eq_or_imp]
      tauto
  simpa using hfold input.2 true

private lemma primrec_isValidInput : Primrec isValidInput := by
  unfold isValidInput
  have hstep : Primrec₂ (fun (input : PolynomialInput 1) (p : Bool × Monomial 1) =>
      p.1 && decide (p.2.1.length = input.1)) := by
    have heq : PrimrecPred (fun p : PolynomialInput 1 × Bool × Monomial 1 =>
        p.2.2.1.length = p.1.1) :=
      Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp .snd)))
        (Primrec.fst.comp .fst)
    have hdec : Primrec (fun p : PolynomialInput 1 × Bool × Monomial 1 =>
        decide (p.2.2.1.length = p.1.1)) :=
      Primrec.ite heq (.const true) (.const false) |>.of_eq fun p => by
        by_cases h : p.2.2.1.length = p.1.1 <;> simp [h]
    exact (Primrec.and.comp (Primrec.fst.comp .snd) hdec).of_eq fun p => rfl
  exact Primrec.list_foldl (Primrec.snd : Primrec (fun x : PolynomialInput 1 => x.2)) (.const true) hstep

private def liftInput {d : ℕ} (oneVec : Fin d → ℤ) (r : ℕ) (input : PolynomialInput 1) : Poly d :=
  input.2.map (fun m => (m.1 ++ zerosList (input.1 * r), fun t => m.2 0 * oneVec t))

private lemma primrec_liftInput {d : ℕ} (oneVec : Fin d → ℤ) (r : ℕ) :
    Primrec (liftInput oneVec r) := by
  unfold liftInput
  refine Primrec.list_map .snd ?_
  refine Primrec.pair ?_ ?_
  · exact Primrec.list_append.comp (Primrec.fst.comp .snd)
      (primrec_zerosList.comp (Primrec.nat_mul.comp (Primrec.fst.comp .fst) (.const r)))
  · refine primrec_fin_pi fun t => ?_
    exact primrec_int_mul.comp (Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const 0)) (.const (oneVec t))

private def embedPMonomial {d : ℕ} (r n i : ℕ) (t : ℕ × List ℕ × (Fin d → ℤ)) : Monomial d :=
  (zerosList i ++ [t.1] ++ zerosList (n - 1 - i) ++ zerosList (i * r) ++ t.2.1 ++
    zerosList ((n - 1 - i) * r), t.2.2)

private lemma embedPMonomial_length {d : ℕ} {r n i : ℕ} (hi : i < n)
    {t : ℕ × List ℕ × (Fin d → ℤ)} (ht : t.2.1.length = r) :
    (embedPMonomial r n i t).1.length = n + n * r := by
  simp only [embedPMonomial, List.length_append, zerosList_length, List.length_cons,
    List.length_nil, ht]
  have h1 : i + 1 + (n - 1 - i) = n := by omega
  have h2 : i * r + r + (n - 1 - i) * r = n * r := by
    have : i * r + r + (n - 1 - i) * r = (i + 1 + (n - 1 - i)) * r := by ring
    rw [this, h1]
  omega

private def copyP {d : ℕ} (r : ℕ) (pTerms : List (ℕ × List ℕ × (Fin d → ℤ))) (n i : ℕ) : Poly d :=
  pTerms.map (embedPMonomial r n i)

private lemma primrec_copyP {d : ℕ} (r : ℕ) (pTerms : List (ℕ × List ℕ × (Fin d → ℤ))) :
    Primrec₂ (copyP r pTerms) := by
  unfold copyP
  refine Primrec.list_map (.const pTerms) ?_
  unfold embedPMonomial
  have hn : Primrec (fun p : (ℕ × ℕ) × ℕ × List ℕ × (Fin d → ℤ) => p.1.1) :=
    Primrec.fst.comp .fst
  have hi : Primrec (fun p : (ℕ × ℕ) × ℕ × List ℕ × (Fin d → ℤ) => p.1.2) :=
    Primrec.snd.comp .fst
  have hrem : Primrec (fun p : (ℕ × ℕ) × ℕ × List ℕ × (Fin d → ℤ) => p.1.1 - 1 - p.1.2) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp hn (.const 1)) hi
  have he0 : Primrec (fun p : (ℕ × ℕ) × ℕ × List ℕ × (Fin d → ℤ) => [p.2.1]) :=
    Primrec.list_cons.comp (Primrec.fst.comp .snd) (.const [])
  have hey : Primrec (fun p : (ℕ × ℕ) × ℕ × List ℕ × (Fin d → ℤ) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have h1 := Primrec.list_append.comp (primrec_zerosList.comp hi) he0
  have h2 := Primrec.list_append.comp h1 (primrec_zerosList.comp hrem)
  have h3 := Primrec.list_append.comp h2 (primrec_zerosList.comp (Primrec.nat_mul.comp hi (.const r)))
  have h4 := Primrec.list_append.comp h3 hey
  have h5 := Primrec.list_append.comp h4 (primrec_zerosList.comp (Primrec.nat_mul.comp hrem (.const r)))
  exact Primrec.pair h5 (Primrec.snd.comp (Primrec.snd.comp .snd))

private def compile {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ) (c : ℤ)
    (oneVec : Fin d → ℤ) (r : ℕ) (pTerms : List (ℕ × List ℕ × (Fin d → ℤ)))
    (input : PolynomialInput 1) : PolynomialInput d :=
  if isValidInput input then
    let n := input.1
    let N := n + n * r
    let base := liftInput oneVec r input
    let combined := (List.range n).foldl
      (fun acc i => combinePoly struct c N acc (copyP r pTerms n i)) base
    (N, combined)
  else
    (0, [([], oneVec)])

private lemma primrec_compile {d : ℕ} (struct : Fin d → Fin d → Fin d → ℤ) (c : ℤ)
    (oneVec : Fin d → ℤ) (r : ℕ) (pTerms : List (ℕ × List ℕ × (Fin d → ℤ))) :
    Primrec (compile struct c oneVec r pTerms) := by
  have hN : Primrec (fun input : PolynomialInput 1 => input.1 + input.1 * r) :=
    Primrec.nat_add.comp .fst (Primrec.nat_mul.comp .fst (.const r))
  have hcomb : Primrec (fun input : PolynomialInput 1 =>
      (List.range input.1).foldl
        (fun acc i => combinePoly struct c (input.1 + input.1 * r) acc (copyP r pTerms input.1 i))
        (liftInput oneVec r input)) := by
    have hstep : Primrec₂ (fun (input : PolynomialInput 1) (p : Poly d × ℕ) =>
        combinePoly struct c (input.1 + input.1 * r) p.1 (copyP r pTerms input.1 p.2)) := by
      have harg : Primrec (fun x : PolynomialInput 1 × (Poly d × ℕ) =>
          (x.1.1 + x.1.1 * r, x.2.1, copyP r pTerms x.1.1 x.2.2)) :=
        Primrec.pair (hN.comp .fst)
          (Primrec.pair (Primrec.fst.comp .snd)
            ((primrec_copyP r pTerms).comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd)))
      exact (primrec_combinePoly struct c).comp harg
    exact Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.fst : Primrec (fun x : PolynomialInput 1 => x.1)))
      (primrec_liftInput oneVec r) hstep
  have hbranch := Primrec.pair hN hcomb
  have hpred : PrimrecPred (fun input : PolynomialInput 1 => isValidInput input = true) :=
    Primrec.eq.comp primrec_isValidInput (.const true)
  exact (Primrec.ite hpred hbranch (.const (0, [([], oneVec)]))).of_eq fun input => by
    unfold compile
    by_cases h : isValidInput input = true <;> simp [h]

-- ============================================================================
-- Section 5: Evaluation correctness of liftInput, copyP, and compile
-- ============================================================================

private lemma eval_liftInput {K : Type} [Field K] [NumberField K] {d : ℕ}
    (basis : Module.Basis (Fin d) ℤ (𝓞 K)) (r : ℕ) (input : PolynomialInput 1)
    (hlen : ∀ m ∈ input.2, m.1.length = input.1)
    (z : Fin (input.1 + input.1 * r) → 𝓞 K) :
    evalPoly basis (input.1 + input.1 * r) (liftInput (basis.equivFun 1) r input) z =
      (input.2.map (fun m =>
        (m.2 0 : 𝓞 K) * ∏ i : Fin input.1, z ⟨i.val, by omega⟩ ^ m.1.getD i.val 0)).sum := by
  unfold evalPoly liftInput
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hml : m.1.length = input.1 := hlen m hm
  simp only [Function.comp_apply]
  have hc : basis.equivFun.symm (fun t => m.2 0 * basis.equivFun 1 t) = (m.2 0 : 𝓞 K) := by
    have : (fun t => m.2 0 * basis.equivFun 1 t) = m.2 0 • basis.equivFun 1 := rfl
    rw [this, map_smul, LinearEquiv.symm_apply_apply, zsmul_eq_mul, mul_one]
  rw [hc]
  congr 1
  -- Split product over Fin (n + n * r) into < n and >= n
  let e : Fin (input.1 + input.1 * r) ≃ Fin input.1 ⊕ Fin (input.1 * r) := finSumFinEquiv.symm
  rw [← Equiv.prod_comp e.symm]
  rw [Fintype.prod_sum_type]
  have hright : (∏ j : Fin (input.1 * r),
      z (e.symm (Sum.inr j)) ^ (m.1 ++ zerosList (input.1 * r)).getD (e.symm (Sum.inr j)).val 0) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    have hidx : (e.symm (Sum.inr j)).val = input.1 + j.val := by simp [e]
    rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hml,
      Nat.add_sub_cancel_left]
    have hz : (zerosList (input.1 * r))[j.val]?.getD 0 = 0 := by
      rw [← List.getD_eq_getElem?_getD]; exact zerosList_getD _ _
    rw [hz, pow_zero]
  rw [hright, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hidx : (e.symm (Sum.inl i)).val = i.val := by simp [e]
  have hfin : e.symm (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext hidx
  rw [hfin]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i.val < m.1.length by omega)]

private lemma list_getD_append {l₁ l₂ : List ℕ} (k : ℕ) :
    (l₁ ++ l₂).getD k 0 = if k < l₁.length then l₁.getD k 0 else l₂.getD (k - l₁.length) 0 := by
  by_cases h : k < l₁.length
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.not_lt.mp h)]

private lemma embedPMonomial_getD {d : ℕ} {r n i : ℕ} (hi : i < n)
    {t : ℕ × List ℕ × (Fin d → ℤ)} (ht : t.2.1.length = r) {k : ℕ} (_hk : k < n + n * r) :
    (embedPMonomial r n i t).1.getD k 0 =
      if k = i then t.1
      else if n + i * r ≤ k ∧ k < n + i * r + r then t.2.1.getD (k - (n + i * r)) 0
      else 0 := by
  unfold embedPMonomial
  simp only [list_getD_append, zerosList_length, zerosList_getD, List.length_append,
    List.length_cons, List.length_nil, ht]
  have hlen_n : i + 1 + (n - 1 - i) = n := by omega
  rw [hlen_n]
  by_cases h1 : k < i
  · have hne : k ≠ i := by omega
    have h2 : k < n := by omega
    have h3 : k < n + i * r := by omega
    have h4 : k < n + i * r + r := by omega
    have h5 : k < i + 1 := by omega
    simp [h1, hne, h2, h3, h4, h5]
  · by_cases h2 : k = i
    · subst h2
      have h3 : k < n := hi
      have h4 : k < n + k * r := by omega
      have h5 : k < n + k * r + r := by omega
      have h6 : k < k + 1 := by omega
      simp [h3, h4, h5, h6]
    · by_cases h3 : k < n
      · have h4 : k < n + i * r := by omega
        have h5 : k < n + i * r + r := by omega
        have hnot1 : ¬ k < i + 1 := by omega
        simp [h2, h3, h4, h5, hnot1]
      · by_cases h4 : k < n + i * r
        · have h5 : k < n + i * r + r := by omega
          simp [h2, h3, h4, h5]
        · by_cases h5 : k < n + i * r + r
          · have hlt : n + i * r ≤ k ∧ k < n + i * r + r := ⟨by omega, h5⟩
            simp [h2, h4, h5, hlt]
          · simp [h2, h5]

private lemma eval_copyP_monomial {K : Type} [Field K] [NumberField K] {d : ℕ}
    {r n i : ℕ} (hi : i < n) {t : ℕ × List ℕ × (Fin d → ℤ)} (ht : t.2.1.length = r)
    (z : Fin (n + n * r) → 𝓞 K) :
    (∏ k : Fin (n + n * r), z k ^ (embedPMonomial r n i t).1.getD k.val 0) =
      z ⟨i, by omega⟩ ^ t.1 *
        ∏ j : Fin r, z ⟨n + i * r + j.val, by
          have : (i + 1) * r ≤ n * r := Nat.mul_le_mul_right r (by omega)
          have : i * r + r = (i + 1) * r := by ring
          omega⟩ ^ t.2.1.getD j.val 0 := by
  let idxI : Fin (n + n * r) := ⟨i, by omega⟩
  let idxY : Fin r → Fin (n + n * r) := fun j => ⟨n + i * r + j.val, by
    have : (i + 1) * r ≤ n * r := Nat.mul_le_mul_right r (by omega)
    have : i * r + r = (i + 1) * r := by ring
    omega⟩
  let S : Finset (Fin (n + n * r)) := insert idxI (Finset.univ.image idxY)
  have hprod_S : (∏ k : Fin (n + n * r), z k ^ (embedPMonomial r n i t).1.getD k.val 0) =
      ∏ k ∈ S, z k ^ (embedPMonomial r n i t).1.getD k.val 0 := by
    symm
    refine Finset.prod_subset (Finset.subset_univ S) fun k _ hk => ?_
    rw [embedPMonomial_getD hi ht k.isLt]
    have hne : k.val ≠ i := fun h => hk (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hny : ¬ (n + i * r ≤ k.val ∧ k.val < n + i * r + r) := by
      rintro ⟨h1, h2⟩
      apply hk
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k.val - (n + i * r), by omega⟩,
        Finset.mem_univ _, Fin.ext (by dsimp [idxY]; omega)⟩)
    simp [hne, hny]
  rw [hprod_S]
  have hnotmem : idxI ∉ Finset.univ.image idxY := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have := congrArg Fin.val hj
    dsimp [idxI, idxY] at this
    omega
  rw [Finset.prod_insert hnotmem]
  have hI : z idxI ^ (embedPMonomial r n i t).1.getD idxI.val 0 = z idxI ^ t.1 := by
    rw [embedPMonomial_getD hi ht idxI.isLt]
    simp [idxI]
  rw [hI]
  congr 1
  have hinj : Function.Injective idxY := by
    intro j₁ j₂ h
    have := congrArg Fin.val h
    dsimp [idxY] at this
    exact Fin.ext (by omega)
  rw [Finset.prod_image (fun j₁ _ j₂ _ h => hinj h)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [embedPMonomial_getD hi ht (idxY j).isLt]
  have hne : (idxY j).val ≠ i := by dsimp [idxY]; omega
  have hmem : n + i * r ≤ (idxY j).val ∧ (idxY j).val < n + i * r + r := by
    dsimp [idxY]; omega
  have hsub : (idxY j).val - (n + i * r) = j.val := by dsimp [idxY]; omega
  simp [hne, hmem, hsub]
  rfl

private lemma serialize_mvPoly {K : Type} [Field K] [NumberField K] {d : ℕ}
    (basis : Module.Basis (Fin d) ℤ (𝓞 K)) (r : ℕ)
    (P : MvPolynomial (Option (Fin r)) (𝓞 K)) :
    ∃ pTerms : List (ℕ × List ℕ × (Fin d → ℤ)),
      (∀ t ∈ pTerms, t.2.1.length = r) ∧
      ∀ (a : 𝓞 K) (y : Fin r → 𝓞 K),
        MvPolynomial.eval (fun j : Option (Fin r) => Option.elim j a y) P =
          (pTerms.map (fun t =>
            basis.equivFun.symm t.2.2 * (a ^ t.1 * ∏ j : Fin r, y j ^ t.2.1.getD j.val 0))).sum := by
  classical
  let sList := P.support.toList
  let toTerm : (Option (Fin r) →₀ ℕ) → (ℕ × List ℕ × (Fin d → ℤ)) := fun e =>
    (e none, List.ofFn (fun j : Fin r => e (some j)), basis.equivFun (P.coeff e))
  refine ⟨sList.map toTerm, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨e, _, rfl⟩ := ht
    simp [toTerm]
  · intro a y
    rw [MvPolynomial.eval_eq']
    have hsum_list : (∑ d ∈ P.support, MvPolynomial.coeff d P * ∏ i : Option (Fin r), (Option.elim i a y) ^ d i) =
        (sList.map (fun d => MvPolynomial.coeff d P * ∏ i : Option (Fin r), (Option.elim i a y) ^ d i)).sum := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList P.support, Multiset.map_coe, Multiset.sum_coe]
    rw [hsum_list, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, toTerm, LinearEquiv.symm_apply_apply]
    congr 1
    rw [Fintype.prod_option]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hget : (List.ofFn fun j : Fin r => e (some j)).getD j.val 0 = e (some j) := by
      simp [List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]
    rfl

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2

theorem OMA.solution :
    OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2.H2 := by
  classical
  open scoped NumberField in
  open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold
    OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R2 in
  intro K _ _ degree basis r P
  obtain ⟨p, hp, hcomb_iff⟩ := exists_prime_no_sqrt K degree basis
  obtain ⟨pTerms, hpLen, hpEval⟩ := serialize_mvPoly basis r P
  let struct : Fin degree → Fin degree → Fin degree → ℤ :=
    fun i j => basis.equivFun (basis i * basis j)
  let oneVec : Fin degree → ℤ := basis.equivFun 1
  let φ := compile struct (p : ℤ) oneVec r pTerms
  refine ⟨φ, (primrec_compile struct (p : ℤ) oneVec r pTerms).to_comp, fun input => ?_⟩
  by_cases hval : isValidInput input = true
  · have hlen : ∀ m ∈ input.2, m.1.length = input.1 := (isValidInput_eq_true input).mp hval
    have hphi : φ input =
        (input.1 + input.1 * r,
          (List.range input.1).foldl
            (fun acc i => combinePoly struct (p : ℤ) (input.1 + input.1 * r) acc (copyP r pTerms input.1 i))
            (liftInput oneVec r input)) := by
      simp [φ, compile, hval]
    -- Helper: length and evaluation of the foldl over List.range k
    have hfold_spec : ∀ k ≤ input.1,
        (∀ m ∈ (List.range k).foldl
            (fun acc i => combinePoly struct (p : ℤ) (input.1 + input.1 * r) acc (copyP r pTerms input.1 i))
            (liftInput oneVec r input), m.1.length = input.1 + input.1 * r) ∧
        ∀ z : Fin (input.1 + input.1 * r) → 𝓞 K,
          evalPoly basis (input.1 + input.1 * r)
            ((List.range k).foldl
              (fun acc i => combinePoly struct (p : ℤ) (input.1 + input.1 * r) acc (copyP r pTerms input.1 i))
              (liftInput oneVec r input)) z = 0 ↔
          evalPoly basis (input.1 + input.1 * r) (liftInput oneVec r input) z = 0 ∧
            ∀ i : Fin input.1, i.val < k →
              evalPoly basis (input.1 + input.1 * r) (copyP r pTerms input.1 i.val) z = 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        constructor
        · intro m hm
          simp only [List.range_zero, List.foldl_nil, liftInput, List.mem_map] at hm
          obtain ⟨m', hm', rfl⟩ := hm
          simp [List.length_append, hlen m' hm', zerosList_length]
        · intro z
          simp
      | succ k ih =>
        intro hk
        obtain ⟨ih_len, ih_eval⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        constructor
        · exact combinePoly_len struct (p : ℤ) (input.1 + input.1 * r) _ _
        · intro z
          have hcomb_eval : evalPoly basis (input.1 + input.1 * r)
              (combinePoly struct (p : ℤ) (input.1 + input.1 * r)
                ((List.range k).foldl
                  (fun acc i => combinePoly struct (p : ℤ) (input.1 + input.1 * r) acc (copyP r pTerms input.1 i))
                  (liftInput oneVec r input))
                (copyP r pTerms input.1 k)) z =
              (evalPoly basis (input.1 + input.1 * r)
                ((List.range k).foldl
                  (fun acc i => combinePoly struct (p : ℤ) (input.1 + input.1 * r) acc (copyP r pTerms input.1 i))
                  (liftInput oneVec r input)) z) ^ 2 -
              (p : 𝓞 K) * (evalPoly basis (input.1 + input.1 * r) (copyP r pTerms input.1 k) z) ^ 2 := by
            dsimp only [combinePoly]
            rw [evalPoly_append, evalPoly_mulPoly, evalPoly_scalePoly, evalPoly_mulPoly]
            push_cast
            ring
          rw [hcomb_eval, hcomb_iff, ih_eval z]
          constructor
          · rintro ⟨⟨hbase, hlt⟩, hk_eq⟩
            refine ⟨hbase, fun i hi => ?_⟩
            by_cases hki : i.val < k
            · exact hlt i hki
            · have : i.val = k := by omega
              rw [this]; exact hk_eq
          · rintro ⟨hbase, hall⟩
            exact ⟨⟨hbase, fun i hi => hall i (by omega)⟩, hall ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
    obtain ⟨hres_len, hres_eval⟩ := hfold_spec input.1 (le_refl _)
    have hcopy_eval : ∀ (i : Fin input.1) (z : Fin (input.1 + input.1 * r) → 𝓞 K),
        evalPoly basis (input.1 + input.1 * r) (copyP r pTerms input.1 i.val) z =
          MvPolynomial.eval (fun j : Option (Fin r) =>
            Option.elim j (z ⟨i.val, by omega⟩) (fun j' => z ⟨input.1 + i.val * r + j'.val, by
              have : (i.val + 1) * r ≤ input.1 * r := Nat.mul_le_mul_right r (by omega)
              have : i.val * r + r = (i.val + 1) * r := by ring
              omega⟩)) P := by
      intro i z
      rw [hpEval]
      unfold evalPoly copyP
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply]
      rw [eval_copyP_monomial i.isLt (hpLen t ht) z]
      rfl
    unfold HasIntegralSolution
    rw [hphi]
    dsimp only
    constructor
    · rintro ⟨_, x, hy, hxsum⟩
      choose y hy_eq using hy
      refine ⟨hres_len, ?_⟩
      let z : Fin (input.1 + input.1 * r) → 𝓞 K := fun k =>
        if hk : k.val < input.1 then x ⟨k.val, hk⟩
        else if hr : 0 < r then
          y ⟨(k.val - input.1) / r, Nat.div_lt_of_lt_mul (show k.val - input.1 < r * input.1 by
              have : r * input.1 = input.1 * r := mul_comm r input.1
              omega)⟩
            ⟨(k.val - input.1) % r, Nat.mod_lt _ hr⟩
        else 0
      refine ⟨z, ?_⟩
      change evalPoly basis (input.1 + input.1 * r) _ z = 0
      rw [hres_eval z]
      constructor
      · rw [eval_liftInput basis r input hlen z]
        have hz_x : ∀ i : Fin input.1, z ⟨i.val, by omega⟩ = x i := fun i => by
          simp [z, i.isLt]
        simp_rw [hz_x]
        exact hxsum
      · intro i _
        rw [hcopy_eval i z]
        have hz_x : z ⟨i.val, by omega⟩ = x i := by simp [z, i.isLt]
        have hz_y : (fun j' : Fin r => z ⟨input.1 + i.val * r + j'.val, by
            have : (i.val + 1) * r ≤ input.1 * r := Nat.mul_le_mul_right r (by omega)
            have : i.val * r + r = (i.val + 1) * r := by ring
            omega⟩) = y i := by
          funext j'
          have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; subst h; exact j'.elim0)
          have hnotlt : ¬ input.1 + i.val * r + j'.val < input.1 := by omega
          have hsub : input.1 + i.val * r + j'.val - input.1 = j'.val + i.val * r := by omega
          have hdiv : (j'.val + i.val * r) / r = i.val := by
            rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt j'.isLt, zero_add]
          have hmod : (j'.val + i.val * r) % r = j'.val := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt]
          dsimp only [z]
          rw [dif_neg hnotlt, dif_pos hr]
          congr 1
          · exact Fin.ext (by dsimp only; rw [hsub, hdiv])
          · exact Fin.ext (by dsimp only; rw [hsub, hmod])
        rw [hz_x, hz_y]
        exact hy_eq i
    · rintro ⟨_, z, hz⟩
      change evalPoly basis (input.1 + input.1 * r) _ z = 0 at hz
      rw [hres_eval z] at hz
      obtain ⟨hbase, hall⟩ := hz
      refine ⟨hlen, fun i => z ⟨i.val, by omega⟩, fun i => ?_, ?_⟩
      · refine ⟨fun j' => z ⟨input.1 + i.val * r + j'.val, by
          have : (i.val + 1) * r ≤ input.1 * r := Nat.mul_le_mul_right r (by omega)
          have : i.val * r + r = (i.val + 1) * r := by ring
          omega⟩, ?_⟩
        rw [← hcopy_eval i z]
        exact hall i i.isLt
      · rwa [eval_liftInput basis r input hlen z] at hbase
  · have hnotlen : ¬ ∀ m ∈ input.2, m.1.length = input.1 := by
      intro h
      exact hval ((isValidInput_eq_true input).mpr h)
    have hphi : φ input = (0, [([], oneVec)]) := by
      simp [φ, compile, hval]
    constructor
    · rintro ⟨hlen, _⟩
      exact absurd hlen hnotlen
    · intro hsol
      exfalso
      unfold HasIntegralSolution at hsol
      rw [hphi] at hsol
      obtain ⟨_, _, hx⟩ := hsol
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finset.univ_eq_empty, Finset.prod_empty, mul_one, oneVec,
        LinearEquiv.symm_apply_apply] at hx
      exact one_ne_zero hx
