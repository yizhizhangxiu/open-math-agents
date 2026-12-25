import OMAStatements.S_mo_366960
import Mathlib

open OMA.S_mo_366960

theorem OMA.solution : type_of% @OMA.S_mo_366960.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _
    refine ⟨?_, TrivSqZeroExt.inr_mul_inr (R := K) (M := K) 1 1⟩
    intro h0
    have := congrArg TrivSqZeroExt.snd h0
    simp at this
  · intro K R _ _ _ p
    let toDeriv : LiftPoint p → PointDeriv p := fun ⟨φ, hfst⟩ =>
      ⟨{ toFun := fun r => (φ r).snd
         map_add' := fun a b => by rw [map_add]; rfl
         map_smul' := fun c a => by
           rw [map_smul, RingHom.id_apply]
           change (c • φ a).snd = c • (φ a).snd
           rfl },
       fun a b => by
         change (φ (a * b)).snd = p a * (φ b).snd + p b * (φ a).snd
         rw [map_mul, TrivSqZeroExt.snd_mul, hfst a, hfst b]
         change p a * (φ b).snd + (φ a).snd * p b = p a * (φ b).snd + p b * (φ a).snd
         ring⟩
    let ofDeriv : PointDeriv p → LiftPoint p := fun ⟨D, hleib⟩ =>
      ⟨{ toFun := fun r => TrivSqZeroExt.inl (p r) + TrivSqZeroExt.inr (D r)
         map_one' := by
           apply TrivSqZeroExt.ext
           · simp
           · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
               zero_add, TrivSqZeroExt.snd_one]
             have h1 := hleib 1 1
             simp only [mul_one, map_one, one_mul] at h1
             exact (add_left_cancel ((add_zero _).trans h1)).symm
         map_mul' := fun a b => by
           apply TrivSqZeroExt.ext
           · simp [TrivSqZeroExt.fst_mul, map_mul]
           · simp [TrivSqZeroExt.snd_mul, hleib a b]; ring
         map_zero' := by
           apply TrivSqZeroExt.ext <;> simp
         map_add' := fun a b => by
           apply TrivSqZeroExt.ext <;> simp [map_add] <;> ring
         commutes' := fun c => by
           apply TrivSqZeroExt.ext
           · simp [Algebra.algebraMap_eq_smul_one]
           · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
               zero_add, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
             have h1 : D 1 = 0 := by
               have := hleib 1 1
               simp only [mul_one, map_one, one_mul] at this
               exact (add_left_cancel ((add_zero _).trans this)).symm
             rw [h1, mul_zero]; simp },
       fun r => by simp⟩
    refine ⟨{
      toFun := toDeriv
      invFun := ofDeriv
      left_inv := fun ⟨φ, hfst⟩ => Subtype.ext (AlgHom.ext fun r => by
        apply TrivSqZeroExt.ext
        · simp [ofDeriv, toDeriv, hfst r]
        · simp [ofDeriv, toDeriv])
      right_inv := fun ⟨D, hleib⟩ => Subtype.ext (LinearMap.ext fun r => by
        simp [ofDeriv, toDeriv]) }⟩
  · intro K _ a
    let p : Polynomial K →ₐ[K] K := Polynomial.aeval a
    have hD_eq : ∀ (D : PointDeriv p) (f : Polynomial K),
        D.1 f = D.1 Polynomial.X * f.derivative.eval a := by
      intro ⟨D, hleib⟩ f
      change D f = D Polynomial.X * f.derivative.eval a
      induction f using Polynomial.induction_on' with
      | add f1 f2 ih1 ih2 =>
        rw [map_add, ih1, ih2, Polynomial.derivative_add, Polynomial.eval_add, mul_add]
      | monomial n c =>
        have hXpow : ∀ k : ℕ, D (Polynomial.X ^ k) =
            D Polynomial.X * ((k : K) * a ^ (k - 1)) := by
          intro k
          induction k with
          | zero =>
            have h1 : D 1 = 0 := by
              have := hleib 1 1
              simp only [mul_one, map_one, one_mul] at this
              exact (add_left_cancel ((add_zero _).trans this)).symm
            simp [h1]
          | succ k ih =>
            rw [pow_succ, hleib (Polynomial.X ^ k) Polynomial.X, ih]
            simp only [p, map_pow, Polynomial.aeval_X]
            cases k with
            | zero => simp
            | succ k =>
              push_cast
              have hpow : a ^ (k + 1) = a * a ^ k := pow_succ' a k
              rw [hpow]; ring
        rw [← Polynomial.C_mul_X_pow_eq_monomial, show Polynomial.C c * Polynomial.X ^ n = c • Polynomial.X ^ n by
          rw [Algebra.smul_def]; rfl, map_smul, smul_eq_mul, hXpow n,
          show c • (Polynomial.X ^ n : Polynomial K) = Polynomial.C c * Polynomial.X ^ n by
            rw [Algebra.smul_def]; rfl,
          Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        ring
    let mkDeriv : K → PointDeriv p := fun v =>
      ⟨{ toFun := fun f => v * f.derivative.eval a
         map_add' := fun f1 f2 => by
           rw [Polynomial.derivative_add, Polynomial.eval_add, mul_add]
         map_smul' := fun c f => by
           rw [Polynomial.derivative_smul, Polynomial.eval_smul, RingHom.id_apply,
             smul_eq_mul, smul_eq_mul]; ring },
       fun f1 f2 => by
         change v * (f1 * f2).derivative.eval a =
           p f1 * (v * f2.derivative.eval a) + p f2 * (v * f1.derivative.eval a)
         rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
         simp only [p, Polynomial.aeval_def, Polynomial.eval, Algebra.algebraMap_self]
         ring⟩
    let ePD : PointDeriv p ≃ K :=
      { toFun := fun D => D.1 Polynomial.X
        invFun := mkDeriv
        left_inv := fun D => Subtype.ext (LinearMap.ext fun f => (hD_eq D f).symm)
        right_inv := fun v => by simp [mkDeriv] }
    let eLP : LiftPoint p ≃ PointDeriv p :=
      { toFun := fun ⟨φ, hfst⟩ =>
          ⟨{ toFun := fun r => (φ r).snd
             map_add' := fun x y => by rw [map_add]; rfl
             map_smul' := fun c x => by
               rw [map_smul, RingHom.id_apply]
               change (c • φ x).snd = c • (φ x).snd
               rfl },
           fun x y => by
             change (φ (x * y)).snd = p x * (φ y).snd + p y * (φ x).snd
             rw [map_mul, TrivSqZeroExt.snd_mul, hfst x, hfst y]
             change p x * (φ y).snd + (φ x).snd * p y = p x * (φ y).snd + p y * (φ x).snd
             ring⟩
        invFun := fun ⟨D, hleib⟩ =>
          ⟨{ toFun := fun r => TrivSqZeroExt.inl (p r) + TrivSqZeroExt.inr (D r)
             map_one' := by
               apply TrivSqZeroExt.ext
               · simp
               · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
                   zero_add, TrivSqZeroExt.snd_one]
                 have := hleib 1 1
                 simp only [mul_one, map_one, one_mul] at this
                 exact (add_left_cancel ((add_zero _).trans this)).symm
             map_mul' := fun x y => by
               apply TrivSqZeroExt.ext
               · simp [TrivSqZeroExt.fst_mul, map_mul]
               · simp [TrivSqZeroExt.snd_mul, hleib x y]; ring
             map_zero' := by apply TrivSqZeroExt.ext <;> simp
             map_add' := fun x y => by apply TrivSqZeroExt.ext <;> simp [map_add] <;> ring
             commutes' := fun c => by
               apply TrivSqZeroExt.ext
               · simp [p, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
               · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
                   zero_add, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
                 have h1 : D 1 = 0 := by
                   have := hleib 1 1
                   simp only [mul_one, map_one, one_mul] at this
                   exact (add_left_cancel ((add_zero _).trans this)).symm
                 rw [h1, mul_zero]; simp },
           fun r => by simp⟩
        left_inv := fun ⟨φ, hfst⟩ => Subtype.ext (AlgHom.ext fun r => by
          apply TrivSqZeroExt.ext
          · simp [hfst r]
          · simp)
        right_inv := fun ⟨D, _⟩ => Subtype.ext (LinearMap.ext fun r => by simp) }
    exact ⟨eLP.trans ePD⟩
