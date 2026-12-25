import OMAStatements.S_mo_121094
import Mathlib

open OMA.S_mo_121094

private lemma toep_mul {k : Type*} [CommRing k] (a b c d : k) :
    toep k a b * toep k c d = toep k (a * c) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [toep, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma toep_one {k : Type*} [Ring k] : toep k 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toep]

private lemma toep_comm {k : Type*} [CommRing k] (a b : k) :
    toep k a b * nilN k = nilN k * toep k a b := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toep, nilN, Matrix.mul_apply, Fin.sum_univ_two]

private lemma toep_det {k : Type*} [CommRing k] (a b : k) :
    Matrix.det (toep k a b) = a * a := by
  simp [Matrix.det_fin_two, toep]

theorem OMA.solution : type_of% @OMA.S_mo_121094.main := by
  intro k _
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [nilN, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 0) h
    simp [nilN] at h10
  · intro M
    constructor
    · intro h
      have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 0) h
      have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 1 0) h
      simp [nilN, Matrix.mul_apply] at h00 h10
      refine ⟨M 0 0, M 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp only [toep, Matrix.of_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        ↓reduceIte, and_false, and_self, and_true, h00, h10]
    · rintro ⟨a, b, rfl⟩
      exact toep_comm a b
  · intro a b
    rw [Matrix.isUnit_iff_isUnit_det, toep_det, isUnit_iff_ne_zero]
    exact mul_self_ne_zero
  · let toGL : kˣ × Multiplicative k → Matrix.GeneralLinearGroup (Fin 2) k :=
      fun ⟨a, b⟩ =>
        { val := toep k (a : k) ((a : k) * Multiplicative.toAdd b)
          inv := toep k (a⁻¹ : kˣ) (-((a⁻¹ : kˣ) : k) * Multiplicative.toAdd b)
          val_inv := by
            rw [toep_mul, show (a : k) * (a⁻¹ : kˣ) = 1 from a.mul_inv]
            have h2 : (a : k) * (-((a⁻¹ : kˣ) : k) * Multiplicative.toAdd b) +
                (a : k) * Multiplicative.toAdd b * ((a⁻¹ : kˣ) : k) = 0 := by ring
            rw [h2, toep_one]
          inv_val := by
            rw [toep_mul, show ((a⁻¹ : kˣ) : k) * (a : k) = 1 from a.inv_mul]
            have h2 : ((a⁻¹ : kˣ) : k) * ((a : k) * Multiplicative.toAdd b) +
                (-((a⁻¹ : kˣ) : k) * Multiplicative.toAdd b) * (a : k) = 0 := by ring
            rw [h2, toep_one] }
    let φ : (kˣ × Multiplicative k) →* autFSub k :=
      { toFun := fun p => ⟨toGL p, toep_comm _ _⟩
        map_one' := by
          apply Subtype.ext; apply Units.ext
          change toep k ((1 : kˣ) : k) (((1 : kˣ) : k) * Multiplicative.toAdd (1 : Multiplicative k)) = 1
          simp [toep_one]
        map_mul' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
          apply Subtype.ext; apply Units.ext
          change toep k ((a1 * a2 : kˣ) : k) (((a1 * a2 : kˣ) : k) * Multiplicative.toAdd (b1 * b2)) =
            toep k (a1 : k) ((a1 : k) * Multiplicative.toAdd b1) *
              toep k (a2 : k) ((a2 : k) * Multiplicative.toAdd b2)
          rw [toep_mul]
          refine congrArg₂ (toep k) ?_ ?_
          · simp
          · change (a1 : k) * (a2 : k) * (Multiplicative.toAdd b1 + Multiplicative.toAdd b2) = _
            ring }
    refine ⟨φ, ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      have hm := congrArg (fun x => ((x.1 : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) hm
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 0) hm
      simp [φ, toGL, toep] at h00 h10
      have ha : a1 = a2 := Units.ext h00
      subst ha
      have hb : Multiplicative.toAdd b1 = Multiplicative.toAdd b2 :=
        mul_left_cancel₀ a1.ne_zero h10
      exact Prod.ext rfl (Multiplicative.toAdd.injective hb)
    · rintro ⟨g, hcomm⟩
      have hg_comm : (g : Matrix (Fin 2) (Fin 2) k) * nilN k =
          nilN k * (g : Matrix (Fin 2) (Fin 2) k) := hcomm
      have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 0) hg_comm
      have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 1 0) hg_comm
      simp [nilN, Matrix.mul_apply] at h00 h10
      have hg_eq : (g : Matrix (Fin 2) (Fin 2) k) = toep k (g.val 0 0) (g.val 1 0) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp only [toep, Matrix.of_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          ↓reduceIte, and_false, and_self, and_true, h00, h10]
      have hunit : IsUnit (toep k (g.val 0 0) (g.val 1 0)) := by
        rw [← hg_eq]; exact g.isUnit
      have ha_ne : g.val 0 0 ≠ 0 := by
        rw [Matrix.isUnit_iff_isUnit_det, toep_det, isUnit_iff_ne_zero] at hunit
        exact fun h => hunit (by simp [h])
      refine ⟨(Units.mk0 (g.val 0 0) ha_ne, Multiplicative.ofAdd ((g.val 0 0)⁻¹ * g.val 1 0)), ?_⟩
      apply Subtype.ext; apply Units.ext
      change toep k (g.val 0 0) (g.val 0 0 * ((g.val 0 0)⁻¹ * g.val 1 0)) = g.val
      rw [mul_inv_cancel_left₀ ha_ne]
      exact hg_eq.symm
  · let S : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j => if i = j then 0 else 1
    refine ⟨S, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det]
      simp [Matrix.det_fin_two, S]
    · intro h
      have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 0) h
      simp [S, nilN, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro hcomm
    let A : Matrix.GeneralLinearGroup (Fin 2) k :=
      { val := Matrix.of fun i j => if i = j then 0 else 1
        inv := Matrix.of fun i j => if i = j then 0 else 1
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
    let B : Matrix.GeneralLinearGroup (Fin 2) k :=
      { val := toep k 1 1
        inv := toep k 1 (-1)
        val_inv := by rw [toep_mul]; simp [toep_one]
        inv_val := by rw [toep_mul]; simp [toep_one] }
    have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) k => g.val 0 0) (hcomm A B)
    simp [A, B, toep, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro t ht
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagT, Matrix.mul_apply, Fin.sum_univ_two, ht]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagT, Matrix.mul_apply, Fin.sum_univ_two, ht]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagT, nilN, Matrix.mul_apply, Fin.sum_univ_two, ht]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagT, nilN, Matrix.mul_apply, Fin.sum_univ_two]
  · intro M; simp
