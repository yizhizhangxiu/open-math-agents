import OMAStatements.S_mo_259258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259258.main := by
  intro p n hp hn
  dsimp only
  let ρ : ℤ_[p]ˣ →* (ZMod (p ^ n))ˣ := Units.map (PadicInt.toZModPow n).toMonoidHom
  have hker : ∀ u : ℤ_[p]ˣ, u ∈ ρ.ker ↔ ∃ a : ℤ_[p], u.1 = 1 + (p : ℤ_[p]) ^ n * a := by
    intro u
    constructor
    · intro hu
      have h1 : PadicInt.toZModPow n u.1 = 1 := congrArg Units.val hu
      have h0 : PadicInt.toZModPow n (u.1 - 1) = 0 := by rw [map_sub, h1, map_one, sub_self]
      have hmem : u.1 - 1 ∈ RingHom.ker (PadicInt.toZModPow n) := h0
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
      obtain ⟨a, ha⟩ := hmem
      exact ⟨a, by linear_combination ha⟩
    · rintro ⟨a, ha⟩
      apply Units.ext
      change PadicInt.toZModPow n u.1 = 1
      rw [ha, map_add, map_one, map_mul, map_pow, map_natCast]
      have hp0 : ((p : ZMod (p ^ n)) ^ n) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      rw [hp0, zero_mul, add_zero]
  have hsurj : Function.Surjective ρ := by
    intro v
    have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
    have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
    let x : ℤ_[p] := (v.1.val : ℤ_[p])
    have hx_cast : PadicInt.toZModPow n x = v.1 := by
      simp [x, ZMod.natCast_zmod_val]
    have hcop : Nat.Coprime v.1.val (p ^ n) :=
      (ZMod.isUnit_iff_coprime v.1.val (p ^ n)).mp (by simpa [ZMod.natCast_zmod_val] using v.isUnit)
    have hnotdvd : ¬ p ∣ v.1.val := fun hd ↦ by
      have hp_dvd_pn : p ∣ p ^ n := dvd_pow_self p (by omega)
      have := Nat.dvd_gcd hd hp_dvd_pn
      rw [hcop.gcd_eq_one] at this
      exact hp.out.not_dvd_one this
    have hnorm : ‖x‖ = 1 := by
      by_contra hne
      have hlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hne
      have hdvd : (p : ℤ_[p]) ∣ x := (PadicInt.norm_lt_one_iff_dvd x).mp hlt
      have hmod : (v.1.val : ZMod p) = 0 := by
        obtain ⟨c, hc⟩ := hdvd
        have h0 := congrArg (PadicInt.toZMod (p := p)) hc
        rw [show x = (v.1.val : ℤ_[p]) from rfl, map_natCast, map_mul, map_natCast,
          ZMod.natCast_self, zero_mul] at h0
        exact h0
      exact hnotdvd ((ZMod.natCast_eq_zero_iff _ _).mp hmod)
    have hunit : IsUnit x := PadicInt.isUnit_iff.mpr hnorm
    refine ⟨hunit.unit, ?_⟩
    apply Units.ext
    simpa [ρ] using hx_cast
  let e : (ℤ_[p]ˣ ⧸ ρ.ker) ≃* (ZMod (p ^ n))ˣ :=
    QuotientGroup.quotientKerEquivOfSurjective ρ hsurj
  refine ⟨hker, hsurj, ⟨e⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp.out (by omega)]
