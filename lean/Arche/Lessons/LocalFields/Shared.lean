import Mathlib.NumberTheory.Padics.RingHoms
import Arche.Lessons.LocalFields.Basic

/-!
# The field `ℚ_p` is a local field

The first example of the atom `nt.local-fields.field`: with its valuation `v_p` the field `ℚ_p` is a
local field, and its residue field has `p` elements. The last lemma is on limits in `ℤ_p`.
-/

namespace Arche.Lessons.LocalFields.Shared

open Basic Filter Topology

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic valuation of `ℚ_p`. -/
noncomputable abbrev vp : AddValuation ℚ_[p] (WithTop ℤ) := Padic.addValuation

variable {p}

lemma vp_apply {x : ℚ_[p]} (hx : x ≠ 0) : vp p x = x.valuation := Padic.addValuation.apply hx

/-- `v_p(x) ≥ m` means `|x| ≤ p^{-m}`. -/
lemma le_vp_iff {x : ℚ_[p]} {m : ℤ} : (m : WithTop ℤ) ≤ vp p x ↔ ‖x‖ ≤ (p : ℝ) ^ (-m) := by
  by_cases hx : x = 0
  · simp only [hx, AddValuation.map_zero, le_top, norm_zero, true_iff]
    exact (zpow_pos (by exact_mod_cast hp.out.pos) _).le
  · rw [vp_apply hx, WithTop.coe_le_coe, Padic.norm_eq_zpow_neg_valuation hx,
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)]
    omega

lemma vp_p : IsUnif (vp p) (p : ℚ_[p]) := by
  rw [IsUnif, vp_apply (by exact_mod_cast hp.out.ne_zero), Padic.valuation_p]

/-- The integers of `ℚ_p` are `ℤ_p`. -/
noncomputable def intEquiv : 𝒪 (vp p) ≃+* ℤ_[p] where
  toFun x := ⟨x, by simpa using le_vp_iff.1 (show ((0 : ℤ) : WithTop ℤ) ≤ vp p (x : ℚ_[p]) from x.2)⟩
  invFun x := ⟨x, (le_vp_iff (m := 0)).2 (by simpa using x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma mem_𝔭_iff {x : 𝒪 (vp p)} : x ∈ 𝔭 (vp p) ↔ PadicInt.toZMod (intEquiv x) = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    ← pow_one (p : ℤ_[p]), ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact le_vp_iff

/-- The residue field of `ℚ_p` is `𝔽_p`. -/
noncomputable def resEquiv : Res (vp p) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (by
      ext x; rw [mem_𝔭_iff]; exact (RingHom.mem_ker (f := PadicInt.toZMod.comp
        (intEquiv (p := p)).toRingHom)).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (f := PadicInt.toZMod.comp (intEquiv (p := p)).toRingHom)
      ((ZMod.ringHom_surjective PadicInt.toZMod).comp (intEquiv (p := p)).surjective))

theorem resCard_padic : resCard (vp p) = p := by
  rw [resCard, Nat.card_congr (resEquiv (p := p)).toEquiv, Nat.card_zmod]

/-- `ℚ_p` is a local field. -/
theorem isLocalField_padic : IsLocalField (vp p) where
  exists_one := ⟨p, vp_p⟩
  finite_res := Nat.finite_of_card_ne_zero (by
    have := resCard_padic (p := p); rw [resCard] at this; rw [this]; exact hp.out.ne_zero)
  complete x hx := by
    have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have small (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, (p : ℝ) ^ (-(m : ℤ)) < ε := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ p1)
      exact ⟨m, by rwa [zpow_neg, zpow_natCast, ← inv_pow]⟩
    have cau : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨m, hm⟩ := small ε hε
      obtain ⟨N, hN⟩ := hx m
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      exact (le_vp_iff.1 (le_val_sub hN hn)).trans_lt hm
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cau
    refine ⟨y, fun m => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy ((p : ℝ) ^ (-m)) (zpow_pos (by linarith) _)
    refine ⟨N, fun n hn => le_vp_iff.2 ?_⟩
    have := (hN n hn).le
    rwa [dist_comm, dist_eq_norm] at this

/-- A sequence in `ℤ_p` with `p^S ∣ x_{S+1} - x_S` has a limit. -/
lemma exists_padic_limit {x : ℕ → ℤ_[p]}
    (h : ∀ m n, m ≤ n → (p : ℤ_[p]) ^ m ∣ x n - x m) :
    ∃ c, ∀ n, (p : ℤ_[p]) ^ n ∣ c - x n := by
  obtain ⟨c, hc⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[p])
    (M := ℤ_[p]) inferInstance (f := x) (fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← neg_sub, dvd_neg]
      exact h m n hmn)
  refine ⟨c, fun n => ?_⟩
  have := hc n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← neg_sub, dvd_neg] at this
  exact this

end Arche.Lessons.LocalFields.Shared
