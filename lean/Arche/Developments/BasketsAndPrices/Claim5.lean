import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Transvection.Basic

set_option autoImplicit false

namespace Arche.Developments.BasketsAndPrices.Claim5

open Module

/-!
Certificate for the claim `m5` of `dev.lin.dual.second.baskets-and-prices`, stated in the problem
"A surprising exception".
-/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The linear map `φ` from `V` to its dual space fits all isomorphisms `f` from `V` to `V`:
`φ(f v)(f w) = φ(v)(w)`. -/
def Fits (φ : V →ₗ[K] Dual K V) : Prop :=
  ∀ (f : V ≃ₗ[K] V) (v w : V), φ (f v) (f w) = φ v w

/-- Scaling by `c` with `c ^ 2 ≠ 1` leaves only the zero map. -/
theorem eq_zero_of_sq_ne_one {φ : V →ₗ[K] Dual K V} (h : Fits φ) {c : K} (hc : c ≠ 0)
    (hc2 : c ^ 2 ≠ 1) : φ = 0 := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have h1 : φ (c • v) (c • w) = φ v w := h (LinearEquiv.smulOfNeZero K V c hc) v w
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 : (c ^ 2 - 1) * φ v w = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc2)

/-- In dimension at least 3, over every field, only the zero map fits all isomorphisms. Given `v`
and `u`, take a functional `g` that is 0 at both and not 0 at some `w`. The isomorphism
`x ↦ x + g(x) u` keeps `v` and adds to `w` a multiple of `u`. -/
theorem eq_zero_of_three_le {φ : V →ₗ[K] Dual K V} (h : Fits φ) (hV : 3 ≤ finrank K V) :
    φ = 0 := by
  classical
  refine LinearMap.ext fun v => LinearMap.ext fun u => ?_
  have hp : Submodule.span K (({v, u} : Finset V) : Set V) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 := finrank_span_finset_le_card (R := K) ({v, u} : Finset V)
    rw [Set.finrank, htop, finrank_top] at h1
    have h2 : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hp
  have hv : g v = 0 := hle (Submodule.subset_span (by simp))
  have hu : g u = 0 := hle (Submodule.subset_span (by simp))
  obtain ⟨w, hw⟩ : ∃ w, g w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (LinearMap.ext hall)
  have h1 := h (LinearEquiv.transvection hu) v w
  rw [LinearEquiv.transvection.apply, LinearEquiv.transvection.apply, hv, zero_smul, add_zero,
    map_add, map_smul, smul_eq_mul, add_eq_left] at h1
  exact (mul_eq_zero.1 h1).resolve_left hw

/-- A field with two elements has only the elements 0 and 1. -/
theorem zero_or_one (hK : Nat.card K = 2) (c : K) : c = 0 ∨ c = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  refine or_iff_not_imp_left.2 fun hc => ?_
  have h := FiniteField.pow_card_sub_one_eq_one c hc
  rwa [← Nat.card_eq_fintype_card, hK, show 2 - 1 = 1 from rfl, pow_one] at h

/-- In a field with two elements `1 + 1 = 0`. -/
theorem one_add_one (hK : Nat.card K = 2) : (1 : K) + 1 = 0 :=
  (zero_or_one hK (1 + 1)).resolve_right fun h => one_ne_zero (add_eq_left.1 h)

/-- For a basis with two members: `(v, w) ↦ v_0 w_1 - v_1 w_0`, linear in both. -/
noncomputable def area (e : Basis (Fin 2) K V) : V →ₗ[K] Dual K V :=
  LinearMap.mk₂ K (fun v w => e.repr v 0 * e.repr w 1 - e.repr v 1 * e.repr w 0)
    (fun _ _ _ => by simp only [map_add, add_apply]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [map_add, add_apply]; ring)
    (fun _ _ _ => by simp only [map_smul, smul_apply, smul_eq_mul]; ring)

theorem area_apply (e : Basis (Fin 2) K V) (v w : V) :
    area e v w = e.repr v 0 * e.repr w 1 - e.repr v 1 * e.repr w 0 := rfl

theorem area_injective (e : Basis (Fin 2) K V) : Function.Injective (area e) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 : area e v (e 0) = 0 := by rw [hv]; rfl
  have h1 : area e v (e 1) = 0 := by rw [hv]; rfl
  rw [area_apply] at h0 h1
  refine e.ext_elem fun i => ?_
  fin_cases i
  · simpa using h1
  · simpa using h0

open Classical in
/-- Over a field with two elements the area is 1 at two different vectors other than 0, and 0 at
every other pair. -/
theorem area_rule (hK : Nat.card K = 2) (e : Basis (Fin 2) K V) (v w : V) :
    area e v w = if v ≠ w ∧ v ≠ 0 ∧ w ≠ 0 then 1 else 0 := by
  have hneg : (-1 : K) = 1 := neg_eq_of_add_eq_zero_left (one_add_one hK)
  have hv : v = 0 ↔ e.repr v 0 = 0 ∧ e.repr v 1 = 0 := by
    rw [e.ext_elem_iff, Fin.forall_fin_two]; simp
  have hw : w = 0 ↔ e.repr w 0 = 0 ∧ e.repr w 1 = 0 := by
    rw [e.ext_elem_iff, Fin.forall_fin_two]; simp
  have hvw : v = w ↔ e.repr v 0 = e.repr w 0 ∧ e.repr v 1 = e.repr w 1 := by
    rw [e.ext_elem_iff, Fin.forall_fin_two]
  simp only [Ne, hv, hw, hvw, area_apply]
  rcases zero_or_one hK (e.repr v 0) with a | a <;> rcases zero_or_one hK (e.repr v 1) with b | b <;>
    rcases zero_or_one hK (e.repr w 0) with c | c <;>
    rcases zero_or_one hK (e.repr w 1) with d | d <;> simp [a, b, c, d, hneg]

/-- In a field with two or three elements every element other than 0 has the square 1. -/
theorem sq_eq_one (hK : Nat.card K = 2 ∨ Nat.card K = 3) {c : K} (hc : c ≠ 0) : c * c = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one c hc
  rw [← Nat.card_eq_fintype_card] at h
  rcases hK with hK | hK
  · rw [hK, show 2 - 1 = 1 from rfl, pow_one] at h
    rw [h, one_mul]
  · rwa [hK, show 3 - 1 = 2 from rfl, pow_two] at h

open Classical in
/-- The claim `m5`. -/
theorem certificate :
    -- a field with `c ≠ 0` and `c^2 ≠ 1`: only `φ = 0` fits all isomorphisms, in every dimension
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (φ : V →ₗ[K] Dual K V), Fits φ →
      (∃ c : K, c ≠ 0 ∧ c ^ 2 ≠ 1) → φ = 0) ∧
    -- two elements, dimension 2: the rule is an isomorphism that fits all isomorphisms
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V], Nat.card K = 2 → finrank K V = 2 →
      ∃ φ : V ≃ₗ[K] Dual K V,
        (∀ v w, φ v w = if v ≠ w ∧ v ≠ 0 ∧ w ≠ 0 then 1 else 0) ∧ Fits φ.toLinearMap) ∧
    -- finite dimension at least 3: only `φ = 0`, over every field, so also with two elements
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (φ : V →ₗ[K] Dual K V), Fits φ →
      3 ≤ finrank K V → φ = 0) ∧
    -- two or three elements, `V = K`: the product is an isomorphism that fits all isomorphisms
    (∀ (K : Type*) [Field K], Nat.card K = 2 ∨ Nat.card K = 3 →
      ∃ φ : K ≃ₗ[K] Dual K K, (∀ x y, φ x y = x * y) ∧ Fits φ.toLinearMap) := by
  refine ⟨fun K V _ _ _ φ h ⟨c, hc, hc2⟩ => eq_zero_of_sq_ne_one h hc hc2,
    fun K V _ _ _ hK hV => ?_, fun K V _ _ _ φ h hV => eq_zero_of_three_le h hV,
    fun K _ hK => ?_⟩
  · have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
    let e : Basis (Fin 2) K V := finBasisOfFinrankEq K V hV
    refine ⟨LinearEquiv.ofInjectiveOfFinrankEq (area e) (area_injective e)
      Subspace.dual_finrank_eq.symm, area_rule hK e, fun f v w => ?_⟩
    change area e (f v) (f w) = area e v w
    rw [area_rule hK, area_rule hK]
    simp
  · have hinj : Function.Injective (LinearMap.mul K K) := fun x y hxy => by
      simpa using LinearMap.congr_fun hxy 1
    refine ⟨LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.mul K K) hinj
      Subspace.dual_finrank_eq.symm, fun _ _ => rfl, fun f v w => ?_⟩
    change f v * f w = v * w
    have hf : ∀ x, f x = x * f 1 := fun x => by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have h1 : f 1 * f 1 = 1 := sq_eq_one hK (f.map_ne_zero_iff.2 one_ne_zero)
    rw [hf v, hf w]
    linear_combination v * w * h1

end Arche.Developments.BasketsAndPrices.Claim5
