import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Equal products, and the number of products over a finite field -/

namespace Arche.Lessons.First.L2Tensors.Products
open Module TensorProduct Filter Topology

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- A vector different from 0 is part of a basis. -/
lemma in_basis {x : U} (hx : x ≠ 0) : ∃ (I : Set U) (b : Basis I K U) (i : I), b i = x := by
  have li : LinearIndepOn K id ({x} : Set U) := LinearIndepOn.singleton hx
  exact ⟨_, Basis.extend li, ⟨x, Basis.subset_extend li rfl⟩, Basis.extend_apply_self li _⟩

/-- A product of two nonzero vectors is part of a basis of `U ⊗ V`, and so it is not 0. -/
lemma tmul_ne {x : U} {y : V} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[K] y ≠ 0 := by
  obtain ⟨I, b, i, rfl⟩ := in_basis (K := K) hx
  obtain ⟨J, c, j, rfl⟩ := in_basis (K := K) hy
  rw [← Basis.tensorProduct_apply]
  exact (b.tensorProduct c).ne_zero (i, j)

/-- The linear map `U ⊗ V → V` that sends `u ⊗ v` to `f(u)v`. -/
noncomputable def act (f : Dual K U) : U ⊗[K] V →ₗ[K] V :=
  TensorProduct.lift (LinearMap.toSpanSingleton K (V →ₗ[K] V) LinearMap.id ∘ₗ f)

@[simp] lemma act_tmul (f : Dual K U) (u : U) (v : V) : act f (u ⊗ₜ[K] v) = f u • v := by
  simp [act]

/-- Step 1: the statement in (a). -/
lemma equal_iff {x x' : U} {y y' : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[K] y = x' ⊗ₜ[K] y' ↔ ∃ c : K, c ≠ 0 ∧ x' = c • x ∧ y' = c⁻¹ • y := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one K hx
    have h₁ : y = f x' • y' := by simpa [hf] using congrArg (act f) h
    have hc : f x' ≠ 0 := fun h0 => hy (by rw [h₁, h0, zero_smul])
    have h₂ : y' = (f x')⁻¹ • y := by
      conv_rhs => rw [h₁]
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    have h₃ : (x - (f x')⁻¹ • x') ⊗ₜ[K] y = 0 := by
      rw [sub_tmul, smul_tmul, ← h₂, h, sub_self]
    have h₄ : x = (f x')⁻¹ • x' := by
      by_contra ne
      exact tmul_ne (sub_ne_zero.mpr ne) hy h₃
    refine ⟨f x', hc, ?_, h₂⟩
    conv_rhs => rw [h₄]
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨c, hc, rfl, rfl⟩
    rw [smul_tmul_smul, mul_inv_cancel₀ hc, one_smul]

variable (K U V) in
/-- The elements of the form `u ⊗ v`. -/
def products : Set (U ⊗[K] V) := {t | ∃ (u : U) (v : V), t = u ⊗ₜ v}

variable (K U V) in
/-- The products of two vectors different from 0. -/
def nonzeroProducts : Set (U ⊗[K] V) := {t | ∃ u : U, u ≠ 0 ∧ ∃ v : V, v ≠ 0 ∧ t = u ⊗ₜ v}

/-- Step 2: no product of nonzero vectors is 0, and all other pairs give 0. -/
lemma products_eq : products K U V = insert 0 (nonzeroProducts K U V) ∧
    (0 : U ⊗[K] V) ∉ nonzeroProducts K U V := by
  constructor
  · ext t
    constructor
    · rintro ⟨u, v, rfl⟩
      by_cases hu : u = 0
      · exact Or.inl (by rw [hu, zero_tmul])
      by_cases hv : v = 0
      · exact Or.inl (by rw [hv, tmul_zero])
      exact Or.inr ⟨u, hu, v, hv, rfl⟩
    · rintro (rfl | ⟨u, -, v, -, rfl⟩)
      · exact ⟨0, 0, (zero_tmul _ _).symm⟩
      · exact ⟨u, v, rfl⟩
  · rintro ⟨u, hu, v, hv, h⟩
    exact tmul_ne hu hv h.symm

/-- Step 2: each product `t` of nonzero vectors comes from exactly the pairs `(cx, c⁻¹y)`, where
`(x, y)` is one of them. So the pairs are counted by the products and the `c ≠ 0`. -/
lemma pairs : Nat.card ({u : U // u ≠ 0} × {v : V // v ≠ 0}) =
    Nat.card (nonzeroProducts K U V) * Nat.card Kˣ := by
  rw [← Nat.card_prod]
  symm
  choose x hx y hy h using fun t : nonzeroProducts K U V => t.2
  let F : nonzeroProducts K U V × Kˣ → {u : U // u ≠ 0} × {v : V // v ≠ 0} := fun p =>
    (⟨(p.2 : K) • x p.1, smul_ne_zero p.2.ne_zero (hx _)⟩,
      ⟨(p.2 : K)⁻¹ • y p.1, smul_ne_zero (inv_ne_zero p.2.ne_zero) (hy _)⟩)
  have back (t : nonzeroProducts K U V) (c : Kˣ) :
      ((c : K) • x t) ⊗ₜ[K] ((c : K)⁻¹ • y t) = (t : U ⊗[K] V) :=
    ((equal_iff (hx t) (hy t)).mpr ⟨(c : K), c.ne_zero, rfl, rfl⟩).symm.trans (h t).symm
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · rintro ⟨t, c⟩ ⟨t', c'⟩ e
    have e₁ : (c : K) • x t = (c' : K) • x t' := congrArg (fun p => p.1.1) e
    have e₂ : (c : K)⁻¹ • y t = (c' : K)⁻¹ • y t' := congrArg (fun p => p.2.1) e
    obtain rfl : t = t' := Subtype.ext (by rw [← back t c, e₁, e₂, back])
    exact Prod.ext rfl (Units.ext (smul_left_injective K (hx t) e₁))
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    let t : nonzeroProducts K U V := ⟨u ⊗ₜ v, u, hu, v, hv, rfl⟩
    obtain ⟨c, hc, h₁, h₂⟩ := (equal_iff (x' := u) (y' := v) (hx t) (hy t)).mp (h t).symm
    exact ⟨(t, Units.mk0 c hc), Prod.ext (Subtype.ext h₁.symm) (Subtype.ext h₂.symm)⟩

lemma card_ne_zero (K U : Type*) [Field K] [Finite K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] : Nat.card {u : U // u ≠ 0} = Nat.card K ^ finrank K U - 1 := by
  have : Finite U := Module.finite_of_finite K
  have : Fintype U := Fintype.ofFinite U
  classical
  rw [← Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card]

/-- Step 2: the number in (b). -/
lemma count [Finite K] [FiniteDimensional K U] [FiniteDimensional K V] :
    Nat.card (products K U V) =
      (Nat.card K ^ finrank K U - 1) * (Nat.card K ^ finrank K V - 1) / (Nat.card K - 1) + 1 := by
  have : Finite (U ⊗[K] V) := Module.finite_of_finite K
  have hq : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hK : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  have := pairs (K := K) (U := U) (V := V)
  rw [Nat.card_prod, card_ne_zero K U, card_ne_zero K V, hK] at this
  rw [this, Nat.mul_div_cancel _ hq, products_eq.1, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_insert_of_notMem products_eq.2 (Set.toFinite _)]

/-- Step 3: the plane. The numbers are `(q² - 1)(q + 1) + 1 = q³ + q² - q` and `q⁴`. -/
lemma plane [Finite K] (hU : finrank K U = 2) (hV : finrank K V = 2) :
    Nat.card (products K U V) = (Nat.card K ^ 2 - 1) * (Nat.card K + 1) + 1 ∧
    Nat.card (products K U V) = Nat.card K ^ 3 + Nat.card K ^ 2 - Nat.card K ∧
    Nat.card (U ⊗[K] V) = Nat.card K ^ 4 := by
  have : FiniteDimensional K U := .of_finrank_pos (by omega)
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have h := count (K := K) (U := U) (V := V)
  rw [hU, hV] at h
  obtain ⟨q, hq⟩ : ∃ q, Nat.card K = q + 2 :=
    ⟨Nat.card K - 2, by have := Finite.one_lt_card (α := K); omega⟩
  have e : (q + 2) ^ 2 - 1 = (q + 1) * (q + 3) := by
    rw [show (q + 2) ^ 2 = (q + 1) * (q + 3) + 1 by ring, Nat.add_sub_cancel]
  have h' : Nat.card (products K U V) = (Nat.card K ^ 2 - 1) * (Nat.card K + 1) + 1 := by
    rw [h, hq, e, show q + 2 - 1 = q + 1 by omega,
      show (q + 1) * (q + 3) * ((q + 1) * (q + 3)) =
        (q + 1) * (q + 3) * (q + 2 + 1) * (q + 1) by ring, Nat.mul_div_cancel _ q.succ_pos]
  refine ⟨h', ?_, ?_⟩
  · rw [h', hq, e]
    refine (Nat.sub_eq_of_eq_add ?_).symm
    ring
  · rw [Module.natCard_eq_pow_finrank (K := K), finrank_tensorProduct, hU, hV]

/-- Step 3: the quotient is less than `1/q + 1/q²`. -/
lemma quotient_lt {q : ℝ} (hq : 0 < q) :
    (q ^ 3 + q ^ 2 - q) / q ^ 4 < 1 / q + 1 / q ^ 2 := by
  have : (q ^ 3 + q ^ 2 - q) / q ^ 4 = 1 / q + 1 / q ^ 2 - 1 / q ^ 3 := by field_simp
  rw [this]
  have : 0 < 1 / q ^ 3 := by positivity
  linarith

/-- Step 3: the bound tends to 0. -/
lemma bound_tendsto : Tendsto (fun q : ℕ => 1 / (q : ℝ) + 1 / (q : ℝ) ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun q : ℕ => 1 / (q : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  simpa [div_pow] using h.add (h.pow 2)

/-- The proportion of the products for `m = n = 2`. -/
lemma proportion [Finite K] (hU : finrank K U = 2) (hV : finrank K V = 2) :
    (Nat.card (products K U V) : ℝ) / Nat.card (U ⊗[K] V) =
      ((Nat.card K : ℝ) ^ 3 + (Nat.card K : ℝ) ^ 2 - Nat.card K) / (Nat.card K : ℝ) ^ 4 := by
  obtain ⟨-, h, h'⟩ := plane (K := K) hU hV
  rw [h, h', Nat.cast_sub (le_add_left (Nat.le_self_pow two_ne_zero _))]
  push_cast
  rfl

/-- x.lin.bilinear.products.solution. (a) When two products of nonzero vectors are equal, in any
dimension. (b) The number of products over a field with `q` elements. (c) For `m = n = 2` there are
`q³ + q² - q` products among `q⁴` elements, 10 among 16 for `q = 2`, and the proportion tends to 0
when `q` grows. -/
theorem solution.{u, v, w} :
    (∀ (K : Type u) (U : Type v) (V : Type w) [Field K] [AddCommGroup U] [Module K U]
      [AddCommGroup V] [Module K V] (x x' : U) (y y' : V), x ≠ 0 → x' ≠ 0 → y ≠ 0 → y' ≠ 0 →
      (x ⊗ₜ[K] y = x' ⊗ₜ[K] y' ↔ ∃ c : K, c ≠ 0 ∧ x' = c • x ∧ y' = c⁻¹ • y)) ∧
    (∀ (K : Type u) (U : Type v) (V : Type w) [Field K] [AddCommGroup U] [Module K U]
      [AddCommGroup V] [Module K V] (q m n : ℕ), Finite K → Nat.card K = q → 1 ≤ m → 1 ≤ n →
      finrank K U = m → finrank K V = n →
      q - 1 ∣ (q ^ m - 1) * (q ^ n - 1) ∧
      Nat.card {t : U ⊗[K] V | ∃ (u : U) (v : V), t = u ⊗ₜ v} =
        (q ^ m - 1) * (q ^ n - 1) / (q - 1) + 1) ∧
    (∀ (K : Type u) (U : Type v) (V : Type w) [Field K] [AddCommGroup U] [Module K U]
      [AddCommGroup V] [Module K V] (q : ℕ), Finite K → Nat.card K = q →
      finrank K U = 2 → finrank K V = 2 →
      Nat.card {t : U ⊗[K] V | ∃ (u : U) (v : V), t = u ⊗ₜ v} = (q ^ 2 - 1) * (q + 1) + 1 ∧
      Nat.card {t : U ⊗[K] V | ∃ (u : U) (v : V), t = u ⊗ₜ v} = q ^ 3 + q ^ 2 - q ∧
      Nat.card (U ⊗[K] V) = q ^ 4 ∧
      (q = 2 → Nat.card {t : U ⊗[K] V | ∃ (u : U) (v : V), t = u ⊗ₜ v} = 10 ∧
        Nat.card (U ⊗[K] V) = 16) ∧
      (Nat.card {t : U ⊗[K] V | ∃ (u : U) (v : V), t = u ⊗ₜ v} : ℝ) / Nat.card (U ⊗[K] V) <
        1 / q + 1 / q ^ 2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ (K : Type u) (U : Type v) (V : Type w) [Field K] [AddCommGroup U]
      [Module K U] [AddCommGroup V] [Module K V], Finite K → Q ≤ Nat.card K →
      finrank K U = 2 → finrank K V = 2 →
      (Nat.card {t : U ⊗[K] V | ∃ (u : U) (v : V), t = u ⊗ₜ v} : ℝ) / Nat.card (U ⊗[K] V) < ε := by
  refine ⟨fun K U V _ _ _ _ _ x x' y y' hx _ hy _ => equal_iff hx hy, ?_, ?_, fun ε hε => ?_⟩
  · rintro K U V _ _ _ _ _ q m n _ rfl hm hn rfl rfl
    have : FiniteDimensional K U := .of_finrank_pos hm
    have : FiniteDimensional K V := .of_finrank_pos hn
    refine ⟨⟨Nat.card (nonzeroProducts K U V), ?_⟩, count⟩
    rw [← card_ne_zero K U, ← card_ne_zero K V, ← Nat.card_prod, pairs (K := K), Nat.card_units,
      mul_comm]
  · rintro K U V _ _ _ _ _ q _ rfl hU hV
    obtain ⟨h₀, h, h'⟩ := plane (K := K) hU hV
    refine ⟨h₀, h, h', fun hq => ⟨h.trans (by rw [hq]; norm_num), h'.trans (by rw [hq]; norm_num)⟩, ?_⟩
    exact (proportion hU hV).trans_lt (quotient_lt (by exact_mod_cast Nat.card_pos))
  · obtain ⟨Q, hQ⟩ := eventually_atTop.mp (bound_tendsto.eventually (gt_mem_nhds hε))
    refine ⟨Q, fun K U V _ _ _ _ _ _ hK hU hV => ?_⟩
    exact ((proportion hU hV).trans_lt (quotient_lt (by exact_mod_cast Nat.card_pos))).trans
      (hQ _ hK)

end Arche.Lessons.First.L2Tensors.Products
