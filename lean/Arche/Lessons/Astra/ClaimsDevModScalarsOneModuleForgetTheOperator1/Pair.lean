import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Pair

open Matrix
open scoped Classical
noncomputable section

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

variable {K : Type*} [Field K]

def scalarOnly (X : M K) := ∃ a : K, X = a • (1 : M K)

def twice (R : Subalgebra K (M K)) (C : M K) :=
  ∀ Y : M K, (∀ X ∈ R, X * Y = Y * X) → Y * C = C * Y

def triangular (R : Subalgebra K (M K)) :=
  ∃ P Q : M K, P * Q = 1 ∧ Q * P = 1 ∧ ∀ X, X ∈ R ↔ (Q * X * P) 1 0 = 0

private lemma scalar_comm {X : M K} (h : scalarOnly X) (Y : M K) : X * Y = Y * X := by
  obtain ⟨a,rfl⟩ := h
  simp [smul_mul_assoc, mul_smul_comm]

private lemma scalar_mem (R : Subalgebra K (M K)) (a : K) : a • (1 : M K) ∈ R :=
  R.smul_mem (one_mem R) a

private lemma entries {X : M K} (h : ¬ scalarOnly X) :
    X 0 1 ≠ 0 ∨ X 1 0 ≠ 0 ∨ X 0 0 - X 1 1 ≠ 0 := by
  by_contra! h'
  apply h
  refine ⟨X 1 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h'.1, h'.2.1, sub_eq_zero.mp h'.2.2]

/-- The centralizer of any nonscalar two-by-two matrix consists of its affine polynomials. -/
private lemma affine {X Y : M K} (hx : ¬ scalarOnly X) (h : X * Y = Y * X) :
    ∃ a b : K, Y = a • (1 : M K) + b • X := by
  have eq (i j : Fin 2) := congrFun (congrFun h i) j
  have h₀ := eq 0 0
  have h₁ := eq 0 1
  have h₂ := eq 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂
  suffices ∃ b : K, Y 0 1 = b * X 0 1 ∧ Y 1 0 = b * X 1 0 ∧
      Y 0 0 - Y 1 1 = b * (X 0 0 - X 1 1) by
    obtain ⟨b, hb, hc, hd⟩ := this
    refine ⟨Y 1 1 - b * X 1 1, b, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc] <;> linear_combination hd
  rcases entries hx with u | u | u
  · refine ⟨Y 0 1 / X 0 1, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h₀
    · field_simp
      linear_combination -h₁
  · refine ⟨Y 1 0 / X 1 0, ?_, ?_, ?_⟩
    · field_simp
      linear_combination -h₀
    · field_simp
    · field_simp
      linear_combination h₂
  · refine ⟨(Y 0 0 - Y 1 1) / (X 0 0 - X 1 1), ?_, ?_, ?_⟩
    · field_simp
      linear_combination h₁
    · field_simp
      linear_combination -h₂
    · field_simp

private lemma affine_inj {X : M K} (hx : ¬ scalarOnly X) :
    Function.Injective (fun p : K × K => p.1 • (1 : M K) + p.2 • X) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change a • (1 : M K) + b • X = c • (1 : M K) + d • X at he
  have h : b = d := by
    by_contra hne
    have hu : (b-d) • X = (c-a) • (1 : M K) := by
      rw [sub_smul, sub_smul]
      linear_combination (norm := abel) he
    apply hx
    refine ⟨(b-d)⁻¹ * (c-a), ?_⟩
    rw [mul_smul, ← hu, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  subst d
  have ha := congrFun (congrFun (add_right_cancel he) 0) 0
  simpa using ha

variable [Fintype K] (hK : Fintype.card K = 3) (R : Subalgebra K (M K))
include hK

private lemma size : Fintype.card (M K) = 81 := by
  rw [Module.card_eq_pow_finrank (K := K)]
  simp [M, Module.finrank_matrix, hK]

private lemma sizes : Fintype.card R = 3 ∨ Fintype.card R = 9 ∨
    Fintype.card R = 27 ∨ Fintype.card R = 81 := by
  have hc : Fintype.card R = 3 ^ Module.finrank K R := by
    rw [Module.card_eq_pow_finrank (K := K), hK]
  have hu : Fintype.card R ≤ 81 := (Fintype.card_le_of_injective
    (fun x : R => (x : M K)) Subtype.val_injective).trans_eq (size hK)
  have hl := Fintype.one_lt_card (α := R)
  rw [hc] at hu hl ⊢
  have h : Module.finrank K R ≤ 4 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ Module.finrank K R by omega)
    omega
  interval_cases Module.finrank K R <;> norm_num at hl ⊢

private lemma small (h : Fintype.card R = 3) :
    ∀ X ∈ R, scalarOnly X := by
  let f : K → R := fun a => ⟨_, scalar_mem R a⟩
  have hf : Function.Injective f := by
    intro a b hab
    have e := congrArg (fun x : R => (x : M K) 0 0) hab
    simpa [f] using e
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hK.trans h.symm⟩).2
  intro X hx
  obtain ⟨a,ha⟩ := hs ⟨X,hx⟩
  exact ⟨a, congrArg Subtype.val ha.symm⟩

private lemma nine (h : Fintype.card R = 9) :
    ∃ X ∈ R, ¬ scalarOnly X ∧ ∀ Y, Y ∈ R ↔ ∃ a b : K, Y = a • (1 : M K) + b • X := by
  have ex : ∃ X ∈ R, ¬ scalarOnly X := by
    by_contra! hn
    let f : K → R := fun a => ⟨_, scalar_mem R a⟩
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨a,ha⟩ := hn y y.property
      exact ⟨a, Subtype.ext ha.symm⟩
    have := Fintype.card_le_of_surjective f hs
    omega
  obtain ⟨X,hX,hx⟩ := ex
  let f : K × K → R := fun p => ⟨_, add_mem (scalar_mem R p.1) (R.smul_mem hX p.2)⟩
  have hf : Function.Injective f := fun _ _ e => affine_inj hx (congrArg Subtype.val e)
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [hK,h]⟩).2
  refine ⟨X,hX,hx,fun Y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨⟨a,b⟩,he⟩ := hs ⟨Y,hy⟩
    exact ⟨a,b,congrArg Subtype.val he.symm⟩
  · rintro ⟨a,b,rfl⟩
    exact add_mem (scalar_mem R a) (R.smul_mem hX b)

private lemma large (h : 9 < Fintype.card R) (C : M K) : twice R C := by
  intro Y hy
  suffices scalarOnly Y from scalar_comm this C
  by_contra hn
  have hex (X : R) : ∃ p : K × K, (X : M K) = p.1 • (1 : M K) + p.2 • Y := by
    obtain ⟨a,b,he⟩ := affine hn (hy X X.property).symm
    exact ⟨(a,b),he⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [hf x, he, ← hf y]
  have := Fintype.card_le_of_injective f hinj
  simp [hK] at this
  omega

private lemma full (h : Fintype.card R = 81) (X : M K) : X ∈ R := by
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card
    (fun x : R => (x : M K))).mpr ⟨Subtype.val_injective,h.trans (size hK).symm⟩).2 X
  exact hx ▸ x.property
