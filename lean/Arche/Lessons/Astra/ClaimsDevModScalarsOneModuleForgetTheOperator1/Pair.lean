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
  simp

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
    fin_cases i <;> fin_cases j <;> simp [hb, hc]
    linear_combination hd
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
  have heq : a • (1 : M K) = c • (1 : M K) := add_right_cancel he
  have ha := congrArg (fun X : M K => X 0 0) heq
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
  interval_cases Module.finrank K R <;> norm_num
  norm_num at hl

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

/-- The first column cannot distinguish 27 matrices. Pick a nonzero matrix C
with vanishing first column. If the first axis is not invariant, the matrices
1, S, C form a basis, so XC is always a multiple of C. -/
private lemma invariant (h : Fintype.card R = 27) :
    ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ X ∈ R, ∃ t : K,
      X 0 0 * u + X 0 1 * v = t * u ∧ X 1 0 * u + X 1 1 * v = t * v := by
  by_cases hs : ∀ X ∈ R, X 1 0 = 0
  · exact ⟨1,0,Or.inl one_ne_zero,fun X hx => ⟨X 0 0, by simp [hs X hx]⟩⟩
  push Not at hs
  obtain ⟨S,hS,hs⟩ := hs
  obtain ⟨A,B,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun X : R => ((X : M K) 0 0, (X : M K) 1 0)) (by simp [hK,h])
  let C := (A : M K) - B
  have hc : C ∈ R := sub_mem A.property B.property
  have h₀ : C 0 0 = 0 := sub_eq_zero.mpr (congrArg Prod.fst he)
  have h₁ : C 1 0 = 0 := sub_eq_zero.mpr (congrArg Prod.snd he)
  have hn : C ≠ 0 := sub_ne_zero.mpr (fun e => hne (Subtype.ext e))
  have hv : C 0 1 ≠ 0 ∨ C 1 1 ≠ 0 := by
    by_contra! hz
    apply hn
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁, hz.1, hz.2]
  let f : K × K × K → R := fun p => ⟨_,
    add_mem (add_mem (scalar_mem R p.1) (R.smul_mem hS p.2.1)) (R.smul_mem hc p.2.2)⟩
  have hf : Function.Injective f := by
    rintro ⟨a,b,c⟩ ⟨d,e,g⟩ heq
    have eq (i j : Fin 2) := congrArg (fun X : R => (X : M K) i j) heq
    have hb : b = e := by
      apply mul_right_cancel₀ hs
      simpa [f,h₁] using eq 1 0
    subst e
    have ha : a = d := by simpa [f,h₀] using eq 0 0
    subst d
    have hcg : c = g := by
      rcases hv with hu | hu
      · apply mul_right_cancel₀ hu
        simpa [f] using eq 0 1
      · apply mul_right_cancel₀ hu
        simpa [f] using eq 1 1
    rw [hcg]
  have sur : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [hK,h]⟩).2
  refine ⟨C 0 1, C 1 1, hv, fun X hx => ?_⟩
  obtain ⟨⟨a,b,c⟩,heq⟩ := sur ⟨X*C,mul_mem hx hc⟩
  have eq (i j : Fin 2) := congrArg (fun Z : R => (Z : M K) i j) heq
  have hb : b = 0 := by
    apply mul_right_cancel₀ hs
    simpa [f,h₀,h₁,Matrix.mul_apply,Fin.sum_univ_two] using eq 1 0
  subst b
  have ha : a = 0 := by simpa [f,h₀,h₁,Matrix.mul_apply,Fin.sum_univ_two] using eq 0 0
  subst a
  exact ⟨c, by simpa [f,Matrix.mul_apply,Fin.sum_univ_two] using (eq 0 1).symm,
    by simpa [f,Matrix.mul_apply,Fin.sum_univ_two] using (eq 1 1).symm⟩

omit hK [Fintype K] in
private lemma basis (u v : K) (hn : u ≠ 0 ∨ v ≠ 0) :
    ∃ P Q : M K, P * Q = 1 ∧ Q * P = 1 ∧ P 0 0 = u ∧ P 1 0 = v := by
  rcases hn with h | h
  · refine ⟨!![u,0;v,1], !![u⁻¹,0;-v/u,1], ?_, ?_, rfl, rfl⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h]
    field_simp
    ring
  · refine ⟨!![u,1;v,0], !![0,v⁻¹;1,-u/v], ?_, ?_, rfl, rfl⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,h]
    field_simp
    ring

private lemma triangular_of_card (h : Fintype.card R = 27) : triangular R := by
  obtain ⟨u,v,hn,hv⟩ := invariant hK R h
  obtain ⟨P,Q,hp,hq,hu,hv'⟩ := basis u v hn
  let T (X : M K) := Q * X * P
  have ht (X : M K) (hx : X ∈ R) : T X 1 0 = 0 := by
    obtain ⟨t,h₁,h₂⟩ := hv X hx
    have e := congrArg (fun Z : M K => Z 1 0) hq
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hu,hv'] at e
    norm_num at e
    unfold T
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hu,hv',h₁,h₂]
    linear_combination t * e
  have inj : Function.Injective T := by
    have back (X : M K) : P * T X * Q = X := by
      unfold T
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul,
        Matrix.mul_assoc, hp, Matrix.mul_one]
    exact Function.LeftInverse.injective (g := fun Y => P * Y * Q) back
  let coords (X : M K) := (T X 0 0, T X 0 1, T X 1 1)
  have he {X Y : M K} (h₁ : T X 1 0 = 0) (h₂ : T Y 1 0 = 0)
      (e : coords X = coords Y) : X = Y := by
    apply inj
    simp only [coords, Prod.mk.injEq] at e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₁,h₂,e.1,e.2.1,e.2.2]
  let f : R → K × K × K := fun X => coords X
  have hf : Function.Injective f := fun X Y e =>
    Subtype.ext (he (ht X X.property) (ht Y Y.property) e)
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp [h,hK]⟩).2
  refine ⟨P,Q,hp,hq,fun X => ⟨ht X,fun hx => ?_⟩⟩
  obtain ⟨Y,hy⟩ := sur (coords X)
  exact (he (ht Y Y.property) hx hy) ▸ Y.property

private lemma exact_if (h : Fintype.card R ≠ 27) (C : M K) :
    twice R C ↔ C ∈ R := by
  refine ⟨fun hC => ?_, fun hc Y hy => (hy C hc).symm⟩
  rcases sizes hK R with h₃ | h₉ | h₂₇ | h₈₁
  · have hcen : C ∈ Set.center (M K) := by
      rw [Semigroup.mem_center_iff]
      intro Y
      exact hC Y fun X hx => scalar_comm (small hK R h₃ X hx) _
    rw [Matrix.center_eq_scalar_image] at hcen
    obtain ⟨a,_,rfl⟩ := hcen
    exact R.algebraMap_mem a
  · obtain ⟨X,hx,hn,h₀⟩ := nine hK R h₉
    apply (h₀ C).2
    apply affine hn
    apply hC X
    intro Y hy
    obtain ⟨a,b,rfl⟩ := (h₀ Y).1 hy
    rw [add_mul,mul_add,scalar_comm (show scalarOnly (a • (1 : M K)) from ⟨a,rfl⟩),
      smul_mul_assoc,mul_smul_comm,mul_smul_comm]
  · exact (h h₂₇).elim
  · exact full hK R h₈₁ C

def pairTwice (A B C : M K) := ∀ Y : M K, A * Y = Y * A → B * Y = Y * B → Y * C = C * Y

omit hK [Fintype K] in
private lemma generated (A B C : M K) :
    pairTwice A B C ↔ twice (Algebra.adjoin K ({A,B} : Set (M K))) C := by
  constructor
  · intro h Y hy
    exact h Y (hy _ (Algebra.subset_adjoin (by simp))) (hy _ (Algebra.subset_adjoin (by simp)))
  · intro h Y ha hb
    apply h Y
    intro X hx
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_).symm.eq
    intro Z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ha.symm
    · rw [Set.mem_singleton_iff.mp hz]
      exact hb.symm

/-- The subalgebra generated by the two matrices, the full double commutant,
and the two intermediate sizes. The matrices P,Q in triangular are inverse
changes of basis, and the condition is equality with the entire triangular ring. -/
theorem certificate (A B : M K) :
    let S := Algebra.adjoin K ({A,B} : Set (M K))
    (Fintype.card S = 3 ∨ Fintype.card S = 9 ∨ Fintype.card S = 27 ∨ Fintype.card S = 81) ∧
    (Fintype.card S ≠ 27 → ∀ C, pairTwice A B C ↔ C ∈ S) ∧
    (Fintype.card S = 27 → (∀ C, pairTwice A B C) ∧ triangular S) ∧
    (Fintype.card S = 9 → ∃ X ∈ S, ∀ Y, Y ∈ S ↔ ∃ a b : K, Y = a • (1 : M K) + b • X) := by
  intro S
  refine ⟨sizes hK S, fun h C => (generated A B C).trans (exact_if hK S h C),
    fun h => ⟨fun C => (generated A B C).mpr (large hK S (by omega) C),
      triangular_of_card hK S h⟩, fun h => ?_⟩
  obtain ⟨X,hx,_,e⟩ := nine hK S h
  exact ⟨X,hx,e⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Pair
#print axioms Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator1.Pair.certificate
