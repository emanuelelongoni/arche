import Arche.Lessons.SimpleAlgebras.CrossedForm
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.Finite

/-! Tools for step 4 of `ring.simple-algebras.crossed.proof`: the algebra `E R E` of an idempotent `E`,
matrices over it, and the idempotents of `L ⊗ L` for a finite Galois extension `L` of `K`. -/

namespace Arche.Lessons.SimpleAlgebras.CrossedCorner
open TensorProduct Module
open Arche.Lessons.NoncommutativeRings Shared Shared2 DivisionPart CrossedAlgebra CrossedSimple CrossedForm

section Corner
variable {K R : Type*} [Field K] [Ring R] [Algebra K R] {E : R} (hE : IsIdempotentElem E)

/-- The ring `E R E` with the identity `E`. -/
def Corner : Type _ := hE.Corner

noncomputable instance : Ring (Corner hE) := inferInstanceAs (Ring hE.Corner)

lemma corner_left (x : Corner hE) : E * x.1 = x.1 := ((Subsemigroup.mem_corner_iff hE).mp x.2).1
lemma corner_right (x : Corner hE) : x.1 * E = x.1 := ((Subsemigroup.mem_corner_iff hE).mp x.2).2

/-- The element `E x E` of `E R E`. -/
def cut (x : R) : Corner hE := ⟨E*x*E, x, rfl⟩

/-- `E R E` is an algebra over `K` with the identity `E`. -/
noncomputable instance cornerAlgebra : Algebra K (Corner hE) :=
  RingHom.toAlgebra'
    { toFun := fun k => cut hE (algebraMap K R k)
      map_one' := Subtype.ext (by simp [cut, hE.eq]; rfl)
      map_zero' := Subtype.ext (by simp [cut]; rfl)
      map_add' := fun a b => Subtype.ext (by simp only [cut, map_add, mul_add, add_mul]; rfl)
      map_mul' := fun a b => Subtype.ext <| by
        change E * _ * E = (E * _ * E) * (E * _ * E)
        simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hE.eq, smul_smul,
          mul_comm a b] }
    fun k x => Subtype.ext <| by
      change (E * _ * E) * x.1 = x.1 * (E * _ * E)
      rw [← Algebra.commutes k E, mul_assoc _ E E, hE.eq, mul_assoc, corner_left, Algebra.commutes k E,
        ← mul_assoc, corner_right, Algebra.commutes]

/-- The inclusion of `E R E` in `R`, linear over `K`. -/
def val : Corner hE →ₗ[K] R where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' k x := by
    rw [Algebra.smul_def]
    change (E * _ * E) * x.1 = k • x.1
    rw [mul_assoc, corner_left, ← Algebra.commutes, mul_assoc, corner_left, ← Algebra.smul_def]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → Rˣ)
  (orth : ∀ i j, i ≠ j → E * ((g i)⁻¹ : Rˣ) * g j * E = 0) (sum : ∑ i, g i * E * ((g i)⁻¹ : Rˣ) = 1)

include orth sum in
/-- If the conjugates `g_i E g_i⁻¹` of an idempotent `E` have the products `0` and the sum `1`, then
`R ≅ M_n(E R E)`: the matrix of `r` has the entries `E g_i⁻¹ r g_j E`. -/
theorem matrixCorner : Nonempty (R ≃ₐ[K] Matrix ι ι (Corner hE)) := by
  let v : Corner hE →ₗ[K] R := val hE
  have vi : Function.Injective v := Subtype.val_injective
  have vm (x y : Corner hE) : v (x*y) = v x * v y := rfl
  let F : R →ₗ[K] Matrix ι ι (Corner hE) :=
    { toFun := fun r => .of fun i j => cut hE (((g i)⁻¹ : Rˣ) * r * g j)
      map_add' := fun r s => by
        ext i j; apply vi
        change E * _ * E = E * _ * E + E * _ * E
        simp only [mul_add, add_mul]
      map_smul' := fun k r => by
        ext i j; apply vi
        rw [RingHom.id_apply, Matrix.smul_apply, map_smul]
        change E * _ * E = k • (E * _ * E)
        simp only [mul_smul_comm, smul_mul_assoc] }
  have vF (r i j) : v (F r i j) = E * (((g i)⁻¹ : Rˣ) * r * g j) * E := rfl
  let H : R →ₐ[K] Matrix ι ι (Corner hE) := .ofLinearMap F
    (by
      ext i j; apply vi
      rw [vF, mul_one, Matrix.one_apply]
      split_ifs with h
      · subst h
        rw [Units.inv_mul, mul_one, hE.eq]; rfl
      · rw [← mul_assoc, orth i j h, map_zero])
    (fun r s => by
      ext i k; apply vi
      rw [Matrix.mul_apply, map_sum]
      simp only [vm, vF]
      calc E * (((g i)⁻¹ : Rˣ) * (r * s) * g k) * E
          = E * ((g i)⁻¹ : Rˣ) * r * (∑ j, g j * E * ((g j)⁻¹ : Rˣ)) * s * g k * E := by
            rw [sum]; simp only [mul_assoc, one_mul]
        _ = _ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [mul_assoc]
            rw [← mul_assoc E E, hE.eq])
  refine ⟨.ofBijective H ⟨(injective_iff_map_eq_zero H).mpr fun r hr => ?_, fun m => ?_⟩⟩
  · have z (i j) : E * (((g i)⁻¹ : Rˣ) * r * g j) * E = 0 := by
      rw [← vF]
      change v (H r i j) = 0
      rw [hr]; exact map_zero v
    calc r = (∑ i, g i * E * ((g i)⁻¹ : Rˣ)) * r * ∑ j, g j * E * ((g j)⁻¹ : Rˣ) := by rw [sum]; simp
      _ = ∑ i, ∑ j, g i * (E * (((g i)⁻¹ : Rˣ) * r * g j) * E) * ((g j)⁻¹ : Rˣ) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [z]
  · refine ⟨∑ i, ∑ j, g i * v (m i j) * ((g j)⁻¹ : Rˣ), ?_⟩
    ext a b; apply vi
    change v (F _ a b) = _
    rw [vF]
    have l (i j) (x : Corner hE) : E * ((g i)⁻¹ : Rˣ) * g j * v x = if i = j then v x else 0 := by
      have e : v x = E * v x := (corner_left hE x).symm
      split_ifs with h
      · subst h; rw [mul_assoc E, Units.inv_mul, mul_one, ← e]
      · rw [e, ← mul_assoc, orth i j h, zero_mul]
    have r (i j) (x : Corner hE) : v x * ((g i)⁻¹ : Rˣ) * g j * E = if i = j then v x else 0 := by
      have e : v x = v x * E := (corner_right hE x).symm
      split_ifs with h
      · subst h; rw [mul_assoc (v x), Units.inv_mul, mul_one, ← e]
      · rw [e, mul_assoc (v x), mul_assoc (v x), mul_assoc (v x), orth i j h, mul_zero]
    calc E * (((g a)⁻¹ : Rˣ) * (∑ i, ∑ j, g i * v (m i j) * ((g j)⁻¹ : Rˣ)) * g b) * E
        = ∑ i, ∑ j, (E * ((g a)⁻¹ : Rˣ) * g i * v (m i j)) * ((g j)⁻¹ : Rˣ) * g b * E := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = v (m a b) := by
          simp only [l, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, r]
          simp

omit [DecidableEq ι] in
include hE orth sum in
/-- Let the units `g_σ` be as above for the group `G` of `L`, and let `dim R = n⁴`. If `f : L → R` and
elements `w_σ` of `R` commute with `E` and `w_σ E` satisfy the rules for the symbols of `A_c` over `f(L)E`,
then `E R E ≅ A_c`, and so `R ≅ M_n(A_c)`. -/
theorem similarCorner {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional K R] (c : FactorSet K L) (index : ι ≃ (L ≃ₐ[K] L))
    (dR : finrank K R = finrank K L ^ 2 * finrank K L ^ 2)
    (f : L →ₐ[K] R) (w : (L ≃ₐ[K] L) → R) (cf : ∀ x, E * f x = f x * E) (cw : ∀ σ, E * w σ = w σ * E)
    (h0 : w 1 * E = f (c.1 1 1) * E) (h1 : ∀ σ x, w σ * f x = f (σ x) * w σ)
    (h2 : ∀ σ τ, w σ * w τ * E = f (c.1 σ τ) * w (σ*τ) * E) : Similar K R (Crossed c) := by
  classical
  obtain ⟨M⟩ := matrixCorner (K := K) hE g orth sum
  have : FiniteDimensional K (Corner hE) := .of_injective (val hE) Subtype.val_injective
  have n0 : 0 < finrank K L ^ 2 := pow_pos finrank_pos 2
  have card : Fintype.card ι = finrank K L := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr index, IsGalois.card_aut_eq_finrank]
  have dimE : finrank K (Corner hE) = finrank K L ^ 2 := by
    have := M.toLinearEquiv.finrank_eq
    rw [dR, finrank_matrix, card, ← pow_two (finrank K L)] at this
    exact (Nat.eq_of_mul_eq_mul_left n0 this).symm
  have : Nontrivial (Corner hE) := by
    rw [← finrank_pos_iff (R := K), dimE]; exact n0
  have cut_eq {x} (h : E * x = x * E) : (cut hE x).1 = x * E := by
    change E * x * E = _
    rw [h, mul_assoc, hE.eq]
  have cut_mul {x y} (hx : E * x = x * E) (hy : E * y = y * E) : cut hE x * cut hE y = cut hE (x*y) := by
    apply Subtype.ext
    change (cut hE x).1 * (cut hE y).1 = _
    rw [cut_eq hx, cut_eq hy, cut_eq (by rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]), mul_assoc x E,
      ← mul_assoc E y, hy, mul_assoc y, hE.eq, mul_assoc]
  -- `x ∈ L` is identified with `x E`.
  let f' : L →ₐ[K] Corner hE := .ofLinearMap
    { toFun := fun x => cut hE (f x)
      map_add' := fun x y => Subtype.ext (by
        change E * _ * E = E * _ * E + E * _ * E
        rw [map_add, mul_add, add_mul])
      map_smul' := fun k x => by
        apply Subtype.val_injective
        refine Eq.trans ?_ ((val hE).map_smul k _).symm
        change E * _ * E = k • (E * _ * E)
        rw [map_smul, mul_smul_comm, smul_mul_assoc] }
    (Subtype.ext (by
      change E * _ * E = E
      rw [map_one, mul_one, hE.eq]))
    (fun x y => by
      refine Eq.trans ?_ (cut_mul (cf x) (cf y)).symm
      change cut hE _ = _
      rw [map_mul])
  have cfw (x σ) : E * (f x * w σ) = f x * w σ * E := by rw [← mul_assoc, cf, mul_assoc, cw, mul_assoc]
  let F := lift c f' (fun σ => cut hE (w σ))
    (Subtype.ext (by
      refine (cut_eq (cw 1)).trans (Eq.trans h0 (cut_eq (cf _)).symm)))
    (fun σ x => (cut_mul (cw σ) (cf x)).trans <| by
      rw [h1]; exact (cut_mul (cf (σ x)) (cw σ)).symm)
    (fun σ τ => (cut_mul (cw σ) (cw τ)).trans <| Eq.trans (Subtype.ext <| by
        rw [cut_eq (by rw [← mul_assoc, cw, mul_assoc, cw, mul_assoc]), h2, cut_eq (cfw _ _)])
      (cut_mul (cf _) (cw (σ*τ))).symm)
  let A := AlgEquiv.ofBijective F (bijective F (by rw [dim, dimE]))
  have : Nonempty ι := ⟨index.symm 1⟩
  exact .matrix (M.trans A.symm.mapMatrix)
end Corner

section Idempotent
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "G" => L ≃ₐ[K] L
local notation "μ" => Algebra.TensorProduct.lmul' K (S := L)

/-- The multiplication of `L ⊗ L` with a symmetry applied on the left factor. -/
noncomputable def onLeft (σ : G) : L ⊗[K] L →ₐ[K] L ⊗[K] L :=
  Algebra.TensorProduct.map (σ : L →ₐ[K] L) (AlgHom.id K L)

/-- A symmetry applied on both factors. -/
noncomputable def onBoth (σ : G) : L ⊗[K] L →ₐ[K] L ⊗[K] L :=
  Algebra.TensorProduct.map (σ : L →ₐ[K] L) (σ : L →ₐ[K] L)

local instance : Algebra.FormallyUnramified K L := .of_isSeparable K L

variable (K L) in
/-- The idempotent `e` of `L ⊗ L` with `(x ⊗ 1)e = (1 ⊗ x)e` that belongs to the multiplication
`L ⊗ L → L`; it exists as `L` is separable. -/
noncomputable def e : L ⊗[K] L := Algebra.FormallyUnramified.elem K L

lemma e_comm (x : L) : (1 ⊗ₜ x) * e K L = (x ⊗ₜ 1) * e K L := Algebra.FormallyUnramified.one_tmul_mul_elem x
lemma mu_e : μ (e K L) = 1 := Algebra.FormallyUnramified.lmul_elem

/-- `z e = (μ(z) ⊗ 1) e`. -/
lemma mul_e (z : L ⊗[K] L) : z * e K L = (μ z ⊗ₜ 1) * e K L := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have : (x ⊗ₜ[K] y : L ⊗[K] L) = (x ⊗ₜ 1) * (1 ⊗ₜ y) := by simp
    rw [this, mul_assoc, e_comm, ← mul_assoc]
    simp
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_tmul, add_mul]

lemma e_idem : IsIdempotentElem (e K L) := by
  rw [IsIdempotentElem, mul_e, mu_e, ← Algebra.TensorProduct.one_def, one_mul]

/-- `μ` vanishes on the other idempotents `(σ ⊗ 1)(e)`. -/
lemma mu_onLeft {σ : G} (h : σ ≠ 1) : μ (onLeft σ (e K L)) = 0 := by
  obtain ⟨x,hx⟩ : ∃ x, σ x ≠ x := by
    by_contra c
    push Not at c
    exact h (AlgEquiv.ext c)
  have := congrArg (fun z => μ (onLeft σ z)) (e_comm (K := K) x)
  simp only [map_mul] at this
  simp only [onLeft, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, map_one,
    AlgHom.id_apply, one_mul, mul_one] at this
  have z : (σ x - x) * μ (onLeft σ (e K L)) = 0 := by
    rw [sub_mul, sub_eq_zero]; exact this.symm
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hx)

/-- The products of different idempotents are `0`. -/
lemma e_orth {σ : G} (h : σ ≠ 1) : onLeft σ (e K L) * e K L = 0 := by
  rw [mul_e, mu_onLeft h, zero_tmul, zero_mul]

/-- The sum of the `n` idempotents is `1`: it is fixed by the symmetries of the left factor, so it lies in
`1 ⊗ L`, and `μ` maps it to `1`. -/
lemma e_sum : ∑ σ : G, onLeft σ (e K L) = 1 := by
  have fixed (z : L ⊗[K] L) : ∃ t : L, ∑ σ : G, onLeft σ z = 1 ⊗ₜ t := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨Algebra.trace K L x • y, ?_⟩
      simp only [onLeft, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rw [← sum_tmul, tmul_smul, smul_tmul', ← Algebra.algebraMap_eq_smul_one,
        trace_eq_sum_automorphisms]
      rfl
    | add x y hx hy =>
      obtain ⟨s,hs⟩ := hx
      obtain ⟨t,ht⟩ := hy
      exact ⟨s+t, by simp only [map_add, Finset.sum_add_distrib, hs, ht, tmul_add]⟩
  obtain ⟨t,ht⟩ := fixed (e K L)
  have m := congrArg μ ht
  rw [map_sum, Finset.sum_eq_single 1 (fun σ _ h => mu_onLeft h) (by simp)] at m
  have one : onLeft (1 : G) (e K L) = e K L := by
    have : onLeft (1 : G) = AlgHom.id K (L ⊗[K] L) := by ext <;> rfl
    rw [this]; rfl
  rw [one, mu_e] at m
  simp only [Algebra.TensorProduct.lmul'_apply_tmul, one_mul] at m
  rw [ht, ← m]; rfl

/-- `e` does not change if a symmetry is applied on both factors. -/
lemma e_both (σ : G) : onBoth σ (e K L) = e K L := by
  have mu (σ : G) : μ (onBoth σ (e K L)) = 1 := by
    have : (μ).comp (onBoth σ) = (σ : L →ₐ[K] L).comp μ := by ext <;> simp [onBoth]
    refine (DFunLike.congr_fun this _).trans ?_
    rw [AlgHom.comp_apply, mu_e, map_one]
  have h (σ : G) : onBoth σ (e K L) * e K L = e K L := by
    rw [mul_e, mu, ← Algebra.TensorProduct.one_def, one_mul]
  have h' := congrArg (onBoth σ) (h σ⁻¹)
  have inv (z : L ⊗[K] L) : onBoth σ (onBoth σ⁻¹ z) = z := by
    have : (onBoth σ).comp (onBoth σ⁻¹) = AlgHom.id K (L ⊗[K] L) := by
      ext x <;> simp [onBoth]
    exact DFunLike.congr_fun this z
  rw [map_mul, inv, mul_comm] at h'
  exact h'.symm.trans (h σ)
end Idempotent
end Arche.Lessons.SimpleAlgebras.CrossedCorner
