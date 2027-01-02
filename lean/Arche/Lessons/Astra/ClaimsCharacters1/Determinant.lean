import Arche.Lessons.Characters.GroupAlgebra
import Arche.Lessons.Induction.Support

noncomputable section
namespace Arche.Lessons.Astra.ClaimsCharacters1.Determinant

open Arche.Lessons.Characters.GroupAlgebra Arche.Lessons.Induction.Support
open Representation Module Finset
open scoped Classical MonoidAlgebra

section
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]

lemma transport (e : M ≃ₗ[ℂ] N) (f : M →ₗ[ℂ] M) (g : N →ₗ[ℂ] N)
    (h : ∀ x, e (f x) = g (e x)) : f.det = g.det := by
  rw [← LinearMap.det_conj f e]
  congr 1
  ext x
  simp [h]

end

universe u v

def diag {I : Type u} {M : I → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (f : ∀ i, M i →ₗ[ℂ] M i) : (∀ i, M i) →ₗ[ℂ] (∀ i, M i) :=
  LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))

/-- The determinant splits even if different blocks have different sizes. -/
lemma det_blocks (I : Type u) [Fintype I] (M : I → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, FiniteDimensional ℂ (M i)]
    (f : ∀ i, M i →ₗ[ℂ] M i) : (diag f).det = ∏ i, (f i).det := by
  revert M
  refine Fintype.induction_empty_option (P := fun I _ => ∀ (M : I → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, FiniteDimensional ℂ (M i)]
    (f : ∀ i, M i →ₗ[ℂ] M i), (diag f).det = ∏ i, (f i).det) ?_ ?_ ?_ I
  · intro α β ft e ih M m n d f
    let := Fintype.ofEquiv β e.symm
    let j := LinearEquiv.piCongrLeft ℂ M e
    have h : (diag (fun i => f (e i))).det = (diag f).det := by
      apply transport j
      intro x
      apply j.symm.injective
      rw [j.symm_apply_apply]
      change _ = fun i => f (e i) (j x (e i))
      have eq : (fun i => j x (e i)) = x := j.symm_apply_apply x
      exact funext fun i => congrArg (f (e i)) (congrFun eq.symm i)
    rw [← h, ih, ← e.prod_comp (fun i => (f i).det)]
  · intro M m n d f
    rw [LinearMap.det_eq_one_of_subsingleton]
    simp
  · intro α ft ih M m n d f
    let j := LinearEquiv.piOptionEquivProd (M := M) ℂ
    have h : (diag f).det =
        ((f none).prodMap (diag (fun i => f (some i)))).det :=
      transport j _ _ (fun _ => rfl)
    rw [h, LinearMap.det_prodMap, ih, Fintype.prod_option]

variable {G : Type u} [Group G] [Fintype G]
open MonoidAlgebra

def groupMatrix [DecidableEq G] (x : G → ℂ) : Matrix G G ℂ := Matrix.of fun g h => x (g*h⁻¹)

lemma regular [DecidableEq G] (x : G → ℂ) :
    (groupMatrix x).det = (LinearMap.mulLeft ℂ (coords.symm x)).det := by
  let b := (Pi.basisFun ℂ G).map (coords (G := G)).symm
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext g h
  rw [LinearMap.toMatrix_apply]
  have bh : b h = coords.symm (Pi.single h 1) := by simp [b, Pi.basisFun_apply]
  rw [bh]
  change x (g*h⁻¹) = (coords.symm x * coords.symm (Pi.single h 1)).coeff g
  have h1 : coords.symm (Pi.single h 1) = single h (1:ℂ) := by
    apply coords.symm_apply_eq.mpr
    funext a
    change (Pi.single h (1:ℂ) : G → ℂ) a = (single h (1:ℂ)).coeff a
    simp [Pi.single_apply,coeff_single,Finsupp.single_apply,eq_comm]
  rw [h1,coeff_mul_single_apply,mul_one]
  exact (congrFun (coords.apply_symm_apply x) _).symm


abbrev act (S : Submodule ℂ[G] ℂ[G]) : Representation ℂ G S := ofModule' S

local instance fd (S : Submodule ℂ[G] ℂ[G]) : FiniteDimensional ℂ S :=
  Module.Finite.of_injective (S.subtype.restrictScalars ℂ) S.subtype_injective

def Xop (S : Submodule ℂ[G] ℂ[G]) (x : G → ℂ) : S →ₗ[ℂ] S :=
  ∑ g : G, x g • act S g

lemma Xop_apply (S : Submodule ℂ[G] ℂ[G]) (x : G → ℂ) (v : S) :
    Xop S x v = coords.symm x • v := by
  have aux : ∑ g : G, x g • of ℂ G g = coords.symm x := by
    apply coords.eq_symm_apply.mpr
    rw [map_sum]
    funext h
    rw [Finset.sum_apply, Finset.sum_eq_single h]
    · rw [map_smul, Pi.smul_apply]
      change x h * (single h (1:ℂ)).coeff h = x h
      simp [coeff_single]
    · intro g _ hg
      rw [map_smul, Pi.smul_apply]
      change x g * (single g (1:ℂ)).coeff h = 0
      simp [coeff_single,hg.symm]
    · simp
  rw [← aux,Finset.sum_smul,Xop,LinearMap.sum_apply]
  apply sum_congr rfl
  intro g _
  rw [LinearMap.smul_apply,smul_assoc]
  rfl

lemma split (S : Submodule ℂ[G] ℂ[G]) (d : ℕ) (x : G → ℂ) :
    (diag (fun _ : Fin d => Xop S x)).det = (Xop S x).det ^ d := by
  unfold diag
  rw [LinearMap.det_pi]
  simp

lemma decomposition [DecidableEq G] {J : Type u} [Fintype J] (S : J → Submodule ℂ[G] ℂ[G])
    (d : J → ℕ) (e : ℂ[G] ≃ₗ[ℂ[G]] (∀ i, Fin (d i) → S i)) (x : G → ℂ) :
    (groupMatrix x).det = ∏ i, (Xop (S i) x).det ^ d i := by
  let F (i : J) := diag (fun _ : Fin (d i) => Xop (S i) x)
  rw [regular]
  refine (transport (e.restrictScalars ℂ) _ (diag F) ?_).trans ?_
  · intro y
    change e (coords.symm x • y) = _
    rw [map_smul]
    funext i j
    exact (Xop_apply _ _ _).symm
  · rw [det_blocks]
    exact prod_congr rfl fun i _ => split _ _ _


section Polynomial
open MvPolynomial

def factor (S : Submodule ℂ[G] ℂ[G]) : MvPolynomial G ℂ :=
  let b := finBasis ℂ S
  Matrix.det (Matrix.of fun i j =>
    ∑ g : G, C (LinearMap.toMatrix b b (act S g) i j) * X g)

lemma factor_eval (S : Submodule ℂ[G] ℂ[G]) (x : G → ℂ) :
    eval x (factor S) = (Xop S x).det := by
  let b := finBasis ℂ S
  unfold factor
  rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  simp [b,Xop,Matrix.sum_apply,mul_comm]

lemma factor_homogeneous (S : Submodule ℂ[G] ℂ[G]) :
    (factor S).IsHomogeneous (finrank ℂ S) := by
  let n := finrank ℂ S
  have hn : n = 0 + ∑ _ : Fin n, 1 := by simp
  rw [show finrank ℂ S = _ from hn]
  unfold factor
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  apply IsHomogeneous.mul
  · exact isHomogeneous_C _ _
  · apply IsHomogeneous.prod
    intro j _
    simp only [Matrix.of_apply]
    apply IsHomogeneous.sum
    intro g _
    exact isHomogeneous_C_mul_X _ _

lemma factor_ne (S : Submodule ℂ[G] ℂ[G]) : factor S ≠ 0 := by
  intro e
  have h := factor_eval S (Pi.single 1 1)
  rw [e,map_zero] at h
  simp [Xop,Pi.single_apply,ite_smul] at h

def genericMatrix : Matrix G G (MvPolynomial G ℂ) := Matrix.of fun g h => X (g*h⁻¹)

lemma polynomial_decomposition [DecidableEq G] {J : Type u} [Fintype J]
    (S : J → Submodule ℂ[G] ℂ[G]) (d : J → ℕ)
    (e : ℂ[G] ≃ₗ[ℂ[G]] (∀ i, Fin (d i) → S i)) :
    (genericMatrix (G := G)).det = ∏ i, factor (S i) ^ d i := by
  apply MvPolynomial.funext
  intro x
  rw [RingHom.map_det,map_prod]
  have he : (genericMatrix (G := G)).map (eval x) = groupMatrix x := by
    ext i j
    simp [genericMatrix, groupMatrix]
  rw [RingHom.mapMatrix_apply,he,decomposition S d e]
  exact prod_congr rfl fun i _ => by rw [map_pow,factor_eval]

end Polynomial


/-- Evaluate with coefficients of y·1 − g. The trace can be recovered
even when the dimensions are not known beforehand. -/
lemma readCharacter (S T : Submodule ℂ[G] ℂ[G]) (h : factor S = factor T) :
    (act S).character = (act T).character := by
  funext g
  have cp : (act S g).charpoly = (act T g).charpoly := by
    apply Polynomial.funext
    intro y
    let x : G → ℂ := Pi.single 1 y - Pi.single g 1
    have hx (U : Submodule ℂ[G] ℂ[G]) : Xop U x =
        algebraMap ℂ (Module.End ℂ U) y - act U g := by
      have xs : Xop U x = Xop U (Pi.single 1 y) - Xop U (Pi.single g 1) := by
        apply LinearMap.ext
        intro v
        simp only [Xop,x,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
          Pi.sub_apply,sub_smul,sum_sub_distrib]
      rw [xs]
      simp [Xop,Pi.single_apply,ite_smul,Algebra.algebraMap_eq_smul_one]
    rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly, ← hx, ← hx,
      ← factor_eval, ← factor_eval,h]
  have trace (U : Submodule ℂ[G] ℂ[G]) :
      (act U).character g = -(act U g).charpoly.nextCoeff := by
    rw [character,LinearMap.trace_eq_matrix_trace _ (Module.Free.chooseBasis ℂ U),
      Matrix.trace_eq_neg_charpoly_nextCoeff]
    rfl
  rw [trace,trace,cp]

omit [Fintype G] in
lemma simple (S : Submodule ℂ[G] ℂ[G]) [IsSimpleModule ℂ[G] S] :
    IsIrreducible (act S) := by
  rw [irreducible_iff_isSimpleModule_asModule]
  have h : (act S).asAlgebraHom = Algebra.lsmul ℂ ℂ S (A := ℂ[G]) := by
    unfold act ofModule' asAlgebraHom
    exact (MonoidAlgebra.lift ℂ _ G).apply_symm_apply _
  let e : (act S).asModule ≃ₗ[ℂ[G]] S :=
    { (act S).asModuleEquiv.toAddEquiv with
      map_smul' := by
        intro a x
        change (act S).asModuleEquiv (a • x) = a • (act S).asModuleEquiv x
        rw [asModuleEquiv_map_smul,h]; rfl }
  exact IsSimpleModule.congr e

lemma equiv_of_factor (S T : Submodule ℂ[G] ℂ[G]) [IsSimpleModule ℂ[G] S]
    (h : factor S = factor T) : Nonempty (S ≃ₗ[ℂ[G]] T) := by
  have := simple S
  obtain ⟨e⟩ := iso_of_char (act S) (act T) (readCharacter S T h).symm
  refine ⟨{ e.toLinearEquiv.toAddEquiv with map_smul' := ?_ }⟩
  intro a x
  change e (a • x) = a • e x
  induction a using MonoidAlgebra.induction_on with
  | of g => exact IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
  | smul r a ha => rw [smul_assoc,smul_assoc,map_smul,ha]


/-- Full polynomial identity, indexed by a complete irredundant list
of simple complex group-algebra modules, with their group actions. -/
theorem certificate (G : Type u) [Group G] [Fintype G] [DecidableEq G] :
    ∃ (J : Type u) (_ : Fintype J) (S : J → Submodule ℂ[G] ℂ[G]),
      (∀ i, IsSimpleModule ℂ[G] (S i)) ∧
      (∀ i, IsIrreducible (act (S i))) ∧
      (∀ i j, Nonempty (S i ≃ₗ[ℂ[G]] S j) → i = j) ∧
      (∀ (V : Type u) [AddCommGroup V] [Module ℂ[G] V] [IsSimpleModule ℂ[G] V],
        ∃ i, Nonempty (S i ≃ₗ[ℂ[G]] V)) ∧
      (genericMatrix (G := G)).det = ∏ i, factor (S i) ^ finrank ℂ (S i) ∧
      (∀ i x, MvPolynomial.eval x (factor (S i)) =
        (∑ g : G, x g • act (S i) g).det) ∧
      (∀ i, (factor (S i)).IsHomogeneous (finrank ℂ (S i))) ∧
      (∀ i, (factor (S i)).totalDegree = finrank ℂ (S i)) ∧
      Function.Injective (fun i => factor (S i)) := by
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨J,ft,S,d,hs,_,sep,⟨e⟩,_⟩ := blocks ℂ[G]
  have deg := multiplicity S d e sep
  refine ⟨J,ft,S,hs,fun i => simple _,sep,fun V _ _ _ => exhaustive S d e V,
    ?_,fun i => factor_eval _,fun i => factor_homogeneous _,
    fun i => (factor_homogeneous _).totalDegree (factor_ne _),
    fun i j h => sep i j (equiv_of_factor _ _ h)⟩
  simp_rw [deg]
  exact polynomial_decomposition S d e

end Arche.Lessons.Astra.ClaimsCharacters1.Determinant

