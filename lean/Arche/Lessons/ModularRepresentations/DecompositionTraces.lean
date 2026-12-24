import Arche.Lessons.ModularRepresentations.ProjectiveCharacters
import Arche.Lessons.NoncommutativeRings.Maschke

/-! Extension of scalars of an `O[G]`-module, and the characters of modules over a field of
characteristic 0. Auxiliary to Decomposition.lean. -/

namespace Arche.Lessons.ModularRepresentations.DecompositionTraces

open Module IsLocalRing MonoidAlgebra Shared ProjectiveHead ProjectiveMaps
  ProjectiveCharactersReduction ProjectiveCharactersLift BrauerCharactersBasic
open scoped TensorProduct
noncomputable section
set_option linter.unusedSectionVars false

/-! ### Extension of scalars -/
section Extension
variable {O : Type*} [CommRing O] (F : Type*) [Field F] [Algebra O F] {G : Type*} [Group G]
  (L : Type*) [AddCommGroup L] [Module O L] [Module O[G] L] [IsScalarTower O O[G] L]

/-- The representation of `G` on `F ⊗_O L`. -/
def extRep : Representation F G (F ⊗[O] L) where
  toFun g := (act O L g).baseChange F
  map_one' := by rw [act_one]; exact LinearMap.baseChange_id
  map_mul' g h := by rw [act_mul]; exact LinearMap.baseChange_comp _ _

variable (O G) in
/-- The `F[G]`-module `F ⊗_O L`. -/
def Ext := (extRep (O := O) F (G := G) L).asModule

instance : AddCommGroup (Ext O F G L) := inferInstanceAs (AddCommGroup (F ⊗[O] L))
instance : Module F (Ext O F G L) := inferInstanceAs (Module F (F ⊗[O] L))
instance : Module F[G] (Ext O F G L) := inferInstanceAs (Module F[G] (extRep (O := O) F (G := G) L).asModule)
instance : IsScalarTower F F[G] (Ext O F G L) :=
  inferInstanceAs (IsScalarTower F F[G] (extRep (O := O) F (G := G) L).asModule)
instance [Module.Finite O L] : FiniteDimensional F (Ext O F G L) :=
  inferInstanceAs (Module.Finite F (F ⊗[O] L))

/-- `x ↦ 1 ⊗ x`. -/
def ext1 : L →ₛₗ[algebraMap O F] Ext O F G L where
  toFun x := ((1 : F) ⊗ₜ[O] x : F ⊗[O] L)
  map_add' x y := TensorProduct.tmul_add _ _ _
  map_smul' c x := by
    change ((1 : F) ⊗ₜ[O] (c • x) : F ⊗[O] L) = (algebraMap O F c) • ((1 : F) ⊗ₜ[O] x)
    rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, Algebra.smul_def, smul_eq_mul]

theorem act_ext (g : G) : act F (Ext O F G L) g = (act O L g).baseChange F :=
  LinearMap.ext fun x => ((extRep (O := O) F (G := G) L).single_smul (1 : F) g x).trans (one_smul _ _)

/-- The trace does not change. -/
theorem trace_ext [Module.Free O L] [Module.Finite O L] (g : G) :
    LinearMap.trace F (Ext O F G L) (act F (Ext O F G L) g) =
      algebraMap O F (LinearMap.trace O L (act O L g)) := by
  rw [act_ext]; exact LinearMap.trace_baseChange _ F

end Extension

/-- The reduction `L/𝔪L` exists as a `K[G]`-module for every lattice; it is `K ⊗_O L`. -/
theorem exists_reduction {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] {res : O →+* K}
    (hres : Function.Surjective res) {G : Type*} [Group G] (L : Type*) [AddCommGroup L] [Module O L]
    [Module O[G] L] [IsScalarTower O O[G] L] [Module.Free O L] [Module.Finite O L] :
    letI := res.toAlgebra
    IsReduction (res := res) G (ext1 (G := G) K L) := by
  let _ := res.toAlgebra
  refine { surj := fun x => ?_, ker := fun x hx => ?_, equiv := fun g x => ?_ }
  · refine TensorProduct.inductionOn (motive := fun z : K ⊗[O] L => ∃ y, ext1 (G := G) K L y = z) x
      (fun c y => ?_) fun a b ⟨y, hy⟩ ⟨z, hz⟩ => ⟨y + z, ?_⟩
    · obtain ⟨d, rfl⟩ := hres c
      refine ⟨d • y, ?_⟩
      rw [LinearMap.map_smulₛₗ]
      change (res d) • ((1 : K) ⊗ₜ[O] y) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    · rw [map_add, hy, hz]; rfl
  · let b := Module.Free.chooseBasis O L
    refine (mem_iff_coord b).mpr fun i => ?_
    rw [← res_mem hres]
    have h := congrArg (fun z => (Algebra.TensorProduct.basis K b).repr z i)
      (show ((1 : K) ⊗ₜ[O] x : K ⊗[O] L) = 0 from hx)
    simp only [Algebra.TensorProduct.basis_repr_tmul, map_zero] at h
    have h : algebraMap O K (b.repr x i) = 0 := by simpa [Algebra.smul_def] using h
    exact h
  · exact (LinearMap.congr_fun (act_ext (O := O) K (G := G) L g) (ext1 K L x)).symm

/-! ### Characters -/
section Characters
variable (F : Type*) [Field F] {G : Type*} [Group G]
  (V : Type*) [AddCommGroup V] [Module F V] [Module F[G] V] [IsScalarTower F F[G] V]
  [FiniteDimensional F V]
  (W : Type*) [AddCommGroup W] [Module F W] [Module F[G] W] [IsScalarTower F F[G] W]
  [FiniteDimensional F W]

/-- The character of `V`. -/
def chi (g : G) : F := LinearMap.trace F V (act F V g)

variable {V W} in
theorem chi_congr (e : V ≃ₗ[F[G]] W) (g : G) : chi F V g = chi F W g := by
  rw [chi, chi, ← act_conj F e, LinearMap.trace_conj']

theorem chi_conj {g h : G} (hgh : IsConj g h) : chi F V g = chi F V h := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hgh
  rw [chi, chi, act_mul, LinearMap.trace_mul_comm, ← act_mul, ← mul_assoc, inv_mul_cancel, one_mul]

theorem chi_pi {κ : Type*} [Fintype κ] (V : κ → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module F (V i)] [∀ i, Module F[G] (V i)] [∀ i, IsScalarTower F F[G] (V i)]
    [∀ i, FiniteDimensional F (V i)] (g : G) : chi F (∀ i, V i) g = ∑ i, chi F (V i) g := by
  classical
  let b (i) := finBasis F (V i)
  rw [chi, LinearMap.trace_eq_matrix_trace F (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chi, LinearMap.trace_eq_matrix_trace F (b i), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Pi.basis_repr, Pi.basis_apply]
  change (b i).repr (single g (1 : F) • (Pi.single i (b i j) : ∀ i, V i) i) j = _
  rw [Pi.single_eq_same]; rfl

variable [Fintype G] [CharZero F]

/-- Orthogonality: `1/|G| ∑ χ_V(g⁻¹) χ_W(g) = dim Hom(V, W)`. -/
theorem chi_pairing : (Fintype.card G : F)⁻¹ * ∑ g : G, chi F V g⁻¹ * chi F W g =
    homDim F F[G] V W := by
  have h0 : (Nat.card G : F) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ := invertibleOfNonzero h0
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (rep F (G := G) V) (rep F W)
  rw [Nat.card_eq_fintype_card] at h
  rw [homDim, Finset.sum_congr rfl fun g _ => mul_comm (chi F V g⁻¹) (chi F W g)]
  refine h.trans (congrArg _ (LinearEquiv.finrank_eq ?_))
  exact
    { toFun := fun f => equivariantOfLinearOfComm f.toLinearMap fun g v => Representation.IntertwiningMap.isIntertwining _ _ f g v
      invFun := fun f => ⟨f.restrictScalars F, fun g => LinearMap.ext fun v => f.map_smul _ v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `dim Hom(V, W) = dim Hom(W, V)`. -/
theorem homDim_symm : homDim F F[G] V W = homDim F F[G] W V := by
  have : ((homDim F F[G] V W : ℕ) : F) = (homDim F F[G] W V : ℕ) := by
    rw [← chi_pairing, ← chi_pairing, ← Equiv.sum_comp (Equiv.inv G)]
    simp only [Equiv.inv_apply, inv_inv, mul_comm]
  exact_mod_cast this

variable [IsAlgClosed F] {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module F (V i)] [∀ i, Module F[G] (V i)] [∀ i, IsScalarTower F F[G] (V i)]
  [∀ i, FiniteDimensional F (V i)] (hV : IsSimpleList F[G] V)
include hV

theorem homDim_list [DecidableEq κ] (i j : κ) :
    homDim F F[G] (V i) (V j) = if i = j then 1 else 0 := by
  classical
  have := hV.simple
  rw [homDim_simple F]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, ite_eq_left ⟨LinearEquiv.refl _ _⟩]
  · rw [ite_eq_right h, ite_eq_right fun e => h (hV.distinct j i e).symm]

/-- By Maschke's theorem `W` is the sum of the `V_i`, each taken `dim Hom(V_i, W)` times. -/
theorem decompose : ∃ m : κ → ℕ, (∀ i, homDim F F[G] (V i) W = m i) ∧
    Nonempty (W ≃ₗ[F[G]] ∀ i, Fin (m i) → V i) := by
  classical
  have : NeZero (Nat.card G : F) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : IsSemisimpleRing F[G] := inferInstance
  have : Module.Finite F[G] W := Module.Finite.of_restrictScalars_finite F F[G] W
  obtain ⟨m, ⟨e⟩⟩ := semisimple_sum hV W
  refine ⟨m, fun i => ?_, ⟨e⟩⟩
  rw [homDim_symm, homDim_congr F e (LinearEquiv.refl _ (V i)), homDim_pi F]
  simp [homDim_list F hV]

theorem chi_decompose (g : G) : chi F W g = ∑ i, (homDim F F[G] (V i) W : F) * chi F (V i) g := by
  obtain ⟨m, hm, ⟨e⟩⟩ := decompose F W hV
  rw [chi_congr F e, chi_pi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chi_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]

end Characters
end
end Arche.Lessons.ModularRepresentations.DecompositionTraces
