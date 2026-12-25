import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic

/-! A larger field of numbers. `V_L` is Mathlib's `L ⊗[K] V`, and `K ⊆ L` is given by
`Algebra K L`. -/

namespace Arche.Lessons.First.L2Tensors.Scalars
open Module TensorProduct

noncomputable section
variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]

/-- Step 1. The number `b` acts as `μ_b ⊗ 1`, with `μ_b a = b a`. -/
def act (b : L) : L ⊗[K] V →ₗ[K] L ⊗[K] V := map (LinearMap.mulLeft K b) LinearMap.id

lemma act_tmul (b a : L) (v : V) : act b (a ⊗ₜ[K] v) = (b * a) ⊗ₜ v := by simp [act]

/-- Step 1. The laws hold on products, so they hold everywhere. -/
@[instance_reducible]
def multiples : Module L (L ⊗[K] V) where
  smul b x := act b x
  one_smul x := by
    change act 1 x = x
    have : act (1 : L) = (LinearMap.id : L ⊗[K] V →ₗ[K] _) :=
      TensorProduct.ext' fun a v => by simp [act_tmul]
    rw [this]; rfl
  mul_smul b c x := by
    change act (b * c) x = act b (act c x)
    have : act (b * c) = (act b ∘ₗ act c : L ⊗[K] V →ₗ[K] _) :=
      TensorProduct.ext' fun a v => by simp [act_tmul, mul_assoc]
    rw [this]; rfl
  add_smul b c x := by
    change act (b + c) x = act b x + act c x
    have : act (b + c) = (act b + act c : L ⊗[K] V →ₗ[K] _) :=
      TensorProduct.ext' fun a v => by simp [act_tmul, add_mul, add_tmul]
    rw [this]; rfl
  smul_zero b := map_zero (act b)
  smul_add b := map_add (act b)
  zero_smul x := by
    change act 0 x = 0
    have : act (0 : L) = (0 : L ⊗[K] V →ₗ[K] _) :=
      TensorProduct.ext' fun a v => by simp [act_tmul]
    rw [this]; rfl

/-- The multiples of step 1 are the ones that Mathlib uses on `L ⊗[K] V`. -/
lemma smul_eq (b : L) (x : L ⊗[K] V) : b • x = act b x := by
  induction x with
  | tmul a v => rw [act_tmul, smul_tmul', smul_eq_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy]

lemma multiples_eq : (multiples : Module L (L ⊗[K] V)) = TensorProduct.leftModule :=
  Module.ext (by funext b x; exact (smul_eq b x).symm)

/-- Step 1, end: for `b ∈ K` this is the old multiple. -/
lemma old_multiple (b : K) (x : L ⊗[K] V) : algebraMap K L b • x = b • x := by
  have : act (algebraMap K L b) = (b • LinearMap.id : L ⊗[K] V →ₗ[K] _) :=
    TensorProduct.ext' fun a v => by simp [act_tmul, smul_tmul', Algebra.smul_def]
  rw [smul_eq, this]; rfl

lemma collect (a : L) (v : V) : a ⊗ₜ[K] v = a • ((1 : L) ⊗ₜ[K] v) := by
  rw [smul_tmul', smul_eq_mul, mul_one]

section basis
variable {ι : Type*} (v : Basis ι K V)

/-- Step 2. The coefficients `c_{ki}` of `∑ a_i ⊗ v_i` are the coefficients of the `a_i`. -/
lemma coefficients {κ : Type*} (l : Basis κ K L) (s : Finset ι) (a : ι → L) (k : κ) (i : ι)
    (hi : i ∈ s) : (l.tensorProduct v).repr (∑ j ∈ s, a j ⊗ₜ v j) (k, i) = l.repr (a i) k := by
  classical
  rw [map_sum, sum_apply, Finset.sum_eq_single i]
  · simp [Basis.tensorProduct_repr_tmul_apply]
  · intro j _ ne
    simp [Basis.tensorProduct_repr_tmul_apply, ne]
  · exact fun no => (no hi).elim

/-- Step 2. The `a_i` are determined. -/
lemma independent : LinearIndependent L fun i => (1 : L) ⊗ₜ[K] v i := by
  let l := Basis.ofVectorSpace K L
  rw [linearIndependent_iff']
  intro s a zero i hi
  simp_rw [← collect] at zero
  refine l.repr.injective (Finsupp.ext fun k => ?_)
  rw [← coefficients v l s a k i hi, zero]
  simp

/-- Step 2. Every `x` is a sum of multiples of the `1 ⊗ v_i`. -/
lemma spanning : ⊤ ≤ Submodule.span L (Set.range fun i => (1 : L) ⊗ₜ[K] v i) := by
  let l := Basis.ofVectorSpace K L
  intro x _
  rw [← (l.tensorProduct v).linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun p _ => ?_
  dsimp only
  rw [Basis.tensorProduct_apply', ← old_multiple, collect]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.2, rfl⟩))

/-- Part (b). The basis `1 ⊗ v_i`. -/
def basis : Basis ι L (L ⊗[K] V) := Basis.mk (independent v) (spanning v)

lemma basis_apply (i : ι) : basis (L := L) v i = 1 ⊗ₜ v i := by simp [basis]

end basis

section maps
variable {W : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]

/-- Step 3. The map `(a, v) ↦ a f(v)`, bilinear over `K`, gives a map linear over `K`. -/
def overK (f : V →ₗ[K] W) : L ⊗[K] V →ₗ[K] W :=
  lift (LinearMap.mk₂ K (fun (a : L) v => a • f v) (fun a a' v => add_smul _ _ _)
    (fun c a v => smul_assoc _ _ _) (fun a v v' => by rw [map_add, smul_add])
    (fun c a v => by
      rw [map_smul, ← algebraMap_smul L c (f v), ← algebraMap_smul L c (a • f v), smul_comm]))

lemma overK_tmul (f : V →ₗ[K] W) (a : L) (v : V) : overK f (a ⊗ₜ v) = a • f v := by simp [overK]

/-- Step 3. It is linear over `L`. -/
def overL (f : V →ₗ[K] W) : L ⊗[K] V →ₗ[L] W where
  toFun := overK f
  map_add' := map_add _
  map_smul' b x := by
    induction x with
    | tmul a v => simp [smul_tmul', overK_tmul, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

omit [Module K W] [IsScalarTower K L W] in
/-- Step 3. It is the only one. -/
lemma unique {F G : L ⊗[K] V →ₗ[L] W} (h : ∀ v, F (1 ⊗ₜ v) = G (1 ⊗ₜ v)) : F = G := by
  refine LinearMap.ext fun x => ?_
  induction x with
  | tmul a v => rw [collect, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

lemma extension (f : V →ₗ[K] W) : ∃! F : L ⊗[K] V →ₗ[L] W, ∀ v, F (1 ⊗ₜ v) = f v := by
  have val (v) : overL (L := L) f (1 ⊗ₜ v) = f v := by
    change overK f _ = _
    rw [overK_tmul, one_smul]
  exact ⟨overL f, val, fun G hG => unique fun v => by rw [hG, val]⟩

end maps

/-- Step 4. The matrix of `T_L`. -/
lemma matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Basis ι K V) (T : V →ₗ[K] V)
    (TL : L ⊗[K] V →ₗ[L] L ⊗[K] V) (h : ∀ v, TL (1 ⊗ₜ v) = 1 ⊗ₜ T v) :
    LinearMap.toMatrix (basis v) (basis v) TL = (LinearMap.toMatrix v v T).map (algebraMap K L) := by
  ext i j
  have e : TL (basis v j) = ∑ i, algebraMap K L (LinearMap.toMatrix v v T i j) • basis v i := by
    rw [basis_apply, h]
    conv_lhs => rw [← v.sum_repr (T (v j)), tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tmul_smul, old_multiple, basis_apply, LinearMap.toMatrix_apply]
  rw [LinearMap.toMatrix_apply, e, Basis.repr_sum_self, Matrix.map_apply]

/-- lin.bilinear.scalars.proof. Parts (a), (b), (c), (d) for `V_L = L ⊗[K] V`. -/
theorem scalars.{u, w, z} (K : Type z) (L : Type u) (V : Type w) [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] :
    -- (a)
    (∃ m : Module L (L ⊗[K] V), m = TensorProduct.leftModule ∧
      (∀ (b a : L) (v : V), m.smul b (a ⊗ₜ v) = (b * a) ⊗ₜ v) ∧
      ∀ (b : K) (x : L ⊗[K] V), m.smul (algebraMap K L b) x = b • x) ∧
    -- (b)
    ((∀ {ι : Type*} (v : Basis ι K V), ∃ w : Basis ι L (L ⊗[K] V), ∀ i, w i = 1 ⊗ₜ v i) ∧
      Module.rank L (L ⊗[K] V) = Cardinal.lift (Module.rank K V) ∧
      finrank L (L ⊗[K] V) = finrank K V) ∧
    -- (c)
    (∀ {W : Type*} [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
      (f : V →ₗ[K] W), ∃! F : L ⊗[K] V →ₗ[L] W, ∀ v, F (1 ⊗ₜ v) = f v) ∧
    -- (d)
    ∀ T : V →ₗ[K] V, ∃ TL : L ⊗[K] V →ₗ[L] L ⊗[K] V, (∀ v, TL (1 ⊗ₜ v) = 1 ⊗ₜ T v) ∧
      (∀ S : L ⊗[K] V →ₗ[L] L ⊗[K] V, (∀ v, S (1 ⊗ₜ v) = 1 ⊗ₜ T v) → S = TL) ∧
      (∀ {n : ℕ} (v : Basis (Fin n) K V) (w : Basis (Fin n) L (L ⊗[K] V)), (∀ i, w i = 1 ⊗ₜ v i) →
        LinearMap.toMatrix w w TL = (LinearMap.toMatrix v v T).map (algebraMap K L)) ∧
      (∀ [FiniteDimensional K V], LinearMap.det TL = algebraMap K L (LinearMap.det T) ∧
        TL.charpoly = T.charpoly.map (algebraMap K L)) := by
  have rk : Module.rank L (L ⊗[K] V) = Cardinal.lift (Module.rank K V) := by
    let v := Basis.ofVectorSpace K V
    have h := (basis (L := L) v).mk_eq_rank
    rw [v.mk_eq_rank''] at h
    refine (Cardinal.lift_id'.{w, max u w} (Module.rank L (L ⊗[K] V))).symm.trans (h.symm.trans ?_)
    exact congrFun Cardinal.lift_umax.{w, u} _
  refine ⟨⟨multiples, multiples_eq, act_tmul, fun b x => ?_⟩, ⟨fun v => ⟨basis v, basis_apply v⟩,
    rk, ?_⟩, extension, fun T => ?_⟩
  · exact (smul_eq _ x).symm.trans (old_multiple b x)
  · rw [finrank, rk, Cardinal.toNat_lift, finrank]
  · obtain ⟨TL, h, u⟩ := extension (L := L) ((TensorProduct.mk K L V 1) ∘ₗ T)
    have h' (v : V) : TL (1 ⊗ₜ v) = 1 ⊗ₜ T v := h v
    refine ⟨TL, h', fun S hS => u S hS, fun v w hw => ?_, ?_⟩
    · have : w = basis v := Basis.eq_of_apply_eq fun i => by rw [hw, basis_apply]
      rw [this, matrix v T TL h']
    · intro _
      let v := finBasis K V
      have e := matrix v T TL h'
      constructor
      · rw [← LinearMap.det_toMatrix (basis v), e, ← LinearMap.det_toMatrix v, RingHom.map_det]
        rfl
      · rw [← LinearMap.charpoly_toMatrix TL (basis v), e, Matrix.charpoly_map,
          LinearMap.charpoly_toMatrix]

end
end Arche.Lessons.First.L2Tensors.Scalars
