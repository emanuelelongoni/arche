import Arche.Lessons.KTheory.Shared
import Arche.Lessons.VectorBundles.Projections
import Mathlib.RingTheory.Flat.Basic

/-! `top.bundles.tensor.proof`: the tensor product of vector bundles.  The construction of `E ⊗ F`
from the frames `φ ⊗ ψ` is in `Shared`. -/

namespace Arche.Lessons.KTheory.Tensor

open Set Topology Matrix TensorProduct
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.VectorBundles.Cocycles Arche.Lessons.VectorBundles.Projections Shared

universe u v w v' w' t z

variable {K : Type t} [RCLike K] {X : Type u} [TopologicalSpace X]

/-! ### Linear algebra: the natural maps in bases -/

section Linear

variable {V W Z : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] {k l m : ℕ} (f : (Fin k → K) ≃ₗ[K] V) (g : (Fin l → K) ≃ₗ[K] W)
  (h : (Fin m → K) ≃ₗ[K] Z)

/-- The basis `f ⊗ g` of `V ⊗ W`. -/
noncomputable def tens : (Fin (k * l) → K) ≃ₗ[K] V ⊗[K] W :=
  (kronL K k l).trans (TensorProduct.congr f g)

lemma tens_unique (χ : (Fin (k * l) → K) ≃ₗ[K] V ⊗[K] W)
    (hχ : ∀ a b, χ ((kronL K k l).symm (a ⊗ₜ b)) = f a ⊗ₜ g b) : χ = tens f g := by
  ext1 s
  obtain ⟨s, rfl⟩ := (kronL K k l).symm.surjective s
  rw [tens, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  induction s using TensorProduct.inductionOn with
  | tmul a b => rw [hχ]; simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The matrix of `u ⊗ v ↦ v ⊗ u`. -/
noncomputable def commL (K : Type t) [RCLike K] (k l : ℕ) :
    (Fin (k * l) → K) ≃ₗ[K] (Fin (l * k) → K) :=
  (kronL K k l).trans ((TensorProduct.comm K _ _).trans (kronL K l k).symm)

lemma comm_tens (w : Fin (k * l) → K) :
    TensorProduct.comm K V W (tens f g w) = tens g f (commL K k l w) := by
  simp only [tens, commL, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  induction kronL K k l w using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The matrix of `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`. -/
noncomputable def assocL (K : Type t) [RCLike K] (k l m : ℕ) :
    (Fin (k * l * m) → K) ≃ₗ[K] (Fin (k * (l * m)) → K) :=
  (kronL K (k * l) m).trans ((TensorProduct.congr (kronL K k l) (.refl K _)).trans
    ((TensorProduct.assoc K _ _ _).trans ((TensorProduct.congr (.refl K _)
      (kronL K l m).symm).trans (kronL K k (l * m)).symm)))

lemma assoc_tens (w : Fin (k * l * m) → K) :
    TensorProduct.assoc K V W Z (tens (tens f g) h w) = tens f (tens g h) (assocL K k l m w) := by
  simp only [tens, assocL, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  induction kronL K (k * l) m w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a c =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.trans_apply, LinearEquiv.refl_apply]
    induction kronL K k l a using TensorProduct.inductionOn with
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

/-- The matrix of `u ⊗ (v, w) ↦ (u ⊗ v, u ⊗ w)`. -/
noncomputable def distribL (K : Type t) [RCLike K] (k l m : ℕ) :
    (Fin (k * (l + m)) → K) ≃ₗ[K] (Fin (k * l + k * m) → K) :=
  (kronL K k (l + m)).trans ((TensorProduct.congr (.refl K _) (appendL K l m)).trans
    ((TensorProduct.prodRight K K _ _ _).trans (((kronL K k l).symm.prodCongr
      (kronL K k m).symm).trans (appendL K (k * l) (k * m)).symm)))

lemma distrib_tens (w : Fin (k * (l + m)) → K) :
    TensorProduct.prodRight K K V W Z (tens f ((appendL K l m).trans (g.prodCongr h)) w) =
      (appendL K (k * l) (k * m)).trans ((tens f g).prodCongr (tens f h))
        (distribL K k l m w) := by
  simp only [tens, distribL, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  induction kronL K k (l + m) w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a c => simp

/-- `K^1 = K`. -/
noncomputable def oneL (K : Type t) [RCLike K] : (Fin 1 → K) ≃ₗ[K] K :=
  LinearEquiv.funUnique (Fin 1) K K

/-- `c ⊗ u ↦ c u`. -/
noncomputable def lidL (K : Type t) [RCLike K] (V : Type*) [AddCommGroup V] [Module K V] :
    (Fin 1 → K) ⊗[K] V ≃ₗ[K] V :=
  (TensorProduct.congr (oneL K) (.refl K V)).trans (TensorProduct.lid K V)

lemma lid_tens (w : Fin (1 * k) → K) : lidL K V (tens (.refl K _) f w) =
    f (((kronL K 1 k).trans (lidL K _)) w) := by
  simp only [tens, lidL, LinearEquiv.trans_apply]
  induction kronL K 1 k w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a c => simp

end Linear

/-! ### Step 1: the topology -/

/-- `top.bundles.tensor.proof`, part (a): there is exactly one topology on `E ⊗ F` that makes it a
vector bundle such that all `φ ⊗ ψ` are frames. -/
theorem existsUnique_topology (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) :
    ∃! _τ : TopologicalSpace (Pt fun x => E.Fib x ⊗[K] F.Fib x),
      Continuous (Pt.base : Pt (fun x => E.Fib x ⊗[K] F.Fib x) → X) ∧
      (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k,
        Nonempty (Frame K (fun x => E.Fib x ⊗[K] F.Fib x) U k)) ∧
      ∀ (U : Set X), IsOpen U → ∀ (k l : ℕ) (φ : E.FrameOn U k) (ψ : F.FrameOn U l),
        ∃ χ : Frame K (fun x => E.Fib x ⊗[K] F.Fib x) U (k * l), ∀ x (a : Fin k → K)
          (b : Fin l → K), χ.equiv x ((kronL K k l).symm (a ⊗ₜ b)) = φ.equiv x a ⊗ₜ ψ.equiv x b := by
  refine ⟨(tensorAtlas E F).top, ⟨(tensor E F).cont_base, (tensor E F).exists_frame,
    fun U hU k l φ ψ => ⟨tensorFrame hU φ ψ, fun x a b => ?_⟩⟩, fun τ hτ => ?_⟩
  · change TensorProduct.congr (φ.equiv x) (ψ.equiv x) (kronL K k l _) = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  · refine (tensorAtlas E F).top_unique τ hτ.1 fun i => ?_
    obtain ⟨χ, hχ⟩ := hτ.2.2 i.U i.isOpen i.k i.l i.φ i.ψ
    exact ⟨χ, funext fun x => tens_unique _ _ _ (hχ x)⟩

/-! ### Step 2: natural maps -/

section Natural

variable {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X} {E' : VBundle.{u, v'} K X}
  {F' : VBundle.{u, w'} K X}

/-- `α ⊗ β`, with the matrices `a(x) ⊗ b(x)` in frames. -/
noncomputable def homTensor (f : Hom E E') (g : Hom F F') : Hom (tensor E F) (tensor E' F') where
  lin x := TensorProduct.map (f.lin x) (g.lin x)
  cont := by
    refine continuous_of_matrices (E := tensor E F) (F := tensor E' F')
      (fun x => TensorProduct.map (f.lin x) (g.lin x)) fun x => ?_
    obtain ⟨U, hU, hx, k, l, ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames E F x
    obtain ⟨V, hV, hx', k', l', ⟨φ'⟩, ⟨ψ'⟩⟩ := exists_frames E' F' x
    let φ := φ.restrict (V := U ∩ V) inter_subset_left
    let ψ := ψ.restrict (V := U ∩ V) inter_subset_left
    let φ' := φ'.restrict (V := U ∩ V) inter_subset_right
    let ψ' := ψ'.restrict (V := U ∩ V) inter_subset_right
    exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩, k * l, k' * l', tensorFrame (hU.inter hV) φ ψ,
      tensorFrame (hU.inter hV) φ' ψ', fun x => kron (matrixOf f φ φ' x) (matrixOf g ψ ψ' x),
      continuous_kron (continuous_matrixOf _ _ _) (continuous_matrixOf _ _ _), fun x v =>
        tensorEquiv_mulVec x.2 x.2 φ' ψ' φ ψ (f.lin x) (g.lin x) _ _ (matrixOf_spec f φ φ' x)
          (matrixOf_spec g ψ ψ' x) v⟩

/-- Tensor products of isomorphic bundles are isomorphic. -/
theorem isom_tensor (h : Isom E E') (h' : Isom F F') : Isom (tensor E F) (tensor E' F') := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := h'
  exact isom_of_bijective (homTensor f.toHom g.toHom) fun x =>
    (TensorProduct.congr (f.lin x) (g.lin x)).bijective

/-- `u ⊗ v ↦ v ⊗ u`. -/
noncomputable def tensorComm (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) :
    Iso (tensor E F) (tensor F E) :=
  isoOfConst (E := tensor E F) (F := tensor F E)
    (fun x => TensorProduct.comm K (E.Fib x) (F.Fib x)) fun x => by
    obtain ⟨U, hU, hx, k, l, ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames E F x
    exact ⟨U, hU, hx, k * l, l * k, tensorFrame hU φ ψ, tensorFrame hU ψ φ,
      (commL K k l).toLinearMap, fun x w => comm_tens (φ.equiv x) (ψ.equiv x) w⟩

variable {G : VBundle.{u, z} K X}

/-- Frames of three bundles over one open set. -/
lemma exists_frames₃ (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) (G : VBundle.{u, z} K X)
    (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k l m, Nonempty (E.FrameOn U k) ∧
      Nonempty (F.FrameOn U l) ∧ Nonempty (G.FrameOn U m) := by
  obtain ⟨U, hU, hx, k, l, ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames E F x
  obtain ⟨V, hV, hx', m, ⟨χ⟩⟩ := G.exists_frame x
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hx'⟩, k, l, m, ⟨φ.restrict inter_subset_left⟩,
    ⟨ψ.restrict inter_subset_left⟩, ⟨χ.restrict inter_subset_right⟩⟩

/-- `(u ⊗ v) ⊗ w ↦ u ⊗ (v ⊗ w)`. -/
noncomputable def tensorAssoc (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X)
    (G : VBundle.{u, z} K X) : Iso (tensor (tensor E F) G) (tensor E (tensor F G)) :=
  isoOfConst (E := tensor (tensor E F) G) (F := tensor E (tensor F G))
    (fun x => TensorProduct.assoc K (E.Fib x) (F.Fib x) (G.Fib x)) fun x => by
    obtain ⟨U, hU, hx, k, l, m, ⟨φ⟩, ⟨ψ⟩, ⟨χ⟩⟩ := exists_frames₃ E F G x
    exact ⟨U, hU, hx, k * l * m, k * (l * m), tensorFrame hU (tensorFrame hU φ ψ) χ,
      tensorFrame hU φ (tensorFrame hU ψ χ), (assocL K k l m).toLinearMap,
      fun x w => assoc_tens (φ.equiv x) (ψ.equiv x) (χ.equiv x) w⟩

/-- `u ⊗ (v, w) ↦ (u ⊗ v, u ⊗ w)`. -/
noncomputable def tensorSum (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X)
    (G : VBundle.{u, z} K X) : Iso (tensor E (F.sum G)) ((tensor E F).sum (tensor E G)) :=
  isoOfConst (E := tensor E (F.sum G)) (F := (tensor E F).sum (tensor E G))
    (fun x => TensorProduct.prodRight K K (E.Fib x) (F.Fib x) (G.Fib x)) fun x => by
    obtain ⟨U, hU, hx, k, l, m, ⟨φ⟩, ⟨ψ⟩, ⟨χ⟩⟩ := exists_frames₃ E F G x
    exact ⟨U, hU, hx, k * (l + m), k * l + k * m, tensorFrame hU φ (sumFrame ψ χ),
      sumFrame (tensorFrame hU φ ψ) (tensorFrame hU φ χ), (distribL K k l m).toLinearMap,
      fun x w => distrib_tens (φ.equiv x) (ψ.equiv x) (χ.equiv x) w⟩

/-- `c ⊗ u ↦ c u`. -/
noncomputable def oneTensor (E : VBundle.{u, v} K X) : Iso (tensor (trivial K X 1) E) E :=
  isoOfConst (E := tensor (trivial K X 1) E) (F := E)
    (fun x => lidL K (E.Fib x)) fun x => by
    obtain ⟨U, hU, hx, k, ⟨φ⟩⟩ := E.exists_frame x
    exact ⟨U, hU, hx, 1 * k, k, tensorFrame hU ((trivialFrame K X 1).restrict (subset_univ U)) φ,
      φ, ((kronL K 1 k).trans (lidL K _)).toLinearMap, fun x w => lid_tens (φ.equiv x) w⟩

/-- `h^*(E ⊗ F) ≅ h^*E ⊗ h^*F`: the fibres are equal, and the identity has the matrix `1`. -/
noncomputable def pullTensor {Y : Type*} [TopologicalSpace Y] (E : VBundle.{u, v} K X)
    (F : VBundle.{u, w} K X) (h : C(Y, X)) :
    Iso ((tensor E F).pull h) (tensor (E.pull h) (F.pull h)) :=
  isoOfConst (E := (tensor E F).pull h) (F := tensor (E.pull h) (F.pull h))
    (fun y => LinearEquiv.refl K (E.Fib (h y) ⊗[K] F.Fib (h y))) fun y => by
    obtain ⟨U, hU, hx, k, l, ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames E F (h y)
    exact ⟨h ⁻¹' U, hU.preimage h.continuous, hx, k * l, k * l, pullFrame h (tensorFrame hU φ ψ),
      tensorFrame (hU.preimage h.continuous) (pullFrame h φ) (pullFrame h ψ), LinearMap.id,
      fun x w => rfl⟩

end Natural

/-! ### Step 3: cocycles -/

/-- `A ⊗ B` for matrices with an inverse; the inverse is `A⁻¹ ⊗ B⁻¹`. -/
lemma kron_mul {k l : ℕ} (A A' : Matrix (Fin k) (Fin k) K) (B B' : Matrix (Fin l) (Fin l) K) :
    kron (A * A') (B * B') = kron A B * kron A' B' := by
  apply Matrix.mulVec_injective
  funext w
  apply (kronL K k l).injective
  change kronL K k l (_ *ᵥ w) = kronL K k l (_ *ᵥ w)
  rw [← Matrix.mulVec_mulVec, kronL_mulVec, kronL_mulVec, kronL_mulVec, Matrix.mulVecLin_mul,
    Matrix.mulVecLin_mul, TensorProduct.map_comp]; rfl

lemma kron_one (k l : ℕ) : kron (1 : Matrix (Fin k) (Fin k) K) (1 : Matrix (Fin l) (Fin l) K) = 1 := by
  apply Matrix.mulVec_injective
  funext w
  apply (kronL K k l).injective
  change kronL K k l (_ *ᵥ w) = kronL K k l (_ *ᵥ w)
  rw [kronL_mulVec, Matrix.mulVecLin_one, Matrix.mulVecLin_one, TensorProduct.map_id,
    Matrix.one_mulVec]; rfl

/-- `g ⊗ h` in `GL_{kl}(K)`. -/
def kronGL {k l : ℕ} (g : GL (Fin k) K) (h : GL (Fin l) K) : GL (Fin (k * l)) K where
  val := kron g.1 h.1
  inv := kron g.inv h.inv
  val_inv := by rw [← kron_mul, g.val_inv, h.val_inv, kron_one]
  inv_val := by rw [← kron_mul, g.inv_val, h.inv_val, kron_one]

variable {ι : Type z} {U : ι → Set X} {k l : ℕ}

/-- The cocycle `(g_ij ⊗ h_ij)`. -/
def kronCocycle (g : Cocycle K U k) (h : Cocycle K U l) : Cocycle K U (k * l) where
  g i j := ⟨fun x => kronGL (g.g i j x) (h.g i j x), Units.continuous_iff.2
    ⟨continuous_kron (Units.continuous_val.comp (g.g i j).continuous)
      (Units.continuous_val.comp (h.g i j).continuous),
    continuous_kron ((Units.continuous_iff.1 (g.g i j).continuous).2)
      ((Units.continuous_iff.1 (h.g i j).continuous).2)⟩⟩
  mul i j m x hi hj hm := Units.ext (by
    change kron _ _ * kron _ _ = kron _ _
    rw [← kron_mul, ← g.mul i j m x hi hj hm, ← h.mul i j m x hi hj hm]; rfl)

/-- `top.bundles.tensor.proof`, part (c): the frames `φ_i ⊗ ψ_i` have the cocycle
`(g_ij ⊗ h_ij)`. -/
theorem belongs_tensor {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X} (hU : ∀ i, IsOpen (U i))
    {φ : ∀ i, E.FrameOn (U i) k} {ψ : ∀ i, F.FrameOn (U i) l} {g : Cocycle K U k}
    {h : Cocycle K U l} (hg : Belongs φ g) (hh : Belongs ψ h) :
    Belongs (fun i => tensorFrame (hU i) (φ i) (ψ i)) (kronCocycle g h) := by
  intro i j x hi hj w
  refine Eq.trans ?_ (tensorEquiv_mulVec hi hj (φ i) (ψ i) (φ j) (ψ j) LinearMap.id LinearMap.id
    _ _ (hg i j x hi hj) (hh i j x hi hj) w)
  rw [TensorProduct.map_id]; rfl

/-- Matrices with one row commute, so the inverses of a cocycle of rank `1` form a cocycle. -/
def invCocycle (g : Cocycle K U 1) : Cocycle K U 1 where
  g i j := (g.g i j)⁻¹
  mul i j m x hi hj hm := by
    have hc : ∀ a b : GL (Fin 1) K, a * b = b * a := fun a b => Units.ext (by
      ext p q
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim p 0,
        Subsingleton.elim q 0]
      exact mul_comm _ _)
    change (g.g i j ⟨x, hi, hj⟩)⁻¹ * (g.g j m ⟨x, hj, hm⟩)⁻¹ = (g.g i m ⟨x, hi, hm⟩)⁻¹
    rw [← _root_.mul_inv_rev, hc, g.mul i j m x hi hj hm]

/-- The values of `(g_ij) ⊗ (g_ij⁻¹)` are `1`. -/
lemma kron_inv (g : GL (Fin 1) K) : kron g.1 (g⁻¹).1 = 1 := by
  have h : g.1 0 0 * (g⁻¹).1 0 0 = 1 := by
    have := congrFun (congrFun g.mul_inv 0) 0
    simpa [Matrix.mul_apply] using this
  ext p q
  have : Subsingleton (Fin (1 * 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [Subsingleton.elim q p, Matrix.one_apply_eq, ← h]
  simp only [kron]
  rw [Subsingleton.elim (finProdFinEquiv.symm p).1 0, Subsingleton.elim (finProdFinEquiv.symm p).2 0]

/-- The cocycle `1` of a trivial bundle. -/
def oneCocycle (K : Type t) [RCLike K] (U : ι → Set X) (k : ℕ) : Cocycle K U k where
  g _ _ := ContinuousMap.const _ 1
  mul _ _ _ _ _ _ _ := one_mul 1

/-- `top.bundles.tensor.proof`, part (c): every bundle `L` of rank `1` has a bundle `L'` of rank `1`
with `L ⊗ L' ≅ 1`. -/
theorem exists_inverse (L : VBundle.{u, v} K X) (hL : L.HasRank 1) :
    ∃ L' : VBundle.{u, max t u} K X, L'.HasRank 1 ∧ Isom (tensor L L') (trivial K X 1) := by
  choose U hU hx φ using fun x => hL.exists_frame x
  have cover : ∀ x, ∃ i, x ∈ U i := fun x => ⟨x, hx x⟩
  obtain ⟨g, hg, -⟩ := existsUnique_cocycle fun i => (φ i).some
  obtain ⟨L', hL', ψ, hψ⟩ := exists_bundle hU cover (invCocycle g)
  refine ⟨L', hL', ?_⟩
  have h1 : Belongs (fun i => (trivialFrame K X (1 * 1)).restrict (subset_univ (U i)))
      (oneCocycle K U (1 * 1)) := fun i j x hi hj v => by
    change v = (1 : Matrix _ _ K) *ᵥ v
    rw [Matrix.one_mulVec]
  refine (isom_iff hU cover (belongs_tensor hU hg hψ) h1).2
    ⟨fun _ => ContinuousMap.const _ 1, fun i j x hi hj => ?_⟩
  change 1 = 1 * kronGL (g.g i j ⟨x, hi, hj⟩) (g.g i j ⟨x, hi, hj⟩)⁻¹ * 1⁻¹
  have h : kronGL (g.g i j ⟨x, hi, hj⟩) (g.g i j ⟨x, hi, hj⟩)⁻¹ = 1 := Units.ext (kron_inv _)
  rw [h]; simp

/-! ### Step 4: projections -/

variable {M N : ℕ}

/-- The family `p ⊗ q`. -/
def kronMap (p : C(X, Matrix (Fin M) (Fin M) K)) (q : C(X, Matrix (Fin N) (Fin N) K)) :
    C(X, Matrix (Fin (M * N)) (Fin (M * N)) K) :=
  ⟨fun x => kron (p x) (q x), continuous_kron p.continuous q.continuous⟩

lemma kronMap_mul {p : C(X, Matrix (Fin M) (Fin M) K)} {q : C(X, Matrix (Fin N) (Fin N) K)}
    (hp : ∀ x, p x * p x = p x) (hq : ∀ x, q x * q x = q x) (x : X) :
    kronMap p q x * kronMap p q x = kronMap p q x := by
  change kron _ _ * kron _ _ = kron _ _
  rw [← kron_mul, hp, hq]

/-- The inclusion `E_p → X × K^N`. -/
def incl (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x) :
    Hom (proj p hp) (trivial K X N) where
  lin x := (fix (p x)).subtype
  cont := trivial_continuous_iff.2 ⟨(proj p hp).cont_base, (proj_continuous_iff.1 continuous_id).2⟩

/-- `im p ⊗ im q → K^M ⊗ K^N` is injective, and its image is the image of `p ⊗ q`. -/
lemma injective_incl (p : Matrix (Fin M) (Fin M) K) (q : Matrix (Fin N) (Fin N) K) :
    Function.Injective (map (fix p).subtype (fix q).subtype) :=
  TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
    (Submodule.injective_subtype _)

lemma mem_range_incl {p : Matrix (Fin M) (Fin M) K} {q : Matrix (Fin N) (Fin N) K}
    (hp : p * p = p) (hq : q * q = q) (w : Fin (M * N) → K) :
    w ∈ fix (kron p q) ↔ kronL K M N w ∈ LinearMap.range (map (fix p).subtype (fix q).subtype) := by
  rw [mem_fix, ← (kronL K M N).injective.eq_iff, kronL_mulVec]
  constructor
  · intro h
    rw [← h]
    induction kronL K M N w using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a b =>
      refine ⟨(⟨p *ᵥ a, ?_⟩ : fix p) ⊗ₜ (⟨q *ᵥ b, ?_⟩ : fix q), by simp⟩
      · rw [mem_fix, Matrix.mulVec_mulVec, hp]
      · rw [mem_fix, Matrix.mulVec_mulVec, hq]
  · rintro ⟨s, hs⟩
    rw [← hs]
    clear hs
    induction s using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      have ha : p *ᵥ a.1 = a.1 := a.2
      have hb : q *ᵥ b.1 = b.1 := b.2
      simp [ha, hb]

/-- `top.bundles.tensor.proof`, part (d): `E_p ⊗ E_q ≅ E_{p ⊗ q}`. -/
theorem isom_proj (p : C(X, Matrix (Fin M) (Fin M) K)) (q : C(X, Matrix (Fin N) (Fin N) K))
    (hp : ∀ x, p x * p x = p x) (hq : ∀ x, q x * q x = q x) :
    Isom (tensor (proj p hp) (proj q hq)) (proj (kronMap p q) (kronMap_mul hp hq)) := by
  -- `u ⊗ v ↦ u ⊗ v` as a map to `K^M ⊗ K^N = K^{MN}`; in frames it is the tensor product of the
  -- matrices of the inclusions
  let L : ∀ x, (tensor (proj p hp) (proj q hq)).Fib x →ₗ[K] (Fin (M * N) → K) := fun x =>
    (kronL K M N).symm.toLinearMap ∘ₗ map (fix (p x)).subtype (fix (q x)).subtype
  have hL : Continuous fun e : (tensor (proj p hp) (proj q hq)).Total =>
      (⟨e.base, L e.base e.vec⟩ : (trivial K X (M * N)).Total) := by
    refine continuous_of_matrices (F := trivial K X (M * N)) L fun x => ?_
    obtain ⟨U, hU, hx, k, l, ⟨φ⟩, ⟨ψ⟩⟩ := exists_frames (proj p hp) (proj q hq) x
    let φ' := (trivialFrame K X M).restrict (subset_univ U)
    let ψ' := (trivialFrame K X N).restrict (subset_univ U)
    refine ⟨U, hU, hx, k * l, M * N, tensorFrame hU φ ψ,
      (trivialFrame K X (M * N)).restrict (subset_univ U),
      fun x => kron (matrixOf (incl p hp) φ φ' x) (matrixOf (incl q hq) ψ ψ' x),
      continuous_kron (continuous_matrixOf _ _ _) (continuous_matrixOf _ _ _), fun x v => ?_⟩
    change (kronL K M N).symm (map _ _ _) = kron _ _ *ᵥ v
    rw [LinearEquiv.symm_apply_eq]
    refine (tensorEquiv_mulVec x.2 x.2 φ' ψ' φ ψ ((incl p hp).lin x) ((incl q hq).lin x) _ _
      (matrixOf_spec (incl p hp) φ φ' x) (matrixOf_spec (incl q hq) ψ ψ' x) v).trans ?_
    have : TensorProduct.congr (φ'.equiv x) (ψ'.equiv x) =
      LinearEquiv.refl K ((Fin M → K) ⊗[K] (Fin N → K)) := TensorProduct.congr_refl_refl
    simp only [tensorEquiv, LinearEquiv.trans_apply]
    exact LinearEquiv.congr_fun this _
  let f : Hom (tensor (proj p hp) (proj q hq)) (proj (kronMap p q) (kronMap_mul hp hq)) :=
    { lin := fun x => (L x).codRestrict (fix (kronMap p q x)) fun s =>
        (mem_range_incl (hp x) (hq x) _).2 ⟨s, ((kronL K M N).apply_symm_apply _).symm⟩
      cont := proj_continuous_iff.2 (trivial_continuous_iff.1 hL) }
  refine isom_of_bijective f fun x => ⟨fun s s' h => ?_, fun w => ?_⟩
  · exact injective_incl (p x) (q x) ((kronL K M N).symm.injective (congrArg Subtype.val h))
  · obtain ⟨s, hs⟩ := (mem_range_incl (hp x) (hq x) w.1).1 w.2
    exact ⟨s, Subtype.ext ((LinearEquiv.symm_apply_eq _).2 hs)⟩

/-- `top.bundles.tensor.proof`: parts (a), (b), (c) and (d). -/
theorem tensorProducts (K : Type t) [RCLike K] (X : Type u) [TopologicalSpace X] :
    (∀ (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X),
      ∃! _τ : TopologicalSpace (Pt fun x => E.Fib x ⊗[K] F.Fib x),
        Continuous (Pt.base : Pt (fun x => E.Fib x ⊗[K] F.Fib x) → X) ∧
        (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ k,
          Nonempty (Frame K (fun x => E.Fib x ⊗[K] F.Fib x) U k)) ∧
        ∀ (U : Set X), IsOpen U → ∀ (k l : ℕ) (φ : E.FrameOn U k) (ψ : F.FrameOn U l),
          ∃ χ : Frame K (fun x => E.Fib x ⊗[K] F.Fib x) U (k * l), ∀ x (a : Fin k → K)
            (b : Fin l → K),
              χ.equiv x ((kronL K k l).symm (a ⊗ₜ b)) = φ.equiv x a ⊗ₜ ψ.equiv x b) ∧
    ((∀ (E : VBundle.{u, v} K X) (E' : VBundle.{u, v'} K X) (F : VBundle.{u, w} K X)
        (F' : VBundle.{u, w'} K X), Isom E E' → Isom F F' → Isom (tensor E F) (tensor E' F')) ∧
      ∀ (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) (G : VBundle.{u, z} K X),
        Isom (tensor E F) (tensor F E) ∧
        Isom (tensor (tensor E F) G) (tensor E (tensor F G)) ∧
        Isom (tensor E (F.sum G)) ((tensor E F).sum (tensor E G)) ∧
        Isom (tensor (trivial K X 1) E) E ∧
        ∀ (Y : Type z) [TopologicalSpace Y] (h : C(Y, X)),
          Isom ((tensor E F).pull h) (tensor (E.pull h) (F.pull h))) ∧
    ((∀ (E : VBundle.{u, v} K X) (F : VBundle.{u, w} K X) (ι : Type z) (U : ι → Set X)
        (hU : ∀ i, IsOpen (U i)) (k l : ℕ) (φ : ∀ i, E.FrameOn (U i) k)
        (ψ : ∀ i, F.FrameOn (U i) l) (g : Cocycle K U k) (h : Cocycle K U l), Belongs φ g →
          Belongs ψ h → Belongs (fun i => tensorFrame (hU i) (φ i) (ψ i)) (kronCocycle g h)) ∧
      ∀ L : VBundle.{u, v} K X, L.HasRank 1 → ∃ L' : VBundle.{u, max t u} K X,
        L'.HasRank 1 ∧ Isom (tensor L L') (trivial K X 1)) ∧
    ∀ (M N : ℕ) (p : C(X, Matrix (Fin M) (Fin M) K)) (q : C(X, Matrix (Fin N) (Fin N) K))
      (hp : ∀ x, p x * p x = p x) (hq : ∀ x, q x * q x = q x),
      Isom (tensor (proj p hp) (proj q hq)) (proj (kronMap p q) (kronMap_mul hp hq)) :=
  ⟨existsUnique_topology, ⟨fun _ _ _ _ => isom_tensor, fun E F G => ⟨⟨tensorComm E F⟩,
    ⟨tensorAssoc E F G⟩, ⟨tensorSum E F G⟩, ⟨oneTensor E⟩, fun _ _ h => ⟨pullTensor E F h⟩⟩⟩,
    ⟨fun _ _ _ _ hU _ _ _ _ _ _ => belongs_tensor hU, exists_inverse⟩,
    fun _ _ => isom_proj⟩

end Arche.Lessons.KTheory.Tensor
