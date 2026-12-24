import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Tensor.Pi.External

/-!
# Induction from a Levi subgroup and vectors fixed by the unipotent radical

Auxiliary results for `Arche.Lessons.Blocks.CuspidalSupport`. A subgroup `P` of a finite group `G`
is given with a homomorphism `π : P → L` that is split by `s : L → P`; the kernel of `π` is `U`.
-/

namespace Arche.Lessons.Blocks.ParabolicInduction

open Representation Finset

section Semisimple

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `ρ` is isomorphic to a subrepresentation of `σ`. -/
def Occurs {G V W : Type*} [Group G] [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) : Prop :=
  ∃ f : IntertwiningMap ρ σ, Function.Injective f

theorem Occurs.trans {G V W X : Type*} [Group G] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] [AddCommMonoid X] [Module ℂ X] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} {τ : Representation ℂ G X} (h : Occurs ρ σ) (h' : Occurs σ τ) :
    Occurs ρ τ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨g.comp f, hg.comp hf⟩

/-- The mean of a linear map over the group. -/
noncomputable def mean [Fintype G] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (h : V →ₗ[ℂ] W) : IntertwiningMap ρ σ where
  toLinearMap := (Fintype.card G : ℂ)⁻¹ • ∑ x : G, σ x⁻¹ ∘ₗ h ∘ₗ ρ x
  isIntertwining' y := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight y) _ _ fun x => ?_
    simp [← mul_apply_eq_comp, ← map_mul]

theorem mean_apply [Fintype G] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (h : V →ₗ[ℂ] W) (v : V) :
    mean ρ σ h v = (Fintype.card G : ℂ)⁻¹ • ∑ x : G, σ x⁻¹ (h (ρ x v)) := by
  change ((Fintype.card G : ℂ)⁻¹ • ∑ x : G, σ x⁻¹ ∘ₗ h ∘ₗ ρ x) v = _
  simp

theorem mean_const [Fintype G] (w : W) : (Fintype.card G : ℂ)⁻¹ • ∑ _x : G, w = w := by
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by simp), one_smul]

/-- All representations of a finite group are direct sums of irreducible ones: a map onto splits. -/
theorem exists_section [Finite G] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    ∃ g : IntertwiningMap σ ρ, ∀ w, f (g w) = w := by
  have := Fintype.ofFinite G
  obtain ⟨h, hh⟩ := f.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hh' (w : W) : f (h w) = w := LinearMap.congr_fun hh w
  refine ⟨mean σ ρ h, fun w => ?_⟩
  rw [mean_apply, map_smul, map_sum]
  conv_rhs => rw [← mean_const (G := G) w]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [IntertwiningMap.isIntertwining, hh']
  simp

/-- All representations of a finite group are direct sums of irreducible ones: a subrepresentation
has a projection. -/
theorem exists_retraction [Finite G] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    ∃ g : IntertwiningMap σ ρ, ∀ v, g (f v) = v := by
  have := Fintype.ofFinite G
  obtain ⟨h, hh⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have hh' (v : V) : h (f v) = v := LinearMap.congr_fun hh v
  refine ⟨mean σ ρ h, fun v => ?_⟩
  rw [mean_apply]
  conv_rhs => rw [← mean_const (G := G) v]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← IntertwiningMap.isIntertwining, hh']
  simp

theorem exists_ne_zero {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {f : IntertwiningMap ρ σ} (hf : f ≠ 0) : ∃ v, f v ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (DFunLike.ext _ _ h)

/-- An irreducible `σ` occurs in `ρ` if there is a nonzero map from `ρ` to `σ`, and conversely. -/
theorem occurs_iff_quotient [Finite G] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    [hσ : IsIrreducible σ] : Occurs σ ρ ↔ ∃ f : IntertwiningMap ρ σ, f ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := exists_retraction f hf
    have := hσ.nontrivial
    refine ⟨g, fun h0 => ?_⟩
    have h1 : ∀ w : W, w = 0 := fun w => by rw [← hg w, h0]; rfl
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact hw (h1 w)
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := exists_section f ((IsIrreducible.surjective_or_eq_zero f).resolve_right hf)
    exact ⟨g, Function.LeftInverse.injective hg⟩

/-- An irreducible `ρ` occurs in `σ` if there is a nonzero map from `ρ` to `σ`, and conversely. -/
theorem occurs_iff {ρ : Representation ℂ G V} {σ : Representation ℂ G W} [hρ : IsIrreducible ρ] :
    Occurs ρ σ ↔ ∃ f : IntertwiningMap ρ σ, f ≠ 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have := hρ.nontrivial
    refine ⟨f, fun h0 => ?_⟩
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    exact hw (hf (by rw [h0]; rfl))
  · rintro ⟨f, hf⟩
    exact ⟨f, (IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

theorem isIrreducible_of_isAtom {ρ : Representation ℂ G V} {Y : Subrepresentation ρ}
    (hY : IsAtom Y) : IsIrreducible Y.toRepresentation := by
  have hne : ∃ v ∈ Y, v ≠ 0 := by
    by_contra h
    push Not at h
    exact hY.1 (le_bot_iff.1 fun v hv => (h v hv : v = 0))
  obtain ⟨v, hv, hv0⟩ := hne
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun T => ?_ }
  · have : (⟨v, hv⟩ : Y.toSubmodule) ∈ (⊥ : Subrepresentation Y.toRepresentation) := by
      rw [h]; exact Submodule.mem_top
    exact hv0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this))
  · let T' : Subrepresentation ρ :=
      { toSubmodule := T.toSubmodule.map Y.toSubmodule.subtype
        apply_mem_toSubmodule := by
          rintro g _ ⟨t, ht, rfl⟩
          exact ⟨Y.toRepresentation g t, T.apply_mem_toSubmodule g ht, rfl⟩ }
    have hle : T' ≤ Y := by
      rintro _ ⟨t, -, rfl⟩
      exact t.2
    rcases hY.le_iff.1 hle with h | h
    · left
      refine le_bot_iff.1 fun t ht => ?_
      have : (t : V) ∈ T' := ⟨t, ht, rfl⟩
      rw [h] at this
      exact Subtype.ext ((Submodule.mem_bot ℂ).1 this)
    · right
      refine top_le_iff.1 fun t _ => ?_
      have : (t : V) ∈ T' := by rw [h]; exact t.2
      obtain ⟨t', ht', e⟩ := this
      have : t' = t := Subtype.ext e
      rwa [← this]

theorem isAtomistic [Finite G] (ρ : Representation ℂ G V) : IsAtomistic (Subrepresentation ρ) := by
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  refine ⟨fun b => ?_⟩
  obtain ⟨A, hA, hA'⟩ := IsAtomistic.isLUB_atoms (e b)
  refine ⟨e.symm '' A, ?_, ?_⟩
  · rw [← e.symm_apply_apply b]
    exact e.symm.isLUB_image'.2 hA
  · rintro _ ⟨a, ha, rfl⟩
    exact (OrderIso.isAtom_iff e.symm a).2 (hA' a ha)

/-- A nonzero representation contains an irreducible one. -/
theorem exists_irreducible [Finite G] {ρ : Representation ℂ G V} {v : V} (hv : v ≠ 0) :
    ∃ Y : Subrepresentation ρ, IsIrreducible Y.toRepresentation := by
  have := isAtomistic ρ
  obtain ⟨Y, hY, -⟩ := (IsAtomic.eq_bot_or_exists_atom_le (⊤ : Subrepresentation ρ)).resolve_left
    fun h => hv (by
      have : v ∈ (⊤ : Subrepresentation ρ) := Submodule.mem_top
      rw [h] at this
      exact (Submodule.mem_bot ℂ).1 this)
  exact ⟨Y, isIrreducible_of_isAtom hY⟩

/-- The irreducible subrepresentations span. -/
theorem span_irreducible [Finite G] (ρ : Representation ℂ G V) :
    Submodule.span ℂ {v : V | ∃ Y : Subrepresentation ρ, IsIrreducible Y.toRepresentation ∧ v ∈ Y}
      = ⊤ := by
  have := isAtomistic ρ
  let S : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ
        {v : V | ∃ Y : Subrepresentation ρ, IsIrreducible Y.toRepresentation ∧ v ∈ Y}
      apply_mem_toSubmodule := fun g v hv => by
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨Y, hY, hv⟩ := hv
          exact Submodule.subset_span ⟨Y, hY, Y.apply_mem_toSubmodule g hv⟩
        | zero => rw [map_zero]; exact zero_mem _
        | add v w _ _ h h' => rw [map_add]; exact add_mem h h'
        | smul c v _ h => rw [map_smul]; exact Submodule.smul_mem _ c h }
  obtain ⟨A, hA, hA'⟩ := IsAtomistic.isLUB_atoms (⊤ : Subrepresentation ρ)
  have h : (⊤ : Subrepresentation ρ) ≤ S := hA.2 fun Y hY v hv =>
    Submodule.subset_span ⟨Y, isIrreducible_of_isAtom (hA' Y hY), hv⟩
  exact top_le_iff.1 fun v _ => h (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V))

end Semisimple

section Product

/-! ### Irreducible representations of a direct product -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {G : κ → Type*} [∀ i, Group (G i)]
  [∀ i, Fintype (G i)] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The regular representation on the functions. -/
def reg (H : Type*) [Group H] : Representation ℂ H (H → ℂ) where
  toFun h := LinearMap.funLeft ℂ ℂ (h⁻¹ * ·)
  map_one' := by ext; simp [LinearMap.funLeft_apply]
  map_mul' x y := by ext; simp [LinearMap.funLeft_apply, mul_assoc]

/-- The multilinear map `(f_i) ↦ ∑ ∏ f_i(g_i) σ(g) w`. -/
noncomputable def orbitMap (σ : Representation ℂ (∀ i, G i) W) (w : W) :
    MultilinearMap (RingHom.id ℂ) (fun i => G i → ℂ) W :=
  ∑ g : ∀ i, G i, ((MultilinearMap.mkPiAlgebra ℂ κ ℂ).compLinearMap
    fun i => LinearMap.proj (g i)).smulRight (σ g w)

theorem orbitMap_apply (σ : Representation ℂ (∀ i, G i) W) (w : W) (f : ∀ i, G i → ℂ) :
    orbitMap σ w f = ∑ g : ∀ i, G i, (∏ i, f i (g i)) • σ g w := by
  simp [orbitMap, sum_apply]

theorem orbitMap_equivariant (σ : Representation ℂ (∀ i, G i) W) (w : W) (h : ∀ i, G i)
    (f : ∀ i, G i → ℂ) :
    orbitMap σ w (fun i => reg (G i) (h i) (f i)) = σ h (orbitMap σ w f) := by
  rw [orbitMap_apply, orbitMap_apply, map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp [reg, LinearMap.funLeft_apply]

theorem orbitMap_ne_zero (σ : Representation ℂ (∀ i, G i) W) {w : W} (hw : w ≠ 0) :
    orbitMap σ w ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (fun T => T fun i => Pi.single (1 : G i) (1 : ℂ)) h
  simp only [orbitMap_apply, zero_apply] at h1
  rw [Fintype.sum_eq_single (1 : ∀ i, G i)] at h1
  · simp at h1
    exact hw h1
  · intro g hg
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
    rw [prod_eq_zero (mem_univ i), zero_smul]
    exact Pi.single_eq_of_ne hi _

/-- The irreducible representations of a direct product of finite groups are the tensor products
of irreducible representations of the factors, and each factor occurs in the restriction. -/
theorem exists_tensor (σ : Representation ℂ (∀ i, G i) W) [hσ : IsIrreducible σ] :
    ∃ Y : ∀ i, Subrepresentation (reg (G i)),
      (∀ i, IsIrreducible (Y i).toRepresentation) ∧
      Nonempty (σ.Equiv (piExternalTensor fun i => (Y i).toRepresentation)) ∧
      ∀ i, Occurs (Y i).toRepresentation (σ.comp (MonoidHom.mulSingle G i)) := by
  have := hσ.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  -- a tuple of vectors in irreducible subrepresentations on which the map is not zero
  obtain ⟨f, Y, hY, hfY, hf⟩ : ∃ (f : ∀ i, G i → ℂ) (Y : ∀ i, Subrepresentation (reg (G i))),
      (∀ i, IsIrreducible (Y i).toRepresentation) ∧ (∀ i, f i ∈ Y i) ∧ orbitMap σ w f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine orbitMap_ne_zero σ hw ?_
    let b (i : κ) := Module.Basis.ofSpan (span_irreducible (reg (G i))).ge
    refine Module.Basis.ext_multilinear b fun j => ?_
    have hb (i : κ) := Module.Basis.ofSpan_subset (span_irreducible (reg (G i))).ge ⟨j i, rfl⟩
    choose Y hY hY' using hb
    rw [hcon _ Y hY hY']; rfl
  let f' (i : κ) : (Y i).toSubmodule := ⟨f i, hfY i⟩
  let T : MultilinearMap (RingHom.id ℂ) (fun i => (Y i).toSubmodule) W :=
    (orbitMap σ w).compLinearMap fun i => (Y i).toSubmodule.subtype
  have hT (h : ∀ i, G i) (v : ∀ i, (Y i).toSubmodule) :
      T (fun i => (Y i).toRepresentation (h i) (v i)) = σ h (T v) :=
    orbitMap_equivariant σ w h fun i => v i
  have hTf : T f' ≠ 0 := hf
  let τ := piExternalTensor fun i => (Y i).toRepresentation
  let Φ : IntertwiningMap τ σ :=
    { toLinearMap := PiTensorProduct.lift T
      isIntertwining' := fun g => by
        refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, τ,
          piExternalTensor_apply_tprod, PiTensorProduct.lift.tprod]
        exact hT g v }
  have hΦ : Φ ≠ 0 := fun h => hTf (by
    have := DFunLike.congr_fun h (PiTensorProduct.tprod ℂ f')
    change PiTensorProduct.lift T _ = 0 at this
    rwa [PiTensorProduct.lift.tprod] at this)
  have hτ := isIrreducible_piExternalTensor (k := ℂ) (fun i => (Y i).toRepresentation) hY
  let gr : AddCommGroup (PiTensorProduct ℂ fun i => (Y i).toSubmodule) :=
    Module.addCommMonoidToAddCommGroup ℂ
  have hbij : Function.Bijective Φ :=
    (@IsIrreducible.bijective_or_eq_zero _ _ _ _ _ _ gr _ _ _ τ σ Φ hτ hσ).resolve_right hΦ
  refine ⟨Y, hY, ⟨(Φ.ofBijective hbij).symm⟩, fun i => ?_⟩
  have := hY i
  refine occurs_iff.2 ⟨
    { toLinearMap := T.toLinearMap f' i
      isIntertwining' := fun g => ?_ }, fun h => hTf ?_⟩
  · ext v
    change T (Function.update f' i ((Y i).toRepresentation g v)) =
      σ (Pi.mulSingle i g) (T (Function.update f' i v))
    rw [← hT]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  · have := DFunLike.congr_fun h (f' i)
    change T (Function.update f' i (f' i)) = 0 at this
    rwa [Function.update_eq_self] at this

end Product

section Parabolic

variable {G L V W : Type*} [Group G] [Group L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The space `V^U` of the vectors that are fixed by `U`. -/
def fixed (ρ : Representation ℂ G V) (U : Subgroup G) : Submodule ℂ V where
  carrier := {v | ∀ u ∈ U, ρ u v = v}
  zero_mem' := fun u _ => map_zero _
  add_mem' := fun h h' u hu => by rw [map_add, h u hu, h' u hu]
  smul_mem' := fun c v h u hu => by rw [map_smul, h u hu]

theorem mem_fixed {ρ : Representation ℂ G V} {U : Subgroup G} {v : V} :
    v ∈ fixed ρ U ↔ ∀ u ∈ U, ρ u v = v := Iff.rfl

variable {P : Subgroup G} (π : P →* L)

/-- The group `U`, as a subgroup of `G`. -/
def radical : Subgroup G := π.ker.map P.subtype

theorem mem_radical {π : P →* L} {u : G} : u ∈ radical π ↔ ∃ h : u ∈ P, π ⟨u, h⟩ = 1 := by
  constructor
  · rintro ⟨⟨u, hu⟩, h, rfl⟩
    exact ⟨hu, h⟩
  · rintro ⟨hu, h⟩
    exact ⟨⟨u, hu⟩, h, rfl⟩

/-- The induced representation `Ind_P^G W`, for a representation `W` of `L` on which `P` acts
through `π`: the functions `φ : G → W` with `φ(pg) = pφ(g)`. -/
abbrev Ind {W : Type*} [AddCommMonoid W] [Module ℂ W] (σ : Representation ℂ L W) : Representation ℂ G (coindV P.subtype (σ.comp π)) :=
  coind P.subtype (σ.comp π)

/-- `V^U` is mapped to itself by `P`, since `U` is normal in `P`. -/
theorem smul_mem_fixed (ρ : Representation ℂ G V) (p : P) {v : V} (hv : v ∈ fixed ρ (radical π)) :
    ρ p v ∈ fixed ρ (radical π) := by
  intro u hu
  obtain ⟨hu', h⟩ := mem_radical.1 hu
  have h1 : (p : G)⁻¹ * u * p ∈ radical π := mem_radical.2
    ⟨(p⁻¹ * ⟨u, hu'⟩ * p : P).2, by
      change π (p⁻¹ * ⟨u, hu'⟩ * p) = 1
      rw [map_mul, map_mul, h, mul_one, ← map_mul, inv_mul_cancel, map_one]⟩
  have h2 := hv _ h1
  calc ρ u (ρ p v) = ρ p (ρ ((p : G)⁻¹ * u * p) v) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
        congr 2; group
    _ = ρ p v := by rw [h2]

/-- The representation of `L` on `V^U`. -/
def levi (ρ : Representation ℂ G V) (s : L →* P) :
    Representation ℂ L (fixed ρ (radical π)) where
  toFun l := (ρ (s l)).restrict fun _ hv => smul_mem_fixed π ρ (s l) hv
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

@[simp] theorem coe_levi (ρ : Representation ℂ G V) (s : L →* P) (l : L)
    (v : fixed ρ (radical π)) : (levi π ρ s l v : V) = ρ (s l) v := rfl

section Proj

variable [Finite G]

noncomputable instance : Fintype π.ker := Fintype.ofFinite _

/-- The projection `v ↦ |U|⁻¹ ∑ uv` from `V` to `V^U`. -/
noncomputable def proj (ρ : Representation ℂ G V) : V →ₗ[ℂ] V :=
  (Fintype.card π.ker : ℂ)⁻¹ • ∑ u : π.ker, ρ ((u : P) : G)

theorem proj_apply (ρ : Representation ℂ G V) (v : V) :
    proj π ρ v = (Fintype.card π.ker : ℂ)⁻¹ • ∑ u : π.ker, ρ ((u : P) : G) v := by
  simp [proj]

theorem proj_mem (ρ : Representation ℂ G V) (v : V) : proj π ρ v ∈ fixed ρ (radical π) := by
  intro u hu
  obtain ⟨hu', h⟩ := mem_radical.1 hu
  rw [proj_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨⟨u, hu'⟩, h⟩ : π.ker)) _ _ fun x => ?_
  rw [← mul_apply_eq_comp, ← map_mul]; rfl

theorem proj_fixed (ρ : Representation ℂ G V) {v : V} (hv : v ∈ fixed ρ (radical π)) :
    proj π ρ v = v := by
  rw [proj_apply]
  conv_rhs => rw [← mean_const (G := π.ker) v]
  congr 1
  exact sum_congr rfl fun u _ => hv _ (mem_radical.2 ⟨(u : P).2, u.2⟩)

/-- The projection commutes with `P`. -/
theorem proj_smul (ρ : Representation ℂ G V) (p : P) (v : V) :
    proj π ρ (ρ p v) = ρ p (proj π ρ v) := by
  rw [proj_apply, proj_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (MulAut.conjNormal p⁻¹).toEquiv _ _ fun x => ?_
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  congr 2
  change (x : G) * p = p * ((MulAut.conjNormal p⁻¹ x : π.ker) : P)
  rw [MulAut.conjNormal_apply]
  simp [mul_assoc]

variable {π} {s : L →* P} (hs : ∀ l, π (s l) = l)
include hs

omit [Finite G] in
/-- `p` and `s(π(p))` act in the same way on `V^U`. -/
theorem act_eq (ρ : Representation ℂ G V) (p : P) {v : V} (hv : v ∈ fixed ρ (radical π)) :
    ρ p v = ρ (s (π p)) v := by
  have h : ((s (π p))⁻¹ * p : P).1 ∈ radical π :=
    mem_radical.2 ⟨Subtype.prop _, by
      change π ((s (π p))⁻¹ * p) = 1
      rw [map_mul, map_inv, hs, inv_mul_cancel]⟩
  have h2 := hv _ h
  conv_rhs => rw [← h2, ← mul_apply_eq_comp, ← map_mul]
  simp

/-- Frobenius reciprocity: the maps `V → Ind_P^G W` correspond to the `P`-linear maps `f : V → W`,
and these to the `L`-linear maps `V^U → W`, by `f(v) = f(πv)`. -/
noncomputable def reciprocity (ρ : Representation ℂ G V) (σ : Representation ℂ L W) :
    IntertwiningMap ρ (Ind π σ) ≃ IntertwiningMap (levi π ρ s) σ where
  toFun f :=
    { toLinearMap := (LinearMap.proj (1 : G) ∘ₗ (coindV P.subtype (σ.comp π)).subtype ∘ₗ
        f.toLinearMap) ∘ₗ (fixed ρ (radical π)).subtype
      isIntertwining' := fun l => by
        ext v
        change (f (ρ (s l) (v : V))).1 1 = σ l ((f (v : V)).1 1)
        rw [IntertwiningMap.isIntertwining]
        have := (f (v : V)).2 (s l) 1
        change (f (v : V)).1 (1 * (s l : G)) = _
        rw [one_mul]
        simpa [hs] using this }
  invFun h :=
    { toLinearMap :=
        { toFun := fun v => ⟨fun g => h ⟨proj π ρ (ρ g v), proj_mem π ρ _⟩, fun p g => by
            have e : (⟨proj π ρ (ρ (P.subtype p * g) v), proj_mem π ρ _⟩ :
                fixed ρ (radical π)) =
                levi π ρ s (π p) ⟨proj π ρ (ρ g v), proj_mem π ρ _⟩ := by
              refine Subtype.ext ?_
              rw [coe_levi, ← act_eq hs ρ p (proj_mem π ρ _), ← proj_smul, map_mul]
              rfl
            exact (congrArg h e).trans (IntertwiningMap.isIntertwining _ _ h _ _)⟩
          map_add' := fun v w => by
            refine Subtype.ext (funext fun g => ?_)
            change h _ = h _ + h _
            rw [← map_add]
            congr 1
            exact Subtype.ext (by simp)
          map_smul' := fun c v => by
            refine Subtype.ext (funext fun g => ?_)
            change h _ = c • h _
            rw [← map_smul]
            congr 1
            exact Subtype.ext (by simp) }
      isIntertwining' := fun x => by
        refine LinearMap.ext fun v => Subtype.ext (funext fun g => ?_)
        change h _ = h _
        congr 1
        refine Subtype.ext ?_
        change proj π ρ (ρ g (ρ x v)) = proj π ρ (ρ (g * x) v)
        rw [map_mul]; rfl }
  left_inv f := by
    refine DFunLike.ext _ _ fun v => Subtype.ext (funext fun g => ?_)
    change (f (proj π ρ (ρ g v))).1 1 = (f v).1 g
    have h1 (p : P) (w : V) (hp : π p = 1) : (f (ρ p w)).1 1 = (f w).1 1 := by
      rw [IntertwiningMap.isIntertwining]
      change (f w).1 (1 * (p : G)) = _
      have := (f w).2 p 1
      rw [one_mul]
      simpa [hp] using this
    let E : V →ₗ[ℂ] W := LinearMap.proj (1 : G) ∘ₗ (coindV P.subtype (σ.comp π)).subtype ∘ₗ
        f.toLinearMap
    have h2 : E (proj π ρ (ρ g v)) = E (ρ g v) := by
      rw [proj_apply, map_smul, map_sum]
      conv_rhs => rw [← mean_const (G := π.ker) (E (ρ g v))]
      congr 1
      exact sum_congr rfl fun u _ => h1 u _ u.2
    refine h2.trans ?_
    change (f (ρ g v)).1 1 = _
    rw [IntertwiningMap.isIntertwining]
    change (f v).1 (1 * g) = _
    rw [one_mul]
  right_inv h := by
    refine DFunLike.ext _ _ fun v => ?_
    change h _ = h _
    congr 1
    refine Subtype.ext ?_
    change proj π ρ (ρ 1 (v : V)) = v
    rw [map_one]
    exact proj_fixed π ρ v.2

/-- Step 1. `V` occurs in `Ind_P^G W` if and only if `W` occurs in the representation `V^U`. -/
theorem occurs_ind_iff [Finite L] (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (σ : Representation ℂ L W) [IsIrreducible σ] :
    Occurs ρ (Ind π σ) ↔ Occurs σ (levi π ρ s) := by
  rw [occurs_iff, occurs_iff_quotient]
  have h0 : reciprocity hs ρ σ 0 = 0 := rfl
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨reciprocity hs ρ σ f, fun h => hf ((reciprocity hs ρ σ).injective (h.trans h0.symm))⟩
  · rintro ⟨h, hh⟩
    refine ⟨(reciprocity hs ρ σ).symm h, fun e => hh ?_⟩
    rw [← (reciprocity hs ρ σ).apply_symm_apply h, e, h0]

/-- Step 2, first part. A nonzero `V^U` contains an irreducible representation of `L`, and `V`
occurs in the induced representation. -/
theorem exists_occurs [Finite L] (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (h : fixed ρ (radical π) ≠ ⊥) :
    ∃ Y : Subrepresentation (levi π ρ s), IsIrreducible Y.toRepresentation ∧
      Occurs Y.toRepresentation (levi π ρ s) ∧ Occurs ρ (Ind π Y.toRepresentation) := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨Y, hY⟩ := exists_irreducible (ρ := levi π ρ s) (v := ⟨v, hv⟩)
    fun e => hv0 (congrArg Subtype.val e)
  have hocc : Occurs Y.toRepresentation (levi π ρ s) :=
    ⟨{ toLinearMap := Y.toSubmodule.subtype, isIntertwining' := fun g => rfl },
      Subtype.val_injective⟩
  exact ⟨Y, hY, hocc, (occurs_ind_iff hs ρ _).2 hocc⟩

/-- Step 2, second part. If `V` occurs in an induced representation, then `V^U ≠ 0`. -/
theorem fixed_ne_bot [Finite L] (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (σ : Representation ℂ L W) [hσ : IsIrreducible σ] (h : Occurs ρ (Ind π σ)) :
    fixed ρ (radical π) ≠ ⊥ := by
  obtain ⟨f, hf⟩ := (occurs_ind_iff hs ρ σ).1 h
  have := hσ.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  intro e
  have h1 : (f w : V) = 0 := by
    exact (Submodule.mem_bot ℂ).1 (e.le (f w).2)
  exact hw (hf (by rw [map_zero]; exact Subtype.ext h1))

end Proj

/-- Isomorphic representations have isomorphic induced representations. -/
theorem occurs_ind_congr {W X : Type*} [AddCommMonoid W] [Module ℂ W] [AddCommMonoid X]
    [Module ℂ X] (σ : Representation ℂ L W)
    (τ : Representation ℂ L X) (e : σ.Equiv τ) :
    Occurs (Ind π σ) (Ind π τ) := by
  let e' : IntertwiningMap (σ.comp π) (τ.comp π) :=
    { toLinearMap := e.toLinearMap, isIntertwining' := fun p => e.isIntertwining' (π p) }
  refine ⟨coindMap P.subtype e', fun a b h => Subtype.ext (funext fun g => ?_)⟩
  have h1 := congrFun (congrArg Subtype.val h) g
  exact e.toLinearEquiv.injective h1

end Parabolic

end Arche.Lessons.Blocks.ParabolicInduction
