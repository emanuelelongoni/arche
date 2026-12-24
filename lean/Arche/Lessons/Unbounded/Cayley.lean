import Arche.Lessons.Unbounded.SelfAdjoint

/-!
# The Cayley transform

Certificate for `ana.unbounded.cayley.proof`: the two equations for `x` and `A x` are linear and
can be turned round.
-/

namespace Arche.Lessons.Unbounded.Cayley

open LinearPMap Filter Topology Basics Closed SelfAdjoint Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `V : M → N` is the Cayley transform of `A`: the subspaces `M` and `N` are the images of `A + i`
and `A - i`, and `V (A + i) x = (A - i) x` on the domain. A linear bijection that preserves
lengths is a `LinearIsometryEquiv`. -/
structure IsCayley (A : E →ₗ.[ℂ] E) (M N : Submodule ℂ E) (V : M ≃ₗᵢ[ℂ] N) : Prop where
  left : M = image A I
  right : N = image A (-I)
  map_eq : ∀ x : A.domain, ∃ h : A x + I • (x : E) ∈ M, (V ⟨_, h⟩ : E) = A x - I • (x : E)

theorem one_mul_I : ((1 : ℝ) : ℂ) * I = I := by simp

theorem neg_one_mul_I : ((-1 : ℝ) : ℂ) * I = -I := by simp

theorem injective_plus {A : E →ₗ.[ℂ] E} (hA : Symmetric A) :
    Function.Injective (shift A I).toFun := by
  have h := injective_image hA one_ne_zero
  rwa [one_mul_I] at h

theorem injective_minus {A : E →ₗ.[ℂ] E} (hA : Symmetric A) :
    Function.Injective (shift A (-I)).toFun := by
  have h := injective_image hA (neg_ne_zero.2 one_ne_zero : (-1 : ℝ) ≠ 0)
  rwa [neg_one_mul_I] at h

/-- Step 1. `‖(A + i) x‖ = ‖(A - i) x‖`. -/
theorem norm_eq {A : E →ₗ.[ℂ] E} (hA : Symmetric A) (x : A.domain) :
    ‖A x + (-I) • (x : E)‖ = ‖A x + I • (x : E)‖ := by
  have h1 := norm_sq hA 1 x
  have h2 := norm_sq hA (-1) x
  rw [one_mul_I] at h1
  rw [neg_one_mul_I, neg_one_sq, ← one_pow 2, ← h1] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- `A + i` as a bijection from the domain to its image. -/
noncomputable def plusEquiv {A : E →ₗ.[ℂ] E} (hA : Symmetric A) : A.domain ≃ₗ[ℂ] image A I :=
  LinearEquiv.ofInjective (shift A I).toFun (injective_plus hA)

/-- `A - i` as a bijection from the domain to its image. -/
noncomputable def minusEquiv {A : E →ₗ.[ℂ] E} (hA : Symmetric A) : A.domain ≃ₗ[ℂ] image A (-I) :=
  LinearEquiv.ofInjective (shift A (-I)).toFun (injective_minus hA)

/-- Step 1. The Cayley transform `V = (A - i) (A + i)⁻¹`. -/
noncomputable def cayley {A : E →ₗ.[ℂ] E} (hA : Symmetric A) : image A I ≃ₗᵢ[ℂ] image A (-I) where
  toLinearEquiv := (plusEquiv hA).symm.trans (minusEquiv hA)
  norm_map' y := by
    obtain ⟨x, rfl⟩ := (plusEquiv hA).surjective y
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact norm_eq hA x

theorem cayley_spec {A : E →ₗ.[ℂ] E} (hA : Symmetric A) :
    IsCayley A (image A I) (image A (-I)) (cayley hA) := by
  refine ⟨rfl, rfl, fun x => ⟨⟨x, rfl⟩, ?_⟩⟩
  have h : cayley hA (plusEquiv hA x) = minusEquiv hA x :=
    congrArg (minusEquiv hA) (LinearEquiv.symm_apply_apply (plusEquiv hA) x)
  refine (congrArg Subtype.val h).trans ?_
  change A x + (-I) • (x : E) = _
  rw [neg_smul, sub_eq_add_neg]

section Relations

variable {A : E →ₗ.[ℂ] E} {M N : Submodule ℂ E} {V : M ≃ₗᵢ[ℂ] N}

theorem half (x : E) : ((2 * I)⁻¹ : ℂ) • ((2 * I) • x) = x :=
  inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) x

/-- Each `y ∈ M` is `(A + i) x` with `y - V y = 2 i x` and `y + V y = 2 A x`. -/
theorem IsCayley.solve (h : IsCayley A M N V) (y : M) : ∃ x : A.domain,
    A x + I • (x : E) = y ∧ (y : E) - V y = (2 * I) • (x : E) ∧ (y : E) + V y = (2 : ℂ) • A x := by
  obtain ⟨x, hx⟩ := mem_image.1 (h.left.le y.2)
  obtain ⟨hm, e⟩ := h.map_eq x
  have hy : (⟨_, hm⟩ : M) = y := Subtype.ext hx
  rw [hy] at e
  refine ⟨x, hx, ?_, ?_⟩
  · rw [e, ← hx]; module
  · rw [e, ← hx]; module

/-- Step 1. `1 - V` is injective. -/
theorem IsCayley.injective (h : IsCayley A M N V) :
    Function.Injective fun y : M => (y : E) - V y := by
  intro y z hyz
  obtain ⟨x, hx, hx', -⟩ := h.solve y
  obtain ⟨w, hw, hw', -⟩ := h.solve z
  have e : (x : E) = w := by
    rw [← half (x : E), ← half (w : E), ← hx', ← hw']
    exact congrArg _ hyz
  have e' : x = w := Subtype.ext e
  exact Subtype.ext (by rw [← hx, ← hw, e'])

/-- Step 1. The image of `1 - V` is the domain, and `A (y - V y) = i (y + V y)`. -/
theorem IsCayley.apply (h : IsCayley A M N V) (y : M) :
    ∃ hd : (y : E) - V y ∈ A.domain, A ⟨_, hd⟩ = I • ((y : E) + V y) := by
  obtain ⟨x, -, h1, h2⟩ := h.solve y
  have hd : (y : E) - V y ∈ A.domain := h1 ▸ A.domain.smul_mem _ x.2
  refine ⟨hd, ?_⟩
  have : (⟨_, hd⟩ : A.domain) = (2 * I) • x := Subtype.ext h1
  rw [this, LinearPMap.map_smul, h2, smul_smul, mul_comm]

theorem IsCayley.range (h : IsCayley A M N V) :
    Set.range (fun y : M => (y : E) - V y) = A.domain := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    exact (h.apply y).1
  · obtain ⟨hm, e⟩ := h.map_eq ⟨x, hx⟩
    refine ⟨((2 * I)⁻¹ : ℂ) • ⟨_, hm⟩, ?_⟩
    change (((2 * I)⁻¹ : ℂ) • (⟨_, hm⟩ : M) : M) - (V (((2 * I)⁻¹ : ℂ) • ⟨_, hm⟩) : E) = x
    rw [V.map_smul, Submodule.coe_smul, Submodule.coe_smul, e, ← smul_sub]
    rw [show (A ⟨x, hx⟩ + I • x) - (A ⟨x, hx⟩ - I • x) = (2 * I) • x by module, half]

/-- Two operators with the same Cayley transform are equal; more generally, an extension of the
transform gives an extension of the operator. -/
theorem IsCayley.le {B : E →ₗ.[ℂ] E} {M' N' : Submodule ℂ E} {V' : M' ≃ₗᵢ[ℂ] N'}
    (h : IsCayley A M N V) (h' : IsCayley B M' N' V')
    (hV : ∀ y : M, ∃ hy : (y : E) ∈ M', (V' ⟨y, hy⟩ : E) = V y) : A ≤ B := by
  refine le_iff.2 fun ⟨x, hx⟩ => ?_
  obtain ⟨y, rfl⟩ : x ∈ Set.range (fun y : M => (y : E) - V y) := h.range ▸ hx
  obtain ⟨hy, e⟩ := hV y
  obtain ⟨hd, e1⟩ := h'.apply ⟨y, hy⟩
  obtain ⟨_, e2⟩ := h.apply y
  simp only [e] at hd e1
  exact ⟨hd, e1.trans e2.symm⟩

/-- Step 4, the other direction. -/
theorem IsCayley.extends {B : E →ₗ.[ℂ] E} {M' N' : Submodule ℂ E} {V' : M' ≃ₗᵢ[ℂ] N'}
    (h : IsCayley A M N V) (h' : IsCayley B M' N' V') (hAB : A ≤ B) (y : M) :
    ∃ hy : (y : E) ∈ M', (V' ⟨y, hy⟩ : E) = V y := by
  obtain ⟨x, hx⟩ := mem_image.1 (h.left.le y.2)
  obtain ⟨hm, e⟩ := h.map_eq x
  obtain ⟨hB, eB⟩ := le_iff.1 hAB x
  obtain ⟨hm', e'⟩ := h'.map_eq ⟨x, hB⟩
  obtain rfl : y = ⟨_, hm⟩ := Subtype.ext hx.symm
  simp only [eB] at hm' e'
  exact ⟨hm', e'.trans e.symm⟩

end Relations

section Inverse

variable {M N : Submodule ℂ E} (V : M ≃ₗᵢ[ℂ] N)

/-- Step 2. A map that preserves lengths preserves inner products, so a dense image of `1 - V`
excludes fixed vectors. -/
theorem fixed_eq_zero (hd : DenseRange fun y : M => (y : E) - V y) (w : M) (hw : (V w : E) = w) :
    w = 0 := by
  have h : ∀ y : M, ⟪(w : E), (y : E) - V y⟫ = 0 := by
    intro y
    have e : ⟪(V w : E), (V y : E)⟫ = ⟪(w : E), (y : E)⟫ := V.inner_map_map w y
    rw [inner_sub_right, ← e, hw, sub_self]
  exact Subtype.ext (hd.eq_zero_of_inner_right (𝕜 := ℂ) fun y => inner_eq_zero_symm.1 (h y))

/-- The linear map `1 - V`. -/
noncomputable def oneSub : M →ₗ[ℂ] E := M.subtype - N.subtype ∘ₗ V.toLinearEquiv.toLinearMap

theorem oneSub_apply (y : M) : oneSub V y = (y : E) - V y := rfl

theorem oneSub_injective (hd : DenseRange fun y : M => (y : E) - V y) :
    Function.Injective (oneSub V) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  exact fixed_eq_zero V hd w (sub_eq_zero.1 hw).symm

/-- Step 3. The operator with `A (y - V y) = i (y + V y)`. -/
noncomputable def ofMap (hi : Function.Injective (oneSub V)) : E →ₗ.[ℂ] E where
  domain := LinearMap.range (oneSub V)
  toFun := (I • (M.subtype + N.subtype ∘ₗ V.toLinearEquiv.toLinearMap)) ∘ₗ
    (LinearEquiv.ofInjective (oneSub V) hi).symm.toLinearMap

theorem ofMap_apply (hi : Function.Injective (oneSub V)) (y : M)
    (h : (y : E) - V y ∈ (ofMap V hi).domain) :
    ofMap V hi ⟨(y : E) - V y, h⟩ = I • ((y : E) + V y) := by
  have e : (LinearEquiv.ofInjective (oneSub V) hi).symm ⟨(y : E) - V y, h⟩ = y :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  change I • ((((LinearEquiv.ofInjective (oneSub V) hi).symm ⟨(y : E) - V y, h⟩ : M) : E) +
    V ((LinearEquiv.ofInjective (oneSub V) hi).symm ⟨(y : E) - V y, h⟩)) = _
  rw [e]

theorem mem_ofMap (hi : Function.Injective (oneSub V)) (y : M) :
    (y : E) - V y ∈ (ofMap V hi).domain := ⟨y, rfl⟩

theorem exists_ofMap (hi : Function.Injective (oneSub V)) (u : (ofMap V hi).domain) :
    ∃ y : M, u = ⟨(y : E) - V y, mem_ofMap V hi y⟩ := by
  obtain ⟨_, ⟨y, rfl⟩⟩ := u
  exact ⟨y, rfl⟩

/-- Step 3. This operator is symmetric. -/
theorem ofMap_symmetric (hd : DenseRange fun y : M => (y : E) - V y) :
    Symmetric (ofMap V (oneSub_injective V hd)) := by
  refine ⟨hd, ?_⟩
  intro u v
  obtain ⟨y, rfl⟩ := exists_ofMap V _ u
  obtain ⟨z, rfl⟩ := exists_ofMap V _ v
  have e : ⟪(V y : E), (V z : E)⟫ = ⟪(y : E), (z : E)⟫ := V.inner_map_map y z
  rw [ofMap_apply, ofMap_apply, inner_smul_left, inner_smul_right, conj_I]
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, e]
  ring

/-- Step 3. The transform of this operator is `V`. -/
theorem ofMap_isCayley (hi : Function.Injective (oneSub V)) : IsCayley (ofMap V hi) M N V := by
  have plus : ∀ (y : M) h, ofMap V hi ⟨(y : E) - V y, h⟩ + I • ((y : E) - V y) = (2 * I) • y := by
    intro y h
    rw [ofMap_apply]; module
  have minus : ∀ (y : M) h, ofMap V hi ⟨(y : E) - V y, h⟩ - I • ((y : E) - V y) =
      (2 * I) • (V y : E) := by
    intro y h
    rw [ofMap_apply]; module
  refine ⟨?_, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      have h := (image (ofMap V hi) I).smul_mem (2 * I)⁻¹
        (mem_image.2 ⟨⟨_, mem_ofMap V hi ⟨y, hy⟩⟩, plus ⟨y, hy⟩ _⟩)
      rwa [half] at h
    · intro hu
      obtain ⟨u, rfl⟩ := mem_image.1 hu
      obtain ⟨y, rfl⟩ := exists_ofMap V hi u
      rw [plus]
      exact M.smul_mem (2 * I) y.2
  · ext z
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := V.surjective ⟨z, hz⟩
      have h := (image (ofMap V hi) (-I)).smul_mem (2 * I)⁻¹ (mem_image.2
        ⟨⟨_, mem_ofMap V hi y⟩, (by rw [neg_smul, ← sub_eq_add_neg, minus] :
          _ = (2 * I) • (V y : E))⟩)
      rwa [half, hy] at h
    · intro hu
      obtain ⟨u, rfl⟩ := mem_image.1 hu
      obtain ⟨y, rfl⟩ := exists_ofMap V hi u
      rw [neg_smul, ← sub_eq_add_neg, minus]
      exact N.smul_mem (2 * I) (V y).2
  · intro u
    obtain ⟨y, rfl⟩ := exists_ofMap V hi u
    have hm := M.smul_mem (2 * I) y.2
    rw [← plus y (mem_ofMap V hi y)] at hm
    refine ⟨hm, ?_⟩
    have e : (⟨_, hm⟩ : M) = (2 * I) • y := Subtype.ext (plus y _)
    rw [e, V.map_smul, minus]
    rfl

/-- Step 3. This operator is closed if `M` is. -/
theorem ofMap_isClosed (hi : Function.Injective (oneSub V)) (hM : _root_.IsClosed (M : Set E)) :
    (ofMap V hi).IsClosed := by
  have hC := ofMap_isCayley V hi
  refine isClosed_iff.2 fun u x z hx hz => ?_
  choose y hu using fun n => exists_ofMap V hi (u n)
  have hy : ∀ n, (u n : E) = (y n : E) - V (y n) := fun n => congrArg Subtype.val (hu n)
  have hy' : ∀ n, (y n : E) = ((2 * I)⁻¹ : ℂ) • (ofMap V hi (u n) + I • (u n : E)) := by
    intro n
    rw [hu n, ofMap_apply, show I • ((y n : E) + V (y n)) + I • ((y n : E) - V (y n)) =
      (2 * I) • (y n : E) by module, half]
  have hl : Tendsto (fun n => (y n : E)) atTop (𝓝 (((2 * I)⁻¹ : ℂ) • (z + I • x))) := by
    simp only [hy']
    exact (hz.add (hx.const_smul I)).const_smul _
  have hw := hM.mem_of_tendsto hl (Eventually.of_forall fun n => (y n).2)
  obtain ⟨w, hwe⟩ : ∃ w : M, (w : E) = ((2 * I)⁻¹ : ℂ) • (z + I • x) := ⟨⟨_, hw⟩, rfl⟩
  rw [← hwe] at hl
  have hyw : Tendsto y atTop (𝓝 w) := tendsto_subtype_rng.2 hl
  have hV : Tendsto (fun n => (V (y n) : E)) atTop (𝓝 (V w)) :=
    ((continuous_subtypeVal.comp V.continuous).tendsto w).comp hyw
  have hxw : x = (w : E) - V w :=
    tendsto_nhds_unique hx ((hl.sub hV).congr fun n => (hy n).symm)
  obtain ⟨hd, e⟩ := hC.apply w
  rw [← hxw] at hd
  refine ⟨hd, (congrArg _ (Subtype.ext hxw)).trans (e.trans (tendsto_nhds_unique ((hl.add hV).const_smul I) (hz.congr fun n => ?_)))⟩
  rw [hu n, ofMap_apply]

end Inverse

variable [CompleteSpace E]

theorem isSelfAdjoint_iff_top {A : E →ₗ.[ℂ] E} (hA : Symmetric A) :
    IsSelfAdjoint A ↔ image A I = ⊤ ∧ image A (-I) = ⊤ := by
  have h := isSelfAdjoint_iff_image hA (one_ne_zero (α := ℝ))
  rwa [one_mul_I, neg_one_mul_I] at h

/-- Step 5. A unitary map without fixed vectors: the image of `1 - U` is dense. -/
theorem dense_of_fixed (U : E ≃ₗᵢ[ℂ] E) (hU : ∀ y, U y = y → y = 0) :
    DenseRange fun y => y - U y := by
  let T : E →ₗ[ℂ] E := LinearMap.id - U.toLinearEquiv.toLinearMap
  change Dense (LinearMap.range T : Set E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have h : ∀ y, ⟪y, w⟫ = ⟪U y, w⟫ := by
    intro y
    have := hw (y - U y) ⟨y, rfl⟩
    rwa [inner_sub_left, sub_eq_zero] at this
  refine hU w (ext_inner_left ℂ fun z => ?_)
  have h1 := h (U.symm z)
  rw [U.apply_symm_apply] at h1
  rw [← h1, ← U.inner_map_map (U.symm z) w, U.apply_symm_apply]

/-- A unitary map of `H`, seen as a map between the subspaces `H` and `H`. -/
noncomputable def onTop (U : E ≃ₗᵢ[ℂ] E) : (⊤ : Submodule ℂ E) ≃ₗᵢ[ℂ] (⊤ : Submodule ℂ E) :=
  (LinearIsometryEquiv.ofTop E ⊤ rfl).trans (U.trans (LinearIsometryEquiv.ofTop E ⊤ rfl).symm)

omit [CompleteSpace E] in
@[simp] theorem onTop_apply (U : E ≃ₗᵢ[ℂ] E) (y : (⊤ : Submodule ℂ E)) :
    (onTop U y : E) = U y := rfl

/-- Step 5. For each unitary `U` without fixed vectors there is a self-adjoint operator with the
Cayley transform `U`. -/
theorem exists_of_unitary (U : E ≃ₗᵢ[ℂ] E) (hU : ∀ y, U y = y → y = 0) :
    ∃ A : E →ₗ.[ℂ] E, IsSelfAdjoint A ∧ IsCayley A ⊤ ⊤ (onTop U) := by
  have hd : DenseRange fun y : (⊤ : Submodule ℂ E) => (y : E) - onTop U y := by
    refine (dense_of_fixed U hU).mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨y, trivial⟩, rfl⟩
  have hC := ofMap_isCayley (onTop U) (oneSub_injective _ hd)
  exact ⟨_, (isSelfAdjoint_iff_top (ofMap_symmetric _ hd)).2 ⟨hC.left.symm, hC.right.symm⟩, hC⟩

/-- Step 5. The Cayley transform of a self-adjoint operator is a unitary map of `H`. -/
theorem exists_unitary {A : E →ₗ.[ℂ] E} (h : IsSelfAdjoint A) :
    ∃ U : E ≃ₗᵢ[ℂ] E, IsCayley A ⊤ ⊤ (onTop U) := by
  have hA := symmetric_of_isSelfAdjoint h
  obtain ⟨h1, h2⟩ := (isSelfAdjoint_iff_top hA).1 h
  let U : E ≃ₗᵢ[ℂ] E := (LinearIsometryEquiv.ofTop E _ h1).symm.trans
    ((cayley hA).trans (LinearIsometryEquiv.ofTop E _ h2))
  refine ⟨U, h1.symm, h2.symm, fun x => ⟨trivial, ?_⟩⟩
  exact ((cayley_spec hA).map_eq x).2

/-- **ana.unbounded.cayley.proof.** Parts (a) to (d), in a complex Hilbert space. -/
theorem cayley_transform :
    -- (a)
    (∀ A : E →ₗ.[ℂ] E, Symmetric A → A.IsClosed →
      _root_.IsClosed (image A I : Set E) ∧ _root_.IsClosed (image A (-I) : Set E) ∧
      (∃! V : image A I → image A (-I), ∀ x : A.domain,
        (V ⟨A x + I • (x : E), ⟨x, rfl⟩⟩ : E) = A x - I • (x : E)) ∧
      ∃ V : image A I ≃ₗᵢ[ℂ] image A (-I),
        (∀ x : A.domain, (V ⟨A x + I • (x : E), ⟨x, rfl⟩⟩ : E) = A x - I • (x : E)) ∧
        (Function.Injective fun y : image A I => (y : E) - V y) ∧
        (Set.range fun y : image A I => (y : E) - V y) = A.domain ∧
        ∀ y : image A I, ∃ h : (y : E) - V y ∈ A.domain, A ⟨_, h⟩ = I • ((y : E) + V y)) ∧
    -- (b)
    (∀ (M N : Submodule ℂ E) (V : M ≃ₗᵢ[ℂ] N), _root_.IsClosed (M : Set E) →
      _root_.IsClosed (N : Set E) → (DenseRange fun y : M => (y : E) - V y) →
      ∃! A : E →ₗ.[ℂ] E, (Symmetric A ∧ A.IsClosed) ∧ IsCayley A M N V) ∧
    -- (c)
    (∀ (A B : E →ₗ.[ℂ] E) (M N M' N' : Submodule ℂ E) (V : M ≃ₗᵢ[ℂ] N) (V' : M' ≃ₗᵢ[ℂ] N'),
      Symmetric A → A.IsClosed → Symmetric B → B.IsClosed →
      IsCayley A M N V → IsCayley B M' N' V' →
      (A ≤ B ↔ ∀ y : M, ∃ h : (y : E) ∈ M', (V' ⟨y, h⟩ : E) = V y)) ∧
    -- (d)
    (∀ A : E →ₗ.[ℂ] E, Symmetric A → A.IsClosed →
      (IsSelfAdjoint A ↔ image A I = ⊤ ∧ image A (-I) = ⊤) ∧
      (IsSelfAdjoint A ↔ ∃ U : E ≃ₗᵢ[ℂ] E, IsCayley A ⊤ ⊤ (onTop U))) ∧
    ∀ U : E ≃ₗᵢ[ℂ] E, (∃ A : E →ₗ.[ℂ] E, IsSelfAdjoint A ∧ IsCayley A ⊤ ⊤ (onTop U)) ↔
      ∀ y, U y = y → y = 0 := by
  refine ⟨fun A hA hc => ?_, fun M N V hM hN hd => ?_,
    fun A B M N M' N' V V' _ _ _ _ h h' => ⟨h.extends h', h.le h'⟩, fun A hA hc =>
      ⟨isSelfAdjoint_iff_top hA, exists_unitary, fun ⟨U, hU⟩ =>
        (isSelfAdjoint_iff_top hA).2 ⟨hU.left.symm, hU.right.symm⟩⟩, fun U => ⟨?_, ?_⟩⟩
  · have h1 := image_isClosed hA hc (one_ne_zero (α := ℝ))
    have h2 := image_isClosed hA hc (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
    rw [one_mul_I] at h1
    rw [neg_one_mul_I] at h2
    have hC := cayley_spec hA
    have hm : ∀ x : A.domain, (cayley hA ⟨A x + I • (x : E), ⟨x, rfl⟩⟩ : E) = A x - I • (x : E) :=
      fun x => (hC.map_eq x).2
    refine ⟨h1, h2, ⟨cayley hA, hm, fun W hW => ?_⟩,
      cayley hA, hm, hC.injective, hC.range, hC.apply⟩
    funext ⟨y, x, hx⟩
    subst hx
    exact Subtype.ext ((hW x).trans (hm x).symm)
  · have hi := oneSub_injective V hd
    refine ⟨ofMap V hi, ⟨⟨ofMap_symmetric V hd, ofMap_isClosed V hi hM⟩, ofMap_isCayley V hi⟩, ?_⟩
    rintro B ⟨-, hB⟩
    have hA := ofMap_isCayley V hi
    exact le_antisymm (hB.le hA fun y => ⟨y.2, rfl⟩) (hA.le hB fun y => ⟨y.2, rfl⟩)
  · rintro ⟨A, hA, hC⟩ y hy
    have h := hC.injective (a₁ := ⟨y, trivial⟩) (a₂ := 0) (by simp [hy])
    exact congrArg Subtype.val h
  · exact exists_of_unitary U

end Arche.Lessons.Unbounded.Cayley
