import Arche.Lessons.Homological.Lifting

/-! `mod.homological.long.proof`: the four long exact sequences of `Tor` and `Ext`. -/

noncomputable section

namespace Arche.Lessons.Homological.Long

open Function TensorProduct SharedA Lifting
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

/-! ### The idea: a short exact sequence of complexes gives a long one of homology -/

section LongSequence

variable {R : Type*} [CommRing R]
variable {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ C₀ C₁ C₂ C₃ : Type*}
  [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module R A₀] [Module R A₁] [Module R A₂] [Module R A₃]
  [Module R B₀] [Module R B₁] [Module R B₂] [Module R B₃]
  [Module R C₀] [Module R C₁] [Module R C₂] [Module R C₃]

/-- The long sequence of `mod.exact.long` at one step, for four consecutive short exact rows. -/
theorem les
    {a₁ : A₀ →ₗ[R] A₁} {a₂ : A₁ →ₗ[R] A₂} {a₃ : A₂ →ₗ[R] A₃}
    {b₁ : B₀ →ₗ[R] B₁} {b₂ : B₁ →ₗ[R] B₂} {b₃ : B₂ →ₗ[R] B₃}
    {c₁ : C₀ →ₗ[R] C₁} {c₂ : C₁ →ₗ[R] C₂} {c₃ : C₂ →ₗ[R] C₃}
    {f₀ : A₀ →ₗ[R] B₀} {f₁ : A₁ →ₗ[R] B₁} {f₂ : A₂ →ₗ[R] B₂} {f₃ : A₃ →ₗ[R] B₃}
    {g₀ : B₀ →ₗ[R] C₀} {g₁ : B₁ →ₗ[R] C₁} {g₂ : B₂ →ₗ[R] C₂} {g₃ : B₃ →ₗ[R] C₃}
    (r₀ : Injective f₀ ∧ Exact f₀ g₀ ∧ Surjective g₀)
    (r₁ : Injective f₁ ∧ Exact f₁ g₁ ∧ Surjective g₁)
    (r₂ : Injective f₂ ∧ Exact f₂ g₂ ∧ Surjective g₂)
    (r₃ : Injective f₃ ∧ Exact f₃ g₃ ∧ Surjective g₃)
    (sf₁ : b₁ ∘ₗ f₀ = f₁ ∘ₗ a₁) (sf₂ : b₂ ∘ₗ f₁ = f₂ ∘ₗ a₂) (sf₃ : b₃ ∘ₗ f₂ = f₃ ∘ₗ a₃)
    (sg₁ : c₁ ∘ₗ g₀ = g₁ ∘ₗ b₁) (sg₂ : c₂ ∘ₗ g₁ = g₂ ∘ₗ b₂) (sg₃ : c₃ ∘ₗ g₂ = g₃ ∘ₗ b₃)
    (a₁₂ : a₂ ∘ₗ a₁ = 0) (a₂₃ : a₃ ∘ₗ a₂ = 0) (b₁₂ : b₂ ∘ₗ b₁ = 0) (b₂₃ : b₃ ∘ₗ b₂ = 0)
    (c₁₂ : c₂ ∘ₗ c₁ = 0) (c₂₃ : c₃ ∘ₗ c₂ = 0) (h₁ h₁' h₂ h₂' k₁ k₁' k₂ k₂') :
    ∃ δ : homology c₁ c₂ →ₗ[R] homology a₂ a₃,
      Exact (homologyMap a₁ a₂ b₁ b₂ f₁ h₁ h₁') (homologyMap b₁ b₂ c₁ c₂ g₁ k₁ k₁') ∧
      Exact (homologyMap b₁ b₂ c₁ c₂ g₁ k₁ k₁') δ ∧
      Exact δ (homologyMap a₂ a₃ b₂ b₃ f₂ h₂ h₂') ∧
      Exact (homologyMap a₂ a₃ b₂ b₃ f₂ h₂ h₂') (homologyMap b₂ b₃ c₂ c₃ g₂ k₂ k₂') := by
  obtain ⟨F₁, G₁, δ, F₂, G₂, hF₁, hG₁, -, hF₂, hG₂, e₁, e₂, e₃, e₄⟩ :=
    ExactSequences.LongExact.certificate f₀ g₀ f₁ g₁ f₂ g₂ f₃ g₃ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃
      r₀.2.1 r₀.2.2 r₁.1 r₁.2.1 r₁.2.2 r₂.1 r₂.2.1 r₂.2.2 r₃.1 r₃.2.1
      (LinearMap.congr_fun sf₁) (LinearMap.congr_fun sg₁) (LinearMap.congr_fun sf₂)
      (LinearMap.congr_fun sg₂) (LinearMap.congr_fun sf₃) (LinearMap.congr_fun sg₃)
      (LinearMap.congr_fun a₁₂) (LinearMap.congr_fun b₁₂) (LinearMap.congr_fun c₁₂)
      (LinearMap.congr_fun a₂₃) (LinearMap.congr_fun b₂₃) (LinearMap.congr_fun c₂₃)
  have E₁ : F₁ = homologyMap a₁ a₂ b₁ b₂ f₁ h₁ h₁' :=
    homology_hom_ext fun x hx => hF₁ ⟨x, hx⟩ ⟨f₁ x, h₁ x hx⟩ rfl
  have E₂ : G₁ = homologyMap b₁ b₂ c₁ c₂ g₁ k₁ k₁' :=
    homology_hom_ext fun x hx => hG₁ ⟨x, hx⟩ ⟨g₁ x, k₁ x hx⟩ rfl
  have E₃ : F₂ = homologyMap a₂ a₃ b₂ b₃ f₂ h₂ h₂' :=
    homology_hom_ext fun x hx => hF₂ ⟨x, hx⟩ ⟨f₂ x, h₂ x hx⟩ rfl
  have E₄ : G₂ = homologyMap b₂ b₃ c₂ c₃ g₂ k₂ k₂' :=
    homology_hom_ext fun x hx => hG₂ ⟨x, hx⟩ ⟨g₂ x, k₂ x hx⟩ rfl
  subst E₁ E₂ E₃ E₄
  exact ⟨δ, e₁, e₂, e₃, e₄⟩

end LongSequence

variable {R : Type*} [CommRing R]
variable {M' M M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
  [AddCommGroup M''] [Module R M'']
variable {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}

/-! ### Degree zero -/

section Zero

variable (N : Type*) [AddCommGroup N] [Module R N]

/-- `Tor_0(M,N) = M ⊗ N`, by the augmentation. -/
def torZero (P : Resolution R M) : Tor N P 0 ≃ₗ[R] M ⊗[R] N :=
  LinearEquiv.ofBijective
    ((boundaries ((P.d 0).rTensor N) ((P.low 0).rTensor N)).liftQ
      (P.ε.rTensor N ∘ₗ Submodule.subtype _) (by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        exact ((rTensor_exact N P.exact₀ P.surj) x).mpr ⟨y, hy⟩)) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := exists_cls _ _ z
      exact (cls_eq_zero _ _).mpr (((rTensor_exact N P.exact₀ P.surj) x).mp hz)
    · intro y
      obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective N P.surj y
      exact ⟨cls _ _ x (by simp), hx⟩)

theorem torZero_cls (P : Resolution R M) (x hx) :
    torZero N P (cls _ _ x hx) = P.ε.rTensor N x := rfl

/-- `Ext^0(M,N) = Hom(M,N)`, by the augmentation. -/
def extZero (P : Resolution R M) : (M →ₗ[R] N) ≃ₗ[R] Ext N P 0 :=
  LinearEquiv.ofBijective
    ((boundaries (LinearMap.lcomp R N (P.low 0)) (LinearMap.lcomp R N (P.d 0))).mkQ ∘ₗ
      (LinearMap.lcomp R N P.ε).codRestrict _ (fun φ => by
        change (φ ∘ₗ P.ε) ∘ₗ P.d 0 = 0
        rw [LinearMap.comp_assoc, P.exact₀.linearMap_comp_eq_zero, LinearMap.comp_zero])) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun φ hφ => ?_
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hφ
      have h : φ ∘ₗ P.ε = 0 := hy.symm.trans (LinearMap.comp_zero y)
      exact LinearMap.ext fun m => by
        obtain ⟨x, rfl⟩ := P.surj m
        exact LinearMap.congr_fun h x
    · intro z
      obtain ⟨x, hx, rfl⟩ := exists_cls _ _ z
      have le : P.ε.ker ≤ x.ker := fun t ht => by
        obtain ⟨s, rfl⟩ := (P.exact₀ t).mp ht
        exact LinearMap.congr_fun hx s
      let φ : M →ₗ[R] N :=
        P.ε.ker.liftQ x le ∘ₗ (P.ε.quotKerEquivOfSurjective P.surj).symm.toLinearMap
      have hφ : φ ∘ₗ P.ε = x := LinearMap.ext fun t => by
        have : (P.ε.quotKerEquivOfSurjective P.surj).symm (P.ε t) = P.ε.ker.mkQ t := by
          rw [LinearEquiv.symm_apply_eq]; rfl
        simp [φ, this]
      exact ⟨φ, congrArg (Submodule.mkQ _) (Subtype.ext hφ)⟩)

theorem extZero_apply (P : Resolution R M) (φ : M →ₗ[R] N) :
    ∃ h, extZero N P φ = cls _ _ (φ ∘ₗ P.ε) h := ⟨_, rfl⟩

theorem torZero_torMap (P : Resolution R M) (Q : Resolution R M'') (z : Tor N P 0) :
    torZero N Q (torMap P Q g N 0 z) = g.rTensor N (torZero N P z) := by
  obtain ⟨F, hF⟩ := isLift_exists P Q g
  obtain ⟨x, hx, rfl⟩ := exists_cls _ _ z
  rw [torMap_eq N hF]
  obtain ⟨_, e⟩ := torOf_cls N hF 0 x hx
  rw [e, torZero_cls, torZero_cls, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, hF.zero]

theorem extMap_extZero (P : Resolution R M) (Q : Resolution R M'') (φ : M'' →ₗ[R] N) :
    extMap P Q g N 0 (extZero N Q φ) = extZero N P (φ ∘ₗ g) := by
  obtain ⟨F, hF⟩ := isLift_exists P Q g
  obtain ⟨_, e⟩ := extZero_apply N Q φ
  obtain ⟨_, e'⟩ := extZero_apply N P (φ ∘ₗ g)
  rw [extMap_eq N hF, e, e']
  obtain ⟨_, e''⟩ := extOf_cls N hF 0 _ ‹_›
  rw [e'', cls_eq]
  exact ⟨0, by rw [map_zero, LinearMap.comp_assoc, hF.zero, LinearMap.comp_assoc, sub_self]⟩

end Zero

/-! ### Step 1: a resolution in the middle -/

/-- The resolution `P'ᵢ ⊕ P''ᵢ` of the middle module, for which inclusion and projection are maps
of resolutions. The entry `θ` is found one degree after the other. -/
theorem exists_middle (hf : Injective f) (fg : Exact f g) (hg : Surjective g)
    (P' : Resolution R M') (P'' : Resolution R M'') :
    ∃ (dd : ∀ n, P'.X (n + 1) × P''.X (n + 1) →ₗ[R] P'.X n × P''.X n)
      (e : P'.X 0 × P''.X 0 →ₗ[R] M) (s : Surjective e) (e₀ : Exact (dd 0) e)
      (e₁ : ∀ n, Exact (dd (n + 1)) (dd n)),
      let P : Resolution R M := ⟨fun n => P'.X n × P''.X n, dd, e, s, e₀, e₁⟩
      IsLift P' P f (fun n => LinearMap.inl R (P'.X n) (P''.X n)) ∧
      IsLift P P'' g (fun n => LinearMap.snd R (P'.X n) (P''.X n)) := by
  -- Lift `P''₀ → M''` to `M`.
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g P''.ε hg
  have hσ' (y) : g (σ y) = P''.ε y := LinearMap.congr_fun hσ y
  have fε : Exact (f ∘ₗ P'.ε) g := fun m => (fg m).trans
    ⟨fun ⟨x, hx⟩ => (P'.surj x).imp fun y hy => by rw [LinearMap.comp_apply, hy, hx],
      fun ⟨y, hy⟩ => ⟨_, hy⟩⟩
  -- Lift `P''₁` to the kernel of `P₀ → M`.
  obtain ⟨θ₀, hθ₀⟩ := lift_exact fε (-(σ ∘ₗ P''.d 0)) (by
    rw [LinearMap.comp_neg, ← LinearMap.comp_assoc, hσ, P''.exact₀.linearMap_comp_eq_zero,
      neg_zero])
  -- Repeat this with the kernels.
  obtain ⟨θ, rfl, hθ⟩ := exists_seq (α := fun n => P''.X (n + 1) →ₗ[R] P'.X n)
    (fun n t => ∃ G, P'.d n ∘ₗ G = -(t ∘ₗ P''.d (n + 1)))
    (fun n t G => P'.d n ∘ₗ G = -(t ∘ₗ P''.d (n + 1))) θ₀
    (lift_exact P'.exact₀ _ (by
      refine LinearMap.ext fun x => hf ?_
      have h := LinearMap.congr_fun hθ₀ (P''.d 1 x)
      have h' : P''.d 0 (P''.d 1 x) = 0 := LinearMap.congr_fun (P''.d_comp_d 0) x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, h', map_zero, neg_zero] at h
      simp [h]))
    (by
      rintro n t ⟨G, hG⟩
      refine ⟨G, lift_exact (P'.exact n) _ ?_, hG⟩
      rw [LinearMap.comp_neg, ← LinearMap.comp_assoc, hG, LinearMap.neg_comp,
        LinearMap.comp_assoc, P''.d_comp_d, LinearMap.comp_zero, neg_zero, neg_zero])
  have hθ₀' (y) : f (P'.ε (θ 0 y)) = -σ (P''.d 0 y) := LinearMap.congr_fun hθ₀ y
  have hθ' (n y) : P'.d n (θ (n + 1) y) = -θ n (P''.d (n + 1) y) := LinearMap.congr_fun (hθ n) y
  let dd (n) : P'.X (n + 1) × P''.X (n + 1) →ₗ[R] P'.X n × P''.X n :=
    ((P'.d n).coprod (θ n)).prod (P''.d n ∘ₗ LinearMap.snd R _ _)
  let e : P'.X 0 × P''.X 0 →ₗ[R] M := (f ∘ₗ P'.ε).coprod σ
  have hdd (n x y) : dd n (x, y) = (P'.d n x + θ n y, P''.d n y) := rfl
  have he (x y) : e (x, y) = f (P'.ε x) + σ y := rfl
  have zero' (n x) : P'.d n (P'.d (n + 1) x) = 0 := LinearMap.congr_fun (P'.d_comp_d n) x
  have zero'' (n x) : P''.d n (P''.d (n + 1) x) = 0 := LinearMap.congr_fun (P''.d_comp_d n) x
  -- The surjectivity and the exactness are the diagram chase of the snake lemma.
  refine ⟨dd, e, ?_, ?_, ?_, ⟨?_, fun n => ?_⟩, ⟨?_, fun n => ?_⟩⟩
  · intro m
    obtain ⟨y, hy⟩ := P''.surj (g m)
    obtain ⟨x, hx⟩ := (fε (m - σ y)).mp (by rw [map_sub, hσ', hy, sub_self])
    exact ⟨(x, y), by rw [he, ← LinearMap.comp_apply, hx, sub_add_cancel]⟩
  · rintro ⟨x, y⟩
    constructor
    · intro h
      rw [he] at h
      obtain ⟨y₁, rfl⟩ := (P''.exact₀ y).mp (by
        have := congrArg g h
        rwa [map_add, fg.apply_apply_eq_zero, hσ', zero_add, map_zero] at this)
      obtain ⟨x₁, hx₁⟩ := (P'.exact₀ (x - θ 0 y₁)).mp (hf (by
        rw [map_sub, map_sub, hθ₀', sub_neg_eq_add, h, map_zero]))
      exact ⟨(x₁, y₁), by rw [hdd, hx₁, sub_add_cancel]⟩
    · rintro ⟨⟨x₁, y₁⟩, h⟩
      rw [← h, hdd, he, map_add, map_add, hθ₀', P'.exact₀.apply_apply_eq_zero, map_zero,
        zero_add, neg_add_cancel]
  · rintro n ⟨x, y⟩
    constructor
    · intro h
      rw [hdd, Prod.mk_eq_zero] at h
      obtain ⟨y₁, rfl⟩ := (P''.exact n y).mp h.2
      obtain ⟨x₁, hx₁⟩ := (P'.exact n (x - θ (n + 1) y₁)).mp (by
        rw [map_sub, hθ', sub_neg_eq_add, h.1])
      exact ⟨(x₁, y₁), by rw [hdd, hx₁, sub_add_cancel]⟩
    · rintro ⟨⟨x₁, y₁⟩, h⟩
      rw [← h, hdd, hdd, map_add, zero', zero'', hθ', zero_add, neg_add_cancel]
      rfl
  · exact LinearMap.ext fun x => by simp [e]
  · exact LinearMap.ext fun x => by simp [dd]
  · exact LinearMap.ext fun x => by simp [e, fg.apply_apply_eq_zero, hσ']
  · exact LinearMap.ext fun x => by simp [dd]

/-- An exact sequence stays exact if its middle module is replaced by an isomorphic one. -/
theorem exact_change {A B B' C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B']
    [AddCommGroup C] [Module R A] [Module R B] [Module R B'] [Module R C]
    {a : A →ₗ[R] B} {b : B →ₗ[R] C} (h : Exact a b) (e : B ≃ₗ[R] B') {a' : A →ₗ[R] B'}
    {b' : B' →ₗ[R] C} (ha : e.toLinearMap ∘ₗ a = a') (hb : b' ∘ₗ e.toLinearMap = b) :
    Exact a' b' := by
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [show b' (e x) = b x from LinearMap.congr_fun hb x, h x, ← ha]
  exact exists_congr fun z => e.injective.eq_iff.symm

section First

variable (N : Type*) [AddCommGroup N] [Module R N]
  (hf : Injective f) (fg : Exact f g) (hg : Surjective g)
  (P' : Resolution R M') (P : Resolution R M) (P'' : Resolution R M'')

/-- The sequences `0 → P'ᵢ → Pᵢ → P''ᵢ → 0` split, so they remain exact after `- ⊗ N`. -/
theorem split_tensor (A B : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    Injective ((LinearMap.inl R A B).rTensor N) ∧
      Exact ((LinearMap.inl R A B).rTensor N) ((LinearMap.snd R A B).rTensor N) ∧
      Surjective ((LinearMap.snd R A B).rTensor N) := by
  refine ⟨?_, rTensor_exact N Function.Exact.inl_snd LinearMap.snd_surjective,
    LinearMap.rTensor_surjective N LinearMap.snd_surjective⟩
  refine LeftInverse.injective (g := (LinearMap.fst R A B).rTensor N) fun x => ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.fst_comp_inl,
    LinearMap.rTensor_id, LinearMap.id_apply]

/-- They also remain exact after `Hom(-,N)`. -/
theorem split_hom (A B : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    Injective (LinearMap.lcomp R N (LinearMap.snd R A B)) ∧
      Exact (LinearMap.lcomp R N (LinearMap.snd R A B))
        (LinearMap.lcomp R N (LinearMap.inl R A B)) ∧
      Surjective (LinearMap.lcomp R N (LinearMap.inl R A B)) := by
  refine ⟨fun φ ψ h => LinearMap.ext fun b => LinearMap.congr_fun h (0, b), fun φ => ⟨fun h => ?_, ?_⟩,
    fun φ => ⟨φ ∘ₗ LinearMap.fst R A B, LinearMap.ext fun a => rfl⟩⟩
  · refine ⟨φ ∘ₗ LinearMap.inr R A B, LinearMap.ext fun x => ?_⟩
    have h₁ : φ (x.1, 0) = 0 := LinearMap.congr_fun h x.1
    have h₂ : x = (x.1, 0) + (0, x.2) := by simp
    change φ (0, x.2) = φ x
    conv_rhs => rw [h₂, map_add, h₁, zero_add]
  · rintro ⟨ψ, rfl⟩
    exact LinearMap.ext fun a => map_zero ψ

section Squares

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module R A] [Module R B] [Module R C] [Module R D]
  {a : A →ₗ[R] B} {b : C →ₗ[R] A} {c : D →ₗ[R] B} {d : C →ₗ[R] D}

theorem tensor_square (h : a ∘ₗ b = c ∘ₗ d) :
    a.rTensor N ∘ₗ b.rTensor N = c.rTensor N ∘ₗ d.rTensor N := by
  rw [← LinearMap.rTensor_comp, h, LinearMap.rTensor_comp]

theorem tensor_zero (h : a ∘ₗ b = 0) : a.rTensor N ∘ₗ b.rTensor N = 0 := by
  rw [← LinearMap.rTensor_comp, h, LinearMap.rTensor_zero]

theorem hom_square (h : a ∘ₗ b = c ∘ₗ d) :
    LinearMap.lcomp R N b ∘ₗ LinearMap.lcomp R N a =
      LinearMap.lcomp R N d ∘ₗ LinearMap.lcomp R N c :=
  LinearMap.ext fun φ => by
    change (φ ∘ₗ a) ∘ₗ b = (φ ∘ₗ c) ∘ₗ d
    rw [LinearMap.comp_assoc, h, LinearMap.comp_assoc]

theorem hom_zero (h : a ∘ₗ b = 0) : LinearMap.lcomp R N b ∘ₗ LinearMap.lcomp R N a = 0 :=
  LinearMap.ext fun φ => by
    change (φ ∘ₗ a) ∘ₗ b = 0
    rw [LinearMap.comp_assoc, h, LinearMap.comp_zero]

end Squares

include hf fg hg

/-- Step 1 for `Tor`. -/
theorem tor_first : ∃ δ : ∀ n, Tor N P'' (n + 1) →ₗ[R] Tor N P' n,
    (∀ n, Exact (torMap P' P f N n) (torMap P P'' g N n)) ∧
    (∀ n, Exact (torMap P P'' g N (n + 1)) (δ n)) ∧
    (∀ n, Exact (δ n) (torMap P' P f N n)) ∧ Surjective (torMap P P'' g N 0) := by
  obtain ⟨dd, e, s, e₀, e₁, hi, hp⟩ := exists_middle hf fg hg P' P''
  set H : Resolution R M := ⟨fun n => P'.X n × P''.X n, dd, e, s, e₀, e₁⟩
  have row (n) := split_tensor (R := R) N (P'.X n) (P''.X n)
  -- the long sequence for the combined resolution
  have key (n) : ∃ δ : Tor N P'' (n + 1) →ₗ[R] Tor N P' n,
      Exact (torOf N hi (n + 1)) (torOf N hp (n + 1)) ∧ Exact (torOf N hp (n + 1)) δ ∧
      Exact δ (torOf N hi n) ∧ Exact (torOf N hi n) (torOf N hp n) :=
    les (row (n + 2)) (row (n + 1)) (row n) (row (n - 1))
      (tensor_square N (hi.succ (n + 1))) (tensor_square N (hi.succ n))
      (tensor_square N (hi.low n)) (tensor_square N (hp.succ (n + 1)))
      (tensor_square N (hp.succ n)) (tensor_square N (hp.low n))
      (tensor_zero N (P'.d_comp_d n)) (tensor_zero N (P'.low_comp_d n))
      (tensor_zero N (H.d_comp_d n)) (tensor_zero N (H.low_comp_d n))
      (tensor_zero N (P''.d_comp_d n)) (tensor_zero N (P''.low_comp_d n)) _ _ _ _ _ _ _ _
  -- the given resolution of the middle module gives the same homology
  have hi' (n) : (torEquiv N H P n).toLinearMap ∘ₗ torOf N hi n = torMap P' P f N n := by
    rw [← torMap_eq N hi]; exact torMap_comp N n
  have hp' (n) : torMap P P'' g N n ∘ₗ (torEquiv N H P n).toLinearMap = torOf N hp n := by
    rw [← torMap_eq N hp]; exact torMap_comp N n
  choose δ k₁ k₂ k₃ k₄ using key
  refine ⟨δ, fun n => exact_change (k₄ n) (torEquiv N H P n) (hi' n) (hp' n), fun n => ?_,
    fun n => ?_, fun z => ?_⟩
  · intro y
    rw [k₂ n y, ← hp']
    exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨(torEquiv N H P (n + 1)).symm x, by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hx]⟩⟩
  · intro y
    rw [← hi', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_eq_zero_iff _
      (torEquiv N H P n).injective]
    exact k₃ n y
  · obtain ⟨y, hy⟩ := LinearMap.rTensor_surjective N hg (torZero N P'' z)
    obtain ⟨x, rfl⟩ := (torZero N P).surjective y
    exact ⟨x, (torZero N P'').injective (by rw [torZero_torMap, hy])⟩

/-- Step 1 for `Ext`. -/
theorem ext_first : ∃ δ : ∀ n, Ext N P' n →ₗ[R] Ext N P'' (n + 1),
    Injective (extMap P P'' g N 0) ∧
    (∀ n, Exact (extMap P P'' g N n) (extMap P' P f N n)) ∧
    (∀ n, Exact (extMap P' P f N n) (δ n)) ∧
    (∀ n, Exact (δ n) (extMap P P'' g N (n + 1))) := by
  obtain ⟨dd, e, s, e₀, e₁, hi, hp⟩ := exists_middle hf fg hg P' P''
  set H : Resolution R M := ⟨fun n => P'.X n × P''.X n, dd, e, s, e₀, e₁⟩
  have row (n) := split_hom (R := R) N (P'.X n) (P''.X n)
  have key (n) : ∃ δ : Ext N P' n →ₗ[R] Ext N P'' (n + 1),
      Exact (extOf N hp n) (extOf N hi n) ∧ Exact (extOf N hi n) δ ∧
      Exact δ (extOf N hp (n + 1)) ∧ Exact (extOf N hp (n + 1)) (extOf N hi (n + 1)) :=
    les (row (n - 1)) (row n) (row (n + 1)) (row (n + 2))
      (hom_square N (hp.low n).symm) (hom_square N (hp.succ n).symm)
      (hom_square N (hp.succ (n + 1)).symm) (hom_square N (hi.low n).symm)
      (hom_square N (hi.succ n).symm) (hom_square N (hi.succ (n + 1)).symm)
      (hom_zero N (P''.low_comp_d n)) (hom_zero N (P''.d_comp_d n))
      (hom_zero N (H.low_comp_d n)) (hom_zero N (H.d_comp_d n))
      (hom_zero N (P'.low_comp_d n)) (hom_zero N (P'.d_comp_d n)) _ _ _ _ _ _ _ _
  have hi' (n) : extMap P' P f N n ∘ₗ (extEquiv N H P n).toLinearMap = extOf N hi n := by
    rw [← extMap_eq N hi]; exact extMap_comp N n
  have hp' (n) : (extEquiv N H P n).toLinearMap ∘ₗ extOf N hp n = extMap P P'' g N n := by
    rw [← extMap_eq N hp]; exact extMap_comp N n
  choose δ k₁ k₂ k₃ k₄ using key
  refine ⟨δ, ?_, fun n => exact_change (k₁ n) (extEquiv N H P n) (hp' n) (hi' n), fun n => ?_,
    fun n => ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    obtain ⟨φ, rfl⟩ := (extZero N P'').surjective z
    rw [extMap_extZero, LinearEquiv.map_eq_zero_iff] at hz
    rw [LinearEquiv.map_eq_zero_iff]
    exact LinearMap.ext fun m => by
      obtain ⟨x, rfl⟩ := hg m
      exact LinearMap.congr_fun hz x
  · intro y
    rw [k₂ n y, ← hi']
    exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨(extEquiv N H P n).symm x, by
      simpa using hx⟩⟩
  · intro y
    rw [← hp', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_eq_zero_iff _
      (extEquiv N H P (n + 1)).injective]
    exact k₃ n y

end First

/-! ### Step 2: a sequence in the second place -/

section Second

variable {N' N N'' : Type*} [AddCommGroup N'] [Module R N'] [AddCommGroup N] [Module R N]
  [AddCommGroup N''] [Module R N''] {u : N' →ₗ[R] N} {v : N →ₗ[R] N''}
  (P : Resolution R M)

theorem lTensor_square {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (d : A →ₗ[R] B) (u : N' →ₗ[R] N) :
    d.rTensor N ∘ₗ u.lTensor A = u.lTensor B ∘ₗ d.rTensor N' := by
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

variable (u) in
/-- The map `Tor_n(M,N') → Tor_n(M,N)` induced by `u : N' → N`. -/
def torCoeff (n : ℕ) : Tor N' P n →ₗ[R] Tor N P n :=
  homologyMap _ _ _ _ (u.lTensor (P.X n))
    (fun x hx => by
      rw [← LinearMap.comp_apply, lTensor_square, LinearMap.comp_apply, hx, map_zero])
    (fun x => ⟨u.lTensor _ x, LinearMap.congr_fun (lTensor_square (P.d n) u) x⟩)

variable (u) in
/-- The map `Ext^n(M,N') → Ext^n(M,N)` induced by `u : N' → N`. -/
def extCoeff (n : ℕ) : Ext N' P n →ₗ[R] Ext N P n :=
  homologyMap _ _ _ _ (u.compRight R)
    (fun x hx => by
      change (u ∘ₗ x) ∘ₗ P.d n = 0
      rw [LinearMap.comp_assoc, show x ∘ₗ P.d n = 0 from hx, LinearMap.comp_zero])
    (fun x => ⟨u ∘ₗ x, rfl⟩)

theorem torZero_torCoeff (z : Tor N' P 0) :
    torZero N P (torCoeff u P 0 z) = u.lTensor M (torZero N' P z) := by
  obtain ⟨x, hx, rfl⟩ := exists_cls _ _ z
  exact LinearMap.congr_fun (lTensor_square P.ε u) x

theorem extCoeff_extZero (φ : M →ₗ[R] N') :
    extCoeff u P 0 (extZero N' P φ) = extZero N P (u ∘ₗ φ) := rfl

variable (hu : Injective u) (uv : Exact u v) (hv : Surjective v)

include hu uv hv

/-- `P ⊗ -` preserves short exact sequences: a projective module is a direct summand of a free
one, and so flat. -/
theorem tensor_row (X : Type*) [AddCommGroup X] [Module R X] [Module.Projective R X] :
    Injective (u.lTensor X) ∧ Exact (u.lTensor X) (v.lTensor X) ∧ Surjective (v.lTensor X) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap u hu, lTensor_exact X uv hv,
    LinearMap.lTensor_surjective X hv⟩

/-- `Hom(P,-)` preserves short exact sequences. -/
theorem hom_row (X : Type*) [AddCommGroup X] [Module R X] [Module.Projective R X] :
    Injective (u.compRight R : (X →ₗ[R] N') →ₗ[R] X →ₗ[R] N) ∧
      Exact (u.compRight R : (X →ₗ[R] N') →ₗ[R] X →ₗ[R] N) (v.compRight R) ∧
      Surjective (v.compRight R : (X →ₗ[R] N) →ₗ[R] X →ₗ[R] N'') := by
  refine ⟨fun φ ψ h => LinearMap.ext fun x => hu (LinearMap.congr_fun h x),
    fun φ => ⟨fun h => lift_exact uv φ h, ?_⟩, fun φ => Module.projective_lifting_property v φ hv⟩
  rintro ⟨ψ, rfl⟩
  exact LinearMap.ext fun x => uv.apply_apply_eq_zero _

/-- Step 2 for `Tor`. -/
theorem tor_second : ∃ δ : ∀ n, Tor N'' P (n + 1) →ₗ[R] Tor N' P n,
    (∀ n, Exact (torCoeff u P n) (torCoeff v P n)) ∧
    (∀ n, Exact (torCoeff v P (n + 1)) (δ n)) ∧
    (∀ n, Exact (δ n) (torCoeff u P n)) ∧ Surjective (torCoeff v P 0) := by
  have row (n) := tensor_row hu uv hv (P.X n)
  have key (n) : ∃ δ : Tor N'' P (n + 1) →ₗ[R] Tor N' P n,
      Exact (torCoeff u P (n + 1)) (torCoeff v P (n + 1)) ∧ Exact (torCoeff v P (n + 1)) δ ∧
      Exact δ (torCoeff u P n) ∧ Exact (torCoeff u P n) (torCoeff v P n) :=
    les (row (n + 2)) (row (n + 1)) (row n) (row (n - 1))
      (lTensor_square _ u) (lTensor_square _ u) (lTensor_square _ u)
      (lTensor_square _ v) (lTensor_square _ v) (lTensor_square _ v)
      (tensor_zero N' (P.d_comp_d n)) (tensor_zero N' (P.low_comp_d n))
      (tensor_zero N (P.d_comp_d n)) (tensor_zero N (P.low_comp_d n))
      (tensor_zero N'' (P.d_comp_d n)) (tensor_zero N'' (P.low_comp_d n)) _ _ _ _ _ _ _ _
  choose δ k₁ k₂ k₃ k₄ using key
  refine ⟨δ, k₄, k₂, k₃, fun z => ?_⟩
  obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective M hv (torZero N'' P z)
  obtain ⟨x, rfl⟩ := (torZero N P).surjective y
  exact ⟨x, (torZero N'' P).injective (by rw [torZero_torCoeff, hy])⟩

/-- Step 2 for `Ext`. -/
theorem ext_second : ∃ δ : ∀ n, Ext N'' P n →ₗ[R] Ext N' P (n + 1),
    Injective (extCoeff u P 0) ∧
    (∀ n, Exact (extCoeff u P n) (extCoeff v P n)) ∧
    (∀ n, Exact (extCoeff v P n) (δ n)) ∧
    (∀ n, Exact (δ n) (extCoeff u P (n + 1))) := by
  have row (n) := hom_row hu uv hv (P.X n)
  have key (n) : ∃ δ : Ext N'' P n →ₗ[R] Ext N' P (n + 1),
      Exact (extCoeff u P n) (extCoeff v P n) ∧ Exact (extCoeff v P n) δ ∧
      Exact δ (extCoeff u P (n + 1)) ∧ Exact (extCoeff u P (n + 1)) (extCoeff v P (n + 1)) :=
    les (row (n - 1)) (row n) (row (n + 1)) (row (n + 2)) rfl rfl rfl rfl rfl rfl
      (hom_zero N' (P.low_comp_d n)) (hom_zero N' (P.d_comp_d n))
      (hom_zero N (P.low_comp_d n)) (hom_zero N (P.d_comp_d n))
      (hom_zero N'' (P.low_comp_d n)) (hom_zero N'' (P.d_comp_d n)) _ _ _ _ _ _ _ _
  choose δ k₁ k₂ k₃ k₄ using key
  refine ⟨δ, (injective_iff_map_eq_zero _).mpr fun z hz => ?_, k₁, k₂, k₃⟩
  obtain ⟨φ, rfl⟩ := (extZero N' P).surjective z
  rw [extCoeff_extZero, LinearEquiv.map_eq_zero_iff] at hz
  rw [LinearEquiv.map_eq_zero_iff]
  exact LinearMap.ext fun m => hu ((LinearMap.congr_fun hz m).trans (map_zero u).symm)

end Second

/-- `mod.homological.long.proof`. The first two parts are the long sequences for a short exact
sequence `0 → M' → M → M'' → 0` in the first place, for any resolutions of the three modules.
The next two are those for `0 → N' → N → N'' → 0` in the second place. The last two parts
identify the ends: `Tor_0(M,Y) = M ⊗ Y` and `Ext^0(M,Y) = Hom(M,Y)`, compatibly with the maps. -/
theorem certificate (hf : Injective f) (fg : Exact f g) (hg : Surjective g)
    {N' N N'' : Type*} [AddCommGroup N'] [Module R N'] [AddCommGroup N] [Module R N]
    [AddCommGroup N''] [Module R N''] {u : N' →ₗ[R] N} {v : N →ₗ[R] N''}
    (hu : Injective u) (uv : Exact u v) (hv : Surjective v)
    (Y : Type*) [AddCommGroup Y] [Module R Y]
    (P' : Resolution R M') (P : Resolution R M) (P'' : Resolution R M'') :
    (∃ δ : ∀ n, Tor Y P'' (n + 1) →ₗ[R] Tor Y P' n,
      (∀ n, Exact (torMap P' P f Y n) (torMap P P'' g Y n)) ∧
      (∀ n, Exact (torMap P P'' g Y (n + 1)) (δ n)) ∧
      (∀ n, Exact (δ n) (torMap P' P f Y n)) ∧ Surjective (torMap P P'' g Y 0)) ∧
    (∃ δ : ∀ n, Ext Y P' n →ₗ[R] Ext Y P'' (n + 1),
      Injective (extMap P P'' g Y 0) ∧
      (∀ n, Exact (extMap P P'' g Y n) (extMap P' P f Y n)) ∧
      (∀ n, Exact (extMap P' P f Y n) (δ n)) ∧
      (∀ n, Exact (δ n) (extMap P P'' g Y (n + 1)))) ∧
    (∃ δ : ∀ n, Tor N'' P (n + 1) →ₗ[R] Tor N' P n,
      (∀ n, Exact (torCoeff u P n) (torCoeff v P n)) ∧
      (∀ n, Exact (torCoeff v P (n + 1)) (δ n)) ∧
      (∀ n, Exact (δ n) (torCoeff u P n)) ∧ Surjective (torCoeff v P 0)) ∧
    (∃ δ : ∀ n, Ext N'' P n →ₗ[R] Ext N' P (n + 1),
      Injective (extCoeff u P 0) ∧
      (∀ n, Exact (extCoeff u P n) (extCoeff v P n)) ∧
      (∀ n, Exact (extCoeff v P n) (δ n)) ∧
      (∀ n, Exact (δ n) (extCoeff u P (n + 1)))) ∧
    (∃ (e : Tor Y P 0 ≃ₗ[R] M ⊗[R] Y) (e'' : Tor Y P'' 0 ≃ₗ[R] M'' ⊗[R] Y),
      ∀ z, e'' (torMap P P'' g Y 0 z) = g.rTensor Y (e z)) ∧
    (∃ (e : (M →ₗ[R] Y) ≃ₗ[R] Ext Y P 0) (e'' : (M'' →ₗ[R] Y) ≃ₗ[R] Ext Y P'' 0),
      ∀ φ, extMap P P'' g Y 0 (e'' φ) = e (φ ∘ₗ g)) :=
  ⟨tor_first Y hf fg hg P' P P'', ext_first Y hf fg hg P' P P'', tor_second P hu uv hv,
    ext_second P hu uv hv, ⟨torZero Y P, torZero Y P'', torZero_torMap Y P P''⟩,
    ⟨extZero Y P, extZero Y P'', extMap_extZero Y P P''⟩⟩

end Arche.Lessons.Homological.Long
