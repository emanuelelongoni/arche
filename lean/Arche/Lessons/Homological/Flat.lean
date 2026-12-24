import Arche.Lessons.Homological.Balance

/-! `mod.homological.flat.proof`: flat modules, `Tor` in degree one, and finitely generated
ideals. -/

noncomputable section

namespace Arche.Lessons.Homological.Flat

open Function TensorProduct SharedA Lifting Long Balance

universe u v w

variable {R : Type u} [CommRing R] (N : Type w) [AddCommGroup N] [Module R N]

/-- (a) If `A → B` is injective, so is `A ⊗ N → B ⊗ N`. -/
def PreservesInjective : Prop :=
  ∀ (A B : Type (max u v)) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B), Injective f → Injective (f.rTensor N)

/-- (b) `Tor_1(M,N) = 0` for all modules `M`, computed with any resolution. -/
def TorOneVanishes : Prop :=
  ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M]
    (P : Resolution.{u, max u v, max u v} R M), Subsingleton (Tor N P 1)

/-- The map `I ⊗ N → N`, `a ⊗ y ↦ a y`. -/
def multiply (I : Ideal R) : I ⊗[R] N →ₗ[R] N :=
  TensorProduct.lift ((LinearMap.lsmul R N).comp I.subtype)

@[simp] theorem multiply_tmul (I : Ideal R) (a : I) (y : N) :
    multiply N I (a ⊗ₜ y) = (a : R) • y := rfl

/-- (c) For each finitely generated ideal `I` the map `I ⊗ N → N` is injective. -/
def IdealTest (R : Type u) [CommRing R] (N : Type w) [AddCommGroup N] [Module R N] : Prop :=
  ∀ I : Ideal R, I.FG → Injective (multiply N I)

theorem lid_rTensor (I : Ideal R) (x : I ⊗[R] N) :
    TensorProduct.lid R N (I.subtype.rTensor N x) = multiply N I x := by
  have : (TensorProduct.lid R N).toLinearMap ∘ₗ I.subtype.rTensor N = multiply N I :=
    TensorProduct.ext' fun a y => by simp
  exact LinearMap.congr_fun this x

/-! ### Step 1 -/

/-- For flat `N` we have `Tor_1(M,N) = ker (K ⊗ N → P ⊗ N) = 0`. -/
theorem tor_of_preserves (h : PreservesInjective.{u, v} (R := R) N) :
    TorOneVanishes.{u, v} (R := R) N := by
  intro M _ _ P
  let p : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have ex : Exact p.ker.subtype p := LinearMap.exact_subtype_ker_map p
  obtain ⟨e⟩ := tor_one_ker p.ker.injective_subtype ex
    (Finsupp.linearCombination_id_surjective R M) N (Resolution.self (M →₀ R))
    (tor_projective N _ 0) (freeResolution.{u, v} R p.ker) P
  have inj := h p.ker (M →₀ R) p.ker.subtype p.ker.injective_subtype
  have : Subsingleton (p.ker.subtype.rTensor N).ker :=
    ⟨fun x y => Subtype.ext (inj (x.property.trans y.property.symm))⟩
  exact e.toEquiv.subsingleton

/-- `Tor_1(B/A,N) → A ⊗ N → B ⊗ N` is exact. So `A ⊗ N → B ⊗ N` is injective if the first module
is zero. -/
theorem injective_of_tor {A B : Type (max u v)} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] {f : A →ₗ[R] B} (hf : Injective f)
    (h : Subsingleton (Tor N (freeResolution.{u, v} R (B ⧸ f.range)) 1)) :
    Injective (f.rTensor N) := by
  let P' := freeResolution.{u, v} R A
  let P := freeResolution.{u, v} R B
  obtain ⟨δ, -, -, h₂, -⟩ := tor_first N hf (LinearMap.exact_map_mkQ_range f)
    f.range.mkQ_surjective P' P (freeResolution.{u, v} R (B ⧸ f.range))
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨z, rfl⟩ := (torZero N P').surjective x
  have : torMap P' P f N 0 z = 0 :=
    (torZero N P).injective (by rw [torZero_torMap, hx, map_zero])
  obtain ⟨y, rfl⟩ := (h₂ 0 z).mp this
  rw [Subsingleton.elim y 0, map_zero, map_zero]

/-- (b) implies (a). -/
theorem preserves_of_tor (h : TorOneVanishes.{u, v} (R := R) N) :
    PreservesInjective.{u, v} (R := R) N :=
  fun _ _ _ _ _ _ _ hf => injective_of_tor N hf (h _ _)

/-- (b) implies (c): take `A = I` and `B = R`. The two modules are moved to the larger universe. -/
theorem ideal_of_tor (h : TorOneVanishes.{u, v} (R := R) N) : IdealTest R N := by
  intro I _
  let a : ULift.{v} I ≃ₗ[R] I := ULift.moduleEquiv
  let b : ULift.{v} R ≃ₗ[R] R := ULift.moduleEquiv
  let f : ULift.{v} I →ₗ[R] ULift.{v} R := b.symm.toLinearMap ∘ₗ I.subtype ∘ₗ a.toLinearMap
  have hf : Injective f := b.symm.injective.comp (Subtype.val_injective.comp a.injective)
  have key := preserves_of_tor N h _ _ f hf
  have e : multiply N I = (TensorProduct.lid R N).toLinearMap ∘ₗ b.toLinearMap.rTensor N ∘ₗ
      f.rTensor N ∘ₗ a.symm.toLinearMap.rTensor N :=
    TensorProduct.ext' fun x y => by simp [f]
  rw [e]
  exact (TensorProduct.lid R N).injective.comp
    ((LinearEquiv.rTensor N b).injective.comp
      (key.comp (LinearEquiv.rTensor N a.symm).injective))

/-! ### Step 2: all ideals -/

/-- If (c) holds, then `I ⊗ N → N` is injective for every ideal `I`: an element of the kernel
comes from `J ⊗ N` for an ideal `J ⊆ I` with finitely many generators. -/
theorem multiply_injective (h : IdealTest R N) (I : Ideal R) : Injective (multiply N I) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨J, fg, le, y, rfl⟩ := Submodule.exists_fg_le_eq_rTensor_inclusion z
  have e : multiply N I ∘ₗ (J.inclusion le).rTensor N = multiply N J :=
    TensorProduct.ext' fun a y => rfl
  have : y = 0 := (injective_iff_map_eq_zero _).mp (h J fg) y
    ((LinearMap.congr_fun e y).symm.trans hz)
  rw [this, map_zero]

/-- If (c) holds, `Tor_1(R/I,N) = 0` for every ideal `I`: it is the kernel of `I ⊗ N → N`. -/
theorem tor_quotient (h : IdealTest R N) (I : Ideal R) (P : Resolution R (R ⧸ I)) :
    Subsingleton (Tor N P 1) := by
  obtain ⟨e⟩ := tor_one_ker I.injective_subtype (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective N
    (Resolution.self R) (tor_projective N _ 0) (freeResolution.{u, u} R I) P
  have inj : Injective (I.subtype.rTensor N) := fun x y hxy =>
    multiply_injective N h I (by rw [← lid_rTensor, ← lid_rTensor, hxy])
  have : Subsingleton (I.subtype.rTensor N).ker :=
    ⟨fun x y => Subtype.ext (inj (x.property.trans y.property.symm))⟩
  exact e.toEquiv.subsingleton

/-! ### Step 3: modules with finitely many generators -/

/-- Induction on the number of generators. -/
theorem tor_generated (h : IdealTest R N) (r : ℕ) :
    ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M] (x : Fin r → M),
      Submodule.span R (Set.range x) = ⊤ → ∀ P : Resolution.{u, max u v, max u v} R M,
      Subsingleton (Tor N P 1) := by
  induction r with
  | zero =>
    intro M _ _ x hx P
    have : Subsingleton M := by
      rw [← Submodule.subsingleton_iff R, ← subsingleton_iff_bot_eq_top, ← hx]
      simp
    have := Module.Free.of_subsingleton R M
    exact tor_projective N P 0
  | succ r ih =>
    intro M _ _ x hx P
    -- `M'` is generated by all generators but the last one.
    let M' : Submodule R M := Submodule.span R (Set.range fun i : Fin r => x i.castSucc)
    let x' : Fin r → M' := fun i => ⟨x i.castSucc, Submodule.subset_span ⟨i, rfl⟩⟩
    have hx' : Submodule.span R (Set.range x') = ⊤ := by
      apply Submodule.map_injective_of_injective M'.injective_subtype
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      rfl
    -- `M/M'` is generated by one element, so it is isomorphic to some `R/I`.
    let φ : R →ₗ[R] M ⧸ M' := LinearMap.toSpanSingleton R _ (M'.mkQ (x (Fin.last r)))
    have hφ : Surjective φ := by
      have top : φ.range = ⊤ := by
        rw [LinearMap.range_toSpanSingleton, eq_top_iff, ← Submodule.range_mkQ M',
          ← Submodule.map_top, ← hx, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Fin.lastCases (Submodule.mem_span_singleton_self _) (fun j => ?_) i
        rw [show M'.mkQ (x j.castSucc) = 0 from
          (Submodule.Quotient.mk_eq_zero M').mpr (x' j).property]
        exact Submodule.zero_mem _
      exact LinearMap.range_eq_top.mp top
    let e : (R ⧸ φ.ker) ≃ₗ[R] M ⧸ M' := φ.quotKerEquivOfSurjective hφ
    let g : M →ₗ[R] R ⧸ φ.ker := e.symm.toLinearMap ∘ₗ M'.mkQ
    have ex : Exact M'.subtype g := fun m => by
      rw [show g m = e.symm (M'.mkQ m) from rfl, LinearEquiv.map_eq_zero_iff]
      exact LinearMap.exact_subtype_mkQ M' m
    -- Both ends of `Tor_1(M',N) → Tor_1(M,N) → Tor_1(M/M',N)` are zero.
    obtain ⟨δ, h₀, -⟩ := tor_first N M'.injective_subtype ex
      (e.symm.surjective.comp M'.mkQ_surjective) (freeResolution.{u, v} R M') P
      (freeResolution.{u, u} R (R ⧸ φ.ker))
    have := ih M' x' hx' (freeResolution.{u, v} R M')
    have := tor_quotient N h φ.ker (freeResolution.{u, u} R (R ⧸ φ.ker))
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨y, rfl⟩ := (h₀ 1 z).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

/-! ### Step 4: all modules -/

/-- (c) implies (a). -/
theorem preserves_of_ideal (h : IdealTest R N) : PreservesInjective.{u, v} (R := R) N := by
  intro A B _ _ _ _ f hf
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  -- `A'` is generated by the finitely many elements of `A` in `z`.
  obtain ⟨A', fgA, y, rfl⟩ := Submodule.exists_fg_le_eq_rTensor_subtype z
  -- The reason why the image is zero involves only finitely many elements of `B`.
  let t := (f.submoduleMap A').rTensor N y
  have ht : (A'.map f).subtype.rTensor N t = 0 := by
    rw [← hz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp]
    rfl
  obtain ⟨B', le, fgB, hB⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero (fgA.map f) ht
  -- `A' → B'` is injective, and `B'/A'` has finitely many generators.
  let g : A' →ₗ[R] B' := Submodule.inclusion le ∘ₗ f.submoduleMap A'
  have hg : Injective g := fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab))
  have : Module.Finite R B' := Module.Finite.iff_fg.mpr fgB
  obtain ⟨r, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := B' ⧸ g.range)
  have inj := injective_of_tor N hg (tor_generated.{u, v} N h r _ x hx _)
  have : y = 0 := (injective_iff_map_eq_zero _).mp inj y (by
    rw [LinearMap.rTensor_comp]; exact hB)
  rw [this, map_zero]

/-- `mod.homological.flat.proof`. The following are equivalent: `- ⊗ N` preserves injective maps;
`Tor_1(M,N) = 0` for all `M`; the map `I ⊗ N → N` is injective for each finitely generated ideal. -/
theorem certificate (R : Type u) [CommRing R] (N : Type w) [AddCommGroup N] [Module R N] :
    (PreservesInjective.{u, v} (R := R) N ↔ TorOneVanishes.{u, v} (R := R) N) ∧
    (TorOneVanishes.{u, v} (R := R) N ↔ IdealTest R N) :=
  ⟨⟨tor_of_preserves N, preserves_of_tor N⟩,
    ⟨ideal_of_tor.{u, v} N, fun h => tor_of_preserves N (preserves_of_ideal N h)⟩⟩

end Arche.Lessons.Homological.Flat
