import Arche.Lessons.GroupProofs.ExtensionsCharacters1.Shared

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterProperties
open Module Representation Finset

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- Property 2: `ρ(hgh⁻¹) = ρ(h)ρ(g)ρ(h)⁻¹` has the trace of `ρ(g)`. -/
lemma class_function (g h : G) : ρ.character (h * g * h⁻¹) = ρ.character g := by
  unfold character
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Property 3: an isomorphism `T` carries `ρ(g)` to `Tρ(g)T⁻¹ = σ(g)`. -/
lemma iso {W : Type*} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (T : ρ.Equiv σ) : ρ.character = σ.character := by
  funext g
  have h : σ g = T.toLinearEquiv.conj (ρ g) := by
    ext w
    have := IntertwiningMap.isIntertwining _ _ T.toIntertwiningMap g (T.symm w)
    rw [LinearEquiv.conj_apply_apply]
    refine Eq.trans ?_ this.symm
    exact congrArg (σ g) (T.apply_symm_apply w).symm
  rw [character, character, h, LinearMap.trace_conj']

/-- Property 4 for invariant subspaces: `ρ(g)` is block diagonal in a basis collected from the `U i`. -/
lemma internal_sum [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Subrepresentation ρ) (h : DirectSum.IsInternal fun i => (U i).toSubmodule) (g : G) :
    ρ.character g = ∑ i, (U i).toRepresentation.character g :=
  LinearMap.trace_eq_sum_trace_restrict h fun i => (U i).apply_mem_toSubmodule g

/-- Property 4 for `V ⊕ W`: the subspaces `V ⊕ 0` and `0 ⊕ W` are invariant, isomorphic to `V` and `W`,
and `V ⊕ W` is their direct sum. -/
lemma prod_sum [FiniteDimensional ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g := by
  let i := IntertwiningMap.inl ℂ ρ σ
  let j := IntertwiningMap.inr ℂ ρ σ
  let U : Bool → Subrepresentation (ρ.prod σ) := fun b => if b then i.range else j.range
  have hU : DirectSum.IsInternal fun b => (U b).toSubmodule := by
    rw [DirectSum.isInternal_submodule_iff_isCompl _ (i := true) (j := false) (by simp)
      (by ext b; cases b <;> simp)]
    exact LinearMap.isCompl_range_inl_inr
  let e : ρ.Equiv (U true).toRepresentation :=
    .mk (LinearEquiv.ofInjective i.toLinearMap (LinearMap.inl_injective (R := ℂ) (M₂ := W)))
      fun g => LinearMap.ext fun v => Subtype.ext (by exact IntertwiningMap.isIntertwining _ _ i g v)
  let f : σ.Equiv (U false).toRepresentation :=
    .mk (LinearEquiv.ofInjective j.toLinearMap (LinearMap.inr_injective (R := ℂ) (M := V)))
      fun g => LinearMap.ext fun v => Subtype.ext (by exact IntertwiningMap.isIntertwining _ _ j g v)
  rw [internal_sum _ U hU g, Fintype.sum_bool, iso e, iso f]

/-- Property 5: on a line `ρ(g)` is multiplication by its trace. -/
lemma line (h : finrank ℂ V = 1) (g : G) : ρ g = ρ.character g • LinearMap.id := by
  have : FiniteDimensional ℂ V := .of_finrank_pos (h ▸ one_pos)
  let b := finBasisOfFinrankEq ℂ V h
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ρ g = c • LinearMap.id := by
    refine ⟨b.repr (ρ g (b 0)) 0, b.ext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    simpa using (b.sum_repr (ρ g (b 0))).symm
  have : ρ.character g = c := by
    rw [character, hc, map_smul, LinearMap.trace_id, h]; simp
  rw [this, hc]

/-- Certifies `grp.extensions.character.proof-trace-is-unchanged-by-conjugation`: the five properties of
characters. The group may be infinite; the spaces are finite-dimensional. -/
theorem five_properties [FiniteDimensional ℂ V] :
    (ρ.character 1 = finrank ℂ V ∧ (ρ.character 1 = 0 ↔ Subsingleton V)) ∧
    (∀ g h, ρ.character (h * g * h⁻¹) = ρ.character g) ∧
    (∀ {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W),
      Nonempty (ρ.Equiv σ) → ρ.character = σ.character) ∧
    ((∀ {k : ℕ} (U : Fin k → Subrepresentation ρ),
        DirectSum.IsInternal (fun i => (U i).toSubmodule) →
        ρ.character = ∑ i, (U i).toRepresentation.character) ∧
      ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (σ : Representation ℂ G W), (ρ.prod σ).character = ρ.character + σ.character) ∧
    (finrank ℂ V = 1 → (∀ g, ρ g = ρ.character g • LinearMap.id) ∧
      ∃ χ : G →* ℂˣ, ∀ g, (χ g : ℂ) = ρ.character g) := by
  have one : ρ.character 1 = finrank ℂ V := by
    rw [character, map_one]
    rw [Shared.trace_diagonal (finBasis ℂ V) (1 : V →ₗ[ℂ] V) (fun _ => 1) fun i => by simp]
    simp
  refine ⟨⟨one, ?_⟩, class_function ρ, fun σ ⟨T⟩ => iso T, ⟨fun U h => ?_, fun σ => ?_⟩,
    fun h => ⟨line ρ h, ?_⟩⟩
  · rw [one, Nat.cast_eq_zero, finrank_zero_iff]
  · funext g
    rw [internal_sum ρ U h, Finset.sum_apply]
  · funext g
    exact prod_sum ρ σ g
  · have mul (g h' : G) : ρ.character (g * h') = ρ.character g * ρ.character h' := by
      have : Nontrivial V := nontrivial_of_finrank_pos (h ▸ one_pos)
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      apply smul_left_injective ℂ hv
      have e := LinearMap.congr_fun (map_mul ρ g h') v
      rw [line ρ h (g * h'), line ρ h g, line ρ h h'] at e
      simpa [smul_smul, mul_comm] using e
    let χ : G →* ℂ := { toFun := ρ.character, map_one' := by rw [one, h]; simp, map_mul' := mul }
    exact ⟨χ.toHomUnits, fun g => rfl⟩

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterProperties
