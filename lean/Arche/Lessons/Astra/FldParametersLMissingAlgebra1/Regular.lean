import Mathlib

namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Regular
open Equiv

variable {G : Type*} [Group G] {k : ℕ}

/-- Inversion compensates for composition of permutations from right to left. -/
def rho (G : Type*) [Group G] : G →* Perm G where
  toFun g := ⟨(· * g⁻¹), (· * g), fun x => inv_mul_cancel_right x g,
    fun x => mul_inv_cancel_right x g⟩
  map_one' := Equiv.ext fun x => by change x * (1 : G)⁻¹ = x; simp
  map_mul' g h := Equiv.ext fun x => by
    change x * (g * h)⁻¹ = x * h⁻¹ * g⁻¹
    simp [mul_assoc]

theorem faithful (G : Type*) [Group G] : Function.Injective (rho G) := by
  intro g h he
  have e : (1 : G) * g⁻¹ = 1 * h⁻¹ := congrArg (fun p : Perm G => p 1) he
  simpa using e

def right (g : G) := rho G g⁻¹

@[simp] theorem right_apply (g x : G) : right g x = x * g := by
  change x * (g⁻¹)⁻¹ = _
  rw [inv_inv]

def completeTuple (a : Fin k → G) : Fin (k + 1) → G :=
  Fin.snoc a (List.ofFn a).prod⁻¹

@[simp] theorem initial (a : Fin k → G) (i : Fin k) :
    completeTuple a i.castSucc = a i := by simp [completeTuple]

theorem product (a : Fin k → G) : (List.ofFn (completeTuple a)).prod = 1 := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp [completeTuple]

theorem generators (a : Fin k → G) :
    Subgroup.closure (Set.range (completeTuple a)) = Subgroup.closure (Set.range a) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | cast i => rw [initial]; exact Subgroup.subset_closure ⟨i,rfl⟩
    | last =>
      simp only [completeTuple, Fin.snoc_last]
      apply Subgroup.inv_mem
      apply Subgroup.list_prod_mem
      exact fun _ h => Subgroup.subset_closure (List.mem_ofFn.mp h)
  · apply Subgroup.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, initial a i⟩

def perms (a : Fin k → G) := completeTuple (right ∘ a)

theorem generate (a : Fin k → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    Subgroup.closure (Set.range (perms a)) = (rho G).range := by
  unfold perms
  rw [generators]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨(a i)⁻¹,rfl⟩
  · rw [← Subgroup.map_top, ← ha, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    change rho G (a i) ∈ Subgroup.closure (Set.range (right ∘ a))
    have hi : right (a i) ∈ Subgroup.closure (Set.range (right ∘ a)) :=
      Subgroup.subset_closure ⟨i,rfl⟩
    simpa [right] using Subgroup.inv_mem _ hi

theorem admissible (a : Fin k → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    (List.ofFn (perms a)).prod = 1 ∧
    (∀ i : Fin k, ∀ x, perms a i.castSucc x = x * a i) ∧
    ∀ x y : G, ∃ p ∈ Subgroup.closure (Set.range (perms a)), p x = y := by
  refine ⟨product _, fun i x => by simp [perms], fun x y => ?_⟩
  rw [generate a ha]
  exact ⟨right (x⁻¹ * y), ⟨_,rfl⟩, by simp⟩

variable {Γ : Type*} [Group Γ]

def fixer (π : Γ →* Perm G) : Subgroup Γ :=
  (MulAction.stabilizer (Perm G) (1 : G)).comap π

theorem regular (a : Fin k → G) (ha : Subgroup.closure (Set.range a) = ⊤)
    (loops : Fin (k+1) → Γ) (hl : Subgroup.closure (Set.range loops) = ⊤)
    (π : Γ →* Perm G) (acts : ∀ i, π (loops i) = perms a i) :
    π.range = (rho G).range ∧ fixer π = π.ker ∧
    ∃ _ : (fixer π).Normal, Nonempty (Γ ⧸ fixer π ≃* G) := by
  have eq : π.range = (rho G).range := by
    rw [← Subgroup.map_top, ← hl, MonoidHom.map_closure, ← Set.range_comp,
      show π ∘ loops = perms a from funext acts, generate a ha]
  have hk : fixer π = π.ker := by
    ext x
    change π x 1 = 1 ↔ π x = 1
    refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    obtain ⟨g,hg⟩ := (show π x ∈ (rho G).range by rw [← eq]; exact ⟨x,rfl⟩)
    rw [← hg] at h ⊢
    change (1 : G) * g⁻¹ = 1 at h
    simp at h
    rw [h,map_one]
  have hn : (fixer π).Normal := hk.symm ▸ π.normal_ker
  exact ⟨eq, hk, hn, ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
    ((QuotientGroup.quotientKerEquivRange π).trans
      ((MulEquiv.subgroupCongr eq).trans (MonoidHom.ofInjective (faithful G)).symm))⟩⟩

theorem zero (a : Fin 0 → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    Subsingleton G ∧ IsCoveringMap (id : ℂ → ℂ) ∧
    IsGalois (RatFunc ℂ) (RatFunc ℂ) ∧ Module.finrank (RatFunc ℂ) (RatFunc ℂ) = 1 ∧
    Nonempty ((RatFunc ℂ ≃ₐ[RatFunc ℂ] RatFunc ℂ) ≃* G) := by
  rw [Set.range_eq_empty, Subgroup.closure_empty] at ha
  have h (g : G) : g = 1 := Subgroup.mem_bot.mp (ha.symm ▸ Subgroup.mem_top g)
  have : Subsingleton G := ⟨fun x y => (h x).trans (h y).symm⟩
  let uniqueG : Unique G := ⟨⟨1⟩,h⟩
  let uniqueGal : Unique (RatFunc ℂ ≃ₐ[RatFunc ℂ] RatFunc ℂ) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨inferInstance, ?_, inferInstance, Module.finrank_self _, ⟨MulEquiv.ofUnique⟩⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (Homeomorph.refl ℂ).isClosedMap
  · exact fun x _ => Set.finite_singleton x
  · exact fun x _ => ⟨(Homeomorph.refl ℂ).toOpenPartialHomeomorph, Set.mem_univ _, rfl⟩

/-- The representation on free generators and on the inverse product. -/
theorem freeAction (a : Fin k → G) (ha : Subgroup.closure (Set.range a) = ⊤) :
    ∃ π : FreeGroup (Fin k) →* Perm G,
      (∀ i, π (completeTuple FreeGroup.of i) = perms a i) ∧
      π.range = (rho G).range ∧ fixer π = π.ker ∧
      ∃ _ : (fixer π).Normal, Nonempty (FreeGroup (Fin k) ⧸ fixer π ≃* G) := by
  let π := FreeGroup.lift (right ∘ a)
  have acts (i : Fin (k+1)) : π (completeTuple FreeGroup.of i) = perms a i := by
    induction i using Fin.lastCases with
    | cast i => simp [π,perms]
    | last =>
      simp only [perms,completeTuple, Fin.snoc_last,map_inv,map_list_prod,List.map_ofFn]
      have he : π ∘ FreeGroup.of = right ∘ a := funext fun _ => FreeGroup.lift_apply_of
      rw [he]
  exact ⟨π, acts, regular a ha (completeTuple FreeGroup.of)
    (by rw [generators, FreeGroup.closure_range_of]) π acts⟩

theorem finiteGenerators (G : Type*) [Group G] [Finite G] :
    ∃ a : Fin (Nat.card G) → G, Subgroup.closure (Set.range a) = ⊤ := by
  let e := (Finite.equivFin G).symm
  exact ⟨e, by rw [e.surjective.range_eq, Subgroup.closure_univ]⟩

end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Regular
