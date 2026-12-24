import Arche.Lessons.ModularRepresentations.ProjectiveHead

/-! Dimensions of spaces of maps, and chains of submodules with simple quotients. Auxiliary to
Projective.lean. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveMaps

open Module Shared ProjectiveHead
noncomputable section
universe u v

/-! ### Spaces of maps -/
section Maps
variable (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
  {P P' M M' X Y Z S T : Type*}
  [AddCommGroup P] [Module A P] [Module K P] [IsScalarTower K A P]
  [AddCommGroup P'] [Module A P'] [Module K P'] [IsScalarTower K A P']
  [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  [AddCommGroup M'] [Module A M'] [Module K M'] [IsScalarTower K A M']
  [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
  [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]
  [AddCommGroup Z] [Module A Z] [Module K Z] [IsScalarTower K A Z]
  [AddCommGroup S] [Module A S] [Module K S] [IsScalarTower K A S]
  [AddCommGroup T] [Module A T] [Module K T] [IsScalarTower K A T]

/-- `dim Hom_A(P, M)`. -/
abbrev homDim (A P M : Type*) [Ring A] [Algebra K A] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] : ℕ := finrank K (P →ₗ[A] M)

/-- Composition as a `K`-linear map. -/
def post (P : Type*) [AddCommGroup P] [Module A P] (f : M →ₗ[A] M') :
    (P →ₗ[A] M) →ₗ[K] (P →ₗ[A] M') where
  toFun g := f ∘ₗ g
  map_add' g h := LinearMap.comp_add _ _ _
  map_smul' c g := by
    ext x
    change f (c • g x) = c • f (g x)
    rw [← algebraMap_smul A c, map_smul, algebraMap_smul]

/-- Composition as a `K`-linear map. -/
def pre (M : Type*) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    (f : P →ₗ[A] P') : (P' →ₗ[A] M) →ₗ[K] (P →ₗ[A] M) where
  toFun g := g ∘ₗ f
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := rfl

instance homFinite [FiniteDimensional K P] [FiniteDimensional K M] :
    FiniteDimensional K (P →ₗ[A] M) :=
  Module.Finite.of_injective (LinearMap.restrictScalarsₗ K A P M K)
    (LinearMap.restrictScalars_injective K)

omit [Module K P] [IsScalarTower K A P] [Module K P'] [IsScalarTower K A P'] in
theorem homDim_congr (e : P ≃ₗ[A] P') (f : M ≃ₗ[A] M') : homDim K A P M = homDim K A P' M' := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
    (post K P' f.toLinearMap ∘ₗ pre K M e.symm.toLinearMap)
    (post K P f.symm.toLinearMap ∘ₗ pre K M' e.toLinearMap) ?_ ?_)
  · ext g x; simp [post, pre]
  · ext g x; simp [post, pre]

theorem finite_of_simple [Module.Finite K A] [IsSimpleModule A S] : FiniteDimensional K S :=
  Module.Finite.trans A S

/-- `Hom(S, T)` for simple modules has the dimension `1` if they are isomorphic, and `0`
otherwise. -/
theorem homDim_simple [IsAlgClosed K] [Module.Finite K A] [IsSimpleModule A S]
    [IsSimpleModule A T] [Decidable (Nonempty (T ≃ₗ[A] S))] :
    homDim K A S T = if Nonempty (T ≃ₗ[A] S) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e⟩ := h
    rw [homDim_congr K (LinearEquiv.refl A S) e]
    have := finite_of_simple K (A := A) (S := S)
    have := IsSimpleModule.nontrivial A S
    refine (finrank_eq_one_iff_of_ne_zero' (LinearMap.id : S →ₗ[A] S) ?_).mpr fun f => ?_
    · intro h
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      exact hx (LinearMap.congr_fun h x)
    · obtain ⟨c, hc⟩ := NoncommutativeRings.Schur.scalar (R := A) K f
      exact ⟨c, LinearMap.ext fun x => (hc x).symm⟩
  · have : Subsingleton (S →ₗ[A] T) := subsingleton_of_forall_eq 0 fun f =>
      (NoncommutativeRings.Schur.iso f).resolve_right fun ⟨e, _⟩ => h ⟨e.symm⟩
    exact finrank_zero_of_subsingleton

omit [Module K P] [IsScalarTower K A P] [Module K S] [IsScalarTower K A S] in
/-- Step 4: every map from `P` to a simple module is `0` on `JP`. -/
theorem homDim_head [IsSimpleModule A T] {q : P →ₗ[A] S} (hq : IsHead q) :
    homDim K A P T = homDim K A S T := by
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective (pre K T q) ⟨?_, ?_⟩)).symm
  · intro f g h
    ext s
    obtain ⟨x, rfl⟩ := hq.surj s
    exact LinearMap.congr_fun h x
  · intro f
    have hf : LinearMap.ker q ≤ LinearMap.ker f := by
      rw [hq.ker]
      refine Submodule.smul_le.mpr fun a ha x _ => ?_
      rw [LinearMap.mem_ker, map_smul]
      exact killed ha _
    refine ⟨(LinearMap.ker q).liftQ f hf ∘ₗ
      (q.quotKerEquivOfSurjective hq.surj).symm.toLinearMap, ?_⟩
    ext x
    have : (q.quotKerEquivOfSurjective hq.surj).symm (q x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    change (LinearMap.ker q).liftQ f hf ((q.quotKerEquivOfSurjective hq.surj).symm (q x)) = _
    rw [this]; rfl

/-- Step 4: maps from a projective module to a quotient lift, so dimensions add. -/
theorem homDim_exact [Module.Projective A P] [FiniteDimensional K P] [FiniteDimensional K Y]
    {f : X →ₗ[A] Y} {g : Y →ₗ[A] Z} (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : LinearMap.range f = LinearMap.ker g) :
    homDim K A P Y = homDim K A P X + homDim K A P Z := by
  have r := LinearMap.finrank_range_add_finrank_ker (post K P g)
  have top : LinearMap.range (post K P g) = ⊤ := LinearMap.range_eq_top.mpr fun u =>
    Module.projective_lifting_property g u hg
  have ker : LinearMap.ker (post K P g) = LinearMap.range (post K P f) := by
    ext u
    constructor
    · intro hu
      have hu (x : P) : g (u x) = 0 := LinearMap.congr_fun hu x
      have hu (x : P) : u x ∈ LinearMap.range f := by rw [h]; exact hu x
      refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ u.codRestrict _ hu, ?_⟩
      ext x
      exact congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply ⟨u x, hu x⟩)
    · rintro ⟨u, rfl⟩
      ext x
      have : f (u x) ∈ LinearMap.ker g := by rw [← h]; exact ⟨u x, rfl⟩
      exact this
  have inj : Function.Injective (post K P f) := fun u v e =>
    LinearMap.ext fun x => hf (LinearMap.congr_fun e x)
  rw [top, finrank_top, ker, LinearMap.finrank_range_of_inj inj] at r
  rw [homDim, homDim, homDim, ← r, add_comm]

/-- Maps from a direct sum. -/
theorem homDim_pi [FiniteDimensional K T] {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module K (P i)]
    [∀ i, IsScalarTower K A (P i)] [∀ i, FiniteDimensional K (P i)] (m : ι → ℕ) :
    homDim K A (∀ i, Fin (m i) → P i) T = ∑ i, m i * homDim K A (P i) T := by
  classical
  rw [homDim, ← (LinearMap.lsum A (fun i => Fin (m i) → P i) K (M := T)).finrank_eq,
    finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (LinearMap.lsum A (fun _ : Fin (m i) => P i) K (M := T)).finrank_eq, finrank_pi_fintype]
  simp

end Maps

/-! ### Chains of submodules with simple quotients -/
section Chains
variable {A : Type*} [Ring A] {M : Type*} [AddCommGroup M] [Module A M]

/-- The quotient `M_{j+1}/M_j`. -/
abbrev Factor {l : ℕ} (F : Fin (l + 1) → Submodule A M) (j : Fin l) :=
  F j.succ ⧸ (F j.castSucc).submoduleOf (F j.succ)

/-- Submodules `0 = M₀ ⊂ M₁ ⊂ ⋯ ⊂ M_l = M` such that all `M_{j+1}/M_j` are simple. -/
structure IsChain {l : ℕ} (F : Fin (l + 1) → Submodule A M) : Prop where
  zero : F 0 = ⊥
  last : F (Fin.last l) = ⊤
  le : ∀ j : Fin l, F j.castSucc ≤ F j.succ
  simple : ∀ j : Fin l, IsSimpleModule A (Factor F j)

/-- The number of the quotients that are isomorphic to `S`. -/
def occurs {l : ℕ} (F : Fin (l + 1) → Submodule A M) (S : Type*) [AddCommGroup S] [Module A S] :
    ℕ := Nat.card {j : Fin l // Nonempty (Factor F j ≃ₗ[A] S)}

instance submoduleFinite (K : Type*) [Field K] [Algebra K A] [Module K M] [IsScalarTower K A M]
    [FiniteDimensional K M] (N : Submodule A M) : FiniteDimensional K N :=
  inferInstanceAs (FiniteDimensional K (N.restrictScalars K))

/-- Step 4: add over the quotients. -/
theorem homDim_chain (K : Type*) [Field K] [IsAlgClosed K] [Algebra K A] [Module.Finite K A]
    [Module K M] [IsScalarTower K A M] [FiniteDimensional K M]
    {P S : Type*} [AddCommGroup P] [Module A P] [Module K P] [IsScalarTower K A P]
    [FiniteDimensional K P] [Module.Projective A P]
    [AddCommGroup S] [Module A S] [Module K S] [IsScalarTower K A S] [IsSimpleModule A S]
    {q : P →ₗ[A] S} (hq : IsHead q) {l : ℕ} {F : Fin (l + 1) → Submodule A M} (hF : IsChain F) :
    occurs F S = homDim K A P M := by
  classical
  have step (j : Fin l) : homDim K A P (F j.succ) = homDim K A P (F j.castSucc) +
      if Nonempty (Factor F j ≃ₗ[A] S) then 1 else 0 := by
    have := hF.simple j
    rw [← homDim_simple K, ← homDim_head K hq]
    refine homDim_exact K (f := Submodule.inclusion (hF.le j)) (g := Submodule.mkQ _)
      (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _) ?_
    rw [Submodule.range_inclusion, Submodule.ker_mkQ]; rfl
  have total (k : ℕ) (hk : k ≤ l) : homDim K A P (F ⟨k, by omega⟩) =
      ∑ j : Fin l, if (j : ℕ) < k then (if Nonempty (Factor F j ≃ₗ[A] S) then 1 else 0) else 0 := by
    induction k with
    | zero =>
      have : F ⟨0, by omega⟩ = ⊥ := hF.zero
      rw [this]
      have : Subsingleton (P →ₗ[A] (⊥ : Submodule A M)) :=
        ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
      simpa using finrank_zero_of_subsingleton
    | succ k ih =>
      have e := step ⟨k, hk⟩
      have h := ih (by omega)
      refine e.trans ?_
      rw [show homDim K A P (F (Fin.castSucc ⟨k, hk⟩)) = _ from h,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin l)),
        ← Finset.add_sum_erase (a := (⟨k, hk⟩ : Fin l)) _ _ (Finset.mem_univ _)]
      simp only [lt_irrefl, ite_false, zero_add, Nat.lt_succ_self, ite_true]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have : (j : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp only [show (j : ℕ) < k + 1 ↔ (j : ℕ) < k by omega]
  have := total l le_rfl
  rw [show F ⟨l, by omega⟩ = ⊤ from hF.last] at this
  rw [homDim_congr K (LinearEquiv.refl A P) (Submodule.topEquiv (R := A) (M := M))] at this
  rw [this, occurs, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp

end Chains

end
end Arche.Lessons.ModularRepresentations.ProjectiveMaps
