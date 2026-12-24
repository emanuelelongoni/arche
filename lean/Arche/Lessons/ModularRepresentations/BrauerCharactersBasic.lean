import Arche.Lessons.ModularRepresentations.BrauerCharactersLift
import Arche.Lessons.ModularRepresentations.ProjectiveBlocks
import Arche.Lessons.ModularRepresentations.ProjectiveMaps
import Arche.Lessons.ModularRepresentations.Simple
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-! Brauer characters: the action of the group, sums over composition factors, and the independence of
the traces of the simple modules. Auxiliary to BrauerCharacters.lean. -/

namespace Arche.Lessons.ModularRepresentations.BrauerCharactersBasic

open Module Shared IsLocalRing MonoidAlgebra BrauerCharactersLift ProjectiveMaps
noncomputable section
set_option linter.unusedSectionVars false

/-! ### The action of the group -/
section Action
variable (K : Type*) [CommRing K] {G : Type*} [Group G] (M : Type*) [AddCommGroup M] [Module K M]
  [Module K[G] M] [IsScalarTower K K[G] M] {N : Type*} [AddCommGroup N] [Module K N]
  [Module K[G] N] [IsScalarTower K K[G] N]

/-- The action of `g` on a `K[G]`-module as a `K`-linear map. -/
def act (g : G) : Module.End K M := Algebra.lsmul K K M (single g (1 : K))

theorem act_apply (g : G) (m : M) : act K M g m = single g (1 : K) • m := rfl

theorem act_mul (g h : G) : act K M (g * h) = act K M g * act K M h := by
  rw [act, act, act, ← map_mul, single_mul_single, one_mul]

theorem act_one : act K M (1 : G) = 1 := map_one (Algebra.lsmul K K M)

/-- The representation of `G` on a `K[G]`-module. -/
def rep : Representation K G M where
  toFun := act K M
  map_one' := act_one K M
  map_mul' := act_mul K M

theorem act_pow {g : G} {m : ℕ} (h : g ^ m = 1) : act K M g ^ m = 1 :=
  ((rep K M).map_pow g m).symm.trans (by rw [h]; exact act_one K M)

variable {K M} in
theorem act_asModule (ρ : Representation K G M) (g : G) : act K ρ.asModule g = ρ g :=
  LinearMap.ext fun m => by
    rw [act_apply, ρ.single_smul, one_smul]; rfl

variable {M} in
/-- An isomorphism carries one action into the other. -/
theorem act_conj (e : M ≃ₗ[K[G]] N) (g : G) :
    (e.restrictScalars K).conj (act K M g) = act K N g := by
  ext x
  change e (single g (1 : K) • e.symm x) = single g (1 : K) • x
  rw [map_smul, e.apply_symm_apply]

/-- The tensor product over `K`, with `g(m ⊗ m') = gm ⊗ gm'`. -/
abbrev Tens (N : Type*) [AddCommGroup N] [Module K N] [Module K[G] N] [IsScalarTower K K[G] N] :=
  ((rep K (G := G) M).tprod (rep K N)).asModule

/-- The product of a `p`-regular element and an element whose order is a power of `p`. -/
theorem exists_decomp (p : ℕ) [Fact p.Prime] [Finite G] (g : G) : ∃ s u : G, g = u * s ∧
    Commute u s ∧ ¬ p ∣ orderOf s ∧ ∃ n, u ^ p ^ n = 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' p hp.ne_one
  have cop : Nat.Coprime (p ^ n) m :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
  obtain ⟨t, t0, t1⟩ := Nat.chineseRemainder cop 0 1
  refine ⟨g ^ t, g * (g ^ t)⁻¹, by group, ?_, ?_, n, ?_⟩
  · exact ((Commute.refl g).pow_right t).mul_left ((Commute.refl (g ^ t)).inv_left)
  · have : (g ^ t) ^ m = 1 := by
      rw [← pow_mul]
      refine orderOf_dvd_iff_pow_eq_one.mp ?_
      rw [e]
      exact Nat.mul_dvd_mul_right ((Nat.modEq_zero_iff_dvd).mp t0) m
    exact fun h => hm (h.trans (orderOf_dvd_of_pow_eq_one this))
  · rw [((Commute.refl g).pow_right t).inv_right.mul_pow, inv_pow, ← pow_mul, mul_inv_eq_one,
      pow_eq_pow_iff_modEq, e]
    refine ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨?_, ?_⟩).symm
    · exact ((Nat.modEq_zero_iff_dvd).mpr (Dvd.intro_left _ rfl)).trans
        ((Nat.modEq_zero_iff_dvd).mpr dvd_rfl).symm
    · simpa using t1.mul_right (p ^ n)

end Action

/-! ### Chains -/
section Chains

theorem telescope {R : Type*} [AddCommMonoid R] {l : ℕ} (a : Fin (l + 1) → R) (b : Fin l → R)
    (h0 : a 0 = 0) (h : ∀ j : Fin l, a j.succ = a j.castSucc + b j) : a (Fin.last l) = ∑ j, b j := by
  induction l with
  | zero => simpa using h0
  | succ l ih =>
    rw [Fin.sum_univ_castSucc, ← ih (fun j => a j.castSucc) (fun j => b j.castSucc) h0
      fun j => h j.castSucc]
    exact h (Fin.last l)

/-- Every module of finite length has a chain of submodules with simple quotients. -/
theorem exists_chain {A : Type*} [Ring A] (M : Type*) [AddCommGroup M] [Module A M]
    [IsNoetherian A M] [IsArtinian A M] :
    ∃ (l : ℕ) (F : Fin (l + 1) → Submodule A M), IsChain F := by
  obtain ⟨s, h0, h1⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A M
  have cov (j : Fin s.length) : s.toFun j.castSucc ⋖ s.toFun j.succ := s.step j
  exact ⟨s.length, s.toFun, h0, h1, fun j => (cov j).le,
    fun j => (covBy_iff_quot_is_simple (cov j).le).mp (cov j)⟩

end Chains

/-! ### Brauer characters -/
section Characters
variable (p : ℕ) [Fact p.Prime] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [CharP K p] (res : O →+* K)
  {G : Type*} [Group G]
  (M : Type*) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
  [FiniteDimensional K M]
  (N : Type*) [AddCommGroup N] [Module K N] [Module K[G] N] [IsScalarTower K K[G] N]
  [FiniteDimensional K N]

/-- The Brauer character `φ_M(g) = [λ₁] + ⋯ + [λ_n]`. It is used for `p`-regular `g` only. -/
def phi (g : G) : O := br p res (act K M g)

omit [Fact p.Prime] [IsDomain O] [IsDiscreteValuationRing O] [CharP K p]
  [IsAdicComplete (maximalIdeal O) O] [FiniteDimensional K M] [FiniteDimensional K N] in
variable {M N} in
theorem phi_congr [FiniteDimensional K M] [FiniteDimensional K N] (e : M ≃ₗ[K[G]] N) (g : G) :
    phi p res M g = phi p res N g := by
  rw [phi, phi, br, br, ← act_conj K e, LinearEquiv.charpoly_conj]

/-- (a) Conjugate elements have the same eigenvalues. -/
theorem phi_conj {g h : G} (hgh : IsConj g h) : phi p res M g = phi p res M h := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hgh
  let e : M ≃ₗ[K] M := LinearEquiv.ofLinearMap (act K M c) (act K M c⁻¹)
    (by change act K M c * act K M c⁻¹ = 1; rw [← act_mul, mul_inv_cancel, act_one])
    (by change act K M c⁻¹ * act K M c = 1; rw [← act_mul, inv_mul_cancel, act_one])
  have : e.conj (act K M g) = act K M (c * g * c⁻¹) := by
    rw [act_mul, act_mul]; rfl
  rw [phi, phi, br, br, ← this, LinearEquiv.charpoly_conj]

/-- (a) The eigenvalues on `M` are those on a submodule together with those on the quotient. -/
theorem phi_add (U : Submodule K[G] M) (g : G) :
    phi p res M g = phi p res U g + phi p res (M ⧸ U) g := by
  have h : (act K M g).charpoly = (act K U g).charpoly * (act K (M ⧸ U) g).charpoly :=
    Submodule.charpoly_lsmul_eq_mul_quotient U _
  have h0 : (act K U g).charpoly * (act K (M ⧸ U) g).charpoly ≠ 0 :=
    mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero
  rw [phi, phi, phi, br, br, br, h, Polynomial.roots_mul h0, Multiset.map_add, Multiset.sum_add]

variable {res} (hres : Function.Surjective res) [IsAlgClosed K]
include hres

/-- (a) Tensor products. -/
theorem phi_tensor {g : G} (hg : ¬ p ∣ orderOf g) :
    phi p res (Tens K M N (G := G)) g = phi p res M g * phi p res N g := by
  rw [phi, act_asModule]
  exact br_tensor p hres hg (act_pow K M (pow_orderOf_eq_one g)) (act_pow K N (pow_orderOf_eq_one g))

/-- Step 2: the residue of `φ_M(g)` is the trace of `g`. -/
theorem res_phi {g : G} (hg : ¬ p ∣ orderOf g) :
    res (phi p res M g) = LinearMap.trace K M (act K M g) :=
  res_br p hres hg (act_pow K M (pow_orderOf_eq_one g))

/-- (a) along a chain. -/
theorem phi_chain {l : ℕ} {F : Fin (l + 1) → Submodule K[G] M} (hF : IsChain F) (g : G) :
    phi p res M g = ∑ j, phi p res (Factor F j) g := by
  rw [← telescope (fun k => phi p res (F k) g) _ ?_ fun j => ?_]
  · rw [hF.last]
    exact (phi_congr p res Submodule.topEquiv g).symm
  · change phi p res (F 0) g = 0
    rw [hF.zero, phi, br_basis p (finBasis K (⊥ : Submodule K[G] M)) (μ := fun _ => 0)
      fun i => Subsingleton.elim _ _]
    have : finrank K (⊥ : Submodule K[G] M) = 0 := finrank_zero_of_subsingleton
    have : IsEmpty (Fin (finrank K (⊥ : Submodule K[G] M))) := by rw [this]; infer_instance
    simp
  · change phi p res (F j.succ) g = phi p res (F j.castSucc) g + _
    rw [phi_add p res (F j.succ) ((F j.castSucc).submoduleOf (F j.succ)),
      phi_congr p res (Submodule.submoduleOfEquivOfLe (hF.le j))]

variable [Finite G] {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, AddCommGroup (S i)]
  [∀ i, Module K[G] (S i)] [∀ i, Module K (S i)] [∀ i, IsScalarTower K K[G] (S i)]
  [∀ i, FiniteDimensional K (S i)] (hS : IsSimpleList K[G] S)
include hS

/-- `φ_M = ∑ m_i φ_{S_i}`, where `m_i` is the number of times that `S_i` occurs. -/
theorem phi_occurs {l : ℕ} {F : Fin (l + 1) → Submodule K[G] M} (hF : IsChain F) (g : G) :
    phi p res M g = ∑ i, (occurs F (S i) : O) * phi p res (S i) g := by
  classical
  have one (j : Fin l) : phi p res (Factor F j) g =
      ∑ i, if Nonempty (Factor F j ≃ₗ[K[G]] S i) then phi p res (S i) g else 0 := by
    have := hF.simple j
    obtain ⟨i, ⟨e⟩⟩ := hS.complete (Factor F j)
    rw [Finset.sum_eq_single i, ite_eq_left ⟨e.symm⟩, phi_congr p res e.symm]
    · intro i' _ hi
      exact ite_eq_right fun ⟨e'⟩ => hi (hS.distinct _ _ ⟨e.trans e'⟩).symm
    · simp
  rw [phi_chain p M hres hF, Finset.sum_congr rfl fun j _ => one j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [occurs, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

omit hres [IsAdicComplete (maximalIdeal O) O] [IsDiscreteValuationRing O] [IsDomain O]
  [CommRing O] in
/-- Step 3: the traces of the simple modules at the `p`-regular elements are linearly independent. -/
theorem traces_independent (a : ι → K)
    (h : ∀ g : G, ¬ p ∣ orderOf g → ∑ i, a i * LinearMap.trace K (S i) (act K (S i) g) = 0) :
    a = 0 := by
  classical
  have := Fintype.ofFinite G
  -- the relation holds for all elements of `G`
  have all (g : G) : ∑ i, a i * LinearMap.trace K (S i) (act K (S i) g) = 0 := by
    obtain ⟨s, u, e, comm, hs, n, hu⟩ := exists_decomp p g
    rw [← h s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← sub_eq_zero, ← map_sub]
    have nil : (act K (S i) g - act K (S i) s) ^ p ^ n = 0 := by
      have c : Commute (single g (1 : K)) (single s (1 : K)) := by
        change _ * _ = _ * _
        rw [single_mul_single, single_mul_single, e, mul_assoc, ← mul_assoc s, ← comm.eq, mul_assoc]
      have z : (single g (1 : K) - single s (1 : K)) ^ p ^ n = 0 := by
        have : ExpChar K[G] p := expChar_of_injective_algebraMap (algebraMap K K[G]).injective p
        rw [sub_pow_expChar_pow_of_commute _ _ c, single_pow, single_pow, one_pow, e,
          comm.mul_pow, hu, one_mul, sub_self]
      have := congrArg (Algebra.lsmul K K (S i)) z
      rwa [map_pow, map_sub, map_zero] at this
    exact (LinearMap.isNilpotent_trace_of_isNilpotent ⟨_, nil⟩).eq_zero
  -- and for all elements of `K[G]`
  have lin (x : K[G]) : ∑ i, a i * LinearMap.trace K (S i) (Algebra.lsmul K K (S i) x) = 0 := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | single g r =>
      have : (single g r : K[G]) = r • single g 1 := by rw [smul_single, smul_eq_mul, mul_one]
      have e := all g
      simp only [act] at e
      simp only [this, map_smul, smul_eq_mul]
      rw [← mul_zero r, ← e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  -- an element that acts as a matrix unit on `S_i` and as `0` on the other modules
  obtain ⟨B⟩ := ProjectiveBlocks.exists_blocks K K[G]
  obtain ⟨σ, hσ⟩ := hS.equiv B.isSimpleList
  funext i
  have tr (i') : LinearMap.trace K (S i') (Algebra.lsmul K K (S i') (B.unit (σ i) 0)) =
      if i' = i then 1 else 0 := by
    obtain ⟨e⟩ := hσ i'
    have : (e.restrictScalars K).conj (Algebra.lsmul K K (S i') (B.unit (σ i) 0)) =
        Algebra.lsmul K K (B.Col (σ i')) (B.unit (σ i) 0) := by
      ext x
      change e (B.unit (σ i) 0 • e.symm x) = B.unit (σ i) 0 • x
      rw [map_smul, e.apply_symm_apply]
    rw [← LinearMap.trace_conj' _ (e.restrictScalars K), this]
    split_ifs with hi
    · subst hi
      have m : Algebra.lsmul K K (B.Col (σ i')) (B.unit (σ i') 0) =
          (Matrix.mulVecLin (Matrix.single (0 : Fin (B.d (σ i'))) 0 (1 : K)) :
            Module.End K (Fin (B.d (σ i')) → K)) := by
        ext x : 1
        exact B.lift_smul _ _ _
      rw [m]
      exact (Matrix.trace_mulVecLin_eq _).trans (by simp)
    · have m : Algebra.lsmul K K (B.Col (σ i')) (B.unit (σ i) 0) = 0 := by
        ext x : 1
        change B.unit (σ i) 0 • x = 0
        rw [B.smul_def, B.f_lift, Pi.single_eq_of_ne fun h => hi (σ.injective h)]
        exact Matrix.zero_mulVec _
      rw [m, map_zero]
  have := lin (B.unit (σ i) 0)
  simpa [tr] using this

end Characters
end
end Arche.Lessons.ModularRepresentations.BrauerCharactersBasic
