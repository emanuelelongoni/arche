import Arche.Lessons.ModularRepresentations.BrauerCharactersBasic

/-! Brauer characters: a basis of the class functions on the p-regular elements, and the composition
factors of a module. -/

namespace Arche.Lessons.ModularRepresentations.BrauerCharacters

open Module Shared IsLocalRing MonoidAlgebra BrauerCharactersLift ProjectiveMaps
  BrauerCharactersBasic
noncomputable section
set_option linter.unusedSectionVars false

/-- The `p`-regular elements. -/
abbrev Reg (p : ℕ) (G : Type*) [Group G] := {g : G // ¬ p ∣ orderOf g}

/-- The functions on the `p`-regular elements that are constant on conjugacy classes. -/
def ClassFun (p : ℕ) (G F : Type*) [Group G] [Field F] : Submodule F (Reg p G → F) where
  carrier := {f | ∀ g h : Reg p G, IsConj g.1 h.1 → f g = f h}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb g h hgh => by rw [Pi.add_apply, Pi.add_apply, ha g h hgh, hb g h hgh]
  smul_mem' := fun c f hf g h hgh => by rw [Pi.smul_apply, Pi.smul_apply, hf g h hgh]

/-- A family in a discrete valuation ring that is not zero can be scaled so that not all residues
are zero. -/
theorem exists_scale {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
    {res : O →+* K} {ι : Type*} [Fintype ι] (v : ι → O)
    (hv : v ≠ 0) : ∃ (d : O) (w : ι → O), d ≠ 0 ∧ (∀ i, v i = d * w i) ∧ ∃ i, res (w i) ≠ 0 := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range v))).principal
  have mem (i) : v i ∈ Ideal.span {d} := by
    rw [← Ideal.submodule_span_eq, ← hd]; exact Ideal.subset_span ⟨i, rfl⟩
  choose w hw using fun i => Ideal.mem_span_singleton'.mp (mem i)
  have d0 : d ≠ 0 := by
    rintro rfl
    exact hv (funext fun i => by rw [← hw i, mul_zero]; rfl)
  refine ⟨d, w, d0, fun i => by rw [← hw i, mul_comm], ?_⟩
  by_contra! h
  have hdm : d ∈ Ideal.span (Set.range v) := by
    rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hdm
  have one : ∑ i, c i * w i = 1 := by
    refine mul_right_cancel₀ d0 ?_
    rw [one_mul, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hc
    rw [mul_assoc, hw]
  have := congrArg res one
  simp [map_sum, h] at this

variable (p : ℕ) [Fact p.Prime] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [IsAlgClosed K] [CharP K p] {res : O →+* K} (hres : Function.Surjective res)
  {G : Type*} [Group G] [Finite G]
  {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, AddCommGroup (S i)]
  [∀ i, Module K[G] (S i)] [∀ i, Module K (S i)] [∀ i, IsScalarTower K K[G] (S i)]
  [∀ i, FiniteDimensional K (S i)] (hS : IsSimpleList K[G] S)

omit [Fintype ι] in
include hS in
/-- The number of the simple modules is the number of the `p`-regular classes. -/
theorem card_list : Nat.card ι = Nat.card (RegularClasses p G) := by
  obtain ⟨⟨T, _, _, hT⟩, -⟩ := Simple.brauer.{_, _, 0} p K G
  obtain ⟨f, -⟩ := hS.equiv hT
  rw [Nat.card_congr f, Nat.card_fin]

include hres hS in
/-- Step 4, over `O`: a relation between the Brauer characters can be scaled so that it does not
vanish in `K`, which contradicts step 3. -/
theorem independent_over (v : ι → O)
    (h : ∀ g : G, ¬ p ∣ orderOf g → ∑ i, v i * phi p res (S i) g = 0) : v = 0 := by
  by_contra hv
  obtain ⟨d, w, hd, hw, i, hi⟩ := exists_scale (res := res) v hv
  refine hi (congrFun (traces_independent p hS (fun i => res (w i)) fun g hg => ?_) i)
  have h1 : d * ∑ i, w i * phi p res (S i) g = 0 := by
    rw [← h g hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hw, mul_assoc]
  have h2 := congrArg res ((mul_eq_zero.mp h1).resolve_left hd)
  rw [map_sum, map_zero] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, res_phi p _ hres hg]

variable {F : Type*} [Field F] [Algebra O F] (hF : Function.Injective (algebraMap O F))

variable (G S F res) in
/-- `φ_{S_i}` as a function on the `p`-regular elements with values in `F`. -/
def phiF (i : ι) (g : Reg p G) : F := algebraMap O F (phi p res (S i) g.1)

include hres hS hF in
/-- (b) -/
theorem basis : LinearIndependent F (phiF p res G S F) ∧
    Submodule.span F (Set.range (phiF p res G S F)) = ClassFun p G F := by
  classical
  have card := card_list p hS
  have : Finite (RegularClasses p G) := Subtype.finite
  have := Fintype.ofFinite (RegularClasses p G)
  let e : ι ≃ RegularClasses p G := Fintype.equivOfCardEq (by
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at card)
  choose r hr reg using fun c : RegularClasses p G => c.2
  let r' (j : ι) : Reg p G := ⟨r (e j), reg (e j)⟩
  have rep' (g : Reg p G) : ∃ j, IsConj g.1 (r' j).1 := by
    let c : RegularClasses p G := ⟨ConjClasses.mk g.1, g.1, rfl, g.2⟩
    refine ⟨e.symm c, ?_⟩
    rw [← ConjClasses.mk_eq_mk_iff_isConj]
    change _ = ConjClasses.mk (r (e _))
    rw [hr]
    exact (congrArg Subtype.val (e.apply_symm_apply c)).symm
  -- the square matrix of the values
  let A : Matrix ι ι O := Matrix.of fun i j => phi p res (S i) (r' j).1
  have dO : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    refine hv (independent_over p hres hS v fun g hg => ?_)
    obtain ⟨j, hj⟩ := rep' ⟨g, hg⟩
    have := congrFun hA j
    rw [← show (∑ i, v i * phi p res (S i) (r' j).1) = 0 from this]
    exact Finset.sum_congr rfl fun i _ => by rw [phi_conj p res (S i) hj]
  have dF : (A.map (algebraMap O F)).det ≠ 0 := by
    have : (A.map (algebraMap O F)).det = algebraMap O F A.det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact fun h => dO (hF (by rw [h, map_zero]))
  have rows := Matrix.linearIndependent_rows_of_det_ne_zero dF
  -- the values at the representatives
  let R : (Reg p G → F) →ₗ[F] (ι → F) := LinearMap.funLeft F F r'
  have hR (i) : R (phiF p res G S F i) = (A.map (algebraMap O F)).row i := rfl
  have li : LinearIndependent F (phiF p res G S F) := LinearIndependent.of_comp R rows
  have mem (i) : phiF p res G S F i ∈ ClassFun p G F := fun g h hgh => by
    rw [phiF, phiF, phi_conj p res (S i) hgh]
  refine ⟨li, le_antisymm (Submodule.span_le.mpr ?_) fun f hf => ?_⟩
  · rintro _ ⟨i, rfl⟩; exact mem i
  · have full := rows.span_eq_top_of_card_eq_finrank' (by simp)
    have : R f ∈ Submodule.span F (Set.range (A.map (algebraMap O F)).row) := by
      rw [full]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp this
    have : f = ∑ i, c i • phiF p res G S F i := by
      funext g
      obtain ⟨j, hj⟩ := rep' g
      have hsum : ∑ i, c i • phiF p res G S F i ∈ ClassFun p G F :=
        sum_mem fun i _ => Submodule.smul_mem _ _ (mem i)
      rw [hf g (r' j) hj, hsum g (r' j) hj]
      have h1 : R f j = R (∑ i, c i • phiF p res G S F i) j := by
        rw [← hc, map_sum]
        simp only [map_smul, hR]
      exact h1
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

include hres hS in
/-- (c) -/
theorem same_factors [CharZero O] {M M' : Type*} [AddCommGroup M] [Module K M] [Module K[G] M]
    [IsScalarTower K K[G] M] [FiniteDimensional K M] [AddCommGroup M'] [Module K M']
    [Module K[G] M'] [IsScalarTower K K[G] M'] [FiniteDimensional K M']
    {l l' : ℕ} {Φ : Fin (l + 1) → Submodule K[G] M} (hΦ : IsChain Φ)
    {Φ' : Fin (l' + 1) → Submodule K[G] M'} (hΦ' : IsChain Φ') :
    (∀ g : G, ¬ p ∣ orderOf g → phi p res M g = phi p res M' g) ↔
      ∀ i, occurs Φ (S i) = occurs Φ' (S i) := by
  constructor
  · intro h i
    have := independent_over p hres hS
      (fun i => (occurs Φ (S i) : O) - (occurs Φ' (S i) : O)) fun g hg => by
        have e := h g hg
        rw [phi_occurs p M hres hS hΦ, phi_occurs p M' hres hS hΦ', ← sub_eq_zero,
          ← Finset.sum_sub_distrib] at e
        rw [← e]
        exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _
    exact_mod_cast sub_eq_zero.mp (congrFun this i)
  · intro h g _
    rw [phi_occurs p M hres hS hΦ, phi_occurs p M' hres hS hΦ']
    exact Finset.sum_congr rfl fun i _ => by rw [h i]

omit [Fact p.Prime] [IsAlgClosed K] [Finite G] in
/-- The remark: the traces on `M^p` are all `0`. -/
theorem trace_power (M : Type*) [AddCommGroup M] [Module K M] [Module K[G] M]
    [IsScalarTower K K[G] M] [FiniteDimensional K M] (g : G) :
    LinearMap.trace K (Fin p → M) (act K (Fin p → M) g) = 0 := by
  classical
  let b := finBasis K M
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basis fun _ : Fin p => b), Matrix.trace,
    Fintype.sum_sigma]
  have (j : Fin p) (i) : (LinearMap.toMatrix (Pi.basis fun _ : Fin p => b)
      (Pi.basis fun _ : Fin p => b) (act K (Fin p → M) g)).diag ⟨j, i⟩ =
      LinearMap.toMatrix b b (act K M g) i i := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Pi.basis_repr,
      Pi.basis_apply]
    change b.repr (single g (1 : K) • (Pi.single j (b i) : Fin p → M) j) i = _
    rw [Pi.single_eq_same]; rfl
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => this j i]
  simp

/-- The Witt vectors of `K` are an example of such a ring `O`. -/
theorem witt (K : Type*) [Field K] [IsAlgClosed K] [CharP K p] :
    ∃ (_ : IsDomain (WittVector p K)) (_ : IsDiscreteValuationRing (WittVector p K)),
      IsAdicComplete (maximalIdeal (WittVector p K)) (WittVector p K) ∧
      CharZero (WittVector p K) ∧
      Function.Surjective (WittVector.constantCoeff : WittVector p K →+* K) := by
  have : PerfectRing K p := inferInstance
  have sur := WittVector.constantCoeff_surjective (p := p) (R := K)
  refine ⟨inferInstance, WittVector.isDiscreteValuationRing, ?_, ?_, sur⟩
  · have : maximalIdeal (WittVector p K) = Ideal.span {(p : WittVector p K)} := by
      ext x
      rw [← res_eq_zero sur, ← WittVector.ker_constantCoeff]; exact RingHom.mem_ker.symm
    rw [this]; infer_instance
  · obtain ⟨q, hq⟩ := CharP.exists (WittVector p K)
    rcases CharP.char_is_prime_or_zero (WittVector p K) q with h | h
    · -- a prime characteristic would be `p`, and `p ≠ 0` in the ring
      have h1 : ((q : ℕ) : K) = 0 := by
        rw [← map_natCast (WittVector.constantCoeff : WittVector p K →+* K), CharP.cast_eq_zero,
          map_zero]
      have h2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) h).mp
        ((CharP.cast_eq_zero_iff K p q).mp h1)
      subst h2
      exact absurd (CharP.cast_eq_zero (WittVector p K) p) (WittVector.p_ne_zero p K)
    · subst h
      exact CharP.charP_to_charZero _

include hres hS hF in
/-- `grp.modular-representations.brauer-characters.proof`. -/
theorem brauerCharacters [CharZero O] :
    -- the lift of the roots of unity
    (∀ (m : ℕ) (x : K), ¬ p ∣ m → x ^ m = 1 →
      (∃! y : O, y ^ m = 1 ∧ res y = x) ∧ tau p res x ^ m = 1 ∧ res (tau p res x) = x) ∧
    (∀ x y : K, IsRegularRoot p x → IsRegularRoot p y →
      tau p res (x * y) = tau p res x * tau p res y) ∧
    -- (a)
    (∀ (M : Type*) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
      [FiniteDimensional K M],
      (∀ g h : G, IsConj g h → phi p res M g = phi p res M h) ∧
      (∀ (U : Submodule K[G] M) (g : G),
        phi p res M g = phi p res U g + phi p res (M ⧸ U) g) ∧
      (∀ g : G, ¬ p ∣ orderOf g → res (phi p res M g) = LinearMap.trace K M (act K M g)) ∧
      ∀ (M' : Type*) [AddCommGroup M'] [Module K M'] [Module K[G] M'] [IsScalarTower K K[G] M']
        [FiniteDimensional K M'] (g : G), ¬ p ∣ orderOf g →
        phi p res (Tens K M M' (G := G)) g = phi p res M g * phi p res M' g) ∧
    -- (b)
    (LinearIndependent F (phiF p res G S F) ∧
      Submodule.span F (Set.range (phiF p res G S F)) = ClassFun p G F) ∧
    -- (c)
    (∀ (M M' : Type*) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
      [FiniteDimensional K M] [AddCommGroup M'] [Module K M'] [Module K[G] M']
      [IsScalarTower K K[G] M'] [FiniteDimensional K M'],
      (∃ (l : ℕ) (Φ : Fin (l + 1) → Submodule K[G] M), IsChain Φ) ∧
      ∀ (l l' : ℕ) (Φ : Fin (l + 1) → Submodule K[G] M) (Φ' : Fin (l' + 1) → Submodule K[G] M'),
        IsChain Φ → IsChain Φ' →
        ((∀ g : G, ¬ p ∣ orderOf g → phi p res M g = phi p res M' g) ↔
          ∀ i, occurs Φ (S i) = occurs Φ' (S i))) ∧
    -- the remark on traces
    (∀ (M : Type*) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
      [FiniteDimensional K M] (g : G),
      LinearMap.trace K (Fin p → M) (act K (Fin p → M) g) = 0) := by
  refine ⟨fun m x hm hx => ⟨exists_unique_root p hres hm hx, tau_spec p hres hm hx⟩,
    fun x y => tau_mul p hres, fun M _ _ _ _ _ => ⟨fun g h => phi_conj p res M, phi_add p res M,
      fun g => res_phi p M hres, fun M' _ _ _ _ _ g => phi_tensor p M M' hres⟩,
    basis p hres hS hF, fun M M' _ _ _ _ _ _ _ _ _ _ => ⟨?_, fun l l' Φ Φ' h h' =>
      same_factors p hres hS h h'⟩, fun M _ _ _ _ _ g => trace_power p M g⟩
  have : IsNoetherian K[G] M := isNoetherian_of_tower K inferInstance
  have : IsArtinian K[G] M := isArtinian_of_tower K inferInstance
  exact exists_chain M

end
end Arche.Lessons.ModularRepresentations.BrauerCharacters
