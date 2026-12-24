import Arche.Lessons.ModularRepresentations.ProjectiveCharactersLift
import Arche.Lessons.ModularRepresentations.BrauerCharactersBasic
import Arche.Lessons.ModularRepresentations.PGroups
import Arche.Lessons.ModularRepresentations.ProjectiveDimension

/-! The trace of a group element on a lattice: at p-regular elements it is the Brauer character of the
reduction, and at other elements it is 0 if the reduction is projective. Auxiliary to
ProjectiveCharacters.lean. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveCharactersTrace

open Module IsLocalRing MonoidAlgebra Shared ProjectiveCharactersReduction ProjectiveCharactersLift
  BrauerCharactersLift BrauerCharactersBasic
noncomputable section
set_option linter.unusedSectionVars false

variable (p : ℕ) [Fact p.Prime] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [IsAlgClosed K] [CharP K p] {res : O →+* K} (hres : Function.Surjective res)

/-! ### The idempotents `e_λ` -/

/-- `c ∑ aⁱ fⁱ`; for `c = 1/m` and `a = [λ]⁻¹` this is `e_λ`. -/
def proj {L : Type*} [AddCommGroup L] [Module O L] (m : ℕ) (c a : O) (f : Module.End O L) :
    Module.End O L := c • ∑ i ∈ Finset.range m, a ^ i • f ^ i

/-- `f e_λ = [λ] e_λ`. -/
theorem mul_proj {L : Type*} [AddCommGroup L] [Module O L] {m : ℕ} {c a b : O} (hab : a * b = 1)
    (ha : a ^ m = 1) {f : Module.End O L} (hf : f ^ m = 1) :
    f * proj m c a f = b • proj m c a f := by
  have shift : ∑ i ∈ Finset.range m, a ^ (i + 1) • f ^ (i + 1) =
      ∑ i ∈ Finset.range m, a ^ i • f ^ i := by
    have h1 := Finset.sum_range_succ' (fun i => a ^ i • f ^ i) m
    rw [Finset.sum_range_succ] at h1
    simp only [ha, hf, pow_zero] at h1
    exact (add_right_cancel h1).symm
  rw [proj, mul_smul_comm, smul_comm b c, Finset.mul_sum]
  congr 1
  rw [← shift, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, ← pow_succ', smul_smul,
    show b * a ^ (i + 1) = a ^ i * (a * b) by ring, hab, mul_one]

include hres in
/-- An eigenvector in the reduction lifts to an eigenvector for the lifted eigenvalue: apply `e_λ`
to any representative. -/
theorem lift_eigenvector {L M : Type*} [AddCommGroup L] [Module O L] [AddCommGroup M] [Module K M]
    {π : L →ₛₗ[res] M} (hπ : Function.Surjective π) {m : ℕ} (hm : ¬ p ∣ m) {f : Module.End O L}
    (hf : f ^ m = 1) {f' : Module.End K M} (hff : ∀ x, π (f x) = f' (π x)) {μ : K} (hμ : μ ^ m = 1)
    {v : M} (hv : f' v = μ • v) : ∃ x : L, f x = tau p res μ • x ∧ π x = v := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have mK := BrauerCharactersLift.cast_ne_zero p (K := K) hm
  have μ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow hm0] at hμ; exact zero_ne_one hμ
  have hμ' : μ⁻¹ ^ m = 1 := by rw [inv_pow, hμ, inv_one]
  have um : IsUnit (m : O) := isUnit_of_res hres (by rwa [map_natCast])
  obtain ⟨c, hc⟩ := um.exists_left_inv
  obtain ⟨h1, h2⟩ := tau_spec p hres hm hμ'
  have hab : tau p res μ⁻¹ * tau p res μ = 1 := by
    rw [← tau_mul p hres ⟨m, hm, hμ'⟩ ⟨m, hm, hμ⟩, inv_mul_cancel₀ μ0, tau_one p hres]
  obtain ⟨x, rfl⟩ := hπ v
  refine ⟨proj m c (tau p res μ⁻¹) f x, LinearMap.congr_fun (mul_proj hab h1 hf) x, ?_⟩
  have pw (i : ℕ) : π ((f ^ i) x) = μ ^ i • π x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, hff, ih, map_smul, hv, smul_smul, ← pow_succ]
  have term (i : ℕ) : res (tau p res μ⁻¹) ^ i • π ((f ^ i) x) = π x := by
    rw [pw, h2, smul_smul, ← mul_pow, inv_mul_cancel₀ μ0, one_pow, one_smul]
  rw [proj, LinearMap.smul_apply, LinearMap.map_smulₛₗ, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, LinearMap.map_smulₛₗ, map_pow, term]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    ← map_natCast res, ← map_mul, hc, map_one, one_smul]

/-! ### Step 2 -/
include hres in
/-- Step 2, for any automorphism of a lattice of an order prime to `p`: the trace is the sum of the
lifts of the eigenvalues on the reduction. -/
theorem trace_regular {L M : Type*} [AddCommGroup L] [Module O L] [Module.Free O L]
    [Module.Finite O L] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    {π : L →ₛₗ[res] M} (hπ : IsRed π) {m : ℕ}
    (hm : ¬ p ∣ m) {f : Module.End O L} (hf : f ^ m = 1) {f' : Module.End K M}
    (hff : ∀ x, π (f x) = f' (π x)) : LinearMap.trace O L f = br p res f' := by
  classical
  have hf' : f' ^ m = 1 := LinearMap.ext fun v => by
    obtain ⟨x, rfl⟩ := hπ.surj v
    have (i : ℕ) : π ((f ^ i) x) = (f' ^ i) (π x) := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hff, ih]
    rw [← this, hf]; rfl
  obtain ⟨v, μ, hv, hμ⟩ := exists_eigenbasis p hm hf'
  choose w hw hwv using fun i => lift_eigenvector p hres hπ.surj hm hf hff (hμ i) (hv i)
  obtain ⟨b, hb⟩ := hπ.lift_basis hres v w hwv
  rw [br_basis p v hv, LinearMap.trace_eq_matrix_trace O b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb, hw, ← hb]
  simp

/-! ### Step 3 -/
variable {G : Type*} [Group G] [Finite G]

/-- Step 3 in the reduction. Let `s` be `p`-regular, and let `u` commute with `s` and have an order
that is a power of `p`. The eigenspaces of `s` are projective over the group `U` generated by `u`, so
they are free over `K[U]`. So there are eigenvectors `c_k` of `s` such that the `h c_k` with `h ∈ U`
are a basis. -/
theorem exists_permuted_basis (P : Type*) [AddCommGroup P] [Module K P] [Module K[G] P]
    [IsScalarTower K K[G] P] [FiniteDimensional K P] [Module.Projective K[G] P] {s u : G}
    (comm : Commute u s) (hs : ¬ p ∣ orderOf s) {n : ℕ} (hu : u ^ p ^ n = 1) :
    ∃ (t : ℕ) (c : Fin t → P) (μ : Fin t → K)
      (B : Basis (Subgroup.zpowers u × Fin t) K P), (∀ h k, B (h, k) = act K P (h : G) (c k)) ∧
      ∀ k, act K P s (c k) = μ k • c k ∧ μ k ^ orderOf s = 1 := by
  classical
  let H := Subgroup.zpowers u
  have hH : IsPGroup p H := fun ⟨x, hx⟩ => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    refine ⟨n, Subtype.ext ?_⟩
    change (u ^ k) ^ p ^ n = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
  have commH (h : H) : Commute (h : G) s := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
    rw [← hk]; exact comm.zpow_left k
  -- `P` as a module over `K[U]`
  let : Module K[H] P := Module.compHom P (incl K H)
  have tow : IsScalarTower K[H] K[G] P := isScalarTower_res K H P
  have towK : IsScalarTower K K[H] P := ⟨fun a x y => by
    rw [res_smul, res_smul, Algebra.smul_def, map_mul,
      show incl K H (algebraMap K K[H] a) = algebraMap K K[G] a by simp [incl],
      ← Algebra.smul_def, smul_assoc]⟩
  have smulH (h : H) (x : P) : (single h 1 : K[H]) • x = act K P (h : G) x := by
    rw [res_smul, act_apply, show incl K H (single h 1) = single (h : G) 1 by simp [incl]]
  have : Module.Projective K[H] P := ProjectiveDimension.projective_res K H P
  -- the eigenspaces of `s` are `K[U]`-submodules
  let E (μ : K) : Submodule K[H] P :=
    { (act K P s).eigenspace μ with
      smul_mem' := fun a x hx => by
        have hx : act K P s x = μ • x := Module.End.mem_eigenspace_iff.mp hx
        refine Module.End.mem_eigenspace_iff.mpr ?_
        induction a using MonoidAlgebra.induction_linear with
        | zero => rw [zero_smul, map_zero, smul_zero]
        | add a b ha hb => rw [add_smul, map_add, ha, hb, smul_add]
        | single h r =>
          have : (single h r : K[H]) = r • single h 1 := by rw [smul_single, smul_eq_mul, mul_one]
          rw [this, smul_assoc, smulH, map_smul, ← mul_apply_eq_comp, ← act_mul, ← (commH h).eq,
            act_mul, mul_apply_eq_comp, hx, map_smul, smul_comm] }
  have memE (μ : K) (x : P) : x ∈ E μ ↔ act K P s x = μ • x := Module.End.mem_eigenspace_iff
  have sm : act K P s ^ orderOf s = 1 := act_pow K P (pow_orderOf_eq_one s)
  have int := isInternal_eigenspace p hs sm
  have intE : DirectSum.IsInternal E := int
  -- each of them is a direct summand, so it is projective and free over `K[U]`
  have projE (μ : K) : Module.Projective K[H] (E μ) := by
    let eq := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) intE
    refine Module.Projective.of_split (E μ).subtype
      (DirectSum.component K[H] K (fun μ => E μ) μ ∘ₗ eq.symm.toLinearMap) (LinearMap.ext fun x => ?_)
    have : eq.symm (x : P) = DirectSum.lof K[H] K (fun μ => E μ) μ x := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_lof E μ x).symm
    change DirectSum.component K[H] K (fun μ => E μ) μ (eq.symm x) = x
    rw [this, DirectSum.component.lof_self]
  have finE (μ : K) : Module.Finite K[H] (E μ) := by
    have : IsNoetherian K[H] P := isNoetherian_of_tower K inferInstance
    infer_instance
  have freeE (μ : K) : Module.Free K[H] (E μ) := PGroups.free_of_projective p K hH (E μ)
  let c (μ : K) := Module.Free.chooseBasis K[H] (E μ)
  let bH : Basis H K K[H] := Basis.ofRepr (coeffLinearEquiv K)
  have hbH (h : H) : bH h = single h 1 := by
    rw [Basis.apply_eq_iff]
    exact coeff_single _ _
  let eig (μ : K) : E μ ≃ₗ[K] (act K P s).eigenspace μ :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let v (μ : K) : Basis (H × Module.Free.ChooseBasisIndex K[H] (E μ)) K
      ((act K P s).eigenspace μ) := (bH.smulTower (c μ)).map (eig μ)
  have hv (μ : K) (h : H) (j) : (v μ (h, j) : P) = act K P (h : G) (c μ j) := by
    have : bH.smulTower (c μ) (h, j) = bH h • c μ j := Basis.smulTower_apply _ _ _
    rw [Basis.map_apply, this, hbH, ← smulH]; rfl
  let B := int.collectedBasis v
  have hB (μ : K) (h : H) (j) : B ⟨μ, h, j⟩ = act K P (h : G) (c μ j) := by
    rw [← hv]
    exact congrFun (int.collectedBasis_coe v) _
  have := Module.Finite.finite_basis B
  let κ := Σ μ : K, Module.Free.ChooseBasisIndex K[H] (E μ)
  let e : (Σ μ : K, H × Module.Free.ChooseBasisIndex K[H] (E μ)) ≃ H × κ :=
    { toFun := fun x => (x.2.1, ⟨x.1, x.2.2⟩)
      invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite κ := Finite.of_surjective (fun x => (e x).2) fun k => ⟨e.symm (1, k), rfl⟩
  have := Fintype.ofFinite κ
  let ε := Fintype.equivFin κ
  refine ⟨_, fun k => (c (ε.symm k).1 (ε.symm k).2 : P), fun k => (ε.symm k).1,
    B.reindex (e.trans ((Equiv.refl _).prodCongr ε)), fun h k => ?_, fun k => ?_⟩
  · rw [Basis.reindex_apply]
    exact hB (ε.symm k).1 h (ε.symm k).2
  · change act K P s (c (ε.symm k).1 (ε.symm k).2) = (ε.symm k).1 • (c (ε.symm k).1 (ε.symm k).2 : P)
      ∧ (ε.symm k).1 ^ orderOf s = 1
    generalize ε.symm k = k
    have he : act K P s (c k.1 k.2) = k.1 • (c k.1 k.2 : P) := (memE k.1 _).mp (c k.1 k.2).2
    have hne : (c k.1 k.2 : P) ≠ 0 := fun h => (c k.1).ne_zero k.2 (Subtype.ext h)
    have pw (i : ℕ) : (act K P s ^ i) (c k.1 k.2) = k.1 ^ i • (c k.1 k.2 : P) := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, ← pow_succ]
    have := pw (orderOf s)
    rw [sm, one_apply_eq_self] at this
    have h0 : (k.1 ^ orderOf s - 1) • (c k.1 k.2 : P) = 0 := by
      rw [sub_smul, one_smul, ← this, sub_self]
    exact ⟨he, sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne)⟩

include hres in
/-- Step 3. If `g` is not `p`-regular and the reduction is projective, the trace is `0`: the lifted
basis is permuted by `u` without fixed points. -/
theorem trace_irregular {L P : Type*} [AddCommGroup L] [Module O L] [Module O[G] L]
    [IsScalarTower O O[G] L] [Module.Free O L] [Module.Finite O L]
    [AddCommGroup P] [Module K P] [Module K[G] P] [IsScalarTower K K[G] P]
    [FiniteDimensional K P] [Module.Projective K[G] P]
    {π : L →ₛₗ[res] P} (hπ : IsReduction G π) {g : G} (hg : p ∣ orderOf g) :
    LinearMap.trace O L (act O L g) = 0 := by
  classical
  obtain ⟨s, u, e, comm, hs, n, hu⟩ := exists_decomp p g
  have u1 : u ≠ 1 := by rintro rfl; rw [one_mul] at e; exact hs (e ▸ hg)
  obtain ⟨t, c, μ, B, hB, hc⟩ := exists_permuted_basis p (K := K) P comm hs hu
  have := Fintype.ofFinite (Subgroup.zpowers u)
  have commH (h : Subgroup.zpowers u) : Commute (h : G) s := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
    rw [← hk]; exact comm.zpow_left k
  have sm : act O L s ^ orderOf s = 1 := act_pow O L (pow_orderOf_eq_one s)
  choose y hy hyc using fun k =>
    lift_eigenvector p hres hπ.surj hs sm (f' := act K P s) (hπ.equiv s) (hc k).2 (hc k).1
  obtain ⟨b, hb⟩ := hπ.toIsRed.lift_basis hres B (fun i => act O L (i.1 : G) (y i.2)) fun i => by
    change π (single (i.1 : G) (1 : O) • y i.2) = _
    rw [hπ.equiv, hyc]
    exact (hB i.1 i.2).symm
  rw [LinearMap.trace_eq_matrix_trace O b, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  let i' : Subgroup.zpowers u × Fin t := (⟨u, Subgroup.mem_zpowers u⟩ * i.1, i.2)
  have hi : i' ≠ i := fun h => u1 (mul_eq_right.mp (congrArg (fun t => (t.1 : G)) h))
  have move : act O L g (b i) = tau p res (μ i.2) • b i' := by
    rw [hb, hb]
    change act O L g (act O L (i.1 : G) (y i.2)) = _ • act O L (u * i.1) (y i.2)
    rw [← map_smul, ← hy, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← act_mul, ← act_mul, e,
      mul_assoc, mul_assoc, (commH i.1).eq]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, move, map_smul, Basis.repr_self, _root_.smul_apply,
    Finsupp.single_eq_of_ne (Ne.symm hi), smul_zero]

end
end Arche.Lessons.ModularRepresentations.ProjectiveCharactersTrace
