import Mathlib
namespace Arche.Lessons.Galois.Artin
open Module Finset IntermediateField MulAction
universe u
variable (G : Type*) (L : Type u) [Group G] [Field L] [MulSemiringAction G L] [Fintype G]
local notation "K" => FixedPoints.subfield G L

-- A minimal-support solution, normalized in one nonzero coordinate.
omit [Fintype G] in
lemma descend {ι : Type*} [Fintype ι] (u : ι → L) (hu : LinearIndependent K u) :
    LinearIndependent L (fun i => fun g : G => g • u i) := by
  classical
  let sol := fun x : ι → L => ∀ g : G, ∑ i, x i * (g • u i) = 0
  let supp := fun x : ι → L => univ.filter (fun i => x i ≠ 0)
  rw [Fintype.linearIndependent_iff]
  intro y hy i
  by_contra hi
  -- hi is the putative nonzero coefficient
  have ys : sol y := fun g => by simpa [sum_apply] using congrFun hy g
  let P := fun n : ℕ => ∃ x, sol x ∧ (∃ j, x j ≠ 0) ∧ (supp x).card = n
  have ex : ∃ n, P n := ⟨_, y, ys, ⟨i,hi⟩, rfl⟩
  obtain ⟨x,hx,⟨k,hk⟩,size⟩ := Nat.find_spec ex
  let z := fun j => (x k)⁻¹ * x j
  have zk : z k = 1 := inv_mul_cancel₀ hk
  have zs : sol z := by
    intro g
    simp only [z, mul_assoc, ← mul_sum, hx g, mul_zero]
  have fixed (j : ι) (g : G) : g • z j = z j := by
    let d := fun a => g • z a - z a
    have ds : sol d := by
      intro t
      simp only [d, sub_mul, sum_sub_distrib, zs t, sub_zero]
      have e' := congrArg (fun b : L => g • b) (zs (g⁻¹ * t))
      simpa only [smul_sum, smul_mul', ← mul_smul, mul_inv_cancel_left, smul_zero] using e'
    by_contra ne
    have small : supp d ⊂ supp x := by
      constructor
      · intro a ha
        simp only [supp,mem_filter,mem_univ,true_and] at ha ⊢
        exact fun h => ha (by simp [d,z,h])
      · intro sub
        have h := sub (show k ∈ supp x by simp [supp,hk])
        simp [supp,d,zk] at h
    exact (Nat.not_lt.mpr (Nat.find_min' ex ⟨d,ds,⟨j,sub_ne_zero.mpr ne⟩,rfl⟩))
      (size ▸ card_lt_card small)
  let a : ι → K := fun j => ⟨z j,fixed j⟩
  have rel : ∑ j, a j • u j = 0 := by
    simpa only [one_smul] using! zs 1
  have zero : z k = 0 := congrArg Subtype.val (Fintype.linearIndependent_iff.mp hu a rel k)
  exact one_ne_zero (zk.symm.trans zero)

variable [FaithfulSMul G L]
lemma finish [FiniteDimensional K L] (upper : finrank K L ≤ Fintype.card G)
    (lower : Fintype.card (L →ₐ[K] L) ≤ finrank K L) :
    finrank K L = Fintype.card G ∧ Function.Bijective (MulSemiringAction.toAlgAut G K L) := by
  have inj := MulSemiringAction.toAlgHom_injective K L (M := G)
  have le := Fintype.card_le_of_injective _ inj
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,le.antisymm (lower.trans upper)⟩
  refine ⟨upper.antisymm (le.trans lower), fun _ _ h => inj ?_, fun f => ?_⟩
  · rw [DFunLike.ext_iff] at h ⊢
    exact h
  · obtain ⟨g,hg⟩ := bij.2 f.toAlgHom
    exact ⟨g, AlgEquiv.ext (fun x => DFunLike.congr_fun hg x)⟩

/-- fld.galois.artin.proof-by-equations -/
theorem equations : FiniteDimensional K L ∧ finrank K L = Fintype.card G ∧
    Function.Bijective (MulSemiringAction.toAlgAut G K L) := by
  have bound (F : Type u) [Field F] [Algebra F L] [FiniteDimensional F L] :
      Fintype.card (L →ₐ[F] L) ≤ finrank F L := by
    let b := Module.finBasis F L
    -- Columns of the system are evaluations on the basis.
    have indep : LinearIndependent L (fun f : L →ₐ[F] L => fun i => f (b i)) := by
      rw [Fintype.linearIndependent_iff]
      intro y hy
      apply Fintype.linearIndependent_iff.mp (linearIndependent_toLinearMap F L L) y
      apply b.ext
      intro i
      simpa [LinearMap.sum_apply, sum_apply] using congrFun hy i
    simpa using indep.fintype_card_le_finrank
  have r : Module.rank K L ≤ Fintype.card G := by
    apply rank_le
    intro s hs
    simpa only [finrank_pi, Fintype.card_coe] using
      (descend G L (fun i : ↥s => i.val) hs).fintype_card_le_finrank
  have fd : FiniteDimensional K L :=
    IsNoetherian.iff_fg.1 (IsNoetherian.iff_rank_lt_aleph0.2
      (r.trans_lt Cardinal.natCast_lt_aleph0))
  exact ⟨fd, finish G L (finrank_le_of_rank_le r) (bound K)⟩

open Polynomial
omit [FaithfulSMul G L] in
set_option backward.isDefEq.respectTransparency.types false in
lemma orbitBound (x : L) : IsSeparable K x ∧ (minpoly K x).natDegree ≤ Fintype.card G := by
  classical
  let p := FixedPoints.minpoly G L x
  have div : minpoly K x ∣ p := minpoly.dvd K x (FixedPoints.minpoly.eval₂' G L x)
  have mapped : p.map (algebraMap K L) = prodXSubSMul G L x := by
    rw [FixedPoints.coe_algebraMap, ← Subfield.toSubring_subtype_eq_subtype]
    exact Polynomial.map_toSubring _ _ _
  have sep : p.Separable := by
    rw [← Polynomial.separable_map (algebraMap K L), mapped]
    exact Polynomial.separable_prod_X_sub_C_iff.2 (injective_ofQuotientStabilizer G x)
  refine ⟨sep.of_dvd div, (natDegree_le_of_dvd div (FixedPoints.minpoly.monic G L x).ne_zero).trans ?_⟩
  rw [← natDegree_map (algebraMap K L), mapped]
  unfold prodXSubSMul
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_univ, smul_eq_mul, mul_one]
  exact Fintype.card_le_of_surjective _ (QuotientGroup.mk_surjective)

omit [Fintype G] [FaithfulSMul G L] in
lemma maximal (F : Type*) [Field F] [Algebra F L] [Algebra.IsSeparable F L]
    (n : ℕ) (b : ∀ x : L, (minpoly F x).natDegree ≤ n) :
    ∃ a : L, F⟮a⟯ = ⊤ := by
  classical
  let P := fun d => ∃ a : L, (minpoly F a).natDegree = d
  obtain ⟨a,ha⟩ := Nat.findGreatest_spec (P := P) (b 0) ⟨0,rfl⟩
  refine ⟨a,eq_top_iff.mpr ?_⟩
  intro y _
  let M := F⟮a,y⟯
  have : FiniteDimensional F M := finiteDimensional_adjoin_pair
    (Algebra.IsSeparable.isIntegral F a) (Algebra.IsSeparable.isIntegral F y)
  obtain ⟨z,hz⟩ := Field.exists_primitive_element F M
  have gen : F⟮(z : L)⟯ = M := by
    have e := congrArg (IntermediateField.map M.val) hz
    simpa [adjoin_map, IntermediateField.map_top, fieldRange_val] using e
  have inc : F⟮a⟯ ≤ M := adjoin_simple_le_iff.mpr (subset_adjoin F _ (by simp))
  have eq : F⟮a⟯ = M := by
    apply eq_of_le_of_finrank_le inc
    rw [← gen, adjoin.finrank (Algebra.IsSeparable.isIntegral F z.val),
      adjoin.finrank (Algebra.IsSeparable.isIntegral F a), ha]
    exact Nat.le_findGreatest (P := P) (b z.val) ⟨_,rfl⟩
  rw [eq]
  exact subset_adjoin F _ (by simp)

/-- fld.galois.artin.proof-by-orbits -/
theorem orbits : FiniteDimensional K L ∧ finrank K L = Fintype.card G ∧
    Function.Bijective (MulSemiringAction.toAlgAut G K L) := by
  have sep : Algebra.IsSeparable K L := ⟨fun x => (orbitBound G L x).1⟩
  obtain ⟨a,gen⟩ := maximal L K (Fintype.card G) (fun x => (orbitBound G L x).2)
  have fd := Field.FiniteDimensional.of_exists_primitive_element K L ⟨a,gen⟩
  have deg : (minpoly K a).natDegree = finrank K L := by
    rw [← adjoin.finrank (Algebra.IsSeparable.isIntegral K a), gen, finrank_top']
  refine ⟨fd, finish G L (deg ▸ (orbitBound G L a).2) ?_⟩
  let ev : (L →ₐ[K] L) → (minpoly K a).rootSet L := fun f =>
    ⟨f a, mem_rootSet.mpr ⟨minpoly.ne_zero (IsIntegral.of_finite K a),minpoly.aeval_algHom K f a⟩⟩
  have inj : Function.Injective ev := by
    intro f g h
    have e : f.comp K⟮a⟯.val = g.comp K⟮a⟯.val := by
      apply adjoin_algHom_ext
      rintro x (rfl : x = a)
      exact congrArg Subtype.val h
    ext x
    exact DFunLike.congr_fun e ⟨x, by rw [gen]; trivial⟩
  rw [← Nat.card_eq_fintype_card, ← deg]
  exact (Nat.card_le_card_of_injective ev inj).trans (ncard_rootSet_le _ _)
end Arche.Lessons.Galois.Artin
