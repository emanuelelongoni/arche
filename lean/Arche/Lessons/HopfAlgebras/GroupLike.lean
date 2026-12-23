import Arche.Lessons.HopfAlgebras.Antipode
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Group-like elements are independent and form a group

`IsGroupLikeElem k c` is Mathlib's name for `Δ(c) = c ⊗ c` and `ε(c) = 1`. -/

namespace Arche.Lessons.HopfAlgebras.GroupLike

open TensorProduct Coalgebra HopfAlgebra

section Coalgebra
variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The step with the tensors. A group-like `g` that is a combination of independent group-like
elements is one of them. -/
lemma mem_of_combination {s : Finset C} (hs : ∀ c ∈ s, IsGroupLikeElem k c)
    (ind : LinearIndepOn k id (s : Set C)) {g : C} (hg : IsGroupLikeElem k g) (l : C → k)
    (hl : g = ∑ c ∈ s, l c • c) : g ∈ s := by
  classical
  -- the elements `gᵢ ⊗ gⱼ` are independent
  have ind2 := ind.tmul_of_isDomain ind
  rw [← Finset.coe_product, linearIndepOn_finset_iff] at ind2
  -- `∑ λᵢλⱼ gᵢ ⊗ gⱼ = g ⊗ g = Δ(g) = ∑ λᵢ gᵢ ⊗ gᵢ`
  have h1 : ∑ p ∈ s ×ˢ s, (l p.1 * l p.2) • (p.1 ⊗ₜ[k] p.2) = g ⊗ₜ[k] g := by
    rw [Finset.sum_product]
    conv_rhs => rw [hl]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
    exact Finset.sum_comm
  have h2 : ∑ p ∈ s ×ˢ s, (if p.1 = p.2 then l p.1 else 0) • (p.1 ⊗ₜ[k] p.2) = g ⊗ₜ[k] g := by
    rw [Finset.sum_product, ← hg.comul_eq_tmul_self]
    conv_rhs => rw [hl, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp [ite_smul, hc, (hs c hc).comul_eq_tmul_self]
  have key := ind2 (fun p => l p.1 * l p.2 - if p.1 = p.2 then l p.1 else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib, id]
    rw [h1, h2, sub_self])
  -- as `g ≠ 0`, some `λᵢ` is not `0`
  have hg0 : g ≠ 0 := by
    rintro rfl
    simpa using hg.counit_eq_one
  obtain ⟨c, hc, hlc⟩ : ∃ c ∈ s, l c ≠ 0 := by
    by_contra! h
    exact hg0 (hl.trans (Finset.sum_eq_zero fun c hc => by rw [h c hc, zero_smul]))
  -- `λᵢ² = λᵢ`, so this one is `1`; `λᵢλⱼ = 0`, so the others are `0`
  have one : l c = 1 := by
    have h := key (c, c) (by simp [hc])
    rw [ite_eq_left rfl] at h
    exact mul_left_cancel₀ hlc (by rw [mul_one]; exact sub_eq_zero.1 h)
  have others : ∀ d ∈ s, d ≠ c → l d = 0 := by
    intro d hd hdc
    have h := key (c, d) (by simp [hc, hd])
    rw [ite_eq_right (Ne.symm hdc), sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hlc
  rw [Finset.sum_eq_single_of_mem c hc (fun d hd hdc => by rw [others d hd hdc, zero_smul]), one,
    one_smul] at hl
  exact hl ▸ hc

/-- Part (a). A dependent set with as few elements as possible does not exist. -/
theorem independent : LinearIndepOn k id {c : C | IsGroupLikeElem k c} := by
  classical
  rw [linearIndepOn_iff_linearIndepOn_finset]
  by_contra! hne
  obtain ⟨t0, ht0, hd0⟩ := hne
  -- take a dependent set with as few elements as possible
  obtain ⟨t, ⟨ht, hd⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun t : Finset C => (t : Set C) ⊆ {c | IsGroupLikeElem k c} ∧ ¬ LinearIndepOn k id (t : Set C))
    Finset.card ⟨t0, ht0, hd0⟩
  -- one of its elements is a combination of the others
  obtain ⟨g, hgt, hspan⟩ : ∃ g ∈ t, g ∈ Submodule.span k ((t.erase g : Finset C) : Set C) := by
    by_contra! h
    refine hd ((linearIndepOn_iff_notMem_span).2 fun g hg => ?_)
    simpa using h g hg
  -- the others are independent
  have ind : LinearIndepOn k id ((t.erase g : Finset C) : Set C) := by
    by_contra hdep
    have hsub : ((t.erase g : Finset C) : Set C) ⊆ {c | IsGroupLikeElem k c} :=
      fun c hc => ht (Finset.mem_of_mem_erase hc)
    have := hmin ⟨hsub, hdep⟩ (Finset.card_erase_le)
    have := Finset.card_erase_lt_of_mem hgt
    omega
  obtain ⟨l, -, hl⟩ := Submodule.mem_span_finset.1 hspan
  exact Finset.notMem_erase g t (mem_of_combination
    (fun c hc => ht (Finset.mem_of_mem_erase hc)) ind (ht hgt) l hl.symm)
end Coalgebra

section Hopf
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- The set `G(H)` of the group-like elements. -/
abbrev G : Type _ := {g : H // IsGroupLikeElem k g}

variable {k H}

/-- `1` is group-like. -/
lemma one_mem : IsGroupLikeElem k (1 : H) :=
  ⟨Bialgebra.counit_one, by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩

/-- `Δ(gh) = Δ(g)Δ(h) = gh ⊗ gh` and `ε(gh) = 1`. -/
lemma mul_mem {g h : H} (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h) :
    IsGroupLikeElem k (g * h) :=
  ⟨by rw [Bialgebra.counit_mul, hg.counit_eq_one, hh.counit_eq_one, one_mul],
    by rw [Bialgebra.comul_mul, hg.comul_eq_tmul_self, hh.comul_eq_tmul_self,
      Algebra.TensorProduct.tmul_mul_tmul]⟩

/-- The one term of `Δ(g) = g ⊗ g`. -/
def reprOf {g : H} (hg : IsGroupLikeElem k g) : Coalgebra.Repr k g Unit where
  index := {()}
  left _ := g
  right _ := g
  eq := by simp [hg.comul_eq_tmul_self]

/-- `Δ(S(g)) = S(g) ⊗ S(g)` and `ε(S(g)) = 1`, by the rules for the antipode. -/
lemma antipode_mem {g : H} (hg : IsGroupLikeElem k g) : IsGroupLikeElem k (antipode k g) :=
  ⟨by rw [Antipode.counit_antipode_eq, hg.counit_eq_one],
    by rw [Antipode.comul_antipode_rev (reprOf hg)]; simp [reprOf]⟩

/-- `S(g) g = 1`. -/
lemma antipode_mul_self {g : H} (hg : IsGroupLikeElem k g) : antipode k g * g = 1 := by
  simpa [Shared.conv_repr _ _ (reprOf hg), reprOf, hg.counit_eq_one] using
    LinearMap.congr_fun (Shared.antipode_conv_id (k := k) (H := H)) g

/-- `g S(g) = 1`. -/
lemma mul_antipode_self {g : H} (hg : IsGroupLikeElem k g) : g * antipode k g = 1 := by
  simpa [Shared.conv_repr _ _ (reprOf hg), reprOf, hg.counit_eq_one] using
    LinearMap.congr_fun (Shared.id_conv_antipode (k := k) (H := H)) g

/-- The group `G(H)`. -/
noncomputable instance group : Group (G k H) where
  mul g h := ⟨g.1 * h.1, mul_mem g.2 h.2⟩
  one := ⟨1, one_mem⟩
  inv g := ⟨antipode k g.1, antipode_mem g.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (antipode_mul_self a.2)

/-- The inclusion of `G(H)`. -/
def incl (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] : G k H →* H where
  toFun g := g.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The linear map `k[G(H)] → H`, a homomorphism of algebras. -/
noncomputable def groupAlgebraMap (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    MonoidAlgebra k (G k H) →ₐ[k] H := MonoidAlgebra.lift k H (G k H) (incl k H)

lemma groupAlgebraMap_single (g : G k H) (r : k) :
    groupAlgebraMap k H (MonoidAlgebra.single g r) = r • g.1 := by
  simp [groupAlgebraMap, MonoidAlgebra.lift_single, incl]
end Hopf

/-- **ring.hopf.group-like.proof.** (a) The group-like elements of a coalgebra are linearly
independent. (b) Those of a Hopf algebra form a group with the product of `H`, and `S(g)` is the
inverse of `g`. The linear map `k[G(H)] → H` that is the identity on `G(H)` is an injective
homomorphism of bialgebras. -/
theorem groupLike (k : Type*) [Field k] :
    (∀ (C : Type*) [AddCommGroup C] [Module k C] [Coalgebra k C],
      LinearIndependent k (fun c : {c : C // IsGroupLikeElem k c} => (c : C))) ∧
    (∀ (H : Type*) [Ring H] [HopfAlgebra k H],
      ∃ _ : Group {g : H // IsGroupLikeElem k g},
        (∀ g h : {g : H // IsGroupLikeElem k g}, ((g * h : {g : H // IsGroupLikeElem k g}) : H)
          = g * h) ∧
        ((1 : {g : H // IsGroupLikeElem k g}) : H) = 1 ∧
        (∀ g : {g : H // IsGroupLikeElem k g},
          ((g⁻¹ : {g : H // IsGroupLikeElem k g}) : H) = antipode k (g : H)) ∧
        ∃ φ : MonoidAlgebra k {g : H // IsGroupLikeElem k g} →ₐc[k] H,
          (∀ g : {g : H // IsGroupLikeElem k g}, φ (MonoidAlgebra.single g 1) = g) ∧
          Function.Injective φ) := by
  refine ⟨fun C _ _ _ => independent, fun H _ _ => ⟨group, fun _ _ => rfl, rfl, fun _ => rfl, ?_⟩⟩
  refine ⟨BialgHom.ofAlgHom (groupAlgebraMap k H) ?_ ?_, ?_, ?_⟩
  · refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
    simp [groupAlgebraMap_single, g.2.counit_eq_one]
  · refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
    simp [groupAlgebraMap_single, g.2.comul_eq_tmul_self]
  · intro g
    simpa using groupAlgebraMap_single g 1
  · -- injective by part (a)
    have ind : LinearIndependent k (fun c : G k H => (c : H)) := independent
    intro a b hab
    apply (MonoidAlgebra.coeffLinearEquiv (M := G k H) (S := k) k).injective
    apply ind
    have e : ∀ a : MonoidAlgebra k (G k H), groupAlgebraMap k H a
        = Finsupp.linearCombination k (fun c : G k H => (c : H)) a.coeff := by
      intro a
      simp [groupAlgebraMap, MonoidAlgebra.lift_apply, Finsupp.linearCombination_apply, incl]
    exact (e a).symm.trans (Eq.trans hab (e b))

end Arche.Lessons.HopfAlgebras.GroupLike
