import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic

/-!
A compact Hausdorff space can be found in its ring of continuous real functions: points become maximal
ideals, and touching becomes containing.
-/

namespace Arche.Lessons.Next.N4Functions.RingKnowsSpace

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The ideal `M_x` of all functions that are `0` at `x`. -/
def M (x : X) : Ideal C(X, ℝ) where
  carrier := {f | f x = 0}
  zero_mem' := rfl
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    simp [hf, hg]
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    simp [hf]

@[simp] theorem mem_M {x : X} {f : C(X, ℝ)} : f ∈ M x ↔ f x = 0 := Iff.rfl

/-- The value at `x`, as a homomorphism of rings. -/
def value (x : X) : C(X, ℝ) →+* ℝ where
  toFun f := f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- From the test (c) for normal spaces: a function that is `0` on `B` and `1` at `x`. -/
theorem separate [CompactSpace X] [T2Space X] {B : Set X} (hB : IsClosed B) {x : X} (hx : x ∉ B) :
    ∃ f : C(X, ℝ), (∀ b ∈ B, f b = 0) ∧ f x = 1 := by
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed hB (isClosed_singleton (x := x))
    (Set.disjoint_singleton_right.2 hx)
  exact ⟨f, fun b hb => h0 hb, h1 rfl⟩

/-! ### Step 1 -/

/-- `M_x` is the kernel of a homomorphism onto the field of the real numbers, so it is maximal. -/
theorem M_isMaximal (x : X) : (M x).IsMaximal := by
  have hker : M x = RingHom.ker (value x) := rfl
  have honto : Function.Surjective (value x) := fun c => ⟨ContinuousMap.const X c, rfl⟩
  rw [hker]
  exact RingHom.ker_isMaximal_of_surjective _ honto

/-- An ideal that is contained in no `M_x` is the whole ring. -/
theorem eq_top_of_forall_not_le [CompactSpace X] (I : Ideal C(X, ℝ)) (hI : ∀ x, ¬ I ≤ M x) :
    I = ⊤ := by
  have hf : ∀ x, ∃ f ∈ I, f x ≠ 0 := fun x => by
    obtain ⟨f, hfI, hfx⟩ := not_le_iff_exists_mem_notMem.1 (hI x)
    exact ⟨f, hfI, hfx⟩
  choose f hfI hfx using hf
  -- finitely many of the neighbourhoods cover the space
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => {y | f x y ≠ 0})
    (fun x => isOpen_ne_fun (f x).continuous continuous_const)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hfx x⟩)
  -- the sum of the squares
  let g : C(X, ℝ) := ∑ x ∈ t, f x * f x
  have hgI : g ∈ I := I.sum_mem fun x _ => I.mul_mem_left _ (hfI x)
  have hpos : ∀ y, 0 < g y := fun y => by
    obtain ⟨x, hx, hxy⟩ : ∃ x ∈ t, f x y ≠ 0 := by simpa using ht (Set.mem_univ y)
    simp only [g, FunLike.coe_sum, Finset.sum_apply, mul_apply]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨x, hx, mul_self_pos.2 hxy⟩
  -- its reciprocal
  let r : C(X, ℝ) := ⟨fun y => 1 / g y, continuous_const.div g.continuous fun y => (hpos y).ne'⟩
  have hr : r * g = 1 := by
    ext y
    exact one_div_mul_cancel (hpos y).ne'
  exact (Ideal.eq_top_iff_one I).2 (hr ▸ I.mul_mem_left r hgI)

/-- Every maximal ideal is one of the ideals `M_x`. -/
theorem exists_eq_M [CompactSpace X] (I : Ideal C(X, ℝ)) (hI : I.IsMaximal) : ∃ x, M x = I := by
  by_contra h
  refine hI.ne_top (eq_top_of_forall_not_le I fun x hx => h ⟨x, ?_⟩)
  exact (hI.eq_of_le (M_isMaximal x).ne_top hx).symm

/-! ### Step 2 -/

/-- Different points have different ideals. -/
theorem M_injective [CompactSpace X] [T2Space X] : Function.Injective (M : X → Ideal C(X, ℝ)) := by
  intro x y h
  by_contra hne
  obtain ⟨f, h0, h1⟩ := separate (isClosed_singleton (x := x)) (x := y) (Ne.symm hne)
  have hf : f ∈ M x := h0 x rfl
  rw [h, mem_M, h1] at hf
  exact one_ne_zero hf

/-! ### Step 3 -/

/-- The intersection of the ideals `M_a` consists of the functions that are `0` on `A`. -/
theorem mem_inter {A : Set X} {f : C(X, ℝ)} : f ∈ ⨅ a ∈ A, M a ↔ ∀ a ∈ A, f a = 0 := by
  simp only [Ideal.mem_iInf, mem_M]

/-- A point touches `A` if and only if its ideal contains the intersection. -/
theorem mem_closure_iff_le [CompactSpace X] [T2Space X] (A : Set X) (x : X) :
    x ∈ closure A ↔ ⨅ a ∈ A, M a ≤ M x := by
  constructor
  · intro hx f hf
    have hclosed : IsClosed {y | f y = 0} := isClosed_eq f.continuous continuous_const
    exact closure_minimal (fun a ha => mem_inter.1 hf a ha) hclosed hx
  · intro h
    by_contra hx
    obtain ⟨f, h0, h1⟩ := separate isClosed_closure hx
    have hf : f ∈ M x := h (mem_inter.2 fun a ha => h0 a (subset_closure ha))
    rw [mem_M, h1] at hf
    exact one_ne_zero hf

/-! ### Step 4 -/

/-- A homeomorphism `h : X → Y` gives the isomorphism `f ↦ f ∘ h` from `C(Y)` to `C(X)`. -/
def isoOfHomeo (h : X ≃ₜ Y) : C(Y, ℝ) ≃+* C(X, ℝ) where
  toFun f := f.comp ⟨h, h.continuous⟩
  invFun f := f.comp ⟨h.symm, h.symm.continuous⟩
  left_inv f := by ext y; simp
  right_inv f := by ext x; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

section

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

/-- An isomorphism sends maximal ideals to maximal ideals, so by (a) it gives a bijection of the points
with `Φ(M_x) = M_{h(x)}`. -/
theorem exists_bijection (Φ : C(X, ℝ) ≃+* C(Y, ℝ)) :
    ∃ h : X ≃ Y, ∀ x, (M x).map (Φ : C(X, ℝ) →+* C(Y, ℝ)) = M (h x) := by
  have hmax : ∀ I : Ideal C(X, ℝ), I.IsMaximal →
      (I.map (Φ : C(X, ℝ) →+* C(Y, ℝ))).IsMaximal := fun I hI =>
    Ideal.map_isMaximal_of_equiv Φ (hp := hI)
  have hmax' : ∀ J : Ideal C(Y, ℝ), J.IsMaximal →
      (J.map (Φ.symm : C(Y, ℝ) →+* C(X, ℝ))).IsMaximal := fun J hJ =>
    Ideal.map_isMaximal_of_equiv Φ.symm (hp := hJ)
  have hback : ∀ I : Ideal C(X, ℝ),
      (I.map (Φ : C(X, ℝ) →+* C(Y, ℝ))).map (Φ.symm : C(Y, ℝ) →+* C(X, ℝ)) = I := fun I => by
    rw [Ideal.map_map]; simp
  have hforth : ∀ J : Ideal C(Y, ℝ),
      (J.map (Φ.symm : C(Y, ℝ) →+* C(X, ℝ))).map (Φ : C(X, ℝ) →+* C(Y, ℝ)) = J := fun J => by
    rw [Ideal.map_map]; simp
  choose h hh using fun x => exists_eq_M _ (hmax _ (M_isMaximal x))
  choose k hk using fun y => exists_eq_M _ (hmax' _ (M_isMaximal y))
  refine ⟨⟨h, k, fun x => M_injective ?_, fun y => M_injective ?_⟩, fun x => (hh x).symm⟩
  · rw [hk, hh, hback]
  · rw [hh, hk, hforth]

/-- `h` respects touching. -/
theorem mem_closure_image (Φ : C(X, ℝ) ≃+* C(Y, ℝ)) (h : X ≃ Y)
    (hh : ∀ x, (M x).map (Φ : C(X, ℝ) →+* C(Y, ℝ)) = M (h x)) (A : Set X) (x : X) :
    x ∈ closure A ↔ h x ∈ closure (h '' A) := by
  have hmem : ∀ (f : C(X, ℝ)) (x : X), Φ f ∈ M (h x) ↔ f ∈ M x := fun f x => by
    rw [← hh]
    constructor
    · intro hf
      obtain ⟨f', hf', he⟩ := (Ideal.mem_map_iff_of_surjective _ Φ.surjective).1 hf
      exact Φ.injective he ▸ hf'
    · exact Ideal.mem_map_of_mem _
  -- `Φ` respects intersections
  have hinter : ∀ f : C(X, ℝ), Φ f ∈ ⨅ b ∈ h '' A, M b ↔ f ∈ ⨅ a ∈ A, M a := fun f => by
    simp only [Ideal.mem_iInf, Set.forall_mem_image, hmem]
  rw [mem_closure_iff_le, mem_closure_iff_le]
  -- and inclusions
  constructor
  · intro hle g hg
    obtain ⟨f, rfl⟩ := Φ.surjective g
    exact (hmem f x).2 (hle ((hinter f).1 hg))
  · intro hle f hf
    exact (hmem f x).1 (hle ((hinter f).2 hf))

/-- An isomorphism of the rings gives a homeomorphism of the spaces with `Φ(M_x) = M_{h(x)}`. -/
theorem exists_homeo (Φ : C(X, ℝ) ≃+* C(Y, ℝ)) :
    ∃ h : X ≃ₜ Y, ∀ x, (M x).map (Φ : C(X, ℝ) →+* C(Y, ℝ)) = M (h x) := by
  obtain ⟨h, hh⟩ := exists_bijection Φ
  have key := mem_closure_image Φ h hh
  -- `h` sends closed sets to closed sets
  have h1 : IsClosedMap h := fun A hA => isClosed_of_closure_subset fun y hy => by
    obtain ⟨x, rfl⟩ := h.surjective y
    exact ⟨x, hA.closure_eq ▸ (key A x).2 hy, rfl⟩
  -- and so does its inverse
  have h2 : Continuous h := continuous_iff_isClosed.2 fun B hB =>
    isClosed_of_closure_subset fun x hx => by
      have := (key _ x).1 hx
      rwa [Set.image_preimage_eq _ h.surjective, hB.closure_eq] at this
  exact ⟨h.toHomeomorphOfContinuousClosed h2 h1, hh⟩

/-- `top.functions.ring-knows-space.proof`: for compact Hausdorff spaces (a) `x ↦ M_x` is a bijection
from the points to the maximal ideals of `C(X)`; (b) `x` lies in the closure of `A` if and only if the
intersection of the `M_a` is contained in `M_x`, where the empty intersection is the whole ring; (c) the
spaces are homeomorphic if and only if the rings are isomorphic. -/
theorem ring_knows_space :
    Set.BijOn (M : X → Ideal C(X, ℝ)) Set.univ {I | I.IsMaximal} ∧
    ((∀ (A : Set X) (x : X), x ∈ closure A ↔ ⨅ a ∈ A, M a ≤ M x) ∧
      ⨅ a ∈ (∅ : Set X), M a = ⊤) ∧
    (Nonempty (X ≃ₜ Y) ↔ Nonempty (C(X, ℝ) ≃+* C(Y, ℝ))) := by
  refine ⟨⟨fun x _ => M_isMaximal x, M_injective.injOn, fun I hI => ?_⟩,
    ⟨mem_closure_iff_le, by simp⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_eq_M I hI
    exact ⟨x, trivial, hx⟩
  · exact fun ⟨h⟩ => ⟨(isoOfHomeo h).symm⟩
  · exact fun ⟨Φ⟩ => ⟨(exists_homeo Φ).choose⟩

end

end Arche.Lessons.Next.N4Functions.RingKnowsSpace
