import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

namespace Arche.Lessons.MissingAlgebra.Linear.Annihilators
open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `U⁰`, the functionals that vanish on `U`. -/
def up (U : Submodule K V) : Submodule K (Dual K V) where
  carrier := {f | ∀ u ∈ U, f u = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg u hu => by rw [LinearMap.add_apply, hf u hu, hg u hu, add_zero]
  smul_mem' := fun a f hf u hu => by rw [LinearMap.smul_apply, hf u hu, smul_zero]

/-- `F₀`, the common zeros of the functionals in `F`. -/
def down (F : Submodule K (Dual K V)) : Submodule K V where
  carrier := {v | ∀ f ∈ F, f v = 0}
  zero_mem' := fun f _ => map_zero f
  add_mem' := fun hv hw f hf => by rw [map_add, hv f hf, hw f hf, add_zero]
  smul_mem' := fun a v hv f hf => by rw [map_smul, hv f hf, smul_zero]

lemma mem_up {U : Submodule K V} {f : Dual K V} : f ∈ up U ↔ ∀ u ∈ U, f u = 0 := Iff.rfl
lemma mem_down {F : Submodule K (Dual K V)} {v : V} : v ∈ down F ↔ ∀ f ∈ F, f v = 0 := Iff.rfl

variable [FiniteDimensional K V]

/-- Step 1. In a basis that extends one of `U`, the annihilator is spanned by the dual vectors of
the added part. -/
lemma upSize (U : Submodule K V) : finrank K (up U) + finrank K U = finrank K V := by
  classical
  -- A basis of `V` in two parts, the first of which is a basis of `U`.
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let e : Basis (Fin (finrank K U) ⊕ Fin (finrank K W)) K V :=
    ((finBasis K U).prod (finBasis K W)).map (prodEquivOfIsCompl U W hW)
  have first (i) : e (.inl i) = (finBasis K U i : V) := by simp [e]
  have span_first (u : U) : (u : V) = ∑ i, (finBasis K U).repr u i • e (.inl i) := by
    have h := congrArg U.subtype ((finBasis K U).sum_repr u)
    rw [map_sum] at h
    simp only [first]
    exact h.symm
  -- The functional `∑ aᵢ eᵢ*` has the value `aᵢ` at `eᵢ`, so it lies in `U⁰` iff the first
  -- coefficients vanish.
  have test (f : Dual K V) : f ∈ up U ↔ ∀ i, e.dualBasis.repr f (.inl i) = 0 := by
    simp only [Basis.dualBasis_repr]
    constructor
    · exact fun h i => h _ (first i ▸ (finBasis K U i).2)
    · intro h u hu
      rw [show u = _ from span_first ⟨u, hu⟩, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h i, smul_zero]
  -- So the other dual vectors form a basis of `U⁰`.
  let g : Fin (finrank K W) → Dual K V := fun i => e.dualBasis (.inr i)
  have li : LinearIndependent K g := e.dualBasis.linearIndependent.comp _ Sum.inr_injective
  have sp : span K (Set.range g) = up U := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact (test _).mpr fun j => by simp [g, Basis.repr_self]
    · intro f hf
      rw [← e.dualBasis.sum_repr f, Fintype.sum_sum_type]
      refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun i _ => ?_)
      · rw [(test f).mp hf i, zero_smul]; exact zero_mem _
      · exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  rw [← sp, finrank_span_eq_card li, finrank_eq_card_basis e, Fintype.card_sum]
  simp [add_comm]

omit [FiniteDimensional K V] in
/-- Step 2, surjectivity. A proper image would have a nonzero annihilator, that is, a relation
between the functionals. -/
lemma onto {s : ℕ} (f : Fin s → Dual K V) (li : LinearIndependent K f) :
    LinearMap.range (LinearMap.pi f) = ⊤ := by
  by_contra ne
  have lt := finrank_lt ne
  have size := upSize (LinearMap.range (LinearMap.pi f))
  obtain ⟨⟨c, hc⟩, nz⟩ := (finrank_pos_iff_exists_ne_zero (R := K)
    (M := up (LinearMap.range (LinearMap.pi f)))).mp (by omega)
  -- In the standard basis `c` is `(x₁, …, xₛ) ↦ ∑ cᵢ xᵢ`.
  have form (x : Fin s → K) : c x = ∑ i, x i * c (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have rel : ∑ i, c (Pi.single i 1) • f i = 0 := by
    ext v
    have h := hc (LinearMap.pi f v) ⟨v, rfl⟩
    rw [form] at h
    rw [LinearMap.sum_apply, LinearMap.zero_apply, ← h]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, LinearMap.pi_apply]
  have zero := Fintype.linearIndependent_iff.mp li _ rel
  apply nz
  apply Subtype.ext
  ext x
  change c _ = 0
  simpa using zero x

omit [FiniteDimensional K V] in
/-- A basis of a finite-dimensional subspace, as a family in the large space. -/
lemma frame (F : Submodule K V) [FiniteDimensional K F] : ∃ f : Fin (finrank K F) → V,
    LinearIndependent K f ∧ span K (Set.range f) = F := by
  refine ⟨fun i => (finBasis K F i : V), (finBasis K F).linearIndependent.map' F.subtype
    F.ker_subtype, ?_⟩
  rw [show (fun i => (finBasis K F i : V)) = F.subtype ∘ finBasis K F from rfl, Set.range_comp,
    span_image, (finBasis K F).span_eq, Submodule.map_top, range_subtype]

/-- Step 2. The map `v ↦ (f₁ v, …, fₛ v)` has the kernel `F₀` and is surjective. -/
lemma downSize (F : Submodule K (Dual K V)) : finrank K (down F) + finrank K F = finrank K V := by
  obtain ⟨f, li, sp⟩ := frame F
  have ker : LinearMap.ker (LinearMap.pi f) = down F := by
    ext v
    rw [LinearMap.mem_ker, mem_down]
    constructor
    · intro h g hg
      rw [← sp] at hg
      induction hg using span_induction with
      | mem g hg => obtain ⟨i, rfl⟩ := hg; exact congrFun h i
      | zero => rfl
      | add g g' _ _ hg hg' => rw [LinearMap.add_apply, hg, hg', add_zero]
      | smul a g _ hg => rw [LinearMap.smul_apply, hg, smul_zero]
    · exact fun h => funext fun i => h _ (sp ▸ subset_span ⟨i, rfl⟩)
  have := (LinearMap.pi f).finrank_range_add_finrank_ker
  rw [ker, onto f li, finrank_top, finrank_pi, Fintype.card_fin] at this
  omega

/-- Step 3, first half. -/
lemma downUp (U : Submodule K V) : down (up U) = U := by
  have le : U ≤ down (up U) := fun u hu f hf => hf u hu
  refine (eq_of_le_of_finrank_eq le ?_).symm
  have a := upSize U
  have b := downSize (up U)
  omega

/-- Step 3, second half. -/
lemma upDown (F : Submodule K (Dual K V)) : up (down F) = F := by
  have le : F ≤ up (down F) := fun f hf v hv => hv f hf
  refine (eq_of_le_of_finrank_eq le ?_).symm
  have a := downSize F
  have b := upSize (down F)
  omega

/-- Step 4. -/
lemma order (U W : Submodule K V) : U ≤ W ↔ up W ≤ up U := by
  constructor
  · exact fun h f hf u hu => hf u (h hu)
  · intro h
    have : down (up U) ≤ down (up W) := fun v hv f hf => hv f (h hf)
    rwa [downUp, downUp] at this

omit [FiniteDimensional K V] in
/-- Step 5, sums. -/
lemma upSum (U W : Submodule K V) : up (U ⊔ W) = up U ⊓ up W := by
  ext f
  constructor
  · exact fun h => ⟨fun u hu => h u (le_sup_left (a := U) hu),
      fun w hw => h w (le_sup_right (a := U) hw)⟩
  · rintro ⟨h, k⟩ x hx
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.mp hx
    rw [map_add, h u hu, k w hw, add_zero]

/-- Step 5, intersections, by the dimension formula for two subspaces. -/
lemma upInter (U W : Submodule K V) : up (U ⊓ W) = up U ⊔ up W := by
  have le : up U ⊔ up W ≤ up (U ⊓ W) :=
    sup_le ((order _ _).mp inf_le_left) ((order _ _).mp inf_le_right)
  refine (eq_of_le_of_finrank_eq le ?_).symm
  have a := finrank_sup_add_finrank_inf_eq (up U) (up W)
  have b := finrank_sup_add_finrank_inf_eq U W
  rw [← upSum] at a
  have := upSize U
  have := upSize W
  have := upSize (U ⊔ W)
  have := upSize (U ⊓ W)
  omega

/-- lin.further.annihilators.proof. Parts (a) to (d) in order. The last two clauses are the closing
remark of the statement: `F₀` is the annihilator of `F` in the double dual, and `U⁰⁰` is `U`, when
vectors are regarded as evaluations. -/
theorem annihilators (U W : Submodule K V) (F : Submodule K (Dual K V)) :
    (U ≤ W ↔ up W ≤ up U) ∧
    (finrank K (up U) = finrank K V - finrank K U ∧
      finrank K (down F) = finrank K V - finrank K F) ∧
    (down (up U) = U ∧ up (down F) = F ∧
      Function.Bijective (up : Submodule K V → Submodule K (Dual K V))) ∧
    (up (U ⊔ W) = up U ⊓ up W ∧ up (U ⊓ W) = up U ⊔ up W) ∧
    ((∀ v, v ∈ down F ↔ Dual.eval K V v ∈ up F) ∧
      ∀ v, Dual.eval K V v ∈ up (up U) ↔ v ∈ U) := by
  refine ⟨order U W, ⟨?_, ?_⟩, ⟨downUp U, upDown F, ?_⟩, ⟨upSum U W, upInter U W⟩, ?_, ?_⟩
  · have := upSize U; omega
  · have := downSize F; omega
  · exact Function.bijective_iff_has_inverse.mpr ⟨down, downUp, upDown⟩
  · exact fun v => Iff.rfl
  · intro v
    conv_rhs => rw [← downUp U]
    exact Iff.rfl

end Arche.Lessons.MissingAlgebra.Linear.Annihilators
