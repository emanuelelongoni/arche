import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Tactic.NormNum

/-! Compact slices, B 2.16 and B exercise 2.17. Separate the mathematical
use of a selector from any use of classical logic in Mathlib's foundations. -/
namespace Arche.Tube
open Set Filter
open scoped Topology

universe u v
variable {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]

/-- At every position one column works. A setting good somewhere need not work everywhere. -/
theorem rail :
    let O : Set (ℝ × ℝ) :=
      (Iio (2/3) ×ˢ Ioo (-2) 1) ∪ (Ioi (1/3) ×ˢ Ioo (-1) 2)
    IsOpen O ∧ IsOpen (Ioo (-1 : ℝ) 1) ∧ (0 : ℝ) ∈ Ioo (-1) 1 ∧
      univ ×ˢ Ioo (-1) 1 ⊆ O ∧ ((1, 3/2) ∈ O) ∧ ((0, 3/2) ∉ O) := by
  refine ⟨(isOpen_Iio.prod isOpen_Ioo).union (isOpen_Ioi.prod isOpen_Ioo), isOpen_Ioo,
    by norm_num, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨_, lo, hi⟩
    change -1 < t at lo
    change t < 1 at hi
    rcases lt_or_ge x (2/3) with left | right
    · exact Or.inl ⟨left, lt_trans (by norm_num) lo, hi⟩
    · exact Or.inr ⟨lt_of_lt_of_le (show (1 : ℝ) / 3 < 2 / 3 by norm_num) right, lo, lt_trans hi (by norm_num)⟩
  · norm_num
  · norm_num

variable {K : Set X} {z : Z} {O : Set (X × Z)}

/-- The entire list. An index is a pair, even if its first open occurs many times. -/
def Row (z : Z) (O : Set (X × Z)) :=
  {p : Set X × Set Z // IsOpen p.1 ∧ IsOpen p.2 ∧ z ∈ p.2 ∧ p.1 ×ˢ p.2 ⊆ O}

theorem listRows (ho : IsOpen O) (hz : K ×ˢ {z} ⊆ O) :
    K ⊆ ⋃ i : Row z O, i.val.1 := by
  intro x hx
  obtain ⟨A, B, ha, hb, here, dial, safe⟩ :=
    isOpen_prod_iff.mp ho x z (hz ⟨hx, rfl⟩)
  exact mem_iUnion.mpr ⟨⟨(A, B), ha, hb, dial, safe⟩, here⟩

theorem joinRows {I : Type*} (A : I → Set X) (B : I → Set Z)
    (ha : ∀ i, IsOpen (A i)) (hb : ∀ i, IsOpen (B i))
    (hz : ∀ i, z ∈ B i) (safe : ∀ i, A i ×ˢ B i ⊆ O)
    (s : Finset I) (cover : K ⊆ ⋃ i ∈ s, A i) :
    ∃ V : Set X, ∃ W : Set Z, IsOpen V ∧ IsOpen W ∧ K ⊆ V ∧ z ∈ W ∧ V ×ˢ W ⊆ O := by
  refine ⟨⋃ i ∈ s, A i, ⋂ i ∈ s, B i,
    isOpen_biUnion (fun i _ => ha i), isOpen_biInter_finset (fun i _ => hb i),
    cover, mem_iInter₂.mpr (fun i _ => hz i), ?_⟩
  intro p hp
  obtain ⟨i, hi, left⟩ := mem_iUnion₂.mp hp.1
  exact safe i ⟨left, mem_iInter₂.mp hp.2 i hi⟩

theorem widen (hc : IsCompact K) (ho : IsOpen O) (hz : K ×ˢ {z} ⊆ O) :
    ∃ V : Set X, ∃ W : Set Z, IsOpen V ∧ IsOpen W ∧ K ⊆ V ∧ z ∈ W ∧ V ×ˢ W ⊆ O := by
  obtain ⟨s, cover⟩ := hc.elim_finite_subcover (fun i : Row z O => i.val.1)
    (fun i => i.property.1) (listRows ho hz)
  exact joinRows (fun i : Row z O => i.val.1) (fun i => i.val.2)
    (fun i => i.property.1) (fun i => i.property.2.1) (fun i => i.property.2.2.1)
    (fun i => i.property.2.2.2) s cover

theorem noPairs (z : Z) (O : Set (X × Z)) :
    (⋃ i ∈ (∅ : Finset (Row z O)), i.val.1) = ∅ ∧
    (⋂ i ∈ (∅ : Finset (Row z O)), i.val.2) = univ ∧
    z ∈ (univ : Set Z) ∧ ((∅ : Set X) ×ˢ univ) ⊆ O := by
  simp

/-- Include the empty selection and take the common point inside K. -/
def Compatible (K : Set X) (F : Z → Set X) : Prop :=
  ∀ s : Finset Z, ∃ x ∈ K, ∀ i ∈ s, x ∈ F i

def IntersectionTest (K : Set X) : Prop :=
  ∀ {I : Type u} (F : I → Set X), (∀ i, IsClosed (F i)) → Compatible K F →
    ∃ x ∈ K, ∀ i, x ∈ F i

theorem finiteFailures (rule : IntersectionTest K) {I : Type u} (A : I → Set X)
    (ha : ∀ i, IsOpen (A i)) (cover : K ⊆ ⋃ i, A i) :
    ∃ s : Finset I, K ⊆ ⋃ i ∈ s, A i := by
  by_contra none
  have missed : Compatible K (fun i => (A i)ᶜ) := by
    intro s
    obtain ⟨x, hx, escaped⟩ := Set.not_subset.mp fun sub => none ⟨s, sub⟩
    exact ⟨x, hx, fun i hi here => escaped (mem_iUnion₂.mpr ⟨i, hi, here⟩)⟩
  obtain ⟨x, hx, out⟩ := rule _ (fun i => (ha i).isClosed_compl) missed
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover hx)
  exact out i hi

theorem intersectionCriterion (K : Set X) : IsCompact K ↔ IntersectionTest K := by
  constructor
  · intro hc I F closed compatible
    by_contra none
    have cover : K ⊆ ⋃ i, (F i)ᶜ := by
      intro x hx
      have fail : ¬ ∀ i, x ∈ F i := fun h => none ⟨x, hx, h⟩
      exact mem_iUnion.mpr (not_forall.mp fail)
    obtain ⟨s, small⟩ := hc.elim_finite_subcover _ (fun i => (closed i).isOpen_compl) cover
    obtain ⟨x, hx, inside⟩ := compatible s
    obtain ⟨i, hi, out⟩ := mem_iUnion₂.mp (small hx)
    exact out (inside i hi)
  · intro rule
    exact isCompact_of_finite_subcover (finiteFailures rule)

omit [TopologicalSpace X] [TopologicalSpace Z] in
theorem emptyTest (F : Z → Set X) :
    ¬ Compatible ∅ F ∧ ((∅ : Set X) ⊆ ⋃ i ∈ (∅ : Finset Z), (F i)ᶜ) := by
  refine ⟨fun h => ?_, empty_subset _⟩
  obtain ⟨_, hx, _⟩ := h ∅
  exact hx

theorem byIntersections {I : Type u} (rule : IntersectionTest K)
    (A : I → Set X) (B : I → Set Z)
    (ha : ∀ i, IsOpen (A i)) (hb : ∀ i, IsOpen (B i))
    (hz : ∀ i, z ∈ B i) (safe : ∀ i, A i ×ˢ B i ⊆ O) (cover : K ⊆ ⋃ i, A i) :
    ∃ V : Set X, ∃ W : Set Z, IsOpen V ∧ IsOpen W ∧ K ⊆ V ∧ z ∈ W ∧ V ×ˢ W ⊆ O := by
  obtain ⟨s, sub⟩ := finiteFailures rule A ha cover
  exact joinRows A B ha hb hz safe s sub

/-- Exercise B 2.17. Put the compact factor first just while applying the lemma. -/
theorem projection (hc : IsCompact (univ : Set Z)) :
    IsClosedMap (Prod.fst : X × Z → X) := by
  intro C hC
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x out
  have slice : (univ : Set Z) ×ˢ {x} ⊆ Prod.swap ⁻¹' Cᶜ := by
    rintro ⟨y, t⟩ ⟨_, ht⟩ inside
    exact out ⟨(t,y), inside, ht⟩
  obtain ⟨V, W, _, hw, all, here, safe⟩ :=
    widen hc (hC.isOpen_compl.preimage continuous_swap) slice
  refine ⟨W, ?_, hw, here⟩
  rintro t ht ⟨⟨a, y⟩, h, rfl⟩
  exact safe (show (y, a) ∈ V ×ˢ W from ⟨all (mem_univ _), ht⟩) h

def curve : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}

theorem closedCurve : IsClosed curve :=
  (isClosed_singleton (X := ℝ) (x := 1)).preimage (continuous_fst.mul continuous_snd)

theorem shadow : Prod.fst '' curve = ({0} : Set ℝ)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨a, y⟩, h, rfl⟩ (ha : a = 0)
    change a * y = 1 at h
    simp [ha] at h
  · intro hx
    exact ⟨(x, 1/x), show x * (1/x) = 1 by rw [one_div, mul_inv_cancel₀ hx], rfl⟩

theorem nearZero (W : Set ℝ) (hw : IsOpen W) (zero : 0 ∈ W) :
    ∃ t ∈ W, 0 < t := by
  obtain ⟨a, b, ⟨ha, hb⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hw.mem_nhds zero)
  obtain ⟨t, ht, ht'⟩ := exists_between hb
  exact ⟨t, sub ⟨ha.trans ht, ht'⟩, ht⟩

theorem failure :
    IsClosed curve ∧ Prod.fst '' curve = ({0} : Set ℝ)ᶜ ∧
    ¬ IsClosed (Prod.fst '' curve) ∧ ¬ IsClosedMap (Prod.fst : ℝ × ℝ → ℝ) ∧
    ¬ IsCompact (univ : Set ℝ) := by
  have lost : ¬ IsClosed (Prod.fst '' curve) := by
    rw [shadow, isClosed_compl_iff]
    intro h
    obtain ⟨_, here, pos⟩ := nearZero _ h rfl
    exact pos.ne' here
  have bad : ¬ IsClosedMap (Prod.fst : ℝ × ℝ → ℝ) := fun h => lost (h curve closedCurve)
  exact ⟨closedCurve, shadow, lost, bad, fun h => bad (projection h)⟩

theorem noTube :
    IsOpen (Prod.swap ⁻¹' curveᶜ) ∧ (univ : Set ℝ) ×ˢ {0} ⊆ Prod.swap ⁻¹' curveᶜ ∧
    ∀ W : Set ℝ, IsOpen W → 0 ∈ W → ∃ t ∈ W, t ≠ 0 ∧ (1/t, t) ∉ Prod.swap ⁻¹' curveᶜ := by
  refine ⟨closedCurve.isOpen_compl.preimage continuous_swap, ?_, ?_⟩
  · rintro ⟨y, t⟩ ⟨_, (ht : t = 0)⟩
    change ¬ t * y = 1
    simp [ht]
  · intro W hw zero
    obtain ⟨t, here, pos⟩ := nearZero W hw zero
    exact ⟨t, here, pos.ne', fun out => out
      (show t * (1/t) = 1 by rw [one_div, mul_inv_cancel₀ pos.ne'])⟩

variable {I : Type u} {A : I → Type v} [∀ i, TopologicalSpace (A i)]

/-- A single coordinate requires no simultaneous selection. -/
def Passes (F : Filter (∀ i, A i)) (i : I) (x : A i) : Prop :=
  ∀ U : Set (A i), IsOpen U → x ∈ U → {p | p i ∈ U} ∈ F

/-- After selection, only finitely many tests are needed for any given open. -/
theorem finiteTests (F : Filter (∀ i, A i)) (a : ∀ i, A i)
    (passes : ∀ i, Passes F i (a i)) : F ≤ 𝓝 a := by
  apply le_nhds_iff.mpr
  intro O here ho
  obtain ⟨s, U, hu, inside⟩ := isOpen_pi_iff.mp ho a here
  have tests : (⋂ i ∈ s, {p : ∀ j, A j | p i ∈ U i}) ∈ F :=
    (biInter_finset_mem s).mpr fun i hi => passes i _ (hu i hi).1 (hu i hi).2
  exact mem_of_superset tests fun _ hp => inside (fun i hi => mem_iInter₂.mp hp i hi)

/-- This is the first selector in the proposed extension. The filter is already given. -/
theorem assemble (F : Filter (∀ i, A i)) (localLimits : ∀ i, ∃ x, Passes F i x) :
    ∃ a : ∀ i, A i, (∀ i, Passes F i (a i)) ∧ F ≤ 𝓝 a := by
  obtain ⟨a, all⟩ := Classical.axiomOfChoice localLimits
  exact ⟨a, all, finiteTests F a all⟩

end Arche.Tube
