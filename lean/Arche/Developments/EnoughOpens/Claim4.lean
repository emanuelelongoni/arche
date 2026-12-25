import Arche.Developments.EnoughOpens.Claim1
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false

open Set

namespace Arche.Developments.EnoughOpens.Claim4

/-!
Certificate for the claim `m4` of `dev.top.separation.compact.enough-opens`, stated in "From a point
to a set". The theorem on a point and a compact set is proved here as in the text.
-/

/-- The attempt: the union of the `V y` and the intersection of the `U y`. -/
theorem attempt {X : Type*} {x : X} {K : Set X} {U V : X → Set X} (hx : ∀ y ∈ K, x ∈ U y)
    (hy : ∀ y ∈ K, y ∈ V y) (hd : ∀ y ∈ K, U y ∩ V y = ∅) :
    K ⊆ ⋃ y ∈ K, V y ∧ x ∈ ⋂ y ∈ K, U y ∧ (⋂ y ∈ K, U y) ∩ ⋃ y ∈ K, V y = ∅ := by
  refine ⟨fun y h => mem_iUnion₂.2 ⟨y, h, hy y h⟩, mem_iInter₂.2 hx,
    eq_empty_of_forall_notMem fun z hz => ?_⟩
  obtain ⟨y, h, hv⟩ := mem_iUnion₂.1 hz.2
  exact (hd y h ▸ ⟨mem_iInter₂.1 hz.1 y h, hv⟩ : z ∈ (∅ : Set X))

/-- A point and a compact set in a Hausdorff space: finitely many pairs are enough. -/
theorem point_compact {X : Type*} [TopologicalSpace X] (h : IsHausdorff X) {K : Set X}
    (hK : IsCompactSet K) {x : X} (hx : x ∉ K) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ K ⊆ V ∧ U ∩ V = ∅ := by
  have pairs : ∀ y : K, Apart x (y : X) := fun y => h x y fun e => hx (e ▸ y.2)
  choose U V hU hV hxU hyV hd using pairs
  obtain ⟨t, ht⟩ := (isCompactSet_iff.1 hK).elim_finite_subcover V hV
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  refine ⟨⋂ y ∈ t, U y, ⋃ y ∈ t, V y, t.finite_toSet.isOpen_biInter fun y _ => hU y,
    isOpen_biUnion fun y _ => hV y, mem_iInter₂.2 fun y _ => hxU y, ht,
    eq_empty_of_forall_notMem fun z hz => ?_⟩
  obtain ⟨y, hy, hv⟩ := mem_iUnion₂.1 hz.2
  exact (hd y ▸ ⟨mem_iInter₂.1 hz.1 y hy, hv⟩ : z ∈ (∅ : Set X))

/-- A compact set in a Hausdorff space is closed. -/
theorem compact_closed {X : Type*} [TopologicalSpace X] (h : IsHausdorff X) {K : Set X}
    (hK : IsCompactSet K) : IsClosed K := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_)
  obtain ⟨U, V, hU, -, hxU, hKV, hd⟩ := point_compact h hK hx
  exact ⟨U, fun z hz hk => (hd ▸ ⟨hz, hKV hk⟩ : z ∈ (∅ : Set X)), hU, hxU⟩

/-- Every open set around 0 contains a positive number. -/
theorem positive_near {U : Set ℝ} (hU : IsOpen U) (h : 0 ∈ U) : ∃ y > 0, y ∈ U := by
  obtain ⟨r, hr, k⟩ := Rails.near_zero hU h
  exact ⟨r / 2, half_pos hr, k _ (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)⟩

theorem shrink : ⋂ y ∈ {y : ℝ | 0 < y}, Ioo (-(y / 2)) (y / 2) = {0} := by
  ext x
  simp only [mem_iInter, mem_singleton_iff, mem_ofPred_eq, mem_Ioo]
  constructor
  · intro h
    by_contra hx
    have := h |x| (abs_pos.2 hx)
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at this <;> linarith [this.1, this.2]
  · rintro rfl y hy
    constructor <;> linarith

theorem zero_not_open : ¬ IsOpen ({0} : Set ℝ) := fun h => by
  obtain ⟨y, hy, rfl⟩ := positive_near h rfl
  exact lt_irrefl _ hy

theorem positive_cover : {x : ℝ | 0 < x} = ⋃ n ∈ {n : ℕ | 1 ≤ n}, Ioo (1 / (n : ℝ)) n := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, mem_Ioo, exists_prop]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (max x (1 / x))
    have h1 : x < n := (le_max_left _ _).trans_lt hn
    have h2 : 1 / x < n := (le_max_right _ _).trans_lt hn
    exact ⟨n, by exact_mod_cast hx.trans h1, one_div_lt (by linarith) hx |>.2 h2, h1⟩
  · rintro ⟨n, hn, h, -⟩
    exact lt_trans (by positivity) h

/-- Finitely many of the intervals do not reach beyond the largest of their upper ends. -/
theorem finite_not_enough {s : Set ℕ} (hs : s.Finite) :
    ¬ {x : ℝ | 0 < x} ⊆ ⋃ n ∈ s, Ioo (1 / (n : ℝ)) n := by
  intro h
  obtain ⟨m, hm⟩ := hs.bddAbove
  have pos : (0 : ℝ) < m + 1 := by positivity
  obtain ⟨n, hn, -, k⟩ := mem_iUnion₂.1 (h (a := (m : ℝ) + 1) pos)
  have : (n : ℝ) ≤ m := by exact_mod_cast hm hn
  linarith

/-- So the set of the positive numbers is not compact. -/
theorem positive_not_compact : ¬ IsCompactSet {x : ℝ | 0 < x} := fun h => by
  obtain ⟨t, ht⟩ := (isCompactSet_iff.1 h).elim_finite_subcover
    (fun n : ℕ => Ioo (1 / (n : ℝ)) n) (fun _ => isOpen_Ioo)
    (positive_cover.subset.trans (iUnion_mono fun n => iUnion_subset fun _ => subset_rfl))
  exact finite_not_enough t.finite_toSet ht

/-- The claim `m4`. -/
theorem certificate :
    -- the attempt, in any space
    (∀ (X : Type*) (x : X) (K : Set X) (U V : X → Set X), (∀ y ∈ K, x ∈ U y) → (∀ y ∈ K, y ∈ V y) →
      (∀ y ∈ K, U y ∩ V y = ∅) →
      K ⊆ ⋃ y ∈ K, V y ∧ x ∈ ⋂ y ∈ K, U y ∧ (⋂ y ∈ K, U y) ∩ ⋃ y ∈ K, V y = ∅) ∧
    -- 0 and the positive numbers cannot be separated
    (¬ ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ {x : ℝ | 0 < x} ⊆ V ∧ U ∩ V = ∅) ∧
    -- the pairs in the example, and the intersection
    ((∀ y : ℝ, 0 < y → IsOpen (Ioo (-(y / 2)) (y / 2)) ∧ IsOpen (Ioo (y / 2) (3 * y / 2)) ∧
        0 ∈ Ioo (-(y / 2)) (y / 2) ∧ y ∈ Ioo (y / 2) (3 * y / 2) ∧
        Ioo (-(y / 2)) (y / 2) ∩ Ioo (y / 2) (3 * y / 2) = ∅) ∧
      ⋂ y ∈ {y : ℝ | 0 < y}, Ioo (-(y / 2)) (y / 2) = {0} ∧ ¬ IsOpen ({0} : Set ℝ)) ∧
    -- the positive numbers are not compact
    ({x : ℝ | 0 < x} = ⋃ n ∈ {n : ℕ | 1 ≤ n}, Ioo (1 / (n : ℝ)) n ∧
      (∀ s : Set ℕ, s.Finite → {x : ℝ | 0 < x} ≠ ⋃ n ∈ s, Ioo (1 / (n : ℝ)) n) ∧
      ¬ IsCompactSet {x : ℝ | 0 < x}) ∧
    -- a compact set in a Hausdorff space is closed
    (∀ (X : Type*) [TopologicalSpace X], IsHausdorff X → ∀ K : Set X, IsCompactSet K →
      IsClosed K) := by
  refine ⟨fun X x K U V => attempt, ?_, ⟨fun y hy => ⟨isOpen_Ioo, isOpen_Ioo, ⟨by linarith,
    by linarith⟩, ⟨by linarith, by linarith⟩, eq_empty_of_forall_notMem fun z hz =>
      lt_asymm hz.1.2 hz.2.1⟩, shrink, zero_not_open⟩, ⟨positive_cover,
    fun s hs h => finite_not_enough hs h.subset, positive_not_compact⟩,
    fun X _ h K => compact_closed h⟩
  rintro ⟨U, V, hU, -, h0, hK, hd⟩
  obtain ⟨y, hy, hyU⟩ := positive_near hU h0
  exact (hd ▸ ⟨hyU, hK hy⟩ : y ∈ (∅ : Set ℝ))

end Arche.Developments.EnoughOpens.Claim4
