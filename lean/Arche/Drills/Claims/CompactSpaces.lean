import Arche.Drills.Claims.ContinuousMaps
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic

/-! Certificates for the claims on the page of `top.compact.sequential`. -/

set_option autoImplicit false

open Filter Topology
open Arche.Drills.Claims.ContinuousMaps (stringOpens mem_stringOpens)

namespace Arche.Drills.Claims.CompactSpaces

/-- The definition of the page, for a family `O` of sets that are called open: from every family of
open sets that together cover `X`, finitely many already cover `X`. -/
def CompactFor {X : Type*} (O : Set (Set X)) : Prop :=
  ∀ F ⊆ O, ⋃₀ F = Set.univ → ∃ G ⊆ F, G.Finite ∧ ⋃₀ G = Set.univ

/-- A space is compact if this holds for its open sets. For a subset `K` of a space, `Compact K`
speaks of `K` as a space of its own; see `subset`. -/
def Compact (X : Type*) [TopologicalSpace X] : Prop := CompactFor {U : Set X | IsOpen U}

/-- The definition for a subset, with open sets of the large space. -/
def CompactIn {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ F ⊆ {U : Set X | IsOpen U}, K ⊆ ⋃₀ F → ∃ G ⊆ F, G.Finite ∧ K ⊆ ⋃₀ G

/-- The definition for a subset is Mathlib's compactness of a set. -/
theorem compactIn_iff {X : Type*} [TopologicalSpace X] (K : Set X) :
    CompactIn K ↔ IsCompact K := by
  constructor
  · intro h
    refine isCompact_of_finite_subcover fun {ι} U hU hK => ?_
    obtain ⟨G, hG, hf, hc⟩ := h (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hU i)
      (by rwa [Set.sUnion_range])
    obtain ⟨t, rfl⟩ := (Set.subset_range_iff_exists_image_eq.mp hG)
    obtain ⟨s, -, he⟩ := Set.exists_subset_bijOn t U
    have hsf : s.Finite := Set.Finite.of_finite_image (he.image_eq ▸ hf) he.injOn
    refine ⟨hsf.toFinset, fun x hx => ?_⟩
    obtain ⟨V, hV, hxV⟩ := hc hx
    rw [← he.image_eq] at hV
    obtain ⟨i, hi, rfl⟩ := hV
    exact Set.mem_biUnion (by simpa using hi) hxV
  · intro h F hF hK
    obtain ⟨G, hG, hf, hc⟩ := h.elim_finite_subcover_image (b := F) (c := id) hF
      (by simpa [Set.sUnion_eq_biUnion] using hK)
    exact ⟨G, hG, hf, by rwa [Set.sUnion_eq_biUnion]⟩

/-- The definition of the page is Mathlib's compactness of a space. -/
theorem compact_iff (X : Type*) [TopologicalSpace X] : Compact X ↔ CompactSpace X := by
  rw [← isCompact_univ_iff, ← compactIn_iff]
  simp only [Compact, CompactFor, CompactIn, Set.univ_subset_iff]

/-- A subset is compact as a space of its own exactly when it is compact in Mathlib's sense. -/
theorem compact_coe_iff {X : Type*} [TopologicalSpace X] (K : Set X) :
    Compact K ↔ IsCompact K := by
  rw [compact_iff, isCompact_iff_compactSpace]

/-- `top.compact.sequential#subset`: `K` with the sets `K ∩ U` for `U` open in `X` as open sets is
compact exactly when from every family of open sets of `X` whose union contains `K` finitely many
have a union that contains `K`. These are the open sets of `K` as a space of its own. -/
theorem subset {X : Type*} [TopologicalSpace X] (K : Set X) :
    {A : Set K | IsOpen A} = {A | ∃ U : Set X, IsOpen U ∧ (↑) '' A = K ∩ U} ∧
    (CompactFor {A : Set K | ∃ U : Set X, IsOpen U ∧ (↑) '' A = K ∩ U} ↔
      ∀ F ⊆ {U : Set X | IsOpen U}, K ⊆ ⋃₀ F → ∃ G ⊆ F, G.Finite ∧ K ⊆ ⋃₀ G) := by
  have e : {A : Set K | IsOpen A} = {A | ∃ U : Set X, IsOpen U ∧ (↑) '' A = K ∩ U} := by
    ext A
    refine isOpen_induced_iff.trans (exists_congr fun U => and_congr_right fun _ => ?_)
    rw [← Subtype.image_preimage_coe, Subtype.val_injective.image_injective.eq_iff,
      eq_comm]
  refine ⟨e, ?_⟩
  rw [← e]
  exact (compact_coe_iff K).trans (compactIn_iff K).symm

/-- `top.compact.sequential#guards`: the shifts before midnight, the two shifts that are enough, and
the day with and without its last moment. -/
theorem guards :
    (⋃ (n : ℕ) (_ : 1 ≤ n), {t : ℝ | t ∈ Set.Ico 0 24 ∧ t < 24 - 1 / n}) = Set.Ico 0 24 ∧
    (∀ N : Set ℕ, N.Finite → (∀ n ∈ N, 1 ≤ n) →
      ¬ Set.Ico (0 : ℝ) 24 ⊆ ⋃ n ∈ N, {t : ℝ | t ∈ Set.Ico 0 24 ∧ t < 24 - 1 / n}) ∧
    (∀ U : Set ℝ, (∀ t, 24 - 2 / 60 < t → t ≤ 24 → t ∈ U) →
      Set.Icc 0 24 ⊆ U ∪ {t | t < 24 - 1 / 31}) ∧
    Compact (Set.Icc (0 : ℝ) 24) ∧ ¬ Compact (Set.Ico (0 : ℝ) 24) := by
  refine ⟨?_, ?_, ?_, (compact_coe_iff _).mpr isCompact_Icc, fun h => ?_⟩
  · ext t
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, _, h, _⟩ => h, fun h => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h.2)
    exact ⟨n + 1, by omega, h, by push_cast; linarith⟩
  · intro N hN h1 hc
    obtain ⟨m, hm⟩ := hN.bddAbove
    have hp : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hq : (1 : ℝ) / (m + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have := hc (show (24 : ℝ) - 1 / (m + 1) ∈ Set.Ico 0 24 from ⟨by linarith, by linarith⟩)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at this
    obtain ⟨n, hn, _, hlt⟩ := this
    have h2 : (n : ℝ) ≤ m := Nat.cast_le.mpr (hm hn)
    have h3 : (0 : ℝ) < n := Nat.cast_pos.mpr (h1 n hn)
    have : (1 : ℝ) / (m + 1) ≤ 1 / n := one_div_le_one_div_of_le h3 (by linarith)
    linarith
  · intro U hU t ht
    by_cases h : t < 24 - 1 / 31
    · exact Or.inr h
    · exact Or.inl (hU t (by linarith [not_lt.mp h]) ht.2)
  · have := ((compact_coe_iff _).mp h).isClosed.closure_eq
    rw [closure_Ico (by norm_num)] at this
    exact lt_irrefl _ (this ▸ Set.right_mem_Icc.mpr (by norm_num) : (24 : ℝ) ∈ Set.Ico 0 24).2

/-- The real line is not compact. -/
theorem not_compact_real : ¬ Compact ℝ := fun h =>
  not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ) ((compact_iff ℝ).mp h)

/-- The numbers with `0 < x < 1` are not compact. -/
theorem not_compact_Ioo : ¬ Compact (Set.Ioo (0 : ℝ) 1) := by
  intro h
  have := ((compact_coe_iff _).mp h).isClosed.closure_eq
  rw [closure_Ioo (by norm_num)] at this
  exact lt_irrefl _ (this ▸ Set.right_mem_Icc.mpr (by norm_num) : (1 : ℝ) ∈ Set.Ioo 0 1).2

/-- `top.compact.sequential#table`, line by line. -/
theorem table :
    (∀ (X : Type*) [Finite X] [TopologicalSpace X], Compact X) ∧
    (Compact {x : ℝ | (∃ n : ℕ, 1 ≤ n ∧ x = 1 / n) ∨ x = 0} ∧
      ¬ Compact {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / n}) ∧
    Compact (Set.Icc (0 : ℝ) 1) ∧
    (¬ Compact ℝ ∧ (⋃ (n : ℕ) (_ : 1 ≤ n), Set.Ioo (-n : ℝ) n) = Set.univ ∧
      ∀ N : Set ℕ, N.Finite → (⋃ n ∈ N, Set.Ioo (-n : ℝ) n) ≠ Set.univ) ∧
    CompactFor stringOpens ∧
    ∀ (F : Set (Set (ℕ → Bool))) (n : ℕ) (w : ℕ → Bool),
      (¬ ∃ G ⊆ F, G.Finite ∧ {s | ∀ i < n, s i = w i} ⊆ ⋃₀ G) →
      ∃ b : Bool, ¬ ∃ G ⊆ F, G.Finite ∧ {s | (∀ i < n, s i = w i) ∧ s n = b} ⊆ ⋃₀ G := by
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun X _ _ => (compact_iff X).mpr inferInstance, ⟨(compact_coe_iff _).mpr ?_, fun h => ?_⟩,
    (compact_coe_iff _).mpr isCompact_Icc, ⟨not_compact_real, ?_, ?_⟩, ?_, ?_⟩
  · convert hlim.isCompact_insert_range using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (⟨n, hn, rfl⟩ | rfl)
      · exact Or.inr ⟨n - 1, by rw [Nat.cast_sub hn]; simp⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨n, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl ⟨n + 1, by omega, by push_cast; rfl⟩
  · obtain ⟨n, hn, h0⟩ := ((compact_coe_iff _).mp h).isClosed.mem_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨n + 1, by omega, by push_cast; rfl⟩)
    have : (0 : ℝ) < 1 / n := one_div_pos.mpr (Nat.cast_pos.mpr hn)
    exact this.ne h0
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have h0 : (0 : ℝ) < n := (abs_nonneg x).trans_lt hn
    exact Set.mem_iUnion₂.mpr ⟨n, Nat.cast_pos.mp h0, abs_lt.mp hn⟩
  · intro N hN he
    obtain ⟨m, hm⟩ := hN.bddAbove
    obtain ⟨n, hn, h⟩ := Set.mem_iUnion₂.mp (he ▸ Set.mem_univ (m : ℝ))
    exact absurd (Nat.cast_lt.mp h.2) (not_lt.mpr (hm hn))
  · have : stringOpens = {U | IsOpen U} := Set.ext mem_stringOpens
    rw [this]
    exact (compact_iff (ℕ → Bool)).mpr inferInstance
  · intro F n w h
    by_contra hb
    push Not at hb
    obtain ⟨G, g1, g2, g3⟩ := hb false
    obtain ⟨H, h1, h2, h3⟩ := hb true
    refine h ⟨G ∪ H, Set.union_subset g1 h1, g2.union h2, fun s hs => ?_⟩
    rw [Set.sUnion_union]
    cases hsn : s n
    · exact Or.inl (g3 ⟨hs, hsn⟩)
    · exact Or.inr (h3 ⟨hs, hsn⟩)

/-- `top.compact.sequential#move`: a bound, a largest value, and where the proof breaks. The parts
that do not need compactness are stated without it, so that the assumption "no point has a largest
value" is not contradictory where it is made. -/
theorem move :
    (∀ (X : Type*) [TopologicalSpace X] (f : X → ℝ), Continuous f →
      (∀ x, IsOpen {z | |f z - f x| < 1} ∧ x ∈ {z | |f z - f x| < 1}) ∧
      (Compact X → ∃ M, ∀ x, f x < M) ∧
      ((¬ ∃ y, ∀ x, f x ≤ f y) →
        (∀ y, IsOpen {x | f x < f y}) ∧ (⋃ y, {x | f x < f y}) = Set.univ) ∧
      (∀ Y : Set X, Y.Finite → Y.Nonempty → ∃ y ∈ Y, ∀ z ∈ Y, y ∉ {x | f x < f z}) ∧
      (Compact X → Nonempty X → ∃ y, ∀ x, f x ≤ f y)) ∧
    (⋃ y : Set.Ioo (0 : ℝ) 1, {x : Set.Ioo (0 : ℝ) 1 | (x : ℝ) < y}) = Set.univ ∧
    ∀ Y : Set (Set.Ioo (0 : ℝ) 1), Y.Finite →
      (⋃ y ∈ Y, {x : Set.Ioo (0 : ℝ) 1 | (x : ℝ) < y}) ≠ Set.univ := by
  refine ⟨fun X _ f hf => ⟨fun x => ⟨?_, by simp⟩, fun h => ?_, fun h => ⟨fun y => ?_, ?_⟩,
    fun Y hY hne => ?_, fun h _ => ?_⟩, ?_, fun Y hY he => ?_⟩
  · exact isOpen_lt (hf.sub continuous_const).abs continuous_const
  · have := (compact_iff X).mp h
    obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
    exact ⟨M + 1, fun x => (hM ⟨x, rfl⟩).trans_lt (lt_add_one M)⟩
  · exact isOpen_lt hf continuous_const
  · push Not at h
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (h x)
  · obtain ⟨y, hy, h⟩ := hY.exists_maximalFor f Y hne
    exact ⟨y, hy, fun z hz hlt => absurd (h hz (le_of_lt hlt)) (not_le.mpr hlt)⟩
  · have := (compact_iff X).mp h
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
    exact ⟨y, fun x => hy (Set.mem_univ x)⟩
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    obtain ⟨y, h1, h2⟩ := exists_between x.2.2
    exact ⟨⟨y, x.2.1.trans h1, h2⟩, h1⟩
  · rcases Y.eq_empty_or_nonempty with rfl | hne
    · have := he ▸ Set.mem_univ (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Ioo (0 : ℝ) 1)
      simp at this
    · obtain ⟨y, hy, h⟩ := hY.exists_maximalFor id Y hne
      obtain ⟨z, hz, hlt⟩ := Set.mem_iUnion₂.mp (he ▸ Set.mem_univ y)
      have hlt : y < z := hlt
      exact absurd (h hz hlt.le) (not_le.mpr hlt)

/-- `top.compact.sequential#places`: a space is compact exactly when every family of open sets that
has a member around each point, contains the empty set and contains with two members their union has
the whole space as a member. -/
theorem places {X : Type*} [TopologicalSpace X] :
    (∀ F ⊆ {U : Set X | IsOpen U}, ⋃₀ F = Set.univ → ∃ G ⊆ F, G.Finite ∧ ⋃₀ G = Set.univ) ↔
    ∀ P ⊆ {U : Set X | IsOpen U}, (∀ x, ∃ U ∈ P, x ∈ U) → ∅ ∈ P →
      (∀ U ∈ P, ∀ V ∈ P, U ∪ V ∈ P) → Set.univ ∈ P := by
  constructor
  · intro h P hP hx h0 h2
    obtain ⟨G, hG, hf, hc⟩ := h P hP (Set.eq_univ_of_forall hx)
    exact hc ▸ ContinuousMaps.finite_union h0 h2 G hG hf
  · intro h F hF hc
    refine (h {U | IsOpen U ∧ ∃ G ⊆ F, G.Finite ∧ U ⊆ ⋃₀ G} (fun U hU => hU.1) (fun x => ?_)
      ⟨isOpen_empty, ∅, Set.empty_subset _, Set.finite_empty, Set.empty_subset _⟩ ?_).2.imp
      fun G hG => ⟨hG.1, hG.2.1, Set.univ_subset_iff.mp hG.2.2⟩
    · obtain ⟨U, hU, hx⟩ := (hc ▸ Set.mem_univ x : x ∈ ⋃₀ F)
      exact ⟨U, ⟨hF hU, {U}, by simpa using hU, Set.finite_singleton U, by simp⟩, hx⟩
    · rintro U ⟨hU, G, g1, g2, g3⟩ V ⟨hV, H, h1, h2, h3⟩
      refine ⟨hU.union hV, G ∪ H, Set.union_subset g1 h1, g2.union h2, ?_⟩
      rw [Set.sUnion_union]
      exact Set.union_subset_union g3 h3

/-- Finitely many balls of each radius are enough: this is Mathlib's `TotallyBounded`. -/
theorem ball (X : Type*) [MetricSpace X] :
    (∀ r > 0, ∃ C : Set X, C.Finite ∧ (⋃ c ∈ C, {x | dist x c < r}) = Set.univ) ↔
      TotallyBounded (Set.univ : Set X) := by
  rw [Metric.totallyBounded_iff]
  simp only [Set.univ_subset_iff]
  rfl

/-- `top.compact.sequential#rivals`: what the second table says about the changed definitions. -/
theorem rivals :
    (∀ (X : Type*) [TopologicalSpace X],
      ∃ F ⊆ {U : Set X | IsOpen U}, F.Finite ∧ ⋃₀ F = Set.univ) ∧
    (∀ X : Type*, (∀ F : Set (Set X), ⋃₀ F = Set.univ → ∃ G ⊆ F, G.Finite ∧ ⋃₀ G = Set.univ) ↔
      Finite X) ∧
    ((∀ r > 0, ∃ C : Set (Set.Ioo (0 : ℝ) 1), C.Finite ∧
        (⋃ c ∈ C, {x | dist x c < r}) = Set.univ) ∧ ¬ Compact (Set.Ioo (0 : ℝ) 1)) ∧
    (∀ (X : Type*) [MetricSpace X] [CompleteSpace X],
      (∀ r > 0, ∃ C : Set X, C.Finite ∧ (⋃ c ∈ C, {x | dist x c < r}) = Set.univ) →
        Compact X) ∧
    (∀ (X : Type*) [MetricSpace X], Compact X ↔
      ∀ u : ℕ → X, ∃ (x : X) (k : ℕ → ℕ), StrictMono k ∧
        Tendsto (fun n => u (k n)) atTop (𝓝 x)) ∧
    ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
      Compact K ↔ IsClosed K ∧ ∃ R : ℝ, ∀ x ∈ K, ‖x‖ ≤ R := by
  refine ⟨fun X _ => ⟨{Set.univ}, by simp, by simp, by simp⟩, fun X => ⟨fun h => ?_, fun _ F h =>
    ⟨F, subset_rfl, Set.toFinite F, h⟩⟩, ⟨(ball _).mpr ?_, not_compact_Ioo⟩, fun X _ _ h => ?_,
    fun X _ => ?_, fun n K => ?_⟩
  · obtain ⟨G, hG, hf, hc⟩ := h (Set.range fun x => {x}) (by ext x; simp)
    rw [← Set.finite_univ_iff, ← hc]
    refine hf.sUnion fun s hs => ?_
    obtain ⟨x, rfl⟩ := hG hs
    exact Set.finite_singleton x
  · rw [← totallyBounded_image_iff isUniformEmbedding_subtypeVal.isUniformInducing,
      Set.image_univ, Subtype.range_coe]
    exact totallyBounded_Ioo 0 1
  · rw [compact_iff, ← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete]
    exact ⟨(ball X).mp h, isComplete_univ⟩
  · rw [compact_iff, compactSpace_iff_seqCompactSpace]
    exact ⟨fun _ u => SeqCompactSpace.tendsto_subseq u,
      fun h => ⟨fun u _ => (h u).imp fun x hx => ⟨trivial, hx⟩⟩⟩
  · rw [compact_coe_iff, Metric.isCompact_iff_isClosed_bounded, isBounded_iff_forall_norm_le]

/-- The real numbers with the distance `|x - y|`, cut off at `1`. -/
@[instance_reducible]
noncomputable def cutOff : MetricSpace ℝ where
  dist x y := min |x - y| 1
  dist_self x := by simp
  dist_comm x y := by rw [abs_sub_comm]
  dist_triangle x y z := by
    have h := abs_sub_le x y z
    have h1 := abs_nonneg (x - y)
    have h2 := abs_nonneg (y - z)
    rcases min_cases |x - y| 1 with h3 | h3 <;> rcases min_cases |y - z| 1 with h4 | h4 <;>
      rcases min_cases |x - z| 1 with h5 | h5 <;> linarith
  eq_of_dist_eq_zero {x y} h := by
    rcases min_choice |x - y| 1 with h1 | h1
    · exact sub_eq_zero.mp (abs_eq_zero.mp (h1.symm.trans h))
    · exact absurd (h1.symm.trans h) one_ne_zero

/-- Cutting the distance off does not change the open sets. -/
theorem cutOff_isOpen (U : Set ℝ) :
    IsOpen[cutOff.toUniformSpace.toTopologicalSpace] U ↔ IsOpen U := by
  rw [@Metric.isOpen_iff ℝ cutOff.toPseudoMetricSpace, Metric.isOpen_iff]
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun y hy => h ?_⟩
    exact (min_le_left |y - x| 1).trans_lt hy
  · rintro ⟨r, hr, h⟩
    refine ⟨min r 1, lt_min hr one_pos, fun y hy => h ?_⟩
    have hy : min |y - x| 1 < min r 1 := hy
    rcases min_choice |y - x| 1 with h1 | h1 <;> rw [h1] at hy
    · exact hy.trans_le (min_le_left r 1)
    · exact absurd hy (not_lt.mpr (min_le_right r 1))

/-- `top.compact.sequential#neighbours`: closed sets with a common point, the line with a distance
that is cut off at `1`, and finitely generated ideals in a growing chain. -/
theorem neighbours :
    (∀ (X : Type*) [TopologicalSpace X], Compact X ↔
      ∀ F ⊆ {A : Set X | IsClosed A}, (∀ G ⊆ F, G.Finite → (⋂₀ G).Nonempty) → (⋂₀ F).Nonempty) ∧
    (∃ m : MetricSpace ℝ, (∀ x y, m.dist x y = min |x - y| 1) ∧
      (∀ U : Set ℝ, IsOpen[m.toUniformSpace.toTopologicalSpace] U ↔ IsOpen U) ∧
      IsClosed[m.toUniformSpace.toTopologicalSpace] (Set.univ : Set ℝ) ∧
      (∃ R, ∀ x y, m.dist x y ≤ R) ∧
      ¬ CompactFor {U : Set ℝ | IsOpen[m.toUniformSpace.toTopologicalSpace] U}) ∧
    ∀ (R : Type*) [CommRing R] (S : Set R) (I : ℕ → Ideal R), S.Finite → (∀ n, I n ≤ I (n + 1)) →
      (Ideal.span S : Set R) ⊆ ⋃ n, (I n : Set R) → ∃ n, Ideal.span S ≤ I n := by
  refine ⟨fun X _ => ⟨fun h F hF hG => ?_, fun h F hF hc => ?_⟩, ⟨cutOff, fun _ _ => rfl,
    cutOff_isOpen, @isClosed_univ ℝ cutOff.toUniformSpace.toTopologicalSpace,
    ⟨1, fun x y => min_le_right _ _⟩, fun h => ?_⟩, fun R _ S I hS hI h => ?_⟩
  · by_contra hn
    obtain ⟨G, g1, g2, g3⟩ := h (compl '' F)
      (by rintro _ ⟨A, hA, rfl⟩; exact (hF hA).isOpen_compl)
      (by rw [← Set.compl_sInter, Set.not_nonempty_iff_eq_empty.mp hn, Set.compl_empty])
    have k := hG (compl '' G) (by
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨B, hB, rfl⟩ := g1 hA
      rwa [compl_compl]) (g2.image _)
    rw [← Set.compl_sUnion, g3, Set.compl_univ] at k
    exact Set.not_nonempty_empty k
  · by_contra hn
    push Not at hn
    obtain ⟨x, hx⟩ := h (compl '' F)
      (by rintro _ ⟨A, hA, rfl⟩; exact (hF hA).isClosed_compl) (fun G hG hf => by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        refine hn (compl '' G) ?_ (hf.image _) ?_
        · rintro _ ⟨A, hA, rfl⟩
          obtain ⟨B, hB, rfl⟩ := hG hA
          rwa [compl_compl]
        · rw [← Set.compl_sInter, he, Set.compl_empty])
    rw [← Set.compl_sUnion, hc, Set.compl_univ] at hx
    exact hx
  · rw [show {U : Set ℝ | IsOpen[cutOff.toUniformSpace.toTopologicalSpace] U} = {U | IsOpen U} from
      Set.ext cutOff_isOpen] at h
    exact not_compact_real h
  · have hm : Monotone I := monotone_nat_of_le_succ hI
    choose! k hk using fun s (hs : s ∈ S) => Set.mem_iUnion.mp (h (Ideal.subset_span hs))
    obtain ⟨m, hm'⟩ := (hS.image k).bddAbove
    exact ⟨m, Ideal.span_le.mpr fun s hs => hm (hm' ⟨s, hs, rfl⟩) (hk s hs)⟩

/-- The notion of the page, in an ordered set `L` in which every family has a least upper bound
`sSup`: whenever the least upper bound of a family is `≥ c`, that of some finitely many members is
`≥ c`. -/
def CompactElement {L : Type*} [CompleteLattice L] (c : L) : Prop :=
  ∀ F : Set L, sSup F ≥ c → ∃ G ⊆ F, G.Finite ∧ sSup G ≥ c

/-- The notion of the page is Mathlib's notion of a compact element. -/
theorem compactElement_iff {L : Type*} [CompleteLattice L] (c : L) :
    CompactElement c ↔ IsCompactElement c := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  refine forall₂_congr fun F _ => ⟨fun ⟨G, h, hf, hc⟩ => ⟨hf.toFinset, by simpa using h, ?_⟩,
    fun ⟨t, h, hc⟩ => ⟨t, h, t.finite_toSet, ?_⟩⟩
  · rwa [Finset.sup_id_eq_sSup, hf.coe_toFinset]
  · rwa [ge_iff_le, ← Finset.sup_id_eq_sSup]

/-- `top.compact.sequential#compact-element`: a space `X` is compact exactly when `X` is a compact
element among its open sets, and an ideal is finitely generated exactly when it is a compact element
among the ideals. Both are ordered by inclusion, and `sSup` is the least upper bound. -/
theorem compact_element :
    (∀ (L : Type*) [CompleteLattice L] (F : Set L), IsLUB F (sSup F)) ∧
    (∀ (X : Type*) [TopologicalSpace X],
      (∀ U V : TopologicalSpace.Opens X, U ≤ V ↔ (U : Set X) ⊆ V) ∧
      ((⊤ : TopologicalSpace.Opens X) : Set X) = Set.univ ∧
      (Compact X ↔ CompactElement (⊤ : TopologicalSpace.Opens X))) ∧
    ∀ (R : Type*) [CommRing R],
      (∀ I J : Ideal R, I ≤ J ↔ (I : Set R) ⊆ J) ∧
      ∀ I : Ideal R, (∃ S : Set R, S.Finite ∧ Ideal.span S = I) ↔ CompactElement I := by
  refine ⟨fun L _ F => isLUB_sSup F, fun X _ => ⟨fun U V => Iff.rfl, rfl, ?_⟩, fun R _ =>
    ⟨fun I J => Iff.rfl, fun I => ?_⟩⟩
  · constructor
    · intro h F hF
      obtain ⟨G, hG, hf, hc⟩ := h ((↑) '' F) (by rintro _ ⟨U, -, rfl⟩; exact U.isOpen) (by
        rw [Set.sUnion_image, ← TopologicalSpace.Opens.coe_sSup, top_le_iff.mp hF]; rfl)
      obtain ⟨H, hH, rfl⟩ := Set.subset_image_iff.mp hG
      refine ⟨H, hH, Set.Finite.of_finite_image hf SetLike.coe_injective.injOn, ?_⟩
      rw [Set.sUnion_image, ← TopologicalSpace.Opens.coe_sSup] at hc
      exact (TopologicalSpace.Opens.ext hc).ge
    · intro h F hF hc
      obtain ⟨G, hG, hf, hs⟩ := h {U | (U : Set X) ∈ F} (fun x _ => by
        obtain ⟨U, hU, hx⟩ := (hc ▸ Set.mem_univ x : x ∈ ⋃₀ F)
        exact TopologicalSpace.Opens.mem_sSup.mpr ⟨⟨U, hF hU⟩, hU, hx⟩)
      refine ⟨(↑) '' G, by rintro _ ⟨U, hU, rfl⟩; exact hG hU, hf.image _, ?_⟩
      rw [Set.sUnion_image, ← TopologicalSpace.Opens.coe_sSup, top_le_iff.mp hs]
      rfl
  · rw [compactElement_iff, ← Submodule.fg_iff_compact, Submodule.fg_def]

/-- The image of a compact space is compact. -/
theorem im {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (h : Compact X)
    (hf : Continuous f) (hs : Function.Surjective f) : Compact Y := by
  have := (compact_iff X).mp h
  exact (compact_iff Y).mpr (hs.compactSpace hf)

/-- `top.compact.sequential#problems`: images of compact spaces, and closed sets in one another. -/
theorem problems :
    ((∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y), Compact X →
        Continuous f → Function.Surjective f → Compact Y) ∧
      ¬ ∃ f : Set.Icc (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1, Continuous f ∧ Function.Surjective f) ∧
    (∀ (X : Type*) [TopologicalSpace X] (F : ℕ → Set X), Compact X → (∀ n, IsClosed (F n)) →
      (∀ n, (F n).Nonempty) → (∀ n, F (n + 1) ⊆ F n) → ∃ x, ∀ n, x ∈ F n) ∧
    (∀ n : ℕ, IsClosed {x : ℝ | x ≥ n} ∧ {x : ℝ | x ≥ n}.Nonempty ∧
      {x : ℝ | x ≥ (n + 1 : ℕ)} ⊆ {x | x ≥ n}) ∧
    ¬ ∃ x : ℝ, ∀ n : ℕ, x ∈ {x : ℝ | x ≥ n} := by
  refine ⟨⟨fun _ _ _ _ => im, fun ⟨f, hf, hs⟩ => ?_⟩, fun X _ F h hc hne hd => ?_, fun n => ⟨isClosed_Ici,
    ⟨n, le_refl (n : ℝ)⟩, fun x hx => ?_⟩, fun ⟨x, hx⟩ => ?_⟩
  · have h01 : Compact (Set.Icc (0 : ℝ) 1) := (compact_coe_iff _).mpr isCompact_Icc
    exact not_compact_Ioo (im f h01 hf hs)
  · have := (compact_iff X).mp h
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hd hne
      (hc 0).isCompact hc
    exact ⟨x, Set.mem_iInter.mp hx⟩
  · exact le_trans (Nat.cast_le.mpr n.le_succ) (show ((n + 1 : ℕ) : ℝ) ≤ x from hx)
  · obtain ⟨n, hn⟩ := exists_nat_gt x
    exact absurd (hx n) (not_le.mpr hn)

end Arche.Drills.Claims.CompactSpaces
