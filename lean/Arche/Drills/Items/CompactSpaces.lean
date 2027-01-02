import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

open Topology Filter

namespace Arche.Drills.Items.CompactSpaces

/-!
Certificates for the drills of `library/drills/top.compact.sequential.yaml`.

"Compact" is Mathlib's `IsCompact` for subsets and `CompactSpace` for spaces. The theorems
`isCompact_iff_cover` and `compactSpace_iff_cover` show that this is the definition by coverings that
the drills use. A family of open sets is a set `F` of open sets, and `⋃₀ F` is its union.
-/

/-- A subset `K` of a space is compact exactly when every family of open sets that together contain
`K` has finitely many members that together contain `K`. -/
theorem isCompact_iff_cover {X : Type*} [TopologicalSpace X] (K : Set X) :
    IsCompact K ↔ ∀ F : Set (Set X), (∀ U ∈ F, IsOpen U) → K ⊆ ⋃₀ F →
      ∃ G ⊆ F, G.Finite ∧ K ⊆ ⋃₀ G := by
  constructor
  · intro h F hF hK
    rw [Set.sUnion_eq_biUnion] at hK
    obtain ⟨G, h1, h2, h3⟩ := h.elim_finite_subcover_image hF hK
    exact ⟨G, h1, h2, by rwa [Set.sUnion_eq_biUnion]⟩
  · intro h
    refine isCompact_of_finite_subcover fun {ι} U hU hK => ?_
    obtain ⟨G, h1, h2, h3⟩ := h (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hU i)
      (by rwa [Set.sUnion_range])
    have h4 : ∀ V : G, ∃ i, U i = V := fun V => h1 V.2
    choose f hf using h4
    classical
    have := h2.fintype
    refine ⟨Finset.univ.image f, fun x hx => ?_⟩
    obtain ⟨V, hV, hxV⟩ := h3 hx
    exact Set.mem_iUnion₂.2 ⟨f ⟨V, hV⟩, Finset.mem_image_of_mem f (Finset.mem_univ _),
      (hf ⟨V, hV⟩).symm ▸ hxV⟩

/-- A space is compact exactly when every family of open sets that covers it has finitely many
members that cover it. -/
theorem compactSpace_iff_cover (X : Type*) [TopologicalSpace X] :
    CompactSpace X ↔ ∀ F : Set (Set X), (∀ U ∈ F, IsOpen U) → ⋃₀ F = Set.univ →
      ∃ G ⊆ F, G.Finite ∧ ⋃₀ G = Set.univ := by
  rw [← isCompact_univ_iff, isCompact_iff_cover]
  simp only [Set.univ_subset_iff]

/-! ### Are finitely many enough? -/

/-- For each `n ≥ 1` there is an open interval that contains `1 / n` and no other `1 / m`. -/
theorem own_interval (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℝ, ∀ m : ℕ, 0 < m → ((1 / m : ℝ) ∈ Set.Ioo a b ↔ m = n) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨1 / (n + 1 / 2), 1 / (n - 1 / 2), fun m hm => ?_⟩
  have h2 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Set.mem_Ioo, one_div_lt_one_div (by linarith) h2, one_div_lt_one_div h2 (by linarith)]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < n + 1)
    have h6 : n < m + 1 := by exact_mod_cast (by linarith : (n : ℝ) < m + 1)
    omega
  · rintro rfl
    constructor <;> linarith

/-- An open set around `0` contains all but finitely many of the numbers `1 / n`. -/
theorem all_but_finitely_many_near_zero (U : Set ℝ) (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U) :
    {n : ℕ | 0 < n ∧ (1 / n : ℝ) ∉ U}.Finite := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) (hU.mem_nhds h0)
  rw [mem_map, ← Nat.cofinite_eq_atTop, mem_cofinite] at h
  exact h.subset fun n hn => hn.2

/-- The fractions from `0` to `1` come as near as one likes to `√2 / 2`. -/
theorem fraction_near (r : ℝ) (hr : 0 < r) :
    ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 ∧ |(q : ℝ) - √2 / 2| < r := by
  have h0 : 0 < √2 := by positivity
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (max_lt (by linarith : (0 : ℝ) < √2 / 2)
    (by linarith : √2 / 2 - r < √2 / 2))
  obtain ⟨h5, h6⟩ := max_lt_iff.1 h3
  exact ⟨q, h5.le, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- `√2 / 2` is not a fraction. -/
theorem not_fraction (q : ℚ) : (q : ℝ) ≠ √2 / 2 := by
  intro h
  exact irrational_sqrt_two ⟨2 * q, by push_cast; linarith⟩

/-- `top.compact.sequential/which-sets`: `0` with the numbers `1 / n`, the `x` with `0 ≤ x ≤ 1` or
`2 ≤ x ≤ 3`, and the empty set are compact. The numbers `1 / n` without `0`, and the fractions from
`0` to `1`, are not. Then the reasons: an open set around `0` contains all but finitely many `1 / n`;
two compact sets together are compact, in every space; no set at all is needed for the empty set;
each `1 / n` lies in an open interval that contains no other, and of such intervals none can be
spared; the sets of all `x` whose distance from `√2 / 2` is more than `1 / n` are open and contain all
fractions, and no finitely many of them contain the fractions from `0` to `1`. -/
theorem which_sets :
    (IsCompact {x : ℝ | x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x = 1 / n} ∧
      ¬ IsCompact {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} ∧
      IsCompact {x : ℝ | (0 ≤ x ∧ x ≤ 1) ∨ (2 ≤ x ∧ x ≤ 3)} ∧
      ¬ IsCompact {x : ℝ | (0 ≤ x ∧ x ≤ 1) ∧ ∃ q : ℚ, (q : ℝ) = x} ∧
      IsCompact (∅ : Set ℝ)) ∧
    (∀ U : Set ℝ, IsOpen U → (0 : ℝ) ∈ U → {n : ℕ | 0 < n ∧ (1 / n : ℝ) ∉ U}.Finite) ∧
    (∀ (X : Type*) [TopologicalSpace X] (K L : Set X), IsCompact K → IsCompact L →
      IsCompact (K ∪ L)) ∧
    ((∅ : Set ℝ) ⊆ ⋃₀ ∅) ∧
    (∀ n : ℕ, 0 < n → ∃ a b : ℝ, ∀ m : ℕ, 0 < m → ((1 / m : ℝ) ∈ Set.Ioo a b ↔ m = n)) ∧
    (∀ a b : ℕ → ℝ, (∀ n m : ℕ, 0 < n → 0 < m → ((1 / m : ℝ) ∈ Set.Ioo (a n) (b n) ↔ m = n)) →
      ∀ T : Set ℕ, (∀ n ∈ T, 0 < n) →
        {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} ⊆ ⋃ n ∈ T, Set.Ioo (a n) (b n) → T = {n | 0 < n}) ∧
    ((∀ n : ℕ, 0 < n → IsOpen {x : ℝ | 1 / n < |x - √2 / 2|}) ∧
      (∀ q : ℚ, ∃ n : ℕ, 0 < n ∧ (1 / n : ℝ) < |(q : ℝ) - √2 / 2|) ∧
      ∀ T : Finset ℕ, (∀ n ∈ T, 0 < n) →
        ¬ {x : ℝ | (0 ≤ x ∧ x ≤ 1) ∧ ∃ q : ℚ, (q : ℝ) = x} ⊆
          ⋃ n ∈ T, {x : ℝ | 1 / n < |x - √2 / 2|}) := by
  have spare : ∀ a b : ℕ → ℝ,
      (∀ n m : ℕ, 0 < n → 0 < m → ((1 / m : ℝ) ∈ Set.Ioo (a n) (b n) ↔ m = n)) →
      ∀ T : Set ℕ, (∀ n ∈ T, 0 < n) →
        {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} ⊆ ⋃ n ∈ T, Set.Ioo (a n) (b n) →
        T = {n | 0 < n} := by
    intro a b hab T hT hc
    refine Set.Subset.antisymm hT fun m hm => ?_
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.1 (hc ⟨m, hm, rfl⟩)
    rwa [(hab n m (hT n hn) hm).1 hx]
  have opens : ∀ n : ℕ, IsOpen {x : ℝ | 1 / n < |x - √2 / 2|} :=
    fun n => isOpen_lt continuous_const (by fun_prop)
  have cover : ∀ q : ℚ, ∃ n : ℕ, 0 < n ∧ (1 / n : ℝ) < |(q : ℝ) - √2 / 2| := by
    intro q
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 (not_fraction q)))
    exact ⟨n + 1, n.succ_pos, by exact_mod_cast hn⟩
  have few : ∀ T : Finset ℕ, (∀ n ∈ T, 0 < n) →
      ¬ {x : ℝ | (0 ≤ x ∧ x ≤ 1) ∧ ∃ q : ℚ, (q : ℝ) = x} ⊆
        ⋃ n ∈ T, {x : ℝ | 1 / n < |x - √2 / 2|} := by
    intro T hT hc
    obtain ⟨q, h0, h1, h2⟩ := fraction_near (1 / ((T.sup id : ℕ) + 1)) (by positivity)
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.1 (hc ⟨⟨h0, h1⟩, q, rfl⟩)
    have hx' : (1 / n : ℝ) < |(q : ℝ) - √2 / 2| := hx
    have h3 : (n : ℝ) ≤ (T.sup id : ℕ) := by exact_mod_cast Finset.le_sup (f := id) hn
    have h4 : (0 : ℝ) < n := by exact_mod_cast hT n hn
    have h5 : (1 : ℝ) / ((T.sup id : ℕ) + 1) ≤ 1 / n :=
      one_div_le_one_div_of_le h4 (by linarith)
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, isCompact_empty⟩, all_but_finitely_many_near_zero,
    fun X _ K L hK hL => hK.union hL, Set.empty_subset _, own_interval, spare,
    fun n _ => opens n, cover, few⟩
  · convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n - 1, by rw [Nat.cast_pred hn, sub_add_cancel]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, n.succ_pos, by push_cast; rfl⟩
  · intro h
    choose! a b hab using own_interval
    obtain ⟨T, hT, hf, hc⟩ := h.elim_finite_subcover_image (b := {n : ℕ | 0 < n})
      (c := fun n => Set.Ioo (a n) (b n)) (fun _ _ => isOpen_Ioo) (by
        rintro _ ⟨n, hn, rfl⟩
        exact Set.mem_iUnion₂.2 ⟨n, hn, (hab n hn n hn).2 rfl⟩)
    rw [spare a b (fun n m hn hm => hab n hn m hm) T hT hc] at hf
    exact Set.Ioi_infinite 0 hf
  · exact isCompact_Icc.union isCompact_Icc
  · intro h
    obtain ⟨T, hT, hf, hc⟩ := h.elim_finite_subcover_image (b := {n : ℕ | 0 < n})
      (c := fun n => {x : ℝ | 1 / n < |x - √2 / 2|}) (fun n _ => opens n) (by
        rintro _ ⟨-, q, rfl⟩
        obtain ⟨n, hn, hx⟩ := cover q
        exact Set.mem_iUnion₂.2 ⟨n, hn, hx⟩)
    exact few hf.toFinset (fun n hn => hT (hf.mem_toFinset.1 hn)) (by simpa using hc)

/-- `C` is a finite set of centres `c` with `0 ≤ c ≤ 1`, and the open intervals from `c - 1/10` to
`c + 1/10` cover all `x` with `0 ≤ x ≤ 1`. -/
def Enough (C : Finset ℝ) : Prop :=
  (∀ c ∈ C, 0 ≤ c ∧ c ≤ 1) ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ c ∈ C, c - 1 / 10 < x ∧ x < c + 1 / 10

/-- `top.compact.sequential/how-many-needed`: the smallest number of intervals that is enough is `6`.
The six centres of the explanation are enough. In every finite covering two different intervals
overlap, and the lengths add up to more than `1`; the lengths of five intervals add up to exactly
`1`. (The bound is proved with the six points `0, 1/5, …, 1`, no two of which lie in one interval.) -/
theorem how_many_needed :
    IsLeast {n : ℕ | ∃ C : Finset ℝ, Enough C ∧ C.card = n} 6 ∧
    Enough {0.05, 0.23, 0.41, 0.59, 0.77, 0.95} ∧
    (∀ C : Finset ℝ, Enough C → ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧
      (Set.Ioo (c - 1 / 10) (c + 1 / 10) ∩ Set.Ioo (d - 1 / 10) (d + 1 / 10)).Nonempty) ∧
    (∀ C : Finset ℝ, Enough C → 1 < ∑ c ∈ C, ((c + 1 / 10) - (c - 1 / 10))) ∧
    (∀ C : Finset ℝ, C.card = 5 → ∑ c ∈ C, ((c + 1 / 10) - (c - 1 / 10)) = 1) := by
  have six : Enough {0.05, 0.23, 0.41, 0.59, 0.77, 0.95} := by
    refine ⟨fun c hc => ?_, fun x h0 h1 => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      by_cases a1 : x < 0.14
      · left; constructor <;> linarith
      by_cases a2 : x < 0.32
      · right; left; constructor <;> linarith
      by_cases a3 : x < 0.5
      · right; right; left; constructor <;> linarith
      by_cases a4 : x < 0.68
      · right; right; right; left; constructor <;> linarith
      by_cases a5 : x < 0.86
      · right; right; right; right; left; constructor <;> linarith
      · right; right; right; right; right; constructor <;> linarith
  have low : ∀ C : Finset ℝ, Enough C → 6 ≤ C.card := by
    intro C hC
    have h : ∀ k ∈ Finset.range 6, ∃ c ∈ C, c - 1 / 10 < (k / 5 : ℝ) ∧ (k / 5 : ℝ) < c + 1 / 10 := by
      intro k hk
      have : (k : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      exact hC.2 _ (by positivity) (by linarith)
    choose! f hf hl hr using h
    rw [← Finset.card_range 6]
    refine Finset.card_le_card_of_injOn f hf fun i hi j hj e => ?_
    have i1 := hl i hi
    have i2 := hr i hi
    have j1 := hl j hj
    have j2 := hr j hj
    rw [e] at i1 i2
    have a : i < j + 1 := by exact_mod_cast (by linarith : (i : ℝ) < j + 1)
    have b : j < i + 1 := by exact_mod_cast (by linarith : (j : ℝ) < i + 1)
    omega
  have len : ∀ C : Finset ℝ, ∑ c ∈ C, ((c + 1 / 10) - (c - 1 / 10)) = (C.card : ℝ) / 5 := by
    intro C
    rw [Finset.sum_congr rfl fun c _ => (by ring : (c + 1 / 10) - (c - 1 / 10) = (1 / 5 : ℝ)),
      Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨⟨⟨_, six, ?_⟩, ?_⟩, six, ?_, ?_, ?_⟩
  · refine le_antisymm Finset.card_le_six (low _ six)
  · rintro _ ⟨C, hC, rfl⟩
    exact low C hC
  · intro C hC
    obtain ⟨c, hc, h1, h2⟩ := hC.2 0 le_rfl zero_le_one
    obtain ⟨d, hd, h3, h4⟩ := hC.2 (c + 1 / 10) (by linarith) (by linarith)
    refine ⟨c, hc, d, hd, by rintro rfl; linarith, ?_⟩
    obtain ⟨z, h5, h6⟩ := exists_between
      (max_lt (by linarith : c - 1 / 10 < c + 1 / 10) h3)
    obtain ⟨h7, h8⟩ := max_lt_iff.1 h5
    exact ⟨z, ⟨h7, h6⟩, h8, by linarith⟩
  · intro C hC
    have : (6 : ℝ) ≤ C.card := by exact_mod_cast low C hC
    rw [len]
    linarith
  · intro C hC
    rw [len, hC]
    norm_num

/-- `top.compact.sequential/all-but-finitely-many`: let `X` be an infinite set, and let the open sets
be the empty set and the sets that leave out only finitely many points. Then `X` is compact. Each
nonempty open set leaves out only finitely many points. These sets do form a topology on every
set. -/
theorem all_but_finitely_many :
    (∀ (X : Type*) [Infinite X] [TopologicalSpace X],
      (∀ U : Set X, IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite) → CompactSpace X) ∧
    (∀ X : Type*, ∃ T : TopologicalSpace X, ∀ U : Set X, IsOpen[T] U ↔ U = ∅ ∨ Uᶜ.Finite) := by
  constructor
  · intro X _ _ hX
    rw [compactSpace_iff_cover]
    intro F hF hc
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨U, hU, hx⟩ := Set.sUnion_eq_univ_iff.1 hc x
    have hf : Uᶜ.Finite := ((hX U).1 (hF U hU)).resolve_left (Set.nonempty_of_mem hx).ne_empty
    choose V hV hy using Set.sUnion_eq_univ_iff.1 hc
    refine ⟨insert U (V '' Uᶜ), ?_, (hf.image V).insert U, ?_⟩
    · rintro _ (rfl | ⟨y, -, rfl⟩)
      exacts [hU, hV y]
    · refine Set.sUnion_eq_univ_iff.2 fun y => ?_
      by_cases h : y ∈ U
      · exact ⟨U, Or.inl rfl, h⟩
      · exact ⟨V y, Or.inr ⟨y, h, rfl⟩, hy y⟩
  · intro X
    refine ⟨TopologicalSpace.cofinite, fun U => ?_⟩
    change (U.Nonempty → Uᶜ.Finite) ↔ _
    rw [← Set.not_nonempty_iff_eq_empty, imp_iff_not_or]

/-- If every subset of `X` is open, `X` is compact exactly when it is finite. -/
theorem discrete {X : Type*} [TopologicalSpace X] (h : ∀ U : Set X, IsOpen U) :
    CompactSpace X ↔ Finite X := by
  have : DiscreteTopology X := discreteTopology_iff_forall_isOpen.2 h
  exact ⟨fun _ => finite_of_compact_of_discrete, fun _ => inferInstance⟩

/-- `top.compact.sequential/all-sets-open`: if every subset of `X` is open, then `X` is compact
exactly when it is finite. So the other conditions fail: the whole numbers are countable and not
compact, so "always" is wrong as well, and a space with one point is compact. The single points cover
`X`, and a family of single points that covers `X` contains all of them. -/
theorem all_sets_open :
    (∀ (X : Type*) [TopologicalSpace X], (∀ U : Set X, IsOpen U) → (CompactSpace X ↔ Finite X)) ∧
    (∀ [TopologicalSpace ℤ], (∀ U : Set ℤ, IsOpen U) → Countable ℤ ∧ ¬ CompactSpace ℤ) ∧
    (∀ [TopologicalSpace Unit], (∀ U : Set Unit, IsOpen U) → CompactSpace Unit) ∧
    (∀ (X : Type*), ⋃₀ (Set.range fun x : X => ({x} : Set X)) = Set.univ ∧
      ∀ G ⊆ Set.range fun x : X => ({x} : Set X), ⋃₀ G = Set.univ →
        G = Set.range fun x : X => ({x} : Set X)) := by
  refine ⟨fun X _ h => discrete h, fun h => ⟨inferInstance, fun hc => ?_⟩, fun _ => inferInstance, fun X => ⟨?_, ?_⟩⟩
  · have : DiscreteTopology ℤ := discreteTopology_iff_forall_isOpen.2 h
    have : Finite ℤ := finite_of_compact_of_discrete
    exact not_finite ℤ
  · exact Set.sUnion_eq_univ_iff.2 fun x => ⟨{x}, ⟨x, rfl⟩, rfl⟩
  · intro G hG hc
    refine Set.Subset.antisymm hG ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨S, hS, hx⟩ := Set.sUnion_eq_univ_iff.1 hc x
    obtain ⟨y, rfl⟩ := hG hS
    obtain rfl : x = y := hx
    exact hS

/-! ### From places to the whole -/

/-- The set `U_x` of all `z > 0` for which `1 / z` is nearer than `1` to `1 / x`. -/
def near (x : Set.Ioi (0 : ℝ)) : Set (Set.Ioi (0 : ℝ)) :=
  {z | |1 / (z : ℝ) - 1 / (x : ℝ)| < 1}

/-- `top.compact.sequential/one-over-x`: on the space of all `x > 0` with `f(x) = 1 / x`, the first
two lines are right: `f` is continuous, the sets `U_x` are open, `x` lies in `U_x`, and they cover the
space. The third line is false: no finitely many of the sets `U_x` cover the space, which is not
compact. The last two lines would follow from the third: the largest of the numbers `f(x_i) + 1`
would be a bound. But `f` is not bounded. In `U_x` one has `f(z) < f(x) + 1` and `z > x / (1 + x)`, so
finitely many of the sets leave out all numbers that are small enough. -/
theorem one_over_x :
    (Continuous (fun z : Set.Ioi (0 : ℝ) => 1 / (z : ℝ)) ∧ ∀ x, IsOpen (near x)) ∧
    ((∀ x, x ∈ near x) ∧ ⋃ x, near x = Set.univ) ∧
    (∀ T : Finset (Set.Ioi (0 : ℝ)), ⋃ x ∈ T, near x ≠ Set.univ) ∧
    (∀ T : Finset (Set.Ioi (0 : ℝ)), ⋃ x ∈ T, near x = Set.univ →
      ∃ x ∈ T, (∀ y ∈ T, 1 / (y : ℝ) + 1 ≤ 1 / (x : ℝ) + 1) ∧
        ∀ z : Set.Ioi (0 : ℝ), 1 / (z : ℝ) < 1 / (x : ℝ) + 1) ∧
    (¬ CompactSpace (Set.Ioi (0 : ℝ)) ∧ ¬ ∃ M : ℝ, ∀ z : Set.Ioi (0 : ℝ), 1 / (z : ℝ) ≤ M) ∧
    (∀ x, ∀ z ∈ near x, 1 / (z : ℝ) < 1 / (x : ℝ) + 1 ∧ (x : ℝ) / (1 + x) < z) ∧
    (∀ T : Finset (Set.Ioi (0 : ℝ)), ∃ e > 0, ∀ z : Set.Ioi (0 : ℝ), (z : ℝ) < e →
      z ∉ ⋃ x ∈ T, near x) := by
  have cont : Continuous (fun z : Set.Ioi (0 : ℝ) => 1 / (z : ℝ)) :=
    continuous_const.div continuous_subtypeVal fun z => (ne_of_gt z.2)
  have op : ∀ x, IsOpen (near x) := fun x =>
    isOpen_lt (continuous_abs.comp (cont.sub continuous_const)) continuous_const
  have self : ∀ x, x ∈ near x := fun x => by simp [near]
  have cov : ⋃ x, near x = Set.univ := Set.iUnion_eq_univ_iff.2 fun x => ⟨x, self x⟩
  have bd : ∀ x, ∀ z ∈ near x, 1 / (z : ℝ) < 1 / (x : ℝ) + 1 ∧ (x : ℝ) / (1 + x) < z := by
    intro x z hz
    have hx : (0 : ℝ) < x := x.2
    have hz0 : (0 : ℝ) < z := z.2
    have hz1 : |1 / (z : ℝ) - 1 / (x : ℝ)| < 1 := hz
    have h : 1 / (z : ℝ) < 1 / (x : ℝ) + 1 := by linarith [(abs_lt.1 hz1).2]
    refine ⟨h, ?_⟩
    have e : 1 / (x : ℝ) + 1 = 1 / ((x : ℝ) / (1 + x)) := by field_simp
    rw [e] at h
    exact (one_div_lt_one_div hz0 (by positivity)).1 h
  have small : ∀ T : Finset (Set.Ioi (0 : ℝ)), ∃ e > 0, ∀ z : Set.Ioi (0 : ℝ), (z : ℝ) < e →
      z ∉ ⋃ x ∈ T, near x := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a T _ ih =>
      obtain ⟨e, he, h⟩ := ih
      have ha : (0 : ℝ) < a := a.2
      refine ⟨min e ((a : ℝ) / (1 + a)), lt_min he (by positivity), fun z hz hm => ?_⟩
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hz
      rw [Finset.set_biUnion_insert] at hm
      rcases hm with hm | hm
      · exact absurd (bd a z hm).2 (not_lt.2 h2.le)
      · exact h z h1 hm
  have third : ∀ T : Finset (Set.Ioi (0 : ℝ)), ⋃ x ∈ T, near x ≠ Set.univ := by
    intro T hT
    obtain ⟨e, he, h⟩ := small T
    exact h ⟨e / 2, half_pos he⟩ (half_lt_self he) (hT ▸ Set.mem_univ _)
  refine ⟨⟨cont, op⟩, ⟨self, cov⟩, third, ?_, ⟨?_, ?_⟩, bd, small⟩
  · intro T hT
    have hn : T.Nonempty := by
      obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 (hT ▸ Set.mem_univ (⟨1, Set.mem_Ioi.2 one_pos⟩ : Set.Ioi (0 : ℝ)))
      exact ⟨x, hx⟩
    obtain ⟨x, hx, hm⟩ := T.exists_max_image (fun y => 1 / (y : ℝ) + 1) hn
    refine ⟨x, hx, hm, fun z => ?_⟩
    obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.1 (hT ▸ Set.mem_univ z)
    exact (bd y z hz).1.trans_le (hm y hy)
  · intro hc
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover near op cov.ge
    exact third T (Set.univ_subset_iff.1 hT)
  · rintro ⟨M, hM⟩
    have h1 : (0 : ℝ) < |M| + 1 := by positivity
    have h2 := hM ⟨1 / (|M| + 1), one_div_pos.2 h1⟩
    simp only [one_div_one_div] at h2
    linarith [le_abs_self M]

/-- `top.compact.sequential/positive-everywhere`: a continuous function with positive values on a
compact space that is not empty has a positive lower bound. The sets of all `x` with `f(x) > 1 / n`
are open and cover the space, each contains those before it, and one of them is the whole space. -/
theorem positive_everywhere (X : Type*) [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (f : X → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    (∃ c > 0, ∀ x, c ≤ f x) ∧
    (∀ n : ℕ, 0 < n → IsOpen {x | 1 / (n : ℝ) < f x}) ∧
    (∀ x, ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) < f x) ∧
    (∀ m n : ℕ, 0 < m → m ≤ n → {x | 1 / (m : ℝ) < f x} ⊆ {x | 1 / (n : ℝ) < f x}) ∧
    (∃ n : ℕ, 0 < n ∧ ∀ x, 1 / (n : ℝ) < f x) := by
  have arch : ∀ x, ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) < f x := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos x)
    exact ⟨n + 1, n.succ_pos, by exact_mod_cast hn⟩
  obtain ⟨x₀, -, h₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have hm : ∀ x, f x₀ ≤ f x := fun x => h₀ (Set.mem_univ x)
  refine ⟨⟨f x₀, hpos x₀, hm⟩, fun n _ => isOpen_lt continuous_const hf, arch, ?_, ?_⟩
  · intro m n h0 hmn x hx
    have h1 : (0 : ℝ) < m := by exact_mod_cast h0
    have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact (one_div_le_one_div_of_le h1 h2).trans_lt hx
  · obtain ⟨n, h0, h1⟩ := arch x₀
    exact ⟨n, h0, fun x => h1.trans_le (hm x)⟩

/-- `top.compact.sequential/any-numbers`: positive numbers `δ(x)`, given to the points of a compact
space following no rule, need not have a positive number below them all. The example is the interval
from `0` to `1` with its ends, with `δ(x) = x` for `x > 0` and `δ(0) = 1`. What compactness does give,
for every compact space: if each point `x` also has an open set `U_x` around it, finitely many of
these cover the space, and the finitely many numbers that belong to them have a positive number below
them all. -/
theorem any_numbers :
    (¬ ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (δ : X → ℝ), (∀ x, 0 < δ x) →
      ∃ d > 0, ∀ x, d < δ x) ∧
    (CompactSpace (Set.Icc (0 : ℝ) 1) ∧
      (∀ x : Set.Icc (0 : ℝ) 1, 0 < if (x : ℝ) = 0 then (1 : ℝ) else x) ∧
      ¬ ∃ d > 0, ∀ x : Set.Icc (0 : ℝ) 1, d < if (x : ℝ) = 0 then (1 : ℝ) else x) ∧
    (∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] (δ : X → ℝ) (U : X → Set X),
      (∀ x, 0 < δ x) → (∀ x, IsOpen (U x) ∧ x ∈ U x) →
      ∃ T : Finset X, ⋃ x ∈ T, U x = Set.univ ∧ ∃ d > 0, ∀ x ∈ T, d < δ x) := by
  have pos : ∀ x : Set.Icc (0 : ℝ) 1, 0 < if (x : ℝ) = 0 then (1 : ℝ) else x := by
    intro x
    split_ifs with h
    · exact one_pos
    · exact lt_of_le_of_ne x.2.1 (Ne.symm h)
  have none : ¬ ∃ d > 0, ∀ x : Set.Icc (0 : ℝ) 1, d < if (x : ℝ) = 0 then (1 : ℝ) else x := by
    rintro ⟨d, hd, h⟩
    have h1 : 0 < min d 1 := lt_min hd one_pos
    have h2 := h ⟨min d 1, h1.le, min_le_right _ _⟩
    rw [ite_eq_right h1.ne'] at h2
    exact absurd h2 (not_lt.2 (min_le_left _ _))
  refine ⟨fun H => none (H _ _ pos), ⟨inferInstance, pos, none⟩, ?_⟩
  intro X _ _ δ U hδ hU
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hU x).1)
    fun x _ => Set.mem_iUnion.2 ⟨x, (hU x).2⟩
  refine ⟨T, Set.univ_subset_iff.1 hT, ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, -, hx⟩ := T.exists_min_image δ hn
    exact ⟨δ x / 2, half_pos (hδ x), fun y hy => (half_lt_self (hδ x)).trans_le (hx y hy)⟩

/-! ### Every, some, finitely many -/

/-- `top.compact.sequential/to-refute`: a space is not compact exactly when some family of open sets
covers it and no finitely many of its sets cover it. The other three do not do it: the interval from
`0` to `1` with its ends is compact, although it has a covering by infinitely many different open sets
and has infinitely many points; and in every space some finitely many open sets cover the space, since
the whole space is open and covers itself. -/
theorem to_refute :
    (∀ (X : Type*) [TopologicalSpace X], ¬ CompactSpace X ↔
      ∃ F : Set (Set X), (∀ U ∈ F, IsOpen U) ∧ ⋃₀ F = Set.univ ∧
        ∀ G ⊆ F, G.Finite → ⋃₀ G ≠ Set.univ) ∧
    (CompactSpace (Set.Icc (0 : ℝ) 1) ∧
      ∃ F : Set (Set (Set.Icc (0 : ℝ) 1)), F.Infinite ∧ (∀ U ∈ F, IsOpen U) ∧
        ⋃₀ F = Set.univ) ∧
    (∀ (X : Type*) [TopologicalSpace X], IsOpen (Set.univ : Set X) ∧
      ¬ ∀ G : Set (Set X), G.Finite → (∀ U ∈ G, IsOpen U) → ⋃₀ G ≠ Set.univ) ∧
    Infinite (Set.Icc (0 : ℝ) 1) := by
  have inf : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite one_pos).to_subtype
  refine ⟨fun X _ => ?_, ⟨inferInstance, {U | IsOpen U}, ?_, fun U hU => hU, ?_⟩, ?_, inf⟩
  · rw [compactSpace_iff_cover]
    push Not
    rfl
  · exact Set.infinite_of_injective_forall_mem (f := fun x : Set.Icc (0 : ℝ) 1 => ({x} : Set _)ᶜ)
      (compl_injective.comp Set.singleton_injective) fun x => by
        simp
  · exact Set.sUnion_eq_univ_iff.2 fun x => ⟨Set.univ, by simp, trivial⟩
  · intro X _
    refine ⟨isOpen_univ, fun h => ?_⟩
    exact h {Set.univ} (Set.finite_singleton _) (by simp) (by simp)

/-- `top.compact.sequential/closed-part`: a closed subset `F` of a compact space is compact. The steps
of the explanation: if open sets together contain `F`, then with the complement of `F`, which is open,
they cover the space; and if some of all these sets cover the space, then without the complement of
`F` they still contain `F`. -/
theorem closed_part (X : Type*) [TopologicalSpace X] [CompactSpace X] (F : Set X)
    (hF : IsClosed F) :
    IsCompact F ∧ IsOpen Fᶜ ∧
    (∀ C : Set (Set X), F ⊆ ⋃₀ C → ⋃₀ (insert Fᶜ C) = Set.univ) ∧
    (∀ G : Set (Set X), ⋃₀ G = Set.univ → F ⊆ ⋃₀ (G \ {Fᶜ})) := by
  refine ⟨hF.isCompact, hF.isOpen_compl, fun C hC => ?_, fun G hG x hx => ?_⟩
  · rw [Set.sUnion_insert, Set.eq_univ_iff_forall]
    exact fun x => (em (x ∈ F)).elim (fun h => Or.inr (hC h)) Or.inl
  · obtain ⟨U, hU, hxU⟩ := Set.sUnion_eq_univ_iff.1 hG x
    exact ⟨U, ⟨hU, by rintro rfl; exact hxU hx⟩, hxU⟩

/-- `top.compact.sequential/compact-part`: a compact subset need not be closed. In a space of two
points in which only the empty set and the whole space are open, each single point is compact, and its
complement is not open. If any two different points of a space lie in disjoint open sets, every
compact subset is closed. -/
theorem compact_part :
    (¬ ∀ (X : Type) [TopologicalSpace X] (K : Set X), IsCompact K → IsClosed K) ∧
    (∃ T : TopologicalSpace Bool, (∀ U : Set Bool, IsOpen[T] U ↔ U = ∅ ∨ U = Set.univ) ∧
      ∀ b : Bool, @IsCompact _ T {b} ∧ ¬ IsOpen[T] ({b}ᶜ : Set Bool)) ∧
    (∀ (X : Type*) [TopologicalSpace X],
      (∀ x y : X, x ≠ y → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) →
      ∀ K : Set X, IsCompact K → IsClosed K) := by
  have ex : ∀ b : Bool, @IsCompact _ (⊤ : TopologicalSpace Bool) {b} ∧
      ¬ IsOpen[⊤] ({b}ᶜ : Set Bool) := by
    intro b
    refine ⟨@isCompact_singleton _ ⊤ b, fun h => ?_⟩
    rcases (TopologicalSpace.isOpen_top_iff _).1 h with h | h
    · exact (h ▸ (by simp : (!b) ∈ ({b}ᶜ : Set Bool)) : (!b) ∈ (∅ : Set Bool))
    · exact (h ▸ Set.mem_univ b : b ∈ ({b}ᶜ : Set Bool)) rfl
  refine ⟨fun H => ?_, ⟨⊤, TopologicalSpace.isOpen_top_iff, ex⟩, fun X _ h K hK => ?_⟩
  · exact (ex true).2 (@IsClosed.isOpen_compl _ ⊤ _ (@H Bool ⊤ {true} (ex true).1))
  · have : T2Space X := ⟨fun x y hxy => h x y hxy⟩
    exact hK.isClosed

end Arche.Drills.Items.CompactSpaces
