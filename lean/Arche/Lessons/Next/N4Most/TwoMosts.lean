import Arche.Lessons.RealLine.Compact
import Arche.Lessons.Next.N4Most.Cover
import Arche.Lessons.Next.N4Most.Baire

/-!
The line is the union of a meagre set and a set of length zero: umbrellas over the fractions.
-/

open Set Filter Topology

namespace Arche.Lessons.Next.N4Most.TwoMosts

open Cover Baire

/-- The left end of the interval with the centre `q k` and the length `2⁻⁽ᵏ⁺¹⁺ᵐ⁾`; the list `q` is
counted from `0`. -/
noncomputable def left (q : ℕ → ℚ) (m k : ℕ) : ℝ := q k - (1 / 2) ^ (k + 1 + m) / 2

/-- The right end. -/
noncomputable def right (q : ℕ → ℚ) (m k : ℕ) : ℝ := q k + (1 / 2) ^ (k + 1 + m) / 2

/-- The union `U_m` of the umbrellas. -/
noncomputable def umbrellas (q : ℕ → ℚ) (m : ℕ) : Set ℝ := ⋃ k, Ioo (left q m k) (right q m k)

/-- The set `B`, the intersection of all `U_m` with `m ≥ 1`. -/
noncomputable def common (q : ℕ → ℚ) : Set ℝ := ⋂ m ∈ Ici 1, umbrellas q m

lemma length_eq (q : ℕ → ℚ) (m k : ℕ) : right q m k - left q m k = (1 / 2) ^ (k + 1 + m) := by
  unfold right left; ring

lemma left_lt_right (q : ℕ → ℚ) (m k : ℕ) : left q m k < right q m k := by
  have h : (0 : ℝ) < (1 / 2) ^ (k + 1 + m) := by positivity
  linarith [length_eq q m k]

/-- The lengths of the intervals of `U_m` have the sum `2⁻ᵐ`. -/
lemma sum_lengths (q : ℕ → ℚ) (m : ℕ) :
    HasSum (fun k => right q m k - left q m k) ((1 / 2 : ℝ) ^ m) := by
  have h := hasSum_geometric_two.mul_right ((1 / 2 : ℝ) ^ (m + 1))
  have e : (2 : ℝ) * (1 / 2) ^ (m + 1) = (1 / 2) ^ m := by rw [pow_succ]; ring
  rw [e] at h
  convert h using 2 with k
  rw [length_eq, ← pow_add]
  congr 1; omega

lemma isOpen_umbrellas (q : ℕ → ℚ) (m : ℕ) : IsOpen (umbrellas q m) :=
  isOpen_iUnion fun _ => isOpen_Ioo

/-- Every rational number lies in every `U_m`. -/
lemma rat_mem {q : ℕ → ℚ} (hq : Function.Surjective q) (m : ℕ) (r : ℚ) : (r : ℝ) ∈ umbrellas q m := by
  obtain ⟨k, rfl⟩ := hq r
  have h : (0 : ℝ) < (1 / 2) ^ (k + 1 + m) := by positivity
  exact mem_iUnion.2 ⟨k, by unfold left; linarith, by unfold right; linarith⟩

/-- The closed set `ℝ \ U_m` contains no rational number, so it contains no nonempty open set. -/
lemma nowhereDense_compl {q : ℕ → ℚ} (hq : Function.Surjective q) (m : ℕ) :
    NowhereDense (umbrellas q m)ᶜ := by
  rintro ⟨V, hV, hne, hVU⟩
  rw [(isOpen_umbrellas q m).isClosed_compl.closure_eq] at hVU
  obtain ⟨r, hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hV hne
  exact hVU hr (rat_mem hq m r)

/-- Step 1: the complement of `B` is meagre. -/
lemma meagre_compl {q : ℕ → ℚ} (hq : Function.Surjective q) : Meagre (common q)ᶜ := by
  refine ⟨fun m => (umbrellas q (m + 1))ᶜ, fun m => nowhereDense_compl hq _, ?_⟩
  ext x
  simp only [common, mem_compl_iff, mem_iInter, mem_iUnion, not_forall, mem_Ici]
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨m - 1, by rwa [Nat.sub_add_cancel hm]⟩
  · rintro ⟨m, h⟩
    exact ⟨m + 1, by omega, h⟩

/-- Step 1: `B ⊆ U_m`, and the intervals of `U_m` have the sum `2⁻ᵐ` of lengths. -/
lemma common_covered (q : ℕ → ℚ) {ε : ℝ} (hε : 0 < ε) : CoveredBelow (common q) ε := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hm' : (1 / 2 : ℝ) ^ (m + 1) < ε := by
    have : (0 : ℝ) < (1 / 2) ^ m := by positivity
    rw [pow_succ]; linarith
  exact ⟨ℕ, inferInstance, left q (m + 1), right q (m + 1), left_lt_right q _,
    fun x hx => mem_iInter₂.1 hx (m + 1) (by simp), (sum_lengths q _).summable,
    by rwa [(sum_lengths q _).tsum_eq]⟩

/-- Certifies `top.most.two-mosts.proof`: the line is the union of two disjoint sets, a meagre one and
one that intervals with an arbitrarily small sum of lengths cover. No interval `[a, b]` with `a < b` is small
in one of these senses. -/
theorem two_mosts :
    (∃ A B : Set ℝ, univ = A ∪ B ∧ A ∩ B = ∅ ∧ Meagre A ∧ ∀ ε > 0, CoveredBelow B ε) ∧
      ∀ a b : ℝ, a < b → ¬ Meagre (Icc a b) ∧ ¬ ∀ ε > 0, CoveredBelow (Icc a b) ε := by
  constructor
  · obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
    exact ⟨(common q)ᶜ, common q, (compl_union_self _).symm, compl_inter_self _, meagre_compl hq,
      fun ε hε => common_covered q hε⟩
  · intro a b hab
    constructor
    · intro h
      exact not_meagre isOpen_Ioo (nonempty_Ioo.2 hab) (h.mono Ioo_subset_Icc_self)
    · intro h
      obtain ⟨ι, -, u, v, huv, hcov, hs, hlt⟩ := h (b - a) (sub_pos.2 hab)
      rcases RealLine.Compact.lengthCover hab u v huv (fun x hx => mem_iUnion.1 (hcov hx)) with h | h
      · exact h hs
      · exact lt_asymm h hlt

end Arche.Lessons.Next.N4Most.TwoMosts
