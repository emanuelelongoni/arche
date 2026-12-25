import Arche.Developments.EverySetDecided.Claim2
import Arche.Lessons.First.W4Topology.CompactByNets

set_option autoImplicit false

namespace Arche.Developments.EverySetDecided.Claim3

/-!
Certificate for the claim `m3` of `dev.top.filters.compact-tests.every-set-decided`, stated in
"Asking the way to the limit" and in the proof "A limit for every decision".

The notions for filters are explained in `Claim1`. `reaches 𝓤 x` says that `𝓤` converges to `x`:
every open set around `x` belongs to `𝓤`.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Lessons.First.W4Topology.FiltersSuffice (hausdorff_unique)
open Arche.Lessons.First.W4Topology.Ultrafilters (IsUltra exists_ultra_of_proper)
open Arche.Lessons.First.W4Topology.UltrafilterLimits (compact_iff existsUnique_limit)
open Arche.Lessons.First.W4Topology.CompactByNets (compact_iff_finite_part)
open Arche.Developments.CloseEnough.Claim1

/-- If a finite union belongs to an ultrafilter, one of the sets does. -/
theorem finite_union {X : Type*} {𝓤 : Set (Set X)} (hU : IsUltra 𝓤) {E : Set (Set X)}
    (hE : E.Finite) (h : ⋃₀ E ∈ 𝓤) : ∃ A ∈ E, A ∈ 𝓤 := by
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty] at h
    exact absurd h hU.empty
  | @insert A E _ _ ih =>
    rw [sUnion_insert] at h
    rcases Claim2.splits hU h with h | h
    · exact ⟨A, mem_insert _ _, h⟩
    · obtain ⟨B, hB, hB'⟩ := ih h
      exact ⟨B, mem_insert_of_mem _ hB, hB'⟩

/-- The interval from `a` to `b`, as a part of the interval from `0` to `1`. -/
def part (a b : ℝ) : Set (Icc (0 : ℝ) 1) := {t | a ≤ t.1 ∧ t.1 ≤ b}

/-- Go to a large half, and cut again. -/
theorem halving {𝓤 : Set (Set (Icc (0 : ℝ) 1))} (hU : IsUltra 𝓤) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ ∀ k, part (a k) (a k + (1 / 2) ^ k) ∈ 𝓤 ∧
      (a (k + 1) = a k ∨ a (k + 1) = a k + (1 / 2) ^ (k + 1)) := by
  classical
  let next (k : ℕ) (a : ℝ) : ℝ :=
    if part a (a + (1 / 2) ^ (k + 1)) ∈ 𝓤 then a else a + (1 / 2) ^ (k + 1)
  let a : ℕ → ℝ := fun n => Nat.rec 0 next n
  have hs (k : ℕ) : a (k + 1) = next k (a k) := rfl
  have large (k : ℕ) : part (a k) (a k + (1 / 2) ^ k) ∈ 𝓤 := by
    induction k with
    | zero =>
      refine hU.larger _ hU.univ_mem _ fun t _ => ⟨t.2.1, ?_⟩
      change t.1 ≤ 0 + (1 / 2 : ℝ) ^ 0
      rw [pow_zero, zero_add]
      exact t.2.2
    | succ k ih =>
      rw [hs]
      by_cases h : part (a k) (a k + (1 / 2) ^ (k + 1)) ∈ 𝓤
      · simpa only [next, ite_eq_left h] using h
      · simp only [next, ite_eq_right h]
        refine (Claim2.splits hU (hU.larger _ ih _ fun t ht => ?_)).resolve_left h
        rcases le_total t.1 (a k + (1 / 2) ^ (k + 1)) with h1 | h1
        · exact .inl ⟨ht.1, h1⟩
        · refine .inr ⟨h1, ht.2.trans (le_of_eq ?_)⟩
          ring
  refine ⟨a, rfl, fun k => ⟨large k, ?_⟩⟩
  rw [hs]
  by_cases h : part (a k) (a k + (1 / 2) ^ (k + 1)) ∈ 𝓤
  · exact .inl (ite_eq_left h)
  · exact .inr (ite_eq_right h)

/-- The large intervals close in on one point, and the ultrafilter converges to it. -/
theorem halving_converges {𝓤 : Set (Set (Icc (0 : ℝ) 1))} (hU : IsUltra 𝓤) {a : ℕ → ℝ}
    (ha : ∀ k, part (a k) (a k + (1 / 2) ^ k) ∈ 𝓤 ∧
      (a (k + 1) = a k ∨ a (k + 1) = a k + (1 / 2) ^ (k + 1))) :
    ∃ x : Icc (0 : ℝ) 1, (∀ k, x ∈ part (a k) (a k + (1 / 2) ^ k)) ∧ reaches 𝓤 x := by
  have pos (k : ℕ) : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have up : Monotone a := monotone_nat_of_le_succ fun k => by
    rcases (ha k).2 with h | h <;> rw [h]
    linarith [pos (k + 1)]
  have down : Antitone fun k => a k + (1 / 2) ^ k := antitone_nat_of_succ_le fun k => by
    have e : (1 / 2 : ℝ) ^ k = (1 / 2) ^ (k + 1) + (1 / 2) ^ (k + 1) := by ring
    rcases (ha k).2 with h | h <;> rw [h, e]
    · linarith [pos (k + 1)]
    · linarith
  have below (i j : ℕ) : a i ≤ a j + (1 / 2) ^ j :=
    (up (le_max_left i j)).trans <| (le_add_of_nonneg_right (pos _).le).trans
      (down (le_max_right i j))
  have bdd : BddAbove (range a) := ⟨_, by rintro _ ⟨i, rfl⟩; exact below i 0⟩
  have h1 (k : ℕ) : a k ≤ ⨆ i, a i := le_ciSup bdd k
  have h2 (k : ℕ) : ⨆ i, a i ≤ a k + (1 / 2) ^ k := ciSup_le fun i => below i k
  -- the point lies in the interval, since each large interval contains a point of it
  have h01 : (⨆ i, a i) ∈ Icc (0 : ℝ) 1 := by
    rw [← isClosed_Icc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨t, ht⟩ := pointExists hU.proper (ha k).1
    refine ⟨t, t.2, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, h1 k, h2 k]
  refine ⟨⟨_, h01⟩, fun k => ⟨h1 k, h2 k⟩, fun W hW hx => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hx
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine hU.larger _ (ha k).1 _ fun t ht => hball ?_
  change |t.1 - ⨆ i, a i| < ε
  rw [abs_lt]
  constructor <;> linarith [ht.1, ht.2, h1 k, h2 k]

/-- The interval `(0, 1/n)` as a part of the interval `(0, 1)`. -/
def near (n : ℕ+) : Set (Ioo (0 : ℝ) 1) := {t | t.1 < 1 / (n : ℝ)}

theorem frac_pos (n : ℕ+) : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.2 (Nat.cast_pos.2 n.pos)

/-- Below each positive number there is some `1/n`. -/
theorem exists_frac {r : ℝ} (hr : 0 < r) : ∃ n : ℕ+, 1 / (n : ℝ) < r := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  exact ⟨n.succPNat, by simpa using hn⟩

/-- An ultrafilter that contains all `(0, 1/n)` converges to no point of `(0, 1)`. -/
theorem near_no_limit {𝓤 : Set (Set (Ioo (0 : ℝ) 1))} (hU : IsUltra 𝓤) (h : ∀ n, near n ∈ 𝓤) :
    ¬ ∃ x, reaches 𝓤 x := by
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := exists_frac x.2.1
  have h1 : {t : Ioo (0 : ℝ) 1 | 1 / (n : ℝ) < t.1} ∈ 𝓤 :=
    hx _ (isOpen_lt continuous_const continuous_subtypeVal) hn
  obtain ⟨t, ht, ht'⟩ := pointExists hU.proper (hU.inter _ h1 _ (h n))
  exact lt_asymm (show 1 / (n : ℝ) < t.1 from ht) ht'

theorem smaller {n m : ℕ+} (h : n ≤ m) : near m ⊆ near n := fun t ht => by
  have h1 : t.1 < 1 / (m : ℝ) := ht
  have h2 : ((n : ℕ) : ℝ) ≤ (m : ℕ) := Nat.cast_le.2 h
  exact h1.trans_le (one_div_le_one_div_of_le (Nat.cast_pos.2 n.pos) h2)

/-- There is such an ultrafilter. -/
theorem exists_near : ∃ 𝓤 : Set (Set (Ioo (0 : ℝ) 1)), IsUltra 𝓤 ∧ ∀ n, near n ∈ 𝓤 := by
  have hb : FilterBase {B | ∃ n, B = near n} := by
    refine base_of_all (fun n => ?_) fun n m => ⟨max n m, fun t ht => ⟨?_, ?_⟩⟩
    · have h0 := frac_pos n
      have h1 : 1 / (n : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.2 n.pos)]
        exact_mod_cast n.pos
      exact ⟨⟨1 / (n : ℝ) / 2, by linarith, by linarith⟩, half_lt_self h0⟩
    · exact smaller (le_max_left n m) ht
    · exact smaller (le_max_right n m) ht
  obtain ⟨𝓤, hU, hs⟩ := exists_ultra_of_proper hb.proper
  exact ⟨𝓤, hU, fun n => hs (subset_generatedBy _ ⟨n, rfl⟩)⟩

/-- A limit along a family of sets, on the real line, is described by the intervals. -/
theorem limit_iff {I : Type*} {𝓤 : Set (Set I)} (hU : IsUltra 𝓤) (x : I → ℝ) (L : ℝ) :
    HasLimit x 𝓤 L ↔ ∀ ε > 0, {n | |x n - L| < ε} ∈ 𝓤 :=
  open_iff_eps (P := fun V => x ⁻¹' V ∈ 𝓤) (fun _ _ h hV => hU.larger _ hV _ (preimage_mono h)) L

/-- A bounded function has exactly one limit along an ultrafilter: its values lie in a compact
interval. -/
theorem unique_limit {I : Type*} {𝓤 : Set (Set I)} (hU : IsUltra 𝓤) {x : I → ℝ}
    (hx : ∃ M : ℝ, ∀ n, |x n| ≤ M) : ∃! L, HasLimit x 𝓤 L := by
  obtain ⟨M, hM⟩ := hx
  obtain ⟨L, hL⟩ := compact_iff.1 (inferInstance : CompactSpace (Icc (-M) M)) _
    (hU.image fun n => (⟨x n, abs_le.1 (hM n)⟩ : Icc (-M) M))
  refine ⟨L, fun V hV hLV => hL (Subtype.val ⁻¹' V) (hV.preimage continuous_subtypeVal) hLV,
    fun L' hL' => ?_⟩
  exact hausdorff_unique (hU.image x).proper hL'
    fun V hV hLV => hL (Subtype.val ⁻¹' V) (hV.preimage continuous_subtypeVal) hLV

/-- The claim `m3`. -/
theorem certificate :
    -- ultrafilters on `[0, 1]`: large intervals of length `1, 1/2, 1/4, …`, each a half of the one
    -- before, close in on a point to which the ultrafilter converges
    (∀ 𝓤 : Set (Set (Icc (0 : ℝ) 1)), IsUltra 𝓤 → (∃ x, reaches 𝓤 x) ∧
      ∃ (a : ℕ → ℝ) (x : Icc (0 : ℝ) 1), a 0 = 0 ∧
        (∀ k, {t : Icc (0 : ℝ) 1 | a k ≤ t.1 ∧ t.1 ≤ a k + (1 / 2) ^ k} ∈ 𝓤 ∧
          (a (k + 1) = a k ∨ a (k + 1) = a k + (1 / 2) ^ (k + 1)) ∧
          a k ≤ x.1 ∧ x.1 ≤ a k + (1 / 2) ^ k) ∧ reaches 𝓤 x) ∧
    -- `(0, 1)`
    ((∀ 𝓤 : Set (Set (Ioo (0 : ℝ) 1)), IsUltra 𝓤 →
        (∀ n : ℕ+, {t : Ioo (0 : ℝ) 1 | t.1 < 1 / (n : ℝ)} ∈ 𝓤) → ¬ ∃ x, reaches 𝓤 x) ∧
      ∃ 𝓤 : Set (Set (Ioo (0 : ℝ) 1)), IsUltra 𝓤 ∧
        ∀ n : ℕ+, {t : Ioo (0 : ℝ) 1 | t.1 < 1 / (n : ℝ)} ∈ 𝓤) ∧
    -- compact spaces: from every family of open sets with the union `X` one can choose finitely many
    (∀ (X : Type*) [TopologicalSpace X],
      (CompactSpace X ↔ ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
        ∃ E ⊆ C, E.Finite ∧ ⋃₀ E = univ) ∧
      (CompactSpace X ↔ ∀ 𝓤 : Set (Set X), IsUltra 𝓤 → ∃ x, reaches 𝓤 x)) ∧
    -- a finite union
    (∀ (X : Type*) (𝓤 : Set (Set X)), IsUltra 𝓤 → ∀ E : Set (Set X), E.Finite → ⋃₀ E ∈ 𝓤 →
      ∃ A ∈ E, A ∈ 𝓤) ∧
    -- compact Hausdorff spaces
    (∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] (𝓤 : Set (Set X)),
      IsUltra 𝓤 → ∃! x, reaches 𝓤 x) ∧
    -- bounded sequences
    ∀ (𝓤 : Set (Set ℕ+)) (x : ℕ+ → ℝ), IsUltra 𝓤 → (∃ M : ℝ, ∀ n, |x n| ≤ M) →
      (∃! L : ℝ, ∀ ε > 0, {n | |x n - L| < ε} ∈ 𝓤) ∧
      ∀ L : ℝ, HasLimit x 𝓤 L ↔ ∀ ε > 0, {n | |x n - L| < ε} ∈ 𝓤 := by
  refine ⟨fun 𝓤 hU => ?_, ⟨fun 𝓤 => near_no_limit, exists_near⟩,
    fun X _ => ⟨compact_iff_finite_part, compact_iff⟩, fun X 𝓤 hU E => finite_union hU,
    fun X _ _ _ 𝓤 => existsUnique_limit, fun 𝓤 x hU hx => ⟨?_, limit_iff hU x⟩⟩
  · obtain ⟨a, h0, ha⟩ := halving hU
    obtain ⟨x, hx, hr⟩ := halving_converges hU ha
    exact ⟨⟨x, hr⟩, a, x, h0, fun k => ⟨(ha k).1, (ha k).2, hx k⟩, hr⟩
  · simpa only [limit_iff hU] using unique_limit hU hx

end Arche.Developments.EverySetDecided.Claim3
