import Arche.Developments.EverySetDecided.Claim6
import Arche.Drills.Items.CloseEnough
import Mathlib.Topology.Constructions

set_option autoImplicit false

namespace Arche.Drills.Items.EverySetDecided

/-!
Certificates for the drills of
`library/drills/dev.top.filters.compact-tests.every-set-decided.yaml`.

Filters are families of sets. `Proper 𝓕` says that `𝓕` is not empty, that `∅` is no member, and that
`𝓕` contains with each set every larger one and with any two sets their intersection. `IsUltra 𝓤`
says that `𝓤` is a proper filter that contains `A` or its complement for every `A`
(`Arche.Developments.EverySetDecided.Claim1.isUltra_iff`). `reaches 𝓤 x` says that every open set
around `x` belongs to `𝓤`. The set `{1, 2, 3, …}` is `ℕ+`.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Lessons.First.W4Topology.FiltersSuffice (hausdorff_unique)
open Arche.Lessons.First.W4Topology.Ultrafilters (IsUltra)
open Arche.Lessons.First.W4Topology.UltrafilterLimits (compact_iff)
open Arche.Developments.EverySetDecided
open Arche.Drills.Items.CloseEnough (above proper_iff_above above_injective)

/-! ### Does it decide everything? -/

/-- Drill `dev.top.filters.compact-tests.every-set-decided/which-decide-everything`. The sets that
contain `5` form an ultrafilter on `{1, 2, 3, …}`, and `{{1}}` is one on a set with one element. The
other three families are none: the sets with a finite complement contain neither the even numbers nor
the odd ones; among the sets with at least two of three elements are two whose intersection is not
among them; and the sets that contain `1` and `2` contain neither `{1}` nor `{2, 3}`. The elements
`1, 2, 3` are written `0, 1, 2`. -/
theorem which_decide_everything :
    (IsUltra {A : Set ℕ+ | 5 ∈ A} ∧ ¬ IsUltra {A : Set ℕ+ | Aᶜ.Finite} ∧
      ¬ IsUltra {A : Set (Fin 3) | 2 ≤ A.ncard} ∧ IsUltra ({{0}} : Set (Set (Fin 1))) ∧
      ¬ IsUltra {A : Set (Fin 3) | 0 ∈ A ∧ 1 ∈ A}) ∧
    -- the notion
    (∀ (X : Type*) (𝓤 : Set (Set X)), IsUltra 𝓤 ↔ Proper 𝓤 ∧ ∀ A, A ∈ 𝓤 ∨ Aᶜ ∈ 𝓤) ∧
    -- the reasons
    ({n : ℕ+ | Even (n : ℕ)} ∉ {A : Set ℕ+ | Aᶜ.Finite} ∧
      {n : ℕ+ | Odd (n : ℕ)} ∉ {A : Set ℕ+ | Aᶜ.Finite}) ∧
    (({0, 1} : Set (Fin 3)) ∈ {A : Set (Fin 3) | 2 ≤ A.ncard} ∧
      ({1, 2} : Set (Fin 3)) ∈ {A : Set (Fin 3) | 2 ≤ A.ncard} ∧
      ({0, 1} : Set (Fin 3)) ∩ {1, 2} ∉ {A : Set (Fin 3) | 2 ≤ A.ncard}) ∧
    (({0} : Set (Fin 3)) ∉ {A : Set (Fin 3) | 0 ∈ A ∧ 1 ∈ A} ∧
      ({1, 2} : Set (Fin 3)) ∉ {A : Set (Fin 3) | 0 ∈ A ∧ 1 ∈ A} ∧
      ({0} : Set (Fin 3))ᶜ = {1, 2}) := by
  have h1 := Claim2.cofinite_undecided
  have h2 : ({0, 1} : Set (Fin 3)) ∈ {A : Set (Fin 3) | 2 ≤ A.ncard} ∧
      ({1, 2} : Set (Fin 3)) ∈ {A : Set (Fin 3) | 2 ≤ A.ncard} ∧
      ({0, 1} : Set (Fin 3)) ∩ {1, 2} ∉ {A : Set (Fin 3) | 2 ≤ A.ncard} := by
    refine ⟨(ncard_pair (by decide)).ge, (ncard_pair (by decide)).ge, ?_⟩
    have e : ({0, 1} : Set (Fin 3)) ∩ {1, 2} = {1} := by
      ext x
      fin_cases x <;> simp
    rw [e, mem_ofPred_eq, ncard_singleton]
    norm_num
  have hc : ({0} : Set (Fin 3))ᶜ = {1, 2} := by
    ext x
    fin_cases x <;> simp
  have h3 : ({0} : Set (Fin 3)) ∉ {A : Set (Fin 3) | 0 ∈ A ∧ 1 ∈ A} ∧
      ({1, 2} : Set (Fin 3)) ∉ {A : Set (Fin 3) | 0 ∈ A ∧ 1 ∈ A} := by simp
  refine ⟨⟨Claim1.certificate.{0}.2.2.2.1, fun h => ?_, fun h => ?_, ⟨?_, ?_, ?_, fun A => ?_⟩,
    fun h => ?_⟩, fun X => Claim1.isUltra_iff, h1, h2, h3.1, h3.2, hc⟩
  · rcases h.decides {n : ℕ+ | Even (n : ℕ)} with h' | h'
    · exact h1.1 h'
    · rw [Claim2.compl_even] at h'
      exact h1.2 h'
  · exact h2.2.2 (h.inter _ h2.1 _ h2.2.1)
  · exact fun h => (singleton_nonempty (0 : Fin 1)).ne_empty h.symm
  · rintro _ rfl _ rfl
    exact inter_self _
  · rintro _ rfl B hB
    exact (Subset.antisymm hB fun x _ => mem_singleton_iff.2 (Subsingleton.elim x 0)).symm
  · by_cases h : (0 : Fin 1) ∈ A
    · exact .inl (ext fun x => by rw [Subsingleton.elim x 0]; simp [h])
    · exact .inr (ext fun x => by rw [Subsingleton.elim x 0]; simp [h])
  · rcases h.decides {0} with h' | h'
    · exact h3.1 h'
    · rw [hc] at h'
      exact h3.2 h'

/-- The sets that contain `A` form an ultrafilter iff `A` has one element. -/
theorem ultra_above {X : Type*} (A : Set X) : IsUltra (above A) ↔ ∃ x, A = {x} := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := pointExists h.proper (show A ∈ above A from Subset.rfl)
    refine ⟨x, Subset.antisymm ?_ (singleton_subset_iff.2 hx)⟩
    exact (h.decides {x}).resolve_right fun hc => (show A ⊆ {x}ᶜ from hc) hx rfl
  · rintro ⟨x, rfl⟩
    refine ⟨fun h => ?_, fun B hB C hC => subset_inter hB hC, fun B hB C h => hB.trans h,
      fun B => ?_⟩
    · exact (singleton_nonempty x).not_subset_empty h
    · by_cases hB : x ∈ B
      · exact .inl (singleton_subset_iff.2 hB)
      · exact .inr (singleton_subset_iff.2 hB)

/-- The proper filters with a property are counted by the non-empty sets `A` with a property. -/
theorem count_filters {P : Set (Set (Fin 5)) → Prop} (Q : Finset (Fin 5) → Prop) [DecidablePred Q]
    (h : ∀ A : Finset (Fin 5), P (above (A : Set (Fin 5))) ↔ Q A) :
    {𝓕 | Proper 𝓕 ∧ P 𝓕}.ncard =
      ((Finset.univ : Finset (Finset (Fin 5))).filter fun A => A.Nonempty ∧ Q A).card := by
  have e : {𝓕 | Proper 𝓕 ∧ P 𝓕} = (fun A : Finset (Fin 5) => above (A : Set (Fin 5))) ''
      ((Finset.univ : Finset (Finset (Fin 5))).filter fun A => A.Nonempty ∧ Q A) := by
    ext 𝓕
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hP⟩
      obtain ⟨A, hA, rfl⟩ := (proper_iff_above 𝓕).1 hp
      lift A to Finset (Fin 5) using toFinite A
      exact ⟨A, ⟨Finset.coe_nonempty.1 hA, (h A).1 hP⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hQ⟩, rfl⟩
      exact ⟨(proper_iff_above _).2 ⟨A, Finset.coe_nonempty.2 hA, rfl⟩, (h A).2 hQ⟩
  have hi : Function.Injective fun A : Finset (Fin 5) => above (A : Set (Fin 5)) :=
    above_injective.comp Finset.coe_injective
  rw [e, ncard_image_of_injective _ hi, ncard_coe_finset]

/-- Drill `dev.top.filters.compact-tests.every-set-decided/count-ultrafilters`. The elements
`1, …, 5` are written `0, …, 4`. There are `31` proper filters, `5` ultrafilters, `2` ultrafilters
that contain `{1, 2}`, and none that contains `{1, 2}` and `{3, 4}`. On any finite set a proper filter
consists of all sets that contain its smallest member, the intersection of all members, which is not
empty; and it is an ultrafilter iff this member has one element. -/
theorem count_ultrafilters :
    ({𝓕 : Set (Set (Fin 5)) | Proper 𝓕}.ncard = 31 ∧
      {𝓤 : Set (Set (Fin 5)) | IsUltra 𝓤}.ncard = 5 ∧
      {𝓤 : Set (Set (Fin 5)) | IsUltra 𝓤 ∧ {0, 1} ∈ 𝓤}.ncard = 2 ∧
      {𝓤 : Set (Set (Fin 5)) | IsUltra 𝓤 ∧ {0, 1} ∈ 𝓤 ∧ {2, 3} ∈ 𝓤}.ncard = 0) ∧
    (∀ (X : Type*) [Finite X] (𝓕 : Set (Set X)), Proper 𝓕 →
      (⋂₀ 𝓕).Nonempty ∧ ⋂₀ 𝓕 ∈ 𝓕 ∧ 𝓕 = {S | ⋂₀ 𝓕 ⊆ S} ∧ (IsUltra 𝓕 ↔ ∃ x, ⋂₀ 𝓕 = {x})) ∧
    ∀ (X : Type*) (𝓕 : Set (Set X)) (A B : Set X), Proper 𝓕 → A ∩ B = ∅ → ¬ (A ∈ 𝓕 ∧ B ∈ 𝓕) := by
  have hU (A : Finset (Fin 5)) : IsUltra (above (A : Set (Fin 5))) ↔ A.card = 1 := by
    rw [ultra_above, Finset.card_eq_one]
    exact exists_congr fun x => by rw [← Finset.coe_singleton, Finset.coe_inj]
  have hm (A : Finset (Fin 5)) (a b : Fin 5) :
      ({a, b} : Set (Fin 5)) ∈ above (A : Set (Fin 5)) ↔ A ⊆ {a, b} := by
    rw [← Finset.coe_subset, Finset.coe_pair]
    rfl
  have conv (P : Set (Set (Fin 5)) → Prop) (h : ∀ 𝓕, P 𝓕 → Proper 𝓕) :
      {𝓕 | P 𝓕} = {𝓕 | Proper 𝓕 ∧ P 𝓕} := ext fun 𝓕 => ⟨fun hP => ⟨h 𝓕 hP, hP⟩, fun hP => hP.2⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun X _ 𝓕 h => ?_, fun X 𝓕 A B h h0 hAB =>
    h.2 (h0 ▸ h.1.meet hAB.1 hAB.2)⟩
  · have e : {𝓕 : Set (Set (Fin 5)) | Proper 𝓕} = {𝓕 | Proper 𝓕 ∧ True} := by simp
    rw [e, count_filters (fun _ => True) fun _ => Iff.rfl]
    decide
  · rw [conv _ fun _ h => h.proper, count_filters (fun A => A.card = 1) hU]
    decide
  · rw [conv _ fun _ h => h.1.proper, count_filters (fun A => A.card = 1 ∧ A ⊆ {0, 1})
      fun A => and_congr (hU A) (hm A 0 1)]
    decide
  · rw [conv _ fun _ h => h.1.proper,
      count_filters (fun A => A.card = 1 ∧ A ⊆ {0, 1} ∧ A ⊆ {2, 3})
        fun A => and_congr (hU A) (and_congr (hm A 0 1) (hm A 2 3))]
    decide
  · have hmem : ⋂₀ 𝓕 ∈ 𝓕 := sInter_mem h.1 (toFinite 𝓕) Subset.rfl
    have e : 𝓕 = above (⋂₀ 𝓕) := Subset.antisymm (fun S hS => sInter_subset_of_mem hS)
      fun S hS => h.1.enlarge hmem hS
    refine ⟨pointExists h hmem, hmem, e, ?_⟩
    rw [← ultra_above, ← e]

/-! ### Who always finds a limit? -/

/-- Every ultrafilter on `X` converges to at least one point. -/
def AllConverge (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝓤 : Set (Set X), IsUltra 𝓤 → ∃ x, reaches 𝓤 x

/-- For the finite complements: one open set misses finitely many points, and finitely many more open
sets cover them. -/
theorem cofinite_compact : CompactSpace (CofiniteTopology ℤ) := by
  refine ⟨isCompact_of_finite_subcover fun {ι} U hU hcov => ?_⟩
  classical
  choose i hi using fun x : CofiniteTopology ℤ => mem_iUnion.1 (hcov (mem_univ x))
  let z : CofiniteTopology ℤ := CofiniteTopology.of 0
  have hf : (U (i z))ᶜ.Finite := CofiniteTopology.isOpen_iff.1 (hU (i z)) ⟨z, hi z⟩
  refine ⟨insert (i z) (hf.toFinset.image i), fun x _ => ?_⟩
  by_cases hx : x ∈ U (i z)
  · exact mem_iUnion₂.2 ⟨i z, Finset.mem_insert_self _ _, hx⟩
  · exact mem_iUnion₂.2 ⟨i x, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem i (hf.mem_toFinset.2 hx)), hi x⟩

/-- Drill `dev.top.filters.compact-tests.every-set-decided/where-all-converge`. Every ultrafilter
converges in `[0, 1]`, in every finite space and in the integers with the finite complements as open
sets. This is not so in `(0, 1)` and in the integers with all sets open. The spaces in question are
the compact ones; `(0, 1)` is covered by the `(1/n, 1)` and the integers by their one-point sets, and
no finitely many of these sets suffice. -/
theorem where_all_converge :
    (AllConverge (Icc (0 : ℝ) 1) ∧ ¬ AllConverge (Ioo (0 : ℝ) 1) ∧
      (∀ (X : Type*) [TopologicalSpace X] [Finite X], AllConverge X) ∧
      ¬ AllConverge ℤ ∧ AllConverge (CofiniteTopology ℤ)) ∧
    -- the open sets in the last two spaces
    ((∀ U : Set ℤ, IsOpen U) ∧
      ∀ U : Set (CofiniteTopology ℤ), IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite) ∧
    -- they are the compact spaces
    (∀ (X : Type*) [TopologicalSpace X], AllConverge X ↔ CompactSpace X) ∧
    -- the covers
    ((⋃ n : ℕ+, Ioo (1 / (n : ℝ)) 1 = Ioo 0 1 ∧
      ∀ E : Finset ℕ+, ⋃ n ∈ E, Ioo (1 / (n : ℝ)) 1 ≠ Ioo 0 1) ∧
      ⋃ n : ℤ, {n} = (univ : Set ℤ) ∧ ∀ E : Finset ℤ, ⋃ n ∈ E, {n} ≠ (univ : Set ℤ)) := by
  refine ⟨⟨compact_iff.1 inferInstance, fun h => ?_, fun X _ _ => compact_iff.1 inferInstance,
    fun h => ?_, compact_iff.1 cofinite_compact⟩, ⟨fun U => isOpen_discrete U, fun U =>
      CofiniteTopology.isOpen_iff'⟩, fun X _ => compact_iff.symm, ⟨?_, fun E hE => ?_⟩,
      iUnion_of_singleton ℤ, fun E hE => ?_⟩
  · obtain ⟨𝓤, hU, hn⟩ := Claim3.exists_near
    exact Claim3.near_no_limit hU hn (h 𝓤 hU)
  · have : CompactSpace ℤ := compact_iff.2 h
    exact not_finite_iff_infinite.2 (inferInstance : Infinite ℤ) finite_of_compact_of_discrete
  · ext t
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.1 h
      exact ⟨(Claim3.frac_pos n).trans hn.1, hn.2⟩
    · intro h
      obtain ⟨n, hn⟩ := Claim3.exists_frac h.1
      exact mem_iUnion.2 ⟨n, hn, h.2⟩
  · obtain ⟨M, hM⟩ := E.exists_le
    have h1 : (1 : ℝ) ≤ (M : ℕ) := by exact_mod_cast M.pos
    have h0 : (1 : ℝ) / ((M : ℕ) + 1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    rw [← hE] at h0
    obtain ⟨n, hn, h2⟩ := mem_iUnion₂.1 h0
    have h3 : ((n : ℕ) : ℝ) ≤ (M : ℕ) := Nat.cast_le.2 (hM n hn)
    have h4 := one_div_le_one_div_of_le (Nat.cast_pos.2 n.pos)
      (h3.trans (le_add_of_nonneg_right zero_le_one))
    exact absurd h2.1 (not_lt.2 h4)
  · rw [← Finset.set_biUnion_coe, biUnion_of_singleton] at hE
    exact infinite_univ (hE ▸ E.finite_toSet)

/-! ### Limits along an ultrafilter -/

/-- `L` is the limit of `x` along `𝓤`, as in the drill. -/
def IsLim (𝓤 : Set (Set ℕ+)) (x : ℕ+ → ℝ) (L : ℝ) : Prop := ∀ ε > 0, {n | |x n - L| < ε} ∈ 𝓤

/-- There is at most one limit. -/
theorem only {𝓤 : Set (Set ℕ+)} (hU : IsUltra 𝓤) {x : ℕ+ → ℝ} {L : ℝ} (h : IsLim 𝓤 x L) (L' : ℝ) :
    IsLim 𝓤 x L' ↔ L' = L :=
  ⟨fun h' => hausdorff_unique (hU.image x).proper ((Claim3.limit_iff hU x L').2 h')
    ((Claim3.limit_iff hU x L).2 h), fun e => e ▸ h⟩

/-- A sequence that is `L` at large places has the limit `L`. -/
theorem of_const {𝓤 : Set (Set ℕ+)} (hU : IsUltra 𝓤) {x : ℕ+ → ℝ} {L : ℝ} {A : Set ℕ+}
    (hA : A ∈ 𝓤) (h : ∀ n ∈ A, x n = L) : IsLim 𝓤 x L := fun ε hε =>
  hU.larger _ hA _ fun n hn => by
    change |x n - L| < ε
    rw [h n hn, sub_self, abs_zero]
    exact hε

/-- A sequence that is as near to `L` as `1/n` at large places has the limit `L`. -/
theorem of_near {𝓤 : Set (Set ℕ+)} (hU : IsUltra 𝓤) (hc : ∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤)
    {x : ℕ+ → ℝ} {L : ℝ} {A : Set ℕ+} (hA : A ∈ 𝓤) (h : ∀ n ∈ A, |x n - L| = 1 / (n : ℝ)) :
    IsLim 𝓤 x L := fun ε hε => by
  have h0 : Claim1.Tends (fun n : ℕ+ => (1 : ℝ) / n) 0 :=
    Claim6.tends_div (x := fun _ => 1) (M := 1) fun _ => by simp
  refine hU.larger _ (hU.inter _ hA _ (Claim6.isLim_of_tends hc h0 ε hε)) _ ?_
  rintro n ⟨hn, h1⟩
  change |x n - L| < ε
  have h2 : |1 / (n : ℝ) - 0| < ε := h1
  rwa [sub_zero, abs_of_pos (Claim3.frac_pos n), ← h n hn] at h2

/-- Drill `dev.top.filters.compact-tests.every-set-decided/limits-along-fours`. Along every
ultrafilter that contains all sets with a finite complement and the set of the multiples of `4`, the
four sequences have the limits `1`, `3`, `5` and `2`, and no others. Such an ultrafilter exists. -/
theorem limits_along_fours :
    (∀ 𝓤 : Set (Set ℕ+), IsUltra 𝓤 → (∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤) →
      {n : ℕ+ | 4 ∣ (n : ℕ)} ∈ 𝓤 → ∀ L : ℝ,
      (IsLim 𝓤 (fun n => (-1) ^ (n : ℕ)) L ↔ L = 1) ∧
      (IsLim 𝓤 (fun n => (((n : ℕ) + 3) % 4 : ℕ)) L ↔ L = 3) ∧
      (IsLim 𝓤 (fun n => 5 - 1 / (n : ℝ)) L ↔ L = 5) ∧
      (IsLim 𝓤 (fun n => if Even (n : ℕ) then 2 + 1 / (n : ℝ) else 7) L ↔ L = 2)) ∧
    -- the reasons
    (∀ n : ℕ, 4 ∣ n → Even n ∧ (n + 3) % 4 = 3) ∧
    ∃ 𝓤 : Set (Set ℕ+), IsUltra 𝓤 ∧ (∀ A : Set ℕ+, Aᶜ.Finite → A ∈ 𝓤) ∧
      {n : ℕ+ | 4 ∣ (n : ℕ)} ∈ 𝓤 := by
  have fours (n : ℕ) (h : 4 ∣ n) : Even n ∧ (n + 3) % 4 = 3 :=
    ⟨even_iff_two_dvd.2 (dvd_trans (by norm_num) h), by omega⟩
  refine ⟨fun 𝓤 hU hc h4 L => ⟨only hU (of_const hU h4 fun n hn => (fours n hn).1.neg_one_pow) L,
    only hU (of_const hU h4 fun n hn => ?_) L, only hU (of_near hU hc hU.univ_mem fun n _ => ?_) L,
    only hU (of_near hU hc h4 fun n hn => ?_) L⟩, fours, ?_⟩
  · rw [(fours n hn).2]
    norm_num
  · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (Claim3.frac_pos n)]
  · simp only [(fours n hn).1, ite_true]
    rw [add_sub_cancel_left, abs_of_pos (Claim3.frac_pos n)]
  · -- the image of any ultrafilter with the finite complements under `n ↦ 4n`
    obtain ⟨𝓤, hU, hc⟩ := Claim2.exists_free
    refine ⟨_, hU.image fun n : ℕ+ => 4 * n, fun A hA => hc _ ?_, ?_⟩
    · rw [← preimage_compl]
      exact hA.preimage fun a _ b _ h => mul_left_cancel h
    · exact hU.larger _ hU.univ_mem _ fun n _ => by
        change 4 ∣ ((4 * n : ℕ+) : ℕ)
        rw [PNat.mul_coe]
        exact dvd_mul_right _ _

end Arche.Drills.Items.EverySetDecided
