import Arche.Lessons.First.W4Topology.FiltersSuffice
import Arche.Lessons.First.W4Topology.Ultrafilters

/-!
Limits of ultrafilters in compact Hausdorff spaces, and the limit of a bounded sequence along an
ultrafilter. Convergence of a sequence is written with `ε` and `N`. Mathlib's `Ultrafilter` and
`Filter.Tendsto` are not used.
-/

namespace Arche.Lessons.First.W4Topology.UltrafilterLimits

open Set FilterNet Neighbourhoods FilterBases AtAPoint FiltersSuffice Ultrafilters

universe u v

section Spaces

variable {X : Type u} {Y : Type v} [TX : TopologicalSpace X] [TY : TopologicalSpace Y]

/-- A larger family converges at least to the same points. -/
theorem reaches_mono {𝓕 𝓖 : Set (Set X)} (h : 𝓕 ⊆ 𝓖) {x : X} (hx : reaches 𝓕 x) : reaches 𝓖 x :=
  fun U hU hxU => h (hx U hU hxU)

/-- The cited `top.compact.ultrafilter` (b). -/
theorem compact_iff : CompactSpace X ↔ ∀ 𝓤 : Set (Set X), IsUltra 𝓤 → ∃ x, reaches 𝓤 x :=
  CompactSpaces.Ultrafilters.criterion.trans
    (forall_congr' fun 𝓤 => imp_congr (isUltra_iff 𝓤).symm Iff.rfl)

/-- Step 1: Hausdorff spaces are those in which ultrafilters have at most one limit. -/
theorem hausdorff_iff_ultra :
    T2Space X ↔ ∀ 𝓤, IsUltra 𝓤 → ∀ x y : X, reaches 𝓤 x → reaches 𝓤 y → x = y := by
  constructor
  · intro _ 𝓤 hU x y hx hy
    exact hausdorff_unique hU.proper hx hy
  · intro h
    by_contra hn
    obtain ⟨x, y, 𝓕, hne, hp, hx, hy⟩ := exists_two_limits hn
    obtain ⟨𝓤, hU, hs⟩ := exists_ultra_of_proper hp
    exact hne (h 𝓤 hU x y (reaches_mono hs hx) (reaches_mono hs hy))

/-- Step 1: compact Hausdorff spaces are those in which every ultrafilter has exactly one limit. -/
theorem compactHausdorff_iff :
    CompactSpace X ∧ T2Space X ↔ ∀ 𝓤, IsUltra 𝓤 → ∃! x : X, reaches 𝓤 x := by
  rw [compact_iff, hausdorff_iff_ultra]
  constructor
  · rintro ⟨he, hq⟩ 𝓤 hU
    obtain ⟨x, hx⟩ := he 𝓤 hU
    exact ⟨x, hx, fun y hy => hq 𝓤 hU y x hy hx⟩
  · exact fun h => ⟨fun 𝓤 hU => (h 𝓤 hU).exists, fun 𝓤 hU x y hx hy => (h 𝓤 hU).unique hx hy⟩

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

theorem existsUnique_limit {𝓤 : Set (Set X)} (hU : IsUltra 𝓤) : ∃! x : X, reaches 𝓤 x :=
  compactHausdorff_iff.1 ⟨inferInstance, inferInstance⟩ 𝓤 hU

/-- The point `lim 𝓤`. -/
noncomputable def lim {𝓤 : Set (Set X)} (hU : IsUltra 𝓤) : X := (existsUnique_limit hU).choose

theorem lim_eq_iff {𝓤 : Set (Set X)} (hU : IsUltra 𝓤) (x : X) : lim hU = x ↔ reaches 𝓤 x := by
  have h : reaches 𝓤 (lim hU) := (existsUnique_limit hU).choose_spec.1
  exact ⟨fun e => e ▸ h, fun hx => (existsUnique_limit hU).unique h hx⟩

theorem reaches_lim {𝓤 : Set (Set X)} (hU : IsUltra 𝓤) : reaches 𝓤 (lim hU) :=
  (lim_eq_iff hU _).1 rfl

/-- Step 2: closure. -/
theorem mem_closure_iff_lim (A : Set X) (x : X) :
    x ∈ closure A ↔ ∃ (𝓤 : Set (Set X)) (hU : IsUltra 𝓤), A ∈ 𝓤 ∧ x = lim hU := by
  constructor
  · intro hx
    obtain ⟨𝓕, hp, hA, hx⟩ := (FiltersSuffice.mem_closure_iff A x).1 hx
    obtain ⟨𝓤, hU, hs⟩ := exists_ultra_of_proper hp
    exact ⟨𝓤, hU, hs hA, ((lim_eq_iff hU x).2 (reaches_mono hs hx)).symm⟩
  · rintro ⟨𝓤, hU, hA, rfl⟩
    exact (FiltersSuffice.mem_closure_iff A _).2 ⟨𝓤, hU.proper, hA, reaches_lim hU⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
/-- Step 3: at a point where `f` is not continuous, some ultrafilter converges to the point and its
image does not converge to the value. -/
theorem exists_ultra_of_not_contAt {f : X → Y} {x : X} (hf : ¬ ContAt TX TY f x) :
    ∃ 𝓤, IsUltra 𝓤 ∧ reaches 𝓤 x ∧ ¬ reaches (image f 𝓤) (f x) := by
  -- an open set around `f x` whose inverse image is not a neighbourhood of `x`
  obtain ⟨V, hV, hy, hn⟩ : ∃ V : Set Y, IsOpen V ∧ f x ∈ V ∧ f ⁻¹' V ∉ nbhds x := by
    by_contra h
    refine hf ?_
    rintro N ⟨V, hV, hy, hVN⟩
    have hVx : f ⁻¹' V ∈ nbhds x := by
      by_contra hV'
      exact h ⟨V, hV, hy, hV'⟩
    exact (proper_nbhds x).1.enlarge hVx (preimage_mono hVN)
  have meet : ∀ N ∈ nbhds x, (N ∩ (f ⁻¹' V)ᶜ).Nonempty := by
    intro N hN
    obtain ⟨z, hz, hzV⟩ := not_subset.1 fun h => hn ((proper_nbhds x).1.enlarge hN h)
    exact ⟨z, hz, hzV⟩
  have fm : FinitelyMeeting (insert (f ⁻¹' V)ᶜ (nbhds x)) := by
    intro E hE hfin
    have hE' : E \ {(f ⁻¹' V)ᶜ} ⊆ nbhds x := fun S hS => (hE hS.1).resolve_left hS.2
    obtain ⟨z, hz, hzV⟩ := meet _ (sInter_mem (proper_nbhds x).1 hfin.sdiff hE')
    refine ⟨z, fun S hS => ?_⟩
    by_cases hSV : S = (f ⁻¹' V)ᶜ
    · exact hSV ▸ hzV
    · exact hz S ⟨hS, hSV⟩
  obtain ⟨𝓤, hU, hs⟩ := exists_ultra fm
  refine ⟨𝓤, hU, reaches_mono ((subset_insert _ _).trans hs) (reaches_nbhds x), fun h => ?_⟩
  exact (hU.compl_mem_iff _).1 (hs (mem_insert _ _)) (h V hV hy)

/-- Step 3: continuity. -/
theorem continuous_iff_lim (f : X → Y) :
    Continuous f ↔ ∀ (𝓤 : Set (Set X)) (hU : IsUltra 𝓤), f (lim hU) = lim (hU.image f) := by
  rw [AtAPoint.continuous_iff TX TY f]
  constructor
  · intro hf 𝓤 hU
    exact ((lim_eq_iff _ _).2 (reaches_image (hf _) hU.proper.1 (reaches_lim hU))).symm
  · intro h x
    by_contra hx
    obtain ⟨𝓤, hU, hr, hn⟩ := exists_ultra_of_not_contAt hx
    have e : lim hU = x := (lim_eq_iff hU x).2 hr
    apply hn
    rw [← lim_eq_iff (hU.image f), ← h 𝓤 hU, e]

end Spaces

/-- Certifies `top.filters.limit-map.proof`: (a) Hausdorff spaces, and compact Hausdorff spaces, by
the number of limits of ultrafilters; (b) closure; (c) continuity. -/
theorem limit_map :
    (∀ (X : Type u) [TopologicalSpace X],
      (T2Space X ↔ ∀ 𝓤, IsUltra 𝓤 → ∀ x y : X, reaches 𝓤 x → reaches 𝓤 y → x = y) ∧
      (CompactSpace X ∧ T2Space X ↔ ∀ 𝓤, IsUltra 𝓤 → ∃! x : X, reaches 𝓤 x)) ∧
    ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
      [T2Space X] [CompactSpace Y] [T2Space Y],
      (∀ (A : Set X) (x : X),
        x ∈ closure A ↔ ∃ (𝓤 : Set (Set X)) (hU : IsUltra 𝓤), A ∈ 𝓤 ∧ x = lim hU) ∧
      ∀ f : X → Y,
        Continuous f ↔ ∀ (𝓤 : Set (Set X)) (hU : IsUltra 𝓤), f (lim hU) = lim (hU.image f) :=
  ⟨fun _ _ => ⟨hausdorff_iff_ultra, compactHausdorff_iff⟩,
    fun _ _ _ _ _ _ _ _ => ⟨mem_closure_iff_lim, continuous_iff_lim⟩⟩

/-! ### The limit of a bounded sequence -/

/-- `L` is a limit of `x` along `𝓤`. -/
def IsLim (𝓤 : Set (Set ℕ)) (x : ℕ → ℝ) (L : ℝ) : Prop := ∀ ε > 0, {n | |x n - L| < ε} ∈ 𝓤

/-- A bounded sequence. -/
def Bounded (x : ℕ → ℝ) : Prop := ∃ M : ℝ, ∀ n, |x n| ≤ M

section Sequences

variable {𝓤 : Set (Set ℕ)} {x y : ℕ → ℝ}

/-- Step 1: a number at a positive distance from all values is no limit. -/
theorem IsLim.mem_Icc (hU : IsUltra 𝓤) {M L : ℝ} (hM : ∀ n, x n ∈ Icc (-M) M) (hL : IsLim 𝓤 x L) :
    L ∈ Icc (-M) M := by
  by_contra hn
  have far : ∃ ε > 0, ∀ t ∈ Icc (-M) M, ε ≤ |t - L| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · exact ⟨-M - L, by linarith, fun t ht => (by linarith [ht.1] : -M - L ≤ t - L).trans
        (le_abs_self _)⟩
    · exact ⟨L - M, by linarith, fun t ht => (by linarith [ht.2] : L - M ≤ -(t - L)).trans
        (neg_le_abs _)⟩
  obtain ⟨ε, hε, h⟩ := far
  have he : {n | |x n - L| < ε} = ∅ := eq_empty_of_forall_notMem fun n hn => (h _ (hM n)).not_gt hn
  exact hU.empty (he ▸ hL ε hε)

/-- Step 1: in the interval, a limit along `𝓤` is a limit of the image of `𝓤`. -/
theorem isLim_iff_reaches (hU : IsUltra 𝓤) {M : ℝ} (hM : ∀ n, x n ∈ Icc (-M) M)
    (L : Icc (-M) M) :
    IsLim 𝓤 x L ↔ reaches (image (fun n => (⟨x n, hM n⟩ : Icc (-M) M)) 𝓤) L := by
  constructor
  · intro h W hW hLW
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW L hLW
    exact hU.larger _ (h ε hε) _ fun n hn => hball hn
  · exact fun h ε hε => h (Metric.ball L ε) Metric.isOpen_ball (Metric.mem_ball_self hε)

/-- Step 1: there is exactly one limit. -/
theorem existsUnique_isLim (hU : IsUltra 𝓤) (hx : Bounded x) : ∃! L, IsLim 𝓤 x L := by
  obtain ⟨M, hM⟩ := hx
  replace hM : ∀ n, x n ∈ Icc (-M) M := fun n => abs_le.1 (hM n)
  obtain ⟨L, hL, huniq⟩ := existsUnique_limit (hU.image fun n => (⟨x n, hM n⟩ : Icc (-M) M))
  refine ⟨L, (isLim_iff_reaches hU hM L).2 hL, fun L' hL' => ?_⟩
  have hmem := hL'.mem_Icc hU hM
  exact congrArg Subtype.val (huniq ⟨L', hmem⟩ ((isLim_iff_reaches hU hM ⟨L', hmem⟩).1 hL'))

/-- The number `lim_𝓤 x`. -/
noncomputable def ulim (hU : IsUltra 𝓤) (hx : Bounded x) : ℝ := (existsUnique_isLim hU hx).choose

theorem isLim_ulim (hU : IsUltra 𝓤) (hx : Bounded x) : IsLim 𝓤 x (ulim hU hx) :=
  (existsUnique_isLim hU hx).choose_spec.1

theorem IsLim.eq_ulim (hU : IsUltra 𝓤) (hx : Bounded x) {L : ℝ} (h : IsLim 𝓤 x L) :
    ulim hU hx = L := (existsUnique_isLim hU hx).unique (isLim_ulim hU hx) h

/-- Step 2: the usual limit is the limit along `𝓤`. -/
theorem isLim_of_converges (hU : IsUltra 𝓤) (hfin : ∀ E ∈ 𝓤, ¬ E.Finite) {a : ℝ}
    (h : ∀ ε > 0, ∃ N, ∀ n ≥ N, |x n - a| < ε) : IsLim 𝓤 x a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  have hf : {n | |x n - a| < ε}ᶜ.Finite :=
    (finite_lt_nat N).subset fun n hn => not_le.1 fun hle => hn (hN n hle)
  exact (hU.decides _).resolve_right fun hc => hfin _ hc hf

/-- Step 3: sums. -/
theorem IsLim.add (hU : IsUltra 𝓤) {L L' : ℝ} (hL : IsLim 𝓤 x L) (hL' : IsLim 𝓤 y L') :
    IsLim 𝓤 (fun n => x n + y n) (L + L') := by
  intro δ hδ
  refine hU.larger _ (hU.inter _ (hL (δ / 2) (half_pos hδ)) _ (hL' (δ / 2) (half_pos hδ))) _ ?_
  rintro n ⟨h1, h2⟩
  change |x n + y n - (L + L')| < δ
  calc |x n + y n - (L + L')| = |(x n - L) + (y n - L')| := by ring_nf
    _ ≤ |x n - L| + |y n - L'| := abs_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

/-- Step 3: products, by `|x y - L L'| ≤ |x| |y - L'| + |L'| |x - L| ≤ 2 M ε`. -/
theorem IsLim.mul (hU : IsUltra 𝓤) {M L L' : ℝ} (hx : ∀ n, x n ∈ Icc (-M) M)
    (hy : ∀ n, y n ∈ Icc (-M) M) (hL : IsLim 𝓤 x L) (hL' : IsLim 𝓤 y L') :
    IsLim 𝓤 (fun n => x n * y n) (L * L') := by
  have hLM : |L'| ≤ M := abs_le.2 (hL'.mem_Icc hU hy)
  have hM : 0 ≤ M := (abs_nonneg _).trans hLM
  intro δ hδ
  obtain ⟨ε, hε, hlt⟩ : ∃ ε > 0, 2 * M * ε < δ := by
    refine ⟨δ / (2 * M + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  refine hU.larger _ (hU.inter _ (hL ε hε) _ (hL' ε hε)) _ ?_
  rintro n ⟨h1, h2⟩
  change |x n * y n - L * L'| < δ
  have h1' : |x n - L| ≤ ε := le_of_lt h1
  have h2' : |y n - L'| ≤ ε := le_of_lt h2
  calc |x n * y n - L * L'| = |x n * (y n - L') + L' * (x n - L)| := by ring_nf
    _ ≤ |x n| * |y n - L'| + |L'| * |x n - L| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ M * ε + M * ε := by
      have hxM : |x n| ≤ M := abs_le.2 (hx n)
      gcongr
    _ = 2 * M * ε := by ring
    _ < δ := hlt

/-- The sequence `0, 1, 0, 1, …`. -/
def alternating (n : ℕ) : ℝ := if Even n then 0 else 1

theorem alternating_mem (n : ℕ) : alternating n ∈ Icc (-1 : ℝ) 1 := by
  unfold alternating
  split_ifs <;> norm_num

theorem alternating_add (n : ℕ) : alternating n + alternating (n + 1) = 1 := by
  unfold alternating
  by_cases h : Even n
  · simp [h, Nat.even_add_one]
  · simp [h, Nat.even_add_one]

theorem alternating_mul (n : ℕ) : alternating n * alternating n = alternating n := by
  unfold alternating
  split_ifs <;> norm_num

/-- Step 4: the sequence and its shift have no common limit. -/
theorem alternating_shift (hU : IsUltra 𝓤) (hfin : ∀ E ∈ 𝓤, ¬ E.Finite) {L : ℝ}
    (h : IsLim 𝓤 alternating L) (h' : IsLim 𝓤 (fun n => alternating (n + 1)) L) : False := by
  have uniq {z : ℕ → ℝ} (hz : ∀ n, z n ∈ Icc (-1 : ℝ) 1) {a b : ℝ} (ha : IsLim 𝓤 z a)
      (hb : IsLim 𝓤 z b) : a = b :=
    (existsUnique_isLim hU ⟨1, fun n => abs_le.2 (hz n)⟩).unique ha hb
  have two : L + L = 1 := by
    have hs := h.add hU h'
    simp only [alternating_add] at hs
    refine uniq (z := fun _ => 1) (fun _ => by norm_num) hs ?_
    exact isLim_of_converges hU hfin fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩
  have square : L * L = L := by
    have hp := h.mul hU alternating_mem alternating_mem h
    simp only [alternating_mul] at hp
    exact uniq alternating_mem hp h
  have cases : L = 0 ∨ L = 1 := by
    have : L * (L - 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).imp_right sub_eq_zero.1
  rcases cases with rfl | rfl <;> norm_num at two

end Sequences

theorem Bounded.common {x y : ℕ → ℝ} (hx : Bounded x) (hy : Bounded y) :
    ∃ M : ℝ, (∀ n, x n ∈ Icc (-M) M) ∧ ∀ n, y n ∈ Icc (-M) M := by
  obtain ⟨M, hM⟩ := hx
  obtain ⟨M', hM'⟩ := hy
  exact ⟨max M M', fun n => abs_le.1 ((hM n).trans (le_max_left _ _)),
    fun n => abs_le.1 ((hM' n).trans (le_max_right _ _))⟩

theorem Bounded.add {x y : ℕ → ℝ} (hx : Bounded x) (hy : Bounded y) :
    Bounded fun n => x n + y n := by
  obtain ⟨M, hM⟩ := hx
  obtain ⟨M', hM'⟩ := hy
  exact ⟨M + M', fun n => (abs_add_le _ _).trans (add_le_add (hM n) (hM' n))⟩

theorem Bounded.mul {x y : ℕ → ℝ} (hx : Bounded x) (hy : Bounded y) :
    Bounded fun n => x n * y n := by
  obtain ⟨M, hM, hM'⟩ := hx.common hy
  refine ⟨M * M, fun n => ?_⟩
  rw [abs_mul]
  have h := abs_le.2 (hM n)
  exact mul_le_mul h (abs_le.2 (hM' n)) (abs_nonneg _) ((abs_nonneg _).trans h)

theorem Bounded.shift {x : ℕ → ℝ} (hx : Bounded x) : Bounded fun n => x (n + 1) :=
  hx.imp fun _ hM n => hM (n + 1)

theorem bounded_alternating : Bounded alternating := ⟨1, fun n => abs_le.2 (alternating_mem n)⟩

/-- Ultrafilters without finite members exist, so the problem is about something. -/
theorem exists_free : ∃ 𝓤 : Set (Set ℕ), IsUltra 𝓤 ∧ ∀ E ∈ 𝓤, ¬ E.Finite := by
  have hp : Proper {A : Set ℕ | Aᶜ.Finite} := by
    refine ⟨⟨⟨univ, by simp⟩, fun hA hAB => Finite.subset hA (compl_subset_compl.2 hAB), ?_⟩, ?_⟩
    · intro A B hA hB
      change (A ∩ B)ᶜ.Finite
      rw [compl_inter]
      exact Finite.union hA hB
    · intro h
      change (∅ : Set ℕ)ᶜ.Finite at h
      rw [compl_empty] at h
      exact infinite_univ h
  obtain ⟨𝓤, hU, hs⟩ := exists_ultra_of_proper hp
  refine ⟨𝓤, hU, fun E hE hf => (hU.compl_mem_iff E).1 (hs ?_) hE⟩
  change Eᶜᶜ.Finite
  rwa [compl_compl]

/-- Certifies `x.top.filters.ultralimit.solution`: (a) exactly one limit; (b) the usual limit, sums
and products; (c) the shift can change the limit, by `0, 1, 0, 1, …`. Such ultrafilters exist. -/
theorem ultralimit :
    (∀ (𝓤 : Set (Set ℕ)) (hU : IsUltra 𝓤), (∀ E ∈ 𝓤, ¬ E.Finite) →
      (∀ x, Bounded x → ∃! L, IsLim 𝓤 x L) ∧
      (∀ (x : ℕ → ℝ) (hx : Bounded x) (a : ℝ),
        (∀ ε > 0, ∃ N, ∀ n ≥ N, |x n - a| < ε) → ulim hU hx = a) ∧
      (∀ (x y : ℕ → ℝ) (hx : Bounded x) (hy : Bounded y),
        ulim hU (hx.add hy) = ulim hU hx + ulim hU hy ∧
        ulim hU (hx.mul hy) = ulim hU hx * ulim hU hy) ∧
      ulim hU bounded_alternating.shift ≠ ulim hU bounded_alternating) ∧
    ∃ 𝓤 : Set (Set ℕ), IsUltra 𝓤 ∧ ∀ E ∈ 𝓤, ¬ E.Finite := by
  refine ⟨fun 𝓤 hU hfin => ⟨fun x hx => existsUnique_isLim hU hx, fun x hx a h => ?_,
    fun x y hx hy => ⟨?_, ?_⟩, fun e => ?_⟩, exists_free⟩
  · exact (isLim_of_converges hU hfin h).eq_ulim hU hx
  · exact ((isLim_ulim hU hx).add hU (isLim_ulim hU hy)).eq_ulim hU _
  · obtain ⟨M, hM, hM'⟩ := hx.common hy
    exact ((isLim_ulim hU hx).mul hU hM hM' (isLim_ulim hU hy)).eq_ulim hU _
  · exact alternating_shift hU hfin (isLim_ulim hU bounded_alternating)
      (e ▸ isLim_ulim hU bounded_alternating.shift)

end Arche.Lessons.First.W4Topology.UltrafilterLimits
