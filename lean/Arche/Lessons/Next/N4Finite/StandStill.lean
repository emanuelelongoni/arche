import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Tactic
import Arche.Lessons.InfiniteSets.AlmostDisjoint

/-! Convergent sequences of ultrafilters stand still (`top.finite.standing-still`), and the number
of free ultrafilters on the natural numbers (`x.top.finite.how-many`). The space of ultrafilters is
Mathlib's `Ultrafilter X`, whose topology has the sets `{U | A ∈ U}` as a basis. -/

namespace Arche.Lessons.Next.N4Finite.StandStill

open Set Filter Topology Function

universe u
variable {X : Type u}

/-- A set in the limit belongs to all late terms. -/
theorem late {U : ℕ → Ultrafilter X} {V : Ultrafilter X} (h : Tendsto U atTop (𝓝 V))
    {A : Set X} (hA : A ∈ V) : ∀ᶠ k in atTop, A ∈ U k :=
  h.eventually ((ultrafilter_isOpen_basic A).mem_nhds hA)

/-- Two different ultrafilters: some set belongs to the first and not to the second. -/
theorem separate {U V : Ultrafilter X} (ne : U ≠ V) : ∃ C : Set X, C ∈ U ∧ C ∉ V := by
  by_contra! h
  refine ne (Ultrafilter.ext fun A => ⟨h A, fun hV => ?_⟩)
  by_contra hU
  exact Ultrafilter.compl_mem_iff_notMem.mp (h Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hU)) hV

/-- One choice in Step 1: `S` is the union of the earlier sets and `K` the last index. -/
theorem choice {U : ℕ → Ultrafilter X} {V : Ultrafilter X} (h : Tendsto U atTop (𝓝 V))
    (ne : ∀ k, U k ≠ V) (K : ℕ) {S : Set X} (hS : S ∉ V) :
    ∃ k, K < k ∧ ∃ A : Set X, A ∈ U k ∧ A ∉ V ∧ Disjoint S A := by
  have hB : Sᶜ ∈ V := Ultrafilter.compl_mem_iff_notMem.mpr hS
  obtain ⟨k, hk, hKk⟩ := ((late h hB).and (eventually_gt_atTop K)).exists
  obtain ⟨C, hC, hCV⟩ := separate (ne k)
  exact ⟨k, hKk, Sᶜ ∩ C, inter_mem hk hC, fun hA => hCV (mem_of_superset hA inter_subset_right),
    disjoint_left.mpr fun _ hx hy => hy.1 hx⟩

/-- Step 1. Terms with pairwise disjoint sets that are not in the limit, numbered from `0`. -/
theorem step1 {U : ℕ → Ultrafilter X} {V : Ultrafilter X} (h : Tendsto U atTop (𝓝 V))
    (ne : ∀ k, U k ≠ V) :
    ∃ (k : ℕ → ℕ) (A : ℕ → Set X), StrictMono k ∧ Pairwise (Disjoint on A) ∧
      ∀ j, A j ∈ U (k j) ∧ A j ∉ V := by
  choose k hk A hA hAV hd using fun p : ℕ × {S : Set X // S ∉ V} => choice h ne p.1 p.2.2
  -- the state before choice `j`: the last index and the union of the earlier sets
  let next (p : ℕ × {S : Set X // S ∉ V}) : ℕ × {S : Set X // S ∉ V} :=
    (k p, ⟨p.2.1 ∪ A p, fun hu => (Ultrafilter.union_mem_iff.mp hu).elim p.2.2 (hAV p)⟩)
  let s : ℕ → ℕ × {S : Set X // S ∉ V} :=
    fun j => Nat.rec (0, ⟨∅, Ultrafilter.empty_notMem⟩) (fun _ p => next p) j
  have mono : Monotone fun j => (s j).2.1 :=
    monotone_nat_of_le_succ fun j => (subset_union_left : (s j).2.1 ⊆ (s j).2.1 ∪ A (s j))
  have dis {a b : ℕ} (hab : a < b) : Disjoint (A (s a)) (A (s b)) :=
    (hd (s b)).mono_left ((subset_union_right : A (s a) ⊆ (s a).2.1 ∪ A (s a)).trans
      (mono (Nat.succ_le_of_lt hab)))
  refine ⟨fun j => k (s j), fun j => A (s j), strictMono_nat_of_lt_succ fun j => hk (s (j + 1)),
    fun a b hab => ?_, fun j => ⟨hA _, hAV _⟩⟩
  rcases hab.lt_or_gt with l | l
  · exact dis l
  · exact (dis l).symm

/-- Step 2. The union of every second set gives a contradiction. -/
theorem step2 {U : ℕ → Ultrafilter X} {V : Ultrafilter X} (h : Tendsto U atTop (𝓝 V))
    {k : ℕ → ℕ} {A : ℕ → Set X} (hk : StrictMono k) (hd : Pairwise (Disjoint on A))
    (hA : ∀ j, A j ∈ U (k j)) : False := by
  let E : Set X := ⋃ m, A (2 * m)
  have hs : Tendsto (fun j => U (k j)) atTop (𝓝 V) := h.comp hk.tendsto_atTop
  by_cases hE : E ∈ V
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (late hs hE)
    have both := inter_mem (hN (2 * N + 1) (by omega)) (hA (2 * N + 1))
    have empty : E ∩ A (2 * N + 1) = ∅ := by
      refine disjoint_iff_inter_eq_empty.mp (disjoint_iUnion_left.mpr fun m => hd ?_)
      omega
    exact Ultrafilter.empty_notMem (empty ▸ both)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (late hs (Ultrafilter.compl_mem_iff_notMem.mpr hE))
    exact Ultrafilter.compl_mem_iff_notMem.mp (hN (2 * N) (by omega))
      (mem_of_superset (hA (2 * N)) (subset_iUnion (fun m => A (2 * m)) N))

/-- `top.finite.standing-still.proof`. A sequence of ultrafilters converges to `V` if and only if
all its late terms are equal to `V`. -/
theorem standing_still (U : ℕ → Ultrafilter X) (V : Ultrafilter X) :
    Tendsto U atTop (𝓝 V) ↔ ∀ᶠ k in atTop, U k = V := by
  refine ⟨fun h => ?_, fun h => tendsto_const_nhds.congr' (h.mono fun _ e => e.symm)⟩
  by_contra no
  -- keep only the terms that differ from the limit
  obtain ⟨φ, hφ, ne⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  have h' : Tendsto (U ∘ φ) atTop (𝓝 V) := h.comp hφ.tendsto_atTop
  obtain ⟨k, A, hk, hd, hA⟩ := step1 h' ne
  exact step2 h' hk hd fun j => (hA j).1

/-! ### How many points are added to the natural numbers? -/

/-- An ultrafilter on the natural numbers is free if it contains no finite set. -/
def Free (U : Ultrafilter ℕ) : Prop := ∀ F : Set ℕ, F.Finite → F ∉ U

/-- Step 1, part (a). Every infinite set belongs to a free ultrafilter. -/
theorem free_of_infinite {A : Set ℕ} (hA : A.Infinite) : ∃ U : Ultrafilter ℕ, Free U ∧ A ∈ U := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    (insert A {B : Set ℕ | Bᶜ.Finite}) (by
      intro T hT
      -- the points of `A` outside the finite sets `Bᶜ`, `B ∈ T`, `B ≠ A`
      have fin : (⋃ B ∈ {B ∈ (T : Set (Set ℕ)) | Bᶜ.Finite}, Bᶜ).Finite :=
        (T.finite_toSet.subset (sep_subset _ _)).biUnion fun _ hB => hB.2
      obtain ⟨n, hn, out⟩ := hA.exists_notMem_finite fin
      refine ⟨n, fun B hB => ?_⟩
      rcases hT hB with rfl | hf
      · exact hn
      · by_contra hnB
        exact out (mem_biUnion (show B ∈ {B ∈ (T : Set (Set ℕ)) | Bᶜ.Finite} from ⟨hB, hf⟩) hnB))
  refine ⟨U, fun F hF hFU => ?_, hU (mem_insert _ _)⟩
  have : Fᶜ ∈ U := hU (mem_insert_of_mem _ (show Fᶜᶜ.Finite by rwa [compl_compl]))
  exact Ultrafilter.compl_mem_iff_notMem.mp this hFU

/-- Step 2, part (b). Infinite sets with pairwise finite intersections lie in different free
ultrafilters, so a family of them indexed by the real numbers gives an injective map. -/
theorem as_many {A : ℝ → Set ℕ} (inf : ∀ x, (A x).Infinite)
    (fin : ∀ x y, x ≠ y → (A x ∩ A y).Finite) :
    ∃ f : ℝ → {U : Ultrafilter ℕ // Free U}, Injective f ∧ ∀ x, A x ∈ (f x).1 := by
  choose U hf hU using fun x => free_of_infinite (inf x)
  refine ⟨fun x => ⟨U x, hf x⟩, fun x y e => ?_, hU⟩
  by_contra ne
  have e' : U x = U y := congrArg Subtype.val e
  exact hf x _ (fin x y ne) (inter_mem (hU x) (e' ▸ hU y))

/-- Step 3, part (c). A free ultrafilter is not the limit of a sequence of numbers. -/
theorem no_sequence {U : Ultrafilter ℕ} (hU : Free U) (s : ℕ → ℕ) :
    ¬ Tendsto (fun k => (pure (s k) : Ultrafilter ℕ)) atTop (𝓝 U) := by
  intro h
  obtain ⟨k, hk⟩ := ((standing_still _ U).mp h).exists
  exact hU {s k} (finite_singleton _) (hk ▸ (mem_pure.mpr rfl : {s k} ∈ (pure (s k) : Filter ℕ)))

/-- Step 3, part (c). Each neighbourhood of a free ultrafilter contains infinitely many numbers. -/
theorem neighbourhood {U : Ultrafilter ℕ} (hU : Free U) {N : Set (Ultrafilter ℕ)} (hN : N ∈ 𝓝 U) :
    {n : ℕ | (pure n : Ultrafilter ℕ) ∈ N}.Infinite := by
  obtain ⟨_, ⟨A, rfl⟩, hA, sub⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp hN
  have inf : A.Infinite := fun hf => hU A hf hA
  exact inf.mono fun n hn => sub (mem_pure.mpr hn : A ∈ (pure n : Filter ℕ))

/-- `x.top.finite.how-many.solution`. (a) Every infinite set of numbers belongs to a free
ultrafilter. (b) The real numbers inject into the free ultrafilters, so these cannot be listed.
(c) No sequence of numbers converges to a free ultrafilter, although each of its neighbourhoods
contains infinitely many numbers. -/
theorem how_many :
    (∀ A : Set ℕ, A.Infinite → ∃ U : Ultrafilter ℕ, Free U ∧ A ∈ U) ∧
    (∃ f : ℝ → {U : Ultrafilter ℕ // Free U}, Injective f) ∧
    ¬ {U : Ultrafilter ℕ | Free U}.Countable ∧
    ∀ U : Ultrafilter ℕ, Free U →
      (∀ s : ℕ → ℕ, ¬ Tendsto (fun k => (pure (s k) : Ultrafilter ℕ)) atTop (𝓝 U)) ∧
      ∀ N ∈ 𝓝 U, {n : ℕ | (pure n : Ultrafilter ℕ) ∈ N}.Infinite := by
  obtain ⟨A, _, inf, fin⟩ := InfiniteSets.AlmostDisjoint.branches.1
  obtain ⟨f, hf, _⟩ := as_many inf fin
  refine ⟨fun _ => free_of_infinite, ⟨f, hf⟩, fun c => ?_,
    fun U hU => ⟨no_sequence hU, fun _ => neighbourhood hU⟩⟩
  have : Countable {U : Ultrafilter ℕ // Free U} := c.to_subtype
  exact not_countable_univ (α := ℝ) (countable_univ_iff.mpr hf.countable)

end Arche.Lessons.Next.N4Finite.StandStill
