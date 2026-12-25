import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Tactic

set_option autoImplicit false

open Set Filter Topology Function Metric TopologicalSpace

namespace Arche.Developments.OneProof.Pictures

/-!
Pictures, their distance, and one round of the copier. Shared by the certificates of the first
section of `dev.ana.contract.banach.one-proof-many-spaces` and of its drills.

A picture is a non-empty compact set. Mathlib gives the type `NonemptyCompacts X` the distance of
Hausdorff; `isLeast_dist` says that it is the distance of the text.
-/

/-- The plane, with the usual length. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A picture: a non-empty compact set of points of the plane. -/
abbrev Picture := NonemptyCompacts Plane

/-- Each point of `K` has a point of `L` within `r`, and each point of `L` a point of `K`. -/
def Within {X : Type*} [MetricSpace X] (K L : Set X) (r : ℝ) : Prop :=
  (∀ x ∈ K, ∃ y ∈ L, dist x y ≤ r) ∧ ∀ y ∈ L, ∃ x ∈ K, dist y x ≤ r

/-- All the maps `S i` have the factor `q`. -/
def Shorten {X ι : Type*} [MetricSpace X] (q : ℝ) (S : ι → X → X) : Prop :=
  ∀ i x y, dist (S i x) (S i y) ≤ q * dist x y

/-- One round: the union of the copies. -/
def copies {X ι : Type*} (S : ι → X → X) (A : Set X) : Set X := ⋃ i, S i '' A

variable {X ι : Type*}

theorem mem_copies {S : ι → X → X} {A : Set X} {x : X} :
    x ∈ copies S A ↔ ∃ i, ∃ a ∈ A, S i a = x := by simp [copies]

theorem copies_mono (S : ι → X → X) : Monotone (copies S) :=
  fun _ _ h => iUnion_mono fun _ => image_mono h

variable [MetricSpace X]

theorem Shorten.continuous {q : ℝ} {S : ι → X → X} (h : Shorten q S) (i : ι) :
    Continuous (S i) := by
  have : LipschitzWith q.toNNReal (S i) := LipschitzWith.of_dist_le_mul fun x y =>
    (h i x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal q) dist_nonneg)
  exact this.continuous

/-! ### The distance -/

/-- The distance of two pictures is the smallest `r ≥ 0` of the text. -/
theorem isLeast_dist (K L : NonemptyCompacts X) :
    IsLeast {r : ℝ | 0 ≤ r ∧ Within (K : Set X) L r} (dist K L) := by
  have half (A B : NonemptyCompacts X) : ∀ x ∈ (A : Set X), ∃ y ∈ (B : Set X),
      dist x y ≤ dist A B := by
    intro x hx
    obtain ⟨y, hy, e⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
    refine ⟨y, hy, e ▸ ?_⟩
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded
      A.nonempty B.nonempty A.isCompact.isBounded B.isCompact.isBounded)
  refine ⟨⟨dist_nonneg, half K L, ?_⟩, fun r hr => ?_⟩
  · rw [dist_comm]; exact half L K
  · rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    exact hausdorffDist_le_of_mem_dist hr.1 hr.2.1 hr.2.2

/-- One round, as a map from pictures to pictures. -/
def round [Finite ι] [Nonempty ι] {q : ℝ} (S : ι → X → X) (h : Shorten q S)
    (K : NonemptyCompacts X) : NonemptyCompacts X where
  carrier := copies S K
  isCompact' := isCompact_iUnion fun i => K.isCompact.image (h.continuous i)
  nonempty' := (K.nonempty.image (S (Classical.arbitrary ι))).mono (subset_iUnion (fun i => S i '' (K : Set X)) _)

section rounds
variable [Finite ι] [Nonempty ι] {q : ℝ} {S : ι → X → X}

@[simp] theorem coe_round (h : Shorten q S) (K : NonemptyCompacts X) :
    (round S h K : Set X) = copies S K := rfl

theorem coe_round_iterate (h : Shorten q S) (K : NonemptyCompacts X) (n : ℕ) :
    (((round S h)^[n] K : NonemptyCompacts X) : Set X) = (copies S)^[n] K := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', coe_round, ih]

/-- The argument of the text: in the same copy of `L` there is a point within `q r`. -/
theorem dist_round_le (hq : 0 ≤ q) (h : Shorten q S) (K L : NonemptyCompacts X) :
    dist (round S h K) (round S h L) ≤ q * dist K L := by
  obtain ⟨-, h1, h2⟩ := (isLeast_dist K L).1
  refine (isLeast_dist _ _).2 ⟨mul_nonneg hq dist_nonneg, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨i, a, ha, rfl⟩ := mem_copies.1 hx
    obtain ⟨b, hb, hab⟩ := h1 a ha
    exact ⟨S i b, mem_copies.2 ⟨i, b, hb, rfl⟩,
      (h i a b).trans (mul_le_mul_of_nonneg_left hab hq)⟩
  · obtain ⟨i, a, ha, rfl⟩ := mem_copies.1 hy
    obtain ⟨b, hb, hab⟩ := h2 a ha
    exact ⟨S i b, mem_copies.2 ⟨i, b, hb, rfl⟩,
      (h i a b).trans (mul_le_mul_of_nonneg_left hab hq)⟩

theorem dist_iterate_le (hq : 0 ≤ q) (h : Shorten q S) (K L : NonemptyCompacts X) (n : ℕ) :
    dist ((round S h)^[n] K) ((round S h)^[n] L) ≤ q ^ n * dist K L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (dist_round_le hq h _ _).trans (mul_le_mul_of_nonneg_left ih hq)

/-- At most one picture is left alone. -/
theorem round_unique (hq : 0 ≤ q) (hq1 : q < 1) (h : Shorten q S) {K L : NonemptyCompacts X}
    (hK : round S h K = K) (hL : round S h L = L) : K = L := by
  have := dist_round_le hq h K L
  rw [hK, hL] at this
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := K) (y := L)])

/-- The estimate for a picture `Y` that is nearly left alone. -/
theorem dist_fixed_le (hq : 0 ≤ q) (hq1 : q < 1) (h : Shorten q S) {K : NonemptyCompacts X}
    (hK : round S h K = K) (Y : NonemptyCompacts X) :
    dist Y K ≤ dist Y (round S h Y) / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 := dist_triangle Y (round S h Y) K
  have h2 := dist_round_le hq h Y K
  rw [hK] at h2
  linarith

end rounds

/-! ### The sheets inside each other -/

/-- If the first round stays in the compact set `Q`, the sheets lie inside each other, and what they
all have in common is not empty, compact, and left alone. The maps need not be injective. -/
theorem nested [Finite ι] [Nonempty ι] {S : ι → X → X} (hS : ∀ i, Continuous (S i)) {Q : Set X}
    (hQ : IsCompact Q) (hne : Q.Nonempty) (hin : copies S Q ⊆ Q) :
    Antitone (fun n => (copies S)^[n] Q) ∧ (⋂ n, (copies S)^[n] Q).Nonempty ∧
      IsCompact (⋂ n, (copies S)^[n] Q) ∧
      copies S (⋂ n, (copies S)^[n] Q) = ⋂ n, (copies S)^[n] Q := by
  set A : ℕ → Set X := fun n => (copies S)^[n] Q with hA
  have succ (n) : A (n + 1) = copies S (A n) := iterate_succ_apply' _ _ _
  have dec : Antitone A := by
    refine antitone_nat_of_succ_le fun n => ?_
    induction n with
    | zero => rw [succ]; exact hin
    | succ n ih => rw [succ (n + 1), succ n]; rw [succ n] at ih; exact copies_mono S ih
  have compact (n) : IsCompact (A n) := by
    induction n with
    | zero => exact hQ
    | succ n ih => rw [succ]; exact isCompact_iUnion fun i => ih.image (hS i)
  have ne (n) : (A n).Nonempty := by
    induction n with
    | zero => exact hne
    | succ n ih =>
      rw [succ]
      exact (ih.image (S (Classical.arbitrary ι))).mono
        (subset_iUnion (fun i => S i '' (A n)) _)
  refine ⟨dec, ?_, ?_, Subset.antisymm ?_ ?_⟩
  · exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      (fun n => dec n.le_succ) ne (compact 0) fun n => (compact n).isClosed
  · exact (compact 0).of_isClosed_subset (isClosed_iInter fun n => (compact n).isClosed)
      (iInter_subset A 0)
  · refine subset_iInter fun n => Subset.trans ?_ (dec n.le_succ)
    rw [succ]
    exact copies_mono S (iInter_subset A n)
  · intro x hx
    have level (n) : ∃ i, x ∈ S i '' A n := by
      have : x ∈ A (n + 1) := mem_iInter.1 hx (n + 1)
      rw [succ] at this
      exact mem_iUnion.1 this
    choose f hf using level
    obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber f
    have hi : (f ⁻¹' {i}).Infinite := Set.infinite_coe_iff.1 hi
    have all (n) : x ∈ S i '' A n := by
      obtain ⟨k, hk, hnk⟩ := hi.exists_gt n
      have hk : f k = i := hk
      exact image_mono (dec hnk.le) (hk ▸ hf k)
    -- the points of the sheets that go to `x`
    have cl : IsClosed (S i ⁻¹' {x}) := isClosed_singleton.preimage (hS i)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => A n ∩ S i ⁻¹' {x}) (fun n => inter_subset_inter_left _ (dec n.le_succ))
      (fun n => by obtain ⟨y, hy, e⟩ := all n; exact ⟨y, hy, e⟩)
      ((compact 0).inter_right cl) (fun n => (compact n).isClosed.inter cl)
    rw [mem_iInter] at hy
    exact mem_copies.2 ⟨i, y, mem_iInter.2 fun n => (hy n).1, (hy 0).2⟩

/-- If `|S_i(0)| ≤ (1 - q) R`, the maps keep us in the disc of the radius `R` round `0`. -/
theorem disc {E : Type*} [NormedAddCommGroup E] {q R : ℝ} {S : ι → E → E} (hq : 0 ≤ q)
    (h : Shorten q S) (hR : ∀ i, ‖S i 0‖ ≤ (1 - q) * R) (i : ι) :
    MapsTo (S i) (closedBall 0 R) (closedBall 0 R) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  have h1 := h i x 0
  rw [dist_eq_norm, dist_zero_right] at h1
  have h2 := norm_le_norm_add_norm_sub' (S i x) (S i 0)
  nlinarith [hR i, mul_le_mul_of_nonneg_left hx hq]

/-- There is a picture that is left alone, by the argument of the text. -/
theorem exists_fixed {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [Finite ι] [Nonempty ι]
    {q : ℝ} {S : ι → E → E} (hq : 0 ≤ q) (hq1 : q < 1) (h : Shorten q S) :
    ∃ K : NonemptyCompacts E, round S h K = K := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i => ‖S i 0‖).bddAbove
  have hM (i) : ‖S i 0‖ ≤ M := hM (mem_range_self i)
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM (Classical.arbitrary ι))
  have h1 : 0 < 1 - q := by linarith
  have hd := disc (R := M / (1 - q)) hq h fun i => by rw [mul_div_cancel₀ _ h1.ne']; exact hM i
  obtain ⟨-, ne, co, fix⟩ := nested h.continuous (isCompact_closedBall (0 : E) (M / (1 - q)))
    (nonempty_closedBall.2 (div_nonneg h0 h1.le)) (iUnion_subset fun i => (hd i).image_subset)
  exact ⟨⟨⟨_, co⟩, ne⟩, NonemptyCompacts.ext fix⟩

/-! ### The sheet -/

/-- The full sheet `[0,1]²`. -/
def sheet : Set Plane := {p | ∀ i, p i ∈ Icc (0 : ℝ) 1}

theorem isCompact_sheet : IsCompact sheet := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [sheet, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
  · refine isBounded_iff_forall_norm_le.2 ⟨2, fun p hp => ?_⟩
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    have h0 := hp 0
    have h1 := hp 1
    simp only [mem_Icc] at h0 h1
    nlinarith

theorem nonempty_sheet : sheet.Nonempty := ⟨0, fun i => by simp⟩

end Arche.Developments.OneProof.Pictures
