import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Four families of intervals

Certifies `x.top.nearness.bases-of-the-line.solution`.
-/

namespace Arche.Lessons.First.W4Topology.BasesOfTheLine

open Set TopologicalSpace Topology

def B₁ : Set (Set ℝ) := {S | ∃ a b : ℝ, a < b ∧ S = Ioo a b}
def B₂ : Set (Set ℝ) := {S | ∃ a b : ℚ, a < b ∧ S = Ioo (a : ℝ) b}
def B₃ : Set (Set ℝ) := {S | ∃ a b : ℝ, a < b ∧ S = Ico a b}
def B₄ : Set (Set ℝ) := {S | ∃ a : ℝ, S = Ioi a}

/-- The topology that the family `B` generates. -/
abbrev T (B : Set (Set ℝ)) : TopologicalSpace ℝ := generateFrom B

/-- The usual topology. -/
abbrev usual : TopologicalSpace ℝ := inferInstance

/-- Every open set of `t` is open for `s`. -/
def Finer (s t : TopologicalSpace ℝ) : Prop := ∀ U, IsOpen[t] U → IsOpen[s] U

/-- The limits of a sequence in a topology. -/
def limits (t : TopologicalSpace ℝ) (a : ℕ → ℝ) : Set ℝ :=
  {x | ∀ U, IsOpen[t] U → x ∈ U → ∃ N, ∀ n ≥ N, a n ∈ U}

/-- The sequence `1, 1/2, 1/3, …`. -/
noncomputable def pos (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The sequence `-1, -1/2, -1/3, …`. -/
noncomputable def neg (n : ℕ) : ℝ := -(1 / ((n : ℝ) + 1))

/-- The criterion as the solution uses it: the members cover the line, and two members meet in
the empty set or in a member. -/
lemma isBase {B : Set (Set ℝ)} (cover : ∀ x, ∃ S ∈ B, x ∈ S)
    (inter : ∀ S ∈ B, ∀ S' ∈ B, S ∩ S' = ∅ ∨ S ∩ S' ∈ B) :
    @IsTopologicalBasis ℝ (T B) B := by
  let := T B
  refine ⟨fun S hS S' hS' x hx => ?_, eq_univ_of_forall fun x => ?_, rfl⟩
  · rcases inter S hS S' hS' with h | h
    · exact absurd hx (h ▸ notMem_empty x)
    · exact ⟨_, h, hx, Subset.rfl⟩
  · obtain ⟨S, hS, hx⟩ := cover x
    exact ⟨S, hS, hx⟩

lemma base₁ : @IsTopologicalBasis ℝ (T B₁) B₁ := by
  refine isBase (fun x => ⟨_, ⟨x - 1, x + 1, by linarith, rfl⟩, by simp⟩) ?_
  rintro _ ⟨a, b, -, rfl⟩ _ ⟨a', b', -, rfl⟩
  rw [Ioo_inter_Ioo]
  rcases lt_or_ge (max a a') (min b b') with h | h
  · exact Or.inr ⟨_, _, h, rfl⟩
  · exact Or.inl (Ioo_eq_empty h.not_gt)

lemma base₂ : @IsTopologicalBasis ℝ (T B₂) B₂ := by
  refine isBase (fun x => ?_) ?_
  · obtain ⟨p, -, hp⟩ := exists_rat_btwn (sub_one_lt x)
    obtain ⟨q, hq, -⟩ := exists_rat_btwn (lt_add_one x)
    exact ⟨_, ⟨p, q, by exact_mod_cast hp.trans hq, rfl⟩, hp, hq⟩
  · rintro _ ⟨a, b, -, rfl⟩ _ ⟨a', b', -, rfl⟩
    rw [Ioo_inter_Ioo]
    rcases lt_or_ge (max a a') (min b b') with h | h
    · exact Or.inr ⟨_, _, h, by push_cast; rfl⟩
    · exact Or.inl (Ioo_eq_empty (not_lt.2 (by exact_mod_cast h)))

lemma base₃ : @IsTopologicalBasis ℝ (T B₃) B₃ := by
  refine isBase (fun x => ⟨_, ⟨x, x + 1, by linarith, rfl⟩, by simp⟩) ?_
  rintro _ ⟨a, b, -, rfl⟩ _ ⟨a', b', -, rfl⟩
  rw [Ico_inter_Ico]
  rcases lt_or_ge (max a a') (min b b') with h | h
  · exact Or.inr ⟨_, _, h, rfl⟩
  · exact Or.inl (Ico_eq_empty h.not_gt)

lemma base₄ : @IsTopologicalBasis ℝ (T B₄) B₄ := by
  refine isBase (fun x => ⟨_, ⟨x - 1, rfl⟩, by simp⟩) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
  exact Or.inr ⟨max a a', Ioi_inter_Ioi⟩

/-- A set is open for `T B` if it contains a member of `B` around each of its points. -/
lemma isOpen_iff {B : Set (Set ℝ)} (hB : @IsTopologicalBasis ℝ (T B) B) (U : Set ℝ) :
    IsOpen[T B] U ↔ ∀ x ∈ U, ∃ S ∈ B, x ∈ S ∧ S ⊆ U :=
  letI := T B
  hB.isOpen_iff

/-- The balls of the usual distance are the bounded open intervals. -/
lemma usual_iff (U : Set ℝ) :
    IsOpen[usual] U ↔ ∀ x ∈ U, ∃ a b, x ∈ Ioo a b ∧ Ioo a b ⊆ U := by
  constructor
  · intro h x hx
    obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.1 h x hx
    rw [Real.ball_eq_Ioo] at hU
    exact ⟨_, _, ⟨by linarith, by linarith⟩, hU⟩
  · intro h
    refine Metric.isOpen_iff.2 fun x hx => ?_
    obtain ⟨a, b, hab, hU⟩ := h x hx
    refine ⟨min (x - a) (b - x), lt_min (sub_pos.2 hab.1) (sub_pos.2 hab.2), ?_⟩
    rw [Real.ball_eq_Ioo]
    refine Subset.trans (Ioo_subset_Ioo ?_ ?_) hU
    · linarith [min_le_left (x - a) (b - x)]
    · linarith [min_le_right (x - a) (b - x)]

lemma T₁_eq : T B₁ = usual := by
  refine TopologicalSpace.ext_iff.2 fun U => ?_
  rw [isOpen_iff base₁, usual_iff]
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, b, -, rfl⟩, h⟩
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨_, ⟨a, b, h.1.1.trans h.1.2, rfl⟩, h⟩

/-- Rational ends suffice. -/
lemma T₂_eq : T B₂ = usual := by
  refine TopologicalSpace.ext_iff.2 fun U => ?_
  rw [isOpen_iff base₂, usual_iff]
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, b, -, rfl⟩, h⟩
    exact ⟨a, b, h⟩
  · rintro ⟨a, b, hx, h⟩
    obtain ⟨p, hap, hp⟩ := exists_rat_btwn hx.1
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hx.2
    exact ⟨_, ⟨p, q, by exact_mod_cast hp.trans hq, rfl⟩, ⟨hp, hq⟩,
      (Ioo_subset_Ioo hap.le hqb.le).trans h⟩

/-- `(a,b)` is the union of the `[c,b)`: around `x` take `[x,b)`. -/
lemma finer₃ : Finer (T B₃) usual := by
  intro U hU
  refine (isOpen_iff base₃ U).2 fun x hx => ?_
  obtain ⟨a, b, hab, h⟩ := (usual_iff U).1 hU x hx
  exact ⟨_, ⟨x, b, hab.2, rfl⟩, ⟨le_rfl, hab.2⟩,
    fun y hy => h ⟨hab.1.trans_le hy.1, hy.2⟩⟩

lemma open₃ {a b : ℝ} (h : a < b) : IsOpen[T B₃] (Ico a b) :=
  isOpen_generateFrom_of_mem ⟨a, b, h, rfl⟩

lemma not_usual : ¬ IsOpen[usual] (Ico (0 : ℝ) 1) := by
  intro h
  obtain ⟨a, b, hab, hs⟩ := (usual_iff _).1 h 0 ⟨le_rfl, one_pos⟩
  have : a / 2 ∈ Ico (0 : ℝ) 1 := hs ⟨by linarith [hab.1], by linarith [hab.1, hab.2]⟩
  linarith [this.1, hab.1]

lemma finer₄ : Finer usual (T B₄) := by
  intro U hU
  refine (usual_iff U).2 fun x hx => ?_
  obtain ⟨_, ⟨a, rfl⟩, hxa, h⟩ := (isOpen_iff base₄ U).1 hU x hx
  exact ⟨a, x + 1, ⟨hxa, lt_add_one x⟩, Ioo_subset_Ioi_self.trans h⟩

/-- The open sets for `B₄`: the empty set, the line and the intervals `(a,∞)`. -/
lemma open₄_iff (U : Set ℝ) : IsOpen[T B₄] U ↔ U = ∅ ∨ U = univ ∨ ∃ a, U = Ioi a := by
  constructor
  · intro hU
    have H := (isOpen_iff base₄ U).1 hU
    have up : ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U := fun x hx y hxy => by
      obtain ⟨_, ⟨a, rfl⟩, hxa, h⟩ := H x hx
      exact h (lt_of_lt_of_le hxa hxy)
    rcases U.eq_empty_or_nonempty with h | hne
    · exact Or.inl h
    refine Or.inr ?_
    by_cases hb : BddBelow U
    · refine Or.inr ⟨sInf U, Subset.antisymm (fun x hx => ?_) fun y hy => ?_⟩
      · obtain ⟨_, ⟨a, rfl⟩, hxa, h⟩ := H x hx
        have hxa : a < x := hxa
        obtain ⟨m, ham, hmx⟩ := exists_between hxa
        exact lt_of_le_of_lt (csInf_le hb (h ham)) hmx
      · obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hne hy
        exact up x hx y hxy.le
    · refine Or.inl (eq_univ_of_forall fun y => ?_)
      obtain ⟨x, hx, hxy⟩ := not_bddBelow_iff.1 hb y
      exact up x hx y hxy.le
  · rintro (rfl | rfl | ⟨a, rfl⟩)
    · exact @isOpen_empty _ (T B₄)
    · exact @isOpen_univ _ (T B₄)
    · exact isOpen_generateFrom_of_mem ⟨a, rfl⟩

lemma not_open₄ : ¬ IsOpen[T B₄] (Ioo (0 : ℝ) 1) := by
  intro h
  obtain ⟨_, ⟨a, rfl⟩, ha, hs⟩ := (isOpen_iff base₄ _).1 h (1 / 2) (by norm_num)
  have ha : a < 1 / 2 := ha
  have := (hs (show a < 1 by linarith)).2
  exact lt_irrefl _ this

lemma pos_pos (n : ℕ) : 0 < pos n := by unfold pos; positivity

lemma neg_neg (n : ℕ) : neg n < 0 := neg_lt_zero.2 (pos_pos n)

/-- The terms `1/n` are small in the end. -/
lemma small {ε : ℝ} (h : 0 < ε) : ∃ N, ∀ n ≥ N, pos n < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt h
  exact ⟨N, fun n hn => lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by gcongr)) hN⟩

lemma zero_mem_usual : 0 ∈ limits usual pos ∧ 0 ∈ limits usual neg := by
  constructor <;> intro U hU h0 <;> obtain ⟨a, b, hab, h⟩ := (usual_iff U).1 hU 0 h0
  · obtain ⟨N, hN⟩ := small hab.2
    exact ⟨N, fun n hn => h ⟨hab.1.trans (pos_pos n), hN n hn⟩⟩
  · obtain ⟨N, hN⟩ := small (neg_pos.2 hab.1)
    exact ⟨N, fun n hn => h ⟨lt_neg.1 (hN n hn), (neg_neg n).trans hab.2⟩⟩

/-- Different points have disjoint balls around them, so limits are unique. -/
lemma usual_unique {a : ℕ → ℝ} {x y : ℝ} (hx : x ∈ limits usual a) (hy : y ∈ limits usual a) :
    x = y := by
  by_contra hne
  have hr : 0 < |x - y| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  obtain ⟨N, hN⟩ := hx _ (Metric.isOpen_ball (x := x)) (Metric.mem_ball_self hr)
  obtain ⟨M, hM⟩ := hy _ (Metric.isOpen_ball (x := y)) (Metric.mem_ball_self hr)
  have h1 := hN (max N M) (le_max_left _ _)
  have h2 := hM (max N M) (le_max_right _ _)
  rw [Metric.mem_ball, Real.dist_eq] at h1 h2
  have := abs_sub_le x (a (max N M)) y
  rw [abs_sub_comm x (a _)] at this
  linarith

lemma limits_mono {s t : TopologicalSpace ℝ} (h : Finer s t) (a : ℕ → ℝ) :
    limits s a ⊆ limits t a := fun _ hx U hU => hx U (h U hU)

lemma limits_usual : limits usual pos = {0} ∧ limits usual neg = {0} :=
  ⟨Subset.antisymm (fun _ h => usual_unique h zero_mem_usual.1)
      (singleton_subset_iff.2 zero_mem_usual.1),
    Subset.antisymm (fun _ h => usual_unique h zero_mem_usual.2)
      (singleton_subset_iff.2 zero_mem_usual.2)⟩

lemma limits₃ : limits (T B₃) pos = {0} ∧ limits (T B₃) neg = ∅ := by
  constructor
  · refine Subset.antisymm (limits_usual.1 ▸ limits_mono finer₃ pos)
      (singleton_subset_iff.2 fun U hU h0 => ?_)
    obtain ⟨_, ⟨a, b, -, rfl⟩, hab, h⟩ := (isOpen_iff base₃ U).1 hU 0 h0
    obtain ⟨N, hN⟩ := small hab.2
    exact ⟨N, fun n hn => h ⟨hab.1.trans (pos_pos n).le, hN n hn⟩⟩
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have h0 : x ∈ ({0} : Set ℝ) := limits_usual.2 ▸ limits_mono finer₃ neg hx
    obtain rfl : x = 0 := h0
    obtain ⟨N, hN⟩ := hx _ (open₃ one_pos) ⟨le_rfl, one_pos⟩
    exact absurd (hN N le_rfl).1 (neg_neg N).not_ge

lemma limits₄ : limits (T B₄) pos = Iic 0 ∧ limits (T B₄) neg = Iic 0 := by
  have ray : ∀ x : ℝ, 0 < x → IsOpen[T B₄] (Ioi (x / 2)) := fun x _ =>
    isOpen_generateFrom_of_mem ⟨_, rfl⟩
  constructor <;> refine Subset.antisymm (fun x hx => ?_) fun x hx U hU hxU => ?_
  · by_contra hn
    have h0 : 0 < x := not_le.1 hn
    obtain ⟨N, hN⟩ := hx _ (ray x h0) (half_lt_self h0)
    obtain ⟨M, hM⟩ := small (half_pos h0)
    exact lt_asymm (hN (max N M) (le_max_left _ _)) (hM (max N M) (le_max_right _ _))
  · have hx : x ≤ 0 := hx
    rcases (open₄_iff U).1 hU with rfl | rfl | ⟨a, rfl⟩
    · exact absurd hxU (notMem_empty x)
    · exact ⟨0, fun _ _ => trivial⟩
    · exact ⟨0, fun n _ => (lt_of_lt_of_le hxU hx).trans (pos_pos n)⟩
  · by_contra hn
    have h0 : 0 < x := not_le.1 hn
    obtain ⟨N, hN⟩ := hx _ (ray x h0) (half_lt_self h0)
    exact lt_asymm (hN N le_rfl) ((neg_neg N).trans (half_pos h0))
  · have hx : x ≤ 0 := hx
    rcases (open₄_iff U).1 hU with rfl | rfl | ⟨a, rfl⟩
    · exact absurd hxU (notMem_empty x)
    · exact ⟨0, fun _ _ => trivial⟩
    · obtain ⟨N, hN⟩ := small (neg_pos.2 (lt_of_lt_of_le hxU hx))
      exact ⟨N, fun n hn => lt_neg.1 (hN n hn)⟩

/-- Certifies `x.top.nearness.bases-of-the-line.solution`: (a) the four families are bases, the
first two topologies are the usual one, the third is strictly finer and the fourth strictly
coarser; (b) the exact sets of limits. -/
theorem bases_of_the_line :
    (∀ B ∈ ({B₁, B₂, B₃, B₄} : Set (Set (Set ℝ))), @IsTopologicalBasis ℝ (T B) B) ∧
    T B₁ = usual ∧ T B₂ = usual ∧
    (Finer (T B₃) usual ∧ ¬ Finer usual (T B₃)) ∧
    (Finer usual (T B₄) ∧ ¬ Finer (T B₄) usual) ∧
    (limits (T B₁) pos = {0} ∧ limits (T B₁) neg = {0}) ∧
    (limits (T B₂) pos = {0} ∧ limits (T B₂) neg = {0}) ∧
    (limits (T B₃) pos = {0} ∧ limits (T B₃) neg = ∅) ∧
    (limits (T B₄) pos = Iic 0 ∧ limits (T B₄) neg = Iic 0) := by
  refine ⟨?_, T₁_eq, T₂_eq, ⟨finer₃, fun h => not_usual (h _ (open₃ one_pos))⟩,
    ⟨finer₄, fun h => not_open₄ (h _ isOpen_Ioo)⟩, ?_, ?_, limits₃, limits₄⟩
  · rintro B (rfl | rfl | rfl | rfl)
    exacts [base₁, base₂, base₃, base₄]
  · rw [T₁_eq]
    exact limits_usual
  · rw [T₂_eq]
    exact limits_usual

end Arche.Lessons.First.W4Topology.BasesOfTheLine
