import Arche.Lessons.CombSecondProofs.Shared
import Arche.Lessons.Convex.Duality

/-! König's theorem from the duality of linear programs. -/

namespace Arche.Lessons.CombSecondProofs.KonigLinear
open Finset Matrix
open scoped Classical
open Arche.Lessons.Matchings.Konig (Edges Match Cover Extrema)
open Arche.Lessons.Convex.Duality (X Y duality)
open Shared
variable {A B : Type} [Fintype A] [Fintype B] {E : A → B → Prop}

/-- The edges as a type, and the relation "`v` is an end of `e`". -/
abbrev Ed (E : A → B → Prop) := {p : A × B // E p.1 p.2}
def Inc : A ⊕ B → Ed E → Prop
  | .inl a, e => e.1.1 = a
  | .inr b, e => e.1.2 = b

/-- An edge has exactly one end in `A` and exactly one in `B`. -/
lemma one_end {R : Type} [AddCommMonoid R] (e : Ed E) (g : A → R) (h : B → R) :
    (∑ a, if Inc (.inl a) e then g a else 0) = g e.1.1 ∧
    (∑ b, if Inc (.inr b) e then h b else 0) = h e.1.2 := by
  constructor
  · rw [sum_eq_single_of_mem e.1.1 (mem_univ _) fun a _ i => ite_eq_right fun j => i j.symm]
    exact ite_eq_left rfl
  · rw [sum_eq_single_of_mem e.1.2 (mem_univ _) fun a _ i => ite_eq_right fun j => i j.symm]
    exact ite_eq_left rfl

/-- One row for each point and one column for each edge. -/
noncomputable def N (E : A → B → Prop) : Matrix (A ⊕ B) (Ed E) ℝ :=
  Matrix.of fun v e => if Inc v e then 1 else 0

/-- The sum of the shares at a point. -/
noncomputable abbrev deg (x : Ed E → ℝ) (v : A ⊕ B) : ℝ := (N E *ᵥ x) v

lemma deg_eq (x : Ed E → ℝ) (v : A ⊕ B) : deg x v = ∑ e with Inc v e, x e := by
  simp [deg, N, mulVec, dotProduct, sum_filter]

/-- Every edge has one end in `A` and one in `B`. -/
lemma sum_sides (x : Ed E → ℝ) :
    ∑ a, deg x (.inl a) = ∑ e, x e ∧ ∑ b, deg x (.inr b) = ∑ e, x e := by
  constructor <;>
  · simp only [deg_eq, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    first | exact (one_end e (fun _ => x e) (fun _ => x e)).1
          | exact (one_end e (fun _ => x e) (fun _ => x e)).2

/-- The conditions on the shares. -/
abbrev Shares (x : Ed E → ℝ) : Prop := 0 ≤ x ∧ N E *ᵥ x ≤ 1

/-- Step 1. Fractional choices with the same sum. -/
lemma fractional (E : A → B → Prop) : ∃ (x : Ed E → ℝ) (y : A ⊕ B → ℝ) (m : ℝ),
    Shares x ∧ ∑ e, x e = m ∧ (∀ x' : Ed E → ℝ, Shares x' → ∑ e, x' e ≤ m) ∧
    0 ≤ y ∧ (∀ a b, E a b → 1 ≤ y (.inl a) + y (.inr b)) ∧ ∑ v, y v = m := by
  obtain ⟨m, ⟨⟨x, hx, sx⟩, top⟩, ⟨y, hy, sy⟩, -⟩ := (duality (N E) 1 1).2
    ⟨0, le_rfl, by simp⟩ ⟨Fintype.card A, by
      rintro _ ⟨x, hx, rfl⟩
      simp only [one_dotProduct]
      rw [← (sum_sides x).1]
      exact (sum_le_sum fun a _ => hx.2 (.inl a)).trans (by simp)⟩
  refine ⟨x, y, m, hx, by simpa only [one_dotProduct] using sx, fun x' h => ?_, hy.1, fun a b e => ?_, by simpa only [one_dotProduct] using sy⟩
  · simpa only [one_dotProduct] using top ⟨x', h, rfl⟩
  · have h := hy.2 ⟨(a, b), e⟩
    simp only [mulVec, dotProduct, N, transpose_apply, of_apply, ite_mul, one_mul, zero_mul,
      Fintype.sum_sum_type, Pi.one_apply] at h
    rwa [(one_end _ _ (fun b => y (.inr b))).1, (one_end _ (fun a => y (.inl a)) _).2] at h

section Threshold
open MeasureTheory

/-- The thresholds `t` for which a point is taken form an interval. -/
lemma interval {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (IntegrableOn (fun t : ℝ => if t ≤ u then (1 : ℝ) else 0) (Set.Ioc 0 1) ∧
      ∫ t in Set.Ioc (0 : ℝ) 1, (if t ≤ u then (1 : ℝ) else 0) = u) ∧
    (IntegrableOn (fun t : ℝ => if 1 - t < u then (1 : ℝ) else 0) (Set.Ioc 0 1) ∧
      ∫ t in Set.Ioc (0 : ℝ) 1, (if 1 - t < u then (1 : ℝ) else 0) = u) := by
  have e1 : (fun t : ℝ => if t ≤ u then (1 : ℝ) else 0) = (Set.Iic u).indicator 1 := by
    funext t; simp [Set.indicator]
  have e2 : (fun t : ℝ => if 1 - t < u then (1 : ℝ) else 0) = (Set.Ioi (1 - u)).indicator 1 := by
    funext t; simp [Set.indicator, sub_lt_comm]
  have fin : IntegrableOn (1 : ℝ → ℝ) (Set.Ioc (0 : ℝ) 1) := integrableOn_const (by simp)
  have s1 : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic u = Set.Ioc 0 u := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]; constructor <;> intro h
    exacts [⟨h.1.1, h.2⟩, ⟨⟨h.1, h.2.trans h1⟩, h.2⟩]
  have s2 : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi (1 - u) = Set.Ioc (1 - u) 1 := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]; constructor <;> intro h
    exacts [⟨h.2, h.1.2⟩, ⟨⟨by linarith [h.1], h.2⟩, h.1⟩]
  rw [e1, e2]
  refine ⟨⟨fin.indicator measurableSet_Iic, ?_⟩, ⟨fin.indicator measurableSet_Ioi, ?_⟩⟩
  · rw [setIntegral_indicator measurableSet_Iic, s1]
    simp [h0]
  · rw [setIntegral_indicator measurableSet_Ioi, s2]
    simp [h0]

/-- Step 2. A cover with at most `m` elements. -/
lemma threshold {y : A ⊕ B → ℝ} {m : ℝ} (h0 : 0 ≤ y)
    (h : ∀ a b, E a b → 1 ≤ y (.inl a) + y (.inr b)) (hm : ∑ v, y v = m) :
    ∃ L R, Cover E L R ∧ ((L.card + R.card : ℕ) : ℝ) ≤ m := by
  let w (v : A ⊕ B) := min (y v) 1
  have w0 (v) : 0 ≤ w v := le_min (h0 v) zero_le_one
  have w1 (v) : w v ≤ 1 := min_le_right _ _
  have hw (a b) (e : E a b) : 1 ≤ w (.inl a) + w (.inr b) := by
    have := h a b e
    have := h0 (.inl a)
    have := h0 (.inr b)
    simp only [Pi.zero_apply] at *
    rcases min_choice (y (.inl a)) 1 with i | i <;> rcases min_choice (y (.inr b)) 1 with j | j <;>
      simp only [w, i, j] <;> linarith
  let L (t : ℝ) : Finset A := univ.filter fun a => t ≤ w (.inl a)
  let R (t : ℝ) : Finset B := univ.filter fun b => 1 - t < w (.inr b)
  have cov (t) : Cover E (L t) (R t) := by
    intro a b e
    by_cases i : t ≤ w (.inl a)
    · exact .inl (mem_filter.mpr ⟨mem_univ _, i⟩)
    · exact .inr (mem_filter.mpr ⟨mem_univ _, by linarith [hw a b e]⟩)
  let f (t : ℝ) : ℝ := (∑ a, if t ≤ w (.inl a) then (1 : ℝ) else 0) +
    ∑ b, if 1 - t < w (.inr b) then (1 : ℝ) else 0
  have size (t) : ((L t).card + (R t).card : ℕ) = f t := by
    simp [L, R, f]
  have iA := fun a (_ : a ∈ (univ : Finset A)) => (interval (w0 (.inl a)) (w1 _)).1.1
  have iB := fun b (_ : b ∈ (univ : Finset B)) => (interval (w0 (.inr b)) (w1 _)).2.1
  have total : ∫ t in Set.Ioc (0 : ℝ) 1, f t = ∑ v, w v := by
    rw [integral_add (integrable_finsetSum _ iA) (integrable_finsetSum _ iB),
      integral_finsetSum _ iA, integral_finsetSum _ iB, Fintype.sum_sum_type]
    congr 1
    · exact sum_congr rfl fun a _ => (interval (w0 _) (w1 _)).1.2
    · exact sum_congr rfl fun b _ => (interval (w0 _) (w1 _)).2.2
  obtain ⟨t, -, ht⟩ := exists_le_setAverage (μ := volume) (s := Set.Ioc (0 : ℝ) 1) (f := f)
    (by simp) (by simp) ((integrable_finsetSum _ iA).add (integrable_finsetSum _ iB))
  rw [setAverage_eq, total] at ht
  refine ⟨L t, R t, cov t, ?_⟩
  rw [size, ← hm]
  refine le_trans (by simpa using ht) (sum_le_sum fun v _ => min_le_left _ _)

end Threshold

lemma le_deg {x : Ed E → ℝ} (h : 0 ≤ x) {v} {e : Ed E} (i : Inc v e) : x e ≤ deg x v := by
  rw [deg_eq]
  exact single_le_sum (fun e _ => h e) (mem_filter.mpr ⟨mem_univ _, i⟩)

lemma pair_le_deg {x : Ed E → ℝ} (h : 0 ≤ x) {v} {e f : Ed E} (ne : e ≠ f) (i : Inc v e)
    (j : Inc v f) : x e + x f ≤ deg x v := by
  rw [deg_eq, ← sum_pair ne]
  refine sum_le_sum_of_subset_of_nonneg (fun g hg => mem_filter.mpr ⟨mem_univ _, ?_⟩)
    fun e _ _ => h e
  rcases mem_insert.mp hg with rfl | hg
  exacts [i, mem_singleton.mp hg ▸ j]

/-- The split edges, and the points that are not full. -/
noncomputable def split (x : Ed E → ℝ) : Finset (Ed E) := univ.filter fun e => 0 < x e ∧ x e < 1
noncomputable def notFull (x : Ed E → ℝ) : Finset (A ⊕ B) := univ.filter fun v => deg x v ≠ 1

lemma mem_split {x : Ed E → ℝ} {e} : e ∈ split x ↔ 0 < x e ∧ x e < 1 := by simp [split]

/-- Fewer equations than unknowns. -/
lemma equations (F : Finset (Ed E)) (T : Finset (A ⊕ B)) (h : T.card < F.card) :
    ∃ z : Ed E → ℝ, z ≠ 0 ∧ (∀ e ∉ F, z e = 0) ∧ ∀ v ∈ T, deg z v = 0 := by
  let g : (Ed E → ℝ) →ₗ[ℝ] (↥T ⊕ ↥Fᶜ → ℝ) := LinearMap.pi (Sum.elim
    (fun v => (LinearMap.proj v.1).comp (N E).mulVecLin) (fun e => LinearMap.proj e.1))
  have dim : Module.finrank ℝ (↥T ⊕ ↥Fᶜ → ℝ) < Module.finrank ℝ (Ed E → ℝ) := by
    have := card_add_card_compl F
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe]
    omega
  obtain ⟨z, hz, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g) dim)
  have hz : g z = 0 := hz
  exact ⟨z, ne, fun e h => congrFun hz (.inr ⟨e, mem_compl.mpr h⟩),
    fun v h => congrFun hz (.inl ⟨v, h⟩)⟩

/-- Numbers on the split edges, not all zero, whose sum at each full point is zero. -/
lemma direction {x : Ed E → ℝ} (hx : Shares x) (hF : (split x).Nonempty) :
    ∃ z : Ed E → ℝ, z ≠ 0 ∧ (∀ e ∉ split x, z e = 0) ∧ ∀ v, deg x v = 1 → deg z v = 0 := by
  let at' (v : A ⊕ B) := (split x).filter (Inc v)
  let T : Finset (A ⊕ B) := univ.filter fun v => deg x v = 1 ∧ (at' v).Nonempty
  -- No split edge at a point: the sum there is zero.
  have away {z : Ed E → ℝ} (hz : ∀ e ∉ split x, z e = 0) {v} (h : at' v = ∅) : deg z v = 0 := by
    rw [deg_eq]
    refine sum_eq_zero fun e i => hz e fun j => ?_
    exact notMem_empty e (h ▸ mem_filter.mpr ⟨j, (mem_filter.mp i).2⟩)
  -- Each point of `T` lies on at least two split edges.
  have two : ∀ v ∈ T, 2 ≤ (at' v).card := by
    intro v hv
    obtain ⟨full, e, he⟩ := (mem_filter.mp hv).2
    obtain ⟨se, ie⟩ := mem_filter.mp he
    by_contra! small
    have only : ∀ f, Inc v f → f ≠ e → x f = 0 := by
      intro f i ne
      by_contra pos
      have hp : 0 < x f := lt_of_le_of_ne (hx.1 f) (Ne.symm pos)
      have := pair_le_deg hx.1 ne i ie
      have : f ∈ at' v := mem_filter.mpr
        ⟨mem_split.mpr ⟨hp, by linarith [(mem_split.mp se).1]⟩, i⟩
      exact small.not_ge (one_lt_card.mpr ⟨f, this, e, he, ne⟩)
    rw [deg_eq, sum_eq_single_of_mem e (mem_filter.mpr ⟨mem_univ _, ie⟩)
      fun f hf ne => only f (mem_filter.mp hf).2 ne] at full
    exact (mem_split.mp se).2.ne full
  -- Each edge has two ends.
  have ends : ∑ v, (at' v).card = 2 * (split x).card := by
    simp only [at', card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_sum_type, (one_end e _ (fun _ => 1)).1, (one_end e (fun _ => 1) _).2]
  have low : 2 * T.card ≤ ∑ v ∈ T, (at' v).card := by
    rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum T _ 2 two
  have parts := sum_add_sum_compl T fun v => (at' v).card
  have done {z : Ed E → ℝ} (hz : ∀ e ∉ split x, z e = 0) (h : ∀ v ∈ T, deg z v = 0) (v)
      (full : deg x v = 1) : deg z v = 0 := by
    by_cases i : (at' v).Nonempty
    · exact h v (mem_filter.mpr ⟨mem_univ _, full, i⟩)
    · exact away hz (not_nonempty_iff_eq_empty.mp i)
  rcases (show T.card ≤ (split x).card by omega).lt_or_eq with less | same
  · obtain ⟨z, ne, out, h⟩ := equations _ T less
    exact ⟨z, ne, out, done out h⟩
  · -- Every end of a split edge is in `T`, and one equation follows from the others.
    have none : ∀ v ∉ T, at' v = ∅ := fun v hv => card_eq_zero.mp
      (sum_eq_zero_iff.mp (show ∑ v ∈ Tᶜ, (at' v).card = 0 by omega) v (mem_compl.mpr hv))
    obtain ⟨e, he⟩ := hF
    have hv : (.inl e.1.1 : A ⊕ B) ∈ T := by
      by_contra h
      exact notMem_empty e (none _ h ▸ mem_filter.mpr ⟨he, rfl⟩)
    obtain ⟨z, ne, out, h⟩ := equations (split x) (T.erase (.inl e.1.1)) (by
      rw [card_erase_of_mem hv]
      have := card_pos.mpr ⟨_, hv⟩
      omega)
    have others (v) (i : v ≠ .inl e.1.1) : deg z v = 0 := by
      by_cases j : v ∈ T
      · exact h v (mem_erase.mpr ⟨i, j⟩)
      · exact away out (none v j)
    have last : deg z (.inl e.1.1) = 0 := by
      have := (sum_sides z).1.trans (sum_sides z).2.symm
      rwa [sum_eq_zero fun b _ => others (.inr b) (by simp),
        sum_eq_single_of_mem e.1.1 (mem_univ _) fun a _ i => others _ (by simpa using i)] at this
    refine ⟨z, ne, out, done out fun v _ => ?_⟩
    by_cases i : v = .inl e.1.1
    · exact i ▸ last
    · exact others v i

/-- All conditions as numbers that must be `≥ 0`. -/
noncomputable def slack (x : Ed E → ℝ) : Ed E ⊕ Ed E ⊕ (A ⊕ B) → ℝ :=
  Sum.elim x (Sum.elim (1 - x) (1 - N E *ᵥ x))
noncomputable def change (z : Ed E → ℝ) : Ed E ⊕ Ed E ⊕ (A ⊕ B) → ℝ :=
  Sum.elim z (Sum.elim (-z) (-(N E *ᵥ z)))

lemma slack_move (x z : Ed E → ℝ) (t : ℝ) (i) :
    slack (x + t • z) i = slack x i + t * change z i := by
  rcases i with i | i | i <;>
    simp [slack, change, mulVec_add, mulVec_smul] <;> ring

lemma shares_of_slack {x : Ed E → ℝ} (h : ∀ i, 0 ≤ slack x i) : Shares x :=
  ⟨fun e => h (.inl e), fun v => sub_nonneg.mp (h (.inr (.inr v)))⟩

/-- For small `|t|`, also for negative `t`, conditions that are strict stay true. -/
lemma small {I : Type} [Fintype I] {p q : I → ℝ} (h : ∀ i, 0 ≤ p i) (h' : ∀ i, p i = 0 → q i = 0) :
    ∃ t > 0, ∀ i, 0 ≤ p i + t * q i ∧ 0 ≤ p i + -t * q i := by
  have ev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 ≤ p i + t * q i := by
    refine Filter.eventually_all.mpr fun i => ?_
    rcases (h i).eq_or_lt with z | pos
    · exact .of_forall fun t => by simp [← z, h' i z.symm]
    · have : ContinuousAt (fun t : ℝ => p i + t * q i) 0 := by fun_prop
      exact (this.eventually_const_lt (by simpa using pos)).mono fun _ => le_of_lt
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨r / 2, by positivity, fun i => ⟨hb ?_ i, hb ?_ i⟩⟩ <;>
    simp [abs_of_pos hr] <;> linarith

/-- Let `t` grow until for the first time a condition becomes an equality. -/
lemma first_time {I : Type} [Fintype I] {p q : I → ℝ} (h : ∀ i, 0 ≤ p i) (neg : ∃ i, q i < 0) :
    ∃ t, (∀ i, 0 ≤ p i + t * q i) ∧ ∃ i, q i < 0 ∧ p i + t * q i = 0 := by
  obtain ⟨i, hi, least⟩ := exists_min_image (univ.filter fun i => q i < 0) (fun i => p i / -q i)
    (neg.imp fun i hi => mem_filter.mpr ⟨mem_univ _, hi⟩)
  have qi := (mem_filter.mp hi).2
  refine ⟨p i / -q i, fun l => ?_, i, qi, ?_⟩
  · have t0 : 0 ≤ p i / -q i := div_nonneg (h i) (by linarith)
    rcases lt_or_ge (q l) 0 with ql | ql
    · have := (le_div_iff₀ (by linarith)).mp (least l (mem_filter.mpr ⟨mem_univ _, ql⟩))
      linarith
    · exact add_nonneg (h l) (mul_nonneg t0 ql)
  · field_simp [qi.ne]
    ring

/-- A split edge allows a change with the same sum and with fewer split edges or fewer points that
are not full. -/
lemma improve {x : Ed E → ℝ} (hx : Shares x)
    (top : ∀ x' : Ed E → ℝ, Shares x' → ∑ e, x' e ≤ ∑ e, x e) (hF : (split x).Nonempty) :
    ∃ x' : Ed E → ℝ, Shares x' ∧ ∑ e, x' e = ∑ e, x e ∧
      (split x').card + (notFull x').card < (split x).card + (notFull x).card := by
  obtain ⟨z, ne, out, full⟩ := direction hx hF
  have one (e : Ed E) : x e ≤ 1 := (le_deg hx.1 (v := .inl e.1.1) rfl).trans (hx.2 _)
  have s0 : ∀ i, 0 ≤ slack x i := by
    rintro (e | e | v)
    exacts [hx.1 e, sub_nonneg.mpr (one e), sub_nonneg.mpr (hx.2 v)]
  have fixed : ∀ i, slack x i = 0 → change z i = 0 := by
    rintro (e | e | v) h
    · exact out e fun i => (mem_split.mp i).1.ne' h
    · exact neg_eq_zero.mpr (out e fun i => (mem_split.mp i).2.ne (sub_eq_zero.mp h).symm)
    · exact neg_eq_zero.mpr (full v (sub_eq_zero.mp h).symm)
  have sum_move (t : ℝ) : ∑ e, (x + t • z) e = ∑ e, x e + t * ∑ e, z e := by
    simp [sum_add_distrib, mul_sum]
  -- As the sum is the largest, `z` has the sum zero.
  have sz : ∑ e, z e = 0 := by
    obtain ⟨t, ht, h⟩ := small s0 fixed
    have a := top _ (shares_of_slack fun i => (slack_move x z t i).symm ▸ (h i).1)
    have b := top _ (shares_of_slack fun i => (slack_move x z (-t) i).symm ▸ (h i).2)
    rw [sum_move] at a b
    have : t * ∑ e, z e = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht.ne'
  have neg : ∃ i, change z i < 0 := by
    by_contra! h
    exact ne (funext fun e => (sum_eq_zero_iff_of_nonneg fun e _ => h (.inl e)).mp sz e (mem_univ _))
  obtain ⟨t, good, i, hi, hit⟩ := first_time s0 neg
  simp only [← slack_move] at good hit
  -- Nothing becomes split, and full points stay full.
  have keep (i) (h : slack x i = 0) : slack (x + t • z) i = 0 := by
    rw [slack_move, h, fixed i h, mul_zero, add_zero]
  have eqs (w : Ed E → ℝ) (hw : ∀ i, 0 ≤ slack w i) :
      (∀ e, e ∈ split w ↔ slack w (.inl e) ≠ 0 ∧ slack w (.inr (.inl e)) ≠ 0) ∧
      ∀ v, v ∈ notFull w ↔ slack w (.inr (.inr v)) ≠ 0 := by
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have a := hw (.inl e)
      have b := hw (.inr (.inl e))
      simp only [slack, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.one_apply, sub_nonneg] at a b ⊢
      rw [mem_split, sub_ne_zero]
      exact ⟨fun h => ⟨h.1.ne', h.2.ne'⟩, fun h => ⟨a.lt_of_ne' h.1, b.lt_of_ne' h.2⟩⟩
    · simp only [notFull, slack, mem_filter, mem_univ, true_and, Sum.elim_inr, Pi.sub_apply,
        Pi.one_apply, sub_ne_zero]
      exact ne_comm
  obtain ⟨S, V⟩ := eqs x s0
  obtain ⟨S', V'⟩ := eqs _ good
  have subS : split (x + t • z) ⊆ split x := fun e h =>
    (S e).mpr (((S' e).mp h).imp (mt (keep _)) (mt (keep _)))
  have subV : notFull (x + t • z) ⊆ notFull x := fun v h => (V v).mpr (mt (keep _) ((V' v).mp h))
  have was : slack x i ≠ 0 := fun h => hi.ne (fixed i h)
  refine ⟨x + t • z, shares_of_slack good, by rw [sum_move, sz, mul_zero, add_zero], ?_⟩
  have moved {e} (h : change z (.inl e) ≠ 0) : e ∈ split x := by
    by_contra o
    exact h (out e o)
  rcases i with e | e | v
  · exact Nat.add_lt_add_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset subS).mpr
      ⟨e, moved hi.ne, fun h => ((S' e).mp h).1 hit⟩)) (card_le_card subV)
  · exact Nat.add_lt_add_of_lt_of_le (card_lt_card ((ssubset_iff_of_subset subS).mpr
      ⟨e, moved (neg_ne_zero.mp hi.ne), fun h => ((S' e).mp h).2 hit⟩)) (card_le_card subV)
  · exact Nat.add_lt_add_of_le_of_lt (card_le_card subS) (card_lt_card
      ((ssubset_iff_of_subset subV).mpr ⟨v, (V v).mpr was, fun h => (V' v).mp h hit⟩))

/-- Step 3. As many independent edges as the largest sum of shares. -/
lemma whole {x : Ed E → ℝ} {m : ℝ} (hx : Shares x) (sx : ∑ e, x e = m)
    (top : ∀ x' : Ed E → ℝ, Shares x' → ∑ e, x' e ≤ m) :
    ∃ M : Edges A B, Match E M ∧ (M.card : ℝ) = m := by
  have ex : ∃ n, ∃ x : Ed E → ℝ, Shares x ∧ ∑ e, x e = m ∧
    (split x).card + (notFull x).card = n := ⟨_, x, hx, sx, rfl⟩
  obtain ⟨u, hu, su, num⟩ := Nat.find_spec ex
  have none : split u = ∅ := by
    by_contra h
    obtain ⟨v, hv, sv, less⟩ := improve hu (su.symm ▸ top) (ne_empty_iff_nonempty.mp h)
    exact Nat.find_min ex (num ▸ less) ⟨v, hv, sv.trans su, rfl⟩
  have int (e : Ed E) : u e = if u e = 1 then 1 else 0 := by
    split_ifs with h
    · exact h
    · by_contra pos
      have le : u e ≤ 1 := (le_deg hu.1 (v := .inl e.1.1) rfl).trans (hu.2 _)
      exact notMem_empty e (none ▸ mem_split.mpr
        ⟨lt_of_le_of_ne (hu.1 e) (Ne.symm pos), le.lt_of_ne h⟩)
  have sep {v} {e f : Ed E} (he : u e = 1) (hf : u f = 1) (i : Inc v e) (j : Inc v f) : e = f := by
    by_contra ne
    have a := pair_le_deg hu.1 ne i j
    have b : deg u v ≤ 1 := hu.2 v
    linarith
  let M : Edges A B := (univ.filter fun e : Ed E => u e = 1).map (Function.Embedding.subtype _)
  have mem {p} (h : p ∈ M) : ∃ i : E p.1 p.2, u ⟨p, i⟩ = 1 := by
    obtain ⟨e, he, rfl⟩ := mem_map.mp h
    exact ⟨e.2, (mem_filter.mp he).2⟩
  refine ⟨M, ⟨fun p h => (mem h).1, ?_, ?_⟩, ?_⟩
  · intro p hp q hq e
    obtain ⟨i, hi⟩ := mem hp
    obtain ⟨j, hj⟩ := mem hq
    exact congrArg Subtype.val (sep (v := .inl q.1) hi hj e rfl)
  · intro p hp q hq e
    obtain ⟨i, hi⟩ := mem hp
    obtain ⟨j, hj⟩ := mem hq
    exact congrArg Subtype.val (sep (v := .inr q.2) hi hj e rfl)
  · rw [card_map, card_filter, ← su, sum_congr rfl fun e _ => int e]
    push_cast
    rfl

/-- comb.order.konig.proof-by-linear-programming -/
theorem byLinearProgramming (E : A → B → Prop) : Extrema E := by
  obtain ⟨x, y, m, hx, sx, top, hy, edge, sy⟩ := fractional E
  obtain ⟨L, R, c, hC⟩ := threshold hy edge sy
  obtain ⟨M, hM, size⟩ := whole hx sx top
  exact both_optimal hM c (by rw [← size] at hC; exact_mod_cast hC)

end Arche.Lessons.CombSecondProofs.KonigLinear
