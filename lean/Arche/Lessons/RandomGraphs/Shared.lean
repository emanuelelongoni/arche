import Mathlib
import Arche.Lessons.FiniteChance.Space

/-! The random graph `G(n,p)` as a finite probability space, for the folder `RandomGraphs`.

The graph `G` on a finite set `V` has the weight `p ^ m * (1 - p) ^ (n.choose 2 - m)`, where `m` is
the number of its edges. The weight is a polynomial in `p`, so `mean p f` and `prob p A` are defined
for every real `p`; the inequalities need `0 ≤ p ≤ 1`, and then `law` is a probability space in the
sense of `FiniteChance.Space`. The pairs are edges independently with the probability `p`: see
`cylinder` and `mean_prod`, and `mean_mul_of_disjoint` in `Independence`. -/

noncomputable section
open Finset SimpleGraph Filter
open scoped Classical Topology
namespace Arche.Lessons.RandomGraphs.Shared
open Arche.Lessons.FiniteChance

variable {V : Type} [Fintype V]

/-- The pairs of different vertices. -/
abbrev Pair (V : Type) := {e : Sym2 V // ¬ e.IsDiag}

/-- prob.graphs.model: the probability of a given graph. -/
def weight (p : ℝ) (G : SimpleGraph V) : ℝ :=
  p ^ #G.edgeFinset * (1 - p) ^ ((Fintype.card V).choose 2 - #G.edgeFinset)

/-- The expectation of a function of the random graph. -/
def mean (p : ℝ) (f : SimpleGraph V → ℝ) : ℝ := ∑ G, weight p G * f G

/-- The indicator of a proposition. -/
def ind (a : Prop) : ℝ := if a then 1 else 0

/-- The probability that the random graph has the property `A`. -/
def prob (p : ℝ) (A : SimpleGraph V → Prop) : ℝ := mean p fun G => ind (A G)

@[simp] lemma ind_true : ind True = 1 := ite_eq_left trivial
@[simp] lemma ind_false : ind False = 0 := ite_eq_right not_false
lemma ind_pos {a : Prop} (h : a) : ind a = 1 := ite_eq_left h
lemma ind_neg {a : Prop} (h : ¬ a) : ind a = 0 := ite_eq_right h
lemma ind_nonneg (a : Prop) : 0 ≤ ind a := by unfold ind; split_ifs <;> norm_num

lemma ind_mono {a b : Prop} (h : a → b) : ind a ≤ ind b := by
  by_cases ha : a
  · rw [ind_pos ha, ind_pos (h ha)]
  · rw [ind_neg ha]; exact ind_nonneg b

lemma ind_and (a b : Prop) : ind (a ∧ b) = ind a * ind b := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

lemma ind_not (a : Prop) : ind (¬ a) = 1 - ind a := by by_cases ha : a <;> simp [ha]

lemma ind_forall {ι : Type*} [Fintype ι] (a : ι → Prop) : ∏ i, ind (a i) = ind (∀ i, a i) := by
  by_cases h : ∀ i, a i
  · rw [ind_pos h]; exact prod_eq_one fun i _ => ind_pos (h i)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ind_neg h]; exact prod_eq_zero (mem_univ i) (ind_neg hi)

/-! ### The pairs are independent -/

/-- One toss of the coin. -/
def coin (p : ℝ) (a : Prop) : ℝ := if a then p else 1 - p

lemma card_pair : Fintype.card (Pair V) = (Fintype.card V).choose 2 := Sym2.card_subtype_not_diag

lemma weight_eq (p : ℝ) (G : SimpleGraph V) :
    weight p G = ∏ e : Pair V, coin p (e.1 ∈ G.edgeSet) := by
  have h1 : #(univ.filter fun e : Pair V => e.1 ∈ G.edgeSet) = #G.edgeFinset := by
    refine card_bij (fun e _ => e.1) (fun e he => by simpa using he)
      (fun a _ b _ h => Subtype.ext h) fun e he => ?_
    exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)⟩, by simpa using he, rfl⟩
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Pair V)))
    fun e : Pair V => e.1 ∈ G.edgeSet
  rw [h1, card_univ, card_pair] at h2
  unfold weight coin
  rw [← h2, Nat.add_sub_cancel_left, ← h1, ← prod_const, ← prod_const]
  exact (prod_ite (s := univ) (p := fun e : Pair V => e.1 ∈ G.edgeSet)
    (fun _ => p) (fun _ => 1 - p)).symm.trans (prod_congr rfl fun e _ => by congr)

/-- A graph is a choice for each pair. -/
def choices : SimpleGraph V ≃ (Pair V → Prop) where
  toFun G e := e.1 ∈ G.edgeSet
  invFun x := fromEdgeSet {e | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩}
  left_inv G := by
    ext u v
    simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mk_isDiag_iff]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨h.ne, h⟩, h.ne⟩⟩
  right_inv x := by
    funext e
    simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq, eq_iff_iff]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨e.2, h⟩, e.2⟩⟩

/-- A sum over all graphs of a product over the pairs. -/
lemma sum_prod (f : Pair V → Prop → ℝ) :
    ∑ G : SimpleGraph V, ∏ e, f e (e.1 ∈ G.edgeSet) = ∏ e, (f e True + f e False) := by
  have h := prod_univ_sum (fun _ : Pair V => (univ : Finset Prop)) f
  rw [Fintype.piFinset_univ] at h
  rw [show (∏ e, (f e True + f e False)) = ∏ e, ∑ a : Prop, f e a from
    prod_congr rfl fun e _ => by simp [Fintype.univ_Prop], h]
  exact Fintype.sum_equiv choices _ _ fun G => rfl

/-- The expectation of a product of functions of the single pairs. -/
lemma mean_prod (p : ℝ) (f : Pair V → Prop → ℝ) :
    mean p (fun G : SimpleGraph V => ∏ e, f e (e.1 ∈ G.edgeSet)) =
      ∏ e, (p * f e True + (1 - p) * f e False) := by
  unfold mean
  simp_rw [weight_eq, ← prod_mul_distrib]
  rw [sum_prod fun e a => coin p a * f e a]
  simp [coin]

/-- The probability that the pairs in `S` are edges and those in `T` are not. -/
lemma cylinder (p : ℝ) (S T : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hT : ∀ e ∈ T, ¬ e.IsDiag) (h : Disjoint S T) :
    prob p (fun G : SimpleGraph V => (∀ e ∈ S, e ∈ G.edgeSet) ∧ ∀ e ∈ T, e ∉ G.edgeSet) =
      p ^ #S * (1 - p) ^ #T := by
  have key := mean_prod (V := V) p fun e a =>
    ind ((e.1 ∈ S → a) ∧ (e.1 ∈ T → ¬ a))
  have l : ∀ G : SimpleGraph V,
      (∏ e : Pair V, ind ((e.1 ∈ S → e.1 ∈ G.edgeSet) ∧ (e.1 ∈ T → ¬ e.1 ∈ G.edgeSet))) =
      ind ((∀ e ∈ S, e ∈ G.edgeSet) ∧ ∀ e ∈ T, e ∉ G.edgeSet) := by
    intro G
    rw [ind_forall]
    congr 1
    rw [eq_iff_iff]
    exact ⟨fun a => ⟨fun e he => (a ⟨e, hS e he⟩).1 he, fun e he => (a ⟨e, hT e he⟩).2 he⟩,
      fun a e => ⟨a.1 e, a.2 e⟩⟩
  rw [funext l] at key
  unfold prob
  rw [key]
  have r : ∀ e : Pair V, (p * ind ((e.1 ∈ S → True) ∧ (e.1 ∈ T → ¬ True)) +
      (1 - p) * ind ((e.1 ∈ S → False) ∧ (e.1 ∈ T → ¬ False))) =
      (if e.1 ∈ S then p else 1) * if e.1 ∈ T then 1 - p else 1 := by
    intro e
    by_cases hs : e.1 ∈ S
    · have := disjoint_left.mp h hs
      simp [hs, this]
    · by_cases ht : e.1 ∈ T <;> simp [hs, ht]
  simp_rw [r, prod_mul_distrib]
  have c : ∀ (U : Finset (Sym2 V)) (_ : ∀ e ∈ U, ¬ e.IsDiag) (a : ℝ),
      (∏ e : Pair V, if e.1 ∈ U then a else 1) = a ^ #U := by
    intro U hU a
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 1
    exact card_bij (fun e _ => e.1) (fun e he => by simpa using he)
      (fun a _ b _ h => Subtype.ext h) fun e he => ⟨⟨e, hU e he⟩, by simpa using he, rfl⟩
  rw [c S hS, c T hT]

lemma contains (p : ℝ) (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    prob p (fun G : SimpleGraph V => ∀ e ∈ S, e ∈ G.edgeSet) = p ^ #S := by
  simpa using cylinder p S ∅ hS (by simp) (disjoint_empty_right _)

lemma avoids (p : ℝ) (T : Finset (Sym2 V)) (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    prob p (fun G : SimpleGraph V => ∀ e ∈ T, e ∉ G.edgeSet) = (1 - p) ^ #T := by
  simpa using cylinder p ∅ T (by simp) hT (disjoint_empty_left _)

/-! ### Expectations -/

lemma total (p : ℝ) : ∑ G : SimpleGraph V, weight p G = 1 := by
  simpa [prob, mean] using contains (V := V) p ∅ (by simp)

lemma weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (G : SimpleGraph V) : 0 ≤ weight p G :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

lemma mean_const (p a : ℝ) : mean p (fun _ : SimpleGraph V => a) = a := by
  unfold mean; rw [← sum_mul, total, one_mul]

lemma mean_add (p : ℝ) (f g : SimpleGraph V → ℝ) :
    mean p (fun G => f G + g G) = mean p f + mean p g := by
  simp [mean, mul_add, sum_add_distrib]

lemma mean_sub (p : ℝ) (f g : SimpleGraph V → ℝ) :
    mean p (fun G => f G - g G) = mean p f - mean p g := by
  simp [mean, mul_sub, sum_sub_distrib]

lemma mean_smul (p a : ℝ) (f : SimpleGraph V → ℝ) : mean p (fun G => a * f G) = a * mean p f := by
  simp only [mean, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma mean_sum (p : ℝ) {κ : Type*} (s : Finset κ) (f : κ → SimpleGraph V → ℝ) :
    mean p (fun G => ∑ k ∈ s, f k G) = ∑ k ∈ s, mean p (f k) := by
  simp only [mean, mul_sum]; exact sum_comm

/-- The mean of the number of objects with a random property is the sum of the probabilities. -/
lemma mean_card (p : ℝ) {κ : Type*} (s : Finset κ) (A : κ → SimpleGraph V → Prop)
    [∀ G, DecidablePred fun k => A k G] :
    mean p (fun G => (#(s.filter fun k => A k G) : ℝ)) = ∑ k ∈ s, prob p (A k) := by
  have e : ∀ G, (#(s.filter fun k => A k G) : ℝ) = ∑ k ∈ s, ind (A k G) := fun G => by
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun k _ => by unfold ind; split_ifs <;> simp
  simp_rw [e, mean_sum]
  rfl

lemma prob_not (p : ℝ) (A : SimpleGraph V → Prop) : prob p (fun G => ¬ A G) = 1 - prob p A := by
  simp only [prob, ind_not, mean_sub, mean_const]

section Bounds
variable {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
include h0 h1

lemma mean_mono {f g : SimpleGraph V → ℝ} (h : ∀ G, f G ≤ g G) : mean p f ≤ mean p g :=
  sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (h G) (weight_nonneg h0 h1 G)

lemma mean_nonneg {f : SimpleGraph V → ℝ} (h : ∀ G, 0 ≤ f G) : 0 ≤ mean p f :=
  (mean_const (V := V) p 0).symm.trans_le (mean_mono h0 h1 h)

lemma prob_mono {A B : SimpleGraph V → Prop} (h : ∀ G, A G → B G) : prob p A ≤ prob p B :=
  mean_mono h0 h1 fun G => ind_mono (h G)

lemma prob_nonneg (A : SimpleGraph V → Prop) : 0 ≤ prob p A :=
  mean_nonneg h0 h1 fun _ => ind_nonneg _

lemma prob_le_one (A : SimpleGraph V → Prop) : prob p A ≤ 1 := by
  have := prob_nonneg (V := V) h0 h1 fun G => ¬ A G
  rw [prob_not] at this; linarith

/-- The union bound. -/
lemma prob_exists_le {κ : Type*} (s : Finset κ) (A : κ → SimpleGraph V → Prop) :
    prob p (fun G => ∃ k ∈ s, A k G) ≤ ∑ k ∈ s, prob p (A k) := by
  unfold prob
  rw [← mean_sum]
  refine mean_mono h0 h1 fun G => ?_
  have pos : ∀ k ∈ s, 0 ≤ ind (A k G) := fun k _ => ind_nonneg _
  by_cases h : ∃ k ∈ s, A k G
  · obtain ⟨k, hk, a⟩ := h
    rw [ind_pos ⟨k, hk, a⟩, ← ind_pos a]
    exact single_le_sum pos hk
  · rw [ind_neg h]; exact sum_nonneg pos

lemma prob_or_le (A B : SimpleGraph V → Prop) :
    prob p (fun G => A G ∨ B G) ≤ prob p A + prob p B := by
  unfold prob
  rw [← mean_add]
  refine mean_mono h0 h1 fun G => ?_
  by_cases a : A G <;> by_cases b : B G <;> simp [a, b]

/-- Some graph is not worse than the mean. -/
lemma exists_le_mean (f : SimpleGraph V → ℝ) : ∃ G, f G ≤ mean p f := by
  obtain ⟨G, _, hG⟩ := exists_min_image univ f univ_nonempty
  exact ⟨G, (mean_const p (f G)).symm.trans_le (mean_mono h0 h1 fun H => hG H (mem_univ _))⟩

/-- The random graph as a probability space. -/
def law : Space.Law (SimpleGraph V) := ⟨weight p, weight_nonneg h0 h1, total p⟩

lemma E_law (f : SimpleGraph V → ℝ) : Space.E (law h0 h1) f = mean p f :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma P_law (A : SimpleGraph V → Prop) : Space.P (law h0 h1) A = prob p A := E_law h0 h1 _


end Bounds

/-! ### Properties of graphs and thresholds -/

/-- A property of the graphs on `{0, …, n-1}` for each `n`. -/
abbrev Property := ∀ n : ℕ, SimpleGraph (Fin n) → Prop

/-- prob.graphs.model: the property is preserved when edges are added. -/
def Increasing (A : Property) : Prop := ∀ n, ∀ G H : SimpleGraph (Fin n), G ≤ H → A n G → A n H

/-- prob.graphs.model: for each large `n` some graph has the property and some graph does not. -/
def Nontrivial (A : Property) : Prop := ∀ᶠ n in atTop, (∃ G, A n G) ∧ ∃ G, ¬ A n G

/-- prob.graphs.model: the property holds with high probability for `G(n, p n)`. -/
def Whp (p : ℕ → ℝ) (A : Property) : Prop := Tendsto (fun n => prob (p n) (A n)) atTop (𝓝 1)

/-- prob.graphs.model: `q` is a threshold for the property. -/
def IsThreshold (A : Property) (q : ℕ → ℝ) : Prop :=
  ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
    (Tendsto (fun n => p n / q n) atTop (𝓝 0) → Tendsto (fun n => prob (p n) (A n)) atTop (𝓝 0)) ∧
    (Tendsto (fun n => p n / q n) atTop atTop → Tendsto (fun n => prob (p n) (A n)) atTop (𝓝 1))

end Arche.Lessons.RandomGraphs.Shared
