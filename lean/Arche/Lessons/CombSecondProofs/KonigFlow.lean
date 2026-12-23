import Arche.Lessons.CombSecondProofs.Shared
import Arche.Lessons.Matchings.Flow

/-! König's theorem from the theorem on the largest flow and the smallest cut. -/

namespace Arche.Lessons.CombSecondProofs.KonigFlow
open Finset
open scoped Classical
open Arche.Lessons.Matchings.Konig (Edges Match Cover Extrema)
open Arche.Lessons.Matchings.Flow (net cap Cut Bounds Feasible maxFlow)
open Shared
variable {A B : Type} [Fintype A] [Fintype B] {E : A → B → Prop}

/-- The points of the network: `A`, `B` and two new points. -/
abbrev Pt (A B : Type) := Bool ⊕ (A ⊕ B)
abbrev source : Pt A B := .inl false
abbrev sink : Pt A B := .inl true
abbrev left (a : A) : Pt A B := .inr (.inl a)
abbrev right (b : B) : Pt A B := .inr (.inr b)

/-- The capacities. -/
noncomputable def C (E : A → B → Prop) : Pt A B → Pt A B → ℤ
  | .inl false, .inr (.inl _) => 1
  | .inr (.inr _), .inl true => 1
  | .inr (.inl a), .inr (.inr b) => if E a b then Fintype.card A + 1 else 0
  | _, _ => 0

omit [Fintype B] in
lemma C_nonneg (x y : Pt A B) : 0 ≤ C E x y := by
  unfold C
  split <;> positivity

/-- Numbers `≥ 0` with a sum of at most `1`: only one of them is `≥ 1`. -/
lemma unique {I : Type} [Fintype I] {g : I → ℤ} (h0 : ∀ i, 0 ≤ g i) (h1 : ∑ i, g i ≤ 1) {i j : I}
    (hi : 1 ≤ g i) (hj : 1 ≤ g j) : i = j := by
  by_contra ne
  have := sum_le_sum_of_subset_of_nonneg (subset_univ {i, j}) fun l _ _ => h0 l
  rw [sum_pair ne] at this
  omega

section Flow
variable {F : Pt A B → Pt A B → ℤ}

/-- Only from the source can anything flow to `a`, and only to the sink from `b`. -/
lemma sums (hF : Feasible source sink (C E) F) :
    (∀ a, ∑ b, F (left a) (right b) = F source (left a)) ∧
    (∀ b, ∑ a, F (left a) (right b) = F (right b) sink) ∧
    net F source = ∑ a, F source (left a) := by
  have z {x y} (h : C E x y = 0) : F x y = 0 := le_antisymm (h ▸ (hF.1 x y).2) (hF.1 x y).1
  refine ⟨fun a => ?_, fun b => ?_, ?_⟩
  · have h := hF.2 (left a) (by simp) (by simp)
    have h1 : F (left a) source = 0 := z rfl
    have h2 : F (left a) sink = 0 := z rfl
    have h3 : F sink (left a) = 0 := z rfl
    have h4 (x) : F (left a) (left x) = 0 := z rfl
    have h5 (x) : F (left x) (left a) = 0 := z rfl
    have h6 (y) : F (right y) (left a) = 0 := z rfl
    simp only [net, Fintype.sum_sum_type, Fintype.sum_bool, h1, h2, h3, h4, h5, h6, sub_zero,
      sum_const_zero] at h
    linarith
  · have h := hF.2 (right b) (by simp) (by simp)
    have h1 : F (right b) source = 0 := z rfl
    have h2 : F source (right b) = 0 := z rfl
    have h3 : F sink (right b) = 0 := z rfl
    have h4 (x) : F (right b) (left x) = 0 := z rfl
    have h5 (x) : F (right x) (right b) = 0 := z rfl
    have h6 (y) : F (right b) (right y) = 0 := z rfl
    simp only [net, Fintype.sum_sum_type, Fintype.sum_bool, h1, h2, h3, h4, h5, h6, sub_zero,
      zero_sub, sum_const_zero, sum_neg_distrib] at h
    linarith
  · have h1 : F source sink = 0 := z rfl
    have h2 : F sink source = 0 := z rfl
    have h3 (x) : F (left x) source = 0 := z rfl
    have h4 (x) : F (right x) source = 0 := z rfl
    have h5 (x) : F source (right x) = 0 := z rfl
    simp [net, Fintype.sum_sum_type, h1, h2, h3, h4, h5]

/-- Step 2. The edges with a positive flow are independent, and their number is the value. -/
lemma edges (hF : Feasible source sink (C E) F) :
    ∃ M : Edges A B, Match E M ∧ (M.card : ℤ) = net F source := by
  obtain ⟨atA, atB, value⟩ := sums hF
  have nn (a b) : 0 ≤ F (left a) (right b) := (hF.1 _ _).1
  have hA (a) : ∑ b, F (left a) (right b) ≤ 1 := (atA a).trans_le (hF.1 source (left a)).2
  have hB (b) : ∑ a, F (left a) (right b) ≤ 1 := (atB b).trans_le (hF.1 (right b) sink).2
  let M : Edges A B := univ.filter fun p => E p.1 p.2 ∧ 1 ≤ F (left p.1) (right p.2)
  have mem {p} (h : p ∈ M) : E p.1 p.2 ∧ 1 ≤ F (left p.1) (right p.2) := (mem_filter.mp h).2
  refine ⟨M, ⟨fun p h => (mem h).1, ?_, ?_⟩, ?_⟩
  · intro p hp q hq e
    have hq' := (mem hq).2
    rw [← e] at hq'
    exact Prod.ext e (unique (nn p.1) (hA p.1) (mem hp).2 hq')
  · intro p hp q hq e
    have hq' := (mem hq).2
    rw [← e] at hq'
    exact Prod.ext (unique (fun a => nn a p.2) (hB p.2) (mem hp).2 hq') e
  · have one (a : A) (b : B) : F (left a) (right b) =
        if E a b ∧ 1 ≤ F (left a) (right b) then 1 else 0 := by
      have le := (single_le_sum (fun b _ => nn a b) (mem_univ b)).trans (hA a)
      have := nn a b
      split_ifs with h
      · omega
      · by_cases e : E a b
        · have := mt (And.intro e) h
          omega
        · have up : F (left a) (right b) ≤ if E a b then (Fintype.card A : ℤ) + 1 else 0 :=
            (hF.1 (left a) (right b)).2
          rw [ite_eq_right e] at up
          omega
    rw [value, ← sum_congr rfl fun a _ => atA a, card_filter, ← univ_product_univ, sum_product]
    push_cast
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => (one a b).symm
end Flow

/-- The capacity of `S` as a sum over all pairs. -/
lemma cap_eq (S : Finset (Pt A B)) :
    cap (C E) S = ∑ x, ∑ y, if x ∈ S ∧ y ∉ S then C E x y else 0 := by
  unfold cap
  rw [← sum_subset (subset_univ S)]
  · refine sum_congr rfl fun x hx => ?_
    rw [← sum_subset (subset_univ Sᶜ)]
    · exact sum_congr rfl fun y hy => (ite_eq_left ⟨hx, mem_compl.mp hy⟩).symm
    · exact fun y _ hy => ite_eq_right fun h => hy (mem_compl.mpr h.2)
  · exact fun x _ hx => sum_eq_zero fun y _ => ite_eq_right fun h => hx h.1

/-- The cut that consists of the source alone. -/
lemma cap_source : cap (C E) {source} = Fintype.card A := by
  rw [cap_eq]
  simp [Fintype.sum_sum_type, C]

/-- Step 3. A cut with the smallest capacity gives a cover. -/
lemma cover {S : Finset (Pt A B)} (hS : Cut source sink S)
    (small : cap (C E) S ≤ cap (C E) {source}) :
    ∃ L R, Cover E L R ∧ ((L.card + R.card : ℕ) : ℤ) = cap (C E) S := by
  have none (a b) (e : E a b) (ha : left a ∈ S) : right b ∈ S := by
    by_contra hb
    have h1 : C E (left a) (right b) ≤ ∑ y ∈ Sᶜ, C E (left a) y :=
      single_le_sum (fun y _ => C_nonneg _ y) (mem_compl.mpr hb)
    have h2 : ∑ y ∈ Sᶜ, C E (left a) y ≤ cap (C E) S :=
      single_le_sum (f := fun x => ∑ y ∈ Sᶜ, C E x y)
        (fun x _ => sum_nonneg fun y _ => C_nonneg x y) ha
    have h3 : C E (left a) (right b) = Fintype.card A + 1 := ite_eq_left e
    rw [cap_source] at small
    omega
  refine ⟨univ.filter fun a => left a ∉ S, univ.filter fun b => right b ∈ S, ?_, ?_⟩
  · intro a b e
    by_cases h : left a ∈ S
    · exact .inr (mem_filter.mpr ⟨mem_univ _, none a b e h⟩)
    · exact .inl (mem_filter.mpr ⟨mem_univ _, h⟩)
  · have inner (a b) : (if left a ∈ S ∧ right b ∉ S then C E (left a) (right b) else 0) = 0 := by
      split_ifs with h
      · exact ite_eq_right fun e => h.2 (none a b e h.1)
      · rfl
    rw [cap_eq]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, inner]
    simp only [C, hS.1, hS.2, card_filter]
    simp

/-- comb.order.konig.proof-by-flows -/
theorem byFlows (E : A → B → Prop) : Extrema E := by
  obtain ⟨F, S, hF, hS, eq, -, -, small⟩ :=
    maxFlow (s := (source : Pt A B)) (t := sink) (by simp) (C_nonneg (E := E))
  obtain ⟨M, m, hM⟩ := edges hF
  obtain ⟨L, R, c, hC⟩ := cover hS (small _ ⟨mem_singleton_self _, by simp⟩)
  exact both_optimal m c (by omega)

end Arche.Lessons.CombSecondProofs.KonigFlow
