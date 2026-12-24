import Arche.Lessons.Quivers.Interval
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The number of the bars from `i` to `j` as an alternating sum of ranks
(`ring.quivers.barcode`, part (a)). -/

namespace Arche.Lessons.Quivers.Ranks

open Rep Adapted IntervalOrder _root_.Arche.Lessons.Quivers.Interval

universe u
variable {K : Type u} [Field K] {n : ℕ}

/-- The line `V 1 → V 2 → ⋯ → V n`. Its vertices are numbered from `0` in Lean. -/
@[reducible] def up (n : ℕ) : Quiv (Fin n) (Fin (n - 1)) where
  src a := ⟨a, by omega⟩
  tgt a := ⟨a + 1, by omega⟩

lemma up_line : IsLine (up n) := fun _ => .inl ⟨rfl, rfl⟩

/-- The composite of the `d` maps from the vertex `i` to the vertex `i + d`. -/
def comp (V : Rep K (up n)) (i : ℕ) :
    ∀ (d : ℕ) (h : i + d < n), V.obj ⟨i, by omega⟩ →ₗ[K] V.obj ⟨i + d, h⟩
  | 0, _ => LinearMap.id
  | d + 1, h => V.map ⟨i + d, by omega⟩ ∘ₗ comp V i d (by omega)

/-- The rank `r(i, j)` of the composite map `V i → V j`, where the vertices are numbered
`1, …, n`, and `0` for `i = 0` or `j = n + 1`. -/
noncomputable def rk (V : Rep K (up n)) (i j : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ j ∧ j ≤ n then
    Module.finrank K (LinearMap.range (comp V (i - 1) (j - i) (by omega))) else 0

variable {V : Rep K (up n)} {ι : Type} [Fintype ι] {lo hi : ι → ℕ} {v : ι → ∀ k, V.obj k}

/-- The composite map sends the vector of a bar to the vector of the same bar. -/
lemma comp_vec (h : Adapted V (fun _ => True) (Live lo hi) v) (x : ι) (i : ℕ) (hx : lo x ≤ i) :
    ∀ (d : ℕ) (hd : i + d < n), comp V i d hd (v x _) = v x _ := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    change V.map ⟨i + d, _⟩ (comp V i d _ (v x _)) = _
    rw [ih (by omega)]
    by_cases hl : i + d ≤ hi x
    · exact h.map ⟨i + d, by omega⟩ trivial trivial x ⟨by change lo x ≤ i + d; omega, hl⟩
    · rw [h.dead x ⟨i + d, by omega⟩ fun h' => hl h'.2, map_zero]
      exact (h.dead x _ fun h' => hl (by have : i + (d + 1) ≤ hi x := h'.2; omega)).symm

/-- The rank counts the bars that live at both vertices. For one bar it is `1` or `0`, and it is
additive for direct sums. -/
lemma rk_eq (h : Adapted V (fun _ => True) (Live lo hi) v) (hn : ∀ x, hi x < n) {i j : ℕ}
    (hij : i ≤ j) [DecidablePred fun x => lo x + 1 ≤ i ∧ j ≤ hi x + 1] :
    rk V i j = (Finset.univ.filter fun x => lo x + 1 ≤ i ∧ j ≤ hi x + 1).card := by
  classical
  by_cases hc : 1 ≤ i ∧ i ≤ j ∧ j ≤ n
  swap
  · rw [rk, dite_eq_right hc, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    have := hn x
    omega
  rw [rk, dite_eq_left hc]
  have hd : i - 1 + (j - i) < n := by omega
  let P (x : ι) : Prop := lo x + 1 ≤ i ∧ j ≤ hi x + 1
  let k : Fin n := ⟨i - 1 + (j - i), hd⟩
  have hk : (k : ℕ) + 1 = j := by change i - 1 + (j - i) + 1 = j; omega
  have himage (x : ι) : comp V (i - 1) (j - i) hd (v x _) = if P x then v x k else 0 := by
    by_cases h1 : lo x ≤ i - 1
    · rw [comp_vec h x _ h1]
      by_cases hP : P x
      · rw [ite_eq_left hP]
      · rw [ite_eq_right hP]
        refine h.dead x k fun h' => hP ⟨by omega, ?_⟩
        have := h'.2
        omega
    · rw [h.dead x _ fun h' => h1 h'.1, map_zero, ite_eq_right fun hP => h1 (by have := hP.1; omega)]
  have hr : LinearMap.range (comp V (i - 1) (j - i) hd) =
      Submodule.span K (Set.range fun x : {x // P x} => v x k) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      obtain ⟨c, rfl⟩ := h.span _ trivial y
      rw [map_sum]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [map_smul, himage]
      refine Submodule.smul_mem _ _ ?_
      split_ifs with hP
      · exact Submodule.subset_span ⟨⟨x, hP⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨v x _, by rw [himage, ite_eq_left x.2]⟩
  have hli : LinearIndependent K fun x : {x // P x} => v x k := by
    rw [Fintype.linearIndependent_iff]
    intro c hc' x
    have := h.indep k trivial (fun x => if hx : P x then c ⟨x, hx⟩ else 0) (by
      rw [← hc', ← Fintype.sum_subtype_add_sum_subtype P, Finset.sum_eq_zero
        (s := (Finset.univ : Finset {x // ¬ P x})) (fun x _ => by simp [x.2]), add_zero]
      exact Finset.sum_congr rfl fun x _ => by simp [x.2]) x
      ⟨by have := x.2.1; omega, by have := x.2.2; omega⟩
    simpa [x.2] using this
  rw [hr, finrank_span_eq_card hli, Fintype.card_subtype]

/-- Part (a) of `ring.quivers.barcode`, for any decomposition of `V` into bars: the number of the
summands `[i, j]` is `r(i, j) - r(i-1, j) - r(i, j+1) + r(i-1, j+1)`. -/
theorem number_of_bars (V : Rep K (up n)) {r : ℕ} (lo hi : Fin r → Fin n)
    (hV : V.Iso (dsum fun x => interval (up n) (lo x) (hi x))) (hlo : ∀ x, lo x ≤ hi x)
    (i j : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ j) :
    ((Finset.univ.filter fun x => (lo x : ℕ) + 1 = i ∧ (hi x : ℕ) + 1 = j).card : ℤ) =
      rk V i j - rk V (i - 1) j - rk V i (j + 1) + rk V (i - 1) (j + 1) := by
  obtain ⟨v, hv⟩ := of_iso (al := Live (fun x => (lo x : ℕ)) fun x => (hi x : ℕ)) hV
  have hn : ∀ x, (hi x : ℕ) < n := fun x => (hi x).2
  rw [rk_eq hv hn hij, rk_eq hv hn (by omega), rk_eq hv hn (by omega), rk_eq hv hn (by omega)]
  -- both sides are sums over the bars
  simp only [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : (lo x : ℕ) ≤ hi x := hlo x
  split_ifs <;> simp <;> omega

end Arche.Lessons.Quivers.Ranks
