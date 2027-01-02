import Arche.Lessons.Approximate.SetCover
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# What shrinks by a fixed share is soon gone

A height that falls by at least one in each step, and two uses of it: the greedy rule for covers
by few sets, and the greedy rule for dominating sets.
-/

namespace Arche.Lessons.Next.N13NearlyBest.Shrinking

open Finset
open Approximate.SetCover

/-! ### Step 1: the height -/

/-- The height of `r` open elements. -/
noncomputable def phi (a r : ℝ) : ℝ := if r ≤ a then r else a * (1 + Real.log (r / a))

variable {a : ℝ}

lemma phi_large (ha : 0 < a) {r : ℝ} (h : a ≤ r) : phi a r = a * (1 + Real.log (r / a)) := by
  rcases h.eq_or_lt with rfl | h
  · simp [phi, ha.ne']
  · simp [phi, not_le.mpr h]

/-- The derivative is `min 1 (a/r)`. -/
lemma hasDerivAt_phi (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (phi a) (min 1 (a / r)) r := by
  have small : ∀ x ≤ a, phi a x = x := fun x h => by simp [phi, h]
  have dlog : HasDerivAt (fun x => a * (1 + Real.log (x / a))) (a / r) r := by
    have h1 := ((hasDerivAt_id r).div_const a).log (by simp only [id]; positivity)
    have h2 := (h1.const_add 1).const_mul a
    refine h2.congr_deriv ?_
    change a * (1 / a / (r / a)) = a / r; field_simp
  rcases lt_trichotomy r a with h | rfl | h
  · rw [min_eq_left ((one_le_div hr).mpr h.le)]
    refine (hasDerivAt_id r).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx using small x (le_of_lt hx)
  · -- both formulas have the same value and the same derivative
    rw [div_self ha.ne'] at dlog ⊢
    rw [min_self]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := r)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivAt_id r).hasDerivWithinAt.congr (fun x hx => small x hx) (small r le_rfl)
    · exact dlog.hasDerivWithinAt.congr (fun x hx => phi_large ha hx) (phi_large ha le_rfl)
  · rw [min_eq_right ((div_le_one hr).mpr h.le)]
    refine dlog.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx using phi_large ha (le_of_lt hx)

/-- As the derivative does not increase, the height lies below its tangents. -/
lemma tangent (ha : 0 < a) {r r' : ℝ} (h0 : 0 ≤ r') (h : r' ≤ r) (hr : 0 < r) :
    phi a r' ≤ phi a r - (r - r') * min 1 (a / r) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have cont : ContinuousOn (phi a) (Set.Icc r' r) := by
    intro x hx
    rcases (h0.trans hx.1).eq_or_lt with rfl | hx0
    · refine ContinuousAt.continuousWithinAt (continuousAt_id.congr ?_)
      filter_upwards [Iio_mem_nhds ha] with x hx
      simp [phi, le_of_lt (Set.mem_Iio.mp hx)]
    · exact (hasDerivAt_phi ha hx0).continuousAt.continuousWithinAt
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (phi a) (fun x => min 1 (a / x)) h cont
    fun x hx => hasDerivAt_phi ha (h0.trans_lt hx.1)
  have hc0 : 0 < c := h0.trans_lt hc.1
  have mono : min 1 (a / r) ≤ min 1 (a / c) :=
    min_le_min le_rfl (div_le_div_of_nonneg_left ha.le hc0 hc.2.le)
  have pos : 0 < r - r' := sub_pos.mpr h
  rw [eq_div_iff pos.ne'] at e
  nlinarith [mul_le_mul_of_nonneg_left mono pos.le]

/-- Step 2: a step lowers the height by at least one. -/
lemma falls (ha : 0 < a) {r r' : ℝ} (h0 : 0 ≤ r') (hr : 0 < r) (h1 : 1 ≤ r - r')
    (h2 : r / a ≤ r - r') : phi a r' + 1 ≤ phi a r := by
  have t := tangent ha h0 (by linarith) hr
  have : 1 ≤ (r - r') * min 1 (a / r) := by
    rcases le_total 1 (a / r) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      calc (1 : ℝ) = r / a * (a / r) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  linarith

/-- Step 3, with the numbers `r i` of the open elements: after `N` steps the height has fallen by
`N`. -/
lemma steps_le {r : ℕ → ℕ} (ha : 0 < a) (N : ℕ) (pos : ∀ i < N, 0 < r i)
    (one : ∀ i < N, r (i + 1) + 1 ≤ r i) (share : ∀ i < N, (r i : ℝ) / a ≤ r i - r (i + 1)) :
    phi a (r N) + N ≤ phi a (r 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := ih (fun i hi => pos i (by omega)) (fun i hi => one i (by omega))
      fun i hi => share i (by omega)
    have o : ((r (N + 1) : ℝ)) + 1 ≤ r N := by exact_mod_cast one N (by omega)
    have := falls ha (Nat.cast_nonneg (r (N + 1))) (Nat.cast_pos.mpr (pos N (by omega)))
      (by linarith) (share N (by omega))
    push_cast; linarith

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Part (a). `C i` is the set of the elements that are covered after `i` steps. -/
theorem part_a (ha : 1 ≤ a) (han : a ≤ Fintype.card U) {C : ℕ → Finset U} (h0 : C 0 = ∅)
    {N : ℕ} (mono : ∀ i < N, C i ⊆ C (i + 1)) (open' : ∀ i < N, C i ≠ univ)
    (one : ∀ i < N, 1 ≤ #(C (i + 1) \ C i))
    (share : ∀ i < N, (#(C i)ᶜ : ℝ) / a ≤ #(C (i + 1) \ C i)) :
    (N : ℝ) ≤ a * (1 + Real.log (Fintype.card U / a)) := by
  have ha0 : 0 < a := by linarith
  have count : ∀ i < N, #(C i)ᶜ = #(C (i + 1))ᶜ + #(C (i + 1) \ C i) := by
    intro i hi
    have h1 := card_sdiff_add_card_eq_card (mono i hi)
    have h2 := card_add_card_compl (C i)
    have h3 := card_add_card_compl (C (i + 1))
    omega
  have := steps_le (r := fun i => #(C i)ᶜ) ha0 N
    (fun i hi => card_pos.mpr (by
      rw [← ne_empty_iff_nonempty, Ne, compl_eq_empty_iff]; exact open' i hi))
    (fun i hi => by have := count i hi; have := one i hi; omega)
    (fun i hi => by
      have := count i hi
      have h : (#(C i)ᶜ : ℝ) = #(C (i + 1))ᶜ + #(C (i + 1) \ C i) := by exact_mod_cast this
      have := share i hi
      linarith)
  simp only [h0, compl_empty, card_univ] at this
  rw [phi_large ha0 han] at this
  have p : 0 ≤ phi a (#(C N)ᶜ : ℝ) := by
    rcases Nat.eq_zero_or_pos #(C N)ᶜ with h | h
    · rw [h]; simp [phi, ha0.le]
    · have h : (0 : ℝ) < #(C N)ᶜ := by exact_mod_cast h
      have t := tangent ha0 le_rfl h.le h
      have z : phi a 0 = 0 := by simp [phi, ha0.le]
      have : 0 ≤ (#(C N)ᶜ : ℝ) * min 1 (a / #(C N)ᶜ) := by positivity
      rw [z, sub_zero] at t; linarith
  linarith

/-- Part (a): a process that goes on as long as something is open covers everything in time. -/
theorem part_a' (ha : 1 ≤ a) (han : a ≤ Fintype.card U) {C : ℕ → Finset U} (h0 : C 0 = ∅)
    (step : ∀ i, C i ≠ univ → C i ⊆ C (i + 1) ∧ 1 ≤ #(C (i + 1) \ C i) ∧
      (#(C i)ᶜ : ℝ) / a ≤ #(C (i + 1) \ C i)) :
    ∃ N : ℕ, C N = univ ∧ (∀ i < N, C i ≠ univ) ∧
      (N : ℝ) ≤ a * (1 + Real.log (Fintype.card U / a)) := by
  classical
  have bound (N : ℕ) (h : ∀ i < N, C i ≠ univ) :=
    part_a ha han h0 (fun i hi => (step i (h i hi)).1) h (fun i hi => (step i (h i hi)).2.1)
      fun i hi => (step i (h i hi)).2.2
  have ex : ∃ N, C N = univ := by
    by_contra no
    push Not at no
    obtain ⟨N, hN⟩ := exists_nat_gt (a * (1 + Real.log (Fintype.card U / a)))
    exact absurd (bound N fun i _ => no i) (not_le.mpr hN)
  exact ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi,
    bound _ fun i hi => Nat.find_min ex hi⟩

/-! ### The greedy rule -/

variable {ι : Type*} {S : ι → Finset U}

lemma run_drop {l : List ι} (h : Run S l) : ∀ j, Run S (l.drop j) := by
  induction h with
  | nil => intro j; simpa using Run.nil
  | @cons l i h h1 h2 ih =>
    intro j
    cases j with
    | zero => exact .cons h h1 h2
    | succ j => exact ih j

/-- If some set always contains the share `1/a` of the open elements, part (a) applies to the
greedy rule. -/
lemma greedy_le (cover : ∀ u, ∃ i, u ∈ S i) (ha : 1 ≤ a) (han : a ≤ Fintype.card U)
    (share : ∀ C : Finset U, ∃ i, (#Cᶜ : ℝ) / a ≤ #(S i \ C)) {l : List ι} (h : Run S l) :
    (l.length : ℝ) ≤ a * (1 + Real.log (Fintype.card U / a)) := by
  have key : ∀ i < l.length, ∃ j, covered S (l.drop (l.length - (i + 1))) =
      S j ∪ covered S (l.drop (l.length - i)) ∧ covered S (l.drop (l.length - i)) ≠ univ ∧
      Best S (covered S (l.drop (l.length - i))) j := by
    intro i hi
    have hd := run_drop h (l.length - (i + 1))
    rw [List.drop_eq_getElem_cons (by omega : l.length - (i + 1) < l.length),
      show l.length - (i + 1) + 1 = l.length - i by omega] at hd ⊢
    cases hd with
    | cons _ h1 h2 => exact ⟨_, rfl, h1, h2⟩
  have new (i : ℕ) (j : ι) (e : covered S (l.drop (l.length - (i + 1))) =
      S j ∪ covered S (l.drop (l.length - i))) :
      covered S (l.drop (l.length - (i + 1))) \ covered S (l.drop (l.length - i)) =
        S j \ covered S (l.drop (l.length - i)) := by rw [e, union_sdiff_right]
  refine part_a (C := fun i => covered S (l.drop (l.length - i))) ha han (by simp [covered])
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_ <;>
    obtain ⟨j, e, h1, h2⟩ := key i hi
  · rw [e]; exact subset_union_right
  · exact h1
  · rw [new i j e]; exact new_pos cover h1 h2
  · rw [new i j e]
    obtain ⟨m, hm⟩ := share (covered S (l.drop (l.length - i)))
    exact hm.trans (by exact_mod_cast h2 m)

/-- Step 4, part (b). -/
theorem part_b [Nonempty U] (cover : ∀ u, ∃ i, u ∈ S i) {k : ℕ}
    (hk : IsLeast {n | ∃ T : Finset ι, #T = n ∧ ∀ u, ∃ i ∈ T, u ∈ S i} k) {l : List ι}
    (h : Finished S l) :
    (l.length : ℝ) ≤ k * (1 + Real.log (Fintype.card U / k)) := by
  classical
  obtain ⟨T, hT, cov⟩ := hk.1
  have k0 : 0 < k := by
    obtain ⟨i, hi, -⟩ := cov (Classical.arbitrary U)
    exact hT ▸ card_pos.mpr ⟨i, hi⟩
  have k0' : (0 : ℝ) < k := by exact_mod_cast k0
  -- each set of a smallest cover contains an element that is in no other one
  have own : ∀ i ∈ T, ∃ u, u ∈ S i ∧ ∀ j ∈ T, u ∈ S j → j = i := by
    intro i hi
    by_contra no
    push Not at no
    have : k ≤ #(T.erase i) := hk.2 ⟨_, rfl, fun u => by
      obtain ⟨j, hj, hu⟩ := cov u
      by_cases e : j = i
      · subst e
        obtain ⟨m, hm, hu', ne⟩ := no u hu
        exact ⟨m, mem_erase.mpr ⟨ne, hm⟩, hu'⟩
      · exact ⟨j, mem_erase.mpr ⟨e, hj⟩, hu⟩⟩
    rw [card_erase_of_mem hi, hT] at this
    omega
  choose! f hf using own
  have kn : k ≤ Fintype.card U := by
    rw [← hT, ← card_univ]
    refine card_le_card_of_injOn f (fun _ _ => mem_univ _) fun i hi j hj e => ?_
    exact (hf j hj).2 i hi (e ▸ (hf i hi).1)
  refine greedy_le cover (by exact_mod_cast k0) (by exact_mod_cast kn) (fun C => ?_) h.1
  -- one of the `k` sets contains at least the share `1/k` of the open elements
  by_contra no
  push Not at no
  have h1 : #Cᶜ ≤ ∑ i ∈ T, #(S i \ C) := by
    refine (card_le_card fun u hu => ?_).trans card_biUnion_le
    obtain ⟨i, hi, hu'⟩ := cov u
    exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hu', mem_compl.mp hu⟩⟩
  have h2 : ∑ i ∈ T, (#(S i \ C) : ℝ) < ∑ _i ∈ T, (#Cᶜ : ℝ) / k :=
    sum_lt_sum_of_nonempty (card_pos.mp (hT ▸ k0)) fun i _ => no i
  rw [sum_const, hT, nsmul_eq_mul, mul_div_cancel₀ _ k0'.ne'] at h2
  exact absurd h2 (not_lt.mpr (by exact_mod_cast h1))

/-! ### Dominating sets -/

section
variable (G : SimpleGraph U) [DecidableRel G.Adj]

/-- The vertex `v` and its neighbours. -/
def ball (v : U) : Finset U := insert v (G.neighborFinset v)

variable {G}

lemma mem_ball {u v : U} : u ∈ ball G v ↔ u = v ∨ G.Adj v u := by simp [ball]

/-- A vertex is covered exactly if it is chosen or joined to a chosen one. -/
lemma mem_covered {l : List U} {u : U} :
    u ∈ covered (ball G) l ↔ u ∈ l ∨ ∃ v ∈ l, G.Adj v u := by
  induction l with
  | nil => simp [covered]
  | cons v l ih => simp only [covered, mem_union, mem_ball, ih, List.mem_cons]; aesop

/-- Step 5, part (c). -/
theorem part_c [Nonempty U] {δ : ℕ} (hδ : ∀ v, δ ≤ #(G.neighborFinset v)) {l : List U}
    (h : Run (ball G) l) :
    (l.length : ℝ) ≤ Fintype.card U * ((1 + Real.log (δ + 1)) / (δ + 1)) := by
  have hball (v : U) : δ + 1 ≤ #(ball G v) := by
    rw [ball, card_insert_of_notMem (by simp)]; exact Nat.succ_le_succ (hδ v)
  have hn : δ + 1 ≤ Fintype.card U := (hball (Classical.arbitrary U)).trans (card_le_univ _)
  have d0 : (0 : ℝ) < δ + 1 := by positivity
  have n0 : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hn' : ((δ : ℝ) + 1) ≤ Fintype.card U := by exact_mod_cast hn
  have := greedy_le (S := ball G) (a := Fintype.card U / (δ + 1)) (fun u => ⟨u, by simp [ball]⟩)
    ((one_le_div d0).mpr hn') (div_le_self n0.le (by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]))
    (fun C => ?_) h
  · refine this.trans_eq ?_
    rw [div_div_cancel₀ n0.ne']; ring
  -- count the pairs of a vertex `v` and an open vertex in `N[v]`
  have count : #Cᶜ * (δ + 1) ≤ ∑ v, #(ball G v \ C) := by
    have e (v : U) : ball G v \ C = Cᶜ.filter fun u => v ∈ ball G u := by
      ext u; simp only [mem_sdiff, mem_filter, mem_compl, mem_ball, G.adj_comm, eq_comm]; tauto
    simp only [e, card_filter]
    rw [sum_comm]
    refine (card_nsmul_le_sum _ _ (δ + 1) fun u _ => ?_)
    rw [← card_filter, filter_univ_mem]
    exact hball u
  by_contra no
  push Not at no
  have h2 : ∑ v, (#(ball G v \ C) : ℝ) < ∑ _v : U, (#Cᶜ : ℝ) / (Fintype.card U / (δ + 1)) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => no i
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  have e : (Fintype.card U : ℝ) * ((#Cᶜ : ℝ) / (Fintype.card U / (δ + 1))) = #Cᶜ * (δ + 1) := by
    field_simp
  rw [e] at h2
  exact absurd h2 (not_lt.mpr (by exact_mod_cast count))
end

/-- comb.approx.shrinking.proof. (a) `C i` is the set of the elements covered after `i` steps.
(b) The greedy rule of `comb.approx.set-cover`. (c) The rule for dominating sets is the greedy rule
for the sets `ball G v` of a vertex and its neighbours; the last clause is the remark. -/
theorem shrinking :
    (∀ (U : Type) [Fintype U] [DecidableEq U] (a : ℝ), 1 ≤ a → a ≤ Fintype.card U →
      ∀ C : ℕ → Finset U, C 0 = ∅ →
      (∀ i, C i ≠ univ → C i ⊆ C (i + 1) ∧ 1 ≤ #(C (i + 1) \ C i) ∧
        (#(C i)ᶜ : ℝ) / a ≤ #(C (i + 1) \ C i)) →
      ∃ N : ℕ, C N = univ ∧ (∀ i < N, C i ≠ univ) ∧
        (N : ℝ) ≤ a * (1 + Real.log (Fintype.card U / a))) ∧
    (∀ (U ι : Type) [Fintype U] [DecidableEq U] [Nonempty U] (S : ι → Finset U) (k : ℕ),
      (∀ u, ∃ i, u ∈ S i) →
      IsLeast {n | ∃ T : Finset ι, #T = n ∧ ∀ u, ∃ i ∈ T, u ∈ S i} k →
      ∀ l, Finished S l → (l.length : ℝ) ≤ k * (1 + Real.log (Fintype.card U / k))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (δ : ℕ), (∀ v, δ ≤ #(G.neighborFinset v)) →
      (∃ l, Finished (ball G) l) ∧ ∀ l, Finished (ball G) l →
        (∀ v, v ∈ l.toFinset ∨ ∃ u ∈ l.toFinset, G.Adj u v) ∧
        (#l.toFinset : ℝ) ≤ Fintype.card V * ((1 + Real.log (δ + 1)) / (δ + 1)) ∧
        (Fintype.card V = 1000 → 19 ≤ δ → #l.toFinset ≤ 199)) := by
  refine ⟨fun U _ _ a h1 h2 C h0 h => part_a' h1 h2 h0 h,
    fun U ι _ _ _ S k cover hk l h => part_b cover hk h, ?_⟩
  intro V _ _ _ G _ δ hδ
  have bound {δ : ℕ} (hδ : ∀ v, δ ≤ #(G.neighborFinset v)) {l} (h : Finished (ball G) l) :
      (#l.toFinset : ℝ) ≤ Fintype.card V * ((1 + Real.log (δ + 1)) / (δ + 1)) :=
    (Nat.cast_le.mpr l.toFinset_card_le).trans (part_c hδ h.1)
  refine ⟨exists_finished fun u => ⟨u, by simp [ball]⟩, fun l h => ⟨fun v => ?_, bound hδ h, ?_⟩⟩
  · have : v ∈ covered (ball G) l := h.2 ▸ mem_univ v
    simpa using mem_covered.mp this
  · intro hV h19
    have b := bound (δ := 19) (fun v => h19.trans (hδ v)) h
    have l20 : Real.log 20 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      calc (20 : ℝ) < 2.718 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := by gcongr; linarith
        _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hV] at b
    norm_num at b
    have : (#l.toFinset : ℝ) < 200 := by linarith
    have : #l.toFinset < 200 := by exact_mod_cast this
    omega

end Arche.Lessons.Next.N13NearlyBest.Shrinking
