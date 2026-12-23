import Mathlib
import Arche.Lessons.RandomGraphs.Exploration
import Arche.Lessons.RandomGraphs.Trials
import Arche.Lessons.RandomGraphs.Independence
import Arche.Lessons.RandomGraphs.Pairs

/-! Auxiliary for `Giant`: the exploration of a random graph has the same law as the exploration with
independent trials, because the pairs that are examined are all different. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Transfer
open Arche.Lessons.FiniteChance Arche.Lessons.RandomGraphs.Shared
open Arche.Lessons.RandomGraphs.Independence Arche.Lessons.RandomGraphs.Pairs
open Arche.Lessons.RandomGraphs.Trials Arche.Lessons.RandomGraphs.Exploration

variable {V : Type} [Fintype V] [Nonempty V]

/-- The state after a step in which the vertices in `N` are found. -/
def after (σ : State V) (N : Finset V) : State V :=
  (σ.1.erase (next σ) ∪ N, σ.2.erase (next σ) \ N)

omit [Fintype V] in
lemma step_eq (M : V → Finset V) (σ : State V) :
    step M σ = after σ (M (next σ) ∩ σ.2.erase (next σ)) := by
  refine Prod.ext ?_ ?_
  · simp only [step, after, inter_comm]
  · simp only [step, after, sdiff_inter_self_right]

/-- The condition `Q` on the states before the first `m` steps. -/
def Holds (Q : ℕ → State V → Prop) (R : ℕ → V → Finset V) (σ : State V) (m : ℕ) : Prop :=
  ∀ t < m, Q t (run R σ t)

omit [Fintype V] in
lemma holds_succ (Q : ℕ → State V → Prop) (R : ℕ → V → Finset V) (σ : State V) (m : ℕ) :
    Holds Q R σ (m + 1) ↔
      Q 0 σ ∧ Holds (fun t => Q (t + 1)) (fun t => R (t + 1)) (step (R 0) σ) m := by
  constructor
  · exact fun h => ⟨h 0 (by omega), fun t ht => by rw [← run_succ]; exact h (t + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ t ht
    cases t with
    | zero => exact h0
    | succ t => rw [run_succ]; exact h t (by omega)

/-- The exploration depends only on the pairs among the active and unfound vertices. -/
lemma run_congr {G H : SimpleGraph V} {σ : State V}
    (h : ∀ e ∈ inside (σ.1 ∪ σ.2), e ∈ G.edgeSet ↔ e ∈ H.edgeSet) (t : ℕ) :
    explore G σ t = explore H σ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : ∀ K : SimpleGraph V, explore K σ (t + 1) =
        step (fun a => K.neighborFinset a) (explore K σ t) := fun _ => rfl
    rw [e, e, ih, step_eq, step_eq]
    refine congrArg _ ?_
    set τ := explore H σ t with hτ
    ext w
    simp only [mem_inter, mem_neighborFinset]
    refine and_congr_left fun hw => ?_
    have w2 := (mem_erase.mp hw).2
    have sub := open_anti (fun _ a => H.neighborFinset a) σ (Nat.zero_le t)
    exact h s(next τ, w) (mem_inside.mpr ⟨sub (next_mem_union ⟨w, mem_union_right _ w2⟩),
      sub (mem_union_right _ w2), (mem_erase.mp hw).1.symm⟩)

omit [Nonempty V] in
/-- The number of the neighbours that are found in one step. -/
lemma prob_neighbours (p : ℝ) (a : V) {U N : Finset V} (ha : a ∉ U) (hN : N ⊆ U) :
    prob p (fun G : SimpleGraph V => G.neighborFinset a ∩ U = N) =
      p ^ #N * (1 - p) ^ (#U - #N) := by
  have inj : ∀ S : Finset V, #(S.image fun w => s(a, w)) = #S := fun S =>
    card_image_of_injective _ fun x y h => Sym2.congr_right.mp h
  have diag : ∀ S : Finset V, S ⊆ U → ∀ e ∈ S.image fun w => s(a, w), ¬ e.IsDiag := by
    intro S hS e he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    exact fun h => ha (by rw [show a = w from h]; exact hS hw)
  have c := cylinder p (N.image fun w => s(a, w)) ((U \ N).image fun w => s(a, w)) (diag N hN)
    (diag _ sdiff_subset) (by
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨w, hw, rfl⟩ := mem_image.mp he
      obtain ⟨w', hw', h⟩ := mem_image.mp he'
      have : w' = w := Sym2.congr_right.mp h
      exact (Finset.mem_sdiff.mp hw').2 (this ▸ hw))
  rw [inj, inj, card_sdiff_of_subset hN] at c
  rw [← c]
  congr 1
  funext G
  simp only [Finset.forall_mem_image, mem_edgeSet, Finset.ext_iff, mem_inter, mem_neighborFinset,
    eq_iff_iff]
  constructor
  · exact fun h => ⟨fun w hw => ((h w).mpr hw).1, fun w hw adj =>
      (Finset.mem_sdiff.mp hw).2 ((h w).mp ⟨adj, (Finset.mem_sdiff.mp hw).1⟩)⟩
  · rintro ⟨h, h'⟩ w
    exact ⟨fun x => by_contra fun n => h' (Finset.mem_sdiff.mpr ⟨x.2, n⟩) x.1, fun hw => ⟨h hw, hN hw⟩⟩

/-- The trials as a function of the step. -/
def rows {m : ℕ} (ω : Rows V m) (t : ℕ) : Finset V := if h : t < m then ω ⟨t, h⟩ else ∅

omit [Fintype V] [Nonempty V] in
lemma rows_zero {m : ℕ} (M : Finset V) (ω : Rows V m) :
    rows (Fin.cons M ω : Rows V (m + 1)) 0 = M := by simp [rows]

omit [Fintype V] [Nonempty V] in
lemma rows_succ {m : ℕ} (M : Finset V) (ω : Rows V m) (t : ℕ) :
    rows (Fin.cons M ω : Rows V (m + 1)) (t + 1) = rows ω t := by
  by_cases h : t < m
  · rw [rows, rows, dite_eq_left h, dite_eq_left (by omega)]
    exact Fin.cons_succ (α := fun _ => Finset V) M ω ⟨t, h⟩
  · rw [rows, rows, dite_eq_right h, dite_eq_right (by omega)]

variable {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)

/-- The probability of a condition on the first `m` steps, with trials. -/
def trial (Q : ℕ → State V → Prop) (σ : State V) (m : ℕ) : ℝ :=
  Space.P (Trials.law h0 h1 V m) fun ω => Holds Q (fun t _ => rows ω t) σ m

/-- The first step with trials. -/
lemma trial_succ (Q : ℕ → State V → Prop) (σ : State V) (m : ℕ) :
    trial h0 h1 Q σ (m + 1) = ind (Q 0 σ) * ∑ N ∈ (σ.2.erase (next σ)).powerset,
      p ^ #N * (1 - p) ^ (#(σ.2.erase (next σ)) - #N) *
        trial h0 h1 (fun t => Q (t + 1)) (after σ N) m := by
  rw [trial, P_eq, E_succ, ← row_inter p _ fun N => trial h0 h1 (fun t => Q (t + 1)) (after σ N) m,
    mul_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [mul_left_comm]
  congr 1
  simp_rw [holds_succ, ind_and, rows_zero, rows_succ, step_eq]
  rw [trial, P_eq, Space.E, Space.E, mul_sum]
  exact sum_congr rfl fun ω _ => mul_assoc _ _ _

/-- The exploration of the random graph and the exploration with independent trials have the same law.
The pairs with the vertex that is finished are independent of the pairs examined later. -/
theorem transfer (Q : ℕ → State V → Prop) (σ : State V) (m : ℕ) :
    prob p (fun G : SimpleGraph V => Holds Q (fun _ a => G.neighborFinset a) σ m) =
      trial h0 h1 Q σ m := by
  induction m generalizing Q σ with
  | zero =>
    have : ∀ R, Holds Q R σ 0 = True := fun R => by simp [Holds]
    simp only [trial, P_eq, this, prob, ind_true, mean_const, Space.const]
  | succ m ih =>
    rw [trial_succ]
    set a := next σ
    set U := σ.2.erase a
    have ha : a ∉ U := notMem_erase _ _
    let B (N : Finset V) (G : SimpleGraph V) : Prop :=
      Holds (fun t => Q (t + 1)) (fun _ a => G.neighborFinset a) (after σ N) m
    -- sort by the set of the new vertices
    have split : ∀ G : SimpleGraph V,
        ind (Holds Q (fun _ a => G.neighborFinset a) σ (m + 1)) =
        ind (Q 0 σ) * ∑ N ∈ U.powerset, ind (G.neighborFinset a ∩ U = N ∧ B N G) := by
      intro G
      rw [holds_succ, ind_and, step_eq]
      congr 1
      rw [sum_eq_single_of_mem (G.neighborFinset a ∩ U) (mem_powerset.mpr inter_subset_right)]
      · simp only [true_and]; rfl
      · intro N _ ne; exact ind_neg fun h => ne h.1.symm
    unfold prob
    simp_rw [split]
    rw [mean_smul, mean_sum]
    congr 1
    refine sum_congr rfl fun N hN => ?_
    have hN := mem_powerset.mp hN
    rw [← prob_neighbours p a ha hN, ← ih]
    refine prob_and_of_disjoint p (S := {e | a ∈ e}) (T := {e | a ∉ e}) ?_ ?_
      (Set.disjoint_left.mpr fun e h h' => h' h)
    · intro G H h
      have : G.neighborFinset a = H.neighborFinset a := by
        ext w
        simpa using h s(a, w) (Sym2.mem_mk_left _ _)
      simp only [this]
    · intro G H h
      have : ∀ t, explore G (after σ N) t = explore H (after σ N) t := run_congr fun e he => by
        refine h e fun hae => ?_
        induction e with
        | _ u v =>
          have e := mem_inside.mp he
          have na : a ∉ (after σ N).1 ∪ (after σ N).2 := by
            simp only [after, mem_union, Finset.mem_sdiff]
            rintro ((h | h) | h)
            · exact notMem_erase _ _ h
            · exact ha (hN h)
            · exact ha h.1
          rcases Sym2.mem_iff.mp hae with rfl | rfl
          · exact na e.1
          · exact na e.2.1
      simp only [B, Holds]
      simp only [explore] at this
      simp only [this]

end Arche.Lessons.RandomGraphs.Transfer
