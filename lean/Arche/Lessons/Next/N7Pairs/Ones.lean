import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Does a machine that answers yes or no show the pairs? The determinant of the table of ones does
not see perfect matchings, and a machine that sees them can be used to find one. -/

namespace Arche.Lessons.Next.N7Pairs.Ones
open Finset

/-- The edges of `M` form a perfect matching: each vertex has exactly one partner. -/
def Perfect {V : Type*} (M : SimpleGraph V) : Prop := ∀ v, ∃! w, M.Adj v w

/-- `G` has a perfect matching. -/
def HasPerfect {V : Type*} (G : SimpleGraph V) : Prop := ∃ M ≤ G, Perfect M

lemma HasPerfect.mono {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) :
    HasPerfect G → HasPerfect H := fun ⟨M, l, p⟩ => ⟨M, l.trans h, p⟩

/-- The definition agrees with the one of Mathlib. -/
lemma hasPerfect_iff {V : Type*} (G : SimpleGraph V) :
    HasPerfect G ↔ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨M, l, p⟩
    exact ⟨SimpleGraph.toSubgraph M l, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr p⟩
  · rintro ⟨M, p⟩
    refine ⟨M.spanningCoe, M.spanningCoe_le, ?_⟩
    exact SimpleGraph.Subgraph.isPerfectMatching_iff.mp p

/-! ### The table of ones -/

/-- The real matrix with the entry `1` for neighbours and `0` otherwise. -/
def ones {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

/-- The graph with the given edges. The vertex `i + 1` of the prose is `i` here. -/
def withEdges {n : ℕ} (E : Finset (Sym2 (Fin n))) (h : ∀ i, s(i, i) ∉ E) :
    SimpleGraph (Fin n) where
  Adj i j := s(i, j) ∈ E
  symm := ⟨fun i j k => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨h⟩

instance {n : ℕ} (E : Finset (Sym2 (Fin n))) (h) : DecidableRel (withEdges E h).Adj :=
  fun i j => inferInstanceAs (Decidable (s(i, j) ∈ E))

def triangle : SimpleGraph (Fin 3) := withEdges {s(0, 1), s(0, 2), s(1, 2)} (by decide)
def square : SimpleGraph (Fin 4) := withEdges {s(0, 1), s(1, 2), s(2, 3), s(0, 3)} (by decide)
def pairs₁ : SimpleGraph (Fin 4) := withEdges {s(0, 1), s(2, 3)} (by decide)
def pairs₂ : SimpleGraph (Fin 4) := withEdges {s(0, 3), s(1, 2)} (by decide)

instance : DecidableRel triangle.Adj := by unfold triangle; infer_instance
instance : DecidableRel square.Adj := by unfold square; infer_instance
instance : DecidableRel pairs₁.Adj := by unfold pairs₁; infer_instance
instance : DecidableRel pairs₂.Adj := by unfold pairs₂; infer_instance

lemma triangle_det : (ones triangle).det = 2 := by
  have e : ones triangle = !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ones, triangle, withEdges]
  rw [e, Matrix.det_fin_three]
  norm_num [Matrix.of_apply]

/-- Three vertices have no perfect matching. -/
lemma triangle_none : ¬ HasPerfect triangle := by
  rw [hasPerfect_iff]
  rintro ⟨M, p⟩
  have := p.even_card
  simp at this
  exact absurd this (by decide)

lemma square_pairs : (pairs₁ ≤ square ∧ Perfect pairs₁) ∧ (pairs₂ ≤ square ∧ Perfect pairs₂) := by
  refine ⟨⟨fun i j => ?_, ?_⟩, fun i j => ?_, ?_⟩
  · revert i j; decide
  · unfold Perfect ExistsUnique; decide
  · revert i j; decide
  · unfold Perfect ExistsUnique; decide

/-- The vertices `1` and `3` have the same neighbours, so two rows are equal. -/
lemma square_rows : ones square 0 = ones square 2 := by
  ext j
  have : square.Adj 0 j ↔ square.Adj 2 j := by revert j; decide
  simp [ones, this]

lemma square_det : (ones square).det = 0 :=
  Matrix.det_zero_of_row_eq (by decide : (0 : Fin 4) ≠ 2) square_rows

lemma term {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) :
    ∏ i, ones G (σ i) i ≠ 0 ↔ ∀ i, G.Adj (σ i) i := by
  simp [Finset.prod_ne_zero_iff, ones]

/-- comb.pairs.false-ones.witness. The triangle refutes one direction and the square the other. The
last two parts say which terms of the determinant differ from `0`. -/
theorem falseOnes :
    ((ones triangle).det = 2 ∧ ¬ HasPerfect triangle) ∧
    ((pairs₁ ≤ square ∧ Perfect pairs₁) ∧ (pairs₂ ≤ square ∧ Perfect pairs₂) ∧
      ones square 0 = ones square 2 ∧ (ones square).det = 0) ∧
    (¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (ones G).det ≠ 0 → HasPerfect G) ∧
    (¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      HasPerfect G → (ones G).det ≠ 0) ∧
    (∀ σ : Equiv.Perm (Fin 3), ∏ i, ones triangle (σ i) i ≠ 0 ↔
      σ = finRotate 3 ∨ σ = (finRotate 3)⁻¹) ∧
    (∀ σ : Equiv.Perm (Fin 4), ∏ i, ones square (σ i) i ≠ 0 ↔
      ((σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
        Equiv.Perm.sign σ = 1) ∨
      ((σ = finRotate 4 ∨ σ = (finRotate 4)⁻¹) ∧ Equiv.Perm.sign σ = -1)) := by
  refine ⟨⟨triangle_det, triangle_none⟩, ⟨square_pairs.1, square_pairs.2, square_rows, square_det⟩,
    fun h => ?_, fun h => ?_, fun σ => ?_, fun σ => ?_⟩
  · exact triangle_none (h 3 triangle (by rw [triangle_det]; norm_num))
  · exact h 4 square ⟨_, square_pairs.1⟩ square_det
  · rw [term]; revert σ; decide
  · rw [term]; revert σ; decide

/-! ### From yes or no to the pairs -/

variable {V : Type}

/-- The questions that were asked, each with its answer, the last one first. -/
abbrev History (V : Type) := List (SimpleGraph V × Bool)

/-- Go through the edges of a list. Remove an edge for ever if the machine says yes without it.
The machine may look at everything that has happened before, and its answer lives in a monad: `Id`
for a machine without chance, `PMF` for one with chance. -/
def prune {m : Type → Type} [Monad m] (ask : History V → SimpleGraph V → m Bool) :
    List (Sym2 V) → History V → SimpleGraph V → m (SimpleGraph V × History V)
  | [], h, H => pure (H, h)
  | e :: l, h, H => ask h (H.deleteEdges {e}) >>= fun b =>
      prune ask l ((H.deleteEdges {e}, b) :: h) (if b then H.deleteEdges {e} else H)

/-- Ask for `G`, and after a yes go through the edges. The result is the graph that is left, or
`none` after a no to the first question, together with the history. -/
def search {m : Type → Type} [Monad m] (ask : History V → SimpleGraph V → m Bool)
    (l : List (Sym2 V)) (G : SimpleGraph V) : m (Option (SimpleGraph V) × History V) :=
  ask [] G >>= fun b =>
    if b then prune ask l [(G, true)] G >>= fun r => pure (some r.1, r.2)
    else pure (none, [(G, false)])

/-- The possible courses of `prune`, whatever the answers are. -/
inductive Run : List (Sym2 V) → History V → SimpleGraph V → SimpleGraph V → History V → Prop
  | nil (h H) : Run [] h H H h
  | cons (e l h H b K h') : Run l ((H.deleteEdges {e}, b) :: h)
      (if b then H.deleteEdges {e} else H) K h' → Run (e :: l) h H K h'

/-- All answers are right. -/
def Right (h : History V) : Prop := ∀ q ∈ h, (q.2 = true ↔ HasPerfect q.1)
/-- Each yes is right. -/
def Sound (h : History V) : Prop := ∀ q ∈ h, q.2 = true → HasPerfect q.1

lemma Run.length {l h} {H K : SimpleGraph V} {h'} (r : Run l h H K h') :
    h'.length = l.length + h.length := by
  induction r with
  | nil => simp
  | cons e l h H b K h' _ ih => simp [ih]; omega

lemma Run.keeps {l h} {H K : SimpleGraph V} {h'} (r : Run l h H K h') : ∀ q ∈ h, q ∈ h' := by
  induction r with
  | nil => exact fun _ => id
  | cons e l h H b K h' _ ih => exact fun q hq => ih q (List.mem_cons_of_mem _ hq)

lemma Run.le {l h} {H K : SimpleGraph V} {h'} (r : Run l h H K h') : K ≤ H := by
  induction r with
  | nil => exact le_rfl
  | cons e l h H b K h' _ ih =>
    cases b
    · exact ih
    · exact ih.trans (SimpleGraph.deleteEdges_le _)

/-- Step 1. If each yes is right, the graph that is left has a perfect matching. -/
lemma Run.step1 {l h} {H K : SimpleGraph V} {h'} (r : Run l h H K h') (s : Sound h')
    (p : HasPerfect H) : HasPerfect K := by
  induction r with
  | nil => exact p
  | cons e l h H b K h' r ih =>
    refine ih s ?_
    cases b
    · exact p
    · exact s _ (r.keeps _ List.mem_cons_self) rfl

/-- When an edge `e` that is left in the end was tested, the graph `H'` still contained all edges
that are left in the end, and the answer was no. -/
lemma Run.tested {l h} {H K : SimpleGraph V} {h'} (r : Run l h H K h') {e : Sym2 V} (he : e ∈ l)
    (hK : e ∈ K.edgeSet) : ∃ H', K ≤ H' ∧ (H'.deleteEdges {e}, false) ∈ h' := by
  induction r with
  | nil => simp at he
  | cons d l h H b K h' r ih =>
    rcases List.mem_cons.mp he with rfl | he
    · cases b
      · exact ⟨H, r.le, r.keeps _ List.mem_cons_self⟩
      · have := SimpleGraph.edgeSet_mono r.le hK
        simp at this
    · exact ih he hK

/-- Step 2. If all answers are right, exactly the edges of a perfect matching are left. -/
lemma Run.step2 {l h} {H K : SimpleGraph V} {h'} (r : Run l h H K h') (s : Right h')
    (p : HasPerfect H) (hl : ∀ e ∈ H.edgeSet, e ∈ l) : Perfect K := by
  obtain ⟨M, hM, pM⟩ := r.step1 (fun q hq => (s q hq).mp) p
  suffices K ≤ M by rwa [le_antisymm this hM]
  intro a b hab
  by_contra hn
  obtain ⟨H', hle, no⟩ := r.tested (hl s(a, b) (r.le hab)) hab
  have : HasPerfect (H'.deleteEdges {s(a, b)}) := by
    refine ⟨M, fun c d hcd => ?_, pM⟩
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hle (hM hcd), fun e => hn ?_⟩
    have e' : s(c, d) = s(a, b) := e
    rw [← SimpleGraph.mem_edgeSet, ← e']
    exact hcd
  have := (s _ no).mpr this
  simp at this

/-- A course of the whole procedure. -/
def Course (l : List (Sym2 V)) (G : SimpleGraph V) (r : Option (SimpleGraph V) × History V) :=
  r = (none, [(G, false)]) ∨ ∃ K h, Run l [(G, true)] G K h ∧ r = (some K, h)

/-- What the procedure should give: a perfect matching, or `none` if there is none. -/
def Correct (G : SimpleGraph V) : Option (SimpleGraph V) → Prop
  | none => ¬ HasPerfect G
  | some K => K ≤ G ∧ Perfect K

lemma Course.correct {l : List (Sym2 V)} {G : SimpleGraph V} {r} (c : Course l G r)
    (hl : ∀ e ∈ G.edgeSet, e ∈ l) (s : Right r.2) : Correct G r.1 := by
  rcases c with rfl | ⟨K, h, c, rfl⟩
  · intro p
    simpa using (s (G, false) (by simp)).mpr p
  · exact ⟨c.le, c.step2 s ((s (G, true) (c.keeps _ (by simp))).mp rfl) hl⟩

lemma Course.length {l : List (Sym2 V)} {G : SimpleGraph V} {r} (c : Course l G r) :
    r.2.length ≤ l.length + 1 := by
  rcases c with rfl | ⟨K, h, c, rfl⟩
  · simp
  · simp [c.length]

/-- With mistakes, but with a right yes: only a wrong first no and too many edges can occur. -/
lemma Course.sound {l : List (Sym2 V)} {G : SimpleGraph V} {r} (c : Course l G r)
    (s : Sound r.2) : (∀ K, r.1 = some K → HasPerfect G ∧ K ≤ G ∧ HasPerfect K) := by
  rcases c with rfl | ⟨K, h, c, rfl⟩
  · simp
  · rintro _ ⟨⟩
    have p : HasPerfect G := s (G, true) (c.keeps _ (by simp)) rfl
    exact ⟨p, c.le, c.step1 s p⟩

/-! The machine without mistakes -/

open Classical in
/-- The true answer. -/
noncomputable def answer (G : SimpleGraph V) : Bool := decide (HasPerfect G)

lemma answer_iff (G : SimpleGraph V) : answer G = true ↔ HasPerfect G := by simp [answer]

/-- The machine that always says the truth. -/
noncomputable def truth (_ : History V) (G : SimpleGraph V) : Id Bool := answer G

lemma prune_truth (l : List (Sym2 V)) (h : History V) (H : SimpleGraph V) (s : Right h) :
    Run l h H (prune truth l h H).1 (prune truth l h H).2 ∧ Right (prune truth l h H).2 := by
  induction l generalizing h H with
  | nil => exact ⟨.nil _ _, s⟩
  | cons e l ih =>
    have := ih ((H.deleteEdges {e}, answer (H.deleteEdges {e})) :: h)
      (if answer (H.deleteEdges {e}) then H.deleteEdges {e} else H) (by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact answer_iff _
        · exact s q hq)
    exact ⟨.cons _ _ _ _ _ _ _ this.1, this.2⟩

lemma search_truth (l : List (Sym2 V)) (G : SimpleGraph V) :
    Course l G (search truth l G) ∧ Right (search truth l G).2 := by
  by_cases p : HasPerfect G
  · have e : search truth l G =
        (some (prune truth l [(G, true)] G).1, (prune truth l [(G, true)] G).2) := by
      have t : answer G = true := (answer_iff G).mpr p
      change (if answer G = true then _ else _) = _
      rw [ite_eq_left t]; rfl
    have := prune_truth l [(G, true)] G (by simp [Right, p])
    rw [e]
    exact ⟨.inr ⟨_, _, this.1, rfl⟩, this.2⟩
  · have e : search truth l G = (none, [(G, false)]) := by
      have t : ¬ answer G = true := fun t => p ((answer_iff G).mp t)
      change (if answer G = true then _ else _) = _
      rw [ite_eq_right t]; rfl
    rw [e]
    exact ⟨.inl rfl, by simp [Right, p]⟩

/-! The machine with mistakes -/

open scoped ENNReal

/-- If there is no perfect matching, the machine says no. If there is one, it says no with a
probability of at most `ε`, whatever has happened before. -/
structure Machine (ask : History V → SimpleGraph V → PMF Bool) (ε : ℝ≥0∞) : Prop where
  no : ∀ h G, ¬ HasPerfect G → ask h G true = 0
  yes : ∀ h G, HasPerfect G → ask h G false ≤ ε

variable {ask : History V → SimpleGraph V → PMF Bool} {ε : ℝ≥0∞}

lemma prune_support (a : Machine ask ε) (l : List (Sym2 V)) (h : History V) (H : SimpleGraph V)
    (s : Sound h) (r) (hr : r ∈ (prune ask l h H).support) : Run l h H r.1 r.2 ∧ Sound r.2 := by
  induction l generalizing h H with
  | nil =>
    have : r = (H, h) := (PMF.mem_support_pure_iff _ _).mp hr
    subst this
    exact ⟨.nil _ _, s⟩
  | cons e l ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    have := ih _ _ (by
      intro q hq t
      rcases List.mem_cons.mp hq with rfl | hq
      · by_contra n
        have t' : b = true := t
        exact (PMF.mem_support_iff _ _).mp hb (t' ▸ a.no _ _ n)
      · exact s q hq t) hr
    exact ⟨.cons _ _ _ _ _ _ _ this.1, this.2⟩

lemma search_support (a : Machine ask ε) (l : List (Sym2 V)) (G : SimpleGraph V)
    (r) (hr : r ∈ (search ask l G).support) : Course l G r ∧ Sound r.2 := by
  obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
  cases b
  · have : r = (none, [(G, false)]) := (PMF.mem_support_pure_iff _ _).mp hr
    subst this
    exact ⟨.inl rfl, by simp [Sound]⟩
  · obtain ⟨t, ht, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    have : r = (some t.1, t.2) := (PMF.mem_support_pure_iff _ _).mp hr
    subst this
    have p : HasPerfect G := by
      by_contra n
      exact (PMF.mem_support_iff _ _).mp hb (a.no _ _ n)
    have := prune_support a l [(G, true)] G (by simp [Sound, p]) t ht
    exact ⟨.inr ⟨_, _, this.1, rfl⟩, this.2⟩

lemma prob_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [← (PMF.toOuterMeasure_apply_eq_one_iff p (s := p.support)).mpr le_rfl]
  exact PMF.toOuterMeasure_mono p Set.inter_subset_right

/-- One more question adds at most `ε` to the probability of a wrong answer. -/
lemma one_more (a : Machine ask ε) {α : Type} (h : History V) (H : SimpleGraph V)
    (f : Bool → PMF α) (s : Set α) (c : ℝ≥0∞)
    (hf : ∀ b, (b = true ↔ HasPerfect H) → (f b).toOuterMeasure s ≤ c) :
    ((ask h H).bind f).toOuterMeasure s ≤ c + ε := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_bool]
  by_cases p : HasPerfect H
  · calc _ ≤ ε * 1 + 1 * c := add_le_add
          (mul_le_mul' (a.yes h H p) (prob_le_one _ _))
          (mul_le_mul' (PMF.coe_le_one _ _) (hf true (by simp [p])))
      _ = c + ε := by rw [mul_one, one_mul, add_comm]
  · rw [a.no h H p, zero_mul, add_zero]
    calc _ ≤ 1 * c := mul_le_mul' (PMF.coe_le_one _ _) (hf false (by simp [p]))
      _ ≤ c + ε := by rw [one_mul]; exact le_self_add

lemma prune_wrong (a : Machine ask ε) (l : List (Sym2 V)) (h : History V) (H : SimpleGraph V)
    (s : Right h) : (prune ask l h H).toOuterMeasure {r | ¬ Right r.2} ≤ l.length * ε := by
  induction l generalizing h H with
  | nil =>
    change (PMF.pure (H, h)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by simpa using s)]
    exact zero_le
  | cons e l ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine one_more a _ _ _ _ _ fun b hb => ih _ _ ?_
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb
    · exact s q hq

lemma search_wrong (a : Machine ask ε) (l : List (Sym2 V)) (G : SimpleGraph V) :
    (search ask l G).toOuterMeasure {r | ¬ Right r.2} ≤ (l.length + 1) * ε := by
  rw [add_mul, one_mul]
  refine one_more a _ _ _ _ _ fun b hb => ?_
  cases b
  · change (PMF.pure _).toOuterMeasure _ ≤ _
    have n : ¬ HasPerfect G := fun p => by simpa using hb.mpr p
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (by simp [Right, n])]
    exact zero_le
  · have p : HasPerfect G := hb.mp rfl
    change ((prune ask l [(G, true)] G).bind fun r => PMF.pure (some r.1, r.2)).toOuterMeasure _ ≤ _
    refine le_trans (le_of_eq ?_) (prune_wrong a l [(G, true)] G (by simp [Right, p]))
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    rw [PMF.toOuterMeasure_pure_apply]
    by_cases w : Right r.2 <;> simp [Set.indicator, w]

/-- x.comb.pairs.find-it.solution. The list `l` contains the `m` edges of `G` in any order.
(a) With the truth, at most `m + 1` questions give a perfect matching, or the answer that there is
none. (b) With mistakes, the only things that can go wrong are a wrong first no and a graph that
still contains a perfect matching but has too many edges. The probability that the result is not
correct is at most `(m + 1) ε`. -/
theorem findIt [Finite V] (G : SimpleGraph V) (l : List (Sym2 V)) (nd : l.Nodup)
    (hl : ∀ e, e ∈ l ↔ e ∈ G.edgeSet) :
    ((search truth l G).2.length ≤ G.edgeSet.ncard + 1 ∧ Correct G (search truth l G).1 ∧
      ∀ q ∈ (search truth l G).2, (q.2 = true ↔ HasPerfect q.1)) ∧
    ∀ (ask : History V → SimpleGraph V → PMF Bool) (ε : ℝ≥0∞), Machine ask ε →
      (∀ r ∈ (search ask l G).support, r.2.length ≤ G.edgeSet.ncard + 1 ∧
        (∀ K, r.1 = some K → HasPerfect G ∧ K ≤ G ∧ HasPerfect K) ∧
        (¬ Correct G r.1 → HasPerfect G ∧
          (r.1 = none ∨ ∃ K M, r.1 = some K ∧ M < K ∧ Perfect M))) ∧
      (search ask l G).toOuterMeasure {r | ¬ Correct G r.1} ≤ (G.edgeSet.ncard + 1) * ε := by
  classical
  have card : G.edgeSet.ncard = l.length := by
    rw [← List.toFinset_card_of_nodup nd, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [hl]
  have hl' : ∀ e ∈ G.edgeSet, e ∈ l := fun e => (hl e).mpr
  rw [card]
  obtain ⟨c, s⟩ := search_truth l G
  refine ⟨⟨c.length, c.correct hl' s, s⟩, fun ask ε a => ⟨fun r hr => ?_, ?_⟩⟩
  · obtain ⟨c, s⟩ := search_support a l G r hr
    refine ⟨c.length, c.sound s, fun w => ?_⟩
    rcases e : r.1 with _ | K
    · rw [e] at w
      exact ⟨not_not.mp w, .inl rfl⟩
    · obtain ⟨p, le, M, hM, pM⟩ := c.sound s K e
      refine ⟨p, .inr ⟨K, M, rfl, lt_of_le_of_ne hM ?_, pM⟩⟩
      rintro rfl
      rw [e] at w
      exact w ⟨le, pM⟩
  · refine le_trans (PMF.toOuterMeasure_mono _ ?_) (search_wrong a l G)
    rintro r ⟨w, hr⟩ s
    exact w ((search_support a l G r hr).1.correct hl' s)

end Arche.Lessons.Next.N7Pairs.Ones
