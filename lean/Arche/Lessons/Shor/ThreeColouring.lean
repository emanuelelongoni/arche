import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A zero-knowledge proof for three colours

`logic.complexity.three-colouring.proof`. The graph is a simple graph on `Fin n` with `m ≥ 1`
edges; an edge chosen by the verifier is an element of `G.edgeSet`, and the colours are the
elements of `Fin 3`.

* Part (b). The locked boxes of a round are a function `Fin n → ℕ`, fixed before the verifier's
  choice. A cheating prover is any rule that fixes the contents of the boxes of round `t` as a
  function of the edges named in the earlier rounds (`BoxRule`). The verifier's `r` choices are the
  `m ^ r` sequences of edges, all equally likely, so a probability is a count divided by `m ^ r`.
  A round is accepted if the two opened boxes contain two different numbers of `{1, 2, 3}`.
* Part (c). A verifier is any rule that names the edge `(i, j)` of round `t` as a function of what
  it has seen in the earlier rounds (`EdgeRule`). The prover's random choices are the `6 ^ r`
  sequences of permutations of `Fin 3`, all equally likely. The view of a round is the pair
  `(π (c i), π (c j))`.

Randomised provers and verifiers are mixtures of these deterministic rules and are not treated
separately.
-/

open Finset

namespace Arche.Lessons.Shor.ThreeColouring

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The two opened boxes are accepted if they contain two different numbers of `{1, 2, 3}`. -/
def okPair (u v : ℕ) : Bool := decide (u ∈ ({1, 2, 3} : Finset ℕ) ∧ v ∈ ({1, 2, 3} : Finset ℕ) ∧ u ≠ v)

lemma okPair_comm (u v : ℕ) : okPair u v = okPair v u := by
  unfold okPair; congr 1; apply propext; tauto

/-- The round with the boxes `C` is accepted on the edge `e`. -/
def ok (C : Fin n → ℕ) : Sym2 (Fin n) → Bool :=
  Sym2.lift ⟨fun i j => okPair (C i) (C j), fun _ _ => okPair_comm _ _⟩

/-! ### Part (a) -/

omit [DecidableRel G.Adj] in
/-- Step 1, part (a): if `c` is a colouring and the boxes contain `π (c i)` (written as a number in
`{1, 2, 3}`), then every edge is accepted, whatever `π` is. So all rounds are accepted. -/
theorem part_a (c : Fin n → Fin 3) (hc : ∀ i j, G.Adj i j → c i ≠ c j) (π : Equiv.Perm (Fin 3))
    (e : G.edgeSet) : ok (fun i => (π (c i) : ℕ) + 1) e = true := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ i j =>
  have hij : c i ≠ c j := hc i j he
  simp only [ok, Sym2.lift_mk, okPair, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · have := (π (c i)).2; simp; omega
  · have := (π (c j)).2; simp; omega
  · intro h; exact hij (π.injective (Fin.ext (by omega)))

/-! ### Part (b) -/

/-- A cheating prover: the contents of the boxes of round `t`, as a function of the edges named
in the rounds before. -/
def BoxRule := (t : ℕ) → (Fin t → G.edgeSet) → (Fin n → ℕ)

/-- The rule after a first round in which the edge `e` was named. -/
def BoxRule.shift {G : SimpleGraph (Fin n)} (B : BoxRule G) (e : G.edgeSet) : BoxRule G :=
  fun t h => B (t + 1) (Fin.cons e h)

/-- All `r` rounds are accepted, when the verifier names the edges `s 0, …, s (r-1)`. -/
def accepts {G : SimpleGraph (Fin n)} : (r : ℕ) → BoxRule G → (Fin r → G.edgeSet) → Bool
  | 0, _, _ => true
  | r + 1, B, s => ok (B 0 Fin.elim0) (s 0) && accepts r (B.shift (s 0)) (Fin.tail s)

/-- Step 2, one round: if `G` has no colouring, then for any contents of the boxes there is an
edge that is not accepted. -/
lemma exists_bad (hG : ∀ c : Fin n → Fin 3, ∃ i j, G.Adj i j ∧ c i = c j) (C : Fin n → ℕ) :
    ∃ e : G.edgeSet, ok C e = false := by
  by_contra h
  push Not at h
  obtain ⟨i, j, hij, hc⟩ := hG fun k => ⟨(C k - 1) % 3, Nat.mod_lt _ (by norm_num)⟩
  have := h ⟨s(i, j), hij⟩
  simp only [ok, Sym2.lift_mk, okPair, ne_eq, Bool.not_eq_false, decide_eq_true_eq] at this
  simp only [Fin.mk.injEq] at hc
  simp only [mem_insert, mem_singleton] at this
  omega

/-- Step 2 for one round, as a count: at most `m - 1` of the `m` edges are accepted. -/
lemma card_ok (hG : ∀ c : Fin n → Fin 3, ∃ i j, G.Adj i j ∧ c i = c j) (C : Fin n → ℕ) :
    #(univ.filter fun e : G.edgeSet => ok C e = true) ≤ Fintype.card G.edgeSet - 1 := by
  obtain ⟨e, he⟩ := exists_bad G hG C
  have : univ.filter (fun e : G.edgeSet => ok C e = true) ⊆ univ.erase e := by
    intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_erase, mem_univ, and_true]; rintro rfl; simp_all
  calc _ ≤ #(univ.erase e) := card_le_card this
    _ = _ := by rw [card_erase_of_mem (mem_univ _), card_univ]

/-- Step 2, all rounds: for every course of the earlier rounds the next one is accepted for at most
`m - 1` edges, so at most `(m - 1) ^ r` of the `m ^ r` sequences of edges are accepted. -/
lemma card_accepts (hG : ∀ c : Fin n → Fin 3, ∃ i j, G.Adj i j ∧ c i = c j) :
    ∀ (r : ℕ) (B : BoxRule G),
      #(univ.filter fun s : Fin r → G.edgeSet => accepts r B s = true) ≤
        (Fintype.card G.edgeSet - 1) ^ r := by
  intro r
  induction r with
  | zero => intro B; exact (card_filter_le _ _).trans (by simp)
  | succ r ih =>
    intro B
    rw [card_filter]
    rw [← (Fin.consEquiv fun _ => G.edgeSet).sum_comp, Fintype.sum_prod_type]
    calc ∑ e : G.edgeSet, ∑ s : Fin r → G.edgeSet,
          (if accepts (r + 1) B ((Fin.consEquiv fun _ => G.edgeSet) (e, s)) = true then 1 else 0)
        = ∑ e ∈ univ.filter (fun e : G.edgeSet => ok (B 0 Fin.elim0) e = true),
            #(univ.filter fun s : Fin r → G.edgeSet => accepts r (B.shift e) s = true) := by
          rw [sum_filter]
          refine sum_congr rfl fun e _ => ?_
          rw [card_filter]
          split_ifs with h
          · refine sum_congr rfl fun s _ => ?_
            simp [Fin.consEquiv, accepts, h]
          · apply sum_eq_zero; intro s _
            simp [Fin.consEquiv, accepts]; simp_all
      _ ≤ ∑ e ∈ univ.filter (fun e : G.edgeSet => ok (B 0 Fin.elim0) e = true),
            (Fintype.card G.edgeSet - 1) ^ r := sum_le_sum fun e _ => ih _
      _ ≤ (Fintype.card G.edgeSet - 1) * (Fintype.card G.edgeSet - 1) ^ r := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_ok G hG _)
      _ = _ := by ring

/-- Part (b): if `G` has no colouring and `m ≥ 1` edges, the verifier accepts with a probability of
at most `(1 - 1/m) ^ r`, whatever the prover does; for `r ≥ 2m` this is less than `1/7`. -/
theorem part_b (hG : ∀ c : Fin n → Fin 3, ∃ i j, G.Adj i j ∧ c i = c j)
    (hm : 1 ≤ Fintype.card G.edgeSet) (r : ℕ) (B : BoxRule G) :
    let m := Fintype.card G.edgeSet
    let p : ℝ := #(univ.filter fun s : Fin r → G.edgeSet => accepts r B s = true) / (m : ℝ) ^ r
    p ≤ (1 - 1 / (m : ℝ)) ^ r ∧ (2 * m ≤ r → p < 1 / 7) := by
  intro m p
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : p ≤ (1 - 1 / (m : ℝ)) ^ r := by
    have hc := card_accepts G hG r B
    have hc' : (#(univ.filter fun s : Fin r → G.edgeSet => accepts r B s = true) : ℝ) ≤
        ((m : ℝ) - 1) ^ r := by
      have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      rw [← this]; exact_mod_cast hc
    calc p ≤ ((m : ℝ) - 1) ^ r / (m : ℝ) ^ r := by
          exact div_le_div_of_nonneg_right hc' (by positivity)
      _ = _ := by rw [← div_pow]; congr 1; field_simp
  refine ⟨h1, fun hr => ?_⟩
  -- `1 - x ≤ e^{-x}` (`ana.ineq.exponential-tangent`)
  have h2 : (1 - 1 / (m : ℝ)) ^ r ≤ Real.exp (-(r / m)) := by
    have h0 : 0 ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm']; exact_mod_cast hm
    calc (1 - 1 / (m : ℝ)) ^ r ≤ Real.exp (-(1 / m)) ^ r :=
          pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) r
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : Real.exp (-(r / m)) ≤ Real.exp (-2) := by
    apply Real.exp_le_exp.mpr
    have : (2 : ℝ) ≤ r / m := by
      rw [le_div_iff₀ hm']; exact_mod_cast (by omega : 2 * m ≤ r)
    linarith
  have h4 : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have := Real.exp_one_gt_d9
    rw [one_div]
    apply inv_strictAnti₀ (by norm_num)
    nlinarith
  linarith

/-! ### Part (c) -/

/-- A verifier: the edge `(i, j)` of round `t`, as a function of the views of the rounds before. -/
def EdgeRule := (t : ℕ) → (Fin t → Fin 3 × Fin 3) → {p : Fin n × Fin n // G.Adj p.1 p.2}

/-- The rule after a first round with the view `v`. -/
def EdgeRule.shift {G : SimpleGraph (Fin n)} (V : EdgeRule G) (v : Fin 3 × Fin 3) : EdgeRule G :=
  fun t h => V (t + 1) (Fin.cons v h)

/-- The views of `r` rounds: in each round the verifier names `(i, j)` from the earlier views and
sees the opened boxes `(π (c i), π (c j))`, with the permutation `π` of that round. -/
def views {G : SimpleGraph (Fin n)} (c : Fin n → Fin 3) :
    (r : ℕ) → EdgeRule G → (Fin r → Equiv.Perm (Fin 3)) → (Fin r → Fin 3 × Fin 3)
  | 0, _, _ => Fin.elim0
  | r + 1, V, πs =>
    let e := (V 0 Fin.elim0).1
    let v := (πs 0 (c e.1), πs 0 (c e.2))
    Fin.cons v (views c r (V.shift v) (Fin.tail πs))

/-- Step 3, one round: for `a ≠ b` and each pair `(a', b')` of different colours there is exactly
one permutation `π` with `π a = a'` and `π b = b'`. -/
lemma card_perm_pair : ∀ a b a' b' : Fin 3, a ≠ b → a' ≠ b' →
    #(univ.filter fun π : Equiv.Perm (Fin 3) => π a = a' ∧ π b = b') = 1 := by
  decide

omit [DecidableRel G.Adj] in
/-- Step 3, part (c): for every verifier and every sequence `w` of `r` views, the number of the
`6 ^ r` sequences of permutations that produce `w` is `1` if each view is a pair of different
colours and `0` otherwise. So the views are uniformly distributed among the `6 ^ r` sequences of
pairs of different colours, as are those of the simulator that writes down such pairs at random. -/
theorem part_c (c : Fin n → Fin 3) (hc : ∀ i j, G.Adj i j → c i ≠ c j) :
    ∀ (r : ℕ) (V : EdgeRule G) (w : Fin r → Fin 3 × Fin 3),
      #(univ.filter fun πs : Fin r → Equiv.Perm (Fin 3) => views c r V πs = w) =
        if ∀ t, (w t).1 ≠ (w t).2 then 1 else 0 := by
  intro r
  induction r with
  | zero => intro V w; simp [Subsingleton.elim _ w]
  | succ r ih =>
    intro V w
    rw [card_filter, ← (Fin.consEquiv fun _ => Equiv.Perm (Fin 3)).sum_comp, Fintype.sum_prod_type]
    set e := (V 0 Fin.elim0) with he
    have hne : c e.1.1 ≠ c e.1.2 := hc _ _ e.2
    -- the first view must be `w 0`; the rest is the protocol after it
    have key : ∀ (π : Equiv.Perm (Fin 3)) (πs : Fin r → Equiv.Perm (Fin 3)),
        views c (r + 1) V ((Fin.consEquiv fun _ => Equiv.Perm (Fin 3)) (π, πs)) = w ↔
          ((π (c e.1.1), π (c e.1.2)) = w 0 ∧ views c r (V.shift (w 0)) πs = Fin.tail w) := by
      intro π πs
      have hv : views c (r + 1) V ((Fin.consEquiv fun _ => Equiv.Perm (Fin 3)) (π, πs)) =
          Fin.cons (π (c e.1.1), π (c e.1.2))
            (views c r (V.shift (π (c e.1.1), π (c e.1.2))) πs) := rfl
      rw [hv]
      constructor
      · intro h; subst h; simp
      · rintro ⟨h0, h1⟩
        rw [h0, h1]; exact Fin.cons_self_tail w
    have hmul : ∀ (A B : Prop) [Decidable A] [Decidable B],
        (if A ∧ B then (1 : ℕ) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
      intros; split_ifs <;> simp_all
    simp_rw [key, hmul]
    rw [← Fintype.sum_mul_sum]
    · rw [← card_filter, ← card_filter, ih]
      have h0 : #(univ.filter fun π : Equiv.Perm (Fin 3) => (π (c e.1.1), π (c e.1.2)) = w 0) =
          if (w 0).1 ≠ (w 0).2 then 1 else 0 := by
        split_ifs with hw
        · refine Eq.trans ?_ (card_perm_pair _ _ (w 0).1 (w 0).2 hne hw)
          congr 1
        · rw [card_eq_zero, filter_eq_empty_iff]
          intro π _ h; apply hw; rw [← h]; exact fun h' => hne (π.injective h')
      rw [h0]
      have hall : (∀ t : Fin (r + 1), (w t).1 ≠ (w t).2) ↔
          ((w 0).1 ≠ (w 0).2 ∧ ∀ t : Fin r, (Fin.tail w t).1 ≠ (Fin.tail w t).2) := by
        rw [Fin.forall_fin_succ]; rfl
      rw [if_congr hall rfl rfl, ite_and]
      split_ifs <;> simp

/-- `logic.complexity.three-colouring.proof`: parts (a), (b) and (c). -/
theorem certificate :
    (∀ (c : Fin n → Fin 3), (∀ i j, G.Adj i j → c i ≠ c j) →
      ∀ (π : Equiv.Perm (Fin 3)) (e : G.edgeSet), ok (fun i => (π (c i) : ℕ) + 1) e = true) ∧
    ((∀ c : Fin n → Fin 3, ∃ i j, G.Adj i j ∧ c i = c j) → 1 ≤ Fintype.card G.edgeSet →
      ∀ (r : ℕ) (B : BoxRule G),
      let m := Fintype.card G.edgeSet
      let p : ℝ := #(univ.filter fun s : Fin r → G.edgeSet => accepts r B s = true) / (m : ℝ) ^ r
      p ≤ (1 - 1 / (m : ℝ)) ^ r ∧ (2 * m ≤ r → p < 1 / 7)) ∧
    (∀ (c : Fin n → Fin 3), (∀ i j, G.Adj i j → c i ≠ c j) →
      ∀ (r : ℕ) (V : EdgeRule G) (w : Fin r → Fin 3 × Fin 3),
      #(univ.filter fun πs : Fin r → Equiv.Perm (Fin 3) => views c r V πs = w) =
        if ∀ t, (w t).1 ≠ (w t).2 then 1 else 0) :=
  ⟨part_a G, part_b G, part_c G⟩


end Arche.Lessons.Shor.ThreeColouring
