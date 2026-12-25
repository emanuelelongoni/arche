import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/positive-weights.yaml` assert. -/

namespace Arche.Drills.Claims.PositiveWeights

/-! ### Is there a sure win? -/

section Bets

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The amounts `x` (of any sign) are a sure win for the table `a`: with each outcome `j` one wins
something. Here `a i j` is what the bet `i` wins with the outcome `j`, for one euro of stake. -/
def IsSureWin (a : I → J → ℝ) (x : I → ℝ) : Prop := ∀ j, 0 < ∑ i, x i * a i j

/-- The numbers `p` are probabilities of the outcomes with which each bet wins nothing on average. -/
def IsFair (a : I → J → ℝ) (p : J → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ ∀ i, ∑ j, a i j * p j = 0

theorem not_both (a : I → J → ℝ) : ¬ ((∃ x, IsSureWin a x) ∧ ∃ p, IsFair a p) := by
  rintro ⟨⟨x, hx⟩, p, hp0, hp1, hp⟩
  have h0 : ∑ j, (∑ i, x i * a i j) * p j = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hp i, mul_zero]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    fun j _ => mul_nonneg (hx j).le (hp0 j)).1 h0
  have h2 : ∀ j, p j = 0 := fun j =>
    (mul_eq_zero.1 (h1 j (Finset.mem_univ j))).resolve_left (hx j).ne'
  simp [h2] at hp1

theorem one_of_both (a : I → J → ℝ) : (∃ x, IsSureWin a x) ∨ ∃ p, IsFair a p := by
  classical
  -- the points of `ℝᴵ` that belong to the outcomes, and the smallest convex set with all of them
  let c : J → I → ℝ := fun j i => a i j
  by_cases h : (0 : I → ℝ) ∈ convexHull ℝ (Set.range c)
  · rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s, p, hp0, hp1, hp⟩ := h
    rw [s.affineCombination_eq_linear_combination c p hp1] at hp
    refine Or.inr ⟨fun j => if j ∈ s then p j else 0, fun j => ?_, by simpa using hp1, fun i => ?_⟩
    · dsimp only
      split_ifs with hj
      exacts [hp0 j hj, le_rfl]
    · simpa [c, Finset.sum_apply, mul_comm] using congrFun hp i
  · left
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range c)).isClosed h
    rw [map_zero] at h1
    refine ⟨fun i => f (Pi.single i 1), fun j => ?_⟩
    have h3 := h1.trans (h2 _ (subset_convexHull ℝ _ ⟨j, rfl⟩))
    have h4 : c j = ∑ i, a i j • (Pi.single i 1 : I → ℝ) := by
      funext k
      simp [c, Finset.sum_apply, Pi.single_apply]
    rw [h4, map_sum] at h3
    simpa [mul_comm] using h3

end Bets

/-- Assignment `sure-win`. For each table with finitely many bets and finitely many outcomes there is
either a sure win or there are probabilities with which each bet wins nothing on average, and never
both. So there is no sure win exactly if there are such probabilities. Two bets and two outcomes: the
table with the rows `2, -1` and `-1, 2` has a sure win (one euro on each bet), and the table with the
rows `1, -1` and `-1, 1` has none. That there is at least one outcome need not be assumed: without
outcomes every choice is a sure win, and there are no probabilities. -/
theorem sure_win :
    (∀ (I J : Type*) [Fintype I] [Fintype J] (a : I → J → ℝ),
      ((∃ x, IsSureWin a x) ∨ ∃ p, IsFair a p) ∧ ¬ ((∃ x, IsSureWin a x) ∧ ∃ p, IsFair a p) ∧
      ((¬ ∃ x, IsSureWin a x) ↔ ∃ p, IsFair a p)) ∧
    IsSureWin (![![2, -1], ![-1, 2]] : Fin 2 → Fin 2 → ℝ) ![1, 1] ∧
    ¬ ∃ x, IsSureWin (![![1, -1], ![-1, 1]] : Fin 2 → Fin 2 → ℝ) x := by
  refine ⟨fun I J _ _ a => ⟨one_of_both a, not_both a, (one_of_both a).resolve_left,
    fun hp hx => not_both a ⟨hx, hp⟩⟩, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_two]
  · rintro ⟨x, hx⟩
    have h0 := hx 0
    have h1 := hx 1
    simp [Fin.sum_univ_two] at h0 h1
    linarith

/-! ### Between, where nothing is straight -/

section Graphs

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `R` is between `P` and `Q` if it lies on a shortest way from `P` to `Q`. -/
def Between (G : SimpleGraph V) (P R Q : V) : Prop :=
  ∃ w : G.Walk P Q, w.length = G.dist P Q ∧ R ∈ w.support

/-- A set of points is convex if it contains everything that is between two of its points. -/
def IsConvex (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ P ∈ S, ∀ Q ∈ S, ∀ R, Between G P R Q → R ∈ S

/-- The points can be divided into two convex parts, one with all of `A`, the other with all of `B`. -/
def Divides (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ S : Set V, IsConvex G S ∧ IsConvex G Sᶜ ∧ A ⊆ S ∧ B ⊆ Sᶜ

theorem between_iff (hG : G.Connected) (P R Q : V) :
    Between G P R Q ↔ G.dist P R + G.dist R Q = G.dist P Q := by
  classical
  constructor
  · rintro ⟨w, hw, hR⟩
    have h1 := congrArg Walk.length (w.take_spec hR)
    rw [Walk.length_append] at h1
    have h2 := dist_le (w.takeUntil R hR)
    have h3 := dist_le (w.dropUntil R hR)
    have h4 := hG.dist_triangle (u := P) (v := R) (w := Q)
    omega
  · intro h
    obtain ⟨v, hv⟩ := hG.exists_walk_length_eq_dist P R
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist R Q
    exact ⟨v.append w, by rw [Walk.length_append, hv, hw, h], by simp⟩

/-- In a tree, a walk between the end points of an edge uses this edge; here for a walk made of three
shortest ways. -/
theorem crosses (hG : G.IsTree) {b c : V} (hbc : G.Adj b c) (x y : V) :
    Between G b c x ∨ (Between G x b y ∧ Between G x c y) ∨ Between G y b c := by
  obtain ⟨u, hu⟩ := hG.connected.exists_walk_length_eq_dist b x
  obtain ⟨v, hv⟩ := hG.connected.exists_walk_length_eq_dist x y
  obtain ⟨w, hw⟩ := hG.connected.exists_walk_length_eq_dist y c
  have h := isBridge_iff_forall_walk_mem_edges.1
    (isAcyclic_iff_forall_adj_isBridge.1 hG.isAcyclic hbc) (u.append (v.append w))
  rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at h
  rcases h with h | h | h
  · exact Or.inl ⟨u, hu, u.snd_mem_support_of_mem_edges h⟩
  · exact Or.inr (Or.inl ⟨⟨v, hv, v.fst_mem_support_of_mem_edges h⟩,
      ⟨v, hv, v.snd_mem_support_of_mem_edges h⟩⟩)
  · exact Or.inr (Or.inr ⟨w, hw, w.fst_mem_support_of_mem_edges h⟩)

/-- The points of a tree that are nearer to `b` than to its neighbour `c` are a convex set. A point on
this side and a point on the other side have both `b` and `c` between them. -/
theorem side (hG : G.IsTree) {b c : V} (hbc : G.Adj b c) :
    (∀ x, G.dist x b < G.dist x c ∨ G.dist x c < G.dist x b) ∧
    (∀ x y, G.dist x b < G.dist x c → G.dist y c < G.dist y b →
      Between G x b y ∧ Between G x c y) ∧
    IsConvex G {x | G.dist x b < G.dist x c} := by
  have hC := hG.connected
  have h1 : G.dist b c = 1 := dist_eq_one_iff_adj.2 hbc
  have cm : ∀ x y, G.dist x y = G.dist y x := fun _ _ => dist_comm
  have cross : ∀ x y, G.dist x b < G.dist x c → G.dist y c < G.dist y b →
      Between G x b y ∧ Between G x c y := by
    intro x y hx hy
    rcases crosses hG hbc x y with h | h | h
    · rw [between_iff hC, cm c x, cm b x] at h
      omega
    · exact h
    · rw [between_iff hC] at h
      omega
  refine ⟨fun x => ?_, cross, ?_⟩
  · rcases crosses hG hbc x x with h | h | h
    · rw [between_iff hC, cm c x, cm b x] at h
      omega
    · have h2 := (between_iff hC _ _ _).1 h.1
      have h3 := (between_iff hC _ _ _).1 h.2
      rw [cm b x, dist_self] at h2
      rw [cm c x, dist_self] at h3
      have h4 : x = b := (hC.dist_eq_zero_iff).1 (by omega)
      have h5 : x = c := (hC.dist_eq_zero_iff).1 (by omega)
      exact absurd (h4.symm.trans h5) hbc.ne
    · rw [between_iff hC] at h
      omega
  · intro x hx y hy z hz
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    by_contra hn
    have hz' : G.dist z c < G.dist z b := by
      rcases crosses hG hbc z z with h | h | h
      · rw [between_iff hC, cm c z, cm b z] at h
        omega
      · have h2 := (between_iff hC _ _ _).1 h.1
        rw [cm b z, dist_self] at h2
        have h3 := (between_iff hC _ _ _).1 h.2
        rw [cm c z, dist_self] at h3
        have h4 : z = b := (hC.dist_eq_zero_iff).1 (by omega)
        have h5 : z = c := (hC.dist_eq_zero_iff).1 (by omega)
        exact absurd (h4.symm.trans h5) hbc.ne
      · rw [between_iff hC] at h
        omega
    have h2 := (between_iff hC _ _ _).1 (cross x z hx hz').1
    have h3 := (between_iff hC _ _ _).1 (cross y z hy hz').1
    have h4 := (between_iff hC _ _ _).1 hz
    have h5 := hC.dist_triangle (u := x) (v := b) (w := y)
    rw [cm b z] at h2 h3
    rw [cm b y] at h5
    rw [cm z y] at h4
    omega

theorem tree_divides (hG : G.IsTree) {A B : Set V} (hA : IsConvex G A) (hB : IsConvex G B)
    (hAB : Disjoint A B) : Divides G A B := by
  classical
  have hC := hG.connected
  have full : IsConvex G Set.univ := fun _ _ _ _ _ _ => Set.mem_univ _
  have none : IsConvex G ∅ := fun _ h => h.elim
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, none, by simpa using full, le_rfl, by simp⟩
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · exact ⟨Set.univ, full, by simpa using none, Set.subset_univ _, Set.empty_subset _⟩
  -- a point `b` of `B` with the smallest distance from `a`, and the point `c` before it
  obtain ⟨b, hb, hmin⟩ : ∃ b ∈ B, ∀ y ∈ B, G.dist a b ≤ G.dist a y := by
    obtain ⟨b, hb, h⟩ := WellFounded.has_min (measure fun y => G.dist a y).wf B hBn
    exact ⟨b, hb, fun y hy => not_lt.1 (h y hy)⟩
  have hab : b ≠ a := fun h => Set.disjoint_left.1 hAB ha (h ▸ hb)
  obtain ⟨c, hbc, hc⟩ : ∃ c, G.Adj b c ∧ G.dist b c + G.dist c a = G.dist b a := by
    obtain ⟨w, hw⟩ := hC.exists_walk_length_eq_dist b a
    cases w with
    | nil => exact absurd rfl hab
    | @cons _ c _ h w =>
      refine ⟨c, h, ?_⟩
      have h1 := dist_le w
      have h2 := hC.dist_triangle (u := b) (v := c) (w := a)
      have h3 : G.dist b c = 1 := dist_eq_one_iff_adj.2 h
      rw [Walk.length_cons] at hw
      omega
  have h1 : G.dist b c = 1 := dist_eq_one_iff_adj.2 hbc
  have cm : ∀ x y, G.dist x y = G.dist y x := fun _ _ => dist_comm
  have hac : G.dist a c < G.dist a b := by rw [cm a c, cm a b]; omega
  obtain ⟨split, cross, conv⟩ := side hG hbc
  obtain ⟨-, -, conv'⟩ := side hG hbc.symm
  have e : {x | G.dist x c < G.dist x b}ᶜ = {x | G.dist x b < G.dist x c} := by
    ext x
    have := split x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  refine ⟨{x | G.dist x c < G.dist x b}, conv', e ▸ conv, fun x hx => ?_, e ▸ fun y hy => ?_⟩
  · refine (split x).resolve_left fun h => ?_
    exact Set.disjoint_left.1 hAB (hA x hx a ha b (cross x a h hac).1) hb
  · refine (split y).resolve_right fun h => ?_
    have h2 := cross b y (by rw [dist_self]; omega) h
    exact absurd (hmin c (hB b hb y hy c h2.2)) (not_le.2 hac)

/-- A common neighbour of two different points that are not neighbours is between them. -/
theorem between_of_adj {P R Q : V} (h1 : G.Adj P R) (h2 : G.Adj R Q) (hne : P ≠ Q)
    (hn : ¬ G.Adj P Q) : Between G P R Q := by
  let w : G.Walk P Q := .cons h1 (.cons h2 .nil)
  have hw : w.length = 2 := rfl
  have h3 := dist_le w
  have h4 : G.dist P Q ≠ 0 := (w.reachable.dist_eq_zero_iff).not.2 hne
  have h5 : G.dist P Q ≠ 1 := dist_eq_one_iff_adj.not.2 hn
  exact ⟨w, by omega, by simp [w]⟩

theorem singleton_convex (P : V) : IsConvex G {P} := by
  rintro _ rfl _ rfl R ⟨w, hw, hR⟩
  rw [dist_self] at hw
  rw [Walk.nil_iff_support_eq.1 (Walk.length_eq_zero_iff.1 hw)] at hR
  simpa using hR

/-- The graph with the points `inl 0`, `inl 1` and `inr 0`, `inr 1`, `inr 2`, in which each of the two
is joined with each of the three. -/
abbrev TwoThree : SimpleGraph (Fin 2 ⊕ Fin 3) := completeBipartiteGraph (Fin 2) (Fin 3)

/-- A convex set with two of the three points is everything. -/
theorem two_of_three {S : Set (Fin 2 ⊕ Fin 3)} (hS : IsConvex TwoThree S) {i j : Fin 3} (hij : i ≠ j)
    (hi : Sum.inr i ∈ S) (hj : Sum.inr j ∈ S) : S = Set.univ := by
  have h1 : ∀ k : Fin 2, Sum.inl k ∈ S := fun k => hS _ hi _ hj _
    (between_of_adj (by simp) (by simp) (by simpa using hij) (by simp))
  have h2 : ∀ k : Fin 3, Sum.inr k ∈ S := fun k => hS _ (h1 0) _ (h1 1) _
    (between_of_adj (by simp) (by simp) (by simp) (by simp))
  exact Set.eq_univ_of_forall (Sum.forall.2 ⟨h1, h2⟩)

theorem only_trivial {S : Set (Fin 2 ⊕ Fin 3)} (hS : IsConvex TwoThree S)
    (hS' : IsConvex TwoThree Sᶜ) : S = ∅ ∨ S = Set.univ := by
  by_cases h0 : Sum.inr 0 ∈ S <;> by_cases h1 : Sum.inr 1 ∈ S <;> by_cases h2 : Sum.inr 2 ∈ S
  · exact Or.inr (two_of_three hS (by decide : (0 : Fin 3) ≠ 1) h0 h1)
  · exact Or.inr (two_of_three hS (by decide : (0 : Fin 3) ≠ 1) h0 h1)
  · exact Or.inr (two_of_three hS (by decide : (0 : Fin 3) ≠ 2) h0 h2)
  · exact Or.inl (Set.compl_univ_iff.1 (two_of_three hS' (by decide : (1 : Fin 3) ≠ 2) h1 h2))
  · exact Or.inr (two_of_three hS (by decide : (1 : Fin 3) ≠ 2) h1 h2)
  · exact Or.inl (Set.compl_univ_iff.1 (two_of_three hS' (by decide : (0 : Fin 3) ≠ 2) h0 h2))
  · exact Or.inl (Set.compl_univ_iff.1 (two_of_three hS' (by decide : (0 : Fin 3) ≠ 1) h0 h1))
  · exact Or.inl (Set.compl_univ_iff.1 (two_of_three hS' (by decide : (0 : Fin 3) ≠ 1) h0 h1))

end Graphs

/-- Assignment `between-elsewhere`, its second and third part and its note. In a tree, any two convex
sets without a common point lie in different parts of a division of the whole tree into two convex
parts. (The tree may even be infinite. If one of the two sets is empty, one part may be empty.) The
connected graph with five points in which each of two points is joined with each of three has only the
divisions into two convex parts of which one is empty. So two different points of it, which are convex
sets with one element, never lie in different parts of such a division. -/
theorem between_elsewhere :
    (∀ (V : Type*) (G : SimpleGraph V), G.IsTree → ∀ A B : Set V, IsConvex G A → IsConvex G B →
      Disjoint A B → Divides G A B) ∧
    TwoThree.Connected ∧ Fintype.card (Fin 2 ⊕ Fin 3) = 5 ∧
    (∀ S, IsConvex TwoThree S → IsConvex TwoThree Sᶜ → S = ∅ ∨ S = Set.univ) ∧
    (∀ P Q, P ≠ Q → IsConvex TwoThree {P} ∧ IsConvex TwoThree {Q} ∧
      Disjoint ({P} : Set (Fin 2 ⊕ Fin 3)) {Q} ∧ ¬ Divides TwoThree {P} {Q}) := by
  refine ⟨fun V G hG A B hA hB h => tree_divides hG hA hB h, ?_, by simp,
    fun S => only_trivial, fun P Q hPQ => ⟨singleton_convex P, singleton_convex Q, by simpa using hPQ,
      ?_⟩⟩
  · have h0 : ∀ i : Fin 3, TwoThree.Reachable (Sum.inl 0) (Sum.inr i) := fun i =>
      SimpleGraph.Adj.reachable (by simp)
    have h1 : ∀ x, TwoThree.Reachable (Sum.inl 0) x := by
      rintro (k | i)
      · exact (h0 0).trans (SimpleGraph.Adj.reachable (by simp))
      · exact h0 i
    exact ⟨fun x y => (h1 x).symm.trans (h1 y)⟩
  · rintro ⟨S, h1, h2, hP, hQ⟩
    rw [Set.singleton_subset_iff] at hP hQ
    rcases only_trivial h1 h2 with rfl | rfl
    · exact hP
    · exact hQ (Set.mem_univ _)

/-! ### A machine that learns from its errors -/

section Machine

variable {n k : ℕ}

/-- The space `ℝⁿ` with its usual product and length. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- One step of the machine: it takes some `mᵢ` with `u ⬝ mᵢ ≤ 0` and replaces `u` by `u + mᵢ`. -/
def Step (m : Fin k → Space n) (u v : Space n) : Prop := ∃ i, inner ℝ u (m i) ≤ 0 ∧ v = u + m i

/-- `Run m N u`: from the beginning `0` the machine can come to `u` with exactly `N` errors. -/
inductive Run (m : Fin k → Space n) : ℕ → Space n → Prop
  | start : Run m 0 0
  | step {N : ℕ} {u v : Space n} : Run m N u → Step m u v → Run m (N + 1) v

theorem growth {m : Fin k → Space n} {w : Space n} {g R : ℝ} (hg : ∀ i, g ≤ inner ℝ w (m i))
    (hR : ∀ i, ‖m i‖ ≤ R) {N : ℕ} {u : Space n} (h : Run m N u) :
    N * g ≤ inner ℝ u w ∧ ‖u‖ ^ 2 ≤ N * R ^ 2 := by
  induction h with
  | start => simp
  | step _ hs ih =>
    obtain ⟨i, hi, rfl⟩ := hs
    have h1 := hg i
    have h2 : ‖m i‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR i) 2
    rw [real_inner_comm] at h1
    rw [inner_add_left, norm_add_sq_real]
    push_cast
    constructor <;> linarith [ih.1, ih.2]

theorem bound {m : Fin k → Space n} {w : Space n} {g R : ℝ} (hw : ‖w‖ = 1) (hg0 : 0 < g)
    (hg : ∀ i, g ≤ inner ℝ w (m i)) (hR : ∀ i, ‖m i‖ ≤ R) {N : ℕ} {u : Space n} (h : Run m N u) :
    (N : ℝ) ≤ R ^ 2 / g ^ 2 := by
  obtain ⟨h1, h2⟩ := growth hg hR h
  have h3 : N * g ≤ ‖u‖ := h1.trans ((real_inner_le_norm u w).trans (by rw [hw, mul_one]))
  have h4 : (N * g) ^ 2 ≤ N * R ^ 2 := (pow_le_pow_left₀ (by positivity) h3 2).trans h2
  rw [le_div_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using sq_nonneg R
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    refine le_of_mul_le_mul_left ?_ hN'
    linarith [h4, mul_pow (N : ℝ) g 2, sq (N : ℝ), mul_assoc (N : ℝ) N (g ^ 2)]

/-- The promise in the form of the note: a vector of length `1`, a smallest product and a largest
length. -/
theorem normalise {m : Fin k → Space n} (h : ∃ w, ∀ i, 0 < inner ℝ w (m i)) :
    k = 0 ∨ ∃ (w : Space n) (g R : ℝ), ‖w‖ = 1 ∧ 0 < g ∧ (∀ i, g ≤ inner ℝ w (m i)) ∧
      ∀ i, ‖m i‖ ≤ R := by
  obtain ⟨w, hw⟩ := h
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Or.inl hk
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have h0 : 0 < ‖w‖ := norm_pos_iff.2 (by
      rintro rfl
      simpa using hw ⟨0, hk⟩)
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => inner ℝ (‖w‖⁻¹ • w) (m i)
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => ‖m i‖
    refine Or.inr ⟨‖w‖⁻¹ • w, _, _, ?_, ?_, hi, hj⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · rw [real_inner_smul_left]
      exact mul_pos (inv_pos.2 h0) (hw i)

/-- Under the promise the numbers of errors of all runs have a common bound. -/
theorem bounded {m : Fin k → Space n} (h : ∃ w, ∀ i, 0 < inner ℝ w (m i)) :
    ∃ M : ℕ, ∀ N u, Run m N u → N ≤ M := by
  rcases normalise h with rfl | ⟨w, g, R, hw, hg0, hg, hR⟩
  · refine ⟨0, fun N u hr => ?_⟩
    cases hr with
    | start => exact le_rfl
    | step _ hs => exact hs.choose.elim0
  · exact ⟨⌈R ^ 2 / g ^ 2⌉₊, fun N u hr => by
      exact_mod_cast (bound hw hg0 hg hR hr).trans (Nat.le_ceil _)⟩

end Machine

/-- Assignment `learn-the-wall`, its third part, its note, and the proved half of its last part. Let
`w` have the length `1`, let `w ⬝ mᵢ ≥ g > 0` and `|mᵢ| ≤ R` for all `i`. After `N` errors
`u ⬝ w ≥ N g` and `|u|² ≤ N R²`, and so `N ≤ R² / g²`, whichever `mᵢ` the machine takes. If only the
promise is given, then there is no run without an end, and each point that the machine reaches and at
which it cannot go on is a vector as promised; such a point is reached. If the promise is false, the
machine can go on from every point, so it never comes to an end. -/
theorem learn_the_wall (n k : ℕ) (m : Fin k → Space n) :
    (∀ (w : Space n) (g R : ℝ), ‖w‖ = 1 → 0 < g → (∀ i, g ≤ inner ℝ w (m i)) → (∀ i, ‖m i‖ ≤ R) →
      ∀ N u, Run m N u →
        N * g ≤ inner ℝ u w ∧ ‖u‖ ^ 2 ≤ N * R ^ 2 ∧ (N : ℝ) ≤ R ^ 2 / g ^ 2) ∧
    ((∃ w, ∀ i, 0 < inner ℝ w (m i)) →
      (¬ ∃ f : ℕ → Space n, f 0 = 0 ∧ ∀ N, Step m (f N) (f (N + 1))) ∧
      ∃ N u, Run m N u ∧ ¬ ∃ v, Step m u v) ∧
    (∀ u, (¬ ∃ v, Step m u v) ↔ ∀ i, 0 < inner ℝ u (m i)) ∧
    ((¬ ∃ w, ∀ i, 0 < inner ℝ w (m i)) → ∀ u, ∃ v, Step m u v) := by
  have stop : ∀ u, (¬ ∃ v, Step m u v) ↔ ∀ i, 0 < inner ℝ u (m i) := by
    intro u
    constructor
    · intro h i
      by_contra hi
      exact h ⟨_, i, not_lt.1 hi, rfl⟩
    · rintro h ⟨v, i, hi, -⟩
      exact absurd (h i) (not_lt.2 hi)
  refine ⟨fun w g R hw hg0 hg hR N u h => ⟨(growth hg hR h).1, (growth hg hR h).2,
    bound hw hg0 hg hR h⟩, fun h => ⟨?_, ?_⟩, stop, fun h u => ?_⟩
  · rintro ⟨f, h0, hf⟩
    obtain ⟨M, hM⟩ := bounded h
    have hr : ∀ N, Run m N (f N) := by
      intro N
      induction N with
      | zero => rw [h0]; exact .start
      | succ N ih => exact .step ih (hf N)
    exact absurd (hM _ _ (hr (M + 1))) (by omega)
  · obtain ⟨M, hM⟩ := bounded h
    by_contra! hn
    have hr : ∀ N, ∃ u, Run m N u := by
      intro N
      induction N with
      | zero => exact ⟨0, .start⟩
      | succ N ih =>
        obtain ⟨u, hu⟩ := ih
        obtain ⟨v, hv⟩ := hn N u hu
        exact ⟨v, .step hu hv⟩
    obtain ⟨u, hu⟩ := hr (M + 1)
    exact absurd (hM _ _ hu) (by omega)
  · by_contra hn
    exact h ⟨u, (stop u).1 hn⟩

end Arche.Drills.Claims.PositiveWeights
