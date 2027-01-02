import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Group

/-!
# Free groups are torsion-free: a finite subgroup fixes a vertex or an edge of the tree
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations2.TreeTorsion

open FreeGroup

variable {X : Type*} [DecidableEq X]

/-- The one-letter element `y`. -/
def let₁ (y : X × Bool) : FreeGroup X := FreeGroup.mk [y]

/-- The tree of reduced words: `r` is joined to `r y` for each letter `y`. The vertices are the
elements of the free group, each of which is a reduced word. -/
def T (X : Type*) : SimpleGraph (FreeGroup X) where
  Adj r s := ∃ y, s = r * let₁ y
  symm := ⟨by
    rintro r _ ⟨⟨x, b⟩, rfl⟩
    refine ⟨(x, !b), ?_⟩
    rw [mul_assoc, let₁, let₁, FreeGroup.mul_mk]
    have : FreeGroup.mk ([(x, b)] ++ [(x, !b)]) = 1 := Quot.sound (by simp)
    rw [this, mul_one]⟩
  loopless := ⟨by
    classical
    rintro r ⟨y, h⟩
    have h : let₁ y = 1 := by simpa using h
    have : (let₁ y).norm = 0 := by rw [h, norm_one]
    simp [let₁, FreeGroup.norm] at this⟩

omit [DecidableEq X] in
/-- Left multiplication carries edges to edges. -/
lemma adj_mul (h : FreeGroup X) {r s : FreeGroup X} (a : (T X).Adj r s) :
    (T X).Adj (h * r) (h * s) := by
  obtain ⟨y, rfl⟩ := a; exact ⟨y, (mul_assoc _ _ _).symm⟩

/-- A reduced word has its own length. -/
lemma norm_reduced {w : List (X × Bool)} (h : IsReduced w) : (FreeGroup.mk w).norm = w.length := by
  rw [FreeGroup.norm, toWord_mk, h.reduce_eq]

omit [DecidableEq X] in
/-- The walk from `r` that reads the word `w`. -/
lemma walk_reading (w : List (X × Bool)) (r : FreeGroup X) :
    ∃ p : (T X).Walk r (r * FreeGroup.mk w), p.length = w.length := by
  induction w generalizing r with
  | nil => exact ⟨SimpleGraph.Walk.nil.copy rfl (by rw [← one_eq_mk, mul_one]), by simp⟩
  | cons y w ih =>
    obtain ⟨p, hp⟩ := ih (r * let₁ y)
    have e : r * let₁ y * FreeGroup.mk w = r * FreeGroup.mk (y :: w) := by
      rw [mul_assoc, let₁, FreeGroup.mul_mk]; rfl
    exact ⟨(SimpleGraph.Walk.cons (show (T X).Adj r _ from ⟨y, rfl⟩) p).copy rfl e, by simp [hp]⟩

/-- The distance of `r` and `s` in the tree is the length of the reduced word `r⁻¹ s`. -/
lemma dist_eq (r s : FreeGroup X) : (T X).dist r s = (r⁻¹ * s).norm := by
  have e : r * FreeGroup.mk (r⁻¹ * s).toWord = s := by rw [mk_toWord, mul_inv_cancel_left]
  obtain ⟨p, hp⟩ : ∃ p : (T X).Walk r s, p.length = (r⁻¹ * s).toWord.length := by
    obtain ⟨p, hp⟩ := walk_reading (r⁻¹ * s).toWord r
    exact ⟨p.copy rfl e, by simpa using hp⟩
  apply le_antisymm
  · exact (SimpleGraph.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨p⟩
    rw [← hq]
    clear hq hp p e
    induction q with
    | nil => simp
    | cons a q ih =>
      rename_i a₀ b₀ c₀
      rw [SimpleGraph.Walk.length_cons, add_comm]
      obtain ⟨y, rfl⟩ := a
      have e : a₀⁻¹ * c₀ = let₁ y * ((a₀ * let₁ y)⁻¹ * c₀) := by group
      rw [e]
      refine (norm_mul_le _ _).trans (add_le_add ?_ ih)
      exact norm_mk_le

lemma dist_mul (h r s : FreeGroup X) : (T X).dist (h * r) (h * s) = (T X).dist r s := by
  rw [dist_eq, dist_eq]; congr 1; group

omit [DecidableEq X] in
lemma adj_of_dist {r s : FreeGroup X} (h : (T X).dist r s = 1) : (T X).Adj r s :=
  SimpleGraph.dist_eq_one_iff_adj.1 h

/-- The two cases of the text. Let `z` be the second vertex of the walk from `x` to `x'` that does not
backtrack, where the distance `L` of `x` and `x'` is positive. For each vertex `o` the walk from
`x` to `o` starts towards `z`, and then `z` is nearer to `o` than `x`, or `o` is farther from `x'`
than from `x` by `L`. -/
lemma second_vertex {x x' : FreeGroup X} (h : x ≠ x') :
    ∃ z, (T X).Adj x z ∧ ∀ o,
      (T X).dist z o + 1 = (T X).dist x o ∨ (T X).dist x' o = (T X).dist x x' + (T X).dist x o := by
  have ne : x⁻¹ * x' ≠ 1 := fun e => h (inv_mul_eq_one.1 e)
  obtain ⟨y, w, hw⟩ := List.exists_cons_of_ne_nil (fun e => ne (toWord_eq_nil_iff.1 e))
  have red : IsReduced (y :: w) := hw ▸ isReduced_toWord
  refine ⟨x * let₁ y, ⟨y, rfl⟩, fun o => ?_⟩
  have eo : FreeGroup.mk (x⁻¹ * o).toWord = x⁻¹ * o := mk_toWord
  have redo : IsReduced (x⁻¹ * o).toWord := isReduced_toWord
  by_cases c : (x⁻¹ * o).toWord.head? = some y
  · left
    obtain ⟨p, hp⟩ := List.head?_eq_some_iff.1 c
    rw [hp] at eo redo
    have e : (x * let₁ y)⁻¹ * o = FreeGroup.mk p := by
      rw [mul_inv_rev, mul_assoc, ← eo, inv_mul_eq_iff_eq_mul, let₁, FreeGroup.mul_mk]; rfl
    rw [dist_eq, dist_eq, e, ← eo, norm_reduced redo, norm_reduced (w := p) (List.IsChain.tail redo), List.length_cons]
  · right
    have e : x'⁻¹ * o = FreeGroup.mk (invRev (y :: w) ++ (x⁻¹ * o).toWord) := by
      rw [← FreeGroup.mul_mk, eo, ← FreeGroup.inv_mk, ← hw, mk_toWord]; group
    have r : IsReduced (invRev (y :: w) ++ (x⁻¹ * o).toWord) := by
      refine List.IsChain.append (IsReduced.of_reduce_eq (by rw [reduce_invRev, red.reduce_eq])) redo ?_
      intro a ha b hb
      have ha : a = (y.1, !y.2) := by simpa [invRev, eq_comm] using ha
      subst ha
      intro (e1 : y.1 = b.1)
      have : b ≠ y := by rintro rfl; exact c hb
      have : b.2 ≠ y.2 := fun e2 => this (Prod.ext e1.symm e2)
      revert this
      change _ → (!y.2) = b.2
      cases b.2 <;> cases y.2 <;> simp
    rw [dist_eq, dist_eq, dist_eq, e, norm_reduced r, List.length_append, invRev_length, ← hw]
    rfl

/-- Two letters that do not cancel lead to a vertex at distance 2. -/
lemma two_steps {x : FreeGroup X} {y z : X × Bool} (h : IsReduced [y, z]) :
    (T X).dist x (x * let₁ y * let₁ z) = 2 := by
  have e : x⁻¹ * (x * let₁ y * let₁ z) = FreeGroup.mk [y, z] := by
    rw [mul_assoc, inv_mul_cancel_left, let₁, let₁, FreeGroup.mul_mk]; rfl
  rw [dist_eq, e, norm_reduced h]; rfl

/-- The tree has no triangle. -/
lemma no_triangle {x₁ x₂ x₃ : FreeGroup X} (h₁ : (T X).Adj x₁ x₂) (h₂ : (T X).Adj x₂ x₃)
    (h₃ : (T X).Adj x₁ x₃) : False := by
  obtain ⟨y, rfl⟩ := h₁
  obtain ⟨z, rfl⟩ := h₂
  by_cases r : IsReduced [y, z]
  · have := two_steps (x := x₁) r
    rw [SimpleGraph.dist_eq_one_iff_adj.2 h₃] at this
    omega
  · have hz : y.1 = z.1 ∧ y.2 ≠ z.2 := by
      by_contra k
      refine r (List.isChain_pair.2 fun e => ?_)
      by_contra k'
      exact k ⟨e, k'⟩
    have : let₁ y * let₁ z = 1 := by
      obtain ⟨a, b⟩ := y
      obtain ⟨a', b'⟩ := z
      obtain ⟨rfl, hb⟩ : a = a' ∧ b ≠ b' := hz
      obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      rw [let₁, let₁, FreeGroup.mul_mk]
      exact Quot.sound (by simp)
    rw [mul_assoc, this, mul_one] at h₃
    exact h₃.ne rfl

/-- Step 1. A finite subgroup `H` fixes a vertex, or it carries the two ends of an edge to
themselves. -/
theorem vertex_or_edge (H : Subgroup (FreeGroup X)) [Finite H] :
    (∃ x, ∀ h ∈ H, h * x = x) ∨
      ∃ x x', (T X).Adj x x' ∧ ∀ h ∈ H, (h * x = x ∨ h * x = x') ∧ (h * x' = x ∨ h * x' = x') := by
  have := Fintype.ofFinite H
  -- `E(x)`, the largest distance from `x` to a vertex of the orbit `H` of the vertex `e`
  let E (x : FreeGroup X) : ℕ := Finset.univ.sup' ⟨(1 : H), Finset.mem_univ _⟩
    fun o : H => (T X).dist x o
  have E_ge (x : FreeGroup X) (o : H) : (T X).dist x o ≤ E x :=
    Finset.le_sup' (fun o : H => (T X).dist x o) (Finset.mem_univ o)
  have E_le {x : FreeGroup X} {k : ℕ} (hk : ∀ o : H, (T X).dist x o ≤ k) : E x ≤ k :=
    Finset.sup'_le _ _ fun o _ => hk o
  have inv_le (h : H) (x : FreeGroup X) : E (h * x) ≤ E x := E_le fun o => by
    have := E_ge x (h⁻¹ * o)
    rwa [← dist_mul (h : FreeGroup X), Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_cancel_left] at this
  -- the set `M` of the vertices where `E` is least
  let M : Set (FreeGroup X) := {x | ∀ y, E x ≤ E y}
  obtain ⟨x, hx⟩ : ∃ x, x ∈ M := ⟨_, fun y => Function.argmin_le E y⟩
  have stable (h : H) {y : FreeGroup X} (hy : y ∈ M) : ↑h * y ∈ M :=
    fun z => (inv_le h y).trans (hy z)
  -- two vertices of `M` are joined by an edge
  have joined {x x' : FreeGroup X} (hx : x ∈ M) (hx' : x' ∈ M) (ne : x ≠ x') : (T X).Adj x x' := by
    by_contra na
    obtain ⟨z, az, hz⟩ := second_vertex ne
    have L0 : (T X).dist x x' ≠ 0 := by
      rw [dist_eq, Ne, norm_eq_zero, inv_mul_eq_one]; exact ne
    have L1 : (T X).dist x x' ≠ 1 := fun e => na (adj_of_dist e)
    have same : E x = E x' := le_antisymm (hx x') (hx' x)
    have near (o : H) : (T X).dist z o + 1 ≤ E x := by
      rcases hz o with e | e
      · rw [e]; exact E_ge x o
      · have a := E_ge x' o
        have b : (T X).dist z o ≤ 1 + (T X).dist x o := by
          rw [← SimpleGraph.dist_eq_one_iff_adj.2 az.symm, dist_eq, dist_eq, dist_eq]
          refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le _ _)
          group
        omega
    have small : E z ≤ E x - 1 := E_le fun o => by have := near o; omega
    have := near 1
    have := hx z
    omega
  by_cases one : ∀ y ∈ M, y = x
  · exact Or.inl ⟨x, fun h hh => one _ (stable ⟨h, hh⟩ hx)⟩
  · push Not at one
    obtain ⟨x', hx', ne⟩ := one
    have only : ∀ y ∈ M, y = x ∨ y = x' := by
      intro y hy
      by_contra! k
      exact no_triangle (joined hx hx' ne.symm) (joined hx' hy k.2.symm) (joined hx hy k.1.symm)
    exact Or.inr ⟨x, x', joined hx hx' ne.symm, fun h hh =>
      ⟨only _ (stable ⟨h, hh⟩ hx), only _ (stable ⟨h, hh⟩ hx')⟩⟩

/-- Step 2, the inversion: no element exchanges the ends of an edge. -/
lemma no_inversion {g x x' : FreeGroup X} (a : (T X).Adj x x') (h : g * x = x') (h' : g * x' = x) :
    False := by
  obtain ⟨y, rfl⟩ := a
  have hg : g = x * let₁ y * x⁻¹ := eq_mul_inv_of_mul_eq h
  have e : g * (x * let₁ y) = x * let₁ y * let₁ y := by rw [hg]; group
  have := two_steps (x := x) (y := y) (z := y) (List.isChain_pair.2 fun _ => rfl)
  rw [← e, h', SimpleGraph.dist_self] at this
  omega

omit [DecidableEq X] in
/-- Step 2 for the group of reduced words. -/
theorem reduced_words (g : FreeGroup X) (hg : IsOfFinOrder g) : g = 1 := by
  classical
  have : Finite (Subgroup.zpowers g) := hg.finite_zpowers
  have mem : g ∈ Subgroup.zpowers g := Subgroup.mem_zpowers g
  rcases vertex_or_edge (Subgroup.zpowers g) with ⟨x, hx⟩ | ⟨x, x', a, hx⟩
  · exact mul_eq_right.1 (hx g mem)
  · obtain ⟨h1 | h1, h2⟩ := hx g mem
    · exact mul_eq_right.1 h1
    · rcases h2 with h2 | h2
      · exact (no_inversion a h1 h2).elim
      · exact mul_eq_right.1 h2

/-- grp.free.free-groups-torsion-free.proof-finite-order-fixes-a-point-of-a-tree.
In a group that is free on some set, the identity is the only element of finite order. -/
theorem free_group_torsion_free {G : Type*} [Group G] [IsFreeGroup G] (g : G)
    (hg : IsOfFinOrder g) : g = 1 := by
  let e := IsFreeGroup.toFreeGroup G
  have := reduced_words (e g) (e.toMonoidHom.isOfFinOrder hg)
  exact (map_eq_one_iff e e.injective).1 this

end Arche.Lessons.GroupProofs.FreePresentations2.TreeTorsion
