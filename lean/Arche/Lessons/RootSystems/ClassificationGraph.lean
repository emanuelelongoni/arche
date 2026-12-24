import Arche.Lessons.RootSystems.Diagrams
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
The first five steps of `grp.root-systems.classification.proof` for the unit vectors
`u_i = α_i / |α_i|`: which numbers of edges are possible.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Arche.Lessons.RootSystems.ClassificationGraph
open Dynkin

variable {V : Type*} [Fintype V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Independent unit vectors with `(u_i, u_j) = -√m_{ij} / 2`, where `m` is a connected graph with at
most three edges between two vertices. -/
structure Units (m : V → V → ℕ) (u : V → F) : Prop where
  symm : ∀ i j, m i j = m j i
  diag : ∀ i, m i i = 0
  conn : Conn m
  ind : LinearIndependent ℝ u
  one : ∀ i, ⟪u i, u i⟫ = 1
  inner : ∀ i j, i ≠ j → ⟪u i, u j⟫ = -(1/2) * √(m i j)

/-- The path with `N` vertices in which the edge between `c` and `c + 1` has the multiplicity
`w`. -/
def wp (N c w : ℕ) (i j : Fin N) : ℕ :=
  if i.val + 1 = j.val then (if i.val = c then w else 1)
  else if j.val + 1 = i.val then (if j.val = c then w else 1) else 0

variable {m : V → V → ℕ} {u : V → F} (h : Units m u)
include h

omit [Fintype V] in
lemma Units.nonpos {i j : V} (hij : i ≠ j) : ⟪u i, u j⟫ ≤ 0 := by
  rw [h.inner i j hij]
  have := Real.sqrt_nonneg (m i j : ℝ)
  linarith

omit [Fintype V] in
lemma Units.sq {i j : V} (hij : i ≠ j) : ⟪u i, u j⟫ ^ 2 = m i j / 4 := by
  rw [h.inner i j hij, mul_pow, Real.sq_sqrt (by positivity)]; ring

omit [Fintype V] in
/-- An edge gives a product of at most `-1/2`. -/
lemma Units.edge {i j : V} (hij : m i j ≠ 0) : ⟪u i, u j⟫ ≤ -(1/2) := by
  have hne : i ≠ j := by rintro rfl; exact hij (h.diag i)
  rw [h.inner i j hne]
  have : 1 ≤ √(m i j : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hij
  linarith

omit [Fintype V] in
/-- No extended diagram with single edges is contained in the graph: the vector `∑ δ_i u_i` would
have a square that is not positive. For the closed paths this is step 1, for the others it is part
of step 5. -/
lemma Units.no_ext (g : Ext) (h1 : ∀ i j, g.m i j ≤ 1) : ¬ Contains g.m m := by
  classical
  rintro ⟨e, he, hm⟩
  let x : F := ∑ i, (g.δ i : ℝ) • u (e i)
  have hx : ⟪x, x⟫ ≤ 0 := by
    have e1 : ⟪x, x⟫ = ∑ i, ∑ j, (g.δ i : ℝ) * (g.δ j * ⟪u (e i), u (e j)⟫) := by
      simp only [x, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]; ring
    have e2 : ∀ i, ∑ j, (g.δ i : ℝ) * (g.δ j * ⟪u (e i), u (e j)⟫) ≤ 0 := by
      intro i
      have e3 : ∀ j, (g.δ i : ℝ) * (g.δ j * ⟪u (e i), u (e j)⟫) ≤
          (g.δ i : ℝ) * ((if j = i then (g.δ i : ℝ) else 0) - 1/2 * (g.m i j * g.δ j)) := by
        intro j
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hij : j = i
        · subst hij; rw [h.one, g.diag]; simp
        · simp only [hij, ite_false, zero_sub]
          have h0 : (0 : ℝ) ≤ g.δ j := by positivity
          by_cases h2 : g.m i j = 0
          · rw [h2]
            have := h.nonpos (fun q => hij (he q).symm : e i ≠ e j)
            simp only [Nat.cast_zero, zero_mul, mul_zero, neg_zero]
            exact mul_nonpos_of_nonneg_of_nonpos h0 this
          · have h3 : g.m i j = 1 := le_antisymm (h1 i j) (Nat.one_le_iff_ne_zero.mpr h2)
            have h4 : m (e i) (e j) ≠ 0 := by have := hm i j; omega
            have := h.edge h4
            rw [h3, Nat.cast_one, one_mul]
            nlinarith
      refine (Finset.sum_le_sum fun j _ => e3 j).trans ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have e4 : ∑ j, (g.m i j : ℝ) * g.δ j = 2 * g.δ i := by exact_mod_cast (g.balance i).symm
      rw [e4]
      simp
    rw [e1]
    exact Finset.sum_nonpos fun i _ => e2 i
  have x0 : x = 0 := inner_self_eq_zero.mp (le_antisymm hx real_inner_self_nonneg)
  have := Fintype.linearIndependent_iff.mp (h.ind.comp e he) (fun i => (g.δ i : ℝ)) x0
  obtain ⟨o, ho⟩ := g.exists_one
  have := this o
  rw [ho] at this
  norm_num at this

omit h in
/-- The graph without the multiplicities. -/
def simp1 (m : V → V → ℕ) (i j : V) : ℕ := min (m i j) 1

omit [Fintype V] h in
lemma simp1_ne {i j : V} : simp1 m i j ≠ 0 ↔ m i j ≠ 0 := by unfold simp1; omega

omit [Fintype V] in
lemma Units.symm1 (i j : V) : simp1 m i j = simp1 m j i := by unfold simp1; rw [h.symm]
omit [Fintype V] in
lemma Units.diag1 (i : V) : simp1 m i i = 0 := by unfold simp1; rw [h.diag]; rfl
omit [Fintype V] in
lemma Units.conn1 : Conn (simp1 m) := by
  intro i j
  have := h.conn i j
  simpa only [simp1_ne] using this

omit [Fintype V] in
/-- Step 1: the diagram has no closed path. -/
lemma Units.no_cycle (n : ℕ) (hn : 1 ≤ n) : ¬ Contains (cyc n) (simp1 m) := by
  rintro ⟨e, he, hm⟩
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    have := hm 0 1
    simp [cyc, Next, simp1] at this
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
    refine h.no_ext (.A k) ?_ ⟨e, he, fun i j => (hm i j).trans (min_le_left _ _)⟩
    intro i j
    exact (hm i j).trans (min_le_right _ _)

omit [Fintype V] in
/-- A walk that never turns back does not return. -/
lemma Units.walk {f : ℕ → V} {L : ℕ} (hf : NB (simp1 m) f L) {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L)
    (e : f i = f j) : i = j := hf.inj h.symm1 h.diag1 h.no_cycle i j hi hj e

omit [Fintype V] in
/-- Two neighbours of a vertex are not joined. -/
lemma Units.nbrs {x a b : V} (ha : m x a ≠ 0) (hb : m x b ≠ 0) : m a b = 0 := by
  by_contra hab
  have hax : a ≠ x := by rintro rfl; exact ha (h.diag _)
  have hbx : b ≠ x := by rintro rfl; exact hb (h.diag _)
  have hne : a ≠ b := by rintro rfl; exact hab (h.diag _)
  have h0 : NB (simp1 m) (fun _ => x) 0 := ⟨by simp, by simp⟩
  have h1 := h0.cons h.symm1 (u := a) (simp1_ne.mpr ha) (by simp)
  have h2 := h1.snoc (w := b) (by simpa [cons] using simp1_ne.mpr hb)
    (fun _ => by simpa [cons] using hne.symm)
  have h3 := h2.snoc (w := a) (by simpa [snoc] using simp1_ne.mpr (by rwa [h.symm]))
    (fun _ => by simpa [snoc, cons] using hax)
  have := h.walk h3 (i := 0) (j := 3) (by omega) le_rfl (by simp [snoc, cons])
  omega

omit [Fintype V] in
/-- Steps 2 and 3. Let `w` be the sum of the unit vectors of a path. Its square is at most `1`
(and `1` if all edges are single). If the vertices in `J` are outside the path and not joined to each
other, there are at most three edges between them and the path. -/
lemma Units.room {f : ℕ → V} {L : ℕ} (hf : NB (simp1 m) f L) (J : Finset V)
    (hJ : ∀ j ∈ J, ∀ i ≤ L, f i ≠ j) (ho : ∀ a ∈ J, ∀ b ∈ J, m a b = 0) (κ : V → ℕ)
    (hκ : ∀ j ∈ J, κ j ≤ L) : ∑ j ∈ J, m (f (κ j)) j ≤ 3 := by
  classical
  let w : ℕ → F := fun l => ∑ i ∈ Finset.range (l+1), u (f i)
  have ww : ∀ l ≤ L, ⟪w l, w l⟫ ≤ 1 := by
    intro l
    induction l with
    | zero => intro _; simp only [w, zero_add, Finset.sum_range_one, h.one, le_refl]
    | succ l ih =>
      intro hl
      have e : w (l+1) = w l + u (f (l+1)) := Finset.sum_range_succ _ _
      have h1 : ⟪w l, u (f (l+1))⟫ ≤ -(1/2) := by
        simp only [w, sum_inner]
        rw [Finset.sum_range_succ]
        have h2 : ∑ i ∈ Finset.range l, ⟪u (f i), u (f (l+1))⟫ ≤ 0 := by
          refine Finset.sum_nonpos fun i hi => h.nonpos fun q => ?_
          have := h.walk hf (by have := Finset.mem_range.mp hi; omega) hl q
          have := Finset.mem_range.mp hi
          omega
        have := h.edge (simp1_ne.mp (hf.1 l (by omega)))
        linarith
      rw [e, inner_add_left, inner_add_right, inner_add_right, h.one, real_inner_comm (w l) (u _)]
      have := ih (by omega)
      linarith
  -- the product with a vertex outside
  have wj : ∀ j ∈ J, (m (f (κ j)) j : ℝ) / 4 ≤ ⟪w L, u j⟫ ^ 2 := by
    intro j hj
    have hk := Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ j hj))
    have h1 : ⟪w L, u j⟫ ≤ ⟪u (f (κ j)), u j⟫ := by
      simp only [w, sum_inner]
      rw [← Finset.add_sum_erase _ _ hk]
      have : ∑ i ∈ (Finset.range (L+1)).erase (κ j), ⟪u (f i), u j⟫ ≤ 0 :=
        Finset.sum_nonpos fun i hi => h.nonpos (hJ j hj i (by
          have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi); omega))
      linarith
    have h2 := h.nonpos (hJ j hj _ (hκ j hj))
    rw [← h.sq (hJ j hj _ (hκ j hj))]
    nlinarith
  -- `w` is not a combination of the vectors `u_j`
  let y : F := w L - ∑ j ∈ J, ⟪w L, u j⟫ • u j
  have orth : ∀ a ∈ J, ⟪∑ j ∈ J, ⟪w L, u j⟫ • u j, u a⟫ = ⟪w L, u a⟫ := by
    intro a ha
    rw [sum_inner, Finset.sum_eq_single a]
    · rw [real_inner_smul_left, h.one, mul_one]
    · intro b hb hba
      rw [real_inner_smul_left, h.inner b a hba, ho b hb a ha]; simp
    · exact fun q => absurd ha q
  have y0 : y ≠ 0 := by
    intro hy
    have e : y = ∑ v ∈ Finset.image f (Finset.range (L+1)) ∪ J,
        ((if v ∈ Finset.image f (Finset.range (L+1)) then (1:ℝ) else 0) -
          (if v ∈ J then ⟪w L, u v⟫ else 0)) • u v := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left,
        Finset.inter_eq_right.mpr Finset.subset_union_right, Finset.sum_image]
      intro a ha b hb q
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      exact h.walk hf (by omega) (by omega) q
    rw [e] at hy
    have h1 := linearIndependent_iff'.mp h.ind _ _ hy (f 0)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp)))
    rw [ite_eq_left (Finset.mem_image_of_mem _ (by simp)),
      ite_eq_right (fun q => hJ _ q 0 (by omega) rfl)] at h1
    norm_num at h1
  have h1 : 0 < ⟪y, y⟫ := real_inner_self_pos.mpr y0
  have h2 : ⟪y, y⟫ = ⟪w L, w L⟫ - ∑ j ∈ J, ⟪w L, u j⟫ ^ 2 := by
    have e1 : ⟪w L, ∑ j ∈ J, ⟪w L, u j⟫ • u j⟫ = ∑ j ∈ J, ⟪w L, u j⟫ ^ 2 := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, _root_.sq]
    have e2 : ⟪∑ j ∈ J, ⟪w L, u j⟫ • u j, ∑ j ∈ J, ⟪w L, u j⟫ • u j⟫ =
        ∑ j ∈ J, ⟪w L, u j⟫ ^ 2 := by
      conv_lhs => rw [inner_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [real_inner_smul_right, orth j hj, _root_.sq]
    simp only [y, inner_sub_left, inner_sub_right]
    rw [e2, real_inner_comm (w L) (∑ j ∈ J, _), e1]
    ring
  have h3 := Finset.sum_le_sum wj
  rw [← Finset.sum_div] at h3
  have h4 : (∑ j ∈ J, (m (f (κ j)) j : ℝ)) < 4 := by
    have := ww L le_rfl
    linarith
  have : ∑ j ∈ J, m (f (κ j)) j < 4 := by exact_mod_cast h4
  omega

omit [Fintype V] in
/-- Step 2: there are at most three edges at a vertex. -/
lemma Units.at_vertex (x : V) (J : Finset V) (hJ : ∀ j ∈ J, m x j ≠ 0) : ∑ j ∈ J, m x j ≤ 3 :=
  h.room (f := fun _ => x) (L := 0) ⟨by simp, by simp⟩ J
    (fun j hj _ _ e => hJ j hj (by rw [← e]; exact h.diag x))
    (fun a ha b hb => h.nbrs (hJ a ha) (hJ b hb)) (fun _ => 0) (fun _ _ => le_rfl)

omit [Fintype V] in
/-- Step 3: after shrinking a path from `x = f 0` to `y = f L`, the remaining edges at `x` and at
`y` meet in one vertex. So there are at most three of them. -/
lemma Units.at_ends {f : ℕ → V} {L : ℕ} (hf : NB (simp1 m) f L) (hL : 1 ≤ L) (A B : Finset V)
    (hA : ∀ j ∈ A, m (f 0) j ≠ 0 ∧ j ≠ f 1) (hB : ∀ j ∈ B, m (f L) j ≠ 0 ∧ j ≠ f (L-1)) :
    ∑ j ∈ A, m (f 0) j + ∑ j ∈ B, m (f L) j ≤ 3 := by
  classical
  have cA : ∀ j ∈ A, NB (simp1 m) (cons j f) (L+1) := fun j hj =>
    hf.cons h.symm1 (simp1_ne.mpr (hA j hj).1) (fun _ => (hA j hj).2)
  have cB : ∀ j ∈ B, NB (simp1 m) (snoc f L j) (L+1) := fun j hj =>
    hf.snoc (simp1_ne.mpr (hB j hj).1) (fun _ => (hB j hj).2)
  have oA : ∀ j ∈ A, ∀ i ≤ L, f i ≠ j := fun j hj i hi e => by
    have := h.walk (cA j hj) (i := i+1) (j := 0) (by omega) (by omega) e
    omega
  have oB : ∀ j ∈ B, ∀ i ≤ L, f i ≠ j := fun j hj i hi e => by
    have := h.walk (cB j hj) (i := i) (j := L+1) (by omega) (by omega) (by simpa [snoc, hi] using e)
    omega
  have cAB : ∀ a ∈ A, ∀ b ∈ B, NB (simp1 m) (snoc (cons a f) (L+1) b) (L+2) := fun a ha b hb =>
    (cA a ha).snoc (simp1_ne.mpr (hB b hb).1) (fun _ => by
      obtain ⟨K, rfl⟩ : ∃ K, L = K+1 := ⟨L-1, by omega⟩
      exact (hB b hb).2)
  have ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb e => by
    have := h.walk (cAB a ha b hb) (i := 0) (j := L+2) (by omega) (by omega)
      (by simpa [snoc, cons] using e)
    omega
  have oAB : ∀ a ∈ A, ∀ b ∈ B, m a b = 0 := fun a ha b hb => by
    by_contra hab
    have h1 := (cAB a ha b hb).snoc (w := a)
      (by simpa [snoc] using simp1_ne.mpr (by rwa [h.symm]))
      (fun _ => by simpa [snoc, cons] using (oA a ha L le_rfl).symm)
    have := h.walk h1 (i := 0) (j := L+3) (by omega) (by omega) (by simp [snoc, cons])
    omega
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb => ne a ha a hb rfl
  have key := h.room hf (A ∪ B)
    (fun j hj => (Finset.mem_union.mp hj).elim (oA j) (oB j))
    (fun a ha b hb => by
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact h.nbrs (hA a ha).1 (hA b hb).1
      · exact oAB a ha b hb
      · rw [h.symm]; exact oAB b hb a ha
      · exact h.nbrs (hB a ha).1 (hB b hb).1)
    (fun j => if j ∈ A then 0 else L) (fun j _ => by split_ifs <;> omega)
  rw [Finset.sum_union dis] at key
  rw [Finset.sum_congr (g := fun j => m (f 0) j) rfl (fun j hj => by simp [hj]),
    Finset.sum_congr (s₁ := B) (g := fun j => m (f L) j) rfl (fun j hj => by
      simp [Finset.disjoint_right.mp dis hj])] at key
  exact key

omit [Fintype V] in
/-- A path from the edge between `a` and `b` to `z` that does not use this edge. -/
lemma Units.leave (a b : V) (z : V) : ∃ x x' f L, NB (simp1 m) f L ∧ f 0 = x ∧
    f L = z ∧ ((x = a ∧ x' = b) ∨ (x = b ∧ x' = a)) ∧ (1 ≤ L → x' ≠ f 1) := by
  obtain ⟨f, L, hf, h0, hL⟩ := exists_walk h.conn1 a z
  by_cases h1 : 1 ≤ L ∧ b = f 1
  · refine ⟨b, a, fun k => f (k+1), L-1, ⟨fun i hi => hf.1 (i+1) (by omega),
      fun i hi => hf.2 (i+1) (by omega)⟩, h1.2.symm, ?_, .inr ⟨rfl, rfl⟩, ?_⟩
    · change f (L-1+1) = z
      rw [Nat.sub_add_cancel h1.1, hL]
    · intro h2
      rw [← h0]; exact hf.2 0 (by omega)
  · exact ⟨a, b, f, L, hf, h0, hL, .inl ⟨rfl, rfl⟩, fun h2 e => h1 ⟨h2, e⟩⟩

omit [Fintype V] in
/-- Step 3: a triple edge is the only edge. -/
lemma Units.triple {a b : V} (hab : m a b = 3) (v : V) : v = a ∨ v = b := by
  classical
  have key : ∀ a b : V, m a b = 3 → ∀ c, m a c ≠ 0 → c = b := by
    intro a b hab c hc
    by_contra hne
    have := h.at_vertex a {b, c} (by simp [hab, hc])
    rw [Finset.sum_pair (Ne.symm hne)] at this
    omega
  induction h.conn a v with
  | refl => exact .inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | rfl
    · exact .inr (key _ _ hab _ hbc)
    · exact .inl (key _ _ (by rw [h.symm, hab]) _ hbc)

omit [Fintype V] in
/-- Step 3: beside a double edge there is no vertex with three neighbours. -/
lemma Units.double_branch {a b : V} (hab : m a b = 2) (z : V) (c : Fin 3 → V) :
    ¬ Branch (simp1 m) z c := by
  classical
  rintro ⟨hc, hz⟩
  have hz : ∀ i, m z (c i) ≠ 0 := fun i => simp1_ne.mp (hz i)
  obtain ⟨x, x', f, L, hf, rfl, hL, hx, h1⟩ := h.leave a b z
  have hxx : m (f 0) x' = 2 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hab]
    · rw [h1, h2, h.symm, hab]
  let C := Finset.univ.image c
  have cC : C.card = 3 := by rw [Finset.card_image_of_injective _ hc]; simp
  have hC : ∀ j ∈ C, m z j ≠ 0 := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    exact hz i
  have big : ∀ D ⊆ C, D.card ≤ ∑ j ∈ D, m z j := fun D hD => by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (hC j (hD hj))
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0
    rw [hL] at hxx
    have h2 := h.at_vertex z (insert x' (C.erase x')) (fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · omega
      · exact hC j (Finset.mem_of_mem_erase hj))
    rw [Finset.sum_insert (Finset.notMem_erase _ _)] at h2
    have h3 := big _ (Finset.erase_subset x' C)
    have := Finset.pred_card_le_card_erase (s := C) (a := x')
    omega
  · have h2 := h.at_ends hf h0 {x'} (C.erase (f (L-1))) (by simp [hxx, h1 h0]) (fun j hj => by
      rw [hL]; exact ⟨hC j (Finset.mem_of_mem_erase hj), Finset.ne_of_mem_erase hj⟩)
    rw [Finset.sum_singleton, hxx, hL] at h2
    have h3 := big _ (Finset.erase_subset (f (L-1)) C)
    have := Finset.pred_card_le_card_erase (s := C) (a := f (L-1))
    omega

omit [Fintype V] in
/-- Step 3: there is only one double edge. -/
lemma Units.double_unique {a b c d : V} (hab : m a b = 2) (hcd : m c d = 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  by_contra hne
  obtain ⟨x, x', f, L, hf, rfl, hL, hx, h1⟩ := h.leave a b c
  have hxx : m (f 0) x' = 2 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hab]
    · rw [h1, h2, h.symm, hab]
  have two : ∀ x y z : V, m x y = 2 → m x z = 2 → y = z := by
    intro x y z hy hz
    by_contra hyz
    have := h.at_vertex x {y, z} (by simp [hy, hz])
    rw [Finset.sum_pair hyz] at this
    omega
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0
    rw [hL] at hxx
    have := two c x' d hxx hcd
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (.inl ⟨by rw [← h1, hL], by rw [← h2, this]⟩)
    · exact hne (.inr ⟨by rw [← h2, this], by rw [← h1, hL]⟩)
  · by_cases h2 : d = f (L-1)
    · rcases Nat.lt_or_ge 1 L with h3 | h3
      · have h4 := h.at_ends (f := f) (L := L-1) ⟨fun i hi => hf.1 i (by omega),
          fun i hi => hf.2 i (by omega)⟩ (by omega) {x'} {c} (by simp [hxx, h1 h0]) (by
            have h5 := hf.2 (L-2) (by omega)
            rw [show L-2+2 = L by omega, hL] at h5
            rw [← h2, show L-1-1 = L-2 by omega]
            simp [h.symm d c, hcd, h5.symm])
        rw [Finset.sum_singleton, Finset.sum_singleton, hxx, ← h2, h.symm, hcd] at h4
        omega
      · obtain rfl : L = 1 := by omega
        rw [show 1-1 = 0 from rfl] at h2
        rw [← h2] at hxx
        have := two d x' c hxx (by rw [h.symm, hcd])
        exact h1 h0 (by rw [this, hL])
    · have h4 := h.at_ends hf h0 {x'} {d} (by simp [hxx, h1 h0]) (by simp [hL, hcd, h2])
      rw [Finset.sum_singleton, Finset.sum_singleton, hxx, hL, hcd] at h4
      omega

omit [Fintype V] in
/-- Step 4: the two sums `x = ∑ i u_i` and `y = ∑ j u'_j` for a path with one double edge. -/
lemma Units.lengths {N c : ℕ} (e : Fin N → V) (he : Function.Injective e)
    (hm : ∀ i j, m (e i) (e j) = wp N c 2 i j) (hc : c + 1 < N) : c * (N - c - 2) < 2 := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, N = c + 1 + (q + 1) := ⟨N - c - 2, by omega⟩
  -- `g k` is the vertex number `k`
  let g : ℕ → F := fun k => if hk : k < N then u (e ⟨k, hk⟩) else 0
  have g1 : ∀ k < N, ⟪g k, g k⟫ = 1 := fun k hk => by
    simp only [g, hk, dite_true, h.one]
  have g2 : ∀ k l, k < N → l < N → k ≠ l → ⟪g k, g l⟫ =
      -(1/2) * √(if k+1 = l then (if k = c then 2 else 1) else
        if l+1 = k then (if l = c then 2 else 1) else 0 : ℕ) := by
    intro k l hk hl hkl
    simp only [g, hk, hl, dite_true]
    rw [h.inner _ _ (fun q => hkl (by simpa using he q)), hm]
    rfl
  -- the squares
  have sq : ∀ (t : ℕ → ℕ) (p : ℕ), (∀ i ≤ p, t i < N) →
      (∀ i < p, ⟪g (t i), g (t (i+1))⟫ = -(1/2)) →
      (∀ i j, i + 1 < j → j ≤ p → ⟪g (t i), g (t j)⟫ = 0) →
      ⟪∑ i ∈ Finset.range (p+1), ((i:ℝ)+1) • g (t i),
        ∑ i ∈ Finset.range (p+1), ((i:ℝ)+1) • g (t i)⟫ = ((p:ℝ)+1) * (p+2) / 2 := by
    intro t p
    induction p with
    | zero => 
      intro h1 _ _
      simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, one_smul, g1 _ (h1 0 le_rfl)]
      norm_num
    | succ p ih =>
      intro h1 h2 h3
      have ih := ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
        (fun i j hij hj => h3 i j hij (by omega))
      rw [Finset.sum_range_succ (n := p+1)]
      have cross : ⟪∑ i ∈ Finset.range (p+1), ((i:ℝ)+1) • g (t i),
          (((p+1:ℕ):ℝ)+1) • g (t (p+1))⟫ = -(1/2) * (p+1) * (p+2) := by
        rw [sum_inner, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, real_inner_smul_left,
          real_inner_smul_right, h2 p (by omega)]
        · push_cast; ring
        · intro i hi
          rw [real_inner_smul_left, real_inner_smul_right,
            h3 i (p+1) (by have := Finset.mem_range.mp hi; omega) le_rfl]
          ring
      rw [inner_add_left, inner_add_right, inner_add_right, ih, cross,
        real_inner_comm (∑ i ∈ Finset.range (p+1), ((i:ℝ)+1) • g (t i)) (_ • g (t (p+1))), cross,
        real_inner_smul_left, real_inner_smul_right, g1 _ (h1 _ le_rfl)]
      push_cast; ring
  let x : F := ∑ i ∈ Finset.range (c+1), ((i:ℝ)+1) • g i
  let y : F := ∑ j ∈ Finset.range (q+1), ((j:ℝ)+1) • g (N-1-j)
  have hx : ⟪x, x⟫ = ((c:ℝ)+1) * (c+2) / 2 := by
    refine sq id c (fun i hi => by simp only [id]; omega) (fun i hi => ?_) (fun i j hij hj => ?_)
    · simp only [id]
      rw [g2 _ _ (by omega) (by omega) (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; simp
    · simp only [id]
      rw [g2 _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have hy : ⟪y, y⟫ = ((q:ℝ)+1) * (q+2) / 2 := by
    refine sq (fun j => N-1-j) q (fun i hi => by omega) (fun i hi => ?_) (fun i j hij hj => ?_)
    · rw [g2 _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]; simp
    · rw [g2 _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have hxy : ⟪x, y⟫ = -(1/2) * ((c+1) * (q+1)) * √2 := by
    simp only [x, y, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_eq_single q, Finset.sum_eq_single c]
    · rw [g2 _ _ (by omega) (by omega) (by omega), ite_eq_left (by omega), ite_eq_left rfl]
      push_cast; ring
    · intro i hi hne
      have := Finset.mem_range.mp hi
      rw [g2 _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      simp
    · simp
    · intro j hj hne
      have := Finset.mem_range.mp hj
      refine Finset.sum_eq_zero fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [g2 _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      simp
    · simp
  -- `x` and `y` are independent, so the inequality of Cauchy and Schwarz is strict
  let z : F := ⟪y, y⟫ • x - ⟪x, y⟫ • y
  have hz : z ≠ 0 := by
    intro h0
    have e0 : z = ∑ k ∈ Finset.range N, (if k < c+1 then ⟪y, y⟫ * ((k:ℝ)+1) else
        -⟪x, y⟫ * (((N-1-k:ℕ):ℝ)+1)) • g k := by
      rw [show Finset.range N = Finset.range (c+1+(q+1)) by rw [hq], Finset.sum_range_add,
        ← Finset.sum_range_reflect (n := q+1)]
      simp only [z, x, y, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [ite_eq_left (Finset.mem_range.mp hi), smul_smul]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [ite_eq_right (by omega), smul_smul, ← neg_smul, neg_mul,
          show c + 1 + (q + 1 - 1 - j) = N - 1 - j by omega, show N - 1 - (N - 1 - j) = j by omega]
    rw [e0, ← Fin.sum_univ_eq_sum_range (fun k => (if k < c+1 then ⟪y, y⟫ * ((k:ℝ)+1) else
        -⟪x, y⟫ * (((N-1-k:ℕ):ℝ)+1)) • g k)] at h0
    simp only [g, Fin.is_lt, dite_true] at h0
    have h1 := Fintype.linearIndependent_iff.mp (h.ind.comp e he) _ h0 ⟨0, by omega⟩
    simp only [Nat.zero_lt_succ, ite_true, Nat.cast_zero, zero_add, mul_one] at h1
    rw [hy] at h1
    have : (0:ℝ) < ((q:ℝ)+1) * (q+2) / 2 := by positivity
    linarith
  have h1 : 0 < ⟪z, z⟫ := real_inner_self_pos.mpr hz
  have h2 : ⟪z, z⟫ = ⟪y, y⟫ * (⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ ^ 2) := by
    simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y]
    ring
  have h3 : 0 < ⟪y, y⟫ := by rw [hy]; positivity
  rw [h2] at h1
  have h4 := (mul_pos_iff_of_pos_left h3).mp h1
  rw [hx, hy, hxy] at h4
  have h5 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  have h6 : (0:ℝ) < ((c:ℝ)+1) * (q+1) := by positivity
  have h7 : 0 < ((c:ℝ)+1) * (q+1) / 4 * ((c+2) * (q+2) - 2 * ((c+1) * (q+1))) := by
    calc 0 < _ := h4
      _ = _ := by linear_combination -(1/4) * (((c:ℝ)+1) * (q+1)) ^ 2 * h5
  have h8 := (mul_pos_iff_of_pos_left (by positivity)).mp h7
  have h9 : (c:ℝ) * q < 2 := by nlinarith
  rw [show N - c - 2 = q by omega]
  exact_mod_cast h9

/-- Steps 1 to 5: the possible numbers of edges. -/
theorem Units.cases [Nonempty V] (h3 : ∀ i j, m i j ≤ 3) :
    (∃ g : Dyn, IsIso g.m m) ∨ IsIso (wp 2 0 3) m ∨
    ∃ N c, c + 1 < N ∧ (c = 0 ∨ c + 2 = N ∨ (c = 1 ∧ N = 4)) ∧ IsIso (wp N c 2) m := by
  classical
  by_cases t : ∃ a b, m a b = 3
  · -- a triple edge
    obtain ⟨a, b, hab⟩ := t
    have hne : a ≠ b := by rintro rfl; rw [h.diag] at hab; omega
    refine .inr (.inl ⟨Equiv.ofBijective ![a, b] ⟨?_, ?_⟩, ?_⟩)
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hne, hne.symm]
    · intro v
      rcases h.triple hab v with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro i j
      have hba : m b a = 3 := by rw [h.symm, hab]
      change m (![a, b] i) (![a, b] j) = _
      fin_cases i <;> fin_cases j <;> simp [wp, h.diag, hab, hba]
  by_cases d : ∃ a b, m a b = 2
  · -- a double edge
    obtain ⟨a, b, hab⟩ := d
    obtain ⟨n, e, he⟩ := isPath h.symm1 h.diag1 h.no_cycle h.conn1
      (fun x c => h.double_branch hab x c)
    have key : ∃ c, c + 1 < n + 1 ∧ ∀ i j, m (e i) (e j) = wp (n+1) c 2 i j := by
      have h1 : ∀ i j, simp1 m (e i) (e j) = path (n+1) i j := he
      -- an adjacent pair with two edges, in the order of the path
      have h2 : ∃ i j : Fin (n+1), i.val + 1 = j.val ∧ m (e i) (e j) = 2 := by
        have h3 := h1 (e.symm a) (e.symm b)
        simp only [Equiv.apply_symm_apply, simp1, hab, path] at h3
        split_ifs at h3 with h4
        swap
        · simp at h3
        rcases h4 with h4 | h4
        · exact ⟨_, _, h4, by simpa using hab⟩
        · exact ⟨_, _, h4, by simpa using (h.symm b a).trans hab⟩
      obtain ⟨i, j, hij, hm⟩ := h2
      refine ⟨i.val, by omega, fun k l => ?_⟩
      have h3' := h1 k l
      have h4 := h3 (e k) (e l)
      have h5 : m (e k) (e l) ≠ 3 := fun q => t ⟨_, _, q⟩
      have h6 : m (e k) (e l) = 2 → (i = k ∧ j = l) ∨ (i = l ∧ j = k) := fun q => by
        simpa using h.double_unique hm q
      have h7 : (i = k ∧ j = l) ∨ (i = l ∧ j = k) → m (e k) (e l) = 2 := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hm
        · rw [h.symm]; exact hm
      simp only [Fin.ext_iff] at h6 h7
      unfold simp1 path at h3'
      unfold wp
      split_ifs at h3' ⊢ <;> omega
    obtain ⟨c, hc, hm⟩ := key
    have h1 := h.lengths e e.injective hm hc
    refine .inr (.inr ⟨n+1, c, hc, ?_, e, hm⟩)
    by_contra hcon
    push Not at hcon
    obtain ⟨c0, c1, c2⟩ := hcon
    have h2 : 1 ≤ n + 1 - c - 2 := by omega
    rcases Nat.lt_or_ge c 2 with h4 | h4
    · obtain rfl : c = 1 := by omega
      have := c2 rfl
      omega
    · nlinarith
  · -- single edges only
    have h1 : ∀ i j, m i j ≤ 1 := fun i j => by
      have := h3 i j
      have : m i j ≠ 3 := fun q => t ⟨_, _, q⟩
      have : m i j ≠ 2 := fun q => d ⟨_, _, q⟩
      omega
    rcases dichotomy h.symm h.diag h.conn with ⟨g, hg⟩ | hg
    · exfalso
      refine h.no_ext g (fun i j => ?_) hg
      obtain ⟨e, -, he⟩ := hg
      exact (he i j).trans (h1 _ _)
    · exact .inl hg

end Arche.Lessons.RootSystems.ClassificationGraph
