import Arche.Lessons.Heights.Loops
import Arche.Lessons.First.L1Dimension.Exchange
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# How many round trips must be tested?

The proof of `comb.heights.tree`. Heights that are right on a spanning tree are subtracted, and only
the edges outside the tree still say something. Fewer closed walks than there are such edges give
fewer homogeneous equations with integer coefficients than unknowns.
-/

namespace Arche.Lessons.Heights.Tree

open Arche.Lessons.Heights.Basic SimpleGraph

variable {V : Type*} {G T : SimpleGraph V} {A : Type*} [AddCommGroup A] {r : ℕ} {x y : Fin r → V}

/-- `x₁y₁, …, x_ry_r` are the edges of `G` outside `T`, each named once and in one direction. -/
structure Numbered (G T : SimpleGraph V) (x y : Fin r → V) : Prop where
  adj : ∀ i, G.Adj (x i) (y i)
  outside : ∀ i, ¬ T.Adj (x i) (y i)
  all : ∀ u v, G.Adj u v → ¬ T.Adj u v → ∃ i, s(u, v) = s(x i, y i)
  once : ∀ i j, s(x i, y i) = s(x j, y j) → i = j

/-- The closed walk `C_i`: along the edge from `x_i` to `y_i`, and back along the path in `T`. -/
noncomputable def trip (le : T ≤ G) (hT : T.IsTree) (num : Numbered G T x y) (i : Fin r) :
    G.Walk (x i) (x i) :=
  .cons (num.adj i) ((hT.existsUnique_path (y i) (x i)).choose.mapLe le)

/-- The way back in `trip` is a path in the tree. -/
lemma way_back (hT : T.IsTree) (u v : V) : (hT.existsUnique_path u v).choose.IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

/-- The edges outside a spanning tree can be numbered, and there are `m - n + 1` of them. -/
theorem numbering [Finite V] (le : T ≤ G) (hT : T.IsTree) :
    ∃ x y : Fin (Nat.card G.edgeSet + 1 - Nat.card V) → V, Numbered G T x y := by
  have fin : (G.edgeSet \ T.edgeSet).Finite := Set.toFinite _
  have sub : T.edgeSet ⊆ G.edgeSet := edgeSet_mono le
  have c : (G.edgeSet \ T.edgeSet).ncard = Nat.card G.edgeSet + 1 - Nat.card V := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)
    have h2 := hT.ncard_edgeSet_add_one
    rw [Nat.card_coe_set_eq]
    omega
  have e : Fin (Nat.card G.edgeSet + 1 - Nat.card V) ≃ ↥(G.edgeSet \ T.edgeSet) :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, c])).symm
  have s : ∀ i, s((e i).1.out.1, (e i).1.out.2) = (e i).1 := fun i => Quot.out_eq _
  refine ⟨fun i => (e i).1.out.1, fun i => (e i).1.out.2, ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩⟩
  · rw [← mem_edgeSet, s]; exact (e i).2.1
  · rw [← mem_edgeSet, s]; exact (e i).2.2
  · intro u v h h'
    refine ⟨e.symm ⟨s(u, v), h, h'⟩, ?_⟩
    rw [s, Equiv.apply_symm_apply]
  · intro i j h
    simp only [s] at h
    exact e.injective (Subtype.ext h)

/-- Any numbering of the edges outside a spanning tree has `m - n + 1` members. -/
theorem count [Finite V] (le : T ≤ G) (hT : T.IsTree) (num : Numbered G T x y) :
    r + Nat.card V = Nat.card G.edgeSet + 1 := by
  have sub : T.edgeSet ⊆ G.edgeSet := edgeSet_mono le
  have c : (G.edgeSet \ T.edgeSet).ncard = r := by
    have : G.edgeSet \ T.edgeSet = Set.range fun i => s(x i, y i) := by
      ext z
      induction z with
      | _ u v =>
        constructor
        · rintro ⟨h, h'⟩
          obtain ⟨i, hi⟩ := num.all u v h h'
          exact ⟨i, hi.symm⟩
        · rintro ⟨i, hi⟩
          rw [← hi]
          exact ⟨num.adj i, num.outside i⟩
    rw [this, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective fun i j h => num.once i j h, Nat.card_fin]
  have h1 := Set.ncard_sdiff_add_ncard_of_subset sub (Set.toFinite _)
  have h2 := hT.ncard_edgeSet_add_one
  rw [Nat.card_coe_set_eq]
  omega

/-- Step 1: there are heights that are right on the tree, since it has no cycle. -/
lemma step1 {d : V → V → A} (le : T ≤ G) (hT : T.IsTree) (hd : IsDiff G d) :
    ∃ h : V → A, ∀ u v, T.Adj u v → d u v = h v - h u :=
  (Loops.fromHeights_iff_cycles fun u v e => hd u v (le e)).2
    fun _ p hp => (hT.isAcyclic p hp).elim

/-- A walk in the tree has the sum `0` if the differences are `0` on the tree. -/
lemma sum_in_tree {d : V → V → A} (le : T ≤ G) (h0 : ∀ u v, T.Adj u v → d u v = 0) {u v : V}
    (p : T.Walk u v) : sum d (p.mapLe le) = 0 := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have := h0 _ _ e
    simp only [Walk.mapLe, Walk.map_cons, sum_cons] at ih ⊢
    rw [ih, add_zero]
    exact this

/-- For differences that are `0` on the tree, the sum along `C_i` is the value at `x_iy_i`. -/
lemma sum_trip {d : V → V → A} (le : T ≤ G) (hT : T.IsTree) (num : Numbered G T x y)
    (h0 : ∀ u v, T.Adj u v → d u v = 0) (i : Fin r) :
    sum d (trip le hT num i) = d (x i) (y i) := by
  rw [trip, sum_cons, sum_in_tree le h0, add_zero]

/-- Step 2: `d` comes from heights if and only if the sums along `C₁, …, C_r` are `0`. -/
lemma step2 {d : V → V → A} (le : T ≤ G) (hT : T.IsTree) (num : Numbered G T x y)
    (hd : IsDiff G d) : FromHeights G d ↔ ∀ i, sum d (trip le hT num i) = 0 := by
  constructor
  · rintro ⟨h, hh⟩ i
    rw [sum_of_heights hh, sub_self]
  · intro H
    obtain ⟨h, hh⟩ := step1 le hT hd
    let d' : V → V → A := fun u v => d u v - (h v - h u)
    have h0 : ∀ u v, T.Adj u v → d' u v = 0 := fun u v e => sub_eq_zero.2 (hh u v e)
    have hd' : IsDiff G d' := by
      intro u v e
      simp only [d', hd u v e]
      abel
    have same : ∀ i, sum d' (trip le hT num i) = 0 := by
      intro i
      rw [sum_sub, H i, sum_of_heights (h := h) fun _ _ _ => rfl, sub_self, sub_zero]
    have zero : ∀ i, d' (x i) (y i) = 0 := fun i => by rw [← sum_trip le hT num h0, same]
    refine ⟨h, fun u v e => ?_⟩
    suffices d' u v = 0 from sub_eq_zero.1 this
    by_cases t : T.Adj u v
    · exact h0 u v t
    · obtain ⟨i, hi⟩ := num.all u v e t
      rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact zero i
      · rw [hd' _ _ (num.adj i), zero, neg_zero]

open Classical in
/-- `1` for the step from `x_i` to `y_i`, `-1` for the step from `y_i` to `x_i`, `0` otherwise. -/
noncomputable def step (x y : Fin r → V) (i : Fin r) (u v : V) : ℤ :=
  if u = x i ∧ v = y i then 1 else if u = y i ∧ v = x i then -1 else 0

open Classical in
/-- `N_i`: how often a walk goes from `x_i` to `y_i` along this edge, minus how often it goes from
`y_i` to `x_i`. -/
noncomputable def times (x y : Fin r → V) (i : Fin r) {u v : V} (W : G.Walk u v) : ℤ :=
  (W.darts.countP fun e => e.fst = x i ∧ e.snd = y i : ℕ) -
    (W.darts.countP fun e => e.fst = y i ∧ e.snd = x i : ℕ)

lemma step_self (num : Numbered G T x y) (i j : Fin r) :
    step x y j (x i) (y i) = if j = i then 1 else 0 := by
  unfold step
  by_cases h : j = i
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right, ite_eq_right]
    · rintro ⟨h1, h2⟩
      exact h (num.once j i (by rw [h1, h2, Sym2.eq_swap]))
    · rintro ⟨h1, h2⟩
      exact h (num.once j i (by rw [h1, h2]))

lemma step_tree (num : Numbered G T x y) {u v : V} (e : T.Adj u v) (j : Fin r) :
    step x y j u v = 0 := by
  unfold step
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨rfl, rfl⟩; exact num.outside j e.symm
  · rintro ⟨rfl, rfl⟩; exact num.outside j e

lemma step_swap (num : Numbered G T x y) (j : Fin r) (u v : V) :
    step x y j v u = -step x y j u v := by
  have := (num.adj j).ne
  unfold step
  split_ifs <;> simp_all

/-- Differences that are `0` on the tree are given by their values at `x_iy_i`. -/
lemma value {d : V → V → A} (num : Numbered G T x y) (hd : IsDiff G d)
    (h0 : ∀ u v, T.Adj u v → d u v = 0) {u v : V} (e : G.Adj u v) :
    d u v = ∑ i, step x y i u v • d (x i) (y i) := by
  by_cases t : T.Adj u v
  · simp [h0 u v t, step_tree num t]
  · obtain ⟨i, hi⟩ := num.all u v e t
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [step_self num]
    · simp [step_swap num _ (x i) (y i), step_self num, hd _ _ (num.adj i)]

/-- Step 4: what a walk sees of differences that are `0` on the tree. -/
lemma step4 {d : V → V → A} (num : Numbered G T x y) (hd : IsDiff G d)
    (h0 : ∀ u v, T.Adj u v → d u v = 0) {u v : V} (W : G.Walk u v) :
    sum d W = ∑ i, times x y i W • d (x i) (y i) := by
  induction W with
  | nil => simp [times]
  | @cons u v z e W ih =>
    rw [sum_cons, ih, value num hd h0 e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    have := (num.adj i).ne
    simp only [times, step, Walk.darts_cons, List.countP_cons, decide_eq_true_eq]
    split_ifs <;> first | omega | simp_all

/-- The differences that are `0` on the tree and `c_i` from `x_i` to `y_i`. -/
noncomputable def put (x y : Fin r → V) (c : Fin r → A) (u v : V) : A :=
  ∑ i, step x y i u v • c i

lemma put_isDiff (num : Numbered G T x y) (c : Fin r → A) : IsDiff G (put x y c) := by
  intro u v _
  simp [put, step_swap num _ u v]

lemma put_tree (num : Numbered G T x y) (c : Fin r → A) (u v : V) (e : T.Adj u v) :
    put x y c u v = 0 := by simp [put, step_tree num e]

lemma put_self (num : Numbered G T x y) (c : Fin r → A) (i : Fin r) :
    put x y c (x i) (y i) = c i := by simp [put, step_self num]

/-- Fewer homogeneous equations with integer coefficients than unknowns have a solution in any
abelian group `A ≠ {0}` that is not zero. -/
lemma equations [Nontrivial A] {k : ℕ} (hk : k < r) (N : Fin k → Fin r → ℤ) :
    ∃ c : Fin r → A, c ≠ 0 ∧ ∀ j, ∑ i, N j i • c i = 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  by_cases tors : ∀ z : ℤ, z ≠ 0 → z • a ≠ 0
  · -- no multiple of `a` is `0`: rational numbers and a common denominator
    obtain ⟨q, hq, sol⟩ := First.L1Dimension.Exchange.nonzero_solution (K := ℚ) k r hk
      fun j i => (N j i : ℚ)
    obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose z hz using hm
    have hz' : ∀ i, (z i : ℚ) = (m : ℤ) * q i := fun i => by simpa using hz i
    have hm0 : ((m : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero m
    refine ⟨fun i => z i • a, fun h => hq ?_, fun j => ?_⟩
    · funext i
      have : z i = 0 := by
        by_contra hne
        exact tors _ hne (congr_fun h i)
      have t := hz' i
      rw [this, Int.cast_zero, eq_comm, mul_eq_zero] at t
      exact t.resolve_left hm0
    · have : ∑ i, N j i * z i = 0 := by
        have t : (∑ i, (N j i : ℚ) * z i) = 0 := by
          simp only [hz', mul_left_comm _ ((m : ℤ) : ℚ), ← Finset.mul_sum, sol j, mul_zero]
        exact_mod_cast t
      simp only [smul_smul, ← Finset.sum_smul, this, zero_smul]
  · -- some multiple of `a` is `0`: a multiple `b` of prime order, and the field with `p` elements
    push Not at tors
    obtain ⟨z, z0, hz⟩ := tors
    have fin : 0 < addOrderOf a :=
      addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨z, z0, hz⟩)
    have ne1 : addOrderOf a ≠ 1 := fun h => ha (AddMonoid.addOrderOf_eq_one_iff.1 h)
    obtain ⟨p, hp, n, hn⟩ := Nat.exists_prime_and_dvd ne1
    have : Fact p.Prime := ⟨hp⟩
    have hb : n • a ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; omega))
        (addOrderOf_dvd_of_nsmul_eq_zero h)
      have := hp.two_le
      nlinarith
    have pb : (p : ℤ) • (n • a) = 0 := by
      rw [natCast_zsmul, smul_smul, ← hn, addOrderOf_nsmul_eq_zero]
    have ob : addOrderOf (n • a) = p :=
      addOrderOf_eq_prime (by rw [← natCast_zsmul]; exact pb) hb
    have mul0 : ∀ z : ℤ, z • (n • a) = 0 ↔ (z : ZMod p) = 0 := by
      intro z
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero, ob, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨q, hq, sol⟩ := First.L1Dimension.Exchange.nonzero_solution (K := ZMod p) k r hk
      fun j i => (N j i : ZMod p)
    refine ⟨fun i => ((q i).val : ℤ) • (n • a), fun h => hq ?_, fun j => ?_⟩
    · funext i
      have t := (mul0 _).1 (congr_fun h i)
      simpa using t
    · have t := (mul0 (∑ i, N j i * ((q i).val : ℤ))).2 (by simpa using sol j)
      rw [Finset.sum_smul] at t
      simpa only [smul_smul] using t

/-- Step 5: fewer than `r` closed walks do not decide. -/
lemma step5 [Nontrivial A] (le : T ≤ G) (hT : T.IsTree) (num : Numbered G T x y) {k : ℕ}
    (hk : k < r) (o : Fin k → V) (W : ∀ j, G.Walk (o j) (o j)) :
    ∃ d : V → V → A, IsDiff G d ∧ (∀ j, sum d (W j) = 0) ∧ ¬ FromHeights G d := by
  obtain ⟨c, hc, sol⟩ := equations (A := A) hk fun j i => times x y i (W j)
  refine ⟨put x y c, put_isDiff num c, fun j => ?_, fun h => hc ?_⟩
  · rw [step4 num (put_isDiff num c) (put_tree num c)]
    simpa only [put_self num] using sol j
  · funext i
    have := (step2 le hT num (put_isDiff num c)).1 h i
    rwa [sum_trip le hT num (put_tree num c), put_self num] at this

/-- `comb.heights.tree.proof`: the number of the edges outside a spanning tree, and (a), (b), (c).
That `G` is connected follows from its spanning tree. -/
theorem tree [Finite V] (G T : SimpleGraph V) (le : T ≤ G) (hT : T.IsTree) {r : ℕ}
    (x y : Fin r → V) (num : Numbered G T x y) (A : Type*) [AddCommGroup A] :
    r + Nat.card V = Nat.card G.edgeSet + 1 ∧
    (∀ d : V → V → A, IsDiff G d →
      (FromHeights G d ↔ ∀ i, sum d (trip le hT num i) = 0)) ∧
    ((∀ c : Fin r → A, ∃ d : V → V → A, IsDiff G d ∧ ∀ i, sum d (trip le hT num i) = c i) ∧
      (∀ d d' : V → V → A, IsDiff G d → IsDiff G d' →
        (∀ i, sum d (trip le hT num i) = sum d' (trip le hT num i)) →
        FromHeights G fun u v => d' u v - d u v)) ∧
    (Nontrivial A → ∀ k < r, ∀ (o : Fin k → V) (W : ∀ j, G.Walk (o j) (o j)),
      ∃ d : V → V → A, IsDiff G d ∧ (∀ j, sum d (W j) = 0) ∧ ¬ FromHeights G d) := by
  refine ⟨count le hT num, fun d hd => step2 le hT num hd, ⟨fun c => ?_, ?_⟩, ?_⟩
  · refine ⟨put x y c, put_isDiff num c, fun i => ?_⟩
    rw [sum_trip le hT num (put_tree num c), put_self num]
  · intro d d' hd hd' H
    refine (step2 le hT num ?_).2 fun i => by rw [sum_sub, H i, sub_self]
    intro u v e
    simp only [hd u v e, hd' u v e]
    abel
  · intro _ k hk o W
    exact step5 le hT num hk o W

/-- `comb.heights.tree` (c) for a connected graph, without a chosen tree: if `k < m - n + 1`, then
`k` closed walks do not decide. -/
theorem fewer [Finite V] (G : SimpleGraph V) (hG : G.Connected) (A : Type*) [AddCommGroup A]
    [Nontrivial A] {k : ℕ} (hk : k + Nat.card V < Nat.card G.edgeSet + 1) (o : Fin k → V)
    (W : ∀ j, G.Walk (o j) (o j)) :
    ∃ d : V → V → A, IsDiff G d ∧ (∀ j, sum d (W j) = 0) ∧ ¬ FromHeights G d := by
  obtain ⟨T, le, hT⟩ := hG.exists_isTree_le
  obtain ⟨x, y, num⟩ := numbering le hT
  exact step5 le hT num (by omega) o W

end Arche.Lessons.Heights.Tree
