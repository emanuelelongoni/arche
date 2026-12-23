import Mathlib
import Arche.Lessons.Percolation.Strands

/-! Crossing a rectangle: in each configuration either an open path crosses it from left to right, or
a path of closed dual edges from the bottom to the top. The probabilities follow in `Crossing`. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Parity
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Crossings Arche.Lessons.Percolation.Strands
open Arche.Lessons.Percolation.Symmetry Arche.Lessons.Percolation.Rectangle

variable {n : ℕ} {ω : grid.edgeSet → Bool}

/-! ### Step 1: at least one -/

/-- If `q` uses only edges with both ends in `B` or none, the sum of the degrees in `B` is even. -/
lemma sum_degree (B : Finset Pt) {q : Name → ZMod 2}
    (h : ∀ m, q m ≠ 0 → ((ends m).1 ∈ B ↔ (ends m).2 ∈ B)) : ∑ c ∈ B, degree q c = 0 := by
  have shift : ∀ (t : Bool) (e : Pt), (∀ c, (ends (t, c)).1 = c ∧ (ends (t, c)).2 = c + e) →
      ∑ c ∈ B, q (t, c - e) = ∑ c ∈ B, q (t, c) := by
    intro t e he
    refine Finset.sum_bij_ne_zero (fun c _ _ => c - e) (fun c hc hq => ?_)
      (fun c _ _ d _ _ x => sub_left_injective x) (fun c hc hq => ?_) fun _ _ _ => rfl
    · have := h _ hq
      rw [(he _).1, (he _).2, sub_add_cancel] at this
      exact this.mpr hc
    · have := h _ hq
      rw [(he _).1, (he _).2] at this
      exact ⟨c + e, this.mp hc, by rwa [add_sub_cancel_right], add_sub_cancel_right _ _⟩
  have h1 := shift false (1, 0) fun c => ⟨rfl, by ext <;> simp [ends]⟩
  have h2 := shift true (0, 1) fun c => ⟨rfl, by ext <;> simp [ends]⟩
  have e : ∀ c : Pt, degree q c = q (false, c) + q (false, c - (1, 0)) + (q (true, c) +
      q (true, c - (0, 1))) := fun c => by
    have e1 : c - (1, 0) = (c.1 - 1, c.2) := by ext <;> simp
    have e2 : c - (0, 1) = (c.1, c.2 - 1) := by ext <;> simp
    rw [e1, e2, degree]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [h1, h2, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- The set `C` of the vertices of `R` that can be reached from the left side by open edges. -/
def left (n : ℕ) (ω : grid.edgeSet → Bool) : Set Pt :=
  {v | ∃ u : Pt, u.1 = 0 ∧ PathIn (openGraph ω) (rect n) u v}

/-- `1` on `C`, and `0` elsewhere. -/
def g (n : ℕ) (ω : grid.edgeSet → Bool) (v : Pt) : ZMod 2 := if v ∈ left n ω then 1 else 0

/-- The set `F` of the dual edges that cross edges of `R` between `C` and its complement: `1` for its
edges, and `0` for the others. -/
def border (n : ℕ) (ω : grid.edgeSet → Bool) (m : Name) : ZMod 2 :=
  if (ends (crossName.symm m)).1 ∈ rect n ∧ (ends (crossName.symm m)).2 ∈ rect n then
    g n ω (ends (crossName.symm m)).1 + g n ω (ends (crossName.symm m)).2 else 0

lemma border_cross (m : Name) (h1 : (ends m).1 ∈ rect n) (h2 : (ends m).2 ∈ rect n) :
    border n ω (crossName m) = g n ω (ends m).1 + g n ω (ends m).2 := by
  simp [border, h1, h2]

/-- The edges of `F` are closed. -/
lemma border_closed {m : Name} (h : border n ω (crossName m) ≠ 0) :
    ω (edge m) = false ∧ (ends m).1 ∈ rect n ∧ (ends m).2 ∈ rect n ∧
      g n ω (ends m).1 ≠ g n ω (ends m).2 := by
  have h12 : (ends m).1 ∈ rect n ∧ (ends m).2 ∈ rect n := by
    by_contra c; exact h (by simp only [border, Equiv.symm_apply_apply, c, ite_false])
  rw [border_cross m h12.1 h12.2] at h
  have ne : g n ω (ends m).1 ≠ g n ω (ends m).2 := fun e => h (by
    rw [e, CharTwo.add_self_eq_zero])
  refine ⟨?_, h12.1, h12.2, ne⟩
  by_contra o
  have a := adj_ends_open (by simpa using o)
  refine ne (if_congr ⟨?_, ?_⟩ rfl rfl)
  · rintro ⟨u, hu, p⟩; exact ⟨u, hu, p.tail a h12.2⟩
  · rintro ⟨u, hu, p⟩; exact ⟨u, hu, p.tail a.symm h12.1⟩

/-- Step 1. If there is no open path from left to right, there is a closed dual path from the bottom
to the top. -/
theorem at_least_one (h : ¬ Crosses n ω) : CrossesDual n ω := by
  by_contra no
  have hL : ∀ y : ℤ, 0 ≤ y → y ≤ n → g n ω (0, y) = 1 := fun y h1 h2 =>
    ite_eq_left ⟨(0, y), rfl, .refl ⟨le_rfl, by simp only; omega, h1, h2⟩⟩
  have hR : ∀ y : ℤ, g n ω (n + 1, y) = 0 := fun y =>
    ite_eq_right fun ⟨u, hu, p⟩ => h ⟨u, _, hu, rfl, p⟩
  -- the edges of `F` lie in `R*`
  have lie : ∀ m, border n ω m ≠ 0 → (ends m).1 ∈ rectDual n ∧ (ends m).2 ∈ rectDual n ∧
      (openGraph (dualState ω)).Adj (ends m).1 (ends m).2 := by
    intro m hm
    obtain ⟨m, rfl⟩ := crossName.surjective m
    obtain ⟨o, h1, h2, ne⟩ := border_closed hm
    refine ⟨?_, ?_, adj_ends_open (by rw [← cross_edge, dualState_cross, o]; rfl)⟩ <;>
    · obtain ⟨_ | _, x, y⟩ := m <;> obtain ⟨a1, a2, a3, a4⟩ := h1 <;> obtain ⟨b1, b2, b3, b4⟩ := h2 <;>
        simp only [ends] at a1 a2 a3 a4 b1 b2 b3 b4 ne
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [crossName, ends, Equiv.coe_fn_mk] <;> omega
      · have x0 : x ≠ 0 := by
          rintro rfl
          rw [hL _ a3 a4, hL _ b3 b4] at ne; exact ne rfl
        have x1 : x ≠ n + 1 := by
          rintro rfl
          rw [hR, hR] at ne; exact ne rfl
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [crossName, ends, Equiv.coe_fn_mk] <;> omega
  -- the part that is connected with the lowest row of `R*`
  let B : Set Pt := {c | ∃ a : Pt, a.2 = -1 ∧ PathIn (openGraph (dualState ω)) (rectDual n) a c}
  have sub : B ⊆ rectDual n := fun c ⟨a, _, w, _, hw⟩ => hw c w.end_mem_support
  have fin : B.Finite := by
    refine (((Set.finite_Icc (0 : ℤ) n).prod (Set.finite_Icc (-1 : ℤ) n))).subset fun c hc => ?_
    obtain ⟨h1, h2, h3, h4⟩ := sub hc
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  have even := sum_degree fin.toFinset (q := border n ω) fun m hm => by
    obtain ⟨h1, h2, a⟩ := lie m hm
    rw [Finite.mem_toFinset, Finite.mem_toFinset]
    exact ⟨fun ⟨u, hu, p⟩ => ⟨u, hu, p.tail a h2⟩, fun ⟨u, hu, p⟩ => ⟨u, hu, p.tail a.symm h1⟩⟩
  -- the value of `F` in terms of `C`
  have row : ∀ x y : ℤ, 0 ≤ x → x ≤ n → 0 ≤ y → y ≤ n →
      border n ω (true, x, y - 1) = g n ω (x, y) + g n ω (x + 1, y) := fun x y h1 h2 h3 h4 =>
    border_cross (false, x, y) ⟨h1, by simp only [ends]; omega, h3, h4⟩
      ⟨by simp only [ends]; omega, by simp only [ends]; omega, h3, h4⟩
  have column : ∀ x y : ℤ, 0 ≤ x → x ≤ n + 1 → 0 ≤ y → y + 1 ≤ n →
      border n ω (false, x - 1, y) = g n ω (x, y) + g n ω (x, y + 1) := fun x y h1 h2 h3 h4 =>
    border_cross (true, x, y) ⟨h1, h2, h3, by simp only [ends]; omega⟩
      ⟨h1, h2, by simp only [ends]; omega, h4⟩
  have outside : ∀ m : Name, (ends (crossName.symm m)).1 ∉ rect n → border n ω m = 0 := fun m hm =>
    ite_eq_right fun a => hm a.1
  -- each inner vertex of `R*` lies on an even number of edges of `F`
  have inner : ∀ c ∈ B, c.2 ≠ -1 → degree (border n ω) c = 0 := by
    rintro ⟨x, y⟩ hc y0
    obtain ⟨h1, h2, h3, h4⟩ := sub hc
    simp only at h1 h2 h3 h4 y0
    have y1 : y ≠ n := by
      rintro rfl
      obtain ⟨a, ha, p⟩ := hc
      exact no ⟨a, _, ha, rfl, p⟩
    have e1 := column (x + 1) y (by omega) (by omega) (by omega) (by omega)
    have e2 := column x y (by omega) (by omega) (by omega) (by omega)
    have e3 := row x (y + 1) (by omega) (by omega) (by omega) (by omega)
    have e4 := row x y (by omega) (by omega) (by omega) (by omega)
    rw [add_sub_cancel_right] at e1 e3
    simp only [degree, e1, e2, e3, e4]
    generalize g n ω (x + 1, y) = a; generalize g n ω (x + 1, y + 1) = b
    generalize g n ω (x, y) = c; generalize g n ω (x, y + 1) = d
    revert a b c d; decide
  -- in the lowest row the number of edges is odd
  have low : ∀ x : ℤ, degree (border n ω) (x, -1) = border n ω (true, x, -1) := fun x => by
    have a : ∀ x, border n ω (false, x, -1) = 0 := fun x => outside _ fun h => by
      have := h.2.2.1
      simp [crossName, ends] at this
    have b : border n ω (true, x, -1 - 1) = 0 := outside _ fun h => by
      have := h.2.2.1
      simp [crossName, ends] at this
    simp only [degree, a, b, zero_add, add_zero]
  have eq : ∑ c ∈ fin.toFinset, degree (border n ω) c =
      ∑ x ∈ Finset.Ico (0 : ℤ) (n + 1), border n ω (true, x, 0 - 1) := by
    symm
    have inj : Function.Injective fun x : ℤ => ((x, -1) : Pt) := fun x y h => (Prod.mk.inj h).1
    rw [← Finset.sum_image (f := fun c : Pt => border n ω (true, c.1, 0 - 1)) (g := fun x : ℤ => (x, -1))
      fun x _ y _ h => inj h]
    refine (Finset.sum_congr rfl fun c hc => ?_).trans (Finset.sum_subset (fun c hc => ?_)
      fun c hc hc' => ?_)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
      exact (low x).symm
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      have := Finset.mem_Ico.mp hx
      refine fin.mem_toFinset.mpr ⟨(x, -1), rfl, .refl ⟨this.1, ?_, le_rfl, ?_⟩⟩ <;> simp only <;> omega
    · refine inner c (fin.mem_toFinset.mp hc) fun e => hc' ?_
      obtain ⟨h1, h2, -, -⟩ := sub (fin.mem_toFinset.mp hc)
      exact Finset.mem_image.mpr ⟨c.1, Finset.mem_Ico.mpr ⟨h1, by omega⟩, by rw [← e]⟩
  have odd : ∀ k : ℕ, k ≤ n + 1 → ∑ x ∈ Finset.Ico (0 : ℤ) k, border n ω (true, x, 0 - 1) =
      g n ω (0, 0) + g n ω (k, 0) := by
    intro k
    induction k with
    | zero => intro _; simp [CharTwo.add_self_eq_zero]
    | succ k ih =>
      intro hk
      have e : Finset.Ico (0 : ℤ) (k + 1 : ℕ) = insert (k : ℤ) (Finset.Ico (0 : ℤ) k) := by
        ext; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [e, Finset.sum_insert (by simp), ih (by omega),
        row k 0 (by omega) (by omega) le_rfl (by omega), Nat.cast_succ]
      generalize g n ω (k, 0) = a; generalize g n ω (k + 1, 0) = b; generalize g n ω (0, 0) = c
      revert a b c; decide
  have := odd (n + 1) le_rfl
  rw [Nat.cast_succ, ← eq, even, hL 0 le_rfl (by omega), hR] at this
  exact absurd this (by decide)

/-! ### Step 2: not both -/

/-- Step 2. `h v` is the parity of the number of the edges of `Q` that cross the row of `v` to the left
of `v`. -/
theorem not_both (h1 : Crosses n ω) (h2 : CrossesDual n ω) : False := by
  obtain ⟨u, v, hu, hv, P⟩ := h1
  obtain ⟨a, b, ha, hb, w, -, hw⟩ := h2
  let Q := uses (w.mapLe (openGraph_le _))
  -- the edges of `Q` lie in `R*` and cross closed edges
  have lie : ∀ m, Q m ≠ 0 → (ends m).1 ∈ rectDual n ∧ (ends m).2 ∈ rectDual n ∧
      dualState ω (edge m) = true := by
    intro m hm
    have := mem_of_uses hm
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges, edge_val] at this
    exact ⟨hw _ (w.fst_mem_support_of_mem_edges this), hw _ (w.snd_mem_support_of_mem_edges this),
      (w.adj_of_mem_edges this).2⟩
  have zero : ∀ m, ((ends m).1 ∉ rectDual n ∨ (ends m).2 ∉ rectDual n) → Q m = 0 := fun m hm => by
    by_contra c
    have := lie m c
    tauto
  let h : Pt → ZMod 2 := fun v => sum (fun k => Q (true, k, v.2 - 1)) v.1
  have right : ∀ x y, h (x + 1, y) = h (x, y) + Q (true, x, y - 1) := fun x y => sum_succ _ _
  have a0 : 0 ≤ a.1 ∧ a.1 ≤ n := by
    obtain ⟨h1, h2, -, -⟩ := hw a w.start_mem_support; exact ⟨h1, h2⟩
  -- the change between two rows
  have up : ∀ (y : ℤ), 0 ≤ y → y + 1 ≤ n → ∀ k : ℕ, k ≤ n + 1 →
      h (k, y + 1) = h (k, y) + Q (false, k - 1, y) := by
    intro y y0 y1 k
    induction k with
    | zero =>
      intro _
      have : Q (false, ((0 : ℕ) : ℤ) - 1, y) = 0 := zero _ (.inl fun c => by
        have := c.1; simp [ends] at this)
      rw [this, add_zero]
      simp [h, sum_zero]
    | succ k ih =>
      intro hk
      have d := degree_uses (w.mapLe (openGraph_le _)) (k, y)
      have e1 : at_ a (k, y) = 0 := ite_eq_right fun e => by rw [← e] at ha; simp only at ha; omega
      have e2 : at_ b (k, y) = 0 := ite_eq_right fun e => by rw [← e] at hb; simp only at hb; omega
      rw [e1, e2] at d
      change Q (false, k, y) + Q (false, k - 1, y) + Q (true, k, y) + Q (true, k, y - 1) = 0 + 0 at d
      rw [Nat.cast_succ, right, right, ih (by omega), add_sub_cancel_right, add_sub_cancel_right]
      revert d
      generalize h (k, y) = p; generalize Q (false, k, y) = q; generalize Q (false, k - 1, y) = r
      generalize Q (true, k, y) = s; generalize Q (true, k, y - 1) = t
      revert p q r s t; decide
  -- the lowest row: `Q` has one end there
  have low : ∀ k : ℕ, k ≤ n + 1 → h (k, 0) = Q (false, k - 1, -1) + if a.1 < k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have : Q (false, ((0 : ℕ) : ℤ) - 1, -1) = 0 := zero _ (.inl fun c => by
        have := c.1; simp [ends] at this)
      rw [this, ite_eq_right (by omega)]
      simp [h, sum_zero]
    | succ k ih =>
      intro hk
      have d := degree_uses (w.mapLe (openGraph_le _)) (k, -1)
      have e2 : at_ b (k, -1) = 0 := ite_eq_right fun e => by rw [← e] at hb; simp only at hb; omega
      have e3 : Q (true, k, -1 - 1) = 0 := zero _ (.inl fun c => by
        have := c.2.2.1; simp [ends] at this)
      change Q (false, k, -1) + Q (false, k - 1, -1) + Q (true, k, -1) + Q (true, k, -1 - 1) = _ at d
      have e1 : at_ a (k, -1) + (if a.1 < k then 1 else 0) =
          if a.1 < ((k + 1 : ℕ) : ℤ) then (1 : ZMod 2) else 0 := by
        have : (((k : ℤ), (-1 : ℤ)) = a) = (a.1 = k) := propext
          ⟨fun e => by rw [← e], fun e => Prod.ext e.symm ha.symm⟩
        simp only [at_, this]
        split_ifs <;> first | omega | rfl
      rw [e2, e3, add_zero, add_zero] at d
      rw [← e1, ← d, Nat.cast_succ, right, ih (by omega), add_sub_cancel_right, zero_sub]
      generalize Q (false, k, -1) = q; generalize Q (false, k - 1, -1) = r
      generalize Q (true, k, -1) = s; generalize (if a.1 < k then 1 else 0 : ZMod 2) = t
      revert q r s t; decide
  -- on the left side `h` is `0`, and on the right side `1`
  have hL : ∀ y, h (0, y) = 0 := fun y => sum_zero _
  have hR : ∀ y : ℕ, y ≤ n → h (n + 1, y) = 1 := by
    intro y
    have out : ∀ y : ℤ, Q (false, ((n + 1 : ℕ) : ℤ) - 1, y) = 0 := fun y => zero _ (.inr fun c => by
      have := c.2.1; simp [ends] at this)
    induction y with
    | zero =>
      intro _
      have := low (n + 1) le_rfl
      rw [out, ite_eq_left (by push_cast; omega), zero_add] at this
      simpa using this
    | succ y ih =>
      intro hy
      have := up y (by omega) (by omega) (n + 1) le_rfl
      rw [out, add_zero] at this
      rw [Nat.cast_succ, ← ih (by omega)]
      simpa using this
  -- `h` does not change along open edges of `R`
  have const : h u = h v := by
    refine P.invariant fun m o m1 m2 => ?_
    have z : Q (crossName m) = 0 := by
      by_contra c
      have := (lie _ c).2.2
      rw [← cross_edge, dualState_cross, o] at this
      exact Bool.false_ne_true this
    obtain ⟨_ | _, x, y⟩ := m
    · change h (x, y) = h (x + 1, y)
      rw [right, show Q (true, x, y - 1) = 0 from z, add_zero]
    · change h (x, y) = h (x, y + 1)
      have := up y m1.2.2.1 m2.2.2.2 x.toNat (by have := m1.2.1; simp only [ends] at this; omega)
      rw [Int.toNat_of_nonneg (show 0 ≤ x from m1.1), show Q (false, x - 1, y) = 0 from z, add_zero] at this
      exact this.symm
  have e1 : h u = 0 := by
    have : u = (0, u.2) := Prod.ext hu rfl
    rw [this]; exact hL _
  have e2 : h v = 1 := by
    obtain ⟨p, -, hp⟩ := P
    obtain ⟨-, -, h3, h4⟩ := hp v p.end_mem_support
    have := hR v.2.toNat (by omega)
    rw [Int.toNat_of_nonneg h3, ← hv] at this
    exact this
  rw [e1, e2] at const
  exact absurd const (by decide)

end Arche.Lessons.Percolation.Parity
