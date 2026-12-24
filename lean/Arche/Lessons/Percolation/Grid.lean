import Mathlib

/-! The square grid, the dual grid and the crossing of their edges, and what the evenness of a set
of dual edges means for the four edges around a unit square. -/

noncomputable section
open Set
open scoped Classical
namespace Arche.Lessons.Percolation.Grid

/-- The points with integral coordinates. -/
abbrev Pt := ℤ × ℤ

/-- The square grid: edges join points of distance `1`. -/
def grid : SimpleGraph Pt where
  Adj u v := |u.1 - v.1| + |u.2 - v.2| = 1
  symm := ⟨fun u v h => by rw [abs_sub_comm v.1, abs_sub_comm v.2]; exact h⟩
  loopless := ⟨fun u h => by simp at h⟩

/-- The dual grid. The pair `(a, b)` stands for the centre `(a + 1/2, b + 1/2)` of the unit square
with the lower left corner `(a, b)`. Centres of distance `1` are joined. -/
abbrev dual : SimpleGraph Pt := grid

/-- Names of the edges: `(false, x, y)` is the horizontal edge from `(x, y)` to `(x + 1, y)`, and
`(true, x, y)` the vertical edge from `(x, y)` to `(x, y + 1)`. -/
abbrev Name := Bool × Pt

/-- The left or lower end, and the right or upper end. -/
def ends : Name → Pt × Pt
  | (false, x, y) => ((x, y), (x + 1, y))
  | (true, x, y) => ((x, y), (x, y + 1))

lemma adj_ends (n : Name) : grid.Adj (ends n).1 (ends n).2 := by
  obtain ⟨b, x, y⟩ := n
  cases b <;> simp [grid, ends]

lemma exists_name {u v : Pt} (h : grid.Adj u v) :
    ∃ n, ends n = (u, v) ∨ ends n = (v, u) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨z, w⟩ := v
  have h : |x - z| + |y - w| = 1 := h
  have c : (y = w ∧ z = x + 1) ∨ (y = w ∧ x = z + 1) ∨ (x = z ∧ w = y + 1) ∨ (x = z ∧ y = w + 1) := by
    rcases abs_cases (x - z) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (y - w) with ⟨b, _⟩ | ⟨b, _⟩ <;>
      omega
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(false, x, y), .inl rfl⟩
  · exact ⟨(false, z, y), .inr rfl⟩
  · exact ⟨(true, x, y), .inl rfl⟩
  · exact ⟨(true, x, w), .inr rfl⟩

/-- The edge with a given name. -/
def ofName (n : Name) : grid.edgeSet := ⟨s((ends n).1, (ends n).2), adj_ends n⟩

lemma ofName_bijective : Function.Bijective ofName := by
  constructor
  · rintro ⟨b, x, y⟩ ⟨c, z, w⟩ h
    have h := Sym2.eq_iff.mp (congrArg Subtype.val h)
    cases b <;> cases c <;> simp only [ends, Prod.mk.injEq] at h <;>
      simp only [Prod.mk.injEq, true_and, reduceCtorEq, false_and] <;> omega
  · rintro ⟨e, he⟩
    induction e with
    | _ u v =>
      obtain ⟨n, h | h⟩ := exists_name he
      · exact ⟨n, Subtype.ext (by simp only [ofName, h])⟩
      · exact ⟨n, Subtype.ext (by simp only [ofName, h]; exact Sym2.eq_swap)⟩

/-- Each edge has exactly one name. -/
def edge : Name ≃ grid.edgeSet := .ofBijective ofName ofName_bijective

lemma edge_val (n : Name) : (edge n).1 = s((ends n).1, (ends n).2) := rfl

/-- The crossing in terms of names: the edge from `(x, y)` to `(x + 1, y)` is crossed by the dual
edge between the centres `(x + 1/2, y - 1/2)` and `(x + 1/2, y + 1/2)`, and the edge from `(x, y)` to
`(x, y + 1)` by the one between `(x - 1/2, y + 1/2)` and `(x + 1/2, y + 1/2)`. -/
def crossName : Name ≃ Name where
  toFun | (false, x, y) => (true, x, y - 1) | (true, x, y) => (false, x - 1, y)
  invFun | (false, x, y) => (true, x + 1, y) | (true, x, y) => (false, x, y + 1)
  left_inv := by rintro ⟨_ | _, x, y⟩ <;> simp
  right_inv := by rintro ⟨_ | _, x, y⟩ <;> simp

/-- The crossing: each edge `e` of the grid is crossed by exactly one dual edge `cross e`. -/
def cross : grid.edgeSet ≃ dual.edgeSet := edge.symm.trans (crossName.trans edge)

lemma cross_edge (n : Name) : cross (edge n) = edge (crossName n) := by simp [cross]

/-- Twice the midpoint of an edge. -/
def mid : Sym2 Pt → Pt := Sym2.lift ⟨fun u v => u + v, add_comm⟩

/-- The dual edge that crosses `e` is the one that has the same midpoint as `e`. -/
lemma cross_iff (e : grid.edgeSet) (f : dual.edgeSet) : f = cross e ↔ mid e.1 = mid f.1 + (1, 1) := by
  obtain ⟨n, rfl⟩ := edge.surjective e
  obtain ⟨m, rfl⟩ := edge.surjective f
  rw [cross_edge, edge.injective.eq_iff, edge_val, edge_val]
  obtain ⟨b, x, y⟩ := n
  obtain ⟨c, z, w⟩ := m
  cases b <;> cases c <;>
    simp only [crossName, Equiv.coe_fn_mk, mid, Sym2.lift_mk, ends, Prod.mk_add_mk, Prod.mk.injEq,
      true_and, reduceCtorEq, false_and, false_iff] <;> omega

/-- A function on `ℤ` that does not change from `k` to `k + 1` is constant. -/
lemma int_const {α : Sort*} {f : ℤ → α} (h : ∀ k, f (k + 1) = f k) (x y : ℤ) : f x = f y := by
  have z : ∀ x, f x = f 0 := fun x => by
    induction x using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [h, ih]
    | pred k ih => rw [← ih, ← h (-k - 1), sub_add_cancel]
  rw [z x, z y]

lemma connected : grid.Preconnected := by
  have step : ∀ (u : Pt) (n : Name),
      grid.Reachable u (ends n).2 = grid.Reachable u (ends n).1 := fun u n =>
    propext ⟨fun h => h.trans (adj_ends n).reachable.symm, fun h => h.trans (adj_ends n).reachable⟩
  rintro ⟨x, y⟩ ⟨z, w⟩
  have r : grid.Reachable (x, y) (z, y) := by
    rw [int_const (f := fun k => grid.Reachable (x, y) (k, y))
      (fun k => step (x, y) (false, k, y)) z x]
  rw [int_const (f := fun k => grid.Reachable (x, y) (z, k)) (fun k => step (x, y) (true, z, k)) w y]
  exact r

/-! ### The four edges at a point -/

/-- The names of the four edges at a point. -/
def star (c : Pt) : Finset Name :=
  {(false, c.1, c.2), (false, c.1 - 1, c.2), (true, c.1, c.2), (true, c.1, c.2 - 1)}

lemma mem_star {c : Pt} {n : Name} : n ∈ star c ↔ c ∈ (edge n).1 := by
  obtain ⟨a, b⟩ := c
  obtain ⟨_ | _, x, y⟩ := n <;>
    simp only [star, edge_val, ends, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, true_and, reduceCtorEq, false_and, or_false, false_or] <;> omega

/-- `1` for the edges in `F`, and `0` for the others. -/
def χ (F : Set (Sym2 Pt)) (n : Name) : ZMod 2 := if (edge n).1 ∈ F then 1 else 0

/-- The degree of `c` in `F`, modulo `2`. -/
lemma degree_cast {F : Set (Sym2 Pt)} (hF : F ⊆ dual.edgeSet) (c : Pt) :
    ((({f ∈ F | c ∈ f}).ncard : ℕ) : ZMod 2) = χ F (false, c.1, c.2) + χ F (false, c.1 - 1, c.2) +
      χ F (true, c.1, c.2) + χ F (true, c.1, c.2 - 1) := by
  have e : {f ∈ F | c ∈ f} = (fun n => (edge n).1) '' ((star c).filter fun n => (edge n).1 ∈ F) := by
    ext f
    simp only [mem_ofPred_eq, mem_image, Finset.coe_filter, mem_star]
    constructor
    · rintro ⟨a, b⟩
      obtain ⟨n, hn⟩ := edge.surjective ⟨f, hF a⟩
      have hn : (edge n).1 = f := congrArg Subtype.val hn
      exact ⟨n, by rw [hn]; exact ⟨b, a⟩, hn⟩
    · rintro ⟨n, ⟨a, b⟩, rfl⟩; exact ⟨b, a⟩
  have i : Function.Injective fun n => (edge n).1 := Subtype.val_injective.comp edge.injective
  rw [e, ncard_image_of_injective _ i, ncard_coe_finset,
    Finset.card_filter, Nat.cast_sum]
  have : ∀ n, ((if (edge n).1 ∈ F then 1 else 0 : ℕ) : ZMod 2) = χ F n := fun n => by
    unfold χ; split_ifs <;> simp
  simp only [this, star]
  rw [Finset.sum_insert (by simp [Prod.ext_iff]; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp [Prod.ext_iff]; omega),
    Finset.sum_singleton]
  ring

/-- `F` contains an even number of the dual edges at the centre of each unit square if and only if
it crosses an even number of the four edges around each unit square. -/
lemma even_iff {F : Set (Sym2 Pt)} (hF : F ⊆ dual.edgeSet) :
    (∀ c : Pt, Even ({f ∈ F | c ∈ f}).ncard) ↔ ∀ x y : ℤ,
      χ F (crossName (false, x, y)) + χ F (crossName (true, x + 1, y)) =
        χ F (crossName (true, x, y)) + χ F (crossName (false, x, y + 1)) := by
  have two : ∀ a b c d : ZMod 2, c + d + b + a = 0 ↔ a + c = d + b := by decide
  constructor
  · intro h x y
    have := degree_cast hF (x, y)
    rw [(ZMod.natCast_eq_zero_iff_even).mpr (h _)] at this
    simpa [crossName] using (two _ _ _ _).mp this.symm
  · rintro h ⟨x, y⟩
    refine (ZMod.natCast_eq_zero_iff_even).mp ((degree_cast hF (x, y)).trans ((two _ _ _ _).mpr ?_))
    simpa [crossName] using h x y

end Arche.Lessons.Percolation.Grid
