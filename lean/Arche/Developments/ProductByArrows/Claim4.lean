import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Arche.Developments.ProductByArrows.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.products.comparison.known-by-arrows`, stated in the
second half of the section "The same sentence in other places".

The set of pairs is the type `X × Y`. Its group structures `G : Group (X × Y)` and its topologies
`T : TopologicalSpace (X × Y)` are arbitrary and are always named; the structures that Mathlib puts
on `X × Y` do not occur in the statement. The spaces `X`, `Y` and the test spaces `S` lie in one
universe.
-/

open Topology

universe u v w

/-- Both projections are homomorphisms for the group structure `G` on the pairs. -/
def ProjectionsAreHoms {X : Type u} {Y : Type v} [Group X] [Group Y] (G : Group (X × Y)) : Prop :=
  (∀ e f : X × Y, (G.mul e f).1 = e.1 * f.1) ∧ (∀ e f : X × Y, (G.mul e f).2 = e.2 * f.2)

/-- Both projections are continuous for the topology `T` on the pairs. -/
def ProjectionsAreContinuous {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (T : TopologicalSpace (X × Y)) : Prop :=
  Continuous[T, _] (fun e : X × Y => e.1) ∧ Continuous[T, _] (fun e : X × Y => e.2)

/-- For every space `S` and all continuous `a : S → X`, `b : S → Y`, the map `s ↦ (a s, b s)` is
continuous for the topology `T` on the pairs. -/
def PairingsAreContinuous {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (T : TopologicalSpace (X × Y)) : Prop :=
  ∀ (S : Type u) (O : TopologicalSpace S) (a : S → X) (b : S → Y),
    Continuous[O, _] a → Continuous[O, _] b → Continuous[O, T] (fun s => (a s, b s))

/-- Around each of its points `(x, y)` the set `W` contains some `U × V` with `U` open around `x`
and `V` open around `y`. -/
def ContainsBoxes {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (W : Set (X × Y)) : Prop :=
  ∀ x y, (x, y) ∈ W → ∃ (U : Set X) (V : Set Y), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
    ∀ x' ∈ U, ∀ y' ∈ V, (x', y') ∈ W

/-- The usual open sets of the plane: around each of its points `(x, y)` the set `W` contains a disc
of some radius `r > 0`. -/
def UsualOpen (W : Set (ℝ × ℝ)) : Prop :=
  ∀ x y, (x, y) ∈ W → ∃ r > 0, ∀ x' y', √((x' - x) ^ 2 + (y' - y) ^ 2) < r → (x', y') ∈ W

section
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem product_good : ProjectionsAreContinuous (X := X) (Y := Y) instTopologicalSpaceProd ∧
    PairingsAreContinuous (X := X) (Y := Y) instTopologicalSpaceProd :=
  ⟨⟨continuous_fst, continuous_snd⟩, fun _ _ _ _ ha hb => ha.prodMk hb⟩

/-- Of two topologies, the first with continuous projections, the second with continuous pairings,
every open set of the second is open in the first: use the first as the test space. -/
theorem le_of_good {T T' : TopologicalSpace (X × Y)} (h : ProjectionsAreContinuous T)
    (h' : PairingsAreContinuous T') : T ≤ T' :=
  continuous_id_iff_le.1 (h' (X × Y) T _ _ h.1 h.2)

theorem eq_product {T : TopologicalSpace (X × Y)} (h : ProjectionsAreContinuous T)
    (h' : PairingsAreContinuous T) : T = instTopologicalSpaceProd :=
  le_antisymm (le_of_good h product_good.2) (le_of_good product_good.1 h')

theorem open_iff_boxes (W : Set (X × Y)) : IsOpen W ↔ ContainsBoxes W := by
  rw [isOpen_prod_iff]
  constructor
  · intro h x y hxy
    obtain ⟨U, V, hU, hV, hx, hy, hs⟩ := h x y hxy
    exact ⟨U, V, hU, hV, hx, hy, fun x' hx' y' hy' => hs ⟨hx', hy'⟩⟩
  · intro h x y hxy
    obtain ⟨U, V, hU, hV, hx, hy, hs⟩ := h x y hxy
    exact ⟨U, V, hU, hV, hx, hy, fun e he => hs e.1 he.1 e.2 he.2⟩

end

theorem boxes_iff_usual (W : Set (ℝ × ℝ)) : ContainsBoxes W ↔ UsualOpen W := by
  constructor
  · intro h x y hxy
    obtain ⟨U, V, hU, hV, hx, hy, hs⟩ := h x y hxy
    obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨t, ht, h2⟩ := Metric.isOpen_iff.1 hV y hy
    refine ⟨min r t, lt_min hr ht, fun x' y' hd => hs x' (h1 ?_) y' (h2 ?_)⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg (y' - y)])).trans_lt
        (hd.trans_le (min_le_left r t))
    · rw [Metric.mem_ball, Real.dist_eq]
      exact (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x' - x)])).trans_lt
        (hd.trans_le (min_le_right r t))
  · intro h x y hxy
    obtain ⟨r, hr, hs⟩ := h x y hxy
    refine ⟨Metric.ball x (r / 2), Metric.ball y (r / 2), Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith), Metric.mem_ball_self (by linarith),
      fun x' hx y' hy => hs x' y' ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx hy
    rw [Real.sqrt_lt' hr]
    have h1 := sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2
    have h2 := sq_lt_sq' (abs_lt.1 hy).1 (abs_lt.1 hy).2
    nlinarith

/-- The claim `m4`. -/
theorem certificate :
    -- Groups. For all groups `X` and `Y`:
    (∀ (X : Type u) (Y : Type v) [Group X] [Group Y],
      -- if the pairs carry a group structure for which both projections are homomorphisms, then
      -- `(x, y)(x', y') = (x x', y y')`
      (∀ G : Group (X × Y), ProjectionsAreHoms G →
        ∀ (x x' : X) (y y' : Y), G.mul (x, y) (x', y') = (x * x', y * y')) ∧
      -- there is a group structure with this multiplication, both projections are homomorphisms for
      -- it, and `s ↦ (a s, b s)` is a homomorphism for all homomorphisms `a : S → X`, `b : S → Y`
      (∃ G : Group (X × Y),
        (∀ (x x' : X) (y y' : Y), G.mul (x, y) (x', y') = (x * x', y * y')) ∧
        ProjectionsAreHoms G ∧
        ∀ (S : Type w) [Group S] (a : S → X) (b : S → Y),
          (∀ s t, a (s * t) = a s * a t) → (∀ s t, b (s * t) = b s * b t) →
          ∀ s t, (a (s * t), b (s * t)) = G.mul (a s, b s) (a t, b t))) ∧
    -- Spaces. For all topological spaces `X` and `Y`:
    (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y],
      -- exactly one topology on the pairs meets both demands
      (∃! T : TopologicalSpace (X × Y), ProjectionsAreContinuous T ∧ PairingsAreContinuous T) ∧
      -- in it a set is open exactly when it contains a box around each of its points
      (∀ T : TopologicalSpace (X × Y), ProjectionsAreContinuous T → PairingsAreContinuous T →
        ∀ W : Set (X × Y), IsOpen[T] W ↔ ContainsBoxes W)) ∧
    -- in the plane these are the usual open sets
    (∀ T : TopologicalSpace (ℝ × ℝ), ProjectionsAreContinuous T → PairingsAreContinuous T →
      ∀ W : Set (ℝ × ℝ), IsOpen[T] W ↔ UsualOpen W) ∧
    -- if every subset of the plane is declared open, the projections are continuous, and
    -- `s ↦ (s, s)` from the real line is not
    (∀ T : TopologicalSpace (ℝ × ℝ), (∀ W : Set (ℝ × ℝ), IsOpen[T] W) →
      ProjectionsAreContinuous T ∧ ¬ Continuous[_, T] (fun s : ℝ => (s, s))) := by
  refine ⟨fun X Y _ _ => ⟨fun G h x x' y y' => Prod.ext (h.1 _ _) (h.2 _ _),
      Prod.instGroup, fun _ _ _ _ => rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
      fun S _ a b ha hb s t => Prod.ext (ha s t) (hb s t)⟩,
    fun X Y _ _ => ⟨⟨instTopologicalSpaceProd, product_good, fun T h => eq_product h.1 h.2⟩,
      fun T h h' W => ?_⟩, fun T h h' W => ?_, fun T hT => ⟨⟨?_, ?_⟩, fun h => ?_⟩⟩
  · rw [eq_product h h']
    exact open_iff_boxes W
  · rw [eq_product h h', ← boxes_iff_usual]
    exact open_iff_boxes W
  · exact continuous_def.2 fun _ _ => hT _
  · exact continuous_def.2 fun _ _ => hT _
  · -- the inverse image of the one point `(0, 0)` is `{0}`, which is not open in the line
    have h0 : IsOpen ((fun s : ℝ => (s, s)) ⁻¹' {((0 : ℝ), (0 : ℝ))}) :=
      (continuous_def.1 h) _ (hT _)
    have e : (fun s : ℝ => (s, s)) ⁻¹' {((0 : ℝ), (0 : ℝ))} = {0} := by
      ext s
      simp
    rw [e] at h0
    exact not_isOpen_singleton (0 : ℝ) h0

end Arche.Developments.ProductByArrows.Claim4
