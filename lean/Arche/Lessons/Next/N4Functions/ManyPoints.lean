import Arche.Lessons.Metrisation.CompletelyRegular
import Arche.Lessons.Next.N4Pieces.Golomb
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.IntermediateValue

/-! A connected completely regular space with two points is not countable, and in a completely
regular space functions separate compact sets from closed sets. -/

open Set Topology

namespace Arche.Lessons.Next.N4Functions.ManyPoints

open Arche.Lessons.Metrisation.CompletelyRegular (CR completelyRegular)
open Arche.Lessons.Next.N4Pieces

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Step 1. A function with `f(x) = 1` and `f(y) = 0` has a connected image, so it takes every value
in `[0,1]`. -/
theorem every_value (h : CR X) [ConnectedSpace X] [Nontrivial X] :
    ∃ f : C(X, unitInterval), ∀ s, ∃ z, f z = s := by
  obtain ⟨x, y, ne⟩ := exists_pair_ne X
  obtain ⟨f, f1, f0⟩ := h.func {y} (h.point y) x ne
  refine ⟨f, fun s => ?_⟩
  have piece : IsPreconnected (range fun z => (f z : ℝ)) :=
    isPreconnected_range (continuous_subtypeVal.comp f.continuous)
  have hx : (1 : ℝ) ∈ range fun z => (f z : ℝ) := ⟨x, by simp [f1]⟩
  have hy : (0 : ℝ) ∈ range fun z => (f z : ℝ) := ⟨y, by simp [f0 y rfl]⟩
  obtain ⟨z, hz⟩ := piece.ordConnected.out hy hx s.2
  exact ⟨z, Subtype.ext hz⟩

/-- Step 1. If `X` were countable, `[0,1]` would be countable. -/
theorem not_countable (h : CR X) [ConnectedSpace X] [Nontrivial X] : ¬Countable X := by
  intro hX
  obtain ⟨f, hf⟩ := every_value h
  have hI : Countable unitInterval := Function.Surjective.countable (f := f) hf
  exact absurd (Cardinal.Real.Icc_countable_iff.mp hI.to_set) (not_le.mpr zero_lt_one)

/-- Step 2. The space of the positive integers is countable, connected and has two points, so by
(a) it is not completely regular. -/
theorem golomb_not : ¬CR Golomb.Space := by
  have := Golomb.connected
  have : Nontrivial Golomb.Space := ⟨⟨1, one_pos⟩, ⟨2, two_pos⟩, fun h => by
    have := congrArg Subtype.val h
    simp at this⟩
  have : Countable Golomb.Space := inferInstanceAs (Countable {n : ℕ // 0 < n})
  exact fun h => not_countable h this

/-- Step 2. So it is not homeomorphic to a subspace of a cube. -/
theorem golomb_no_cube (I : Type v) (j : Golomb.Space → I → unitInterval) : ¬IsEmbedding j :=
  fun hj => golomb_not ((completelyRegular.{0, 0, v}.2.2 Golomb.Space).2.2 _ j hj)

/-- Step 3. Finitely many of the sets where `f_x > 1/2` cover `K`; add up these functions and take
`min(1,2g)`. -/
theorem compact_closed (h : CR X) {K A : Set X} (hK : IsCompact K) (hA : IsClosed A)
    (dis : K ∩ A = ∅) : ∃ f : C(X, unitInterval), (∀ x ∈ K, f x = 1) ∧ ∀ x ∈ A, f x = 0 := by
  have out (x : K) : x.1 ∉ A := fun hx => (dis ▸ (⟨x.2, hx⟩ : x.1 ∈ K ∩ A) : x.1 ∈ (∅ : Set X))
  choose f f1 f0 using fun x : K => h.func A hA x.1 (out x)
  have cont (x : K) : Continuous fun z => (f x z : ℝ) :=
    continuous_subtypeVal.comp (f x).continuous
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K => {z | (1 / 2 : ℝ) < f x z})
    (fun x => isOpen_lt continuous_const (cont x))
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, by
      change (1 / 2 : ℝ) < f ⟨x, hx⟩ x
      rw [f1 ⟨x, hx⟩]; norm_num⟩
  let g : X → ℝ := fun z => ∑ x ∈ T, (f x z : ℝ)
  have g_cont : Continuous g := continuous_finsetSum _ fun x _ => cont x
  have g_nonneg (z : X) : 0 ≤ g z := Finset.sum_nonneg fun x _ => (f x z).2.1
  have g_zero : ∀ z ∈ A, g z = 0 := fun z hz =>
    Finset.sum_eq_zero fun x _ => by rw [f0 x z hz]; rfl
  have g_large : ∀ z ∈ K, 1 / 2 < g z := fun z hz => by
    obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.mp (hT hz)
    exact lt_of_lt_of_le hxz
      (Finset.single_le_sum (f := fun x => (f x z : ℝ)) (fun x _ => (f x z).2.1) hx)
  refine ⟨⟨fun z => ⟨min 1 (2 * g z), le_min zero_le_one (by linarith [g_nonneg z]),
    min_le_left _ _⟩, (continuous_const.min (continuous_const.mul g_cont)).subtype_mk _⟩,
    fun z hz => Subtype.ext ?_, fun z hz => Subtype.ext ?_⟩
  · exact min_eq_left (by linarith [g_large z hz])
  · change min 1 (2 * g z) = 0
    rw [g_zero z hz]; norm_num

/-- Certifies `x.top.functions.many-points.solution`. Let `X` be completely regular. (a) If `X` is
connected and has at least two points, some continuous function to `[0,1]` takes every value, and `X`
is not countable. (b) The countable connected Hausdorff space of `top.connected.golomb` is not
completely regular, and no map from it to a cube is an embedding. (c) A compact set `K` and a closed
set `A` without common points are separated by a continuous function to `[0,1]`. -/
theorem many_points :
    (∀ (X : Type u) [TopologicalSpace X], CR X → ConnectedSpace X → Nontrivial X →
      (∃ f : C(X, unitInterval), ∀ s, ∃ z, f z = s) ∧ ¬Countable X) ∧
    (¬CR Golomb.Space ∧
      ∀ (I : Type v) (j : Golomb.Space → I → unitInterval), ¬IsEmbedding j) ∧
    ∀ (X : Type u) [TopologicalSpace X], CR X → ∀ K A : Set X, IsCompact K → IsClosed A →
      K ∩ A = ∅ → ∃ f : C(X, unitInterval), (∀ x ∈ K, f x = 1) ∧ ∀ x ∈ A, f x = 0 :=
  ⟨fun _ _ h _ _ => ⟨every_value h, not_countable h⟩, ⟨golomb_not, golomb_no_cube⟩,
    fun _ _ h _ _ hK hA dis => compact_closed h hK hA dis⟩

end Arche.Lessons.Next.N4Functions.ManyPoints
