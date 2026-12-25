import Arche.Lessons.First.W4Topology.Products
import Arche.Lessons.CompactSpaces.ClosedProjection
import Arche.Lessons.Topology.ClosedTest

set_option autoImplicit false

/-!
Three wrong beliefs about products: that all products of open sets may be taken as a base, that
continuity in each variable is enough, and that projections are closed maps.
-/

namespace Arche.Lessons.First.W4Topology.ProductFailures

open Set _root_.Topology Bases Products

universe u v w

/-! ### All products of open sets -/

section Box
variable {ι : Type u} {X : ι → Type v}

/-- All products `∏ U_i` of open sets, without any further condition. -/
def openBoxes (t : ∀ i, TopologicalSpace (X i)) : Set (Set (∀ i, X i)) :=
  {S | ∃ U : ∀ i, Set (X i), (∀ i, IsOpen[t i] (U i)) ∧ S = {x | ∀ i, x i ∈ U i}}

/-- The intersection of two products of open sets is one of them. -/
theorem inter_mem_openBoxes {t : ∀ i, TopologicalSpace (X i)} {B B' : Set (∀ i, X i)}
    (hB : B ∈ openBoxes t) (hB' : B' ∈ openBoxes t) : B ∩ B' ∈ openBoxes t := by
  obtain ⟨U, hU, rfl⟩ := hB
  obtain ⟨V, hV, rfl⟩ := hB'
  exact ⟨fun i => U i ∩ V i, fun i => (hU i).inter (hV i), by ext x; exact forall_and.symm⟩

/-- The products of open sets are a base of a topology, the box topology. -/
theorem exists_boxTopology (t : ∀ i, TopologicalSpace (X i)) :
    ∃ T : TopologicalSpace (∀ i, X i), IsBase T (openBoxes t) :=
  (base_criterion _).1.2
    ⟨fun _ => ⟨univ, ⟨fun _ => univ, fun _ => isOpen_univ, by ext; simp⟩, trivial⟩,
      fun _ hB _ hB' _ hx => ⟨_, inter_mem_openBoxes hB hB', hx, Subset.rfl⟩⟩

/-- Every open set of the product topology is open in the box topology. -/
theorem box_finer [t : ∀ i, TopologicalSpace (X i)] {T : TopologicalSpace (∀ i, X i)}
    (hT : IsBase T (openBoxes t)) {V : Set (∀ i, X i)}
    (hV : IsOpen[Pi.topologicalSpace] V) : IsOpen[T] V := by
  refine (hT.isOpen_iff V).2 (isUnion_of_forall fun x hx => ?_)
  obtain ⟨_, ⟨U, hU, _, rfl⟩, h⟩ := isBase_boxes.2 V hV x hx
  exact ⟨_, ⟨U, hU, rfl⟩, h⟩

/-- For finitely many factors the box topology is the product topology. -/
theorem box_eq [Finite ι] [t : ∀ i, TopologicalSpace (X i)] {T : TopologicalSpace (∀ i, X i)}
    (hT : IsBase T (openBoxes t)) : T = Pi.topologicalSpace := by
  have h : openBoxes t = boxes t := by
    ext S
    exact ⟨fun ⟨U, hU, h⟩ => ⟨U, hU, toFinite _, h⟩, fun ⟨U, hU, _, h⟩ => ⟨U, hU, h⟩⟩
  exact (base_criterion _).2.1 _ _ (h ▸ hT) isBase_boxes

/-- The inverse image of a product is an intersection of inverse images. -/
theorem preimage_box {W : Type w} (f : W → ∀ i, X i) (U : ∀ i, Set (X i)) :
    f ⁻¹' {x | ∀ i, x i ∈ U i} = ⋂ i, (fun a => f a i) ⁻¹' U i := by
  ext a
  simp

/-- It is open if only finitely many of the sets are not the whole space. -/
theorem isOpen_iInter_of_finite {W : Type w} [TopologicalSpace W] (S : ι → Set W)
    (hS : ∀ i, IsOpen (S i)) (hf : {i | S i ≠ univ}.Finite) : IsOpen (⋂ i, S i) := by
  have h : ⋂ i, S i = ⋂ i ∈ {i | S i ≠ univ}, S i := by
    ext a
    simp only [mem_iInter]
    refine ⟨fun h i _ => h i, fun h i => ?_⟩
    by_cases hi : S i = univ
    · rw [hi]
      trivial
    · exact h i hi
  rw [h]
  exact hf.isOpen_biInter fun i _ => hS i

end Box

/-- The map `t ↦ (t, t, t, …)`. The factors are numbered `1, 2, 3, …`. -/
def same (t : ℝ) : ℕ+ → ℝ := fun _ => t

/-- The product of the intervals `(-1/n, 1/n)`. -/
def shrinking : Set (ℕ+ → ℝ) := {x | ∀ n : ℕ+, x n ∈ Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ))}

theorem preimage_shrinking : same ⁻¹' shrinking = {0} := by
  ext t
  have h : t ∈ same ⁻¹' shrinking ↔ ∀ n : ℕ+, |t| < 1 / (n : ℝ) :=
    forall_congr' fun _ => abs_lt.symm
  rw [h, mem_singleton_iff]
  constructor
  · intro h
    by_contra ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 ht)
    have := h n.succPNat
    rw [Nat.succPNat_coe, Nat.cast_succ] at this
    exact lt_asymm hn this
  · rintro rfl n
    rw [abs_zero]
    exact one_div_pos.2 (Nat.cast_pos.2 n.pos)

theorem shrinking_mem : shrinking ∈ openBoxes fun _ : ℕ+ => (inferInstance : TopologicalSpace ℝ) :=
  ⟨fun n => Ioo (-(1 / (n : ℝ))) (1 / (n : ℝ)), fun n => isOpen_Ioo (a := -(1 / (n : ℝ))), rfl⟩

theorem not_continuous_same {T : TopologicalSpace (ℕ+ → ℝ)}
    (hT : IsBase T (openBoxes fun _ : ℕ+ => (inferInstance : TopologicalSpace ℝ))) :
    ¬ Continuous[_, T] same := by
  intro h
  have := @Continuous.isOpen_preimage _ _ _ T _ h _ (hT.1 _ shrinking_mem)
  rw [preimage_shrinking] at this
  exact not_isOpen_singleton (0 : ℝ) this

/-- Certifies `top.built.false-box.witness`. The products of open sets are a base of a topology,
because the intersection of two of them is one of them. For a copy of `ℝ` for each `n = 1, 2, …`
the map `t ↦ (t, t, …)` has the identity in each coordinate, but the inverse image of the product
of the intervals `(-1/n, 1/n)` is `{0}`, which is not open; so the claim is false. The formula for
the inverse image of a product, and the case of finitely many restrictions. For finitely many
factors the two topologies are equal, and in general the box topology is finer. -/
theorem false_box :
    (∀ (ι : Type u) (X : ι → Type v) (t : ∀ i, TopologicalSpace (X i)),
      (∀ B ∈ openBoxes t, ∀ B' ∈ openBoxes t, B ∩ B' ∈ openBoxes t) ∧
      ∃ T : TopologicalSpace (∀ i, X i), IsBase T (openBoxes t)) ∧
    ((∀ n t, same t n = t) ∧
      shrinking ∈ openBoxes (fun _ : ℕ+ => (inferInstance : TopologicalSpace ℝ)) ∧
      same ⁻¹' shrinking = {0} ∧ ¬ IsOpen ({0} : Set ℝ)) ∧
    (¬ ∀ (ι : Type) (X : ι → Type) (t : ∀ i, TopologicalSpace (X i))
      (T : TopologicalSpace (∀ i, X i)), IsBase T (openBoxes t) →
      ∀ (W : Type) [TW : TopologicalSpace W] (f : W → ∀ i, X i),
        (∀ i, Continuous[TW, t i] fun a => f a i) → Continuous[TW, T] f) ∧
    (∀ (ι : Type u) (X : ι → Type v) (W : Type w) [TopologicalSpace W] (f : W → ∀ i, X i)
      (U : ∀ i, Set (X i)),
      f ⁻¹' {x | ∀ i, x i ∈ U i} = ⋂ i, (fun a => f a i) ⁻¹' U i ∧
      ((∀ i, IsOpen ((fun a => f a i) ⁻¹' U i)) →
        {i | (fun a => f a i) ⁻¹' U i ≠ univ}.Finite → IsOpen (f ⁻¹' {x | ∀ i, x i ∈ U i}))) ∧
    ∀ (ι : Type u) (X : ι → Type v) [t : ∀ i, TopologicalSpace (X i)]
      (T : TopologicalSpace (∀ i, X i)), IsBase T (openBoxes t) →
      (Finite ι → T = Pi.topologicalSpace) ∧
      ∀ V : Set (∀ i, X i), IsOpen[Pi.topologicalSpace] V → IsOpen[T] V := by
  refine ⟨fun ι X t => ⟨fun B hB B' hB' => inter_mem_openBoxes hB hB', exists_boxTopology t⟩,
    ⟨fun _ _ => rfl, shrinking_mem, preimage_shrinking, not_isOpen_singleton 0⟩, ?_, ?_,
    fun ι X t T hT => ⟨fun _ => box_eq hT, fun V hV => box_finer hT hV⟩⟩
  · intro h
    obtain ⟨T, hT⟩ := exists_boxTopology fun _ : ℕ+ => (inferInstance : TopologicalSpace ℝ)
    exact not_continuous_same hT (h _ _ _ T hT ℝ same fun _ => continuous_id)
  · intro ι X W _ f U
    refine ⟨preimage_box f U, fun h hf => ?_⟩
    rw [preimage_box]
    exact isOpen_iInter_of_finite _ h hf

/-! ### Continuity in each variable -/

/-- The function `xy / (x² + y²)`, with the value `0` at the origin. -/
noncomputable def quot (p : ℝ × ℝ) : ℝ :=
  if p = (0, 0) then 0 else p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

theorem quot_zero : quot (0, 0) = 0 := ite_eq_left rfl

theorem quot_of_ne {p : ℝ × ℝ} (h : p ≠ (0, 0)) :
    quot p = p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) := ite_eq_right h

/-- The function is symmetric in the two variables. -/
theorem quot_symm (x y : ℝ) : quot (x, y) = quot (y, x) := by
  by_cases h : (x, y) = ((0 : ℝ), (0 : ℝ))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  · have h' : (y, x) ≠ ((0 : ℝ), (0 : ℝ)) := fun e =>
      h (by rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
    rw [quot_of_ne h, quot_of_ne h', mul_comm x y, add_comm (x ^ 2)]

/-- Along a horizontal line the function is `0`, or a quotient of polynomials. -/
theorem continuous_horizontal (b : ℝ) : Continuous fun x => quot (x, b) := by
  by_cases hb : b = 0
  · subst hb
    have h : (fun x => quot (x, 0)) = fun _ => 0 := by
      funext x
      by_cases hx : x = 0
      · rw [hx, quot_zero]
      · rw [quot_of_ne fun e => hx (Prod.mk.inj e).1, mul_zero, zero_div]
    rw [h]
    exact continuous_const
  · have h : (fun x => quot (x, b)) = fun x => x * b / (x ^ 2 + b ^ 2) :=
      funext fun x => quot_of_ne fun e => hb (Prod.mk.inj e).2
    rw [h]
    exact (continuous_id.mul continuous_const).div
      ((continuous_id.pow 2).add continuous_const) fun x =>
        (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hb)).ne'

theorem continuous_vertical (a : ℝ) : Continuous fun y => quot (a, y) := by
  simp_rw [quot_symm a]
  exact continuous_horizontal a

theorem quot_diagonal {t : ℝ} (ht : t ≠ 0) : quot (t, t) = 1 / 2 := by
  rw [quot_of_ne fun e => ht (Prod.mk.inj e).1]
  field_simp
  norm_num

/-- Every ball around the origin contains points of the diagonal other than the origin. The
distance is the larger one of the distances of the coordinates. -/
theorem diagonal_in_ball {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, t ≠ 0 ∧ (t, t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
  refine ⟨δ / 2, (half_pos hδ).ne', ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

theorem not_continuousAt_quot : ¬ ContinuousAt quot (0, 0) := by
  intro h
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 h (1 / 2) (by norm_num)
  obtain ⟨t, ht, hb⟩ := diagonal_in_ball hδ
  have := H (Metric.mem_ball.1 hb)
  rw [quot_diagonal ht, quot_zero, Real.dist_eq] at this
  norm_num at this

/-- Certifies `top.built.false-separately.witness`. The function is continuous along horizontal
and vertical lines, has the value `1/2` on the diagonal outside the origin, points of which lie in
every ball around the origin, and it is not continuous at the origin; so the claim is false. The
converse is true: a continuous function is continuous in each variable. -/
theorem false_separately :
    ((∀ b, Continuous fun x => quot (x, b)) ∧ (∀ a, Continuous fun y => quot (a, y))) ∧
    (quot (0, 0) = 0 ∧ (∀ t ≠ 0, quot (t, t) = 1 / 2) ∧
      ∀ δ > 0, ∃ t : ℝ, t ≠ 0 ∧ (t, t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ) ∧
    ¬ ContinuousAt quot (0, 0) ∧
    (¬ ∀ (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : X × Y → Z), (∀ b, Continuous fun x => f (x, b)) → (∀ a, Continuous fun y => f (a, y)) →
      Continuous f) ∧
    ∀ (X : Type u) (Y : Type v) (Z : Type w) [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] (f : X × Y → Z), Continuous f →
      (∀ b, Continuous (fun x : X => (x, b)) ∧ Continuous fun x => f (x, b)) ∧
      ∀ a, Continuous (fun y : Y => (a, y)) ∧ Continuous fun y => f (a, y) := by
  refine ⟨⟨continuous_horizontal, continuous_vertical⟩,
    ⟨quot_zero, fun _ => quot_diagonal, fun _ => diagonal_in_ball⟩, not_continuousAt_quot,
    fun h => ?_, fun X Y Z _ _ _ f hf => ⟨fun b => ?_, fun a => ?_⟩⟩
  · exact not_continuousAt_quot
      (h ℝ ℝ ℝ quot continuous_horizontal continuous_vertical).continuousAt
  · have h : Continuous fun x : X => (x, b) := continuous_id.prodMk continuous_const
    exact ⟨h, hf.comp h⟩
  · have h : Continuous fun y : Y => (a, y) := continuous_const.prodMk continuous_id
    exact ⟨h, hf.comp h⟩

/-! ### The shadow of a hyperbola -/

/-- The hyperbola `xy = 1`. -/
def hyperbola : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}

/-- It is the inverse image of the closed set `{1}`. -/
theorem isClosed_hyperbola : IsClosed hyperbola :=
  ((Lessons.Topology.ClosedTest.closedTest fun p : ℝ × ℝ => p.1 * p.2).2.1
    (continuous_fst.mul continuous_snd)) {1} isClosed_singleton

theorem shadow : Prod.fst '' hyperbola = {0}ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩ rfl
    exact zero_ne_one ((zero_mul b).symm.trans h)
  · exact fun hx => ⟨(x, 1 / x), mul_one_div_cancel hx, rfl⟩

theorem not_isClosed_shadow : ¬ IsClosed ({0}ᶜ : Set ℝ) := fun h =>
  not_isOpen_singleton (0 : ℝ) (isClosed_compl_iff.1 h)

/-- The sequence `1, 2, 3, …` has no limit. -/
theorem no_limit : ¬ ∃ y : ℝ, ConvergesTo (fun n : ℕ => (n : ℝ) + 1) y := by
  rintro ⟨y, h⟩
  obtain ⟨N, hN⟩ := h (Iio (y + 1)) isOpen_Iio (lt_add_one y)
  obtain ⟨m, hm⟩ := exists_nat_gt y
  have h1 : ((max N m : ℕ) : ℝ) + 1 < y + 1 := hN _ (le_max_left N m)
  have h2 : (m : ℝ) ≤ (max N m : ℕ) := Nat.cast_le.2 (le_max_right N m)
  linarith

theorem first_limit : ConvergesTo (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 := by
  intro U hU h0
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N, fun n hn => hrU ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN
  have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
  linarith

/-- Certifies `top.built.false-closed-projection.witness`. The hyperbola is closed, its projection
is `ℝ` without `0`, and this set is not closed; so the claim is false. The points `(1/n, n)`,
written with `n + 1` for `n = 0, 1, …`, lie on it; the first coordinates tend to `0`, the second
ones have no limit, and no point lies above `0`. The projection `X × Y → X` is closed for all `X`
if and only if `Y` is compact, by the cited theorem with the factors exchanged. -/
theorem false_closed_projection :
    (Continuous (fun p : ℝ × ℝ => p.1 * p.2) ∧ IsClosed hyperbola) ∧
    (Prod.fst '' hyperbola = {0}ᶜ ∧ ¬ IsClosed (Prod.fst '' hyperbola)) ∧
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
      IsClosedMap (Prod.fst : X × Y → X)) ∧
    ((∀ n : ℕ, (1 / ((n : ℝ) + 1), (n : ℝ) + 1) ∈ hyperbola) ∧
      ConvergesTo (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 ∧
      (¬ ∃ y : ℝ, ConvergesTo (fun n : ℕ => (n : ℝ) + 1) y) ∧
      ¬ ∃ y, (0, y) ∈ hyperbola) ∧
    ∀ (Y : Type u) [TopologicalSpace Y],
      (∀ (X : Type u) [TopologicalSpace X], IsClosedMap (Prod.fst : X × Y → X)) ↔
        CompactSpace Y := by
  have hn : ¬ IsClosed (Prod.fst '' hyperbola) := shadow ▸ not_isClosed_shadow
  refine ⟨⟨continuous_fst.mul continuous_snd, isClosed_hyperbola⟩, ⟨shadow, hn⟩,
    fun h => hn (h ℝ ℝ _ isClosed_hyperbola),
    ⟨fun n => one_div_mul_cancel (by positivity), first_limit, no_limit, ?_⟩, fun Y _ => ?_⟩
  · rintro ⟨y, h⟩
    exact zero_ne_one ((zero_mul y).symm.trans h)
  · rw [CompactSpaces.ClosedProjection.criterion Y]
    refine forall₂_congr fun X _ => ⟨fun h => ?_, fun h => ?_⟩
    · exact h.comp (Homeomorph.prodComm Y X).isClosedMap
    · exact h.comp (Homeomorph.prodComm X Y).isClosedMap

end Arche.Lessons.First.W4Topology.ProductFailures
