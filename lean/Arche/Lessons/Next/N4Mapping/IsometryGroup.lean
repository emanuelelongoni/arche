import Arche.Lessons.Next.N4Mapping.Ascoli
import Arche.Lessons.CompactSpaces.Isometry

/-!
The maps of a nonempty compact metric space to itself that keep all distances form a compact group, and
each of them has a repetition near the identity, with a bound for the number of repetitions that is the
same for all.
-/

open Set Filter Topology

namespace Arche.Lessons.Next.N4Mapping.IsometryGroup

open Ascoli (CommonMargin values)

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- The maps that keep distances, as a subset of `C(X, X)`. -/
def isos (X : Type*) [MetricSpace X] : Set C(X, X) := {f | ∀ x y, dist (f x) (f y) = dist x y}

/-- `Iso(X)` with the distance of `C(X, X)`, the greatest distance of two values. -/
abbrev Iso (X : Type*) [MetricSpace X] : Type _ := isos X

omit [CompactSpace X] in
/-- Every map that keeps distances is continuous, so `Iso(X)` contains all of them. -/
theorem all_maps (f : X → X) (hf : ∀ x y, dist (f x) (f y) = dist x y) : ∃ g : Iso X, ⇑g.1 = f :=
  ⟨⟨⟨f, Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => by rwa [hf]⟩⟩, hf⟩, rfl⟩

/-! ### Step 1: a group -/

omit [CompactSpace X] in
theorem injective (f : Iso X) : Function.Injective f.1 := fun x y h =>
  dist_eq_zero.1 (by rw [← f.2 x y, h, dist_self])

/-- By `x.top.compact.isometry.solution` a map that keeps distances is surjective. -/
theorem surjective (f : Iso X) : Function.Surjective f.1 :=
  (CompactSpaces.Isometry.solution f.1 f.2).1

/-- The inverse map. -/
noncomputable def back (f : Iso X) : X → X := Function.surjInv (surjective f)

theorem apply_back (f : Iso X) (x : X) : f.1 (back f x) = x := Function.surjInv_eq (surjective f) x

/-- Step 1: the inverse keeps distances too. -/
theorem back_dist (f : Iso X) (x y : X) : dist (back f x) (back f y) = dist x y := by
  rw [← f.2, apply_back, apply_back]

/-- Step 1: `Iso(X)` is a group; the product is the composition. -/
noncomputable instance : Group (Iso X) where
  mul f g := ⟨f.1.comp g.1, fun x y => (f.2 _ _).trans (g.2 x y)⟩
  one := ⟨ContinuousMap.id X, fun _ _ => rfl⟩
  inv f := ⟨⟨back f, Metric.continuous_iff.2 fun x ε hε =>
    ⟨ε, hε, fun y hy => by rwa [back_dist]⟩⟩, back_dist f⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := Subtype.ext (ContinuousMap.ext fun x => injective f (apply_back f (f.1 x)))

theorem mul_apply (f g : Iso X) (x : X) : (f * g).1 x = f.1 (g.1 x) := rfl

theorem one_apply (x : X) : (1 : Iso X).1 x = x := rfl

theorem apply_inv (f : Iso X) (x : X) : f.1 (f⁻¹.1 x) = x := apply_back f x

theorem pow_apply (f : Iso X) (n : ℕ) (x : X) : (f ^ n).1 x = f.1^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, ih, Function.iterate_succ_apply']

/-! ### Step 2: compact -/

omit [CompactSpace X] in
/-- Step 2: keeping distances is a common margin. -/
theorem margin (x : X) : CommonMargin (isos X) x := fun ε hε =>
  ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun y hy f hf => by
    rw [hf]; exact hy⟩

omit [CompactSpace X] in
/-- Step 2: the condition passes to limits. -/
theorem isos_closed : IsClosed (isos X) := by
  simp only [isos, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const

/-- Step 2: `Iso(X)` is compact, by the theorem of Ascoli. -/
theorem isos_compact [Nonempty X] : IsCompact (isos X) := by
  have h := (Ascoli.ascoli (isos X)).1.2 ⟨margin, fun x => isClosed_closure.isCompact⟩
  rwa [isos_closed.closure_eq] at h

/-! ### Step 3: composition and inverse are continuous -/

/-- Step 3: the estimate for composites. -/
theorem dist_mul_le (f f' g g' : Iso X) : dist (f * g) (f' * g') ≤ dist g g' + dist f f' := by
  refine (dist_triangle _ (f * g') _).trans (add_le_add ?_ ?_)
  · refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
    change dist (f.1 (g.1 x)) (f.1 (g'.1 x)) ≤ _
    rw [f.2]
    exact ContinuousMap.dist_apply_le_dist (f := g.1) (g := g'.1) x
  · exact (ContinuousMap.dist_le dist_nonneg).2 fun x =>
      ContinuousMap.dist_apply_le_dist (f := f.1) (g := f'.1) (g'.1 x)

/-- Step 3: with `x = f y` the inverses differ at `x` by as much as the maps at `y`. -/
theorem dist_inv_apply (f g : Iso X) (y : X) :
    dist (f⁻¹.1 (f.1 y)) (g⁻¹.1 (f.1 y)) = dist (g.1 y) (f.1 y) := by
  have h : f⁻¹.1 (f.1 y) = y := injective f (apply_inv f _)
  rw [h, ← g.2, apply_inv]

/-- Step 3: taking inverses keeps the distance `D`. -/
theorem dist_inv (f g : Iso X) : dist f⁻¹ g⁻¹ = dist f g := by
  have le (f g : Iso X) : dist f⁻¹ g⁻¹ ≤ dist f g := by
    refine (ContinuousMap.dist_le dist_nonneg).2 fun x => ?_
    obtain ⟨y, rfl⟩ := surjective f x
    rw [dist_inv_apply, dist_comm]
    exact ContinuousMap.dist_apply_le_dist (f := f.1) (g := g.1) y
  exact le_antisymm (le f g) (by simpa using le f⁻¹ g⁻¹)

theorem continuous_mul' : Continuous fun q : Iso X × Iso X => q.1 * q.2 := by
  rw [Metric.continuous_iff]
  rintro ⟨f', g'⟩ ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rintro ⟨f, g⟩ hd
  rw [Prod.dist_eq, max_lt_iff] at hd
  linarith [dist_mul_le f f' g g', hd.1, hd.2]

theorem continuous_inv' : Continuous fun f : Iso X => f⁻¹ :=
  Metric.continuous_iff.2 fun g ε hε => ⟨ε, hε, fun f hf => by rwa [dist_inv]⟩

/-! ### Step 4: a repetition near the identity -/

/-- Step 4: part (b), with two of `N + 1` powers in one of `N` small sets. -/
theorem repetition [Nonempty X] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ f : Iso X, ∃ n, 1 ≤ n ∧ n ≤ N ∧ ∀ x, dist (f.1^[n] x) x < ε := by
  have : CompactSpace (Iso X) := isCompact_iff_compactSpace.1 isos_compact
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun c : Iso X => Metric.ball c (ε / 3))
    (fun _ => Metric.isOpen_ball)
    fun c _ => mem_iUnion.2 ⟨c, Metric.mem_ball_self (by linarith)⟩
  refine ⟨s.card, fun f => ?_⟩
  choose c hc hb using fun i : ℕ => mem_iUnion₂.1 (hs (mem_univ (f ^ i)))
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (s.card + 1)) (t := s) (by simp) (f := c) fun i _ => hc i
  rw [Finset.mem_range] at hi hj
  -- two powers in the same ball, the first one with the smaller exponent
  have key {i j : ℕ} (hij : i < j) (heq : c i = c j) (x : X) : dist (f.1^[j - i] x) x < ε := by
    have h1 : dist (f ^ i) (c i) < ε / 3 := hb i
    have h2 : dist (f ^ j) (c i) < ε / 3 := heq ▸ hb j
    have h3 : dist ((f ^ i).1 x) ((f ^ j).1 x) ≤ dist (f ^ i) (f ^ j) :=
      ContinuousMap.dist_apply_le_dist (f := (f ^ i).1) (g := (f ^ j).1) x
    have h4 : (f ^ j).1 x = (f ^ i).1 ((f ^ (j - i)).1 x) := by
      rw [← mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
    rw [h4, (f ^ i).2, pow_apply, dist_comm x] at h3
    linarith [dist_triangle_right (f ^ i) (f ^ j) (c i)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨j - i, by omega, by omega, key h heq⟩
  · exact ⟨i - j, by omega, by omega, key h heq.symm⟩

/-- `top.mapping.isometry-group.proof`. `Iso X` is the set of all maps `X → X` that keep distances, with
the greatest distance of two values. (a) Under composition it is a group (the instance above, whose
product, unit and inverse are described here); it is compact, and composition and inverse are continuous.
(b) For `ε > 0` there is an `N` such that each `f` has a repetition `f^n` with `1 ≤ n ≤ N` that moves
every point by less than `ε`. -/
theorem isometry_group (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ((∀ f : X → X, (∀ x y, dist (f x) (f y) = dist x y) ↔ ∃ g : Iso X, ⇑g.1 = f) ∧
      ∀ f g : Iso X, IsGreatest (range fun x => dist (f.1 x) (g.1 x)) (dist f g)) ∧
    ((∀ f g : Iso X, ⇑(f * g).1 = f.1 ∘ g.1) ∧ ⇑(1 : Iso X).1 = id ∧
      (∀ f : Iso X, ⇑f.1 ∘ f⁻¹.1 = id ∧ ⇑f⁻¹.1 ∘ f.1 = id) ∧
      CompactSpace (Iso X) ∧ (Continuous fun q : Iso X × Iso X => q.1 * q.2) ∧
      Continuous fun f : Iso X => f⁻¹) ∧
    ∀ ε > 0, ∃ N : ℕ, ∀ f : Iso X, ∃ n, 1 ≤ n ∧ n ≤ N ∧ ∀ x, dist (f.1^[n] x) x < ε :=
  ⟨⟨fun f => ⟨all_maps f, by rintro ⟨g, rfl⟩; exact g.2⟩,
      fun f g => CompactFilms.dist_greatest f.1 g.1⟩,
    ⟨fun _ _ => rfl, rfl, fun f => ⟨funext (apply_inv f), funext fun x => injective f (apply_inv f _)⟩,
      isCompact_iff_compactSpace.1 isos_compact, continuous_mul', continuous_inv'⟩,
    fun _ => repetition⟩

end Arche.Lessons.Next.N4Mapping.IsometryGroup
