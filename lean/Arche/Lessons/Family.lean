import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compact-open evaluation and a moving sensor. Ordinary products throughout.
Chapter 5 writes the point first in its proof of Theorem 5.6. -/
namespace Arche.MapFamily
open Set
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pull back, shrink by Theorem 2.19, then protect the whole closure. -/
theorem rectangle [WeaklyLocallyCompactSpace X] [T2Space X]
    (x : X) (f : C(X, Y)) (U : Set Y) (h : IsOpen U) (hx : f x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ f ⁻¹' U ∧
      IsOpen (V ×ˢ {g : C(X, Y) | MapsTo g (closure V) U}) ∧
      (x, f) ∈ V ×ˢ {g : C(X, Y) | MapsTo g (closure V) U} ∧
      MapsTo (fun p : X × C(X, Y) => p.2 p.1)
        (V ×ˢ {g : C(X, Y) | MapsTo g (closure V) U}) U := by
  have pre := h.preimage f.continuous
  obtain ⟨V, ho, hv, inside, compact⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_singleton (x := x)) pre
      (singleton_subset_iff.mpr hx)
  have opens := ContinuousMap.isOpen_setOfPred_mapsTo compact h
  have here := singleton_subset_iff.mp hv
  refine ⟨V, ho, here, compact, inside, ho.prod opens, ⟨here, fun _ hy => inside hy⟩, ?_⟩
  rintro ⟨y, g⟩ ⟨hy, hg⟩
  exact hg (subset_closure hy)

/-- The rectangles lie in the inverse image of the prescribed open. -/
theorem evaluate [WeaklyLocallyCompactSpace X] [T2Space X] :
    Continuous (fun p : X × C(X, Y) => p.2 p.1) := by
  refine continuous_def.mpr fun U h => isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨x, f⟩ hx
  obtain ⟨_, _, _, _, _, ho, here, lands⟩ := rectangle x f U h hx
  exact Filter.mem_of_superset (ho.mem_nhds here) (fun _ hy => lands hy)

/-- Hold the setting still, keeping the point as first argument of g. -/
def rows (g : C(X × Z, Y)) (z : Z) : C(X, Y) :=
  ⟨fun x => g (x, z), g.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Pull a subbasic open back to Z. The tube surrounds all of K at once. -/
theorem split (g : C(X × Z, Y)) : Continuous (rows g) := by
  refine ContinuousMap.continuous_compactOpen.mpr fun K hc U ho => isOpen_iff_mem_nhds.mpr ?_
  intro z hz
  have slice : K ×ˢ {z} ⊆ g ⁻¹' U := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    change w = z at hw
    subst w
    exact hz hx
  obtain ⟨V, W, _, hw, hv, here, inside⟩ :=
    generalized_tube_lemma hc isCompact_singleton (ho.preimage g.continuous) slice
  refine Filter.mem_of_superset (hw.mem_nhds (singleton_subset_iff.mp here)) ?_
  intro w h x hx
  exact inside (Set.mk_mem_prod (hv hx) h)

/-- Evaluate a continuous family by pairing the point with the selected function. -/
theorem joinFamily [WeaklyLocallyCompactSpace X] [T2Space X]
    {a : Z → C(X, Y)} (h : Continuous a) :
    Continuous (fun p : X × Z => a p.2 p.1) :=
  evaluate.comp (continuous_fst.prodMk (h.comp continuous_snd))

/-- The order used by a reader who was given the function first. -/
theorem functionFirst [WeaklyLocallyCompactSpace X] [T2Space X] :
    Continuous (fun p : C(X, Y) × X => p.1 p.2) :=
  evaluate.comp (continuous_snd.prodMk continuous_fst)

/-- Defining the value at (0,0) to be 0 agrees with Lean's division there. -/
noncomputable def sensor (t : ℝ) : C(ℝ, ℝ) where
  toFun x := 2*t*x / (t^2 + x^2)
  continuous_toFun := by
    by_cases h : t = 0
    · simp [h, continuous_const]
    · refine Continuous.div ?_ ?_
        (fun _ => (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne')
      · exact continuous_const.mul continuous_id
      · exact continuous_const.add (continuous_id.pow 2)

theorem atOrigin : sensor 0 0 = 0 := by simp [sensor]

@[instance_reducible] def pointwise (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace C(X, Y) :=
  .induced (fun f : C(X, Y) => (f : X → Y)) inferInstance

theorem pointTest (a : Z → C(X, Y)) :
    Continuous[_, pointwise X Y] a ↔ ∀ x : X, Continuous (fun z => a z x) :=
  continuous_induced_rng.trans continuous_pi_iff

theorem fixedSensor : Continuous[_, pointwise ℝ ℝ] sensor := by
  refine (pointTest sensor).mpr fun x => ?_
  by_cases h : x = 0
  · simp [sensor, h, continuous_const]
  · change Continuous (fun t : ℝ => 2*t*x / (t^2 + x^2))
    refine Continuous.div ?_ ?_
      (fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne')
    · exact (continuous_const.mul continuous_id).mul continuous_const
    · exact (continuous_id.pow 2).add continuous_const

theorem moving {t : ℝ} (h : t ≠ 0) : sensor t t = 1 := by
  change 2*t*t / (t^2 + t^2) = 1
  apply (div_eq_one_iff_eq (by positivity)).mpr
  ring

theorem noRoom : ({0} : Set ℝ) ∉ 𝓝 (0 : ℝ) := by
  intro h
  obtain ⟨_, _, ⟨ha, hb⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨t, ht, ht'⟩ := exists_between hb
  exact ht.ne' (sub ⟨ha.trans ht, ht'⟩)

theorem jump : ¬ ContinuousAt (fun t : ℝ => sensor t t) 0 := by
  have test : (fun t : ℝ => sensor t t) ⁻¹' Iio 1 = {0} := by
    ext t
    change sensor t t < 1 ↔ t = 0
    by_cases h : t = 0
    · simp [h, atOrigin]
    · simp [moving h, h]
  intro hc
  apply noRoom
  rw [← test]
  exact hc.preimage_mem_nhds (isOpen_Iio.mem_nhds (show sensor 0 0 < 1 by
    rw [atOrigin]
    exact zero_lt_one))

theorem pointwiseFails :
    letI : TopologicalSpace C(ℝ, ℝ) := pointwise ℝ ℝ
    ¬ ContinuousAt (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) (sensor 0, 0) := by
  let : TopologicalSpace C(ℝ, ℝ) := pointwise ℝ ℝ
  intro h
  have path : Continuous (fun t : ℝ => (sensor t, t)) := fixedSensor.prodMk continuous_id
  exact jump (h.comp (f := fun t => (sensor t, t)) path.continuousAt)

theorem detectJump (b : ℝ → C(ℝ, ℝ)) (discontinuous : ¬ ContinuousAt (fun t => b t t) 0) :
    ¬ ContinuousAt b 0 := by
  intro h
  have path : ContinuousAt (fun t : ℝ => (b t, t)) 0 := h.prodMk continuousAt_id
  exact discontinuous (functionFirst.continuousAt.comp (f := fun t => (b t, t)) path)

theorem failsCompactOpen : ¬ ContinuousAt sensor 0 := detectJump sensor jump

noncomputable def shift : ℝ → C(ℝ, ℝ) :=
  rows (⟨fun p : ℝ × ℝ => p.1 + p.2, continuous_fst.add continuous_snd⟩ : C(ℝ × ℝ, ℝ))

theorem returnToSensor : Continuous shift ∧
    Continuous (fun p : ℝ × ℝ => shift p.2 p.1) ∧
    (∀ t : ℝ, shift t t = 2 * t) ∧ Continuous (fun t : ℝ => shift t t) := by
  have family : Continuous shift := split _
  have log := joinFamily family
  exact ⟨family, log, fun t => (two_mul t).symm, log.comp (continuous_id.prodMk continuous_id)⟩

theorem singletonTest : IsCompact ({0} : Set ℝ) ∧ ({0} : Set ℝ) ∉ 𝓝 (0 : ℝ) :=
  ⟨isCompact_singleton, noRoom⟩

theorem pointwiseAnswer : ¬ IsOpen ({0} : Set ℝ) ∧
    Continuous[_, pointwise ℝ ℝ] sensor ∧ ¬ ContinuousAt (fun t : ℝ => sensor t t) 0 ∧
    (letI : TopologicalSpace C(ℝ, ℝ) := pointwise ℝ ℝ
     ¬ ContinuousAt (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) (sensor 0, 0) ∧
     ¬ Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2)) := by
  refine ⟨fun h => noRoom (h.mem_nhds rfl), fixedSensor, jump, ?_⟩
  let : TopologicalSpace C(ℝ, ℝ) := pointwise ℝ ℝ
  exact ⟨pointwiseFails, fun h => pointwiseFails h.continuousAt⟩

theorem transfer : Continuous shift ∧
    Continuous (fun p : ℝ × ℝ => shift p.2 p.1) ∧
    (∀ t : ℝ, shift t t = 2 * t) ∧ Continuous (fun t : ℝ => shift t t) ∧
    (∀ b : ℝ → C(ℝ, ℝ), ¬ ContinuousAt (fun t => b t t) 0 → ¬ ContinuousAt b 0) ∧
    ¬ ContinuousAt sensor 0 := by
  obtain ⟨family, log, value, diagonal⟩ := returnToSensor
  exact ⟨family, log, value, diagonal, detectJump, failsCompactOpen⟩

end Arche.MapFamily
