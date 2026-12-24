import Arche.Lessons.Fibrations.Shared
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-! Step 1 of top.fibrations.low-spheres.proof: a map of a cube is close to a map that is affine on
the simplices of a triangulation. The triangulation is the standard one: divide the cube into equal
small cubes, and each small cube into simplices according to the order of the coordinates. -/

namespace Arche.Lessons.Fibrations.AffineApproximation
open Set Topology MeasureTheory Shared
open scoped unitInterval
noncomputable section

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The simplex in the small cube at `c` in which the coordinates of `t - c` have the order `τ`. -/
def simplex (c : Fin k → ℤ) (τ : Equiv.Perm (Fin k)) : Set (Fin k → ℝ) :=
  {t | (∀ i, (c i : ℝ) ≤ t i ∧ t i ≤ c i + 1) ∧
    ∀ i j, i ≤ j → t (τ j) - c (τ j) ≤ t (τ i) - c (τ i)}

/-- The vertices of the simplex: from `c` go one step in the directions `τ 0`, `τ 1`, … -/
def vertex (c : Fin k → ℤ) (τ : Equiv.Perm (Fin k)) (r : ℕ) : Fin k → ℤ :=
  fun i => c i + if (τ.symm i : ℕ) < r then 1 else 0

/-- The affine function on the simplex with the values `V` at the vertices. -/
def affine (V : (Fin k → ℤ) → E) (c : Fin k → ℤ) (τ : Equiv.Perm (Fin k)) (t : Fin k → ℝ) : E :=
  V (vertex c τ 0) + ∑ j : Fin k, (t (τ j) - c (τ j)) •
    (V (vertex c τ (j + 1)) - V (vertex c τ j))

/-- One formula for all simplices: the mean of the values at the points `⌊t + u⌋`. -/
def pl (V : (Fin k → ℤ) → E) (t : Fin k → ℝ) : E :=
  ∫ u in Ico (0 : ℝ) 1, V fun i => ⌊t i + u⌋

omit [NormedSpace ℝ E] in
lemma telescope (a : ℕ → E) (r n : ℕ) :
    ∑ j ∈ Finset.range n, (if j < r then a (j + 1) - a j else 0) = a (min r n) - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [min_eq_right h.le, min_eq_right h]; abel
    · rw [min_eq_left (not_lt.1 h), min_eq_left (by omega)]; abel

omit [NormedSpace ℝ E] in
/-- For `t` in the simplex, `⌊t + u⌋` is one of its vertices. -/
lemma floor_vertex (V : (Fin k → ℤ) → E) {c : Fin k → ℤ} {τ : Equiv.Perm (Fin k)} {t : Fin k → ℝ}
    (ht : t ∈ simplex c τ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    V (fun i => ⌊t i + u⌋) = V (vertex c τ 0) + ∑ j : Fin k,
      (Ici (1 - (t (τ j) - c (τ j)))).indicator
        (fun _ => V (vertex c τ (j + 1)) - V (vertex c τ j)) u := by
  classical
  let P : ℕ → Prop := fun j => ∃ h : j < k, 1 - (t (τ ⟨j, h⟩) - c (τ ⟨j, h⟩)) ≤ u
  have ex : ∃ r, ¬ P r := ⟨k, fun ⟨h, _⟩ => lt_irrefl _ h⟩
  let r := Nat.find ex
  have hr (j : ℕ) : j < r ↔ P j := by
    refine ⟨fun h => not_not.1 (Nat.find_min ex h), fun ⟨h, hj⟩ => ?_⟩
    by_contra hn
    have hn : r ≤ j := not_lt.1 hn
    refine Nat.find_spec ex ⟨hn.trans_lt h, le_trans ?_ hj⟩
    have := ht.2 ⟨r, hn.trans_lt h⟩ ⟨j, h⟩ hn
    linarith
  have hrk : r ≤ k := Nat.find_min' ex fun ⟨h, _⟩ => lt_irrefl _ h
  have e : (fun i => ⌊t i + u⌋) = vertex c τ r := by
    funext i
    have b := ht.1 i
    have q : (τ.symm i : ℕ) < r ↔ 1 - (t i - c i) ≤ u := by
      rw [hr]
      simp [P]
    rw [vertex, Int.floor_eq_iff]
    split_ifs with h
    · have := q.1 h
      push_cast
      constructor <;> linarith [hu.2]
    · have := fun h' => h (q.2 h')
      push_cast
      constructor <;> linarith [hu.1, not_le.1 this]
  rw [e]
  have s := telescope (fun j => V (vertex c τ j)) r k
  rw [min_eq_left hrk, Finset.sum_range] at s
  rw [← sub_eq_iff_eq_add', ← s]
  refine Finset.sum_congr rfl fun j _ => ?_
  have q : (j : ℕ) < r ↔ u ∈ Ici (1 - (t (τ j) - c (τ j))) := by
    rw [hr]
    simp [P]
  by_cases h : (j : ℕ) < r
  · rw [ite_eq_left h, indicator_of_mem (q.1 h)]
  · rw [ite_eq_right h, indicator_of_notMem fun h' => h (q.2 h')]

omit [NormedSpace ℝ E] in
lemma integrable_simplex (V : (Fin k → ℤ) → E) {c : Fin k → ℤ} {τ : Equiv.Perm (Fin k)}
    {t : Fin k → ℝ} (ht : t ∈ simplex c τ) :
    IntegrableOn (fun u : ℝ => V fun i => ⌊t i + u⌋) (Ico 0 1) := by
  refine IntegrableOn.congr_fun ?_ (fun u hu => (floor_vertex V ht hu).symm) measurableSet_Ico
  refine Integrable.add (integrable_const _) (integrable_finsetSum _ fun j _ => ?_)
  exact (integrable_const _).indicator measurableSet_Ici

/-- The function `pl V` is affine on each simplex and has the values `V` at the vertices. -/
theorem pl_affine [CompleteSpace E] (V : (Fin k → ℤ) → E) {c : Fin k → ℤ} {τ : Equiv.Perm (Fin k)}
    {t : Fin k → ℝ} (ht : t ∈ simplex c τ) : pl V t = affine V c τ t := by
  rw [pl, setIntegral_congr_fun measurableSet_Ico fun u hu => floor_vertex V ht hu,
    integral_add (integrable_const _)
      (integrable_finsetSum _ fun j _ => (integrable_const _).indicator measurableSet_Ici),
    integral_finsetSum _ fun j _ => (integrable_const _).indicator measurableSet_Ici]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have b := ht.1 (τ j)
    rw [setIntegral_indicator measurableSet_Ici, setIntegral_const]
    have e : Ico (0 : ℝ) 1 ∩ Ici (1 - (t (τ j) - c (τ j))) = Ico (1 - (t (τ j) - c (τ j))) 1 := by
      ext u
      simp only [mem_inter_iff, mem_Ico, mem_Ici]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨by linarith, h'⟩, h⟩
    rw [e, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
    congr 1
    ring

lemma isClosed_simplex (c : Fin k → ℤ) (τ : Equiv.Perm (Fin k)) : IsClosed (simplex c τ) := by
  simp only [simplex, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun i => ?_).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  · exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  · exact isClosed_le (by fun_prop) (by fun_prop)

lemma affine_continuous (V : (Fin k → ℤ) → E) (c : Fin k → ℤ) (τ : Equiv.Perm (Fin k)) :
    Continuous (affine V c τ) := by
  unfold affine
  fun_prop

/-- The simplices cover the large cube. -/
lemma cover {m : ℕ} (hm : 0 < m) {t : Fin k → ℝ} (ht : ∀ i, 0 ≤ t i ∧ t i ≤ m) :
    ∃ (c : Fin k → Fin m) (τ : Equiv.Perm (Fin k)), t ∈ simplex (fun i => (c i : ℤ)) τ := by
  have lt (i) : min ⌊t i⌋₊ (m - 1) < m := by omega
  let c : Fin k → Fin m := fun i => ⟨min ⌊t i⌋₊ (m - 1), lt i⟩
  let f : Fin k → ℝ := fun i => -(t i - ((c i : ℕ) : ℤ))
  refine ⟨c, Tuple.sort f, fun i => ?_, fun i j h => ?_⟩
  · have h1 : (((c i : ℕ) : ℤ) : ℝ) = min (⌊t i⌋₊ : ℝ) ((m : ℝ) - 1) := by
      simp only [c]
      push_cast [Nat.cast_sub (show 1 ≤ m from hm)]
      rfl
    rw [h1]
    have h2 := Nat.floor_le (ht i).1
    have h3 := Nat.lt_floor_add_one (t i)
    refine ⟨(min_le_left _ _).trans h2, ?_⟩
    rcases min_choice (⌊t i⌋₊ : ℝ) ((m : ℝ) - 1) with h | h <;> rw [h]
    · exact h3.le
    · linarith [(ht i).2]
  · have := Tuple.monotone_sort f h
    simp only [Function.comp_apply, f, neg_le_neg_iff] at this
    exact this

/-- The walls between the simplices are in finitely many hyperplanes: outside of them a point of
a simplex has a neighbourhood in the simplex. -/
lemma interior_simplex {c : Fin k → ℤ} {τ : Equiv.Perm (Fin k)} {t : Fin k → ℝ}
    (ht : t ∈ simplex c τ) (h1 : ∀ i, t i ≠ c i ∧ t i ≠ c i + 1)
    (h2 : ∀ i j, i ≠ j → t i - t j ≠ c i - c j) : simplex c τ ∈ 𝓝 t := by
  have o : IsOpen {s : Fin k → ℝ | (∀ i, (c i : ℝ) < s i ∧ s i < c i + 1) ∧
      ∀ i j, i < j → s (τ j) - c (τ j) < s (τ i) - c (τ i)} := by
    simp only [ofPred_and, ofPred_forall]
    refine (isOpen_iInter_of_finite fun i => ?_).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => ?_)
    · exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
    · exact isOpen_lt (by fun_prop) (by fun_prop)
  refine Filter.mem_of_superset (o.mem_nhds ⟨fun i => ?_, fun i j h => ?_⟩) fun s hs => ?_
  · exact ⟨(ht.1 i).1.lt_of_ne' (h1 i).1, (ht.1 i).2.lt_of_ne (h1 i).2⟩
  · refine (ht.2 i j h.le).lt_of_ne fun e => h2 (τ j) (τ i) (τ.injective.ne h.ne') (by linarith)
  · refine ⟨fun i => ⟨(hs.1 i).1.le, (hs.1 i).2.le⟩, fun i j h => ?_⟩
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hs.2 i j h).le

/-- A point of the cube as a point of `ℝ^k`. -/
def real (x : Fin k → I) : Fin k → ℝ := fun i => x i

@[fun_prop] lemma real_continuous : Continuous (real : (Fin k → I) → Fin k → ℝ) := by
  unfold real; fun_prop

/-- A triangulation of the cube: finitely many sets, here simplices, that cover it. Their walls are
in finitely many hyperplanes. -/
structure Triangulation (k : ℕ) where
  ι : Type
  κ : Type
  finι : Finite ι
  finκ : Finite κ
  T : ι → Set (Fin k → ℝ)
  wall : κ → (Fin k → ℝ) →ₗ[ℝ] ℝ
  level : κ → ℝ
  cover : ∀ x : Fin k → I, ∃ i, real x ∈ T i
  wall_ne : ∀ w, wall w ≠ 0
  inner : ∀ i, ∀ y ∈ T i, (∀ w, wall w y ≠ level w) → T i ∈ 𝓝 y

/-- `g` is affine on each simplex. -/
def AffineOn (𝒯 : Triangulation k) (g : (Fin k → I) → E) : Prop :=
  ∀ i, ∃ (b : E) (L : (Fin k → ℝ) →ₗ[ℝ] E), ∀ x, real x ∈ 𝒯.T i → g x = b + L (real x)

/-- A coordinate as a linear function. -/
def coord (j : Fin k) : (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j

@[simp] lemma coord_apply (j : Fin k) (y : Fin k → ℝ) : coord j y = y j := rfl

/-- The standard triangulation with small cubes of the side `1 / m`. -/
def grid (k : ℕ) {m : ℕ} (hm : 0 < m) : Triangulation k where
  ι := (Fin k → Fin m) × Equiv.Perm (Fin k)
  κ := (Fin k × Fin (m + 1)) ⊕ {p : Fin k × Fin k // p.1 ≠ p.2} × Fin m × Fin m
  finι := inferInstance
  finκ := inferInstance
  T i := {y | (fun j => (m : ℝ) * y j) ∈ simplex (fun j => (i.1 j : ℤ)) i.2}
  wall := Sum.elim (fun w => (m : ℝ) • coord w.1)
    fun w => (m : ℝ) • (coord w.1.1.1 - coord w.1.1.2)
  level := Sum.elim (fun w => (w.2 : ℕ)) fun w => ((w.2.1 : ℕ) : ℝ) - (w.2.2 : ℕ)
  cover x := by
    have b (i) : 0 ≤ (m : ℝ) * real x i ∧ (m : ℝ) * real x i ≤ m :=
      ⟨mul_nonneg m.cast_nonneg (x i).2.1, mul_le_of_le_one_right m.cast_nonneg (x i).2.2⟩
    obtain ⟨c, τ, h⟩ := AffineApproximation.cover hm b
    exact ⟨(c, τ), h⟩
  wall_ne := by
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rintro (w | w) h
    · have := LinearMap.congr_fun h (Pi.single w.1 1)
      simp [hm'] at this
    · have := LinearMap.congr_fun h (Pi.single w.1.1.1 1)
      simp [hm', w.1.2.symm] at this
  inner i y hy h := by
    have c : Continuous fun y : Fin k → ℝ => fun j => (m : ℝ) * y j := by fun_prop
    refine c.continuousAt.preimage_mem_nhds (interior_simplex hy (fun j => ⟨?_, ?_⟩) ?_)
    · simpa using h (.inl (j, ⟨i.1 j, by omega⟩))
    · simpa using h (.inl (j, ⟨i.1 j + 1, by omega⟩))
    · intro j l hjl
      have := h (.inr (⟨(j, l), hjl⟩, i.1 j, i.1 l))
      simpa [mul_sub] using this

/-- top.fibrations.low-spheres.proof, Step 1: a map `f` of a cube is as close as we want to a map
`g` that is affine on the simplices of a triangulation. If `f` is constant on the border, `g` has
the same value there. -/
theorem approximate [CompleteSpace E] (f : C(Fin k → I, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (𝒯 : Triangulation k) (g : C(Fin k → I, E)), AffineOn 𝒯 g ∧ (∀ x, ‖g x - f x‖ ≤ ε) ∧
      ∀ e, (∀ x ∈ Cube.boundary (Fin k), f x = e) → ∀ x ∈ Cube.boundary (Fin k), g x = e := by
  obtain ⟨δ, hδ, unif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨m, hm1⟩ := exists_nat_gt (1 / δ)
  have hm : (0 : ℝ) < m := lt_trans (by positivity) hm1
  have hm0 : 0 < m := by exact_mod_cast hm
  let pt : (Fin k → ℤ) → Fin k → I := fun w i => projIcc 0 1 zero_le_one (w i / m : ℝ)
  let V : (Fin k → ℤ) → E := fun w => f (pt w)
  let g : (Fin k → I) → E := fun x => pl V fun j => m * real x j
  let 𝒯 := grid k hm0
  have ga (i : (Fin k → Fin m) × Equiv.Perm (Fin k)) (x) (hx : real x ∈ 𝒯.T i) :
      g x = affine V (fun j => (i.1 j : ℤ)) i.2 fun j => m * real x j := pl_affine V hx
  have cg : Continuous g := by
    have := 𝒯.finι
    have l : LocallyFinite fun i => real ⁻¹' 𝒯.T i := locallyFinite_of_finite _
    refine l.continuous (iUnion_eq_univ_iff.2 𝒯.cover) (fun (i : (Fin k → Fin m) × Equiv.Perm (Fin k)) => ?_) fun (i : (Fin k → Fin m) × Equiv.Perm (Fin k)) => ?_
    · exact (isClosed_simplex (fun j => (i.1 j : ℤ)) i.2).preimage
        (f := fun x : Fin k → I => fun j => (m : ℝ) * real x j) (by fun_prop)
    · refine ContinuousOn.congr (Continuous.continuousOn ?_) fun x hx => ga i x hx
      exact (affine_continuous V _ i.2).comp (by fun_prop)
  have mean (x : Fin k → I) (s : Set E) (hs : Convex ℝ s) (hs' : IsClosed s)
      (h : ∀ u ∈ Ico (0 : ℝ) 1, V (fun i => ⌊m * real x i + u⌋) ∈ s) : g x ∈ s := by
    obtain ⟨i, hi⟩ := 𝒯.cover x
    have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
    exact Convex.integral_mem hs hs' ((ae_restrict_iff' measurableSet_Ico).2 (.of_forall h))
      (integrable_simplex V hi)
  refine ⟨𝒯, ⟨g, cg⟩, fun (i : (Fin k → Fin m) × Equiv.Perm (Fin k)) => ?_, fun x => ?_, fun e he x hx => ?_⟩
  · refine ⟨affine V (fun j => (i.1 j : ℤ)) i.2 0, ∑ j : Fin k, ((m : ℝ) •
      coord (i.2 j)).smulRight
        (V (vertex (fun j => (i.1 j : ℤ)) i.2 (j + 1)) -
          V (vertex (fun j => (i.1 j : ℤ)) i.2 j)), fun x hx => (ga i x hx).trans ?_⟩
    simp only [affine, LinearMap.sum_apply, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, coord_apply, smul_eq_mul,
      Pi.zero_apply]
    rw [← add_smul]
    congr 1
    ring
  · rw [← dist_eq_norm, ← Metric.mem_closedBall]
    refine mean x _ (convex_closedBall _ _) Metric.isClosed_closedBall fun u hu => ?_
    refine Metric.mem_closedBall.2 (unif ?_).le
    refine (dist_pi_lt_iff hδ).2 fun i => ?_
    have a : dist (pt (fun i => ⌊m * real x i + u⌋) i) (x i) ≤
        |(⌊m * real x i + u⌋ : ℝ) / m - x i| := by
      conv_lhs => rw [← projIcc_val zero_le_one (x i)]
      exact abs_projIcc_sub_projIcc zero_le_one
    refine a.trans_lt (lt_of_le_of_lt (b := 1 / (m : ℝ)) ?_ ((div_lt_comm₀ hδ hm).1 hm1))
    have h1 := Int.floor_le (m * real x i + u)
    have h2 := Int.lt_floor_add_one (m * real x i + u)
    have h3 : (⌊m * real x i + u⌋ : ℝ) / m - x i = (⌊m * real x i + u⌋ - m * real x i) / m := by
      field_simp
      rfl
    rw [h3, abs_div, abs_of_pos hm]
    gcongr
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  · refine mean x {e} (convex_singleton e) isClosed_singleton fun u hu => he _ ?_
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, hi.imp (fun h => ?_) fun h => ?_⟩
    · have : ⌊m * real x i + u⌋ = 0 := by
        rw [Int.floor_eq_iff]
        simp [real, h, hu.1, hu.2]
      simp [pt, this]
    · have : ⌊m * real x i + u⌋ = m := by
        rw [Int.floor_eq_iff]
        simp [real, h, hu.1, hu.2]
      simp [pt, this, hm.ne']

end
end Arche.Lessons.Fibrations.AffineApproximation
