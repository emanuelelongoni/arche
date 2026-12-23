import Arche.Lessons.Approximation.Kronecker
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.Instances.AddCircle

/-! An injective immersion that is no embedding, and a condition under which it is one. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.Manifolds.IrrationalLine

/-- The torus `ℝ²/ℤ²`. -/
abbrev Torus := UnitAddCircle × UnitAddCircle

/-- The projection of the plane to the torus. -/
def π : ℝ × ℝ → Torus := Prod.map (↑) (↑)

/-- The line of slope `√2`. -/
def f (t : ℝ) : Torus := π (t, √2 * t)

lemma f_smooth : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ f := by
  have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => √2 * t := (contDiff_const.mul contDiff_id).contMDiff
  exact (AddCircle.contMDiff_coe 1 ∞).prodMk ((AddCircle.contMDiff_coe 1 ∞).comp h)

/-- The derivative of `t ↦ (t, √2 t)` is `(1, √2)`, and that of the projection is invertible. -/
lemma f_immersion (t : ℝ) : Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) f t) := by
  have h2 : HasDerivAt (fun s : ℝ => (s, √2 * s)) ((1 : ℝ), √2 * 1) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_id t).const_mul √2)
  have h3 := (AddCircle.hasMFDerivAt_prodMap_coe (p := 1) (q := 1) (t, √2 * t)).comp t
    h2.hasFDerivAt.hasMFDerivAt
  rw [show mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) f t = _ from h3.mfderiv]
  intro (a : ℝ) (b : ℝ) hab
  have h4 : a * 1 = b * 1 := congrArg Prod.fst hab
  rw [mul_one, mul_one] at h4
  exact h4

/-- If `f(s) = f(t)`, then `t - s` and `√2(t - s)` are integers. -/
lemma f_injective : Injective f := by
  intro s t h
  have key : ∀ a b : ℝ, (a : UnitAddCircle) = b → ∃ k : ℤ, (k : ℝ) = b - a := fun a b hab => by
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := b - a)).1 (by
      rw [AddCircle.coe_sub, hab, sub_self])
    exact ⟨k, by simpa using hk⟩
  obtain ⟨k, hk⟩ := key s t (congrArg Prod.fst h)
  obtain ⟨m, hm⟩ := key _ _ (congrArg Prod.snd h)
  by_contra hne
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.1 (by rw [← hk, Int.cast_zero])).symm
  exact (irrational_sqrt_two.mul_intCast hk0).ne_int m (by rw [hk, hm]; ring)

/-- The class of `(n, √2 n)` is the class of `(0, √2 n - m)`. -/
lemma f_int (n m : ℤ) : f n = π (0, n * √2 - m) := by
  have h1 : ((n : ℝ) : UnitAddCircle) = (0 : ℝ) := by
    rw [AddCircle.coe_zero, AddCircle.coe_eq_zero_iff]; exact ⟨n, by simp⟩
  have h2 : ((√2 * n : ℝ) : UnitAddCircle) = (n * √2 - m : ℝ) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp; ring⟩
  exact Prod.ext h1 h2

/-- The points `f(n_j)` with integers `n_j ≥ 1` that tend to `f(0)`. -/
lemma returns : ∃ n : ℕ → ℤ, (∀ j, 1 ≤ n j) ∧ Tendsto (fun j => f (n j)) atTop (𝓝 (f 0)) := by
  choose n m h1 h2 h3 using fun j : ℕ => Approximation.Kronecker.smallSteps irrational_sqrt_two
    (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)
  refine ⟨n, h1, ?_⟩
  have h4 : Tendsto (fun j => (n j : ℝ) * √2 - m j) atTop (𝓝 0) :=
    squeeze_zero (fun j => (h2 j).le) (fun j => (h3 j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hπ : Continuous π :=
    (AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1)
  have h5 := (hπ.tendsto (0, 0)).comp (tendsto_const_nhds (x := (0 : ℝ)).prodMk_nhds h4)
  have h6 : f 0 = π (0, 0) := by simp [f]
  rw [h6]
  exact h5.congr fun j => (f_int (n j) (m j)).symm

/-- `geo.manifolds.false-immersion.witness`. The line of slope `√2` on the torus is an injective
immersion. The points `f(n_j)` tend to `f(0)` with `n_j ≥ 1`, so the inverse map is not continuous
at `f(0)` and `f` is no embedding. -/
theorem irrationalLine :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ f ∧
    (∀ t, Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) f t)) ∧ Injective f ∧
    (∃ n : ℕ → ℤ, (∀ j, 1 ≤ n j) ∧ Tendsto (fun j => f (n j)) atTop (𝓝 (f 0)) ∧
      ¬ Tendsto (fun j => (n j : ℝ)) atTop (𝓝 0)) ∧
    ¬ Topology.IsEmbedding f := by
  obtain ⟨n, h1, h2⟩ := returns
  have h3 : ¬ Tendsto (fun j => (n j : ℝ)) atTop (𝓝 0) := fun h => by
    obtain ⟨j, hj⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
    exact absurd hj (not_lt.2 (by exact_mod_cast h1 j))
  exact ⟨f_smooth, f_immersion, f_injective, ⟨n, h1, h2, h3⟩,
    fun h => h3 (h.isInducing.tendsto_nhds_iff.2 h2)⟩

/-- What is true: an injective immersion that is proper, in particular one of a compact manifold,
is an embedding, because a proper map sends closed sets to closed sets. -/
theorem embedding_of_proper {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
    {g : M → N} (hg : ContMDiff I J ∞ g) (hi : Injective g)
    (hp : (∀ K : Set N, IsCompact K → IsCompact (g ⁻¹' K)) ∨ CompactSpace M) :
    Topology.IsEmbedding g := by
  have hp' : ∀ K : Set N, IsCompact K → IsCompact (g ⁻¹' K) := by
    rcases hp with h | h
    · exact h
    · exact fun K hK => (hK.isClosed.preimage hg.continuous).isCompact
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have hc : IsClosedMap g :=
    (isProperMap_iff_isCompact_preimage.2 ⟨hg.continuous, fun K hK => hp' K hK⟩).isClosedMap
  -- the inverse map is continuous, since `g` sends closed sets to closed sets
  refine ⟨⟨le_antisymm hg.continuous.le_induced fun U hU => ?_⟩, hi⟩
  refine ⟨(g '' Uᶜ)ᶜ, (hc _ hU.isClosed_compl).isOpen_compl, ?_⟩
  rw [preimage_compl, preimage_image_eq _ hi, compl_compl]

end Arche.Lessons.Manifolds.IrrationalLine
