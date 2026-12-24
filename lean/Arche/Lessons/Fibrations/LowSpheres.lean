import Arche.Lessons.Fibrations.AffineApproximation
import Arche.Lessons.Fibrations.Normalise
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.CosetCover

/-! top.fibrations.low-spheres.proof: the groups `π_k(S^n)` vanish for `1 ≤ k < n`. -/

namespace Arche.Lessons.Fibrations.LowSpheres
open Set Topology Shared Boundary Normalise AffineApproximation Module
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {k n : ℕ} {e : Std n}

/-- Step 1. Every cube in the sphere is homotopic, with the border held fixed, to `g / |g|` with a
map `g` that has no zero and is affine on the simplices of a triangulation. -/
theorem linearise (f : Ω^ (Fin k) (Std n) e) :
    ∃ (𝒯 : Triangulation k) (g : C(Fin k → I, EuclideanSpace ℝ (Fin (n + 1)))),
      AffineOn 𝒯 g ∧ (∀ x, g x ≠ 0) ∧ (∀ x ∈ Cube.boundary (Fin k), g x = e) ∧
      ∃ h : Ω^ (Fin k) (Std n) e, (∀ x, h x = nor e (g x)) ∧ GenLoop.Homotopic f h := by
  obtain ⟨𝒯, g, ag, near, bd⟩ := approximate
    (⟨fun x => (f x : EuclideanSpace ℝ (Fin (n + 1))), by fun_prop⟩ :
      C(Fin k → I, EuclideanSpace ℝ (Fin (n + 1)))) (ε := 1 / 2) (by norm_num)
  have bd := bd e fun x hx => congrArg Subtype.val (GenLoop.boundary f x hx)
  -- The straight line between `f` and `g` does not meet `0`.
  have ne (t : I) (x) : (f x : EuclideanSpace ℝ (Fin (n + 1))) + (t : ℝ) • (g x - f x) ≠ 0 := by
    intro h
    have h1 : ‖(t : ℝ) • (g x - f x)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (near x)
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_std] at h1
    norm_num at h1
  have g0 (x) : g x ≠ 0 := by simpa using ne 1 x
  refine ⟨𝒯, g, ag, g0, bd, ⟨⟨fun x => nor e (g x), nor_continuous e g.continuous g0⟩,
    fun x hx => (congrArg _ (bd x hx)).trans (nor_self e e)⟩, fun _ => rfl, ?_⟩
  refine homotopic e (fun z => (f z.2 : EuclideanSpace ℝ (Fin (n + 1))) +
    (z.1 : ℝ) • (g z.2 - f z.2)) (by fun_prop) (fun z => ne z.1 z.2) (fun t x hx => ?_)
    (fun x => ?_) fun x => ?_
  · rw [bd x hx, GenLoop.boundary f x hx]
    simp
  · simp
  · change nor e (g x) = _
    simp

/-- An affine map on `ℝ^k` has its values in a linear subspace of dimension at most `k + 1`. -/
lemma small_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : k + 1 < finrank ℝ E)
    (b : E) (L : (Fin k → ℝ) →ₗ[ℝ] E) : Submodule.span ℝ {b} ⊔ L.range ≠ ⊤ := by
  intro top
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {b}) L.range
  rw [top, finrank_top] at h1
  have h2 := (finrank_span_le_card (R := ℝ) ({b} : Set E)).trans (by simp : _ ≤ 1)
  have h3 := L.finrank_range_le
  rw [finrank_fin_fun] at h3
  omega

/-- Step 2, first half: the values of `g` are in finitely many proper subspaces, which do not cover
the sphere. -/
lemma missed (h : k < n) {𝒯 : Triangulation k} {g : (Fin k → I) → EuclideanSpace ℝ (Fin (n + 1))}
    (ag : AffineOn 𝒯 g) : ∃ q : Std n, ∀ x, g x ≠ 0 → nor e (g x) ≠ q := by
  classical
  choose b L hL using ag
  have := 𝒯.finι
  have := Fintype.ofFinite 𝒯.ι
  let P : 𝒯.ι → Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun i => Submodule.span ℝ {b i} ⊔ (L i).range
  have hP (i) : P i ≠ ⊤ := small_span (by simpa using h) _ _
  have mem (x) : ∃ i, g x ∈ P i := by
    obtain ⟨i, hi⟩ := 𝒯.cover x
    refine ⟨i, ?_⟩
    rw [hL i x hi]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1
    (Subspace.biUnion_ne_univ_of_top_notMem (s := Finset.univ.image P) (by simpa using hP))
  have out (i) : q ∉ P i := fun hi => hq (mem_biUnion (Finset.mem_image_of_mem P
    (Finset.mem_univ i)) hi)
  have q0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨i, _⟩ := mem fun _ => 0
    exact out i (zero_mem _)
  refine ⟨nor e q, fun x hx he => ?_⟩
  obtain ⟨i, hi⟩ := mem x
  have he := congrArg Subtype.val he
  rw [nor_val e hx, nor_val e q0] at he
  refine out i ?_
  have : q = (‖q‖ * ‖g x‖⁻¹) • g x := by
    rw [mul_smul, he, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 q0), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ hi

/-- Step 2, second half: the sphere without the point `q` is homeomorphic to a vector space, by the
projection from `q`. So a cube in it can be contracted to `e` with `e` held fixed. -/
lemma omit_point {N : Type*} [Nonempty N] (f : Ω^ N (Std n) e) (q : Std n) (hq : ∀ x, f x ≠ q) :
    GenLoop.Homotopic f GenLoop.const := by
  let φ := stereographic (norm_std q)
  have src (p : Std n) (h : p ≠ q) : p ∈ φ.source := by
    rw [show φ = _ from rfl, stereographic_source]
    exact h
  have cf : Continuous fun x => φ (f x) :=
    φ.continuousOn.comp_continuous f.1.continuous fun x => src _ (hq x)
  have ci : Continuous φ.symm := continuousOn_univ.1 (by
    simpa [φ, stereographic_target] using φ.continuousOn_symm)
  have he : φ.symm (φ e) = e := by
    have b : (fun _ => 0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
    rw [← GenLoop.boundary f _ b]
    exact φ.left_inv (src _ (hq _))
  refine ⟨⟨⟨⟨fun z => φ.symm ((1 - (z.1 : ℝ)) • φ (f z.2) + (z.1 : ℝ) • φ e),
    ci.comp (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (cf.comp continuous_snd)).add ((continuous_subtypeVal.comp continuous_fst).smul
        continuous_const))⟩, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
  · simpa using φ.left_inv (src _ (hq x))
  · simpa using he
  · change φ.symm ((1 - (t : ℝ)) • φ (f x) + (t : ℝ) • φ e) = f x
    rw [GenLoop.boundary f x hx, ← add_smul, sub_add_cancel, one_smul, he]

/-- top.fibrations.low-spheres.proof. For `1 ≤ k < n` the group `π_k(S^n)` is trivial, for each
base point `e`. -/
theorem lowSpheres (hk : 1 ≤ k) (h : k < n) (e : Std n) : Subsingleton (π_ k (Std n) e) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have triv (f : Ω^ (Fin k) (Std n) e) : cl f = cl GenLoop.const := by
    obtain ⟨𝒯, g, ag, g0, -, f', hf', hom⟩ := linearise f
    obtain ⟨q, hq⟩ := missed (e := e) h ag
    exact Quotient.sound (hom.trans (omit_point f' q fun x => by
      rw [hf']
      exact hq x (g0 x)))
  refine ⟨fun a b => ?_⟩
  induction a, b using Quotient.inductionOn₂ with
  | h f g => exact (triv f).trans (triv g).symm

end
end Arche.Lessons.Fibrations.LowSpheres
