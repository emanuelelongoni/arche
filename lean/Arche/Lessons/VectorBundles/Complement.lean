import Arche.Lessons.VectorBundles.Projections
import Mathlib.Topology.UrysohnsLemma

/-! `top.bundles.complement.proof`: over a compact Hausdorff space every bundle is given by a
continuous family of orthogonal projections. -/

namespace Arche.Lessons.VectorBundles.Complement

open Set Topology Matrix Shared VBundle Cocycles Projections

universe u v t

variable {K : Type t} [RCLike K] {X : Type u} [TopologicalSpace X]

/-! ### Step 1: finitely many frames -/

/-- A frame over an open set `U` and a continuous function that is `0` outside of a closed subset
of `U`. -/
structure Patch (E : VBundle.{u, v} K X) where
  U : Set X
  isOpen : IsOpen U
  k : ℕ
  φ : E.FrameOn U k
  μ : C(X, ℝ)
  range : ∀ x, μ x ∈ Icc (0 : ℝ) 1
  C : Set X
  isClosed : IsClosed C
  subset : C ⊆ U
  zero : ∀ x, x ∉ C → μ x = 0

variable {E : VBundle.{u, v} K X}

/-- Around each point there is a patch whose function is `1` at the point. -/
lemma exists_patch [CompactSpace X] [T2Space X] (E : VBundle.{u, v} K X) (x : X) :
    ∃ P : Patch E, P.μ x = 1 := by
  obtain ⟨U, hU, hx, k, ⟨φ⟩⟩ := E.exists_frame x
  obtain ⟨W, hW, hxW, hWU⟩ := normal_exists_closure_subset (isClosed_singleton (x := x)) hU
    (singleton_subset_iff.2 hx)
  obtain ⟨μ, h0, h1, hr⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
    (isClosed_singleton (x := x))
    (disjoint_singleton_right.2 fun h => h (hxW rfl))
  exact ⟨⟨U, hU, k, φ, μ, hr, closure W, isClosed_closure, hWU,
    fun y hy => h0 fun h => hy (subset_closure h)⟩, h1 rfl⟩

/-- Finitely many patches such that at each point one of the functions is not `0`. -/
lemma exists_patches [CompactSpace X] [T2Space X] (E : VBundle.{u, v} K X) :
    ∃ (m : ℕ) (P : Fin m → Patch E), ∀ x, ∃ i, (P i).μ x ≠ 0 := by
  choose P hP using exists_patch E
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => {y | (P x).μ y ≠ 0})
    (fun x => isOpen_ne_fun (P x).μ.continuous continuous_const)
    fun x _ => mem_iUnion.2 ⟨x, by simp [hP]⟩
  refine ⟨s.card, fun i => P (s.equivFin.symm i), fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
  exact ⟨s.equivFin ⟨y, hy⟩, by simpa using hxy⟩

/-! ### Step 2: the embedding -/

open Classical in
/-- `ι_i(e) = μ_i(π(e)) c_i(e)` over `U_i`, and `0` elsewhere. -/
noncomputable def coord (P : Patch E) (x : X) : E.Fib x →ₗ[K] (Fin P.k → K) :=
  if h : x ∈ P.U then ((P.μ x : ℝ) : K) • (P.φ.equiv ⟨x, h⟩).symm.toLinearMap else 0

lemma coord_of_mem (P : Patch E) {x : X} (h : x ∈ P.U) (e : E.Fib x) :
    coord P x e = ((P.μ x : ℝ) : K) • (P.φ.equiv ⟨x, h⟩).symm e := by
  simp [coord, h]

lemma coord_of_notMem (P : Patch E) {x : X} (h : x ∉ P.C) (e : E.Fib x) : coord P x e = 0 := by
  by_cases hU : x ∈ P.U
  · rw [coord_of_mem P hU, P.zero x h]; simp
  · simp [coord, hU]

/-- `ι_i` is continuous on `π⁻¹(U_i)` and `0` on the complement of a closed set in it. -/
lemma continuous_coord (P : Patch E) :
    Continuous fun e : E.Total => coord P e.base e.vec := by
  rw [continuous_iff_continuousAt]
  intro e
  by_cases h : e.base ∈ P.U
  · refine ContinuousOn.continuousAt (s := Pt.base ⁻¹' P.U) ?_
      ((P.isOpen.preimage E.cont_base).mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hμ : Continuous fun e : {e : E.Total // e.base ∈ P.U} => ((P.μ e.1.base : ℝ) : K) :=
      RCLike.continuous_ofReal.comp (P.μ.continuous.comp (E.cont_base.comp continuous_subtypeVal))
    refine (hμ.smul P.φ.cont_symm).congr fun e => ?_
    exact (coord_of_mem P e.2 e.1.vec).symm
  · have hC : e.base ∉ P.C := fun hC => h (P.subset hC)
    refine ContinuousAt.congr (f := fun _ => (0 : Fin P.k → K)) continuousAt_const ?_
    filter_upwards [(P.isClosed.isOpen_compl.preimage E.cont_base).mem_nhds hC] with e' he'
    exact (coord_of_notMem P he' e'.vec).symm

lemma coord_injective (P : Patch E) {x : X} (h : P.μ x ≠ 0) : Function.Injective (coord P x) := by
  have hU : x ∈ P.U := P.subset (by_contra fun hC => h (P.zero x hC))
  intro e e' he
  rw [coord_of_mem P hU, coord_of_mem P hU] at he
  exact (P.φ.equiv ⟨x, hU⟩).symm.injective
    (smul_right_injective _ (RCLike.ofReal_ne_zero.2 h) he)

/-- `K^{k_1} × ⋯ × K^{k_m} = K^N` with `N = k_1 + ⋯ + k_m`. -/
def join {m : ℕ} (k : Fin m → ℕ) : (∀ i, Fin (k i) → K) ≃ₗ[K] (Fin (∑ i, k i) → K) :=
  (LinearEquiv.piCurry K fun i (_ : Fin (k i)) => K).symm.trans
    (LinearEquiv.funCongrLeft K K finSigmaFinEquiv.symm)

/-- The bundle map `ι : E → X × K^N` is injective on each fibre. -/
lemma exists_embedding [CompactSpace X] [T2Space X] (E : VBundle.{u, v} K X) :
    ∃ (N : ℕ) (f : Hom E (trivial K X N)), ∀ x, Function.Injective (f.lin x) := by
  obtain ⟨m, P, hP⟩ := exists_patches E
  refine ⟨∑ i, (P i).k, ⟨fun x => (join fun i => (P i).k).toLinearMap ∘ₗ
    LinearMap.pi fun i => coord (P i) x, ?_⟩, fun x => ?_⟩
  · have hj : Continuous (join (K := K) fun i => (P i).k) :=
      (join (K := K) fun i => (P i).k).toLinearMap.continuous_of_finiteDimensional
    exact trivial_continuous_iff.2 ⟨E.cont_base,
      hj.comp (continuous_pi fun i => continuous_coord (P i))⟩
  · intro e e' h
    obtain ⟨i, hi⟩ := hP x
    exact coord_injective (P i) hi (congrFun ((join fun i => (P i).k).injective h) i)

/-- `top.bundles.complement.proof`: `E ≅ E_p` for a continuous family of orthogonal projections, and
`E ⊕ E' ≅ N` for a vector bundle `E'`. -/
theorem complement [CompactSpace X] [T2Space X] (E : VBundle.{u, v} K X) :
    ∃ N : ℕ, (∃ (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x),
      (∀ x, (p x)ᴴ = p x) ∧ Isom E (proj p hp)) ∧
      ∃ E' : VBundle.{u, t} K X, Isom (E.sum E') (trivial K X N) := by
  obtain ⟨N, f, hf⟩ := exists_embedding E
  obtain ⟨hc, g, -⟩ := isom_orth f hf
  let p : C(X, Matrix (Fin N) (Fin N) K) := ⟨_, hc⟩
  have hp : ∀ x, p x * p x = p x := fun x => (orth_spec (LinearMap.range (f.lin x))).1
  have hE : Isom E (proj p hp) := ⟨g⟩
  exact ⟨N, ⟨p, hp, fun x => (orth_spec (LinearMap.range (f.lin x))).2.1, hE⟩,
    proj (compl p) (compl_mul hp), (hE.sum (Isom.refl _)).trans (sum_compl p hp)⟩

end Arche.Lessons.VectorBundles.Complement
