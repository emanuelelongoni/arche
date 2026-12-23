import Arche.Lessons.Riemannian.BonnetMyers
import Arche.Lessons.Riemannian.ShortestLoop
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Geometry.Manifold.Orientation.Cover.Basic
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Synge's theorem

The certificate follows the three steps of the proof: along a shortest closed geodesic no vector
perpendicular to the velocity is fixed by the parallel transport around the geodesic; and a count of
the eigenvalues of this transport produces such a vector, if the dimension is even and the loop
preserves orientations, or if the dimension is odd and the loop reverses them.
-/

open Bundle CovariantDerivative Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.Synge

open ShortestLoop (SameClass)

/-! ### The eigenvalue `1` -/

section Eigenvalue

open Polynomial Matrix

/-- A multiset of complex numbers of modulus `1`, invariant under conjugation and without `1`, has the
product `(-1)^m`, where `m` is the number of its elements: the numbers that are not real occur in
pairs with the product `1`, and the real ones are `-1`. -/
theorem prod_of_no_one {s : Multiset ℂ} (h1 : ∀ z ∈ s, ‖z‖ = 1) (hc : s.map (starRingEnd ℂ) = s)
    (hn : (1 : ℂ) ∉ s) : s.prod = (-1) ^ s.card := by
  let A := s.filter fun z ↦ 0 < z.im
  let B := s.filter fun z ↦ ¬ 0 < z.im
  have hAB : A + B = s := Multiset.filter_add_not _ _
  let C := B.filter fun z ↦ z.im < 0
  let D := B.filter fun z ↦ ¬ z.im < 0
  have hCD : C + D = B := Multiset.filter_add_not _ _
  -- the pairs
  have hC : C = A.map (starRingEnd ℂ) := by
    have e1 : C = s.filter fun z ↦ z.im < 0 := by
      simp only [C, B, Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.not_gt⟩⟩
    rw [e1]
    conv_lhs => rw [← hc]
    rw [Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun z _ ↦ by simp
  have hpairs : A.prod * C.prod = 1 := by
    have e : A.prod * C.prod = (A.map fun z ↦ z * starRingEnd ℂ z).prod := by
      rw [hC, Multiset.prod_map_mul, Multiset.map_id']
    rw [e]
    refine Multiset.prod_eq_one fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1 z (Multiset.mem_filter.1 hz).1]
    simp
  -- the real ones
  have hD : D = Multiset.replicate D.card (-1) := by
    refine Multiset.eq_replicate.2 ⟨rfl, fun z hz ↦ ?_⟩
    obtain ⟨hz1, hz2⟩ := Multiset.mem_filter.1 hz
    obtain ⟨hz3, hz4⟩ := Multiset.mem_filter.1 hz1
    have him : z.im = 0 := le_antisymm (not_lt.1 hz4) (not_lt.1 hz2)
    have hre : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hn1 := h1 z hz3
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at hn1
    rcases hn1 with h | h
    · exact absurd (by rw [hre, h, Complex.ofReal_one] at hz3; exact hz3) hn
    · rw [hre, h]; simp
  have hcard : s.card = A.card + A.card + D.card := by
    rw [← hAB, ← hCD, Multiset.card_add, Multiset.card_add, hC, Multiset.card_map]; ring
  rw [hcard, ← hAB, ← hCD, Multiset.prod_add, Multiset.prod_add, ← mul_assoc, hpairs, one_mul, hD,
    Multiset.prod_replicate, Multiset.card_replicate, pow_add, ← two_mul, pow_mul]
  simp

open scoped Matrix.Norms.L2Operator in
/-- An orthogonal matrix with `m` rows and the determinant `(-1)^(m+1)` has the eigenvalue `1`. -/
theorem fixed_vector {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : Bᵀ * B = 1)
    (hdet : B.det = (-1) ^ (m + 1)) : ∃ v ≠ 0, B *ᵥ v = v := by
  let B' : Matrix (Fin m) (Fin m) ℂ := B.map Complex.ofReal
  have hch : B'.charpoly = B.charpoly.map Complex.ofRealHom := B.charpoly_map Complex.ofRealHom
  have hone : (1 : ℂ) ∈ B'.charpoly.roots := by
    by_contra hn
    have hU : B' ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have : star B' = Bᵀ.map Complex.ofReal := by
        ext i j; simp [B', Matrix.star_apply]
      rw [this]
      have := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.map Complex.ofRealHom) hB
      simpa [Matrix.map_mul, B'] using! this
    have h1 : ∀ z ∈ B'.charpoly.roots, ‖z‖ = 1 := fun z hz ↦
      spectrum.norm_eq_one_of_unitary (𝕜 := ℂ) hU
        ((Matrix.mem_spectrum_iff_isRoot_charpoly).2 (isRoot_of_mem_roots hz))
    have hc : B'.charpoly.roots.map (starRingEnd ℂ) = B'.charpoly.roots := by
      have e : B'.charpoly.map (starRingEnd ℂ) = B'.charpoly := by
        rw [hch, Polynomial.map_map]
        congr 1
      conv_rhs => rw [← e]
      exact roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
        IsAlgClosed.card_roots_eq_natDegree
    have hp := prod_of_no_one h1 hc hn
    rw [← Matrix.det_eq_prod_roots_charpoly, IsAlgClosed.card_roots_eq_natDegree,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hp
    have hd : B'.det = ((B.det : ℝ) : ℂ) := (Complex.ofRealHom.map_det B).symm
    rw [hd, hdet] at hp
    push_cast at hp
    rw [pow_succ] at hp
    have : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
    apply this
    linear_combination (-1/2 : ℂ) * hp
  have hroot : B.charpoly.eval 1 = 0 := by
    have := (isRoot_of_mem_roots hone)
    rw [IsRoot, hch, ← Complex.ofReal_one, ← Complex.ofRealHom_eq_coe, eval_map_apply] at this
    simpa using this
  rw [Matrix.eval_charpoly] at hroot
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at h
  simpa using h.symm

/-- An orthogonal matrix `A` that fixes the basis vector `e` with the number `i₀` maps the
perpendicular space of `e` to itself with the same determinant. If `det A = (-1)^n`, it fixes a vector
`v ≠ 0` perpendicular to `e`. -/
theorem fixed_perp : ∀ {n : ℕ} {i₀ : Fin n} {A : Matrix (Fin n) (Fin n) ℝ}, Aᵀ * A = 1 →
    (∀ i, A i i₀ = (1 : Matrix (Fin n) (Fin n) ℝ) i i₀) → A.det = (-1) ^ n →
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ v i₀ = 0 ∧ A *ᵥ v = v
  | 0, i₀, _, _, _, _ => i₀.elim0
  | m + 1, i₀, A, hA, hcol, hdet => by
    have hrow : ∀ j, A i₀ j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i₀ j := fun j ↦ by
      have := congrFun (congrFun hA i₀) j
      simpa [Matrix.mul_apply, hcol, Matrix.one_apply] using this
    let B := A.submatrix i₀.succAbove i₀.succAbove
    have hB : Bᵀ * B = 1 := by
      ext i j
      have := congrFun (congrFun hA (i₀.succAbove i)) (i₀.succAbove j)
      simpa [Matrix.mul_apply, Fin.sum_univ_succAbove _ i₀, hrow, B, Matrix.one_apply] using this
    have hd : B.det = A.det := by
      rw [Matrix.det_succ_column A i₀, Fin.sum_univ_succAbove _ i₀]
      simp [hcol, B, ← two_mul]
    obtain ⟨w, hw, hfix⟩ := fixed_vector hB (hd.trans hdet)
    refine ⟨i₀.insertNth 0 w, fun h ↦ hw ?_, by simp, ?_⟩
    · ext j; simpa using congrFun h (i₀.succAbove j)
    · ext i
      refine i₀.succAboveCases ?_ (fun j ↦ ?_) i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i₀, hrow, Matrix.one_apply]
      · have := congrFun hfix j
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ i₀, B] using this

end Eigenvalue

/-! ### Lifts of loops -/

section Lifts

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {p : X → M}

/-- Two lifts of a path on `[a, b]` that agree at one time agree at all times. -/
theorem lift_unique (hp : IsCoveringMap p) {a b : ℝ} {L L' : ℝ → X} (hL : ContinuousOn L (Icc a b))
    (hL' : ContinuousOn L' (Icc a b)) (he : ∀ t ∈ Icc a b, p (L t) = p (L' t)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (h0 : L t₀ = L' t₀) : EqOn L L' (Icc a b) := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have h := hp.eq_of_comp_eq (A := Icc a b) hL.domRestrict hL'.domRestrict
    (funext fun t ↦ he t t.2) ⟨t₀, ht₀⟩ h0
  exact fun t ht ↦ congrFun h ⟨t, ht⟩

variable (p) in
/-- The loop `c` has a lift to the covering that is not closed. -/
def Open (c : ℝ → M) : Prop :=
  ∃ L : ℝ → X, ContinuousOn L (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, p (L t) = c t) ∧ L 0 ≠ L 1

/-- If a loop is changed by a homotopy through loops, the property to have an open lift does not
change. -/
theorem Open.of_sameClass (hp : IsCoveringMap p) {c c' : ℝ → M} (h : SameClass c c')
    (hc : Open p c) : Open p c' := by
  obtain ⟨K, hK, h1, h2⟩ := h
  obtain ⟨L, hL, hpL, hne⟩ := hc
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let f : C(unitInterval × unitInterval, M) := ⟨fun x ↦ K (x.1, x.2),
    hK.comp_continuous (by fun_prop) fun x ↦ ⟨x.1.2, x.2.2⟩⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts f (a₀ := (0, 0)) (e₀ := L 0)
    ((hpL 0 (by simp)).trans (h1 0 (by simp)).1.symm)
  have hF' : ∀ s t : unitInterval, p (F (s, t)) = K (s, t) := fun s t ↦ congrFun hF (s, t)
  have hbot : (fun t : unitInterval ↦ F (0, t)) = fun t : unitInterval ↦ L t :=
    hp.eq_of_comp_eq (by fun_prop) hL.domRestrict (funext fun t ↦ by
      simp only [comp_apply, hF', Set.Icc.coe_zero, (h1 t t.2).1, hpL t t.2]) 0 hF0
  have hend : F (1, 0) ≠ F (1, 1) := by
    intro he
    have := hp.eq_of_comp_eq (g₁ := fun s : unitInterval ↦ F (s, 0)) (g₂ := fun s ↦ F (s, 1))
      (by fun_prop) (by fun_prop) (funext fun s ↦ by
        simp only [comp_apply, hF', Set.Icc.coe_zero, Set.Icc.coe_one, h2 s s.2]) 1 he
    have h3 : F (0, 0) = F (0, 1) := congrFun this 0
    have h4 : F (0, 1) = L 1 := by simpa using congrFun hbot 1
    exact hne (hF0.symm.trans (h3.trans h4))
  refine ⟨fun t ↦ F (1, projIcc 0 1 zero_le_one t),
    (F.continuous.comp (continuous_const.prodMk continuous_projIcc)).continuousOn,
    fun t ht ↦ ?_, ?_⟩
  · dsimp only
    rw [hF', projIcc_of_mem _ ht]; exact (h1 t ht).2
  · dsimp only
    rwa [projIcc_left, projIcc_right]

/-- A loop with an open lift is not in the class of a constant loop. -/
theorem Open.not_constant (hp : IsCoveringMap p) {c : ℝ → M} (hc : Open p c) (y : M) :
    ¬ SameClass c fun _ ↦ y := by
  intro h
  obtain ⟨L, hL, hpL, hne⟩ := hc.of_sameClass hp h
  exact hne (lift_unique hp hL continuousOn_const (fun t ht ↦ (hpL t ht).trans
    (hpL 0 (by simp)).symm) (left_mem_Icc.2 zero_le_one) rfl (right_mem_Icc.2 zero_le_one)).symm

/-- If each loop is in the class of a constant loop, `M` is simply connected. -/
theorem simplyConnected [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [SemilocallySimplyConnectedSpace M] (h : ∀ c : ℝ → M, ContinuousOn c (Icc 0 1) → c 0 = c 1 →
      ∃ y : M, SameClass c fun _ ↦ y) : SimplyConnectedSpace M := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hp := UniversalCover.isCoveringMap x₀
  have hinj : Injective (UniversalCover.proj : UniversalCover x₀ → M) := by
    intro x y hxy
    by_contra hne
    let γ := PathConnectedSpace.somePath x y
    have ho : Open (UniversalCover.proj : UniversalCover x₀ → M)
        fun t ↦ UniversalCover.proj (γ.extend t) :=
      ⟨γ.extend, γ.continuous_extend.continuousOn, fun _ _ ↦ rfl, by simpa using hne⟩
    obtain ⟨y', hy'⟩ := h (fun t ↦ UniversalCover.proj (γ.extend t))
      (hp.continuous.comp γ.continuous_extend).continuousOn (by simpa using hxy)
    exact ho.not_constant hp y' hy'
  have hsurj : Surjective (UniversalCover.proj : UniversalCover x₀ → M) := hp.surjective
  let e := (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hp.continuous
    hp.isLocalHomeomorph.isOpenMap
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

end Lifts

/-! ### Step 1: no fixed vector -/

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- All sectional curvatures `R(x, y, y, x) / (|x|²|y|² - ⟨x, y⟩²)` are positive. -/
def PositiveCurvature : Prop :=
  ∀ (p : M) (x y : TangentSpace I p), LinearIndependent ℝ ![x, y] →
    0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor p x y y) x /
      (‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2)

end Curvature

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

local notation "∇" => leviCivitaConnection I M

omit [I.Boundaryless] [IsRiemannianManifold I M] in
theorem curvature_pos (hK : PositiveCurvature I M) {p : M} {x y : TangentSpace I p} (hx : x ≠ 0)
    (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) :
    (0 : ℝ) < inner ℝ ((∇).curvatureTensor p x y y) x := by
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
  have hli : LinearIndependent ℝ ![x, y] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i ↦ ?_) fun i j hij ↦ ?_
    · fin_cases i
      · exact hx
      · exact hy0
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hxy
      · exact (real_inner_comm _ _).trans hxy
      · exact absurd rfl hij
  have h := hK p x y hli
  rw [hy, hxy] at h
  have h2 : 0 < ‖x‖ ^ 2 * 1 ^ 2 - (0 : ℝ) ^ 2 := by
    have := norm_pos_iff.2 hx
    norm_num; positivity
  exact (div_pos_iff_of_pos_right h2).1 h

omit [IsRiemannianManifold I M] in
/-- **Step 1**: a parallel field `V` along a shortest closed geodesic that is perpendicular to the
velocity and comes back to itself is `0`: otherwise the curves `exp_{c(t)}(sV(t))` are in the class and
shorter for small `s`. -/
theorem no_fixed (hM : ∀ p : M, expDomain I M p = univ) (hK : PositiveCurvature I M) {c : ℝ → M}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hc : IsGeodesicCurveOn I c (Icc 0 ℓ))
    (h1 : ∀ t ∈ Icc 0 ℓ, ‖curveVelocityWithin I c (Icc 0 ℓ) t‖ = 1) {V : ∀ t, TangentSpace I (c t)}
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (V t)) (Icc 0 ℓ))
    (hD : ∀ t ∈ Icc 0 ℓ, alongCurveWithin (∇) c V (Icc 0 ℓ) t = 0)
    (hperp : ∀ t ∈ Icc 0 ℓ, inner ℝ (V t) (curveVelocityWithin I c (Icc 0 ℓ) t) = 0)
    (hclosed : TotalSpace.mk' E (c 0) (V 0) = TotalSpace.mk' E (c ℓ) (V ℓ))
    (hmin : ∀ c' : ℝ → M, IsPiecewiseContMDiffOn I 1 c' 0 1 → c' 0 = c' 1 →
      SameClass (fun t ↦ c (ℓ * t)) c' → pathELength I c 0 ℓ ≤ pathELength I c' 0 1) : V 0 = 0 := by
  by_contra hV0
  have h0 : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.2 hℓ.le
  have hVd := fun t (ht : t ∈ Icc 0 ℓ) ↦ And.intro ((hV t ht).mdifferentiableWithinAt (by simp)) (hD t ht)
  have hne : ∀ t ∈ Icc 0 ℓ, V t ≠ 0 := fun t ht h ↦ by
    have := BonnetMyers.inner_const hc hVd hVd h0 ht
    rw [h, inner_zero_left] at this
    exact hV0 (inner_self_eq_zero.1 this.symm)
  let f := exponentialVariation I c V
  have hf0 : f 0 = c := exponentialVariation_zero c V
  have hf : SecondVariation.Smooth I f 1 ℓ :=
    (contMDiffOn_exponentialVariation c V hV).mono fun z hz ↦ ⟨hz.2, by simp [hM]⟩
  have hmaps : MapsTo (fun t ↦ ℓ * t + 0) (Icc (0 : ℝ) 1) (Icc 0 ℓ) := fun t ht ↦
    ⟨by simpa using mul_nonneg hℓ.le ht.1, by simpa using mul_le_of_le_one_right hℓ.le ht.2⟩
  -- the length has a local minimum at `s = 0`
  have hlocal : IsLocalMin (SecondVariation.len I f ℓ) 0 := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with s hs
    have hsm : ContMDiffOn 𝓘(ℝ) I 1 (f s) (Icc 0 ℓ) :=
      (ContMDiffOn.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun t : ℝ ↦ (s, t))
        (g := fun z : ℝ × ℝ ↦ f z.1 z.2) hf
        (contMDiff_iff_contDiff.2 (contDiff_prodMk_right s)).contMDiffOn
        fun t ht ↦ ⟨hs, ht⟩).of_le (by simp)
    have hgsm : ContMDiffOn 𝓘(ℝ) I 1 (f s ∘ fun t ↦ ℓ * t + 0) (Icc 0 1) :=
      hsm.comp (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn hmaps
    have hlen : pathELength I (f s ∘ fun t ↦ ℓ * t + 0) 0 1 = pathELength I (f s) 0 ℓ := by
      have := pathELength_comp_of_monotoneOn (I := I) (γ := f s) (f := fun t ↦ ℓ * t + 0)
        (zero_le_one (α := ℝ)) (fun x _ y _ hxy ↦ by dsimp only; gcongr) (by fun_prop)
        (by simpa using hsm.mdifferentiableOn one_ne_zero)
      simpa using this
    have hends : ∀ s, f s 0 = f s ℓ := fun s ↦ by
      have := congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj (s • z.snd)) hclosed
      simpa only [f, exponentialVariation_apply] using this
    refine ENNReal.toReal_mono (SecondVariation.length_ne_top hℓ hf hs) ?_
    rw [hf0, ← hlen]
    refine hmin _ (.of_contMDiffOn one_pos hgsm) (by simpa using hends s)
      ⟨fun z ↦ f (z.1 * s) (ℓ * z.2 + 0), ?_, fun t _ ↦ ⟨by simp [hf0], by simp⟩, fun r _ ↦ by
        simpa using hends (r * s)⟩
    refine hf.continuousOn.comp (f := fun z : ℝ × ℝ ↦ (z.1 * s, ℓ * z.2 + 0)) (by fun_prop)
      fun z hz ↦ ⟨abs_lt.1 ?_, hmaps hz.2⟩
    rw [abs_mul, abs_of_nonneg hz.1.1]
    exact (mul_le_of_le_one_left (abs_nonneg s) hz.1.2).trans_lt (abs_lt.2 hs)
  have hidx := SecondVariation.index_nonneg hℓ one_pos hf hf0 hc h1 (V := V)
    (fun t ↦ TotalSpace.ext_iff.mpr ⟨congrFun hf0 t,
      heq_of_eq (variationField_exponentialVariation c V t)⟩) hperp
    (acceleration_exponentialVariation_zero c V 0) (acceleration_exponentialVariation_zero c V ℓ) hlocal
  -- but the second derivative is `-∫ R(V, c', c', V) < 0`
  have hneg : ∀ t ∈ Icc 0 ℓ, SecondVariation.integrand I c ℓ V V t < 0 := fun t ht ↦ by
    rw [SecondVariation.integrand, hD t ht, inner_zero_left, zero_sub, neg_lt_zero]
    exact curvature_pos hK (hne t ht) (h1 t ht) (hperp t ht)
  have hint := ((SecondVariation.integrand_continuous hc hV).mono
    (uIcc_of_le hℓ.le).le).intervalIntegrable (μ := MeasureTheory.volume)
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hint.neg
    (fun t ht ↦ neg_pos.2 (hneg t (Ioo_subset_Icc_self ht))) hℓ
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at this
  rw [SecondVariation.index] at hidx
  linarith

/-! ### Steps 2 and 3 -/

omit [I.Boundaryless] [IsManifold I ∞ M] [IsRiemannianManifold I M] [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem basis_move {n : ℕ} {x y : M} (h : x = y) (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I y)) :
    ∃ b' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x),
      (∀ i, TotalSpace.mk' E x (b' i) = TotalSpace.mk' E y (b i)) ∧
      (⟨x, b'.toBasis.orientation⟩ : VectorBundleOrientationCover E (TangentSpace I) (Fin n)) =
        ⟨y, b.toBasis.orientation⟩ ∧
      ∀ v : Fin n → ℝ, TotalSpace.mk' E x (∑ i, v i • b' i) = TotalSpace.mk' E y (∑ i, v i • b i) := by
  subst h
  exact ⟨b, fun _ ↦ rfl, rfl, fun _ ↦ rfl⟩

/-- The projection of the covering of `M` by the orientations of its tangent spaces. -/
abbrev orient (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : OrientationCover I M → M := VectorBundleOrientationCover.proj

omit [FiniteDimensional ℝ E] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- If one lift of a loop to the covering by orientations is closed, all are. -/
theorem open_iff {c : ℝ → M} {L : ℝ → OrientationCover I M} (hL : ContinuousOn L (Icc 0 1))
    (hpL : ∀ t ∈ Icc (0 : ℝ) 1, orient I M (L t) = c t) : Open (orient I M) c ↔ L 0 ≠ L 1 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hp : IsCoveringMap (orient I M) := OrientationCover.isCoveringMap_proj I M
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  refine ⟨fun ⟨L', hL', hpL', hne⟩ he ↦ hne ?_, fun h ↦ ⟨L, hL, hpL, h⟩⟩
  rcases VectorBundleOrientationCover.eq_or_eq_deck (Fintype.card_fin _)
    ((hpL' 0 h0).trans (hpL 0 h0).symm) with h | h
  · have := lift_unique hp hL' hL (fun t ht ↦ (hpL' t ht).trans (hpL t ht).symm) h0 h
    rw [this h0, this h1, he]
  · have := lift_unique hp hL' (VectorBundleOrientationCover.deck.continuous.comp_continuousOn hL)
      (fun t ht ↦ (hpL' t ht).trans (hpL t ht).symm) h0 h
    rw [this h0, this h1, comp_apply, comp_apply, he]

/-- **Steps 2 and 3**: a loop that is not in the class of a constant loop reverses orientations if the
dimension is even, and preserves them if the dimension is odd. -/
theorem parity [CompactSpace M] [ConnectedSpace M] (hM : ∀ p : M, expDomain I M p = univ)
    (hK : PositiveCurvature I M) {c₀ : ℝ → M} (hc₀ : ContinuousOn c₀ (Icc 0 1)) (hl₀ : c₀ 0 = c₀ 1)
    (hne : ∀ p : M, ¬ SameClass c₀ fun _ ↦ p) :
    Open (orient I M) c₀ ↔ Even (Module.finrank ℝ E) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hp : IsCoveringMap (orient I M) := OrientationCover.isCoveringMap_proj I M
  obtain ⟨⟨γ, hγp, hγ, hcl, hpos, htop, hmin⟩, -⟩ := ShortestLoop.main (I := I) hc₀ hl₀ hne
  -- the closed geodesic `c` with the speed `1` and the period `ℓ`
  set ℓ := (pathELength I γ 0 1).toReal with hℓdef
  have hℓ : 0 < ℓ := ENNReal.toReal_pos hpos.ne' htop.ne
  have h0 : (0 : ℝ) ∈ Icc 0 ℓ := left_mem_Icc.2 hℓ.le
  have hT : ℓ ∈ Icc 0 ℓ := right_mem_Icc.2 hℓ.le
  let c : ℝ → M := γ ∘ fun t ↦ ℓ⁻¹ * t + 0
  have hcγ : ∀ t, c (ℓ * t) = γ t := fun t ↦ by simp [c, hℓ.ne']
  have hc : IsGeodesicCurveOn I c univ := hγ.comp_affine _ _ uniqueDiffOn_univ (mapsTo_univ _ _)
  have hcT : IsGeodesicCurveOn I c (Icc 0 ℓ) := hc.mono (uniqueDiffOn_Icc hℓ) (subset_univ _)
  have hper : (c ∘ fun t ↦ t + ℓ) = c := by
    funext t
    have : ℓ⁻¹ * (t + ℓ) + 0 = (ℓ⁻¹ * t + 0) + 1 := by field_simp; ring
    simp only [c, comp_apply, this, hγp _]
  have hlen : pathELength I c 0 ℓ = pathELength I γ 0 1 := by
    have := pathELength_comp_of_monotoneOn (I := I) (γ := γ) (f := fun t ↦ ℓ⁻¹ * t + 0)
      hℓ.le (fun x _ y _ hxy ↦ by dsimp only; gcongr) (by fun_prop)
      ((hγ.contMDiffOn.mdifferentiableOn (by simp)).mono (subset_univ _))
    rw [show c = γ ∘ fun t ↦ ℓ⁻¹ * t by simp [c]]
    simpa [hℓ.ne'] using this
  have h1 : ∀ t ∈ Icc 0 ℓ, ‖curveVelocityWithin I c (Icc 0 ℓ) t‖ = 1 := fun t ht ↦ by
    have := hcT.pathELength_eq isPreconnected_Icc h0 hT ht
    rw [hlen, ← ENNReal.ofReal_toReal htop.ne, ← hℓdef, sub_zero, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_eq_ofReal_iff hℓ.le (by positivity)] at this
    exact mul_right_cancel₀ hℓ.ne' (by rw [one_mul]; exact this.symm)
  obtain ⟨i₀, P, hPs, hPD, hPb, hP0⟩ := BonnetMyers.adapted_frame hc hℓ h1
  have (t : ℝ) : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (c t))) :=
    ⟨(stdOrthonormalBasis ℝ (TangentSpace I (c t))).reindex
      (finCongr (TauCeti.finrank_tangentSpace (I := I) _))⟩
  choose! b hb using hPb
  have hends : c 0 = c ℓ := by simpa using congrFun hper.symm 0
  -- `c'` has the period `ℓ`
  have hvel : TotalSpace.mk' E (c 0) (P i₀ 0) = TotalSpace.mk' E (c ℓ) (P i₀ ℓ) := by
    have hd : ∀ t, MDifferentiableWithinAt 𝓘(ℝ) I c univ t := fun t ↦
      hc.contMDiffOn.mdifferentiableOn (by simp) t (mem_univ t)
    have e : ∀ t ∈ Icc 0 ℓ, P i₀ t = curveVelocityWithin I c univ t := fun t ht ↦
      (hP0 t ht).trans (curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hℓ t ht) (hd t))
    rw [e 0 h0, e ℓ hT]
    have h2 := curveVelocityWithin_comp (I := I) (γ := c) (φ := fun t ↦ t + ℓ) (t := 0) (u := univ)
      (s := univ) ((hasDerivAt_id' (0 : ℝ)).add_const ℓ).hasDerivWithinAt (mapsTo_univ _ _) (hd _)
      uniqueDiffWithinAt_univ
    have h3 : ∀ g : ℝ → M, g = c → TotalSpace.mk' E (g 0) (curveVelocityWithin I g univ 0) =
        TotalSpace.mk' E (c 0) (curveVelocityWithin I c univ 0) := by
      rintro g rfl; rfl
    rw [← h3 _ hper, h2, one_smul]
    exact congrArg (fun s ↦ TotalSpace.mk' E (c s) (curveVelocityWithin I c univ s)) (zero_add ℓ)
  -- the matrix of the parallel transport around `c`
  obtain ⟨b', hb', ho', hs'⟩ := basis_move hends (b ℓ)
  let A : Matrix (Fin _) (Fin _) ℝ := (b 0).toBasis.toMatrix b'
  have hA : A.transpose * A = 1 := by
    have := (b 0).toMatrix_orthonormalBasis_mem_orthogonal b'
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 this
  have hcol : ∀ i, A i i₀ = (1 : Matrix (Fin _) (Fin _) ℝ) i i₀ := fun i ↦ by
    have e : b' i₀ = b 0 i₀ := Jacobi.mk_inj (by rw [hb', hb _ hT, hb _ h0, hvel])
    simp [A, Module.Basis.toMatrix_apply, e, Matrix.one_apply]
  -- the orientations along `c`
  let G : Icc 0 ℓ → OrientationCover I M := fun t ↦ ⟨c t, (b t).toBasis.orientation⟩
  have hG : Continuous G := by
    refine VectorBundleOrientationCover.continuous_mk_basis_orientation (g := fun t : Icc 0 ℓ ↦ c t)
      ((continuousOn_univ.1 hc.contMDiffOn.continuousOn).comp continuous_subtypeVal) _ fun i ↦ ?_
    refine ((hPs i).continuousOn.domRestrict).congr fun t ↦ ?_
    simp [hb t t.2 i]
  let L : ℝ → OrientationCover I M := fun t ↦ G (projIcc 0 ℓ hℓ.le (ℓ * t))
  have hproj : ∀ t ∈ Icc (0 : ℝ) 1, ℓ * t ∈ Icc 0 ℓ := fun t ht ↦
    ⟨mul_nonneg hℓ.le ht.1, mul_le_of_le_one_right hℓ.le ht.2⟩
  have hopen : Open (orient I M) c₀ ↔ A.det < 0 := by
    have e1 : Open (orient I M) c₀ ↔ Open (orient I M) γ :=
      ⟨.of_sameClass hp hcl, .of_sameClass hp hcl.symm⟩
    have hLc : Continuous L := hG.comp (continuous_projIcc.comp (by fun_prop))
    rw [e1, open_iff (L := L) hLc.continuousOn fun t ht ↦ by
      change c (projIcc 0 ℓ hℓ.le (ℓ * t)) = γ t
      rw [projIcc_of_mem hℓ.le (hproj t ht), hcγ]]
    have e2 : L 0 = ⟨c 0, (b 0).toBasis.orientation⟩ := 
      congrArg G ((congrArg (projIcc 0 ℓ hℓ.le) (mul_zero ℓ)).trans (projIcc_left hℓ.le))
    have e3 : L 1 = ⟨c 0, b'.toBasis.orientation⟩ := 
      (congrArg G ((congrArg (projIcc 0 ℓ hℓ.le) (mul_one ℓ)).trans (projIcc_right hℓ.le))).trans ho'.symm
    rw [e2, e3, Ne, VectorBundleOrientationCover.mk_eq_mk_iff, Module.Basis.orientation_eq_iff_det_pos,
      not_lt, Module.Basis.det_apply, OrthonormalBasis.coe_toBasis]
    refine ⟨fun h ↦ h.lt_of_ne fun h ↦ ?_, le_of_lt⟩
    have := congrArg Matrix.det hA
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  -- no vector perpendicular to `c'(0)` is fixed
  have hnofix : A.det ≠ (-1) ^ Module.finrank ℝ E := by
    intro hdet
    obtain ⟨v, hv, hv0, hfix⟩ := fixed_perp hA hcol hdet
    have hcoord : ∀ t ∈ Icc 0 ℓ, ∑ i, v i • P i t = ∑ i, v i • b t i := fun t ht ↦ by
      simp only [hb t ht]
    have hV0 : ∑ i, v i • P i 0 = 0 := by
      refine no_fixed (V := fun t ↦ ∑ i, v i • P i t) hM hK hℓ hcT h1 ?_ (fun t ht ↦ ?_)
        (fun t ht ↦ ?_) ?_ fun c' h1' h2' h3' ↦ ?_
      · exact ContMDiffOn.sum_sectionAlong _ (fun i t ↦ v i • P i t)
          hcT.contMDiffOn_infty fun i _ ↦ contMDiffOn_const.smul_totalSpace (hPs i)
      · have hd := fun i ↦ TauCeti.Manifold.differentiableWithinAt_sectionCoord c (P i)
          ((hPs i t ht).mdifferentiableWithinAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t))
        rw [alongCurveWithin_sum _ _ _ (fun i r ↦ v i • P i r) fun i _ ↦
          TauCeti.Manifold.differentiableWithinAt_sectionCoord c _
            (mdifferentiableWithinAt_const.smul_totalSpace
              ((hPs i t ht).mdifferentiableWithinAt (by simp)))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t))]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [alongCurveWithin_const_smul, hPD i t ht, smul_zero]
      · rw [← hP0 t ht, hcoord t ht, ← hb t ht, sum_inner]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [inner_smul_left, (b t).inner_eq_ite]
        split_ifs with h <;> simp [h, hv0]
      · rw [hcoord 0 h0, hcoord ℓ hT, ← hs' v]
        congr 1
        have e : ∀ j, b' j = ∑ i, A i j • b 0 i := fun j ↦ by
          simpa [A] using ((b 0).toBasis.sum_toMatrix_smul_self b' j).symm
        simp only [e, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        conv_lhs => rw [← hfix]
        simp only [Matrix.mulVec, dotProduct, mul_comm]
      · rw [hlen]
        refine hmin c' h1' h2' (hcl.trans ?_)
        simpa only [hcγ] using h3'
    rw [hcoord 0 h0] at hV0
    refine hv (funext fun i ↦ ?_)
    exact Fintype.linearIndependent_iff.1 (b 0).orthonormal.linearIndependent v hV0 i
  have hsq : A.det * A.det = 1 := by
    simpa [Matrix.det_mul] using congrArg Matrix.det hA
  rw [hopen]
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · rw [h] at hnofix ⊢
    refine ⟨fun h ↦ by linarith, fun h ↦ (hnofix h.neg_one_pow.symm).elim⟩
  · rw [h] at hnofix ⊢
    refine ⟨fun _ ↦ ?_, fun _ ↦ by norm_num⟩
    by_contra hn
    exact hnofix (Nat.not_even_iff_odd.1 hn).neg_one_pow.symm

/-- **Synge's theorem** (`geo.riemannian.synge.proof`): let `M` be a compact connected Riemannian
manifold with positive sectional curvatures. (a) If the dimension is even and `M` is orientable, then
`M` is simply connected. (b) If the dimension is odd, then `M` is orientable. The assumption `n ≥ 2` of the
atom is not needed. -/
theorem main [CompactSpace M] [ConnectedSpace M] (hK : PositiveCurvature I M) :
    (Even (Module.finrank ℝ E) → Orientable I M → SimplyConnectedSpace M) ∧
      (Odd (Module.finrank ℝ E) → Orientable I M) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have h12 := (HopfRinow.main (I := I) (M := M)).1.out 1 2
  have hM : ∀ p : M, expDomain I M p = univ := HopfRinow.exp_of_extend (h12.1 inferInstance)
  have hp : IsCoveringMap (orient I M) := OrientationCover.isCoveringMap_proj I M
  have := I.pathConnectedSpace M
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := I.semilocallySimplyConnectedSpace M
  refine ⟨fun hn ho ↦ simplyConnected fun c hc hl ↦ ?_, fun hn ↦ ?_⟩
  · -- a loop that reverses orientations contradicts an orientation of `M`
    by_contra! hne
    obtain ⟨s, hs, hps⟩ := OrientationCover.orientable_iff_exists_section.1 ho
    refine (open_iff (I := I) (L := s ∘ c) (hs.comp_continuousOn hc) fun t _ ↦ hps _).1
      ((parity hM hK hc hl hne).2 hn) ?_
    rw [comp_apply, comp_apply, hl]
  · -- a path from an orientation to the opposite one gives a loop that reverses orientations
    by_contra ho
    have hconn : ConnectedSpace (OrientationCover I M) :=
      not_not.1 (mt OrientationCover.orientable_iff_not_connectedSpace.2 ho)
    have : LocallyPathConnectedSpace (OrientationCover I M) :=
      hp.isLocalHomeomorph.locallyPathConnectedSpace
    have : PathConnectedSpace (OrientationCover I M) := .of_locallyPathConnectedSpace
    obtain ⟨x⟩ : Nonempty (OrientationCover I M) := inferInstance
    let γ := PathConnectedSpace.somePath x (VectorBundleOrientationCover.deck x)
    have hopen : Open (orient I M) fun t ↦ orient I M (γ.extend t) :=
      ⟨γ.extend, γ.continuous_extend.continuousOn, fun _ _ ↦ rfl, by
        simpa using (VectorBundleOrientationCover.deck_ne_self x).symm⟩
    refine Nat.not_even_iff_odd.2 hn ((parity hM hK
      (hp.continuous.comp γ.continuous_extend).continuousOn ?_ (hopen.not_constant hp)).1 hopen)
    simp

end Geometry

end Arche.Lessons.Riemannian.Synge
