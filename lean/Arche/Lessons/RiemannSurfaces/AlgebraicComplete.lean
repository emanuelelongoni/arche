import Arche.Lessons.RiemannSurfaces.AlgebraicCover
import Arche.Lessons.Coverings.Sheets
import Arche.Lessons.Coverings.Classification

/-! Completing a part of the curve to a compact surface on which the second coordinate is
meromorphic, and the connectedness of the curve: steps 2 and 3 of
`geo.riemann-surfaces.algebraic.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.AlgebraicComplete
noncomputable section
open Set Filter Metric Polynomial Topology
open Arche.Lessons.RiemannSurfaces Shared Functions Degree EgSphereTorus AlgebraicPoly
  AlgebraicTrace AlgebraicCover PuncturesUnique
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

variable {F : ℂ[X][X]} {D : ℂ[X]}

/-- A continuous solution of the equation over a holomorphic function is holomorphic. -/
lemma holo_solution {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    {G : Z → OnePoint ℂ} {h : Z → ℂ} {z : Z} (hG : HoloAt G z) (hi : G z ≠ OnePoint.infty)
    (hh : ContinuousAt h z) (e : ∀ᶠ w in 𝓝 z, F.evalEval (toC (G w)) (h w) = 0)
    (ne : (derivative F).evalEval (toC (G z)) (h z) ≠ 0) : HoloAt h z := by
  obtain ⟨σ, aσ, -, hσ⟩ := implicit e.self_of_nhds ne
  have t := zeroPart hG hi
  have : HoloAt (fun w => σ (toC (G w))) z :=
    ContMDiffAt.comp z (g := σ) aσ.contDiffAt.contMDiffAt t
  refine this.congr_of_eventuallyEq ?_
  have c : ContinuousAt (fun w => (toC (G w), h w)) z := t.continuousAt.prodMk hh
  filter_upwards [c.eventually hσ, e] with w h1 h2
  exact (h1.mp h2).symm

lemma connected_base (hD : D ≠ 0) : ConnectedSpace ↥(bad D)ᶜ := by
  have h : IsConnected ((D.roots.toFinset : Set ℂ)ᶜ) :=
    (Finset.countable_toSet _).isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have e : (bad D)ᶜ = ((↑) : ℂ → OnePoint ℂ) '' ((D.roots.toFinset : Set ℂ)ᶜ) := by
    ext x
    constructor
    · intro hx
      refine ⟨toC x, ?_, coe_toC (not_bad hx).1⟩
      simpa [hD] using (not_bad hx).2
    · rintro ⟨a, ha, rfl⟩
      rw [coe_not_bad]
      simpa [hD] using ha
  rw [e]
  exact isConnected_iff_connectedSpace.mp (h.image _ OnePoint.continuous_coe.continuousOn)

/-- The quotients of coefficients of `F` grow at most like a power of the coordinate. -/
lemma bound_tame (s : OnePoint ℂ) {c : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (hc : c ∈ Charts (OnePoint ℂ)) (hs : s ∈ c.source) (c0 : c s = 0) :
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ y in 𝓝 s, ‖c y‖ ^ N * bound F (toC y) ≤ C := by
  have small : ∀ᶠ y in 𝓝 s, ‖c y‖ ≤ 1 := by
    have := (c.continuousAt hs).norm
    rw [ContinuousAt, c0, norm_zero] at this
    exact this.eventually_le_const zero_lt_one
  choose N C h using fun i => tame_of_mero (Sphere.mero_rat (F.coeff i) F.leadingCoeff s) hc hs c0
  let I := Finset.range F.natDegree
  refine ⟨∑ i ∈ I, N i, ∑ i ∈ I, C i + 1, ?_⟩
  filter_upwards [small, (eventually_all_finset I).mpr fun i _ => h i] with y h1 h2
  rw [bound, mul_add, Finset.mul_sum, mul_one]
  refine add_le_add (Finset.sum_le_sum fun i hi => ?_) (pow_le_one₀ (norm_nonneg _) h1)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h2 i hi)
  exact pow_le_pow_of_le_one (norm_nonneg _) h1
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hi)

/-- A map with finite fibres is not constant. -/
lemma nonconstant {X Y : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {x : X → Y} {m : ℕ} (deg : IsDegree x m) :
    ¬ ∃ q, ∀ z, x z = q := by
  rintro ⟨q, hq⟩
  obtain ⟨z⟩ : Nonempty X := inferInstance
  have : (univ : Set X).Finite := (deg q).1.subset fun z _ => hq z
  have pz := punctured z
  have := (this.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds (x := z) (by simp)
  obtain ⟨w, h1, h2⟩ := pz.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds this)
    self_mem_nhdsWithin)
  exact h1 ⟨trivial, h2⟩

/-- The projection of a part of the curve. -/
abbrev proj (K : Set (Curve F D)) (e : K) : ↥(bad D)ᶜ := fst e.1

/-- A compact surface that completes the part `K` of the curve; `x` and `y` extend the
coordinates. -/
structure Completed (K : Set (Curve F D)) (m : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] (ι : K → X) (x : X → OnePoint ℂ) (y : X → ℂ) : Prop where
  filled : Filled (proj K) ι x
  degree : IsDegree x m
  mero : Mero y
  coord : ∀ e, y (ι e) = e.1.1.2
  hol : ∀ e, HoloAt y (ι e)

variable (g : Good F D) (hd : F.natDegree ≠ 0)
include g hd

theorem complete {K : Set (Curve F D)} (hK : IsClopen K) [ConnectedSpace K] {m : ℕ}
    (hm : ∀ y, Nat.card (proj K ⁻¹' {y}) = m) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
      (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X) (ι : K → X)
      (x : X → OnePoint ℂ) (y : X → ℂ), Completed K m ι x y := by
  have cov := covering g hd hK
  have fin (y) : Finite (proj K ⁻¹' {y}) :=
    ((fibre_finite g hd y).preimage (f := (Subtype.val : K → Curve F D))
      Subtype.val_injective.injOn)
  obtain ⟨X, _, _, _, _, _, _, ι, x, ⟨fil, deg⟩, -, -⟩ :=
    Punctures.punctures.{0, 0, 0} (bad_finite g.ne) cov m fin hm
  let y : X → ℂ := Function.extend ι (fun e => e.1.1.2) 0
  have ye (e) : y (ι e) = e.1.1.2 := fil.emb.injective.extend_apply _ _ _
  have xe (e) : x (ι e) = (e.1.1.1 : OnePoint ℂ) := fil.agrees e
  have hol (e) : HoloAt y (ι e) := by
    refine holo_solution (F := F) (fil.holo _) (by rw [xe]; exact OnePoint.coe_ne_infty _) ?_ ?_ ?_
    · rw [← fil.emb.continuousAt_iff]
      have : y ∘ ι = fun e => e.1.1.2 := funext ye
      rw [this]
      exact (by fun_prop : Continuous fun e : K => e.1.1.2).continuousAt
    · filter_upwards [fil.emb.isOpen_range.mem_nhds ⟨e, rfl⟩] with _ ⟨e', he⟩
      rw [← he, xe, ye, toC_coe]
      exact e'.1.2.1
    · rw [xe, ye, toC_coe]
      exact g.der _ _ e.1.2.2 e.1.2.1
  have nc : ¬ ∃ q, ∀ z, x z = q := nonconstant deg
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ι, x, y, ⟨fil, deg, fun z => ?_, ye, hol⟩⟩
  obtain ⟨c, hc, sc, c0⟩ := centred (x z)
  obtain ⟨u, r, -, ⟨hu, -, pu, -, u0, -, k⟩, -, -⟩ :=
    powerAt (p := z) fil.holo nc hc sc c0 univ_mem
  obtain ⟨N, C, hN⟩ := bound_tame (F := F) (x z) hc sc c0
  have near : ∀ᶠ w in 𝓝[≠] z, w ∈ Set.range ι := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((fil.cofinite.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds
      (x := z) (by simp)), self_mem_nhdsWithin] with w h1 h2
    by_contra h
    exact h1 ⟨h, h2⟩
  refine mero_of_tame hu pu u0 (near.mono ?_) (N := ram x z * N) (C := C) ?_
  · rintro _ ⟨e, rfl⟩; exact hol e
  · filter_upwards [near, mem_nhdsWithin_of_mem_nhds (u.open_source.mem_nhds pu),
      (fil.holo.continuous.continuousAt.eventually hN).filter_mono nhdsWithin_le_nhds]
      with w h1 h2 h3
    obtain ⟨e, rfl⟩ := h1
    rw [pow_mul, ← norm_pow, ← (k _ h2).2]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h3
    rw [ye, xe, toC_coe]
    exact le_bound (g.lead _ e.1.2.2) e.1.2.1

omit g hd in
/-- Coefficients that are rational functions, with the denominators cleared: the polynomial
`∏ Q_j · ∑ (P_k / Q_k) Y ^ k`. -/
def assemble (P Q : ℕ → ℂ[X]) (n : ℕ) : ℂ[X][X] :=
  ∑ k ∈ Finset.range n, C (P k * ∏ j ∈ (Finset.range n).erase k, Q j) * X ^ k

omit g hd in
lemma assemble_eval {P Q : ℕ → ℂ[X]} {n : ℕ} {a : ℂ} {c : ℕ → ℂ}
    (h : ∀ k < n, c k * (Q k).eval a = (P k).eval a) (b : ℂ) :
    (assemble P Q n).evalEval a b =
      (∏ j ∈ Finset.range n, Q j).eval a * ∑ k ∈ Finset.range n, c k * b ^ k := by
  rw [assemble, evalEval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_mul, ← h k (Finset.mem_range.mp hk),
    ← Finset.mul_prod_erase _ _ hk, eval_mul]
  ring

omit g hd in
lemma assemble_degree (P Q : ℕ → ℂ[X]) (n : ℕ) : (assemble P Q (n + 1)).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- Step 2: the curve is connected. The polynomial with the zeros of one component has rational
coefficients, so `F` divides it. -/
theorem connected (hF : Irreducible F) : ConnectedSpace (Curve F D) := by
  have cb := connected_base g.ne
  have lc : LocallyConnectedSpace (Curve F D) := by
    have : LocallyPathConnectedSpace (OnePoint ℂ) := ChartedSpace.locallyPathConnectedSpace ℂ _
    have : LocallyPathConnectedSpace ↥(bad D)ᶜ :=
      (bad_finite g.ne).isClosed.isOpen_compl.locallyPathConnectedSpace
    have := Coverings.Classification.localSpace (covering g hd isClopen_univ)
    exact (Homeomorph.Set.univ (Curve F D)).symm.locallyConnectedSpace
  have ne (y : ↥(bad D)ᶜ) : ((fst : Curve F D → _) ⁻¹' {y}).Nonempty :=
    nonempty_of_ncard_ne_zero (by rw [fibre_ncard g]; exact hd)
  obtain ⟨y₀⟩ : Nonempty ↥(bad D)ᶜ := inferInstance
  obtain ⟨e₀, he₀⟩ := ne y₀
  let K := connectedComponent e₀
  have hK : IsClopen K := isClopen_connectedComponent
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have cov := covering g hd hK
  let m := Nat.card (proj K ⁻¹' {y₀})
  have hm (y) : Nat.card (proj K ⁻¹' {y}) = m := by
    obtain ⟨i⟩ := Coverings.Sheets.sheets cov y y₀
    exact Nat.card_congr i
  have fin (y) : Finite (proj K ⁻¹' {y}) :=
    ((fibre_finite g hd y).preimage (f := (Subtype.val : K → Curve F D))
      Subtype.val_injective.injOn)
  have hm0 : m ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨⟨e₀, mem_connectedComponent⟩, he₀⟩, fin y₀⟩
  obtain ⟨X, _, _, _, _, _, _, ι, x, y, T⟩ := complete g hd hK hm
  have nc : ¬ ∃ q, ∀ z, x z = q := nonconstant T.degree
  -- the coefficients are rational
  choose P Q hQ bf using fun k => AlgebraicTrace.rational
    ((symm_prod T.filled.holo nc T.degree y k).mero T.filled.holo nc T.mero)
  have allbad : (⋃ k ∈ Finset.range (m + 1), {a : ℂ | ¬ ((Q k).eval a ≠ 0 ∧
      (∏ᶠ z ∈ x ⁻¹' {(a : OnePoint ℂ)}, (Polynomial.X - C (y z))).coeff k * (Q k).eval a =
        (P k).eval a)}).Finite := (Finset.finite_toSet _).biUnion fun k _ => bf k
  have rel {a : ℂ} (ha : a ∉ ⋃ k ∈ Finset.range (m + 1), {a : ℂ | ¬ ((Q k).eval a ≠ 0 ∧
      (∏ᶠ z ∈ x ⁻¹' {(a : OnePoint ℂ)}, (Polynomial.X - C (y z))).coeff k * (Q k).eval a =
        (P k).eval a)}) (b : ℂ) : (assemble P Q (m + 1)).evalEval a b =
      (∏ j ∈ Finset.range (m + 1), Q j).eval a * ∏ᶠ z ∈ x ⁻¹' {(a : OnePoint ℂ)}, (b - y z) ∧
      (∏ j ∈ Finset.range (m + 1), Q j).eval a ≠ 0 := by
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at ha
    have fi := (T.degree (a : OnePoint ℂ)).1
    constructor
    · rw [assemble_eval fun k hk => (ha k (Finset.mem_range.mpr hk)).2]
      congr 1
      have dg : (∏ᶠ z ∈ x ⁻¹' {(a : OnePoint ℂ)}, (Polynomial.X - C (y z))).natDegree < m + 1 := by
        rw [finprod_mem_eq_finite_toFinset_prod _ fi, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _, Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _,
          Finset.sum_const, smul_eq_mul, mul_one,
          ← ncard_eq_toFinset_card _ fi]
        exact Nat.lt_succ_of_le (fibre_card T.filled.holo nc T.degree _)
      rw [← eval_eq_sum_range' dg, finprod_mem_eq_finite_toFinset_prod _ fi,
        finprod_mem_eq_finite_toFinset_prod _ fi, eval_prod]
      simp
    · rw [eval_prod, Finset.prod_ne_zero_iff]
      exact fun k hk => (ha k hk).1
  have inf : ((⋃ k ∈ Finset.range (m + 1), {a : ℂ | ¬ ((Q k).eval a ≠ 0 ∧
      (∏ᶠ z ∈ x ⁻¹' {(a : OnePoint ℂ)}, (Polynomial.X - C (y z))).coeff k * (Q k).eval a =
        (P k).eval a)}) ∪ (D.roots.toFinset : Set ℂ))ᶜ.Infinite :=
    (allbad.union (Finset.finite_toSet _)).infinite_compl
  have H0 : assemble P Q (m + 1) ≠ 0 := by
    obtain ⟨a, ha⟩ := inf.nonempty
    rw [mem_compl_iff, mem_union, not_or] at ha
    have fi := (T.degree (a : OnePoint ℂ)).1
    obtain ⟨b, hb⟩ := (fi.image y).infinite_compl.nonempty
    intro h0
    have := (rel ha.1 b).1
    rw [h0, evalEval_zero, finprod_mem_eq_finite_toFinset_prod _ fi] at this
    refine mul_ne_zero (rel ha.1 b).2 (Finset.prod_ne_zero_iff.mpr fun z hz h => ?_) this.symm
    exact hb ⟨z, by simpa using hz, (sub_eq_zero.mp h).symm⟩
  have le := degree_le hF hd H0 (inf.mono fun a ha => by
    rw [mem_compl_iff, mem_union, not_or] at ha
    have hD : D.eval a ≠ 0 := by simpa [g.ne] using ha.2
    let w : ↥(bad D)ᶜ := ⟨a, coe_not_bad.mpr hD⟩
    obtain ⟨⟨e, he⟩, -⟩ := Nat.card_ne_zero.mp ((hm w).symm ▸ hm0)
    have ea : e.1.1.1 = a := OnePoint.coe_injective (congrArg Subtype.val he)
    refine ⟨e.1.1.2, ea ▸ e.1.2.1, ?_⟩
    rw [(rel ha.1 _).1]
    have fi := (T.degree (a : OnePoint ℂ)).1
    rw [finprod_mem_eq_finite_toFinset_prod _ fi,
      Finset.prod_eq_zero (i := ι e) (by
        rw [Finite.mem_toFinset, mem_preimage, T.filled.agrees, he, mem_singleton_iff]) (by rw [T.coord, sub_self]),
      mul_zero])
  have dm := le.trans (assemble_degree P Q m)
  -- so the component is everything
  have all (e : Curve F D) : e ∈ K := by
    have im : Subtype.val '' (proj K ⁻¹' {fst e}) ⊆ (fst : Curve F D → _) ⁻¹' {fst e} := by
      rintro _ ⟨e', h, rfl⟩; exact h
    have := eq_of_subset_of_ncard_le im (by
      rw [fibre_ncard g, ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq, hm]
      exact dm) (fibre_finite g hd _)
    obtain ⟨e', -, h⟩ := this.symm ▸ (show e ∈ (fst : Curve F D → _) ⁻¹' {fst e} from rfl)
    exact h ▸ e'.2
  have : K = univ := eq_univ_of_forall all
  exact connectedSpace_iff_univ.mpr (this ▸ isConnected_connectedComponent)

end
end Arche.Lessons.RiemannSurfaces.AlgebraicComplete
