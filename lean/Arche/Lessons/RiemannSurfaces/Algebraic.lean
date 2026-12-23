import Arche.Lessons.RiemannSurfaces.AlgebraicComplete

/-! The Riemann surface of an irreducible polynomial in two unknowns:
`geo.riemann-surfaces.algebraic.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.Algebraic
noncomputable section
open Set Filter Metric Polynomial Topology
open Arche.Lessons.RiemannSurfaces Shared Functions Degree EgSphereTorus AlgebraicPoly
  AlgebraicTrace AlgebraicCover AlgebraicComplete PuncturesUnique
open scoped Manifold ContDiff

/-- A polynomial in two meromorphic functions is meromorphic. -/
lemma mero_eval {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {u v : X → ℂ} (hu : Mero u)
    (hv : Mero v) (G : ℂ[X][X]) : Mero fun p => G.evalEval (u p) (v p) := by
  intro p
  have one (P : ℂ[X]) : MeromorphicAt (fun z => P.eval (u ((chartAt ℂ p).symm z)))
      (chartAt ℂ p p) := by
    induction P using Polynomial.induction_on' with
    | add P Q h1 h2 => simpa only [eval_add] using MeromorphicAt.fun_add h1 h2
    | monomial n a =>
      simpa only [eval_monomial] using (MeromorphicAt.const a _).fun_mul ((hu p).fun_pow n)
  change MeromorphicAt _ _
  induction G using Polynomial.induction_on' with
  | add P Q h1 h2 => simpa only [evalEval_add] using MeromorphicAt.fun_add h1 h2
  | monomial n a =>
    have e (z w : ℂ) : (monomial n a).evalEval z w = a.eval z * w ^ n := by
      rw [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
    simp only [e]
    exact (one a).fun_mul ((hv p).fun_pow n)

/-- The interpolation of step 4: `∑ G_k(a) b ^ k = h(e) F_y(a, b)`, where `G_k` are the
coefficients of `∑ h(P_i) F(a, Y) / (Y - b_i)`. -/
lemma interpolate {F : ℂ[X][X]} {X : Type*} {T : Set X} (fi : T.Finite) {a : ℂ} {y h : X → ℂ}
    (inj : InjOn y T) (z : ∀ p ∈ T, F.evalEval a (y p) = 0) {e : X} (he : e ∈ T) :
    ∑ k ∈ Finset.range F.natDegree, (∑ᶠ p ∈ T, h p * (quo F k).evalEval a (y p)) * y e ^ k =
      h e * (derivative F).evalEval a (y e) := by
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ fi, Finset.sum_mul]
  rw [Finset.sum_comm]
  have m : e ∈ fi.toFinset := fi.mem_toFinset.mpr he
  rw [Finset.sum_eq_single_of_mem e m]
  · rw [← quo_self a (y e) (z e he), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  · intro p hp ne
    have hp := fi.mem_toFinset.mp hp
    have q := quo_mul a (y p) (z p hp) (y e)
    rw [z e he, mul_eq_zero] at q
    have := q.resolve_right fun h => ne (inj hp he (sub_eq_zero.mp h).symm)
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, this, mul_zero]

/-- `geo.riemann-surfaces.algebraic.proof`: for an irreducible polynomial `F` of degree `d ≥ 1`
in `y` there are a compact Riemann surface and meromorphic functions `x`, `y` on it with
`F(x, y) = 0`, such that `(x, y)` is a bijection of the surface without a finite set to the curve
without a finite set; `x` has the degree `d`; and every meromorphic function is a quotient of
polynomials in `x` and `y`. -/
theorem algebraic (F : ℂ[X][X]) (hF : Irreducible F) (hd : 1 ≤ F.natDegree) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
      (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X) (x y : X → OnePoint ℂ),
      (Holo x ∧ ∃ p, x p ≠ OnePoint.infty) ∧ (Holo y ∧ ∃ p, y p ≠ OnePoint.infty) ∧
      (∀ p, x p ≠ OnePoint.infty → y p ≠ OnePoint.infty →
        F.evalEval (toC (x p)) (toC (y p)) = 0) ∧
      (∃ (A : Set X) (B : Set (ℂ × ℂ)), A.Finite ∧ B.Finite ∧
        (∀ p ∉ A, x p ≠ OnePoint.infty ∧ y p ≠ OnePoint.infty) ∧
        BijOn (fun p => (toC (x p), toC (y p))) Aᶜ
          ({c : ℂ × ℂ | F.evalEval c.1 c.2 = 0} \ B)) ∧
      IsDegree x F.natDegree ∧
      ∀ h : X → OnePoint ℂ, Holo h → (∃ p, h p ≠ OnePoint.infty) →
        ∃ G H : ℂ[X][X], {p | ¬ (x p ≠ OnePoint.infty ∧ y p ≠ OnePoint.infty ∧
          H.evalEval (toC (x p)) (toC (y p)) ≠ 0 ∧
          h p = ((G.evalEval (toC (x p)) (toC (y p)) / H.evalEval (toC (x p)) (toC (y p)) : ℂ) :
            OnePoint ℂ))}.Finite := by
  have hd : F.natDegree ≠ 0 := by omega
  obtain ⟨D, g⟩ := exists_good hF hd
  have := connected g hd hF
  have : ConnectedSpace (univ : Set (Curve F D)) :=
    isConnected_iff_connectedSpace.mp isConnected_univ
  have card (y) : Nat.card (proj (univ : Set (Curve F D)) ⁻¹' {y}) = F.natDegree := by
    rw [← fibre_ncard g y, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, trivial⟩, e.2⟩, fun _ => rfl,
      fun _ => rfl⟩
  obtain ⟨X, _, _, _, _, _, _, ι, x, y, T⟩ := complete g hd isClopen_univ card
  obtain ⟨Y, hY, nY, -, -, aY⟩ := fill T.mero
  have Ye (e) : Y (ι e) = (e.1.1.2 : ℂ) := by rw [aY _ (T.hol e), T.coord]
  have xe (e) : x (ι e) = (e.1.1.1 : ℂ) := T.filled.agrees e
  obtain ⟨e₀⟩ : Nonempty (univ : Set (Curve F D)) := inferInstance
  have hx := T.filled.holo
  have nc : ¬ ∃ q, ∀ z, x z = q := nonconstant T.degree
  have near (p : X) : ∀ᶠ q in 𝓝[≠] p, q ∈ range ι := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((T.filled.cofinite.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds (x := p) (by simp)),
      self_mem_nhdsWithin] with q h1 h2
    by_contra h
    exact h1 ⟨h, h2⟩
  refine ⟨X, _, _, ‹_›, ‹_›, ‹_›, ‹_›, x, Y, ⟨hx, ι e₀, by simp [xe]⟩, ⟨hY, nY⟩, ?_, ?_, T.degree, ?_⟩
  · -- the equation holds on the curve, and at the other points by continuity
    intro p h1 h2
    have c := (zeroPart (hx p) h1).continuousAt.prodMk (zeroPart (hY p) h2).continuousAt
    have cF : Continuous fun c : ℂ × ℂ => F.evalEval c.1 c.2 := curve_cont F
    have t := (cF.continuousAt.comp c).mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
    have := punctured p
    refine tendsto_nhds_unique t (tendsto_const_nhds.congr' ?_)
    filter_upwards [near p] with q hq
    obtain ⟨e, rfl⟩ := hq
    simp only [Function.comp, xe, Ye, toC_coe]
    exact e.1.2.1.symm
  · refine ⟨(range ι)ᶜ, {c | F.evalEval c.1 c.2 = 0 ∧ D.eval c.1 = 0}, T.filled.cofinite, ?_, ?_, ?_⟩
    · refine (D.roots.toFinset.finite_toSet.biUnion fun a _ =>
        (zeros_finite hF hd a).image (Prod.mk a)).subset ?_
      rintro ⟨a, b⟩ ⟨h1, h2⟩
      exact mem_biUnion (x := a) (by simpa [g.ne] using h2) ⟨b, h1, rfl⟩
    · intro p hp
      obtain ⟨e, rfl⟩ := not_not.mp hp
      simp [xe, Ye]
    · rw [compl_compl]
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨e, rfl⟩
        simp only [xe, Ye, toC_coe]
        exact ⟨e.1.2.1, fun h => e.1.2.2 h.2⟩
      · rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ h
        simp only [xe, Ye, toC_coe] at h
        exact congrArg ι (Subtype.ext (Subtype.ext h))
      · rintro c ⟨h1, h2⟩
        let e : Curve F D := ⟨c, h1, fun h => h2 ⟨h1, h⟩⟩
        exact ⟨ι ⟨e, trivial⟩, mem_range_self _, by simp only [xe, Ye, toC_coe]; rfl⟩
  · intro h hh nh
    have mx := mero_toC hx
    have ms (k : ℕ) : Mero fun p => toC (h p) * (quo F k).evalEval (toC (x p)) (y p) :=
      fun p => (mero_toC hh p).mul (mero_eval mx T.mero (quo F k) p)
    choose P Q hQ bf using fun k => AlgebraicTrace.rational
      ((symm_sum hx nc T.degree _).mero hx nc (ms k))
    let V := ∏ j ∈ Finset.range F.natDegree, Q j
    refine ⟨assemble P Q F.natDegree, C V * derivative F, ?_⟩
    have b1 := ((Finset.range F.natDegree).finite_toSet.biUnion fun k _ => bf k).image
      ((↑) : ℂ → OnePoint ℂ)
    have b2 : (x ⁻¹' _).Finite := b1.preimage' fun q _ => (T.degree q).1
    have b3 : (h ⁻¹' {OnePoint.infty}).Finite := by
      by_cases hn : ∃ q, ∀ p, h p = q
      · obtain ⟨q, hq⟩ := hn
        obtain ⟨p, hp⟩ := nh
        exact finite_empty.subset fun z hz => hp ((hq p).trans ((hq z).symm.trans hz))
      · exact fibre hh hn _
    refine ((T.filled.cofinite.union b2).union b3).subset fun p hp => ?_
    by_contra hc
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hc
    obtain ⟨⟨⟨e, rfl⟩, h2⟩, h3⟩ := hc
    refine hp ⟨by simp [xe], by simp [Ye], ?_⟩
    simp only [xe, Ye, toC_coe]
    have good : ∀ k < F.natDegree, (Q k).eval e.1.1.1 ≠ 0 ∧
        (∑ᶠ p ∈ x ⁻¹' {((e.1.1.1 : ℂ) : OnePoint ℂ)},
          toC (h p) * (quo F k).evalEval (toC (x p)) (y p)) * (Q k).eval e.1.1.1 =
          (P k).eval e.1.1.1 := by
      intro k hk
      by_contra hb
      exact h2 ⟨e.1.1.1, mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) hb, (xe e).symm⟩
    have hV : V.eval e.1.1.1 ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      exact fun k hk => (good k (Finset.mem_range.mp hk)).1
    have hD := g.der _ _ e.1.2.2 e.1.2.1
    have hH : (C V * derivative F).evalEval e.1.1.1 e.1.1.2 ≠ 0 := by
      rw [evalEval_mul, evalEval_C]; exact mul_ne_zero hV hD
    refine ⟨hH, ?_⟩
    have fib (p) (hp : p ∈ x ⁻¹' {((e.1.1.1 : ℂ) : OnePoint ℂ)}) : ∃ e', ι e' = p ∧ e'.1.1.1 = e.1.1.1 := by
      have sub : ι '' (proj univ ⁻¹' {proj univ e}) ⊆ x ⁻¹' {((e.1.1.1 : ℂ) : OnePoint ℂ)} := by
        rintro _ ⟨e1, h1, rfl⟩
        exact (T.filled.agrees e1).trans (congrArg Subtype.val h1)
      have eq := eq_of_subset_of_ncard_le sub (by
        rw [ncard_image_of_injective _ T.filled.emb.injective,
          (Nat.card_coe_set_eq _).symm.trans (card _)]
        exact fibre_card hx nc T.degree _) (T.degree _).1
      obtain ⟨e1, h1, rfl⟩ := eq.symm ▸ hp
      exact ⟨e1, rfl, OnePoint.coe_injective (congrArg Subtype.val h1)⟩
    have := interpolate (F := F) (a := e.1.1.1) (y := y) (h := fun p => toC (h p))
      (T.degree (e.1.1.1 : ℂ)).1 (by
        intro p hp q hq hpq
        obtain ⟨e1, rfl, h1⟩ := fib p hp
        obtain ⟨e2, rfl, h2⟩ := fib q hq
        rw [T.coord, T.coord] at hpq
        exact congrArg ι (Subtype.ext (Subtype.ext (Prod.ext (h1.trans h2.symm) hpq)))) (by
        intro p hp
        obtain ⟨e1, rfl, h1⟩ := fib p hp
        rw [T.coord, ← h1]
        exact e1.1.2.1) (xe e)
    rw [T.coord] at this
    have as : (assemble P Q F.natDegree).evalEval e.1.1.1 e.1.1.2 =
        V.eval e.1.1.1 * (toC (h (ι e)) * (derivative F).evalEval e.1.1.1 e.1.1.2) := by
      rw [assemble_eval (fun k hk => (good k hk).2), ← this]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_)
      refine finsum_mem_congr rfl fun p hp => ?_
      rw [show x p = _ from hp, toC_coe]
    rw [as, evalEval_mul, evalEval_C, mul_left_comm, mul_div_cancel_right₀ _ (mul_ne_zero hV hD)]
    exact (coe_toC h3).symm

end
end Arche.Lessons.RiemannSurfaces.Algebraic
