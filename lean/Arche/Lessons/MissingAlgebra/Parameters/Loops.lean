import Arche.Lessons.MissingAlgebra.Parameters.Shared
import Arche.Lessons.Contractions.ImplicitFunction
import Arche.Lessons.Coverings.HomotopyLifting

/-! # Loops of coefficients permute the roots (`fld.parameter.loops`) -/

namespace Arche.Lessons.MissingAlgebra.Parameters.Loops

open Polynomial Set Topology unitInterval

variable {n : ℕ}

/-! ### Step 1. Complements of zero sets are path connected -/

/-- The polynomial `z ↦ Q(r + z(r' - r))`. -/
noncomputable def line (Q : MvPolynomial (Fin n) ℂ) (r r' : Fin n → ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun i => C (r i) + X * C (r' i - r i)) Q

theorem line_eval (Q : MvPolynomial (Fin n) ℂ) (r r' : Fin n → ℂ) (z : ℂ) :
    (line Q r r').eval z = MvPolynomial.eval (r + z • (r' - r)) Q := by
  have h : ((evalRingHom z).comp (algebraMap ℂ ℂ[X])) = RingHom.id ℂ := by ext; simp
  rw [line, ← coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, h,
    MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
  congr 1
  ext i; simp

theorem pathConnected {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    IsPathConnected {r : Fin n → ℂ | MvPolynomial.eval r Q ≠ 0} := by
  -- it is not empty
  obtain ⟨r, hr⟩ : ∃ r, MvPolynomial.eval r Q ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext fun r => by rw [h r, map_zero])
  refine ⟨r, hr, fun {r'} hr' => ?_⟩
  -- the finitely many zeros on the complex line through `r` and `r'`
  have h0 : (line Q r r').eval 0 ≠ 0 := by rw [line_eval]; simpa using hr
  have h1 : (line Q r r').eval 1 ≠ 0 := by rw [line_eval]; simpa using hr'
  have hne : line Q r r' ≠ 0 := fun h => h0 (by rw [h, eval_zero])
  have hfin : {z | (line Q r r').eval z = 0}.Finite :=
    ((line Q r r').roots.toFinset.finite_toSet).subset fun z hz => by
      simpa [hne] using hz
  -- a path from `0` to `1` in the plane without these zeros, and its image
  have hc := hfin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨γ, hγ⟩ := hc.joinedIn 0 h0 1 h1
  refine ⟨(γ.map (f := fun z : ℂ => r + z • (r' - r)) (by fun_prop)).cast (by simp) (by simp),
    fun t => ?_⟩
  have := hγ t
  simpa [line_eval] using this

/-! ### Step 2. The set of the coefficients -/

/-- The discriminant as a polynomial in the coefficients. -/
noncomputable def disc (n : ℕ) : MvPolynomial (Fin n) ℂ :=
  resultant (gen MvPolynomial.X) (derivative (gen MvPolynomial.X)) n (n - 1)

theorem disc_eval (a : Fin n → ℂ) :
    MvPolynomial.eval a (disc n) ≠ 0 ↔ {x | (gen a).IsRoot x}.ncard = n := by
  have h : (gen (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ)).map (MvPolynomial.eval a) =
      gen a := by
    rw [gen_map]; congr 1; ext i; simp
  rw [card_roots_iff, disc, ← resultant_map_map, ← derivative_map, h, Polynomial.Separable, Ne,
    show resultant (gen a) (derivative (gen a)) n (n - 1) =
      resultant (gen a) (derivative (gen a)) by
      rw [natDegree_derivative, gen_natDegree],
    resultant_eq_zero_iff]
  simp [(gen_monic a).ne_zero]

theorem disc_ne_zero : disc n ≠ 0 := by
  -- the polynomial with the roots `0, 1, …, n - 1`
  let f : ℂ[X] := ∏ i : Fin n, (X - C ((i : ℕ) : ℂ))
  have hm : f.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hd : f.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C]; simp
  intro h
  refine (disc_eval (fun i : Fin n => f.coeff (n - 1 - i))).2 ?_ (by rw [h, map_zero])
  rw [card_roots_iff, gen_of_monic hm hd]
  exact separable_prod_X_sub_C_iff.2 fun i j h => Fin.ext (by exact_mod_cast h)

theorem base_eq (P : MvPolynomial (Fin n) ℂ) :
    Base P = {a | MvPolynomial.eval a (P * disc n) ≠ 0} := by
  ext a
  change _ ∧ _ ↔ MvPolynomial.eval a (P * disc n) ≠ 0
  rw [map_mul, mul_ne_zero_iff, disc_eval]

theorem base_open (P : MvPolynomial (Fin n) ℂ) : IsOpen (Base P) := by
  rw [base_eq]
  exact isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const

/-! ### Step 3. Simple roots form a covering -/

/-- Near a point of `B` the roots are `n` continuous functions with values in disjoint open sets. -/
theorem local_roots (P : MvPolynomial (Fin n) ℂ) {a : Fin n → ℂ} (ha : a ∈ Base P) :
    ∃ V : Set (Fin n → ℂ), IsOpen V ∧ a ∈ V ∧ V ⊆ Base P ∧ ∃ D : Fin n → Set ℂ,
      (∀ i, IsOpen (D i)) ∧ (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧
      ∃ ξ : Fin n → (Fin n → ℂ) → ℂ, (∀ i, ContinuousOn (ξ i) V) ∧
        ∀ b ∈ V, (∀ i, ξ i b ∈ D i) ∧ ∀ x, (gen b).IsRoot x ↔ ∃ i, ξ i b = x := by
  obtain ⟨r, hr, hroot⟩ := exists_list ha.2
  obtain ⟨W, hW, hdis⟩ := (Set.finite_range r).t2_separation
  let G : (Fin n → ℂ) × ℂ → ℂ := fun p => (gen p.1).eval p.2
  have hG : ContDiff ℝ 1 G := by
    have : G = fun p => p.2 ^ n + ∑ i : Fin n, p.1 i * p.2 ^ (n - 1 - (i : ℕ)) :=
      funext fun p => gen_eval _ _
    rw [this]; fun_prop
  -- the derivative at a simple root is not zero
  have hsep := (card_roots_iff a).1 ha.2
  have hinv (i : Fin n) : (Contractions.ImplicitFunction.dy G (a, r i)).IsInvertible := by
    have hd : (derivative (gen a)).eval (r i) ≠ 0 := by
      have := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := r i)
        (by simpa using (hroot (r i)).2 ⟨i, rfl⟩)
      simpa using this
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hd), ?_⟩
    have h1 : HasFDerivAt (fun y => G (a, y)) (Contractions.ImplicitFunction.dy G (a, r i)) (r i) :=
      ((hG.differentiable one_ne_zero (a, r i)).hasFDerivAt).comp (r i)
        (hasFDerivAt_prodMk_right a (r i))
    have h2 := (((gen a).hasDerivAt (r i)).hasFDerivAt).restrictScalars ℝ
    rw [h1.unique h2]
    ext; simp [Units.smul_def, mul_comm]
  -- each simple root is a function of the coefficients
  choose ρ s hρ hs _ g ga hg hgs using fun i =>
    Contractions.ImplicitFunction.graph isOpen_univ hG.contDiffOn (mem_univ (a, r i))
      ((hroot (r i)).2 ⟨i, rfl⟩) (hinv i)
  let V := Base P ∩ ⋂ i, (Metric.ball a (ρ i) ∩ g i ⁻¹' W (r i))
  have hV : ∀ b ∈ V, ∀ i, b ∈ Metric.ball a (ρ i) ∧ g i b ∈ W (r i) := fun b hb i =>
    mem_iInter.1 hb.2 i
  have hD : ∀ i j, i ≠ j → Disjoint (W (r i)) (W (r j)) := fun i j hij =>
    hdis ⟨i, rfl⟩ ⟨j, rfl⟩ fun h => hij (hr h)
  refine ⟨V, (base_open P).inter (isOpen_iInter_of_finite fun i =>
    (hg i).continuousOn.isOpen_inter_preimage Metric.isOpen_ball (hW _).2),
    ⟨ha, mem_iInter.2 fun i => ⟨Metric.mem_ball_self (hρ i), by
      rw [mem_preimage, ga]; exact (hW _).1⟩⟩, inter_subset_left,
    fun i => W (r i), fun i => (hW _).2, hD, g, fun i => (hg i).continuousOn.mono
      fun b hb => (hV b hb i).1, fun b hb => ⟨fun i => (hV b hb i).2, ?_⟩⟩
  -- `n` different roots are all roots
  have hrt (i : Fin n) : (gen b).IsRoot (g i b) :=
    ((hgs i b (hV b hb i).1).2.1 _ (hgs i b (hV b hb i).1).1).2 rfl
  have hinj : Function.Injective fun i => g i b := fun i j h => by
    by_contra hij
    exact Set.disjoint_left.1 (hD i j hij) (hV b hb i).2 (by
      have h : g i b = g j b := h
      rw [h]; exact (hV b hb j).2)
  intro x
  rw [IsRoot.def, gen_prod hinj hrt, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

/-- The set `{(a, x) ∈ B × ℂ : f_a(x) = 0}`. -/
abbrev Total (P : MvPolynomial (Fin n) ℂ) := {q : Base P × ℂ // (gen q.1.1).IsRoot q.2}

/-- The projection to `B`. -/
def proj (P : MvPolynomial (Fin n) ℂ) (q : Total P) : Base P := q.1.1

theorem sheets (P : MvPolynomial (Fin n) ℂ) (b : Base P) :
    IsEvenlyCovered (proj P) b (Fin n) := by
  obtain ⟨a, ha⟩ := b
  obtain ⟨V, hV, haV, -, D, hD, hdis, ξ, hξ, hall⟩ := local_roots P ha
  refine ⟨inferInstance, Subtype.val ⁻¹' V, haV, hV.preimage continuous_subtypeVal,
    (hV.preimage continuous_subtypeVal).preimage
      (continuous_fst.comp continuous_subtypeVal), ?_⟩
  -- the index of the disc in which a root lies
  have hidx (q : proj P ⁻¹' (Subtype.val ⁻¹' V)) : ∃ i, ξ i q.1.1.1.1 = q.1.1.2 :=
    ((hall _ q.2).2 _).1 q.1.2
  choose idx hi using hidx
  have huniq (q) (i : Fin n) (h : q.1.1.2 ∈ D i) : idx q = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hdis _ _ hne) (hi q ▸ (hall _ q.2).1 _) h
  have hpre (i : Fin n) : idx ⁻¹' {i} = {q | q.1.1.2 ∈ D i} := by
    ext q
    refine ⟨fun h => ?_, huniq q i⟩
    have h : idx q = i := h
    change q.1.1.2 ∈ D i
    rw [← h, ← hi q]; exact (hall _ q.2).1 _
  have hsnd : Continuous fun q : proj P ⁻¹' (Subtype.val ⁻¹' V) => q.1.1.2 := by fun_prop
  have hcont : Continuous idx := continuous_discrete_rng.2 fun i => by
    rw [hpre]; exact (hD i).preimage hsnd
  refine ⟨{
    toFun := fun q => (⟨q.1.1.1, q.2⟩, idx q)
    invFun := fun w => ⟨⟨(w.1.1, ξ w.2 w.1.1.1), ((hall _ w.1.2).2 _).2 ⟨_, rfl⟩⟩, w.1.2⟩
    left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext rfl (hi q)))
    right_inv := fun w => Prod.ext rfl (huniq _ _ ((hall _ w.1.2).1 _))
    continuous_toFun := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) hcont
      exact continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _) _
      refine continuous_prod_of_discrete_right.2 fun i => ?_
      exact (hξ i).comp_continuous (by fun_prop) fun w => w.2 }, fun q => rfl⟩

theorem covering (P : MvPolynomial (Fin n) ℂ) : IsCoveringMap (proj P) := fun b =>
  (sheets P b).to_isEvenlyCovered_preimage

/-- Each root at the beginning of a path in `B` is followed in exactly one continuous way. -/
theorem follow (P : MvPolynomial (Fin n) ℂ) (γ : C(I, Base P)) {x : ℂ}
    (hx : (gen (γ 0).1).IsRoot x) :
    ∃! ξ : C(I, ℂ), ξ 0 = x ∧ ∀ s, (gen (γ s).1).IsRoot (ξ s) := by
  obtain ⟨g, ⟨hg, hg0⟩, hu⟩ := Coverings.HomotopyLifting.path (covering P) γ
    ⟨(γ 0, x), hx⟩ rfl
  have hγ (s : I) : (g s).1.1 = γ s := congrFun hg s
  refine ⟨⟨fun s => (g s).1.2, by fun_prop⟩, ⟨by simp [hg0], fun s => ?_⟩, fun ξ hξ => ?_⟩
  · have := (g s).2; rw [hγ] at this; exact this
  · have := hu ⟨fun s => ⟨(γ s, ξ s), hξ.2 s⟩, by fun_prop⟩
      ⟨funext fun s => rfl, Subtype.ext (Prod.ext rfl hξ.1)⟩
    ext s
    rw [← this]; rfl

/-! ### Step 4. Every permutation occurs -/

/-- Along `γ` the root `x` moves to `y`. -/
def Moves {P : MvPolynomial (Fin n) ℂ} {a b : Base P} (γ : Path a b) (x y : ℂ) : Prop :=
  ∃ ξ : C(I, ℂ), ξ 0 = x ∧ ξ 1 = y ∧ ∀ s, (gen (γ s).1).IsRoot (ξ s)

/-- The coefficients of `∏ (x - rᵢ)`. -/
noncomputable def coeffs {R : Type*} [CommRing R] (r : Fin n → R) (i : Fin n) : R :=
  (∏ j, (X - C (r j))).coeff (n - 1 - i)

theorem gen_coeffs (r : Fin n → ℂ) : gen (coeffs r) = ∏ j, (X - C (r j)) := by
  refine gen_of_monic (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _) ?_
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C]; simp

theorem gen_injective : Function.Injective (gen : (Fin n → ℂ) → ℂ[X]) := fun a b h => by
  ext i; rw [← gen_coeff a i, h, gen_coeff]

/-- The coefficients are given by polynomials in the roots. -/
theorem coeffs_eval (r : Fin n → ℂ) (i : Fin n) :
    MvPolynomial.eval r (coeffs (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ) i) =
      coeffs r i := by
  rw [coeffs, ← coeff_map, Polynomial.map_prod]; simp [coeffs]

theorem coeffs_continuous : Continuous (coeffs : (Fin n → ℂ) → Fin n → ℂ) :=
  continuous_pi fun i => by
    simp_rw [← coeffs_eval]; exact MvPolynomial.continuous_eval _

/-- The polynomial `P(c(r)) ∏_{i<j} (rᵢ - rⱼ)`. -/
noncomputable def pull (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (coeffs MvPolynomial.X) P *
    ∏ i, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X i - MvPolynomial.X j)

theorem pull_eval (P : MvPolynomial (Fin n) ℂ) (r : Fin n → ℂ) :
    MvPolynomial.eval r (pull P) ≠ 0 ↔ coeffs r ∈ Base P := by
  have h1 : MvPolynomial.eval r (MvPolynomial.aeval (coeffs MvPolynomial.X) P) =
      MvPolynomial.eval (coeffs r) P := by
    rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    change MvPolynomial.aeval r (MvPolynomial.aeval _ P) = MvPolynomial.aeval _ P
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    ext i; rw [MvPolynomial.aeval_eq_eval]; exact coeffs_eval r i
  have h2 : MvPolynomial.eval r (∏ i, ∏ j ∈ Finset.Ioi i,
      (MvPolynomial.X i - MvPolynomial.X j)) ≠ 0 ↔ Function.Injective r := by
    simp only [map_prod, map_sub, MvPolynomial.eval_X, Finset.prod_ne_zero_iff,
      Finset.mem_univ, Finset.mem_Ioi, sub_ne_zero, true_implies]
    constructor
    · intro h i j hij
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd hij (h i j h')
      · exact h'
      · exact absurd hij.symm (h j i h')
    · exact fun h i j hij h' => hij.ne (h h')
  change _ ↔ _ ∧ _
  rw [pull, map_mul, mul_ne_zero_iff, h1, h2, card_roots_iff, gen_coeffs,
    separable_prod_X_sub_C_iff]

theorem permutation (P : MvPolynomial (Fin n) ℂ) (a : Base P)
    (π : Equiv.Perm {x // (gen a.1).IsRoot x}) :
    ∃ γ : Path a a, ∀ x : {x // (gen a.1).IsRoot x}, Moves γ x (π x) := by
  -- the roots in some order, and in the order given by `π`
  obtain ⟨r, hr, hroot⟩ := exists_list a.2.2
  let r' : Fin n → ℂ := fun i => π ⟨r i, (hroot _).2 ⟨i, rfl⟩⟩
  have hr' : Function.Injective r' := fun i j h =>
    hr (congrArg Subtype.val (π.injective (Subtype.ext h)))
  have hc : coeffs r = a := gen_injective (by
    rw [gen_coeffs, gen_prod hr fun i => (hroot _).2 ⟨i, rfl⟩])
  have hc' : coeffs r' = a := gen_injective (by
    rw [gen_coeffs, gen_prod hr' fun i => (π _).2])
  have h1 : MvPolynomial.eval r (pull P) ≠ 0 := (pull_eval P r).2 (hc ▸ a.2)
  have h2 : MvPolynomial.eval r' (pull P) ≠ 0 := (pull_eval P r').2 (hc' ▸ a.2)
  -- a path of the roots, and its image, a loop of the coefficients
  obtain ⟨δ, hδ⟩ := (pathConnected (Q := pull P) fun h => h1 (by rw [h, map_zero])).joinedIn
    r h1 r' h2
  let γ : Path a a :=
    { toFun := fun s => ⟨coeffs (δ s), (pull_eval P _).1 (hδ s)⟩
      continuous_toFun := (coeffs_continuous.comp δ.continuous).subtype_mk _
      source' := Subtype.ext (by simp [hc])
      target' := Subtype.ext (by simp [hc']) }
  refine ⟨γ, fun x => ?_⟩
  obtain ⟨i, hi⟩ := (hroot x).1 x.2
  refine ⟨⟨fun s => δ s i, (continuous_apply i).comp δ.continuous⟩, by simp [hi], ?_, fun s => ?_⟩
  · simp only [ContinuousMap.coe_mk, Path.target, r']
    congr 2; exact Subtype.ext hi
  · change (gen (coeffs (δ s))).IsRoot _
    rw [gen_coeffs, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- `fld.parameter.loops.proof`. Let `n ≥ 1` and `P ≠ 0`.
(a) `B` is the set of the points at which a nonzero polynomial does not vanish; it is not empty
and path connected. (b) The projection of `{(a, x) ∈ B × ℂ : f_a(x) = 0}` to `B` is a covering with
`n` sheets, and along a path in `B` each root at the beginning is followed in exactly one
continuous way. (c) Every permutation of the roots of `f_a` comes from a loop in `B` at `a`. -/
theorem loops (_hn : 1 ≤ n) (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    ((∃ D : MvPolynomial (Fin n) ℂ, D ≠ 0 ∧ Base P = {a | MvPolynomial.eval a D ≠ 0}) ∧
      (Base P).Nonempty ∧ IsPathConnected (Base P)) ∧
    (IsCoveringMap (proj P) ∧ (∀ b, IsEvenlyCovered (proj P) b (Fin n)) ∧
      ∀ (γ : C(I, Base P)) (x : ℂ), (gen (γ 0).1).IsRoot x →
        ∃! ξ : C(I, ℂ), ξ 0 = x ∧ ∀ s, (gen (γ s).1).IsRoot (ξ s)) ∧
    ∀ (a : Base P) (π : Equiv.Perm {x // (gen a.1).IsRoot x}),
      ∃ γ : Path a a, ∀ x : {x // (gen a.1).IsRoot x}, Moves γ x (π x) := by
  have hD : P * disc n ≠ 0 := mul_ne_zero hP disc_ne_zero
  have hc : IsPathConnected (Base P) := by rw [base_eq]; exact pathConnected hD
  exact ⟨⟨⟨_, hD, base_eq P⟩, hc.nonempty, hc⟩,
    ⟨covering P, sheets P, fun γ x hx => follow P γ hx⟩, permutation P⟩

end Arche.Lessons.MissingAlgebra.Parameters.Loops
