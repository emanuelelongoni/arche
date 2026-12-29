import Arche.Lessons.Astra.FldFormulas1.Shared
import Arche.Lessons.RiemannSurfaces.AlgebraicCover

/-! Clearing the denominators without deleting any additional regular points. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Equation
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared
open Polynomial Arche.Lessons.RiemannSurfaces.AlgebraicPoly
variable {F : K[X]} {P : Poly} {a b c : ℂ} {p : Path a b}
    {x : Fiber P a} {y : Fiber P b}

theorem representing (hm : F.Monic) : ∃ P, Represents F P := by
  let d : ℂ[X] := ∏ i ∈ F.support, (F.coeff i).denom
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => RatFunc.denom_ne_zero _
  have div (i : ℕ) : (F.coeff i).denom ∣ d := by
    by_cases h : i ∈ F.support
    · exact Finset.dvd_prod_of_mem _ h
    · simp [notMem_support_iff.mp h]
  have lift : C (rat d) * F ∈ Polynomial.lifts rat := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    obtain ⟨q, hq⟩ := (RatFunc.denom_dvd hd).mp (div i)
    refine ⟨q, ?_⟩
    rw [coeff_C_mul, hq, mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero hd)]
  obtain ⟨P, e⟩ := (mem_lifts _).mp lift
  have lead : P.leadingCoeff = d := by
    apply inj
    rw [← leadingCoeff_map_of_injective inj, show P.map rat = _ from e, hm.leadingCoeff_C_mul]
  refine ⟨P, by rw [lead]; exact hd, by rw [lead]; exact e, ?_⟩
  intro a
  rw [lead]
  constructor
  · intro nonzero i
    obtain ⟨q, hq⟩ := div i
    rw [hq, eval_mul] at nonzero
    exact left_ne_zero_of_mul nonzero
  · intro nonzero
    simp only [d, eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => nonzero i

lemma degree (h : Represents F P) : P.natDegree = F.natDegree := by
  rw [← deg P, h.equation, natDegree_C_mul (RatFunc.algebraMap_ne_zero h.lead)]

/-- Specializing the cleared equation simply scales each coefficient. -/
lemma coeff (h : Represents F P) (ha : P.leadingCoeff.eval a ≠ 0) (i : ℕ) :
    (spec P a).coeff i =
      P.leadingCoeff.eval a * RatFunc.eval (RingHom.id ℂ) a (F.coeff i) := by
  have eq := congrArg (fun G : K[X] => G.coeff i) h.equation
  simp only [coeff_map, coeff_C_mul] at eq
  have frac : F.coeff i = rat (P.coeff i) / rat P.leadingCoeff := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero h.lead), mul_comm, eq]
  have cross := congrArg (eval a) ((RatFunc.num_mul_eq_mul_denom_iff h.lead).mpr frac)
  simp only [eval_mul] at cross
  change (spec P a).coeff i = P.leadingCoeff.eval a *
    ((F.coeff i).num.eval a / (F.coeff i).denom.eval a)
  rw [spec, coeff_map, coe_evalRingHom, ← mul_div_assoc, eq_div_iff ((h.poles _).mp ha i)]
  exact cross.symm.trans (mul_comm _ _)

lemma sep_iff (ha : P.leadingCoeff.eval a ≠ 0) :
    Regular P a ↔ (spec P a).Separable := by
  rw [separable_def, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  simp only [coe_aeval_eq_eval, spec, derivative_map, map_evalRingHom_eval]
  exact ⟨fun h z => or_iff_not_imp_left.mpr fun e => h.2 z (not_not.mp e),
    fun h => ⟨ha, fun z hz => (h z).resolve_left (not_not.mpr hz)⟩⟩

lemma number (ha : Regular P a) : {z : ℂ | P.evalEval a z = 0}.ncard = P.natDegree := by
  classical
  have ne := spec_ne ha.1
  have nd := nodup_roots ((sep_iff ha.1).mp ha)
  have eq : {b | P.evalEval a b = 0} = ((spec P a).roots.toFinset : Set ℂ) := by
    ext z
    simp [ne, eval_spec]
  rw [eq, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup nd,
    ← (IsAlgClosed.splits (spec P a)).natDegree_eq_card_roots, spec_degree ha.1]

lemma card (ha : Regular P a) : Nat.card (Fiber P a) = P.natDegree := number ha

lemma finiteBad (h : Represents F P) (sep : F.Separable) :
    {a | ¬ Regular P a}.Finite := by
  classical
  have sp : (P.map rat).Separable := by
    rw [h.equation]
    exact Separable.unit_mul (IsUnit.map C (isUnit_iff_ne_zero.mpr
      (RatFunc.algebraMap_ne_zero h.lead))) sep
  rw [separable_def, derivative_map] at sp
  obtain ⟨u, v, huv⟩ := sp
  obtain ⟨d, A, hd, hA⟩ := clear u
  obtain ⟨e, B, he, hB⟩ := clear v
  have iden : C e * A * P + C d * B * derivative P = C (d * e) := by
    apply map_injective _ inj
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hA, hB, map_mul]
    linear_combination (C (rat d) * C (rat e)) * huv
  apply (P.leadingCoeff * (d * e)).roots.toFinset.finite_toSet.subset
  intro t ht
  apply Multiset.mem_toFinset.mpr
  rw [mem_roots (mul_ne_zero h.lead (mul_ne_zero hd he)), IsRoot, eval_mul]
  by_contra hn
  obtain ⟨hn₁, hn₂⟩ := mul_ne_zero_iff.mp hn
  exact ht ⟨hn₁, fun _ => derivative_ne iden hn₂⟩

lemma open_regular (h : {a | ¬ Regular P a}.Finite) : IsOpen {a | Regular P a} := by
  simpa only [compl_ofPred, not_not] using h.isClosed.isOpen_compl

open Arche.Lessons.RiemannSurfaces.AlgebraicCover
open Arche.Lessons.RiemannSurfaces.Functions (toC)
variable {f g : Fn}

lemma implicit_at {z : ℂ} (h₀ : P.evalEval a z = 0) (h₁ : (derivative P).evalEval a z ≠ 0) :
    ∃ f, Sheet P a z f ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (a, z), P.evalEval v.1 v.2 = 0 ↔ f v.1 = v.2 := by
  obtain ⟨f, an, eq, graph⟩ := implicit h₀ h₁
  refine ⟨f, ⟨an, eq, ?_⟩, graph⟩
  have ct : Tendsto (fun t => (t, f t)) (𝓝 a) (𝓝 (a,z)) := by
    rw [← eq]
    exact (continuousAt_id.prodMk an.continuousAt).tendsto
  exact (ct.eventually graph).mono fun _ e => e.mpr rfl

lemma unique_sheet {z : ℂ} (h₁ : (derivative P).evalEval a z ≠ 0)
    (sf : Sheet P a z f) (sg : Sheet P a z g) : f =ᶠ[𝓝 a] g := by
  have h₀ := sf.root.self_of_nhds
  rw [sf.val] at h₀
  obtain ⟨h, _, graph⟩ := implicit_at h₀ h₁
  have eq {u : Fn} (su : Sheet P a z u) : h =ᶠ[𝓝 a] u := by
    have ct : Tendsto (fun t => (t, u t)) (𝓝 a) (𝓝 (a,z)) := by
      rw [← su.val]
      exact (continuousAt_id.prodMk su.an.continuousAt).tendsto
    exact ((ct.eventually graph).and su.root).mono fun _ e => e.1.mp e.2
  exact (eq sf).symm.trans (eq sg)

def branch (ha : Regular P a) (x : Fiber P a) : Fn :=
  (implicit_at x.property (ha.2 _ x.property)).choose

lemma branch_sheet (ha : Regular P a) (x : Fiber P a) :
    Sheet P a x.val (branch ha x) :=
  (implicit_at x.property (ha.2 _ x.property)).choose_spec.1

def root (ha : Regular P a) (x : Fiber P a) : Mer a := localHol (branch_sheet ha x).an

lemma root_injective (ha : Regular P a) : Function.Injective (root ha) := by
  intro x y he
  exact Subtype.ext ((branch_sheet ha x).val.symm.trans
    ((localHol_eq.mp he).eq_of_nhds.trans (branch_sheet ha y).val))

lemma inside_left (hp : Inside P p) : Regular P a := by simpa using hp 0
lemma inside_right (hp : Inside P p) : Regular P b := by simpa using hp 1

/-- A continuous tracking is the analytic continuation between the specified sheets. -/
lemma along_of_tracks (hp : Inside P p) (tr : Tracks p x y)
    (sf : Sheet P a x.val f) (sg : Sheet P b y.val g) : Along p f g := by
  obtain ⟨l, hl⟩ := tr
  choose L sL graph using fun t => implicit_at (hl t) ((hp t).2 _ (hl t))
  refine ⟨L, ⟨fun t => (sL t).an, ?_⟩, ?_, ?_⟩
  · intro t
    have ct := (p.continuous.prodMk l.continuous).continuousAt.eventually (graph t)
    filter_upwards [ct, p.continuous.continuousAt.eventually (sL t).an.eventually_analyticAt,
      p.continuous.continuousAt.eventually (sL t).root.eventually_nhds] with s es an eq
    exact unique_sheet ((hp s).2 _ (hl s)) (sL s) ⟨an, es.mp (hl s), eq⟩
  · have s := sL 0
    rw [p.source, l.source] at s
    exact unique_sheet ((inside_left hp).2 _ x.property) s sf
  · have s := sL 1
    rw [p.target, l.target] at s
    exact unique_sheet ((inside_right hp).2 _ y.property) s sg

lemma carry_root (ha : Regular P a) (hb : Regular P b) (hp : Inside P p)
    (tr : Tracks p x y) : Carried p (root ha x) (root hb y) :=
  carried_iff.mpr (along_of_tracks hp tr (branch_sheet ha x) (branch_sheet hb y))

lemma unique (hp : Inside P p) {z : Fiber P b} (hy : Tracks p x y) (hz : Tracks p x z) :
    y = z :=
  root_injective (inside_right hp) ((carry_root (inside_left hp) (inside_right hp) hp hy).unique
    (carry_root (inside_left hp) (inside_right hp) hp hz))

lemma good_cut (fin : {a | ¬ Regular P a}.Finite) :
    ∃ d : ℂ[X], Good P d ∧ ∀ t, d.eval t ≠ 0 ↔ Regular P t := by
  classical
  let d : ℂ[X] := ∏ t ∈ fin.toFinset, (X - C t)
  have cut (t : ℂ) : d.eval t ≠ 0 ↔ Regular P t := by
    simp [d, eval_prod, Finset.prod_ne_zero_iff, sub_eq_zero, imp_iff_not_or]
    grind
  have ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  exact ⟨d, ⟨ne, fun t ht => ((cut t).mp ht).1,
    fun t _ ht => ((cut t).mp ht).2 _, fun t ht => number ((cut t).mp ht)⟩, cut⟩

lemma cover {d : ℂ[X]} (hd : P.natDegree ≠ 0) (good : Good P d) :
    IsCoveringMap (fst : Curve P d → _) := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact (proper good).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => fibre_finite good hd y) (fun e _ => local_homeo good e)

lemma lift (hd : P.natDegree ≠ 0) (fin : {a | ¬ Regular P a}.Finite)
    (hp : Inside P p) (x : Fiber P a) : ∃ y : Fiber P b, Tracks p x y := by
  obtain ⟨d, good, cut⟩ := good_cut fin
  let e : Curve P d := ⟨(a, x.val), x.property, (cut a).mpr (inside_left hp)⟩
  let base : C(I, ↥(bad d)ᶜ) :=
    ⟨fun t => ⟨p t, coe_not_bad.mpr ((cut _).mpr (hp t))⟩,
      (OnePoint.continuous_coe.comp p.continuous).subtype_mk _⟩
  have src : base 0 = fst e := toC_inj (show p 0 = a from p.source)
  obtain ⟨L, eq, init⟩ := (cover hd good).exists_path_lifts base e src
  let l (t : I) := (L t).val.2
  have roots (t : I) : P.evalEval (p t) (l t) = 0 := by
    have fstEq : (L t).val.1 = p t :=
      congrArg (fun y : ↥(bad d)ᶜ => toC y.val) (congrFun eq t)
    rw [← fstEq]
    exact (L t).property.1
  refine ⟨⟨l 1, by simpa using roots 1⟩, ⟨⟨l, ?_⟩, ?_, rfl⟩, roots⟩
  · exact continuous_snd.comp (continuous_subtypeVal.comp L.continuous)
  · exact congrArg (fun u : Curve P d => u.val.2) init

lemma transport (hd : P.natDegree ≠ 0) (fin : {a | ¬ Regular P a}.Finite)
    (hp : Inside P p) : ∃ e : Fiber P a ≃ Fiber P b, Realizes p e := by
  choose e he using lift hd fin hp
  choose f hf using lift hd fin hp.symm
  exact ⟨⟨e, f, fun x => unique hp.symm (hf _) (he x).symm,
    fun y => unique hp (he _) (by simpa using (hf y).symm)⟩, he⟩

/-! Embedding the equation into the meromorphic germs. -/

lemma eval_germ (df : AnalyticAt ℂ f a) (P : Poly) :
    ∃ d : AnalyticAt ℂ (fun t => P.evalEval t (f t)) a,
      aeval (localHol df) (P.map rat) = localHol d := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨d, e⟩ := hp
    obtain ⟨d', e'⟩ := hq
    simp only [evalEval_add, Polynomial.map_add, map_add, e, e']
    exact ⟨d.add d', rfl⟩
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, Polynomial.map_mul,
      Polynomial.map_pow, map_C, map_X, map_mul, map_pow, aeval_C, aeval_X, base_poly]
    exact ⟨(q.differentiable.analyticAt a).mul (df.pow n), rfl⟩

lemma sheet_aeval (h : Represents F P) (df : AnalyticAt ℂ f a)
    (e : ∀ᶠ t in 𝓝 a, P.evalEval t (f t) = 0) : aeval (localHol df) F = 0 := by
  obtain ⟨d, hd⟩ := eval_germ df P
  have zero : localHol d = localHol (f := 0) (a := a) analyticAt_const :=
    localHol_eq.mpr e
  rw [h.equation, map_mul, aeval_C] at hd
  exact (mul_eq_zero.mp (hd.trans (show localHol d = 0 from zero))).resolve_left
    (poly_ne h.lead)

lemma rootSet_eq (h : Represents F P) (ne : F ≠ 0) (ha : Regular P a) :
    range (root ha) = F.rootSet (Mer a) := by
  apply Set.eq_of_subset_of_ncard_le
  · rintro _ ⟨x, rfl⟩
    exact (mem_rootSet_of_ne ne).mpr (sheet_aeval h (branch_sheet ha x).an
      (branch_sheet ha x).root)
  · rw [ncard_range_of_injective (root_injective ha), card ha, degree h]
    exact ncard_rootSet_le _ _
  · classical
    rw [rootSet_def]
    exact Finset.finite_toSet _

abbrev L (ha : Regular P a) := IntermediateField.adjoin K (range (root ha))

lemma splits_germ (h : Represents F P) (ne : F ≠ 0) (ha : Regular P a) :
    (F.map (algebraMap K (Mer a))).Splits := by
  classical
  have card' := ncard_range_of_injective (root_injective ha)
  rw [rootSet_eq h ne ha, card ha, degree h, rootSet_def, Set.ncard_coe_finset] at card'
  rw [splits_iff_card_roots, natDegree_map]
  exact le_antisymm (card_roots_map_le_natDegree F)
    (card'.symm.le.trans (Multiset.toFinset_card_le (F.aroots (Mer a))))

lemma splitting (h : Represents F P) (ne : F ≠ 0) (ha : Regular P a) :
    F.IsSplittingField K (L ha) := by
  rw [L, rootSet_eq h ne ha]
  exact IntermediateField.adjoin_rootSet_isSplittingField (splits_germ h ne ha)

lemma generated (h : Represents F P) (ne : F ≠ 0) (ha : Regular P a)
    {x : Mer a} (hx : x ∈ L ha) : x ∈ Algebra.adjoin K (range (root ha)) := by
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic]
  · exact hx
  · rw [rootSet_eq h ne ha]
    exact fun _ => isAlgebraic_of_mem_rootSet

def gen (ha : Regular P a) (x : Fiber P a) : L ha :=
  ⟨root ha x, IntermediateField.subset_adjoin K _ (mem_range_self _)⟩

end Arche.Lessons.Astra.FldFormulas1.Equation
