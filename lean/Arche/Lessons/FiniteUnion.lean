import Arche.Lessons.FiniteTowers
set_option autoImplicit false
noncomputable section
namespace Arche.FiniteUnion
open IntermediateField Polynomial Arche.FiniteTowers
universe u v
variable (F : Type u) (Ω : Type v) [Field F] [Fintype F] [Field Ω] [Algebra F Ω]

/-- fld.finite.degree-zero -/
def EveryDegree : Prop := ∀ n : ℕ, ∃ E : Subfield Ω, Nat.card E = Fintype.card F ^ n

omit [Field F] [Algebra F Ω] in
/-- fld.finite.degree-zero.witness refutes fld.finite.degree-zero. -/
theorem degreeZero :
    (¬ ∃ E : Subfield Ω, Nat.card E = Fintype.card F ^ 0) ∧ ¬ EveryDegree F Ω ∧
    (∀ x : Ω, x ^ (Fintype.card F ^ 0) = x) ∧
    {x : Ω | ∃ n : ℕ, x ^ (Fintype.card F ^ n) = x} = Set.univ := by
  -- Step 1. Cardinality one would imply finiteness, then contradict 0 ≠ 1.
  have size : ¬ ∃ E : Subfield Ω, Nat.card E = Fintype.card F ^ 0 := by
    rintro ⟨E, h⟩
    exact noOrderOne E (h.trans (pow_zero _))
  refine ⟨size, fun h => size (h 0), ?_⟩
  -- Step 2. The zeroth equation imposes no condition.
  have equation (x : Ω) : x ^ (Fintype.card F ^ 0) = x := by rw [pow_zero, pow_one]
  exact ⟨equation, Set.eq_univ_of_forall fun x => ⟨0, equation x⟩⟩

/-- fld.finite.coefficient-stage via fld.finite.coefficient-stage.proof. -/
theorem coefficientStage [IsAlgClosure F Ω] (p : Ω[X])
    (hp : ∀ i, ∃ m, 0 < m ∧ p.coeff i ∈ K F Ω m) :
    ∃ n, 0 < n ∧ ∀ i, p.coeff i ∈ K F Ω n := by
  -- Step 1. Choose degrees on the support.
  have choose (i : ℕ) (_ : i ∈ p.support) := hp i
  choose! m hm hc using choose
  -- Step 2. The empty product is 1.
  let n := ∏ i ∈ p.support, m i
  have multiple : 0 < n ∧ ∀ i ∈ p.support, m i ∣ n :=
    ⟨Finset.prod_pos hm, fun i hi => Finset.dvd_prod_of_mem m hi⟩
  -- Step 3. Include each stage and handle zero separately.
  have stage (i : ℕ) : p.coeff i ∈ K F Ω n := by
    by_cases hi : i ∈ p.support
    · exact repeatBlock F Ω (multiple.2 i hi) (hc i hi)
    · rw [notMem_support_iff.mp hi]
      exact zero_mem _
  exact ⟨n, multiple.1, stage⟩

/-- fld.finite.splits-in-multiple via fld.finite.splits-in-multiple.proof. -/
theorem splitsInMultiple [IsAlgClosure F Ω] {n : ℕ} (hn : 0 < n) (p : (K F Ω n)[X])
    (hp : Irreducible p) :
    0 < p.natDegree ∧ (∃ α : Ω, aeval α p = 0) ∧
    (∀ α : Ω, aeval α p = 0 →
      ((K F Ω n)⟮α⟯).restrictScalars F = K F Ω (p.natDegree * n)) ∧
    (IntermediateField.adjoin (K F Ω n) {α : Ω | aeval α p = 0}).restrictScalars F
      = K F Ω (p.natDegree * n) ∧
    ∃ h : K F Ω n ≤ K F Ω (p.natDegree * n),
      (p.map (IntermediateField.inclusion h).toRingHom).Splits := by
  -- Step 1. Split in the ambient closure.
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hd := hp.natDegree_pos
  have root : ∃ α : Ω, aeval α p = 0 := by
    have hs := IsAlgClosed.splits (p.map (algebraMap (K F Ω n) Ω))
    simpa only [eval_map, aeval_def] using hs.exists_eval_eq_zero
      (by rw [degree_map]; exact (degree_pos_of_irreducible hp).ne')
  -- Step 2. The monic associate is the minimal polynomial.
  have integral (α : Ω) (h : aeval α p = 0) : IsIntegral (K F Ω n) α :=
    (show IsAlgebraic (K F Ω n) α from ⟨p, hp.ne_zero, h⟩).isIntegral
  have degree (α : Ω) (h : aeval α p = 0) :
      Module.finrank (K F Ω n) ((K F Ω n)⟮α⟯) = p.natDegree := by
    rw [IntermediateField.adjoin.finrank (integral α h), ← minpoly.eq_of_irreducible hp h,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]
  -- Step 3. Count over the coefficient stage and use uniqueness in Ω.
  have identify (α : Ω) (h : aeval α p = 0) :
      ((K F Ω n)⟮α⟯).restrictScalars F = K F Ω (p.natDegree * n) := by
    let := IntermediateField.adjoin.finiteDimensional (integral α h)
    apply IntermediateField.toSubfield_injective
    apply uniqueSubfield F Ω (Nat.mul_pos hd hn)
    change Nat.card ((K F Ω n)⟮α⟯) = _
    rw [Module.natCard_eq_pow_finrank (K := K F Ω n), degree α h, stageCard F Ω hn,
      ← pow_mul, Nat.mul_comm n]
  -- Step 4. Compare the field of all roots with one simple extension.
  have inside (α : Ω) (h : aeval α p = 0) : α ∈ K F Ω (p.natDegree * n) := by
    rw [← identify α h]
    exact mem_adjoin_simple_self _ _
  have roots : (IntermediateField.adjoin (K F Ω n) {α : Ω | aeval α p = 0}).restrictScalars F
      = K F Ω (p.natDegree * n) := by
    obtain ⟨a, ha⟩ := root
    rw [← identify a ha]
    apply congrArg (IntermediateField.restrictScalars F)
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      intro b hb
      have h := inside b hb
      rw [← identify a ha] at h
      exact h
    · exact adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin _ _ ha)
  -- Step 5. Coefficients descend by inclusion and every linear factor descends.
  have inc : K F Ω n ≤ K F Ω (p.natDegree * n) := repeatBlock F Ω (dvd_mul_left _ _)
  have factors : (p.map (IntermediateField.inclusion inc).toRingHom).Splits := by
    apply Splits.of_splits_map (algebraMap (K F Ω (p.natDegree * n)) Ω)
    · exact IsAlgClosed.splits _
    intro a ha
    rw [Polynomial.map_map] at ha
    have hz := isRoot_of_mem_roots ha
    rw [IsRoot.def, eval_map] at hz
    exact ⟨⟨a, inside a hz⟩, rfl⟩
  exact ⟨hd, root, identify, roots, inc, factors⟩

/-- fld.finite.splits-in-multiple.proof, “The base matters”, and fld.finite.splitting.witness. -/
theorem linearBase [IsAlgClosure F Ω] :
    (IntermediateField.adjoin (K F Ω 2) {α : Ω | aeval α (X : (K F Ω 2)[X]) = 0}).restrictScalars F = K F Ω 2 ∧
    IsSplittingField F F (X : F[X]) ∧ ¬ IsSplittingField F (K F Ω 2) (X : F[X]) := by
  refine ⟨?_, (linearCounterexample F Ω).2.2⟩
  simpa only [natDegree_X, one_mul] using
    (splitsInMultiple F Ω (by decide : 0 < 2) X irreducible_X).2.2.2.1

/-- x.fld.finite.all-degrees.solution-common-stage solves x.fld.finite.all-degrees
for positive degrees, following the correction in fld.finite.degree-zero.witness. -/
theorem unionIsClosure [IsAlgClosure F Ω] :
    ∃ E : IntermediateField F Ω, (∀ x : Ω, x ∈ E ↔ ∃ n, 0 < n ∧ x ∈ K F Ω n) ∧
      IsAlgClosure F E ∧ E = ⊤ ∧ ∀ x : Ω, ∃ n, 0 < n ∧ x ∈ K F Ω n := by
  -- Step 1. positiveDirected uses the product of the two successor degrees.
  have field := unionField F Ω Nat.succ Nat.succ_pos positiveDirected
  obtain ⟨E, hE⟩ := field
  have membership (x : Ω) : x ∈ E ↔ ∃ n, 0 < n ∧ x ∈ K F Ω n := by
    rw [hE]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, Nat.succ_pos i, hi⟩
    · rintro ⟨n, hn, hx⟩
      exact ⟨n.pred, by rw [Nat.succ_pred_eq_of_pos hn]; exact hx⟩
  have leE {n : ℕ} (hn : 0 < n) : K F Ω n ≤ E :=
    fun x hx => (membership x).mpr ⟨n, hn, hx⟩
  -- Step 2. Exhibit a nonzero polynomial for each element.
  have algebraic : Algebra.IsAlgebraic F E := by
    constructor
    intro x
    obtain ⟨n, hn, hx⟩ := (membership x).mp x.property
    have hq : 1 < Fintype.card F ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
    refine ⟨X ^ (Fintype.card F ^ n) - X, X_pow_sub_X_ne_zero hq, ?_⟩
    rw [map_sub, map_pow, aeval_X, sub_eq_zero]
    exact Subtype.ext ((fixed F Ω).mp hx)
  -- Step 3. Lift the coefficients and transport any proposed factorisation back to E.
  have coefficients (p : E[X]) (hp : Irreducible p) :
      ∃ (n : ℕ) (hn : 0 < n) (p₀ : (K F Ω n)[X]), Irreducible p₀ ∧
        p₀.map (IntermediateField.inclusion (leE hn)).toRingHom = p := by
    obtain ⟨n, hn, hc⟩ := coefficientStage F Ω (p.map (algebraMap E Ω)) (by
      intro i
      rw [coeff_map]
      exact (membership _).mp (p.coeff i).property)
    let j := (IntermediateField.inclusion (leE hn)).toRingHom
    have lift : p ∈ lifts j := by
      apply (lifts_iff_coeff_lifts p).mpr
      intro i
      have hi := hc i
      rw [coeff_map] at hi
      exact ⟨⟨_, hi⟩, rfl⟩
    obtain ⟨p₀, he⟩ := (mem_lifts p).mp lift
    refine ⟨n, hn, p₀, ?_, he⟩
    rw [← he] at hp
    refine ⟨fun h => hp.not_isUnit ((Polynomial.isUnit_map j).mpr h), ?_⟩
    intro g h hgh
    rw [hgh, Polynomial.map_mul] at hp
    simpa only [Polynomial.isUnit_map] using hp.isUnit_or_isUnit rfl
  -- Step 4. Map the splitting from the multiple stage into E.
  have split (p : E[X]) (hp : Irreducible p) : p.Splits := by
    obtain ⟨n, hn, p₀, hirr, he⟩ := coefficients p hp
    obtain ⟨hd, _, _, _, inc, hs⟩ := splitsInMultiple F Ω hn p₀ hirr
    have h := hs.map (IntermediateField.inclusion (leE (Nat.mul_pos hd hn))).toRingHom
    rw [Polynomial.map_map] at h
    rw [← he]
    exact h
  -- Step 5. Strong induction on degree, including constants and zero.
  have closed : IsAlgClosed E := by
    constructor
    intro f
    induction f using (measure (fun p : E[X] => p.natDegree)).wf.induction with
    | h f ih =>
      by_cases hf : f.natDegree = 0
      · exact Splits.of_natDegree_le_one (by rw [hf]; decide)
      by_cases hi : Irreducible f
      · exact split f hi
      have hnu := f.not_isUnit_of_natDegree_pos (Nat.pos_of_ne_zero hf)
      rw [irreducible_iff, and_iff_right hnu] at hi
      push Not at hi
      obtain ⟨g, h, eq, ng, nh⟩ := hi
      have nz : g * h ≠ 0 := by
        rw [← eq]
        exact fun e => hf (by rw [e, natDegree_zero])
      obtain ⟨g0, h0⟩ := mul_ne_zero_iff.mp nz
      have pos (a : E[X]) (ha : a ≠ 0) (hu : ¬ IsUnit a) : 0 < a.natDegree := by
        apply Nat.pos_of_ne_zero
        intro e
        exact hu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha, e]; rfl))
      have dg := pos g g0 ng
      have dh := pos h h0 nh
      have df : f.natDegree = g.natDegree + h.natDegree := by
        rw [eq, natDegree_mul g0 h0]
      have sg := ih g (show g.natDegree < f.natDegree by omega)
      have sh := ih h (show h.natDegree < f.natDegree by omega)
      rw [eq]
      exact sg.mul sh
  have closure : IsAlgClosure F E := ⟨closed, algebraic⟩
  -- Step 6. The roots of the mapped minimal polynomial come from its linear factors over E.
  have exhaust (x : Ω) : x ∈ E := by
    have hx : IsAlgebraic F x := IsAlgClosure.isAlgebraic.isAlgebraic x
    have ne := minpoly.ne_zero (hx.tower_top E).isIntegral
    have hr : x ∈ ((minpoly E x).map (algebraMap E Ω)).roots := by
      rw [mem_roots (Polynomial.map_ne_zero ne), IsRoot.def, eval_map, ← aeval_def]
      exact minpoly.aeval _ _
    rw [(closed.splits _).roots_map, Multiset.mem_map] at hr
    obtain ⟨e, _, rfl⟩ := hr
    exact e.property
  exact ⟨E, membership, closure, top_unique (fun x _ => exhaust x),
    fun x => (membership x).mp (exhaust x)⟩
end Arche.FiniteUnion
