import Mathlib
import Arche.Lessons.FourierSeries.Unique
import Arche.Lessons.Haar.PeterWeyl
import Arche.Lessons.Haar.Shared
import Arche.Lessons.NoncommutativeRings.Schur

noncomputable section
namespace Arche.Lessons.Haar.Circle
open MeasureTheory Measure Module Orthogonality Representation
open scoped ComplexConjugate Real ComplexOrder

/-! ### Step 1: the mean -/

/-- The point `e^{2πit}`. -/
abbrev pt (t : ℝ) : Circle := Circle.exp (2*π*t)

lemma pt_add (s t : ℝ) : pt (s+t) = pt s * pt t := by
  change Circle.exp (2*π*(s+t)) = Circle.exp (2*π*s) * Circle.exp (2*π*t)
  rw [mul_add, Circle.exp_add]

lemma pt_one : pt 1 = 1 := by
  have h : Circle.exp (2*π) = 1 := Circle.exp_two_pi
  rw [pt, mul_one]; exact h

/-- The integral over one turn. -/
def turn : Mean.Z Circle →ₗ[ℂ] ℂ where
  toFun f := ∫ t in (0:ℝ)..1, f (pt t)
  map_add' f h := intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  map_smul' c _ := intervalIntegral.integral_const_mul c _

/-- top.haar.circle.proof, step 1. The integral over one turn is normalised, positive and
invariant; the last because the integrand is periodic. -/
theorem turnGood : Mean.Good turn where
  unit := by simp [turn]
  pos f h := by
    change 0 ≤ ∫ t in (0:ℝ)..1, f (pt t)
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact Shared.nonneg _ fun t => h _
  left g f := by
    obtain ⟨s, hs⟩ : ∃ s, pt s = g := by
      refine ⟨Complex.arg g / (2*π), ?_⟩
      rw [pt, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    have per : Function.Periodic (fun t => f (pt t)) 1 := fun t => by
      simp only [pt_add, pt_one, mul_one]
    change (∫ t in (0:ℝ)..1, f (g * pt t)) = ∫ t in (0:ℝ)..1, f (pt t)
    simp_rw [← hs, ← pt_add, add_comm s]
    rw [intervalIntegral.integral_comp_add_right (fun t => f (pt t)) s, zero_add, add_comm 1 s,
      per.intervalIntegral_add_eq s 0, zero_add]

/-- top.haar.circle.proof, step 1. The formula for the mean. -/
theorem mean (J : Mean.Z Circle →ₗ[ℂ] ℂ) (hJ : Mean.Good J) (f : Mean.Z Circle) :
    J f = ∫ t in (0:ℝ)..1, f (pt t) := by
  rw [Shared.unique hJ turnGood]; rfl

/-! ### Step 2: the irreducible representations -/

/-- The power `z ↦ z^n` as a continuous function. -/
def pow (n : ℤ) : C(Circle, ℂ) := ⟨fun z => ((z^n : Circle) : ℂ), by fun_prop⟩

/-- The one-dimensional representation on which `z` acts as `z^n`. -/
def line (n : ℤ) : Obj Circle :=
  Shared.ofRep ℂ
    { toFun := fun z => pow n z • LinearMap.id
      map_one' := by
        have h : pow n 1 = 1 := by change (((1:Circle)^n : Circle) : ℂ) = 1; rw [one_zpow]; rfl
        rw [h, one_smul]; rfl
      map_mul' := fun x y => by
        have h : pow n (x*y) = pow n x * pow n y := by
          change (((x*y)^n : Circle) : ℂ) = _
          rw [mul_zpow]; rfl
        rw [h, mul_smul]; rfl }
    (fun l v => by
      have : Continuous l := l.continuous_of_finiteDimensional
      exact this.comp ((pow n).continuous.mul continuous_const))

lemma line_act (n : ℤ) (z : Circle) (v : ℂ) : (line n).r z v = pow n z * v := rfl

lemma line_char (n : ℤ) (z : Circle) : (line n).char z = pow n z := by
  refine (Shared.ofRep_char z).trans ?_
  change LinearMap.trace ℂ ℂ (pow n z • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

lemma line_irr (n : ℤ) : (line n).Irr := Shared.ofRep_irr.mpr fun W _ => eq_bot_or_eq_top W

/-- Different powers are not isomorphic: they differ at `e^i`. -/
lemma line_iso {m n : ℤ} (h : (line m).Iso (line n)) : m = n := by
  have e := congrFun h.char_eq (Circle.exp 1)
  rw [line_char, line_char] at e
  have e' : Circle.exp (m:ℝ) = Circle.exp (n:ℝ) := by
    apply Circle.ext
    have (k : ℤ) : Circle.exp (k:ℝ) = Circle.exp 1 ^ k := by
      rw [← Circle.exp_zsmul]; simp
    rw [this, this]; exact e
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp e'
  by_cases hk0 : k = 0
  · rw [hk0] at hk; push_cast at hk
    exact_mod_cast (by linarith : (m:ℝ) = n)
  · exfalso
    apply irrational_pi.ne_rat ((m-n)/(2*k))
    push_cast
    have : (k:ℝ) ≠ 0 := by exact_mod_cast hk0
    field_simp
    linarith

variable {X : Obj Circle}

/-- top.haar.circle.proof, step 2. Every `ρ(x)` commutes with the representation, so it is
a scalar by the certified lemma of Schur. -/
theorem scalars (hX : X.Irr) (x : Circle) : ∃ c : ℂ, ∀ v, X.r x v = c • v := by
  let ρ : Representation ℂ Circle X.V := Unitary.alg X.r
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  have irr : ρ.IsIrreducible := by
    constructor
    intro W
    rcases hX W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) with h|h
    · exact .inl (Subrepresentation.ext h)
    · exact .inr (Subrepresentation.ext h)
  have simple := (irreducible_iff_isSimpleModule_asModule ρ).mp irr
  let f : IntertwiningMap ρ ρ :=
    { toLinearMap := ρ x
      isIntertwining' := fun g => by
        change ρ x * ρ g = ρ g * ρ x
        rw [← map_mul, ← map_mul, mul_comm] }
  have : FiniteDimensional ℂ ρ.asModule := ρ.asModuleEquiv.symm.finiteDimensional
  obtain ⟨c, hc⟩ := NoncommutativeRings.Schur.scalar ℂ (IntertwiningMap.equivLinearMapAsModule ρ ρ f)
  exact ⟨c, fun v => hc (ρ.asModuleEquiv.symm v)⟩

/-- top.haar.circle.proof, step 2. An irreducible representation has dimension one and is
a continuous character with values of absolute value one. -/
theorem character (hX : X.Irr) : finrank ℂ X.V = 1 ∧ ∃ χ : C(Circle, ℂ),
    (∀ x v, X.r x v = χ x • v) ∧ ∀ x, ‖χ x‖ = 1 := by
  choose c act using scalars hX
  obtain ⟨v, hv⟩ := exists_ne (0 : X.V)
  have dim : finrank ℂ X.V = 1 := by
    have span := (hX (Submodule.span ℂ {v}) (fun x w hw => by
      change X.r x w ∈ _
      rw [act]
      exact Submodule.smul_mem _ _ hw)).resolve_left (by simp [hv])
    have e := finrank_span_singleton (K := ℂ) hv
    rwa [span, finrank_top] at e
  have tr (x) : X.char x = c x := by
    have : Unitary.alg X.r x = c x • LinearMap.id := LinearMap.ext fun v => act x v
    unfold Obj.char
    rw [this, map_smul, LinearMap.trace_id, dim, Nat.cast_one, smul_eq_mul, mul_one]
  have cont : Continuous c := by
    rw [← show X.char = c from funext tr]; exact X.contChar
  have mult (x y) : c (x*y) = c x * c y := by
    apply smul_left_injective ℂ hv
    change c (x*y) • v = (c x * c y) • v
    rw [← act, map_mul, mul_smul, ← act, ← act]; rfl
  have unit : c 1 = 1 := by
    apply smul_left_injective ℂ hv
    change c 1 • v = (1:ℂ) • v
    rw [← act, map_one, one_smul]; rfl
  have power (y : Circle) (j : ℕ) : c (y^j) = c y ^ j := by
    induction j with
    | zero => simp [unit]
    | succ j ih => rw [pow_succ, mult, ih, pow_succ]
  -- all powers, positive and negative, are bounded
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  have le (y : Circle) : ‖c y‖ ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    have b := hB (y^n) (Set.mem_univ _)
    rw [power, norm_pow] at b
    exact hn.not_ge b
  refine ⟨dim, ⟨c, cont⟩, act, fun x => le_antisymm (le x) ?_⟩
  have e := congrArg (fun z : ℂ => ‖z‖) (mult x x⁻¹)
  beta_reduce at e
  rw [mul_inv_cancel, unit, norm_one, norm_mul] at e
  exact e.le.trans (mul_le_of_le_one_right (norm_nonneg _) (le _))

/-- top.haar.circle.proof, step 2. A representation that is none of the powers would be
perpendicular to all of them, so all its Fourier coefficients would be zero. -/
theorem classify (hX : X.Irr) : ∃ n : ℤ, X.Iso (line n) := by
  by_contra! none
  obtain ⟨dim, χ, act, modulus⟩ := character hX
  let μ : Measure Circle := haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨haarMeasure_self⟩
  have ch (x) : X.char x = χ x := by
    have : Unitary.alg X.r x = χ x • LinearMap.id := LinearMap.ext fun v => act x v
    unfold Obj.char
    rw [this, map_smul, LinearMap.trace_id, dim, Nat.cast_one, smul_eq_mul, mul_one]
  have ort (n : ℤ) : (∫ t in (0:ℝ)..1, χ (pt t) * conj (pow n (pt t))) = 0 := by
    have h := (((orthogonality μ).2.2.1 X (line n) hX (line_irr n)).resolve_left
      fun h => none n h.1).2
    unfold Obj.pair at h
    simp_rw [ch, line_char] at h
    exact (mean _ (Shared.good μ) ⟨fun x => χ x * conj (pow n x), by fun_prop⟩).symm.trans h
  let f : C(AddCircle (1:ℝ), ℂ) := χ.comp ⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩
  have val (t : ℝ) : AddCircle.toCircle (t : AddCircle (1:ℝ)) = pt t := by
    rw [AddCircle.toCircle_apply_mk, div_one]
  have zero : f = 0 := by
    apply FourierSeries.Unique.averages
    funext n
    change AddCircle.fourierCoeff f n = AddCircle.fourierCoeff (0 : C(AddCircle (1:ℝ), ℂ)) n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral f n 0, zero_add]
    have r : AddCircle.fourierCoeff (0 : C(AddCircle (1:ℝ), ℂ)) n = 0 := by
      simp [AddCircle.fourierCoeff]
    rw [r, div_one, one_smul, ← ort n]
    apply intervalIntegral.integral_congr
    intro t _
    change _ • χ (AddCircle.toCircle (t : AddCircle (1:ℝ))) = _
    rw [AddCircle.fourier_apply, neg_smul, AddCircle.toCircle_neg, AddCircle.toCircle_zsmul, val,
      Circle.coe_inv_eq_conj, smul_eq_mul, mul_comm]
    rfl
  have h := modulus 1
  have e : χ 1 = 0 := by
    have := DFunLike.congr_fun zero (0 : AddCircle (1:ℝ))
    simpa [f] using this
  rw [e, norm_zero] at h
  exact zero_ne_one h

/-! ### The last claims: the theorem of Peter and Weyl for the powers -/

/-- An irreducible invariant subspace is a line on which `z` acts as a power. -/
lemma onPart {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (a : Circle →* (V →L[ℂ] V)) (ca : Continuous a) (W : Submodule ℂ V)
    (st : Unitary.Stable (Unitary.alg a) W) (nz : W ≠ ⊥)
    (simple : ∀ U < W, Unitary.Stable (Unitary.alg a) U → U = ⊥) :
    ∃ (n : ℤ) (e : W ≃ₗ[ℂ] ℂ), ∀ x (v : W), e ⟨a x v, st x v v.2⟩ = pow n x * e v := by
  have : Nontrivial V := by
    obtain ⟨v, -, hv⟩ := W.exists_mem_ne_zero_of_ne_bot nz
    exact ⟨v, 0, hv⟩
  let Y : Obj Circle := { V := V, r := a, cont := ca }
  have irr : (Y.part W st nz).Irr := by
    intro (U : Submodule ℂ W) hU
    by_cases h : U = ⊤
    · exact .inr h
    left
    have lt : U.map W.subtype < W := by
      refine lt_of_le_of_ne (Submodule.map_subtype_le W U) fun he => h ?_
      apply Submodule.map_injective_of_injective W.injective_subtype
      rw [he, Submodule.map_subtype_top]
    have z := simple _ lt (by
      rintro g _ ⟨u, hu, rfl⟩
      exact ⟨_, hU g u hu, rfl⟩)
    exact Submodule.map_injective_of_injective W.injective_subtype (z.trans (Submodule.map_bot _).symm)
  obtain ⟨n, e, he⟩ := classify irr
  exact ⟨n, e, fun x v => he x v⟩

/-- Every coefficient of an irreducible representation is a multiple of a power, so the
powers span a dense subspace of the continuous functions. -/
theorem uniform : Dense (Submodule.span ℂ (Set.range pow) : Set C(Circle, ℂ)) := by
  let μ : Measure Circle := haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨haarMeasure_self⟩
  refine (PeterWeyl.peterWeyl μ).1.mono (Submodule.span_le.mpr ?_)
  rintro f ⟨V, _, _, _, a, ca, W, st, nz, simple, v, hv, l, eq⟩
  obtain ⟨n, e, he⟩ := onPart a ca W st nz simple
  have : f = l v • pow n := by
    ext x
    have h : (⟨a x v, st x v hv⟩ : W) = pow n x • ⟨v, hv⟩ := by
      apply e.injective
      rw [map_smul]
      exact he x ⟨v, hv⟩
    rw [eq, show a x v = pow n x • v from congrArg Subtype.val h, map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- The power as a matrix with one entry. -/
def mat (n : ℤ) : MatRep Circle Unit where
  toFun z := Matrix.of fun _ _ => pow n z
  map_one' := by ext; simp [pow]
  map_mul' x y := by ext; simp [pow, mul_zpow, Matrix.mul_apply]

/-- The powers are an orthonormal basis of `L²`. -/
theorem hilbert (μ : Measure Circle) [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    ∃ B : HilbertBasis ℤ ℂ (Lp ℂ 2 μ), ∀ n, B n = ContinuousMap.toLp 2 μ ℂ (pow n) := by
  have cont (n : ℤ) : Continuous (mat n) := continuous_matrix fun _ _ => (pow n).continuous
  have val (n : ℤ) (z : Circle) (v : Unit → ℂ) : (mat n z).mulVec v = fun _ => pow n z * v () := by
    ext; simp [mat, Matrix.mulVec, dotProduct]
  have irr (n : ℤ) : (rep (mat n)).IsIrreducible := by
    have : Nontrivial (Subrepresentation (rep (mat n))) :=
      ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
    constructor
    intro W
    have : IsSimpleModule ℂ (Unit → ℂ) :=
      IsSimpleModule.congr (LinearEquiv.funUnique Unit ℂ ℂ)
    rcases eq_bot_or_eq_top W.toSubmodule with h|h
    · exact .inl (Subrepresentation.ext h)
    · exact .inr (Subrepresentation.ext h)
  have distinct (i j : ℤ) (h : i ≠ j) :
      IsEmpty (Representation.Equiv (rep (mat j)) (rep (mat i))) := by
    constructor
    intro e
    apply h
    symm
    apply line_iso
    let f := LinearEquiv.funUnique Unit ℂ ℂ
    refine ⟨(f.symm.trans e.toLinearEquiv).trans f, fun x v => ?_⟩
    have h1 : f.symm ((line j).r x v) = rep (mat j) x (f.symm v) := by
      change _ = (mat j x).mulVec _
      rw [val]; rfl
    have h2 (w : Unit → ℂ) : f (rep (mat i) x w) = (line i).r x (f w) := by
      change f ((mat i x).mulVec _) = _
      rw [val]; rfl
    change f (e (f.symm ((line j).r x v))) = (line i).r x (f (e (f.symm v)))
    rw [h1, ← h2]
    exact congrArg f (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap x (f.symm v))
  obtain ⟨B, hB⟩ := (PeterWeyl.peterWeyl μ).2.2.1 ℤ (fun _ => Unit) mat cont
    (fun V _ _ _ a ca W st nz simple => by
      obtain ⟨n, e, he⟩ := onPart a ca W st nz simple
      refine ⟨n, e.trans (LinearEquiv.funUnique Unit ℂ ℂ).symm, fun x v => ?_⟩
      rw [val]
      funext u
      exact he x v)
    (fun n x => by
      ext
      change (((x⁻¹)^n : Circle) : ℂ) = conj ((x^n : Circle) : ℂ)
      rw [inv_zpow, Circle.coe_inv_eq_conj])
    irr distinct
  let i : ℤ → PeterWeyl.Index (fun _ : ℤ => Unit) := fun n => ⟨n, (), ()⟩
  have surj : Function.Surjective i := fun ⟨n, _, _⟩ => ⟨n, rfl⟩
  have inj : Function.Injective i := fun m n h => congrArg Sigma.fst h
  have eq (n : ℤ) : B (i n) = ContinuousMap.toLp 2 μ ℂ (pow n) := by
    rw [hB]
    simp only [PeterWeyl.scaled, i, Fintype.card_unit, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, one_smul]
    rfl
  refine ⟨HilbertBasis.mk (v := B ∘ i) (B.orthonormal.comp i inj) ?_, fun n => ?_⟩
  · rw [surj.range_comp, B.dense_span]
  · rw [HilbertBasis.coe_mk]; exact eq n

/-- top.haar.circle.proof. The whole statement: the mean, the irreducible representations
up to isomorphism, uniform approximation and the orthonormal basis. -/
theorem circle :
    (∀ J : Mean.Z Circle →ₗ[ℂ] ℂ, Mean.Good J →
      ∀ f, J f = ∫ t in (0:ℝ)..1, f (Circle.exp (2*π*t))) ∧
    (∀ n, (line n).Irr) ∧ (∀ m n, (line m).Iso (line n) → m = n) ∧
    (∀ X : Obj Circle, X.Irr → finrank ℂ X.V = 1 ∧ ∃ n : ℤ, X.Iso (line n)) ∧
    Dense (Submodule.span ℂ (Set.range pow) : Set C(Circle, ℂ)) ∧
    ∀ (μ : Measure Circle) [IsHaarMeasure μ] [IsProbabilityMeasure μ],
      ∃ B : HilbertBasis ℤ ℂ (Lp ℂ 2 μ), ∀ n, B n = ContinuousMap.toLp 2 μ ℂ (pow n) :=
  ⟨mean, line_irr, fun _ _ => line_iso, fun _ h => ⟨(character h).1, classify h⟩, uniform,
    fun μ _ _ => hilbert μ⟩

end Arche.Lessons.Haar.Circle
