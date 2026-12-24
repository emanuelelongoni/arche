import Mathlib.RingTheory.MvPowerSeries.Trunc
import Arche.Lessons.LocalFields.LubinTateSeries
import Arche.Lessons.LocalFields.Extension
import Arche.Lessons.LocalFields.Shared

/-!
# The formal group of Lubin and Tate

For a commutative ring `R` with an element `π` as in `Lift` and a series `f ∈ 𝓕_π`:

* `law L hf` is the series `F(X, Y)` and `act L hf a` the series `[a](X)`;
* `ev hw x φ` is the value of the series `φ` at a family `x` in `𝔭_L`;
* `Points L hf hw` is the set `𝔭_L` with the sum `F(x, y)` and the products `[a](x)`: an `R`-module.
-/

namespace Arche.Lessons.LocalFields.LubinTateGroup

open MvPowerSeries LubinTateSeries

variable {R : Type*} [CommRing R] {σ τ : Type*} {π : R} {q : ℕ} {f : PowerSeries R}

/-! ### Series that commute with `f` -/

/-- `φ` has no constant term, and `f(φ(X_1, …, X_r)) = φ(f(X_1), …, f(X_r))`. -/
def Commutes (f : PowerSeries R) (φ : MvPowerSeries σ R) : Prop :=
  φ ∈ High 1 ∧ PowerSeries.subst φ f = subst (each f) φ

section
variable [Finite σ]

lemma hasSubst {ψ : σ → MvPowerSeries τ R} (h : ∀ i, ψ i ∈ High 1) : HasSubst ψ :=
  hasSubst_of_constantCoeff_zero fun i => high_one.1 (h i)

omit [Finite σ] in
lemma hasSubst_one {φ : MvPowerSeries τ R} (h : φ ∈ High 1) : PowerSeries.HasSubst φ :=
  PowerSeries.HasSubst.of_constantCoeff_zero (high_one.1 h)

variable [Finite τ]

/-- Insertion of series that commute with `f` gives a series that commutes with `f`. -/
lemma Commutes.comp (hf : IsLift π q f) {φ : MvPowerSeries σ R} (hφ : Commutes f φ)
    {ψ : σ → MvPowerSeries τ R} (hψ : ∀ i, Commutes f (ψ i)) : Commutes f (subst ψ φ) := by
  have hs := hasSubst fun i => (hψ i).1
  refine ⟨subst_high hs (fun i => (hψ i).1) hφ.1, ?_⟩
  have h1 : PowerSeries.subst (subst ψ φ) f = subst ψ (PowerSeries.subst φ f) :=
    (subst_comp_subst_apply (hasSubst_one hφ.1).const hs f).symm
  rw [h1, hφ.2, subst_comp_subst_apply (each_subst hf) hs, subst_comp_subst_apply hs (each_subst hf)]
  congr 1
  funext i
  rw [← (hψ i).2, each, PowerSeries.subst, PowerSeries.subst,
    subst_comp_subst_apply (PowerSeries.HasSubst.X i).const hs]
  congr 1; funext _; exact subst_X hs i

lemma commutes_X (hf : IsLift π q f) (i : τ) : Commutes f (X i : MvPowerSeries τ R) :=
  ⟨high_one.2 (constantCoeff_X i), (subst_X (each_subst hf) i).symm⟩

lemma commutes_zero (hf : IsLift π q f) : Commutes f (0 : MvPowerSeries τ R) :=
  ⟨Ideal.zero_mem _, by
    rw [PowerSeries.subst_zero_of_constantCoeff_zero (by simpa using hf.zero),
      ← coe_substAlgHom (each_subst hf), map_zero]⟩

/-- `f` commutes with `f`. -/
lemma commutes_self (hf : IsLift π q f) : Commutes f (f : MvPowerSeries Unit R) :=
  ⟨high_one.2 ((PowerSeries.coeff_zero_eq_constantCoeff_apply f).symm.trans hf.zero), by
    rw [PowerSeries.subst]; congr 1; funext i
    exact ((congrFun (subst_self (σ := Unit) (R := R)) f).symm)⟩

end

section Linear
variable [Fintype σ] [Fintype τ]

omit [Fintype σ] in
lemma _root_.Arche.Lessons.LocalFields.LubinTateSeries.Linear.high {a : σ → R} {φ : MvPowerSeries σ R} (h : Linear a φ) : φ ∈ High 1 :=
  high_one.2 h.1

/-- The linear part of a composite. -/
lemma _root_.Arche.Lessons.LocalFields.LubinTateSeries.Linear.comp {a : σ → R} {φ : MvPowerSeries σ R} (hφ : Linear a φ) {b : σ → τ → R}
    {ψ : σ → MvPowerSeries τ R} (hψ : ∀ i, Linear (b i) (ψ i)) :
    Linear (fun t => ∑ i, a i * b i t) (subst ψ φ) := by
  have hs := hasSubst fun i => (hψ i).high
  have h1 := subst_high hs (fun i => (hψ i).high) (linear_iff.1 hφ)
  have h2 : ∑ i, C (a i) * (ψ i - ∑ t, C (b i t) * X t) ∈ High (R := R) (σ := τ) 2 :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (linear_iff.1 (hψ i))
  rw [linear_iff]
  have := Ideal.add_mem _ h1 h2
  convert this using 1
  rw [← coe_substAlgHom hs, map_sub, map_sum]
  have e (i : σ) : substAlgHom (R := R) hs (C (a i) * X i) = C (a i) * ψ i := by
    rw [map_mul, substAlgHom_X, substAlgHom_apply, subst_C]
  simp only [e, mul_sub, Finset.sum_sub_distrib, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := τ))]
  simp only [mul_assoc]; ring

omit [Fintype σ] in
lemma linear_X [DecidableEq σ] (i : σ) : Linear (Pi.single i 1) (X i : MvPowerSeries σ R) := by
  classical
  refine ⟨constantCoeff_X i, fun j => ?_⟩
  rw [coeff_X, Pi.single_apply]
  simp [Finsupp.single_left_inj, eq_comm]

omit [Fintype σ] in
lemma linear_zero : Linear 0 (0 : MvPowerSeries σ R) := ⟨map_zero _, fun _ => map_zero _⟩

/-- Two series that commute with `f` and have the same linear part are equal. -/
lemma Commutes.ext (L : Lift π q) (hf : IsLift π q f) {φ ψ : MvPowerSeries σ R} {a b : σ → R}
    (hφ : Commutes f φ) (hψ : Commutes f ψ) (ha : Linear a φ) (hb : Linear b ψ) (h : a = b) :
    φ = ψ :=
  (existsUnique L hf hf a).unique ⟨ha, hφ.2⟩ ⟨h ▸ hb, hψ.2⟩

end Linear

/-! ### The series `F` and `[a]` -/

section Series
variable (L : Lift π q) (hf : IsLift π q f)

/-- The series `F(X, Y)` with linear part `X + Y` that commutes with `f`. -/
noncomputable def law : MvPowerSeries (Fin 2) R := (existsUnique L hf hf fun _ : Fin 2 => 1).choose

/-- The series `[a](X)` with linear part `aX` that commutes with `f`. -/
noncomputable def act (a : R) : PowerSeries R := (existsUnique L hf hf fun _ : Unit => a).choose

lemma law_linear : Linear (fun _ => 1) (law L hf) := (existsUnique L hf hf _).choose_spec.1.1

lemma act_linear (a : R) : Linear (fun _ => a) (act L hf a : MvPowerSeries Unit R) :=
  (existsUnique L hf hf _).choose_spec.1.1

lemma law_commutes : Commutes f (law L hf) :=
  ⟨(law_linear L hf).high, (existsUnique L hf hf _).choose_spec.1.2⟩

lemma act_commutes (a : R) : Commutes f (act L hf a : MvPowerSeries Unit R) :=
  ⟨(act_linear L hf a).high, (existsUnique L hf hf _).choose_spec.1.2⟩

variable [Fintype τ]

lemma law_comp {φ ψ : MvPowerSeries τ R} (hφ : Commutes f φ) (hψ : Commutes f ψ) :
    Commutes f (subst ![φ, ψ] (law L hf)) :=
  (law_commutes L hf).comp hf (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)

lemma law_comp_linear {φ ψ : MvPowerSeries τ R} {a b : τ → R} (hφ : Linear a φ)
    (hψ : Linear b ψ) : Linear (a + b) (subst ![φ, ψ] (law L hf)) := by
  have := (law_linear L hf).comp (b := ![a, b]) (ψ := ![φ, ψ]) (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)
  convert this using 1; funext t; simp

lemma act_comp (a : R) {φ : MvPowerSeries τ R} (hφ : Commutes f φ) :
    Commutes f (PowerSeries.subst φ (act L hf a)) := (act_commutes L hf a).comp hf fun _ => hφ

lemma act_comp_linear (a : R) {φ : MvPowerSeries τ R} {b : τ → R} (hφ : Linear b φ) :
    Linear (fun t => a * b t) (PowerSeries.subst φ (act L hf a)) := by
  have := (act_linear L hf a).comp (b := fun _ => b) (ψ := fun _ => φ) fun _ => hφ
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  exact this

lemma X_linear : Linear (fun _ => 1) (PowerSeries.X : MvPowerSeries Unit R) := by
  exact ⟨constantCoeff_X (), fun _ => PowerSeries.coeff_one_X⟩

/-! ### Step 1: the laws of addition -/

/-- `F(X, 0) = X`. -/
theorem law_X_zero : subst ![PowerSeries.X, 0] (law L hf) = (PowerSeries.X : PowerSeries R) :=
  Commutes.ext L hf (law_comp L hf (commutes_X hf ()) (commutes_zero hf)) (commutes_X hf ())
    (law_comp_linear L hf X_linear linear_zero) X_linear (by funext; simp)

/-- `F(X, Y) = F(Y, X)`. -/
theorem law_comm : law L hf = subst ![X 1, X 0] (law L hf) :=
  Commutes.ext L hf (law_commutes L hf) (law_comp L hf (commutes_X hf 1) (commutes_X hf 0))
    (law_linear L hf) (law_comp_linear L hf (linear_X 1) (linear_X 0))
    (by funext i; fin_cases i <;> simp)

/-- `F(F(X, Y), Z) = F(X, F(Y, Z))`. -/
theorem law_assoc : subst ![subst ![X 0, X 1] (law L hf), X 2] (law L hf) =
    (subst ![X 0, subst ![X 1, X 2] (law L hf)] (law L hf) : MvPowerSeries (Fin 3) R) :=
  Commutes.ext L hf
    (law_comp L hf (law_comp L hf (commutes_X hf 0) (commutes_X hf 1)) (commutes_X hf 2))
    (law_comp L hf (commutes_X hf 0) (law_comp L hf (commutes_X hf 1) (commutes_X hf 2)))
    (law_comp_linear L hf (law_comp_linear L hf (linear_X 0) (linear_X 1)) (linear_X 2))
    (law_comp_linear L hf (linear_X 0) (law_comp_linear L hf (linear_X 1) (linear_X 2)))
    (add_assoc _ _ _)

/-- `F(X, [-1](X)) = 0`. -/
theorem law_neg : subst ![PowerSeries.X, act L hf (-1)] (law L hf) = (0 : PowerSeries R) :=
  Commutes.ext L hf (law_comp L hf (commutes_X hf ()) (act_commutes L hf _)) (commutes_zero hf)
    (law_comp_linear L hf X_linear (act_linear L hf _)) linear_zero (by funext; simp)

/-! ### Step 2: the action of `R` -/

/-- `[a](F(X, Y)) = F([a](X), [a](Y))`. -/
theorem act_law (a : R) : PowerSeries.subst (law L hf) (act L hf a) =
    subst ![PowerSeries.subst (X 0) (act L hf a), PowerSeries.subst (X 1) (act L hf a)]
      (law L hf) :=
  Commutes.ext L hf (act_comp L hf a (law_commutes L hf))
    (law_comp L hf (act_comp L hf a (commutes_X hf 0)) (act_comp L hf a (commutes_X hf 1)))
    (act_comp_linear L hf a (law_linear L hf))
    (law_comp_linear L hf (act_comp_linear L hf a (linear_X 0))
      (act_comp_linear L hf a (linear_X 1)))
    (by funext i; fin_cases i <;> simp)

/-- `[a+b](X) = F([a](X), [b](X))`. -/
theorem act_add (a b : R) : act L hf (a + b) = subst ![act L hf a, act L hf b] (law L hf) :=
  Commutes.ext L hf (act_commutes L hf _)
    (law_comp L hf (act_commutes L hf a) (act_commutes L hf b)) (act_linear L hf _)
    (law_comp_linear L hf (act_linear L hf a) (act_linear L hf b)) rfl

/-- `[ab](X) = [a]([b](X))`. -/
theorem act_mul (a b : R) : act L hf (a * b) = PowerSeries.subst (act L hf b) (act L hf a) :=
  Commutes.ext L hf (act_commutes L hf _) (act_comp L hf a (act_commutes L hf b))
    (act_linear L hf _) (act_comp_linear L hf a (act_linear L hf b)) rfl

/-- `[1](X) = X`. -/
theorem act_one : act L hf 1 = PowerSeries.X :=
  Commutes.ext L hf (act_commutes L hf _) (commutes_X hf ()) (act_linear L hf _) X_linear rfl

/-- `[π](X) = f(X)`. -/
theorem act_pi : act L hf π = f :=
  Commutes.ext L hf (act_commutes L hf _) (commutes_self hf) (act_linear L hf _)
    ⟨(PowerSeries.coeff_zero_eq_constantCoeff_apply f).symm.trans hf.zero, fun _ => hf.one⟩ rfl

end Series

/-! ### Step 3: values of series in the maximal ideal of a local field -/

section Values
open Basic

variable {M : Type*} [Field M] {w : AddValuation M (WithTop ℤ)} [Algebra R (𝒪 w)]
  [Finite σ] [Finite τ]

omit [Algebra R (𝒪 w)] [Finite σ] in
lemma coe_sub (p r : MvPolynomial σ R) :
    ((p - r : MvPolynomial σ R) : MvPowerSeries σ R) = p - r :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom p r

omit [Finite σ] in
lemma aeval_mem {x : σ → 𝒪 w} (hx : ∀ i, x i ∈ 𝔭 w) {n : ℕ} {p : MvPolynomial σ R}
    (hp : (p : MvPowerSeries σ R) ∈ High n) : MvPolynomial.aeval x p ∈ 𝔭 w ^ n := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Ideal.sum_mem _ fun d hd => ?_
  have : n ≤ d.degree := by
    by_contra h
    have := hp d (not_le.1 h)
    rw [MvPolynomial.coeff_coe] at this
    exact MvPolynomial.mem_support_iff.1 hd this
  refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right this ?_)
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

lemma sub_trunc (φ : MvPowerSeries σ R) (n : ℕ) :
    φ - (truncTotal n φ : MvPolynomial σ R) ∈ High (R := R) n := fun d hd => by
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hd, sub_self]

/-- `y` is the value of `φ` at `x`: it agrees modulo `𝔭^n` with the value of each polynomial that
agrees with `φ` in all degrees less than `n`. -/
def IsValue (x : σ → 𝒪 w) (φ : MvPowerSeries σ R) (y : 𝒪 w) : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial σ R), φ - p ∈ High (R := R) n →
    y - MvPolynomial.aeval x p ∈ 𝔭 w ^ n

lemma eq_of_forall_pow (hw : IsLocalField w) {y z : 𝒪 w} (h : ∀ n, y - z ∈ 𝔭 w ^ n) : y = z := by
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_forall w fun m => ?_))
  exact le_trans (WithTop.coe_le_coe.2 (Int.self_le_toNat m)) (hw.mem_𝔭_pow.1 (h m.toNat))

omit [Finite σ] in
/-- One polynomial for each `n` is enough. -/
lemma isValue_of {x : σ → 𝒪 w} (hx : ∀ i, x i ∈ 𝔭 w) {φ : MvPowerSeries σ R} {y : 𝒪 w}
    (h : ∀ n : ℕ, ∃ p : MvPolynomial σ R, φ - p ∈ High (R := R) n ∧
      y - MvPolynomial.aeval x p ∈ 𝔭 w ^ n) : IsValue x φ y := fun n p hp => by
  obtain ⟨r, hr, hy⟩ := h n
  have := aeval_mem hx (n := n) (p := r - p) (by
    have := Ideal.sub_mem _ hp hr
    rwa [sub_sub_sub_cancel_left, ← coe_sub] at this)
  rw [map_sub] at this
  have := Ideal.add_mem _ hy this
  rwa [sub_add_sub_cancel] at this

/-- The series converges, because the terms of degree `m` have at least the value `m`. -/
lemma exists_value (hw : IsLocalField w) {x : σ → 𝒪 w} (hx : ∀ i, x i ∈ 𝔭 w)
    (φ : MvPowerSeries σ R) : ∃ y : 𝒪 w, IsValue x φ y := by
  let s (n : ℕ) : 𝒪 w := MvPolynomial.aeval x (truncTotal n φ)
  have hs (n : ℕ) : s (n + 1) - s n ∈ 𝔭 w ^ n := by
    rw [← map_sub]
    refine aeval_mem hx ?_
    have := Ideal.sub_mem _ (sub_trunc φ n) (high_mono (Nat.le_succ n) (sub_trunc φ (n + 1)))
    rwa [sub_sub_sub_cancel_left, ← coe_sub] at this
  obtain ⟨y, hy, near⟩ := hw.exists_limit (x := fun n => (s n : M)) fun n => hw.mem_𝔭_pow.1 (hs n)
  exact ⟨⟨y, hy.nonneg fun n => (s n).2⟩, isValue_of hx fun n =>
    ⟨truncTotal n φ, sub_trunc φ n, hw.mem_𝔭_pow.2 (near n)⟩⟩

lemma IsValue.unique (hw : IsLocalField w) {x : σ → 𝒪 w} {φ : MvPowerSeries σ R} {y z : 𝒪 w}
    (hy : IsValue x φ y) (hz : IsValue x φ z) : y = z :=
  eq_of_forall_pow hw fun n => by
    have := Ideal.sub_mem _ (hy n _ (sub_trunc φ n)) (hz n _ (sub_trunc φ n))
    rwa [sub_sub_sub_cancel_right] at this

variable (hw : IsLocalField w)

/-- The value of the series `φ` at the family `x` in `𝔭`. -/
noncomputable def ev (x : σ → 𝔭 w) (φ : MvPowerSeries σ R) : 𝒪 w :=
  (exists_value hw (fun i => (x i).2) φ).choose

lemma ev_spec (x : σ → 𝔭 w) (φ : MvPowerSeries σ R) : IsValue (fun i => (x i : 𝒪 w)) φ (ev hw x φ) :=
  (exists_value hw (fun i => (x i).2) φ).choose_spec

/-- The partial sums of the series converge to the value. -/
theorem ev_conv (x : σ → 𝔭 w) (φ : MvPowerSeries σ R) :
    Conv w (fun n => ((MvPolynomial.aeval (fun i => (x i : 𝒪 w)) (truncTotal n φ) : 𝒪 w) : M))
      (ev hw x φ) := toInf_of_le fun n => hw.mem_𝔭_pow.1 (ev_spec hw x φ n _ (sub_trunc φ n))

lemma ev_eq {x : σ → 𝔭 w} {φ : MvPowerSeries σ R} {y : 𝒪 w}
    (h : ∀ n : ℕ, ∃ p : MvPolynomial σ R, φ - p ∈ High (R := R) n ∧
      y - MvPolynomial.aeval (fun i => (x i : 𝒪 w)) p ∈ 𝔭 w ^ n) : ev hw x φ = y :=
  (ev_spec hw x φ).unique hw (isValue_of (fun i => (x i).2) h)

lemma ev_coe (x : σ → 𝔭 w) (p : MvPolynomial σ R) :
    ev hw x (p : MvPowerSeries σ R) = MvPolynomial.aeval (fun i => (x i : 𝒪 w)) p :=
  ev_eq hw fun n => ⟨p, by simp, by simp⟩

lemma ev_X (x : σ → 𝔭 w) (i : σ) : ev (R := R) hw x (X i) = x i := by
  rw [← MvPolynomial.coe_X, ev_coe, MvPolynomial.aeval_X]

lemma ev_zero (x : σ → 𝔭 w) : ev (R := R) hw x 0 = 0 := by
  have := ev_coe (R := R) hw x 0
  rwa [MvPolynomial.coe_zero, map_zero] at this

lemma ev_high (x : σ → 𝔭 w) {φ : MvPowerSeries σ R} {n : ℕ} (h : φ ∈ High n) :
    ev hw x φ ∈ 𝔭 w ^ n := by simpa using ev_spec hw x φ n 0 (by simpa using h)

/-- A series without constant term has values in `𝔭`. -/
lemma ev_mem (x : σ → 𝔭 w) {φ : MvPowerSeries σ R} (h : φ ∈ High 1) : ev hw x φ ∈ 𝔭 w := by
  simpa using ev_high hw x h

/-- Convergent series may be inserted into each other. -/
theorem ev_subst (x : τ → 𝔭 w) {ψ : σ → MvPowerSeries τ R} (hψ : ∀ i, ψ i ∈ High 1)
    (φ : MvPowerSeries σ R) :
    ev hw x (subst ψ φ) = ev hw (fun i => ⟨ev hw x (ψ i), ev_mem hw x (hψ i)⟩) φ := by
  refine (ev_eq hw fun n => ?_).symm
  let p := truncTotal n φ
  refine ⟨p, sub_trunc φ n, ?_⟩
  -- replace `φ` by a polynomial, and then each `ψ i` by a polynomial
  let r (i : σ) : MvPolynomial τ R := truncTotal n (ψ i)
  let P : MvPolynomial τ R := MvPolynomial.aeval r p
  have hs := hasSubst hψ
  have e1 : subst ψ φ - (P : MvPowerSeries τ R) ∈ High (R := R) n := by
    have h1 := subst_high hs hψ (sub_trunc φ n)
    rw [subst_sub hs, subst_coe] at h1
    have h2 : MvPolynomial.aeval ψ p - (P : MvPowerSeries τ R) ∈ High (R := R) n := by
      have c : (P : MvPowerSeries τ R) =
          MvPolynomial.aeval (fun i => (r i : MvPowerSeries τ R)) p :=
        (MvPolynomial.comp_aeval_apply (f := r) (MvPolynomial.coeToMvPowerSeries.algHom R) p)
      rw [c, ← Ideal.Quotient.eq]
      have m (g : σ → MvPowerSeries τ R) : Ideal.Quotient.mk (High (R := R) n)
          (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i => Ideal.Quotient.mk _ (g i)) p :=
        MvPolynomial.comp_aeval_apply (f := g) (Ideal.Quotient.mkₐ R (High (σ := τ) (R := R) n)) p
      rw [m, m]
      congr 2; funext i
      exact Ideal.Quotient.eq.2 (sub_trunc (ψ i) n)
    have := Ideal.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at this
  have e2 := ev_spec hw x _ n P e1
  have e3 : MvPolynomial.aeval (fun i => (x i : 𝒪 w)) P -
      MvPolynomial.aeval (fun i => ev hw x (ψ i)) p ∈ 𝔭 w ^ n := by
    have c : MvPolynomial.aeval (fun i => (x i : 𝒪 w)) P =
        MvPolynomial.aeval (fun i => MvPolynomial.aeval (fun i => (x i : 𝒪 w)) (r i)) p :=
      MvPolynomial.comp_aeval_apply (f := r) (MvPolynomial.aeval fun i => (x i : 𝒪 w)) p
    rw [c, ← Ideal.Quotient.eq]
    have m (g : σ → 𝒪 w) : Ideal.Quotient.mk (𝔭 w ^ n)
        (MvPolynomial.aeval g p) = MvPolynomial.aeval (fun i => Ideal.Quotient.mk _ (g i)) p :=
      MvPolynomial.comp_aeval_apply (f := g) (Ideal.Quotient.mkₐ R (𝔭 w ^ n)) p
    rw [m, m]
    congr 2; funext i
    exact (Ideal.Quotient.eq.2 (ev_spec hw x (ψ i) n _ (sub_trunc _ n))).symm
  have := Ideal.add_mem _ e2 e3
  rwa [sub_add_sub_cancel] at this

/-- Values are respected by homomorphisms `g : 𝒪 → 𝒪'` over `R` with `g(𝔭) ⊆ 𝔭'`. -/
theorem ev_map {M' : Type*} [Field M'] {w' : AddValuation M' (WithTop ℤ)} [Algebra R (𝒪 w')]
    (hw' : IsLocalField w') (g : 𝒪 w →ₐ[R] 𝒪 w') (hg : ∀ y ∈ 𝔭 w, g y ∈ 𝔭 w') (x : σ → 𝔭 w)
    (φ : MvPowerSeries σ R) : ev hw' (fun i => ⟨g (x i), hg _ (x i).2⟩) φ = g (ev hw x φ) :=
  ev_eq hw' fun n => ⟨truncTotal n φ, sub_trunc φ n, by
    have one : 𝔭 w ≤ (𝔭 w').comap g.toRingHom := hg
    have le : (𝔭 w ^ n).map g.toRingHom ≤ 𝔭 w' ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 one) n
    have := le (Ideal.mem_map_of_mem g.toRingHom (ev_spec hw x φ n _ (sub_trunc φ n)))
    have e : MvPolynomial.aeval (fun i => g (x i : 𝒪 w)) (truncTotal n φ) =
        g (MvPolynomial.aeval (fun i => (x i : 𝒪 w)) (truncTotal n φ)) :=
      (MvPolynomial.comp_aeval_apply (f := fun i => (x i : 𝒪 w)) g _).symm
    rw [e, ← map_sub]; exact this⟩

/-! ### The module `𝔭_L` -/

variable (L : Lift π q) (hf : IsLift π q f)

/-- The set `𝔭_L`, which carries the sum `F(x, y)` and the products `[a](x)`. -/
@[nolint unusedArguments]
def Points (_ : Lift π q) (_ : IsLift π q f) (_ : IsLocalField w) : Type _ := 𝔭 w

variable {L hf hw}

/-- An element of `𝔭_L` as a point. -/
def pt (x : 𝔭 w) : Points L hf hw := x

/-- A point as an element of `𝔭_L`. -/
def Points.val (x : Points L hf hw) : 𝔭 w := x

omit [Algebra R (𝒪 w)] in
lemma Points.ext {x y : Points L hf hw} (h : (x.val : 𝒪 w) = y.val) : x = y := Subtype.ext h

noncomputable instance : Add (Points L hf hw) :=
  ⟨fun x y => pt ⟨ev hw ![x.val, y.val] (law L hf), ev_mem hw _ (law_commutes L hf).1⟩⟩

noncomputable instance : SMul R (Points L hf hw) :=
  ⟨fun a x => pt ⟨ev hw (fun _ : Unit => x.val) (act L hf a), ev_mem hw _ (act_commutes L hf a).1⟩⟩

noncomputable instance : Zero (Points L hf hw) := ⟨pt 0⟩

noncomputable instance : Neg (Points L hf hw) := ⟨fun x => (-1 : R) • x⟩

lemma val_add (x y : Points L hf hw) :
    ((x + y).val : 𝒪 w) = ev hw ![x.val, y.val] (law L hf) := rfl

lemma val_smul (a : R) (x : Points L hf hw) :
    ((a • x).val : 𝒪 w) = ev hw (fun _ : Unit => x.val) (act L hf a) := rfl

omit [Algebra R (𝒪 w)] in
lemma val_zero : ((0 : Points L hf hw).val : 𝒪 w) = 0 := rfl

/-- The value of `F(φ, ψ)`. -/
lemma ev_law (x : τ → 𝔭 w) {φ ψ : MvPowerSeries τ R} (hφ : φ ∈ High 1) (hψ : ψ ∈ High 1) :
    ev hw x (subst ![φ, ψ] (law L hf)) =
      ev hw ![⟨ev hw x φ, ev_mem hw x hφ⟩, ⟨ev hw x ψ, ev_mem hw x hψ⟩] (law L hf) := by
  rw [ev_subst hw x (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)]
  congr 1; funext i; fin_cases i <;> rfl

lemma ev_act (x : τ → 𝔭 w) {φ : MvPowerSeries τ R} (hφ : φ ∈ High 1) (a : R) :
    ev hw x (PowerSeries.subst φ (act L hf a)) =
      ev hw (fun _ : Unit => ⟨ev hw x φ, ev_mem hw x hφ⟩) (act L hf a) :=
  ev_subst hw x (fun _ => hφ) _

omit [Finite τ] in
private lemma high_X (i : τ) : (X i : MvPowerSeries τ R) ∈ High 1 := high_one.2 (constantCoeff_X i)

private lemma high_PX : (PowerSeries.X : MvPowerSeries Unit R) ∈ High 1 := high_X ()

private lemma ev_X' (x : τ → 𝔭 w) (i : τ) :
    (⟨ev (R := R) hw x (X i), ev_mem hw x (high_X i)⟩ : 𝔭 w) = x i := Subtype.ext (ev_X hw x i)

private lemma ev_PX (x : 𝔭 w) :
    (⟨ev (R := R) hw (fun _ : Unit => x) PowerSeries.X, ev_mem hw _ high_PX⟩ : 𝔭 w) = x :=
  Subtype.ext (ev_X hw _ ())

/-- Step 3. With the sum `F(x, y)` the set `𝔭_L` is a commutative group. -/
noncomputable instance : AddCommGroup (Points L hf hw) where
  add_assoc x y z := Points.ext (by
    have h := congrArg (ev hw ![x.val, y.val, z.val]) (law_assoc L hf)
    rw [ev_law _ (law_comp L hf (commutes_X hf 0) (commutes_X hf 1)).1 (high_X 2),
      ev_law _ (high_X 0) (law_comp L hf (commutes_X hf 1) (commutes_X hf 2)).1] at h
    simp only [ev_law _ (high_X _) (high_X _), ev_X'] at h
    exact h)
  add_comm x y := Points.ext (by
    have h := congrArg (ev hw ![x.val, y.val]) (law_comm L hf)
    rw [ev_law _ (high_X 1) (high_X 0), ev_X', ev_X'] at h
    exact h)
  add_zero x := Points.ext (by
    have h := congrArg (ev hw fun _ : Unit => x.val) (law_X_zero L hf)
    rw [ev_law _ high_PX (Ideal.zero_mem _), ev_PX] at h
    simp only [ev_zero] at h
    exact h.trans (ev_X hw _ ()))
  zero_add x := Points.ext (by
    have h := congrArg (ev hw fun _ : Unit => x.val) (law_X_zero L hf)
    have c := congrArg (ev hw ![(0 : 𝔭 w), x.val]) (law_comm L hf)
    rw [ev_law _ high_PX (Ideal.zero_mem _), ev_PX] at h
    rw [ev_law _ (high_X 1) (high_X 0), ev_X', ev_X'] at c
    simp only [ev_zero] at h
    exact c.trans (h.trans (ev_X hw _ ())))
  neg_add_cancel x := Points.ext (by
    have h := congrArg (ev hw fun _ : Unit => x.val) (law_neg L hf)
    have c := congrArg (ev hw ![(-x).val, x.val]) (law_comm L hf)
    rw [ev_law _ high_PX (act_commutes L hf _).1, ev_PX, ev_zero] at h
    rw [ev_law _ (high_X 1) (high_X 0), ev_X', ev_X'] at c
    exact c.trans h)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Step 3. With the products `[a](x)` the group `𝔭_L` is an `𝒪`-module. -/
noncomputable instance : Module R (Points L hf hw) where
  one_smul x := Points.ext (by rw [val_smul, act_one]; exact ev_X hw _ ())
  mul_smul a b x := Points.ext (by
    rw [val_smul, act_mul, ev_act _ (act_commutes L hf b).1]; rfl)
  smul_add a x y := Points.ext (by
    have h := congrArg (ev hw ![x.val, y.val]) (act_law L hf a)
    rw [ev_act _ (law_commutes L hf).1, ev_law _ (act_comp L hf a (commutes_X hf 0)).1
      (act_comp L hf a (commutes_X hf 1)).1] at h
    simp only [ev_act _ (high_X _), ev_X'] at h
    exact h)
  add_smul a b x := Points.ext (by
    rw [val_smul, act_add, ev_law _ (act_commutes L hf a).1 (act_commutes L hf b).1]; rfl)
  smul_zero a := by
    -- `[a](0) = 0`, because `[a]` has no constant term
    refine Points.ext ?_
    rw [val_smul, val_zero]
    have h := ev_act (L := L) (hf := hf) (hw := hw) (τ := Unit) (fun _ => (0 : 𝔭 w))
      (Ideal.zero_mem (High 1)) a
    rw [PowerSeries.subst_zero_of_constantCoeff_zero (act_linear L hf a).1, 
      show (⟨ev (R := R) hw (fun _ : Unit => (0 : 𝔭 w)) 0, ev_mem hw _ (Ideal.zero_mem _)⟩ : 𝔭 w) = 0
        from Subtype.ext (ev_zero hw _), ev_zero] at h
    exact h.symm
  zero_smul x := by
    have h : (0 + 0 : R) • x = (0 : R) • x + (0 : R) • x := Points.ext (by
      rw [val_smul, act_add, ev_law _ (act_commutes L hf 0).1 (act_commutes L hf 0).1]; rfl)
    rw [add_zero] at h
    exact left_eq_add.1 h

end Values

/-! ### The example `f = (1+X)^p - 1` -/

section Example
variable {p : ℕ} (hq : p = q) (L : Lift (p : R) q)
  (hf : IsLift (p : R) q ((1 + PowerSeries.X) ^ p - 1))
include hq

/-- For `f = (1+X)^p - 1` we have `F(X, Y) = (1+X)(1+Y) - 1`. -/
theorem law_example : law L hf = (1 + X 0) * (1 + X 1) - 1 := by
  subst hq
  have lin : Linear (fun _ => 1) ((1 + X 0) * (1 + X 1) - 1 : MvPowerSeries (Fin 2) R) := by
    rw [linear_iff]
    have : (X 0 * X 1 : MvPowerSeries (Fin 2) R) ∈ High (1 + 1) :=
      high_mul (high_one.2 (constantCoeff_X 0)) (high_one.2 (constantCoeff_X 1))
    convert this using 1
    rw [Fin.sum_univ_two, map_one]; ring
  refine Commutes.ext L hf (law_commutes L _) ⟨lin.high, ?_⟩ (law_linear L _) lin rfl
  have hs := each_subst (σ := Fin 2) hf
  have h1 := hasSubst_one lin.high
  have e (i : Fin 2) : each ((1 + PowerSeries.X : PowerSeries R) ^ p - 1) i =
      ((1 + X i) ^ p - 1 : MvPowerSeries (Fin 2) R) := by
    have hX := PowerSeries.HasSubst.X (S := R) i
    rw [each, ← PowerSeries.coe_substAlgHom hX, map_sub, map_pow, map_add, map_one,
      PowerSeries.substAlgHom_X]
  rw [← PowerSeries.coe_substAlgHom h1, ← coe_substAlgHom hs, map_sub, map_pow, map_add, map_one,
    PowerSeries.substAlgHom_X, map_sub, map_mul, map_add, map_add, map_one, substAlgHom_X,
    substAlgHom_X, e, e, add_sub_cancel, add_sub_cancel, add_sub_cancel, mul_pow]

/-- For `f = (1+X)^p - 1` we have `[m](X) = (1+X)^m - 1` for integers `m ≥ 0`. -/
theorem act_example (m : ℕ) : act L hf (m : R) = (1 + PowerSeries.X) ^ m - 1 := by
  subst hq
  have c (n : ℕ) : PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries R) ^ m) = m.choose n := by
    have := Polynomial.coeff_one_add_X_pow R m n
    rw [← this, ← Polynomial.coeff_coe]; simp
  have lin : Linear (fun _ => (m : R))
      ((1 + PowerSeries.X) ^ m - 1 : PowerSeries R) := by
    refine ⟨?_, fun _ => ?_⟩
    · change PowerSeries.constantCoeff _ = 0; simp
    · change PowerSeries.coeff 1 _ = _; rw [map_sub, c, PowerSeries.coeff_one]; simp
  refine Commutes.ext L hf (act_commutes L _ _) ⟨lin.high, ?_⟩ (act_linear L _ _) lin rfl
  have hs := (commutes_self hf).1
  have h1 := hasSubst_one lin.high
  have h2 := hasSubst_one hs
  have e : subst (each ((1 + PowerSeries.X : PowerSeries R) ^ p - 1) : Unit → MvPowerSeries Unit R)
      ((1 + PowerSeries.X) ^ m - 1 : PowerSeries R) =
      PowerSeries.subst ((1 + PowerSeries.X : PowerSeries R) ^ p - 1 : MvPowerSeries Unit R)
        ((1 + PowerSeries.X) ^ m - 1 : PowerSeries R) := by
    rw [PowerSeries.subst]; congr 1; funext i
    exact congrFun (subst_self (σ := Unit) (R := R)) _
  rw [e, ← PowerSeries.coe_substAlgHom h1, ← PowerSeries.coe_substAlgHom h2, map_sub, map_pow,
    map_add, map_one, PowerSeries.substAlgHom_X, map_sub, map_pow, map_add, map_one,
    PowerSeries.substAlgHom_X, add_sub_cancel, add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]

end Example

/-! ### The statement -/

open Basic Extension

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {ϖ : 𝒪 v} {g : PowerSeries (𝒪 v)}

/-- **The formal group of Lubin and Tate** (`nt.local-fields.lubin-tate-group.proof`). Here `F` is
`law` and `[a]` is `act`; the first four lines say that these are the series of the statement. -/
theorem lubinTateGroup (hv : IsLocalField v) (hϖ : IsUnif v (ϖ : K))
    (hg : IsLift ϖ (resCard v) g) :
    let T := lift_integers hv hϖ
    let F := law T hg
    let br := act T hg
    -- the series `F` and `[a]`
    ((∀ d : Fin 2 →₀ ℕ, d.degree < 2 → coeff d (F - (X 0 + X 1)) = 0) ∧
      PowerSeries.subst F g = subst (fun i => PowerSeries.subst (X i) g) F) ∧
    (∀ a, PowerSeries.coeff 0 (br a) = 0 ∧ PowerSeries.coeff 1 (br a) = a ∧
      PowerSeries.subst (br a) g = PowerSeries.subst g (br a)) ∧
    -- (a)
    (subst ![PowerSeries.X, 0] F = (PowerSeries.X : PowerSeries (𝒪 v)) ∧
      F = subst ![X 1, X 0] F ∧
      subst ![subst ![X 0, X 1] F, X 2] F =
        (subst ![X 0, subst ![X 1, X 2] F] F : MvPowerSeries (Fin 3) (𝒪 v)) ∧
      subst ![PowerSeries.X, br (-1)] F = (0 : PowerSeries (𝒪 v))) ∧
    -- (b)
    (∀ a b, PowerSeries.subst F (br a) =
        subst ![PowerSeries.subst (X 0) (br a), PowerSeries.subst (X 1) (br a)] F ∧
      br (a + b) = subst ![br a, br b] F ∧ br (a * b) = PowerSeries.subst (br b) (br a)) ∧
    (br 1 = PowerSeries.X ∧ br ϖ = g) ∧
    -- (c)
    ∀ (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E],
      let hE : IsLocalField (extVal E hv) := isLocalField_ext hv
      -- the series converge to elements of `𝔭_L`
      (∀ x y : 𝔭 (extVal E hv), ∃ z ∈ 𝔭 (extVal E hv), Conv (extVal E hv) (fun n =>
        ((MvPolynomial.aeval ![(x : 𝒪 (extVal E hv)), (y : 𝒪 (extVal E hv))]
          (truncTotal n F) : 𝒪 (extVal E hv)) : E)) z) ∧
      (∀ (a : 𝒪 v) (x : 𝔭 (extVal E hv)), ∃ z ∈ 𝔭 (extVal E hv), Conv (extVal E hv) (fun n =>
        ((MvPolynomial.aeval (fun _ : Unit => (x : 𝒪 (extVal E hv)))
          (truncTotal n (br a : MvPowerSeries Unit (𝒪 v))) : 𝒪 (extVal E hv)) : E)) z) ∧
      -- with these limits as sums and products `𝔭_L` is a module
      ∃ (G : AddCommGroup (𝔭 (extVal E hv)))
        (S : @Module (𝒪 v) (𝔭 (extVal E hv)) _ G.toAddCommMonoid),
        (∀ x y, G.add x y = (⟨ev hE ![x, y] F, ev_mem hE _ (law_commutes T hg).1⟩ :
          𝔭 (extVal E hv))) ∧
        ∀ a x, S.smul a x = (⟨ev hE (fun _ : Unit => x) (br a), ev_mem hE _
          (act_commutes T hg a).1⟩ : 𝔭 (extVal E hv)) := by
  intro T F br
  refine ⟨⟨?_, (law_commutes T hg).2⟩, fun a => ⟨?_, (act_linear T hg a).2 (), ?_⟩,
    ⟨law_X_zero T hg, law_comm T hg, law_assoc T hg, law_neg T hg⟩,
    fun a b => ⟨act_law T hg a, act_add T hg a b, act_mul T hg a b⟩, ⟨act_one T hg, act_pi T hg⟩,
    fun E _ _ _ => ?_⟩
  · have := linear_iff.1 (law_linear T hg)
    rw [Fin.sum_univ_two, map_one, one_mul, one_mul] at this
    exact this
  · have := (act_linear T hg a).1
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans this
  · refine (act_commutes T hg a).2.trans ?_
    rw [PowerSeries.subst]; congr 1; funext i
    exact congrFun (subst_self (σ := Unit) (R := 𝒪 v)) g
  · intro hE
    refine ⟨fun x y => ⟨ev hE ![x, y] F, ev_mem hE _ (law_commutes T hg).1, ?_⟩,
      fun a x => ⟨_, ev_mem hE _ (act_commutes T hg a).1, ev_conv hE (fun _ : Unit => x) _⟩,
      (inferInstance : AddCommGroup (Points T hg hE)),
      (inferInstance : Module (𝒪 v) (Points T hg hE)),
      fun _ _ => rfl, fun _ _ => rfl⟩
    have := ev_conv hE ![x, y] F
    have e : (fun i => ((![x, y] i : 𝔭 (extVal E hv)) : 𝒪 (extVal E hv))) =
        ![(x : 𝒪 (extVal E hv)), (y : 𝒪 (extVal E hv))] := by
      funext i; fin_cases i <;> rfl
    rwa [e] at this

/-- The last remark of the statement: `K = ℚ_p` and `f = (1+X)^p - 1`. -/
theorem lubinTateGroup_padic (p : ℕ) [hp : Fact p.Prime] :
    ∃ T : Lift ((p : ℕ) : 𝒪 (Shared.vp p)) (resCard (Shared.vp p)),
    ∃ hg : IsLift ((p : ℕ) : 𝒪 (Shared.vp p)) (resCard (Shared.vp p)) ((1 + PowerSeries.X) ^ p - 1),
      law T hg = (1 + X 0) * (1 + X 1) - 1 ∧
      ∀ m : ℕ, act T hg (m : 𝒪 (Shared.vp p)) = (1 + PowerSeries.X) ^ m - 1 := by
  have T : Lift ((p : ℕ) : 𝒪 (Shared.vp p)) (resCard (Shared.vp p)) :=
    lift_integers Shared.isLocalField_padic (by simpa using Shared.vp_p (p := p))
  have hg : IsLift ((p : ℕ) : 𝒪 (Shared.vp p)) (resCard (Shared.vp p))
      ((1 + PowerSeries.X) ^ p - 1) := by
    rw [Shared.resCard_padic]; exact example_power hp.out
  exact ⟨T, hg, law_example Shared.resCard_padic.symm T hg, act_example Shared.resCard_padic.symm T hg⟩

end Arche.Lessons.LocalFields.LubinTateGroup
