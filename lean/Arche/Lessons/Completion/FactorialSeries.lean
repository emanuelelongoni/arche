import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.DFinsupp.WellFounded
import Arche.Lessons.Completion.Preparation
import Arche.Lessons.Completion.NoetherianSeries
import Arche.Lessons.Completion.MvSeries

/-!
# Unique factorisation of power series over a field

The variables of `k⟦X₀, …, X_n⟧` are indexed by `Fin (n + 1)`. The variable that plays the part of
the last one in the prose is `X₀`, because Mathlib's `finSuccEquiv` reads a series as a series in
`X₀` over `k⟦X₁, …, X_n⟧`. So the order of a dictionary compares the exponents of `X_n` first.
-/

namespace Arche.Lessons.Completion.FactorialSeries

open MvPowerSeries Finsupp

variable {k : Type*} [Field k] {n : ℕ}

/-! ### Step 1: change the variables -/

/-- In a nonempty set of exponents there is a first one in the order of a dictionary. -/
theorem exists_first {m : ℕ} {T : Set (Fin m → ℕ)} (hT : T.Nonempty) :
    ∃ a ∈ T, ∀ b ∈ T, b ≠ a → ∃ j, a j < b j ∧ ∀ i, j < i → b i = a i := by
  classical
  have hwf : WellFounded (Pi.Lex (fun i j : Fin m => j < i) fun {_} (x y : ℕ) => x < y) :=
    have : IsStrictTotalOrder (Fin m) fun i j => j < i := inferInstanceAs (IsStrictTotalOrder _ (· > ·))
    have : ∀ _ : Fin m, WellFounded fun x y : ℕ => x < y := fun _ => wellFounded_lt
    Pi.Lex.wellFounded _
  obtain ⟨a, ha, hmin⟩ := hwf.has_min T hT
  refine ⟨a, ha, fun b hb hne => ?_⟩
  -- the first place where `b` differs from `a`
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => b i ≠ a i) id
    ⟨i₀, by simpa using hi₀⟩
  have heq : ∀ i, j < i → b i = a i := fun i hi => by
    by_contra h
    exact absurd (hjmax i (by simpa using h)) (not_le.mpr hi)
  have hj' : b j ≠ a j := by simpa using hj
  refine ⟨j, lt_of_le_of_ne (not_lt.mp fun h => ?_) hj'.symm, heq⟩
  exact hmin b hb ⟨j, heq, h⟩

/-- The sums `∑_{i < j} e_i * a_i` for the exponents `e_j = 1 + ∑_{i < j} e_i * a_i`. -/
def partialSum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => partialSum a j + (1 + partialSum a j) * a j

theorem partialSum_eq (a : ℕ → ℕ) (j : ℕ) :
    partialSum a j = ∑ i ∈ Finset.range j, (1 + partialSum a i) * a i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The numbers `e_j` can be chosen with `e_0 = 1`, `e_j ≥ 1`, such that the first exponent `a` has
the smallest value `∑ e_i * a_i`, and no other exponent has this value. -/
theorem exists_weights {T : Set (Fin (n + 1) → ℕ)} (hT : T.Nonempty) :
    ∃ e : Fin (n + 1) → ℕ, e 0 = 1 ∧ (∀ i, 1 ≤ e i) ∧
      ∃ a ∈ T, ∀ b ∈ T, b ≠ a → ∑ i, e i * a i < ∑ i, e i * b i := by
  classical
  obtain ⟨a, ha, hfirst⟩ := exists_first hT
  let a' : ℕ → ℕ := fun i => if h : i < n + 1 then a ⟨i, h⟩ else 0
  let e : Fin (n + 1) → ℕ := fun i => 1 + partialSum a' i
  -- `e_j > ∑_{i < j} e_i * a_i`
  have he : ∀ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (· < j), e i * a i < e j := by
    intro j
    have h1 : ∑ i ∈ Finset.univ.filter (· < j), e i * a i = partialSum a' j := by
      rw [partialSum_eq]
      refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ i' _ h => Fin.ext h)
        (fun i hi => ?_) fun i _ => ?_
      · simpa using hi
      · have hi := Finset.mem_range.mp hi
        exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      · have : a' i = a i := by
          dsimp only [a']
          split_ifs with h
          · rfl
          · exact absurd i.2 h
        rw [this]
    rw [h1]
    change _ < 1 + partialSum a' j
    omega
  refine ⟨e, rfl, fun i => Nat.le_add_right _ _, a, ha, fun b hb hne => ?_⟩
  obtain ⟨j, hj, hlast⟩ := hfirst b hb hne
  have hsplit : ∀ c : Fin (n + 1) → ℕ, ∑ i, e i * c i =
      ∑ i ∈ Finset.univ.filter (· < j), e i * c i +
        (e j * c j + ∑ i ∈ Finset.univ.filter (j < ·), e i * c i) := by
    intro c
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)]
    congr 1
    have : (Finset.univ.filter fun i => ¬ i < j) = insert j (Finset.univ.filter (j < ·)) := by
      ext i
      simp [le_iff_eq_or_lt, eq_comm]
    rw [this, Finset.sum_insert (by simp)]
  have hsame : ∑ i ∈ Finset.univ.filter (j < ·), e i * b i =
      ∑ i ∈ Finset.univ.filter (j < ·), e i * a i :=
    Finset.sum_congr rfl fun i hi => by rw [hlast i (by simpa using hi)]
  have h2 : e j * a j + e j ≤ e j * b j := by
    calc e j * a j + e j = e j * (a j + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hj
  rw [hsplit a, hsplit b, hsame]
  have := he j
  omega

/-- The images `X_i ± X₀ ^ e_i` for `i ≠ 0`, and `X₀`. -/
noncomputable def shift (c : k) (e : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    MvPowerSeries (Fin (n + 1)) k :=
  if i = 0 then X 0 else X i + C c * X 0 ^ e i

theorem hasSubst_shift (c : k) {e : Fin (n + 1) → ℕ} (he : ∀ i, 1 ≤ e i) :
    HasSubst (shift c e) := by
  refine hasSubst_of_constantCoeff_zero fun i => ?_
  have := he i
  unfold shift
  split_ifs
  · simp
  · simp [zero_pow (show e i ≠ 0 by omega)]

theorem shift_shift {c d : k} (hcd : c + d = 0) {e : Fin (n + 1) → ℕ} (he : ∀ i, 1 ≤ e i)
    (F : MvPowerSeries (Fin (n + 1)) k) : subst (shift d e) (subst (shift c e) F) = F := by
  have hc := hasSubst_shift c he
  have hd := hasSubst_shift d he
  rw [subst_comp_subst_apply hc hd]
  have : (fun i => subst (shift d e) (shift c e i)) = X := by
    funext i
    have h0 : subst (shift d e) (X 0 : MvPowerSeries (Fin (n + 1)) k) = X 0 := by
      rw [subst_X hd]; simp [shift]
    by_cases hi : i = 0
    · subst hi
      rw [show shift c e 0 = X 0 by simp [shift], h0]
    · rw [show shift c e i = X i + C c * X 0 ^ e i by simp [shift, hi], subst_add hd, subst_mul hd,
        subst_pow hd, h0, subst_X hd, show shift d e i = X i + C d * X 0 ^ e i by simp [shift, hi]]
      have hC : subst (shift d e) (C c : MvPowerSeries (Fin (n + 1)) k) = C c := by
        rw [← coe_substAlgHom hd]
        exact (substAlgHom hd).commutes c
      have h : (C c + C d : MvPowerSeries (Fin (n + 1)) k) = 0 := by rw [← map_add, hcd, map_zero]
      rw [hC]
      linear_combination X 0 ^ e i * h
  rw [this, subst_self]; rfl

/-- The automorphism `σ` with `X_i ↦ X_i + X₀ ^ e_i` for `i ≠ 0` and `X₀ ↦ X₀`. -/
noncomputable def sigma {e : Fin (n + 1) → ℕ} (he : ∀ i, 1 ≤ e i) :
    MvPowerSeries (Fin (n + 1)) k ≃+* MvPowerSeries (Fin (n + 1)) k where
  toFun := subst (shift 1 e)
  invFun := subst (shift (-1) e)
  left_inv := shift_shift (add_neg_cancel 1) he
  right_inv := shift_shift (neg_add_cancel 1) he
  map_mul' := subst_mul (hasSubst_shift 1 he)
  map_add' := subst_add (hasSubst_shift 1 he)

/-- Step 1. For every `f ≠ 0` there is an automorphism `σ` such that `σ f` has a term that contains
only `X₀`: it is not `0` when the other variables are replaced by `0`. -/
theorem exists_automorphism {f : MvPowerSeries (Fin (n + 1)) k} (hf : f ≠ 0) :
    ∃ σ : MvPowerSeries (Fin (n + 1)) k ≃+* MvPowerSeries (Fin (n + 1)) k,
      ∃ N, coeff (single 0 N) (σ f) ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := (ne_zero_iff_exists_coeff_ne_zero f).mp hf
  obtain ⟨e, he0, he, a, ⟨x, hx, rfl⟩, hmin⟩ :=
    exists_weights (T := (fun x : Fin (n + 1) →₀ ℕ => (x : Fin (n + 1) → ℕ)) ''
      {x | coeff x f ≠ 0}) ⟨_, x₀, hx₀, rfl⟩
  refine ⟨sigma he, ?_⟩
  by_contra hcon
  push Not at hcon
  -- replace the variables other than `X₀` by `0`
  let z : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k := fun i => if i = 0 then X 0 else 0
  have hz : HasSubst z := hasSubst_of_constantCoeff_zero fun i => by
    dsimp only [z]; split_ifs <;> simp
  -- the result is `0`, since every term contains another variable
  have hzero : subst z (subst (shift (1 : k) e) f) = 0 := by
    ext y
    rw [coeff_subst hz, map_zero]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    by_cases hd : ∃ i, i ≠ 0 ∧ d i ≠ 0
    · obtain ⟨i, hi, hdi⟩ := hd
      have : (d.prod fun s m => z s ^ m) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdi) (by simp [z, hi, hdi])
      rw [this, map_zero, smul_zero]
    · push Not at hd
      have h1 : d = single 0 (d 0) := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · rw [hd i hi, single_eq_of_ne hi]
      rw [h1, show coeff (single 0 (d 0)) (subst (shift (1 : k) e) f) = 0 from hcon (d 0), zero_smul]
  -- on the other hand it is `f (X₀ ^ e_0, …, X₀ ^ e_n)`
  have hs := hasSubst_shift (1 : k) he
  rw [subst_comp_subst_apply hs hz] at hzero
  have hpow : (fun i => subst z (shift (1 : k) e i)) = fun i => (X 0 : MvPowerSeries (Fin (n + 1)) k) ^ e i := by
    funext i
    have h0 : subst z (X 0 : MvPowerSeries (Fin (n + 1)) k) = X 0 := by
      rw [subst_X hz]; simp [z]
    by_cases hi : i = 0
    · subst hi
      rw [show shift (1 : k) e 0 = X 0 by simp [shift], h0, he0, pow_one]
    · rw [show shift (1 : k) e i = X i + X 0 ^ e i by simp [shift, hi], subst_add hz, subst_pow hz, h0,
        subst_X hz]
      simp [z, hi]
  rw [hpow] at hzero
  have hsub : HasSubst fun i => (X 0 : MvPowerSeries (Fin (n + 1)) k) ^ e i :=
    hasSubst_of_constantCoeff_zero fun i => by
      have := he i
      simp [zero_pow (show e i ≠ 0 by omega)]
  -- only the exponent `x` gives the power `∑ e_i * x_i`, and this power does not cancel
  have hcoeff := congrArg (coeff (single 0 (∑ i, e i * x i))) hzero
  have hprod : ∀ d : Fin (n + 1) →₀ ℕ,
      (d.prod fun s m => ((X 0 : MvPowerSeries (Fin (n + 1)) k) ^ e s) ^ m) =
        X 0 ^ ∑ i, e i * d i := by
    intro d
    rw [Finsupp.prod_fintype _ _ (by simp), ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [pow_mul]
  rw [coeff_subst hsub, map_zero, finsum_eq_single _ x] at hcoeff
  · rw [hprod, coeff_X_pow, ite_eq_left rfl, smul_eq_mul, mul_one] at hcoeff
    exact hx hcoeff
  · intro d hd
    by_cases h0 : coeff d f = 0
    · rw [h0, zero_smul]
    · have h1 := hmin d ⟨d, h0, rfl⟩ fun h => hd (DFunLike.coe_injective h)
      rw [hprod, coeff_X_pow, ite_eq_right, smul_zero]
      intro h
      exact h1.ne ((single_injective 0) h)

/-! ### Step 3: irreducible series are prime -/

section Prime

open PowerSeries IsLocalRing Preparation

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsDomain A]

omit [IsDomain A] in
/-- A monic factor of a distinguished polynomial of positive degree is not a unit as a series. -/
theorem not_isUnit_of_factor {d : ℕ} {P P₁ P₂ : Polynomial A} (hP : Distinguished d P)
    (h₁ : P₁.Monic) (h : P₁ * P₂ = P) (hd : P₁.natDegree ≠ 0) :
    ¬ IsUnit (P₁ : PowerSeries A) := by
  -- modulo `𝔪` the product is `X ^ d`, so `P₁` is a power of `X`
  have hred : P.map (residue A) = Polynomial.X ^ d := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    split_ifs with hi
    · have := hP.monic.coeff_natDegree
      rw [hi, ← hP.natDegree, this, map_one]
    · rcases lt_or_gt_of_ne hi with hi | hi
      · exact (residue_eq_zero_iff _).mpr (hP.coeff_mem i hi)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.natDegree ▸ hi), map_zero]
  have hdvd : P₁.map (residue A) ∣ Polynomial.X ^ d :=
    ⟨P₂.map (residue A), by rw [← Polynomial.map_mul, h, hred]⟩
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X d).mp hdvd
  have hi' := Polynomial.eq_of_monic_of_associated (h₁.map _) (Polynomial.monic_X_pow i) hi
  have hi0 : i ≠ 0 := by
    have := congrArg Polynomial.natDegree hi'
    rw [h₁.natDegree_map, Polynomial.natDegree_X_pow] at this
    omega
  have h0 : residue A (P₁.coeff 0) = 0 := by
    rw [← Polynomial.coeff_map, hi', Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hi0)]
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Polynomial.coeff_coe]
  exact (mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp h0)

/-- Step 3 for a series of finite order modulo the maximal ideal. -/
theorem prime_of_irreducible [IsAdicComplete (maximalIdeal A) A] [UniqueFactorizationMonoid A]
    {g : PowerSeries A} (hg : Irreducible g)
    (hord : ∃ i, PowerSeries.coeff i g ∉ maximalIdeal A) : Prime g := by
  obtain ⟨d, ⟨hlt, hd⟩, -⟩ := Division.existsUnique_order hord
  obtain ⟨u, P, hP, hgP⟩ := exists_factorisation hlt hd
  have hirr : Irreducible P := by
    refine hP.monic.irreducible_iff_natDegree.mpr ⟨fun h1 => ?_, fun P₁ P₂ h₁ h₂ h => ?_⟩
    · -- `g` is not a unit
      refine hg.not_isUnit ?_
      rw [hgP, h1, Polynomial.coe_one, mul_one]
      exact u.isUnit
    · by_contra hcon
      push Not at hcon
      have hu₁ := not_isUnit_of_factor hP h₁ h hcon.1
      have hu₂ := not_isUnit_of_factor hP h₂ ((mul_comm _ _).trans h) hcon.2
      have hfac : g = (u * P₁) * (P₂ : PowerSeries A) := by
        rw [hgP, ← h, Polynomial.coe_mul, mul_assoc]
      rcases hg.isUnit_or_isUnit hfac with h' | h'
      · exact hu₁ (isUnit_of_mul_isUnit_right h')
      · exact hu₂ h'
  -- `A[X]` has unique factorisation, so `P` is prime, and `A[X]/(P)` is a domain
  have hprime : Prime P := hirr.prime
  have hI := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have hdom : IsDomain (Polynomial A ⧸ Ideal.span {P}) := Ideal.Quotient.isDomain _
  -- it is isomorphic to `A⟦X⟧/(g)`
  obtain ⟨φ, -⟩ := exists_quotient_equiv hlt hd hP hgP
  have hdom' : IsDomain (PowerSeries A ⧸ Ideal.span {g}) := φ.symm.toMulEquiv.isDomain
  exact (Ideal.span_singleton_prime hg.ne_zero).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdom')

end Prime

/-- Step 3. Every irreducible element of `k⟦X₀, …, X_n⟧` is prime if the ring in one variable less
has unique factorisation. -/
theorem prime_of_irreducible_series (hA : UniqueFactorizationMonoid (MvPowerSeries (Fin n) k))
    {f : MvPowerSeries (Fin (n + 1)) k} (hf : Irreducible f) : Prime f := by
  obtain ⟨σ, N, hN⟩ := exists_automorphism hf.ne_zero
  -- Step 2: the ring in one variable less is complete
  have hcomplete : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k))
      (MvPowerSeries (Fin n) k) := by
    rw [MvSeries.maximalIdeal_eq]; exact MvSeries.isAdicComplete_vars
  have hdom : IsDomain (MvPowerSeries (Fin n) k) := NoZeroDivisors.to_isDomain _
  let φ : MvPowerSeries (Fin (n + 1)) k ≃+* PowerSeries (MvPowerSeries (Fin n) k) :=
    σ.trans (finSuccEquiv k n).toRingEquiv
  have h1 : Irreducible (φ f) := (MulEquiv.irreducible_iff φ.toMulEquiv).mpr hf
  refine (MulEquiv.prime_iff φ.toMulEquiv).mp (prime_of_irreducible h1 ⟨N, fun hmem => hN ?_⟩)
  rw [MvSeries.maximalIdeal_eq, ← pow_one (MvSeries.vars (Fin n) k), MvSeries.mem_vars_pow_iff] at hmem
  have h2 := hmem 0 (by simp)
  change coeff 0 (PowerSeries.coeff N (finSuccEquiv k n (σ f))) = 0 at h2
  rw [coeff_coeff_finSuccEquiv] at h2
  have h3 : (single 0 N : Fin (n + 1) →₀ ℕ) = cons N 0 := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [cons_zero, single_eq_same]
    · rw [cons_succ, single_eq_of_ne (Fin.succ_ne_zero i)]; rfl
  rw [h3]; exact h2

/-- `ring.completion.factorial`, proof `ring.completion.factorial.proof`: for every field `k` and
every `n ≥ 0` the ring `k⟦X₁, …, X_n⟧` is a unique factorisation domain. -/
theorem factorial (k : Type*) [Field k] (n : ℕ) :
    IsDomain (MvPowerSeries (Fin n) k) ∧ UniqueFactorizationMonoid (MvPowerSeries (Fin n) k) := by
  have hdom : ∀ m, IsDomain (MvPowerSeries (Fin m) k) := fun m => NoZeroDivisors.to_isDomain _
  refine ⟨hdom n, ?_⟩
  induction n with
  | zero =>
    -- the ring is a field
    exact (isEmptyEquiv (σ := Fin 0) (R := k)).toMulEquiv.symm.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    -- Step 4
    have := hdom (n + 1)
    have hN : IsNoetherianRing (MvPowerSeries (Fin (n + 1)) k) :=
      NoetherianSeries.severalVariables k (n + 1)
    have hwf : WfDvdMonoid (MvPowerSeries (Fin (n + 1)) k) := @IsNoetherianRing.wfDvdMonoid _ _ _ hN
    exact {
      toWellFounded := hwf
      irreducible_iff_prime := ⟨prime_of_irreducible_series ih, Prime.irreducible⟩ }

end Arche.Lessons.Completion.FactorialSeries
