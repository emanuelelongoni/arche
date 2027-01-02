import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic

/-! The orbit of an element of a finite field under the `q`-th power, and its minimal polynomial. -/

noncomputable section
namespace Arche.Lessons.Next.N3Finite.OrbitPolynomial

open Polynomial Finset

/-- `d` is the least number `d ≥ 1` with `x^(q^d) = x`. -/
def IsPeriod {K : Type*} [Monoid K] (q : ℕ) (x : K) (d : ℕ) : Prop :=
  IsLeast {d : ℕ | 1 ≤ d ∧ x ^ q ^ d = x} d

/-- The orbit of `x` under `x ↦ x^q`. -/
def orbit {K : Type*} [Monoid K] (q : ℕ) (x : K) : Set K := Set.range fun i : ℕ => x ^ q ^ i

/-- `P_x = (X - x)(X - x^q) ⋯ (X - x^(q^(d-1)))`. -/
def orbitPoly {K : Type*} [CommRing K] (q : ℕ) (x : K) (d : ℕ) : K[X] :=
  ∏ i ∈ range d, (X - C (x ^ q ^ i))

section Elementary
variable {K : Type*} [Monoid K] {q : ℕ} {x : K}

lemma pow_step (i j : ℕ) (x : K) : x ^ q ^ (i + j) = (x ^ q ^ i) ^ q ^ j := by
  rw [← pow_mul, ← pow_add]

/-- If `x` returns after `d` steps, it returns after every multiple of `d`. -/
lemma return_mul {d : ℕ} (h : x ^ q ^ d = x) (k : ℕ) : x ^ q ^ (d * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_step, ih, h]

lemma return_dvd {d n : ℕ} (h : x ^ q ^ d = x) (hd : d ∣ n) : x ^ q ^ n = x := by
  obtain ⟨k, rfl⟩ := hd; exact return_mul h k

end Elementary

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] {q n : ℕ}

/-- `φ(x) = x^q`, as a homomorphism that fixes the elements of `F` (fld.frobenius.finite). -/
def φ (hF : Nat.card F = q) : K →ₐ[F] K :=
  letI := Fintype.ofFinite F
  have e : Fintype.card F = q := by rw [← hF, Nat.card_eq_fintype_card]
  { toFun := fun x => x ^ q
    map_one' := one_pow q
    map_mul' := fun a b => mul_pow a b q
    map_zero' := by simpa [e] using map_zero (FiniteField.frobeniusAlgHom F K)
    map_add' := fun a b => by simpa [e] using map_add (FiniteField.frobeniusAlgHom F K) a b
    commutes' := fun a => by
      show algebraMap F K a ^ q = algebraMap F K a
      rw [← map_pow, ← e, FiniteField.pow_card] }

@[simp] lemma φ_apply (hF : Nat.card F = q) (x : K) : φ (F := F) hF x = x ^ q := rfl

lemma pow_injective (hF : Nat.card F = q) (i : ℕ) : Function.Injective fun x : K => x ^ q ^ i := by
  induction i with
  | zero => intro a b h; simpa using h
  | succ i ih =>
    intro a b h
    apply ih
    apply (φ (F := F) (K := K) hF).injective
    simpa [φ_apply, ← pow_mul, ← pow_succ] using h

/-- `φⁿ = id`. -/
lemma full_return [Finite K] (hK : Nat.card K = q ^ n) (x : K) : x ^ q ^ n = x := by
  let _ := Fintype.ofFinite K
  rw [← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]

lemma n_pos [Finite K] (hK : Nat.card K = q ^ n) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := Finite.one_lt_card (α := K); simp [hK] at this
  · exact h

lemma exists_period [Finite K] (hK : Nat.card K = q ^ n) (x : K) : ∃ d, IsPeriod q x d := by
  classical
  have h : ∃ d, 1 ≤ d ∧ x ^ q ^ d = x := ⟨n, n_pos hK, full_return hK x⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

/-! ### Step 1 -/

lemma period_dvd {x : K} {d : ℕ} (hd : IsPeriod q x d) {m : ℕ} (hm : x ^ q ^ m = x) : d ∣ m := by
  have hr : x ^ q ^ (m % d) = x := by
    have := hm
    rwa [← Nat.div_add_mod m d, pow_step, return_mul hd.1.2] at this
  by_contra h
  have h0 : 1 ≤ m % d := Nat.pos_of_ne_zero fun e => h (Nat.dvd_of_mod_eq_zero e)
  exact absurd (hd.2 ⟨h0, hr⟩) (not_le.mpr (Nat.mod_lt _ hd.1.1))

lemma orbit_injOn (hF : Nat.card F = q) {x : K} {d : ℕ} (hd : IsPeriod q x d) :
    Set.InjOn (fun i : ℕ => x ^ q ^ i) (Set.Iio d) := by
  have key : ∀ i j, i < j → j < d → x ^ q ^ i ≠ x ^ q ^ j := by
    intro i j hij hj h
    have h' : x ^ q ^ (j - i) = x := by
      apply pow_injective (F := F) hF i
      show (x ^ q ^ (j - i)) ^ q ^ i = x ^ q ^ i
      rw [← pow_step, Nat.sub_add_cancel hij.le, h]
    have := hd.2 ⟨by omega, h'⟩
    omega
  intro i hi j hj h
  rcases lt_trichotomy i j with l | e | l
  · exact (key i j l hj h).elim
  · exact e
  · exact (key j i l hi h.symm).elim

/-- The orbit consists of its first `d` elements. -/
lemma orbit_eq {x : K} {d : ℕ} (hd : IsPeriod q x d) :
    orbit q x = (fun i : ℕ => x ^ q ^ i) '' Set.Iio d := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i % d, Nat.mod_lt _ hd.1.1, ?_⟩
    show x ^ q ^ (i % d) = x ^ q ^ i
    conv_rhs => rw [← Nat.div_add_mod i d, pow_step, return_mul hd.1.2]
  · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩

lemma orbit_card (hF : Nat.card F = q) {x : K} {d : ℕ} (hd : IsPeriod q x d) :
    (orbit q x).ncard = d := by
  rw [orbit_eq hd, (orbit_injOn (F := F) hF hd).ncard_image, ← Finset.coe_Iio,
    Set.ncard_coe_finset, Nat.card_Iio]

/-! ### Step 2 -/

/-- The factors change places in a cycle, so `P_x` does not change. -/
lemma map_orbitPoly (hF : Nat.card F = q) {x : K} {d : ℕ} (hd : x ^ q ^ d = x) :
    (orbitPoly q x d).map (φ (F := F) (K := K) hF : K →+* K) = orbitPoly q x d := by
  have h1 : (orbitPoly q x d).map (φ (F := F) (K := K) hF : K →+* K)
      = ∏ i ∈ range d, (X - C (x ^ q ^ (i + 1))) := by
    rw [orbitPoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, map_X, map_C, pow_succ, pow_mul]
    rfl
  have h2 := (Finset.prod_range_succ' (fun i => X - C (x ^ q ^ i)) d).symm.trans
    (Finset.prod_range_succ (fun i => X - C (x ^ q ^ i)) d)
  rw [hd, pow_zero, pow_one] at h2
  rw [h1, orbitPoly]
  exact mul_right_cancel₀ (X_sub_C_ne_zero x) h2

/-- The equation `c^q = c` has at most `q` solutions, and the elements of `F` are solutions. -/
lemma mem_base (hF : Nat.card F = q) {c : K} (hc : c ^ q = c) : c ∈ Set.range (algebraMap F K) := by
  classical
  let _ := Fintype.ofFinite F
  have hq : 1 < q := hF ▸ Finite.one_lt_card
  have h0 : (X ^ q - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero hq
  have sub : Finset.univ.image (algebraMap F K) ⊆ (X ^ q - X : K[X]).roots.toFinset := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots h0]
    have h : algebraMap F K a ^ q = algebraMap F K a := (φ (F := F) (K := K) hF).commutes a
    simp [h]
  have card : (Finset.univ.image (algebraMap F K)).card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hF]
  have le : (X ^ q - X : K[X]).roots.toFinset.card ≤ q :=
    (Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_X_pow_sub_X hq).le)
  have eq := Finset.eq_of_subset_of_card_le sub (le.trans card.ge)
  have : c ∈ (X ^ q - X : K[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots h0]; simp [hc]
  rw [← eq] at this
  obtain ⟨a, -, h⟩ := Finset.mem_image.mp this
  exact ⟨a, h⟩

lemma orbitPoly_monic (x : K) (d : ℕ) : (orbitPoly q x d).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- The coefficients of `P_x` lie in `F`. -/
lemma orbitPoly_lifts (hF : Nat.card F = q) {x : K} {d : ℕ} (hd : x ^ q ^ d = x) :
    ∃ P₀ : F[X], P₀.map (algebraMap F K) = orbitPoly q x d := by
  have : orbitPoly q x d ∈ lifts (algebraMap F K) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    apply mem_base hF
    have := congrArg (fun p : K[X] => p.coeff k) (map_orbitPoly (F := F) hF hd)
    rwa [Polynomial.coeff_map] at this
  simpa [mem_lifts] using this

/-! ### Step 3 -/

/-- All elements of the orbit are roots of `A`. -/
lemma root_orbit (hF : Nat.card F = q) {x : K} {A : F[X]} (hA : aeval x A = 0) (i : ℕ) :
    aeval (x ^ q ^ i) A = 0 := by
  induction i with
  | zero => simpa using hA
  | succ i ih =>
    have := congrArg (φ (F := F) (K := K) hF) ih
    rwa [← aeval_algHom_apply, map_zero, φ_apply, ← pow_mul, ← pow_succ] at this

lemma orbitPoly_dvd (hF : Nat.card F = q) {x : K} {d : ℕ} (hd : IsPeriod q x d) {A : F[X]}
    (hA : aeval x A = 0) : orbitPoly q x d ∣ A.map (algebraMap F K) := by
  refine Finset.prod_dvd_of_coprime ?_ fun i _ => ?_
  · intro i hi j hj hij
    refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr fun h => hij ?_).isUnit
    exact orbit_injOn (F := F) hF hd (by simpa using hi) (by simpa using hj) h
  · rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
    exact root_orbit hF hA i

lemma orbitPoly_root {x : K} {d : ℕ} (hd : IsPeriod q x d) : (orbitPoly q x d).eval x = 0 := by
  rw [orbitPoly, eval_prod]
  exact Finset.prod_eq_zero (mem_range.mpr hd.1.1) (by simp)

/-- `P_x` is the minimal polynomial of `x`. -/
lemma minpoly_eq (hF : Nat.card F = q) {x : K} {d : ℕ} (hd : IsPeriod q x d) :
    (minpoly F x).map (algebraMap F K) = orbitPoly q x d := by
  obtain ⟨P₀, h⟩ := orbitPoly_lifts (F := F) hF hd.1.2
  have m : P₀.Monic := by
    have := orbitPoly_monic (q := q) x d
    rwa [← h, monic_map_iff] at this
  have r : aeval x P₀ = 0 := by
    rw [← eval_map_algebraMap, h]; exact orbitPoly_root hd
  rw [← h, minpoly.unique' F x m r]
  intro A hA
  by_contra hne
  push Not at hne
  have dv : P₀ ∣ A := by
    rw [← map_dvd_map' (algebraMap F K), h]
    exact orbitPoly_dvd hF hd hne.2
  exact absurd (degree_le_of_dvd dv hne.1) (not_le.mpr hA)

lemma orbitPoly_natDegree (x : K) (d : ℕ) : (orbitPoly q x d).natDegree = d := by
  rw [orbitPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

lemma orbitPoly_roots {x : K} {d : ℕ} (hd : IsPeriod q x d) :
    {a : K | (orbitPoly q x d).eval a = 0} = orbit q x := by
  rw [orbit_eq hd]
  ext a
  rw [Set.mem_ofPred_eq, orbitPoly, eval_prod, Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_image, Set.mem_Iio, mem_range]
  exact exists_congr fun i => and_congr_right fun _ => eq_comm

/-! ### Step 4 -/

/-- A monic irreducible polynomial whose degree divides `n` divides `X^(q^n) - X`. -/
lemma dvd_of_degree (hF : Nat.card F = q) {P : F[X]} (irr : Irreducible P)
    (hn : P.natDegree ∣ n) : P ∣ X ^ q ^ n - X := by
  have := Fact.mk irr
  let pb := AdjoinRoot.powerBasis irr.ne_zero
  have : Module.Finite F (AdjoinRoot P) := pb.finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  have card : Nat.card (AdjoinRoot P) = q ^ P.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := F), hF, pb.finrank, AdjoinRoot.powerBasis_dim]
  have t : (AdjoinRoot.root P) ^ q ^ n = AdjoinRoot.root P := return_dvd (full_return card _) hn
  rw [← AdjoinRoot.mk_eq_zero]
  simp [t]

/-- Such a polynomial has a root in `K`. -/
lemma exists_root [Finite K] (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) {P : F[X]}
    (irr : Irreducible P) (hn : P.natDegree ∣ n) : ∃ x : K, aeval x P = 0 := by
  let _ := Fintype.ofFinite K
  have hc : Fintype.card K = q ^ n := by rw [← Nat.card_eq_fintype_card, hK]
  have h1 : 1 < q ^ n := hK ▸ Finite.one_lt_card
  have h0 : (X ^ q ^ n - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero h1
  have sp : (X ^ q ^ n - X : K[X]).Splits := by
    rw [splits_iff_card_roots, natDegree_X_pow_sub_X h1, ← hc,
      FiniteField.roots_X_pow_card_sub_X]
    rfl
  have dv : P.map (algebraMap F K) ∣ X ^ q ^ n - X := by
    simpa using Polynomial.map_dvd (algebraMap F K) (dvd_of_degree hF irr hn)
  obtain ⟨x, hx⟩ := (sp.of_dvd h0 dv).exists_eval_eq_zero (by
    rw [degree_map]; exact (degree_pos_of_irreducible irr).ne')
  exact ⟨x, by rwa [eval_map_algebraMap] at hx⟩

/-- `P = P_x` for each root `x` of `P`. -/
lemma eq_orbitPoly (hF : Nat.card F = q) {P : F[X]} (hP : P.Monic) (irr : Irreducible P) {x : K}
    {d : ℕ} (hd : IsPeriod q x d) (hx : aeval x P = 0) :
    P.map (algebraMap F K) = orbitPoly q x d := by
  have int : IsIntegral F x := ⟨P, hP, hx⟩
  have dv : minpoly F x ∣ P := by
    rw [← map_dvd_map' (algebraMap F K), minpoly_eq hF hd]
    exact orbitPoly_dvd hF hd hx
  rw [← minpoly_eq (F := F) hF hd]
  congr 1
  exact (eq_of_monic_of_associated (minpoly.monic int) hP
    ((minpoly.irreducible int).associated_of_dvd irr dv)).symm

/-- The roots in `K` of a polynomial over `F`. -/
def rootsIn (K : Type*) [Field K] [Algebra F K] (P : F[X]) : Set K := {a : K | aeval a P = 0}

lemma rootsIn_eq (hF : Nat.card F = q) {P : F[X]} (hP : P.Monic) (irr : Irreducible P) {x : K}
    {d : ℕ} (hd : IsPeriod q x d) (hx : aeval x P = 0) : rootsIn K P = orbit q x := by
  rw [← orbitPoly_roots hd, ← eq_orbitPoly hF hP irr hd hx]
  ext a; simp [rootsIn, eval_map_algebraMap]

/-- `fld.power.orbit-polynomial.proof`. The field `K` has `q^n` elements, `F` has `q` elements and is
embedded in `K`. The least number `d ≥ 1` with `x^(q^d) = x` exists, and (a), (b) and (c) hold. -/
theorem orbit_polynomial [Finite K] (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) :
    (∀ x : K, ∃ d, IsPeriod q x d) ∧
    (∀ (x : K) (d : ℕ), IsPeriod q x d →
      -- (a)
      (d ∣ n ∧ Set.InjOn (fun i : ℕ => x ^ q ^ i) (Set.Iio d)) ∧
      -- (b)
      (minpoly F x).map (algebraMap F K) = ∏ i ∈ range d, (X - C (x ^ q ^ i))) ∧
    -- (c)
    {S : Set K | ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n ∧ S = rootsIn K P} =
      {S : Set K | ∃ x : K, S = Set.range fun i : ℕ => x ^ q ^ i} ∧
    (∀ P Q : F[X], P.Monic → Irreducible P → P.natDegree ∣ n →
      Q.Monic → Irreducible Q → Q.natDegree ∣ n → rootsIn K P = rootsIn K Q → P = Q) ∧
    (∀ P : F[X], P.Monic → Irreducible P → P.natDegree ∣ n →
      (rootsIn K P).ncard = P.natDegree) := by
  refine ⟨exists_period hK, fun x d hd => ⟨⟨period_dvd hd (full_return hK x),
    orbit_injOn (F := F) hF hd⟩, minpoly_eq hF hd⟩, ?_, ?_, ?_⟩
  · ext S
    constructor
    · rintro ⟨P, hP, irr, hn, rfl⟩
      obtain ⟨x, hx⟩ := exists_root (K := K) hF hK irr hn
      obtain ⟨d, hd⟩ := exists_period hK x
      exact ⟨x, rootsIn_eq hF hP irr hd hx⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨d, hd⟩ := exists_period hK x
      have int : IsIntegral F x := .of_finite F x
      refine ⟨minpoly F x, minpoly.monic int, minpoly.irreducible int, ?_,
        (rootsIn_eq hF (minpoly.monic int) (minpoly.irreducible int) hd (minpoly.aeval F x)).symm⟩
      rw [← natDegree_map (algebraMap F K), minpoly_eq hF hd, orbitPoly_natDegree]
      exact period_dvd hd (full_return hK x)
  · intro P Q hP iP nP hQ iQ _ h
    obtain ⟨x, hx⟩ := exists_root (K := K) hF hK iP nP
    obtain ⟨d, hd⟩ := exists_period hK x
    have hx' : aeval x Q = 0 := by
      have : x ∈ rootsIn K P := hx
      rwa [h] at this
    exact map_injective _ (algebraMap F K).injective
      ((eq_orbitPoly hF hP iP hd hx).trans (eq_orbitPoly hF hQ iQ hd hx').symm)
  · intro P hP irr hn
    obtain ⟨x, hx⟩ := exists_root (K := K) hF hK irr hn
    obtain ⟨d, hd⟩ := exists_period hK x
    rw [rootsIn_eq hF hP irr hd hx, orbit_card (F := F) hF hd,
      ← natDegree_map (algebraMap F K), eq_orbitPoly hF hP irr hd hx, orbitPoly_natDegree]

end Arche.Lessons.Next.N3Finite.OrbitPolynomial
