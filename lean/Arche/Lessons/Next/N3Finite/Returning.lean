import Arche.Lessons.Next.N3Finite.OrbitPolynomial
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Which elements of a finite field return after `m` powers. -/

noncomputable section
namespace Arche.Lessons.Next.N3Finite.Returning

open Polynomial OrbitPolynomial

variable {F K : Type*} [Field F] [Finite F] [Field K] [Finite K] [Algebra F K] {q n : ℕ}

/-- `φ(x) = x^q` as a permutation of `K`. -/
def σ (hF : Nat.card F = q) : Equiv.Perm K :=
  Equiv.ofBijective (φ (F := F) (K := K) hF)
    (Finite.injective_iff_bijective.mp (φ (F := F) (K := K) hF).injective)

lemma σ_pow (hF : Nat.card F = q) (i : ℕ) (x : K) : (σ (F := F) hF ^ i) x = x ^ q ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ, pow_mul]
    rfl

/-- `φⁿ = id`. -/
lemma σ_pow_n (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) : σ (F := F) (K := K) hF ^ n = 1 := by
  ext x; rw [σ_pow, full_return hK, Equiv.Perm.one_apply]

/-! ### Step 1 -/

/-- `φ^m` and `φ^g` fix the same elements, by `g = um + vn`. -/
lemma same_fixed (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) (m : ℕ) (x : K) :
    x ^ q ^ m = x ↔ x ^ q ^ m.gcd n = x := by
  refine ⟨fun h => ?_, fun h => return_dvd h (Nat.gcd_dvd_left m n)⟩
  have e : σ (F := F) (K := K) hF ^ m.gcd n = (σ (F := F) (K := K) hF ^ m) ^ m.gcdA n := by
    rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast,
      zpow_natCast, σ_pow_n hF hK, one_zpow, mul_one]
  rw [← σ_pow (F := F) hF, e]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by rw [σ_pow, h]) _

/-! ### Step 2 -/

omit [Finite K] in
/-- `X^(q^g) - X` divides `X^(q^n) - X` if `g` divides `n`. -/
lemma poly_dvd (hq : 1 < q) {g : ℕ} (hg : g ∣ n) :
    (X ^ q ^ g - X : K[X]) ∣ X ^ q ^ n - X := by
  have hd : q ^ g - 1 ∣ q ^ n - 1 := by
    obtain ⟨k, rfl⟩ := hg
    simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (q ^ g) 1 k
  have h1 : (X ^ (q ^ g - 1) - 1 : K[X]) ∣ X ^ (q ^ n - 1) - 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, pow_mul]
    simpa using sub_dvd_pow_sub_pow (X ^ (q ^ g - 1) : K[X]) 1 k
  have e (i : ℕ) : (X ^ q ^ i - X : K[X]) = X * (X ^ (q ^ i - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  rw [e, e]
  exact mul_dvd_mul_left X h1

/-- The equation `x^(q^g) = x` has exactly `q^g` solutions. -/
lemma count (hq : 1 < q) (hK : Nat.card K = q ^ n) {g : ℕ} (hg : g ∣ n) :
    {x : K | x ^ q ^ g = x}.ncard = q ^ g := by
  classical
  let _ := Fintype.ofFinite K
  have hc : Fintype.card K = q ^ n := by rw [← Nat.card_eq_fintype_card, hK]
  have hn := n_pos hK
  have g0 : g ≠ 0 := fun h => by subst h; have := zero_dvd_iff.mp hg; omega
  have hn1 : 1 < q ^ n := one_lt_pow₀ hq (by omega)
  have hg1 : 1 < q ^ g := one_lt_pow₀ hq g0
  have n0 : (X ^ q ^ n - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero hn1
  have e0 : (X ^ q ^ g - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero hg1
  -- the second polynomial is the product of the different factors `X - a`
  have rn : (X ^ q ^ n - X : K[X]).roots = Finset.univ.val := by
    rw [← hc]; exact FiniteField.roots_X_pow_card_sub_X K
  have sp : (X ^ q ^ n - X : K[X]).Splits := by
    rw [splits_iff_card_roots, natDegree_X_pow_sub_X hn1, rn, ← hc]; rfl
  -- its divisor is a product of `q^g` of them
  have dv := poly_dvd (K := K) hq hg
  have nd : (X ^ q ^ g - X : K[X]).roots.Nodup :=
    Multiset.nodup_of_le (rn ▸ roots.le_of_dvd n0 dv) Finset.univ.nodup
  have c := splits_iff_card_roots.mp (sp.of_dvd n0 dv)
  rw [natDegree_X_pow_sub_X hg1] at c
  have s : {x : K | x ^ q ^ g = x} = ((X ^ q ^ g - X : K[X]).roots.toFinset : Set K) := by
    ext x; simp [mem_roots e0, sub_eq_zero]
  rw [s, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup nd, c]

/-! ### Step 3 -/

/-- The elements that `φ^g` fixes form a subfield. -/
def fixed (K : Type*) [Field K] [Algebra F K] (hF : Nat.card F = q) (g : ℕ) : Subfield K :=
  ((φ (F := F) (K := K) hF ^ g : K →ₐ[F] K) : K →+* K).eqLocusField (RingHom.id K)

omit [Finite K] in
lemma φ_pow (hF : Nat.card F = q) (i : ℕ) (x : K) :
    (φ (F := F) (K := K) hF ^ i) x = x ^ q ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', AlgHom.mul_apply, ih, φ_apply, ← pow_mul, ← pow_succ]

omit [Finite K] in
lemma fixed_coe (hF : Nat.card F = q) (g : ℕ) :
    (fixed K hF g : Set K) = {x : K | x ^ q ^ g = x} := by
  ext x
  show (φ (F := F) (K := K) hF ^ g) x = x ↔ _
  rw [φ_pow]; rfl

/-! ### Step 4 -/

/-- The number of solutions of `x^(q^m-1) = 1` in the cyclic group `Kˣ`, counted in two ways. -/
lemma gcd_formula (hq : 1 < q) (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) (m : ℕ) :
    (q ^ m - 1).gcd (q ^ n - 1) = q ^ m.gcd n - 1 := by
  have cyc := IsCyclic.card_powMonoidHom_ker (G := Kˣ) (q ^ m - 1)
  rw [Nat.card_units, hK] at cyc
  rw [Nat.gcd_comm, ← cyc]
  have im : (fun u : Kˣ => (u : K)) '' ((powMonoidHom (q ^ m - 1) : Kˣ →* Kˣ).ker : Set Kˣ) =
      {x : K | x ^ q ^ m.gcd n = x} \ {0} := by
    ext x
    have key (y : K) (hy : y ≠ 0) : y ^ (q ^ m - 1) = 1 ↔ y ^ q ^ m = y := by
      rw [← Nat.sub_add_cancel (Nat.one_le_pow m q (by omega)), pow_succ, Nat.add_sub_cancel]
      exact (mul_eq_right₀ hy).symm
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(same_fixed hF hK m _).mp ((key _ u.ne_zero).mp ?_), u.ne_zero⟩
      simpa using congrArg (Units.val) (MonoidHom.mem_ker.mp hu)
    · rintro ⟨hx, h0⟩
      refine ⟨Units.mk0 x h0, MonoidHom.mem_ker.mpr (Units.ext ?_), rfl⟩
      show x ^ (q ^ m - 1) = 1
      exact (key x h0).mpr ((same_fixed hF hK m x).mpr hx)
  have c := congrArg Set.ncard im
  rw [Set.ncard_image_of_injective _ Units.val_injective,
    Set.ncard_sdiff_singleton_of_mem (by simp [show q ≠ 0 by omega]),
    count hq hK (Nat.gcd_dvd_right m n)] at c
  rw [← c]; rfl

/-- `fld.power.returning.proof`. The field `K` has `q^n` elements, `F` has `q` elements and is
embedded in `K`, and `g` is the greatest common divisor of `m ≥ 1` and `n`. -/
theorem returning (hF : Nat.card F = q) (hK : Nat.card K = q ^ n) {m : ℕ} (_hm : 1 ≤ m) :
    {x : K | x ^ q ^ m = x} = {x : K | x ^ q ^ m.gcd n = x} ∧
    (∃ S : Subfield K, (S : Set K) = {x : K | x ^ q ^ m = x} ∧ Nat.card S = q ^ m.gcd n) ∧
    (q ^ m - 1).gcd (q ^ n - 1) = q ^ m.gcd n - 1 := by
  have hq : 1 < q := hF ▸ Finite.one_lt_card
  have h : {x : K | x ^ q ^ m = x} = {x : K | x ^ q ^ m.gcd n = x} :=
    Set.ext fun x => same_fixed hF hK m x
  refine ⟨h, ⟨fixed K hF (m.gcd n), ?_, ?_⟩, gcd_formula hq hF hK m⟩
  · rw [h, fixed_coe]
  · rw [← count hq hK (Nat.gcd_dvd_right m n), ← fixed_coe hF]; rfl

end Arche.Lessons.Next.N3Finite.Returning
