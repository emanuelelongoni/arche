import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Arche.Lessons.Next.N1Near.Squarefree

/-!
# When maps to the ring reach one

Certificate for `mod.scalars.eg-reaching-one`.  A matrix `B` acts on a column `m` by `B • m = B m`
(Mathlib's module of columns).  Rows and columns are numbered from `0`, so `E 0 1` is `E₁₂`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.ReachingOne

open Matrix

noncomputable section

/-! ### All matrices -/

section Field

variable {K : Type*} [Field K]

/-- The ring of the matrices with two rows and two columns. -/
abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- The columns `K²`. -/
abbrev Col (K : Type*) := Fin 2 → K

/-- The matrix unit with `1` in row `i` and column `j`. -/
abbrev E (K : Type*) [Field K] (i j : Fin 2) : Mat K := Matrix.single i j 1

/-- The column with `1` in row `j`. -/
abbrev e (K : Type*) [Field K] (j : Fin 2) : Col K := Pi.single j 1

theorem unit_smul (i j : Fin 2) : E K i j • e K j = e K i := by
  rw [smul_eq_mulVec]
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Matrix.mulVec, dotProduct, Matrix.single]

/-- Any two columns that are not `0` are carried to each other by matrices. -/
theorem carry (x y : Col K) (hx : x ≠ 0) : ∃ B : Mat K, B • x = y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  refine ⟨Matrix.of fun i k => if k = j then y i * (x j)⁻¹ else 0, ?_⟩
  ext i
  rw [smul_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [mul_assoc, inv_mul_cancel₀ hj, mul_one]

theorem e_ne_zero (j : Fin 2) : e K j ≠ 0 := by
  intro h
  simpa using congrFun h j

/-- `u(e₁) = E₁₁ u(e₁)` has only its first row different from `0`. -/
theorem first_row (u : Col K →ₗ[Mat K] Mat K) (j : Fin 2) : u (e K 0) 1 j = 0 := by
  have h : u (e K 0) = E K 0 0 * u (e K 0) := by
    rw [← smul_eq_mul, ← map_smul, unit_smul]
  rw [h]
  simp [Matrix.mul_apply, Matrix.single]

/-- A matrix with only its first row different from `0` has a rank of at most `1`. -/
theorem rank_first (B : Mat K) (h : ∀ j, B 1 j = 0) : B.rank ≤ 1 := by
  have : B = vecMulVec (e K 0) (B 0) := by
    ext i j
    fin_cases i <;> simp [vecMulVec_apply, h]
  rw [this]
  exact rank_vecMulVec_le _ _

/-- Every value has a rank of at most `1`, as `u(B e₁) = B u(e₁)`. -/
theorem rank_value (u : Col K →ₗ[Mat K] Mat K) (m : Col K) : (u m).rank ≤ 1 := by
  obtain ⟨B, rfl⟩ := carry (e K 0) m (e_ne_zero 0)
  rw [map_smul, smul_eq_mul]
  exact (rank_mul_le_right _ _).trans (rank_first _ (first_row u))

theorem value_ne_one (u : Col K →ₗ[Mat K] Mat K) (m : Col K) : u m ≠ 1 := by
  intro h
  have := rank_value u m
  rw [h, rank_one, Fintype.card_fin] at this
  omega

/-- `u_j(m)` is the matrix with `m` as its column `j` and `0` elsewhere. -/
def column (j : Fin 2) : Col K →ₗ[Mat K] Mat K where
  toFun m := Matrix.of fun i k => if k = j then m i else 0
  map_add' m n := by
    ext i k
    by_cases h : k = j <;> simp [h]
  map_smul' B m := by
    ext i k
    by_cases h : k = j <;> simp [h, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem column_apply (j : Fin 2) (m : Col K) (i k : Fin 2) :
    column j m i k = if k = j then m i else 0 := rfl

theorem column_unit (j : Fin 2) : column j (e K j) = E K j j := by
  ext i k
  fin_cases j <;> fin_cases i <;> fin_cases k <;> simp [column_apply]

theorem units_sum : E K 0 0 + E K 1 1 = 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Matrix.single]

theorem columns_sum : column 0 (e K 0) + column 1 (e K 1) = (1 : Mat K) := by
  rw [column_unit, column_unit, units_sum]

/-! ### Upper triangular matrices -/

/-- The ring `A` of the upper triangular matrices. -/
def Upper (K : Type*) [Field K] : Subring (Mat K) where
  carrier := {B | B 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    change a 1 0 + b 1 0 = 0
    rw [ha, hb, add_zero]
  neg_mem' {a} ha := by
    change -a 1 0 = 0
    rw [ha, neg_zero]
  mul_mem' {a b} ha hb := by
    change (a * b) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]

theorem mem_upper {B : Mat K} : B ∈ Upper K ↔ ∃ a b d : K, B = !![a, b; 0, d] := by
  constructor
  · intro h
    refine ⟨B 0 0, B 0 1, B 1 1, ?_⟩
    rw [← show B 1 0 = 0 from h]
    exact Matrix.eta_fin_two B
  · rintro ⟨a, b, d, rfl⟩
    rfl

/-- `E₁₂` and `E₂₂` as elements of `A`. -/
def E12 : Upper K := ⟨E K 0 1, by change E K 0 1 1 0 = 0; simp⟩

def E22 : Upper K := ⟨E K 1 1, by change E K 1 1 1 0 = 0; simp⟩

theorem E12_smul : (E12 : Upper K) • e K 1 = e K 0 := unit_smul 0 1

theorem E22_smul : (E22 : Upper K) • e K 1 = e K 1 := unit_smul 1 1

/-- `u(e₂) = E₂₂ u(e₂)` is a multiple of `E₂₂`. -/
theorem upper_second (u : Col K →ₗ[Upper K] Upper K) :
    ∃ c : K, (u (e K 1) : Mat K) = c • E K 1 1 := by
  have h : (u (e K 1) : Mat K) = E K 1 1 * (u (e K 1) : Mat K) := by
    conv_lhs => rw [← E22_smul, map_smul]
    rfl
  have h0 : (u (e K 1) : Mat K) 1 0 = 0 := (u (e K 1)).2
  refine ⟨(u (e K 1) : Mat K) 1 1, ?_⟩
  ext i j
  rw [h]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, h0]

/-- `u(e₁) = E₁₂ u(e₂)` is a multiple of `E₁₂`. -/
theorem upper_first (u : Col K →ₗ[Upper K] Upper K) :
    ∃ c : K, (u (e K 0) : Mat K) = c • E K 0 1 := by
  have h : (u (e K 0) : Mat K) = E K 0 1 * (u (e K 1) : Mat K) := by
    rw [← E12_smul, map_smul]
    rfl
  obtain ⟨c, hc⟩ := upper_second u
  refine ⟨c, ?_⟩
  rw [h, hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single]

/-- Every column is `a e₁ + d e₂` with multiples by elements of `A`. -/
theorem split (m : Col K) : ∃ a d : Upper K, m = a • e K 0 + d • e K 1 := by
  refine ⟨⟨!![m 0, 0; 0, 0], rfl⟩, ⟨!![0, 0; 0, m 1], rfl⟩, ?_⟩
  change m = !![m 0, 0; 0, 0] *ᵥ e K 0 + !![0, 0; 0, m 1] *ᵥ e K 1
  ext i
  fin_cases i <;> simp

/-- The first column of every value is `0`. -/
theorem first_column (u : Col K →ₗ[Upper K] Upper K) (m : Col K) (i : Fin 2) :
    (u m : Mat K) i 0 = 0 := by
  obtain ⟨a, d, rfl⟩ := split m
  obtain ⟨c, hc⟩ := upper_first u
  obtain ⟨c', hc'⟩ := upper_second u
  have h : (u (a • e K 0 + d • e K 1) : Mat K) =
      a * (u (e K 0) : Mat K) + d * (u (e K 1) : Mat K) := by
    rw [map_add, map_smul, map_smul]
    rfl
  rw [h, hc, hc']
  simp [Matrix.mul_apply, Matrix.single]

/-- No sum of values is `1`. -/
theorem upper_no_one {n : ℕ} (u : Fin n → Col K →ₗ[Upper K] Upper K) (m : Fin n → Col K) :
    ∑ i, u i (m i) ≠ 1 := by
  intro h
  have h1 : (∑ i, (u i (m i) : Mat K)) = 1 := by
    have h0 := congrArg (Subring.subtype (Upper K)) h
    rw [map_sum, map_one] at h0
    exact h0
  have h2 := congrFun (congrFun h1 0) 0
  rw [Matrix.sum_apply, Finset.sum_eq_zero fun i _ => first_column (u i) (m i) 0] at h2
  simp at h2

/-! ### The linear maps `M → M` -/

/-- The multiples of the identity are linear over all matrices. -/
def scalar (c : K) : Col K →ₗ[Mat K] Col K where
  toFun m := c • m
  map_add' := smul_add c
  map_smul' B m := (mulVec_smul B c m).symm

/-- A linear map over `A` is a multiple of the identity: `f(e₂) = E₂₂ f(e₂)` is `c e₂`, and
`f(e₁) = E₁₂ f(e₂)` is `c e₁`. -/
theorem upper_endo (f : Col K →ₗ[Upper K] Col K) : ∃ c : K, ∀ m, f m = c • m := by
  have h2 : f (e K 1) = f (e K 1) 1 • e K 1 := by
    conv_lhs => rw [← E22_smul, map_smul]
    change E K 1 1 *ᵥ f (e K 1) = _
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.single]
  have h1 : f (e K 0) = f (e K 1) 1 • e K 0 := by
    conv_lhs => rw [← E12_smul, map_smul]
    change E K 0 1 *ᵥ f (e K 1) = _
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Matrix.single]
  generalize f (e K 1) 1 = c at h1 h2
  refine ⟨c, fun m => ?_⟩
  obtain ⟨a, d, rfl⟩ := split m
  rw [map_add, map_smul, map_smul, h1, h2, smul_add]
  exact congrArg₂ (· + ·) (mulVec_smul (a : Mat K) _ _) (mulVec_smul (d : Mat K) _ _)

/-- A map that is linear over all matrices is linear over `A`. -/
def restrict (f : Col K →ₗ[Mat K] Col K) : Col K →ₗ[Upper K] Col K where
  toFun := f
  map_add' := map_add f
  map_smul' B m := map_smul f (B : Mat K) m

theorem full_endo (f : Col K → Col K) :
    (∃ g : Col K →ₗ[Mat K] Col K, ⇑g = f) ↔ ∃ c : K, ∀ m, f m = c • m :=
  ⟨by rintro ⟨g, rfl⟩; exact upper_endo (restrict g),
    fun ⟨c, hc⟩ => ⟨scalar c, funext fun m => (hc m).symm⟩⟩

theorem upper_endo_iff (f : Col K → Col K) :
    (∃ g : Col K →ₗ[Upper K] Col K, ⇑g = f) ↔ ∃ c : K, ∀ m, f m = c • m :=
  ⟨by rintro ⟨g, rfl⟩; exact upper_endo g,
    fun ⟨c, hc⟩ => ⟨restrict (scalar c), funext fun m => (hc m).symm⟩⟩

/-- All matrices commute with the maps that are linear over `A`. -/
theorem all_commute (B : Mat K) (f : Col K →ₗ[Upper K] Col K) (m : Col K) :
    B • f m = f (B • m) := by
  obtain ⟨c, hc⟩ := upper_endo f
  rw [hc, hc]
  exact mulVec_smul B c m

/-- `E₂₁` acts as no element of `A` does. -/
theorem not_triangular : ¬ ∃ a : Upper K, ∀ m : Col K, E K 1 0 • m = a • m := by
  rintro ⟨a, h⟩
  have h1 := congrFun (h (e K 0)) 1
  rw [unit_smul] at h1
  have h2 : (a • e K 0 : Col K) 1 = (a : Mat K) 1 0 := by
    change ((a : Mat K) *ᵥ e K 0) 1 = _
    simp
  rw [h2, show (a : Mat K) 1 0 = 0 from a.2] at h1
  simp at h1

/-! ### Additivity matters -/

open Classical in
/-- `t(m) = m` for the multiples `m` of `e₁`, and `t(m) = 0` for all other `m`. -/
def spot (m : Col K) : Col K := if ∃ c : K, m = c • e K 0 then m else 0

theorem spot_mul (c : K) (m : Col K) : spot (c • m) = c • spot m := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_smul, spot, ite_eq_left ⟨0, (zero_smul _ _).symm⟩]
  · have h : (∃ d : K, c • m = d • e K 0) ↔ ∃ d : K, m = d • e K 0 :=
      ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * d, by rw [mul_smul, ← hd, inv_smul_smul₀ hc]⟩,
        fun ⟨d, hd⟩ => ⟨c * d, by rw [mul_smul, ← hd]⟩⟩
    by_cases hm : ∃ d : K, m = d • e K 0
    · rw [spot, spot, ite_eq_left hm, ite_eq_left (h.mpr hm)]
    · rw [spot, spot, ite_eq_right hm, ite_eq_right fun k => hm (h.mp k), smul_zero]

theorem spot_comm (f : Col K →ₗ[Mat K] Col K) (m : Col K) : spot (f m) = f (spot m) := by
  obtain ⟨c, hc⟩ := (full_endo f).mp ⟨f, rfl⟩
  rw [hc, hc, spot_mul]

/-- `t(e₁ + e₂) = 0`, but `t(e₁) + t(e₂) = e₁`. -/
theorem spot_not_additive : spot (e K 0 + e K 1) ≠ spot (e K 0) + spot (e K 1) := by
  have h2 : ¬ ∃ c : K, e K 1 = c • e K 0 := by
    rintro ⟨c, h⟩
    simpa using congrFun h 1
  have h3 : ¬ ∃ c : K, e K 0 + e K 1 = c • e K 0 := by
    rintro ⟨c, h⟩
    simpa using congrFun h 1
  rw [spot, spot, spot, ite_eq_right h3, ite_eq_right h2, ite_eq_left ⟨1, (one_smul _ _).symm⟩, add_zero]
  exact (e_ne_zero 0).symm

theorem spot_no_matrix : ¬ ∃ B : Mat K, ∀ m : Col K, spot m = B • m := by
  rintro ⟨B, h⟩
  exact spot_not_additive (K := K) (by rw [h, h, h, smul_add])

end Field

/-! ### Fractions with a squarefree denominator -/

open Arche.Lessons.Next.N1Near.Squarefree (Good M mem_M inv_mem good_one)

section Fractions

/-- `M` consists of the fractions whose denominator in lowest terms is not divisible by the square
of a prime number. -/
theorem lowest_terms (x : ℚ) : x ∈ M ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ x.den := by
  constructor
  · rintro ⟨a, b, hb, rfl⟩ p hp h
    have d : (((a : ℚ) / b).den : ℤ) ∣ b := by
      have := Rat.den_dvd a b
      rwa [Rat.divInt_eq_div, Int.cast_natCast] at this
    exact hb.2 p hp (h.trans (Int.natCast_dvd_natCast.mp d))
  · exact fun h => ⟨x.num, x.den, ⟨x.pos, h⟩, (Rat.num_div_den x).symm⟩

/-- If the prime number `p` does not divide `b`, then `(a/b)/p` is in `M`. -/
theorem div_mem {a : ℤ} {b p : ℕ} (hb : Good b) (hp : p.Prime) (h : ¬ p ∣ b) :
    ((a : ℚ) / b / p) ∈ M := by
  refine ⟨a, b * p, ⟨Nat.mul_pos hb.1 hp.pos, fun q hq hd => ?_⟩, by push_cast; rw [div_div]⟩
  by_cases e : q = p
  · subst e
    rw [sq] at hd
    exact h (Nat.dvd_of_mul_dvd_mul_right hp.pos hd)
  · have cop : Nat.Coprime (q ^ 2) p := ((Nat.coprime_primes hq hp).mpr e).pow_left 2
    exact hb.2 q hq (cop.dvd_of_dvd_mul_right hd)

/-- An additive map `M → ℤ` is `0`: its values are divisible by infinitely many prime numbers. -/
theorem to_int_zero (u : M →+ ℤ) (x : M) : u x = 0 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨a, b, hb, rfl⟩ := mem_M.mp hx
  have dvd : ∀ p : ℕ, p.Prime → ¬ p ∣ b → (p : ℤ) ∣ u ⟨_, hx⟩ := fun p hp h => by
    refine ⟨u ⟨(a : ℚ) / b / p, div_mem hb hp h⟩, ?_⟩
    rw [← nsmul_eq_mul, ← map_nsmul]
    congr 1
    apply Subtype.ext
    change (a : ℚ) / b = p • ((a : ℚ) / b / p)
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (b + (u ⟨_, hx⟩).natAbs + 1)
  refine Int.eq_zero_of_abs_lt_dvd (dvd p hp fun h => ?_) (by
    rw [← Int.natCast_natAbs]; omega)
  have := Nat.le_of_dvd hb.1 h
  omega

/-- The number `1` in `M`. -/
def one : M := ⟨1, 1, 1, good_one, by simp⟩

/-- An additive map `f : M → M` is multiplication by the number `c = f(1)`. -/
theorem eq_mul (f : M →+ M) (x : M) : (f x : ℚ) = f one * x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨a, b, hb, rfl⟩ := mem_M.mp hx
  have b0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hb.1)
  have h : b • (⟨(a : ℚ) / b, hx⟩ : M) = a • one := by
    apply Subtype.ext
    change b • ((a : ℚ) / b) = a • (1 : ℚ)
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_div_cancel₀ _ b0]
  have h2 := congrArg (fun y => (f y : ℚ)) h
  simp only [map_nsmul, map_zsmul] at h2
  change b • (f ⟨(a : ℚ) / b, hx⟩ : ℚ) = a • (f one : ℚ) at h2
  rw [nsmul_eq_mul, zsmul_eq_mul] at h2
  change (f ⟨(a : ℚ) / b, hx⟩ : ℚ) = f one * ((a : ℚ) / b)
  field_simp
  linear_combination h2

/-- If `p` divides the denominator of `c`, then `p²` divides the denominator of `c/p`. -/
theorem sq_dvd {c : ℚ} {p : ℕ} (hp : p.Prime) (h : p ∣ c.den) : p ^ 2 ∣ (c / p).den := by
  have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have cop : Nat.Coprime c.num.natAbs (c.den * p) :=
    Nat.Coprime.mul_right c.reduced
      ((Nat.Coprime.coprime_dvd_right h c.reduced))
  have e : c / p = (c.num : ℚ) / ((c.den * p : ℕ) : ℤ) := by
    conv_lhs => rw [← Rat.num_div_den c]
    push_cast
    rw [div_div]
  have d := Rat.den_div_eq_of_coprime (a := c.num) (b := ((c.den * p : ℕ) : ℤ))
    (by exact_mod_cast Nat.mul_pos c.pos hp.pos) (by rw [Int.natAbs_natCast]; exact cop)
  rw [← e] at d
  rw [Int.natCast_inj.mp d, sq]
  exact Nat.mul_dvd_mul h dvd_rfl

/-- `c = f(1)` is an integer. -/
theorem integer (f : M →+ M) : ∃ n : ℤ, (f one : ℚ) = n := by
  by_cases h : (f one : ℚ).den = 1
  · exact ⟨(f one : ℚ).num, (Rat.den_eq_one_iff _).mp h |>.symm⟩
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have v := eq_mul f ⟨1 / p, inv_mem hp⟩
    have hm := (lowest_terms _).mp (f ⟨1 / p, inv_mem hp⟩).2 p hp
    rw [v] at hm
    change ¬ p ^ 2 ∣ ((f one : ℚ) * (1 / p)).den at hm
    rw [mul_one_div] at hm
    exact absurd (sq_dvd hp hd) hm

/-- Every additive map of `M` is multiplication by an integer. -/
theorem all_integers (f : M →+ M) : ∃ n : ℤ, ∀ x, f x = n • x := by
  obtain ⟨n, hn⟩ := integer f
  refine ⟨n, fun x => Subtype.ext ?_⟩
  rw [eq_mul, hn]
  exact (zsmul_eq_mul (x : ℚ) n).symm

theorem integer_unique {n k : ℤ} (h : ∀ x : M, n • x = k • x) : n = k := by
  have := congrArg Subtype.val (h one)
  change n • (1 : ℚ) = k • (1 : ℚ) at this
  simpa using this

end Fractions

/-- **`mod.scalars.eg-reaching-one`.**
First part, for all matrices over a field `K` and the columns `K²`: matrices carry any column that
is not `0` to any other; for a linear `u : K² → R` only the first row of `u(e₁)` is not `0`, all
values have a rank of at most `1`, and none is `1`; but `u₁(e₁) + u₂(e₂) = E₁₁ + E₂₂ = 1`.  The
linear maps of `K²` are the multiples of the identity; `spot` commutes with them, is not additive,
and is not the action of a matrix.
Second part, for the triangular matrices `A`: `u(e₂)` and `u(e₁)` are multiples of `E₂₂` and `E₁₂`,
the first column of every value is `0`, no sum of values is `1`; the linear maps are the multiples
of the identity; all matrices commute with them, and `E₂₁` does not act as an element of `A`.
Third part, for the group `M` of the fractions whose denominator is not divisible by the square of
a prime number: additive maps `M → ℤ` are `0`, so no sum of values is `1`; every additive map
`f : M → M` is multiplication by `f(1)`, which is an integer.  So each additive map that commutes
with all of them is multiplication by exactly one integer. -/
theorem reaching_one (K : Type*) [Field K] :
    ((∀ x y : Col K, x ≠ 0 → y ≠ 0 → ∃ B : Mat K, B • x = y) ∧
      (∀ u : Col K →ₗ[Mat K] Mat K, (∀ j, u (e K 0) 1 j = 0) ∧
        ∀ m, (u m).rank ≤ 1 ∧ u m ≠ 1) ∧
      (∃ u : Fin 2 → Col K →ₗ[Mat K] Mat K,
        (∀ j m i k, u j m i k = if k = j then m i else 0) ∧
        u 0 (e K 0) + u 1 (e K 1) = E K 0 0 + E K 1 1 ∧ E K 0 0 + E K 1 1 = 1) ∧
      (∀ f : Col K → Col K,
        (∃ g : Col K →ₗ[Mat K] Col K, ⇑g = f) ↔ ∃ c : K, ∀ m, f m = c • m) ∧
      (∃ t : Col K → Col K, (∀ c : K, t (c • e K 0) = c • e K 0) ∧
        (∀ m, (¬ ∃ c : K, m = c • e K 0) → t m = 0) ∧
        (∀ (f : Col K →ₗ[Mat K] Col K) (m : Col K), t (f m) = f (t m)) ∧
        (¬ ∀ m n, t (m + n) = t m + t n) ∧ ¬ ∃ B : Mat K, ∀ m, t m = B • m)) ∧
    ((∀ B : Mat K, B ∈ Upper K ↔ ∃ a b d : K, B = !![a, b; 0, d]) ∧
      (∀ u : Col K →ₗ[Upper K] Upper K, (∃ c : K, (u (e K 1) : Mat K) = c • E K 1 1) ∧
        (∃ c : K, (u (e K 0) : Mat K) = c • E K 0 1) ∧ ∀ m i, (u m : Mat K) i 0 = 0) ∧
      (∀ (n : ℕ) (u : Fin n → Col K →ₗ[Upper K] Upper K) (m : Fin n → Col K),
        ∑ i, u i (m i) ≠ 1) ∧
      (∀ f : Col K → Col K,
        (∃ g : Col K →ₗ[Upper K] Col K, ⇑g = f) ↔ ∃ c : K, ∀ m, f m = c • m) ∧
      (∀ (B : Mat K) (f : Col K →ₗ[Upper K] Col K) (m : Col K), B • f m = f (B • m)) ∧
      ¬ ∃ a : Upper K, ∀ m : Col K, E K 1 0 • m = a • m) ∧
    ((∀ x : ℚ, x ∈ M ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ x.den) ∧
      (∀ (u : M →+ ℤ) (x : M), u x = 0) ∧
      (∀ (n : ℕ) (u : Fin n → M →+ ℤ) (m : Fin n → M), ∑ i, u i (m i) ≠ 1) ∧
      (∀ f : M →+ M, ∃ n : ℤ, (f one : ℚ) = n ∧ ∀ x, f x = n • x) ∧
      ∀ t : M →+ M, (∀ (f : M →+ M) (x : M), t (f x) = f (t x)) →
        ∃! n : ℤ, ∀ x, t x = n • x) := by
  refine ⟨⟨fun x y hx _ => carry x y hx,
      fun u => ⟨first_row u, fun m => ⟨rank_value u m, value_ne_one u m⟩⟩,
      ⟨column, column_apply, by rw [column_unit, column_unit], units_sum⟩, full_endo,
      ⟨spot, fun c => ite_eq_left ⟨c, rfl⟩, fun m hm => ite_eq_right hm, spot_comm,
        fun h => spot_not_additive (h _ _), spot_no_matrix⟩⟩,
    ⟨fun B => mem_upper, fun u => ⟨upper_second u, upper_first u, first_column u⟩,
      fun n u m => upper_no_one u m, upper_endo_iff, all_commute, not_triangular⟩,
    ⟨lowest_terms, to_int_zero, fun n u m => by simp [to_int_zero], fun f => ?_, fun t _ => ?_⟩⟩
  · obtain ⟨n, hn⟩ := integer f
    refine ⟨n, hn, fun x => Subtype.ext ?_⟩
    rw [eq_mul, hn]
    exact (zsmul_eq_mul (x : ℚ) n).symm
  · obtain ⟨n, hn⟩ := all_integers t
    exact ⟨n, hn, fun k hk => integer_unique fun x => by rw [← hk, hn]⟩

end

end Arche.Lessons.Next.N9Scalars.ReachingOne
