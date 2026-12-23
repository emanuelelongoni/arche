import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# A secret shared among several people

Certifies `nt.computation.secret.proof`.
-/

open Polynomial Finset
open scoped Classical

noncomputable section
namespace Arche.Lessons.Computation.Secret

variable {F : Type*} [Field F] {M k : ℕ}

/-- The polynomial `g = s + c₁ X + ⋯ + c_{k-1} X^{k-1}`; the entry `c i` is the coefficient of
`X ^ (i + 1)`. -/
def poly (s : F) (c : Fin (k - 1) → F) : F[X] :=
  C s + ∑ i, C (c i) * X ^ (i.val + 1)

/-- The share `b_i = g(a_i)` of the participant `i`. -/
def share (a : Fin M → F) (s : F) (c : Fin (k - 1) → F) (i : Fin M) : F :=
  (poly s c).eval (a i)

/-- The formula of part (a), applied to the values `v` of the participants in `I`. -/
def combine (a : Fin M → F) (I : Finset (Fin M)) (v : Fin M → F) : F :=
  ∑ i ∈ I, v i * ∏ j ∈ I.erase i, a j / (a j - a i)

lemma eval_poly (s : F) (c : Fin (k - 1) → F) (x : F) :
    (poly s c).eval x = s + ∑ i, c i * x ^ (i.val + 1) := by
  simp [poly, eval_finsetSum]

lemma eval_poly_zero (s : F) (c : Fin (k - 1) → F) : (poly s c).eval 0 = s := by
  simp [eval_poly]

lemma degree_poly (hk : 1 ≤ k) (s : F) (c : Fin (k - 1) → F) : (poly s c).degree < k := by
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact degree_C_le.trans_lt (by exact_mod_cast hk)
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 ?_)
    intro i _
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    have := i.isLt
    exact WithBot.coe_lt_coe.2 (show i.val + 1 < k by omega)

lemma coeff_poly_zero (s : F) (c : Fin (k - 1) → F) : (poly s c).coeff 0 = s := by
  rw [coeff_zero_eq_eval_zero, eval_poly_zero]

lemma coeff_poly_succ (s : F) (c : Fin (k - 1) → F) (i : Fin (k - 1)) :
    (poly s c).coeff (i.val + 1) = c i := by
  simp [poly, coeff_X_pow, Fin.val_inj]

/-- The polynomials of degree less than `k` correspond to their lists of coefficients. -/
lemma poly_bijective (hk : 1 ≤ k) :
    Function.Bijective fun x : F × (Fin (k - 1) → F) =>
      (⟨poly x.1 x.2, degree_poly hk x.1 x.2⟩ : {g : F[X] // g.degree < k}) := by
  constructor
  · rintro ⟨s, c⟩ ⟨s', c'⟩ h
    have h' : poly s c = poly s' c' := congrArg Subtype.val h
    refine Prod.ext ?_ (funext fun i => ?_)
    · simpa [coeff_poly_zero] using congrArg (fun g => g.coeff 0) h'
    · simpa only [coeff_poly_succ] using congrArg (fun g => g.coeff (i.val + 1)) h'
  · rintro ⟨g, hg⟩
    refine ⟨(g.coeff 0, fun i => g.coeff (i.val + 1)), Subtype.ext ?_⟩
    ext n
    rcases n with _ | n
    · exact coeff_poly_zero _ _
    · by_cases hn : n < k - 1
      · exact coeff_poly_succ _ (fun i : Fin (k - 1) => g.coeff (i.val + 1)) ⟨n, hn⟩
      · have hkn : (k : WithBot ℕ) ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
          exact_mod_cast (show k ≤ n + 1 by omega)
        rw [coeff_eq_zero_of_degree_lt (hg.trans_le hkn),
          coeff_eq_zero_of_degree_lt ((degree_poly hk _ _).trans_le hkn)]

/-- Step 1 for any polynomial `g` that is zero or has degree less than the number of points:
interpolation, evaluated at `0`. -/
lemma value_at_zero {a : Fin M → F} (ha : Function.Injective a) (I : Finset (Fin M)) (g : F[X])
    (hg : g.degree < I.card) : g.eval 0 = combine a I fun i => g.eval (a i) := by
  -- the interpolation formula for `g`
  have h := Lagrange.eq_interpolate (s := I) (v := a) ha.injOn hg
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_C, Lagrange.basis, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij : a j ≠ a i := ha.ne (Finset.mem_erase.1 hj).1
  have h1 : a i - a j ≠ 0 := sub_ne_zero.2 hij.symm
  have h2 : a j - a i ≠ 0 := sub_ne_zero.2 hij
  -- `-a_j / (a_i - a_j) = a_j / (a_j - a_i)`
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  field_simp
  ring

/-- Step 1: the secret from `k` shares. -/
lemma secret_from_shares (hk : 1 ≤ k) {a : Fin M → F} (ha : Function.Injective a)
    (s : F) (c : Fin (k - 1) → F) (I : Finset (Fin M)) (hI : I.card = k) :
    s = combine a I (share a s c) := by
  have h := value_at_zero ha I (poly s c) (hI ▸ degree_poly hk s c)
  rwa [eval_poly_zero] at h

/-- Linear systems with one matrix: if every right side has a solution, all right sides have
equally many. -/
lemma equal_fibres {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    Fintype.card H * #{x | f x = y} = Fintype.card G := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (by simp)
  rw [Finset.sum_congr rfl fun z _ =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y), Finset.sum_const] at h
  simpa [Finset.card_univ] using h.symm

/-- The values at `0` and at the points of `J`, as an additive map of the `k` coefficients. -/
def values (a : Fin M → F) (J : Finset (Fin M)) :
    F × (Fin (k - 1) → F) →+ F × (J → F) where
  toFun x := ((poly x.1 x.2).eval 0, fun j => (poly x.1 x.2).eval (a j))
  map_zero' := by ext <;> simp [eval_poly]
  map_add' x y := by
    ext <;> simp [eval_poly, add_mul, Finset.sum_add_distrib]; ring

variable [Fintype F]

/-- Step 2: exactly `q ^ (k - 1 - w)` polynomials of degree less than `k` have a given value at
`0` and given values at the points of `J`. -/
lemma count_polys (hk : 1 ≤ k) {a : Fin M → F} (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (J : Finset (Fin M)) (hJ : J.card ≤ k - 1) (y : F) (v : J → F) :
    #{x : F × (Fin (k - 1) → F) | (poly x.1 x.2).eval 0 = y ∧
      ∀ j : J, (poly x.1 x.2).eval (a j) = v j} = Fintype.card F ^ (k - 1 - J.card) := by
  -- by interpolation at the `w + 1` different points `0` and `a_j` there is always one
  have hsurj : Function.Surjective (values (k := k) a J) := by
    rintro ⟨y, v⟩
    let pt : Option J → F := fun o => o.elim 0 fun j => a j
    let val : Option J → F := fun o => o.elim y v
    have hpt : Function.Injective pt := by
      rintro (_ | i) (_ | j) h
      · rfl
      · exact absurd h.symm (ha0 j)
      · exact absurd h (ha0 i)
      · exact congrArg some (Subtype.ext (ha h))
    let g := Lagrange.interpolate univ pt val
    have hg : g.degree < k := by
      refine (Lagrange.degree_interpolate_lt val hpt.injOn).trans_le ?_
      have : (univ : Finset (Option J)).card ≤ k := by
        rw [Finset.card_univ, Fintype.card_option, Fintype.card_coe]
        omega
      exact_mod_cast this
    have hval (o : Option J) : g.eval (pt o) = val o :=
      Lagrange.eval_interpolate_at_node val hpt.injOn (mem_univ o)
    obtain ⟨x, hx⟩ := (poly_bijective hk).2 ⟨g, hg⟩
    have hx' : poly x.1 x.2 = g := congrArg Subtype.val hx
    refine ⟨x, Prod.ext ?_ (funext fun j => ?_)⟩
    · change (poly x.1 x.2).eval 0 = y
      rw [hx']
      exact hval none
    · change (poly x.1 x.2).eval (a j) = v j
      rw [hx']
      exact hval (some j)
  -- the `q ^ k` polynomials are divided equally among the `q ^ (w + 1)` right sides
  have h := equal_fibres (values (k := k) a J) hsurj (y, v)
  have hset : ({x | values (k := k) a J x = (y, v)} : Finset (F × (Fin (k - 1) → F))) =
      ({x | (poly x.1 x.2).eval 0 = y ∧ ∀ j : J, (poly x.1 x.2).eval (a j) = v j} : Finset _) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact Prod.ext_iff.trans (and_congr Iff.rfl funext_iff)
  rw [hset] at h
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h
  have hq : 0 < Fintype.card F := Fintype.card_pos
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq (pow_pos hq J.card)) (h.trans ?_)
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hJ]

/-- Step 3: the probability of a list of shares, as a count of the equally likely lists of
coefficients. -/
lemma probability (hk : 1 ≤ k) {a : Fin M → F} (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (J : Finset (Fin M)) (hJ : J.card ≤ k - 1) (s : F) (v : J → F) :
    (#{c : Fin (k - 1) → F | ∀ j : J, share a s c j = v j} : ℚ) / (Fintype.card F : ℚ) ^ (k - 1) =
      1 / (Fintype.card F : ℚ) ^ J.card := by
  -- the choices of `c` are the polynomials with the value `s` at `0`
  have h : #{c : Fin (k - 1) → F | ∀ j : J, share a s c j = v j} =
      Fintype.card F ^ (k - 1 - J.card) := by
    rw [← count_polys hk ha ha0 J hJ s v]
    refine Finset.card_bij (fun c _ => (s, c)) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      exact ⟨eval_poly_zero s c, hc⟩
    · intro c _ c' _ h
      exact congrArg Prod.snd h
    · rintro ⟨s', c⟩ hc
      simp only [mem_filter, mem_univ, true_and, eval_poly_zero] at hc
      obtain ⟨rfl, hc⟩ := hc
      exact ⟨c, by simpa [share] using hc, rfl⟩
  have hq : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h, Nat.cast_pow, div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq), one_mul, ← pow_add,
    Nat.sub_add_cancel hJ]

/-- `nt.computation.secret.proof`. Part (a): `k` shares give the secret. Part (b): for at most
`k - 1` participants every list of shares has the probability `q ^ (-w)`, for every secret. -/
theorem secret (hk : 1 ≤ k) (a : Fin M → F) (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) :
    (∀ (s : F) (c : Fin (k - 1) → F) (I : Finset (Fin M)), I.card = k →
      s = ∑ i ∈ I, share a s c i * ∏ j ∈ I.erase i, a j / (a j - a i)) ∧
    (∀ J : Finset (Fin M), J.card ≤ k - 1 → ∀ (s : F) (v : J → F),
      (#{c : Fin (k - 1) → F | ∀ j : J, share a s c j = v j} : ℚ) /
        (Fintype.card F : ℚ) ^ (k - 1) = 1 / (Fintype.card F : ℚ) ^ J.card) :=
  ⟨fun s c I hI => secret_from_shares hk ha s c I hI,
    fun J hJ s v => probability hk ha ha0 J hJ s v⟩

omit [Fintype F] in
/-- The case `k = 1` of the statement: every share is the secret. -/
theorem one_share (a : Fin M → F) (s : F) (c : Fin (1 - 1) → F) (i : Fin M) :
    share a s c i = s := by
  simp [share, eval_poly]

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The example of the statement over `ℤ/7`: the shares `5` and `1` give the secret `2`, and
`2 + 3X` has these shares. -/
theorem example_seven :
    combine (![1, 2] : Fin 2 → ZMod 7) univ ![5, 1] = 2 ∧
      share (k := 2) (![1, 2] : Fin 2 → ZMod 7) 2 (fun _ => 3) = ![5, 1] := by
  have hs : share (k := 2) (![1, 2] : Fin 2 → ZMod 7) 2 (fun _ => 3) = ![5, 1] := by
    funext i
    fin_cases i <;> simp [share, eval_poly] <;> decide
  refine ⟨?_, hs⟩
  rw [← hs]
  exact (secret_from_shares (k := 2) (by norm_num) (by decide) _ _ univ (by simp)).symm

end Arche.Lessons.Computation.Secret
