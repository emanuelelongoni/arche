import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Arche.Lessons.Hypergeometric.SharedB

namespace Arche.Lessons.Hypergeometric.DixonConstantTerm
open Finset SharedB

noncomputable section

/-- Sums of products of integral powers of `x, y, z`: the exponents are triples of integers. -/
abbrev Laurent := AddMonoidAlgebra ℚ (ℤ × ℤ × ℤ)

/-- The product of powers with the exponents `v`. -/
def mono (v : ℤ × ℤ × ℤ) : Laurent := AddMonoidAlgebra.single v 1

def ex : ℤ × ℤ × ℤ := (1, 0, 0)
def ey : ℤ × ℤ × ℤ := (0, 1, 0)
def ez : ℤ × ℤ × ℤ := (0, 0, 1)

/-- Good's product; for example `mono (ex-ey)` is `x/y`. -/
def Phi (a b c : ℕ) : Laurent :=
  (1 - mono (ex-ey))^a * (1 - mono (ex-ez))^a * (1 - mono (ey-ez))^b * (1 - mono (ey-ex))^b *
    (1 - mono (ez-ex))^c * (1 - mono (ez-ey))^c

/-- The constant term. -/
def constant : Laurent →+ ℚ where
  toFun p := p.coeff 0
  map_zero' := by simp
  map_add' p q := by simp

private lemma constant_single (v : ℤ × ℤ × ℤ) (r : ℚ) :
    constant (AddMonoidAlgebra.single v r) = if v = 0 then r else 0 := by
  simp [constant, Finsupp.single_apply, eq_comm]

private lemma mono_add (v w : ℤ × ℤ × ℤ) : mono v * mono w = mono (v+w) := by
  simp [mono, AddMonoidAlgebra.single_mul_single]

private lemma mono_zero : mono 0 = 1 := rfl

/-- Step 1, the expansion of `(1-t)^a (1-t⁻¹)^b = (-1)^b t^{-b} (1-t)^{a+b}`. The bounds may
be any sufficiently large ones, because the other binomial coefficients are 0. -/
private lemma power (a b N : ℕ) (h : a+b ≤ N) (v : ℤ × ℤ × ℤ) :
    (1 - mono v)^a * (1 - mono (-v))^b =
      ∑ k ∈ Icc (-(N:ℤ)) N, AddMonoidAlgebra.single (k • v) ((-1)^k * B (a+b) (b+k)) := by
  let f : ℤ → Laurent := fun k => AddMonoidAlgebra.single (k • v) ((-1)^k * B (a+b) (b+k))
  have inv : mono (-v) * mono v = 1 := by rw [mono_add, neg_add_cancel, mono_zero]
  have one : 1 - mono (-v) = - mono (-v) * (1 - mono v) := by linear_combination -inv
  have collect : (1 - mono v)^a * (1 - mono (-v))^b = (- mono (-v))^b * (1 - mono v)^(a+b) := by
    rw [one, mul_pow, pow_add]; ring
  have neg (w : ℤ × ℤ × ℤ) (j : ℕ) :
      (- mono w)^j = AddMonoidAlgebra.single (j • w) ((-1:ℚ)^j) := by
    rw [mono, ← AddMonoidAlgebra.single_neg, AddMonoidAlgebra.single_pow]
  have binomial : (1 - mono v)^(a+b) = ∑ j ∈ range (a+b+1),
      AddMonoidAlgebra.single (j • v) ((-1:ℚ)^j * (a+b).choose j) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply sum_congr rfl
    intro j _
    rw [neg, one_pow, mul_one, ← nsmul_eq_mul', AddMonoidAlgebra.smul_single]
    congr 1
    rw [nsmul_eq_mul, mul_comm]
  have shift : (- mono (-v))^b * (1 - mono v)^(a+b) = ∑ j ∈ range (a+b+1), f ((j:ℤ)-b) := by
    rw [binomial, mul_sum]
    apply sum_congr rfl
    intro j _
    have sign : (-1:ℚ)^((j:ℤ)-b) = (-1)^b * (-1)^j := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow]
      norm_num [mul_comm]
    simp only [f]
    rw [neg, AddMonoidAlgebra.single_mul_single, sign, add_sub_cancel, B_natCast, mul_assoc]
    congr 1
    rw [sub_smul, natCast_zsmul, natCast_zsmul, smul_neg]
    abel
  rw [collect, shift, ← sum_image (f := f) (g := fun j : ℕ => (j:ℤ)-b)
    (fun i _ j _ e => by simpa using e)]
  apply sum_subset
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    have := mem_range.mp hj
    rw [mem_Icc]; omega
  · intro k _ hk
    have : (b:ℤ)+k < 0 ∨ (a+b:ℕ) < (b:ℤ)+k := by
      by_contra h
      push Not at h
      apply hk
      refine mem_image.mpr ⟨((b:ℤ)+k).toNat, mem_range.mpr (by omega), by omega⟩
    simp only [f]
    rcases this with h | h
    · simp [B_neg h]
    · simp [B_large h]

/-- Step 1. The product of the three powers is constant only for `k = l = m`. -/
private lemma balanced (k l m : ℤ) :
    k • (ex-ey) + l • (ey-ez) + m • (ez-ex) = 0 ↔ l = k ∧ m = k := by
  simp only [ex, ey, ez, Prod.ext_iff, Prod.smul_mk, Prod.mk_sub_mk,
    Prod.mk_add_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
  omega

/-- Step 1, before `k` is replaced by `-k`. -/
private lemma raw (a b c : ℕ) :
    constant (Phi a b c) = ∑ᶠ k : ℤ,
      (-1:ℚ)^k * B (a+b) (b+k) * B (b+c) (c+k) * B (c+a) (a+k) := by
  let N := a+b+c
  let I := Icc (-(N:ℤ)) N
  have group : Phi a b c = ((1 - mono (ex-ey))^a * (1 - mono (-(ex-ey)))^b) *
      ((1 - mono (ey-ez))^b * (1 - mono (-(ey-ez)))^c) *
      ((1 - mono (ez-ex))^c * (1 - mono (-(ez-ex)))^a) := by
    simp only [Phi, neg_sub]; ring
  rw [group, power a b N (by omega), power b c N (by omega), power c a N (by omega),
    sum_mul_sum, sum_mul, map_sum]
  rw [finsum_eq_sum_of_support_subset (s := I)]
  · apply sum_congr rfl
    intro k hk
    rw [sum_mul, map_sum, sum_eq_single_of_mem k hk]
    · rw [mul_sum, map_sum, sum_eq_single_of_mem k hk]
      · rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          constant_single, ite_eq_left ((balanced k k k).mpr ⟨rfl, rfl⟩)]
        have : ((-1:ℚ)^k)^2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp
        linear_combination ((-1:ℚ)^k * B (a+b) (b+k) * B (b+c) (c+k) * B (c+a) (a+k)) * this
      · intro m _ hm
        rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          constant_single, ite_eq_right fun e => hm ((balanced k k m).mp e).2]
    · intro l _ hl
      rw [mul_sum, map_sum]
      apply sum_eq_zero
      intro m _
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        constant_single, ite_eq_right fun e => hl ((balanced k l m).mp e).1]
  · intro k hk
    by_contra hk'
    apply hk
    have : (b:ℤ)+k < 0 ∨ (a+b:ℕ) < (b:ℤ)+k := by
      simp only [I, N, coe_Icc, Set.mem_Icc] at hk'; omega
    rcases this with h | h
    · simp [B_neg h]
    · simp [B_large h]

/-- Step 1. The constant term is the sum in the theorem. -/
private lemma isSum (a b c : ℕ) :
    constant (Phi a b c) = ∑ᶠ k : ℤ,
      (-1:ℚ)^k * B (a+b) (a+k) * B (b+c) (b+k) * B (c+a) (c+k) := by
  rw [raw, ← finsum_comp_equiv (Equiv.neg ℤ)]
  apply finsum_congr
  intro k
  rw [Equiv.neg_apply, B_symm (a+b) (l := a+k) (by push_cast; ring),
    B_symm (b+c) (l := b+k) (by push_cast; ring), B_symm (c+a) (l := c+k) (by push_cast; ring),
    zpow_neg, ← inv_zpow]
  norm_num

/-- Step 2, renaming the variables: `x, y, z` become `z, x, y`. -/
private def rename : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ × ℤ) where
  toFun v := (v.2.1, v.2.2, v.1)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma rename_injective : Function.Injective rename := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [rename, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
  simp [h]

/-- Step 2. The constant term does not change if the variables are renamed. -/
private lemma cyclic (a b c : ℕ) : constant (Phi a b c) = constant (Phi b c a) := by
  let σ := AddMonoidAlgebra.mapDomainRingHom ℚ rename
  have onMono (v : ℤ × ℤ × ℤ) : σ (mono v) = mono (rename v) := by simp [σ, mono]
  have same (p : Laurent) : constant (σ p) = constant p := by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | single v r =>
      have : σ (AddMonoidAlgebra.single v r) = AddMonoidAlgebra.single (rename v) r := by
        simp [σ]
      rw [this, constant_single, constant_single]
      simp only [map_eq_zero_iff rename rename_injective]
  have rx : rename ex = ez := rfl
  have ry : rename ey = ex := rfl
  have rz : rename ez = ey := rfl
  have moved : σ (Phi a b c) = Phi b c a := by
    simp only [Phi, map_mul, map_pow, map_sub, map_one, onMono, rx, ry, rz]
    ring
  rw [← same, moved]

/-- The multinomial number. -/
private def M (a b c : ℕ) : ℚ := (a+b+c).factorial / (a.factorial * b.factorial * c.factorial)

private lemma M_cyclic (a b c : ℕ) : M a b c = M b c a := by
  rw [M, M, show b+c+a = a+b+c by ring]; ring

/-- Step 2 for `c = 0`. In the sum only `k = 0` remains. -/
private lemma edge (a b : ℕ) : constant (Phi a b 0) = M a b 0 := by
  have b0 (n : ℕ) : B n 0 = 1 := by simpa using B_natCast n 0
  rw [raw, finsum_eq_single _ 0]
  · rw [M, zpow_zero, add_zero, add_zero, add_zero, B_natCast, Nat.cast_zero, b0, zero_add,
      add_zero, B_natCast, Nat.choose_self, Nat.cast_choose ℚ (Nat.le_add_left b a), Nat.add_sub_cancel]
    simp [mul_comm]
  · intro k hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [B_neg (k := (0:ℕ)+k) (by simpa using h)]; ring
    · rw [B_large (n := 0+a) (k := a+k) (by push_cast; omega), mul_zero]

/-- Step 3, the identity for three fractions in a field. -/
private lemma fractions {K : Type*} [Field K] {x y z : K} (h1 : x ≠ y) (h2 : y ≠ z)
    (h3 : z ≠ x) :
    1 = y*z/((y-x)*(z-x)) + z*x/((z-y)*(x-y)) + x*y/((x-z)*(y-z)) := by
  have := sub_ne_zero.mpr h1; have := sub_ne_zero.mpr h1.symm
  have := sub_ne_zero.mpr h2; have := sub_ne_zero.mpr h2.symm
  have := sub_ne_zero.mpr h3; have := sub_ne_zero.mpr h3.symm
  field_simp
  ring

/-- Step 3, the same identity multiplied out: if `A, B, C` are the denominators
`(1-x/y)(1-x/z)`, `(1-y/z)(1-y/x)`, `(1-z/x)(1-z/y)`, then `ABC = BC + CA + AB`. -/
private lemma multiplied :
    ((1 - mono (ex-ey)) * (1 - mono (ex-ez))) * ((1 - mono (ey-ez)) * (1 - mono (ey-ex))) *
      ((1 - mono (ez-ex)) * (1 - mono (ez-ey))) =
    ((1 - mono (ey-ez)) * (1 - mono (ey-ex))) * ((1 - mono (ez-ex)) * (1 - mono (ez-ey))) +
    ((1 - mono (ex-ey)) * (1 - mono (ex-ez))) * ((1 - mono (ez-ex)) * (1 - mono (ez-ey))) +
    ((1 - mono (ex-ey)) * (1 - mono (ex-ez))) * ((1 - mono (ey-ez)) * (1 - mono (ey-ex))) := by
  let x := mono ex
  let y := mono ey
  let z := mono ez
  have clear (u v : ℤ × ℤ × ℤ) : mono v * (1 - mono (u-v)) = mono v - mono u := by
    rw [mul_sub, mul_one, mono_add, add_sub_cancel]
  have unit : IsUnit (x*y*z) := by
    apply IsUnit.of_mul_eq_one (mono (-(ex+ey+ez)))
    simp only [x, y, z]
    rw [mono_add, mono_add, mono_add, add_neg_cancel, mono_zero]
  have A : y*z*((1 - mono (ex-ey)) * (1 - mono (ex-ez))) = (y-x)*(z-x) := by
    rw [← clear ex ey, ← clear ex ez]; ring
  have B : z*x*((1 - mono (ey-ez)) * (1 - mono (ey-ex))) = (z-y)*(x-y) := by
    rw [← clear ey ez, ← clear ey ex]; ring
  have C : x*y*((1 - mono (ez-ex)) * (1 - mono (ez-ey))) = (x-z)*(y-z) := by
    rw [← clear ez ex, ← clear ez ey]; ring
  generalize (1 - mono (ex-ey)) * (1 - mono (ex-ez)) = a at *
  generalize (1 - mono (ey-ez)) * (1 - mono (ey-ex)) = b at *
  generalize (1 - mono (ez-ex)) * (1 - mono (ez-ey)) = c at *
  apply (unit.pow 2).mul_left_cancel
  calc (x*y*z)^2 * (a*b*c) = (y*z*a)*(z*x*b)*(x*y*c) := by ring
    _ = y*z*((z*x*b)*(x*y*c)) + z*x*((y*z*a)*(x*y*c)) + x*y*((y*z*a)*(z*x*b)) := by
      rw [A, B, C]; ring
    _ = _ := by ring

/-- Step 3. The recurrence for the constant terms. -/
private lemma recurrence (a b c : ℕ) :
    constant (Phi (a+1) (b+1) (c+1)) = constant (Phi a (b+1) (c+1)) +
      constant (Phi (a+1) b (c+1)) + constant (Phi (a+1) (b+1) c) := by
  rw [← map_add, ← map_add]
  congr 1
  have h := multiplied
  simp only [Phi, pow_succ]
  linear_combination ((1 - mono (ex-ey))^a * (1 - mono (ex-ez))^a * (1 - mono (ey-ez))^b *
    (1 - mono (ey-ex))^b * (1 - mono (ez-ex))^c * (1 - mono (ez-ey))^c) * h

private lemma fact (k : ℕ) : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero

/-- Step 4, the recurrence of the multinomial numbers. -/
private lemma M_recurrence (a b c : ℕ) :
    M (a+1) (b+1) (c+1) = M a (b+1) (c+1) + M (a+1) b (c+1) + M (a+1) (b+1) c := by
  simp only [M]
  rw [show a+1+(b+1)+(c+1) = a+b+c+2+1 by ring, show a+(b+1)+(c+1) = a+b+c+2 by ring,
    show a+1+b+(c+1) = a+b+c+2 by ring, show a+1+(b+1)+c = a+b+c+2 by ring,
    Nat.factorial_succ (a+b+c+2), Nat.factorial_succ a, Nat.factorial_succ b, Nat.factorial_succ c]
  have := fact a; have := fact b; have := fact c
  push_cast
  field_simp
  ring

/-- Step 4. Induction on `a+b+c`. -/
private lemma identity (a b c : ℕ) : constant (Phi a b c) = M a b c := by
  induction hs : a+b+c using Nat.strong_induction_on generalizing a b c with
  | _ s ih =>
    subst hs
    rcases a with _ | a
    · rw [cyclic, M_cyclic, edge]
    rcases b with _ | b
    · rw [cyclic, cyclic, M_cyclic, M_cyclic, edge]
    rcases c with _ | c
    · exact edge _ _
    rw [recurrence, M_recurrence, ih _ (by omega) a (b+1) (c+1) rfl,
      ih _ (by omega) (a+1) b (c+1) rfl, ih _ (by omega) (a+1) (b+1) c rfl]

/-- comb.hypergeometric.dixon.proof-by-constant-terms. The identity with the sum over all
integers `k`, and the special case of the cubes. -/
theorem dixon (a b c n : ℕ) :
    (∑ᶠ k : ℤ, (-1:ℚ)^k * B (a+b) (a+k) * B (b+c) (b+k) * B (c+a) (c+k) =
      (a+b+c).factorial / (a.factorial * b.factorial * c.factorial)) ∧
    ∑ k ∈ Icc (-(n:ℤ)) n, (-1:ℚ)^k * ((2*n).choose (n+k).toNat : ℚ)^3 =
      (3*n).factorial / (n.factorial : ℚ)^3 := by
  have main (a b c : ℕ) := (isSum a b c).symm.trans (identity a b c)
  refine ⟨main a b c, ?_⟩
  rw [cubes main, M, show n+n+n = 3*n by ring]
  ring

end

end Arche.Lessons.Hypergeometric.DixonConstantTerm
