import Arche.Lessons.Reciprocity.Zolotarev

/-! `nt.mutual.shuffle`: the Jacobi symbol `(a/n)` is the sign of `x ↦ ax` on the classes modulo an
odd number `n`. -/

namespace Arche.Lessons.Next.N5Mutual.Shuffle

open Equiv Equiv.Perm Finset

/-- Multiplication by `a` on the classes modulo `N`, a permutation because `a` has an inverse. -/
noncomputable def mulBy (N : ℕ) (a : ℤ) (h : IsUnit (a : ZMod N)) : Perm (ZMod N) :=
  h.unit.mulLeft

lemma mulBy_apply (N : ℕ) (a : ℤ) (h : IsUnit (a : ZMod N)) (x : ZMod N) :
    mulBy N a h x = a * x := rfl

/-- Multiplication by `a`, followed by the translation by `c`. -/
noncomputable def affine (N : ℕ) (a : ℤ) (h : IsUnit (a : ZMod N)) (c : ZMod N) : Perm (ZMod N) :=
  Equiv.addLeft c * mulBy N a h

lemma affine_apply (N : ℕ) (a : ℤ) (h : IsUnit (a : ZMod N)) (c x : ZMod N) :
    affine N a h c x = c + a * x := rfl

/-- For odd `N` the translation by `1` is a cycle of odd length, so every translation is even. -/
lemma translation_even {N : ℕ} [NeZero N] (o : Odd N) (c : ZMod N) :
    sign (Equiv.addLeft c) = 1 := by
  have one : sign (Equiv.addLeft (1 : ZMod N)) = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    have e : (Equiv.addLeft (1 : ZMod (k + 1)) : Perm (ZMod (k + 1))) = finRotate (k + 1) := by
      apply Equiv.ext
      intro x
      exact (add_comm (1 : ZMod (k + 1)) x).trans (finRotate_apply (n := k + 1) x).symm
    have s := sign_finRotate (k + 1)
    rw [Nat.add_sub_cancel, Even.neg_one_pow (by
      have := Nat.odd_iff.mp o
      exact Nat.even_iff.mpr (by omega))] at s
    rw [← s]
    exact congrArg (fun σ : Perm (Fin (k + 1)) => sign σ) e
  have power (n : ℕ) : (Equiv.addLeft (n : ZMod N) : Perm (ZMod N)) = Equiv.addLeft 1 ^ n := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [pow_succ', ← ih]
      ext x
      simp only [Equiv.coe_addLeft, Perm.mul_apply, Nat.cast_succ]
      ring
  rw [← ZMod.natCast_zmod_val c, power, map_pow, one, one_pow]

lemma affine_sign {N : ℕ} [NeZero N] (o : Odd N) (a : ℤ) (h : IsUnit (a : ZMod N)) (c : ZMod N) :
    sign (affine N a h c) = sign (mulBy N a h) := by
  rw [affine, map_mul, translation_even o, one_mul]

lemma sign_pow_odd {k : ℕ} (o : Odd k) (s : ℤˣ) : s ^ k = s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact one_pow k
  · exact o.neg_one_pow

/-- The place `i + mt` in `{0, …, pm - 1}`, for a class `t` modulo `p` and a class `i` modulo `m`,
both read as remainders. Division with remainder makes this a bijection. -/
def place (p m : ℕ) [NeZero p] [NeZero m] : ZMod p × ZMod m ≃ Fin (p * m) :=
  ((ZMod.finEquiv p).symm.toEquiv.prodCongr (ZMod.finEquiv m).symm.toEquiv).trans finProdFinEquiv

lemma finEquiv_symm_val (n : ℕ) [NeZero n] (x : ZMod n) : ((ZMod.finEquiv n).symm x).val = x.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => rfl

lemma finEquiv_eq_cast (n : ℕ) [NeZero n] (i : Fin n) : ZMod.finEquiv n i = (i.val : ZMod n) := by
  apply ZMod.val_injective
  rw [ZMod.val_cast_of_lt i.isLt, ← finEquiv_symm_val, RingEquiv.symm_apply_apply]

lemma place_val (p m : ℕ) [NeZero p] [NeZero m] (x : ZMod p × ZMod m) :
    (place p m x).val = x.2.val + m * x.1.val := by
  change ((ZMod.finEquiv m).symm x.2).val + m * ((ZMod.finEquiv p).symm x.1).val = _
  rw [finEquiv_symm_val, finEquiv_symm_val]

/-- The class of `i + mt` modulo `pm`. -/
def classOf (p m : ℕ) [NeZero p] [NeZero m] : ZMod p × ZMod m ≃ ZMod (p * m) :=
  (place p m).trans (ZMod.finEquiv (p * m)).toEquiv

lemma classOf_apply (p m : ℕ) [NeZero p] [NeZero m] (x : ZMod p × ZMod m) :
    classOf p m x = (x.2.val : ZMod (p * m)) + m * x.1.val := by
  change ZMod.finEquiv (p * m) (place p m x) = _
  rw [finEquiv_eq_cast, place_val]
  push_cast
  rfl

/-- In `i + mt` only the class of `t` modulo `p` matters. -/
lemma only_class (p m : ℕ) [NeZero p] (z : ℤ) :
    (m : ZMod (p * m)) * ((z : ZMod p).val : ZMod (p * m)) = m * z := by
  have e : (((z : ZMod p).val : ℕ) : ℤ) = z % p := ZMod.val_intCast z
  have zero : (m : ZMod (p * m)) * p = 0 := by
    rw [← Nat.cast_mul, mul_comm, ZMod.natCast_self]
  have split : (z : ZMod (p * m)) = ((z % p : ℤ) : ZMod (p * m)) + p * ((z / p : ℤ) : ZMod (p * m)) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv z p]
    push_cast
    rfl
  rw [← Int.cast_natCast (R := ZMod (p * m)) (ZMod.val _), e, split, mul_add, ← mul_assoc, zero,
    zero_mul, add_zero]

/-- The carry `c_i` in `a i = i' + m c_i` with `0 ≤ i' < m`. -/
def carry (a : ℤ) (m : ℕ) (i : ZMod m) : ℤ := (a * i.val) / m

/-- Steps 1 and 4: multiplication by `a` modulo `pm` first moves inside the blocks,
`(i, t) ↦ (i, at + c_i)`, and then moves the blocks, `(i, t) ↦ (i', t)`. -/
lemma two_moves (p m : ℕ) [NeZero p] [NeZero m] (a : ℤ) (hp : IsUnit (a : ZMod p))
    (hm : IsUnit (a : ZMod m)) (x : ZMod p × ZMod m) :
    classOf p m ((prodCongrRight (fun _ : ZMod p => mulBy m a hm) *
      prodCongrLeft (fun i : ZMod m => affine p a hp (carry a m i)) : Perm _) x) =
      a * classOf p m x := by
  obtain ⟨t, i⟩ := x
  change classOf p m ((carry a m i : ZMod p) + a * t, a * i) = _
  rw [classOf_apply, classOf_apply]
  change (((a * i : ZMod m)).val : ZMod (p * m)) + m * (((carry a m i : ZMod p) + a * t).val) =
    a * ((i.val : ZMod (p * m)) + m * t.val)
  have t' : (carry a m i : ZMod p) + a * t = ((carry a m i + a * t.val : ℤ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have i' : (((a * i : ZMod m).val : ℕ) : ℤ) = (a * i.val) % m := by
    rw [← ZMod.val_intCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have division : ((a * i : ZMod m).val : ℤ) + m * carry a m i = a * i.val := by
    rw [i']
    exact Int.emod_add_mul_ediv _ _
  have division' := congrArg (fun z : ℤ => (z : ZMod (p * m))) division
  push_cast at division'
  rw [t', only_class]
  push_cast
  linear_combination division'

/-- Step 4: `σ(a, pm) = (a/p) σ(a, m)`. -/
lemma one_prime (p m : ℕ) [P : Fact p.Prime] [NeZero m] (op : Odd p) (om : Odd m) (a : ℤ)
    (hp : IsUnit (a : ZMod p)) (hm : IsUnit (a : ZMod m)) (h : IsUnit (a : ZMod (p * m))) :
    (sign (mulBy (p * m) a h) : ℤ) = legendreSym p a * (sign (mulBy m a hm) : ℤ) := by
  -- Step 2: the sign of the moves inside the blocks
  have inside : (sign (prodCongrLeft (fun i : ZMod m => affine p a hp (carry a m i))) : ℤ) =
      legendreSym p a := by
    rw [sign_prodCongrLeft]
    simp_rw [affine_sign op]
    rw [prod_const, card_univ, ZMod.card, sign_pow_odd om,
      ← Reciprocity.Zolotarev.zolotarev op a hp.ne_zero]
    congr 2
    exact Equiv.ext fun _ => rfl
  -- Step 3: the sign of the move of the blocks
  have outside : sign (prodCongrRight (fun _ : ZMod p => mulBy m a hm)) = sign (mulBy m a hm) := by
    rw [sign_prodCongrRight, prod_const, card_univ, ZMod.card, sign_pow_odd op]
  rw [← sign_eq_sign_of_equiv _ _ (classOf p m) (two_moves p m a hp hm), map_mul, Units.val_mul,
    inside, outside, mul_comm]

/-- Step 5: the sign is the Jacobi symbol, by induction on the prime factors of `n`. -/
lemma sign_mulBy (n : ℕ) : ∀ [NeZero n], Odd n → ∀ (a : ℤ) (h : IsUnit (a : ZMod n)),
    (sign (mulBy n a h) : ℤ) = jacobiSym a n := by
  induction n using induction_on_primes with
  | zero => intro z; exact absurd rfl (NeZero.ne 0)
  | one =>
    intro _ _ a h
    have : mulBy 1 a h = 1 := Subsingleton.elim (α := Perm (Fin 1)) _ _
    rw [this, map_one, jacobiSym.one_right]
    rfl
  | prime_mul p m P ih =>
    intro z o a h
    have : Fact p.Prime := ⟨P⟩
    have : NeZero m := ⟨right_ne_zero_of_mul z.out⟩
    obtain ⟨op, om⟩ := Nat.odd_mul.mp o
    have hp : IsUnit (a : ZMod p) := by
      simpa using h.map (ZMod.castHom (dvd_mul_right p m) (ZMod p))
    have hm : IsUnit (a : ZMod m) := by
      simpa using h.map (ZMod.castHom (dvd_mul_left m p) (ZMod m))
    rw [one_prime p m op om a hp hm h, ih om a hm, jacobiSym.mul_right,
      jacobiSym.legendreSym.to_jacobiSym]

lemma unit_of_coprime {n : ℕ} {a : ℤ} (h : IsCoprime a (n : ℤ)) : IsUnit (a : ZMod n) := by
  obtain ⟨u, v, e⟩ := h
  have e' := congrArg (fun z : ℤ => (z : ZMod n)) e
  push_cast at e'
  rw [ZMod.natCast_self, mul_zero, add_zero] at e'
  exact IsUnit.of_mul_eq_one_right _ e'

/-- nt.mutual.shuffle.proof. For odd `n` and `a` coprime to `n` the map `x ↦ ax` is a permutation of
the classes modulo `n`, and its sign is the Jacobi symbol. -/
theorem shuffle (n : ℕ) [NeZero n] (o : Odd n) (a : ℤ) (h : IsCoprime a (n : ℤ)) :
    Function.Bijective (fun x : ZMod n => (a : ZMod n) * x) ∧
    ∀ σ : Perm (ZMod n), (∀ x, σ x = a * x) → (sign σ : ℤ) = jacobiSym a n := by
  have u := unit_of_coprime h
  refine ⟨(mulBy n a u).bijective, fun σ act => ?_⟩
  rw [← sign_mulBy n o a u]
  congr 2
  exact Equiv.ext act

/-- nt.mutual.shuffle.proof, the example: the cycles of `x ↦ 2x` modulo `15`. -/
theorem fifteen :
    let c₁ : Perm (ZMod 15) := c[1, 2, 4, 8]
    let c₂ : Perm (ZMod 15) := c[3, 6, 12, 9]
    let c₃ : Perm (ZMod 15) := c[5, 10]
    let c₄ : Perm (ZMod 15) := c[7, 14, 13, 11]
    (∀ x, (c₁ * c₂ * c₃ * c₄) x = 2 * x) ∧
    (c₁ * c₂ * c₃ * c₄).cycleType = {4, 4, 2, 4} ∧
    sign (c₁ * c₂ * c₃ * c₄) = 1 ∧ jacobiSym 2 15 = 1 ∧ ¬ IsSquare (2 : ZMod 15) := by
  intro c₁ c₂ c₃ c₄
  have act : ∀ x, (c₁ * c₂ * c₃ * c₄) x = 2 * x := by decide
  have type : (c₁ * c₂ * c₃ * c₄).cycleType = {4, 4, 2, 4} := by
    have d₁ : Disjoint c₁ c₂ := by unfold Perm.Disjoint; decide
    have d₂ : Disjoint (c₁ * c₂) c₃ := by unfold Perm.Disjoint; decide
    have d₃ : Disjoint (c₁ * c₂ * c₃) c₄ := by unfold Perm.Disjoint; decide
    have one (l : List (ZMod 15)) (nd : l.Nodup) (two : 2 ≤ l.length) (k : ℕ)
        (size : l.toFinset.card = k) : l.formPerm.cycleType = {k} := by
      rw [(List.isCycle_formPerm nd two).cycleType, List.supportFinset_formPerm_of_nodup _ nd
        (by rintro x rfl; simp at two), size]
    have t₁ : c₁.cycleType = {4} := one [1, 2, 4, 8] (by decide) (by decide) _ (by decide)
    have t₂ : c₂.cycleType = {4} := one [3, 6, 12, 9] (by decide) (by decide) _ (by decide)
    have t₃ : c₃.cycleType = {2} := one [5, 10] (by decide) (by decide) _ (by decide)
    have t₄ : c₄.cycleType = {4} := one [7, 14, 13, 11] (by decide) (by decide) _ (by decide)
    rw [d₃.cycleType_mul, d₂.cycleType_mul, d₁.cycleType_mul, t₁, t₂, t₃, t₄]
    rfl
  -- four cycles of even length
  have even : sign (c₁ * c₂ * c₃ * c₄) = 1 := by
    rw [sign_of_cycleType, type]
    decide
  have symbol := (shuffle 15 (by decide) 2 (by norm_num)).2 _ act
  rw [even] at symbol
  have nonsquare : ∀ r : ZMod 15, 2 ≠ r * r := by decide
  exact ⟨act, type, even, symbol.symm, fun ⟨r, e⟩ => nonsquare r e⟩

/-- nt.mutual.shuffle.proof: the theorem `shuffle` for every odd `n`, and the example `fifteen`. -/
theorem shuffleAndExample : type_of% @shuffle ∧ type_of% fifteen := ⟨@shuffle, fifteen⟩

end Arche.Lessons.Next.N5Mutual.Shuffle
