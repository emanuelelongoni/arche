import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Foundations.FirstConsequences

section Group
variable {G : Type*} [Group G]

-- grp.foundations.identity-and-inverse-unique.proof-evaluate-a-product-two-ways
theorem leftIdentityUnique (e : G) (h : ∀ x, e * x = x) : e = 1 :=
  (mul_one e).symm.trans (h 1)

theorem rightIdentityUnique (e : G) (h : ∀ x, x * e = x) : e = 1 :=
  (one_mul e).symm.trans (h 1)

theorem leftInverseUnique (a b : G) (h : b * a = 1) : b = a⁻¹ := by
  calc
    b = b * 1 := (mul_one _).symm
    _ = b * (a * a⁻¹) := by rw [mul_inv_cancel]
    _ = (b * a) * a⁻¹ := (mul_assoc ..).symm
    _ = 1 * a⁻¹ := by rw [h]
    _ = a⁻¹ := one_mul _

theorem rightInverseUnique (a b : G) (h : a * b = 1) : b = a⁻¹ := by
  calc
    b = 1 * b := (one_mul _).symm
    _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel]
    _ = a⁻¹ * (a * b) := mul_assoc ..
    _ = a⁻¹ * 1 := by rw [h]
    _ = a⁻¹ := mul_one _

-- grp.foundations.inverse-of-product.proof-check-the-candidate
theorem inverseInverse (a : G) : (a⁻¹)⁻¹ = a :=
  (leftInverseUnique _ _ (mul_inv_cancel a)).symm

theorem inverseProduct (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  symm
  apply leftInverseUnique
  calc
    (b⁻¹ * a⁻¹) * (a * b) = b⁻¹ * ((a⁻¹ * a) * b) := by simp only [mul_assoc]
    _ = b⁻¹ * b := by rw [inv_mul_cancel, one_mul]
    _ = 1 := inv_mul_cancel _

-- A product supplied in reverse order recurses by appending its last factor.
theorem inverseProductList (factors : List G) :
    (factors.reverse.prod)⁻¹ = (factors.map fun a => a⁻¹).prod := by
  induction factors with
  | nil => simp
  | cons a factors ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, inverseProduct, ih]
    rfl

-- grp.foundations.cancellation.proof-multiply-by-the-inverse
theorem cancelLeft (a x y : G) (h : a * x = a * y) : x = y := by
  have multiplied := congrArg (fun z => a⁻¹ * z) h
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using multiplied

theorem cancelRight (a x y : G) (h : x * a = y * a) : x = y := by
  have multiplied := congrArg (fun z => z * a⁻¹) h
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using multiplied

theorem solveLeft (a b : G) : ∃! x, a * x = b := by
  have h : a * (a⁻¹ * b) = b := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  exact ⟨a⁻¹ * b, h, fun x hx => cancelLeft a x _ (hx.trans h.symm)⟩

theorem solveRight (a b : G) : ∃! y, y * a = b := by
  have h : (b * a⁻¹) * a = b := by rw [mul_assoc, inv_mul_cancel, mul_one]
  exact ⟨b * a⁻¹, h, fun y hy => cancelRight a y _ (hy.trans h.symm)⟩

-- grp.foundations.translations-are-bijections.proof-write-down-the-inverse-map
def leftTranslation (a : G) : G ≃ G where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv x := by change a⁻¹ * (a * x) = x; rw [← mul_assoc, inv_mul_cancel, one_mul]
  right_inv x := by change a * (a⁻¹ * x) = x; rw [← mul_assoc, mul_inv_cancel, one_mul]

def rightTranslation (a : G) : G ≃ G where
  toFun x := x * a
  invFun x := x * a⁻¹
  left_inv x := by change (x * a) * a⁻¹ = x; rw [mul_assoc, mul_inv_cancel, mul_one]
  right_inv x := by change (x * a⁻¹) * a = x; rw [mul_assoc, inv_mul_cancel, mul_one]

-- grp.foundations.translations-are-bijections.proof-injective-and-count
theorem translationsByCounting [Finite G] (a : G) :
    Function.Bijective (fun x => a * x) ∧ Function.Bijective (fun x => x * a) := by
  have hl : Function.Injective (fun x => a * x) := fun x y => cancelLeft a x y
  have hr : Function.Injective (fun x => x * a) := fun x y => cancelRight a x y
  exact ⟨⟨hl, Finite.surjective_of_injective hl⟩, ⟨hr, Finite.surjective_of_injective hr⟩⟩

-- grp.foundations.laws-of-exponents.proof-shift-the-exponent-by-one
theorem shiftUp (a : G) (n : ℤ) : a ^ n * a = a ^ (n + 1) := by
  cases n with
  | ofNat n =>
    change a ^ (n : ℤ) * a = a ^ ((n + 1 : ℕ) : ℤ)
    rw [zpow_natCast, zpow_natCast, pow_succ]
  | negSucc n =>
    have hn : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    have hs : (Int.negSucc n : ℤ) + 1 = -(n : ℤ) := by omega
    rw [hs, hn]
    simp only [zpow_neg, zpow_natCast, ← inv_pow, pow_succ']
    simp [mul_assoc]

theorem shiftDown (a : G) (n : ℤ) : a ^ n * a⁻¹ = a ^ (n - 1) := by
  have h := shiftUp a (n - 1)
  rw [sub_add_cancel] at h
  rw [← h, mul_assoc, mul_inv_cancel, mul_one]

theorem addExponents (a : G) (m n : ℤ) : a ^ m * a ^ n = a ^ (m + n) := by
  refine n.inductionOn' (motive := fun k => a ^ m * a ^ k = a ^ (m + k)) 0 ?_ ?_ ?_
  · simp
  · intro k _ ih
    rw [← shiftUp a k, ← mul_assoc, ih, shiftUp, add_assoc]
  · intro k _ ih
    rw [← shiftDown a k, ← mul_assoc, ih, shiftDown, add_sub_assoc]

theorem invertPower (a : G) (n : ℤ) : (a ^ n)⁻¹ = a ^ (-n) := by
  symm
  apply leftInverseUnique
  rw [addExponents, neg_add_cancel, zpow_zero]

theorem multiplyExponents (a : G) (m n : ℤ) : (a ^ m) ^ n = a ^ (m * n) := by
  have nonneg (k : ℕ) : (a ^ m) ^ (k : ℤ) = a ^ (m * (k : ℤ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← shiftUp, ih, addExponents, mul_add, mul_one]
  cases n with
  | ofNat k => exact nonneg k
  | negSucc k =>
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega,
      ← invertPower, nonneg, invertPower, mul_neg]

private theorem commuteNatPower (a b : G) (h : a * b = b * a) (n : ℕ) :
    a * b ^ n = b ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc]

private theorem commutingProductNat (a b : G) (h : a * b = b * a) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (a * b) ^ (n + 1) = (a ^ n * b ^ n) * (a * b) := by rw [pow_succ, ih]
      _ = a ^ n * (b ^ n * a) * b := by simp only [mul_assoc]
      _ = a ^ (n + 1) * b ^ (n + 1) := by
        rw [← commuteNatPower a b h n, pow_succ, pow_succ]; simp only [mul_assoc]

theorem commutingProductPower (a b : G) (h : a * b = b * a) (n : ℤ) :
    (a * b) ^ n = a ^ n * b ^ n := by
  cases n with
  | ofNat k =>
    change (a * b) ^ (k : ℤ) = a ^ (k : ℤ) * b ^ (k : ℤ)
    simpa only [zpow_natCast] using commutingProductNat a b h k
  | negSucc k =>
    have hi : a⁻¹ * b⁻¹ = b⁻¹ * a⁻¹ := by rw [← inverseProduct, ← inverseProduct, h]
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega]
    simp only [zpow_neg, zpow_natCast, ← inv_pow, inverseProduct]
    rw [← hi, commutingProductNat _ _ hi]

-- grp.foundations.cayley-table.proof-rows-are-translations
theorem tableRowsColumns (a : G) :
    Function.Bijective (fun x => a * x) ∧ Function.Bijective (fun x => x * a) :=
  ⟨(leftTranslation a).bijective, (rightTranslation a).bijective⟩

theorem identityRowColumn (x : G) : 1 * x = x ∧ x * 1 = x := ⟨one_mul x, mul_one x⟩

theorem symmetricTable (n : ℕ) (g : Fin n ≃ G) :
    (∀ i j, g i * g j = g j * g i) ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro h x y
    obtain ⟨i, rfl⟩ := g.surjective x
    obtain ⟨j, rfl⟩ := g.surjective y
    exact h i j
  · intro h i j
    exact h (g i) (g j)
end Group

section Semigroup
variable {S : Type*} [Semigroup S]

def GroupAxiomsAt (e : S) : Prop :=
  (∀ a, e * a = a) ∧ (∀ a, a * e = a) ∧ ∀ a, ∃ b, a * b = e ∧ b * a = e

private theorem finishOneSided (e : S) (he : ∀ a, e * a = a)
    (inv : ∀ a, ∃ b, b * a = e) (both : ∀ a b, b * a = e → a * b = e) :
    GroupAxiomsAt e := by
  refine ⟨he, ?_, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := inv a
    calc
      a * e = a * (b * a) := by rw [hb]
      _ = (a * b) * a := (mul_assoc ..).symm
      _ = a := by rw [both a b hb, he]
  · intro a
    obtain ⟨b, hb⟩ := inv a
    exact ⟨b, both a b hb, hb⟩

-- grp.foundations.one-sided-axioms.proof-left-inverse-of-the-left-inverse
theorem leftAxiomsByTwoInverses (e : S) (he : ∀ a, e * a = a)
    (inv : ∀ a, ∃ b, b * a = e) : GroupAxiomsAt e := by
  apply finishOneSided e he inv
  intro a b hb
  obtain ⟨c, hc⟩ := inv b
  calc
    a * b = e * (a * b) := (he _).symm
    _ = (c * b) * (a * b) := by rw [hc]
    _ = c * ((b * a) * b) := by simp only [mul_assoc]
    _ = c * (e * b) := by rw [hb]
    _ = e := by rw [he, hc]

-- grp.foundations.one-sided-axioms.proof-only-idempotent-is-the-identity
theorem leftAxiomsByIdempotence (e : S) (he : ∀ a, e * a = a)
    (inv : ∀ a, ∃ b, b * a = e) : GroupAxiomsAt e := by
  have idempotent (x : S) (hx : x * x = x) : x = e := by
    obtain ⟨y, hy⟩ := inv x
    calc
      x = e * x := (he _).symm
      _ = (y * x) * x := by rw [hy]
      _ = y * (x * x) := mul_assoc ..
      _ = e := by rw [hx, hy]
  apply finishOneSided e he inv
  intro a b hb
  apply idempotent
  calc
    (a * b) * (a * b) = a * ((b * a) * b) := by simp only [mul_assoc]
    _ = a * b := by rw [hb, he]

open MulOpposite in
theorem rightAxiomsViaOpposite (e : S) (he : ∀ a, a * e = a)
    (inv : ∀ a, ∃ b, a * b = e) : GroupAxiomsAt e := by
  have ho : GroupAxiomsAt (op e) := by
    apply leftAxiomsByTwoInverses
    · intro a
      exact congrArg op (he (unop a))
    · intro a
      obtain ⟨b, hb⟩ := inv (unop a)
      exact ⟨op b, congrArg op hb⟩
  refine ⟨fun a => congrArg unop (ho.2.1 (op a)), he, ?_⟩
  intro a
  obtain ⟨b, hb, hb'⟩ := ho.2.2 (op a)
  exact ⟨unop b, congrArg unop hb', congrArg unop hb⟩

-- grp.foundations.division-characterisation.proof-reduce-to-one-sided-axioms
theorem divideViaOneSide [Nonempty S] (left : ∀ a b : S, ∃ x, a * x = b)
    (right : ∀ a b : S, ∃ y, y * a = b) : ∃ e : S, GroupAxiomsAt e := by
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨e, he⟩ := right a a
  refine ⟨e, leftAxiomsByTwoInverses e ?_ (fun b => right b e)⟩
  intro b
  obtain ⟨x, rfl⟩ := left a b
  rw [← mul_assoc, he]

-- grp.foundations.division-characterisation.proof-build-an-identity-then-inverses
theorem divideViaBothSides [Nonempty S] (left : ∀ a b : S, ∃ x, a * x = b)
    (right : ∀ a b : S, ∃ y, y * a = b) : ∃ e : S, GroupAxiomsAt e := by
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨e, hea⟩ := right a a
  obtain ⟨f, haf⟩ := left a a
  have he (b : S) : e * b = b := by
    obtain ⟨x, rfl⟩ := left a b
    rw [← mul_assoc, hea]
  have hf (b : S) : b * f = b := by
    obtain ⟨y, rfl⟩ := right a b
    rw [mul_assoc, haf]
  have hef : e = f := (hf e).symm.trans (he f)
  have he' (b : S) : b * e = b := by rw [hef, hf]
  refine ⟨e, he, he', ?_⟩
  intro b
  obtain ⟨x, hx⟩ := left b e
  obtain ⟨y, hy⟩ := right b e
  have hyx : y = x := by
    calc
      y = y * e := (he' _).symm
      _ = y * (b * x) := by rw [hx]
      _ = (y * b) * x := (mul_assoc ..).symm
      _ = x := by rw [hy, he]
  exact ⟨x, hx, hyx ▸ hy⟩
end Semigroup

section Monoid
variable {M : Type*} [Monoid M] [Finite M]

-- grp.foundations.finite-cancellative-monoid.proof-injective-translation-is-onto
theorem inverseByCountingTranslation (a : M) (h : Function.Injective (fun x => a * x)) :
    ∃ b, a * b = 1 ∧ b * a = 1 := by
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective h 1
  change a * b = 1 at hb
  refine ⟨b, hb, h ?_⟩
  change a * (b * a) = a * 1
  rw [← mul_assoc, hb, one_mul, mul_one]

-- grp.foundations.finite-cancellative-monoid.proof-powers-repeat
theorem inverseByRepeatedPowers (a : M) (h : ∀ x : M, Function.Injective (fun y => x * y)) :
    ∃ b, a * b = 1 ∧ b * a = 1 := by
  classical
  let := Fintype.ofFinite M
  let p (i : Fin (Fintype.card M + 1)) := a ^ (i.val + 1)
  have collision : ¬ Function.Injective p := by
    intro hp
    have hc := Fintype.card_le_of_injective p hp
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨i, j, hp, hn⟩ := Function.not_injective_iff.mp collision
  have step (i j : Fin (Fintype.card M + 1)) (hij : j.val < i.val) (eq : p i = p j) :
      ∃ b, a * b = 1 ∧ b * a = 1 := by
    have product : a ^ (j.val + 1) * a ^ (i.val - j.val) = a ^ (j.val + 1) * 1 := by
      rw [← pow_add, show j.val + 1 + (i.val - j.val) = i.val + 1 by omega, mul_one]
      exact eq
    have period := h (a ^ (j.val + 1)) product
    refine ⟨a ^ (i.val - j.val - 1), ?_, ?_⟩
    · calc
        a * a ^ (i.val - j.val - 1) = a ^ (1 : ℕ) * a ^ (i.val - j.val - 1) := by rw [pow_one]
        _ = a ^ (i.val - j.val) := by
          rw [← pow_add, show 1 + (i.val - j.val - 1) = i.val - j.val by omega]
        _ = 1 := period
    · rw [← pow_succ, show i.val - j.val - 1 + 1 = i.val - j.val by omega]
      exact period
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact step j i hlt hp.symm
  · exact step i j hgt hp
end Monoid

section Examples

-- grp.foundations.pair-residues-mod-4-and-rectangle
open Equiv in
private def rectangle (i : Fin 4) : Equiv.Perm (Fin 4) :=
  ![1, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2, swap 0 1 * swap 2 3] i

example : ∀ i j : Fin 4, (i.val + j.val) % 4 =
    (![![0, 1, 2, 3], ![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2]] i j : ℕ) := by
  decide

private def rectangleTable (i j : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] i j

example : ∀ i j x : Fin 4, (rectangle i * rectangle j) x = rectangle (rectangleTable i j) x := by
  decide

example : (Finset.univ.filter fun x : ZMod 4 => x + x = 0).card = 2 := by decide
example : ∀ i x : Fin 4, (rectangle i * rectangle i) x = x := by decide

-- grp.foundations.eg-reversal-for-matrices-and-maps
open Matrix in
example :
    let a : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let b : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    let ai : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    let bi : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
    a * b = !![2, 1; 1, 1] ∧ a * ai = 1 ∧ ai * a = 1 ∧
    b * bi = 1 ∧ bi * b = 1 ∧ (a * b) * (bi * ai) = 1 ∧ (bi * ai) * (a * b) = 1 ∧
    bi * ai = !![1, -1; -1, 2] ∧ ai * bi = !![2, -1; -1, 1] := by
  dsimp only
  repeat' constructor
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

example (y : ℝ) :
    (y / 2 - 1 + 1) * 2 = y ∧ (2 * (y + 1)) / 2 - 1 = y ∧
    2 * ((y - 1) / 2) + 1 = y ∧ (2 * y + 1 - 1) / 2 = y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

-- grp.foundations.eg-table-with-no-identity
private def orderThreeWithoutIdentity (x y : Fin 3) : Fin 3 :=
  ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]] x y

example : (∀ x y z, orderThreeWithoutIdentity x y = orderThreeWithoutIdentity x z → y = z) ∧
    (∀ x y z, orderThreeWithoutIdentity y x = orderThreeWithoutIdentity z x → y = z) ∧
    (∀ x, ∃ y, orderThreeWithoutIdentity x y ≠ y) ∧
    orderThreeWithoutIdentity (orderThreeWithoutIdentity 0 1) 2 = 2 ∧
    orderThreeWithoutIdentity 0 (orderThreeWithoutIdentity 1 2) = 0 := by
  decide

-- grp.foundations.eg-relation-forces-a-fifth-power
private theorem sandwichInvolutive {G : Type*} [Group G] (a b : G) (ha : a * a = 1) :
    a * (a * b * a) * a = b := by
  calc
    a * (a * b * a) * a = (a * a) * b * (a * a) := by simp only [mul_assoc]
    _ = b := by rw [ha, one_mul, mul_one]

private theorem sandwichPowers {G : Type*} [Group G] (a b : G) (ha : a * a = 1) (k : ℕ) :
    (a * b * a) ^ k = a * b ^ k * a := by
  induction k with
  | zero => simpa only [pow_zero, mul_one] using ha.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (a * b ^ k * a) * (a * b * a) = a * b ^ k * (a * a) * b * a := by simp only [mul_assoc]
      _ = a * (b ^ k * b) * a := by rw [ha, mul_one, mul_assoc a]

theorem relationForcesFifthPower {G : Type*} [Group G] (a b : G) (ha : a * a = 1)
    (h : a * b ^ (2 : ℕ) * a = b ^ (3 : ℕ)) : b ^ (5 : ℕ) = 1 := by
  have undone : b ^ (2 : ℕ) = a * b ^ (3 : ℕ) * a :=
    (sandwichInvolutive a (b ^ (2 : ℕ)) ha).symm.trans
      (congrArg (fun x => a * x * a) h)
  have cubed : b ^ (9 : ℕ) = a * b ^ (6 : ℕ) * a := by
    calc
      b ^ (9 : ℕ) = (b ^ (3 : ℕ)) ^ (3 : ℕ) := pow_mul b 3 3
      _ = (a * b ^ (2 : ℕ) * a) ^ (3 : ℕ) := by rw [h]
      _ = a * b ^ (6 : ℕ) * a := by rw [sandwichPowers a _ ha, ← pow_mul]
  have squared : b ^ (4 : ℕ) = a * b ^ (6 : ℕ) * a := by
    calc
      b ^ (4 : ℕ) = (b ^ (2 : ℕ)) ^ (2 : ℕ) := pow_mul b 2 2
      _ = (a * b ^ (3 : ℕ) * a) ^ (2 : ℕ) := by rw [← undone]
      _ = a * b ^ (6 : ℕ) * a := by rw [sandwichPowers a _ ha, ← pow_mul]
  apply cancelRight (b ^ (4 : ℕ))
  rw [← pow_add, one_mul]
  exact cubed.trans squared.symm

-- grp.foundations.false-left-identity-with-right-inverses
-- grp.foundations.false-one-sided-division (the two-element example)
-- grp.foundations.false-one-sided-cancellation-suffices
private def second (_ y : Bool) := y

example : (∀ x y z, second (second x y) z = second x (second y z)) ∧
    (∀ x, second false x = x ∧ second x false = false) ∧
    (∀ e, ∃ x, second x e ≠ x) ∧
    (∀ x y, ∃ z, second x z = y) ∧
    (∀ a x y, second a x = second a y → x = y) ∧
    second true false = second false false := by decide

-- grp.foundations.false-cancellative-monoid-is-a-group
example : (∀ a x y : ℕ, a + x = a + y → x = y) ∧
    (∀ a x y : ℕ, x + a = y + a → x = y) ∧ ¬ ∃ x : ℕ, 1 + x = 0 := by
  constructor
  · intro a x y h
    omega
  constructor
  · intro a x y h
    omega
  · rintro ⟨x, h⟩
    omega

-- grp.foundations.false-inverse-of-product-keeps-the-order
-- grp.foundations.false-square-of-product
open Equiv in
example :
    let a := swap (0 : Fin 3) 1
    let b := swap (1 : Fin 3) 2
    (∀ x, (a * b) x = (![1, 2, 0] x : Fin 3)) ∧
    (∀ x, ((a * b)⁻¹) x = (![2, 0, 1] x : Fin 3)) ∧
    ((a * b)⁻¹) 0 ≠ (a⁻¹ * b⁻¹) 0 ∧
    ((a * b) ^ (2 : ℕ)) 0 ≠ (a ^ (2 : ℕ) * b ^ (2 : ℕ)) 0 := by decide

-- grp.foundations.false-latin-square-is-a-group-table
private def orderFiveLatinSquare (x y : Fin 5) : Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 4, 0, 1, 3], ![3, 2, 4, 0, 1],
    ![4, 3, 1, 2, 0]] x y

example : (∀ x y z, orderFiveLatinSquare x y = orderFiveLatinSquare x z → y = z) ∧
    (∀ x y z, orderFiveLatinSquare y x = orderFiveLatinSquare z x → y = z) ∧
    (∀ x, orderFiveLatinSquare x 0 = x ∧ orderFiveLatinSquare 0 x = x ∧
      orderFiveLatinSquare x x = 0) ∧
    orderFiveLatinSquare (orderFiveLatinSquare 1 1) 2 = 2 ∧
    orderFiveLatinSquare 1 (orderFiveLatinSquare 1 2) = 4 := by decide

end Examples

section Exercises

-- x.grp.foundations.first-consequences.03 and .08
theorem rightIdempotent {S : Type*} [Semigroup S] (e x y : S) (he : ∀ a, a * e = a)
    (hy : x * y = e) (hx : x * x = x) : x = e := by
  calc
    x = x * e := (he x).symm
    _ = x * (x * y) := by rw [hy]
    _ = (x * x) * y := (mul_assoc ..).symm
    _ = e := by rw [hx, hy]

theorem rightAxiomsDirect {S : Type*} [Semigroup S] (e : S) (he : ∀ a, a * e = a)
    (inv : ∀ a, ∃ b, a * b = e) : GroupAxiomsAt e := by
  have reverseInv (a b : S) (hb : a * b = e) : b * a = e := by
    obtain ⟨c, hc⟩ := inv b
    calc
      b * a = (b * a) * e := (he _).symm
      _ = (b * a) * (b * c) := by rw [hc]
      _ = (b * (a * b)) * c := by simp only [mul_assoc]
      _ = (b * e) * c := by rw [hb]
      _ = e := by rw [he, hc]
  refine ⟨?_, he, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := inv a
    calc
      e * a = (a * b) * a := by rw [hb]
      _ = a * (b * a) := mul_assoc ..
      _ = a := by rw [reverseInv _ _ hb, he]
  · intro a
    obtain ⟨b, hb⟩ := inv a
    exact ⟨b, hb, reverseInv _ _ hb⟩

-- x.grp.foundations.first-consequences.11(a)
theorem finiteCancellativeSemigroup {S : Type*} [Semigroup S] [Finite S] [Nonempty S]
    (left : ∀ a : S, Function.Injective (fun x => a * x))
    (right : ∀ a : S, Function.Injective (fun x => x * a)) :
    ∃ e : S, GroupAxiomsAt e :=
  divideViaOneSide (fun a => Finite.surjective_of_injective (left a))
    (fun a => Finite.surjective_of_injective (right a))

-- x.grp.foundations.first-consequences.13(b)
theorem divideViaSingleLeftTranslation {S : Type*} [Semigroup S]
    (a : S) (left : ∀ b, ∃ x, a * x = b) (right : ∀ a b : S, ∃ y, y * a = b) :
    ∃ e : S, GroupAxiomsAt e := by
  obtain ⟨e, he⟩ := right a a
  refine ⟨e, leftAxiomsByTwoInverses e ?_ (fun b => right b e)⟩
  intro b
  obtain ⟨x, rfl⟩ := left b
  rw [← mul_assoc, he]

-- x.grp.foundations.first-consequences.15
theorem productOfMajority {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset G) (hA : Fintype.card G < 2 * A.card) (g : G) :
    ∃ a ∈ A, ∃ b ∈ A, a * b = g := by
  classical
  let f (b : G) := g * b⁻¹
  let B := A.image f
  have hinj : Function.Injective f := by
    intro b c h
    have hc := cancelLeft g b⁻¹ c⁻¹ h
    simpa only [inverseInverse] using congrArg Inv.inv hc
  have hB : B.card = A.card := Finset.card_image_of_injective _ hinj
  have meet : ¬ Disjoint A B := by
    intro h
    have bound : (A ∪ B).card ≤ Fintype.card G := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint h, hB] at bound
    omega
  rw [Finset.not_disjoint_iff] at meet
  obtain ⟨a, ha, hab⟩ := meet
  obtain ⟨b, hb, hf⟩ := Finset.mem_image.mp hab
  refine ⟨a, ha, b, hb, ?_⟩
  rw [← hf]
  dsimp only [f]
  rw [mul_assoc, inv_mul_cancel, mul_one]

end Exercises

end Arche.Lessons.Foundations.FirstConsequences
