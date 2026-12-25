import Arche.Lessons.LowDegree.BaerSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! Shared definitions and lemmas on `H¹`, and on lifts and norms for a cyclic quotient. A
`Q`-module is an abelian group with a `DistribMulAction` of `Q`. Extensions, factor sets and the
groups `Z2`, `B2`, `H2` of normalised cocycles are those of `Arche.Lessons.LowDegree.BaerSum`. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared

open Arche.Sections Arche.Lessons.LowDegree.BaerSum Finset

noncomputable section

variable (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A]

/-- Derivations. -/
def Z1 : AddSubgroup (Q → A) where
  carrier := {d | ∀ x y, d (x * y) = d x + x • d y}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he x y
    simp only [Pi.add_apply, smul_add]
    rw [hd, he, add_add_add_comm]
  neg_mem' := by
    intro d hd x y
    simp only [Pi.neg_apply, smul_neg]
    rw [hd, neg_add]

/-- The principal derivation `d_a(x) = a - x • a`, as a homomorphism in `a`. -/
def principal : A →+ Z1 Q A where
  toFun a := ⟨fun x => a - x • a, fun x y => by
    rw [show ∀ z : Q, (fun x : Q => a - x • a) z = a - z • a from fun _ => rfl]
    simp only [mul_smul, smul_sub]
    abel⟩
  map_zero' := by ext; simp
  map_add' a b := by
    ext x
    change a + b - x • (a + b) = (a - x • a) + (b - x • b)
    rw [smul_add]; abel

/-- Principal derivations. -/
def B1 : AddSubgroup (Z1 Q A) := (principal Q A).range

/-- The first cohomology group. -/
abbrev H1 := Z1 Q A ⧸ B1 Q A

variable {Q A}

theorem derivation_one (d : Z1 Q A) : d.1 1 = 0 := by
  have := d.2 1 1
  rwa [mul_one, one_smul, left_eq_add] at this

/-- `a + t a + ⋯ + t^(k-1) a`. -/
def partialNorm (t : Q) (k : ℕ) : A →+ A :=
  ∑ i ∈ range k, DistribSMul.toAddMonoidHom A (t ^ i)

theorem partialNorm_apply (t : Q) (k : ℕ) (a : A) :
    partialNorm t k a = ∑ i ∈ range k, t ^ i • a := by
  simp [partialNorm]

theorem partialNorm_zero (t : Q) (a : A) : partialNorm t 0 a = 0 := by simp [partialNorm_apply]
theorem partialNorm_one (t : Q) (a : A) : partialNorm t 1 a = a := by simp [partialNorm_apply]

theorem partialNorm_add (t : Q) (j k : ℕ) (a : A) :
    partialNorm t (j + k) a = partialNorm t j a + t ^ j • partialNorm t k a := by
  simp only [partialNorm_apply, sum_range_add, smul_sum, smul_smul, pow_add]

/-- The norm `N(a)`, a sum over the powers `t^0, …, t^(n-1)` with `n` the order of `Q`. -/
abbrev norm (t : Q) : A →+ A := partialNorm t (Nat.card Q)

/-- `A^Q`, given as the elements fixed by `t`. -/
def fixed (A : Type*) [AddCommGroup A] [DistribMulAction Q A] (t : Q) : AddSubgroup A where
  carrier := {a | t • a = a}
  zero_mem' := smul_zero t
  add_mem' := by intro a b ha hb; rw [Set.mem_ofPred_eq, smul_add, ha, hb]
  neg_mem' := by intro a ha; rw [Set.mem_ofPred_eq, smul_neg, ha]

theorem fixed_iff {t : Q} (ht : ∀ q, q ∈ Subgroup.zpowers t) (a : A) :
    a ∈ fixed A t ↔ ∀ q : Q, q • a = a := by
  refine ⟨fun h q => ?_, fun h => h t⟩
  have : Subgroup.zpowers t ≤ MulAction.stabilizer Q a := by
    rw [Subgroup.zpowers_le]; exact h
  exact this (ht q)

section Cyclic
variable [Finite Q] {t : Q}

theorem pow_card : t ^ Nat.card Q = 1 := pow_card_eq_one'

theorem partialNorm_periodic (k : ℕ) (a : A) :
    partialNorm t (Nat.card Q + k) a = norm t a + partialNorm t k a := by
  rw [partialNorm_add, pow_card, one_smul]

theorem norm_mem (a : A) : norm t a ∈ fixed A t := by
  change t • partialNorm t (Nat.card Q) a = partialNorm t (Nat.card Q) a
  have h := partialNorm_add t 1 (Nat.card Q) a
  rw [add_comm 1, partialNorm_periodic, partialNorm_one, pow_one, add_comm] at h
  exact (add_left_cancel h).symm

variable (A t) in
/-- `N(A)` as a subgroup of `A^Q`. -/
def normRange : AddSubgroup (fixed A t) := (norm t).range.addSubgroupOf (fixed A t)

theorem mem_normRange (a : fixed A t) : a ∈ normRange A t ↔ ∃ b, norm t b = a.1 := Iff.rfl

theorem order_eq (ht : ∀ q, q ∈ Subgroup.zpowers t) : orderOf t = Nat.card Q :=
  orderOf_eq_card_of_forall_mem_zpowers ht

theorem exists_pow (ht : ∀ q, q ∈ Subgroup.zpowers t) (q : Q) : ∃ i < Nat.card Q, t ^ i = q := by
  obtain ⟨k, hk⟩ := ht q
  have n0 : (0 : ℤ) < Nat.card Q := by exact_mod_cast Nat.card_pos (α := Q)
  have h0 := Int.emod_nonneg k n0.ne'
  have h1 := Int.emod_lt_of_pos k n0
  refine ⟨(k % Nat.card Q).toNat, by omega, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_mod_natCard]
  exact hk

theorem pow_inj (ht : ∀ q, q ∈ Subgroup.zpowers t) {i j : ℕ} (hi : i < Nat.card Q)
    (hj : j < Nat.card Q) (h : t ^ i = t ^ j) : i = j := by
  rw [← order_eq ht] at hi hj
  exact pow_injOn_Iio_orderOf hi hj h

/-! ### Lifts of the generator -/

section Lifts
variable {G : Type*} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]

theorem move_lift (g : G) (a : A) : g * inc S a = inc S (S.rightHom g • a) * g := by
  rw [← Acts.conj, inv_mul_cancel_right]

theorem change_lift {u : G} (hu : S.rightHom u = t) (b : A) (m : ℕ) :
    (inc S b * u) ^ m = inc S (partialNorm t m b) * u ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, partialNorm_zero, inc_zero, one_mul]
  | succ m ih =>
    rw [pow_succ, ih, partialNorm_add, partialNorm_one, inc_add, mul_assoc, ← mul_assoc (u ^ m),
      move_lift, map_pow, hu, pow_succ]
    simp only [mul_assoc]

theorem lift_power {u : G} (hu : S.rightHom u = t) :
    ∃ a : fixed A t, u ^ Nat.card Q = inc S a.1 := by
  obtain ⟨a, ha⟩ := kernel S (e := u ^ Nat.card Q) (by rw [map_pow, hu, pow_card])
  refine ⟨⟨a, inj (S := S) (mul_right_cancel (b := u) ?_)⟩, ha.symm⟩
  rw [← hu, ← move_lift, ha, ← pow_succ, pow_succ']

/-- The sum `Φ(f) = f(t, t) + f(t², t) + ⋯ + f(t^(n-1), t)`. -/
def phiSum (t : Q) (f : Q → Q → A) : A := ∑ k ∈ Ico 1 (Nat.card Q), f (t ^ k) t

theorem section_power (s : S.Section) (m : ℕ) :
    s t ^ (m + 1) = inc S (∑ k ∈ Ico 1 (m + 1), factor s (t ^ k) t) * s (t ^ (m + 1)) := by
  induction m with
  | zero => simp [inc_zero]
  | succ m ih =>
    rw [pow_succ, ih, mul_assoc, pair, ← mul_assoc, ← inc_add, ← sum_Ico_succ_top (by omega),
      ← pow_succ t]

theorem section_card (s : S.Section) (hs : s 1 = 1) :
    s t ^ Nat.card Q = inc S (phiSum t (factor s)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Q)).ne'
  have h := section_power (t := t) S s m
  rw [← Nat.succ_eq_add_one, ← hm, pow_card, hs, mul_one] at h
  exact h

end Lifts

theorem phi_mem (f : Z2 Q A) : phiSum t f.1 ∈ fixed A t := by
  obtain ⟨a, ha⟩ := lift_power (Twist.ext' f) (u := Twist.sect f t) (t := t) rfl
  rw [section_card _ _ rfl] at ha
  have : phiSum t f.1 = a.1 := by
    rw [← inj ha]
    exact sum_congr rfl fun k _ => (Twist.factor_eq f _ _).symm
  rw [this]; exact a.2

/-- `Φ` as a homomorphism from cocycles to `A^Q`. -/
def phi (t : Q) : Z2 Q A →+ fixed A t where
  toFun f := ⟨phiSum t f.1, phi_mem f⟩
  map_zero' := Subtype.ext (sum_const_zero (s := Ico 1 (Nat.card Q)))
  map_add' f g := Subtype.ext
    (sum_add_distrib (s := Ico 1 (Nat.card Q)) (f := fun k => f.1 (t ^ k) t)
      (g := fun k => g.1 (t ^ k) t))

/-- `Φ(dc) = N(c(t))`, by telescoping. -/
theorem phi_coboundary (c : Q → A) (hc : c 1 = 0) :
    phiSum t (fun x y => c x + x • c y - c (x * y)) = norm t (c t) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Q)).ne'
  have key (m : ℕ) : ∑ k ∈ Ico 1 (m + 1), (c (t ^ k) + t ^ k • c t - c (t ^ k * t)) =
      partialNorm t (m + 1) (c t) - c (t ^ (m + 1)) := by
    induction m with
    | zero => simp [partialNorm_one]
    | succ m ih =>
      rw [sum_Ico_succ_top (by omega), ih, partialNorm_add t (m + 1) 1, partialNorm_one,
        ← pow_succ]
      abel
  unfold phiSum norm
  have h := key m
  rw [← Nat.succ_eq_add_one, ← hm, pow_card, hc, sub_zero] at h
  exact h

theorem phi_of_coboundary {f : Z2 Q A} (hf : f ∈ B2 Q A) : phi t f ∈ normRange A t := by
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨c t, ?_⟩
  rw [← phi_coboundary c hc]
  exact sum_congr rfl fun k _ => (h _ _).symm

/-! ### The carry cocycle -/

/-- The exponent `i < n` with `x = t^i`. -/
def expo (ht : ∀ q, q ∈ Subgroup.zpowers t) (x : Q) : ℕ := (exists_pow ht x).choose

theorem expo_lt (ht : ∀ q, q ∈ Subgroup.zpowers t) (x : Q) : expo ht x < Nat.card Q :=
  (exists_pow ht x).choose_spec.1

theorem pow_expo (ht : ∀ q, q ∈ Subgroup.zpowers t) (x : Q) : t ^ expo ht x = x :=
  (exists_pow ht x).choose_spec.2

theorem expo_pow (ht : ∀ q, q ∈ Subgroup.zpowers t) {i : ℕ} (hi : i < Nat.card Q) :
    expo ht (t ^ i) = i := pow_inj ht (expo_lt ht _) hi (pow_expo ht _)

theorem expo_one (ht : ∀ q, q ∈ Subgroup.zpowers t) : expo ht 1 = 0 := by
  rw [← pow_zero t, expo_pow ht Nat.card_pos]

/-- The carry in adding the exponents of `x` and `y` modulo `n`. -/
def carry (ht : ∀ q, q ∈ Subgroup.zpowers t) (x y : Q) : ℕ :=
  if Nat.card Q ≤ expo ht x + expo ht y then 1 else 0

theorem expo_mul (ht : ∀ q, q ∈ Subgroup.zpowers t) (x y : Q) :
    expo ht x + expo ht y = expo ht (x * y) + Nat.card Q * carry ht x y := by
  have hx := expo_lt ht x
  have hy := expo_lt ht y
  have h : t ^ (expo ht x + expo ht y) = x * y := by rw [pow_add, pow_expo, pow_expo]
  unfold carry
  split_ifs with c
  · have : t ^ (expo ht x + expo ht y - Nat.card Q) = x * y := by
      rw [← h, ← mul_one (t ^ (_ - _)), ← pow_card (t := t), ← pow_add, Nat.sub_add_cancel c]
    rw [← this, expo_pow ht (by omega)]
    omega
  · rw [← h, expo_pow ht (by omega)]
    omega

/-- Both bracketings have the same total number of carries. -/
theorem carry_cocycle (ht : ∀ q, q ∈ Subgroup.zpowers t) (x y z : Q) :
    carry ht y z + carry ht x (y * z) = carry ht x y + carry ht (x * y) z := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Q))
  have h1 := expo_mul ht y z
  have h2 := expo_mul ht x (y * z)
  have h3 := expo_mul ht x y
  have h4 := expo_mul ht (x * y) z
  rw [mul_assoc] at h4
  rw [mul_add, mul_add]
  omega

/-- The carry cocycle `f_a`, for `a` fixed by `Q`, as a homomorphism in `a`. -/
def carryCocycle (ht : ∀ q, q ∈ Subgroup.zpowers t) : fixed A t →+ Z2 Q A where
  toFun a := ⟨fun x y => carry ht x y • a.1, fun x => by
      have := expo_lt ht x
      constructor <;> simp [carry, expo_one, this], fun x y z => by
      rw [smul_comm, (fixed_iff ht a.1).1 a.2, ← add_smul, ← add_smul, carry_cocycle]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem carryCocycle_pow (ht : ∀ q, q ∈ Subgroup.zpowers t) (a : fixed A t) {i j : ℕ}
    (hi : i < Nat.card Q) (hj : j < Nat.card Q) :
    (carryCocycle ht a).1 (t ^ i) (t ^ j) = if Nat.card Q ≤ i + j then a.1 else 0 := by
  change carry ht _ _ • a.1 = _
  rw [carry, expo_pow ht hi, expo_pow ht hj]
  split_ifs <;> simp

/-- For `n ≥ 2` only the term `k = n - 1` contributes. -/
theorem phi_carry (ht : ∀ q, q ∈ Subgroup.zpowers t) (h2 : 2 ≤ Nat.card Q) (a : fixed A t) :
    phi t (carryCocycle ht a) = a := by
  apply Subtype.ext
  change ∑ k ∈ Ico 1 (Nat.card Q), (carryCocycle ht a).1 (t ^ k) t = a.1
  rw [sum_eq_single_of_mem (Nat.card Q - 1) (by rw [mem_Ico]; omega)]
  · have := carryCocycle_pow ht a (i := Nat.card Q - 1) (j := 1) (by omega) (by omega)
    rw [pow_one] at this
    rw [this, ite_eq_left (by omega)]
  · intro k hk hne
    rw [mem_Ico] at hk
    have := carryCocycle_pow ht a (i := k) (j := 1) (by omega) (by omega)
    rw [pow_one] at this
    rw [this, ite_eq_right (by omega)]

/-- If `n = 1`, the norm is the identity, so every fixed element is a norm. -/
theorem normRange_of_card_one (h1 : Nat.card Q = 1) (a : fixed A t) : a ∈ normRange A t :=
  ⟨a.1, by rw [norm, h1, partialNorm_one]; rfl⟩

theorem phi_carry_sub (ht : ∀ q, q ∈ Subgroup.zpowers t) (a : fixed A t) :
    phi t (carryCocycle ht a) - a ∈ normRange A t := by
  rcases Nat.lt_or_ge (Nat.card Q) 2 with h | h
  · exact normRange_of_card_one (by have := Nat.card_pos (α := Q); omega) _
  · rw [phi_carry ht h, sub_self]; exact zero_mem _

end Cyclic

end

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
