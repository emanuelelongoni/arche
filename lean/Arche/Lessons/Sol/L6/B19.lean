import Mathlib
import Arche.Lessons.Astra.NilpotentClassTwo1.Power

/-!
Certificates for the worked solutions of exercises 13 to 17 on groups of class two and of
exercises 1 to 3 on commutator calculus.
-/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L6.B19

open Subgroup
open scoped commutatorElement

/-! ### Commutator calculus -/

section Calculus

variable {G : Type*} [Group G]

/-- `x⁻¹ y⁻¹ x y`. -/
def cm (x y : G) : G := x⁻¹ * y⁻¹ * x * y

/-- `y⁻¹ x y`. -/
def cj (x y : G) : G := y⁻¹ * x * y

/-- x.grp.nilpotent.commutator-calculus.02.solution -/
theorem rules (x y z g : G) :
    cm x y * cm y x = 1 ∧ cm y x = (cm x y)⁻¹ ∧
    cm (x * y) z = cj (cm x z) y * cm y z ∧
    cm x (y * z) = cm x z * cj (cm x y) z ∧
    x * cm x y = cj x y ∧
    cj (cm x y) g = cm (cj x g) (cj y g) ∧
    cm x⁻¹ y = (cj (cm x y) x⁻¹)⁻¹ ∧
    cm x y⁻¹ = (cj (cm x y) y⁻¹)⁻¹ := by
  unfold cm cj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> group

/-- `x y x⁻¹ y⁻¹`. -/
def cr (x y : G) : G := x * y * x⁻¹ * y⁻¹

/-- `g a g⁻¹`. -/
def lc (g a : G) : G := g * a * g⁻¹

/-- `((x, y), z)`. -/
def cr3 (x y z : G) : G := cr (cr x y) z

end Calculus

open Equiv in
/-- x.grp.nilpotent.commutator-calculus.03.solution -/
theorem hall_witt_other_notation :
    (∀ (G : Type*) [Group G] (x y z : G),
      lc y (cr3 y⁻¹ x z) * lc z (cr3 z⁻¹ y x) * lc x (cr3 x⁻¹ z y) = 1) ∧
    (∀ (G : Type*) [Group G] (x y z : G),
      lc x (cr y (cr x⁻¹ z)) * lc z (cr x (cr z⁻¹ y)) * lc y (cr z (cr y⁻¹ x)) = 1 ∧
      cr y (cr x⁻¹ z) = (cr3 x⁻¹ z y)⁻¹ ∧ (lc x (cr y (cr x⁻¹ z)))⁻¹ = lc x (cr3 x⁻¹ z y)) ∧
    (∀ (G : Type*) [Group G] (x y z : G),
      lc y (cr3 x x z) = 1 ∧ lc z (cr3 y y x) = 1 ∧ lc x (cr3 z z y) = 1) ∧
    (∀ a ∈ ([swap 0 3, swap 1 3, swap 2 3] : List (Perm (Fin 4))),
      ∀ b ∈ ([swap 0 3, swap 1 3, swap 2 3] : List (Perm (Fin 4))),
      ∀ c ∈ ([swap 0 3, swap 1 3, swap 2 3] : List (Perm (Fin 4))),
      a ≠ b → a ≠ c → b ≠ c → a⁻¹ = a ∧ cr3 a b c ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ x y z
    unfold lc cr3 cr; group
  · intro G _ x y z
    refine ⟨?_, ?_, ?_⟩ <;> · simp only [lc, cr3, cr]; group
  · intro G _ x y z
    refine ⟨?_, ?_, ?_⟩ <;> · simp only [lc, cr3, cr]; group
  · simp only [cr3, cr]; decide +kernel

/-- The integer upper unitriangular `3 × 3` matrices, and more generally the Heisenberg group. -/
@[ext] structure Heis (R : Type*) where
  a : R
  b : R
  c : R
deriving DecidableEq

namespace Heis

variable {R : Type*} [CommRing R]

instance : Mul (Heis R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One (Heis R) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis R) := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem mul_def (x y : Heis R) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
theorem one_def : (1 : Heis R) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (x : Heis R) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

instance : Group (Heis R) where
  mul_assoc x y z := by ext <;> simp only [mul_def] <;> ring
  one_mul x := by ext <;> simp [mul_def, one_def]
  mul_one x := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel x := by ext <;> simp [mul_def, one_def, inv_def]

def equivProd (R : Type*) : R × R × R ≃ Heis R where
  toFun t := ⟨t.1, t.2.1, t.2.2⟩
  invFun x := (x.a, x.b, x.c)
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype R] [DecidableEq R] : Fintype (Heis R) := Fintype.ofEquiv _ (equivProd R)

/-- The matrix of an element. -/
def mat (x : Heis R) : Matrix (Fin 3) (Fin 3) R := !![1, x.a, x.c; 0, 1, x.b; 0, 0, 1]

theorem mat_mul (x y : Heis R) : mat (x * y) = mat x * mat y := by
  unfold mat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem mat_injective : Function.Injective (mat (R := R)) := by
  intro x y h
  ext
  · simpa [mat] using congrFun (congrFun h 0) 1
  · simpa [mat] using congrFun (congrFun h 1) 2
  · simpa [mat] using congrFun (congrFun h 0) 2

end Heis

open Equiv.Perm in
/-- x.grp.nilpotent.commutator-calculus.01.solution -/
theorem three_elements :
    (let x : Equiv.Perm (Fin 4) := Equiv.swap 0 1
     let y : Equiv.Perm (Fin 4) := Equiv.swap 1 2
     let z : Equiv.Perm (Fin 4) := c[0, 1, 2, 3]
     cj (cm (cm x y⁻¹) z) y = c[0, 3, 1] ∧
     cj (cm (cm y z⁻¹) x) z = c[0, 2, 3] ∧
     cj (cm (cm z x⁻¹) y) x = c[0, 1, 2] ∧
     (c[0, 3, 1] * c[0, 2, 3] * c[0, 1, 2] : Equiv.Perm (Fin 4)) = 1) ∧
    (∀ z : Heis ℤ,
     let x : Heis ℤ := ⟨1, 0, 0⟩
     let y : Heis ℤ := ⟨0, 1, 0⟩
     cj (cm (cm x y⁻¹) z) y = 1 ∧ cj (cm (cm y z⁻¹) x) z = 1 ∧ cj (cm (cm z x⁻¹) y) x = 1) ∧
    (∀ g : Heis ℤ, Heis.mat g = !![1, g.a, g.c; 0, 1, g.b; 0, 0, 1]) ∧
    (∀ g h : Heis ℤ, Heis.mat (g * h) = Heis.mat g * Heis.mat h) ∧
    Function.Injective (Heis.mat (R := ℤ)) := by
  refine ⟨by unfold cm cj; decide, ?_, fun _ => rfl, Heis.mat_mul, Heis.mat_injective⟩
  intro z
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext <;> simp only [cm, cj, Heis.mul_def, Heis.inv_def, Heis.one_def] <;> ring

/-! ### Exercise 13 -/

abbrev Q8 := QuaternionGroup 2

lemma normal_of_pow {G : Type*} [Group G] (h : ∀ x g : G, ∃ m : Fin 12, g * x * g⁻¹ = x ^ (m : ℕ))
    (H : Subgroup G) : H.Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨m, hm⟩ := h x g
  rw [hm]; exact H.pow_mem hx _

/-- x.grp.nilpotent.class-two.13.solution -/
theorem subgroups_of_q8_products :
    (∀ H : Subgroup (Q8 × Multiplicative (ZMod 2)), H.Normal) ∧
    (∀ H : Subgroup (Q8 × Multiplicative (ZMod 3)), H.Normal) ∧
    (∃ H : Subgroup (Q8 × Multiplicative (ZMod 4)), ¬ H.Normal) := by
  refine ⟨normal_of_pow (by decide +kernel), normal_of_pow (by decide +kernel), ?_⟩
  let x : Q8 × Multiplicative (ZMod 4) := (QuaternionGroup.a 1, Multiplicative.ofAdd 1)
  let g : Q8 × Multiplicative (ZMod 4) := (QuaternionGroup.xa 0, 1)
  refine ⟨zpowers x, fun hn => ?_⟩
  have h := hn.conj_mem x (mem_zpowers x) g
  have hf : IsOfFinOrder x := isOfFinOrder_of_finite x
  rw [← hf.mem_powers_iff_mem_zpowers, hf.mem_powers_iff_mem_range_orderOf] at h
  have ho : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one (by decide)
  have h4 : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) ho
  obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp h
  have hk4 : k < 4 := lt_of_lt_of_le (Finset.mem_range.mp hk) h4
  have key : ∀ i : Fin 4, x ^ (i : ℕ) ≠ g * x * g⁻¹ := by decide
  exact key ⟨k, hk4⟩ hk'

/-! ### Exercise 14 -/

section PowerMaps

open Arche.Lessons.Astra.NilpotentClassTwo1.Power

/-- `x ↦ x ^ n` is an endomorphism. -/
def E (G : Type*) [Group G] (n : ℤ) : Prop := ∀ x y : G, (x * y) ^ n = x ^ n * y ^ n

lemma E_iff_isPowerEndo (G : Type*) [Group G] (n : ℤ) : E G n ↔ IsPowerEndo G n :=
  ⟨fun h => ⟨MonoidHom.mk' (fun x : G => x ^ n) h, fun _ => rfl⟩,
   fun ⟨f, hf⟩ x y => by rw [← hf, ← hf, ← hf, map_mul]⟩

/-- The group of maps `x ↦ (1 + 3k) x + b` of `ℤ/9`. -/
@[ext] structure M27 where
  k : ZMod 3
  b : ZMod 9
deriving DecidableEq

def M27.u (k : ZMod 3) : ZMod 9 := 1 + 3 * (k.val : ZMod 9)

instance : Mul M27 := ⟨fun x y => ⟨x.k + y.k, x.b + M27.u x.k * y.b⟩⟩
instance : One M27 := ⟨⟨0, 0⟩⟩
instance : Inv M27 := ⟨fun x => ⟨-x.k, -(M27.u (-x.k) * x.b)⟩⟩

def M27.equivProd : ZMod 3 × ZMod 9 ≃ M27 where
  toFun t := ⟨t.1, t.2⟩
  invFun x := (x.k, x.b)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype M27 := Fintype.ofEquiv _ M27.equivProd

instance : Group M27 where
  mul_assoc x y z := by
    have h : ∀ k l : ZMod 3, M27.u (k + l) = M27.u k * M27.u l := by decide
    refine M27.ext (add_assoc _ _ _) ?_
    change x.b + M27.u x.k * y.b + M27.u (x.k + y.k) * z.b
      = x.b + M27.u x.k * (y.b + M27.u y.k * z.b)
    rw [h]; ring
  one_mul := by
    have : ∀ x : M27, (1 : M27) * x = x := by decide +kernel
    exact this
  mul_one := by
    have : ∀ x : M27, x * (1 : M27) = x := by decide +kernel
    exact this
  inv_mul_cancel := by
    have : ∀ x : M27, x⁻¹ * x = (1 : M27) := by decide +kernel
    exact this

lemma card_derived {G : Type*} [Group G] (g a b : G) (hg : ⁅a, b⁆ = g)
    (h : ∀ x y : G, ∃ k : Fin 3, ⁅x, y⁆ = g ^ (k : ℕ)) :
    Nat.card (_root_.commutator G) = orderOf g := by
  have : _root_.commutator G = zpowers g := by
    apply le_antisymm
    · rw [commutator_eq_closure, closure_le]
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨k, hk⟩ := h x y
      rw [hk]; exact pow_mem (mem_zpowers g) _
    · rw [zpowers_le, ← hg, _root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  rw [this, Nat.card_zpowers]

lemma table (G : Type*) [Group G] (q : ℤ) (L : List ℕ)
    (h : ∀ n : Fin 10, (∀ x y : G, (x * y) ^ (n : ℕ) = x ^ (n : ℕ) * y ^ (n : ℕ)) ↔ (n : ℕ) ∈ L)
    (hq : ∀ n : Fin 10, (n : ℕ) ∈ L ↔ q ∣ ((n : ℕ) : ℤ) * (((n : ℕ) : ℤ) - 1) / 2) :
    ∀ n : ℕ, n ≤ 9 → (E G n ↔ n ∈ L) ∧ (E G n ↔ q ∣ (n : ℤ) * ((n : ℤ) - 1) / 2) := by
  intro n hn
  have h1 : E G n ↔ n ∈ L := by
    simpa only [E, zpow_natCast] using h ⟨n, by omega⟩
  exact ⟨h1, h1.trans (hq ⟨n, by omega⟩)⟩

lemma not_nil_s3 : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro h
  have hc : center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [mem_bot]
    rw [mem_center_iff] at hg
    have key : ∀ g : Equiv.Perm (Fin 3), (∀ h, h * g = g * h) → g = 1 := by decide
    exact key g hg
  have hu : ∀ n, upperCentralSeries (Equiv.Perm (Fin 3)) n = ⊥ := by
    intro n
    induction n with
    | zero => exact upperCentralSeries_zero _
    | succ n ih =>
      rw [eq_bot_iff]
      intro g hg
      rw [mem_upperCentralSeries_succ_iff] at hg
      rw [← hc, mem_center_iff]
      intro k
      have := hg k
      rw [ih, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this.symm
  obtain ⟨n, hn⟩ := h.nilpotent'
  have key : ∀ g : Equiv.Perm (Fin 3), g = 1 := by
    intro g
    have : g ∈ upperCentralSeries (Equiv.Perm (Fin 3)) n := by rw [hn]; exact mem_top g
    rwa [hu, mem_bot] at this
  exact absurd (key (Equiv.swap 0 1)) (by decide)

lemma E_s3 (n : ℤ) : E (Equiv.Perm (Fin 3)) n ↔ n % 6 = 0 ∨ n % 6 = 1 := by
  have h6 : ∀ x : Equiv.Perm (Fin 3), x ^ 6 = 1 := by decide
  have hm : ∀ x : Equiv.Perm (Fin 3), x ^ n = x ^ (n % 6).toNat := by
    intro x
    have h0 : 0 ≤ n % 6 := Int.emod_nonneg _ (by norm_num)
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    conv_lhs => rw [← Int.emod_add_mul_ediv n 6]
    have : x ^ (6 : ℤ) = 1 := by exact_mod_cast h6 x
    rw [zpow_add, zpow_mul, this, one_zpow, mul_one]
  unfold E
  simp only [hm]
  have h0 : 0 ≤ n % 6 := Int.emod_nonneg _ (by norm_num)
  have h1 : n % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
  have key : ∀ k : Fin 6, (∀ x y : Equiv.Perm (Fin 3), (x * y) ^ (k : ℕ) = x ^ (k : ℕ) * y ^ (k : ℕ))
      ↔ (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by decide
  rw [key ⟨(n % 6).toNat, by omega⟩]
  change (n % 6).toNat = 0 ∨ (n % 6).toNat = 1 ↔ _
  omega

lemma crit (G : Type*) [Group G] [Group.IsNilpotent G] (h : Group.nilpotencyClass G ≤ 2) (n : ℤ) :
    E G n ↔ ∀ g ∈ _root_.commutator G, g ^ (n * (n - 1) / 2) = 1 :=
  (E_iff_isPowerEndo G n).trans (criterion h n)

/-- x.grp.nilpotent.class-two.14.solution -/
theorem power_maps :
    (∀ n : ℕ, n ≤ 9 → (E (DihedralGroup 4) n ↔ n ∈ [0, 1, 4, 5, 8, 9]) ∧
      (E (DihedralGroup 4) n ↔ (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) / 2)) ∧
    (∀ n : ℕ, n ≤ 9 → (E (QuaternionGroup 2) n ↔ n ∈ [0, 1, 4, 5, 8, 9]) ∧
      (E (QuaternionGroup 2) n ↔ (2 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) / 2)) ∧
    (∀ n : ℕ, n ≤ 9 → (E (Heis (ZMod 3)) n ↔ n ∈ [0, 1, 3, 4, 6, 7, 9]) ∧
      (E (Heis (ZMod 3)) n ↔ (3 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) / 2)) ∧
    (∀ n : ℕ, n ≤ 9 → (E M27 n ↔ n ∈ [0, 1, 3, 4, 6, 7, 9]) ∧
      (E M27 n ↔ (3 : ℤ) ∣ (n : ℤ) * ((n : ℤ) - 1) / 2)) ∧
    (Nat.card (_root_.commutator (DihedralGroup 4)) = 2 ∧
      Nat.card (_root_.commutator (QuaternionGroup 2)) = 2 ∧
      Nat.card (_root_.commutator (Heis (ZMod 3))) = 3 ∧
      Nat.card (_root_.commutator M27) = 3) ∧
    ((∃ x : M27, x ^ 3 ≠ 1) ∧ (∃ x : M27, x ^ 6 ≠ 1) ∧ (∀ x : M27, x ^ 9 = 1)) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G], Group.nilpotencyClass G ≤ 2 → ∀ n : ℤ,
      E G n ↔ ∀ g ∈ _root_.commutator G, g ^ (n * (n - 1) / 2) = 1) ∧
    (∀ n : ℤ, E (Equiv.Perm (Fin 3)) n ↔ n % 6 = 0 ∨ n % 6 = 1) ∧
    (∀ n : ℕ, n ≤ 6 → (E (Equiv.Perm (Fin 3)) n ↔ n = 0 ∨ n = 1 ∨ n = 6)) ∧
    ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
    (∀ q : ℤ, ¬ ∀ n : ℤ, E (Equiv.Perm (Fin 3)) n ↔ q ∣ n * (n - 1) / 2) ∧
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G], Group.nilpotencyClass G ≤ 2 →
      (∀ n : ℤ, E G n → E G (1 - n)) ∧
      (∀ m : ℤ, (∀ g ∈ _root_.commutator G, g ^ m = 1) →
        (∀ n : ℤ, E G n → E G (n + 2 * m)) ∧ (Odd m → ∀ n : ℤ, E G n → E G (n + m))) ∧
      ((∀ m : ℤ, m ≠ 0 → ∃ g ∈ _root_.commutator G, g ^ m ≠ 1) →
        ∀ n : ℤ, E G n ↔ n = 0 ∨ n = 1)) ∧
    (∀ m : ℤ, m ≠ 0 → ∃ g ∈ _root_.commutator (Heis ℤ), g ^ m ≠ 1) := by
  have half : ∀ a : ℤ, 2 * (a * (a - 1) / 2) = a * (a - 1) := fun a =>
    Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self a)
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun G _ _ h n => crit G h n, E_s3, ?_, not_nil_s3, ?_, ?_, ?_⟩
  · exact table _ 2 _ (by decide +kernel) (by decide)
  · exact table _ 2 _ (by decide +kernel) (by decide)
  · exact table _ 3 _ (by decide +kernel) (by decide)
  · exact table _ 3 _ (by decide +kernel) (by decide)
  · rw [card_derived (DihedralGroup.r 2 : DihedralGroup 4) (DihedralGroup.r 1) (DihedralGroup.sr 0)
      (by decide) (by decide +kernel)]
    exact orderOf_eq_prime (by decide) (by decide)
  · rw [card_derived (QuaternionGroup.a 2 : QuaternionGroup 2) (QuaternionGroup.a 1)
      (QuaternionGroup.xa 0) (by decide) (by decide +kernel)]
    exact orderOf_eq_prime (by decide) (by decide)
  · rw [card_derived (⟨0, 0, 1⟩ : Heis (ZMod 3)) ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
      (by decide) (by decide +kernel)]
    exact orderOf_eq_prime (by decide) (by decide)
  · rw [card_derived (⟨0, 3⟩ : M27) ⟨1, 0⟩ ⟨0, 1⟩ (by decide +kernel) (by decide +kernel)]
    exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  · exact ⟨⟨0, 1⟩, by decide +kernel⟩
  · exact ⟨⟨0, 1⟩, by decide +kernel⟩
  · decide +kernel
  · intro n hn
    rw [E_s3]; omega
  · intro q h
    have h6 := (h 6).mp ((E_s3 6).mpr (by norm_num))
    have h7 := (h 7).mp ((E_s3 7).mpr (by norm_num))
    norm_num at h6 h7
    have h3 : q ∣ 3 := by
      have := dvd_sub (dvd_mul_of_dvd_right h6 3) (dvd_mul_of_dvd_right h7 2)
      norm_num at this; exact this
    have := (E_s3 3).mp ((h 3).mpr (by norm_num; exact h3))
    omega
  · intro G _ _ hc
    have kill : ∀ (a b : ℤ), a ∣ b → ∀ g : G, g ^ a = 1 → g ^ b = 1 := by
      rintro a b ⟨c, rfl⟩ g hg
      rw [zpow_mul, hg, one_zpow]
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      rw [crit G hc] at hn ⊢
      have : (1 - n) * (1 - n - 1) / 2 = n * (n - 1) / 2 := by
        congr 1; ring
      rwa [this]
    · intro m hm
      constructor
      · intro n hn
        rw [crit G hc] at hn ⊢
        intro g hg
        have : (n + 2 * m) * (n + 2 * m - 1) / 2 = n * (n - 1) / 2 + m * (2 * n + 2 * m - 1) := by
          have h1 := half (n + 2 * m)
          have h2 := half n
          have : (n + 2 * m) * (n + 2 * m - 1)
              = n * (n - 1) + 2 * (m * (2 * n + 2 * m - 1)) := by ring
          omega
        rw [this, zpow_add, hn g hg, one_mul]
        exact kill m _ (dvd_mul_right _ _) g (hm g hg)
      · rintro ⟨t, ht⟩ n hn
        rw [crit G hc] at hn ⊢
        intro g hg
        have : (n + m) * (n + m - 1) / 2 = n * (n - 1) / 2 + m * (n + t) := by
          have h1 := half (n + m)
          have h2 := half n
          have : (n + m) * (n + m - 1) = n * (n - 1) + 2 * (m * (n + t)) := by rw [ht]; ring
          omega
        rw [this, zpow_add, hn g hg, one_mul]
        exact kill m _ (dvd_mul_right _ _) g (hm g hg)
    · intro hinf n
      rw [crit G hc]
      constructor
      · intro h
        by_contra hne
        rw [not_or] at hne
        have : n * (n - 1) / 2 ≠ 0 := by
          intro h0
          have := half n
          rw [h0, mul_zero] at this
          rcases mul_eq_zero.mp this.symm with h | h <;> omega
        obtain ⟨g, hg, hg'⟩ := hinf _ this
        exact hg' (h g hg)
      · rintro (rfl | rfl) g _ <;> norm_num
  · intro m hm
    refine ⟨⟨0, 0, 1⟩, ?_, ?_⟩
    · have : (⟨0, 0, 1⟩ : Heis ℤ) = ⁅(⟨1, 0, 0⟩ : Heis ℤ), ⟨0, 1, 0⟩⁆ := by
        rw [commutatorElement_def]
        ext <;> simp [Heis.mul_def, Heis.inv_def]
      rw [this, _root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    · let f : Multiplicative ℤ →* Heis ℤ := MonoidHom.mk' (fun t => ⟨0, 0, t.toAdd⟩)
        (fun s t => by ext <;> simp [Heis.mul_def])
      have : (⟨0, 0, 1⟩ : Heis ℤ) ^ m = ⟨0, 0, m⟩ := by
        have h := map_zpow f (Multiplicative.ofAdd 1) m
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h
        exact h.symm
      rw [this]
      intro h
      exact hm (congrArg Heis.c h)

end PowerMaps

/-! ### Exercises 15 and 17 -/

/-- The group of order `p ^ (2n+1)` made from the dot product. -/
@[ext] structure X (p n : ℕ) where
  u : Fin n → ZMod p
  v : Fin n → ZMod p
  w : ZMod p

namespace X

variable {p n : ℕ}

instance : Mul (X p n) := ⟨fun x y => ⟨x.u + y.u, x.v + y.v, x.w + y.w + x.u ⬝ᵥ y.v⟩⟩
instance : One (X p n) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (X p n) := ⟨fun x => ⟨-x.u, -x.v, -x.w + x.u ⬝ᵥ x.v⟩⟩

theorem mul_def (x y : X p n) : x * y = ⟨x.u + y.u, x.v + y.v, x.w + y.w + x.u ⬝ᵥ y.v⟩ := rfl
theorem one_def : (1 : X p n) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (x : X p n) : x⁻¹ = ⟨-x.u, -x.v, -x.w + x.u ⬝ᵥ x.v⟩ := rfl

instance : Group (X p n) where
  mul_assoc x y z := by
    refine X.ext (add_assoc _ _ _) (add_assoc _ _ _) ?_
    simp only [mul_def, add_dotProduct, dotProduct_add]; ring
  one_mul x := by
    refine X.ext (zero_add _) (zero_add _) ?_
    simp [mul_def, one_def]
  mul_one x := by
    refine X.ext (add_zero _) (add_zero _) ?_
    simp [mul_def, one_def]
  inv_mul_cancel x := by
    refine X.ext (neg_add_cancel _) (neg_add_cancel _) ?_
    simp [mul_def, one_def, inv_def]

def equivProd (p n : ℕ) : (Fin n → ZMod p) × (Fin n → ZMod p) × ZMod p ≃ X p n where
  toFun t := ⟨t.1, t.2.1, t.2.2⟩
  invFun x := (x.u, x.v, x.w)
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero p] : Fintype (X p n) := Fintype.ofEquiv _ (equivProd p n)

lemma commute_iff (x y : X p n) : x * y = y * x ↔ x.u ⬝ᵥ y.v = y.u ⬝ᵥ x.v := by
  constructor
  · intro h
    have := congrArg X.w h
    simp only [mul_def] at this
    linear_combination this
  · intro h
    refine X.ext (add_comm _ _) (add_comm _ _) ?_
    simp only [mul_def]
    linear_combination h

variable (p n) in
def omega : LinearMap.BilinForm (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
  LinearMap.mk₂ (ZMod p) (fun a b => a.1 ⬝ᵥ b.2 - b.1 ⬝ᵥ a.2)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring)
    (fun t a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)
    (fun a b c => by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]; ring)
    (fun t a b => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring)

lemma omega_apply (a b : (Fin n → ZMod p) × (Fin n → ZMod p)) :
    omega p n a b = a.1 ⬝ᵥ b.2 - b.1 ⬝ᵥ a.2 := rfl

lemma omega_refl : (omega p n).IsRefl := by
  intro a b h
  rw [omega_apply] at h ⊢
  linear_combination -h

lemma omega_nondeg : (omega p n).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (B := omega p n) omega_refl).2 ?_
  intro a h
  have h1 : a.1 = 0 := by
    funext i
    have := h (0, Pi.single i 1)
    simpa [omega_apply, dotProduct_single] using this
  have h2 : a.2 = 0 := by
    funext i
    have := h (Pi.single i 1, 0)
    simpa [omega_apply, single_dotProduct] using this
  exact Prod.ext h1 h2

end X

/-- x.grp.nilpotent.class-two.15.solution -/
theorem largest_abelian (p n : ℕ) [Fact p.Prime] :
    (∃ H : Subgroup (X p n), IsMulCommutative H ∧ Nat.card H = p ^ (n + 1)) ∧
    (∀ H : Subgroup (X p n), IsMulCommutative H → Nat.card H ≤ p ^ (n + 1)) ∧
    Nat.card (X p n) = p ^ (2 * n + 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · let L : Subgroup (X p n) :=
      { carrier := {x | x.v = 0}
        one_mem' := rfl
        mul_mem' := fun {a b} (ha : a.v = 0) (hb : b.v = 0) => by
          change a.v + b.v = 0
          rw [ha, hb, add_zero]
        inv_mem' := fun {a} (ha : a.v = 0) => by
          change -a.v = 0
          rw [ha, neg_zero] }
    refine ⟨L, ?_, ?_⟩
    · refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
      change a.1 * b.1 = b.1 * a.1
      have ha : a.1.v = 0 := a.2
      have hb : b.1.v = 0 := b.2
      rw [X.commute_iff, ha, hb]; simp
    · let e : (Fin n → ZMod p) × ZMod p ≃ L :=
        { toFun := fun t => ⟨⟨t.1, 0, t.2⟩, rfl⟩
          invFun := fun x => (x.1.u, x.1.w)
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (X.ext rfl (show (0 : Fin n → ZMod p) = x.1.v from x.2.symm) rfl) }
      rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_succ]
  · intro H hH
    let S : AddSubgroup ((Fin n → ZMod p) × (Fin n → ZMod p)) :=
      { carrier := {a | ∃ x ∈ H, (x.u, x.v) = a}
        zero_mem' := ⟨1, H.one_mem, rfl⟩
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x * y, H.mul_mem hx hy, rfl⟩
        neg_mem' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨x⁻¹, H.inv_mem hx, rfl⟩ }
    let V := AddSubgroup.toZModSubmodule p S
    have hV : V ≤ (X.omega p n).orthogonal V := by
      rintro a ⟨x, hx, rfl⟩
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      rintro b ⟨y, hy, rfl⟩
      have c : y * x = x * y := by
        have := hH.is_comm.comm (⟨y, hy⟩ : H) ⟨x, hx⟩
        exact congrArg Subtype.val this
      rw [X.commute_iff] at c
      change y.u ⬝ᵥ x.v - x.u ⬝ᵥ y.v = 0
      rw [c, sub_self]
    have h1 := Submodule.finrank_mono hV
    have h0 := LinearMap.BilinForm.finrank_orthogonal (B := X.omega p n) X.omega_nondeg V
    have h2 : Module.finrank (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)) = 2 * n := by
      rw [Module.finrank_prod, Module.finrank_fin_fun]; omega
    have h3 : Module.finrank (ZMod p) V ≤ n := by omega
    have h4 : Nat.card V ≤ p ^ n := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      exact Nat.pow_le_pow_right hp.pos h3
    have inj : Function.Injective (fun x : H => ((⟨(x.1.u, x.1.v), ⟨x.1, x.2, rfl⟩⟩ : V), x.1.w)) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      have h' := congrArg Subtype.val h.1
      exact Subtype.ext (X.ext (congrArg Prod.fst h') (congrArg Prod.snd h') h.2)
    have h5 := Nat.card_le_card_of_injective _ inj
    rw [Nat.card_prod, Nat.card_zmod] at h5
    rw [pow_succ]
    exact h5.trans (Nat.mul_le_mul_right _ h4)
  · rw [← Nat.card_congr (X.equivProd p n)]
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    rw [two_mul, pow_succ, pow_add, mul_assoc]

/-- x.grp.nilpotent.class-two.17.solution -/
theorem class_number (p n : ℕ) [Fact p.Prime] :
    Nat.card (ConjClasses (X p n)) = p ^ (2 * n) + p - 1 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := (Fin n → ZMod p) × (Fin n → ZMod p)
  let f : X p n → {a : A // a ≠ 0} ⊕ ZMod p := fun g =>
    if h : ((g.u, g.v) : A) = 0 then Sum.inr g.w else Sum.inl ⟨(g.u, g.v), h⟩
  have conj : ∀ c g : X p n, c * g * c⁻¹ = ⟨g.u, g.v, g.w + (c.u ⬝ᵥ g.v - g.u ⬝ᵥ c.v)⟩ := by
    intro c g
    refine X.ext ?_ ?_ ?_
    · simp [X.mul_def, X.inv_def]
    · simp [X.mul_def, X.inv_def]
    · simp only [X.mul_def, X.inv_def, add_dotProduct, dotProduct_neg]; ring
  have key : ∀ g h : X p n, IsConj g h ↔ f g = f h := by
    intro g h
    rw [isConj_iff]
    constructor
    · rintro ⟨c, rfl⟩
      rw [conj]
      by_cases h0 : ((g.u, g.v) : A) = 0
      · have hu : g.u = 0 := congrArg Prod.fst h0
        have hv : g.v = 0 := congrArg Prod.snd h0
        simp only [f, dite_eq_left h0, hu, hv]
        simp
      · simp only [f, dite_eq_right h0]
    · intro e
      by_cases h0 : ((g.u, g.v) : A) = 0
      · by_cases h1 : ((h.u, h.v) : A) = 0
        · simp only [f, dite_eq_left h0, dite_eq_left h1, Sum.inr.injEq] at e
          have hu : g.u = h.u := (congrArg Prod.fst h0).trans (congrArg Prod.fst h1).symm
          have hv : g.v = h.v := (congrArg Prod.snd h0).trans (congrArg Prod.snd h1).symm
          exact ⟨1, by rw [one_mul, inv_one, mul_one]; exact X.ext hu hv e⟩
        · simp only [f, dite_eq_left h0, dite_eq_right h1, reduceCtorEq] at e
      · by_cases h1 : ((h.u, h.v) : A) = 0
        · simp only [f, dite_eq_right h0, dite_eq_left h1, reduceCtorEq] at e
        · simp only [f, dite_eq_right h0, dite_eq_right h1] at e
          have e' := congrArg Subtype.val (Sum.inl.inj e)
          have hu : g.u = h.u := congrArg Prod.fst e'
          have hv : g.v = h.v := congrArg Prod.snd e'
          have : ∃ c : X p n, c.u ⬝ᵥ g.v - g.u ⬝ᵥ c.v = h.w - g.w := by
            by_cases hv0 : g.v = 0
            · have hu0 : g.u ≠ 0 := fun hu0 => h0 (Prod.ext hu0 hv0)
              obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
              have hi' : g.u i ≠ 0 := hi
              refine ⟨⟨0, Pi.single i (-(h.w - g.w) / g.u i), 0⟩, ?_⟩
              simp only [zero_dotProduct, dotProduct_single, zero_sub]
              field_simp
            · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
              have hi' : g.v i ≠ 0 := hi
              refine ⟨⟨Pi.single i ((h.w - g.w) / g.v i), 0, 0⟩, ?_⟩
              simp only [single_dotProduct, dotProduct_zero, sub_zero]
              field_simp
          obtain ⟨c, hc⟩ := this
          refine ⟨c, ?_⟩
          rw [conj, hc]
          exact X.ext hu hv (by simp)
  have surj : Function.Surjective f := by
    rintro (⟨a, ha⟩ | w)
    · exact ⟨⟨a.1, a.2, 0⟩, by simp only [f]; rw [dite_eq_right (show ((a.1, a.2) : A) ≠ 0 from ha)]⟩
    · exact ⟨⟨0, 0, w⟩, by simp only [f]; rw [dite_eq_left]; rfl⟩
  let F : ConjClasses (X p n) → {a : A // a ≠ 0} ⊕ ZMod p :=
    Quotient.lift f (fun g h e => (key g h).1 e)
  have Fbij : Function.Bijective F := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      intro e
      exact Quotient.sound ((key _ _).2 e)
    · intro y
      obtain ⟨g, hg⟩ := surj y
      exact ⟨Quotient.mk _ g, hg⟩
  rw [Nat.card_congr (Equiv.ofBijective F Fbij), Nat.card_sum, Nat.card_zmod]
  have hA : Nat.card A = p ^ (2 * n) := by
    simp only [A, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    rw [two_mul, pow_add]
  have hne : Nat.card {a : A // a ≠ 0} = p ^ (2 * n) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hA]
  rw [hne]
  have : 1 ≤ p ^ (2 * n) := Nat.one_le_pow _ _ hp.pos
  omega

/-! ### Exercise 16 -/

section Aut

variable (p : ℕ)

def proj (g : Heis (ZMod p)) : Fin 2 → ZMod p := ![g.a, g.b]

lemma proj_mul (g h : Heis (ZMod p)) : proj p (g * h) = proj p g + proj p h := by
  ext i; fin_cases i <;> simp [proj, Heis.mul_def]

lemma mem_center_heis (g : Heis (ZMod p)) : g ∈ center (Heis (ZMod p)) ↔ proj p g = 0 := by
  rw [mem_center_iff]
  constructor
  · intro h
    have h1 := congrArg Heis.c (h ⟨1, 0, 0⟩)
    have h2 := congrArg Heis.c (h ⟨0, 1, 0⟩)
    simp [Heis.mul_def] at h1 h2
    have ha : g.a = 0 := h2
    have hb : g.b = 0 := h1
    ext i; fin_cases i <;> simp [proj, ha, hb]
  · intro h x
    have ha : g.a = 0 := congrFun h 0
    have hb : g.b = 0 := congrFun h 1
    ext <;> simp [Heis.mul_def, ha, hb, add_comm]

/-- `(a, b, c) ↦ (a, b, c + s a + t b)`. -/
def shear (s : Fin 2 → ZMod p) : MulAut (Heis (ZMod p)) where
  toFun g := ⟨g.a, g.b, g.c + s 0 * g.a + s 1 * g.b⟩
  invFun g := ⟨g.a, g.b, g.c - s 0 * g.a - s 1 * g.b⟩
  left_inv g := by ext <;> simp <;> ring
  right_inv g := by ext <;> simp <;> ring
  map_mul' g h := by ext <;> simp [Heis.mul_def] <;> ring

variable [Fact p.Prime]

def gx : Heis (ZMod p) := ⟨1, 0, 0⟩
def gy : Heis (ZMod p) := ⟨0, 1, 0⟩
def gz (c : ZMod p) : Heis (ZMod p) := ⟨0, 0, c⟩

instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

lemma gx_pow (k : ℕ) : gx p ^ k = ⟨(k : ZMod p), 0, 0⟩ := by
  induction k with
  | zero => ext <;> simp [Heis.one_def]
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [gx, Heis.mul_def]

lemma gy_pow (k : ℕ) : gy p ^ k = ⟨0, (k : ZMod p), 0⟩ := by
  induction k with
  | zero => ext <;> simp [Heis.one_def]
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [gy, Heis.mul_def]

lemma decomp (g : Heis (ZMod p)) :
    g = gx p ^ g.a.val * gy p ^ g.b.val * gz p (g.c - g.a * g.b) := by
  rw [gx_pow, gy_pow]
  ext <;> simp [gz, Heis.mul_def]

def mtx (α : MulAut (Heis (ZMod p))) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun i j => proj p (α (![gx p, gy p] j)) i

lemma proj_aut (α : MulAut (Heis (ZMod p))) (g : Heis (ZMod p)) :
    proj p (α g) = (mtx p α).mulVec (proj p g) := by
  let P : Heis (ZMod p) →* Multiplicative (Fin 2 → ZMod p) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (proj p g)) (fun g h => by rw [proj_mul]; rfl)
  have hz : proj p (α (gz p (g.c - g.a * g.b))) = 0 := by
    rw [← mem_center_heis]
    have h : gz p (g.c - g.a * g.b) ∈ center (Heis (ZMod p)) := by
      rw [mem_center_heis]; ext i; fin_cases i <;> simp [proj, gz]
    rw [mem_center_iff] at h ⊢
    intro x
    have := congrArg α (h (α.symm x))
    simpa using this
  have hpow : ∀ (x : Heis (ZMod p)) (k : ℕ), proj p (x ^ k) = k • proj p x := by
    intro x k
    exact map_pow P x k
  have e : proj p (α g) = g.a.val • proj p (α (gx p)) + g.b.val • proj p (α (gy p)) := by
    conv_lhs => rw [decomp p g]
    rw [map_mul, map_mul, map_pow, map_pow, proj_mul, proj_mul, hpow, hpow, hz, add_zero]
  rw [e]
  ext i
  have h1 : (mtx p α).mulVec (proj p g) i
      = proj p (α (gx p)) i * g.a + proj p (α (gy p)) i * g.b := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rfl
  rw [h1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

lemma proj_surj : Function.Surjective (proj p) := by
  intro v
  refine ⟨⟨v 0, v 1, 0⟩, ?_⟩
  ext i; fin_cases i <;> simp [proj]

lemma mtx_unique (α : MulAut (Heis (ZMod p))) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ g, proj p (α g) = M.mulVec (proj p g)) : mtx p α = M := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨g, rfl⟩ := proj_surj p v
  rw [← proj_aut, h]

def rhoM : MulAut (Heis (ZMod p)) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := mtx p
  map_one' := mtx_unique p 1 1 (fun g => by rw [Matrix.one_mulVec]; rfl)
  map_mul' α β := mtx_unique p (α * β) _ (fun g => by
    rw [← Matrix.mulVec_mulVec, ← proj_aut, ← proj_aut]; rfl)

def rho : MulAut (Heis (ZMod p)) →* GL (Fin 2) (ZMod p) := (rhoM p).toHomUnits

lemma rho_val (α : MulAut (Heis (ZMod p))) :
    ((rho p α : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = mtx p α := rfl

lemma rho_surj (hodd : p ≠ 2) : Function.Surjective (rho p) := by
  intro M
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hodd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  set A := (M : Matrix (Fin 2) (Fin 2) (ZMod p)) with hA
  set d := A 0 0 * A 1 1 - A 0 1 * A 1 0 with hd
  have hd0 : d ≠ 0 := by
    have := (Matrix.isUnit_iff_isUnit_det A).mp M.isUnit
    rw [Matrix.det_fin_two] at this
    exact this.ne_zero
  let φ : Heis (ZMod p) → Heis (ZMod p) := fun g =>
    ⟨A 0 0 * g.a + A 0 1 * g.b, A 1 0 * g.a + A 1 1 * g.b,
      d * (g.c - g.a * g.b / 2) + (A 0 0 * g.a + A 0 1 * g.b) * (A 1 0 * g.a + A 1 1 * g.b) / 2⟩
  have hm : ∀ g h, φ (g * h) = φ g * φ h := by
    intro g h
    ext
    · simp only [φ, Heis.mul_def]; ring
    · simp only [φ, Heis.mul_def]; ring
    · simp only [φ, Heis.mul_def, hd]; field_simp; ring
  have hinj : Function.Injective φ := by
    intro g h e
    have e1 := congrArg Heis.a e
    have e2 := congrArg Heis.b e
    have e3 := congrArg Heis.c e
    simp only [φ] at e1 e2 e3
    have ha : g.a = h.a := by
      apply mul_left_cancel₀ hd0
      rw [hd]; linear_combination A 1 1 * e1 - A 0 1 * e2
    have hb : g.b = h.b := by
      apply mul_left_cancel₀ hd0
      rw [hd]; linear_combination A 0 0 * e2 - A 1 0 * e1
    refine Heis.ext ha hb ?_
    rw [ha, hb] at e3
    have := mul_left_cancel₀ hd0 (add_right_cancel e3)
    exact sub_left_inj.mp this
  have : Finite (Heis (ZMod p)) := Finite.of_fintype _
  let α : MulAut (Heis (ZMod p)) :=
    { Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj) with map_mul' := hm }
  refine ⟨α, Units.ext ?_⟩
  rw [rho_val]
  refine mtx_unique p α A (fun g => ?_)
  change proj p (φ g) = _
  ext i
  fin_cases i <;> simp [proj, φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def kerHom : Multiplicative (Fin 2 → ZMod p) →* MulAut (Heis (ZMod p)) where
  toFun s := shear p s.toAdd
  map_one' := by
    refine MulEquiv.ext fun g => ?_
    ext <;> simp [shear]
  map_mul' s t := by
    refine MulEquiv.ext fun g => ?_
    change (⟨g.a, g.b, g.c + (s.toAdd 0 + t.toAdd 0) * g.a + (s.toAdd 1 + t.toAdd 1) * g.b⟩
      : Heis (ZMod p)) = ⟨g.a, g.b, g.c + t.toAdd 0 * g.a + t.toAdd 1 * g.b
        + s.toAdd 0 * g.a + s.toAdd 1 * g.b⟩
    ext <;> simp <;> ring

lemma kerHom_range : (kerHom p).range = (rho p).ker := by
  apply le_antisymm
  · rintro _ ⟨s, rfl⟩
    rw [MonoidHom.mem_ker]
    refine Units.ext ?_
    rw [rho_val]
    refine mtx_unique p _ 1 (fun g => ?_)
    rw [Matrix.one_mulVec]; rfl
  · intro α hα
    have h1 : mtx p α = 1 := by
      rw [← rho_val, MonoidHom.mem_ker.mp hα]; rfl
    have hp : ∀ g, proj p (α g) = proj p g := fun g => by
      rw [proj_aut, h1, Matrix.one_mulVec]
    have hax : (α (gx p)).a = 1 ∧ (α (gx p)).b = 0 :=
      ⟨congrFun (hp (gx p)) 0, congrFun (hp (gx p)) 1⟩
    have hay : (α (gy p)).a = 0 ∧ (α (gy p)).b = 1 :=
      ⟨congrFun (hp (gy p)) 0, congrFun (hp (gy p)) 1⟩
    set s := (α (gx p)).c with hs
    set t := (α (gy p)).c with ht
    have ex : α (gx p) = ⟨1, 0, s⟩ := Heis.ext hax.1 hax.2 rfl
    have ey : α (gy p) = ⟨0, 1, t⟩ := Heis.ext hay.1 hay.2 rfl
    have ez : ∀ c, α (gz p c) = gz p c := by
      have e1 : α (gz p 1) = gz p 1 := by
        have h : gx p * gy p = gy p * gx p * gz p 1 := by
          ext <;> simp [gx, gy, gz, Heis.mul_def]
        have h' := congrArg α h
        rw [map_mul, map_mul, map_mul, ex, ey] at h'
        have c1 := congrArg Heis.c h'
        have z0 : (α (gz p 1)).a = 0 := congrFun (hp (gz p 1)) 0
        have z1 : (α (gz p 1)).b = 0 := congrFun (hp (gz p 1)) 1
        refine Heis.ext z0 z1 ?_
        simp [Heis.mul_def, z1] at c1
        change _ = (1 : ZMod p)
        linear_combination -c1
      intro c
      have hc : gz p c = gz p 1 ^ c.val := by
        have : ∀ k : ℕ, gz p 1 ^ k = gz p k := by
          intro k
          induction k with
          | zero => ext <;> simp [gz, Heis.one_def]
          | succ k ih => rw [pow_succ, ih]; ext <;> simp [gz, Heis.mul_def]
        rw [this, ZMod.natCast_zmod_val]
      rw [hc, map_pow, e1]
    refine ⟨Multiplicative.ofAdd ![s, t], ?_⟩
    have pow1 : ∀ k : ℕ, (⟨1, 0, s⟩ : Heis (ZMod p)) ^ k = ⟨k, 0, k * s⟩ := by
      intro k
      induction k with
      | zero => ext <;> simp [Heis.one_def]
      | succ k ih => rw [pow_succ, ih]; ext <;> simp [Heis.mul_def]; ring
    have pow2 : ∀ k : ℕ, (⟨0, 1, t⟩ : Heis (ZMod p)) ^ k = ⟨0, k, k * t⟩ := by
      intro k
      induction k with
      | zero => ext <;> simp [Heis.one_def]
      | succ k ih => rw [pow_succ, ih]; ext <;> simp [Heis.mul_def]; ring
    refine MulEquiv.ext fun g => ?_
    conv_rhs => rw [decomp p g]
    rw [map_mul, map_mul, map_pow, map_pow, ex, ey, ez, pow1, pow2]
    change (⟨g.a, g.b, g.c + s * g.a + t * g.b⟩ : Heis (ZMod p)) = _
    ext <;> simp [gz, Heis.mul_def] <;> ring

lemma kerHom_inj : Function.Injective (kerHom p) := by
  intro s t h
  have h1 := congrArg Heis.c (DFunLike.congr_fun h (gx p))
  have h2 := congrArg Heis.c (DFunLike.congr_fun h (gy p))
  change (gx p).c + s.toAdd 0 * (gx p).a + s.toAdd 1 * (gx p).b
    = (gx p).c + t.toAdd 0 * (gx p).a + t.toAdd 1 * (gx p).b at h1
  change (gy p).c + s.toAdd 0 * (gy p).a + s.toAdd 1 * (gy p).b
    = (gy p).c + t.toAdd 0 * (gy p).a + t.toAdd 1 * (gy p).b at h2
  simp [gx, gy] at h1 h2
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i
  · exact h1
  · exact h2

end Aut

/-- x.grp.nilpotent.class-two.16.solution -/
theorem aut_of_heisenberg (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) :
    (∀ g, g ∈ center (Heis (ZMod p)) ↔ proj p g = 0) ∧
    Function.Surjective (proj p) ∧ (∀ g h, proj p (g * h) = proj p g + proj p h) ∧
    (∃ ρ : MulAut (Heis (ZMod p)) →* GL (Fin 2) (ZMod p),
      (∀ α g, proj p (α g) = (ρ α : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec (proj p g)) ∧
      Function.Surjective ρ ∧
      Nonempty (Multiplicative (Fin 2 → ZMod p) ≃* ρ.ker) ∧ Nat.card ρ.ker = p ^ 2) ∧
    Nat.card (MulAut (Heis (ZMod p))) = p ^ 2 * ((p ^ 2 - 1) * (p ^ 2 - p)) ∧
    Nat.card (MulAut (Heis (ZMod p))) = p ^ 3 * (p - 1) ^ 2 * (p + 1) ∧
    (p = 3 → Nat.card (MulAut (Heis (ZMod p))) = 432) := by
  have hp : p.Prime := Fact.out
  have e : Multiplicative (Fin 2 → ZMod p) ≃* (rho p).ker :=
    (MonoidHom.ofInjective (kerHom_inj p)).trans (MulEquiv.subgroupCongr (kerHom_range p))
  have hk : Nat.card (rho p).ker = p ^ 2 := by
    rw [← Nat.card_congr e.toEquiv]
    change Nat.card (Fin 2 → ZMod p) = p ^ 2
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hgl : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
    simp
  have hc : Nat.card (MulAut (Heis (ZMod p))) = p ^ 2 * ((p ^ 2 - 1) * (p ^ 2 - p)) := by
    rw [← Subgroup.card_mul_index (rho p).ker, hk, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr (rho_surj p hodd), Subgroup.card_top, hgl]
  refine ⟨mem_center_heis p, proj_surj p, proj_mul p,
    ⟨rho p, fun α g => proj_aut p α g, rho_surj p hodd, ⟨e⟩, hk⟩, hc, ?_, ?_⟩
  · rw [hc]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have h1 : (q + 1) ^ 2 - 1 = q * (q + 2) := by
      have : (q + 1) ^ 2 = q * (q + 2) + 1 := by ring
      omega
    have h2 : (q + 1) ^ 2 - (q + 1) = (q + 1) * q := by
      have : (q + 1) ^ 2 = (q + 1) * q + (q + 1) := by ring
      omega
    rw [h1, h2, Nat.add_sub_cancel]; ring
  · intro h3
    rw [hc, h3]; norm_num

end Arche.Lessons.Sol.L6.B19
