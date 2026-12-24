import Arche.Lessons.CountingInvolutions.SmallLattice
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
Two groups of order 27 with the same subgroup lattice. The group `X false` is the abelian group `G`
of the example, and `X true` is the nonabelian group `M`. The statements on elements and subgroups
are proved for both at once, with the parameter `t`.
-/

namespace Arche.Lessons.CountingInvolutions.SubgroupLattice

open Subgroup

/-! ### The groups and their elements -/

/-- The exponent `w` in the relation `y x y⁻¹ = x^w`. -/
def w (t : Bool) : ℕ := bif t then 4 else 1

/-- The element `x^i y^j`. -/
@[ext] structure X (t : Bool) where
  i : ZMod 9
  j : ZMod 3
deriving DecidableEq

/-- `w^j` modulo 9. -/
def tw (t : Bool) (j : ZMod 3) : ZMod 9 := (w t : ZMod 9) ^ j.val

lemma tw_add : ∀ t j k, tw t (j + k) = tw t j * tw t k := by decide
lemma tw_zero : ∀ t, tw t 0 = 1 := by decide

variable {t : Bool}

instance : Mul (X t) := ⟨fun g h => ⟨g.i + tw t g.j * h.i, g.j + h.j⟩⟩
instance : One (X t) := ⟨⟨0, 0⟩⟩
instance : Inv (X t) := ⟨fun g => ⟨-(tw t (-g.j) * g.i), -g.j⟩⟩
lemma mul_def (g h : X t) : g * h = ⟨g.i + tw t g.j * h.i, g.j + h.j⟩ := rfl
lemma one_def : (1 : X t) = ⟨0, 0⟩ := rfl
lemma inv_def (g : X t) : g⁻¹ = ⟨-(tw t (-g.j) * g.i), -g.j⟩ := rfl

instance : Group (X t) := Group.ofLeftAxioms
  (fun g h k => by simp only [mul_def, tw_add, X.mk.injEq]; constructor <;> ring)
  (fun g => by simp [mul_def, one_def, tw_zero])
  (fun g => by simp [mul_def, one_def, inv_def])

def equivProd : X t ≃ ZMod 9 × ZMod 3 :=
  ⟨fun g => (g.i, g.j), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Fintype (X t) := Fintype.ofEquiv _ equivProd.symm

lemma card_X : Nat.card (X t) = 27 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

variable (t) in
abbrev x : X t := ⟨1, 0⟩
variable (t) in
abbrev y : X t := ⟨0, 1⟩

/-- `x^m y^n` is the pair of `m` and `n`. -/
lemma normal_form (m n : ℕ) : x t ^ m * y t ^ n = ⟨m, n⟩ := by
  have hx (m : ℕ) : x t ^ m = ⟨m, 0⟩ := by
    induction m with
    | zero => simp [one_def]
    | succ m h => rw [pow_succ, h, mul_def]; simp [tw_zero]
  have hy (n : ℕ) : y t ^ n = ⟨0, n⟩ := by
    induction n with
    | zero => simp [one_def]
    | succ n h => rw [pow_succ, h, mul_def]; simp
  rw [hx, hy, mul_def]; simp

/-- `(x^i y^j)³ = x^{3i}`, because `1 + w^j + w^{2j} = 3` modulo 9. -/
lemma cube (g : X t) : g ^ 3 = ⟨3 * g.i, 0⟩ := by
  have s : ∀ t j, 1 + tw t j + tw t (j + j) = 3 := by decide
  have z : ∀ j : ZMod 3, j + j + j = 0 := by decide
  rw [pow_succ, pow_two, mul_def, mul_def]
  ext
  · show g.i + tw t g.j * g.i + tw t (g.j + g.j) * g.i = 3 * g.i
    rw [← s t g.j]; ring
  · exact z g.j

lemma ninth (g : X t) : g ^ 9 = 1 := by
  rw [show 9 = 3 * 3 from rfl, pow_mul, cube, cube, one_def]
  have : ∀ a : ZMod 9, 3 * (3 * a) = 0 := by decide
  exact X.ext (this _) rfl

/-- The relation `y x y⁻¹ = x^w`. -/
lemma twist : ∀ t, y t * x t * (y t)⁻¹ = x t ^ w t := by decide

/-! ### The presentations -/

/-- The relations `x⁹`, `y³` and `y x y⁻¹ = x^w`. -/
def rels (t : Bool) : Set (FreeGroup Bool) :=
  {.of false ^ 9, .of true ^ 3, .of true * .of false * (.of true)⁻¹ * (.of false ^ w t)⁻¹}

/-- The group with this presentation is `X t`, with the same generators. -/
theorem presentation : ∃ e : PresentedGroup (rels t) ≃* X t,
    e (.of false) = x t ∧ e (.of true) = y t := by
  let P := PresentedGroup (rels t)
  let a : P := .of false
  let b : P := .of true
  have ra : a ^ 9 = 1 := PresentedGroup.one_of_mem (rels := rels t) (.inl rfl)
  have rb : b ^ 3 = 1 := PresentedGroup.one_of_mem (rels := rels t) (.inr (.inl rfl))
  have rc : b * a * b⁻¹ = a ^ w t :=
    mul_inv_eq_one.mp (PresentedGroup.one_of_mem (rels := rels t) (.inr (.inr rfl)))
  let A (i : ZMod 9) : P := a ^ i.val
  let B (j : ZMod 3) : P := b ^ j.val
  have An (n : ℕ) : A n = a ^ n := by
    show a ^ ((n : ZMod 9).val) = _
    rw [ZMod.val_natCast, ← pow_eq_pow_mod n ra]
  have Bn (n : ℕ) : B n = b ^ n := by
    show b ^ ((n : ZMod 3).val) = _
    rw [ZMod.val_natCast, ← pow_eq_pow_mod n rb]
  have Aadd (i k : ZMod 9) : A (i + k) = A i * A k := by
    rw [← pow_add, ← An]; simp
  have Badd (i k : ZMod 3) : B (i + k) = B i * B k := by
    rw [← pow_add, ← Bn]; simp
  have conj (n : ℕ) (i : ZMod 9) : b ^ n * A i * (b ^ n)⁻¹ = A ((w t : ZMod 9) ^ n * i) := by
    induction n with
    | zero => simp
    | succ n h =>
      have one (i : ZMod 9) : b * A i * b⁻¹ = A (w t * i) := by
        show b * a ^ i.val * b⁻¹ = _
        rw [← conj_pow, rc, ← pow_mul, ← An]; simp
      calc b ^ (n + 1) * A i * (b ^ (n + 1))⁻¹ = b * (b ^ n * A i * (b ^ n)⁻¹) * b⁻¹ := by
            rw [pow_succ']; group
        _ = _ := by rw [h, one, pow_succ', mul_assoc]
  let g : X t →* P := MonoidHom.mk' (fun g => A g.i * B g.j) fun g h => by
    show A (g.i + tw t g.j * h.i) * B (g.j + h.j) = _
    rw [Aadd, Badd, tw, ← conj]
    simp only [B]; group
  have hr : ∀ r ∈ rels t, FreeGroup.lift (fun s => bif s then y t else x t) r = 1 := by
    rintro r (rfl | rfl | rfl)
    · simp only [map_pow, FreeGroup.lift_apply_of]; exact ninth _
    · simp only [map_pow, FreeGroup.lift_apply_of]; exact (cube _).trans (by simp [one_def])
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr (twist t)
  let f : P →* X t := PresentedGroup.toGroup hr
  have fa : f a = x t := PresentedGroup.toGroup.of hr
  have fb : f b = y t := PresentedGroup.toGroup.of hr
  refine ⟨f.toMulEquiv g ?_ ?_, fa, fb⟩
  · refine PresentedGroup.ext fun s => ?_
    cases s
    · show g (f a) = a
      rw [fa]; show a ^ 1 * b ^ 0 = a; simp
    · show g (f b) = b
      rw [fb]; show a ^ 0 * b ^ 1 = b; simp
  · refine MonoidHom.ext fun h => ?_
    show f (a ^ h.i.val * b ^ h.j.val) = h
    rw [map_mul, map_pow, map_pow, fa, fb, normal_form]
    simp

/-! ### The subgroups -/

/-- Names for ten subgroups. -/
inductive I
  | bot | top | V
  | A (n : Fin 4)
  | B (n : Fin 3)
deriving DecidableEq, Fintype

/-- The group `V` of the elements with `g³ = 1`. -/
def V (t : Bool) : Subgroup (X t) where
  carrier := {g | g ^ 3 = 1}
  one_mem' := one_pow 3
  mul_mem' := fun {g h} hg hh => by
    have hg : g ^ 3 = 1 := hg
    have hh : h ^ 3 = 1 := hh
    have k : ∀ (t : Bool) (a b : ZMod 9) (j : ZMod 3), 3 * a = 0 → 3 * b = 0 →
      3 * (a + tw t j * b) = 0 := by decide
    rw [cube] at hg hh
    show (g * h) ^ 3 = 1
    rw [cube]
    exact X.ext (k t _ _ _ (congrArg X.i hg) (congrArg X.i hh)) rfl
  inv_mem' := fun {g} hg => by
    show g⁻¹ ^ 3 = 1
    rw [inv_pow, show g ^ 3 = 1 from hg, inv_one]

/-- Generators of the four subgroups of order 3. -/
def ga (t : Bool) : Fin 4 → X t := ![x t ^ 3, y t, x t ^ 3 * y t, x t ^ 6 * y t]
/-- Generators of the three cyclic subgroups of order 9. -/
def gb (t : Bool) : Fin 3 → X t := ![x t, x t * y t, x t * y t ^ 2]

/-- The subgroup with a given name. -/
def name (t : Bool) : I → Subgroup (X t)
  | .bot => ⊥
  | .top => ⊤
  | .V => V t
  | .A n => zpowers (ga t n)
  | .B n => zpowers (gb t n)

/-- Generators of the named subgroups. -/
def gens (t : Bool) : I → List (X t)
  | .bot => []
  | .top => [x t, y t]
  | .V => [x t ^ 3, y t]
  | .A n => [ga t n]
  | .B n => [gb t n]

/-- The inclusions between the named subgroups. It does not depend on the group. -/
def table : I → I → Bool
  | .bot, _ => true
  | _, .top => true
  | .V, .V => true
  | .A _, .V => true
  | .A n, .A m => n = m
  | .A n, .B _ => n = 0
  | .B n, .B m => n = m
  | _, _ => false

lemma mem_zpow (g h : X t) : h ∈ zpowers g ↔ ∃ k : Fin 9, g ^ (k : ℕ) = h := by
  constructor
  · intro H
    obtain ⟨n, rfl⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr H
    exact ⟨⟨n % 9, Nat.mod_lt _ (by norm_num)⟩, (pow_eq_pow_mod n (ninth g)).symm⟩
  · rintro ⟨k, rfl⟩; exact pow_mem (mem_zpowers g) _

/-- A decidable form of the membership. -/
def P (t : Bool) : I → X t → Bool
  | .bot, g => g = 1
  | .top, _ => true
  | .V, g => g ^ 3 = 1
  | .A n, g => ∃ k : Fin 9, ga t n ^ (k : ℕ) = g
  | .B n, g => ∃ k : Fin 9, gb t n ^ (k : ℕ) = g

lemma mem_name (n : I) (g : X t) : g ∈ name t n ↔ P t n g = true := by
  cases n with
  | bot => simp [name, P]
  | top => simp [name, P]
  | V => simp only [P, decide_eq_true_eq]; rfl
  | A n => simp only [P, decide_eq_true_eq]; exact mem_zpow _ _
  | B n => simp only [P, decide_eq_true_eq]; exact mem_zpow _ _

/-- Every element of a named subgroup is a product of powers of the generators. -/
lemma le_iff_gens (n : I) (K : Subgroup (X t)) : name t n ≤ K ↔ ∀ g ∈ gens t n, g ∈ K := by
  constructor
  · intro h g hg
    apply h
    rw [mem_name]
    have : ∀ t n, ∀ g ∈ gens t n, P t n g = true := by decide
    exact this t n g hg
  · intro h
    cases n with
    | bot => exact bot_le
    | top =>
      intro g _
      have e := normal_form (t := t) g.i.val g.j.val
      simp only [ZMod.natCast_val, ZMod.cast_id', id_eq] at e
      rw [← show _ = g from e]
      exact mul_mem (pow_mem (h _ (by simp [gens])) _) (pow_mem (h _ (by simp [gens])) _)
    | V =>
      intro g hg
      have : ∀ t (g : X t), g ^ 3 = 1 → ∃ a b : Fin 3, (x t ^ 3) ^ (a : ℕ) * y t ^ (b : ℕ) = g := by
        decide
      obtain ⟨a, b, rfl⟩ := this t g hg
      exact mul_mem (pow_mem (h _ (by simp [gens])) _) (pow_mem (h _ (by simp [gens])) _)
    | A n => exact (zpowers_le.mpr (h _ (by simp [gens])))
    | B n => exact (zpowers_le.mpr (h _ (by simp [gens])))

/-- All inclusions between the named subgroups. -/
lemma inclusions (n m : I) : name t n ≤ name t m ↔ table n m = true := by
  rw [le_iff_gens]
  simp only [mem_name]
  revert t n m
  decide

lemma order3 {g : X t} (h : g ^ 3 = 1) (h1 : g ≠ 1) : orderOf g = 3 := by
  have := Fact.mk Nat.prime_three
  exact orderOf_eq_prime h h1

lemma order9 {g : X t} (h : g ^ 3 ≠ 1) : orderOf g = 9 := by
  have := Fact.mk Nat.prime_three
  exact orderOf_eq_prime_pow (p := 3) (n := 1) (by simpa using h) (ninth g)

lemma oa (n) : orderOf (ga t n) = 3 :=
  order3 (by revert t n; decide) (by revert t n; decide)
lemma ob (n) : orderOf (gb t n) = 9 := order9 (by revert t n; decide)

/-- The element `x^{3a} y^b`. -/
def f0 (t : Bool) (p : SmallLattice.C) : X t := x t ^ (3 * p.1.toAdd.val) * y t ^ p.2.toAdd.val

/-- `V ≅ C₃ × C₃`, by `(a,b) ↦ x^{3a} y^b`. -/
lemma V_iso (t : Bool) : Nonempty (SmallLattice.C ≃* V t) := by
  have hm : ∀ t p, f0 t p ^ 3 = 1 := by decide
  have mul : ∀ t p q, f0 t (p * q) = f0 t p * f0 t q := by decide
  have inj : ∀ t p q, f0 t p = f0 t q → p = q := by decide
  have sur : ∀ t (g : X t), g ^ 3 = 1 → ∃ p, f0 t p = g := by decide
  let f : SmallLattice.C →* V t :=
    MonoidHom.mk' (fun p => ⟨f0 t p, hm t p⟩) fun p q => Subtype.ext (mul t p q)
  refine ⟨MulEquiv.ofBijective f ⟨fun p q h => inj t p q (congrArg Subtype.val h), fun g => ?_⟩⟩
  obtain ⟨p, hp⟩ := sur t g.1 g.2
  exact ⟨p, Subtype.ext hp⟩

/-- The orders of the named subgroups. -/
def ord : I → ℕ
  | .bot => 1 | .top => 27 | .V => 9 | .A _ => 3 | .B _ => 9

lemma card_name (n : I) : Nat.card (name t n) = ord n := by
  cases n with
  | bot => exact card_bot
  | top => exact card_top.trans card_X
  | V => obtain ⟨e⟩ := V_iso t; exact (Nat.card_congr e.toEquiv).symm.trans SmallLattice.cardC
  | A n => exact (Nat.card_zpowers _).trans (oa n)
  | B n => exact (Nat.card_zpowers _).trans (ob n)

/-- Every subgroup is in the list. -/
lemma all (K : Subgroup (X t)) : ∃ n, name t n = K := by
  have d := card_subgroup_dvd_card K
  rw [card_X, show 27 = 3 ^ 3 from rfl, Nat.dvd_prime_pow Nat.prime_three] at d
  obtain ⟨m, hm, c⟩ := d
  interval_cases m
  · exact ⟨.bot, (card_eq_one.mp c).symm⟩
  · -- order 3
    have ne : K ≠ ⊥ := fun h => by rw [h, card_bot] at c; norm_num at c
    obtain ⟨k, hk, k1⟩ := (bot_or_exists_ne_one K).resolve_left ne
    have k3 : k ^ 3 = 1 := by
      have := pow_card_eq_one' (x := (⟨k, hk⟩ : K))
      rw [c] at this
      exact congrArg Subtype.val this
    have : ∀ t (k : X t), k ^ 3 = 1 → k ≠ 1 → ∃ n, ∃ i : Fin 9, ga t n ^ (i : ℕ) = k := by decide
    obtain ⟨n, hn⟩ := this t k k3 k1
    refine ⟨.A n, SmallLattice.prime_eq ?_ ?_ k1 ((mem_zpow _ _).mpr hn) hk⟩
    · rw [card_name]; exact Nat.prime_three
    · rw [c]; norm_num
  · -- order 9
    by_cases h : ∀ k ∈ K, k ^ 3 = 1
    · exact ⟨.V, (eq_of_le_of_card_ge (show K ≤ V t from h)
        (by rw [show Nat.card (V t) = 9 from card_name .V, c]; norm_num)).symm⟩
    · push Not at h
      obtain ⟨k, hk, k3⟩ := h
      have : ∀ t (k : X t), k ^ 3 ≠ 1 → ∃ n, ∃ i : Fin 9, gb t n ^ (i : ℕ) = k := by decide
      obtain ⟨n, hn⟩ := this t k k3
      have ck : Nat.card (zpowers k) = 9 := (Nat.card_zpowers k).trans (order9 k3)
      have e1 : zpowers k = K := eq_of_le_of_card_ge (zpowers_le.mpr hk) (by rw [ck, c]; norm_num)
      have e2 : zpowers k = name t (.B n) := eq_of_le_of_card_ge
        (zpowers_le.mpr ((mem_zpow _ _).mpr hn)) (by rw [ck, card_name]; rfl)
      exact ⟨.B n, e2.symm.trans e1⟩
  · exact ⟨.top, (eq_top_of_card_eq K (c.trans card_X.symm)).symm⟩

lemma name_bijective : Function.Bijective (name t) := by
  refine ⟨fun n m h => ?_, all⟩
  have : ∀ n m, table n m = true → table m n = true → n = m := by decide
  exact this n m ((inclusions n m).mp h.le) ((inclusions m n).mp h.ge)

end Arche.Lessons.CountingInvolutions.SubgroupLattice
