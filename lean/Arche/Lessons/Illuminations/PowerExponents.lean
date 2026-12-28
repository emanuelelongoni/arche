import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TFAE

/-!
# The exponents for which powers respect products

For a group `G` let `E G` be the set of integers `n` with `(x * y) ^ n = x ^ n * y ^ n` for all
`x, y`. This file certifies the atoms

* `grp.foundations.exponents-of-power-homomorphisms`, parts (a) to (d);
* `grp.foundations.exponents-that-force-commutativity`, the three equivalent statements;
* `grp.foundations.cube-law`, by the route of
  `grp.foundations.cube-law.proof-add-and-multiply-exponents`.

The arguments are those of the atoms. Departures are named where they occur.
-/

namespace Arche.Lessons.Illuminations.PowerExponents

/-- The set `E(G)` of `grp.foundations.exponents-of-power-homomorphisms`. -/
def E (G : Type*) [Group G] : Set ℤ := {n : ℤ | ∀ x y : G, (x * y) ^ n = x ^ n * y ^ n}

section Rules

variable {G : Type*} [Group G] {m n : ℤ}

/-- The number `1` belongs to `E(G)`. -/
theorem one_mem_E : (1 : ℤ) ∈ E G := fun x y => by simp

/-- `grp.foundations.shifted-power-law`, in the form used here: `(xy)^n = x (yx)^(n-1) y`.
Proved by conjugation, since `xy = x (yx) x⁻¹`. -/
theorem shifted_power (x y : G) (n : ℤ) : (x * y) ^ n = x * (y * x) ^ (n - 1) * y := by
  have h : x * y = x * (y * x) * x⁻¹ := by group
  rw [h, conj_zpow, zpow_sub_one]
  group

/-- `grp.foundations.exponents-of-power-homomorphisms` (a), products. -/
theorem mul_mem_E (hm : m ∈ E G) (hn : n ∈ E G) : m * n ∈ E G := fun x y => by
  rw [zpow_mul, hm x y, hn, ← zpow_mul, ← zpow_mul]

/-- `grp.foundations.exponents-of-power-homomorphisms` (a), one minus an exponent. -/
theorem one_sub_mem_E (hn : n ∈ E G) : 1 - n ∈ E G := by
  have key : ∀ x y : G, (y * x) ^ (n - 1) = x ^ (n - 1) * y ^ (n - 1) := fun x y => by
    have h := hn x y
    rw [shifted_power] at h
    have h' : x * (y * x) ^ (n - 1) * y = x * (x ^ (n - 1) * y ^ (n - 1)) * y := by
      rw [h]; group
    exact mul_left_cancel (mul_right_cancel h')
  intro y x
  have h := congrArg (·⁻¹) (key x y)
  simpa only [mul_inv_rev, ← zpow_neg, neg_sub] using h

/-- `grp.foundations.exponents-of-power-homomorphisms` (b): for `m, n ∈ E(G)` the sum `m + n`
belongs to `E(G)` exactly if every `m`-th power commutes with every `n`-th power. -/
theorem add_mem_E_iff (hm : m ∈ E G) (hn : n ∈ E G) :
    m + n ∈ E G ↔ ∀ x y : G, x ^ m * y ^ n = y ^ n * x ^ m := by
  have left (x y : G) : (x * y) ^ (m + n) = x ^ m * (y ^ m * x ^ n) * y ^ n := by
    rw [zpow_add, hm, hn]; group
  have right (x y : G) : x ^ (m + n) * y ^ (m + n) = x ^ m * (x ^ n * y ^ m) * y ^ n := by
    rw [zpow_add, zpow_add]; group
  constructor
  · intro h x y
    have h' := h y x
    rw [left, right] at h'
    exact mul_left_cancel (mul_right_cancel h')
  · intro h x y
    rw [left, right, h y x]

/-- `grp.foundations.exponents-of-power-homomorphisms` (c), first half: every `n`-th power
commutes with every `(n-1)`-th power. -/
theorem pow_comm_pow_sub_one (hn : n ∈ E G) (x y : G) :
    x ^ n * y ^ (n - 1) = y ^ (n - 1) * x ^ n := by
  have hsum : n + (1 - n) ∈ E G := by
    rw [add_sub_cancel]; exact one_mem_E
  have h := (add_mem_E_iff hn (one_sub_mem_E hn)).1 hsum x y⁻¹
  rwa [inv_zpow', neg_sub] at h

/-- `grp.foundations.exponents-of-power-homomorphisms` (c), second half: every `n(n-1)`-th power
is central. -/
theorem pow_mul_sub_one_mem_center (hn : n ∈ E G) (y : G) :
    y ^ (n * (n - 1)) ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro x
  have h1 : Commute (x ^ (n - 1)) (y ^ (n * (n - 1))) := by
    rw [mul_comm, zpow_mul]
    exact (pow_comm_pow_sub_one hn (y ^ (n - 1)) x).symm
  have h2 : Commute (x ^ n) (y ^ (n * (n - 1))) := by
    rw [zpow_mul]
    exact pow_comm_pow_sub_one hn x (y ^ n)
  have hx : x = x ^ n * (x ^ (n - 1))⁻¹ := by
    rw [← zpow_neg, ← zpow_add]; simp
  have h := h2.mul_left h1.inv_left
  rw [← hx] at h
  exact h

/-- If `n ∈ E(G)` and `x ^ n = 1` only for `x = 1`, then `x ↦ x ^ n` is injective. -/
theorem pow_injective (hn : n ∈ E G) (h1 : ∀ x : G, x ^ n = 1 → x = 1) :
    Function.Injective fun x : G => x ^ n :=
  (injective_iff_map_eq_one (MonoidHom.mk' (fun x : G => x ^ n) hn)).2 h1

/-- `grp.foundations.exponents-of-power-homomorphisms` (d), first half: if `x ^ n = 1` only for
`x = 1`, then every `(n-1)`-th power is central. -/
theorem pow_sub_one_mem_center (hn : n ∈ E G) (h1 : ∀ x : G, x ^ n = 1 → x = 1) (y : G) :
    y ^ (n - 1) ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro x
  apply pow_injective hn h1
  have hc := Subgroup.mem_center_iff.1 (pow_mul_sub_one_mem_center hn y) (x ^ n)
  have hy : (y ^ (n - 1)) ^ n = y ^ (n * (n - 1)) := by rw [← zpow_mul, mul_comm]
  change (x * y ^ (n - 1)) ^ n = (y ^ (n - 1) * x) ^ n
  rw [hn, hn, hy, hc]

/-- `grp.foundations.exponents-of-power-homomorphisms` (d), second half: if moreover
`x ^ (n-1) = 1` only for `x = 1`, then `G` is abelian. -/
theorem comm_of_no_torsion (hn : n ∈ E G) (h1 : ∀ x : G, x ^ n = 1 → x = 1)
    (h2 : ∀ x : G, x ^ (n - 1) = 1 → x = 1) (x y : G) : x * y = y * x := by
  have hn' := one_sub_mem_E hn
  have h2' : ∀ x : G, x ^ (1 - n) = 1 → x = 1 := fun x hx => h2 x (by
    rw [← neg_sub, zpow_neg, hx, inv_one])
  apply pow_injective hn' h2'
  have hc := Subgroup.mem_center_iff.1 (pow_sub_one_mem_center hn h1 y⁻¹) (x ^ (1 - n))
  rw [inv_zpow', neg_sub] at hc
  change (x * y) ^ (1 - n) = (y * x) ^ (1 - n)
  rw [hn', hn', hc]

end Rules

section CubeLaw

variable {G : Type*} [Group G]

/-- The hypothesis of the cube law, with natural exponents, says that `3 ∈ E(G)`. -/
theorem three_mem_E (h : ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) : (3 : ℤ) ∈ E G :=
  fun x y => by exact_mod_cast h x y

/-- `4 = (1 - 3) * (1 - 3)` belongs to `E(G)` if `3` does. -/
theorem four_mem_E (h : (3 : ℤ) ∈ E G) : (4 : ℤ) ∈ E G := by
  have h' := mul_mem_E (one_sub_mem_E h) (one_sub_mem_E h)
  norm_num at h'
  exact h'

/-- If `3 ∈ E(G)`, every cube commutes with every element, because `3 + 1 = 4`. -/
theorem cube_comm (h : (3 : ℤ) ∈ E G) (x g : G) : x ^ (3 : ℤ) * g = g * x ^ (3 : ℤ) := by
  have h' := (add_mem_E_iff h one_mem_E).1 (by norm_num; exact four_mem_E h) x g
  simpa only [zpow_one] using h'

/-- If `3 ∈ E(G)` and `x ^ 3 = 1` only for `x = 1`, then `G` is abelian. -/
theorem comm_of_three_mem_E (h : (3 : ℤ) ∈ E G) (h1 : ∀ x : G, x ^ (3 : ℤ) = 1 → x = 1)
    (x y : G) : x * y = y * x := by
  apply pow_injective h h1
  change (x * y) ^ (3 : ℤ) = (y * x) ^ (3 : ℤ)
  rw [h, h, cube_comm h]

/-- `grp.foundations.cube-law`, statement 1, as in
`grp.foundations.cube-law.proof-add-and-multiply-exponents`: invert the law at `1 - 3 = -2`. -/
theorem cube_law_one (h : ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) (a b : G) :
    (a * b) ^ 2 = b ^ 2 * a ^ 2 := by
  have h' := congrArg (·⁻¹) (one_sub_mem_E (three_mem_E h) a b)
  simp only [mul_inv_rev, ← zpow_neg] at h'
  norm_num at h'
  exact_mod_cast h'

/-- `grp.foundations.cube-law`, statement 2, as in
`grp.foundations.cube-law.proof-add-and-multiply-exponents`: `4 = (-2)(-2)`. -/
theorem cube_law_two (h : ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) (a b : G) :
    (a * b) ^ 4 = a ^ 4 * b ^ 4 := by
  exact_mod_cast four_mem_E (three_mem_E h) a b

/-- `grp.foundations.cube-law`, statement 3, as in
`grp.foundations.cube-law.proof-add-and-multiply-exponents`: `4 = 3 + 1`. -/
theorem cube_law_three (h : ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) (x g : G) :
    x ^ 3 * g = g * x ^ 3 := by
  exact_mod_cast cube_comm (three_mem_E h) x g

/-- `grp.foundations.cube-law`, statement 4, as in
`grp.foundations.cube-law.proof-add-and-multiply-exponents`: cubing is injective. -/
theorem cube_law_four (h : ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3)
    (h3 : ∀ x : G, orderOf x ≠ 3) (a b : G) : a * b = b * a := by
  refine comm_of_three_mem_E (three_mem_E h) (fun x hx => ?_) a b
  have hx' : x ^ 3 = 1 := by exact_mod_cast hx
  rcases (Nat.dvd_prime Nat.prime_three).1 (orderOf_dvd_of_pow_eq_one hx') with h1 | h1
  · exact orderOf_eq_one_iff.1 h1
  · exact absurd h1 (h3 x)

end CubeLaw

section Heisenberg

/-- The triples `[a, b, c]` of `grp.foundations.exponents-that-force-commutativity.proof`, step 2.
The group is built on the triples from the multiplication rule of the atom; `Heis.toMatrix_mul` and
`Heis.toMatrix_injective` identify it with the group of matrices named there. -/
@[ext] structure Heis (M : ℕ) where
  /-- The entry in row 1, column 2. -/
  a : ZMod M
  /-- The entry in row 2, column 3. -/
  b : ZMod M
  /-- The entry in row 1, column 3. -/
  c : ZMod M

namespace Heis

variable {M : ℕ}

instance : Mul (Heis M) := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩⟩
instance : One (Heis M) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis M) := ⟨fun g => ⟨-g.a, -g.b, -g.c + g.a * g.b⟩⟩

@[simp] theorem mul_a (g h : Heis M) : (g * h).a = g.a + h.a := rfl
@[simp] theorem mul_b (g h : Heis M) : (g * h).b = g.b + h.b := rfl
@[simp] theorem mul_c (g h : Heis M) : (g * h).c = g.c + h.c + g.a * h.b := rfl
@[simp] theorem one_a : (1 : Heis M).a = 0 := rfl
@[simp] theorem one_b : (1 : Heis M).b = 0 := rfl
@[simp] theorem one_c : (1 : Heis M).c = 0 := rfl
@[simp] theorem inv_a (g : Heis M) : (g⁻¹).a = -g.a := rfl
@[simp] theorem inv_b (g : Heis M) : (g⁻¹).b = -g.b := rfl
@[simp] theorem inv_c (g : Heis M) : (g⁻¹).c = -g.c + g.a * g.b := rfl

instance : Group (Heis M) where
  mul_assoc g h k := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

/-- The matrix that the atom calls `[a, b, c]`. -/
def toMatrix (g : Heis M) : Matrix (Fin 3) (Fin 3) (ZMod M) :=
  !![1, g.a, g.c; 0, 1, g.b; 0, 0, 1]

/-- The multiplication of triples is that of the matrices. -/
theorem toMatrix_mul (g h : Heis M) : (g * h).toMatrix = g.toMatrix * h.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- A triple is determined by its matrix. -/
theorem toMatrix_injective : Function.Injective (toMatrix (M := M)) := fun g h H => by
  ext
  · simpa [toMatrix] using congrFun (congrFun H 0) 1
  · simpa [toMatrix] using congrFun (congrFun H 1) 2
  · simpa [toMatrix] using congrFun (congrFun H 0) 2

/-- The formula `[a, b, c]^r = [ra, rb, rc + (r(r-1)/2) ab]`. -/
theorem pow_eq (g : Heis M) (r : ℕ) :
    g ^ r = ⟨r * g.a, r * g.b, r * g.c + ((r * (r - 1) / 2 : ℕ) : ZMod M) * (g.a * g.b)⟩ := by
  rw [← Nat.choose_two_right]
  induction r with
  | zero => ext <;> simp
  | succ r ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ' r 1, Nat.choose_one_right]
    ext <;> simp <;> ring

/-- For odd `M` every element of the group has `M`-th power `1`. -/
theorem pow_card (hM : Odd M) (g : Heis M) : g ^ M = 1 := by
  obtain ⟨k, rfl⟩ := hM
  have h : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
    rw [Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  rw [pow_eq, h, Nat.cast_mul, ZMod.natCast_self]
  ext <;> simp

/-- For `M ≥ 2` the group is not abelian: `[1,0,0][0,1,0] = [1,1,1]`, and in the other order the
product is `[1,1,0]`. -/
theorem not_comm (hM : 2 ≤ M) :
    (⟨1, 0, 0⟩ : Heis M) * ⟨0, 1, 0⟩ ≠ ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := fun h => by
  have : Fact (1 < M) := ⟨hM⟩
  have hc := congrArg Heis.c h
  simp at hc

end Heis

end Heisenberg

section Dihedral

/-- For even `M` the symmetries of a regular polygon with `M` corners have `M`-th power `1`. -/
theorem dihedral_pow {M : ℕ} (hM : Even M) (g : DihedralGroup M) : g ^ M = 1 := by
  rcases g with i | i
  · rw [DihedralGroup.r_pow, ZMod.natCast_self, mul_zero, DihedralGroup.r_zero]
  · obtain ⟨k, hk⟩ := hM.two_dvd
    have h : DihedralGroup.sr i ^ M = DihedralGroup.sr i ^ (2 * k) := congrArg _ hk
    rw [h, pow_mul, pow_two, DihedralGroup.sr_mul_self, one_pow]

/-- For `M ≥ 3` a rotation and a reflection of the polygon do not commute. -/
theorem dihedral_not_comm {M : ℕ} (hM : 3 ≤ M) :
    (DihedralGroup.r 1 : DihedralGroup M) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := fun h => by
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at h
  have h2 : ((2 : ℕ) : ZMod M) = 0 := by
    push_cast
    linear_combination -h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 M).1 h2)
  omega

end Dihedral

section Equivalence

universe u

/-- Statement 1 of `grp.foundations.exponents-that-force-commutativity`, for groups in one
universe. -/
def LawForces (n : ℤ) : Prop :=
  ∀ (G : Type u) [Group G], n ∈ E G → (∀ x : G, x ^ n = 1 → x = 1) → ∀ x y : G, x * y = y * x

/-- Statement 2 of `grp.foundations.exponents-that-force-commutativity`, for groups in one
universe. -/
def ExponentForces (n : ℤ) : Prop :=
  ∀ (G : Type u) [Group G], (∀ x : G, x ^ (n - 1) = 1) → ∀ x y : G, x * y = y * x

/-- `grp.foundations.exponents-that-force-commutativity`, 1 → 2, in every universe: if all
`(n-1)`-th powers are trivial, the `n`-th power is the identity map. -/
theorem exponentForces_of_lawForces {n : ℤ} (h : LawForces.{u} n) : ExponentForces.{u} n := by
  intro G _ hG
  have hid (x : G) : x ^ n = x := by
    have h' := hG x
    rwa [zpow_sub_one, mul_inv_eq_one] at h'
  exact h G (fun x y => by simp only [hid]) (fun x hx => by rwa [hid] at hx)

/-- The groups of step 2 of `grp.foundations.exponents-that-force-commutativity.proof` with
`|n - 1| ≥ 3`: the dihedral group if `n - 1` is even, the triples over `ℤ/|n-1|` if it is odd. -/
theorem exists_noncomm_of_three_le {n : ℤ} (hn : 3 ≤ (n - 1).natAbs) :
    ((∀ g : DihedralGroup (n - 1).natAbs, g ^ (n - 1) = 1) ∧
      ∃ x y : DihedralGroup (n - 1).natAbs, x * y ≠ y * x) ∨
    ((∀ g : Heis (n - 1).natAbs, g ^ (n - 1) = 1) ∧
      ∃ x y : Heis (n - 1).natAbs, x * y ≠ y * x) := by
  rcases Nat.even_or_odd (n - 1).natAbs with he | ho
  · exact .inl ⟨fun g => pow_natAbs_eq_one.1 (dihedral_pow he g), _, _, dihedral_not_comm hn⟩
  · exact .inr ⟨fun g => pow_natAbs_eq_one.1 (Heis.pow_card ho g), _, _,
      Heis.not_comm (by omega)⟩

/-- The group of step 2 of `grp.foundations.exponents-that-force-commutativity.proof` for `n = 1`:
in `S₃` every element has `0`-th power `1`, and two transpositions do not commute. -/
theorem noncomm_of_eq_one :
    (∀ g : Equiv.Perm (Fin 3), g ^ ((1 : ℤ) - 1) = 1) ∧
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 :=
  ⟨fun g => by simp, by decide⟩

/-- `grp.foundations.exponents-that-force-commutativity`, 2 → 3. Groups in `Type` suffice. -/
theorem four_exponents_of_exponentForces {n : ℤ} (h : ExponentForces.{0} n) :
    n = -1 ∨ n = 0 ∨ n = 2 ∨ n = 3 := by
  by_contra hn
  have hM : n = 1 ∨ 3 ≤ (n - 1).natAbs := by omega
  rcases hM with rfl | hM
  · exact noncomm_of_eq_one.2 (h _ noncomm_of_eq_one.1 _ _)
  · rcases exists_noncomm_of_three_le hM with ⟨h1, x, y, hxy⟩ | ⟨h1, x, y, hxy⟩
    · exact hxy (h _ h1 x y)
    · exact hxy (h _ h1 x y)

/-- The remark in `grp.foundations.exponents-that-force-commutativity` on `n = 0`: the second
condition holds only in the trivial group. -/
theorem trivial_of_zero {G : Type*} [Group G] (h : ∀ x : G, x ^ (0 : ℤ) = 1 → x = 1) (x : G) :
    x = 1 := h x (zpow_zero x)

/-- The remark in `grp.foundations.exponents-that-force-commutativity` on `n = 2`: the law alone
makes the group abelian. -/
theorem comm_of_two_mem_E {G : Type*} [Group G] (h : (2 : ℤ) ∈ E G) (x y : G) :
    x * y = y * x := by
  have h' : x * (y * x) * y = x * (x * y) * y := by
    have h2 := h x y
    simp only [zpow_two] at h2
    simpa only [mul_assoc] using h2
  exact (mul_left_cancel (mul_right_cancel h')).symm

/-- The remark in `grp.foundations.exponents-that-force-commutativity` on `n = -1`: the law alone
makes the group abelian, because `1 - (-1) = 2`. -/
theorem comm_of_neg_one_mem_E {G : Type*} [Group G] (h : (-1 : ℤ) ∈ E G) (x y : G) :
    x * y = y * x :=
  comm_of_two_mem_E (by simpa using one_sub_mem_E h) x y

/-- `grp.foundations.exponents-that-force-commutativity`, 3 → 1, in every universe. -/
theorem lawForces_of_four_exponents {n : ℤ} (hn : n = -1 ∨ n = 0 ∨ n = 2 ∨ n = 3) :
    LawForces.{u} n := by
  intro G _ hE h1 x y
  rcases hn with rfl | rfl | rfl | rfl
  · exact comm_of_neg_one_mem_E hE x y
  · rw [trivial_of_zero h1 x, trivial_of_zero h1 y]
  · exact comm_of_two_mem_E hE x y
  · exact comm_of_three_mem_E hE h1 x y

/-- `grp.foundations.exponents-that-force-commutativity`: the three statements are equivalent.
Statements 1 and 2 quantify over the groups in `Type`; `lawForces_of_four_exponents` and
`exponentForces_of_lawForces` give 3 → 1 and 1 → 2 in every universe. -/
theorem forces_tfae (n : ℤ) :
    List.TFAE [LawForces.{0} n, ExponentForces.{0} n, n = -1 ∨ n = 0 ∨ n = 2 ∨ n = 3] := by
  tfae_have 1 → 2 := exponentForces_of_lawForces
  tfae_have 2 → 3 := four_exponents_of_exponentForces
  tfae_have 3 → 1 := lawForces_of_four_exponents
  tfae_finish

end Equivalence

end Arche.Lessons.Illuminations.PowerExponents
