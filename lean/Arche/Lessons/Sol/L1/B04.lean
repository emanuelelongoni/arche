import Mathlib

/-!
Certificates for ten witnesses of false claims in the foundations cluster.
-/

namespace Arche.Lessons.Sol.L1.B04

/-! ### Fourth powers -/

theorem d4_orders (x : DihedralGroup 4) :
    orderOf x = if x = 1 then 1 else if x ^ 2 = 1 then 2 else 4 := by
  have h4 : ∀ y : DihedralGroup 4, y ^ 4 = 1 := by decide
  split_ifs with h1 h2
  · simp [h1]
  · exact orderOf_eq_prime h2 h1
  · have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) (by simpa using h2) (by simpa using h4 x)
    simpa using this

theorem q8_orders (x : QuaternionGroup 2) :
    orderOf x = if x = 1 then 1 else if x ^ 2 = 1 then 2 else 4 := by
  have h4 : ∀ y : QuaternionGroup 2, y ^ 4 = 1 := by decide
  split_ifs with h1 h2
  · simp [h1]
  · exact orderOf_eq_prime h2 h1
  · have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) (by simpa using h2) (by simpa using h4 x)
    simpa using this

theorem small_fourth_power_commutative (G : Type*) [Group G] [Finite G]
    (hc : Nat.card G < 8) (h : ∀ x : G, x ^ 4 = 1) : ∀ a b : G, a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cyc : IsCyclic G → ∀ a b : G, a * b = b * a := by
    intro _ a b
    letI := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have key : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 ∨ Nat.card G = 6 ∨ Nat.card G = 7 := by omega
  rcases key with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    intro a b; exact Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact cyc (isCyclic_of_prime_card h1)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact cyc (isCyclic_of_prime_card h1)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (G := G) (p := 2) (by simpa using h1)
    intro a b; exact this.is_comm.comm a b
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact cyc (isCyclic_of_prime_card h1)
  · have h2 : ∀ x : G, x * x = 1 := by
      intro x
      have d4 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one (h x)
      have d6 : orderOf x ∣ 6 := h1 ▸ orderOf_dvd_natCard x
      have d2 : orderOf x ∣ 2 := by simpa using Nat.dvd_gcd d4 d6
      have := orderOf_dvd_iff_pow_eq_one.mp d2
      rwa [pow_two] at this
    intro a b
    have inv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (h2 x)
    calc a * b = (a * b)⁻¹ := (inv _).symm
      _ = b * a := by rw [mul_inv_rev, inv, inv]
  · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact cyc (isCyclic_of_prime_card h1)

/-- `grp.foundations.false-exponent-four-abelian.witness` -/
theorem exponent_four_witness :
    (Nat.card (DihedralGroup 4) = 8 ∧ (∀ x : DihedralGroup 4, x ^ 4 = 1) ∧
      (Finset.univ.filter fun x : DihedralGroup 4 => x = 1).card = 1 ∧
      (Finset.univ.filter fun x : DihedralGroup 4 => x ≠ 1 ∧ x ^ 2 = 1).card = 5 ∧
      (Finset.univ.filter fun x : DihedralGroup 4 => x ^ 2 ≠ 1).card = 2 ∧
      (∀ x : DihedralGroup 4, orderOf x = if x = 1 then 1 else if x ^ 2 = 1 then 2 else 4) ∧
      DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 ≠ DihedralGroup.sr 0 * DihedralGroup.r 1) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧ (∀ x : QuaternionGroup 2, x ^ 4 = 1) ∧
      (Finset.univ.filter fun x : QuaternionGroup 2 => x = 1).card = 1 ∧
      (Finset.univ.filter fun x : QuaternionGroup 2 => x ≠ 1 ∧ x ^ 2 = 1).card = 1 ∧
      (Finset.univ.filter fun x : QuaternionGroup 2 => x ^ 2 ≠ 1).card = 6 ∧
      (∀ x : QuaternionGroup 2, orderOf x = if x = 1 then 1 else if x ^ 2 = 1 then 2 else 4) ∧
      ¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
    ((∃ z : DihedralGroup 4, z ≠ 1 ∧ z ^ 2 = 1 ∧
        Finset.univ.image (fun x : DihedralGroup 4 => x ^ 2) = {1, z}) ∧
      (∃ z : QuaternionGroup 2, z ≠ 1 ∧ z ^ 2 = 1 ∧
        Finset.univ.image (fun x : QuaternionGroup 2 => x ^ 2) = {1, z})) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 → (∀ x : G, x ^ 4 = 1) →
      ∀ a b : G, a * b = b * a) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G = 6 → ¬ ∀ x : G, x ^ 4 = 1) ∧
    ¬ ∀ (G : Type) [Group G], (∀ x : G, x ^ 4 = 1) → ∀ a b : G, a * b = b * a := by
  have nc : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
  refine ⟨⟨?_, by decide, by decide, by decide, by decide, d4_orders, nc⟩,
    ⟨?_, by decide, by decide, by decide, by decide, q8_orders, by decide⟩,
    ⟨⟨DihedralGroup.r 2, by decide, by decide, by decide⟩,
      ⟨QuaternionGroup.a 2, by decide, by decide, by decide⟩⟩,
    fun G _ _ => small_fourth_power_commutative G, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro G _ _ h6 h
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h6]; norm_num)
    have := orderOf_dvd_of_pow_eq_one (h x)
    rw [hx] at this
    omega
  · intro h
    exact nc (h (DihedralGroup 4) (by decide) _ _)

/-! ### Cubes: the Heisenberg group over the field with three elements -/

def heisMat (x y z : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, x, z; 0, 1, y; 0, 0, 1]

theorem heisMat_mul (x y z x' y' z' : ZMod 3) :
    heisMat x y z * heisMat x' y' z' = heisMat (x + x') (y + y') (z + z' + x * y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heisMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem heisMat_one : heisMat 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heisMat]

def heisUnit (x y z : ZMod 3) : (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ where
  val := heisMat x y z
  inv := heisMat (-x) (-y) (-z + x * y)
  val_inv := by
    rw [heisMat_mul, ← heisMat_one]; congr 1 <;> ring
  inv_val := by
    rw [heisMat_mul, ← heisMat_one]; congr 1 <;> ring

def heis : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ where
  carrier := Set.range fun t : ZMod 3 × ZMod 3 × ZMod 3 => heisUnit t.1 t.2.1 t.2.2
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨(s.1 + t.1, s.2.1 + t.2.1, s.2.2 + t.2.2 + s.1 * t.2.1), Units.ext ?_⟩
    exact (heisMat_mul _ _ _ _ _ _).symm
  one_mem' := ⟨(0, 0, 0), Units.ext heisMat_one⟩
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨(-s.1, -s.2.1, -s.2.2 + s.1 * s.2.1), Units.ext rfl⟩

theorem heis_card : Nat.card heis = 27 := by
  have inj : Function.Injective fun t : ZMod 3 × ZMod 3 × ZMod 3 => heisUnit t.1 t.2.1 t.2.2 := by
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    have hm : heisMat x y z = heisMat x' y' z' := congrArg Units.val h
    have h1 := congrFun (congrFun hm 0) 1
    have h2 := congrFun (congrFun hm 1) 2
    have h3 := congrFun (congrFun hm 0) 2
    simp [heisMat] at h1 h2 h3
    simp [h1, h2, h3]
  change Nat.card (Set.range fun t : ZMod 3 × ZMod 3 × ZMod 3 => heisUnit t.1 t.2.1 t.2.2) = 27
  rw [Nat.card_range_of_injective inj, Nat.card_eq_fintype_card]
  rfl

theorem heis_cube (g : heis) : g ^ 3 = 1 := by
  obtain ⟨g, t, rfl⟩ := g
  apply Subtype.ext
  apply Units.ext
  change (heisMat t.1 t.2.1 t.2.2) ^ 3 = 1
  rw [pow_succ, pow_two, heisMat_mul, heisMat_mul, ← heisMat_one]
  have h3 : (3 : ZMod 3) = 0 := by decide
  congr 1
  · linear_combination t.1 * h3
  · linear_combination t.2.1 * h3
  · linear_combination (t.2.2 + t.1 * t.2.1) * h3

theorem small_cube_commutative (G : Type*) [Group G] [Finite G]
    (hc : Nat.card G < 27) (h : ∀ x : G, x ^ 3 = 1) : ∀ a b : G, a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 G := fun g => ⟨1, by simpa using h g⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  have hn3 : n < 3 := by
    rw [hn] at hc
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp (by simpa using hc)
  have key : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases key with rfl | rfl | rfl
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hn)).1
    intro a b; exact Subsingleton.elim _ _
  · have : IsCyclic G := isCyclic_of_prime_card (p := 3) (by simpa using hn)
    letI := IsCyclic.commGroup (α := G)
    intro a b; exact mul_comm a b
  · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (G := G) (p := 3) hn
    intro a b; exact this.is_comm.comm a b

/-- `grp.foundations.false-exponent-three-abelian.witness` -/
theorem exponent_three_witness :
    Nat.card heis = 27 ∧ (∀ g : heis, g ^ 3 = 1) ∧ (∀ g : heis, g ≠ 1 → orderOf g = 3) ∧
    (∃ X Y : heis, X.1.1 = heisMat 1 0 0 ∧ Y.1.1 = heisMat 0 1 0 ∧
      (X * Y).1.1 = heisMat 1 1 1 ∧ (Y * X).1.1 = heisMat 1 1 0 ∧ X * Y ≠ Y * X) ∧
    (∀ a b : heis, (a * b) ^ 2 = b ^ 2 * a ^ 2) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 27 → (∀ x : G, x ^ 3 = 1) →
      ∀ a b : G, a * b = b * a) ∧
    ¬ ∀ (G : Type) [Group G], (∀ x : G, x ^ 3 = 1) → ∀ a b : G, a * b = b * a := by
  have hX : ∃ X Y : heis, X.1.1 = heisMat 1 0 0 ∧ Y.1.1 = heisMat 0 1 0 ∧
      (X * Y).1.1 = heisMat 1 1 1 ∧ (Y * X).1.1 = heisMat 1 1 0 ∧ X * Y ≠ Y * X := by
    have e1 : heisMat 1 0 0 * heisMat 0 1 0 = heisMat 1 1 1 := by
      rw [heisMat_mul]; congr 1 <;> decide
    have e2 : heisMat 0 1 0 * heisMat 1 0 0 = heisMat 1 1 0 := by
      rw [heisMat_mul]; congr 1 <;> decide
    refine ⟨⟨heisUnit 1 0 0, (1, 0, 0), rfl⟩, ⟨heisUnit 0 1 0, (0, 1, 0), rfl⟩, rfl, rfl, e1, e2, ?_⟩
    intro h
    have hm : heisMat 1 0 0 * heisMat 0 1 0 = heisMat 0 1 0 * heisMat 1 0 0 :=
      congrArg (fun g : heis => g.1.1) h
    rw [e1, e2] at hm
    have := congrFun (congrFun hm 0) 2
    simp [heisMat] at this
  have inv : ∀ x : heis, x⁻¹ = x ^ 2 := fun x =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact heis_cube x)
  refine ⟨heis_card, heis_cube, ?_, hX, ?_, fun G _ _ => small_cube_commutative G, ?_⟩
  · intro g hg
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (heis_cube g) hg
  · intro a b
    rw [← inv (a * b), ← inv a, ← inv b, mul_inv_rev]
  · intro h
    obtain ⟨X, Y, _, _, _, _, hne⟩ := hX
    exact hne (h heis heis_cube X Y)

/-! ### Factorisations -/

def pg : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * (Equiv.swap 3 4 * Equiv.swap 4 5)
def px0 : Equiv.Perm (Fin 6) := Equiv.swap 0 1
def py0 : Equiv.Perm (Fin 6) := Equiv.swap 3 4 * Equiv.swap 4 5
def px : Equiv.Perm (Fin 6) := Equiv.swap 0 2
def py : Equiv.Perm (Fin 6) := (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 3 4 * Equiv.swap 4 5)

/-- `grp.foundations.false-factorisation-unique-without-commuting.witness` -/
theorem factorisation_not_unique_witness :
    orderOf pg = 2 * 3 ∧ Nat.Coprime 2 3 ∧
    pg ^ 3 = px0 ∧ pg ^ 4 = py0 ∧ px0 * py0 = pg ∧ px0 * py0 = py0 * px0 ∧
    orderOf px0 = 2 ∧ orderOf py0 = 3 ∧
    orderOf px = 2 ∧ orderOf py = 3 ∧ px * py = pg ∧ px ≠ px0 ∧ py * px ≠ px * py ∧
    (py * px) 0 = 0 ∧
    ¬ ∀ (G : Type) [Group G] (g : G) (m n : ℕ), Nat.Coprime m n → orderOf g = m * n →
      ∃! p : G × G, g = p.1 * p.2 ∧ orderOf p.1 = m ∧ orderOf p.2 = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have og : orderOf pg = 6 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  have ox0 : orderOf px0 = 2 := orderOf_eq_prime (by decide) (by decide)
  have oy0 : orderOf py0 = 3 := orderOf_eq_prime (by decide) (by decide)
  have ox : orderOf px = 2 := orderOf_eq_prime (by decide) (by decide)
  have oy : orderOf py = 3 := orderOf_eq_prime (by decide) (by decide)
  have e1 : px * py = pg := by decide
  have e0 : px0 * py0 = pg := by decide
  have ne : px ≠ px0 := by decide
  refine ⟨og, by decide, by decide, by decide, e0, by decide, ox0, oy0, ox, oy, e1, ne, by decide,
    by decide, ?_⟩
  intro h
  obtain ⟨p, _, hu⟩ := h (Equiv.Perm (Fin 6)) pg 2 3 (by decide) og
  have a := hu (px, py) ⟨e1.symm, ox, oy⟩
  have b := hu (px0, py0) ⟨e0.symm, ox0, oy0⟩
  exact ne (congrArg Prod.fst (a.trans b.symm))

/-- `grp.foundations.false-factorisation-without-coprimality.witness` -/
theorem factorisation_without_coprimality_witness :
    (let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1;
      orderOf g = 2 * 2 ∧
      (∀ x y : Multiplicative (ZMod 4), Commute x y → orderOf x = 2 → orderOf y = 2 → x * y ≠ g) ∧
      (∀ x : Multiplicative (ZMod 4), orderOf x = 2 ↔ x = Multiplicative.ofAdd 2) ∧
      (2 : ZMod 4) + 2 = 0 ∧
      (Subgroup.zpowers (g ^ 2) : Set (Multiplicative (ZMod 4))) = {1, g ^ 2} ∧
      {p | ∃ x ∈ Subgroup.zpowers (g ^ 2), ∃ y ∈ Subgroup.zpowers (g ^ 2), p = x * y}
        = ({1, g ^ 2} : Set (Multiplicative (ZMod 4)))) ∧
    (∀ (G : Type) [Group G] (x y : G) (m n : ℕ), 0 < m → 0 < n → 1 < Nat.gcd m n →
      Commute x y → orderOf x = m → orderOf y = n →
      orderOf (x * y) ∣ Nat.lcm m n ∧ Nat.lcm m n = m * n / Nat.gcd m n ∧
      m * n / Nat.gcd m n < m * n ∧ orderOf (x * y) ≠ m * n) ∧
    (∀ m n : ℕ, 1 < Nat.gcd m n → ¬ ∃ u v : ℤ, u * m + v * n = 1) ∧
    ¬ ∀ (G : Type) [Group G] (g : G) (m n : ℕ), orderOf g = m * n →
      ∃ x y : G, Commute x y ∧ orderOf x = m ∧ orderOf y = n ∧ x * y = g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o2 : ∀ x : Multiplicative (ZMod 4), orderOf x = 2 ↔ x = Multiplicative.ofAdd 2 := by
    intro x
    rw [orderOf_eq_prime_iff]
    revert x; decide
  have og : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 2 * 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have nof : ∀ x y : Multiplicative (ZMod 4), Commute x y → orderOf x = 2 → orderOf y = 2 →
      x * y ≠ Multiplicative.ofAdd 1 := by
    intro x y _ hx hy
    rw [(o2 x).mp hx, (o2 y).mp hy]; decide
  have zp : (Subgroup.zpowers ((Multiplicative.ofAdd (1 : ZMod 4)) ^ 2) :
      Set (Multiplicative (ZMod 4))) = {1, (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2} := by
    ext p
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : ((Multiplicative.ofAdd (1 : ZMod 4)) ^ 2) ^ (2 : ℤ) = 1 := by
        rw [zpow_two]; decide
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Int.even_or_odd k
      · left
        change ((Multiplicative.ofAdd (1 : ZMod 4)) ^ 2) ^ (j + j) = 1
        rw [← two_mul, zpow_mul, h2, one_zpow]
      · right
        change ((Multiplicative.ofAdd (1 : ZMod 4)) ^ 2) ^ (2 * j + 1)
          = (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  refine ⟨⟨og, nof, o2, by decide, zp, ?_⟩, ?_, ?_, ?_⟩
  · have mem : ∀ x, x ∈ Subgroup.zpowers ((Multiplicative.ofAdd (1 : ZMod 4)) ^ 2) ↔
        x = 1 ∨ x = (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 := by
      intro x
      rw [← SetLike.mem_coe, zp]; simp
    ext p
    simp only [Set.mem_setOf_eq, mem, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert p; decide
  · intro G _ x y m n hm hn hd hc hx hy
    have h1 : orderOf (x * y) ∣ Nat.lcm m n := hx ▸ hy ▸ hc.orderOf_mul_dvd_lcm
    have h2 : Nat.lcm m n = m * n / Nat.gcd m n := rfl
    have h3 : m * n / Nat.gcd m n < m * n := Nat.div_lt_self (Nat.mul_pos hm hn) hd
    refine ⟨h1, h2, h3, fun h => ?_⟩
    have := Nat.le_of_dvd (Nat.lcm_pos hm hn) h1
    omega
  · rintro m n hd ⟨u, v, h⟩
    have a : ((Nat.gcd m n : ℕ) : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_left m n
    have b : ((Nat.gcd m n : ℕ) : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.gcd_dvd_right m n
    have c : ((Nat.gcd m n : ℕ) : ℤ) ∣ 1 := h ▸ dvd_add (a.mul_left u) (b.mul_left v)
    have : Nat.gcd m n ∣ 1 := by exact_mod_cast c
    have := Nat.le_of_dvd one_pos this
    omega
  · intro h
    obtain ⟨x, y, hc, hx, hy, he⟩ := h (Multiplicative (ZMod 4)) _ 2 2 og
    exact nof x y hc hx hy he

/-! ### Few solutions -/

theorem cyclic_has_order (G : Type*) [Group G] [Finite G] [IsCyclic G] (d : ℕ)
    (hd : d ∣ Nat.card G) : ∃ x : G, orderOf x = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  refine ⟨g ^ (Nat.card G / d), ?_⟩
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  rw [orderOf_pow_of_dvd, hg, Nat.div_div_self hd hn]
  · intro h
    have := Nat.div_mul_cancel hd
    rw [h, zero_mul] at this
    exact hn this.symm
  · rw [hg]; exact Nat.div_dvd_of_dvd hd

theorem ncard_eq_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]; simp

/-- `grp.foundations.false-few-solutions-give-an-element.witness` -/
theorem few_solutions_witness :
    (let V := Multiplicative (ZMod 2 × ZMod 2);
      Nat.card V = 4 ∧ {x : V | x ^ 4 = 1}.ncard = 4 ∧ (¬ ∃ x : V, orderOf x = 4) ∧
      {x : V | x ^ 2 = 1}.ncard = 4 ∧ {x : V | orderOf x = 2}.ncard = 3 ∧ Nat.totient 2 = 1) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 →
      IsCyclic G ∧ ∀ d, d ∣ Nat.card G → ∃ x : G, orderOf x = d) ∧
    (let S := Equiv.Perm (Fin 3);
      Nat.card S = 6 ∧ {x : S | x ^ 6 = 1}.ncard = 6 ∧ ¬ ∃ x : S, orderOf x = 6) ∧
    (∀ (G : Type) [Group G] [Finite G], {x : G | x ^ Nat.card G = 1}.ncard ≤ Nat.card G) ∧
    (let A := alternatingGroup (Fin 4);
      Nat.card A = 12 ∧ {x : A | x ^ 4 = 1}.ncard = 4 ∧
      (∀ x : A, x ^ 4 = 1 ↔ x = 1 ∨
        (x.1 = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ x.1 = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
          x.1 = Equiv.swap 0 3 * Equiv.swap 1 2)) ∧
      (∀ x : A, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3) ∧
      (∃ x : A, orderOf x = 1) ∧ (∃ x : A, orderOf x = 2) ∧ (∃ x : A, orderOf x = 3) ∧
      2 < {x : A | x ^ 2 = 1}.ncard) ∧
    (let B := Multiplicative (ZMod 2 × ZMod 6);
      Nat.card B = 12 ∧ {x : B | x ^ 4 = 1}.ncard = 4 ∧ ¬ ∃ x : B, orderOf x = 4) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G → {x : G | x ^ d = 1}.ncard ≤ d →
      ∃ x : G, orderOf x = d := by
  have noV : ¬ ∃ x : Multiplicative (ZMod 2 × ZMod 2), orderOf x = 4 := by
    rintro ⟨x, hx⟩
    have h2 : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (h2 x)
    rw [hx] at this
    omega
  have cV : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have sV : {x : Multiplicative (ZMod 2 × ZMod 2) | x ^ 4 = 1}.ncard = 4 := by
    rw [ncard_eq_filter]; decide
  refine ⟨⟨cV, sV, noV, ?_, ?_, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncard_eq_filter]; decide
  · have : {x : Multiplicative (ZMod 2 × ZMod 2) | orderOf x = 2} = {x | x ^ 2 = 1 ∧ x ≠ 1} := by
      ext x; simp [orderOf_eq_prime_iff]
    rw [this, ncard_eq_filter]; decide
  · intro G _ _ hc
    have hpos : 0 < Nat.card G := Nat.card_pos
    have : IsCyclic G := by
      have key : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
      rcases key with h | h | h
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
        infer_instance
      · exact isCyclic_of_prime_card h
      · exact isCyclic_of_prime_card h
    exact ⟨this, cyclic_has_order G⟩
  · refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, by rw [ncard_eq_filter]; decide, ?_⟩
    rintro ⟨x, hx⟩
    have h : ∀ y : Equiv.Perm (Fin 3), y ^ 2 = 1 ∨ y ^ 3 = 1 := by decide
    rcases h x with h | h <;>
    · have := orderOf_dvd_of_pow_eq_one h
      rw [hx] at this
      omega
  · intro G _ _
    exact Set.ncard_le_card _
  · refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, by rw [ncard_eq_filter]; decide, by decide,
      ?_, ⟨1, orderOf_one⟩, ?_, ?_, by rw [ncard_eq_filter]; decide⟩
    swap
    · have h : ∃ y : alternatingGroup (Fin 4), y ^ 2 = 1 ∧ y ≠ 1 := by decide
      obtain ⟨y, hy⟩ := h
      exact ⟨y, orderOf_eq_prime hy.1 hy.2⟩
    swap
    · have h : ∃ y : alternatingGroup (Fin 4), y ^ 3 = 1 ∧ y ≠ 1 := by decide
      obtain ⟨y, hy⟩ := h
      exact ⟨y, orderOf_eq_prime hy.1 hy.2⟩
    intro x
    have h : ∀ y : alternatingGroup (Fin 4), y = 1 ∨ y ^ 2 = 1 ∨ y ^ 3 = 1 := by decide
    rcases h x with h1 | h2 | h3
    · left; simp [h1]
    · have := (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h2)
      omega
    · have := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3)
      omega
  · refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, by rw [ncard_eq_filter]; decide, ?_⟩
    rintro ⟨x, hx⟩
    have h : ∀ y : Multiplicative (ZMod 2 × ZMod 6), y ^ 4 = 1 → y ^ 2 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (h x (hx ▸ pow_orderOf_eq_one x))
    rw [hx] at this
    omega
  · intro h
    exact noV (h (Multiplicative (ZMod 2 × ZMod 2)) 4 (by rw [cV]) (le_of_eq sV))

/-! ### A finite subgroup of the quaternions -/

open Quaternion

instance : DecidableEq (Quaternion ℤ) := fun a b =>
  decidable_of_iff (a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK)
    ⟨fun h => Quaternion.ext a b h.1 h.2.1 h.2.2.1 h.2.2.2, fun h => by subst h; simp⟩

def qZ : Finset (Quaternion ℤ) :=
  {⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩,
   ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩}

def toQ (q : Quaternion ℤ) : Quaternion ℚ := ⟨q.re, q.imI, q.imJ, q.imK⟩

theorem toQ_mul (a b : Quaternion ℤ) : toQ (a * b) = toQ a * toQ b := by
  ext <;> simp [toQ] <;> ring

theorem toQ_one : toQ 1 = 1 := by
  ext <;> simp [toQ]

theorem toQ_inj : Function.Injective toQ := by
  intro a b h
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp only [toQ, Int.cast_inj] at h1 h2 h3 h4
  exact Quaternion.ext a b h1 h2 h3 h4

def q8 : Subgroup (Quaternion ℚ)ˣ where
  carrier := {u | ∃ a ∈ qZ, toQ a = u.1}
  mul_mem' := by
    rintro u v ⟨a, ha, hu⟩ ⟨b, hb, hv⟩
    have h : ∀ a ∈ qZ, ∀ b ∈ qZ, a * b ∈ qZ := by decide
    exact ⟨a * b, h a ha b hb, by rw [toQ_mul, hu, hv]; rfl⟩
  one_mem' := ⟨1, by decide, toQ_one⟩
  inv_mem' := by
    rintro u ⟨a, ha, hu⟩
    have h : ∀ a ∈ qZ, ∃ b ∈ qZ, a * b = 1 := by decide
    obtain ⟨b, hb, hab⟩ := h a ha
    refine ⟨b, hb, ?_⟩
    have : u.1 * toQ b = 1 := by rw [← hu, ← toQ_mul, hab, toQ_one]
    exact (Units.inv_eq_of_mul_eq_one_right this).symm

def q8Elem (a : qZ) : q8 :=
  ⟨Units.mk0 (toQ a.1) (by
    have h : ∀ a ∈ qZ, a ≠ 0 := by decide
    intro h0
    apply h a.1 a.2
    apply toQ_inj
    rw [h0]; ext <;> simp [toQ]), a.1, a.2, rfl⟩

theorem q8Elem_bij : Function.Bijective q8Elem := by
  constructor
  · intro a b h
    have : toQ a.1 = toQ b.1 := congrArg (fun g : q8 => g.1.1) h
    exact Subtype.ext (toQ_inj this)
  · rintro ⟨u, a, ha, hu⟩
    exact ⟨⟨a, ha⟩, Subtype.ext (Units.ext hu)⟩

noncomputable def q8Equiv : qZ ≃ q8 := Equiv.ofBijective q8Elem q8Elem_bij

theorem q8_pow (a : qZ) (n : ℕ) : ((q8Elem a) ^ n).1.1 = toQ (a.1 ^ n) := by
  have : ∀ n, toQ (a.1 ^ n) = toQ a.1 ^ n := by
    intro n
    induction n with
    | zero => simp [toQ_one]
    | succ n ih => rw [pow_succ, pow_succ, toQ_mul, ih]
  rw [this]; simp [q8Elem]

/-- `grp.foundations.false-finite-subgroup-of-division-ring.witness` -/
theorem finite_subgroup_of_division_ring_witness :
    Nat.card q8 = 8 ∧ (∀ u ∈ q8, (u : Quaternion ℚ) ≠ 0) ∧ ¬ IsCyclic q8 ∧
    {g : q8 | (g.1.1) ^ 2 + 1 = 0}.ncard = 6 ∧ {g : q8 | g ^ 4 = 1}.ncard = 8 ∧
    (let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩;
     let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩;
     let k : Quaternion ℝ := ⟨0, 0, 0, 1⟩;
     i ^ 2 + 1 = 0 ∧
     (∀ x : Quaternion ℝ, (x - i) * (x + i) = (x ^ 2 + 1) + (x * i - i * x)) ∧
     (∀ x : Quaternion ℝ, (x - i) * (x + i) = x ^ 2 + 1 ↔ x * i = i * x) ∧
     j ^ 2 + 1 = 0 ∧ (j - i) * (j + i) = j * i - i * j ∧ j * i - i * j = -2 * k ∧
     (j - i) * (j + i) ≠ 0) ∧
    ¬ ∀ (D : Type) [DivisionRing D] (G : Subgroup Dˣ), Finite G → IsCyclic G := by
  have fin : Finite q8 := Finite.of_equiv _ q8Equiv
  have card : Nat.card q8 = 8 := by
    rw [← Nat.card_congr q8Equiv, Nat.card_eq_fintype_card]; rfl
  have nc : ¬ IsCyclic q8 := by
    intro h
    letI := IsCyclic.commGroup (α := q8)
    have := mul_comm (q8Elem ⟨⟨0, 1, 0, 0⟩, by decide⟩) (q8Elem ⟨⟨0, 0, 1, 0⟩, by decide⟩)
    have h2 : toQ ⟨0, 1, 0, 0⟩ * toQ ⟨0, 0, 1, 0⟩ = toQ ⟨0, 0, 1, 0⟩ * toQ ⟨0, 1, 0, 0⟩ :=
      congrArg (fun g : q8 => g.1.1) this
    rw [← toQ_mul, ← toQ_mul] at h2
    exact absurd (toQ_inj h2) (by decide)
  have count : ∀ (P : q8 → Prop) (Q : qZ → Prop) [DecidablePred Q], (∀ a, P (q8Elem a) ↔ Q a) →
      {g | P g}.ncard = (Finset.univ.filter Q).card := by
    intro P Q _ h
    have : {g | P g} = q8Elem '' {a | Q a} := by
      ext g
      obtain ⟨a, rfl⟩ := q8Elem_bij.2 g
      rw [q8Elem_bij.1.mem_set_image]; exact h a
    rw [this, Set.ncard_image_of_injective _ q8Elem_bij.1, ncard_eq_filter]
  refine ⟨card, fun u _ => u.ne_zero, nc, ?_, ?_, ?_, ?_⟩
  · rw [count _ (fun a : qZ => a.1 ^ 2 + 1 = 0)]
    · decide
    · intro a
      have e : (q8Elem a).1.1 = toQ a.1 := rfl
      have e2 : toQ (a.1 ^ 2 + 1) = toQ a.1 ^ 2 + 1 := by
        rw [pow_two, pow_two, ← toQ_mul]; ext <;> simp [toQ]
      have e0 : toQ 0 = 0 := by ext <;> simp [toQ]
      rw [e, ← e2, ← e0, toQ_inj.eq_iff]
  · rw [count _ (fun a : qZ => a.1 ^ 4 = 1)]
    · decide
    · intro a
      rw [← toQ_inj.eq_iff, toQ_one, ← q8_pow a 4]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact Subtype.ext (Units.ext h)
  · intro i j k
    have id1 : ∀ x : Quaternion ℝ, (x - i) * (x + i) = (x ^ 2 + 1) + (x * i - i * x) := by
      intro x
      have hi : i * i = -1 := by ext <;> simp [i]
      rw [sub_mul, mul_add, mul_add, hi, pow_two]
      abel
    have hj : j ^ 2 + 1 = 0 := by rw [pow_two]; ext <;> simp [j]
    have hc : j * i - i * j = -2 * k := by
      have : j * i - i * j = -(k + k) := by ext <;> simp [i, j, k] <;> norm_num
      rw [this, neg_mul, two_mul]
    have hp : (j - i) * (j + i) = j * i - i * j := by rw [id1, hj, zero_add]
    refine ⟨by rw [pow_two]; ext <;> simp [i], id1, fun x => ?_, hj, hp, hc, ?_⟩
    · rw [id1, add_eq_left, sub_eq_zero]
    · rw [hp, hc]
      intro h
      have := congrArg QuaternionAlgebra.imK h
      rw [neg_mul, two_mul] at this
      simp [k] at this
  · intro h
    exact nc (h (Quaternion ℚ) q8 fin)

/-! ### Finitely generated abelian groups -/

/-- `grp.foundations.false-finitely-generated-abelian-is-cyclic.witness` -/
theorem finitely_generated_abelian_witness :
    (let V := Multiplicative (ZMod 2 × ZMod 2);
     let a : V := Multiplicative.ofAdd (1, 0);
     let b : V := Multiplicative.ofAdd (0, 1);
     a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * b = b * a ∧ (∀ x : V, x = 1 ∨ x = a ∨ x = b ∨ x = a * b) ∧
     Nat.card V = 4 ∧ Subgroup.closure {a, b} = ⊤ ∧
     (∀ x : V, Nat.card (Subgroup.zpowers x) ≤ 2) ∧
     (¬ ∃ x : V, a ∈ Subgroup.zpowers x ∧ b ∈ Subgroup.zpowers x) ∧
     ¬ IsCyclic V ∧ Group.rank V = 2) ∧
    ¬ ∀ (G : Type) [CommGroup G] [Group.FG G], IsCyclic G := by
  obtain ⟨a, ha⟩ : ∃ a : Multiplicative (ZMod 2 × ZMod 2), a = Multiplicative.ofAdd (1, 0) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Multiplicative (ZMod 2 × ZMod 2), b = Multiplicative.ofAdd (0, 1) :=
    ⟨_, rfl⟩
  have all : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
    subst ha hb; decide
  have sq : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1 := by decide
  have gen : Subgroup.closure {a, b} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have m1 : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
    have m2 : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
    rcases all x with h | h | h | h <;> rw [h]
    exacts [one_mem _, m1, m2, mul_mem m1 m2]
  have le2 : ∀ x : Multiplicative (ZMod 2 × ZMod 2), Nat.card (Subgroup.zpowers x) ≤ 2 := by
    intro x
    rw [Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (by norm_num) (sq x)
  have mem : ∀ x y : Multiplicative (ZMod 2 × ZMod 2), y ∈ Subgroup.zpowers x → y = 1 ∨ y = x := by
    rintro x y ⟨k, rfl⟩
    have h2 : x ^ (2 : ℤ) = 1 := by exact_mod_cast sq x
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Int.even_or_odd k
    · left
      change x ^ (j + j) = 1
      rw [← two_mul, zpow_mul, h2, one_zpow]
    · right
      change x ^ (2 * j + 1) = x
      rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  have a1 : a ≠ 1 := by subst ha; decide
  have b1 : b ≠ 1 := by subst hb; decide
  have ab : a ≠ b := by subst ha hb; decide
  have nboth : ¬ ∃ x, a ∈ Subgroup.zpowers x ∧ b ∈ Subgroup.zpowers x := by
    rintro ⟨x, h1, h2⟩
    have e1 := (mem x a h1).resolve_left a1
    have e2 := (mem x b h2).resolve_left b1
    exact ab (e1.trans e2.symm)
  have nc : ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    exact nboth ⟨g, hg a, hg b⟩
  have rk : Group.rank (Multiplicative (ZMod 2 × ZMod 2)) = 2 := by
    apply le_antisymm
    · have := Group.rank_le (G := Multiplicative (ZMod 2 × ZMod 2)) (S := {a, b}) (by simpa using gen)
      exact this.trans (Finset.card_le_two)
    · by_contra hlt
      obtain ⟨S, hc, hS⟩ := Group.rank_spec (Multiplicative (ZMod 2 × ZMod 2))
      have : S.card ≤ 1 := by omega
      apply nc
      rcases Finset.card_le_one_iff_subset_singleton.mp this with ⟨g, hg⟩
      refine ⟨g, fun x => ?_⟩
      have : Subgroup.closure (S : Set _) ≤ Subgroup.zpowers g := by
        rw [Subgroup.closure_le]
        intro s hs
        have := hg hs
        rw [Finset.mem_singleton] at this
        rw [this]; exact Subgroup.mem_zpowers g
      exact this (hS ▸ Subgroup.mem_top x)
  subst ha hb
  refine ⟨⟨sq _, sq _, mul_comm _ _, all, by rw [Nat.card_eq_fintype_card]; rfl, gen, le2, nboth,
    nc, rk⟩, ?_⟩
  intro h
  exact nc (h (Multiplicative (ZMod 2 × ZMod 2)))

/-! ### Products only -/

theorem closure_eq_words {G : Type*} [Group G] (S : Set G) (hS : ∀ x ∈ S, IsOfFinOrder x) :
    (Subgroup.closure S : Set G) = {x | ∃ l : List G, (∀ y ∈ l, y ∈ S) ∧ l.prod = x} := by
  ext x
  constructor
  · intro hx
    have : x ∈ Submonoid.closure S := by
      rw [← Subgroup.closure_toSubmonoid_of_isOfFinOrder hS]; exact hx
    exact Submonoid.exists_list_of_mem_closure this
  · rintro ⟨l, hl, rfl⟩
    exact list_prod_mem fun y hy => Subgroup.subset_closure (hl y hy)

/-- `grp.foundations.false-generated-by-products-only.witness` -/
theorem generated_by_products_only_witness :
    {x : ℤ | ∃ l : List ℤ, l ≠ [] ∧ (∀ y ∈ l, y ∈ ({1} : Set ℤ)) ∧ l.sum = x} = {x | 0 < x} ∧
    (0 : ℤ) ∉ {x : ℤ | 0 < x} ∧ (-1 : ℤ) ∉ {x : ℤ | 0 < x} ∧
    AddSubgroup.closure ({1} : Set ℤ) = ⊤ ∧
    (∀ a b : ℤ, 0 < a → 0 < b → 0 < a + b) ∧
    (∀ (G : Type) [Group G] (x : G), IsOfFinOrder x → x⁻¹ = x ^ (orderOf x - 1)) ∧
    (∀ (G : Type) [Group G] (S : Set G), (∀ x ∈ S, IsOfFinOrder x) →
      (Subgroup.closure S : Set G) = {x | ∃ l : List G, (∀ y ∈ l, y ∈ S) ∧ l.prod = x}) ∧
    (∀ (G : Type) [Group G] [Finite G] (S : Set G),
      (Subgroup.closure S : Set G) = {x | ∃ l : List G, (∀ y ∈ l, y ∈ S) ∧ l.prod = x}) ∧
    ¬ ∀ (G : Type) [Group G] (S : Set G),
      (Subgroup.closure S : Set G) = {x | ∃ l : List G, l ≠ [] ∧ (∀ y ∈ l, y ∈ S) ∧ l.prod = x} := by
  have e : {x : ℤ | ∃ l : List ℤ, l ≠ [] ∧ (∀ y ∈ l, y ∈ ({1} : Set ℤ)) ∧ l.sum = x}
      = {x | 0 < x} := by
    ext x
    constructor
    · rintro ⟨l, hl, h1, rfl⟩
      have : l = List.replicate l.length 1 :=
        List.eq_replicate_iff.mpr ⟨rfl, fun y hy => h1 y hy⟩
      have hl0 := List.length_pos_iff.mpr hl
      change 0 < l.sum
      rw [this]; simpa using hl0
    · intro hx
      change 0 < x at hx
      refine ⟨List.replicate x.toNat 1, ?_, ?_, ?_⟩
      · simp; omega
      · intro y hy; exact List.eq_of_mem_replicate hy
      · simp; omega
  have top : AddSubgroup.closure ({1} : Set ℤ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [AddSubgroup.mem_closure_singleton]
    exact ⟨x, by simp⟩
  refine ⟨e, by simp, by simp, top, fun a b => add_pos, ?_,
    fun G _ S => closure_eq_words S, fun G _ _ S => closure_eq_words S
      (fun x _ => isOfFinOrder_of_finite x), ?_⟩
  · intro G _ x hx
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hx.orderOf_pos, pow_orderOf_eq_one]
  · intro h
    have h1 := h (Multiplicative ℤ) {Multiplicative.ofAdd 1}
    have m : (1 : Multiplicative ℤ) ∈ (Subgroup.closure {Multiplicative.ofAdd (1 : ℤ)} : Set _) :=
      one_mem _
    rw [h1] at m
    obtain ⟨l, hl, hm, hp⟩ := m
    have : l = List.replicate l.length (Multiplicative.ofAdd 1) :=
      List.eq_replicate_iff.mpr ⟨rfl, fun y hy => hm y hy⟩
    rw [this, List.prod_replicate, ← ofAdd_nsmul] at hp
    have := congrArg Multiplicative.toAdd hp
    simp at this
    exact hl this

/-! ### A group inside a group -/

/-- `grp.foundations.false-group-inside-is-subgroup.witness` -/
theorem group_inside_witness :
    ((1 : ℝ) ∈ {x : ℝ | 0 < x} ∧ (∀ a b : ℝ, 0 < a → 0 < b → 0 < a * b) ∧
      (∀ a : ℝ, 0 < a → 0 < a⁻¹ ∧ a⁻¹ * a = 1)) ∧
    ((0 : ℝ) ∉ {x : ℝ | 0 < x} ∧ (∀ x : ℝ, 0 < x → ¬ 0 < -x) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → 0 < a + b) ∧
      (¬ ∃ e : ℝ, 0 < e ∧ ∀ x : ℝ, 0 < x → e + x = x) ∧
      ¬ ∃ H : AddSubgroup ℝ, (H : Set ℝ) = {x | 0 < x}) ∧
    (∀ n : ℕ, 2 ≤ n →
      Set.BijOn (fun k : ℤ => (k : ZMod n)) (Set.Ico (0 : ℤ) n) Set.univ ∧
      (1 : ℤ) ∈ Set.Ico (0 : ℤ) n ∧ (n - 1 : ℤ) ∈ Set.Ico (0 : ℤ) n ∧
      (1 : ℤ) + (n - 1) ∉ Set.Ico (0 : ℤ) n ∧
      (¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) = Set.Ico (0 : ℤ) n) ∧
      (∀ a b : ℕ, a < n → b < n → ((a + b) % n = a + b ↔ a + b < n)) ∧
      (∀ a b : ℤ, a ∈ Set.Ico (0 : ℤ) n → b ∈ Set.Ico (0 : ℤ) n →
        (a + b) % (n : ℤ) ∈ Set.Ico (0 : ℤ) n ∧
        (((a + b) % (n : ℤ) : ℤ) : ZMod n) = (a : ZMod n) + (b : ZMod n))) ∧
    ¬ ∀ (G : Type) [Group G] (s : Set G), Nonempty (Group s) →
      ∃ H : Subgroup G, (H : Set G) = s := by
  refine ⟨⟨by simp, fun a b => mul_pos, fun a ha => ⟨inv_pos.mpr ha, inv_mul_cancel₀ ha.ne'⟩⟩,
    ⟨by simp, fun x hx h => by linarith, fun a b => add_pos, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨e, he, h⟩
    have := h 1 one_pos
    linarith
  · rintro ⟨H, hH⟩
    have : (0 : ℝ) ∈ (H : Set ℝ) := H.zero_mem
    rw [hH] at this
    exact lt_irrefl (0 : ℝ) this
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    have h1 : (1 : ℤ) ∈ Set.Ico (0 : ℤ) n := ⟨by norm_num, by omega⟩
    have h2 : (n - 1 : ℤ) ∈ Set.Ico (0 : ℤ) n := ⟨by omega, by omega⟩
    have h3 : (1 : ℤ) + (n - 1) ∉ Set.Ico (0 : ℤ) n := fun h => by
      have := h.2; omega
    refine ⟨⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩, h1, h2, h3, ?_, ?_, fun a b _ _ =>
      ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
        by rw [ZMod.intCast_mod, Int.cast_add]⟩⟩
    · intro a ha b hb h
      have := (ZMod.intCast_eq_intCast_iff' a b n).mp h
      rwa [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] at this
    · intro z _
      refine ⟨z.val, ⟨by positivity, by exact_mod_cast z.val_lt⟩, ?_⟩
      simp
    · rintro ⟨H, hH⟩
      apply h3
      rw [← hH] at h1 h2 ⊢
      exact H.add_mem h1 h2
    · intro a b _ _
      constructor
      · intro h; rw [← h]; exact Nat.mod_lt _ (by omega)
      · exact Nat.mod_eq_of_lt
  · intro h
    let s : Set (Multiplicative ℝ) := {x | 0 < x.toAdd}
    have e : s ≃ Units.posSubgroup ℝ :=
      { toFun := fun x => ⟨Units.mk0 x.1.toAdd (ne_of_gt x.2), x.2⟩
        invFun := fun u => ⟨Multiplicative.ofAdd (u.1 : ℝ), u.2⟩
        left_inv := fun x => rfl
        right_inv := fun u => Subtype.ext (Units.ext rfl) }
    obtain ⟨H, hH⟩ := h (Multiplicative ℝ) s ⟨e.group⟩
    have : (1 : Multiplicative ℝ) ∈ (H : Set _) := H.one_mem
    rw [hH] at this
    exact lt_irrefl (0 : ℝ) this

/-! ### A group inside a monoid -/

def allT (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t, t; t, t]

theorem allT_mul (s t : ℝ) : allT s * allT t = allT (2 * s * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [allT, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A subset of a monoid that is a group under the restricted operation. -/
def IsGroupIn {M : Type*} [Monoid M] (s : Set M) : Prop :=
  (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧
    ∃ e ∈ s, (∀ a ∈ s, e * a = a ∧ a * e = a) ∧ ∀ a ∈ s, ∃ b ∈ s, b * a = e ∧ a * b = e

theorem groups_with_one {M : Type*} [Monoid M] (s : Set M) :
    (IsGroupIn s ∧ (1 : M) ∈ s) ↔ ∃ H : Subgroup Mˣ, Units.val '' (H : Set Mˣ) = s := by
  constructor
  · rintro ⟨⟨hc, e, he, hn, hi⟩, h1⟩
    have e1 : e = 1 := by
      have := (hn 1 h1).1
      rwa [mul_one] at this
    subst e1
    refine ⟨{ carrier := {u | u.1 ∈ s ∧ (u⁻¹).1 ∈ s}
              mul_mem' := fun {u v} hu hv => ⟨hc _ hu.1 _ hv.1, by
                rw [mul_inv_rev]; exact hc _ hv.2 _ hu.2⟩
              one_mem' := by simpa using h1
              inv_mem' := fun {u} hu => ⟨hu.2, by simpa using hu.1⟩ }, ?_⟩
    ext a
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu.1
    · intro ha
      obtain ⟨b, hb, h2, h3⟩ := hi a ha
      exact ⟨⟨a, b, h3, h2⟩, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨H, rfl⟩
    have h1 : (1 : M) ∈ Units.val '' (H : Set Mˣ) := ⟨1, H.one_mem, rfl⟩
    refine ⟨⟨?_, 1, h1, fun a _ => ⟨one_mul a, mul_one a⟩, ?_⟩, h1⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact ⟨u * v, H.mul_mem hu hv, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, ⟨u⁻¹, H.inv_mem hu, rfl⟩, u.inv_mul, u.mul_inv⟩

/-- `grp.foundations.false-group-needs-ambient-identity.witness` -/
theorem group_needs_ambient_identity_witness :
    (let s : Set (ZMod 10) := {2, 4, 6, 8};
      ((2 : ZMod 10) * 2 = 4 ∧ (2 : ZMod 10) * 4 = 8 ∧ (2 : ZMod 10) * 6 = 2 ∧
       (2 : ZMod 10) * 8 = 6 ∧ (4 : ZMod 10) * 4 = 6 ∧ (4 : ZMod 10) * 6 = 4 ∧
       (4 : ZMod 10) * 8 = 2 ∧ (6 : ZMod 10) * 6 = 6 ∧ (6 : ZMod 10) * 8 = 8 ∧
       (8 : ZMod 10) * 8 = 4) ∧
      IsGroupIn s ∧ (∀ x ∈ s, 6 * x = x) ∧
      ((2 : ZMod 10) ^ 1 = 2 ∧ (2 : ZMod 10) ^ 2 = 4 ∧ (2 : ZMod 10) ^ 3 = 8 ∧
        (2 : ZMod 10) ^ 4 = 6) ∧
      (1 : ZMod 10) ∉ s ∧ (6 : ZMod 10) * 6 = 6 * 1 ∧ (6 : ZMod 10) ≠ 1 ∧
      ¬ IsUnit (6 : ZMod 10)) ∧
    (let T : Set (Matrix (Fin 2) (Fin 2) ℝ) := {A | ∃ t : ℝ, t ≠ 0 ∧ A = allT t};
      (∀ s t : ℝ, allT s * allT t = allT (2 * s * t)) ∧
      (∀ t : ℝ, allT (1 / 2) * allT t = allT t ∧ allT t * allT (1 / 2) = allT t) ∧
      (∀ t : ℝ, t ≠ 0 → allT (1 / (4 * t)) ∈ T ∧ allT (1 / (4 * t)) * allT t = allT (1 / 2) ∧
        allT t * allT (1 / (4 * t)) = allT (1 / 2)) ∧
      IsGroupIn T ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ T ∧ (allT (1 / 2)).det = 0 ∧
      ¬ IsUnit (allT (1 / 2))) ∧
    (∀ (M : Type) [Monoid M] (s : Set M),
      (IsGroupIn s ∧ (1 : M) ∈ s) ↔ ∃ H : Subgroup Mˣ, Units.val '' (H : Set Mˣ) = s) ∧
    ¬ ∀ (M : Type) [Monoid M] (s : Set M), IsGroupIn s → (1 : M) ∈ s := by
  have g10 : IsGroupIn ({2, 4, 6, 8} : Set (ZMod 10)) := by
    refine ⟨?_, 6, by simp, ?_, ?_⟩ <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
        exists_eq_or_imp, exists_eq_left] <;> decide
  have n1 : (1 : ZMod 10) ∉ ({2, 4, 6, 8} : Set (ZMod 10)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have mul1 : ∀ t : ℝ, allT (1 / 2) * allT t = allT t ∧ allT t * allT (1 / 2) = allT t := by
    intro t
    rw [allT_mul, allT_mul]
    constructor <;> congr 1 <;> ring
  have inv : ∀ t : ℝ, t ≠ 0 → allT (1 / (4 * t)) * allT t = allT (1 / 2) ∧
      allT t * allT (1 / (4 * t)) = allT (1 / 2) := by
    intro t ht
    rw [allT_mul, allT_mul]
    constructor <;> congr 1 <;> field_simp <;> ring
  have gT : IsGroupIn {A : Matrix (Fin 2) (Fin 2) ℝ | ∃ t : ℝ, t ≠ 0 ∧ A = allT t} := by
    refine ⟨?_, allT (1 / 2), ⟨1 / 2, by norm_num, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      exact ⟨2 * s * t, by positivity, allT_mul s t⟩
    · rintro _ ⟨t, _, rfl⟩; exact mul1 t
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨allT (1 / (4 * t)), ⟨_, by positivity, rfl⟩, inv t ht⟩
  have det : (allT (1 / 2)).det = 0 := by simp [allT, Matrix.det_fin_two]
  refine ⟨⟨by decide, g10, ?_, by decide, n1, by decide, by decide, by decide⟩,
    ⟨allT_mul, mul1, fun t ht => ⟨⟨_, by positivity, rfl⟩, inv t ht⟩, gT, ?_, det, ?_⟩,
    fun M _ s => groups_with_one s, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]; decide
  · rintro ⟨t, ht, h⟩
    have := congrFun (congrFun h 0) 1
    simp [allT] at this
    exact ht this.symm
  · rw [Matrix.isUnit_iff_isUnit_det, det]
    exact not_isUnit_zero
  · intro h
    exact n1 (h (ZMod 10) _ g10)

end Arche.Lessons.Sol.L1.B04
