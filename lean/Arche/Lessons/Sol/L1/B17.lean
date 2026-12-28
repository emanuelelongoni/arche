import Mathlib
import Arche.Lessons.GroupProofs.Foundations.CoprimeFactorsWordsCubes

/-!
# Worked solutions: exponents and first consequences
-/

namespace Arche.Lessons.Sol.L1.B17

open Subgroup

/-! ## Exponents 11 -/

theorem inv_pair {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ = a⁻¹ * b⁻¹ ↔ a * b = b * a := by
  rw [mul_inv_rev]
  constructor
  · intro h
    have := congrArg (·⁻¹) h
    simpa using this
  · intro h
    have := congrArg (·⁻¹) h
    simpa using this

theorem square_pair {G : Type*} [Group G] (a b : G) :
    (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * b = b * a := by
  have e1 : (a * b) ^ 2 = a * (b * a) * b := by simp only [pow_two, mul_assoc]
  have e2 : a ^ 2 * b ^ 2 = a * (a * b) * b := by simp only [pow_two, mul_assoc]
  rw [e1, e2]
  constructor
  · intro h
    exact (mul_left_cancel (mul_right_cancel h)).symm
  · intro h
    rw [h]

/-- Atom `x.grp.foundations.exponents.11.solution`. -/
theorem exponents11 {G : Type*} [Group G] :
    ((∀ a b : G, a * b = b * a) ↔ ∀ a b : G, (a * b)⁻¹ = a⁻¹ * b⁻¹) ∧
    ((∀ a b : G, a * b = b * a) ↔ ∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2) ∧
    (∀ a b : G, (a * b)⁻¹ = a⁻¹ * b⁻¹ ↔ a * b = b * a) ∧
    (∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * b = b * a) :=
  ⟨forall₂_congr fun a b => (inv_pair a b).symm,
    forall₂_congr fun a b => (square_pair a b).symm, inv_pair, square_pair⟩

/-! ## Exponents 12 -/

/-- Atom `x.grp.foundations.exponents.12.solution`. -/
theorem exponents12 {G : Type*} [Group G] [Finite G] :
    (Odd (Nat.card G) →
      Function.Bijective (fun x : G => x ^ 2) ∧
      (∀ x : G, (x ^ ((orderOf x + 1) / 2)) ^ 2 = x) ∧
      (∀ x : G, ∃! y : G, y ^ 2 = x) ∧
      (∀ x y : G, y ^ 2 = x → y = x ^ ((orderOf x + 1) / 2))) ∧
    (Even (Nat.card G) → ¬ Function.Injective (fun x : G => x ^ 2)) := by
  constructor
  · intro hodd
    have key : ∀ x : G, (x ^ ((orderOf x + 1) / 2)) ^ 2 = x := by
      intro x
      have hk : Odd (orderOf x) := hodd.of_dvd_nat (orderOf_dvd_natCard x)
      obtain ⟨j, hj⟩ := hk
      have e : (orderOf x + 1) / 2 * 2 = orderOf x + 1 := by omega
      rw [← pow_mul, e, pow_succ, pow_orderOf_eq_one, one_mul]
    have hsurj : Function.Surjective (fun x : G => x ^ 2) := fun x => ⟨_, key x⟩
    have hinj : Function.Injective (fun x : G => x ^ 2) := Finite.injective_iff_surjective.2 hsurj
    refine ⟨⟨hinj, hsurj⟩, key, fun x => ⟨_, key x, fun y hy => ?_⟩, fun x y hy => ?_⟩
    · exact hinj (hy.trans (key x).symm)
    · exact hinj (hy.trans (key x).symm)
  · intro heven hinj
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (even_iff_two_dvd.1 heven)
    have h1 : t ^ 2 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
    have : t = 1 := hinj (by simp [h1])
    rw [this, orderOf_one] at ht
    exact absurd ht (by norm_num)

/-! ## The Heisenberg group over F₃ -/

@[ext] structure Heis where
  u : ZMod 3
  v : ZMod 3
  w : ZMod 3
  deriving DecidableEq

instance : Fintype Heis :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun h => (h.u, h.v, h.w)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : Mul Heis := ⟨fun a b => ⟨a.u + b.u, a.v + b.v, a.w + b.w + a.u * b.v⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun a => ⟨-a.u, -a.v, -a.w + a.u * a.v⟩⟩

@[simp] theorem Heis.mul_def (a b : Heis) :
    a * b = ⟨a.u + b.u, a.v + b.v, a.w + b.w + a.u * b.v⟩ := rfl
@[simp] theorem Heis.one_def : (1 : Heis) = ⟨0, 0, 0⟩ := rfl
@[simp] theorem Heis.inv_def (a : Heis) : a⁻¹ = ⟨-a.u, -a.v, -a.w + a.u * a.v⟩ := rfl

instance : Group Heis := Group.ofLeftAxioms
  (fun a b c => by ext <;> simp only [Heis.mul_def] <;> ring)
  (fun a => by ext <;> simp)
  (fun a => by ext <;> simp only [Heis.mul_def, Heis.one_def, Heis.inv_def] <;> ring)

/-- The 3 × 3 unitriangular matrix that an element of `Heis` stands for. -/
def Heis.mat (a : Heis) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, a.u, a.w; 0, 1, a.v; 0, 0, 1]

theorem Heis.mat_injective : Function.Injective Heis.mat := by
  intro a b h
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 2
  have h3 := congrFun (congrFun h 0) 2
  simp [Heis.mat] at h1 h2 h3
  exact Heis.ext h1 h2 h3

theorem Heis.mat_mul : ∀ a b : Heis, (a * b).mat = a.mat * b.mat := by decide +kernel

theorem Heis.mat_one : (1 : Heis).mat = 1 := by decide

theorem Heis.card : Nat.card Heis = 27 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem Heis.cube : ∀ a : Heis, a ^ 3 = 1 := by decide +kernel

theorem Heis.cube_law (a b : Heis) : (a * b) ^ 3 = a ^ 3 * b ^ 3 := by
  simp [Heis.cube]

theorem Heis.not_comm : (⟨1, 0, 0⟩ : Heis) * ⟨0, 1, 0⟩ ≠ ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by decide

/-! ## Exponents 17 -/

theorem nonabelian_cube_card {G : Type*} [Group G] [Finite G]
    (hna : ∃ a b : G, a * b ≠ b * a) (h3 : ∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) :
    27 ≤ Nat.card G := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cl := Arche.Lessons.GroupProofs.Foundations.CoprimeFactorsWordsCubes.cubeLaw h3
  have hcent : ∀ x : G, x ^ 3 ∈ center G := cl.2.2.1.1
  have hord : ∃ x : G, orderOf x = 3 := by
    by_contra h
    push Not at h
    obtain ⟨a, b, hab⟩ := hna
    exact hab (cl.2.2.2 h a b)
  let f : G →* G := MonoidHom.mk' (fun x => x ^ 3) h3
  have hfz : f.range ≤ center G := by
    rintro _ ⟨x, rfl⟩
    exact hcent x
  have hker3 : IsPGroup 3 f.ker := by
    intro x
    refine ⟨1, ?_⟩
    have : (x : G) ^ 3 = 1 := x.2
    ext
    simpa using this
  obtain ⟨k, hk⟩ := hker3.exists_card_eq
  have hcard : Nat.card G = Nat.card f.ker * Nat.card f.range := by
    rw [← Subgroup.index_ker f, mul_comm, Subgroup.index_mul_card]
  have hidx : f.range.index = Nat.card f.ker := by
    have h1 := Subgroup.index_mul_card f.range
    rw [hcard] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have hdvd : (center G).index ∣ 3 ^ k := by
    rw [← hk, ← hidx]
    exact Subgroup.index_dvd_of_le hfz
  obtain ⟨j, hjk, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hdvd
  have hnc : ¬ IsCyclic (G ⧸ center G) := by
    intro h
    obtain ⟨a, b, hab⟩ := hna
    letI := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (center G))
      (by rw [QuotientGroup.ker_mk'])
    exact hab (this.mul_comm a b)
  have hqc : Nat.card (G ⧸ center G) = 3 ^ j := by
    rw [← Subgroup.index_eq_card, hj]
  have hj2 : 2 ≤ j := by
    by_contra h
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · apply hnc
      haveI : Subsingleton (G ⧸ center G) :=
        (Nat.card_eq_one_iff_unique.1 (by simpa using hqc)).1
      infer_instance
    · exact hnc (isCyclic_of_prime_card (p := 3) (by simpa using hqc))
  have h9 : 9 ∣ (center G).index := by
    rw [hj]; exact pow_dvd_pow 3 hj2
  have h9k : 9 ≤ Nat.card f.ker := by
    rw [hk]
    exact Nat.pow_le_pow_right (by norm_num : 0 < 3) (le_trans hj2 hjk)
  by_contra hlt
  push Not at hlt
  have hrpos : 0 < Nat.card f.range := Nat.card_pos
  have hr : Nat.card f.range < 3 := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul h9k h
    omega
  have hker9 : Nat.card f.ker = 9 := by
    have hlt27 : Nat.card f.ker < 27 := by
      have := Nat.le_mul_of_pos_right (Nat.card f.ker) hrpos
      omega
    rw [hk] at hlt27 h9k ⊢
    have h3k : k < 3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1
      (show 3 ^ k < 3 ^ 3 by simpa using hlt27)
    have : 2 ≤ k := le_trans hj2 hjk
    have : k = 2 := by omega
    subst this; rfl
  obtain ⟨a, b, hab⟩ := hna
  have hr12 : Nat.card f.range = 1 ∨ Nat.card f.range = 2 := by omega
  rcases hr12 with hr1 | hr2
  · have hG : Nat.card G = 3 ^ 2 := by rw [hcard, hker9, hr1]; norm_num
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hG
    exact hab (mul_comm' a b)
  · have hG : Nat.card G = 18 := by rw [hcard, hker9, hr2]
    have hzdvd : Nat.card f.range ∣ Nat.card (center G) := Subgroup.card_dvd_of_le hfz
    have hzi := Subgroup.card_mul_index (center G)
    rw [hG] at hzi
    have h9i : (center G).index = 9 ∨ (center G).index = 18 := by
      have hi : (center G).index ∣ 18 := ⟨_, by rw [mul_comm]; exact hzi.symm⟩
      have hile : (center G).index ≤ 18 := Nat.le_of_dvd (by norm_num) hi
      have hi0 : (center G).index ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hzi; omega
      obtain ⟨m, hm⟩ := h9
      omega
    rw [hr2] at hzdvd
    have hz2 : Nat.card (center G) = 2 := by
      rcases h9i with h | h
      · rw [h] at hzi; omega
      · rw [h] at hzi
        have : Nat.card (center G) = 1 := by omega
        rw [this] at hzdvd
        omega
    have hcop : Nat.Coprime (Nat.card f.ker) (Nat.card (center G)) := by
      rw [hker9, hz2]; decide
    have hcompl : IsComplement' f.ker (center G) :=
      isComplement'_of_coprime (by rw [hker9, hz2, hG]) hcop
    have : IsMulCommutative f.ker :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (by rw [hker9]; rfl)
    have dec : ∀ g : G, ∃ t ∈ f.ker, ∃ z ∈ center G, g = t * z := by
      intro g
      obtain ⟨⟨t, z⟩, h⟩ := hcompl.surjective g
      exact ⟨t, t.2, z, z.2, h.symm⟩
    obtain ⟨t, ht, z, hz, rfl⟩ := dec a
    obtain ⟨t', ht', z', hz', rfl⟩ := dec b
    have htt : t * t' = t' * t := by
      have := mul_comm' (⟨t, ht⟩ : f.ker) ⟨t', ht'⟩
      exact congrArg Subtype.val this
    have c1 := mem_center_iff.1 hz
    have c2 := mem_center_iff.1 hz'
    apply hab
    calc t * z * (t' * z') = t * (z * t') * z' := by simp only [mul_assoc]
      _ = t * t' * (z * z') := by rw [← c1 t']; simp only [mul_assoc]
      _ = t' * t * (z' * z) := by rw [htt, c2 z]
      _ = t' * (t * z') * z := by simp only [mul_assoc]
      _ = t' * z' * (t * z) := by rw [c2 t]; simp only [mul_assoc]

/-- Atom `x.grp.foundations.exponents.17.solution`. -/
theorem exponents17 :
    (∀ (G : Type*) [Group G] [Finite G], (∃ a b : G, a * b ≠ b * a) →
      (∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) → 27 ≤ Nat.card G) ∧
    (Nat.card Heis = 27 ∧ (∃ a b : Heis, a * b ≠ b * a) ∧
      ∀ a b : Heis, (a * b) ^ 3 = a ^ 3 * b ^ 3) :=
  ⟨fun _ _ _ h h3 => nonabelian_cube_card h h3, Heis.card, ⟨_, _, Heis.not_comm⟩, Heis.cube_law⟩

/-! ## Exponents 19 -/

/-- Atom `x.grp.foundations.exponents.19.solution`. -/
theorem exponents19 :
    (∀ (M : Type*) [Monoid M] (g a c : M), g * a = c * g → ∀ n : ℕ, g * a ^ n = c ^ n * g) ∧
    (∀ (G : Type*) [Group G] (g a : G) (n : ℤ), (g * a * g⁻¹) ^ n = g * a ^ n * g⁻¹) ∧
    (let g : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0];
     let a : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 5, 3];
     let c : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 7];
     g * a = c * g ∧ g.det = 0 ∧ ¬ IsUnit g ∧
       ∀ n : ℕ, g * a ^ n = c ^ n * g ∧ c ^ n * g = !![2 ^ n, 0; 0, 0] ∧
         (a ^ n) 0 0 = 2 ^ n ∧ (a ^ n) 0 1 = 0) := by
  refine ⟨fun M _ g a c h n => (SemiconjBy.pow_right (show SemiconjBy g a c from h) n),
    fun G _ g a n => conj_zpow, ?_⟩
  intro g a c
  have h1 : g * a = c * g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, a, c, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : g.det = 0 := by simp [g, Matrix.det_fin_two]
  have h3 : ¬ IsUnit g := by
    rw [Matrix.isUnit_iff_isUnit_det, h2]
    exact not_isUnit_zero
  have h4 : ∀ n : ℕ, c ^ n * g = !![2 ^ n, 0; 0, 0] := by
    intro n
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [g]
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [c, Matrix.mul_apply, Fin.sum_univ_two, pow_succ']
  refine ⟨h1, h2, h3, fun n => ?_⟩
  have h5 : g * a ^ n = c ^ n * g := SemiconjBy.pow_right (show SemiconjBy g a c from h1) n
  have h6 := h5.trans (h4 n)
  have h00 := congrFun (congrFun h6 0) 0
  have h01 := congrFun (congrFun h6 0) 1
  simp [g, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  exact ⟨h5, h4 n, h00, h01⟩

/-! ## Exponents 20 -/

/-- Atom `x.grp.foundations.exponents.20.solution`. -/
theorem exponents20 :
    (∀ (G : Type*) [Group G] (n : ℤ), (∀ a b : G, (a * b) ^ n = a ^ n * b ^ n) →
      ∀ a b : G, a ^ (n - 1) * b ^ n = b ^ n * a ^ (n - 1)) ∧
    ((∀ a b : Heis, (a * b) ^ 3 = a ^ 3 * b ^ 3) ∧
      (∀ a : Heis, a ^ 3 = 1) ∧
      (⟨1, 0, 0⟩ : Heis) ^ 2 = ⟨2, 0, 0⟩ ∧
      (⟨1, 0, 0⟩ : Heis) ^ 2 * ⟨0, 1, 0⟩ = ⟨2, 1, 2⟩ ∧
      (⟨0, 1, 0⟩ : Heis) * (⟨1, 0, 0⟩ : Heis) ^ 2 = ⟨2, 1, 0⟩ ∧
      (⟨1, 0, 0⟩ : Heis) ^ (3 - 1) ∉ center Heis) := by
  refine ⟨?_, Heis.cube_law, Heis.cube, by decide, by decide, by decide, ?_⟩
  · intro G _ n h a b
    have shift : (b * a) ^ (n - 1) = a ^ (n - 1) * b ^ (n - 1) := by
      have h1 : (a * b) ^ n = a * (b * a) ^ (n - 1) * b := by
        have e : (a * b) = a * (b * a) * a⁻¹ := by group
        conv_lhs => rw [e, conj_zpow]
        rw [show (b * a) ^ n = (b * a) ^ (n - 1) * (b * a) by
          rw [← zpow_add_one, sub_add_cancel]]
        group
      rw [h a b] at h1
      have h2 : a ^ n = a * a ^ (n - 1) := by rw [← zpow_one_add, add_sub_cancel]
      have h3 : b ^ n = b ^ (n - 1) * b := by rw [← zpow_add_one, sub_add_cancel]
      rw [h2, h3, ← mul_assoc, mul_assoc a (a ^ (n - 1))] at h1
      exact (mul_left_cancel (mul_right_cancel h1)).symm
    have h4 : (b * a) ^ n = a ^ (n - 1) * b ^ n * a := by
      have h5 : (b * a) ^ n = (b * a) ^ (n - 1) * (b * a) := by
        rw [← zpow_add_one, sub_add_cancel]
      have h3 : b ^ n = b ^ (n - 1) * b := by rw [← zpow_add_one, sub_add_cancel]
      rw [h5, shift, h3]
      simp only [mul_assoc]
    rw [h b a] at h4
    have h6 : b ^ n * a ^ n = b ^ n * a ^ (n - 1) * a := by
      rw [mul_assoc, ← zpow_add_one, sub_add_cancel]
    rw [h6] at h4
    exact (mul_right_cancel h4).symm
  · intro h
    have := mem_center_iff.1 h ⟨0, 1, 0⟩
    revert this
    decide

/-! ## First consequences 1 -/

/-- Atom `x.grp.foundations.first-consequences.01.solution`. -/
theorem first01 :
    (∀ (G : Type*) [Group G] (a b c x : G), a * x * b = c ↔ x = a⁻¹ * c * b⁻¹) ∧
    (let a : Equiv.Perm (Fin 3) := c[0, 1, 2];
     let b : Equiv.Perm (Fin 3) := c[0, 1];
     let d : Equiv.Perm (Fin 3) := c[1, 2];
     a⁻¹ = c[0, 2, 1] ∧ b⁻¹ = b ∧ a⁻¹ * d * b⁻¹ = c[0, 1, 2] ∧ a * c[0, 1, 2] * b = d ∧
       a⁻¹ * b⁻¹ * d = 1 ∧ a * 1 * b = c[0, 2] ∧ a * 1 * b ≠ d) := by
  refine ⟨fun G _ a b c x => ⟨fun h => ?_, fun h => ?_⟩, by decide⟩
  · rw [← h]; group
  · rw [h]; group

/-! ## First consequences 2 -/

/-- Atom `x.grp.foundations.first-consequences.02.solution`. -/
theorem first02 :
    (∀ (G : Type*) [Group G] (x : G), x * x = x → x = 1) ∧
    ((0 : ℤ) * 0 = 0 ∧ (0 : ℤ) ≠ 1 ∧ (0 : ℤ) * 1 = 0 * 2 ∧ (1 : ℤ) ≠ 2 ∧ ¬ IsUnit (0 : ℤ)) ∧
    ¬ (∀ (M : Type) [Monoid M] (x : M), x * x = x → x = 1) := by
  refine ⟨fun G _ x h => mul_left_cancel (h.trans (mul_one x).symm),
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, not_isUnit_zero⟩, fun h => ?_⟩
  exact zero_ne_one (h ℤ 0 (mul_zero 0))

/-! ## First consequences 3 -/

/-- Atom `x.grp.foundations.first-consequences.03.solution`. -/
theorem first03 {S : Type*} [Semigroup S] (e : S) (he : ∀ x : S, x * e = x)
    (x y : S) (hx : x * x = x) (hy : x * y = e) :
    x = x * e ∧ x * e = x * (x * y) ∧ x * (x * y) = (x * x) * y ∧ (x * x) * y = x * y ∧
      x * y = e ∧ x = e := by
  have h1 : x = x * e := (he x).symm
  have h2 : x * e = x * (x * y) := by rw [hy]
  have h3 : x * (x * y) = (x * x) * y := (mul_assoc x x y).symm
  have h4 : (x * x) * y = x * y := by rw [hx]
  exact ⟨h1, h2, h3, h4, hy, h1.trans (h2.trans (h3.trans (h4.trans hy)))⟩

/-! ## First consequences 4 -/

/-- Atom `x.grp.foundations.first-consequences.04.solution`. The symmetries of a rectangle are the
sign changes of the two coordinates, `ℤˣ × ℤˣ`: `h = (1, -1)`, `v = (-1, 1)`, `r = (-1, -1)`. -/
theorem first04 :
    -- the elements of the two groups and their multiplication tables
    (∀ x : ZMod 5, IsUnit x ↔ x ∈ ({1, 2, 3, 4} : Finset (ZMod 5))) ∧
    (∀ i j : Fin 4, (![1, 2, 3, 4] i : ZMod 5) * ![1, 2, 3, 4] j =
      (![![1, 2, 3, 4], ![2, 4, 1, 3], ![3, 1, 4, 2], ![4, 3, 2, 1]] : Fin 4 → Fin 4 → ZMod 5) i j) ∧
    (∀ x : ZMod 8, IsUnit x ↔ x ∈ ({1, 3, 5, 7} : Finset (ZMod 8))) ∧
    (∀ i j : Fin 4, (![1, 3, 5, 7] i : ZMod 8) * ![1, 3, 5, 7] j =
      (![![1, 3, 5, 7], ![3, 1, 7, 5], ![5, 7, 1, 3], ![7, 5, 3, 1]] : Fin 4 → Fin 4 → ZMod 8) i j) ∧
    (∃ f : (ZMod 5)ˣ ≃* Multiplicative (ZMod 4),
      ∀ x : (ZMod 5)ˣ,
        ((x : ZMod 5) = 1 → f x = Multiplicative.ofAdd 0) ∧
        ((x : ZMod 5) = 2 → f x = Multiplicative.ofAdd 1) ∧
        ((x : ZMod 5) = 4 → f x = Multiplicative.ofAdd 2) ∧
        ((x : ZMod 5) = 3 → f x = Multiplicative.ofAdd 3)) ∧
    (∃ f : (ZMod 8)ˣ ≃* ℤˣ × ℤˣ,
      ∀ x : (ZMod 8)ˣ,
        ((x : ZMod 8) = 1 → f x = (1, 1)) ∧
        ((x : ZMod 8) = 3 → f x = (1, -1)) ∧
        ((x : ZMod 8) = 5 → f x = (-1, 1)) ∧
        ((x : ZMod 8) = 7 → f x = (-1, -1))) ∧
    IsEmpty ((ZMod 5)ˣ ≃* ℤˣ × ℤˣ) ∧
    IsEmpty ((ZMod 8)ˣ ≃* Multiplicative (ZMod 4)) ∧
    (∀ f : (ZMod 8)ˣ ≃ ℤˣ × ℤˣ, f 1 = 1 → ∀ x y : (ZMod 8)ˣ, f (x * y) = f x * f y) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨?_, ?_, ⟨fun f => ?_⟩, ⟨fun f => ?_⟩, fun f h1 x y => ?_⟩
  · let u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    let g : (ZMod 5)ˣ → Multiplicative (ZMod 4) := fun x =>
      Multiplicative.ofAdd (if (x : ZMod 5) = 1 then 0 else if (x : ZMod 5) = 2 then 1
        else if (x : ZMod 5) = 4 then 2 else 3)
    let gi : Multiplicative (ZMod 4) → (ZMod 5)ˣ := fun z => u ^ (Multiplicative.toAdd z).val
    refine ⟨{ toFun := g, invFun := gi, left_inv := ?_, right_inv := ?_, map_mul' := ?_ }, ?_⟩
    · unfold Function.LeftInverse; decide
    · unfold Function.RightInverse Function.LeftInverse; decide
    · decide
    · change ∀ x : (ZMod 5)ˣ, ((x : ZMod 5) = 1 → g x = _) ∧ ((x : ZMod 5) = 2 → g x = _) ∧
        ((x : ZMod 5) = 4 → g x = _) ∧ ((x : ZMod 5) = 3 → g x = _)
      decide
  · let g : (ZMod 8)ˣ → ℤˣ × ℤˣ := fun x =>
      if (x : ZMod 8) = 1 then (1, 1) else if (x : ZMod 8) = 3 then (1, -1)
        else if (x : ZMod 8) = 5 then (-1, 1) else (-1, -1)
    let a : (ZMod 8)ˣ := ⟨3, 3, by decide, by decide⟩
    let b : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩
    let gi : ℤˣ × ℤˣ → (ZMod 8)ˣ := fun p =>
      (if p.2 = 1 then 1 else a) * (if p.1 = 1 then 1 else b)
    refine ⟨{ toFun := g, invFun := gi, left_inv := ?_, right_inv := ?_, map_mul' := ?_ }, ?_⟩
    · unfold Function.LeftInverse; decide
    · unfold Function.RightInverse Function.LeftInverse; decide
    · decide
    · change ∀ x : (ZMod 8)ˣ, ((x : ZMod 8) = 1 → g x = _) ∧ ((x : ZMod 8) = 3 → g x = _) ∧
        ((x : ZMod 8) = 5 → g x = _) ∧ ((x : ZMod 8) = 7 → g x = _)
      decide
  · have h : ∀ x : (ZMod 5)ˣ, x * x = 1 := fun x => by
      apply f.injective
      rw [map_mul, map_one]
      generalize f x = p
      revert p
      decide
    revert h
    decide
  · have h : ∀ z : Multiplicative (ZMod 4), z * z = 1 := fun z => by
      obtain ⟨x, rfl⟩ := f.surjective z
      rw [← map_mul]
      have : x * x = 1 := by revert x; decide
      rw [this, map_one]
    revert h
    decide
  · have sq : ∀ z : (ZMod 8)ˣ, z * z = 1 := by decide
    have src : ∀ a b : (ZMod 8)ˣ, a = 1 ∨ b = 1 ∨ a = b ∨
        (a * b ≠ 1 ∧ a * b ≠ a ∧ a * b ≠ b) := by decide
    have tsq : ∀ z : ℤˣ × ℤˣ, z * z = 1 := by decide
    have tgt : ∀ a b c : ℤˣ × ℤˣ, a ≠ 1 → b ≠ 1 → a ≠ b → c ≠ 1 → c ≠ a → c ≠ b → c = a * b := by
      decide
    have ne : ∀ z : (ZMod 8)ˣ, z ≠ 1 → f z ≠ 1 := fun z hz h => hz (f.injective (h.trans h1.symm))
    by_cases hx : x = 1
    · rw [hx, one_mul, h1, one_mul]
    by_cases hy : y = 1
    · rw [hy, mul_one, h1, mul_one]
    by_cases hxy : x = y
    · rw [hxy, sq, h1, tsq]
    obtain ⟨c1, c2, c3⟩ := ((src x y).resolve_left hx |>.resolve_left hy).resolve_left hxy
    exact tgt _ _ _ (ne x hx) (ne y hy) (f.injective.ne hxy) (ne _ c1) (f.injective.ne c2)
      (f.injective.ne c3)


/-! ## First consequences 5 -/

/-- Atom `x.grp.foundations.first-consequences.05.solution`. -/
theorem first05 {G : Type*} [Group G] (a b : G) :
    (∀ n : ℤ, (a * b * a⁻¹) ^ n = a * b ^ n * a⁻¹) ∧
    (∀ k : ℤ, a * b * a⁻¹ = b ^ k → ∀ n : ℤ, a * b ^ n * a⁻¹ = b ^ (k * n)) :=
  ⟨fun _ => conj_zpow, fun k h n => by rw [← conj_zpow, h, zpow_mul]⟩

/-! ## First consequences 6 -/

/-- Atom `x.grp.foundations.first-consequences.06.solution`. -/
theorem first06 :
    (∀ (G : Type*) [Group G], (∀ a b : G, (a * b)⁻¹ = a⁻¹ * b⁻¹) → ∀ x y : G, x * y = y * x) ∧
    (∀ (G : Type*) [Group G], (∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2) →
      ∀ x y : G, x * y = y * x) ∧
    (¬ ∀ (G : Type) [Group G], (∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) →
      ∀ x y : G, x * y = y * x) ∧
    (Nat.card Heis = 27 ∧ (∀ a : Heis, a ^ 3 = 1) ∧
      Function.Injective Heis.mat ∧ (∀ a b : Heis, (a * b).mat = a.mat * b.mat) ∧
      (⟨1, 0, 0⟩ : Heis) * ⟨0, 1, 0⟩ = ⟨1, 1, 1⟩ ∧
      (⟨0, 1, 0⟩ : Heis) * ⟨1, 0, 0⟩ = ⟨1, 1, 0⟩) ∧
    (∀ (G : Type*) [Group G] (a b : G), (a * b) ^ 3 = a ^ 3 * b ^ 3 →
      (b * a) ^ 2 = a ^ 2 * b ^ 2) := by
  refine ⟨fun G _ h x y => (inv_pair x y).1 (h x y),
    fun G _ h x y => (square_pair x y).1 (h x y),
    fun h => Heis.not_comm (h Heis Heis.cube_law _ _),
    ⟨Heis.card, Heis.cube, Heis.mat_injective, Heis.mat_mul, by decide, by decide⟩,
    fun G _ a b h => ?_⟩
  have e1 : (a * b) ^ 3 = a * (b * a) ^ 2 * b := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : a ^ 3 * b ^ 3 = a * (a ^ 2 * b ^ 2) * b := by
    rw [pow_succ' a 2, pow_succ b 2]
    simp only [mul_assoc]
  rw [e1, e2] at h
  exact mul_left_cancel (mul_right_cancel h)

/-! ## First consequences 8 -/

/-- Atom `x.grp.foundations.first-consequences.08.solution`. -/
theorem first08 {S : Type*} [Semigroup S] (e : S) (he : ∀ x : S, x * e = x)
    (hinv : ∀ a : S, ∃ b : S, a * b = e) :
    (∀ a b c : S, a * b = e → b * c = e →
      b * a = (b * a) * e ∧ (b * a) * e = (b * a) * (b * c) ∧
      (b * a) * (b * c) = (b * (a * b)) * c ∧ (b * (a * b)) * c = (b * e) * c ∧
      (b * e) * c = b * c ∧ b * c = e ∧ b * a = e ∧
      e * a = (a * b) * a ∧ (a * b) * a = a * (b * a) ∧ a * (b * a) = a * e ∧ a * e = a) ∧
    (∀ x : S, x * e = x ∧ e * x = x) ∧
    (∀ a : S, ∃ b : S, a * b = e ∧ b * a = e) ∧
    (∃ G : Group S, (∀ x y : S, G.mul x y = x * y) ∧ G.one = e) := by
  have chain : ∀ a b c : S, a * b = e → b * c = e →
      b * a = (b * a) * e ∧ (b * a) * e = (b * a) * (b * c) ∧
      (b * a) * (b * c) = (b * (a * b)) * c ∧ (b * (a * b)) * c = (b * e) * c ∧
      (b * e) * c = b * c ∧ b * c = e ∧ b * a = e ∧
      e * a = (a * b) * a ∧ (a * b) * a = a * (b * a) ∧ a * (b * a) = a * e ∧ a * e = a := by
    intro a b c hab hbc
    have h1 : b * a = (b * a) * e := (he _).symm
    have h2 : (b * a) * e = (b * a) * (b * c) := by rw [hbc]
    have h3 : (b * a) * (b * c) = (b * (a * b)) * c := by simp only [mul_assoc]
    have h4 : (b * (a * b)) * c = (b * e) * c := by rw [hab]
    have h5 : (b * e) * c = b * c := by rw [he]
    have h6 : b * a = e := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans hbc))))
    exact ⟨h1, h2, h3, h4, h5, hbc, h6, by rw [hab], mul_assoc _ _ _, by rw [h6], he a⟩
  have inv2 : ∀ a : S, ∃ b : S, a * b = e ∧ b * a = e := by
    intro a
    obtain ⟨b, hab⟩ := hinv a
    obtain ⟨c, hbc⟩ := hinv b
    exact ⟨b, hab, (chain a b c hab hbc).2.2.2.2.2.2.1⟩
  have left : ∀ x : S, e * x = x := by
    intro a
    obtain ⟨b, hab, hba⟩ := inv2 a
    rw [← hab, mul_assoc, hba, he]
  refine ⟨chain, fun x => ⟨he x, left x⟩, inv2, ?_⟩
  choose i hi using inv2
  exact ⟨{ mul := (· * ·), mul_assoc := mul_assoc, one := e, one_mul := left, mul_one := he,
           inv := i, inv_mul_cancel := fun a => (hi a).2 }, fun _ _ => rfl, rfl⟩

end Arche.Lessons.Sol.L1.B17
