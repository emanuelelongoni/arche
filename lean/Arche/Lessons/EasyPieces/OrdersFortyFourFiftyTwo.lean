import Mathlib

/-! Certificate of `x.grp.classification.orders-4p-and-p-squared-q.01.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.OrdersFortyFourFiftyTwo

open scoped Pointwise

universe u v

/-! ## Concrete groups named in the solution -/

abbrev C44 : Type := Multiplicative (ZMod 44)
abbrev C52 : Type := Multiplicative (ZMod 52)
abbrev C22xC2 : Type := Multiplicative (ZMod 22) × Multiplicative (ZMod 2)
abbrev C26xC2 : Type := Multiplicative (ZMod 26) × Multiplicative (ZMod 2)
abbrev D22 : Type := DihedralGroup 22
abbrev D26 : Type := DihedralGroup 26
abbrev Dic11 : Type := QuaternionGroup 11
abbrev Dic13 : Type := QuaternionGroup 13
abbrev C4 : Type := Multiplicative (ZMod 4)
abbrev Cyc (n : ℕ) : Type := Multiplicative (ZMod n)

/-- Additive hom from `ZMod n` into `Additive T` sending `1` to `Additive.ofMul g`,
for an element `g` with `g ^ n = 1`. -/
noncomputable def zmodLiftAddHom (n : ℕ) (T : Type*) [Group T] (g : T) (hg : g ^ n = 1) :
    ZMod n →+ Additive T :=
  ZMod.lift n ⟨zmultiplesHom (Additive T) (Additive.ofMul g), by
    rw [zmultiplesHom_apply]
    apply Additive.ext
    simp [toMul_zsmul, zpow_natCast, hg]⟩

/-- Hom from a cyclic group `Multiplicative (ZMod n)` sending `ofAdd 1` to `g`,
for an element `g` with `g ^ n = 1`. -/
noncomputable def zmodPowHom (n : ℕ) (T : Type*) [Group T] (g : T) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* T :=
  AddMonoidHom.toMultiplicativeLeft (zmodLiftAddHom n T g hg)

@[simp]
lemma zmodPowHom_ofAdd_intCast (n : ℕ) (T : Type*) [Group T] (g : T) (hg : g ^ n = 1)
    (k : ℤ) :
    zmodPowHom n T g hg (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  simp only [zmodPowHom, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    zmodLiftAddHom, toAdd_ofAdd, ZMod.lift_coe, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul]

/-- Multiplication by `5` on the additive group `ZMod 13`, viewed as a multiplicative
automorphism of `Multiplicative (ZMod 13)`. It has order `4`. -/
noncomputable def aut13 : MulAut (Multiplicative (ZMod 13)) where
  toFun x := Multiplicative.ofAdd (5 * x.toAdd)
  invFun x := Multiplicative.ofAdd (8 * x.toAdd)
  left_inv x := by
    have h : (8 : ZMod 13) * 5 = 1 := by decide
    change Multiplicative.ofAdd ((8 : ZMod 13) * (5 * x.toAdd)) = x
    rw [← mul_assoc, h, one_mul, ofAdd_toAdd]
  right_inv x := by
    have h : (5 : ZMod 13) * 8 = 1 := by decide
    change Multiplicative.ofAdd ((5 : ZMod 13) * (8 * x.toAdd)) = x
    rw [← mul_assoc, h, one_mul, ofAdd_toAdd]
  map_mul' x y := by
    change Multiplicative.ofAdd (5 * (x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd (5 * x.toAdd) * Multiplicative.ofAdd (5 * y.toAdd)
    rw [← ofAdd_add]
    congr 1
    ring

lemma aut13_apply (x : Multiplicative (ZMod 13)) :
    aut13 x = Multiplicative.ofAdd (5 * x.toAdd) := rfl

lemma aut13_pow_four : aut13 ^ 4 = 1 := by
  ext x
  have h : (5 : ZMod 13) ^ 4 = 1 := by decide
  simp only [MulAut.mul_apply, pow_succ, pow_zero, MulAut.one_apply, aut13_apply]
  change Multiplicative.ofAdd (((5 : ZMod 13) * (5 * (5 * (5 * x.toAdd))))) = x
  have h' : (5 : ZMod 13) * (5 * (5 * (5 * x.toAdd))) = x.toAdd := by
    calc (5 : ZMod 13) * (5 * (5 * (5 * x.toAdd)))
        = ((5 : ZMod 13) ^ 4) * x.toAdd := by ring
      _ = x.toAdd := by rw [h, one_mul]
  rw [h']
  exact ofAdd_toAdd x

/-- The faithful action of `C4` on `C13` sending the generator to multiplication by `5`. -/
noncomputable def phi52 : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 13)) :=
  zmodPowHom 4 _ aut13 aut13_pow_four

/-- The group `F52 = C13 ⋊ C4` where the generator of `C4` acts on `C13` by `5`. -/
abbrev F52 : Type :=
  (Multiplicative (ZMod 13)) ⋊[phi52] (Multiplicative (ZMod 4))

/-! ## Basic cyclic and ZMod helpers -/

lemma ofAdd_one_pow (n : ℕ) (k : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, ← ofAdd_add]
      congr 1
      simp

lemma ofAdd_one_pow_val (n : ℕ) [NeZero n] (x : ZMod n) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ x.val = Multiplicative.ofAdd x := by
  rw [ofAdd_one_pow, ZMod.natCast_zmod_val]

/-- A monoid hom out of `Multiplicative (ZMod n)` is determined by its value on the
additive generator `1`. -/
lemma monoidHom_ext_zmod {n : ℕ} [NeZero n] {H : Type*} [Monoid H]
    (f g : Multiplicative (ZMod n) →* H)
    (h : f (Multiplicative.ofAdd (1 : ZMod n)) =
         g (Multiplicative.ofAdd (1 : ZMod n))) : f = g := by
  apply MonoidHom.ext
  intro x
  have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val := by
    rw [ofAdd_one_pow_val, ofAdd_toAdd]
  calc
    f x = f ((Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val) :=
      congrArg f hx
    _ = (f (Multiplicative.ofAdd (1 : ZMod n))) ^ (Multiplicative.toAdd x).val := by rw [map_pow]
    _ = (g (Multiplicative.ofAdd (1 : ZMod n))) ^ (Multiplicative.toAdd x).val := by rw [h]
    _ = g ((Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val) := by rw [map_pow]
    _ = g x := congrArg g hx.symm

lemma mulAut_ext_zmod {n : ℕ} [NeZero n]
    (f g : MulAut (Multiplicative (ZMod n)))
    (h : f (Multiplicative.ofAdd (1 : ZMod n)) =
         g (Multiplicative.ofAdd (1 : ZMod n))) : f = g := by
  ext x
  have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ x.toAdd.val := by
    rw [ofAdd_one_pow_val, ofAdd_toAdd]
  calc
    f x = f ((Multiplicative.ofAdd (1 : ZMod n)) ^ x.toAdd.val) := congrArg f hx
    _ = (f (Multiplicative.ofAdd (1 : ZMod n))) ^ x.toAdd.val := by rw [map_pow]
    _ = (g (Multiplicative.ofAdd (1 : ZMod n))) ^ x.toAdd.val := by rw [h]
    _ = g ((Multiplicative.ofAdd (1 : ZMod n)) ^ x.toAdd.val) := by rw [map_pow]
    _ = g x := congrArg g hx.symm

/-- Inversion as an automorphism of any cyclic additive-underlying group. -/
noncomputable def negAut (n : ℕ) : MulAut (Multiplicative (ZMod n)) where
  toFun x := Multiplicative.ofAdd (-x.toAdd)
  invFun x := Multiplicative.ofAdd (-x.toAdd)
  left_inv x := by
    change Multiplicative.ofAdd (-(-x.toAdd)) = x
    rw [neg_neg, ofAdd_toAdd]
  right_inv x := by
    change Multiplicative.ofAdd (-(-x.toAdd)) = x
    rw [neg_neg, ofAdd_toAdd]
  map_mul' x y := by
    change Multiplicative.ofAdd (-(x.toAdd + y.toAdd)) =
      Multiplicative.ofAdd (-x.toAdd) * Multiplicative.ofAdd (-y.toAdd)
    rw [← ofAdd_add]
    congr 1
    abel

@[simp]
lemma negAut_apply (n : ℕ) (x : Multiplicative (ZMod n)) :
    negAut n x = Multiplicative.ofAdd (-x.toAdd) := rfl

/-- Any automorphism of `Multiplicative (ZMod n)` is multiplication by the image of `1`. -/
lemma mulAut_apply_eq_mul {n : ℕ} [NeZero n] (f : MulAut (Multiplicative (ZMod n)))
    (x : Multiplicative (ZMod n)) :
    f x = Multiplicative.ofAdd ((f (Multiplicative.ofAdd (1 : ZMod n))).toAdd * x.toAdd) := by
  set a : ZMod n := (f (Multiplicative.ofAdd (1 : ZMod n))).toAdd
  have h1 : f (Multiplicative.ofAdd (1 : ZMod n)) = Multiplicative.ofAdd a := by
    rw [ofAdd_toAdd]
  have hpow : ∀ k : ℕ, (Multiplicative.ofAdd a) ^ k =
      Multiplicative.ofAdd ((k : ZMod n) * a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih, ← ofAdd_add]
        congr 1
        simp [Nat.cast_succ, add_mul]
  have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ x.toAdd.val := by
    rw [ofAdd_one_pow_val, ofAdd_toAdd]
  calc
    f x = f ((Multiplicative.ofAdd (1 : ZMod n)) ^ x.toAdd.val) := congrArg f hx
    _ = (f (Multiplicative.ofAdd (1 : ZMod n))) ^ x.toAdd.val := by rw [map_pow]
    _ = (Multiplicative.ofAdd a) ^ x.toAdd.val := by rw [h1]
    _ = Multiplicative.ofAdd ((x.toAdd.val : ZMod n) * a) := hpow _
    _ = Multiplicative.ofAdd (a * x.toAdd) := by
        congr 1
        rw [ZMod.natCast_zmod_val, mul_comm]

/-- If a permutation of `Multiplicative (ZMod n)` fixes `1`, it fixes every element. -/
lemma mulAut_eq_one_of_one {n : ℕ} [NeZero n] (f : MulAut (Multiplicative (ZMod n)))
    (h : f (Multiplicative.ofAdd (1 : ZMod n)) = Multiplicative.ofAdd (1 : ZMod n)) : f = 1 := by
  apply mulAut_ext_zmod f 1
  simpa using h

/-- `zmodPowHom` is injective when the chosen element has order exactly `n`. -/
lemma zmodPowHom_injective_of_orderOf {n : ℕ} {H : Type*} [Group H] (g : H)
    (hg : g ^ n = 1) (hord : orderOf g = n) (hn : n ≠ 0) :
    Function.Injective (zmodPowHom n H g hg) := by
  letI : NeZero n := ⟨hn⟩
  rw [← (zmodPowHom n H g hg).ker_eq_bot_iff]
  rw [eq_bot_iff]
  intro z hz
  have hfz : zmodPowHom n H g hg z = 1 := hz
  have hzrep : z = (Multiplicative.ofAdd (1 : ZMod n)) ^ z.toAdd.val := by
    rw [ofAdd_one_pow_val, ofAdd_toAdd]
  rw [hzrep, map_pow] at hfz
  have hgen : zmodPowHom n H g hg (Multiplicative.ofAdd (1 : ZMod n)) = g := by
    simpa using zmodPowHom_ofAdd_intCast n H g hg 1
  rw [hgen] at hfz
  have hdvd : orderOf g ∣ z.toAdd.val := orderOf_dvd_of_pow_eq_one hfz
  have hlt : z.toAdd.val < n := ZMod.val_lt z.toAdd
  have hzero : z.toAdd.val = 0 := by
    rcases Nat.eq_zero_or_pos z.toAdd.val with h0 | hpos
    · exact h0
    · exfalso
      have hle : orderOf g ≤ z.toAdd.val := Nat.le_of_dvd hpos hdvd
      omega
  rw [hzrep, hzero, pow_zero]
  rfl

lemma natCard_multiplicative_zmod (n : ℕ) :
    Nat.card (Multiplicative (ZMod n)) = n := by
  change Nat.card (ZMod n) = n
  exact Nat.card_zmod n

/-- Product of two cyclic groups of coprime orders is cyclic. -/
noncomputable def cyclicProductIso (m n : ℕ) (hcop : Nat.Coprime m n) :
    Multiplicative (ZMod m) × Multiplicative (ZMod n) ≃* Multiplicative (ZMod (m * n)) := by
  have hM : Nat.card (Multiplicative (ZMod m)) = m := natCard_multiplicative_zmod m
  have hN : Nat.card (Multiplicative (ZMod n)) = n := natCard_multiplicative_zmod n
  have hMN : Nat.card (Multiplicative (ZMod (m * n))) = m * n :=
    natCard_multiplicative_zmod (m * n)
  haveI hcyc : IsCyclic (Multiplicative (ZMod m) × Multiplicative (ZMod n)) := by
    rw [Group.isCyclic_prod_iff]
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [hM, hN]
    exact hcop
  have hcard : Nat.card (Multiplicative (ZMod m) × Multiplicative (ZMod n)) =
      Nat.card (Multiplicative (ZMod (m * n))) := by
    rw [Nat.card_prod, hM, hN, hMN]
  exact mulEquivOfCyclicCardEq hcard

/-! ## Modular arithmetic facts -/

lemma prime_11 : Nat.Prime 11 := by norm_num
lemma prime_13 : Nat.Prime 13 := by norm_num

lemma zmod11_root_four : ∀ t : ZMod 11, t ^ 4 = 1 ↔ t = 1 ∨ t = 10 := by
  decide

lemma zmod13_root_four :
    ∀ t : ZMod 13, t ^ 4 = 1 ↔ t = 1 ∨ t = 12 ∨ t = 5 ∨ t = 8 := by
  decide

lemma zmod13_unit_order_four :
    ∀ u : (ZMod 13)ˣ, orderOf u = 4 ↔ (u : ZMod 13) = 5 ∨ (u : ZMod 13) = 8 := by
  intro u
  constructor
  · intro hord
    have hpow : u ^ 4 = 1 := by simpa [hord] using pow_orderOf_eq_one u
    have hpow' : (u : ZMod 13) ^ 4 = 1 := by
      simpa using congrArg (fun x : (ZMod 13)ˣ => (x : ZMod 13)) hpow
    have hcases := (zmod13_root_four (u : ZMod 13)).mp hpow'
    rcases hcases with h1 | h12 | h5 | h8
    · exfalso
      have hu1 : u = 1 := Units.ext h1
      rw [hu1, orderOf_one] at hord
      norm_num at hord
    · exfalso
      have hu2 : u ^ 2 = 1 := by
        apply Units.ext
        change (u : ZMod 13) ^ 2 = 1
        rw [h12]
        decide
      have hd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
      rw [hord] at hd
      norm_num at hd
    · exact Or.inl h5
    · exact Or.inr h8
  · intro hval
    rcases hval with h5 | h8
    · have h4 : u ^ 4 = 1 := by
        apply Units.ext
        change (u : ZMod 13) ^ 4 = 1
        rw [h5]
        decide
      have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one h4
      have hne1 : orderOf u ≠ 1 := by
        intro h1
        have hu : u = 1 := orderOf_eq_one_iff.mp h1
        have hv : (u : ZMod 13) = 1 := by simp [hu]
        rw [h5] at hv
        exact (by decide : (5 : ZMod 13) ≠ 1) hv
      have hne2 : orderOf u ≠ 2 := by
        intro h2
        have hu2 : u ^ 2 = 1 := by simpa [h2] using pow_orderOf_eq_one u
        have hv2 : (u : ZMod 13) ^ 2 = 1 := by
          simpa using congrArg (fun x : (ZMod 13)ˣ => (x : ZMod 13)) hu2
        rw [h5] at hv2
        exact (by decide : (5 : ZMod 13) ^ 2 ≠ 1) hv2
      have hpos : 0 < orderOf u := orderOf_pos u
      have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases orderOf u <;> omega
    · have h4 : u ^ 4 = 1 := by
        apply Units.ext
        change (u : ZMod 13) ^ 4 = 1
        rw [h8]
        decide
      have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one h4
      have hne1 : orderOf u ≠ 1 := by
        intro h1
        have hu : u = 1 := orderOf_eq_one_iff.mp h1
        have hv : (u : ZMod 13) = 1 := by simp [hu]
        rw [h8] at hv
        exact (by decide : (8 : ZMod 13) ≠ 1) hv
      have hne2 : orderOf u ≠ 2 := by
        intro h2
        have hu2 : u ^ 2 = 1 := by simpa [h2] using pow_orderOf_eq_one u
        have hv2 : (u : ZMod 13) ^ 2 = 1 := by
          simpa using congrArg (fun x : (ZMod 13)ˣ => (x : ZMod 13)) hu2
        rw [h8] at hv2
        exact (by decide : (8 : ZMod 13) ^ 2 ≠ 1) hv2
      have hpos : 0 < orderOf u := orderOf_pos u
      have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases orderOf u <;> omega

lemma units11_cyclic : IsCyclic (ZMod 11)ˣ := ZMod.isCyclic_units_prime prime_11

lemma units11_card : Nat.card (ZMod 11)ˣ = 10 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  simp [Nat.totient_prime prime_11]

lemma units11_order_ne_four : ∀ u : (ZMod 11)ˣ, orderOf u ≠ 4 := by
  intro u h
  have hdiv : orderOf u ∣ Nat.card (ZMod 11)ˣ := orderOf_dvd_natCard u
  rw [h, units11_card] at hdiv
  norm_num at hdiv

lemma units11_gcd : Nat.gcd 4 10 = 2 := by norm_num

lemma zmod13_5_sq : (5 : ZMod 13) ^ 2 = -1 := by decide
lemma zmod13_8_eq : (8 : ZMod 13) = -5 := by decide

/-! ## Standard V4 and semidirect product helpers -/

abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

def V4.e1 : V4 := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)
def V4.e2 : V4 := Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)

lemma natCard_V4 : Nat.card V4 = 4 := by
  change Nat.card (ZMod 2 × ZMod 2) = 4
  rw [Nat.card_prod, Nat.card_zmod]

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := by decide
lemma zmod2_val_one : (1 : ZMod 2).val = 1 := by decide
lemma zmod2_val_add_self : ((1 + 1 : ZMod 2)).val = 0 := by decide

lemma V4.cases (x : V4) :
    x = 1 ∨ x = V4.e1 ∨ x = V4.e2 ∨ x = V4.e1 * V4.e2 := by
  revert x
  decide

lemma V4.sq (x : V4) : x * x = 1 := by
  revert x
  decide

lemma V4.comm (x y : V4) : x * y = y * x := by
  revert x y
  decide

/-- A homomorphism out of `V4`, specified by the images of the two standard generators,
when those images are commuting involutions. -/
noncomputable def homOutV4 {G : Type*} [Group G] (x y : G)
    (hx : x * x = 1) (hy : y * y = 1) (hcomm : x * y = y * x) : V4 →* G where
  toFun z := x ^ z.toAdd.1.val * y ^ z.toAdd.2.val
  map_one' := by simp
  map_mul' z w := by
    have hxx : x * (y * x) = y := by
      rw [← mul_assoc, hcomm, mul_assoc, hx, mul_one]
    have hyy : y * (y * x) = x := by
      rw [← mul_assoc, hy, one_mul]
    have hyxy : y * (x * y) = x := by
      rw [hcomm, ← mul_assoc, hy, one_mul]
    have hsq : y * (x * (y * x)) = 1 := by
      rw [← hcomm, ← mul_assoc x x y, hx, one_mul, hy]
    rcases zmod2_eq_zero_or_one z.toAdd.1 with hz1 | hz1 <;>
    rcases zmod2_eq_zero_or_one z.toAdd.2 with hz2 | hz2 <;>
    rcases zmod2_eq_zero_or_one w.toAdd.1 with hw1 | hw1 <;>
    rcases zmod2_eq_zero_or_one w.toAdd.2 with hw2 | hw2 <;>
    simp [hz1, hz2, hw1, hw2, zmod2_val_one,
      zmod2_val_add_self, hx, hy, hcomm, hxx, hyy, hyxy, hsq,
      mul_assoc]

lemma homOutV4_e1 {G : Type*} [Group G] (x y : G)
    (hx : x * x = 1) (hy : y * y = 1) (hcomm : x * y = y * x) :
    homOutV4 x y hx hy hcomm V4.e1 = x := by
  simp [homOutV4, V4.e1, zmod2_val_zero, zmod2_val_one]

lemma homOutV4_e2 {G : Type*} [Group G] (x y : G)
    (hx : x * x = 1) (hy : y * y = 1) (hcomm : x * y = y * x) :
    homOutV4 x y hx hy hcomm V4.e2 = y := by
  simp [homOutV4, V4.e2, zmod2_val_zero, zmod2_val_one]

lemma homOutV4_11 {G : Type*} [Group G] (x y : G)
    (hx : x * x = 1) (hy : y * y = 1) (hcomm : x * y = y * x) :
    homOutV4 x y hx hy hcomm (V4.e1 * V4.e2) = x * y := by
  simp [homOutV4, V4.e1, V4.e2, zmod2_val_zero, zmod2_val_one]

/-- Any two distinct nonidentity elements of `V4` give a basis and hence an automorphism. -/
noncomputable def v4AutOfBasis (x y : V4) (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    V4 ≃* V4 := by
  let f := homOutV4 x y (V4.sq x) (V4.sq y) (V4.comm x y)
  have hk : f.ker = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hfz : f z = 1 := hz
    rcases V4.cases z with rfl | rfl | rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · simp [f, homOutV4_e1] at hfz
      exact absurd hfz hx
    · simp [f, homOutV4_e2] at hfz
      exact absurd hfz hy
    · simp [f, homOutV4_11] at hfz
      exfalso
      have hxeq : x = y := by
        calc x = x * 1 := (mul_one x).symm
          _ = x * (y * y) := by rw [← V4.sq y]
          _ = (x * y) * y := by rw [mul_assoc]
          _ = 1 * y := by rw [hfz]
          _ = y := one_mul y
      exact hxy hxeq
  have hinj : Function.Injective f := f.ker_eq_bot_iff.mp hk
  exact MulEquiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

lemma v4AutOfBasis_e1 (x y : V4) (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    v4AutOfBasis x y hx hy hxy V4.e1 = x := by
  change homOutV4 x y (V4.sq x) (V4.sq y) (V4.comm x y) V4.e1 = x
  exact homOutV4_e1 x y _ _ _

lemma v4AutOfBasis_e2 (x y : V4) (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    v4AutOfBasis x y hx hy hxy V4.e2 = y := by
  change homOutV4 x y (V4.sq x) (V4.sq y) (V4.comm x y) V4.e2 = y
  exact homOutV4_e2 x y _ _ _

/-- `Multiplicative (A × B)` is the product of the two multiplicative groups. -/
noncomputable def multiplicativeProdIso (A B : Type*) [AddGroup A] [AddGroup B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B where
  toFun z := (Multiplicative.ofAdd z.toAdd.1, Multiplicative.ofAdd z.toAdd.2)
  invFun z := Multiplicative.ofAdd (z.1.toAdd, z.2.toAdd)
  left_inv z := by
    change Multiplicative.ofAdd ((Multiplicative.toAdd z).1, (Multiplicative.toAdd z).2) = z
    rw [Prod.mk.eta, ofAdd_toAdd]
  right_inv z := by
    apply Prod.ext
    · exact ofAdd_toAdd z.1
    · exact ofAdd_toAdd z.2
  map_mul' z w := rfl

noncomputable def v4ProdIso : V4 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  multiplicativeProdIso (ZMod 2) (ZMod 2)

/-- Replacing the normal subgroup in a semidirect product by an isomorphic group. -/
noncomputable def semidirectCongrBase {N G M : Type*} [Group N] [Group G] [Group M]
    (e : N ≃* M) (φ : G →* MulAut N) :
    N ⋊[φ] G ≃* M ⋊[(MulAut.congr e).toMonoidHom.comp φ] G :=
  SemidirectProduct.congr e (MulEquiv.refl G) (by
    intro g
    ext z
    simp [MulEquiv.trans])

/-- Replacing the acting group in a semidirect product by an isomorphic group. -/
noncomputable def semidirectCongrAct {N G H : Type*} [Group N] [Group G] [Group H]
    (φ : G →* MulAut N) (e : G ≃* H) :
    N ⋊[φ] G ≃* N ⋊[φ.comp e.symm.toMonoidHom] H :=
  SemidirectProduct.congr (MulEquiv.refl N) e (by
    intro g
    ext z
    simp [MulEquiv.trans])

@[simp]
lemma negAut_sq (n : ℕ) : negAut n * negAut n = 1 := by
  ext x
  simp only [MulAut.mul_apply, MulAut.one_apply, negAut_apply]
  change Multiplicative.ofAdd (-(-x.toAdd)) = x
  rw [neg_neg, ofAdd_toAdd]

/-- Apply a power of an automorphism of a cyclic group to an element, expressed through
the multiplier of the image of `1`. -/
lemma mulAut_factor_pow_apply {n : ℕ} [NeZero n]
    (f : MulAut (Multiplicative (ZMod n))) (k : ℕ)
    (x : Multiplicative (ZMod n)) :
    (f ^ k) x = Multiplicative.ofAdd
      (((f (Multiplicative.ofAdd (1 : ZMod n))).toAdd) ^ k * x.toAdd) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, MulAut.mul_apply, ih (f x), mulAut_apply_eq_mul f x]
      change Multiplicative.ofAdd
        (((f (Multiplicative.ofAdd (1 : ZMod n))).toAdd ^ k) *
          ((f (Multiplicative.ofAdd (1 : ZMod n))).toAdd * x.toAdd)) =
        Multiplicative.ofAdd
          (((f (Multiplicative.ofAdd (1 : ZMod n))).toAdd ^ (k + 1)) * x.toAdd)
      congr 1
      rw [pow_succ]
      ring

/-- The factor of the image of `1` under a fourth power is a fourth root of unity. -/
lemma mulAut_factor_fourth_root {n : ℕ} [NeZero n]
    (f : MulAut (Multiplicative (ZMod n))) (h : f ^ 4 = 1) :
    ((f (Multiplicative.ofAdd (1 : ZMod n))).toAdd) ^ 4 = 1 := by
  have h1 := congrArg (fun g : MulAut (Multiplicative (ZMod n)) =>
    g (Multiplicative.ofAdd (1 : ZMod n))) h
  simp only [MulAut.one_apply] at h1
  rw [mulAut_factor_pow_apply] at h1
  have := congrArg Multiplicative.toAdd h1
  simpa using this

/-- The factor of the image of `1` under a square is a square root of unity. -/
lemma mulAut_factor_sq_root {n : ℕ} [NeZero n]
    (f : MulAut (Multiplicative (ZMod n))) (h : f ^ 2 = 1) :
    ((f (Multiplicative.ofAdd (1 : ZMod n))).toAdd) ^ 2 = 1 := by
  have h1 := congrArg (fun g : MulAut (Multiplicative (ZMod n)) =>
    g (Multiplicative.ofAdd (1 : ZMod n))) h
  simp only [MulAut.one_apply] at h1
  rw [mulAut_factor_pow_apply] at h1
  have := congrArg Multiplicative.toAdd h1
  simpa using this

lemma zmod11_sq_one : ∀ t : ZMod 11, t ^ 2 = 1 ↔ t = 1 ∨ t = 10 := by
  decide

lemma zmod13_sq_one : ∀ t : ZMod 13, t ^ 2 = 1 ↔ t = 1 ∨ t = 12 := by
  decide

lemma zmod_natCast_ne_zero_of_lt {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (k : ZMod m) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hle := Nat.le_of_dvd hk0 h
  omega

lemma mulEquiv_isMulCommutative_iff {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) :
    IsMulCommutative G ↔ IsMulCommutative H := e.isMulCommutative

lemma isCyclic_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsCyclic G) : IsCyclic H := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨e g, ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (e.symm y))
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨k, ?_⟩
  simpa [map_zpow] using congrArg (e : G → H) hk

lemma not_isCyclic_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : ¬ IsCyclic G) : ¬ IsCyclic H := by
  intro hH
  exact hG (isCyclic_of_mulEquiv e.symm hH)

lemma eq_one_of_pow_eq_one_of_coprime {H : Type*} [Group H] {x : H} {m n : ℕ}
    (hm : x ^ m = 1) (hn : x ^ n = 1) (hcop : Nat.Coprime m n) : x = 1 := by
  have hdvd : orderOf x ∣ Nat.gcd m n :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  have hgcd : Nat.gcd m n = 1 := hcop
  rw [hgcd] at hdvd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)

lemma monoidHom_ext_v4 {G : Type*} [Monoid G] (f g : V4 →* G)
    (h1 : f V4.e1 = g V4.e1) (h2 : f V4.e2 = g V4.e2) : f = g := by
  apply MonoidHom.ext
  intro z
  rcases V4.cases z with rfl | rfl | rfl | rfl
  · simp
  · exact h1
  · exact h2
  · simp [map_mul, h1, h2]

lemma cardFour_cyclic_or_v4 (H : Type*) [Group H] (hcard : Nat.card H = 4) :
    Nonempty (Multiplicative (ZMod 4) ≃* H) ∨ Nonempty (V4 ≃* H) := by
  classical
  haveI hFin : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  letI hFintype : Fintype H := Fintype.ofFinite H
  have hcardF : Fintype.card H = 4 := by
    simpa [Nat.card_eq_fintype_card] using hcard
  by_cases hcyc : ∃ x : H, orderOf x = 4
  · obtain ⟨x, hx⟩ := hcyc
    have hx4 : x ^ 4 = 1 := by simpa [hx] using pow_orderOf_eq_one x
    let f := zmodPowHom 4 H x hx4
    have hinj : Function.Injective f :=
      zmodPowHom_injective_of_orderOf x hx4 hx (by norm_num)
    have hcardSrc : Fintype.card (Multiplicative (ZMod 4)) = Fintype.card H := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        natCard_multiplicative_zmod, hcard]
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcardSrc⟩
    exact Or.inl ⟨MulEquiv.ofBijective f hbij⟩
  · have hsquare : ∀ z : H, z * z = 1 := by
      intro z
      by_cases hz1 : z = 1
      · subst z
        simp
      · have hz_dvd : orderOf z ∣ 4 := by
          have := orderOf_dvd_natCard z
          rwa [hcard] at this
        have hle : orderOf z ≤ 4 := Nat.le_of_dvd (by norm_num) hz_dvd
        have hpos : 0 < orderOf z := orderOf_pos z
        have hord2 : orderOf z = 2 := by
          interval_cases h : orderOf z
          · exact absurd (orderOf_eq_one_iff.mp h) hz1
          · rfl
          · norm_num at hz_dvd
          · exact absurd ⟨z, h⟩ hcyc
        have hpow := pow_orderOf_eq_one z
        rw [hord2] at hpow
        simpa [pow_two] using hpow
    obtain ⟨x, hx1⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [hcardF]; norm_num) (1 : H)
    have hpair_card : ({1, x} : Finset H).card < Fintype.card H := by
      have hle : ({1, x} : Finset H).card ≤ 2 := by
        calc ({1, x} : Finset H).card ≤ ({x} : Finset H).card + 1 :=
              Finset.card_insert_le _ _
          _ = 2 := by simp
      omega
    obtain ⟨y, -, hy_notin⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_card
    have hy1 : y ≠ 1 := by
      intro hy
      exact hy_notin (by simp [hy])
    have hyx : y ≠ x := by
      intro hy
      exact hy_notin (by simp [hy])
    have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (hsquare x)
    have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (hsquare y)
    have hxy_inv : (x * y)⁻¹ = x * y :=
      inv_eq_of_mul_eq_one_right (hsquare (x * y))
    have hcomm : x * y = y * x := by
      calc x * y = (x * y)⁻¹ := hxy_inv.symm
        _ = y⁻¹ * x⁻¹ := by rw [mul_inv_rev]
        _ = y * x := by rw [hx_inv, hy_inv]
    let f := homOutV4 x y (hsquare x) (hsquare y) hcomm
    have hk : f.ker = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hfz : f z = 1 := hz
      rcases V4.cases z with rfl | rfl | rfl | rfl
      · exact Subgroup.mem_bot.mpr rfl
      · simp [f, homOutV4_e1] at hfz
        exact absurd hfz hx1
      · simp [f, homOutV4_e2] at hfz
        exact absurd hfz hy1
      · simp [f, homOutV4_11] at hfz
        have hxeq : x = y := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * (y * y) := by rw [← hsquare y]
            _ = (x * y) * y := by rw [mul_assoc]
            _ = 1 * y := by rw [hfz]
            _ = y := one_mul y
        exact absurd hxeq.symm hyx
    have hinj : Function.Injective f := f.ker_eq_bot_iff.mp hk
    have hcardV4 : Nat.card V4 = 4 := by
      change Nat.card (ZMod 2 × ZMod 2) = 4
      rw [Nat.card_prod, Nat.card_zmod]
    have hcardSrc : Fintype.card V4 = Fintype.card H := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardV4, hcard]
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcardSrc⟩
    exact Or.inr ⟨MulEquiv.ofBijective f hbij⟩

noncomputable def semidirectLiftEquiv {N G H : Type*} [Group N] [Group G] [Group H]
    [Finite N] [Finite G] [Finite H]
    (φ : G →* MulAut N) (fn : N →* H) (fg : G →* H)
    (h : ∀ g : G, fn.comp (φ g).toMonoidHom =
      (MulAut.conj (fg g)).toMonoidHom.comp fn)
    (hfn : Function.Injective fn) (hfg : Function.Injective fg)
    (hdisj : ∀ x : H, x ∈ fn.range → x ∈ fg.range → x = 1)
    (hcard : Nat.card H = Nat.card N * Nat.card G) :
    N ⋊[φ] G ≃* H := by
  let F : N ⋊[φ] G →* H := SemidirectProduct.lift fn fg h
  have hinj : Function.Injective F := by
    intro a b hab
    let z : N ⋊[φ] G := a * b⁻¹
    have hz0 : F z = 1 := by
      change F (a * b⁻¹) = 1
      rw [map_mul, map_inv, hab, mul_inv_cancel]
    have hval : fn z.left * fg z.right = 1 := by
      simpa [F, SemidirectProduct.lift] using hz0
    have hleftimage : fn z.left = (fg z.right)⁻¹ := by
      calc fn z.left = fn z.left * 1 := (mul_one _).symm
        _ = fn z.left * (fg z.right * (fg z.right)⁻¹) := by rw [mul_inv_cancel]
        _ = (fn z.left * fg z.right) * (fg z.right)⁻¹ := by rw [mul_assoc]
        _ = (fg z.right)⁻¹ := by rw [hval, one_mul]
    have hmem_fn : fn z.left ∈ fn.range := ⟨z.left, rfl⟩
    have hmem_fg : fn z.left ∈ fg.range := by
      rw [hleftimage]
      exact ⟨(z.right)⁻¹, by simp⟩
    have hone : fn z.left = 1 := hdisj _ hmem_fn hmem_fg
    have hleft : z.left = 1 := hfn (by simpa using hone)
    have hright : z.right = 1 := by
      apply hfg
      rw [map_one]
      simpa [hleft] using hval
    have hz1 : a * b⁻¹ = 1 := by
      change z = 1
      ext <;> simp [hleft, hright]
    calc a = a * (b⁻¹ * b) := by rw [inv_mul_cancel, mul_one]
      _ = (a * b⁻¹) * b := by rw [mul_assoc]
      _ = 1 * b := by rw [hz1]
      _ = b := one_mul b
  have hcardF : Nat.card (N ⋊[φ] G) = Nat.card H := by
    rw [SemidirectProduct.card]
    exact hcard.symm
  have hbij : Function.Bijective F :=
    (Nat.bijective_iff_injective_and_card F).mpr ⟨hinj, hcardF⟩
  exact MulEquiv.ofBijective F hbij

/-- The action of a subgroup `K` on a normal subgroup `P` by conjugation. -/
noncomputable def conjActionSubgroup {G : Type*} [Group G]
    (P K : Subgroup G) [hP : P.Normal] : K →* MulAut P where
  toFun k :=
    { toFun := fun p =>
        ⟨(k : G) * (p : G) * (k : G)⁻¹,
          hP.conj_mem (p : G) p.property (k : G)⟩
      invFun := fun p =>
        ⟨(k : G)⁻¹ * (p : G) * (k : G),
          by simpa using hP.conj_mem (p : G) p.property (k : G)⁻¹⟩
      left_inv := fun p => by
        apply Subtype.ext
        simp [mul_assoc]
      right_inv := fun p => by
        apply Subtype.ext
        simp [mul_assoc]
      map_mul' := fun p q => by
        apply Subtype.ext
        simp [mul_assoc] }
  map_one' := by
    ext p
    simp
  map_mul' := fun k l => by
    ext p
    simp [mul_assoc]

/-- An internal semidirect product decomposition from a normal subgroup and a complement. -/
noncomputable def semidirectOfComplement {G : Type*} [Group G] [Finite G]
    (P K : Subgroup G) [P.Normal] (h : P.IsComplement' K) :
    P ⋊[conjActionSubgroup P K] K ≃* G :=
  semidirectLiftEquiv (conjActionSubgroup P K) P.subtype K.subtype
    (by
      intro k
      ext p
      simp [conjActionSubgroup, MulAut.conj_apply, mul_assoc])
    (by
      intro p q hpq
      apply Subtype.ext
      exact hpq)
    (by
      intro k l hkl
      apply Subtype.ext
      exact hkl)
    (by
      intro x hx hy
      rcases hx with ⟨p, rfl⟩
      rcases hy with ⟨k, hk⟩
      have hpK : (p : G) ∈ K := by
        have hk' : (k : G) = (p : G) := hk
        rw [← hk']
        exact k.property
      exact Subgroup.mem_bot.mp (h.disjoint.le_bot ⟨p.property, hpK⟩))
    h.card_mul_card.symm

noncomputable def semidirectCongrBaseAct {N M K H : Type*}
    [Group N] [Group M] [Group K] [Group H]
    (eN : N ≃* M) (eK : K ≃* H) (φ : H →* MulAut M) :
    N ⋊[((MulAut.congr eN).symm.toMonoidHom.comp (φ.comp eK.toMonoidHom))] K ≃*
      M ⋊[φ] H :=
  SemidirectProduct.congr eN eK (by
    intro k
    ext x
    simp [MulAut.congr, MulEquiv.trans])

/-! ## Sylow, complement, and product helpers -/

lemma exists_normal_prime_subgroup_of_card_four_mul
    {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hcard : Nat.card G = 4 * p) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have hp_dvd_G : p ∣ Nat.card G := by
    rw [hcard]
    exact ⟨4, by rw [mul_comm]⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hp_dvd_P : p ∣ Nat.card P := P.dvd_card_of_dvd_card hp_dvd_G
  have hdiv : Nat.card P ∣ Nat.card G := P.toSubgroup.card_subgroup_dvd_card
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
    subst k
    have hdvd1 : p ∣ 1 := by
      simpa [hk] using hp_dvd_P
    exact hp.not_dvd_one hdvd1
  have hklt : k < 2 := by
    by_contra hge
    have h2 : 2 ≤ k := Nat.le_of_not_lt hge
    have hpow : p ^ 2 ∣ p ^ k := Nat.pow_dvd_pow p h2
    have hp2G : p ^ 2 ∣ Nat.card G := by
      rw [← hk] at hpow
      exact hpow.trans hdiv
    rw [hcard] at hp2G
    have hp2factor : p * p ∣ p * 4 := by
      simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hp2G
    have hp4 : p ∣ 4 := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2factor
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hp4
    omega
  have hk1 : k = 1 := by omega
  have hPcard : Nat.card P = p := by
    rw [hk, hk1]
    simp
  have hidx : P.index = 4 := by
    have hmul : P.index * p = 4 * p := by
      calc P.index * p = P.index * Nat.card P := by rw [hPcard]
        _ = Nat.card G := P.index_mul_card
        _ = 4 * p := hcard
    exact Nat.mul_right_cancel hp.pos hmul
  have hnum_dvd4 : Nat.card (Sylow p G) ∣ 4 := by
    have h := P.card_dvd_index
    rwa [hidx] at h
  have hnum_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] :=
    card_sylow_modEq_one p G
  have hnum_le4 : Nat.card (Sylow p G) ≤ 4 := Nat.le_of_dvd (by norm_num) hnum_dvd4
  have hnum1 : Nat.card (Sylow p G) = 1 := by
    have hlt : Nat.card (Sylow p G) < p := by omega
    have hm : Nat.card (Sylow p G) % p = 1 % p := hnum_mod
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    exact hm
  haveI : Subsingleton (Sylow p G) :=
    (Finite.card_le_one_iff_subsingleton).mp (by omega)
  exact ⟨P.toSubgroup, Sylow.normal_of_subsingleton P, hPcard⟩

lemma exists_complement_card_four
    {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hcard : Nat.card G = 4 * p)
    {P : Subgroup G} [P.Normal] (hPcard : Nat.card P = p) :
    ∃ K : Subgroup G, Subgroup.IsComplement' P K ∧ Nat.card K = 4 := by
  have hidx : P.index = 4 := by
    have hmul : P.index * p = 4 * p := by
      calc P.index * p = P.index * Nat.card P := by rw [hPcard]
        _ = Nat.card G := P.index_mul_card
        _ = 4 * p := hcard
    exact Nat.mul_right_cancel hp.pos hmul
  have hcop : Nat.Coprime (Nat.card P) P.index := by
    rw [hPcard, hidx]
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) h
    omega
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime (N := P) hcop
  have hKcard : Nat.card K = 4 := by
    have hmul := hK.card_mul_card
    rw [hPcard, hcard, mul_comm 4 p] at hmul
    exact Nat.mul_left_cancel hp.pos hmul
  exact ⟨K, hK, hKcard⟩

noncomputable def isoZmodOfCardPrime {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card H = p) :
    H ≃* Multiplicative (ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  exact mulEquivOfPrimeCardEq hcard (natCard_multiplicative_zmod p)

noncomputable def semidirectTrivialIso {N A : Type*} [Group N] [Group A]
    (φ : A →* MulAut N) (hφ : ∀ a, φ a = 1) :
    N ⋊[φ] A ≃* N × A := by
  let e : N ⋊[φ] A ≃* N ⋊[1] A :=
    SemidirectProduct.congr (MulEquiv.refl N) (MulEquiv.refl A) (by
      intro a
      ext n
      simp [hφ a])
  exact e.trans SemidirectProduct.mulEquivProd

noncomputable def productCyclicV4Iso (p : ℕ) (hcop : Nat.Coprime p 2) :
    Multiplicative (ZMod p) × V4 ≃*
      Multiplicative (ZMod (2 * p)) × Multiplicative (ZMod 2) := by
  let e1 : Multiplicative (ZMod p) × V4 ≃*
      Multiplicative (ZMod p) ×
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    MulEquiv.prodCongr (MulEquiv.refl _) v4ProdIso
  let e2 : Multiplicative (ZMod p) ×
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃*
      (Multiplicative (ZMod p) × Multiplicative (ZMod 2)) ×
        Multiplicative (ZMod 2) :=
    (MulEquiv.prodAssoc (M := Multiplicative (ZMod p))
      (N := Multiplicative (ZMod 2))
      (P := Multiplicative (ZMod 2))).symm
  let e3 : (Multiplicative (ZMod p) × Multiplicative (ZMod 2)) ×
        Multiplicative (ZMod 2) ≃*
      Multiplicative (ZMod (2 * p)) × Multiplicative (ZMod 2) :=
    MulEquiv.prodCongr
      ((MulEquiv.prodComm (M := Multiplicative (ZMod p))
        (N := Multiplicative (ZMod 2))).trans
        (cyclicProductIso 2 p hcop.symm)) (MulEquiv.refl _)
  exact e1.trans (e2.trans e3)

lemma negAut_pow_four (n : ℕ) : negAut n ^ 4 = 1 := by
  have h2 : negAut n ^ 2 = 1 := by rw [pow_two, negAut_sq]
  calc negAut n ^ 4 = (negAut n ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    _ = 1 := by rw [h2, one_pow]

/-- The action of `C4` on `C_p` by inversion, with the generator sent to `negAut p`. -/
noncomputable def psiInv (p : ℕ) : C4 →* MulAut (Cyc p) :=
  zmodPowHom 4 (MulAut (Cyc p)) (negAut p) (negAut_pow_four p)

/-- The nontrivial action of `V4` on `C_p`: the first basis element acts trivially,
and the second acts by inversion. -/
noncomputable def phiD (p : ℕ) : V4 →* MulAut (Cyc p) :=
  homOutV4 (1 : MulAut (Cyc p)) (negAut p) (by simp) (negAut_sq p) (by simp)

lemma zmodPowHom_ofAdd_natCast (n : ℕ) (T : Type*) [Group T] (g : T) (hg : g ^ n = 1)
    (k : ℕ) :
    zmodPowHom n T g hg (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  have h := zmodPowHom_ofAdd_intCast n T g hg (k : ℤ)
  simpa using h

lemma zmodPowHom_ofAdd_one' (n : ℕ) (T : Type*) [Group T] (g : T) (hg : g ^ n = 1) :
    zmodPowHom n T g hg (Multiplicative.ofAdd (1 : ZMod n)) = g := by
  simpa using zmodPowHom_ofAdd_intCast n T g hg 1

lemma zmodPowHom_neg_one {n : ℕ} [NeZero n] {T : Type*} [Group T] (g : T) (hg : g ^ n = 1) :
    zmodPowHom n T g hg (Multiplicative.ofAdd (-1 : ZMod n)) = g⁻¹ := by
  have h := zmodPowHom_ofAdd_intCast n T g hg (-1)
  have hcast : ((-1 : ℤ) : ZMod n) = (-1 : ZMod n) := by norm_num
  rw [hcast] at h
  simpa using h

lemma zmod4_cases (z : ZMod 4) : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
  revert z; decide

lemma zmod2p_add_self (p : ℕ) : (p : ZMod (2 * p)) + (p : ZMod (2 * p)) = 0 := by
  rw [← Nat.cast_add, show p + p = 2 * p by omega, ZMod.natCast_self]

lemma zmod2p_neg_self (p : ℕ) : -(p : ZMod (2 * p)) = (p : ZMod (2 * p)) := by
  let x : ZMod (2 * p) := p
  have h : x + x = 0 := zmod2p_add_self p
  calc -x = -x + 0 := (add_zero _).symm
    _ = -x + (x + x) := by rw [h]
    _ = (-x + x) + x := (add_assoc _ _ _).symm
    _ = 0 + x := by rw [neg_add_cancel]
    _ = x := zero_add x

lemma quaternion_inv_a (n : ℕ) (i : ZMod (2 * n)) :
    (QuaternionGroup.a i : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-i) := rfl

lemma quaternion_inv_xa (n : ℕ) (i : ZMod (2 * n)) :
    (QuaternionGroup.xa i : QuaternionGroup n)⁻¹ =
      QuaternionGroup.xa ((n : ZMod (2 * n)) + i) := rfl

lemma quaternion_xa0_conj_a2 (p : ℕ) :
    (QuaternionGroup.xa 0 : QuaternionGroup p) * QuaternionGroup.a 2 *
      (QuaternionGroup.xa 0)⁻¹ = QuaternionGroup.a (-2) := by
  rw [quaternion_inv_xa]
  simp only [QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa, zero_add]
  have hp : (p : ZMod (2 * p)) + (p : ZMod (2 * p)) = 0 := zmod2p_add_self p
  simp only [add_zero]
  rw [hp]
  norm_num

lemma quaternion_xa0_sq (p : ℕ) :
    (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 2 = QuaternionGroup.a (p : ZMod (2 * p)) := by
  simp [pow_two]

lemma quaternion_xa0_cube (p : ℕ) :
    (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 3 =
      QuaternionGroup.xa (p : ZMod (2 * p)) := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, quaternion_xa0_sq, pow_one]
  simp only [QuaternionGroup.a_mul_xa, zero_sub, zmod2p_neg_self]

/-- `C_p ⋊ C_4` with inversion action is the dicyclic group `QuaternionGroup p`. -/
noncomputable def quaternionSemidirectIso (p : ℕ) [NeZero p]
    (hp3 : 3 ≤ p) (hcop : Nat.Coprime p 4) :
    Cyc p ⋊[psiInv p] C4 ≃* QuaternionGroup p := by
  have hval2 : (2 : ZMod (2 * p)).val = 2 := by
    change ZMod.val ((2 : ℕ) : ZMod (2 * p)) = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega
  have hord_a : orderOf (QuaternionGroup.a (2 : ZMod (2 * p)) : QuaternionGroup p) = p := by
    rw [QuaternionGroup.orderOf_a, hval2]
    have hg : Nat.gcd (2 * p) 2 = 2 := Nat.gcd_eq_right ⟨p, by ring⟩
    rw [hg]
    omega
  have ha : (QuaternionGroup.a (2 : ZMod (2 * p)) : QuaternionGroup p) ^ p = 1 :=
    by simpa [hord_a] using pow_orderOf_eq_one (QuaternionGroup.a (2 : ZMod (2 * p)) : QuaternionGroup p)
  have hb : (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 4 = 1 := by
    simpa using QuaternionGroup.xa_pow_four (n := p) 0
  let fn : Cyc p →* QuaternionGroup p :=
    zmodPowHom p (QuaternionGroup p) (QuaternionGroup.a 2) ha
  let fg : C4 →* QuaternionGroup p :=
    zmodPowHom 4 (QuaternionGroup p) (QuaternionGroup.xa 0) hb
  have hfn_inj : Function.Injective fn :=
    zmodPowHom_injective_of_orderOf _ ha hord_a (NeZero.ne p)
  have hb_ord : orderOf (QuaternionGroup.xa 0 : QuaternionGroup p) = 4 := by
    simpa using QuaternionGroup.orderOf_xa (n := p) 0
  have hfg_inj : Function.Injective fg :=
    zmodPowHom_injective_of_orderOf _ hb hb_ord (by norm_num)
  have ha_inv : (QuaternionGroup.a 2 : QuaternionGroup p)⁻¹ =
      QuaternionGroup.a (-2) := quaternion_inv_a p 2
  have hconj_one : (QuaternionGroup.xa 0 : QuaternionGroup p) * QuaternionGroup.a 2 *
      (QuaternionGroup.xa 0)⁻¹ = (QuaternionGroup.a 2 : QuaternionGroup p)⁻¹ := by
    rw [ha_inv]
    exact quaternion_xa0_conj_a2 p
  have hconj_sq : (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 2 * QuaternionGroup.a 2 *
      ((QuaternionGroup.xa 0 : QuaternionGroup p) ^ 2)⁻¹ = QuaternionGroup.a 2 := by
    calc (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 2 * QuaternionGroup.a 2 *
          ((QuaternionGroup.xa 0 : QuaternionGroup p) ^ 2)⁻¹
        = (QuaternionGroup.xa 0 * QuaternionGroup.xa 0) * QuaternionGroup.a 2 *
            ((QuaternionGroup.xa 0)⁻¹ * (QuaternionGroup.xa 0)⁻¹) := by
            rw [pow_two, mul_inv_rev]
      _ = (QuaternionGroup.xa 0) * ((QuaternionGroup.xa 0) * QuaternionGroup.a 2 *
            (QuaternionGroup.xa 0)⁻¹) * (QuaternionGroup.xa 0)⁻¹ := by
            simp only [mul_assoc]
      _ = (QuaternionGroup.xa 0) * (QuaternionGroup.a 2)⁻¹ * (QuaternionGroup.xa 0)⁻¹ :=
            by rw [hconj_one]
      _ = ((QuaternionGroup.xa 0) * QuaternionGroup.a 2 * (QuaternionGroup.xa 0)⁻¹)⁻¹ := by
            simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = ((QuaternionGroup.a 2)⁻¹)⁻¹ := by rw [hconj_one]
      _ = QuaternionGroup.a 2 := inv_inv _
  have hconj_cube : (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 3 * QuaternionGroup.a 2 *
      ((QuaternionGroup.xa 0 : QuaternionGroup p) ^ 3)⁻¹ =
        (QuaternionGroup.a 2 : QuaternionGroup p)⁻¹ := by
    have hcube : (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 3 =
        (QuaternionGroup.xa 0) * (QuaternionGroup.xa 0) ^ 2 := by
      rw [show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one]
    calc (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 3 * QuaternionGroup.a 2 *
          ((QuaternionGroup.xa 0 : QuaternionGroup p) ^ 3)⁻¹
        = ((QuaternionGroup.xa 0) * (QuaternionGroup.xa 0) ^ 2) * QuaternionGroup.a 2 *
            (((QuaternionGroup.xa 0) ^ 2)⁻¹ * (QuaternionGroup.xa 0)⁻¹) := by
            rw [hcube, mul_inv_rev]
      _ = (QuaternionGroup.xa 0) * ((QuaternionGroup.xa 0) ^ 2 * QuaternionGroup.a 2 *
            ((QuaternionGroup.xa 0) ^ 2)⁻¹) * (QuaternionGroup.xa 0)⁻¹ := by
            simp only [mul_assoc]
      _ = (QuaternionGroup.xa 0) * QuaternionGroup.a 2 * (QuaternionGroup.xa 0)⁻¹ :=
            by rw [hconj_sq]
      _ = (QuaternionGroup.a 2)⁻¹ := hconj_one
  have hconj : ∀ g : C4, fn.comp (psiInv p g).toMonoidHom =
      (MulAut.conj (fg g)).toMonoidHom.comp fn := by
    intro g
    apply monoidHom_ext_zmod (n := p)
    rcases zmod4_cases g.toAdd with hz | hz | hz | hz
    · have hg : g = Multiplicative.ofAdd (0 : ZMod 4) := by
        rw [← ofAdd_toAdd g, hz]
      subst hg
      simp [fn, fg, psiInv, zmodPowHom_ofAdd_one', zmodPowHom_ofAdd_natCast]
    · have hg : g = Multiplicative.ofAdd (1 : ZMod 4) := by
        rw [← ofAdd_toAdd g, hz]
      subst hg
      have hpsi : psiInv p (Multiplicative.ofAdd (1 : ZMod 4)) = negAut p := by
        simp [psiInv, zmodPowHom_ofAdd_one']
      have hfg1 : fg (Multiplicative.ofAdd (1 : ZMod 4)) =
          (QuaternionGroup.xa 0 : QuaternionGroup p) := by
        simp [fg, zmodPowHom_ofAdd_one']
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hpsi, hfg1]
      rw [MulAut.conj_apply]
      change fn (negAut p (Multiplicative.ofAdd (1 : ZMod p))) =
        (QuaternionGroup.xa 0) * fn (Multiplicative.ofAdd 1) * (QuaternionGroup.xa 0)⁻¹
      have hfn1 : fn (Multiplicative.ofAdd (1 : ZMod p)) =
          (QuaternionGroup.a 2 : QuaternionGroup p) := by
        simp [fn, zmodPowHom_ofAdd_one']
      rw [hfn1]
      have hfnneg : fn (negAut p (Multiplicative.ofAdd (1 : ZMod p))) =
          (QuaternionGroup.a 2 : QuaternionGroup p)⁻¹ := by
        change zmodPowHom p (QuaternionGroup p) (QuaternionGroup.a 2) ha
          (Multiplicative.ofAdd (-(1 : ZMod p))) = (QuaternionGroup.a 2)⁻¹
        have := zmodPowHom_ofAdd_intCast p (QuaternionGroup p) (QuaternionGroup.a 2) ha (-1)
        have hcast : ((-1 : ℤ) : ZMod p) = -(1 : ZMod p) := by norm_num
        rw [hcast] at this
        rw [this]
        simp
      rw [hfnneg, hconj_one]
    · have hg : g = Multiplicative.ofAdd (2 : ZMod 4) := by
        rw [← ofAdd_toAdd g, hz]
      subst hg
      have hpsi : psiInv p (Multiplicative.ofAdd (2 : ZMod 4)) = 1 := by
        change zmodPowHom 4 (MulAut (Cyc p)) (negAut p) (negAut_pow_four p)
          (Multiplicative.ofAdd ((2 : ℕ) : ZMod 4)) = 1
        rw [zmodPowHom_ofAdd_natCast]
        rw [pow_two, negAut_sq]
      have hfg2 : fg (Multiplicative.ofAdd (2 : ZMod 4)) =
          (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 2 := by
        change zmodPowHom 4 (QuaternionGroup p) (QuaternionGroup.xa 0) hb
          (Multiplicative.ofAdd ((2 : ℕ) : ZMod 4)) = (QuaternionGroup.xa 0) ^ 2
        rw [zmodPowHom_ofAdd_natCast]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hpsi, hfg2]
      rw [MulAut.conj_apply]
      change fn ((1 : MulAut (Cyc p)) (Multiplicative.ofAdd (1 : ZMod p))) =
        (QuaternionGroup.xa 0 ^ 2) * fn (Multiplicative.ofAdd 1) * (QuaternionGroup.xa 0 ^ 2)⁻¹
      rw [MulAut.one_apply]
      have hfn1 : fn (Multiplicative.ofAdd (1 : ZMod p)) =
          (QuaternionGroup.a 2 : QuaternionGroup p) := by
        simp [fn, zmodPowHom_ofAdd_one']
      rw [hfn1]
      exact hconj_sq.symm
    · have hg : g = Multiplicative.ofAdd (3 : ZMod 4) := by
        rw [← ofAdd_toAdd g, hz]
      subst hg
      have hpsi : psiInv p (Multiplicative.ofAdd (3 : ZMod 4)) = negAut p := by
        change zmodPowHom 4 (MulAut (Cyc p)) (negAut p) (negAut_pow_four p)
          (Multiplicative.ofAdd ((3 : ℕ) : ZMod 4)) = negAut p
        rw [zmodPowHom_ofAdd_natCast]
        have h2 : negAut p ^ 2 = 1 := by rw [pow_two, negAut_sq]
        rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, h2, one_mul, pow_one]
      have hfg3 : fg (Multiplicative.ofAdd (3 : ZMod 4)) =
          (QuaternionGroup.xa 0 : QuaternionGroup p) ^ 3 := by
        change zmodPowHom 4 (QuaternionGroup p) (QuaternionGroup.xa 0) hb
          (Multiplicative.ofAdd ((3 : ℕ) : ZMod 4)) = (QuaternionGroup.xa 0) ^ 3
        rw [zmodPowHom_ofAdd_natCast]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hpsi, hfg3]
      rw [MulAut.conj_apply]
      change fn (negAut p (Multiplicative.ofAdd (1 : ZMod p))) =
        (QuaternionGroup.xa 0 ^ 3) * fn (Multiplicative.ofAdd 1) * (QuaternionGroup.xa 0 ^ 3)⁻¹
      have hfn1 : fn (Multiplicative.ofAdd (1 : ZMod p)) =
          (QuaternionGroup.a 2 : QuaternionGroup p) := by
        simp [fn, zmodPowHom_ofAdd_one']
      rw [hfn1]
      have hfnneg : fn (negAut p (Multiplicative.ofAdd (1 : ZMod p))) =
          (QuaternionGroup.a 2 : QuaternionGroup p)⁻¹ := by
        change zmodPowHom p (QuaternionGroup p) (QuaternionGroup.a 2) ha
          (Multiplicative.ofAdd (-(1 : ZMod p))) = (QuaternionGroup.a 2)⁻¹
        have := zmodPowHom_ofAdd_intCast p (QuaternionGroup p) (QuaternionGroup.a 2) ha (-1)
        have hcast : ((-1 : ℤ) : ZMod p) = -(1 : ZMod p) := by norm_num
        rw [hcast] at this
        rw [this]
        simp
      rw [hfnneg, hconj_cube]
  have hdisj : ∀ x : QuaternionGroup p, x ∈ fn.range → x ∈ fg.range → x = 1 := by
    intro x hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨g, hg⟩
    have hxp : (fn a) ^ p = 1 := by
      rw [← map_pow]
      have hpa : a ^ p = 1 := by
        have hfin : orderOf a ∣ p := by
          have := orderOf_dvd_natCard a
          simpa [natCard_multiplicative_zmod] using this
        exact orderOf_dvd_iff_pow_eq_one.mp (by simpa [natCard_multiplicative_zmod] using hfin)
      rw [hpa, map_one]
    have hx4 : (fn a) ^ 4 = 1 := by
      rw [← hg, ← map_pow]
      have hg4 : g ^ 4 = 1 := by
        have := orderOf_dvd_natCard g
        rw [natCard_multiplicative_zmod] at this
        exact orderOf_dvd_iff_pow_eq_one.mp this
      rw [hg4, map_one]
    have hdvd_p : orderOf (fn a) ∣ p := orderOf_dvd_of_pow_eq_one hxp
    have hdvd_4 : orderOf (fn a) ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
    have hdvd_1 : orderOf (fn a) ∣ 1 := by
      have := Nat.dvd_gcd hdvd_p hdvd_4
      simpa [hcop.gcd_eq_one] using this
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd_1)
  have hcard : Nat.card (QuaternionGroup p) =
      Nat.card (Cyc p) * Nat.card C4 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card, natCard_multiplicative_zmod,
      natCard_multiplicative_zmod]
    ring
  exact semidirectLiftEquiv (psiInv p) fn fg hconj hfn_inj hfg_inj hdisj hcard


/-! ## Semidirect product transport and dihedral/action helpers -/

/-- An isomorphism of semidirect products with specified base and acting-group
isomorphisms and a pointwise compatibility hypothesis. -/
noncomputable def semidirectCongrIso {N M G H : Type*}
    [Group N] [Group M] [Group G] [Group H]
    (eN : N ≃* M) (eG : G ≃* H)
    (φ : G →* MulAut N) (ψ : H →* MulAut M)
    (h : ∀ g : G, ∀ n : N, eN (φ g n) = ψ (eG g) (eN n)) :
    N ⋊[φ] G ≃* M ⋊[ψ] H :=
  SemidirectProduct.congr eN eG (by
    intro g
    ext n
    simpa [MulEquiv.trans] using h g n)

/-- Semidirect products with propositionally equal actions are isomorphic. -/
noncomputable def semidirectActionEqIso {N G : Type*} [Group N] [Group G]
    {φ ψ : G →* MulAut N} (h : φ = ψ) :
    N ⋊[φ] G ≃* N ⋊[ψ] G := by
  cases h
  exact MulEquiv.refl _

/-- Isomorphism of semidirect products when both base and acting group are replaced,
retaining the same action via conjugation. -/
noncomputable def transportAction {N M G H : Type*}
    [Group N] [Group M] [Group G] [Group H]
    (eN : N ≃* M) (eK : G ≃* H) (ψ : G →* MulAut N) : H →* MulAut M :=
  (MulAut.congr eN).toMonoidHom.comp (ψ.comp eK.symm.toMonoidHom)

noncomputable def semidirectTransportIso {N M G H : Type*}
    [Group N] [Group M] [Group G] [Group H]
    (eN : N ≃* M) (eK : G ≃* H) (ψ : G →* MulAut N) :
    N ⋊[ψ] G ≃* M ⋊[transportAction eN eK ψ] H :=
  semidirectCongrIso eN eK ψ (transportAction eN eK ψ)
    (by
      intro g n
      simp [transportAction, MulAut.congr, MulEquiv.trans])

/-- Change the acting group by an isomorphism, with the action pulled back. -/
noncomputable def semidirectActCongrIso {N G H : Type*}
    [Group N] [Group G] [Group H]
    (φ : G →* MulAut N) (ψ : H →* MulAut N) (e : G ≃* H)
    (h : ∀ g : G, φ g = ψ (e g)) :
    N ⋊[φ] G ≃* N ⋊[ψ] H :=
  semidirectCongrIso (MulEquiv.refl N) e φ ψ
    (by
      intro g n
      have hg := congrArg (fun f : MulAut N => f n) (h g)
      simpa using hg)

/-- Conjugation by a rotation in a dihedral group fixes all rotations. -/
lemma dihedral_r_conj_r {n : ℕ} (i j : ZMod n) :
    (DihedralGroup.r i : DihedralGroup n) * DihedralGroup.r j * (DihedralGroup.r i)⁻¹ =
      DihedralGroup.r j := by
  rw [DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]
  congr 1
  abel

/-- Conjugation by a reflection in a dihedral group inverts rotations. -/
lemma dihedral_sr_conj_r {n : ℕ} (i j : ZMod n) :
    (DihedralGroup.sr i : DihedralGroup n) * DihedralGroup.r j * (DihedralGroup.sr i)⁻¹ =
      DihedralGroup.r (-j) := by
  rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
  congr 1
  abel

def dihedralV1 (p : ℕ) : DihedralGroup (2 * p) :=
  DihedralGroup.r (p : ZMod (2 * p))

def dihedralV2 (p : ℕ) : DihedralGroup (2 * p) :=
  DihedralGroup.sr (0 : ZMod (2 * p))

def dihedralV3 (p : ℕ) : DihedralGroup (2 * p) :=
  DihedralGroup.sr (p : ZMod (2 * p))

lemma dihedral_rp_sq (p : ℕ) : dihedralV1 p * dihedralV1 p = 1 := by
  change DihedralGroup.r (p : ZMod (2 * p)) * DihedralGroup.r (p : ZMod (2 * p)) = 1
  rw [DihedralGroup.r_mul_r, zmod2p_add_self, DihedralGroup.r_zero]

lemma dihedral_sr0_sq (p : ℕ) : dihedralV2 p * dihedralV2 p = 1 := by
  change DihedralGroup.sr (0 : ZMod (2 * p)) * DihedralGroup.sr (0 : ZMod (2 * p)) = 1
  exact DihedralGroup.sr_mul_self 0

lemma dihedral_rp_sr0_comm (p : ℕ) :
    dihedralV1 p * dihedralV2 p = dihedralV2 p * dihedralV1 p := by
  change DihedralGroup.r (p : ZMod (2 * p)) * DihedralGroup.sr 0 =
    DihedralGroup.sr 0 * DihedralGroup.r (p : ZMod (2 * p))
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_add, zero_sub, zmod2p_neg_self]

lemma dihedral_rp_mul_sr0 (p : ℕ) :
    dihedralV1 p * dihedralV2 p = dihedralV3 p := by
  change DihedralGroup.r (p : ZMod (2 * p)) * DihedralGroup.sr 0 =
    DihedralGroup.sr (p : ZMod (2 * p))
  rw [DihedralGroup.r_mul_sr, zero_sub, zmod2p_neg_self]

noncomputable def dihedralV4Hom (p : ℕ) : V4 →* DihedralGroup (2 * p) :=
  homOutV4 (dihedralV1 p) (dihedralV2 p) (dihedral_rp_sq p) (dihedral_sr0_sq p)
    (dihedral_rp_sr0_comm p)

lemma dihedralV4Hom_e1 (p : ℕ) : dihedralV4Hom p V4.e1 = dihedralV1 p :=
  homOutV4_e1 _ _ _ _ _

lemma dihedralV4Hom_e2 (p : ℕ) : dihedralV4Hom p V4.e2 = dihedralV2 p :=
  homOutV4_e2 _ _ _ _ _

lemma dihedralV4Hom_11 (p : ℕ) :
    dihedralV4Hom p (V4.e1 * V4.e2) = dihedralV3 p := by
  change homOutV4 (dihedralV1 p) (dihedralV2 p) (dihedral_rp_sq p)
    (dihedral_sr0_sq p) (dihedral_rp_sr0_comm p) (V4.e1 * V4.e2) = dihedralV3 p
  rw [homOutV4_11, dihedral_rp_mul_sr0]

lemma dihedralV4Hom_injective (p : ℕ) (hp : 0 < p) :
    Function.Injective (dihedralV4Hom p) := by
  rw [← (dihedralV4Hom p).ker_eq_bot_iff, eq_bot_iff]
  intro z hz
  have hfz : dihedralV4Hom p z = 1 := hz
  rcases V4.cases z with rfl | rfl | rfl | rfl
  · exact Subgroup.mem_bot.mpr rfl
  · rw [dihedralV4Hom_e1] at hfz
    exfalso
    have hp1 : DihedralGroup.r (p : ZMod (2 * p)) = 1 := by
      simpa [dihedralV1] using hfz
    have h0 : DihedralGroup.r (p : ZMod (2 * p)) =
        DihedralGroup.r (0 : ZMod (2 * p)) := by
      rw [hp1, DihedralGroup.r_zero]
    have hpzero : (p : ZMod (2 * p)) = 0 := by injection h0
    exact (zmod_natCast_ne_zero_of_lt hp (by omega : p < 2 * p)) hpzero
  · rw [dihedralV4Hom_e2] at hfz
    exfalso
    have h1 : orderOf (dihedralV2 p) = 2 := by
      change orderOf (DihedralGroup.sr (0 : ZMod (2 * p))) = 2
      exact DihedralGroup.orderOf_sr 0
    rw [hfz, orderOf_one] at h1
    norm_num at h1
  · rw [dihedralV4Hom_11] at hfz
    exfalso
    have h1 : orderOf (dihedralV3 p) = 2 := by
      change orderOf (DihedralGroup.sr (p : ZMod (2 * p))) = 2
      exact DihedralGroup.orderOf_sr _
    rw [hfz, orderOf_one] at h1
    norm_num at h1

lemma dihedral_orderOf_r2 (p : ℕ) [NeZero (2 * p)] (hp : 2 ≤ p) :
    orderOf (DihedralGroup.r (2 : ZMod (2 * p)) : DihedralGroup (2 * p)) = p := by
  have hval2 : (2 : ZMod (2 * p)).val = 2 := by
    change ZMod.val ((2 : ℕ) : ZMod (2 * p)) = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega
  rw [DihedralGroup.orderOf_r, hval2]
  have hg : Nat.gcd (2 * p) 2 = 2 := Nat.gcd_eq_right ⟨p, by ring⟩
  rw [hg]
  omega

/-- The nontrivial action `phiD` semidirect product is the dihedral group of order `4p`. -/
noncomputable def dihedralSemidirectIso (p : ℕ) (hp3 : 3 ≤ p) (hcop : Nat.Coprime p 4) :
    Cyc p ⋊[phiD p] V4 ≃* DihedralGroup (2 * p) := by
  haveI : NeZero p := ⟨by omega⟩
  haveI : NeZero (2 * p) := ⟨by omega⟩
  let r2 : DihedralGroup (2 * p) := DihedralGroup.r (2 : ZMod (2 * p))
  have hord : orderOf r2 = p := dihedral_orderOf_r2 p (by omega)
  have hpow : r2 ^ p = 1 := by
    simpa [hord] using pow_orderOf_eq_one r2
  let fn : Cyc p →* DihedralGroup (2 * p) :=
    zmodPowHom p (DihedralGroup (2 * p)) r2 hpow
  let fg : V4 →* DihedralGroup (2 * p) := dihedralV4Hom p
  have hfn_inj : Function.Injective fn :=
    zmodPowHom_injective_of_orderOf r2 hpow hord (by omega)
  have hfg_inj : Function.Injective fg := dihedralV4Hom_injective p (by omega)
  have hconj : ∀ g : V4, fn.comp (phiD p g).toMonoidHom =
      (MulAut.conj (fg g)).toMonoidHom.comp fn := by
    intro g
    rcases V4.cases g with rfl | rfl | rfl | rfl
    · ext x
      simp
    · apply monoidHom_ext_zmod (n := p)
      have hphi : phiD p V4.e1 = 1 := by simp [phiD, homOutV4_e1]
      have hfg1 : fg V4.e1 = dihedralV1 p := by
        change dihedralV4Hom p V4.e1 = dihedralV1 p
        exact dihedralV4Hom_e1 p
      have hfn1 : fn (Multiplicative.ofAdd (1 : ZMod p)) = r2 := by
        simp [fn, zmodPowHom_ofAdd_one']
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hphi, hfg1,
        MulAut.one_apply, MulAut.conj_apply, hfn1]
      change r2 = DihedralGroup.r (p : ZMod (2 * p)) * r2 *
        (DihedralGroup.r (p : ZMod (2 * p)))⁻¹
      exact (dihedral_r_conj_r (p : ZMod (2 * p)) (2 : ZMod (2 * p))).symm
    · apply monoidHom_ext_zmod (n := p)
      have hphi : phiD p V4.e2 = negAut p := by simp [phiD, homOutV4_e2]
      have hfg2 : fg V4.e2 = dihedralV2 p := by
        change dihedralV4Hom p V4.e2 = dihedralV2 p
        exact dihedralV4Hom_e2 p
      have hfn1 : fn (Multiplicative.ofAdd (1 : ZMod p)) = r2 := by
        simp [fn, zmodPowHom_ofAdd_one']
      have hfnneg : fn (negAut p (Multiplicative.ofAdd (1 : ZMod p))) = r2⁻¹ := by
        change zmodPowHom p (DihedralGroup (2 * p)) r2 hpow
          (Multiplicative.ofAdd (-(1 : ZMod p))) = r2⁻¹
        exact zmodPowHom_neg_one r2 hpow
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hphi, hfg2,
        MulAut.conj_apply, hfn1, hfnneg]
      change r2⁻¹ = dihedralV2 p * r2 * (dihedralV2 p)⁻¹
      change r2⁻¹ = DihedralGroup.sr (0 : ZMod (2 * p)) * r2 *
        (DihedralGroup.sr (0 : ZMod (2 * p)))⁻¹
      rw [dihedral_sr_conj_r (0 : ZMod (2 * p)) (2 : ZMod (2 * p)),
        DihedralGroup.inv_r]
    · apply monoidHom_ext_zmod (n := p)
      have hphi : phiD p (V4.e1 * V4.e2) = negAut p := by
        simp [phiD, homOutV4_11]
      have hfg12 : fg (V4.e1 * V4.e2) = dihedralV3 p := by
        change dihedralV4Hom p (V4.e1 * V4.e2) = dihedralV3 p
        exact dihedralV4Hom_11 p
      have hfn1 : fn (Multiplicative.ofAdd (1 : ZMod p)) = r2 := by
        simp [fn, zmodPowHom_ofAdd_one']
      have hfnneg : fn (negAut p (Multiplicative.ofAdd (1 : ZMod p))) = r2⁻¹ := by
        change zmodPowHom p (DihedralGroup (2 * p)) r2 hpow
          (Multiplicative.ofAdd (-(1 : ZMod p))) = r2⁻¹
        exact zmodPowHom_neg_one r2 hpow
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hphi, hfg12,
        MulAut.conj_apply, hfn1, hfnneg]
      change r2⁻¹ = dihedralV3 p * r2 * (dihedralV3 p)⁻¹
      change r2⁻¹ = DihedralGroup.sr (p : ZMod (2 * p)) * r2 *
        (DihedralGroup.sr (p : ZMod (2 * p)))⁻¹
      rw [dihedral_sr_conj_r (p : ZMod (2 * p)) (2 : ZMod (2 * p)),
        DihedralGroup.inv_r]
  have hdisj : ∀ x : DihedralGroup (2 * p), x ∈ fn.range → x ∈ fg.range → x = 1 := by
    intro x hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨g, hg⟩
    have hpa : a ^ p = 1 := by
      have hfin : orderOf a ∣ p := by
        have := orderOf_dvd_natCard a
        simpa [natCard_multiplicative_zmod] using this
      exact orderOf_dvd_iff_pow_eq_one.mp hfin
    have hxp : (fn a) ^ p = 1 := by
      rw [← map_pow, hpa, map_one]
    have hg4 : g ^ 4 = 1 := by
      have h2 : g ^ 2 = 1 := by rw [pow_two, V4.sq g]
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2, one_pow]
    have hx4 : (fn a) ^ 4 = 1 := by
      rw [← hg, ← map_pow, hg4, map_one]
    exact eq_one_of_pow_eq_one_of_coprime hxp hx4 hcop
  have hcard : Nat.card (DihedralGroup (2 * p)) =
      Nat.card (Cyc p) * Nat.card V4 := by
    rw [DihedralGroup.nat_card, natCard_multiplicative_zmod, natCard_V4]
    ring
  exact semidirectLiftEquiv (phiD p) fn fg hconj hfn_inj hfg_inj hdisj hcard

/-! ## Automorphism classification on cyclic groups of orders 11 and 13 -/

lemma mulAut_ext_generator_toAdd {n : ℕ} [NeZero n] (f g : MulAut (Cyc n))
    (h : (f (Multiplicative.ofAdd (1 : ZMod n))).toAdd =
         (g (Multiplicative.ofAdd (1 : ZMod n))).toAdd) : f = g := by
  apply mulAut_ext_zmod
  exact congrArg Multiplicative.ofAdd h

lemma mulAut_eq_one_of_toAdd_one {n : ℕ} [NeZero n] (f : MulAut (Cyc n))
    (h : (f (Multiplicative.ofAdd (1 : ZMod n))).toAdd = 1) : f = 1 := by
  apply mulAut_ext_generator_toAdd f 1
  simpa using h

lemma mulAut_eq_negAut_of_toAdd_neg_one {n : ℕ} [NeZero n] (f : MulAut (Cyc n))
    (h : (f (Multiplicative.ofAdd (1 : ZMod n))).toAdd = -1) : f = negAut n := by
  apply mulAut_ext_generator_toAdd f (negAut n)
  simpa [negAut_apply] using h

lemma mulAut_sq_one_cases11 (f : MulAut (Cyc 11)) (hf : f ^ 2 = 1) :
    f = 1 ∨ f = negAut 11 := by
  haveI : NeZero 11 := ⟨by norm_num⟩
  have hroot := mulAut_factor_sq_root f hf
  rcases (zmod11_sq_one (f (Multiplicative.ofAdd (1 : ZMod 11))).toAdd).mp hroot with h1 | h10
  · exact Or.inl (mulAut_eq_one_of_toAdd_one f h1)
  · right
    apply mulAut_eq_negAut_of_toAdd_neg_one
    rw [h10]
    decide

lemma mulAut_sq_one_cases13 (f : MulAut (Cyc 13)) (hf : f ^ 2 = 1) :
    f = 1 ∨ f = negAut 13 := by
  haveI : NeZero 13 := ⟨by norm_num⟩
  have hroot := mulAut_factor_sq_root f hf
  rcases (zmod13_sq_one (f (Multiplicative.ofAdd (1 : ZMod 13))).toAdd).mp hroot with h1 | h12
  · exact Or.inl (mulAut_eq_one_of_toAdd_one f h1)
  · right
    apply mulAut_eq_negAut_of_toAdd_neg_one
    rw [h12]
    decide

lemma mulAut_pow_four_cases11 (f : MulAut (Cyc 11)) (hf : f ^ 4 = 1) :
    f = 1 ∨ f = negAut 11 := by
  haveI : NeZero 11 := ⟨by norm_num⟩
  have hroot := mulAut_factor_fourth_root f hf
  rcases (zmod11_root_four (f (Multiplicative.ofAdd (1 : ZMod 11))).toAdd).mp hroot with h1 | h10
  · exact Or.inl (mulAut_eq_one_of_toAdd_one f h1)
  · right
    apply mulAut_eq_negAut_of_toAdd_neg_one
    rw [h10]
    decide

lemma aut13_generator_toAdd :
    (aut13 (Multiplicative.ofAdd (1 : ZMod 13))).toAdd = 5 := by
  rw [aut13_apply]
  simp

lemma aut13_cube_generator_toAdd :
    ((aut13 ^ 3) (Multiplicative.ofAdd (1 : ZMod 13))).toAdd = 8 := by
  rw [mulAut_factor_pow_apply]
  rw [aut13_generator_toAdd]
  change (5 : ZMod 13) ^ 3 * 1 = 8
  decide

lemma mulAut_eq_aut13_of_toAdd_five (f : MulAut (Cyc 13))
    (h : (f (Multiplicative.ofAdd (1 : ZMod 13))).toAdd = 5) : f = aut13 := by
  haveI : NeZero 13 := ⟨by norm_num⟩
  apply mulAut_ext_generator_toAdd f aut13
  rw [h, aut13_generator_toAdd]

lemma mulAut_eq_aut13_cube_of_toAdd_eight (f : MulAut (Cyc 13))
    (h : (f (Multiplicative.ofAdd (1 : ZMod 13))).toAdd = 8) : f = aut13 ^ 3 := by
  haveI : NeZero 13 := ⟨by norm_num⟩
  apply mulAut_ext_generator_toAdd f (aut13 ^ 3)
  rw [h, aut13_cube_generator_toAdd]

lemma mulAut_pow_four_cases13 (f : MulAut (Cyc 13)) (hf : f ^ 4 = 1) :
    f = 1 ∨ f = negAut 13 ∨ f = aut13 ∨ f = aut13 ^ 3 := by
  haveI : NeZero 13 := ⟨by norm_num⟩
  have hroot := mulAut_factor_fourth_root f hf
  rcases (zmod13_root_four (f (Multiplicative.ofAdd (1 : ZMod 13))).toAdd).mp hroot with
    h1 | h12 | h5 | h8
  · exact Or.inl (mulAut_eq_one_of_toAdd_one f h1)
  · exact Or.inr (Or.inl (mulAut_eq_negAut_of_toAdd_neg_one f (by rw [h12]; decide)))
  · exact Or.inr (Or.inr (Or.inl (mulAut_eq_aut13_of_toAdd_five f h5)))
  · exact Or.inr (Or.inr (Or.inr (mulAut_eq_aut13_cube_of_toAdd_eight f h8)))

/-! ## Predicates for the statements -/

def Iso44 (G : Type*) [Group G] : Prop :=
  Nonempty (G ≃* C44) ∨ Nonempty (G ≃* C22xC2) ∨
    Nonempty (G ≃* D22) ∨ Nonempty (G ≃* Dic11)

def Iso52 (G : Type*) [Group G] : Prop :=
  Nonempty (G ≃* C52) ∨ Nonempty (G ≃* C26xC2) ∨
    Nonempty (G ≃* D26) ∨ Nonempty (G ≃* Dic13) ∨ Nonempty (G ≃* F52)

def PairwiseNoniso44 : Prop :=
  ¬ Nonempty (C44 ≃* C22xC2) ∧ ¬ Nonempty (C44 ≃* D22) ∧
  ¬ Nonempty (C44 ≃* Dic11) ∧ ¬ Nonempty (C22xC2 ≃* D22) ∧
  ¬ Nonempty (C22xC2 ≃* Dic11) ∧ ¬ Nonempty (D22 ≃* Dic11)

def PairwiseNoniso52 : Prop :=
  ¬ Nonempty (C52 ≃* C26xC2) ∧ ¬ Nonempty (C52 ≃* D26) ∧
  ¬ Nonempty (C52 ≃* Dic13) ∧ ¬ Nonempty (C52 ≃* F52) ∧
  ¬ Nonempty (C26xC2 ≃* D26) ∧ ¬ Nonempty (C26xC2 ≃* Dic13) ∧
  ¬ Nonempty (C26xC2 ≃* F52) ∧ ¬ Nonempty (D26 ≃* Dic13) ∧
  ¬ Nonempty (D26 ≃* F52) ∧ ¬ Nonempty (Dic13 ≃* F52)

/-- The action of `V4` on an element `a = r 2` of order `n/2` in `DihedralGroup n`
(`n = 2p`, `p` odd). The three involutions are `r (n/2)`, `sr 0`, `sr (n/2)`;
the first is in the kernel, the other two invert `a`. -/
def DihedralAction (n : ℕ) : Prop :=
  let a : DihedralGroup n := DihedralGroup.r 2
  let v1 : DihedralGroup n := DihedralGroup.r ((n / 2 : ℕ) : ZMod n)
  let v2 : DihedralGroup n := DihedralGroup.sr 0
  let v3 : DihedralGroup n := DihedralGroup.sr ((n / 2 : ℕ) : ZMod n)
  ∃ V : Subgroup (DihedralGroup n),
    Nat.card V = 4 ∧
    (∀ x : DihedralGroup n,
      x ∈ V ↔ x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3) ∧
    orderOf a = n / 2 ∧
    orderOf v1 = 2 ∧ orderOf v2 = 2 ∧ orderOf v3 = 2 ∧
    (∀ x ∈ V, x * a * x⁻¹ = a ↔ x = 1 ∨ x = v1) ∧
    v2 * a * v2⁻¹ = a⁻¹ ∧ v3 * a * v3⁻¹ = a⁻¹

/-- The action of an element `b = xa 0` of order `4` on `a = a 2` of order `n` in
`QuaternionGroup n`: `b` inverts `a`, and `b^2` fixes `a`. -/
def DicyclicAction (n : ℕ) : Prop :=
  let a : QuaternionGroup n := QuaternionGroup.a 2
  let b : QuaternionGroup n := QuaternionGroup.xa 0
  orderOf a = n ∧ orderOf b = 4 ∧
    b * a * b⁻¹ = a⁻¹ ∧
    b ^ 2 * a * (b ^ 2)⁻¹ = a

/-- The action in `F52`: `a` has order `13`, `b` has order `4`, and
`b a b⁻¹ = a^5` (while `b⁻¹ a b = a^8`). -/
def F52Action : Prop :=
  let a : F52 := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 13))
  let b : F52 := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4))
  orderOf a = 13 ∧ orderOf b = 4 ∧
    b * a * b⁻¹ = a ^ 5 ∧ b⁻¹ * a * b = a ^ 8

/-! ## Element orders, cards, and commutativity -/

lemma orderOf_ofAdd_one_zmod (n : ℕ) :
    orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma natCard_C44 : Nat.card C44 = 44 := natCard_multiplicative_zmod 44
lemma natCard_C52 : Nat.card C52 = 52 := natCard_multiplicative_zmod 52

lemma natCard_C22xC2 : Nat.card C22xC2 = 44 := by
  rw [Nat.card_prod, natCard_multiplicative_zmod 22, natCard_multiplicative_zmod 2]

lemma natCard_C26xC2 : Nat.card C26xC2 = 52 := by
  rw [Nat.card_prod, natCard_multiplicative_zmod 26, natCard_multiplicative_zmod 2]

lemma natCard_D22 : Nat.card D22 = 44 := by
  rw [DihedralGroup.nat_card]

lemma natCard_D26 : Nat.card D26 = 52 := by
  rw [DihedralGroup.nat_card]

lemma natCard_Dic11 : Nat.card Dic11 = 44 := by
  haveI : NeZero 11 := ⟨by norm_num⟩
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma natCard_Dic13 : Nat.card Dic13 = 52 := by
  haveI : NeZero 13 := ⟨by norm_num⟩
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma natCard_F52 : Nat.card F52 = 52 := by
  rw [SemidirectProduct.card, natCard_multiplicative_zmod 13,
    natCard_multiplicative_zmod 4]

lemma isMulCommutative_C44 : IsMulCommutative C44 :=
  IsMulCommutative.of_comm (fun _ _ => mul_comm _ _)

lemma isMulCommutative_C22xC2 : IsMulCommutative C22xC2 :=
  IsMulCommutative.of_comm (fun _ _ => mul_comm _ _)

lemma isMulCommutative_C52 : IsMulCommutative C52 :=
  IsMulCommutative.of_comm (fun _ _ => mul_comm _ _)

lemma isMulCommutative_C26xC2 : IsMulCommutative C26xC2 :=
  IsMulCommutative.of_comm (fun _ _ => mul_comm _ _)

lemma not_isCyclic_C22xC2 : ¬ IsCyclic C22xC2 := by
  intro h
  rw [Group.isCyclic_prod_iff] at h
  have hcop := h.2.2
  rw [natCard_multiplicative_zmod 22, natCard_multiplicative_zmod 2,
    Nat.coprime_iff_gcd_eq_one] at hcop
  norm_num at hcop

lemma not_isCyclic_C26xC2 : ¬ IsCyclic C26xC2 := by
  intro h
  rw [Group.isCyclic_prod_iff] at h
  have hcop := h.2.2
  rw [natCard_multiplicative_zmod 26, natCard_multiplicative_zmod 2,
    Nat.coprime_iff_gcd_eq_one] at hcop
  norm_num at hcop

lemma not_mulEquiv_of_comm {G H : Type*} [Mul G] [Mul H]
    (hG : IsMulCommutative G) (hH : ¬ IsMulCommutative H) :
    ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  exact hH ((mulEquiv_isMulCommutative_iff e).mp hG)

lemma not_mulEquiv_of_isCyclic {G H : Type*} [Group G] [Group H]
    (hG : IsCyclic G) (hH : ¬ IsCyclic H) :
    ¬ Nonempty (G ≃* H) := by
  rintro ⟨e⟩
  exact hH (isCyclic_of_mulEquiv e hG)

lemma not_comm_D22 : ¬ IsMulCommutative D22 :=
  DihedralGroup.not_commutative (n := 22) (by norm_num) (by norm_num)

lemma not_comm_D26 : ¬ IsMulCommutative D26 :=
  DihedralGroup.not_commutative (n := 26) (by norm_num) (by norm_num)

lemma not_comm_Dic11 : ¬ IsMulCommutative Dic11 := by
  intro h
  let x1 : Dic11 := QuaternionGroup.a (1 : ZMod 22)
  let x0 : Dic11 := QuaternionGroup.xa (0 : ZMod 22)
  have hc := h.is_comm.comm x1 x0
  change (QuaternionGroup.xa (0 - 1 : ZMod (2 * 11)) : QuaternionGroup 11) =
    (QuaternionGroup.xa (0 + 1 : ZMod (2 * 11)) : QuaternionGroup 11) at hc
  injection hc with hz
  exact (by decide : (0 - 1 : ZMod 22) ≠ 0 + 1) hz

lemma not_comm_Dic13 : ¬ IsMulCommutative Dic13 := by
  intro h
  let x1 : Dic13 := QuaternionGroup.a (1 : ZMod 26)
  let x0 : Dic13 := QuaternionGroup.xa (0 : ZMod 26)
  have hc := h.is_comm.comm x1 x0
  change (QuaternionGroup.xa (0 - 1 : ZMod (2 * 13)) : QuaternionGroup 13) =
    (QuaternionGroup.xa (0 + 1 : ZMod (2 * 13)) : QuaternionGroup 13) at hc
  injection hc with hz
  exact (by decide : (0 - 1 : ZMod 26) ≠ 0 + 1) hz

lemma phi52_gen :
    phi52 (Multiplicative.ofAdd (1 : ZMod 4)) = aut13 := by
  simp [phi52, zmodPowHom_ofAdd_one']

lemma not_comm_F52 : ¬ IsMulCommutative F52 := by
  intro h
  let g4 : C4 := Multiplicative.ofAdd (1 : ZMod 4)
  let g13 : Cyc 13 := Multiplicative.ofAdd (1 : ZMod 13)
  let b : F52 := SemidirectProduct.inr g4
  let a : F52 := SemidirectProduct.inl g13
  have hc : b * a = a * b := h.is_comm.comm b a
  have hconj : SemidirectProduct.inl (phi52 g4 g13) = a := by
    have h1 : (SemidirectProduct.inl (φ := phi52) (phi52 g4 g13) : F52) =
        (SemidirectProduct.inr (φ := phi52) g4 : F52) *
          (SemidirectProduct.inl (φ := phi52) g13 : F52) *
          (SemidirectProduct.inr (φ := phi52) g4 : F52)⁻¹ := by
      simpa using SemidirectProduct.inl_aut (φ := phi52) g4 g13
    calc
      SemidirectProduct.inl (phi52 g4 g13)
          = SemidirectProduct.inr g4 * SemidirectProduct.inl g13 *
              (SemidirectProduct.inr g4)⁻¹ := h1
      _ = a * b * b⁻¹ := by rw [hc]
      _ = a := by simp [mul_assoc]
  have heq : phi52 g4 g13 = g13 := SemidirectProduct.inl_injective hconj
  have hto := congrArg Multiplicative.toAdd heq
  have hact : phi52 g4 g13 = Multiplicative.ofAdd (5 : ZMod 13) := by
    change (phi52 g4) (Multiplicative.ofAdd (1 : ZMod 13)) =
      Multiplicative.ofAdd (5 : ZMod 13)
    rw [phi52_gen, aut13_apply]
    simp
  rw [hact] at hto
  simp at hto
  exact (by decide : (5 : ZMod 13) ≠ 1) hto

lemma dihedral_no_order_four_22 : ∀ x : D22, orderOf x ≠ 4 := by
  haveI : NeZero 22 := ⟨by norm_num⟩
  intro x hx
  cases x with
  | r i =>
      rw [DihedralGroup.orderOf_r] at hx
      have hgcd : Nat.gcd 22 i.val ∣ 22 := Nat.gcd_dvd_left _ _
      have hmul : (22 / Nat.gcd 22 i.val) * Nat.gcd 22 i.val = 22 :=
        Nat.div_mul_cancel hgcd
      rw [hx] at hmul
      have h4dvd : 4 ∣ 22 := ⟨Nat.gcd 22 i.val, hmul.symm⟩
      norm_num at h4dvd
  | sr i =>
      rw [DihedralGroup.orderOf_sr] at hx
      norm_num at hx

lemma dihedral_no_order_four_26 : ∀ x : D26, orderOf x ≠ 4 := by
  haveI : NeZero 26 := ⟨by norm_num⟩
  intro x hx
  cases x with
  | r i =>
      rw [DihedralGroup.orderOf_r] at hx
      have hgcd : Nat.gcd 26 i.val ∣ 26 := Nat.gcd_dvd_left _ _
      have hmul : (26 / Nat.gcd 26 i.val) * Nat.gcd 26 i.val = 26 :=
        Nat.div_mul_cancel hgcd
      rw [hx] at hmul
      have h4dvd : 4 ∣ 26 := ⟨Nat.gcd 26 i.val, hmul.symm⟩
      norm_num at h4dvd
  | sr i =>
      rw [DihedralGroup.orderOf_sr] at hx
      norm_num at hx

lemma quaternion11_has_order_four : ∃ x : Dic11, orderOf x = 4 := by
  haveI : NeZero 11 := ⟨by norm_num⟩
  exact ⟨QuaternionGroup.xa 0, QuaternionGroup.orderOf_xa 0⟩

lemma quaternion13_has_order_four : ∃ x : Dic13, orderOf x = 4 := by
  haveI : NeZero 13 := ⟨by norm_num⟩
  exact ⟨QuaternionGroup.xa 0, QuaternionGroup.orderOf_xa 0⟩

lemma F52_has_order_four : ∃ x : F52, orderOf x = 4 := by
  let g4 : C4 := Multiplicative.ofAdd (1 : ZMod 4)
  refine ⟨SemidirectProduct.inr g4, ?_⟩
  rw [orderOf_injective (SemidirectProduct.inr : C4 →* F52)
    SemidirectProduct.inr_injective g4, orderOf_ofAdd_one_zmod]

/-! ## Involutions and the two F52 involutions -/

lemma quaternion13_involutions :
    ∀ x : QuaternionGroup 13, x * x = 1 →
      x = 1 ∨ x = QuaternionGroup.a (13 : ZMod 26) := by
  haveI : NeZero 13 := ⟨by norm_num⟩
  decide

lemma F52_two_involutions :
    ∃ x y : F52, x * x = 1 ∧ y * y = 1 ∧
      x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y := by
  let g4 : C4 := Multiplicative.ofAdd (1 : ZMod 4)
  let t : C4 := g4 ^ 2
  let g13 : Cyc 13 := Multiplicative.ofAdd (1 : ZMod 13)
  have ht2 : t * t = 1 := by
    change (g4 ^ 2) * (g4 ^ 2) = 1
    rw [← pow_add, show 2 + 2 = 4 by norm_num, ofAdd_one_pow]
    decide
  have ht_ne_one : t ≠ 1 := by
    intro ht1
    have hdvd : orderOf g4 ∣ 2 := by
      apply orderOf_dvd_of_pow_eq_one
      change g4 ^ 2 = 1
      exact ht1
    rw [orderOf_ofAdd_one_zmod] at hdvd
    norm_num at hdvd
  have hgen_ord13 : orderOf g13 = 13 := orderOf_ofAdd_one_zmod 13
  have hg13_ne_one : g13 ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hgen_ord13
    norm_num at hgen_ord13
  have hphi_gen : phi52 g4 = aut13 := phi52_gen
  have ht_action : phi52 t g13 = g13⁻¹ := by
    change phi52 (g4 ^ 2) (Multiplicative.ofAdd (1 : ZMod 13)) =
      (Multiplicative.ofAdd (1 : ZMod 13))⁻¹
    rw [map_pow, hphi_gen, mulAut_factor_pow_apply, aut13_generator_toAdd]
    change Multiplicative.ofAdd ((5 : ZMod 13) ^ 2 * 1) =
      Multiplicative.ofAdd (-1)
    rw [zmod13_5_sq]
    simp
  let x : F52 := SemidirectProduct.inr t
  let y : F52 := ⟨g13, t⟩
  have hx2 : x * x = 1 := by
    apply SemidirectProduct.ext
    · simp [x, SemidirectProduct.mul_left]
    · simp [x, SemidirectProduct.mul_right, ht2]
  have hy2 : y * y = 1 := by
    apply SemidirectProduct.ext
    · change g13 * phi52 t g13 = 1
      rw [ht_action]
      exact mul_inv_cancel g13
    · change t * t = 1
      exact ht2
  have hx1 : x ≠ 1 := by
    intro hx1
    have hr := congrArg SemidirectProduct.right hx1
    change t = 1 at hr
    exact ht_ne_one hr
  have hy1 : y ≠ 1 := by
    intro hy1
    have hl := congrArg SemidirectProduct.left hy1
    change g13 = 1 at hl
    exact hg13_ne_one hl
  have hxy : x ≠ y := by
    intro hxy
    have hl := congrArg SemidirectProduct.left hxy
    change 1 = g13 at hl
    exact hg13_ne_one hl.symm
  exact ⟨x, y, hx2, hy2, hx1, hy1, hxy⟩

/-! ## Action classification helpers -/

lemma phiD_e1 (p : ℕ) : phiD p V4.e1 = 1 := by
  change homOutV4 (1 : MulAut (Cyc p)) (negAut p) (by simp) (negAut_sq p)
    (by simp) V4.e1 = 1
  exact homOutV4_e1 _ _ _ _ _

lemma phiD_e2 (p : ℕ) : phiD p V4.e2 = negAut p := by
  change homOutV4 (1 : MulAut (Cyc p)) (negAut p) (by simp) (negAut_sq p)
    (by simp) V4.e2 = negAut p
  exact homOutV4_e2 _ _ _ _ _

lemma phiD_11 (p : ℕ) : phiD p (V4.e1 * V4.e2) = negAut p := by
  change homOutV4 (1 : MulAut (Cyc p)) (negAut p) (by simp) (negAut_sq p)
    (by simp) (V4.e1 * V4.e2) = negAut p
  rw [homOutV4_11]
  simp

lemma c4Hom_eq_one_of_gen {p : ℕ} (φ : C4 →* MulAut (Cyc p))
    (h : φ (Multiplicative.ofAdd (1 : ZMod 4)) = 1) : φ = 1 := by
  apply monoidHom_ext_zmod (n := 4)
  simpa using h

lemma c4Hom_eq_psiInv_of_gen (p : ℕ) (φ : C4 →* MulAut (Cyc p))
    (h : φ (Multiplicative.ofAdd (1 : ZMod 4)) = negAut p) :
    φ = psiInv p := by
  apply monoidHom_ext_zmod (n := 4)
  simpa [psiInv, zmodPowHom_ofAdd_one'] using h

lemma c4Hom_eq_phi52_of_gen (φ : C4 →* MulAut (Cyc 13))
    (h : φ (Multiplicative.ofAdd (1 : ZMod 4)) = aut13) : φ = phi52 := by
  apply monoidHom_ext_zmod (n := 4)
  simpa [phi52_gen] using h

noncomputable def c4Aut13CubeIso (φ : C4 →* MulAut (Cyc 13))
    (h : φ (Multiplicative.ofAdd (1 : ZMod 4)) = aut13 ^ 3) :
    Cyc 13 ⋊[φ] C4 ≃* F52 := by
  have hhom : φ = phi52.comp (negAut 4).toMonoidHom := by
    apply monoidHom_ext_zmod (n := 4)
    rw [h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hgenneg : negAut 4 (Multiplicative.ofAdd (1 : ZMod 4)) =
        (Multiplicative.ofAdd (1 : ZMod 4)) ^ 3 := by
      rw [negAut_apply, ofAdd_one_pow]
      congr 1
    rw [hgenneg, map_pow, phi52_gen]
  have hcompat : ∀ g : C4, φ g = phi52 ((negAut 4) g) := by
    intro g
    exact DFunLike.congr_fun hhom g
  exact semidirectActCongrIso φ phi52 (negAut 4) hcompat

noncomputable def c4TrivialCyclicIso (p : ℕ) (hcop : Nat.Coprime p 4) :
    Cyc p ⋊[1] C4 ≃* Cyc (p * 4) :=
  (semidirectTrivialIso (φ := (1 : C4 →* MulAut (Cyc p)))
    (by intro a; rfl)).trans (cyclicProductIso p 4 hcop)

noncomputable def v4TrivialProductIso (p : ℕ) (hcop : Nat.Coprime p 2) :
    Cyc p ⋊[1] V4 ≃* Cyc (2 * p) × Cyc 2 :=
  (semidirectTrivialIso (φ := (1 : V4 →* MulAut (Cyc p)))
    (by intro a; rfl)).trans (productCyclicV4Iso p hcop)

noncomputable def v4ActionPhiDIso (p : ℕ) (φ : V4 →* MulAut (Cyc p))
    (h1 : φ V4.e1 = 1) (h2 : φ V4.e2 = negAut p) :
    Cyc p ⋊[φ] V4 ≃* Cyc p ⋊[phiD p] V4 := by
  have hφ : φ = phiD p := by
    apply monoidHom_ext_v4
    · rw [h1, phiD_e1]
    · rw [h2, phiD_e2]
  exact semidirectActionEqIso hφ

noncomputable def v4ActionSwapIso (p : ℕ) (φ : V4 →* MulAut (Cyc p))
    (h1 : φ V4.e1 = negAut p) (h2 : φ V4.e2 = 1) :
    Cyc p ⋊[φ] V4 ≃* Cyc p ⋊[phiD p] V4 := by
  let e : V4 ≃* V4 := v4AutOfBasis V4.e2 V4.e1 (by decide) (by decide) (by decide)
  have hhom : φ = (phiD p).comp e.toMonoidHom := by
    apply monoidHom_ext_v4
    · rw [h1]
      have he1 : e V4.e1 = V4.e2 := v4AutOfBasis_e1 _ _ _ _ _
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he1, phiD_e2]
    · rw [h2]
      have he2 : e V4.e2 = V4.e1 := v4AutOfBasis_e2 _ _ _ _ _
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he2, phiD_e1]
  have hcompat : ∀ g : V4, φ g = phiD p (e g) := by
    intro g
    exact DFunLike.congr_fun hhom g
  exact semidirectActCongrIso φ (phiD p) e hcompat

noncomputable def v4ActionBothNegIso (p : ℕ) (φ : V4 →* MulAut (Cyc p))
    (h1 : φ V4.e1 = negAut p) (h2 : φ V4.e2 = negAut p) :
    Cyc p ⋊[φ] V4 ≃* Cyc p ⋊[phiD p] V4 := by
  let e : V4 ≃* V4 :=
    v4AutOfBasis V4.e2 (V4.e1 * V4.e2) (by decide) (by decide) (by decide)
  have hhom : φ = (phiD p).comp e.toMonoidHom := by
    apply monoidHom_ext_v4
    · rw [h1]
      have he1 : e V4.e1 = V4.e2 := v4AutOfBasis_e1 _ _ _ _ _
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he1, phiD_e2]
    · rw [h2]
      have he2 : e V4.e2 = V4.e1 * V4.e2 := v4AutOfBasis_e2 _ _ _ _ _
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, he2, phiD_11]
  have hcompat : ∀ g : V4, φ g = phiD p (e g) := by
    intro g
    exact DFunLike.congr_fun hhom g
  exact semidirectActCongrIso φ (phiD p) e hcompat

/-! ## Classification from a normal prime subgroup and a complement -/

lemma decomposition_cases {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hcard : Nat.card G = 4 * p) :
    (∃ φ : C4 →* MulAut (Cyc p), Nonempty (G ≃* Cyc p ⋊[φ] C4)) ∨
    (∃ φ : V4 →* MulAut (Cyc p), Nonempty (G ≃* Cyc p ⋊[φ] V4)) := by
  classical
  obtain ⟨P, hPnorm, hPcard⟩ := exists_normal_prime_subgroup_of_card_four_mul hp hp5 hcard
  haveI : P.Normal := hPnorm
  obtain ⟨K, hcomp, hKcard⟩ := exists_complement_card_four (P := P) hp hp5 hcard hPcard
  let eP : P ≃* Cyc p := isoZmodOfCardPrime hp hPcard
  let eInternal : P ⋊[conjActionSubgroup P K] K ≃* G :=
    semidirectOfComplement P K hcomp
  rcases cardFour_cyclic_or_v4 K hKcard with h4 | hV
  · obtain ⟨e4⟩ := h4
    let eK : K ≃* C4 := e4.symm
    let φ : C4 →* MulAut (Cyc p) :=
      transportAction eP eK (conjActionSubgroup P K)
    let eT : P ⋊[conjActionSubgroup P K] K ≃* Cyc p ⋊[φ] C4 :=
      semidirectTransportIso eP eK (conjActionSubgroup P K)
    exact Or.inl ⟨φ, ⟨eInternal.symm.trans eT⟩⟩
  · obtain ⟨eV⟩ := hV
    let eK : K ≃* V4 := eV.symm
    let φ : V4 →* MulAut (Cyc p) :=
      transportAction eP eK (conjActionSubgroup P K)
    let eT : P ⋊[conjActionSubgroup P K] K ≃* Cyc p ⋊[φ] V4 :=
      semidirectTransportIso eP eK (conjActionSubgroup P K)
    exact Or.inr ⟨φ, ⟨eInternal.symm.trans eT⟩⟩

theorem classify44 (G : Type*) [Group G] (hcard : Nat.card G = 44) : Iso44 G := by
  classical
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  haveI : NeZero 11 := ⟨by norm_num⟩
  have hcard4p : Nat.card G = 4 * 11 := by simpa using hcard
  obtain hdec :=
    decomposition_cases (G := G) (p := 11) prime_11 (by norm_num) hcard4p
  rcases hdec with ⟨φ, ⟨eG⟩⟩ | ⟨φ, ⟨eG⟩⟩
  · have hgen4 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by
      rw [ofAdd_one_pow]
      decide
    have hpow : (φ (Multiplicative.ofAdd (1 : ZMod 4))) ^ 4 = 1 := by
      rw [← map_pow, hgen4, map_one]
    rcases mulAut_pow_four_cases11 _ hpow with h1 | hneg
    · have hφ : φ = 1 := c4Hom_eq_one_of_gen φ h1
      exact Or.inl ⟨eG.trans ((semidirectActionEqIso hφ).trans
        (c4TrivialCyclicIso 11 (by norm_num)))⟩
    · have hφ : φ = psiInv 11 := c4Hom_eq_psiInv_of_gen 11 φ hneg
      exact Or.inr (Or.inr (Or.inr ⟨eG.trans ((semidirectActionEqIso hφ).trans
        (quaternionSemidirectIso 11 (by norm_num) (by norm_num)))⟩))
  · have hsq1 : (φ V4.e1) ^ 2 = 1 := by
      have h := congrArg φ (V4.sq V4.e1)
      simpa [pow_two] using h
    have hsq2 : (φ V4.e2) ^ 2 = 1 := by
      have h := congrArg φ (V4.sq V4.e2)
      simpa [pow_two] using h
    rcases mulAut_sq_one_cases11 (φ V4.e1) hsq1 with h1 | h1 <;>
    rcases mulAut_sq_one_cases11 (φ V4.e2) hsq2 with h2 | h2
    · have hφ : φ = 1 := by
        apply monoidHom_ext_v4
        · exact h1
        · exact h2
      exact Or.inr (Or.inl ⟨eG.trans ((semidirectActionEqIso hφ).trans
        (v4TrivialProductIso 11 (by norm_num)))⟩)
    · have hφ : φ = phiD 11 := by
        apply monoidHom_ext_v4
        · simpa [phiD_e1] using h1
        · simpa [phiD_e2] using h2
      exact Or.inr (Or.inr (Or.inl ⟨eG.trans ((semidirectActionEqIso hφ).trans
        (dihedralSemidirectIso 11 (by norm_num) (by norm_num)))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨eG.trans ((v4ActionSwapIso 11 φ h1 h2).trans
        (dihedralSemidirectIso 11 (by norm_num) (by norm_num)))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨eG.trans ((v4ActionBothNegIso 11 φ h1 h2).trans
        (dihedralSemidirectIso 11 (by norm_num) (by norm_num)))⟩))

theorem classify52 (G : Type*) [Group G] (hcard : Nat.card G = 52) : Iso52 G := by
  classical
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  haveI : NeZero 13 := ⟨by norm_num⟩
  have hcard4p : Nat.card G = 4 * 13 := by simpa using hcard
  obtain hdec :=
    decomposition_cases (G := G) (p := 13) prime_13 (by norm_num) hcard4p
  rcases hdec with ⟨φ, ⟨eG⟩⟩ | ⟨φ, ⟨eG⟩⟩
  · have hgen4 : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 4 = 1 := by
      rw [ofAdd_one_pow]
      decide
    have hpow : (φ (Multiplicative.ofAdd (1 : ZMod 4))) ^ 4 = 1 := by
      rw [← map_pow, hgen4, map_one]
    rcases mulAut_pow_four_cases13 _ hpow with h1 | hneg | haut | hcube
    · have hφ : φ = 1 := c4Hom_eq_one_of_gen φ h1
      exact Or.inl ⟨eG.trans ((semidirectActionEqIso hφ).trans
        (c4TrivialCyclicIso 13 (by norm_num)))⟩
    · have hφ : φ = psiInv 13 := c4Hom_eq_psiInv_of_gen 13 φ hneg
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eG.trans ((semidirectActionEqIso hφ).trans
        (quaternionSemidirectIso 13 (by norm_num) (by norm_num)))⟩)))
    · have hφ : φ = phi52 := c4Hom_eq_phi52_of_gen φ haut
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eG.trans (semidirectActionEqIso hφ)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eG.trans (c4Aut13CubeIso φ hcube)⟩)))
  · have hsq1 : (φ V4.e1) ^ 2 = 1 := by
      have h := congrArg φ (V4.sq V4.e1)
      simpa [pow_two] using h
    have hsq2 : (φ V4.e2) ^ 2 = 1 := by
      have h := congrArg φ (V4.sq V4.e2)
      simpa [pow_two] using h
    rcases mulAut_sq_one_cases13 (φ V4.e1) hsq1 with h1 | h1 <;>
    rcases mulAut_sq_one_cases13 (φ V4.e2) hsq2 with h2 | h2
    · have hφ : φ = 1 := by
        apply monoidHom_ext_v4
        · exact h1
        · exact h2
      exact Or.inr (Or.inl ⟨eG.trans ((semidirectActionEqIso hφ).trans
        (v4TrivialProductIso 13 (by norm_num)))⟩)
    · have hφ : φ = phiD 13 := by
        apply monoidHom_ext_v4
        · simpa [phiD_e1] using h1
        · simpa [phiD_e2] using h2
      exact Or.inr (Or.inr (Or.inl ⟨eG.trans ((semidirectActionEqIso hφ).trans
        (dihedralSemidirectIso 13 (by norm_num) (by norm_num)))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨eG.trans ((v4ActionSwapIso 13 φ h1 h2).trans
        (dihedralSemidirectIso 13 (by norm_num) (by norm_num)))⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨eG.trans ((v4ActionBothNegIso 13 φ h1 h2).trans
        (dihedralSemidirectIso 13 (by norm_num) (by norm_num)))⟩))

/-! ## Pairwise non-isomorphism -/

lemma pairwiseNoniso44 : PairwiseNoniso44 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_mulEquiv_of_isCyclic (inferInstance : IsCyclic C44) not_isCyclic_C22xC2
  · exact not_mulEquiv_of_comm isMulCommutative_C44 not_comm_D22
  · exact not_mulEquiv_of_comm isMulCommutative_C44 not_comm_Dic11
  · exact not_mulEquiv_of_comm isMulCommutative_C22xC2 not_comm_D22
  · exact not_mulEquiv_of_comm isMulCommutative_C22xC2 not_comm_Dic11
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := quaternion11_has_order_four
    exact dihedral_no_order_four_22 (e.symm x)
      ((MulEquiv.orderOf_eq e.symm x).trans hx)

lemma pairwiseNoniso52 : PairwiseNoniso52 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_mulEquiv_of_isCyclic (inferInstance : IsCyclic C52) not_isCyclic_C26xC2
  · exact not_mulEquiv_of_comm isMulCommutative_C52 not_comm_D26
  · exact not_mulEquiv_of_comm isMulCommutative_C52 not_comm_Dic13
  · exact not_mulEquiv_of_comm isMulCommutative_C52 not_comm_F52
  · exact not_mulEquiv_of_comm isMulCommutative_C26xC2 not_comm_D26
  · exact not_mulEquiv_of_comm isMulCommutative_C26xC2 not_comm_Dic13
  · exact not_mulEquiv_of_comm isMulCommutative_C26xC2 not_comm_F52
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := quaternion13_has_order_four
    exact dihedral_no_order_four_26 (e.symm x)
      ((MulEquiv.orderOf_eq e.symm x).trans hx)
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := F52_has_order_four
    exact dihedral_no_order_four_26 (e.symm x)
      ((MulEquiv.orderOf_eq e.symm x).trans hx)
  · rintro ⟨e⟩
    obtain ⟨x, y, hx2, hy2, hx1, hy1, hxy⟩ := F52_two_involutions
    let x' : Dic13 := e.symm x
    let y' : Dic13 := e.symm y
    have hx'2 : x' * x' = 1 := by
      simpa [x'] using congrArg (fun z : F52 => e.symm z) hx2
    have hy'2 : y' * y' = 1 := by
      simpa [y'] using congrArg (fun z : F52 => e.symm z) hy2
    have hx'ne1 : x' ≠ 1 := by
      intro h0
      apply hx1
      calc x = e (e.symm x) := (e.apply_symm_apply x).symm
        _ = e 1 := by rw [show e.symm x = 1 from h0]
        _ = 1 := map_one e
    have hy'ne1 : y' ≠ 1 := by
      intro h0
      apply hy1
      calc y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e 1 := by rw [show e.symm y = 1 from h0]
        _ = 1 := map_one e
    have hx'eq : x' = QuaternionGroup.a (13 : ZMod 26) := by
      rcases quaternion13_involutions x' hx'2 with h0 | h0
      · exact absurd h0 hx'ne1
      · exact h0
    have hy'eq : y' = QuaternionGroup.a (13 : ZMod 26) := by
      rcases quaternion13_involutions y' hy'2 with h0 | h0
      · exact absurd h0 hy'ne1
      · exact h0
    have heq : x = y := by
      calc x = e (e.symm x) := (e.apply_symm_apply x).symm
        _ = e x' := rfl
        _ = e y' := by rw [hx'eq, hy'eq]
        _ = e (e.symm y) := rfl
        _ = y := e.apply_symm_apply y
    exact hxy heq

/-! ## Dihedral and dicyclic action predicates -/

noncomputable def dihedralVSubgroup (n m : ℕ) (hmn : n = 2 * m) :
    Subgroup (DihedralGroup n) where
  carrier := {x | x = 1 ∨ x = DihedralGroup.r (m : ZMod n) ∨
    x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr (m : ZMod n)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h2m : (m : ZMod n) + (m : ZMod n) = 0 := by
      rw [← Nat.cast_add, show m + m = n by omega, ZMod.natCast_self]
    have hnegm : -(m : ZMod n) = (m : ZMod n) := by
      let z : ZMod n := m
      have hzz : z + z = 0 := h2m
      calc -z = -z + 0 := (add_zero _).symm
        _ = -z + (z + z) := by rw [hzz]
        _ = (-z + z) + z := (add_assoc _ _ _).symm
        _ = 0 + z := by rw [neg_add_cancel]
        _ = z := zero_add z
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp [h2m, hnegm]
  inv_mem' := by
    have h2m : (m : ZMod n) + (m : ZMod n) = 0 := by
      rw [← Nat.cast_add, show m + m = n by omega, ZMod.natCast_self]
    have hnegm : -(m : ZMod n) = (m : ZMod n) := by
      let z : ZMod n := m
      have hzz : z + z = 0 := h2m
      calc -z = -z + 0 := (add_zero _).symm
        _ = -z + (z + z) := by rw [hzz]
        _ = (-z + z) + z := (add_assoc _ _ _).symm
        _ = 0 + z := by rw [neg_add_cancel]
        _ = z := zero_add z
    rintro x (rfl | rfl | rfl | rfl) <;> simp [hnegm]

lemma natCard_dihedralVSubgroup (n m : ℕ) (hmn : n = 2 * m)
    (hm : 0 < m) [NeZero n] :
    Nat.card (dihedralVSubgroup n m hmn) = 4 := by
  classical
  let V : Subgroup (DihedralGroup n) := dihedralVSubgroup n m hmn
  let v1 : DihedralGroup n := DihedralGroup.r (m : ZMod n)
  let v2 : DihedralGroup n := DihedralGroup.sr 0
  let v3 : DihedralGroup n := DihedralGroup.sr (m : ZMod n)
  have hm_lt : m < n := by omega
  have hm_ne_zero : (m : ZMod n) ≠ 0 := zmod_natCast_ne_zero_of_lt hm hm_lt
  have hv1_ne_one : v1 ≠ 1 := by
    intro h
    have h' : DihedralGroup.r (m : ZMod n) = DihedralGroup.r 0 := by simpa using h
    exact hm_ne_zero (DihedralGroup.r.inj h')
  have hv2_ne_one : v2 ≠ 1 := by
    intro h
    change DihedralGroup.sr (0 : ZMod n) = DihedralGroup.r 0 at h
    cases h
  have hv3_ne_one : v3 ≠ 1 := by
    intro h
    change DihedralGroup.sr (m : ZMod n) = DihedralGroup.r 0 at h
    cases h
  have hv2_ne_v1 : v2 ≠ v1 := by
    intro h
    change DihedralGroup.sr (0 : ZMod n) = DihedralGroup.r (m : ZMod n) at h
    cases h
  have hv3_ne_v1 : v3 ≠ v1 := by
    intro h
    change DihedralGroup.sr (m : ZMod n) = DihedralGroup.r (m : ZMod n) at h
    cases h
  have hv3_ne_v2 : v3 ≠ v2 := by
    intro h
    have h' : DihedralGroup.sr (m : ZMod n) = DihedralGroup.sr (0 : ZMod n) := h
    exact hm_ne_zero (DihedralGroup.sr.inj h')
  have h1not : (1 : DihedralGroup n) ∉ ({v1, v2, v3} : Finset (DihedralGroup n)) := by
    simp [hv1_ne_one.symm, hv2_ne_one.symm, hv3_ne_one.symm]
  have hv1not : v1 ∉ ({v2, v3} : Finset (DihedralGroup n)) := by
    simp [hv2_ne_v1.symm, hv3_ne_v1.symm]
  have hv2not : v2 ∉ ({v3} : Finset (DihedralGroup n)) := by
    simp [hv3_ne_v2.symm]
  have hcardF : ({1, v1, v2, v3} : Finset (DihedralGroup n)).card = 4 := by
    rw [Finset.card_insert_of_notMem h1not,
      Finset.card_insert_of_notMem hv1not,
      Finset.card_insert_of_notMem hv2not]
    simp
  have hto : ((V : Set (DihedralGroup n))).toFinset =
      ({1, v1, v2, v3} : Finset (DihedralGroup n)) := by
    ext x
    simp [Set.Finite.mem_toFinset, V, dihedralVSubgroup, v1, v2, v3]
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {x : DihedralGroup n // x ∈ (V : Set (DihedralGroup n))} = 4
  rw [← Set.toFinset_card (s := (V : Set (DihedralGroup n))), hto]
  exact hcardF

lemma dihedralAction_two_mul (m : ℕ) (hm : 2 < m) : DihedralAction (2 * m) := by
  haveI : NeZero (2 * m) := ⟨by omega⟩
  let n := 2 * m
  let V : Subgroup (DihedralGroup n) := dihedralVSubgroup n m rfl
  let v1 : DihedralGroup n := DihedralGroup.r (m : ZMod n)
  let v2 : DihedralGroup n := DihedralGroup.sr 0
  let v3 : DihedralGroup n := DihedralGroup.sr (m : ZMod n)
  have hVcard : Nat.card V = 4 :=
    natCard_dihedralVSubgroup n m rfl (by omega)
  have hmem : ∀ x : DihedralGroup n, x ∈ V ↔ x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3 := by
    intro x
    rfl
  have hval2 : (2 : ZMod n).val = 2 := by
    change ZMod.val ((2 : ℕ) : ZMod n) = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega
  have hord_a : orderOf (DihedralGroup.r (2 : ZMod n)) = n / 2 := by
    rw [DihedralGroup.orderOf_r, hval2]
    have hg : Nat.gcd n 2 = 2 := Nat.gcd_eq_right ⟨m, by dsimp [n]⟩
    rw [hg]
  have hvalm : (m : ZMod n).val = m := by
    change ZMod.val ((m : ℕ) : ZMod n) = m
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hord_v1 : orderOf v1 = 2 := by
    change orderOf (DihedralGroup.r (m : ZMod n)) = 2
    rw [DihedralGroup.orderOf_r, hvalm]
    have hg : Nat.gcd n m = m := Nat.gcd_eq_right ⟨2, by dsimp [n]; ring⟩
    rw [hg]
    dsimp [n]
    exact Nat.mul_div_cancel 2 (by omega : 0 < m)
  have hord_v2 : orderOf v2 = 2 := by
    change orderOf (DihedralGroup.sr (0 : ZMod n)) = 2
    exact DihedralGroup.orderOf_sr 0
  have hord_v3 : orderOf v3 = 2 := by
    change orderOf (DihedralGroup.sr (m : ZMod n)) = 2
    exact DihedralGroup.orderOf_sr _
  have hv2_ne_one : v2 ≠ 1 := by
    intro h
    change DihedralGroup.sr (0 : ZMod n) = DihedralGroup.r 0 at h
    cases h
  have hv2_ne_v1 : v2 ≠ v1 := by
    intro h
    change DihedralGroup.sr (0 : ZMod n) = DihedralGroup.r (m : ZMod n) at h
    cases h
  have hv3_ne_one : v3 ≠ 1 := by
    intro h
    change DihedralGroup.sr (m : ZMod n) = DihedralGroup.r 0 at h
    cases h
  have hv3_ne_v1 : v3 ≠ v1 := by
    intro h
    change DihedralGroup.sr (m : ZMod n) = DihedralGroup.r (m : ZMod n) at h
    cases h
  have hneq_neg2 : (-2 : ZMod n) ≠ 2 := by
    intro h
    have hzero : (4 : ZMod n) = 0 := by
      calc (4 : ZMod n) = 2 + 2 := by norm_num
        _ = 0 := by
          have hsum := congrArg (fun x : ZMod n => x + 2) h
          simpa using hsum.symm
    have hdiv : n ∣ 4 := (ZMod.natCast_eq_zero_iff 4 n).mp hzero
    have hle : n ≤ 4 := Nat.le_of_dvd (by norm_num) hdiv
    omega
  have hfix : ∀ x ∈ V, x * DihedralGroup.r 2 * x⁻¹ = DihedralGroup.r 2 ↔
      x = 1 ∨ x = v1 := by
    intro x hx
    rcases (hmem x).mp hx with rfl | rfl | rfl | rfl
    · simp
    · constructor
      · intro _; exact Or.inr rfl
      · intro _
        change DihedralGroup.r (m : ZMod n) * DihedralGroup.r 2 *
          (DihedralGroup.r (m : ZMod n))⁻¹ = DihedralGroup.r 2
        rw [dihedral_r_conj_r]
    · constructor
      · intro h
        exfalso
        have hcast : DihedralGroup.r (-2 : ZMod n) = DihedralGroup.r 2 := by
          simpa [v2] using h
        exact hneq_neg2 (DihedralGroup.r.inj hcast)
      · intro h; exact absurd h (by simp [hv2_ne_one, hv2_ne_v1])
    · constructor
      · intro h
        exfalso
        have hcast : DihedralGroup.r (-2 : ZMod n) = DihedralGroup.r 2 := by
          simpa [v3] using h
        exact hneq_neg2 (DihedralGroup.r.inj hcast)
      · intro h
        exfalso
        rcases h with h1 | h1
        · exact hv3_ne_one h1
        · exact hv3_ne_v1 h1
  have hv2_inv : v2 * DihedralGroup.r 2 * v2⁻¹ = (DihedralGroup.r 2)⁻¹ := by
    change DihedralGroup.sr (0 : ZMod n) * DihedralGroup.r 2 *
      (DihedralGroup.sr (0 : ZMod n))⁻¹ = (DihedralGroup.r 2)⁻¹
    rw [dihedral_sr_conj_r, DihedralGroup.inv_r]
  have hv3_inv : v3 * DihedralGroup.r 2 * v3⁻¹ = (DihedralGroup.r 2)⁻¹ := by
    change DihedralGroup.sr (m : ZMod n) * DihedralGroup.r 2 *
      (DihedralGroup.sr (m : ZMod n))⁻¹ = (DihedralGroup.r 2)⁻¹
    rw [dihedral_sr_conj_r, DihedralGroup.inv_r]
  have hhalf : n / 2 = m := by
    dsimp [n]
    exact Nat.mul_div_cancel_left m (by norm_num : (0:ℕ) < 2)
  unfold DihedralAction
  dsimp only
  have hhalf' : 2 * m / 2 = m := by omega
  simp only [hhalf']
  have hord_a' : orderOf (DihedralGroup.r (2 : ZMod (2 * m))) = m := by
    simpa [n, hhalf'] using hord_a
  exact ⟨V, hVcard, hmem, hord_a', hord_v1, hord_v2, hord_v3, hfix,
    hv2_inv, hv3_inv⟩

lemma quaternion_orderOf_a2 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    orderOf (QuaternionGroup.a (2 : ZMod (2 * n)) : QuaternionGroup n) = n := by
  have hval2 : (2 : ZMod (2 * n)).val = 2 := by
    change ZMod.val ((2 : ℕ) : ZMod (2 * n)) = 2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    omega
  rw [QuaternionGroup.orderOf_a, hval2]
  have hg : Nat.gcd (2 * n) 2 = 2 := Nat.gcd_eq_right ⟨n, by ring⟩
  rw [hg]
  exact Nat.mul_div_cancel_left n (by norm_num : (0:ℕ) < 2)

lemma quaternion_xa0_conj_a2_inv (n : ℕ) :
    (QuaternionGroup.xa 0 : QuaternionGroup n) * QuaternionGroup.a 2 *
      (QuaternionGroup.xa 0)⁻¹ = (QuaternionGroup.a 2 : QuaternionGroup n)⁻¹ := by
  rw [quaternion_inv_a]
  exact quaternion_xa0_conj_a2 n

lemma quaternion_xa0_sq_conj_a2 (n : ℕ) :
    (QuaternionGroup.xa 0 : QuaternionGroup n) ^ 2 * QuaternionGroup.a 2 *
      ((QuaternionGroup.xa 0 : QuaternionGroup n) ^ 2)⁻¹ = QuaternionGroup.a 2 := by
  have h1 := quaternion_xa0_conj_a2_inv n
  calc (QuaternionGroup.xa 0 : QuaternionGroup n) ^ 2 * QuaternionGroup.a 2 *
        ((QuaternionGroup.xa 0 : QuaternionGroup n) ^ 2)⁻¹
      = (QuaternionGroup.xa 0 * QuaternionGroup.xa 0) * QuaternionGroup.a 2 *
          ((QuaternionGroup.xa 0)⁻¹ * (QuaternionGroup.xa 0)⁻¹) := by
          rw [pow_two, mul_inv_rev]
    _ = (QuaternionGroup.xa 0) * ((QuaternionGroup.xa 0) * QuaternionGroup.a 2 *
          (QuaternionGroup.xa 0)⁻¹) * (QuaternionGroup.xa 0)⁻¹ := by
          simp only [mul_assoc]
    _ = (QuaternionGroup.xa 0) * (QuaternionGroup.a 2)⁻¹ * (QuaternionGroup.xa 0)⁻¹ := by
          rw [h1]
    _ = ((QuaternionGroup.xa 0) * QuaternionGroup.a 2 * (QuaternionGroup.xa 0)⁻¹)⁻¹ := by
          simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = ((QuaternionGroup.a 2)⁻¹)⁻¹ := by rw [h1]
    _ = QuaternionGroup.a 2 := inv_inv _

lemma dicyclicAction_of (p : ℕ) [NeZero p] (hp : 2 ≤ p) : DicyclicAction p := by
  have hord_a := quaternion_orderOf_a2 p hp
  have hord_b : orderOf (QuaternionGroup.xa 0 : QuaternionGroup p) = 4 :=
    QuaternionGroup.orderOf_xa 0
  have hconj := quaternion_xa0_conj_a2_inv p
  have hsq := quaternion_xa0_sq_conj_a2 p
  unfold DicyclicAction
  dsimp only
  exact ⟨hord_a, hord_b, hconj, hsq⟩

lemma F52Action_proof : F52Action := by
  let g4 : C4 := Multiplicative.ofAdd (1 : ZMod 4)
  let g13 : Cyc 13 := Multiplicative.ofAdd (1 : ZMod 13)
  let a : F52 := SemidirectProduct.inl g13
  let b : F52 := SemidirectProduct.inr g4
  have ha_ord : orderOf a = 13 := by
    change orderOf (SemidirectProduct.inl g13 : F52) = 13
    rw [orderOf_injective (SemidirectProduct.inl : Cyc 13 →* F52)
      SemidirectProduct.inl_injective g13]
    exact orderOf_ofAdd_one_zmod 13
  have hb_ord : orderOf b = 4 := by
    change orderOf (SemidirectProduct.inr g4 : F52) = 4
    rw [orderOf_injective (SemidirectProduct.inr : C4 →* F52)
      SemidirectProduct.inr_injective g4]
    exact orderOf_ofAdd_one_zmod 4
  have hconj : b * a * b⁻¹ = a ^ 5 := by
    change (SemidirectProduct.inr g4 : F52) * (SemidirectProduct.inl g13 : F52) *
      (SemidirectProduct.inr g4 : F52)⁻¹ = (SemidirectProduct.inl g13 : F52) ^ 5
    have h1 : (SemidirectProduct.inl (φ := phi52) (phi52 g4 g13) : F52) =
        (SemidirectProduct.inr (φ := phi52) g4 : F52) *
          (SemidirectProduct.inl (φ := phi52) g13 : F52) *
          (SemidirectProduct.inr (φ := phi52) g4 : F52)⁻¹ := by
      simpa using SemidirectProduct.inl_aut (φ := phi52) g4 g13
    rw [← h1, ← map_pow]
    congr 1
  have hconj_inv : b⁻¹ * a * b = a ^ 8 := by
    change (SemidirectProduct.inr g4 : F52)⁻¹ * (SemidirectProduct.inl g13 : F52) *
      (SemidirectProduct.inr g4 : F52) = (SemidirectProduct.inl g13 : F52) ^ 8
    have h1 : (SemidirectProduct.inl (φ := phi52) ((phi52 g4)⁻¹ g13) : F52) =
        (SemidirectProduct.inr (φ := phi52) g4 : F52)⁻¹ *
          (SemidirectProduct.inl (φ := phi52) g13 : F52) *
          (SemidirectProduct.inr (φ := phi52) g4 : F52) := by
      simpa using SemidirectProduct.inl_aut_inv (φ := phi52) g4 g13
    rw [← h1, ← map_pow]
    congr 1
  unfold F52Action
  dsimp only
  exact ⟨ha_ord, hb_ord, hconj, hconj_inv⟩

theorem main :
    -- arithmetic and primes
    44 = 4 * 11 ∧ 52 = 4 * 13 ∧
    Nat.Prime 11 ∧ Nat.Prime 13 ∧ 5 ≤ 11 ∧ 5 ≤ 13 ∧
    11 % 4 = 3 ∧ 13 % 4 = 1 ∧
    -- modular arithmetic
    (∀ t : ZMod 11, t ^ 4 = 1 ↔ t = 1 ∨ t = 10) ∧
    (∀ u : (ZMod 11)ˣ, orderOf u ≠ 4) ∧
    IsCyclic (ZMod 11)ˣ ∧ Nat.card (ZMod 11)ˣ = 10 ∧ Nat.gcd 4 10 = 2 ∧
    (∀ u : (ZMod 13)ˣ, orderOf u = 4 ↔ (u : ZMod 13) = 5 ∨ (u : ZMod 13) = 8) ∧
    (5 : ZMod 13) ^ 2 = -1 ∧ (8 : ZMod 13) = -5 ∧
    -- orders of the named groups
    Nat.card C44 = 44 ∧ Nat.card C22xC2 = 44 ∧
    Nat.card D22 = 44 ∧ Nat.card Dic11 = 44 ∧
    Nat.card C52 = 52 ∧ Nat.card C26xC2 = 52 ∧
    Nat.card D26 = 52 ∧ Nat.card Dic13 = 52 ∧ Nat.card F52 = 52 ∧
    -- abelian / non-abelian
    IsMulCommutative C44 ∧ IsMulCommutative C22xC2 ∧
    ¬ IsMulCommutative D22 ∧ ¬ IsMulCommutative Dic11 ∧
    IsMulCommutative C52 ∧ IsMulCommutative C26xC2 ∧
    ¬ IsMulCommutative D26 ∧ ¬ IsMulCommutative Dic13 ∧
    ¬ IsMulCommutative F52 ∧
    -- classification of all groups of order 44 and 52
    (∀ (G : Type u) [Group G], Nat.card G = 44 → Iso44 G) ∧
    PairwiseNoniso44 ∧
    (∀ (G : Type v) [Group G], Nat.card G = 52 → Iso52 G) ∧
    PairwiseNoniso52 ∧
    -- actions in the non-abelian groups
    DihedralAction 22 ∧ DihedralAction 26 ∧
    DicyclicAction 11 ∧ DicyclicAction 13 ∧
    F52Action := by
  refine ⟨by norm_num, by norm_num, prime_11, prime_13, by norm_num, by norm_num,
    by norm_num, by norm_num, zmod11_root_four, units11_order_ne_four,
    units11_cyclic, units11_card, units11_gcd, zmod13_unit_order_four,
    zmod13_5_sq, zmod13_8_eq, natCard_C44, natCard_C22xC2, natCard_D22,
    natCard_Dic11, natCard_C52, natCard_C26xC2, natCard_D26, natCard_Dic13,
    natCard_F52, isMulCommutative_C44, isMulCommutative_C22xC2,
    not_comm_D22, not_comm_Dic11, isMulCommutative_C52,
    isMulCommutative_C26xC2, not_comm_D26, not_comm_Dic13, not_comm_F52,
    ?_, pairwiseNoniso44, ?_, pairwiseNoniso52,
    ?_, ?_, ?_, ?_, F52Action_proof⟩
  · intro G _ hcard
    exact classify44 G hcard
  · intro G _ hcard
    exact classify52 G hcard
  · exact dihedralAction_two_mul 11 (by norm_num)
  · exact dihedralAction_two_mul 13 (by norm_num)
  · haveI : NeZero 11 := ⟨by norm_num⟩
    exact dicyclicAction_of 11 (by norm_num)
  · haveI : NeZero 13 := ⟨by norm_num⟩
    exact dicyclicAction_of 13 (by norm_num)

end Arche.Lessons.EasyPieces.OrdersFortyFourFiftyTwo
