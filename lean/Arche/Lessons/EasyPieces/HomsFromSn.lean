import Mathlib

/-! Certificate of `x.grp.permutations.sign.16.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.HomsFromSn

lemma intUnits_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by
  intro h
  have h' : ((-1 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) := congrArg Units.val h
  norm_num at h'

def signHomOfSq {A : Type*} [Monoid A] (a : A) (ha : a ^ 2 = 1) : ℤˣ →* A where
  toFun u := if u = 1 then 1 else a
  map_one' := by simp
  map_mul' := by
    intro u v
    have haa : a * a = 1 := by simpa [pow_two] using ha
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [intUnits_neg_one_ne_one, haa]

noncomputable def signHomOfSqPerm {n : ℕ} {A : Type*} [Monoid A]
    (a : A) (ha : a ^ 2 = 1) : Equiv.Perm (Fin n) →* A :=
  (signHomOfSq a ha).comp (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ)

lemma signHomOfSqPerm_isSwap {n : ℕ} {A : Type*} [Monoid A]
    {a : A} {ha : a ^ 2 = 1} {f : Equiv.Perm (Fin n)} (hf : f.IsSwap) :
    signHomOfSqPerm a ha f = a := by
  rcases hf with ⟨x, y, hxy, rfl⟩
  simp [signHomOfSqPerm, signHomOfSq, Equiv.Perm.sign_swap hxy,
    intUnits_neg_one_ne_one]

lemma isSwap_pow_two {α : Type*} [DecidableEq α] {f : Equiv.Perm α}
    (hf : f.IsSwap) : f ^ 2 = 1 := by
  rcases hf with ⟨x, y, hxy, rfl⟩
  rw [pow_two, Equiv.swap_mul_self]

def swap01 (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩

lemma swap01_ne (n : ℕ) (hn : 2 ≤ n) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
  intro h
  have h' := congrArg Fin.val h
  simp at h'

lemma swap01_isSwap (n : ℕ) (hn : 2 ≤ n) : (swap01 n hn).IsSwap :=
  ⟨_, _, swap01_ne n hn, rfl⟩

lemma swap01_pow_two (n : ℕ) (hn : 2 ≤ n) : (swap01 n hn) ^ 2 = 1 :=
  isSwap_pow_two (swap01_isSwap n hn)

noncomputable def homEquivSqOne {A : Type*} [CommGroup A] (n : ℕ) (hn : 2 ≤ n) :
    MonoidHom (Equiv.Perm (Fin n)) A ≃ {a : A // a ^ 2 = 1} where
  toFun φ := ⟨φ (swap01 n hn), by
    rw [← map_pow, swap01_pow_two, map_one]⟩
  invFun a := signHomOfSqPerm a.1 a.2
  left_inv φ := by
    apply MonoidHom.ext
    intro σ
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · simp [signHomOfSqPerm, signHomOfSq]
    · intro f x y hxy ih
      have hφ : φ (Equiv.swap x y) = φ (swap01 n hn) := by
        have hc : IsConj (Equiv.swap x y) (swap01 n hn) :=
          Equiv.Perm.isConj_swap hxy (swap01_ne n hn)
        have hm := φ.map_isConj hc
        rwa [isConj_iff_eq] at hm
      have hsign : signHomOfSqPerm (φ (swap01 n hn))
          (by rw [← map_pow, swap01_pow_two, map_one]) (Equiv.swap x y)
          = φ (swap01 n hn) :=
        signHomOfSqPerm_isSwap (a := φ (swap01 n hn))
          (ha := by rw [← map_pow, swap01_pow_two, map_one])
          ⟨x, y, hxy, rfl⟩
      rw [map_mul, map_mul, ih, hsign, hφ]
  right_inv a := by
    apply Subtype.ext
    exact signHomOfSqPerm_isSwap (swap01_isSwap n hn)

theorem natCard_hom_eq_sqOne {A : Type*} [CommGroup A] (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (MonoidHom (Equiv.Perm (Fin n)) A) =
      Nat.card {a : A // a ^ 2 = 1} :=
  Nat.card_congr (homEquivSqOne n hn)

lemma isMulCommutative_multiplicative_zmod (m : ℕ) :
    IsMulCommutative (Multiplicative (ZMod m)) := by
  infer_instance

lemma isMulCommutative_prod_zmod2 :
    IsMulCommutative (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  infer_instance

lemma q8_a2_ne_one : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 := by
  intro h
  have h2 : QuaternionGroup.a (2 : ZMod (2 * 2)) =
      QuaternionGroup.a (0 : ZMod (2 * 2)) := by
    rw [QuaternionGroup.one_def] at h
    exact h
  injection h2 with hz
  exact (by decide : (2 : ZMod (2 * 2)) ≠ 0) hz

lemma q8_sq_one_iff (q : QuaternionGroup 2) :
    q ^ 2 = 1 ↔ q = 1 ∨ q = QuaternionGroup.a 2 := by
  rcases q with i | i <;> fin_cases i <;> decide

lemma q8_a2_sq_one : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 :=
  (q8_sq_one_iff (QuaternionGroup.a 2)).mpr (Or.inr rfl)

lemma q8_comm_of_sq_one (q : QuaternionGroup 2) (hq : q ^ 2 = 1)
    (r : QuaternionGroup 2) : q * r = r * q := by
  rcases (q8_sq_one_iff q).mp hq with rfl | rfl
  · simp
  · rcases r with i | i
    · rw [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a, add_comm]
    · rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, sub_eq_add_neg]
      have hneg2 : (-(2 : ZMod (2 * 2))) = 2 := by decide
      rw [hneg2]

lemma q8_eq_of_isConj_of_sq_one {a b : QuaternionGroup 2} (ha : a ^ 2 = 1)
    (h : IsConj a b) : a = b := by
  rw [isConj_iff] at h
  rcases h with ⟨c, hc⟩
  have hca : c * a * c⁻¹ = a := by
    rw [← q8_comm_of_sq_one a ha c]
    simp
  rwa [hca] at hc

lemma q8_not_isMulCommutative : ¬ IsMulCommutative (QuaternionGroup 2) := by
  intro h
  have hc := h.is_comm.comm (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
  have hx : QuaternionGroup.xa (-1 : ZMod (2 * 2)) =
      QuaternionGroup.xa (1 : ZMod (2 * 2)) := by
    simpa using hc
  exact (by decide : QuaternionGroup.xa (-1 : ZMod (2 * 2)) ≠
      QuaternionGroup.xa (1 : ZMod (2 * 2))) hx

lemma swap_hom_sq_one {n : ℕ}
    (φ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2))
    {τ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap) : φ τ ^ 2 = 1 := by
  rw [← map_pow, isSwap_pow_two hτ, map_one]

lemma isSwap_isConj {α : Type*} [DecidableEq α] {τ ρ : Equiv.Perm α}
    (hτ : τ.IsSwap) (hρ : ρ.IsSwap) : IsConj τ ρ := by
  rcases hτ with ⟨x, y, hxy, rfl⟩
  rcases hρ with ⟨a, b, hab, rfl⟩
  exact Equiv.Perm.isConj_swap hxy hab

noncomputable def homEquivSqOneQ8 (n : ℕ) (hn : 2 ≤ n) :
    MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2) ≃
      {a : QuaternionGroup 2 // a ^ 2 = 1} where
  toFun φ := ⟨φ (swap01 n hn), by
    rw [← map_pow, swap01_pow_two, map_one]⟩
  invFun a := signHomOfSqPerm a.1 a.2
  left_inv φ := by
    apply MonoidHom.ext
    intro σ
    refine Equiv.Perm.swap_induction_on σ ?_ ?_
    · simp [signHomOfSqPerm, signHomOfSq]
    · intro f x y hxy ih
      have hτsqφ : (φ (Equiv.swap x y)) ^ 2 = 1 :=
        swap_hom_sq_one φ ⟨x, y, hxy, rfl⟩
      have hφ : φ (Equiv.swap x y) = φ (swap01 n hn) := by
        have hc : IsConj (Equiv.swap x y) (swap01 n hn) :=
          Equiv.Perm.isConj_swap hxy (swap01_ne n hn)
        exact q8_eq_of_isConj_of_sq_one hτsqφ (φ.map_isConj hc)
      have hsign : signHomOfSqPerm (φ (swap01 n hn))
          (by rw [← map_pow, swap01_pow_two, map_one])
          (Equiv.swap x y) = φ (swap01 n hn) :=
        signHomOfSqPerm_isSwap (a := φ (swap01 n hn))
          (ha := by rw [← map_pow, swap01_pow_two, map_one])
          ⟨x, y, hxy, rfl⟩
      rw [map_mul, map_mul, ih, hsign, hφ]
  right_inv a := by
    apply Subtype.ext
    exact signHomOfSqPerm_isSwap (swap01_isSwap n hn)

theorem natCard_hom_q8 (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2)) =
      Nat.card {a : QuaternionGroup 2 // a ^ 2 = 1} :=
  Nat.card_congr (homEquivSqOneQ8 n hn)

lemma natCard_q8_sq_one :
    Nat.card {q : QuaternionGroup 2 // q ^ 2 = 1} = 2 := by
  let e : {q : QuaternionGroup 2 // q ^ 2 = 1} ≃ Fin 2 :=
  { toFun := fun q => if q.1 = 1 then 0 else 1
    invFun := fun i =>
      if i = 0 then ⟨1, by simp⟩
      else ⟨QuaternionGroup.a 2, q8_a2_sq_one⟩
    left_inv := by
      intro q
      have hq := (q8_sq_one_iff q.1).mp q.2
      rcases hq with hq1 | hqa
      · apply Subtype.ext
        simp [hq1]
      · apply Subtype.ext
        simp [hqa, q8_a2_ne_one]
    right_inv := by
      intro i
      fin_cases i
      · simp
      · simp [q8_a2_ne_one] }
  rw [Nat.card_congr e, Nat.card_fin]

lemma q8_hom_eq_of_swaps {n : ℕ}
    (φ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2))
    {τ ρ : Equiv.Perm (Fin n)} (hτ : τ.IsSwap) (hρ : ρ.IsSwap) :
    φ τ = φ ρ := by
  have hτsq := swap_hom_sq_one φ hτ
  have hc := φ.map_isConj (isSwap_isConj hτ hρ)
  exact q8_eq_of_isConj_of_sq_one hτsq hc

lemma q8_hom_exists_value_on_swaps {n : ℕ} (hn : 2 ≤ n)
    (φ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2)) :
    ∃ z : QuaternionGroup 2, (z = 1 ∨ z = QuaternionGroup.a 2) ∧
      ∀ τ : Equiv.Perm (Fin n), τ.IsSwap → φ τ = z := by
  refine ⟨φ (swap01 n hn), ?_, ?_⟩
  · exact (q8_sq_one_iff _).mp (swap_hom_sq_one φ (swap01_isSwap n hn))
  · intro τ hτ
    exact q8_hom_eq_of_swaps φ hτ (swap01_isSwap n hn)

lemma q8_hom_ext {n : ℕ} (hn : 2 ≤ n)
    (φ ψ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2))
    (h : ∀ τ : Equiv.Perm (Fin n), τ.IsSwap → φ τ = ψ τ) : φ = ψ := by
  have hval : homEquivSqOneQ8 n hn φ = homEquivSqOneQ8 n hn ψ := by
    apply Subtype.ext
    exact h (swap01 n hn) (swap01_isSwap n hn)
  exact (homEquivSqOneQ8 n hn).injective hval

lemma q8_two_homs {n : ℕ} (hn : 2 ≤ n) :
    ∃ φ₁ φ₂ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2),
      φ₁ ≠ φ₂ ∧
      (∀ σ : Equiv.Perm (Fin n), φ₁ σ = 1) ∧
      (∀ σ : Equiv.Perm (Fin n),
        φ₂ σ = if Equiv.Perm.sign σ = 1 then 1 else QuaternionGroup.a 2) := by
  let φ₁ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2) :=
    signHomOfSqPerm (1 : QuaternionGroup 2) (by simp)
  let φ₂ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2) :=
    signHomOfSqPerm (QuaternionGroup.a 2) q8_a2_sq_one
  refine ⟨φ₁, φ₂, ?_, ?_, ?_⟩
  · intro h
    have hswap := congrArg (fun f => f (swap01 n hn)) h
    have h1 : φ₁ (swap01 n hn) = 1 :=
      signHomOfSqPerm_isSwap (a := (1 : QuaternionGroup 2)) (ha := by simp)
        (swap01_isSwap n hn)
    have h2 : φ₂ (swap01 n hn) = QuaternionGroup.a 2 :=
      signHomOfSqPerm_isSwap (a := QuaternionGroup.a 2) (ha := q8_a2_sq_one)
        (swap01_isSwap n hn)
    rw [h1, h2] at hswap
    exact q8_a2_ne_one hswap.symm
  · intro σ
    simp [φ₁, signHomOfSqPerm, signHomOfSq]
  · intro σ
    simp [φ₂, signHomOfSqPerm, signHomOfSq]

lemma mul_zmod_two_sq_one (x : Multiplicative (ZMod 2)) : x * x = 1 := by
  apply Multiplicative.ext
  rw [toAdd_mul, toAdd_one]
  exact (eq_neg_iff_add_eq_zero.mp (ZMod.neg_eq_self_mod_two x.toAdd).symm)

lemma mul_zmod_two_pow_two (x : Multiplicative (ZMod 2)) : x ^ 2 = 1 :=
  (pow_two x).trans (mul_zmod_two_sq_one x)

lemma prod_zmod2_sq_one
    (a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : a ^ 2 = 1 := by
  rcases a with ⟨x, y⟩
  simp [pow_two, mul_zmod_two_sq_one x, mul_zmod_two_sq_one y]

lemma natCard_multiplicative_zmod (m : ℕ) [NeZero m] :
    Nat.card (Multiplicative (ZMod m)) = m := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

lemma natCard_sqOne_prod_zmod2 :
    Nat.card {a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // a ^ 2 = 1} = 4 := by
  let e : {a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // a ^ 2 = 1} ≃
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  { toFun := Subtype.val
    invFun := fun a => ⟨a, prod_zmod2_sq_one a⟩
    left_inv := by intro a; rfl
    right_inv := by intro a; rfl }
  rw [Nat.card_congr e, Nat.card_prod]
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 :=
    natCard_multiplicative_zmod 2
  rw [h2]

noncomputable def sqOneMulEquivZMod (m : ℕ) :
    {a : Multiplicative (ZMod m) // a ^ 2 = 1} ≃ {x : ZMod m // x + x = 0} where
  toFun a := ⟨a.1.toAdd, by
    have h := congrArg Multiplicative.toAdd a.2
    simpa [pow_two, toAdd_mul, toAdd_one] using h⟩
  invFun x := ⟨Multiplicative.ofAdd x.1, by
    apply Multiplicative.ext
    simpa [pow_two, toAdd_mul, toAdd_one] using x.2⟩
  left_inv a := by
    apply Subtype.ext
    apply Multiplicative.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

lemma natCard_sqOne_multiplicative_zmod (m : ℕ) :
    Nat.card {a : Multiplicative (ZMod m) // a ^ 2 = 1} =
      Nat.card {x : ZMod m // x + x = 0} :=
  Nat.card_congr (sqOneMulEquivZMod m)

lemma zmod_add_self_eq_zero_even_iff {m : ℕ} (hm1 : 1 ≤ m) (hm : Even m)
    (x : ZMod m) : x + x = 0 ↔ x = 0 ∨ x = (m / 2 : ℕ) := by
  haveI : NeZero m := ⟨by omega⟩
  rcases hm with ⟨k, rfl⟩
  have hkpos : 0 < k := by omega
  have hhalf : (k + k) / 2 = k := by omega
  have hneg : x = -x ↔ x = 0 ∨ 2 * x.val = k + k := by
    rw [eq_comm, ZMod.neg_eq_self_iff]
  rw [← eq_neg_iff_add_eq_zero, hneg, hhalf]
  constructor
  · rintro (h0 | h2)
    · exact Or.inl h0
    · right
      have hval : x.val = k := by omega
      rw [← ZMod.natCast_zmod_val x, hval]
  · rintro (rfl | hx)
    · left
      simp
    · right
      rw [hx]
      have hklt : k < k + k := by omega
      rw [ZMod.val_cast_of_lt hklt]
      omega

lemma zmod_add_self_eq_zero_odd_iff {m : ℕ} (hm : Odd m) (x : ZMod m) :
    x + x = 0 ↔ x = 0 :=
  ZMod.add_self_eq_zero_iff_eq_zero (a := x) hm

lemma natCard_zmod_two_torsion_even {m : ℕ} (hm1 : 1 ≤ m) (hm : Even m) :
    Nat.card {x : ZMod m // x + x = 0} = 2 := by
  haveI : NeZero m := ⟨by omega⟩
  rcases hm with ⟨k, rfl⟩
  have hkpos : 0 < k := by omega
  have hhalfz : (k : ZMod (k + k)) ≠ 0 := by
    intro h
    have hdvd : (k + k) ∣ k := (ZMod.natCast_eq_zero_iff k (k + k)).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hhalf : (k + k) / 2 = k := by omega
  let e : {x : ZMod (k + k) // x + x = 0} ≃ Fin 2 :=
  { toFun := fun x => if x.1 = 0 then 0 else 1
    invFun := fun i =>
      if i = 0 then ⟨0, by simp⟩
      else ⟨(k : ℕ), by
        show (k : ZMod (k + k)) + (k : ZMod (k + k)) = 0
        rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]⟩
    left_inv := by
      intro x
      have hx := (zmod_add_self_eq_zero_even_iff (m := k + k) (by omega)
        ⟨k, rfl⟩ x.1).mp x.2
      have hx' : x.1 = 0 ∨ x.1 = (k : ZMod (k + k)) := by
        rcases hx with h0 | hh
        · exact Or.inl h0
        · right
          rw [hh, hhalf]
      rcases hx' with h0 | hk
      · apply Subtype.ext
        simp [h0]
      · apply Subtype.ext
        simp [hk, hhalfz]
    right_inv := by
      intro i
      fin_cases i
      · simp
      · simp [hhalfz] }
  rw [Nat.card_congr e, Nat.card_fin]

lemma natCard_zmod_two_torsion_odd {m : ℕ} (hm : Odd m) :
    Nat.card {x : ZMod m // x + x = 0} = 1 := by
  let e : {x : ZMod m // x + x = 0} ≃ Fin 1 :=
  { toFun := fun _ => 0
    invFun := fun _ => ⟨0, by simp⟩
    left_inv := by
      intro x
      apply Subtype.ext
      exact ((zmod_add_self_eq_zero_odd_iff hm x.1).mp x.2).symm
    right_inv := by
      intro i
      fin_cases i
      rfl }
  rw [Nat.card_congr e, Nat.card_fin]

theorem natCard_hom_zmod (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm1 : 1 ≤ m) :
    Nat.card (MonoidHom (Equiv.Perm (Fin n)) (Multiplicative (ZMod m))) =
      if Even m then 2 else 1 := by
  rw [natCard_hom_eq_sqOne n hn, natCard_sqOne_multiplicative_zmod m]
  by_cases h : Even m
  · rw [if_pos h]
    exact natCard_zmod_two_torsion_even hm1 h
  · rw [if_neg h]
    exact natCard_zmod_two_torsion_odd (Nat.not_even_iff_odd.mp h)

theorem main (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (MonoidHom (Equiv.Perm (Fin n)) (Multiplicative (ZMod 12))) = 2 ∧
    Nat.card (MonoidHom (Equiv.Perm (Fin n))
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 4 ∧
    Nat.card (MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2)) = 2 ∧
    (∀ m : ℕ, 1 ≤ m →
      Nat.card (MonoidHom (Equiv.Perm (Fin n)) (Multiplicative (ZMod m))) =
        if Even m then 2 else 1) ∧
    IsMulCommutative (Multiplicative (ZMod 12)) ∧
    IsMulCommutative (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    (∀ m : ℕ, IsMulCommutative (Multiplicative (ZMod m))) ∧
    (∀ (A : Type) [CommGroup A],
      Nat.card (MonoidHom (Equiv.Perm (Fin n)) A) = Nat.card {a : A // a ^ 2 = 1}) ∧
    (∀ m : ℕ, 1 ≤ m →
      Nat.card (MonoidHom (Equiv.Perm (Fin n)) (Multiplicative (ZMod m))) =
        Nat.card {x : ZMod m // x + x = 0}) ∧
    (∀ x : ZMod 12, x + x = 0 ↔ x = 0 ∨ x = 6) ∧
    (∀ a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), a ^ 2 = 1) ∧
    Nat.card {a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) // a ^ 2 = 1} = 4 ∧
    (∀ m : ℕ, 1 ≤ m → Even m →
      ∀ x : ZMod m, x + x = 0 ↔ x = 0 ∨ x = (m / 2 : ℕ)) ∧
    (∀ m : ℕ, 1 ≤ m → Odd m →
      ∀ x : ZMod m, x + x = 0 ↔ x = 0) ∧
    ¬ IsMulCommutative (QuaternionGroup 2) ∧
    (∀ (φ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2))
      (τ : Equiv.Perm (Fin n)), τ.IsSwap → φ τ ^ 2 = 1) ∧
    (∀ q : QuaternionGroup 2, q ^ 2 = 1 →
      q = 1 ∨ q = QuaternionGroup.a 2) ∧
    (∀ q : QuaternionGroup 2, q ^ 2 = 1 →
      ∀ r : QuaternionGroup 2, q * r = r * q) ∧
    (∀ τ ρ : Equiv.Perm (Fin n), τ.IsSwap → ρ.IsSwap → IsConj τ ρ) ∧
    (∀ (φ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2))
      (τ ρ : Equiv.Perm (Fin n)), τ.IsSwap → ρ.IsSwap → φ τ = φ ρ) ∧
    (∀ φ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2),
      ∃ z : QuaternionGroup 2,
        (z = 1 ∨ z = QuaternionGroup.a 2) ∧
        ∀ τ : Equiv.Perm (Fin n), τ.IsSwap → φ τ = z) ∧
    (∀ φ ψ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2),
      (∀ τ : Equiv.Perm (Fin n), τ.IsSwap → φ τ = ψ τ) → φ = ψ) ∧
    (∃ φ₁ φ₂ : MonoidHom (Equiv.Perm (Fin n)) (QuaternionGroup 2),
      φ₁ ≠ φ₂ ∧
      (∀ σ : Equiv.Perm (Fin n), φ₁ σ = 1) ∧
      (∀ σ : Equiv.Perm (Fin n),
        φ₂ σ = if Equiv.Perm.sign σ = 1 then 1 else QuaternionGroup.a 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natCard_hom_zmod n hn 12 (by norm_num)]
    simp [show Even 12 from ⟨6, by norm_num⟩]
  · rw [natCard_hom_eq_sqOne
      (A := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) n hn]
    exact natCard_sqOne_prod_zmod2
  · rw [natCard_hom_q8 n hn]
    exact natCard_q8_sq_one
  · intro m hm
    exact natCard_hom_zmod n hn m hm
  · exact isMulCommutative_multiplicative_zmod 12
  · exact isMulCommutative_prod_zmod2
  · intro m
    exact isMulCommutative_multiplicative_zmod m
  · intro A _
    exact natCard_hom_eq_sqOne n hn
  · intro m _hm
    rw [natCard_hom_eq_sqOne (A := Multiplicative (ZMod m)) n hn,
      natCard_sqOne_multiplicative_zmod m]
  · intro x
    simpa using zmod_add_self_eq_zero_even_iff (m := 12) (by norm_num)
      (show Even 12 from ⟨6, by norm_num⟩) x
  · exact prod_zmod2_sq_one
  · exact natCard_sqOne_prod_zmod2
  · intro m hm1 hm x
    exact zmod_add_self_eq_zero_even_iff hm1 hm x
  · intro m _hm1 hm x
    exact zmod_add_self_eq_zero_odd_iff hm x
  · exact q8_not_isMulCommutative
  · intro φ τ hτ
    exact swap_hom_sq_one φ hτ
  · intro q hq
    exact (q8_sq_one_iff q).mp hq
  · intro q hq r
    exact q8_comm_of_sq_one q hq r
  · intro τ ρ hτ hρ
    exact isSwap_isConj hτ hρ
  · intro φ τ ρ hτ hρ
    exact q8_hom_eq_of_swaps φ hτ hρ
  · intro φ
    exact q8_hom_exists_value_on_swaps hn φ
  · intro φ ψ h
    exact q8_hom_ext hn φ ψ h
  · exact q8_two_homs hn

end Arche.Lessons.EasyPieces.HomsFromSn
