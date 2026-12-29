import Mathlib

/-!
Certificates for eight witnesses of false claims about groups (batch B3).
-/

namespace Arche.Lessons.Sol.L8.B3

open Equiv

/-! ### Cyclic subgroup of index two with an inverting element -/

section Inverting

variable {G : Type*} [Group G]

lemma inv_pow_of_inverts {a b : G} (h : b * a * b⁻¹ = a⁻¹) (k : ℕ) :
    b * a ^ k * b⁻¹ = (a ^ k)⁻¹ := by
  rw [← conj_pow, h, inv_pow]

lemma pow_mul_b {a b : G} (h : b * a * b⁻¹ = a⁻¹) (k : ℕ) :
    a ^ k * b = b * (a ^ k)⁻¹ := by
  have h1 := inv_pow_of_inverts h k
  have h2 : (a ^ k)⁻¹ * b = b * a ^ k := by rw [← h1]; group
  calc a ^ k * b = a ^ k * (b * a ^ k) * (a ^ k)⁻¹ := by group
    _ = a ^ k * ((a ^ k)⁻¹ * b) * (a ^ k)⁻¹ := by rw [h2]
    _ = b * (a ^ k)⁻¹ := by group

/-- powers of `a` indexed by `ZMod m` -/
lemma pow_val_add {a : G} {m : ℕ} [NeZero m] (ha : orderOf a = m) (i j : ZMod m) :
    a ^ (i + j).val = a ^ i.val * a ^ j.val := by
  subst ha
  rw [← pow_add, ZMod.val_add, pow_mod_orderOf]

lemma pow_val_sub {a : G} {m : ℕ} [NeZero m] (ha : orderOf a = m) (i j : ZMod m) :
    a ^ (j - i).val = (a ^ i.val)⁻¹ * a ^ j.val := by
  rw [eq_inv_mul_iff_mul_eq, ← pow_val_add ha, add_sub_cancel]

lemma sq_mem_and_sq_sq {a b : G} (hind : (Subgroup.zpowers a).index = 2)
    (h : b * a * b⁻¹ = a⁻¹) :
    b ^ 2 ∈ Subgroup.zpowers a ∧ (b ^ 2) ^ 2 = 1 := by
  have hm : b ^ 2 ∈ Subgroup.zpowers a := Subgroup.sq_mem_of_index_two hind b
  refine ⟨hm, ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hm
  have h1 : b * b ^ 2 * b⁻¹ = (b ^ 2)⁻¹ := by
    rw [← hk, ← conj_zpow, h, inv_zpow]
  have h2 : b * b ^ 2 * b⁻¹ = b ^ 2 := by group
  have h3 : b ^ 2 = (b ^ 2)⁻¹ := h2.symm.trans h1
  calc (b ^ 2) ^ 2 = b ^ 2 * b ^ 2 := sq _
    _ = (b ^ 2)⁻¹ * b ^ 2 := by rw [← h3]
    _ = 1 := inv_mul_cancel _

lemma outside_cover {a b : G} (hind : (Subgroup.zpowers a).index = 2)
    (hb : b ∉ Subgroup.zpowers a) {m : ℕ} [NeZero m] (ha : orderOf a = m) (g : G) :
    (∃ i : ZMod m, a ^ i.val = g) ∨ (∃ i : ZMod m, b * a ^ i.val = g) := by
  have key : ∀ x ∈ Subgroup.zpowers a, ∃ i : ZMod m, a ^ i.val = x := by
    intro x hx
    have hfin : IsOfFinOrder a := orderOf_pos_iff.1 (by rw [ha]; exact Nat.pos_of_neZero m)
    obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 (hfin.mem_powers_iff_mem_zpowers.2 hx)
    refine ⟨(k : ZMod m), ?_⟩
    rw [ZMod.val_natCast, ← ha, pow_mod_orderOf, hk]
  by_cases hg : g ∈ Subgroup.zpowers a
  · exact Or.inl (key g hg)
  · have : b⁻¹ * g ∈ Subgroup.zpowers a := by
      rw [Subgroup.mul_mem_iff_of_index_two hind, inv_mem_iff]
      exact iff_of_false hb hg
    obtain ⟨i, hi⟩ := key _ this
    exact Or.inr ⟨i, by rw [hi, mul_inv_cancel_left]⟩

lemma b_mul_injective {a b : G} (hb : b ∉ Subgroup.zpowers a) (i j : ℕ) :
    a ^ i ≠ b * a ^ j := by
  intro h
  apply hb
  have : b = a ^ i * (a ^ j)⁻¹ := by rw [h]; group
  rw [this]
  exact mul_mem (Subgroup.npow_mem_zpowers _ _) (inv_mem (Subgroup.npow_mem_zpowers _ _))

lemma pow_val_injective {a : G} {m : ℕ} [NeZero m] (ha : orderOf a = m) {i j : ZMod m}
    (h : a ^ i.val = a ^ j.val) : i = j := by
  apply ZMod.val_injective m
  exact pow_injOn_Iio_orderOf (by simpa [ha] using ZMod.val_lt i)
    (by simpa [ha] using ZMod.val_lt j) h

lemma dihedral_of_sq_one {a b : G} (hind : (Subgroup.zpowers a).index = 2)
    (hb : b ∉ Subgroup.zpowers a) (h : b * a * b⁻¹ = a⁻¹) {m : ℕ} [NeZero m]
    (ha : orderOf a = m) (hb2 : b ^ 2 = 1) : Nonempty (DihedralGroup m ≃* G) := by
  let f : DihedralGroup m → G := fun x => match x with
    | .r i => a ^ i.val
    | .sr i => b * a ^ i.val
  have hbb : b * b = 1 := by rw [← sq, hb2]
  have hf : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · exact pow_val_add ha i j
    · show b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
      rw [pow_val_sub ha, ← mul_assoc (a ^ i.val), pow_mul_b h, mul_assoc]
    · show b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
      rw [pow_val_add ha, mul_assoc]
    · show a ^ (j - i).val = b * a ^ i.val * (b * a ^ j.val)
      rw [pow_val_sub ha, mul_assoc b, ← mul_assoc (a ^ i.val), pow_mul_b h,
        ← mul_assoc, ← mul_assoc, hbb, one_mul]
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f hf) ⟨?_, ?_⟩⟩
  · rintro (i | i) (j | j) e
    · exact congrArg _ (pow_val_injective ha e)
    · exact absurd e (b_mul_injective hb _ _)
    · exact absurd e.symm (b_mul_injective hb _ _)
    · exact congrArg _ (pow_val_injective ha (mul_left_cancel e))
  · intro g
    rcases outside_cover hind hb ha g with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨.r i, hi⟩
    · exact ⟨.sr i, hi⟩

lemma dicyclic_of_sq {a b : G} (hind : (Subgroup.zpowers a).index = 2)
    (hb : b ∉ Subgroup.zpowers a) (h : b * a * b⁻¹ = a⁻¹) {n : ℕ} [NeZero n]
    (ha : orderOf a = 2 * n) (hb2 : b ^ 2 = a ^ n) : Nonempty (QuaternionGroup n ≃* G) := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  let f : QuaternionGroup n → G := fun x => match x with
    | .a i => a ^ i.val
    | .xa i => b * a ^ i.val
  have hbb : b * b = a ^ n := by rw [← sq, hb2]
  have hn : a ^ ((n : ZMod (2 * n))).val = a ^ n := by
    rw [ZMod.val_natCast, ← ha, pow_mod_orderOf]
  have hf : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · exact pow_val_add ha i j
    · show b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
      rw [pow_val_sub ha, ← mul_assoc (a ^ i.val), pow_mul_b h, mul_assoc]
    · show b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
      rw [pow_val_add ha, mul_assoc]
    · show a ^ ((n : ZMod (2 * n)) + j - i).val = b * a ^ i.val * (b * a ^ j.val)
      rw [add_sub_assoc, pow_val_add ha, hn, pow_val_sub ha, mul_assoc b,
        ← mul_assoc (a ^ i.val), pow_mul_b h]
      simp only [← mul_assoc, hbb]
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f hf) ⟨?_, ?_⟩⟩
  · rintro (i | i) (j | j) e
    · exact congrArg _ (pow_val_injective ha e)
    · exact absurd e (b_mul_injective hb _ _)
    · exact absurd e.symm (b_mul_injective hb _ _)
    · exact congrArg _ (pow_val_injective ha (mul_left_cancel e))
  · intro g
    rcases outside_cover hind hb ha g with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨.a i, hi⟩
    · exact ⟨.xa i, hi⟩

end Inverting

/-- grp.zoo.false-inverting-element-outside-cyclic-index-two-means-dihedral.witness -/
theorem inverting_not_dihedral :
    -- the witness Dic_3
    (Nat.card (QuaternionGroup 3) = 12 ∧
      (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 3)).index = 2 ∧
      QuaternionGroup.xa 0 ∉ Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 3) ∧
      (QuaternionGroup.xa 0 : QuaternionGroup 3) * QuaternionGroup.a 1 *
        (QuaternionGroup.xa 0)⁻¹ = (QuaternionGroup.a 1)⁻¹ ∧
      Nat.card {x : QuaternionGroup 3 // orderOf x = 2} = 1 ∧
      Nat.card {x : DihedralGroup 6 // orderOf x = 2} = 7 ∧
      (∀ n : ℕ, ¬ Nonempty (QuaternionGroup 3 ≃* DihedralGroup n))) ∧
    -- the claim is false
    (¬ ∀ (G : Type) [Group G] (a b : G), (Subgroup.zpowers a).index = 2 →
        b ∉ Subgroup.zpowers a → b * a * b⁻¹ = a⁻¹ → ∃ n, Nonempty (G ≃* DihedralGroup n)) ∧
    -- where the argument fails
    (∀ (G : Type*) [Group G] (a b : G), (Subgroup.zpowers a).index = 2 →
      b ∉ Subgroup.zpowers a → b * a * b⁻¹ = a⁻¹ →
      (Subgroup.zpowers a).Normal ∧ b ^ 2 ∈ Subgroup.zpowers a ∧
      b * b ^ 2 * b⁻¹ = (b ^ 2)⁻¹ ∧ b ^ 2 = (b ^ 2)⁻¹ ∧ orderOf (b ^ 2) ∣ 2 ∧
      (∀ n : ℕ, n ≠ 0 → orderOf a = 2 * n →
        (b ^ 2 = 1 ∨ b ^ 2 = a ^ n) ∧
        (b ^ 2 = 1 → Nonempty (DihedralGroup (2 * n) ≃* G)) ∧
        (b ^ 2 = a ^ n → Nonempty (QuaternionGroup n ≃* G))) ∧
      (∀ m : ℕ, Odd m → orderOf a = m →
        b ^ 2 = 1 ∧ orderOf b = 2 ∧ Nonempty (DihedralGroup m ≃* G))) := by
  have card12 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card]; exact QuaternionGroup.card
  have hidx : (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 3)).index = 2 := by
    have h6 : Nat.card (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 3)) = 6 := by
      rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]
    have := Subgroup.card_mul_index (Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 3))
    rw [h6, card12] at this
    omega
  have hout : QuaternionGroup.xa 0 ∉ Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup 3) := by
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
    have : ∀ k : ℤ, ∃ i, (QuaternionGroup.a 1 : QuaternionGroup 3) ^ k = QuaternionGroup.a i := by
      intro k
      cases k with
      | ofNat k => exact ⟨k, by simp⟩
      | negSucc k =>
        refine ⟨-((k + 1 : ℕ) : ZMod (2 * 3)), ?_⟩
        rw [zpow_negSucc, QuaternionGroup.a_one_pow]
        rfl
    obtain ⟨i, hi⟩ := this k
    rw [hi] at hk
    cases hk
  have hinv : (QuaternionGroup.xa 0 : QuaternionGroup 3) * QuaternionGroup.a 1 *
      (QuaternionGroup.xa 0)⁻¹ = (QuaternionGroup.a 1)⁻¹ := by decide
  have two : ∀ (H : Type) [Group H] (x : H), orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
    intro H _ x
    exact orderOf_eq_prime_iff
  have c1 : Nat.card {x : QuaternionGroup 3 // orderOf x = 2} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (two _)), Nat.card_eq_fintype_card]
    decide
  have c7 : Nat.card {x : DihedralGroup 6 // orderOf x = 2} = 7 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (two _)), Nat.card_eq_fintype_card]
    decide
  have noiso : ∀ n : ℕ, ¬ Nonempty (QuaternionGroup 3 ≃* DihedralGroup n) := by
    rintro n ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    rw [card12, DihedralGroup.nat_card] at hc
    have : n = 6 := by omega
    subst this
    have : Nat.card {x : QuaternionGroup 3 // orderOf x = 2} =
        Nat.card {x : DihedralGroup 6 // orderOf x = 2} :=
      Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (fun x => by
        show _ ↔ orderOf (e x) = 2
        rw [MulEquiv.orderOf_eq]))
    omega
  refine ⟨⟨card12, hidx, hout, hinv, c1, c7, noiso⟩, ?_, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := h (QuaternionGroup 3) _ _ hidx hout hinv
    exact noiso n hn
  · intro G _ a b hind hb h
    obtain ⟨hm, h4⟩ := sq_mem_and_sq_sq hind h
    have h1 : b * b ^ 2 * b⁻¹ = (b ^ 2)⁻¹ := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hm
      rw [← hk, ← conj_zpow, h, inv_zpow]
    have h2 : b ^ 2 = (b ^ 2)⁻¹ := by
      rw [← h1]; group
    refine ⟨Subgroup.normal_of_index_eq_two hind, hm, h1, h2, orderOf_dvd_of_pow_eq_one h4,
      ?_, ?_⟩
    · intro n hn0 ha
      have : NeZero n := ⟨hn0⟩
      have : NeZero (2 * n) := ⟨by omega⟩
      refine ⟨?_, dihedral_of_sq_one hind hb h ha, dicyclic_of_sq hind hb h ha⟩
      obtain ⟨i, hi⟩ : ∃ i : ZMod (2 * n), a ^ i.val = b ^ 2 := by
        rcases outside_cover hind hb ha (b ^ 2) with h' | ⟨i, hi⟩
        · exact h'
        · exfalso
          rw [← hi] at hm
          exact hb ((Subgroup.mul_mem_cancel_right _ (Subgroup.npow_mem_zpowers _ _)).1 hm)
      have hd : 2 * n ∣ i.val * 2 := by
        have h' : orderOf a ∣ i.val * 2 :=
          orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hi, h4])
        rwa [ha] at h'
      have hd' : n ∣ i.val := by
        rw [mul_comm i.val 2] at hd
        exact Nat.dvd_of_mul_dvd_mul_left two_pos hd
      obtain ⟨c, hc⟩ := hd'
      have hlt := ZMod.val_lt i
      have hc2 : c < 2 := by
        rw [hc, mul_comm 2 n] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      rw [← hi, hc]
      interval_cases c
      · left; simp
      · right; simp
    · intro m hodd ha
      have : NeZero m := ⟨by rintro rfl; exact absurd hodd (by decide)⟩
      have hb2 : b ^ 2 = 1 := by
        have hd1 : orderOf (b ^ 2) ∣ 2 := orderOf_dvd_of_pow_eq_one h4
        have hd2 : orderOf (b ^ 2) ∣ m := by
          rw [← ha]; exact orderOf_dvd_of_mem_zpowers hm
        have : orderOf (b ^ 2) = 1 := by
          have hc : Nat.Coprime 2 m := Nat.coprime_two_left.2 hodd
          exact Nat.eq_one_of_dvd_coprimes hc hd1 hd2
        exact orderOf_eq_one_iff.1 this
      refine ⟨hb2, orderOf_eq_prime hb2 ?_, dihedral_of_sq_one hind hb h ha hb2⟩
      rintro rfl
      exact hb (one_mem _)

/-! ### Involutions are not all conjugate -/

/-- grp.zoo.false-involutions-are-conjugate.witness -/
theorem involutions_not_conjugate :
    let r2 : DihedralGroup 4 := .r 2
    let s : DihedralGroup 4 := .sr 0
    let rs : DihedralGroup 4 := .r 1 * .sr 0
    (orderOf r2 = 2 ∧ orderOf s = 2 ∧ orderOf rs = 2 ∧ r2 ∈ Subgroup.center (DihedralGroup 4) ∧
      {x | IsConj r2 x} = {r2} ∧ ¬ IsConj r2 s ∧ ¬ IsConj s rs) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (x y : G), orderOf x = 2 → orderOf y = 2 → IsConj x y) ∧
    (∀ (G : Type*) [Group G] (x y : G), IsConj x y → orderOf x = orderOf y) ∧
    (∀ (G : Type*) [Group G] (z : G), z ∈ Subgroup.center G → ∀ w, IsConj z w → w = z) ∧
    (∀ (G : Type*) [Group G] (z y : G), z ∈ Subgroup.center G → orderOf z = 2 →
      orderOf y = 2 → y ≠ z → ¬ IsConj z y) ∧
    (∀ (n : ℕ) (σ τ : Perm (Fin n)), IsConj σ τ ↔ σ.cycleType = τ.cycleType) ∧
    (∃ σ τ : Perm (Fin 4), σ = swap 0 1 * swap 2 3 ∧ τ = swap 0 1 ∧ orderOf σ = 2 ∧
      orderOf τ = 2 ∧ ¬ σ.IsSwap ∧ τ.IsSwap ∧ ¬ IsConj σ τ) := by
  intro r2 s rs
  have two : ∀ (H : Type) [Group H] (x : H), x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 := by
    intro H _ x h1 h2
    exact orderOf_eq_prime h1 h2
  have hr2 : orderOf r2 = 2 := two _ _ (by decide) (by decide)
  have hs : orderOf s = 2 := two _ _ (by decide) (by decide)
  have hrs : orderOf rs = 2 := two _ _ (by decide) (by decide)
  have central : ∀ (G : Type) [Group G] (z : G), z ∈ Subgroup.center G → ∀ w, IsConj z w → w = z := by
    intro G _ z hz w hw
    obtain ⟨c, hc⟩ := isConj_iff.1 hw
    rw [← hc, Subgroup.mem_center_iff.1 hz c, mul_inv_cancel_right]
  have hc : r2 ∈ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]; decide
  have ns : ¬ IsConj r2 s := fun h => absurd (central _ _ hc _ h) (by decide)
  have nsrs : ¬ IsConj s rs := by
    rw [isConj_iff]; decide
  have prod : ∃ σ τ : Perm (Fin 4), σ = swap 0 1 * swap 2 3 ∧ τ = swap 0 1 ∧ orderOf σ = 2 ∧
      orderOf τ = 2 ∧ ¬ σ.IsSwap ∧ τ.IsSwap ∧ ¬ IsConj σ τ := by
    refine ⟨_, _, rfl, rfl, two _ _ (by decide) (by decide), two _ _ (by decide) (by decide),
      ?_, ⟨0, 1, by decide, rfl⟩, ?_⟩
    · unfold Equiv.Perm.IsSwap; decide
    · rw [isConj_iff]; decide
  refine ⟨⟨hr2, hs, hrs, hc, ?_, ns, nsrs⟩, ?_, ?_, ?_, ?_, ?_, prod⟩
  · ext x
    exact ⟨fun h => central _ _ hc _ h, fun h => by rw [Set.mem_singleton_iff.1 h]; exact IsConj.refl _⟩
  · intro h
    exact ns (h (DihedralGroup 4) r2 s hr2 hs)
  · intro G _ x y h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    rw [← hc]
    exact ((MulAut.conj c).orderOf_eq x).symm
  · intro G _ z hz w hw
    obtain ⟨c, hc⟩ := isConj_iff.1 hw
    rw [← hc, Subgroup.mem_center_iff.1 hz c, mul_inv_cancel_right]
  · intro G _ z y hz _ _ hne h
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    apply hne
    rw [← hc, Subgroup.mem_center_iff.1 hz c, mul_inv_cancel_right]
  · intro n σ τ
    exact Equiv.Perm.isConj_iff_cycleType_eq

/-! ### Involutions in symmetric groups -/

lemma involution_cycleType {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    orderOf σ = 2 ↔ (∀ c ∈ σ.cycleType, c = 2) ∧ σ.cycleType ≠ 0 := by
  rw [← Perm.lcm_cycleType]
  constructor
  · intro h
    refine ⟨fun c hc => ?_, ?_⟩
    · have h1 := Perm.one_lt_of_mem_cycleType hc
      have h2 : c ∣ 2 := h ▸ Multiset.dvd_lcm hc
      have := Nat.le_of_dvd two_pos h2
      omega
    · intro h0
      rw [h0] at h
      simp at h
  · rintro ⟨h1, h0⟩
    apply Nat.dvd_antisymm
    · exact Multiset.lcm_dvd.2 fun c hc => by rw [h1 c hc]
    · obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero h0
      have := Multiset.dvd_lcm hc
      rwa [h1 c hc] at this

lemma involution_isSwap_iff (n : ℕ) :
    (∀ σ : Perm (Fin n), orderOf σ = 2 → σ.IsSwap) ↔ n < 4 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    let d : Fin n := ⟨3, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
    have had : a ≠ d := by simp [a, d, Fin.ext_iff]
    have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
    have hbd : b ≠ d := by simp [b, d, Fin.ext_iff]
    have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]
    have hdis : Perm.Disjoint (swap a b) (swap c d) := by
      intro x
      by_cases hx : x = a ∨ x = b
      · right
        rcases hx with rfl | rfl
        · exact swap_apply_of_ne_of_ne hac had
        · exact swap_apply_of_ne_of_ne hbc hbd
      · left
        push Not at hx
        exact swap_apply_of_ne_of_ne hx.1 hx.2
    have hct : (swap a b * swap c d).cycleType = {2, 2} := by
      rw [hdis.cycleType_mul, (Perm.isSwap_iff_cycleType.1 ⟨a, b, hab, rfl⟩),
        (Perm.isSwap_iff_cycleType.1 ⟨c, d, hcd, rfl⟩)]
      rfl
    have ho : orderOf (swap a b * swap c d) = 2 := by
      rw [involution_cycleType, hct]
      simp
    have := Perm.isSwap_iff_cycleType.1 (h _ ho)
    rw [hct] at this
    exact absurd (congrArg Multiset.card this) (by simp)
  · intro hn σ hσ
    rw [involution_cycleType] at hσ
    obtain ⟨h2, h0⟩ := hσ
    have hsum : σ.cycleType.sum ≤ 3 := by
      rw [Perm.sum_cycleType]
      have := Finset.card_le_univ σ.supportFinset
      rw [Fintype.card_fin] at this
      omega
    have hrep := Multiset.eq_replicate_card.2 h2
    rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hpos : 0 < σ.cycleType.card := Multiset.card_pos.2 h0
    have h1 : σ.cycleType.card = 1 := by omega
    rw [h1] at hrep
    exact Perm.isSwap_iff_cycleType.2 (by rw [hrep]; rfl)

/-- grp.zoo.false-involutions-in-sn-are-transpositions.witness -/
theorem involutions_not_transpositions :
    let σ : Perm (Fin 4) := swap 0 1 * swap 2 3
    (orderOf σ = 2 ∧ ¬ σ.IsSwap) ∧
    (¬ ∀ (n : ℕ) (τ : Perm (Fin n)), orderOf τ = 2 → τ.IsSwap) ∧
    (Nat.card {τ : Perm (Fin 4) // orderOf τ = 2} = 9 ∧
      Nat.card {τ : Perm (Fin 4) // orderOf τ = 2 ∧ τ.IsSwap} = 6 ∧
      Nat.card {τ : Perm (Fin 4) // orderOf τ = 2 ∧ ¬ τ.IsSwap} = 3 ∧
      (∀ τ : Perm (Fin 4), orderOf τ = 2 → ¬ τ.IsSwap → Perm.sign τ = 1)) ∧
    (∀ (n : ℕ) (τ : Perm (Fin n)),
      orderOf τ = 2 ↔ (∀ c ∈ τ.cycleType, c = 2) ∧ τ.cycleType ≠ 0) ∧
    (∀ n : ℕ, (∀ τ : Perm (Fin n), orderOf τ = 2 → τ.IsSwap) ↔ n < 4) := by
  intro σ
  have two : ∀ τ : Perm (Fin 4), orderOf τ = 2 ↔ τ ^ 2 = 1 ∧ τ ≠ 1 := fun τ => orderOf_eq_prime_iff
  have hσ : orderOf σ = 2 ∧ ¬ σ.IsSwap := by
    refine ⟨(two _).2 (by decide), ?_⟩
    unfold Equiv.Perm.IsSwap; decide
  refine ⟨hσ, fun h => hσ.2 (h 4 σ hσ.1), ⟨?_, ?_, ?_, ?_⟩,
    fun n τ => involution_cycleType τ, involution_isSwap_iff⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight two), Nat.card_eq_fintype_card]
    decide
  · have e : ∀ τ : Perm (Fin 4), (orderOf τ = 2 ∧ τ.IsSwap) ↔
        ((τ ^ 2 = 1 ∧ τ ≠ 1) ∧ ∃ x y, x ≠ y ∧ τ = swap x y) := fun τ => and_congr (two τ) Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  · have e : ∀ τ : Perm (Fin 4), (orderOf τ = 2 ∧ ¬ τ.IsSwap) ↔
        ((τ ^ 2 = 1 ∧ τ ≠ 1) ∧ ¬ ∃ x y, x ≠ y ∧ τ = swap x y) := fun τ => and_congr (two τ) Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  · intro τ h1 h2
    rw [two] at h1
    revert h1 h2
    unfold Equiv.Perm.IsSwap
    revert τ
    decide

/-! ### The abelian group of type (4, 2) -/

abbrev G42 := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)

/-- the element (x, y) -/
abbrev e42 (x : ZMod 4) (y : ZMod 2) : G42 := (Multiplicative.ofAdd x, Multiplicative.ofAdd y)

abbrev H1 : Subgroup G42 := Subgroup.zpowers (e42 1 0)

def inK (g : G42) : Prop := g = e42 0 0 ∨ g = e42 2 0 ∨ g = e42 0 1 ∨ g = e42 2 1

instance : DecidablePred inK := fun g => by unfold inK; infer_instance

lemma inK_mul : ∀ a b : G42, inK a → inK b → inK (a * b) := by decide

lemma inK_inv : ∀ a : G42, inK a → inK a⁻¹ := by decide

abbrev K1 : Subgroup G42 where
  carrier := {g | inK g}
  one_mem' := Or.inl rfl
  mul_mem' := fun ha hb => inK_mul _ _ ha hb
  inv_mem' := fun ha => inK_inv _ ha

lemma card_G42 : Nat.card G42 = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- isomorphism of two groups of the same order at most three -/
lemma iso_of_card_le_three {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (h : Nat.card A = Nat.card B) (h3 : Nat.card A ≤ 3) : Nonempty (A ≃* B) := by
  have hpos : 0 < Nat.card A := Nat.card_pos
  have hcases : Nat.card A = 1 ∨ (Nat.card A).Prime := by
    have : Nat.card A = 1 ∨ Nat.card A = 2 ∨ Nat.card A = 3 := by omega
    rcases this with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (h1 ▸ Nat.prime_two)
    · exact Or.inr (h1 ▸ Nat.prime_three)
  rcases hcases with h1 | hp
  · have s1 : Subsingleton A := (Nat.card_eq_one_iff_unique.1 h1).1
    have s2 : Subsingleton B := (Nat.card_eq_one_iff_unique.1 (h ▸ h1)).1
    have n1 : Nonempty A := ⟨1⟩
    exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1,
             left_inv := fun x => Subsingleton.elim _ _,
             right_inv := fun x => Subsingleton.elim _ _,
             map_mul' := fun _ _ => (one_mul _).symm }⟩
  · have : Fact (Nat.card A).Prime := ⟨hp⟩
    exact ⟨mulEquivOfPrimeCardEq (p := Nat.card A) rfl h.symm⟩

/-- grp.zoo.false-isomorphic-quotients-give-isomorphic-subgroups.witness -/
theorem quotients_not_subgroups :
    (Nat.card G42 = 8 ∧ (∀ g h : G42, g * h = h * g) ∧
      (H1 : Set G42) = {e42 0 0, e42 1 0, e42 2 0, e42 3 0} ∧
      (K1 : Set G42) = {e42 0 0, e42 2 0, e42 0 1, e42 2 1} ∧
      (∀ g : G42, g ∈ K1 ↔ Even (Multiplicative.toAdd g.1).val) ∧
      (∀ g ∈ K1, g⁻¹ = g) ∧
      H1.index = 2 ∧ K1.index = 2 ∧ Nonempty (G42 ⧸ H1 ≃* G42 ⧸ K1) ∧
      orderOf (e42 1 0) = 4 ∧ (∀ g ∈ K1, g ^ 2 = 1) ∧
      Nonempty (H1 ≃* Multiplicative (ZMod 4)) ∧ IsKleinFour K1 ∧ ¬ Nonempty (H1 ≃* K1)) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal],
      Nonempty (G ⧸ H ≃* G ⧸ K) → Nonempty (H ≃* K)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal],
      Nonempty (G ⧸ H ≃* G ⧸ K) → ¬ Nonempty (H ≃* K) → 8 ≤ Nat.card G) ∧
    (¬ ∃ e : G42 ≃* G42, H1.map e.toMonoidHom = K1) := by
  have ho : orderOf (e42 1 0) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have cH : Nat.card H1 = 4 := by rw [Nat.card_zpowers, ho]
  have hH : (H1 : Set G42) = {e42 0 0, e42 1 0, e42 2 0, e42 3 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hg
      have hfin : IsOfFinOrder (e42 1 0) := isOfFinOrder_of_finite _
      rw [H1, ← hfin.mem_powers_iff_mem_zpowers, hfin.mem_powers_iff_mem_range_orderOf, ho] at hg
      revert hg g
      decide
    · rintro (rfl | rfl | rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · have : e42 2 0 = (e42 1 0) ^ 2 := by decide
        rw [this]; exact Subgroup.npow_mem_zpowers _ _
      · have : e42 3 0 = (e42 1 0) ^ 3 := by decide
        rw [this]; exact Subgroup.npow_mem_zpowers _ _
  have hK : (K1 : Set G42) = {e42 0 0, e42 2 0, e42 0 1, e42 2 1} := by
    ext g
    rfl
  have cK : Nat.card K1 = 4 := by
    have h1 : Nat.card K1 = Nat.card {g : G42 // g = e42 0 0 ∨ g = e42 2 0 ∨ g = e42 0 1 ∨ g = e42 2 1} :=
      rfl
    rw [h1, Nat.card_eq_fintype_card]
    decide
  have iH : H1.index = 2 := by
    have := Subgroup.card_mul_index H1
    rw [cH, card_G42] at this; omega
  have iK : K1.index = 2 := by
    have := Subgroup.card_mul_index K1
    rw [cK, card_G42] at this; omega
  have sqK : ∀ g ∈ K1, g ^ 2 = 1 := by
    intro g hg
    have : ∀ g : G42, (g = e42 0 0 ∨ g = e42 2 0 ∨ g = e42 0 1 ∨ g = e42 2 1) → g ^ 2 = 1 := by
      decide
    exact this g hg
  have qiso : Nonempty (G42 ⧸ H1 ≃* G42 ⧸ K1) :=
    iso_of_card_le_three (iH.trans iK.symm) (by change H1.index ≤ 3; omega)
  have noiso : ¬ Nonempty (H1 ≃* K1) := by
    rintro ⟨e⟩
    let x : H1 := ⟨e42 1 0, Subgroup.mem_zpowers _⟩
    have hx : orderOf x = 4 := (Subgroup.orderOf_mk _ _).trans ho
    have h2 : (e x) ^ 2 = 1 := Subtype.ext (sqK _ (e x).2)
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [MulEquiv.orderOf_eq, hx] at h3
    exact absurd h3 (by decide)
  have klein : IsKleinFour K1 := by
    refine ⟨cK, ?_⟩
    have : Nontrivial K1 := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    exact (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg =>
      orderOf_eq_prime (Subtype.ext (sqK _ g.2)) hg
  have cyc : Nonempty (H1 ≃* Multiplicative (ZMod 4)) := by
    have : IsCyclic H1 := Subgroup.isCyclic_zpowers _
    exact ⟨mulEquivOfCyclicCardEq (by rw [cH]; simp)⟩
  refine ⟨⟨card_G42, fun g h => mul_comm g h, hH, hK, ?_, ?_, iH, iK, qiso, ho, sqK, cyc, klein,
    noiso⟩, ?_, ?_, ?_⟩
  · intro g
    have : ∀ g : G42, (g = e42 0 0 ∨ g = e42 2 0 ∨ g = e42 0 1 ∨ g = e42 2 1) ↔
        (Multiplicative.toAdd g.1).val % 2 = 0 := by decide
    rw [Nat.even_iff]
    exact this g
  · intro g hg
    have := sqK g hg
    rw [sq] at this
    exact inv_eq_of_mul_eq_one_right this
  · intro h
    exact noiso (h G42 H1 K1 qiso)
  · intro G _ _ H K _ _ ⟨q⟩ hne
    have hi : H.index = K.index := Nat.card_congr q.toEquiv
    have mH := Subgroup.card_mul_index H
    have mK := Subgroup.card_mul_index K
    have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hc : Nat.card H = Nat.card K := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [mH, hi, mK]
    have h4 : 4 ≤ Nat.card H := by
      by_contra h
      exact hne (iso_of_card_le_three hc (by omega))
    have htop : H ≠ ⊤ := by
      intro h
      apply hne
      have h1 : K.index = 1 := by rw [← hi, h, Subgroup.index_top]
      have h2 : K = ⊤ := Subgroup.index_eq_one.1 h1
      rw [h, h2]
      exact ⟨MulEquiv.refl _⟩
    have h2 : 2 ≤ H.index := by
      have : H.index ≠ 1 := fun h => htop (Subgroup.index_eq_one.1 h)
      omega
    have := Nat.mul_le_mul h4 h2
    omega
  · rintro ⟨e, he⟩
    exact noiso ⟨(e.subgroupMap H1).trans (MulEquiv.subgroupCongr he)⟩

abbrev H2 : Subgroup G42 := Subgroup.zpowers (e42 2 0)
abbrev K2 : Subgroup G42 := Subgroup.zpowers (e42 0 1)

/-- grp.zoo.false-isomorphic-subgroups-give-isomorphic-quotients.witness -/
theorem subgroups_not_quotients :
    ((H2 : Set G42) = {e42 0 0, e42 2 0} ∧ (K2 : Set G42) = {e42 0 0, e42 0 1} ∧
      Nat.card H2 = 2 ∧ Nat.card K2 = 2 ∧ Nonempty (H2 ≃* K2) ∧
      (∀ g : G42, g ^ 2 ∈ H2) ∧ (∀ q : G42 ⧸ H2, q ^ 2 = 1) ∧ Nat.card (G42 ⧸ H2) = 4 ∧
      ¬ IsCyclic (G42 ⧸ H2) ∧ orderOf (QuotientGroup.mk' K2 (e42 1 0)) = 4 ∧
      Nonempty (G42 ⧸ K2 ≃* Multiplicative (ZMod 4)) ∧ ¬ Nonempty (G42 ⧸ H2 ≃* G42 ⧸ K2)) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal],
      Nonempty (H ≃* K) → Nonempty (G ⧸ H ≃* G ⧸ K)) ∧
    (Nonempty (AddSubgroup.zmultiples (2 : ℤ) ≃+ ℤ) ∧
      Nonempty (AddSubgroup.zmultiples (3 : ℤ) ≃+ ℤ) ∧
      Nat.card (ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) = 2 ∧
      Nat.card (ℤ ⧸ AddSubgroup.zmultiples (3 : ℤ)) = 3) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal],
      Nonempty (H ≃* K) → ¬ Nonempty (G ⧸ H ≃* G ⧸ K) → 8 ≤ Nat.card G) ∧
    ((∃ y : G42, y ^ 2 = e42 2 0) ∧ (¬ ∃ y : G42, y ^ 2 = e42 0 1) ∧
      (∀ y : G42, (y ^ 2).2 = 1)) := by
  have two : ∀ g : G42, g ^ 2 = 1 → g ≠ 1 →
      (Subgroup.zpowers g : Set G42) = {1, g} ∧ Nat.card (Subgroup.zpowers g) = 2 := by
    intro g h1 h2
    have ho : orderOf g = 2 := orderOf_eq_prime h1 h2
    refine ⟨?_, by rw [Nat.card_zpowers, ho]⟩
    ext x
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite _
    rw [SetLike.mem_coe, ← hfin.mem_powers_iff_mem_zpowers,
      hfin.mem_powers_iff_mem_range_orderOf, ho]
    simp [Finset.range_add_one, or_comm, eq_comm]
  obtain ⟨sH, cH⟩ := two (e42 2 0) (by decide) (by decide)
  obtain ⟨sK, cK⟩ := two (e42 0 1) (by decide) (by decide)
  have iso : Nonempty (H2 ≃* K2) :=
    iso_of_card_le_three (cH.trans cK.symm) (by change Nat.card (Subgroup.zpowers (e42 2 0)) ≤ 3; omega)
  have sq : ∀ g : G42, g ^ 2 ∈ H2 := by
    intro g
    have h : g ^ 2 ∈ ({1, e42 2 0} : Set G42) := by
      have : ∀ g : G42, g ^ 2 = 1 ∨ g ^ 2 = e42 2 0 := by decide
      exact this g
    rw [← sH] at h
    exact h
  have sqq : ∀ q : G42 ⧸ H2, q ^ 2 = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H2 q
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (sq g)
  have c4 : ∀ (N : Subgroup G42), Nat.card N = 2 → Nat.card (G42 ⧸ N) = 4 := by
    intro N hN
    have := Subgroup.card_mul_index N
    rw [hN, card_G42] at this
    change N.index = 4
    omega
  have cqH := c4 H2 cH
  have ncyc : ¬ IsCyclic (G42 ⧸ H2) := by
    intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G42 ⧸ H2)
    have := orderOf_dvd_of_pow_eq_one (sqq g)
    rw [hg, cqH] at this
    exact absurd this (by decide)
  have mem : ∀ g : G42, g ∈ K2 ↔ g = 1 ∨ g = e42 0 1 := by
    intro g
    rw [← SetLike.mem_coe, K2, sK]; rfl
  have o4 : orderOf (QuotientGroup.mk' K2 (e42 1 0)) = 4 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [← map_pow]
      intro h
      have := (mem _).1 ((QuotientGroup.eq_one_iff _).1 h)
      exact absurd this (by decide)
    · rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).2 ((mem _).2 (by decide))
  have cqK := c4 K2 cK
  have cyc : IsCyclic (G42 ⧸ K2) := isCyclic_of_orderOf_eq_card _ (o4.trans cqK.symm)
  have cyc4 : Nonempty (G42 ⧸ K2 ≃* Multiplicative (ZMod 4)) :=
    ⟨mulEquivOfCyclicCardEq (by rw [cqK]; simp)⟩
  have noiso : ¬ Nonempty (G42 ⧸ H2 ≃* G42 ⧸ K2) := by
    rintro ⟨e⟩
    exact ncyc (isCyclic_of_surjective e.symm e.symm.surjective)
  have z : ∀ k : ℤ, k ≠ 0 → Nonempty (AddSubgroup.zmultiples k ≃+ ℤ) := by
    intro k hk
    refine ⟨(AddEquiv.ofBijective ((zmultiplesHom (AddSubgroup.zmultiples k))
      ⟨k, AddSubgroup.mem_zmultiples k⟩) ⟨?_, ?_⟩).symm⟩
    · intro x y h
      have h' := congrArg Subtype.val h
      simp at h'
      exact h'.resolve_right hk
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨n, Subtype.ext (by simpa using hn)⟩
  have zq : ∀ k : ℕ, Nat.card (ℤ ⧸ AddSubgroup.zmultiples (k : ℤ)) = k := by
    intro k
    rw [Nat.card_congr (Int.quotientZMultiplesNatEquivZMod k).toEquiv, Nat.card_zmod]
  refine ⟨⟨sH, sK, cH, cK, iso, sq, sqq, cqH, ncyc, o4, cyc4, noiso⟩, ?_,
    ⟨z 2 (by norm_num), z 3 (by norm_num), zq 2, zq 3⟩, ?_,
    ⟨⟨e42 1 0, by decide⟩, by decide, by decide⟩⟩
  · intro h
    exact noiso (h G42 H2 K2 iso)
  · intro G _ _ H K _ _ ⟨e⟩ hne
    have hc : Nat.card H = Nat.card K := Nat.card_congr e.toEquiv
    have mH := Subgroup.card_mul_index H
    have mK := Subgroup.card_mul_index K
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hi : H.index = K.index := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [mH, hc, mK]
    have h4 : 4 ≤ H.index := by
      by_contra h
      apply hne
      exact iso_of_card_le_three (A := G ⧸ H) (B := G ⧸ K) hi (by change H.index ≤ 3; omega)
    have h2 : 2 ≤ Nat.card H := by
      by_contra h
      apply hne
      have h1 : H = ⊥ := Subgroup.eq_bot_of_card_le _ (by omega)
      have h1' : K = ⊥ := Subgroup.eq_bot_of_card_le _ (by omega)
      subst h1 h1'
      exact ⟨MulEquiv.refl _⟩
    have := Nat.mul_le_mul h2 h4
    omega

/-! ### Isomorphic subgroups of S_4 which are not conjugate -/

abbrev v1 : Perm (Fin 4) := swap 0 1 * swap 2 3
abbrev v2 : Perm (Fin 4) := swap 0 2 * swap 1 3
abbrev v3 : Perm (Fin 4) := swap 0 3 * swap 1 2
abbrev t1 : Perm (Fin 4) := swap 0 1
abbrev t2 : Perm (Fin 4) := swap 2 3

abbrev VV : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = v1 ∨ g = v2 ∨ g = v3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have : ∀ a ∈ ({1, v1, v2, v3} : Finset (Perm (Fin 4))),
        ∀ b ∈ ({1, v1, v2, v3} : Finset (Perm (Fin 4))),
        a * b ∈ ({1, v1, v2, v3} : Finset (Perm (Fin 4))) := by decide
    simpa using this a (by simpa using ha) b (by simpa using hb)
  inv_mem' := by
    intro a ha
    have : ∀ a ∈ ({1, v1, v2, v3} : Finset (Perm (Fin 4))),
        a⁻¹ ∈ ({1, v1, v2, v3} : Finset (Perm (Fin 4))) := by decide
    simpa using this a (by simpa using ha)

abbrev KK : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = t1 ∨ g = t2 ∨ g = v1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have : ∀ a ∈ ({1, t1, t2, v1} : Finset (Perm (Fin 4))),
        ∀ b ∈ ({1, t1, t2, v1} : Finset (Perm (Fin 4))),
        a * b ∈ ({1, t1, t2, v1} : Finset (Perm (Fin 4))) := by decide
    simpa using this a (by simpa using ha) b (by simpa using hb)
  inv_mem' := by
    intro a ha
    have : ∀ a ∈ ({1, t1, t2, v1} : Finset (Perm (Fin 4))),
        a⁻¹ ∈ ({1, t1, t2, v1} : Finset (Perm (Fin 4))) := by decide
    simpa using this a (by simpa using ha)

lemma klein_of (N : Subgroup (Perm (Fin 4))) (hc : Nat.card N = 4) (hs : ∀ g ∈ N, g ^ 2 = 1) :
    IsKleinFour N := by
  refine ⟨hc, ?_⟩
  have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  exact (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg =>
    orderOf_eq_prime (Subtype.ext (hs _ g.2)) hg

/-- grp.zoo.false-isomorphic-subgroups-are-conjugate.witness -/
theorem isomorphic_not_conjugate :
    ((VV : Set (Perm (Fin 4))) = {1, v1, v2, v3} ∧ (KK : Set (Perm (Fin 4))) = {1, t1, t2, v1} ∧
      IsKleinFour VV ∧ IsKleinFour KK ∧ Nonempty (VV ≃* KK) ∧ VV.Normal ∧ ¬ KK.Normal ∧
      KK ≠ VV ∧ (∀ g : Perm (Fin 4), VV.map (MulAut.conj g).toMonoidHom = VV) ∧
      (∀ e : MulAut (Perm (Fin 4)), VV.map e.toMonoidHom ≠ KK)) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), Nonempty (H ≃* K) →
      ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K) ∧
    (Nonempty (Subgroup.zpowers t1 ≃* Subgroup.zpowers v1) ∧
      Nat.card (Subgroup.zpowers t1) = 2 ∧ Nat.card (Subgroup.zpowers v1) = 2 ∧
      ¬ IsConj t1 v1 ∧
      (∀ g : Perm (Fin 4),
        (Subgroup.zpowers t1).map (MulAut.conj g).toMonoidHom ≠ Subgroup.zpowers v1)) := by
  have mV : ∀ g, g ∈ VV ↔ g = 1 ∨ g = v1 ∨ g = v2 ∨ g = v3 := fun g => Iff.rfl
  have mK : ∀ g, g ∈ KK ↔ g = 1 ∨ g = t1 ∨ g = t2 ∨ g = v1 := fun g => Iff.rfl
  have cV : Nat.card VV = 4 := by
    have h : Nat.card VV = Nat.card {g : Perm (Fin 4) // g = 1 ∨ g = v1 ∨ g = v2 ∨ g = v3} := rfl
    rw [h, Nat.card_eq_fintype_card]; decide
  have cK : Nat.card KK = 4 := by
    have h : Nat.card KK = Nat.card {g : Perm (Fin 4) // g = 1 ∨ g = t1 ∨ g = t2 ∨ g = v1} := rfl
    rw [h, Nat.card_eq_fintype_card]; decide
  have kV : IsKleinFour VV := by
    refine klein_of _ cV fun g hg => ?_
    have : ∀ g : Perm (Fin 4), (g = 1 ∨ g = v1 ∨ g = v2 ∨ g = v3) → g ^ 2 = 1 := by decide
    exact this g hg
  have kK : IsKleinFour KK := by
    refine klein_of _ cK fun g hg => ?_
    have : ∀ g : Perm (Fin 4), (g = 1 ∨ g = t1 ∨ g = t2 ∨ g = v1) → g ^ 2 = 1 := by decide
    exact this g hg
  have iso : Nonempty (VV ≃* KK) := IsKleinFour.nonempty_mulEquiv
  have nV : VV.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have : ∀ n : Perm (Fin 4), (n = 1 ∨ n = v1 ∨ n = v2 ∨ n = v3) → ∀ g : Perm (Fin 4),
        g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = v1 ∨ g * n * g⁻¹ = v2 ∨ g * n * g⁻¹ = v3 := by decide
    exact this n hn g
  have nK : ¬ KK.Normal := by
    intro h
    have := (mK _).1 (h.conj_mem t1 ((mK _).2 (Or.inr (Or.inl rfl))) (swap 1 2))
    exact absurd this (by decide)
  have ne : KK ≠ VV := fun h => nK (h ▸ nV)
  have noaut : ∀ e : MulAut (Perm (Fin 4)), VV.map e.toMonoidHom ≠ KK := by
    intro e h
    exact nK (h ▸ nV.map e.toMonoidHom e.surjective)
  have conjV : ∀ g : Perm (Fin 4), VV.map (MulAut.conj g).toMonoidHom = VV := by
    intro g
    apply Subgroup.eq_of_le_of_card_ge
    · rintro x ⟨y, hy, rfl⟩
      exact nV.conj_mem y hy g
    · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
  have o2 : ∀ g : Perm (Fin 4), g ^ 2 = 1 → g ≠ 1 → Nat.card (Subgroup.zpowers g) = 2 := by
    intro g h1 h2
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime h1 h2
  have c1 := o2 t1 (by decide) (by decide)
  have c2 := o2 v1 (by decide) (by decide)
  have nconj : ¬ IsConj t1 v1 := by
    rw [isConj_iff]; decide
  refine ⟨⟨by ext g; exact mV g, by ext g; exact mK g, kV, kK, iso, nV, nK, ne, conjV, noaut⟩,
    ?_, ⟨iso_of_card_le_three (c1.trans c2.symm) (by omega), c1, c2, nconj, ?_⟩⟩
  · intro h
    obtain ⟨g, hg⟩ := h (Perm (Fin 4)) VV KK iso
    exact noaut (MulAut.conj g) hg
  · intro g hg
    have h1 : g * t1 * g⁻¹ ∈ Subgroup.zpowers v1 := by
      rw [← hg]
      exact ⟨t1, Subgroup.mem_zpowers _, rfl⟩
    have hfin : IsOfFinOrder v1 := isOfFinOrder_of_finite _
    rw [← hfin.mem_powers_iff_mem_zpowers, hfin.mem_powers_iff_mem_range_orderOf,
      show orderOf v1 = 2 from orderOf_eq_prime (by decide) (by decide)] at h1
    have h2 : g * t1 * g⁻¹ = 1 ∨ g * t1 * g⁻¹ = v1 := by
      simpa [Finset.range_add_one, or_comm, eq_comm] using h1
    rcases h2 with h2 | h2
    · have : t1 = 1 := by
        rw [conj_eq_one_iff] at h2
        exact h2
      exact absurd this (by decide)
    · exact nconj (isConj_iff.2 ⟨g, h2⟩)

/-! ### n = 2 does not follow the pattern -/

/-- automorphisms as multiplicative permutations -/
def autEquiv (H : Type*) [Mul H] : MulAut H ≃ {σ : Perm H // ∀ x y, σ (x * y) = σ x * σ y} where
  toFun e := ⟨e.toEquiv, e.map_mul⟩
  invFun σ := { σ.1 with map_mul' := σ.2 }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- grp.zoo.false-n-two-follows-the-pattern.witness -/
theorem n_two_exceptional :
    (Nonempty (DihedralGroup 2 ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      (∀ x y : DihedralGroup 2, x * y = y * x) ∧
      Subgroup.center (DihedralGroup 2) = ⊤ ∧ Nat.card (Subgroup.center (DihedralGroup 2)) = 4 ∧
      ({x | x = 1 ∨ x = .r 1} : Set (DihedralGroup 2)) ≠ Subgroup.center (DihedralGroup 2) ∧
      Nat.card ({x | x = 1 ∨ x = .r 1} : Set (DihedralGroup 2)) = 2 ∧
      Nat.card (MulAut (DihedralGroup 2)) = 6 ∧ 2 * Nat.totient 2 = 2) ∧
    (∀ σ : Perm (DihedralGroup 2), σ 1 = 1 → ∀ x y, σ (x * y) = σ x * σ y) ∧
    (∀ x y : DihedralGroup 2, x ≠ 1 → y ≠ 1 → x ≠ y →
      orderOf x = 2 ∧ x * y ≠ 1 ∧ x * y ≠ x ∧ x * y ≠ y) ∧
    (∀ (n : ℕ) (i : ZMod n), Commute (DihedralGroup.sr i) (DihedralGroup.r 1) ↔
      (DihedralGroup.r 1 : DihedralGroup n) ^ 2 = 1) ∧
    (∀ n : ℕ, 3 ≤ n → (DihedralGroup.r 1 : DihedralGroup n) ^ 2 ≠ 1) ∧
    ((DihedralGroup.r 1 : DihedralGroup 2) ^ 2 = 1 ∧
      ∀ i : ZMod 2, DihedralGroup.sr i ∈ Subgroup.center (DihedralGroup 2)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ ψ : MulAut (DihedralGroup n),
      orderOf (ψ (.r 1)) = n ∧ ∀ i : ZMod n, ψ (.r 1) ≠ .sr i) ∧
    (∃ ψ : MulAut (DihedralGroup 2), ψ (.r 1) = .sr 0) := by
  have comm : ∀ x y : DihedralGroup 2, x * y = y * x := by decide
  have ctr : Subgroup.center (DihedralGroup 2) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_center_iff]
    exact fun g => comm g x
  have card4 : Nat.card (DihedralGroup 2) = 4 := by rw [DihedralGroup.nat_card]
  have perm : ∀ σ : Perm (DihedralGroup 2), σ 1 = 1 → ∀ x y, σ (x * y) = σ x * σ y := by
    decide +kernel
  have rsq : ∀ n : ℕ, 3 ≤ n → (DihedralGroup.r 1 : DihedralGroup n) ^ 2 ≠ 1 := by
    intro n hn h
    have h1 := orderOf_dvd_of_pow_eq_one h
    rw [DihedralGroup.orderOf_r_one] at h1
    have := Nat.le_of_dvd two_pos h1
    omega
  refine ⟨⟨?_, comm, ctr, by rw [ctr, Subgroup.card_top, card4], ?_, ?_, ?_, by decide⟩, perm, ?_,
    ?_, rsq, ⟨by decide, ?_⟩, ?_, ?_⟩
  · exact IsKleinFour.nonempty_mulEquiv
  · intro h
    have h1 : (DihedralGroup.sr 0 : DihedralGroup 2) ∈
        ({x | x = 1 ∨ x = .r 1} : Set (DihedralGroup 2)) := by
      rw [h, ctr]; trivial
    exact absurd h1 (show ¬ ((DihedralGroup.sr 0 : DihedralGroup 2) = 1 ∨
      (DihedralGroup.sr 0 : DihedralGroup 2) = .r 1) by decide)
  · have h : Nat.card ({x | x = 1 ∨ x = .r 1} : Set (DihedralGroup 2)) =
        Nat.card {x : DihedralGroup 2 // x = 1 ∨ x = .r 1} := rfl
    rw [h, Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr (autEquiv _), Nat.card_eq_fintype_card]
    decide +kernel
  · intro x y hx hy hxy
    have : ∀ x y : DihedralGroup 2, x ≠ 1 → y ≠ 1 → x ≠ y →
        x ^ 2 = 1 ∧ x * y ≠ 1 ∧ x * y ≠ x ∧ x * y ≠ y := by decide
    obtain ⟨h1, h2⟩ := this x y hx hy hxy
    exact ⟨orderOf_eq_prime h1 hx, h2⟩
  · intro n i
    rw [commute_iff_eq, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, sq,
      DihedralGroup.r_mul_r, DihedralGroup.one_def, DihedralGroup.sr.injEq,
      DihedralGroup.r.injEq]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  · intro i
    rw [ctr]; trivial
  · intro n hn ψ
    have h1 : orderOf (ψ (.r 1)) = n := by rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one]
    refine ⟨h1, fun i h => ?_⟩
    rw [h, DihedralGroup.orderOf_sr] at h1
    omega
  · have h := perm (swap (.r 1) (.sr 0)) (by decide)
    exact ⟨{ swap (DihedralGroup.r 1 : DihedralGroup 2) (.sr 0) with map_mul' := h },
      swap_apply_left _ _⟩

/-! ### A group which is a union of three proper subgroups -/

abbrev V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- grp.zoo.false-no-group-is-a-union-of-proper-subgroups.witness -/
theorem union_of_proper_subgroups :
    let a : V4 := (Multiplicative.ofAdd 1, 1)
    let b : V4 := (1, Multiplicative.ofAdd 1)
    (IsKleinFour V4 ∧
      (∀ g : V4, g ∈ Subgroup.zpowers a ∨ g ∈ Subgroup.zpowers b ∨
        g ∈ Subgroup.zpowers (a * b)) ∧
      Nat.card (Subgroup.zpowers a) = 2 ∧ Nat.card (Subgroup.zpowers b) = 2 ∧
      Nat.card (Subgroup.zpowers (a * b)) = 2 ∧ Subgroup.zpowers a ≠ ⊤ ∧
      Subgroup.zpowers b ≠ ⊤ ∧ Subgroup.zpowers (a * b) ≠ ⊤) ∧
    (¬ ∀ (G : Type) [Group G] (s : Finset (Subgroup G)), (∀ H ∈ s, H ≠ ⊤) →
      ¬ ∀ g : G, ∃ H ∈ s, g ∈ H) ∧
    (∀ (G : Type*) [Group G] (H L : Subgroup G), H ≤ L → (H : Set G) ∪ L = L) ∧
    (∀ (G : Type*) [Group G] (H L : Subgroup G) (h l : G), h ∈ H → h ∉ L → l ∈ L → l ∉ H →
      h * l ∉ H ∧ h * l ∉ L) ∧
    (a ∈ Subgroup.zpowers a ∧ a ∉ Subgroup.zpowers b ∧ b ∈ Subgroup.zpowers b ∧
      b ∉ Subgroup.zpowers a ∧ a * b ∈ Subgroup.zpowers (a * b)) := by
  intro a b
  have o : ∀ g : V4, g ≠ 1 → orderOf g = 2 := by
    intro g hg
    have : ∀ g : V4, g ^ 2 = 1 := by decide
    exact orderOf_eq_prime (this g) hg
  have mem : ∀ x g : V4, x ≠ 1 → (g ∈ Subgroup.zpowers x ↔ g = 1 ∨ g = x) := by
    intro x g hx
    have hfin : IsOfFinOrder x := isOfFinOrder_of_finite _
    rw [← hfin.mem_powers_iff_mem_zpowers, hfin.mem_powers_iff_mem_range_orderOf, o x hx]
    simp [Finset.range_add_one, or_comm, eq_comm]
  have ha : a ≠ 1 := by decide
  have hb : b ≠ 1 := by decide
  have hab : a * b ≠ 1 := by decide
  have card4 : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have c : ∀ x : V4, x ≠ 1 → Nat.card (Subgroup.zpowers x) = 2 := fun x hx => by
    rw [Nat.card_zpowers, o x hx]
  have pr : ∀ x : V4, x ≠ 1 → Subgroup.zpowers x ≠ ⊤ := by
    intro x hx h
    have := c x hx
    rw [h, Subgroup.card_top, card4] at this
    omega
  have cover : ∀ g : V4, g ∈ Subgroup.zpowers a ∨ g ∈ Subgroup.zpowers b ∨
      g ∈ Subgroup.zpowers (a * b) := by
    intro g
    rw [mem _ _ ha, mem _ _ hb, mem _ _ hab]
    have : ∀ g : V4, (g = 1 ∨ g = (Multiplicative.ofAdd 1, 1)) ∨
        (g = 1 ∨ g = (1, Multiplicative.ofAdd 1)) ∨
        (g = 1 ∨ g = (Multiplicative.ofAdd 1, 1) * (1, Multiplicative.ofAdd 1)) := by decide
    exact this g
  have klein : IsKleinFour V4 := by
    refine ⟨card4, ?_⟩
    exact (Monoid.exponent_eq_prime_iff Nat.prime_two).2 o
  refine ⟨⟨klein, cover, c a ha, c b hb, c _ hab, pr a ha, pr b hb, pr _ hab⟩, ?_, ?_, ?_,
    Subgroup.mem_zpowers _, ?_, Subgroup.mem_zpowers _, ?_, Subgroup.mem_zpowers _⟩
  · intro h
    classical
    refine h V4 {Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers (a * b)} ?_ ?_
    · intro H hH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl
      exacts [pr a ha, pr b hb, pr _ hab]
    · intro g
      rcases cover g with h | h | h
      · exact ⟨_, by simp, h⟩
      · exact ⟨Subgroup.zpowers b, by simp, h⟩
      · exact ⟨Subgroup.zpowers (a * b), by simp, h⟩
  · intro G _ H L h
    exact Set.union_eq_self_of_subset_left h
  · intro G _ H L h l hH hL lL lH
    constructor
    · intro x
      exact lH ((H.mul_mem_cancel_left hH).1 x)
    · intro x
      exact hL ((L.mul_mem_cancel_right lL).1 x)
  · rw [mem _ _ hb]; decide
  · rw [mem _ _ ha]; decide

end Arche.Lessons.Sol.L8.B3
