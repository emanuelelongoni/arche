import Mathlib

/-!
Certificates for the worked solutions of the exercises
`x.tech.define-on-generators-and-check-relations.14, .15` and
`x.tech.define-the-smallest-such-object.01` to `.06`.
-/

namespace Arche.Lessons.Sol.L8.B67

open DihedralGroup

/-! ### Homomorphisms out of a dihedral group -/

/-- Elements `ρ`, `s` satisfying the dihedral relations give a homomorphism from `D_n`. -/
theorem exists_dihedral_hom {H : Type*} [Group H] (n : ℕ) [NeZero n] (ρ s : H)
    (hρ : ρ ^ n = 1) (hs : s * s = 1) (hsr : s * ρ * s = ρ⁻¹) :
    ∃ f : DihedralGroup n →* H, (∀ i : ZMod n, f (r i) = ρ ^ i.val) ∧
      (∀ i : ZMod n, f (sr i) = s * ρ ^ i.val) := by
  have hmod : ∀ a : ℕ, ρ ^ (a % n) = ρ ^ a := fun a => (pow_eq_pow_mod a hρ).symm
  have hadd : ∀ i j : ZMod n, ρ ^ (i + j).val = ρ ^ i.val * ρ ^ j.val := by
    intro i j
    rw [ZMod.val_add, hmod, pow_add]
  have hsub : ∀ i j : ZMod n, ρ ^ (j - i).val = (ρ ^ i.val)⁻¹ * ρ ^ j.val := by
    intro i j
    have h := hadd i (j - i)
    rw [add_sub_cancel] at h
    rw [h, inv_mul_cancel_left]
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hconj : ∀ k : ℕ, s * ρ ^ k * s = (ρ ^ k)⁻¹ := by
    intro k
    have h := conj_pow (i := k) (a := s) (b := ρ)
    rw [hs', hsr, inv_pow] at h
    exact h.symm
  have hpass : ∀ k : ℕ, ρ ^ k * s = s * (ρ ^ k)⁻¹ := by
    intro k
    rw [← hconj k, ← mul_assoc, ← mul_assoc, hs, one_mul]
  have hpass' : ∀ k : ℕ, s * ρ ^ k = (ρ ^ k)⁻¹ * s := by
    intro k
    rw [← hconj k, mul_assoc (s * ρ ^ k), hs, mul_one]
  let F : DihedralGroup n → H := fun x => match x with
    | .r i => ρ ^ i.val
    | .sr i => s * ρ ^ i.val
  refine ⟨MonoidHom.mk' F ?_, fun _ => rfl, fun _ => rfl⟩
  rintro (i | i) (j | j)
  · show ρ ^ (i + j).val = ρ ^ i.val * ρ ^ j.val
    exact hadd i j
  · show s * ρ ^ (j - i).val = ρ ^ i.val * (s * ρ ^ j.val)
    rw [hsub, ← mul_assoc, ← mul_assoc, hpass]
  · show s * ρ ^ (i + j).val = s * ρ ^ i.val * ρ ^ j.val
    rw [hadd, mul_assoc]
  · show ρ ^ (j - i).val = s * ρ ^ i.val * (s * ρ ^ j.val)
    rw [hsub, hpass', mul_assoc, ← mul_assoc s s, hs, one_mul]

/-- `x.tech.define-on-generators-and-check-relations.14.solution`. -/
theorem two_involutions {G : Type*} [Group G] [Finite G] (s t : G) (hst : s ≠ t)
    (hs : orderOf s = 2) (ht : orderOf t = 2) (hgen : Subgroup.closure ({s, t} : Set G) = ⊤) :
    2 ≤ orderOf (s * t) ∧ Nat.card G = 2 * orderOf (s * t) ∧
    (3 ≤ orderOf (s * t) → Nonempty (G ≃* DihedralGroup (orderOf (s * t)))) ∧
    (orderOf (s * t) = 2 →
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  have hs2 : s * s = 1 := by rw [← pow_two, ← hs, pow_orderOf_eq_one]
  have ht2 : t * t = 1 := by rw [← pow_two, ← ht, pow_orderOf_eq_one]
  have hs1 : s ≠ 1 := by
    intro h; rw [h, orderOf_one] at hs; omega
  have ht1 : t ≠ 1 := by
    intro h; rw [h, orderOf_one] at ht; omega
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
  generalize hn : orderOf (s * t) = n
  have hn0 : 0 < n := hn ▸ orderOf_pos (s * t)
  have hn1 : n ≠ 1 := by
    intro h
    rw [h, orderOf_eq_one_iff] at hn
    apply hst
    rw [eq_inv_of_mul_eq_one_left hn, hti]
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hρ : (s * t) ^ n = 1 := hn ▸ pow_orderOf_eq_one (s * t)
  have hsr : s * (s * t) * s = (s * t)⁻¹ := by
    rw [mul_inv_rev, hsi, hti, ← mul_assoc s s, hs2, one_mul]
  obtain ⟨f, hfr, hfs⟩ := exists_dihedral_hom n (s * t) s hρ hs2 hsr
  have hnot : ∀ k : ℕ, (s * t) ^ k ≠ s := by
    intro k hk
    have hc : Commute s (s * t) := by
      have h : Commute ((s * t) ^ k) (s * t) := Commute.pow_self _ _
      rwa [hk] at h
    have h1 : s * t = (s * t)⁻¹ := by
      rw [← hsr, hc.eq, mul_assoc (s * t), hs2, mul_one]
    have h2 : (s * t) ^ 2 = 1 := by
      rw [pow_two]
      nth_rewrite 2 [h1]
      exact mul_inv_cancel _
    have h3 : n ∣ 2 := hn ▸ orderOf_dvd_of_pow_eq_one h2
    have h4 : n = 2 := le_antisymm (Nat.le_of_dvd (by omega) h3) hn2
    have h5 : (s * t) ^ k = (s * t) ^ (k % 2) := pow_eq_pow_mod k h2
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h, pow_zero] at h5
      exact hs1 (hk.symm.trans h5)
    · rw [h, pow_one] at h5
      have : s * t = s * 1 := by rw [mul_one, ← h5, hk]
      exact ht1 (mul_left_cancel this)
  have hinjpow : ∀ i j : ZMod n, (s * t) ^ i.val = (s * t) ^ j.val → i = j := by
    intro i j h
    apply ZMod.val_injective n
    exact pow_injOn_Iio_orderOf (x := s * t) (by simpa [hn] using ZMod.val_lt i)
      (by simpa [hn] using ZMod.val_lt j) h
  have hcross : ∀ i j : ZMod n, (s * t) ^ i.val ≠ s * (s * t) ^ j.val := by
    intro i j h
    have h1 : s = (s * t) ^ i.val * ((s * t) ^ j.val)⁻¹ := eq_mul_inv_of_mul_eq h.symm
    have h2 : s ∈ Subgroup.zpowers (s * t) := by
      have h3 := mul_mem (pow_mem (Subgroup.mem_zpowers (s * t)) i.val)
        (inv_mem (pow_mem (Subgroup.mem_zpowers (s * t)) j.val))
      rwa [← h1] at h3
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.mpr h2)
    exact hnot k hk
  have hinj : Function.Injective f := by
    rintro (i | i) (j | j) h
    · rw [hfr, hfr] at h; rw [hinjpow i j h]
    · rw [hfr, hfs] at h; exact absurd h (hcross i j)
    · rw [hfs, hfr] at h; exact absurd h.symm (hcross j i)
    · rw [hfs, hfs] at h; rw [hinjpow i j (mul_left_cancel h)]
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    have hsm : s ∈ f.range := ⟨sr 0, by rw [hfs, ZMod.val_zero, pow_zero, mul_one]⟩
    have hρm : s * t ∈ f.range := by
      refine ⟨r 1, ?_⟩
      have : Fact (1 < n) := ⟨by omega⟩
      rw [hfr, ZMod.val_one, pow_one]
    have htm : t ∈ f.range := by
      have h := mul_mem hsm hρm
      rwa [← mul_assoc, hs2, one_mul] at h
    rintro x (rfl | rfl)
    · exact hsm
    · exact htm
  let e : DihedralGroup n ≃* G := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨hn2, ?_, fun _ => ⟨e.symm⟩, ?_⟩
  · rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  · intro h
    subst h
    obtain ⟨k⟩ : Nonempty (DihedralGroup 2 ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
      IsKleinFour.nonempty_mulEquiv
    exact ⟨e.symm.trans (k.trans (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)))⟩

/-! ### Automorphisms of `D_n` -/

/-- The map `r^x ↦ r^{ix}`, `r^x s ↦ r^{ix+j} s`. In Mathlib `sr y = s r^y = r^{-y} s`. -/
def aff {n : ℕ} (i j : ZMod n) : DihedralGroup n →* DihedralGroup n :=
  MonoidHom.mk' (fun x => match x with
    | .r a => .r (i * a)
    | .sr a => .sr (i * a - j)) (by
    rintro (a | a) (b | b)
    · show r (i * (a + b)) = r (i * a) * r (i * b)
      rw [r_mul_r, mul_add]
    · show sr (i * (b - a) - j) = r (i * a) * sr (i * b - j)
      rw [r_mul_sr]; congr 1; ring
    · show sr (i * (a + b) - j) = sr (i * a - j) * r (i * b)
      rw [sr_mul_r]; congr 1; ring
    · show r (i * (b - a)) = sr (i * a - j) * sr (i * b - j)
      rw [sr_mul_sr]; congr 1; ring)

@[simp] theorem aff_r {n : ℕ} (i j a : ZMod n) : aff i j (r a) = r (i * a) := rfl
@[simp] theorem aff_sr {n : ℕ} (i j a : ZMod n) : aff i j (sr a) = sr (i * a - j) := rfl

theorem dihedral_hom_ext {n : ℕ} [NeZero n] {H : Type*} [Group H] {f g : DihedralGroup n →* H}
    (h1 : f (r 1) = g (r 1)) (h2 : f (sr 0) = g (sr 0)) : f = g := by
  have hr : ∀ a : ZMod n, f (r a) = g (r a) := by
    intro a
    have : (r a : DihedralGroup n) = r 1 ^ a.val := by
      rw [r_one_pow, ZMod.natCast_zmod_val]
    rw [this, map_pow, map_pow, h1]
  ext x
  cases x with
  | r a => exact hr a
  | sr a =>
    have : (sr a : DihedralGroup n) = sr 0 * r a := by rw [sr_mul_r, zero_add]
    rw [this, map_mul, map_mul, h2, hr]

theorem r_zpow' {n : ℕ} (i : ℤ) : (r 1 : DihedralGroup n) ^ i = r (i : ZMod n) := r_one_zpow i

theorem aff_bij_iff {n : ℕ} [NeZero n] (i j : ZMod n) :
    Function.Bijective (aff i j) ↔ IsUnit i := by
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro h
    have hi : Function.Injective (fun a : ZMod n => i * a) := by
      intro a b hab
      have : aff i j (r a) = aff i j (r b) := by
        rw [aff_r, aff_r]; exact congrArg r hab
      exact r.inj (h this)
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hi) 1
    exact IsUnit.of_mul_eq_one a ha
  · intro hi
    rintro (a | a) (b | b) h
    · rw [aff_r, aff_r] at h
      rw [hi.mul_left_cancel (r.inj h)]
    · rw [aff_r, aff_sr] at h; cases h
    · rw [aff_sr, aff_r] at h; cases h
    · rw [aff_sr, aff_sr] at h
      rw [hi.mul_left_cancel (sub_left_injective (sr.inj h))]

theorem card_range_aff {n : ℕ} [NeZero n] (i : ℤ) (j : ZMod n) :
    Nat.card (aff (i : ZMod n) j).range = 2 * n / Int.gcd i n := by
  let A := AddSubgroup.zmultiples (i : ZMod n)
  have hA : ∀ x, x ∈ A ↔ ∃ a : ZMod n, (i : ZMod n) * a = x := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ZMod n), by simp [mul_comm]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨(a.val : ℤ), ?_⟩
      simp [mul_comm]
  have e : (aff (i : ZMod n) j).range ≃ A ⊕ A := by
    refine
      { toFun := fun y => match h : y.1 with
          | .r x => .inl ⟨x, by
              obtain ⟨z, hz⟩ := y.2
              rw [h] at hz
              cases z with
              | r a => exact (hA _).2 ⟨a, r.inj hz⟩
              | sr a => cases hz⟩
          | .sr x => .inr ⟨x + j, by
              obtain ⟨z, hz⟩ := y.2
              rw [h] at hz
              cases z with
              | r a => cases hz
              | sr a =>
                refine (hA _).2 ⟨a, ?_⟩
                have := sr.inj hz
                rw [← this]; ring⟩
        invFun := fun z => match z with
          | .inl x => ⟨r x.1, by
              obtain ⟨a, ha⟩ := (hA _).1 x.2
              exact ⟨r a, by rw [aff_r, ha]⟩⟩
          | .inr x => ⟨sr (x.1 - j), by
              obtain ⟨a, ha⟩ := (hA _).1 x.2
              exact ⟨sr a, by rw [aff_sr, ha]⟩⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨y, hy⟩
      cases y with
      | r x => rfl
      | sr x => exact Subtype.ext (congrArg sr (add_sub_cancel_right x j))
    · rintro (x | x)
      · rfl
      · exact congrArg Sum.inr (Subtype.ext (sub_add_cancel x.1 j))
  have hcard : Nat.card A = n / Int.gcd i n := by
    have h : addOrderOf (i : ZMod n) = addOrderOf (i.natAbs : ZMod n) := by
      rcases Int.natAbs_eq i with h | h
      · conv_lhs => rw [h, Int.cast_natCast]
      · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, addOrderOf_neg]
    rw [Nat.card_zmultiples, h, ZMod.addOrderOf_coe _ (NeZero.ne n), Int.gcd_comm]
    rfl
  rw [Nat.card_congr e, Nat.card_sum, hcard, ← two_mul, Nat.mul_div_assoc]
  exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right i n)

theorem card_dihedral_end (n : ℕ) [NeZero n] :
    Nat.card (DihedralGroup n →* DihedralGroup n) =
      Fintype.card {p : DihedralGroup n × DihedralGroup n //
        p.1 ^ n = 1 ∧ p.2 * p.2 = 1 ∧ p.2 * p.1 * p.2 = p.1⁻¹} := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨(f (r 1), f (sr 0)), ?_, ?_, ?_⟩) ⟨?_, ?_⟩)
  · show f (r 1) ^ n = 1
    rw [← map_pow, r_one_pow_n, map_one]
  · show f (sr 0) * f (sr 0) = 1
    rw [← map_mul, sr_mul_self, map_one]
  · show f (sr 0) * f (r 1) * f (sr 0) = (f (r 1))⁻¹
    rw [← map_mul, ← map_mul, ← map_inv, sr_mul_r, sr_mul_sr, inv_r, zero_add, zero_sub]
  · intro f g h
    have h' := Subtype.ext_iff.1 h
    exact dihedral_hom_ext (congrArg Prod.fst h') (congrArg Prod.snd h')
  · rintro ⟨⟨a, b⟩, h1, h2, h3⟩
    obtain ⟨f, hfr, hfs⟩ := exists_dihedral_hom n a b h1 h2 h3
    refine ⟨f, Subtype.ext (Prod.ext ?_ ?_)⟩
    · show f (r 1) = a
      rw [hfr, ZMod.val_one_eq_one_mod]
      conv_rhs => rw [← pow_one a]
      exact (pow_eq_pow_mod 1 h1).symm
    · show f (sr 0) = b
      rw [hfs, ZMod.val_zero, pow_zero, mul_one]

/-- `x.tech.define-on-generators-and-check-relations.15.solution`. -/
theorem dihedral_endomorphisms (n : ℕ) (hn : 3 ≤ n) :
    -- (a), (b): existence, the criterion, the size of the image, the number of maps
    (∀ i j : ℤ, ∃ f : DihedralGroup n →* DihedralGroup n,
      f (r 1) = r 1 ^ i ∧ f (sr 0) = r 1 ^ j * sr 0) ∧
    (∀ (i j : ℤ) (f : DihedralGroup n →* DihedralGroup n),
      f (r 1) = r 1 ^ i → f (sr 0) = r 1 ^ j * sr 0 →
      (Function.Bijective f ↔ Int.gcd i n = 1) ∧
      (Function.Surjective f ↔ Int.gcd i n = 1) ∧
      Nat.card f.range = 2 * n / Int.gcd i n) ∧
    Function.Injective (fun p : ZMod n × ZMod n => aff p.1 p.2) ∧
    -- (c): every automorphism, and the order
    (∀ α : MulAut (DihedralGroup n), ∃ (i : (ZMod n)ˣ) (j : ZMod n),
      α.toMonoidHom = aff (i : ZMod n) j) ∧
    Nat.card (MulAut (DihedralGroup n)) = n * Nat.totient n ∧
    -- (d): composition, the affine group of `ZMod n`, the holomorph
    (∀ i j k l : ZMod n, (aff i j).comp (aff k l) = aff (i * k) (i * l + j)) ∧
    (∃ Φ : MulAut (DihedralGroup n) →* Equiv.Perm (ZMod n), Function.Injective Φ ∧
      (∀ (α : MulAut (DihedralGroup n)) (i j : ZMod n), α.toMonoidHom = aff i j →
        ∀ x, Φ α x = i * x + j) ∧
      (∀ σ : Equiv.Perm (ZMod n), σ ∈ Φ.range ↔
        ∃ (u : (ZMod n)ˣ) (j : ZMod n), ∀ x, σ x = u * x + j)) ∧
    Nonempty (MulAut (DihedralGroup n) ≃*
      Multiplicative (ZMod n) ⋊[MonoidHom.id (MulAut (Multiplicative (ZMod n)))]
        MulAut (Multiplicative (ZMod n))) ∧
    -- the closing remarks: inner automorphisms (here `r k * sr 0` is `r ^ k * s`)
    (∀ k : ZMod n, (MulAut.conj (r k)).toMonoidHom = aff 1 (2 * k)) ∧
    (∀ k : ZMod n, (MulAut.conj (sr k)).toMonoidHom = aff (-1) (-(2 * k))) ∧
    (∀ k : ZMod n, (MulAut.conj (r k * sr 0)).toMonoidHom = aff (-1) (2 * k)) ∧
    (∀ α : MulAut (DihedralGroup n), α ∈ (MulAut.conj : DihedralGroup n →* _).range ↔
      ∃ i j : ZMod n, (i = 1 ∨ i = -1) ∧ (∃ m, j = 2 * m) ∧ α.toMonoidHom = aff i j) ∧
    (Even n ∨ (Odd n ∧ 5 ≤ n) →
      ∃ α : MulAut (DihedralGroup n), α ∉ (MulAut.conj : DihedralGroup n →* _).range) ∧
    -- other endomorphisms, and the counts
    (∃ f : DihedralGroup n →* DihedralGroup n, ∀ i j : ZMod n, f ≠ aff i j) ∧
    (∀ f : DihedralGroup n →* DihedralGroup n, (∀ i j : ZMod n, f ≠ aff i j) →
      (∃ c, f (r 1) = sr c) ∨ (∃ c, f (sr 0) = r c)) ∧
    Nat.card (DihedralGroup 3 →* DihedralGroup 3) = 10 ∧
    Nat.card (DihedralGroup 4 →* DihedralGroup 4) = 36 ∧
    Nat.card (DihedralGroup 5 →* DihedralGroup 5) = 26 ∧
    Nat.card (DihedralGroup 6 →* DihedralGroup 6) = 64 := by
  have : NeZero n := ⟨by omega⟩
  have hgen : ∀ (i j : ℤ) (f : DihedralGroup n →* DihedralGroup n),
      f (r 1) = r 1 ^ i → f (sr 0) = r 1 ^ j * sr 0 → f = aff (i : ZMod n) (j : ZMod n) := by
    intro i j f h1 h2
    apply dihedral_hom_ext
    · rw [h1, aff_r, mul_one, r_zpow']
    · rw [h2, aff_sr, r_zpow', r_mul_sr, mul_zero]
  have hunit : ∀ i : ℤ, IsUnit (i : ZMod n) ↔ Int.gcd i n = 1 := by
    intro i
    rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  have hinj2 : ∀ i j k l : ZMod n, aff i j = aff k l → i = k ∧ j = l := by
    intro i j k l h
    have h1 := DFunLike.congr_fun h (r 1)
    have h2 := DFunLike.congr_fun h (sr 0)
    rw [aff_r, aff_r, mul_one, mul_one] at h1
    rw [aff_sr, aff_sr, mul_zero, mul_zero, zero_sub, zero_sub] at h2
    exact ⟨r.inj h1, neg_injective (sr.inj h2)⟩
  have hex : ∀ α : MulAut (DihedralGroup n), ∃ (i : (ZMod n)ˣ) (j : ZMod n),
      α.toMonoidHom = aff (i : ZMod n) j := by
    intro α
    have hord : orderOf (α (r 1)) = n := by
      rw [MulEquiv.orderOf_eq, orderOf_r_one]
    have h1 : ∃ i : ZMod n, α (r 1) = r i := by
      cases h : α (r 1) with
      | r i => exact ⟨i, rfl⟩
      | sr i => rw [h, orderOf_sr] at hord; omega
    obtain ⟨i, hi⟩ := h1
    have h2 : ∃ c : ZMod n, α (sr 0) = sr c := by
      cases h : α (sr 0) with
      | sr c => exact ⟨c, rfl⟩
      | r c =>
        have hall : ∀ x, ∃ y : ZMod n, α x = r y := by
          intro x
          cases x with
          | r a =>
            refine ⟨i * a.val, ?_⟩
            have : (r a : DihedralGroup n) = r 1 ^ a.val := by
              rw [r_one_pow, ZMod.natCast_zmod_val]
            rw [this, map_pow, hi, r_pow]
          | sr a =>
            have : (sr a : DihedralGroup n) = sr 0 * r 1 ^ a.val := by
              rw [r_one_pow, ZMod.natCast_zmod_val, sr_mul_r, zero_add]
            refine ⟨c + i * a.val, ?_⟩
            rw [this, map_mul, map_pow, h, hi, r_pow, r_mul_r]
        obtain ⟨x, hx⟩ := α.surjective (sr 0)
        obtain ⟨y, hy⟩ := hall x
        rw [hx] at hy
        cases hy
    obtain ⟨c, hc⟩ := h2
    have heq : α.toMonoidHom = aff i (-c) := by
      apply dihedral_hom_ext
      · rw [aff_r, mul_one]; exact hi
      · rw [aff_sr, mul_zero, zero_sub, neg_neg]; exact hc
    have hu : IsUnit i := by
      rw [← aff_bij_iff i (-c), ← heq]
      exact α.bijective
    exact ⟨hu.unit, -c, heq⟩
  have haut : ∀ (u : (ZMod n)ˣ) (j : ZMod n), ∃ α : MulAut (DihedralGroup n),
      α.toMonoidHom = aff (u : ZMod n) j := by
    intro u j
    exact ⟨MulEquiv.ofBijective (aff (u : ZMod n) j) ((aff_bij_iff _ _).2 u.isUnit),
      MonoidHom.ext fun _ => rfl⟩
  choose A hA using haut
  have hAbij : Function.Bijective (fun p : (ZMod n)ˣ × ZMod n => A p.1 p.2) := by
    constructor
    · rintro ⟨i, j⟩ ⟨k, l⟩ h
      have h' : aff (i : ZMod n) j = aff (k : ZMod n) l := by
        rw [← hA, ← hA]; exact congrArg MulEquiv.toMonoidHom h
      obtain ⟨h1, h2⟩ := hinj2 _ _ _ _ h'
      rw [Units.ext h1, h2]
    · intro α
      obtain ⟨i, j, h⟩ := hex α
      refine ⟨(i, j), ?_⟩
      apply MulEquiv.toMonoidHom_injective
      exact (hA i j).trans h.symm
  let E := Equiv.ofBijective _ hAbij
  have hcomp : ∀ i j k l : ZMod n, (aff i j).comp (aff k l) = aff (i * k) (i * l + j) := by
    intro i j k l
    apply dihedral_hom_ext
    · simp only [MonoidHom.comp_apply, aff_r, mul_one]
    · simp only [MonoidHom.comp_apply, aff_sr]
      congr 1; ring
  have hAmul : ∀ i j k l, A i j * A k l = A (i * k) (i * l + j) := by
    intro i j k l
    apply MulEquiv.toMonoidHom_injective
    have : (A i j * A k l).toMonoidHom = (A i j).toMonoidHom.comp (A k l).toMonoidHom := rfl
    rw [this, hA, hA, hA, hcomp, Units.val_mul]
  have hEA : ∀ u j, E.symm (A u j) = (u, j) := fun u j => E.symm_apply_apply (u, j)
  have hAE : ∀ α, A (E.symm α).1 (E.symm α).2 = α := fun α => E.apply_symm_apply α
  have hr : ∀ k : ZMod n, (MulAut.conj (r k)).toMonoidHom = aff 1 (2 * k) := by
    intro k
    apply dihedral_hom_ext
    · change r k * r 1 * (r k)⁻¹ = aff 1 (2 * k) (r 1)
      rw [aff_r, inv_r, r_mul_r, r_mul_r]; congr 1; ring
    · change r k * sr 0 * (r k)⁻¹ = aff 1 (2 * k) (sr 0)
      rw [aff_sr, inv_r, r_mul_sr, sr_mul_r]; congr 1; ring
  have hs : ∀ k : ZMod n, (MulAut.conj (sr k)).toMonoidHom = aff (-1) (-(2 * k)) := by
    intro k
    apply dihedral_hom_ext
    · change sr k * r 1 * (sr k)⁻¹ = aff (-1) (-(2 * k)) (r 1)
      rw [aff_r, inv_sr, sr_mul_r, sr_mul_sr]; congr 1; ring
    · change sr k * sr 0 * (sr k)⁻¹ = aff (-1) (-(2 * k)) (sr 0)
      rw [aff_sr, inv_sr, sr_mul_sr, r_mul_sr]; congr 1; ring
  have hrs : ∀ k : ZMod n, (MulAut.conj (r k * sr 0)).toMonoidHom = aff (-1) (2 * k) := by
    intro k
    rw [r_mul_sr, zero_sub, hs]
    congr 1; ring
  have hinner : ∀ α : MulAut (DihedralGroup n),
      α ∈ (MulAut.conj : DihedralGroup n →* _).range ↔
      ∃ i j : ZMod n, (i = 1 ∨ i = -1) ∧ (∃ m, j = 2 * m) ∧ α.toMonoidHom = aff i j := by
    intro α
    constructor
    · rintro ⟨g, rfl⟩
      cases g with
      | r k => exact ⟨1, 2 * k, Or.inl rfl, ⟨k, rfl⟩, hr k⟩
      | sr k => exact ⟨-1, -(2 * k), Or.inr rfl, ⟨-k, by ring⟩, hs k⟩
    · rintro ⟨i, j, hi, ⟨m, hm⟩, h⟩
      rcases hi with rfl | rfl
      · refine ⟨r m, MulEquiv.toMonoidHom_injective ?_⟩
        rw [hr, h, hm]
      · refine ⟨sr (-m), MulEquiv.toMonoidHom_injective ?_⟩
        rw [hs, h, hm, mul_neg, neg_neg]
  have hnotinner : Even n ∨ (Odd n ∧ 5 ≤ n) →
      ∃ α : MulAut (DihedralGroup n), α ∉ (MulAut.conj : DihedralGroup n →* _).range := by
    have : Fact (1 < n) := ⟨by omega⟩
    rintro (he | ⟨ho, h5⟩)
    · refine ⟨A 1 1, fun hc => ?_⟩
      obtain ⟨i, j, -, ⟨m, hm⟩, h⟩ := (hinner _).1 hc
      rw [hA] at h
      obtain ⟨-, h2⟩ := hinj2 _ _ _ _ h
      rw [hm] at h2
      have h3 := congrArg (ZMod.castHom (even_iff_two_dvd.1 he) (ZMod 2)) h2
      rw [map_one, map_mul, map_ofNat] at h3
      have h4 : (2 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul] at h3
      exact one_ne_zero h3
    · have h2u : IsUnit ((2 : ℕ) : ZMod n) :=
        (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 ho)
      refine ⟨A h2u.unit 0, fun hc => ?_⟩
      obtain ⟨i, j, hi, -, h⟩ := (hinner _).1 hc
      rw [hA] at h
      obtain ⟨h1, -⟩ := hinj2 _ _ _ _ h
      rw [IsUnit.unit_spec] at h1
      have hne : ∀ k : ℕ, 0 < k → k < n → (k : ZMod n) ≠ 0 := by
        intro k hk hkn h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        exact absurd (Nat.le_of_dvd hk h0) (by omega)
      rcases hi with rfl | rfl
      · apply hne 1 (by omega) (by omega)
        push_cast at h1 ⊢
        linear_combination h1
      · apply hne 3 (by omega) (by omega)
        push_cast at h1 ⊢
        linear_combination h1
  have htriv : ∀ i j : ZMod n, (1 : DihedralGroup n →* DihedralGroup n) ≠ aff i j := by
    intro i j h
    have h2 := DFunLike.congr_fun h (sr 0)
    rw [aff_sr, MonoidHom.one_apply, one_def] at h2
    cases h2
  have hother : ∀ f : DihedralGroup n →* DihedralGroup n, (∀ i j : ZMod n, f ≠ aff i j) →
      (∃ c, f (r 1) = sr c) ∨ (∃ c, f (sr 0) = r c) := by
    intro f hf
    cases h1 : f (r 1) with
    | sr c => exact Or.inl ⟨c, rfl⟩
    | r i =>
      cases h2 : f (sr 0) with
      | r c => exact Or.inr ⟨c, rfl⟩
      | sr c =>
        refine absurd (dihedral_hom_ext ?_ ?_) (hf i (-c))
        · rw [aff_r, mul_one, h1]
        · rw [aff_sr, mul_zero, zero_sub, neg_neg, h2]
  have c3 : Nat.card (DihedralGroup 3 →* DihedralGroup 3) = 10 := by
    rw [card_dihedral_end]; decide
  have c4 : Nat.card (DihedralGroup 4 →* DihedralGroup 4) = 36 := by
    rw [card_dihedral_end]; decide
  have c5 : Nat.card (DihedralGroup 5 →* DihedralGroup 5) = 26 := by
    rw [card_dihedral_end]; decide
  have c6 : Nat.card (DihedralGroup 6 →* DihedralGroup 6) = 64 := by
    rw [card_dihedral_end]; decide
  refine ⟨?_, ?_, ?_, hex, ?_, hcomp, ?_, ?_, hr, hs, hrs, hinner, hnotinner, ⟨1, htriv⟩, hother,
    c3, c4, c5, c6⟩
  · intro i j
    refine ⟨aff (i : ZMod n) (j : ZMod n), ?_, ?_⟩
    · rw [aff_r, mul_one, r_zpow']
    · rw [aff_sr, r_zpow', r_mul_sr, mul_zero]
  · intro i j f h1 h2
    rw [hgen i j f h1 h2]
    refine ⟨(aff_bij_iff _ _).trans (hunit i), ?_, card_range_aff i _⟩
    rw [← Finite.injective_iff_surjective, Finite.injective_iff_bijective]
    exact (aff_bij_iff _ _).trans (hunit i)
  · rintro ⟨i, j⟩ ⟨k, l⟩ h
    obtain ⟨h1, h2⟩ := hinj2 _ _ _ _ h
    exact Prod.ext h1 h2
  · rw [← Nat.card_congr E, Nat.card_prod, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.card_zmod, mul_comm]
  · let P : (ZMod n)ˣ → ZMod n → Equiv.Perm (ZMod n) := fun u j =>
      (Units.mulLeft u).trans (Equiv.addRight j)
    have hP : ∀ u j x, P u j x = u * x + j := fun _ _ _ => rfl
    let Φ : MulAut (DihedralGroup n) →* Equiv.Perm (ZMod n) :=
      MonoidHom.mk' (fun α => P (E.symm α).1 (E.symm α).2) (by
        intro α β
        obtain ⟨⟨i, j⟩, rfl⟩ := E.surjective α
        obtain ⟨⟨k, l⟩, rfl⟩ := E.surjective β
        change P (E.symm (A i j * A k l)).1 (E.symm (A i j * A k l)).2 =
          P (E.symm (A i j)).1 (E.symm (A i j)).2 * P (E.symm (A k l)).1 (E.symm (A k l)).2
        rw [hAmul, hEA, hEA, hEA]
        refine Equiv.ext fun x => ?_
        rw [Equiv.Perm.mul_apply, hP, hP, hP, Units.val_mul]
        ring)
    have hΦ : ∀ u j, Φ (A u j) = P u j := by
      intro u j
      change P (E.symm (A u j)).1 (E.symm (A u j)).2 = P u j
      rw [hEA]
    refine ⟨Φ, ?_, ?_, ?_⟩
    · intro α β h
      obtain ⟨⟨i, j⟩, rfl⟩ := E.surjective α
      obtain ⟨⟨k, l⟩, rfl⟩ := E.surjective β
      change Φ (A i j) = Φ (A k l) at h
      change A i j = A k l
      rw [hΦ, hΦ] at h
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      rw [hP, hP, mul_zero, mul_zero, zero_add, zero_add] at h0
      rw [hP, hP, mul_one, mul_one, h0] at h1
      rw [Units.ext (add_right_cancel h1), h0]
    · intro α i j h x
      have h' : aff ((E.symm α).1 : ZMod n) (E.symm α).2 = aff i j := by
        rw [← hA, hAE]; exact h
      obtain ⟨h1, h2⟩ := hinj2 _ _ _ _ h'
      change P (E.symm α).1 (E.symm α).2 x = _
      rw [hP, h1, h2]
    · intro σ
      constructor
      · rintro ⟨α, rfl⟩
        exact ⟨(E.symm α).1, (E.symm α).2, fun _ => rfl⟩
      · rintro ⟨u, j, h⟩
        exact ⟨A u j, (hΦ u j).trans (Equiv.ext fun x => (h x).symm)⟩
  · let M : (ZMod n)ˣ → MulAut (Multiplicative (ZMod n)) := fun u =>
      AddEquiv.toMultiplicative (AddAut.mulLeft u)
    have hM : ∀ u x, M u (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((u : ZMod n) * x) :=
      fun _ _ => rfl
    have hMbij : Function.Bijective M := by
      constructor
      · intro u v h
        have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
        rw [hM, hM, mul_one, mul_one] at h1
        exact Units.ext (Multiplicative.ofAdd.injective h1)
      · intro e
        have he : ∀ x : ZMod n, (e (Multiplicative.ofAdd x)).toAdd
            = (e (Multiplicative.ofAdd 1)).toAdd * x := by
          intro x
          have hx : Multiplicative.ofAdd x = Multiplicative.ofAdd (1 : ZMod n) ^ x.val := by
            rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
          rw [hx, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
        obtain ⟨y, hy⟩ := e.surjective (Multiplicative.ofAdd 1)
        have hu : (e (Multiplicative.ofAdd 1)).toAdd * y.toAdd = 1 := by
          rw [← he, ofAdd_toAdd, hy, toAdd_ofAdd]
        refine ⟨(IsUnit.of_mul_eq_one _ hu).unit, MulEquiv.ext fun x => ?_⟩
        apply Multiplicative.toAdd.injective
        change (e (Multiplicative.ofAdd 1)).toAdd * x.toAdd = (e x).toAdd
        rw [← he, ofAdd_toAdd]
    have hMmul : ∀ u v, M (u * v) = M u * M v := by
      intro u v
      refine MulEquiv.ext fun x => ?_
      apply Multiplicative.toAdd.injective
      change ((u * v : (ZMod n)ˣ) : ZMod n) * x.toAdd = u * (v * x.toAdd)
      rw [Units.val_mul, mul_assoc]
    let T : (ZMod n)ˣ × ZMod n → Multiplicative (ZMod n)
        ⋊[MonoidHom.id (MulAut (Multiplicative (ZMod n)))] MulAut (Multiplicative (ZMod n)) :=
      fun p => ⟨Multiplicative.ofAdd p.2, M p.1⟩
    have hT : Function.Bijective T := by
      constructor
      · rintro ⟨u, j⟩ ⟨v, l⟩ h
        have h1 := congrArg SemidirectProduct.left h
        have h2 := congrArg SemidirectProduct.right h
        exact Prod.ext (hMbij.1 h2) (Multiplicative.ofAdd.injective h1)
      · rintro ⟨a, b⟩
        obtain ⟨u, hu⟩ := hMbij.2 b
        refine ⟨(u, a.toAdd), ?_⟩
        simp only [T, hu, ofAdd_toAdd]
    let F : MulAut (DihedralGroup n) ≃ _ := E.symm.trans (Equiv.ofBijective T hT)
    refine ⟨MulEquiv.mk' F ?_⟩
    intro α β
    obtain ⟨⟨i, j⟩, rfl⟩ := E.surjective α
    obtain ⟨⟨k, l⟩, rfl⟩ := E.surjective β
    change T (E.symm (A i j * A k l)) = T (E.symm (A i j)) * T (E.symm (A k l))
    rw [hAmul, hEA, hEA, hEA]
    refine SemidirectProduct.ext ?_ (hMmul i k)
    apply Multiplicative.toAdd.injective
    change (i : ZMod n) * l + j = j + i * l
    rw [add_comm]

/-! ### Smallest and largest subgroups -/

open Equiv

/-- `x.tech.define-the-smallest-such-object.01.solution`. The points `1,2,3,4` are `0,1,2,3`. -/
theorem smallest_in_S4 :
    let c : Perm (Fin 4) := finRotate 4
    let t : Perm (Fin 4) := swap 0 2
    let H : Subgroup (Perm (Fin 4)) := Subgroup.closure {c, t}
    IsLeast {K : Subgroup (Perm (Fin 4)) | c ∈ K ∧ t ∈ K} H ∧
    (H : Set (Perm (Fin 4))) = {1, c, swap 0 2 * swap 1 3, c⁻¹, swap 0 2, swap 1 3,
      swap 0 1 * swap 2 3, swap 0 3 * swap 1 2} ∧
    Nat.card H = 8 ∧ t * c * t = c⁻¹ ∧
    IsLeast {N : Subgroup (Perm (Fin 4)) | N.Normal ∧ c ∈ N ∧ t ∈ N} ⊤ ∧
    Subgroup.normalClosure {c, t} = ⊤ ∧
    Nat.card (⊤ : Subgroup (Perm (Fin 4))) = 24 := by
  intro c t H
  have hc : c ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have ht : t ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let L : Finset (Perm (Fin 4)) := {1, c, swap 0 2 * swap 1 3, c⁻¹, swap 0 2, swap 1 3,
      swap 0 1 * swap 2 3, swap 0 3 * swap 1 2}
  let K : Subgroup (Perm (Fin 4)) :=
    { carrier := L
      one_mem' := by show (1 : Perm (Fin 4)) ∈ L; decide
      mul_mem' := by
        have h : ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L := by decide
        exact fun {a b} ha hb => h a ha b hb
      inv_mem' := by
        have h : ∀ a ∈ L, a⁻¹ ∈ L := by decide
        exact fun {a} ha => h a ha }
  have hHK : H = K := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · show c ∈ L; decide
      · show t ∈ L; decide
    · intro x hx
      have h : ∀ y ∈ L, y = 1 ∨ y = c ∨ y = c * c ∨ y = c * c * c ∨ y = t ∨ y = c * c * t
          ∨ y = c * t ∨ y = c * c * c * t := by decide
      rcases h x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact hc
      · exact mul_mem hc hc
      · exact mul_mem (mul_mem hc hc) hc
      · exact ht
      · exact mul_mem (mul_mem hc hc) ht
      · exact mul_mem hc ht
      · exact mul_mem (mul_mem (mul_mem hc hc) hc) ht
  have htop : ∀ N : Subgroup (Perm (Fin 4)), N.Normal → t ∈ N → N = ⊤ := by
    intro N hN htN
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro σ ⟨x, y, hxy, rfl⟩
    have h : ∀ x y : Fin 4, x ≠ y → ∃ g : Perm (Fin 4), g * swap 0 2 * g⁻¹ = swap x y := by
      decide
    obtain ⟨g, hg⟩ := h x y hxy
    rw [← hg]
    exact hN.conj_mem t htN g
  have hnc : Subgroup.normalClosure {c, t} = ⊤ :=
    htop _ inferInstance (Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl))
  refine ⟨⟨⟨hc, ht⟩, ?_⟩, ?_, ?_, by decide, ⟨⟨inferInstance, trivial, trivial⟩, ?_⟩, hnc, ?_⟩
  · rintro M ⟨h1, h2⟩
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact h1
    · exact h2
  · rw [hHK]
    show (L : Set (Perm (Fin 4))) = _
    simp only [L, Finset.coe_insert, Finset.coe_singleton]
  · rw [hHK]
    change Nat.card L = 8
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  · rintro N ⟨hN, -, htN⟩
    rw [htop N hN htN]
  · rw [Subgroup.card_top, Nat.card_eq_fintype_card]
    decide

/-- A group of order less than `6` is abelian. -/
theorem comm_of_card_lt_six {G : Type*} [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have hcyc : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hG
    have : Fact p.Prime := ⟨hp⟩
    have := isCyclic_of_prime_card hG
    exact (IsCyclic.commGroup (α := G)).mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 := by omega
  rcases this with h1 | h1 | h1 | h1 | h1
  · have := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · exact hcyc 2 Nat.prime_two h1
  · exact hcyc 3 Nat.prime_three h1
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) (by rw [h1]; norm_num)).mul_comm a b
  · exact hcyc 5 Nat.prime_five h1

/-- `x.tech.define-the-smallest-such-object.02.solution`: false. -/
theorem union_of_conjugates_not_subgroup :
    let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1)
    let U : Set (Perm (Fin 3)) := ⋃ g : Perm (Fin 3), (fun h => g * h * g⁻¹) '' (H : Set _)
    U = {1, swap 0 1, swap 0 2, swap 1 2} ∧ Nat.card U = 4 ∧
    (¬ ∃ K : Subgroup (Perm (Fin 3)), (K : Set (Perm (Fin 3))) = U) ∧
    Subgroup.closure U = ⊤ ∧ Subgroup.normalClosure (H : Set (Perm (Fin 3))) = ⊤ ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      ∃ K : Subgroup G, (K : Set G) = ⋃ g : G, (fun h => g * h * g⁻¹) '' (H : Set G)) ∧
    Nat.card (Perm (Fin 3)) = 6 ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ H : Subgroup G,
      H.Normal ∧ (∀ g : G, (fun h => g * h * g⁻¹) '' (H : Set G) = H) ∧
      (⋃ g : G, (fun h => g * h * g⁻¹) '' (H : Set G)) = H) := by
  intro H U
  have hH : ∀ h, h ∈ H ↔ h = 1 ∨ h = swap 0 1 := by
    intro h
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : (swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by
        rw [zpow_ofNat, pow_two, swap_mul_self]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        show (swap (0 : Fin 3) 1) ^ (m + m) = 1
        rw [← two_mul, zpow_mul, h2, one_zpow]
      · right
        show (swap (0 : Fin 3) 1) ^ (2 * m + 1) = swap 0 1
        rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have hU : U = {1, swap 0 1, swap 0 2, swap 1 2} := by
    have key : ∀ x : Perm (Fin 3), (∃ g : Perm (Fin 3), g * 1 * g⁻¹ = x ∨ g * swap 0 1 * g⁻¹ = x)
        ↔ x = 1 ∨ x = swap 0 1 ∨ x = swap 0 2 ∨ x = swap 1 2 := by decide
    ext x
    simp only [U, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, hH]
    rw [← key x]
    constructor
    · rintro ⟨g, h, (rfl | rfl), hx⟩
      · exact ⟨g, Or.inl hx⟩
      · exact ⟨g, Or.inr hx⟩
    · rintro ⟨g, hx | hx⟩
      · exact ⟨g, 1, Or.inl rfl, hx⟩
      · exact ⟨g, _, Or.inr rfl, hx⟩
  have hcard : Nat.card U = 4 := by
    have : U = (({1, swap 0 1, swap 0 2, swap 1 2} : Finset (Perm (Fin 3))) : Set _) := by
      rw [hU]; simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have hS3 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hnot : ¬ ∃ K : Subgroup (Perm (Fin 3)), (K : Set (Perm (Fin 3))) = U := by
    rintro ⟨K, hK⟩
    have h1 : Nat.card K = 4 := by rw [← hcard]; exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [← hK]; rfl)
    have h2 := K.card_subgroup_dvd_card
    rw [h1, hS3] at h2
    omega
  have hcl : Subgroup.closure U = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
    apply Subgroup.closure_mono
    rintro σ ⟨x, y, hxy, rfl⟩
    have h : ∀ x y : Fin 3, x ≠ y →
        swap x y = 1 ∨ swap x y = swap 0 1 ∨ swap x y = swap 0 2 ∨ swap x y = swap 1 2 := by
      decide
    rw [hU]
    exact h x y hxy
  refine ⟨hU, hcard, hnot, hcl, ?_, ?_, hS3, ?_⟩
  · rw [eq_top_iff, ← hcl, Subgroup.closure_le]
    intro x hx
    obtain ⟨g, h, hh, rfl⟩ := Set.mem_iUnion.1 hx
    exact (inferInstance : (Subgroup.normalClosure (H : Set (Perm (Fin 3)))).Normal).conj_mem h
      (Subgroup.subset_normalClosure hh) g
  · intro hall
    exact hnot (hall (Perm (Fin 3)) H)
  · intro G _ _ hG K
    have hconj : ∀ g h : G, g * h * g⁻¹ = h := by
      intro g h
      rw [comm_of_card_lt_six hG g h, mul_inv_cancel_right]
    have himg : ∀ g : G, (fun h => g * h * g⁻¹) '' (K : Set G) = K := by
      intro g
      simp only [hconj, Set.image_id']
    refine ⟨⟨fun h hh g => by rw [hconj]; exact hh⟩, himg, ?_⟩
    simp only [himg, Set.iUnion_const]

/-- `x.tech.define-the-smallest-such-object.03.solution`. -/
theorem agree_on_generators {G L : Type*} [Group G] [Group L] (φ ψ : G →* L) (S : Set G)
    (hS : Subgroup.closure S = ⊤) (h : ∀ s ∈ S, φ s = ψ s) :
    (∃ E : Subgroup G, (E : Set G) = {g | φ g = ψ g} ∧ E = ⊤) ∧ φ = ψ := by
  have hE : φ.eqLocus ψ = ⊤ := by
    rw [eq_top_iff, ← hS, Subgroup.closure_le]
    exact h
  refine ⟨⟨φ.eqLocus ψ, rfl, hE⟩, MonoidHom.ext fun g => ?_⟩
  have : g ∈ φ.eqLocus ψ := by rw [hE]; trivial
  exact this

/-- `N` is normal of order prime to `p` and contains every such subgroup. -/
def IsCore {G : Type*} [Group G] (p : ℕ) (N : Subgroup G) : Prop :=
  N.Normal ∧ ¬ p ∣ Nat.card N ∧ ∀ K : Subgroup G, K.Normal → ¬ p ∣ Nat.card K → K ≤ N

theorem exists_core (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) :
    ∃! N : Subgroup G, IsCore p N := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  let Q : Finset (Subgroup G) := Finset.univ.filter fun N => N.Normal ∧ ¬ p ∣ Nat.card N
  have hsup : (Q.sup id).Normal ∧ ¬ p ∣ Nat.card (Q.sup id : Subgroup G) := by
    refine Finset.sup_induction (p := fun N : Subgroup G => N.Normal ∧ ¬ p ∣ Nat.card N)
      ?_ ?_ ?_
    · refine ⟨inferInstanceAs (⊥ : Subgroup G).Normal, ?_⟩
      rw [Subgroup.card_bot]
      exact hp.not_dvd_one
    · rintro N ⟨hN, hNp⟩ K ⟨hK, hKp⟩
      refine ⟨Subgroup.sup_normal N K, fun hdvd => ?_⟩
      have h1 : Nat.card N * N.relIndex (N ⊔ K) = Nat.card (N ⊔ K : Subgroup G) := by
        rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_bot_left]
        exact Subgroup.relIndex_mul_relIndex ⊥ N (N ⊔ K) bot_le le_sup_left
      rw [Subgroup.relIndex_sup_left] at h1
      rw [← h1] at hdvd
      rcases (hp.dvd_mul).1 hdvd with h | h
      · exact hNp h
      · exact hKp (h.trans (Subgroup.relIndex_dvd_card N K))
    · intro N hN
      exact (Finset.mem_filter.1 hN).2
  have hcore : IsCore p (Q.sup id) := by
    refine ⟨hsup.1, hsup.2, fun K hK hKp => ?_⟩
    exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hK, hKp⟩)
  refine ⟨_, hcore, fun N hN => le_antisymm ?_ ?_⟩
  · exact hcore.2.2 N hN.1 hN.2.1
  · exact hN.2.2 _ hcore.1 hcore.2.1

/-- The normal subgroups of `A_4`: `⊥`, the four-group `{x | x² = 1}` and `⊤`. -/
theorem a4_normal :
    ∃ V : Subgroup (alternatingGroup (Fin 4)), (∀ x, x ∈ V ↔ x ^ 2 = 1) ∧ V.Normal ∧
      Nat.card V = 4 ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧
      (∀ N : Subgroup (alternatingGroup (Fin 4)), N.Normal → N = ⊥ ∨ N = V ∨ N = ⊤) := by
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hmul : ∀ a b : alternatingGroup (Fin 4), a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by
    decide
  have hinv : ∀ a : alternatingGroup (Fin 4), a ^ 2 = 1 → a⁻¹ ^ 2 = 1 := by decide
  let V : Subgroup (alternatingGroup (Fin 4)) :=
    { carrier := {x | x ^ 2 = 1}
      one_mem' := one_pow 2
      mul_mem' := fun ha hb => hmul _ _ ha hb
      inv_mem' := fun ha => hinv _ ha }
  have hV : ∀ x, x ∈ V ↔ x ^ 2 = 1 := fun _ => Iff.rfl
  have hVn : V.Normal := ⟨fun x hx g => by
    rw [hV] at hx ⊢
    rw [conj_pow, hx, mul_one, mul_inv_cancel]⟩
  have hV4 : Nat.card V = 4 := by
    have : Nat.card V = Fintype.card {x : alternatingGroup (Fin 4) // x ^ 2 = 1} := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [this]; decide
  refine ⟨V, hV, hVn, hV4, h12, ?_, ?_, ?_⟩
  · intro h
    rw [h, Subgroup.card_bot] at hV4
    omega
  · intro h
    rw [h, Subgroup.card_top, h12] at hV4
    omega
  intro N hN
  by_cases h3 : ∃ x ∈ N, x ^ 3 = 1 ∧ x ≠ 1
  · right; right
    obtain ⟨x, hxN, hx3, hx1⟩ := h3
    have key : ∀ x y : alternatingGroup (Fin 4), x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 →
        ∃ g : alternatingGroup (Fin 4), y = g * x * g⁻¹ ∨ y = g * x⁻¹ * g⁻¹ := by decide
    let T : Finset (alternatingGroup (Fin 4)) := Finset.univ.filter fun y => y ^ 3 = 1
    have hT : T.card = 9 := by decide
    have hsub : (T : Set (alternatingGroup (Fin 4))) ⊆ N := by
      intro y hy
      have hy3 : y ^ 3 = 1 := (Finset.mem_filter.1 hy).2
      by_cases hy1 : y = 1
      · rw [hy1]; exact one_mem _
      obtain ⟨g, h | h⟩ := key x y hx3 hx1 hy3 hy1
      · rw [h]; exact hN.conj_mem x hxN g
      · rw [h]; exact hN.conj_mem _ (inv_mem hxN) g
    have h9 : 9 ≤ Nat.card N := by
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, hT, ← Nat.card_coe_set_eq] at this
      exact this
    have hd := N.card_subgroup_dvd_card
    rw [h12] at hd
    apply Subgroup.eq_top_of_card_eq
    rw [h12]
    obtain ⟨k, hk⟩ := hd
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · have : 9 * (k + 2) ≤ Nat.card N * (k + 2) := Nat.mul_le_mul_right _ h9
        rw [show k + 1 + 1 = k + 2 from rfl] at hk
        omega
    rw [hk1, mul_one] at hk
    exact hk.symm
  · have hle : N ≤ V := by
      intro x hx
      have key : ∀ x : alternatingGroup (Fin 4), x ^ 2 = 1 ∨ (x ^ 3 = 1 ∧ x ≠ 1) := by decide
      rcases key x with h | h
      · exact h
      · exact absurd ⟨x, hx, h⟩ h3
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    right; left
    have : ∃ x ∈ N, x ≠ 1 := by
      by_contra h
      apply hbot
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      by_contra hx1
      exact h ⟨x, hx, hx1⟩
    obtain ⟨x, hxN, hx1⟩ := this
    refine le_antisymm hle fun y hy => ?_
    by_cases hy1 : y = 1
    · rw [hy1]; exact one_mem _
    have key : ∀ x y : alternatingGroup (Fin 4), x ^ 2 = 1 → x ≠ 1 → y ^ 2 = 1 → y ≠ 1 →
        ∃ g : alternatingGroup (Fin 4), y = g * x * g⁻¹ := by decide
    obtain ⟨g, h⟩ := key x y (hle hxN) hx1 hy hy1
    rw [h]; exact hN.conj_mem x hxN g

/-- `x.tech.define-the-smallest-such-object.04.solution`. -/
theorem largest_normal_prime_to_p :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → ∃! N : Subgroup G, IsCore p N) ∧
    -- `D_6`
    (∃ N : Subgroup (DihedralGroup 6), IsCore 2 N ∧
      (N : Set (DihedralGroup 6)) = {r 0, r 2, r 4}) ∧
    (∃ N : Subgroup (DihedralGroup 6), IsCore 3 N ∧
      (N : Set (DihedralGroup 6)) = {r 0, r 3}) ∧
    -- `A_4`
    IsCore 2 (⊥ : Subgroup (alternatingGroup (Fin 4))) ∧
    (∃ V : Subgroup (alternatingGroup (Fin 4)), IsCore 3 V ∧
      (V : Set (alternatingGroup (Fin 4))) = {x | x ^ 2 = 1} ∧ Nat.card V = 4) ∧
    -- the facts about `D_6` used on the way
    Nat.card (DihedralGroup 6) = 12 ∧
    (∀ x : DihedralGroup 6, orderOf x = 3 ↔ x = r 2 ∨ x = r 4) ∧
    (∀ H : Subgroup (DihedralGroup 6), Nat.card H = 3 → H = Subgroup.zpowers (r 2)) ∧
    ((Subgroup.center (DihedralGroup 6) : Set (DihedralGroup 6)) = {r 0, r 3}) ∧
    (∀ N : Subgroup (DihedralGroup 6), N.Normal → Nat.card N = 2 →
      (N : Set (DihedralGroup 6)) = {r 0, r 3}) ∧
    (∀ N : Subgroup (DihedralGroup 6), N.Normal → Nat.card N ≠ 4) ∧
    Nat.card {x : DihedralGroup 6 // orderOf x = 2} = 7 ∧
    -- the elements of order prime to `3`
    Nat.card {x : DihedralGroup 6 // ¬ 3 ∣ orderOf x} = 8 ∧
    (¬ ∃ H : Subgroup (DihedralGroup 6),
      (H : Set (DihedralGroup 6)) = {x | ¬ 3 ∣ orderOf x}) := by
  have h12 : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have hord : ∀ (x : DihedralGroup 6) (q : ℕ), q.Prime → x ≠ 1 → x ^ q = 1 → orderOf x = q := by
    intro x q hq h1 h2
    have : Fact q.Prime := ⟨hq⟩
    exact orderOf_eq_prime h2 h1
  have ho3 : ∀ x : DihedralGroup 6, orderOf x = 3 ↔ x = r 2 ∨ x = r 4 := by
    intro x
    have key : ∀ x : DihedralGroup 6, (x ≠ 1 ∧ x ^ 3 = 1) ↔ (x = r 2 ∨ x = r 4) := by decide
    rw [← key x]
    constructor
    · intro h
      refine ⟨fun h1 => ?_, h ▸ pow_orderOf_eq_one x⟩
      rw [h1, orderOf_one] at h
      omega
    · rintro ⟨h1, h2⟩
      exact hord x 3 Nat.prime_three h1 h2
  have ho2 : ∀ x : DihedralGroup 6, orderOf x = 2 ↔ (x ≠ 1 ∧ x ^ 2 = 1) := by
    intro x
    constructor
    · intro h
      refine ⟨fun h1 => ?_, h ▸ pow_orderOf_eq_one x⟩
      rw [h1, orderOf_one] at h
      omega
    · rintro ⟨h1, h2⟩
      exact hord x 2 Nat.prime_two h1 h2
  have h7 : Nat.card {x : DihedralGroup 6 // orderOf x = 2} = 7 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight ho2), Nat.card_eq_fintype_card]
    decide
  -- the rotations of order dividing three
  let A : Subgroup (DihedralGroup 6) :=
    { carrier := {x | x = r 0 ∨ x = r 2 ∨ x = r 4}
      one_mem' := Or.inl rfl
      mul_mem' := by
        have h : ∀ a b : DihedralGroup 6, (a = r 0 ∨ a = r 2 ∨ a = r 4) →
          (b = r 0 ∨ b = r 2 ∨ b = r 4) → (a * b = r 0 ∨ a * b = r 2 ∨ a * b = r 4) := by decide
        exact fun {a b} ha hb => h a b ha hb
      inv_mem' := by
        have h : ∀ a : DihedralGroup 6, (a = r 0 ∨ a = r 2 ∨ a = r 4) →
          (a⁻¹ = r 0 ∨ a⁻¹ = r 2 ∨ a⁻¹ = r 4) := by decide
        exact fun {a} ha => h a ha }
  let B : Subgroup (DihedralGroup 6) :=
    { carrier := {x | x = r 0 ∨ x = r 3}
      one_mem' := Or.inl rfl
      mul_mem' := by
        have h : ∀ a b : DihedralGroup 6, (a = r 0 ∨ a = r 3) → (b = r 0 ∨ b = r 3) →
          (a * b = r 0 ∨ a * b = r 3) := by decide
        exact fun {a b} ha hb => h a b ha hb
      inv_mem' := by
        have h : ∀ a : DihedralGroup 6, (a = r 0 ∨ a = r 3) → (a⁻¹ = r 0 ∨ a⁻¹ = r 3) := by
          decide
        exact fun {a} ha => h a ha }
  have hAn : A.Normal := ⟨by
    have h : ∀ a g : DihedralGroup 6, (a = r 0 ∨ a = r 2 ∨ a = r 4) →
      (g * a * g⁻¹ = r 0 ∨ g * a * g⁻¹ = r 2 ∨ g * a * g⁻¹ = r 4) := by decide
    exact fun a ha g => h a g ha⟩
  have hBn : B.Normal := ⟨by
    have h : ∀ a g : DihedralGroup 6, (a = r 0 ∨ a = r 3) →
      (g * a * g⁻¹ = r 0 ∨ g * a * g⁻¹ = r 3) := by decide
    exact fun a ha g => h a g ha⟩
  have hAc : Nat.card A = 3 := by
    have : Nat.card A = Fintype.card {x : DihedralGroup 6 // x = r 0 ∨ x = r 2 ∨ x = r 4} := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [this]; decide
  have hBc : Nat.card B = 2 := by
    have : Nat.card B = Fintype.card {x : DihedralGroup 6 // x = r 0 ∨ x = r 3} := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [this]; decide
  have hmem : ∀ (N : Subgroup (DihedralGroup 6)) (x : DihedralGroup 6), x ∈ N →
      orderOf x ∣ Nat.card N := fun N x hx => N.orderOf_dvd_natCard hx
  have hA2 : IsCore 2 A := by
    refine ⟨hAn, by rw [hAc]; omega, fun K _ hK x hx => ?_⟩
    have hodd : ¬ 2 ∣ orderOf x := fun h => hK (h.trans (hmem K x hx))
    have key : ∀ x : DihedralGroup 6, x ^ 3 = 1 → (x = r 0 ∨ x = r 2 ∨ x = r 4) := by decide
    have key3 : ∀ x : DihedralGroup 6, x ^ 6 = 1 := by decide
    apply key
    have h6 := orderOf_dvd_of_pow_eq_one (key3 x)
    have h3 : orderOf x ∣ 3 := by
      have hc : Nat.Coprime (orderOf x) 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
      exact hc.dvd_of_dvd_mul_left (show orderOf x ∣ 2 * 3 from h6)
    exact orderOf_dvd_iff_pow_eq_one.1 h3
  have hfour : ∀ N : Subgroup (DihedralGroup 6), N.Normal → Nat.card N ∣ 4 → N ≤ B := by
    intro N hN h4 x hx
    have hx4 : x ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.1 ((hmem N x hx).trans h4)
    cases x with
    | r k =>
      have key : ∀ k : ZMod 6, (r k : DihedralGroup 6) ^ 4 = 1 →
          ((r k : DihedralGroup 6) = r 0 ∨ (r k : DihedralGroup 6) = r 3) := by decide
      exact key k hx4
    | sr k =>
      have h1 := mul_mem hx (hN.conj_mem _ hx (r (-1)))
      have key : ∀ k : ZMod 6,
          (sr k : DihedralGroup 6) * (r (-1) * sr k * (r (-1))⁻¹) = r 2 := by decide
      rw [key] at h1
      have h2 := (hmem N _ h1).trans h4
      rw [(ho3 (r 2)).2 (Or.inl rfl)] at h2
      omega
  have hB3 : IsCore 3 B := by
    refine ⟨hBn, by rw [hBc]; omega, fun K hK h3 => hfour K hK ?_⟩
    have hd := K.card_subgroup_dvd_card
    rw [h12] at hd
    have hc : Nat.Coprime (Nat.card K) 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
    exact hc.dvd_of_dvd_mul_right (show Nat.card K ∣ 4 * 3 from hd)
  have hAset : (A : Set (DihedralGroup 6)) = {r 0, r 2, r 4} := rfl
  have hBset : (B : Set (DihedralGroup 6)) = {r 0, r 3} := rfl
  have hthree : ∀ H : Subgroup (DihedralGroup 6), Nat.card H = 3 →
      H = Subgroup.zpowers (r 2) := by
    have hle : ∀ H : Subgroup (DihedralGroup 6), Nat.card H = 3 → H = A := by
      intro H hH
      refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) (by rw [hH, hAc])
      have h := (hmem H x hx)
      rw [hH] at h
      have key : ∀ x : DihedralGroup 6, x ^ 3 = 1 → (x = r 0 ∨ x = r 2 ∨ x = r 4) := by decide
      exact key x (orderOf_dvd_iff_pow_eq_one.1 h)
    intro H hH
    have h2 : Nat.card (Subgroup.zpowers (r 2 : DihedralGroup 6)) = 3 := by
      rw [Nat.card_zpowers, (ho3 (r 2)).2 (Or.inl rfl)]
    rw [hle H hH, hle _ h2]
  have hcent : (Subgroup.center (DihedralGroup 6) : Set (DihedralGroup 6)) = {r 0, r 3} := by
    have key : ∀ x : DihedralGroup 6, (∀ g, g * x = x * g) ↔ (x = r 0 ∨ x = r 3) := by decide
    ext x
    rw [SetLike.mem_coe, Subgroup.mem_center_iff, key]
    rfl
  have htwo : ∀ N : Subgroup (DihedralGroup 6), N.Normal → Nat.card N = 2 →
      (N : Set (DihedralGroup 6)) = {r 0, r 3} := by
    intro N hN h2
    have : N = B := Subgroup.eq_of_le_of_card_ge (hfour N hN (by rw [h2]; omega))
      (by rw [h2, hBc])
    rw [this, hBset]
  have hno4 : ∀ N : Subgroup (DihedralGroup 6), N.Normal → Nat.card N ≠ 4 := by
    intro N hN h4
    have := Subgroup.card_le_of_le (hfour N hN (by rw [h4]))
    rw [h4, hBc] at this
    omega
  have h8 : Nat.card {x : DihedralGroup 6 // ¬ 3 ∣ orderOf x} = 8 := by
    have e : ∀ x : DihedralGroup 6, ¬ 3 ∣ orderOf x ↔ x ^ 4 = 1 := by
      intro x
      have h6 : orderOf x ∣ 12 := orderOf_dvd_iff_pow_eq_one.2
        ((show ∀ y : DihedralGroup 6, y ^ 12 = 1 by decide) x)
      constructor
      · intro h
        have hc : Nat.Coprime (orderOf x) 3 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h).symm
        exact orderOf_dvd_iff_pow_eq_one.1
          (hc.dvd_of_dvd_mul_right (show orderOf x ∣ 4 * 3 from h6))
      · intro h h3
        have := h3.trans (orderOf_dvd_of_pow_eq_one h)
        omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  have hnoH : ¬ ∃ H : Subgroup (DihedralGroup 6),
      (H : Set (DihedralGroup 6)) = {x | ¬ 3 ∣ orderOf x} := by
    rintro ⟨H, hH⟩
    have h1 : Nat.card H = 8 := by
      rw [← h8]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [← SetLike.mem_coe, hH]; rfl)
    have h2 := H.card_subgroup_dvd_card
    rw [h1, h12] at h2
    omega
  obtain ⟨V, hV, hVn, hV4, ha12, -, -, hclass⟩ := a4_normal
  have hbot : IsCore 2 (⊥ : Subgroup (alternatingGroup (Fin 4))) := by
    refine ⟨inferInstance, by rw [Subgroup.card_bot]; omega, fun K hK h2 => ?_⟩
    rcases hclass K hK with rfl | h | rfl
    · exact le_rfl
    · rw [h, hV4] at h2; omega
    · rw [Subgroup.card_top, ha12] at h2; omega
  have hVcore : IsCore 3 V := by
    refine ⟨hVn, by rw [hV4]; omega, fun K hK h3 => ?_⟩
    rcases hclass K hK with rfl | h | rfl
    · exact bot_le
    · exact h.le
    · rw [Subgroup.card_top, ha12] at h3; omega
  refine ⟨fun G _ _ p hp => exists_core G p hp, ⟨A, hA2, hAset⟩, ⟨B, hB3, hBset⟩, hbot,
    ⟨V, hVcore, Set.ext hV, hV4⟩, h12, ho3, hthree, hcent, htwo, hno4, h7, h8, hnoH⟩

/-- Homomorphisms from `G` to `C_6`, when `N` is the derived subgroup and has prime index `m`. -/
theorem card_homs_of_commutator {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : commutator G = N) (m : ℕ) (hm : m.Prime) (hi : N.index = m) :
    Nat.card (G →* Multiplicative (ZMod 6)) =
      Nat.card {a : ZMod 6 // m • a = 0} := by
  have : Fact m.Prime := ⟨hm⟩
  have hcard : Nat.card (G ⧸ N) = m := hi
  have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hcard
  have e1 : Group.Abelianization G ≃* G ⧸ N := QuotientGroup.quotientMulEquivOfEq hN
  have e2 : Multiplicative (ZMod m) ≃* G ⧸ N := mulEquivOfPrimeCardEq (p := m)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) hcard
  have e3 : (G →* Multiplicative (ZMod 6)) ≃ (Multiplicative (ZMod m) →* Multiplicative (ZMod 6)) :=
    Group.Abelianization.lift.trans (MulEquiv.monoidHomCongrLeftEquiv (e1.trans e2.symm))
  have e4 : {f : ℤ →+ ZMod 6 // f m = 0} ≃ {a : ZMod 6 // m • a = 0} :=
    Equiv.subtypeEquiv (zmultiplesHom (ZMod 6)).symm (by
      intro f
      have : f (m : ℤ) = m • f 1 := by
        rw [← map_nsmul, nsmul_one]
      rw [this]
      rfl)
  exact Nat.card_congr (e3.trans (MonoidHom.toAdditive.trans
    ((ZMod.lift m).symm.trans e4)))

open scoped commutatorElement in
set_option maxRecDepth 20000 in
/-- `x.tech.define-the-smallest-such-object.05.solution`: `3` and `2`. -/
theorem homs_to_C6 :
    Nat.card (alternatingGroup (Fin 4) →* Multiplicative (ZMod 6)) = 3 ∧
    Nat.card (Perm (Fin 4) →* Multiplicative (ZMod 6)) = 2 ∧
    (∃ V : Subgroup (alternatingGroup (Fin 4)), commutator (alternatingGroup (Fin 4)) = V ∧
      (V : Set (alternatingGroup (Fin 4))) = {x | x ^ 2 = 1} ∧ V.index = 3) ∧
    commutator (Perm (Fin 4)) = alternatingGroup (Fin 4) ∧
    (alternatingGroup (Fin 4)).index = 2 ∧
    (∃ f : Perm (Fin 4) →* Multiplicative (ZMod 6),
      (∀ σ, f σ = Multiplicative.ofAdd (if Perm.sign σ = 1 then 0 else 3)) ∧ f ≠ 1 ∧
      ∀ g : Perm (Fin 4) →* Multiplicative (ZMod 6), g = 1 ∨ g = f) := by
  obtain ⟨V, hV, hVn, hV4, ha12, -, hVtop, hclass⟩ := a4_normal
  have hcomm : commutator (alternatingGroup (Fin 4)) = V := by
    have hle : commutator (alternatingGroup (Fin 4)) ≤ V := by
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [hV]
      have key : ∀ a b : alternatingGroup (Fin 4), (a * b * a⁻¹ * b⁻¹) ^ 2 = 1 := by decide
      exact key a b
    rcases hclass (commutator (alternatingGroup (Fin 4))) inferInstance with h | h | h
    · have key : ∃ a b : alternatingGroup (Fin 4), a * b * a⁻¹ * b⁻¹ ≠ 1 := by decide
      obtain ⟨a, b, hab⟩ := key
      have : ⁅a, b⁆ ∈ commutator (alternatingGroup (Fin 4)) :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [h, Subgroup.mem_bot] at this
      exact absurd this hab
    · exact h
    · rw [h] at hle
      exact absurd (top_le_iff.1 hle) hVtop
  have hi : V.index = 3 := by
    have := V.card_mul_index
    rw [hV4, ha12] at this
    omega
  have := hVn
  have h24 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hi2 : (alternatingGroup (Fin 4)).index = 2 := by
    have := (alternatingGroup (Fin 4)).card_mul_index
    rw [ha12, h24] at this
    omega
  have hS : commutator (Perm (Fin 4)) = alternatingGroup (Fin 4) := by
    apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [Perm.mem_alternatingGroup, commutatorElement_def, map_mul, map_mul, map_mul,
        map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    · intro x hx
      have key : ∀ x : Perm (Fin 4), Perm.sign x = 1 → ∃ a b : Perm (Fin 4),
          a * b * a⁻¹ * b⁻¹ = x := by decide
      obtain ⟨a, b, h⟩ := key x (Perm.mem_alternatingGroup.1 hx)
      rw [← h, ← commutatorElement_def, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have c4 : Nat.card (alternatingGroup (Fin 4) →* Multiplicative (ZMod 6)) = 3 := by
    rw [card_homs_of_commutator V hcomm 3 Nat.prime_three hi, Nat.card_eq_fintype_card]
    decide
  have s4 : Nat.card (Perm (Fin 4) →* Multiplicative (ZMod 6)) = 2 := by
    rw [card_homs_of_commutator _ hS 2 Nat.prime_two hi2, Nat.card_eq_fintype_card]
    decide
  refine ⟨c4, s4, ⟨V, hcomm, Set.ext hV, hi⟩, hS, hi2, ?_⟩
  have hsign : ∀ a b : Perm (Fin 4),
      (if Perm.sign (a * b) = 1 then (0 : ZMod 6) else 3) =
        (if Perm.sign a = 1 then 0 else 3) + (if Perm.sign b = 1 then 0 else 3) := by
    intro a b
    rw [map_mul]
    rcases Int.units_eq_one_or (Perm.sign a) with h | h <;>
      rcases Int.units_eq_one_or (Perm.sign b) with h' | h' <;>
      rw [h, h'] <;> decide
  let f : Perm (Fin 4) →* Multiplicative (ZMod 6) :=
    MonoidHom.mk' (fun σ => Multiplicative.ofAdd (if Perm.sign σ = 1 then 0 else 3))
      (fun a b => by rw [← ofAdd_add, hsign])
  have hf1 : f ≠ 1 := by
    intro h
    have h1 := DFunLike.congr_fun h (swap 0 1)
    change Multiplicative.ofAdd (if Perm.sign (swap (0 : Fin 4) 1) = 1 then (0 : ZMod 6) else 3)
      = 1 at h1
    rw [Perm.sign_swap (by decide)] at h1
    revert h1
    decide
  refine ⟨f, fun _ => rfl, hf1, fun g => ?_⟩
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : Perm (Fin 4) →* Multiplicative (ZMod 6))).1 s4
  by_cases h : g = 1
  · exact Or.inl h
  · exact Or.inr ((hy g h).trans (hy f hf1).symm)

/-- `x.tech.define-the-smallest-such-object.06.solution`. Lines D, E, A, B, and the failure of
the premises of C and F. -/
theorem join_of_normal_subgroups :
    (∀ (G : Type*) [Group G] (I : Type*) (N : I → Subgroup G), (∀ i, (N i).Normal) →
      let U : Set G := ⋃ i, (N i : Set G)
      let J : Subgroup G := Subgroup.closure U
      (∀ g : G,
        -- D: `g⁻¹ J g` is the image of `J` under `x ↦ g⁻¹ x g`
        let K : Subgroup G := J.map (MulAut.conj g⁻¹).toMonoidHom
        -- E
        (∀ i, (N i).map (MulAut.conj g⁻¹).toMonoidHom = N i) ∧ U ⊆ K ∧
        -- A
        J ≤ K ∧ (∀ x ∈ J, g * x * g⁻¹ ∈ J)) ∧
      -- B
      J.Normal) ∧
    -- C is false
    (∃ N₁ N₂ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), N₁.Normal ∧ N₂.Normal ∧
      Nat.card N₁ = 2 ∧ Nat.card N₂ = 2 ∧
      Nat.card ((N₁ : Set _) ∪ (N₂ : Set _) : Set (Multiplicative (ZMod 2 × ZMod 2))) = 3 ∧
      (((Subgroup.closure ((N₁ : Set (Multiplicative (ZMod 2 × ZMod 2))) ∪ (N₂ : Set _))) :
        Subgroup (Multiplicative (ZMod 2 × ZMod 2))) : Set (Multiplicative (ZMod 2 × ZMod 2)))
        ≠ (N₁ : Set _) ∪ (N₂ : Set _)) ∧
    -- F is false: `A_4` and `S_4` in `S_4`
    ((alternatingGroup (Fin 4)).Normal ∧ (⊤ : Subgroup (Perm (Fin 4))).Normal ∧
      ∃ a ∈ alternatingGroup (Fin 4), ∃ b ∈ (⊤ : Subgroup (Perm (Fin 4))), a * b ≠ b * a) := by
  refine ⟨?_, ?_, inferInstance, inferInstance, ?_⟩
  · intro G _ I N hN U J
    have hD : ∀ g : G,
        let K : Subgroup G := J.map (MulAut.conj g⁻¹).toMonoidHom
        (∀ i, (N i).map (MulAut.conj g⁻¹).toMonoidHom = N i) ∧ U ⊆ K ∧
        J ≤ K ∧ (∀ x ∈ J, g * x * g⁻¹ ∈ J) := by
      intro g K
      have hE : ∀ i, (N i).map (MulAut.conj g⁻¹).toMonoidHom = N i := by
        intro i
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (hN i).conj_mem x hx g⁻¹
        · intro hy
          refine ⟨g * y * g⁻¹, (hN i).conj_mem y hy g, ?_⟩
          show g⁻¹ * (g * y * g⁻¹) * g⁻¹⁻¹ = y
          group
      have hU : U ⊆ K := by
        intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
        have : x ∈ (N i).map (MulAut.conj g⁻¹).toMonoidHom := by rw [hE]; exact hi
        have hle : N i ≤ J := fun z hz => Subgroup.subset_closure (Set.mem_iUnion.2 ⟨i, hz⟩)
        exact Subgroup.map_mono hle this
      have hA : J ≤ K := (Subgroup.closure_le K).2 hU
      refine ⟨hE, hU, hA, fun x hx => ?_⟩
      obtain ⟨y, hy, hyx⟩ := hA hx
      have : g * x * g⁻¹ = y := by
        rw [← hyx]
        show g * (g⁻¹ * y * g⁻¹⁻¹) * g⁻¹ = y
        group
      rw [this]; exact hy
    exact ⟨hD, ⟨fun x hx g => (hD g).2.2.2 x hx⟩⟩
  · let a : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let b : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    have ha : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
    have hb : orderOf b = 2 := orderOf_eq_prime (by decide) (by decide)
    have hz : ∀ c : Multiplicative (ZMod 2 × ZMod 2), orderOf c = 2 →
        ∀ x, x ∈ Subgroup.zpowers c ↔ x = 1 ∨ x = c := by
      intro c hc x
      have hc2 : c ^ (2 : ℤ) = 1 := by
        have h := pow_orderOf_eq_one c
        rw [hc] at h
        rw [zpow_ofNat]
        exact h
      constructor
      · rintro ⟨k, rfl⟩
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left
          show c ^ (m + m) = 1
          rw [← two_mul, zpow_mul, hc2, one_zpow]
        · right
          show c ^ (2 * m + 1) = c
          rw [zpow_add, zpow_mul, hc2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    have hU : ((Subgroup.zpowers a : Set _) ∪ (Subgroup.zpowers b : Set _))
        = ({1, a, b} : Set (Multiplicative (ZMod 2 × ZMod 2))) := by
      ext x
      simp only [Set.mem_union, SetLike.mem_coe, hz a ha, hz b hb, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    refine ⟨Subgroup.zpowers a, Subgroup.zpowers b, inferInstance, inferInstance,
      by rw [Nat.card_zpowers, ha], by rw [Nat.card_zpowers, hb], ?_, ?_⟩
    · have h1 : (1 : Multiplicative (ZMod 2 × ZMod 2)) ∉ ({a, b} : Set _) := by
        rw [Set.mem_insert_iff, Set.mem_singleton_iff]
        decide
      rw [hU, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h1, Set.ncard_pair (by decide)]
    · intro h
      have h1 : a * b ∈ Subgroup.closure
          ((Subgroup.zpowers a : Set _) ∪ (Subgroup.zpowers b : Set _)) :=
        mul_mem (Subgroup.subset_closure (Or.inl (Subgroup.mem_zpowers a)))
          (Subgroup.subset_closure (Or.inr (Subgroup.mem_zpowers b)))
      rw [← SetLike.mem_coe, h, hU, Set.mem_insert_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h1
      revert h1
      decide
  · have key : ∃ a : Perm (Fin 4), Perm.sign a = 1 ∧ ∃ b : Perm (Fin 4), a * b ≠ b * a := by
      decide
    obtain ⟨a, ha, b, h⟩ := key
    exact ⟨a, Perm.mem_alternatingGroup.2 ha, b, Subgroup.mem_top _, h⟩

end Arche.Lessons.Sol.L8.B67
