import Mathlib

/-! Certificate of `x.grp.products.homs-and-automorphisms-of-products.06.solution`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.AutomorphismsOfProducts

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev V4 := C 2 × C 2

lemma card_C (n : ℕ) : Nat.card (C n) = n := by
  let e : C n ≃ ZMod n :=
    { toFun := Multiplicative.toAdd
      invFun := Multiplicative.ofAdd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_zmod n)

lemma isCyclic_C (n : ℕ) : IsCyclic (C n) := by
  infer_instance

noncomputable def cyclicProdIso {m n : ℕ} (h : m.Coprime n) : C (m * n) ≃* C m × C n :=
  (AddEquiv.toMultiplicative (ZMod.chineseRemainder h).toAddEquiv).trans
    (MulEquiv.prodMultiplicative (ZMod m) (ZMod n))

lemma mulAutProdCoprime_map_snd_eq_one
    (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H))
    (φ : MulAut (G × H)) (g : G) :
    (φ (g, 1)).2 = 1 := by
  let y := (φ (g, 1)).2
  have hpow : φ (g, 1) ^ orderOf g = 1 := by
    rw [← map_pow]
    simp [pow_orderOf_eq_one]
  have hy_pow : y ^ orderOf g = 1 := by
    have := congrArg Prod.snd hpow
    simpa [y] using this
  have hy_dvd_g : orderOf y ∣ orderOf g := orderOf_dvd_of_pow_eq_one hy_pow
  have hy_dvd_G : orderOf y ∣ Nat.card G := hy_dvd_g.trans (orderOf_dvd_natCard g)
  have hy_dvd_H : orderOf y ∣ Nat.card H := orderOf_dvd_natCard y
  have hy_one : orderOf y = 1 := Nat.eq_one_of_dvd_coprimes hcop hy_dvd_G hy_dvd_H
  exact orderOf_eq_one_iff.mp hy_one

lemma mulAutProdCoprime_map_fst_eq_one
    (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H))
    (φ : MulAut (G × H)) (h : H) :
    (φ (1, h)).1 = 1 := by
  let x := (φ (1, h)).1
  have hpow : φ (1, h) ^ orderOf h = 1 := by
    rw [← map_pow]
    simp [pow_orderOf_eq_one]
  have hx_pow : x ^ orderOf h = 1 := by
    have := congrArg Prod.fst hpow
    simpa [x] using this
  have hx_dvd_h : orderOf x ∣ orderOf h := orderOf_dvd_of_pow_eq_one hx_pow
  have hx_dvd_H : orderOf x ∣ Nat.card H := hx_dvd_h.trans (orderOf_dvd_natCard h)
  have hx_dvd_G : orderOf x ∣ Nat.card G := orderOf_dvd_natCard x
  have hx_one : orderOf x = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop.symm hx_dvd_H hx_dvd_G
  exact orderOf_eq_one_iff.mp hx_one

noncomputable def autFst
    (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H))
    (φ : MulAut (G × H)) : MulAut G := by
  let f : G → G := fun g => (φ (g, 1)).1
  let inv : G → G := fun g => (φ.symm (g, 1)).1
  have hmap_symm : ∀ g : G, φ.symm (g, 1) = (inv g, 1) := by
    intro g
    exact Prod.ext rfl (mulAutProdCoprime_map_snd_eq_one G H hcop φ.symm g)
  have hmap : ∀ g : G, φ (g, 1) = (f g, 1) := by
    intro g
    exact Prod.ext rfl (mulAutProdCoprime_map_snd_eq_one G H hcop φ g)
  refine {
    toFun := f
    invFun := inv
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_ }
  · intro g
    have hpair : (f g, 1) = φ (g, 1) := (hmap g).symm
    calc
      inv (f g) = (φ.symm (f g, 1)).1 := rfl
      _ = (φ.symm (φ (g, 1))).1 := by rw [hpair]
      _ = g := congrArg Prod.fst (φ.symm_apply_apply (g, 1))
  · intro g
    have hpair : (inv g, 1) = φ.symm (g, 1) := (hmap_symm g).symm
    calc
      f (inv g) = (φ (inv g, 1)).1 := rfl
      _ = (φ (φ.symm (g, 1))).1 := by rw [hpair]
      _ = g := congrArg Prod.fst (φ.apply_symm_apply (g, 1))
  · intro g₁ g₂
    change (φ (g₁ * g₂, 1)).1 = (φ (g₁, 1)).1 * (φ (g₂, 1)).1
    have hpair : (g₁ * g₂, (1 : H)) = (g₁, 1) * (g₂, 1) := by ext <;> simp
    have hm := congrArg (fun p : G × H => (φ p).1) hpair
    exact hm.trans (congrArg Prod.fst (map_mul φ (g₁, 1) (g₂, 1)))

noncomputable def autSnd
    (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H))
    (φ : MulAut (G × H)) : MulAut H := by
  let f : H → H := fun h => (φ (1, h)).2
  let inv : H → H := fun h => (φ.symm (1, h)).2
  have hmap_symm : ∀ h : H, φ.symm (1, h) = (1, inv h) := by
    intro h
    exact Prod.ext (mulAutProdCoprime_map_fst_eq_one G H hcop φ.symm h) rfl
  have hmap : ∀ h : H, φ (1, h) = (1, f h) := by
    intro h
    exact Prod.ext (mulAutProdCoprime_map_fst_eq_one G H hcop φ h) rfl
  refine {
    toFun := f
    invFun := inv
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_ }
  · intro h
    have hpair : (1, f h) = φ (1, h) := (hmap h).symm
    calc
      inv (f h) = (φ.symm (1, f h)).2 := rfl
      _ = (φ.symm (φ (1, h))).2 := by rw [hpair]
      _ = h := congrArg Prod.snd (φ.symm_apply_apply (1, h))
  · intro h
    have hpair : (1, inv h) = φ.symm (1, h) := (hmap_symm h).symm
    calc
      f (inv h) = (φ (1, inv h)).2 := rfl
      _ = (φ (φ.symm (1, h))).2 := by rw [hpair]
      _ = h := congrArg Prod.snd (φ.apply_symm_apply (1, h))
  · intro h₁ h₂
    change (φ (1, h₁ * h₂)).2 = (φ (1, h₁)).2 * (φ (1, h₂)).2
    have hpair : ((1 : G), h₁ * h₂) = (1, h₁) * (1, h₂) := by ext <;> simp
    have hm := congrArg (fun p : G × H => (φ p).2) hpair
    exact hm.trans (congrArg Prod.snd (map_mul φ (1, h₁) (1, h₂)))

noncomputable def mulAutProdCoprime
    (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) :
    MulAut G × MulAut H ≃* MulAut (G × H) := by
  refine {
    toFun := fun ab => MulEquiv.prodCongr ab.1 ab.2
    invFun := fun φ => (autFst G H hcop φ, autSnd G H hcop φ)
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_ }
  · intro ab
    rcases ab with ⟨a, b⟩
    ext g <;> rfl
  · intro φ
    apply MulEquiv.ext
    intro x
    rcases x with ⟨g, h⟩
    change MulEquiv.prodCongr (autFst G H hcop φ) (autSnd G H hcop φ) (g, h) = φ (g, h)
    symm
    have hg : φ (g, 1) = (autFst G H hcop φ g, 1) :=
      Prod.ext rfl (mulAutProdCoprime_map_snd_eq_one G H hcop φ g)
    have hh : φ (1, h) = (1, autSnd G H hcop φ h) :=
      Prod.ext (mulAutProdCoprime_map_fst_eq_one G H hcop φ h) rfl
    calc
      φ (g, h) = φ ((g, 1) * (1, h)) := by
        congr 1
        ext <;> simp
      _ = φ (g, 1) * φ (1, h) := map_mul φ _ _
      _ = (autFst G H hcop φ g, 1) * (1, autSnd G H hcop φ h) := by rw [hg, hh]
      _ = (autFst G H hcop φ g, autSnd G H hcop φ h) := by ext <;> simp
      _ = MulEquiv.prodCongr (autFst G H hcop φ) (autSnd G H hcop φ) (g, h) := rfl
  · intro ab₁ ab₂
    apply MulEquiv.ext
    intro x
    rcases x with ⟨g, h⟩
    apply Prod.ext <;> rfl

noncomputable def unitsZModToC (n k : ℕ)
    (hcard : Nat.card (ZMod n)ˣ = k) (hcyc : IsCyclic (ZMod n)ˣ) :
    (ZMod n)ˣ ≃* C k := by
  let e : C (Nat.card (ZMod n)ˣ) ≃* (ZMod n)ˣ := zmodCyclicMulEquiv hcyc
  exact e.symm.trans (MulEquiv.cast (M := C) hcard)

noncomputable def autCyclicToC (n k : ℕ)
    (hcard : Nat.card (ZMod n)ˣ = k) (hcyc : IsCyclic (ZMod n)ˣ) :
    MulAut (C n) ≃* C k := by
  let e0 : MulAut (C n) ≃* (ZMod (Nat.card (C n)))ˣ :=
    IsCyclic.mulAutMulEquiv (G := C n)
  let e1 : (ZMod (Nat.card (C n)))ˣ ≃* (ZMod n)ˣ :=
    MulEquiv.cast (M := fun t => (ZMod t)ˣ) (card_C n)
  exact e0.trans (e1.trans (unitsZModToC n k hcard hcyc))

lemma card_units_zmod_2 : Nat.card (ZMod 2)ˣ = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma card_units_zmod_3 : Nat.card (ZMod 3)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma card_units_zmod_4 : Nat.card (ZMod 4)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma card_units_zmod_5 : Nat.card (ZMod 5)ˣ = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

noncomputable def autC2Iso : MulAut (C 2) ≃* C 1 :=
  autCyclicToC 2 1 card_units_zmod_2 ZMod.isCyclic_units_two

noncomputable def autC3Iso : MulAut (C 3) ≃* C 2 :=
  autCyclicToC 3 2 card_units_zmod_3 (ZMod.isCyclic_units_prime (by norm_num))

noncomputable def autC4Iso : MulAut (C 4) ≃* C 2 :=
  autCyclicToC 4 2 card_units_zmod_4 ZMod.isCyclic_units_four

noncomputable def autC5Iso : MulAut (C 5) ≃* C 4 :=
  autCyclicToC 5 4 card_units_zmod_5 (ZMod.isCyclic_units_prime (by norm_num))

lemma subsingleton_mulAut_C2 : Subsingleton (MulAut (C 2)) := by
  have h : Nat.card (MulAut (C 2)) = 1 := by
    rw [IsCyclic.card_mulAut, card_C]
    decide
  exact (Nat.card_eq_one_iff_unique.mp h).1

noncomputable instance uniqueMulAutC2 : Unique (MulAut (C 2)) :=
  letI : Subsingleton (MulAut (C 2)) := subsingleton_mulAut_C2
  Unique.mk' _

lemma C2_sq_one (x : C 2) : x * x = 1 := by
  revert x
  decide

lemma V4_sq_one (x : V4) : x * x = 1 := by
  rcases x with ⟨a, b⟩
  change (a * a, b * b) = (1, 1)
  rw [C2_sq_one a, C2_sq_one b]

lemma V4_mul_eq_one_imp_eq {x y : V4} (h : x * y = 1) : x = y := by
  calc
    x = x * 1 := by rw [mul_one]
    _ = x * (y * y) := by rw [V4_sq_one y]
    _ = (x * y) * y := by rw [mul_assoc]
    _ = y := by rw [h, one_mul]

lemma V4_eq_third {a b c w : V4}
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hw : w ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : w ≠ a) (hwb : w ≠ b) : w = c := by
  by_contra hwc
  have hcw : c ≠ w := fun h => hwc h.symm
  have hset : ({1, a, b, c, w} : Finset V4).card = 5 := by
    simp [ha.symm, hb.symm, hc.symm, hw.symm,
      hab, hac, hbc, hwa.symm, hwb.symm, hcw]
  have hcard : Fintype.card V4 = 4 := by decide
  have hle := Finset.card_le_univ ({1, a, b, c, w} : Finset V4)
  rw [hset, hcard] at hle
  omega

noncomputable def nonOnePermOfMulAut (φ : MulAut V4) :
    Equiv.Perm {x : V4 // x ≠ 1} where
  toFun x := ⟨φ x.1, by
    intro h
    apply x.2
    apply φ.injective
    rw [h, map_one]⟩
  invFun x := ⟨φ.symm x.1, by
    intro h
    apply x.2
    apply φ.symm.injective
    rw [h, map_one]⟩
  left_inv x := by
    apply Subtype.ext
    exact φ.symm_apply_apply x.1
  right_inv x := by
    apply Subtype.ext
    exact φ.apply_symm_apply x.1

noncomputable def mapNonOne (p : Equiv.Perm {x : V4 // x ≠ 1}) (x : V4) : V4 :=
  if hx : x = 1 then 1 else (p ⟨x, hx⟩).1

lemma mapNonOne_one (p : Equiv.Perm {x : V4 // x ≠ 1}) : mapNonOne p 1 = 1 := by
  simp [mapNonOne]

lemma mapNonOne_of_ne (p : Equiv.Perm {x : V4 // x ≠ 1}) {x : V4} (hx : x ≠ 1) :
    mapNonOne p x = (p ⟨x, hx⟩).1 := by
  simp [mapNonOne, hx]

lemma mapNonOne_ne_one (p : Equiv.Perm {x : V4 // x ≠ 1}) {x : V4} (hx : x ≠ 1) :
    mapNonOne p x ≠ 1 := by
  rw [mapNonOne_of_ne p hx]
  exact (p ⟨x, hx⟩).2

lemma mapNonOne_mul (p : Equiv.Perm {x : V4 // x ≠ 1}) (x y : V4) :
    mapNonOne p (x * y) = mapNonOne p x * mapNonOne p y := by
  by_cases hx : x = 1
  · subst x
    simp [mapNonOne_one]
  by_cases hy : y = 1
  · subst y
    simp [mapNonOne_one]
  by_cases hxy : x = y
  · subst y
    rw [V4_sq_one x, mapNonOne_one]
    rw [← V4_sq_one (mapNonOne p x)]
  · let z := x * y
    have hz_ne_one : z ≠ 1 := by
      intro h
      exact hxy (V4_mul_eq_one_imp_eq h)
    have hz_ne_x : z ≠ x := by
      intro h
      have h' : x * y = x * 1 := by
        calc x * y = z := rfl
          _ = x := h
          _ = x * 1 := by rw [mul_one]
      exact hy (mul_left_cancel h')
    have hz_ne_y : z ≠ y := by
      intro h
      have h' : x * y = 1 * y := by
        calc x * y = z := rfl
          _ = y := h
          _ = 1 * y := by rw [one_mul]
      exact hx (mul_right_cancel h')
    let a := mapNonOne p x
    let b := mapNonOne p y
    let c := mapNonOne p z
    have ha : a ≠ 1 := mapNonOne_ne_one p hx
    have hb : b ≠ 1 := mapNonOne_ne_one p hy
    have hc : c ≠ 1 := mapNonOne_ne_one p hz_ne_one
    have hab : a ≠ b := by
      intro h
      change mapNonOne p x = mapNonOne p y at h
      rw [mapNonOne_of_ne p hx, mapNonOne_of_ne p hy] at h
      have hsub : (⟨x, hx⟩ : {x : V4 // x ≠ 1}) = ⟨y, hy⟩ := by
        apply p.injective
        exact Subtype.ext h
      exact hxy (congrArg Subtype.val hsub)
    have hac : a ≠ c := by
      intro h
      change mapNonOne p x = mapNonOne p z at h
      rw [mapNonOne_of_ne p hx, mapNonOne_of_ne p hz_ne_one] at h
      have hsub : (⟨x, hx⟩ : {x : V4 // x ≠ 1}) = ⟨z, hz_ne_one⟩ := by
        apply p.injective
        exact Subtype.ext h
      exact hz_ne_x (congrArg Subtype.val hsub).symm
    have hbc : b ≠ c := by
      intro h
      change mapNonOne p y = mapNonOne p z at h
      rw [mapNonOne_of_ne p hy, mapNonOne_of_ne p hz_ne_one] at h
      have hsub : (⟨y, hy⟩ : {x : V4 // x ≠ 1}) = ⟨z, hz_ne_one⟩ := by
        apply p.injective
        exact Subtype.ext h
      exact hz_ne_y (congrArg Subtype.val hsub).symm
    let w := a * b
    have hw : w ≠ 1 := by
      intro h
      exact hab (V4_mul_eq_one_imp_eq h)
    have hwa : w ≠ a := by
      intro h
      have h' : a * b = a * 1 := by
        calc a * b = w := rfl
          _ = a := h
          _ = a * 1 := by rw [mul_one]
      exact hb (mul_left_cancel h')
    have hwb : w ≠ b := by
      intro h
      have h' : a * b = 1 * b := by
        calc a * b = w := rfl
          _ = b := h
          _ = 1 * b := by rw [one_mul]
      exact ha (mul_right_cancel h')
    have hwc : w = c := V4_eq_third ha hb hc hw hab hac hbc hwa hwb
    change c = w
    exact hwc.symm

lemma mapNonOne_symm_apply (p : Equiv.Perm {x : V4 // x ≠ 1}) (x : V4) :
    mapNonOne p.symm (mapNonOne p x) = x := by
  by_cases hx : x = 1
  · subst x
    rw [mapNonOne_one, mapNonOne_one]
  · have hpx : mapNonOne p x ≠ 1 := mapNonOne_ne_one p hx
    have hpair : (⟨mapNonOne p x, hpx⟩ : {x : V4 // x ≠ 1}) = p ⟨x, hx⟩ := by
      apply Subtype.ext
      exact mapNonOne_of_ne p hx
    rw [mapNonOne_of_ne p.symm hpx]
    change (p.symm ⟨mapNonOne p x, hpx⟩).1 = x
    rw [hpair]
    simp

noncomputable def mulAutOfNonOnePerm (p : Equiv.Perm {x : V4 // x ≠ 1}) :
    MulAut V4 where
  toFun := mapNonOne p
  invFun := mapNonOne p.symm
  left_inv := mapNonOne_symm_apply p
  right_inv := by
    intro x
    exact mapNonOne_symm_apply p.symm x
  map_mul' := mapNonOne_mul p

lemma card_nonOne_V4 : Fintype.card {x : V4 // x ≠ 1} = 3 := by
  decide

noncomputable def nonOneEquivFin3 : {x : V4 // x ≠ 1} ≃ Fin 3 :=
  Fintype.equivFinOfCardEq card_nonOne_V4

noncomputable def autV4ToPerm : MulAut V4 →* Equiv.Perm (Fin 3) where
  toFun φ := (nonOneEquivFin3.symm.trans (nonOnePermOfMulAut φ)).trans nonOneEquivFin3
  map_one' := by
    apply Equiv.ext
    intro i
    change nonOneEquivFin3 ((nonOnePermOfMulAut 1) (nonOneEquivFin3.symm i)) = i
    have hfix : (nonOnePermOfMulAut (1 : MulAut V4)) (nonOneEquivFin3.symm i) =
        nonOneEquivFin3.symm i := by
      apply Subtype.ext
      rfl
    rw [hfix]
    exact nonOneEquivFin3.apply_symm_apply i
  map_mul' := by
    intro φ ψ
    apply Equiv.ext
    intro i
    change nonOneEquivFin3 ((nonOnePermOfMulAut (φ * ψ)) (nonOneEquivFin3.symm i)) =
      ((nonOneEquivFin3.symm.trans (nonOnePermOfMulAut φ)).trans nonOneEquivFin3 *
        (nonOneEquivFin3.symm.trans (nonOnePermOfMulAut ψ)).trans nonOneEquivFin3) i
    rw [Equiv.Perm.mul_apply]
    change nonOneEquivFin3 ((nonOnePermOfMulAut (φ * ψ)) (nonOneEquivFin3.symm i)) =
      nonOneEquivFin3 ((nonOnePermOfMulAut φ)
        (nonOneEquivFin3.symm (nonOneEquivFin3 ((nonOnePermOfMulAut ψ) (nonOneEquivFin3.symm i)))))
    rw [Equiv.symm_apply_apply]
    apply congrArg nonOneEquivFin3
    apply Subtype.ext
    rfl

noncomputable def permToAutV4 (σ : Equiv.Perm (Fin 3)) : MulAut V4 :=
  mulAutOfNonOnePerm ((nonOneEquivFin3.trans σ).trans nonOneEquivFin3.symm)

lemma autV4ToPerm_injective : Function.Injective autV4ToPerm := by
  intro φ ψ h
  apply MulEquiv.ext
  intro x
  by_cases hx : x = 1
  · subst x
    simp
  · have hnon : nonOnePermOfMulAut φ ⟨x, hx⟩ = nonOnePermOfMulAut ψ ⟨x, hx⟩ := by
      have hi := congrArg (fun σ : Equiv.Perm (Fin 3) => σ (nonOneEquivFin3 ⟨x, hx⟩)) h
      change nonOneEquivFin3 (nonOnePermOfMulAut φ (nonOneEquivFin3.symm (nonOneEquivFin3 ⟨x, hx⟩))) =
        nonOneEquivFin3 (nonOnePermOfMulAut ψ (nonOneEquivFin3.symm (nonOneEquivFin3 ⟨x, hx⟩))) at hi
      have hi' : nonOneEquivFin3 (nonOnePermOfMulAut φ ⟨x, hx⟩) =
          nonOneEquivFin3 (nonOnePermOfMulAut ψ ⟨x, hx⟩) := by
        simpa using hi
      exact nonOneEquivFin3.injective hi'
    exact congrArg Subtype.val hnon

lemma autV4ToPerm_surjective : Function.Surjective autV4ToPerm := by
  intro σ
  refine ⟨permToAutV4 σ, ?_⟩
  apply Equiv.ext
  intro i
  change nonOneEquivFin3 ((nonOnePermOfMulAut (permToAutV4 σ)) (nonOneEquivFin3.symm i)) = σ i
  have hperm : nonOnePermOfMulAut (permToAutV4 σ) =
      (nonOneEquivFin3.trans σ).trans nonOneEquivFin3.symm := by
    apply Equiv.ext
    intro z
    apply Subtype.ext
    exact mapNonOne_of_ne _ z.2
  rw [hperm]
  change nonOneEquivFin3 (((nonOneEquivFin3.trans σ).trans nonOneEquivFin3.symm)
      (nonOneEquivFin3.symm i)) = σ i
  simp

noncomputable def autV4Iso : MulAut V4 ≃* Equiv.Perm (Fin 3) :=
  MulEquiv.ofBijective autV4ToPerm ⟨autV4ToPerm_injective, autV4ToPerm_surjective⟩

lemma coprime_card_2_15 : Nat.Coprime (Nat.card (C 2)) (Nat.card (C 3 × C 5)) := by
  have h35 : Nat.card (C 3 × C 5) = 15 := by
    rw [Nat.card_prod, card_C, card_C]
  rw [card_C, h35]
  norm_num

lemma coprime_card_3_5 : Nat.Coprime (Nat.card (C 3)) (Nat.card (C 5)) := by
  rw [card_C, card_C]
  norm_num

noncomputable def autAiso : MulAut (C 2 × (C 3 × C 5)) ≃* (C 2 × C 4) := by
  let e1 : MulAut (C 2 × (C 3 × C 5)) ≃* MulAut (C 2) × MulAut (C 3 × C 5) :=
    (mulAutProdCoprime (C 2) (C 3 × C 5) coprime_card_2_15).symm
  let e2 : MulAut (C 2) × MulAut (C 3 × C 5) ≃*
      MulAut (C 2) × (MulAut (C 3) × MulAut (C 5)) :=
    MulEquiv.prodCongr (MulEquiv.refl (MulAut (C 2)))
      ((mulAutProdCoprime (C 3) (C 5) coprime_card_3_5).symm)
  let e3 : MulAut (C 2) × (MulAut (C 3) × MulAut (C 5)) ≃*
      MulAut (C 3) × MulAut (C 5) := MulEquiv.uniqueProd
  let e4 : MulAut (C 3) × MulAut (C 5) ≃* (C 2 × C 4) :=
    MulEquiv.prodCongr autC3Iso autC5Iso
  exact e1.trans (e2.trans (e3.trans e4))

lemma card_autA : Nat.card (MulAut (C 2 × (C 3 × C 5))) = 8 := by
  rw [Nat.card_congr autAiso.toEquiv]
  simp

noncomputable def iso6 : C 6 ≃* C 3 × C 2 :=
  cyclicProdIso (by decide : Nat.Coprime 3 2)

noncomputable def groupIsoB : C 6 × C 2 ≃* C 3 × V4 :=
  (MulEquiv.prodCongr iso6 (MulEquiv.refl (C 2))).trans
    (MulEquiv.prodAssoc (M := C 3) (N := C 2) (P := C 2))

lemma card_V4 : Nat.card V4 = 4 := by
  rw [Nat.card_prod, card_C]

lemma coprime_card_3_V4 : Nat.Coprime (Nat.card (C 3)) (Nat.card V4) := by
  rw [card_C, card_V4]
  norm_num

noncomputable def autBiso : MulAut (C 6 × C 2) ≃* C 2 × Equiv.Perm (Fin 3) := by
  let e1 : MulAut (C 6 × C 2) ≃* MulAut (C 3 × V4) := MulAut.congr groupIsoB
  let e2 : MulAut (C 3 × V4) ≃* MulAut (C 3) × MulAut V4 :=
    (mulAutProdCoprime (C 3) V4 coprime_card_3_V4).symm
  let e3 : MulAut (C 3) × MulAut V4 ≃* C 2 × Equiv.Perm (Fin 3) :=
    MulEquiv.prodCongr autC3Iso autV4Iso
  exact e1.trans (e2.trans e3)

lemma card_perm_fin3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]
  norm_num

lemma card_autB : Nat.card (MulAut (C 6 × C 2)) = 12 := by
  rw [Nat.card_congr autBiso.toEquiv, Nat.card_prod, card_C, card_perm_fin3]

noncomputable def iso12 : C 12 ≃* C 4 × C 3 :=
  cyclicProdIso (by decide : Nat.Coprime 4 3)

noncomputable def groupIsoC : C 12 × C 5 ≃* C 4 × (C 3 × C 5) :=
  (MulEquiv.prodCongr iso12 (MulEquiv.refl (C 5))).trans
    (MulEquiv.prodAssoc (M := C 4) (N := C 3) (P := C 5))

lemma coprime_card_4_15 : Nat.Coprime (Nat.card (C 4)) (Nat.card (C 3 × C 5)) := by
  have h35 : Nat.card (C 3 × C 5) = 15 := by
    rw [Nat.card_prod, card_C, card_C]
  rw [card_C, h35]
  norm_num

noncomputable def autCiso : MulAut (C 12 × C 5) ≃* (C 2 × C 2 × C 4) := by
  let e1 : MulAut (C 12 × C 5) ≃* MulAut (C 4 × (C 3 × C 5)) := MulAut.congr groupIsoC
  let e2 : MulAut (C 4 × (C 3 × C 5)) ≃* MulAut (C 4) × MulAut (C 3 × C 5) :=
    (mulAutProdCoprime (C 4) (C 3 × C 5) coprime_card_4_15).symm
  let e3 : MulAut (C 4) × MulAut (C 3 × C 5) ≃*
      MulAut (C 4) × (MulAut (C 3) × MulAut (C 5)) :=
    MulEquiv.prodCongr (MulEquiv.refl (MulAut (C 4)))
      ((mulAutProdCoprime (C 3) (C 5) coprime_card_3_5).symm)
  let e4 : MulAut (C 4) × (MulAut (C 3) × MulAut (C 5)) ≃* (C 2 × C 2 × C 4) :=
    MulEquiv.prodCongr autC4Iso (MulEquiv.prodCongr autC3Iso autC5Iso)
  exact e1.trans (e2.trans (e3.trans e4))

lemma card_autC : Nat.card (MulAut (C 12 × C 5)) = 16 := by
  rw [Nat.card_congr autCiso.toEquiv]
  simp

noncomputable def groupIsoC60 : C 12 × C 5 ≃* C 60 :=
  (cyclicProdIso (by decide : Nat.Coprime 12 5)).symm

noncomputable def autToUnits60 : MulAut (C 12 × C 5) ≃* (ZMod 60)ˣ := by
  let e0 : MulAut (C 12 × C 5) ≃* MulAut (C 60) := MulAut.congr groupIsoC60
  let e1 : MulAut (C 60) ≃* (ZMod (Nat.card (C 60)))ˣ :=
    IsCyclic.mulAutMulEquiv (G := C 60)
  let e2 : (ZMod (Nat.card (C 60)))ˣ ≃* (ZMod 60)ˣ :=
    MulEquiv.cast (M := fun t => (ZMod t)ˣ) (card_C 60)
  exact e0.trans (e1.trans e2)

lemma card_units_zmod_60 : Nat.card (ZMod 60)ˣ = 16 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

theorem main :
    Nonempty (MulAut (C 2) ≃* C 1) ∧
    Nonempty (MulAut (C 3) ≃* C 2) ∧
    Nonempty (MulAut (C 4) ≃* C 2) ∧
    Nonempty (MulAut (C 5) ≃* C 4) ∧
    Nonempty (MulAut V4 ≃* Equiv.Perm (Fin 3)) ∧
    Nonempty (C 6 ≃* C 3 × C 2) ∧
    Nonempty (C 12 ≃* C 4 × C 3) ∧
    Nonempty (C 6 × C 2 ≃* C 3 × V4) ∧
    Nonempty (C 12 × C 5 ≃* C 4 × (C 3 × C 5)) ∧
    Nonempty (MulAut (C 2 × (C 3 × C 5)) ≃* (C 2 × C 4)) ∧
    Nat.card (MulAut (C 2 × (C 3 × C 5))) = 8 ∧
    Nonempty (MulAut (C 6 × C 2) ≃* (C 2 × Equiv.Perm (Fin 3))) ∧
    Nat.card (MulAut (C 6 × C 2)) = 12 ∧
    Nonempty (MulAut (C 12 × C 5) ≃* (C 2 × C 2 × C 4)) ∧
    Nat.card (MulAut (C 12 × C 5)) = 16 ∧
    Nonempty (C 12 × C 5 ≃* C 60) ∧
    Nonempty (MulAut (C 12 × C 5) ≃* (ZMod 60)ˣ) ∧
    Nat.card (ZMod 60)ˣ = 16 := by
  exact ⟨⟨autC2Iso⟩, ⟨autC3Iso⟩, ⟨autC4Iso⟩, ⟨autC5Iso⟩, ⟨autV4Iso⟩,
    ⟨iso6⟩, ⟨iso12⟩, ⟨groupIsoB⟩, ⟨groupIsoC⟩,
    ⟨autAiso⟩, card_autA, ⟨autBiso⟩, card_autB, ⟨autCiso⟩, card_autC,
    ⟨groupIsoC60⟩, ⟨autToUnits60⟩, card_units_zmod_60⟩

end Arche.Lessons.EasyPieces.AutomorphismsOfProducts