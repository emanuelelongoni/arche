import Mathlib

/-!
Certificates for worked solutions of exercises on `S₃` and `S₃ × C₂`.
`S₃` is `Equiv.Perm (Fin 3)`, with the points `1, 2, 3` written `0, 1, 2`.
-/

namespace Arche.Lessons.Sol.L8.B32

open Equiv Equiv.Perm

abbrev S3 := Perm (Fin 3)
/-- The 3-cycle `(1 2 3)`. -/
def a : S3 := finRotate 3
/-- The transposition `(1 2)`. -/
def b : S3 := swap 0 1

lemma normal_form_S3 : ∀ x : S3, ∃ i : Fin 3, ∃ j : Fin 2, x = a ^ (i : ℕ) * b ^ (j : ℕ) := by
  decide

lemma hom_ext_S3 {H : Type*} [Group H] {f g : S3 →* H} (ha : f a = g a) (hb : f b = g b) :
    f = g := by
  ext x
  obtain ⟨i, j, rfl⟩ := normal_form_S3 x
  simp only [map_mul, map_pow, ha, hb]

lemma aut_ext {α β : MulAut S3} (ha : α a = β a) (hb : α b = β b) : α = β := by
  have := hom_ext_S3 (f := α.toMonoidHom) (g := β.toMonoidHom) ha hb
  exact MulEquiv.ext fun x => DFunLike.congr_fun this x

lemma orderOf3 (x : S3) (h : x ^ 3 = 1) (h1 : x ≠ 1) : orderOf x = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime h h1

lemma orderOf2 {G : Type*} [Group G] (x : G) (h : x ^ 2 = 1) (h1 : x ≠ 1) : orderOf x = 2 :=
  orderOf_eq_prime h h1

lemma center_S3 : Subgroup.center S3 = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_center_iff] at hz
  rw [Subgroup.mem_bot]
  revert hz
  revert z
  decide

lemma ker_conj (G : Type*) [Group G] : (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have := DFunLike.congr_fun h x
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro h
    ext x
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← h x, mul_inv_cancel_right]

lemma conj_inj_S3 : Function.Injective (MulAut.conj : S3 →* MulAut S3) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_conj, center_S3]

instance : Finite (MulAut S3) :=
  Finite.of_injective (fun α => (α : S3 → S3)) DFunLike.coe_injective

lemma aut_pair (α : MulAut S3) :
    (α a) ^ 3 = 1 ∧ α a ≠ 1 ∧ (α b) ^ 2 = 1 ∧ α b ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_pow, show a ^ 3 = 1 by decide, map_one]
  · rw [Ne, map_eq_one_iff α α.injective]; decide
  · rw [← map_pow, show b ^ 2 = 1 by decide, map_one]
  · rw [Ne, map_eq_one_iff α α.injective]; decide

lemma card_aut_le : Nat.card (MulAut S3) ≤ 6 := by
  let T : Finset (S3 × S3) :=
    Finset.univ.filter fun p => p.1 ^ 3 = 1 ∧ p.1 ≠ 1 ∧ p.2 ^ 2 = 1 ∧ p.2 ≠ 1
  have hT : T.card = 6 := by decide
  let f : MulAut S3 → T := fun α => ⟨(α a, α b), by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact aut_pair α⟩
  have hf : Function.Injective f := by
    intro α β h
    have h' := Subtype.ext_iff.mp h
    exact aut_ext (Prod.ext_iff.mp h').1 (Prod.ext_iff.mp h').2
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_finsetCard, hT] at this

lemma card_inn : Nat.card (MulAut.conj : S3 →* MulAut S3).range = 6 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective conj_inj_S3).toEquiv, Nat.card_eq_fintype_card]
  rfl

lemma card_aut : Nat.card (MulAut S3) = 6 := by
  refine le_antisymm card_aut_le ?_
  rw [← card_inn]
  exact Subgroup.card_le_card_group _

lemma aut_inner (α : MulAut S3) : ∃ g : S3, α = MulAut.conj g := by
  have h : (MulAut.conj : S3 →* MulAut S3).range = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [card_inn, card_aut])
  have : α ∈ (MulAut.conj : S3 →* MulAut S3).range := h ▸ Subgroup.mem_top α
  obtain ⟨g, hg⟩ := this
  exact ⟨g, hg.symm⟩

/-- x.grp.zoo.symmetric-group-s3.08.solution -/
theorem s3_08 :
    -- B
    (∀ x : S3, ∃ i j : ℕ, x = a ^ i * b ^ j) ∧
    (∀ (α : MulAut S3) (i j : ℕ), α (a ^ i * b ^ j) = α a ^ i * α b ^ j) ∧
    (∀ α β : MulAut S3, α a = β a → α b = β b → α = β) ∧
    -- C
    (∀ α : MulAut S3, orderOf (α a) = 3 ∧ orderOf (α b) = 2) ∧
    Nat.card {x : S3 // orderOf x = 3} = 2 ∧ Nat.card {x : S3 // orderOf x = 2} = 3 ∧
    -- D
    Nat.card (MulAut S3) ≤ 6 ∧
    -- E
    (MulAut.conj : S3 →* MulAut S3).ker = Subgroup.center S3 ∧ Subgroup.center S3 = ⊥ ∧
    Nat.card (MulAut.conj : S3 →* MulAut S3).range = 6 ∧
    -- F
    (∀ α : MulAut S3, ∃ g : S3, α = MulAut.conj g) ∧
    -- G is false
    ((¬ ∀ x y : S3, x * y = y * x) ∧ MulAut.conj b a = a ^ 2 ∧ a ^ 2 ≠ a ∧
      ¬ ∀ α : MulAut S3, α a = a) := by
  have h3 : ∀ x : S3, orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := by
    intro x
    constructor
    · intro h
      refine ⟨by have := pow_orderOf_eq_one x; rwa [h] at this, fun h1 => ?_⟩
      rw [h1, orderOf_one] at h; omega
    · rintro ⟨h, h1⟩; exact orderOf3 x h h1
  have h2 : ∀ x : S3, orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
    intro x
    constructor
    · intro h
      refine ⟨by have := pow_orderOf_eq_one x; rwa [h] at this, fun h1 => ?_⟩
      rw [h1, orderOf_one] at h; omega
    · rintro ⟨h, h1⟩; exact orderOf2 x h h1
  refine ⟨?_, ?_, fun α β => aut_ext, ?_, ?_, ?_, card_aut_le, ker_conj _, center_S3, card_inn,
    aut_inner, ?_, by decide, by decide, ?_⟩
  · intro x
    obtain ⟨i, j, h⟩ := normal_form_S3 x
    exact ⟨i, j, h⟩
  · intro α i j; simp only [map_mul, map_pow]
  · intro α
    obtain ⟨p, q, r, s⟩ := aut_pair α
    exact ⟨(h3 _).2 ⟨p, q⟩, (h2 _).2 ⟨r, s⟩⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight h3), Nat.card_eq_fintype_card]; rfl
  · rw [Nat.card_congr (Equiv.subtypeEquivRight h2), Nat.card_eq_fintype_card]; rfl
  · decide
  · intro h
    have := h (MulAut.conj b)
    revert this
    decide

/-- x.grp.zoo.symmetric-group-s3.09.solution -/
theorem s3_09 :
    -- the relabelling rule
    (∀ z : S3, z * swap (0 : Fin 3) 1 * z⁻¹ = swap (z 0) (z 1)) ∧
    (∀ z : S3, (z * swap (0 : Fin 3) 1 * z⁻¹) (z 0) = z (swap (0 : Fin 3) 1 0) ∧
      z (swap (0 : Fin 3) 1 0) = z 1 ∧
      (z * swap (0 : Fin 3) 1 * z⁻¹) (z 1) = z 0 ∧ (z * swap (0 : Fin 3) 1 * z⁻¹) (z 2) = z 2) ∧
    -- the missing step
    (∀ z : S3, z * swap (0 : Fin 3) 1 * z⁻¹ = swap (0 : Fin 3) 1 →
      swap (z 0) (z 1) = swap (0 : Fin 3) 1 ∧ ({z 0, z 1} : Finset (Fin 3)) = {0, 1} ∧ z 2 = 2) ∧
    -- the whole proof
    Subgroup.center S3 = ⊥ :=
  ⟨by decide, by decide, by decide, center_S3⟩

/-! ### Groups of order six -/

section Six

variable {H : Type*} [Group H]

def word (x y : H) (p : ZMod 3 × ZMod 2) : H := x ^ p.1.val * y ^ p.2.val

lemma pow_val_add {n : ℕ} [NeZero n] {x : H} (hx : x ^ n = 1) (i k : ZMod n) :
    x ^ i.val * x ^ k.val = x ^ (i + k).val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hx]

lemma word_rule {x y : H} (hx : x ^ 3 = 1) (hy : y ^ 2 = 1) (h : y * x * y⁻¹ = x⁻¹)
    (i k : ZMod 3) (j l : ZMod 2) :
    word x y (i, j) * word x y (k, l) = word x y (i + (-1) ^ j.val * k, j + l) := by
  have hj : j = 0 ∨ j = 1 := by revert j; decide
  unfold word
  dsimp only
  rcases hj with rfl | rfl
  · rw [ZMod.val_zero, pow_zero, pow_zero, mul_one, one_mul, zero_add, ← mul_assoc,
      pow_val_add hx]
  · have h1 : y * x ^ k.val = x ^ (-k).val * y := by
      have hinv : (x ^ k.val)⁻¹ = x ^ (-k).val := by
        apply inv_eq_of_mul_eq_one_right
        rw [pow_val_add hx, add_neg_cancel, ZMod.val_zero, pow_zero]
      have : y * x ^ k.val * y⁻¹ = x ^ (-k).val := by
        rw [← conj_pow, h, inv_pow, hinv]
      rw [← this, inv_mul_cancel_right]
    rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, pow_one, neg_one_mul]
    calc x ^ i.val * y * (x ^ k.val * y ^ l.val)
        = x ^ i.val * (y * x ^ k.val) * y ^ l.val := by group
      _ = (x ^ i.val * x ^ (-k).val) * (y ^ (1 : ZMod 2).val * y ^ l.val) := by
          rw [h1, show (1 : ZMod 2).val = 1 from rfl, pow_one]; group
      _ = _ := by rw [pow_val_add hx, pow_val_add hy]

end Six

/-- x.grp.zoo.symmetric-group-s3.10.solution -/
theorem s3_10 (G : Type*) [Group G] (h6 : Nat.card G = 6)
    (hna : ¬ ∀ g h : G, g * h = h * g) :
    ∃ x y : G, orderOf x = 3 ∧ orderOf y = 2 ∧
      Nat.card (Subgroup.zpowers x) = 3 ∧ (Subgroup.zpowers x).index = 2 ∧
      (Subgroup.zpowers x).Normal ∧ y ∉ Subgroup.zpowers x ∧
      y * x * y⁻¹ ∈ Subgroup.zpowers x ∧ orderOf (y * x * y⁻¹) = 3 ∧
      (y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x ^ 2) ∧
      (Commute x y → 6 ∣ Nat.card (Subgroup.closure {x, y}) ∧ Subgroup.closure {x, y} = ⊤ ∧
        ∀ g h : G, g * h = h * g) ∧
      y * x * y⁻¹ = x⁻¹ ∧
      (∀ g : G, g ∈ Subgroup.zpowers x ∨ y⁻¹ * g ∈ Subgroup.zpowers x) ∧
      Function.Bijective (fun p : ZMod 3 × ZMod 2 => x ^ p.1.val * y ^ p.2.val) ∧
      (∀ (i k : ZMod 3) (j l : ZMod 2),
        (x ^ i.val * y ^ j.val) * (x ^ k.val * y ^ l.val)
          = x ^ (i + (-1) ^ j.val * k).val * y ^ (j + l).val) ∧
      a ^ 3 = 1 ∧ b ^ 2 = 1 ∧ b * a * b⁻¹ = a⁻¹ ∧
      Function.Bijective (fun p : ZMod 3 × ZMod 2 => a ^ p.1.val * b ^ p.2.val) ∧
      (∀ (i k : ZMod 3) (j l : ZMod 2),
        (a ^ i.val * b ^ j.val) * (a ^ k.val * b ^ l.val)
          = a ^ (i + (-1) ^ j.val * k).val * b ^ (j + l).val) ∧
      ∃ e : G ≃* S3, ∀ (i : ZMod 3) (j : ZMod 2),
        e (x ^ i.val * y ^ j.val) = a ^ i.val * b ^ j.val := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h6]; norm_num)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h6]; norm_num)
  have hx3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
  have hy2 : y ^ 2 = 1 := hy ▸ pow_orderOf_eq_one y
  have hN : Nat.card (Subgroup.zpowers x) = 3 := by rw [Nat.card_zpowers, hx]
  have hind : (Subgroup.zpowers x).index = 2 := by
    have := (Subgroup.zpowers x).card_mul_index
    rw [hN, h6] at this; omega
  have hnorm := Subgroup.normal_of_index_eq_two hind
  have hyN : y ∉ Subgroup.zpowers x := by
    intro h
    have := Subgroup.orderOf_dvd_natCard _ h
    rw [hN, hy] at this; omega
  have hcm : y * x * y⁻¹ ∈ Subgroup.zpowers x :=
    hnorm.conj_mem x (Subgroup.mem_zpowers x) y
  have hco : orderOf (y * x * y⁻¹) = 3 := by
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hx]
  have hor : y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x ^ 2 := by
    obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.mpr hcm
    dsimp only at hn
    rw [pow_eq_pow_mod n hx3] at hn
    have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h : n % 3
    · rw [pow_zero] at hn
      rw [← hn, orderOf_one] at hco; omega
    · rw [pow_one] at hn; exact Or.inl hn.symm
    · exact Or.inr hn.symm
  have hcomm : Commute x y → 6 ∣ Nat.card (Subgroup.closure {x, y}) ∧
      Subgroup.closure {x, y} = ⊤ ∧ ∀ g h : G, g * h = h * g := by
    intro hc
    have mx : x ∈ Subgroup.closure {x, y} := Subgroup.subset_closure (by simp)
    have my : y ∈ Subgroup.closure {x, y} := Subgroup.subset_closure (by simp)
    have d3 := Subgroup.orderOf_dvd_natCard _ mx
    have d2 := Subgroup.orderOf_dvd_natCard _ my
    rw [hx] at d3; rw [hy] at d2
    have d6 : 6 ∣ Nat.card (Subgroup.closure {x, y}) := by omega
    have htop : Subgroup.closure {x, y} = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      have := Subgroup.card_subgroup_dvd_card (Subgroup.closure {x, y})
      exact Nat.dvd_antisymm this (h6 ▸ d6)
    refine ⟨d6, htop, ?_⟩
    have hcl := Subgroup.isMulCommutative_closure (k := ({x, y} : Set G)) (by
      intro p hp q hq _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rfl
      · exact hc.eq
      · exact hc.eq.symm
      · rfl)
    intro g h
    have := hcl.is_comm.comm ⟨g, htop ▸ Subgroup.mem_top g⟩ ⟨h, htop ▸ Subgroup.mem_top h⟩
    exact congrArg Subtype.val this
  have hinv : y * x * y⁻¹ = x⁻¹ := by
    have hx2 : x ^ 2 = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact hx3)
    rcases hor with h | h
    · exact absurd (hcomm (mul_inv_eq_iff_eq_mul.mp h).symm).2.2 hna
    · rw [h, hx2]
  have hcos : ∀ g : G, g ∈ Subgroup.zpowers x ∨ y⁻¹ * g ∈ Subgroup.zpowers x := by
    intro g
    by_cases hg : g ∈ Subgroup.zpowers x
    · exact Or.inl hg
    · right
      rw [Subgroup.mul_mem_iff_of_index_two hind, inv_mem_iff]
      exact iff_of_false hyN hg
  have hbij : Function.Bijective (word x y) := by
    rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨fun g => ?_, by rw [h6, Nat.card_prod]; simp⟩
    have key : ∀ h ∈ Subgroup.zpowers x, ∃ i : ZMod 3, x ^ i.val = h := by
      intro h hh
      obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers.mpr hh
      refine ⟨(n : ZMod 3), ?_⟩
      rw [ZMod.val_natCast, ← pow_eq_pow_mod n hx3]; exact hn
    rcases hcos g with hg | hg
    · obtain ⟨i, hi⟩ := key g hg
      exact ⟨(i, 0), by simp [word, hi]⟩
    · have : g * y⁻¹ ∈ Subgroup.zpowers x := by
        have := hnorm.conj_mem _ hg y
        simpa [mul_assoc] using this
      obtain ⟨i, hi⟩ := key _ this
      refine ⟨(i, 1), ?_⟩
      simp [word, hi, show (1 : ZMod 2).val = 1 from rfl]
  have ha3 : a ^ 3 = 1 := by decide
  have hb2 : b ^ 2 = 1 := by decide
  have hab : b * a * b⁻¹ = a⁻¹ := by decide
  have hbijS : Function.Bijective (word a b) := by
    unfold word; decide
  have ruleG := word_rule hx3 hy2 hinv
  have ruleS := word_rule ha3 hb2 hab
  refine ⟨x, y, hx, hy, hN, hind, hnorm, hyN, hcm, hco, hor, hcomm, hinv, hcos, hbij, ruleG,
    ha3, hb2, hab, hbijS, ruleS, ?_⟩
  let eG := Equiv.ofBijective _ hbij
  let eS := Equiv.ofBijective _ hbijS
  have hmul : ∀ g h : G, eS (eG.symm (g * h)) = eS (eG.symm g) * eS (eG.symm h) := by
    intro g h
    obtain ⟨⟨i, j⟩, rfl⟩ := eG.surjective g
    obtain ⟨⟨k, l⟩, rfl⟩ := eG.surjective h
    have : eG (i, j) * eG (k, l) = eG (i + (-1) ^ j.val * k, j + l) := ruleG i k j l
    rw [this]
    simp only [Equiv.symm_apply_apply]
    exact (ruleS i k j l).symm
  refine ⟨{ eG.symm.trans eS with map_mul' := hmul }, fun i j => ?_⟩
  change eS (eG.symm (eG (i, j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-! ### Subgroups of `S₃` -/

lemma subgroup_cases (L : Subgroup S3) :
    L = ⊥ ∨ L = alternatingGroup (Fin 3) ∨ L = ⊤ ∨
      ∃ t : S3, t.IsSwap ∧ L = Subgroup.zpowers t := by
  have h6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  have hd := Subgroup.card_subgroup_dvd_card L
  rw [h6] at hd
  have hle : Nat.card L ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  have hpos : 0 < Nat.card L := Nat.card_pos
  have hcases : Nat.card L = 1 ∨ Nat.card L = 2 ∨ Nat.card L = 3 ∨ Nat.card L = 6 := by
    interval_cases h : Nat.card L <;> omega
  have hpow : ∀ x ∈ L, x ^ Nat.card L = 1 := by
    intro x hx
    exact orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard L hx)
  rcases hcases with h | h | h | h
  · exact Or.inl (Subgroup.eq_bot_of_card_eq L h)
  · right; right; right
    have : L ≠ ⊥ := by
      intro hb; rw [hb, Subgroup.card_bot] at h; omega
    obtain ⟨x, hx1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp this)
    have hx1' : (x : S3) ≠ 1 := fun e => hx1 (Subtype.ext e)
    have hx2 : (x : S3) ^ 2 = 1 := by have := hpow x x.2; rwa [h] at this
    have hsw : ∀ z : S3, z ^ 2 = 1 → z ≠ 1 → z.IsSwap := by
      unfold Equiv.Perm.IsSwap; decide
    refine ⟨x, hsw _ hx2 hx1', (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm⟩
    · rw [Subgroup.zpowers_le]; exact x.2
    · rw [Nat.card_zpowers, orderOf2 _ hx2 hx1', h]
  · right; left
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      have : ∀ z : S3, z ^ 3 = 1 → Perm.sign z = 1 := by decide
      exact mem_alternatingGroup.mpr (this x (by have := hpow x hx; rwa [h] at this))
    · rw [h, show Nat.card (alternatingGroup (Fin 3)) = 3 by rw [Nat.card_eq_fintype_card]; rfl]
  · exact Or.inr (Or.inr (Or.inl (Subgroup.eq_top_of_card_eq L (by rw [h, h6]))))

lemma swap_sq : ∀ t : S3, t.IsSwap → t ^ 2 = 1 ∧ t ≠ 1 := by
  unfold Equiv.Perm.IsSwap; decide

lemma mem_zpowers_invol {x t : S3} (ht : t ^ 2 = 1) :
    x ∈ Subgroup.zpowers t ↔ x = 1 ∨ x = t := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers.mpr h
    dsimp only at hn
    rw [pow_eq_pow_mod n ht] at hn
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [e, pow_zero] at hn; exact Or.inl hn.symm
    · rw [e, pow_one] at hn; exact Or.inr hn.symm
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

def conjSub (g : S3) (L : Subgroup S3) : Subgroup S3 := L.map (MulAut.conj g).toMonoidHom

lemma conjSub_zpowers (g t : S3) :
    conjSub g (Subgroup.zpowers t) = Subgroup.zpowers (g * t * g⁻¹) := by
  rw [conjSub, MonoidHom.map_zpowers]; rfl

lemma conjSub_card (g : S3) (L : Subgroup S3) : Nat.card (conjSub g L) = Nat.card L :=
  (Nat.card_congr ((MulAut.conj g).subgroupMap L).toEquiv).symm

lemma conjSub_normal (g : S3) (L : Subgroup S3) [L.Normal] : conjSub g L = L := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨x, hx, rfl⟩
    exact (inferInstance : L.Normal).conj_mem x hx g
  · rw [conjSub_card]

lemma card_swap {t : S3} (ht : t.IsSwap) : Nat.card (Subgroup.zpowers t) = 2 := by
  rw [Nat.card_zpowers, orderOf2 _ (swap_sq t ht).1 (swap_sq t ht).2]

lemma zpowers_swap_inj {s t : S3} (hs : s.IsSwap) (ht : t.IsSwap)
    (h : Subgroup.zpowers s = Subgroup.zpowers t) : s = t := by
  have : s ∈ Subgroup.zpowers t := h ▸ Subgroup.mem_zpowers s
  rcases (mem_zpowers_invol (swap_sq t ht).1).mp this with e | e
  · exact absurd e (swap_sq s hs).2
  · exact e

lemma card_swaps : Nat.card {t : S3 // t.IsSwap} = 3 := by
  have h : ∀ t : S3, t.IsSwap ↔ t ^ 2 = 1 ∧ t ≠ 1 := by
    unfold Equiv.Perm.IsSwap; decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]; rfl

/-- x.grp.zoo.symmetric-group-s3.11.solution -/
theorem s3_11 :
    let c : S3 → Subgroup S3 → Subgroup S3 := fun g L => L.map (MulAut.conj g).toMonoidHom
    -- the six subgroups
    (∀ L : Subgroup S3, L = ⊥ ∨ L = alternatingGroup (Fin 3) ∨ L = ⊤ ∨
      ∃ t : S3, t.IsSwap ∧ L = Subgroup.zpowers t) ∧
    Nat.card (Subgroup S3) = 6 ∧
    -- the stabiliser is the normaliser
    (∀ (g : S3) (L : Subgroup S3), c g L = L ↔ g ∈ Subgroup.normalizer (L : Set S3)) ∧
    (∀ (g : S3) (L : Subgroup S3), Nat.card (c g L) = Nat.card L) ∧
    -- three fixed points
    (∀ g : S3, c g ⊥ = ⊥ ∧ c g (alternatingGroup (Fin 3)) = alternatingGroup (Fin 3) ∧
      c g ⊤ = ⊤) ∧
    -- the three subgroups of order two form one orbit
    (∀ t : S3, t.IsSwap → Nat.card (Subgroup.zpowers t) = 2 ∧
      Set.range (fun g => c g (Subgroup.zpowers t))
        = {L | ∃ s : S3, s.IsSwap ∧ L = Subgroup.zpowers s} ∧
      Nat.card (Set.range fun g => c g (Subgroup.zpowers t)) = 3) ∧
    -- their stabilisers
    (∀ t : S3, t.IsSwap → ∀ g : S3, c g (Subgroup.zpowers t) = Subgroup.zpowers t ↔
      g ∈ Subgroup.zpowers t) := by
  intro c
  have hc : ∀ g L, c g L = conjSub g L := fun _ _ => rfl
  have hconj : ∀ s t : S3, s.IsSwap → t.IsSwap → ∃ g : S3, g * s * g⁻¹ = t := by
    unfold Equiv.Perm.IsSwap; decide
  have hsw : ∀ g t : S3, t.IsSwap → (g * t * g⁻¹).IsSwap := by
    unfold Equiv.Perm.IsSwap; decide
  have horb : ∀ t : S3, t.IsSwap → Set.range (fun g => c g (Subgroup.zpowers t))
      = {L | ∃ s : S3, s.IsSwap ∧ L = Subgroup.zpowers s} := by
    intro t ht
    ext L
    simp only [Set.mem_range, Set.mem_ofPred_eq, hc, conjSub_zpowers]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨_, hsw g t ht, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨g, hg⟩ := hconj t s ht hs
      exact ⟨g, by rw [hg]⟩
  have hcard3 : Nat.card {L : Subgroup S3 | ∃ s : S3, s.IsSwap ∧ L = Subgroup.zpowers s} = 3 := by
    refine Eq.trans ?_ card_swaps
    symm
    refine Nat.card_eq_of_bijective (fun s => ⟨Subgroup.zpowers s.1, s.1, s.2, rfl⟩) ⟨?_, ?_⟩
    · intro s t h
      exact Subtype.ext (zpowers_swap_inj s.2 t.2 (Subtype.ext_iff.mp h))
    · rintro ⟨L, s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  have hfix : ∀ g : S3, c g ⊥ = ⊥ ∧ c g (alternatingGroup (Fin 3)) = alternatingGroup (Fin 3) ∧
      c g ⊤ = ⊤ := fun g =>
    ⟨conjSub_normal g ⊥, conjSub_normal g _, conjSub_normal g ⊤⟩
  refine ⟨subgroup_cases, ?_, ?_, conjSub_card, hfix, fun t ht => ⟨card_swap ht, horb t ht, ?_⟩,
    ?_⟩
  · have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by rw [Nat.card_eq_fintype_card]; rfl
    have h6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; rfl
    let T : Set (Subgroup S3) := {L | ∃ s : S3, s.IsSwap ∧ L = Subgroup.zpowers s}
    let U : Set (Subgroup S3) := {⊥, alternatingGroup (Fin 3), ⊤}
    have hU : (Set.univ : Set (Subgroup S3)) = U ∪ T := by
      ext L
      simp only [Set.mem_univ, true_iff, U, T, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rcases subgroup_cases L with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
    have h1 : (⊥ : Subgroup S3) ≠ alternatingGroup (Fin 3) := by
      intro h; have := congrArg (fun L : Subgroup S3 => Nat.card L) h
      simp only [Subgroup.card_bot, hA] at this; omega
    have h2 : (⊥ : Subgroup S3) ≠ ⊤ := by
      intro h; have := congrArg (fun L : Subgroup S3 => Nat.card L) h
      simp only [Subgroup.card_bot, Subgroup.card_top, h6] at this; omega
    have h3 : alternatingGroup (Fin 3) ≠ ⊤ := by
      intro h; have := congrArg (fun L : Subgroup S3 => Nat.card L) h
      simp only [hA, Subgroup.card_top, h6] at this; omega
    have hdis : Disjoint U T := by
      rw [Set.disjoint_right]
      rintro L ⟨s, hs, rfl⟩ hL
      have h2' := card_swap hs
      simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with h | h | h <;> rw [h] at h2'
      · rw [Subgroup.card_bot] at h2'; omega
      · rw [hA] at h2'; omega
      · rw [Subgroup.card_top, h6] at h2'; omega
    have hU3 : U.ncard = 3 := by
      simp only [U]
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair h3]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h1, h2⟩
    have hT3 : T.ncard = 3 := by
      rw [← Nat.card_coe_set_eq]; exact hcard3
    have : Finite (Subgroup S3) := Finite.of_injective (fun L => (L : Set S3)) SetLike.coe_injective
    rw [← Set.ncard_univ, hU, Set.ncard_union_eq hdis, hU3, hT3]
  · intro g L
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro h x
      constructor
      · intro hx; rw [← h]; exact ⟨x, hx, rfl⟩
      · intro hx
        rw [← h] at hx
        obtain ⟨y, hy, e⟩ := hx
        have : y = x := (MulAut.conj g).injective (by simpa using e)
        exact this ▸ hy
    · intro h
      apply Subgroup.eq_of_le_of_card_ge
      · rintro _ ⟨x, hx, rfl⟩
        exact (h x).mp hx
      · exact (conjSub_card g L).ge
  · exact (congrArg (fun X : Set (Subgroup S3) => Nat.card X) (horb t ht)).trans hcard3
  · intro t ht g
    have key : ∀ t g : S3, t.IsSwap → (g * t * g⁻¹ = t ↔ g = 1 ∨ g = t) := by
      unfold Equiv.Perm.IsSwap; decide
    rw [hc, conjSub_zpowers, mem_zpowers_invol (swap_sq t ht).1, ← key t g ht]
    constructor
    · exact fun h => zpowers_swap_inj (hsw g t ht) ht h
    · exact fun h => by rw [h]

/-! ### Left translation -/

section Translation

variable {G : Type*} [Group G]

lemma mulLeft_zpow (g : G) (n : ℤ) (x : G) : (Equiv.mulLeft g ^ n) x = g ^ n * x := by
  have : (Equiv.mulLeft g : Perm G) ^ n = Equiv.mulLeft (g ^ n) :=
    (map_zpow (MulAction.toPermHom G G) g n).symm
  rw [this]; rfl

lemma sameCycle_mulLeft (g x y : G) :
    (Equiv.mulLeft g).SameCycle x y ↔ y * x⁻¹ ∈ Subgroup.zpowers g := by
  constructor
  · rintro ⟨n, hn⟩
    rw [mulLeft_zpow] at hn
    exact ⟨n, by rw [← hn, mul_inv_cancel_right]⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    dsimp only at hn
    rw [mulLeft_zpow, hn, inv_mul_cancel_right]

lemma period_mulLeft (g x : G) :
    Function.minimalPeriod (Equiv.mulLeft g) x = orderOf g := by
  rw [orderOf]
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [show ⇑(Equiv.mulLeft g) = (g * ·) from rfl, mul_left_iterate]
  simp

variable [Fintype G] [DecidableEq G]

lemma cycleType_mulLeft (g : G) (hg : g ≠ 1) :
    (Equiv.mulLeft g).cycleType
      = Multiset.replicate (Fintype.card G / orderOf g) (orderOf g) := by
  have hsupp : (Equiv.mulLeft g).supportFinset = Finset.univ := by
    ext x; simp [Perm.mem_supportFinset_iff, hg]
  have hall : ∀ m ∈ (Equiv.mulLeft g).cycleType, m = orderOf g := by
    intro m hm
    rw [cycleType_def, Multiset.mem_map] at hm
    obtain ⟨c, hc, rfl⟩ := hm
    rw [← Finset.mem_def] at hc
    obtain ⟨hcyc, -⟩ := mem_cycleFactorsFinset_iff.mp hc
    obtain ⟨x, hx, -⟩ := id hcyc
    have hxs : x ∈ c.supportFinset := Perm.mem_supportFinset_iff.mpr hx
    have hco := cycle_is_cycleOf hxs hc
    classical
    have : c.supportFinset = Finset.univ.image (fun h : Subgroup.zpowers g => (h : G) * x) := by
      ext y
      rw [hco, mem_supportFinset_cycleOf_iff, sameCycle_mulLeft, hsupp]
      simp only [Finset.mem_univ, and_true, Finset.mem_image, true_and]
      constructor
      · intro h; exact ⟨⟨_, h⟩, by simp⟩
      · rintro ⟨h, rfl⟩; simp
    rw [Function.comp_apply, this, Finset.card_image_of_injective, Finset.card_univ,
      Fintype.card_zpowers]
    intro p q h
    exact Subtype.ext (mul_right_cancel h)
  have hrep := Multiset.eq_replicate_card.mpr hall
  have hsum := sum_cycleType (Equiv.mulLeft g)
  rw [hsupp, Finset.card_univ, hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hpos : 0 < orderOf g := orderOf_pos g
  rw [hrep]
  congr 1
  rw [← hsum, Nat.mul_div_cancel _ hpos]

lemma sign_mulLeft (g : G) :
    Perm.sign (Equiv.mulLeft g) = -1 ↔
      Even (orderOf g) ∧ Odd (Fintype.card G / orderOf g) := by
  by_cases hg : g = 1
  · subst hg
    have : (Equiv.mulLeft (1 : G) : Perm G) = 1 := by ext; simp
    rw [this, map_one, orderOf_one]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨h, -⟩; exact absurd h (by decide)
  · have hdvd : orderOf g ∣ Fintype.card G := orderOf_dvd_card
    have hmul := Nat.mul_div_cancel' hdvd
    rw [sign_of_cycleType, cycleType_mulLeft g hg, Multiset.sum_replicate,
      Multiset.card_replicate, smul_eq_mul]
    set m := Fintype.card G / orderOf g
    set n := orderOf g
    rw [neg_one_pow_eq_neg_one_iff_odd (by decide), show m * n + m = m * (n + 1) by ring,
      Nat.odd_mul, Nat.odd_add_one, Nat.not_odd_iff_even, and_comm]

end Translation

/-! ### The numbering of `S₃` -/

def num : Fin 6 → S3 := ![1, a, a ^ 2, b, a * b, a ^ 2 * b]

lemma num_bij : Function.Bijective num := by unfold num; decide

def numE : Fin 6 ≃ S3 where
  toFun := num
  invFun := Fintype.bijInv num_bij
  left_inv := Fintype.leftInverse_bijInv num_bij
  right_inv := Fintype.rightInverse_bijInv num_bij

/-- The permutation `λ_g` of `{1, …, 6}`. -/
def lam (g : S3) : Perm (Fin 6) := numE.symm.permCongr (Equiv.mulLeft g)

lemma num_lam (g : S3) (i : Fin 6) : num (lam g i) = g * num i := by
  change numE (numE.symm (g * numE i)) = g * numE i
  rw [Equiv.apply_symm_apply]

lemma lam_eq (g : S3) (σ : Perm (Fin 6)) (h : ∀ i, num (σ i) = g * num i) : lam g = σ := by
  ext1 i
  exact num_bij.1 (by rw [num_lam, h])

/-- x.grp.zoo.symmetric-group-s3.12.solution -/
theorem s3_12 :
    -- the numbering
    Function.Bijective num ∧ (∀ g i, num (lam g i) = g * num i) ∧
    -- (a)
    b * a = a ^ 2 * b ∧
    lam a = c[0, 1, 2] * c[3, 4, 5] ∧ lam b = swap 0 3 * swap 1 5 * swap 2 4 ∧
    -- (b)
    lam 1 = 1 ∧ (lam a).cycleType = {3, 3} ∧ (lam (a ^ 2)).cycleType = {3, 3} ∧
    (∀ t : S3, t.IsSwap → (lam t).cycleType = {2, 2, 2}) ∧
    -- the statement for every finite group
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g : G),
      (∀ x, Function.minimalPeriod (Equiv.mulLeft g) x = orderOf g) ∧
      (∀ x y, (Equiv.mulLeft g).SameCycle x y ↔ y * x⁻¹ ∈ Subgroup.zpowers g) ∧
      Nat.card (Quotient (Perm.SameCycle.setoid (Equiv.mulLeft g)))
        = Fintype.card G / orderOf g ∧
      (g ≠ 1 → (Equiv.mulLeft g).cycleType
        = Multiset.replicate (Fintype.card G / orderOf g) (orderOf g)) ∧
      (Perm.sign (Equiv.mulLeft g) = -1 ↔
        Even (orderOf g) ∧ Odd (Fintype.card G / orderOf g))) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)), σ.IsCycle → Perm.sign σ = -(-1) ^ σ.support.card) ∧
    -- (c)
    Perm.sign (lam b) = -1 ∧ (¬ ∀ g, lam g ∈ alternatingGroup (Fin 6)) ∧
    -- further remarks
    (∀ g h, lam (g * h) = lam g * lam h) ∧ Function.Injective lam ∧ (∀ g, num (lam g 0) = g) ∧ (∀ g i, g ≠ 1 → lam g i ≠ i) ∧
    Nat.card (Set.range lam) = 6 ∧ Nat.card (Perm (Fin 6)) = 720 := by
  have hA : lam a = c[0, 1, 2] * c[3, 4, 5] := lam_eq _ _ (by unfold num; decide)
  have hB : lam b = swap 0 3 * swap 1 5 * swap 2 4 := lam_eq _ _ (by unfold num; decide)
  have hct : ∀ g : S3, g ≠ 1 → (lam g).cycleType
      = Multiset.replicate (6 / orderOf g) (orderOf g) := by
    intro g hg
    have h6 : Fintype.card S3 = 6 := rfl
    have : (lam g).cycleType = (Equiv.mulLeft g).cycleType := by
      have : lam g = (Equiv.mulLeft g).extendDomain
          (numE.symm.trans (Equiv.subtypeUnivEquiv (p := fun _ : Fin 6 => True)
            (fun _ => trivial)).symm) := by
        ext1 i
        rw [Perm.extendDomain_apply_subtype _ _ (show True from trivial)]
        rfl
      rw [this, cycleType_extendDomain]
    rw [this, cycleType_mulLeft g hg, h6]
  have ha3 : orderOf a = 3 := orderOf3 a (by decide) (by decide)
  have ha23 : orderOf (a ^ 2) = 3 := orderOf3 _ (by decide) (by decide)
  have hsignb : Perm.sign (lam b) = -1 := by rw [hB]; decide
  have hinj : Function.Injective lam := by
    intro g h e
    have := congrArg (fun σ : Perm (Fin 6) => num (σ 0)) e
    simp only [num_lam] at this
    exact mul_right_cancel this
  refine ⟨num_bij, num_lam, by decide, hA, hB, lam_eq _ _ (by simp), ?_, ?_, ?_, ?_, ?_, hsignb,
    ?_, fun g h => num_bij.1 |> fun inj => Equiv.ext fun i => inj (by
      rw [Perm.mul_apply, num_lam, num_lam, num_lam, mul_assoc]), hinj, ?_, ?_, ?_, ?_⟩
  · rw [hct a (by decide), ha3]; rfl
  · rw [hct _ (by decide), ha23]; rfl
  · intro t ht
    rw [hct t (swap_sq t ht).2, orderOf2 _ (swap_sq t ht).1 (swap_sq t ht).2]; rfl
  · intro G _ _ _ g
    refine ⟨period_mulLeft g, sameCycle_mulLeft g, ?_, cycleType_mulLeft g, sign_mulLeft g⟩
    have e : Quotient (Perm.SameCycle.setoid (Equiv.mulLeft g))
        ≃ Quotient (QuotientGroup.rightRel (Subgroup.zpowers g)) :=
      Quotient.congrRight fun x y => by
        rw [QuotientGroup.rightRel_apply]
        exact sameCycle_mulLeft g x y
    rw [Nat.card_congr e,
      Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)]
    change (Subgroup.zpowers g).index = _
    have := (Subgroup.zpowers g).card_mul_index
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card (α := G)] at this
    rw [← this, Nat.mul_div_cancel_left _ (orderOf_pos g)]
  · intro n σ h; exact h.sign
  · intro h
    have := mem_alternatingGroup.mp (h b)
    rw [hsignb] at this
    exact absurd this (by decide)
  · intro g
    rw [num_lam]; exact mul_one g
  · intro g i hg h
    have := num_lam g i
    rw [h] at this
    exact hg (mul_eq_right.mp this.symm)
  · rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card]; rfl
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl

/-! ### Homomorphisms out of `S₃` -/

section Homs

variable {H : Type*} [Group H]

instance [Finite H] : Finite (S3 →* H) :=
  Finite.of_injective (fun f => (f : S3 → H)) DFunLike.coe_injective

lemma ker_cases (f : S3 →* H) :
    f.ker = ⊥ ∨ f.ker = alternatingGroup (Fin 3) ∨ f.ker = ⊤ := by
  rcases subgroup_cases f.ker with h | h | h | ⟨t, ht, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    have hn : (Subgroup.zpowers t).Normal := h ▸ f.normal_ker
    have key : ∀ t : S3, t.IsSwap → ∃ g : S3, g * t * g⁻¹ ≠ 1 ∧ g * t * g⁻¹ ≠ t := by
      unfold Equiv.Perm.IsSwap; decide
    obtain ⟨g, g1, g2⟩ := key t ht
    have := (mem_zpowers_invol (swap_sq t ht).1).mp (hn.conj_mem t (Subgroup.mem_zpowers t) g)
    exact this.elim g1 g2

def signTo (t : H) (ht : t * t = 1) : S3 →* H :=
  MonoidHom.comp
    { toFun := fun u : ℤˣ => if u = 1 then 1 else t
      map_one' := if_pos rfl
      map_mul' := fun u v => by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;> simp [ht] }
    Perm.sign

lemma signTo_apply (t : H) (ht : t * t = 1) (x : S3) :
    signTo t ht x = if Perm.sign x = 1 then 1 else t := rfl

lemma b_sign : Perm.sign b = -1 := by decide

lemma signTo_ker (t : H) (ht : t * t = 1) (h1 : t ≠ 1) :
    (signTo t ht).ker = alternatingGroup (Fin 3) := by
  ext x
  rw [MonoidHom.mem_ker, mem_alternatingGroup, signTo_apply]
  split_ifs with h
  · simp [h]
  · simp [h, h1]

lemma of_ker_alt (f : S3 →* H) (hf : f.ker = alternatingGroup (Fin 3)) :
    f b * f b = 1 ∧ f b ≠ 1 ∧ ∀ x, f x = if Perm.sign x = 1 then 1 else f b := by
  have hbb : b * b = 1 := by decide
  have h1 : f b * f b = 1 := by rw [← map_mul, hbb, map_one]
  have h2 : f b ≠ 1 := by
    intro h
    have : b ∈ f.ker := h
    rw [hf, mem_alternatingGroup, b_sign] at this
    exact absurd this (by decide)
  refine ⟨h1, h2, fun x => ?_⟩
  split_ifs with h
  · have : x ∈ f.ker := hf ▸ mem_alternatingGroup.mpr h
    exact this
  · have hx : Perm.sign x = -1 := (Int.units_eq_one_or _).resolve_left h
    have : x * b ∈ f.ker := by
      rw [hf, mem_alternatingGroup, map_mul, hx, b_sign]; decide
    rw [MonoidHom.mem_ker, map_mul] at this
    calc f x = f x * (f b * f b) := by rw [h1, mul_one]
      _ = f b := by rw [← mul_assoc, this, one_mul]

lemma card_ker_alt :
    Nat.card {f : S3 →* H // f.ker = alternatingGroup (Fin 3)}
      = Nat.card {t : H // t * t = 1 ∧ t ≠ 1} := by
  refine Nat.card_eq_of_bijective
    (fun f => ⟨f.1 b, (of_ker_alt f.1 f.2).1, (of_ker_alt f.1 f.2).2.1⟩) ⟨?_, ?_⟩
  · intro f g h
    have h' : f.1 b = g.1 b := Subtype.ext_iff.mp h
    apply Subtype.ext
    ext x
    rw [(of_ker_alt f.1 f.2).2.2 x, (of_ker_alt g.1 g.2).2.2 x, h']
  · rintro ⟨t, ht, h1⟩
    refine ⟨⟨signTo t ht, signTo_ker t ht h1⟩, Subtype.ext ?_⟩
    change signTo t ht b = t
    rw [signTo_apply, b_sign, if_neg (by decide)]

lemma card_ker_top : Nat.card {f : S3 →* H // f.ker = ⊤} = 1 := by
  have : Unique {f : S3 →* H // f.ker = ⊤} :=
    { default := ⟨1, MonoidHom.ker_one⟩
      uniq := fun f => Subtype.ext (MonoidHom.ker_eq_top_iff.mp f.2) }
  exact Nat.card_unique

lemma card_homs [Finite H] :
    Nat.card (S3 →* H) = Nat.card {f : S3 →* H // f.ker = ⊥}
      + Nat.card {f : S3 →* H // f.ker = alternatingGroup (Fin 3)}
      + Nat.card {f : S3 →* H // f.ker = ⊤} := by
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by rw [Nat.card_eq_fintype_card]; rfl
  have h6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  have h1 : (⊥ : Subgroup S3) ≠ alternatingGroup (Fin 3) := by
    intro h; have := congrArg (fun L : Subgroup S3 => Nat.card L) h
    simp only [Subgroup.card_bot, hA] at this; omega
  have h2 : (⊥ : Subgroup S3) ≠ ⊤ := by
    intro h; have := congrArg (fun L : Subgroup S3 => Nat.card L) h
    simp only [Subgroup.card_bot, Subgroup.card_top, h6] at this; omega
  have h3 : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro h; have := congrArg (fun L : Subgroup S3 => Nat.card L) h
    simp only [hA, Subgroup.card_top, h6] at this; omega
  let A : Set (S3 →* H) := {f | f.ker = ⊥}
  let B : Set (S3 →* H) := {f | f.ker = alternatingGroup (Fin 3)}
  let C : Set (S3 →* H) := {f | f.ker = ⊤}
  have hU : (Set.univ : Set (S3 →* H)) = A ∪ B ∪ C := by
    ext f
    simp only [Set.mem_univ, true_iff, A, B, C, Set.mem_union, Set.mem_ofPred_eq, or_assoc]
    exact ker_cases f
  have d1 : Disjoint A B := Set.disjoint_left.mpr fun f (p : f.ker = ⊥) q => h1 (p.symm.trans q)
  have d2 : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun f p (q : f.ker = ⊤) => by
    rcases p with (p : f.ker = ⊥) | (p : f.ker = _)
    · exact h2 (p.symm.trans q)
    · exact h3 (p.symm.trans q)
  have := congrArg Set.ncard hU
  rw [Set.ncard_univ, Set.ncard_union_eq d2, Set.ncard_union_eq d1] at this
  simp only [← Nat.card_coe_set_eq] at this
  exact this

end Homs

/-- x.grp.zoo.symmetric-group-s3.13.solution -/
theorem s3_13 :
    let C6 := Multiplicative (ZMod 6)
    -- kernels
    (∀ (H : Type) [Group H] (f : S3 →* H),
      f.ker = ⊥ ∨ f.ker = alternatingGroup (Fin 3) ∨ f.ker = ⊤) ∧
    -- (a)
    (∀ f : S3 →* S3, f.ker = ⊥ → Function.Bijective f) ∧
    Nat.card (MulAut S3) = 6 ∧
    Nat.card {f : S3 →* S3 // f.ker = ⊥} = 6 ∧
    Nat.card {t : S3 // t * t = 1 ∧ t ≠ 1} = 3 ∧
    (∀ f : S3 →* S3, f.ker = alternatingGroup (Fin 3) →
      f.range = Subgroup.zpowers (f b) ∧ Nat.card f.range = 2 ∧
      ∀ x, f x = if Perm.sign x = 1 then 1 else f b) ∧
    Nat.card {f : S3 →* S3 // f.ker = alternatingGroup (Fin 3)} = 3 ∧
    Nat.card {f : S3 →* S3 // f.ker = ⊤} = 1 ∧
    Nat.card (S3 →* S3) = 10 ∧
    -- (b)
    (∀ d : ℕ, d ∣ 6 → ∃! K : Subgroup C6, Nat.card K = d) ∧
    Nat.card {f : S3 →* C6 // f.ker = ⊥} = 0 ∧
    Nat.card {f : S3 →* C6 // f.ker = alternatingGroup (Fin 3)} = 1 ∧
    Nat.card {f : S3 →* C6 // f.ker = ⊤} = 1 ∧
    Nat.card (S3 →* C6) = 2 := by
  intro C6
  have hbij : ∀ f : S3 →* S3, f.ker = ⊥ → Function.Bijective f := fun f h =>
    Finite.injective_iff_bijective.mp ((MonoidHom.ker_eq_bot_iff f).mp h)
  have hinj : Nat.card {f : S3 →* S3 // f.ker = ⊥} = 6 := by
    rw [← card_aut]
    symm
    refine Nat.card_eq_of_bijective (fun α : MulAut S3 => ⟨α.toMonoidHom,
      (MonoidHom.ker_eq_bot_iff _).mpr α.injective⟩) ⟨?_, ?_⟩
    · intro α β h
      exact MulEquiv.ext fun x => DFunLike.congr_fun (Subtype.ext_iff.mp h) x
    · rintro ⟨f, hf⟩
      exact ⟨MulEquiv.ofBijective f (hbij f hf), rfl⟩
  have hinv : Nat.card {t : S3 // t * t = 1 ∧ t ≠ 1} = 3 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hinv6 : Nat.card {t : C6 // t * t = 1 ∧ t ≠ 1} = 1 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have h0 : Nat.card {f : S3 →* C6 // f.ker = ⊥} = 0 := by
    have : IsEmpty {f : S3 →* C6 // f.ker = ⊥} := ⟨fun ⟨f, hf⟩ => by
      have inj := (MonoidHom.ker_eq_bot_iff f).mp hf
      have : ∀ x y : S3, x * y = y * x := fun x y =>
        inj (by rw [map_mul, map_mul, mul_comm])
      exact absurd this (by decide)⟩
    exact Nat.card_of_isEmpty
  refine ⟨fun H _ f => ker_cases f, hbij, card_aut, hinj, hinv, ?_, ?_, card_ker_top, ?_, ?_,
    h0, ?_, card_ker_top, ?_⟩
  · intro f hf
    obtain ⟨h1, h2, h3⟩ := of_ker_alt f hf
    have hr : f.range = Subgroup.zpowers (f b) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [h3 x]
        split_ifs
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
      · rw [Subgroup.zpowers_le]; exact ⟨b, rfl⟩
    refine ⟨hr, ?_, h3⟩
    rw [hr, Nat.card_zpowers, orderOf2 _ (by rw [pow_two, h1]) h2]
  · rw [card_ker_alt, hinv]
  · rw [card_homs, hinj, card_ker_alt, hinv, card_ker_top]
  · intro d hd
    have hC : Nat.card C6 = 6 := by rw [Nat.card_eq_fintype_card]; rfl
    have hgen : orderOf (Multiplicative.ofAdd (1 : ZMod 6)) = 6 := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have hex : ∃ K : Subgroup C6, Nat.card K = d := by
      refine ⟨Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 6) ^ (6 / d)), ?_⟩
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd
      rw [Nat.card_zpowers, orderOf_pow_of_dvd, hgen, Nat.div_div_self hd (by norm_num)]
      · exact (Nat.div_pos (Nat.le_of_dvd (by norm_num) hd) (Nat.pos_of_ne_zero hd0)).ne'
      · rw [hgen]; exact Nat.div_dvd_of_dvd hd
    obtain ⟨K, hK⟩ := hex
    refine ⟨K, hK, fun L hL => ?_⟩
    have hd0 : 0 < d := hK ▸ Nat.card_pos
    have key : ∀ M : Subgroup C6, Nat.card M = d →
        (M : Set C6) = {x | x ^ d = 1} := by
      intro M hM
      classical
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · intro x hx
        exact orderOf_dvd_iff_pow_eq_one.mp (hM ▸ Subgroup.orderOf_dvd_natCard M hx)
      · rw [← Nat.card_coe_set_eq (M : Set C6),
          show Nat.card (M : Set C6) = d from hM, Set.ncard_eq_toFinset_card']
        simpa using IsCyclic.card_pow_eq_one_le (α := C6) hd0
    exact SetLike.coe_injective ((key L hL).trans (key K hK).symm)
  · rw [card_ker_alt, hinv6]
  · rw [card_homs, h0, card_ker_alt, hinv6, card_ker_top]

/-! ### `S₃ × C₂` -/

abbrev C2 := Multiplicative (ZMod 2)
abbrev GG := S3 × C2
def cc : C2 := Multiplicative.ofAdd 1
def eps : S3 →* C2 := signTo cc (by decide)
def K : Subgroup GG := (MonoidHom.id S3 |>.prod eps).range
/-- `S₃ × {e}`. -/
def N : Subgroup GG := (MonoidHom.inl S3 C2).range

def phiF (p : GG) : GG := (p.1, p.2 * eps p.1)

lemma phi_invol : ∀ p : GG, phiF (phiF p) = p := by
  unfold phiF eps; decide

def phi : MulAut GG where
  toFun := phiF
  invFun := phiF
  left_inv := phi_invol
  right_inv := phi_invol
  map_mul' p q := by
    refine Prod.ext rfl ?_
    change p.2 * q.2 * eps (p.1 * q.1) = p.2 * eps p.1 * (q.2 * eps q.1)
    rw [map_mul, mul_mul_mul_comm]

instance : Finite (MulAut GG) :=
  Finite.of_injective (fun α => (α : GG → GG)) DFunLike.coe_injective

lemma mem_N (p : GG) : p ∈ N ↔ p.2 = 1 := by
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro h; exact ⟨p.1, Prod.ext rfl h.symm⟩

lemma center_GG (p : GG) : p ∈ Subgroup.center GG ↔ p.1 = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have : p.1 ∈ Subgroup.center S3 :=
      Subgroup.mem_center_iff.mpr fun g => congrArg Prod.fst (h (g, 1))
    rwa [center_S3, Subgroup.mem_bot] at this
  · intro h g
    refine Prod.ext ?_ (mul_comm _ _)
    change g.1 * p.1 = p.1 * g.1
    rw [h, mul_one, one_mul]

lemma N_index : N.index = 2 := by
  have h : Nat.card N = 6 := by
    rw [N, ← Nat.card_congr (MonoidHom.ofInjective (f := MonoidHom.inl S3 C2)
      (fun x y h => congrArg Prod.fst h)).toEquiv, Nat.card_eq_fintype_card]
    rfl
  have h12 : Nat.card GG = 12 := by rw [Nat.card_eq_fintype_card]; rfl
  have := N.card_mul_index
  rw [h, h12] at this; omega

lemma inner_normal (g : GG) (M : Subgroup GG) (hM : M.Normal) :
    M.map (MulAut.conj g).toMonoidHom = M := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hM.conj_mem x hx g
  · intro x hx
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · have := hM.conj_mem x hx g⁻¹
      rwa [inv_inv] at this
    · change g * (g⁻¹ * x * g) * g⁻¹ = x
      group

lemma phi_N : N.map phi.toMonoidHom = K := by
  ext p
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, Prod.ext rfl (one_mul _).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(x, 1), ⟨x, rfl⟩, Prod.ext rfl (one_mul _)⟩

lemma K_ne : K ≠ N := by
  intro h
  have : (b, eps b) ∈ N := h ▸ ⟨b, rfl⟩
  rw [mem_N] at this
  revert this
  unfold eps; decide

lemma phi_not_inner : phi ∉ (MulAut.conj : GG →* MulAut GG).range := by
  rintro ⟨g, hg⟩
  have h := inner_normal g N (Subgroup.normal_of_index_eq_two N_index)
  rw [hg, phi_N] at h
  exact K_ne h

lemma gen_GG : Subgroup.closure ((N : Set GG) ∪ {(1, cc)}) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, u⟩ -
  have h1 : (x, (1 : C2)) ∈ Subgroup.closure ((N : Set GG) ∪ {(1, cc)}) :=
    Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have h2 : ((1 : S3), cc) ∈ Subgroup.closure ((N : Set GG) ∪ {(1, cc)}) :=
    Subgroup.subset_closure (Or.inr rfl)
  have hu : ∀ u : C2, u = 1 ∨ u = cc := by decide
  rcases hu u with rfl | rfl
  · exact h1
  · have := mul_mem h1 h2
    simpa using this

/-- x.grp.zoo.symmetric-group-s3.14.solution -/
theorem s3_14 :
    -- step 3 is wrong: a second copy of S₃
    Nonempty (K ≃* S3) ∧ K ≠ N ∧ (∀ p, p ∈ K ↔ p.2 = if Perm.sign p.1 = 1 then 1 else cc) ∧
    -- the conclusion is false
    (∀ p, phi p = (p.1, p.2 * eps p.1)) ∧ (∀ p, phi (phi p) = p) ∧
    N.map phi.toMonoidHom = K ∧ N.index = 2 ∧ N.Normal ∧
    (∀ (g : GG) (M : Subgroup GG), M.Normal → M.map (MulAut.conj g).toMonoidHom = M) ∧
    (¬ ∃ g : GG, phi = MulAut.conj g) ∧ (¬ ∀ α : MulAut GG, ∃ g : GG, α = MulAut.conj g) ∧
    -- step 1
    (∀ p, p ∈ Subgroup.center GG ↔ p.1 = 1) ∧ (∀ α : MulAut GG, α (1, cc) = (1, cc)) ∧
    -- step 2
    (∀ α : MulAut GG, Nonempty (N.map α.toMonoidHom ≃* S3)) ∧
    -- step 4, as an inference from step 3
    (∀ α : MulAut GG, N.map α.toMonoidHom = N →
      ∃ g : S3, ∀ p ∈ N, α p = MulAut.conj (g, 1) p) ∧
    -- step 5
    Subgroup.closure ((N : Set GG) ∪ {(1, cc)}) = ⊤ ∧
    (∀ (α : MulAut GG) (g : S3), (∀ p ∈ N, α p = MulAut.conj (g, 1) p) →
      α (1, cc) = MulAut.conj (g, 1) (1, cc) → α = MulAut.conj (g, 1)) := by
  have hinl : Function.Injective (MonoidHom.inl S3 C2) := fun x y h => congrArg Prod.fst h
  let eN : S3 ≃* N := MonoidHom.ofInjective hinl
  have h1 : ∀ α : MulAut GG, α (1, cc) = (1, cc) := by
    intro α
    have hz : α (1, cc) ∈ Subgroup.center GG := by
      rw [Subgroup.mem_center_iff]
      intro g
      have : ((1, cc) : GG) ∈ Subgroup.center GG := (center_GG _).mpr rfl
      have := congrArg α (Subgroup.mem_center_iff.mp this (α.symm g))
      simpa only [map_mul, MulEquiv.apply_symm_apply] using this
    have hne : α (1, cc) ≠ 1 := by
      rw [Ne, map_eq_one_iff α α.injective]; decide
    have key : ∀ p : GG, p.1 = 1 → p ≠ 1 → p = (1, cc) := by decide
    exact key _ ((center_GG _).mp hz) hne
  refine ⟨⟨(MonoidHom.ofInjective (f := MonoidHom.id S3 |>.prod eps)
      (fun x y h => congrArg Prod.fst h)).symm⟩, K_ne, ?_, fun _ => rfl, phi_invol, phi_N,
    N_index, Subgroup.normal_of_index_eq_two N_index, inner_normal, ?_, ?_, center_GG, h1, ?_, ?_,
    gen_GG, ?_⟩
  · rintro ⟨x, u⟩
    change _ ↔ u = eps x
    constructor
    · rintro ⟨y, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      rfl
    · rintro rfl; exact ⟨x, rfl⟩
  · rintro ⟨g, hg⟩
    exact phi_not_inner ⟨g, hg.symm⟩
  · intro h
    obtain ⟨g, hg⟩ := h phi
    exact phi_not_inner ⟨g, hg.symm⟩
  · intro α
    exact ⟨(eN.trans (α.subgroupMap N)).symm⟩
  · intro α hα
    let β : MulAut S3 := eN.trans ((α.subgroupMap N).trans
      ((MulEquiv.subgroupCongr hα).trans eN.symm))
    have hβ : ∀ x, α (x, 1) = (β x, 1) := by
      intro x
      have : (eN (β x) : GG) = α (x, 1) := by
        exact congrArg Subtype.val (eN.apply_symm_apply
          ((MulEquiv.subgroupCongr hα) (α.subgroupMap N (eN x))))
      exact this.symm
    obtain ⟨g, hg⟩ := aut_inner β
    refine ⟨g, ?_⟩
    rintro _ ⟨x, rfl⟩
    change α (x, 1) = (g, 1) * (x, 1) * (g, 1)⁻¹
    rw [hβ, hg]
    exact Prod.ext rfl (by simp)
  · intro α g hN hc
    have : Set.EqOn α.toMonoidHom (MulAut.conj (g, (1 : C2))).toMonoidHom
        ((N : Set GG) ∪ {(1, cc)}) := by
      rintro p (hp | hp)
      · exact hN p hp
      · rw [Set.mem_singleton_iff] at hp; subst hp; exact hc
    have := MonoidHom.eq_of_eqOn_dense gen_GG this
    exact MulEquiv.ext fun x => DFunLike.congr_fun this x

def R : GG := (a, cc)
def S : GG := (b, 1)

lemma normal_form_GG : ∀ p : GG, (∃ k : Fin 6, p = R ^ (k : ℕ)) ∨ ∃ k : Fin 6, p = S * R ^ (k : ℕ) := by
  unfold R S; decide

lemma orderR : orderOf R = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by unfold R; decide, ?_⟩
  intro m hm h0
  interval_cases m <;> (unfold R; decide)

lemma mem_R (p : GG) : p ∈ Subgroup.zpowers R ↔ ∃ k : Fin 6, p = R ^ (k : ℕ) := by
  rw [← (isOfFinOrder_of_finite R).mem_powers_iff_mem_zpowers]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨n % 6, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    exact pow_eq_pow_mod n (orderR ▸ pow_orderOf_eq_one R)
  · rintro ⟨k, rfl⟩; exact ⟨_, rfl⟩

lemma order6_iff (p : GG) : orderOf p = 6 ↔ p = R ∨ p = (a ^ 2, cc) := by
  have key : ∀ p : GG, (p = R ∨ p = (a ^ 2, cc)) ↔ (p ^ 6 = 1 ∧ p ^ 2 ≠ 1 ∧ p ^ 3 ≠ 1) := by
    unfold R; decide
  constructor
  · intro h
    refine (key p).mpr ⟨by have := pow_orderOf_eq_one p; rwa [h] at this, ?_, ?_⟩ <;>
    · intro e
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one e)
      omega
  · intro h
    obtain ⟨h6, h2, h3⟩ := (key p).mp h
    have hd := orderOf_dvd_of_pow_eq_one h6
    have hle := Nat.le_of_dvd (by norm_num) hd
    have n2 : ¬ orderOf p ∣ 2 := fun d => h2 (orderOf_dvd_iff_pow_eq_one.mp d)
    have n3 : ¬ orderOf p ∣ 3 := fun d => h3 (orderOf_dvd_iff_pow_eq_one.mp d)
    interval_cases hh : orderOf p <;> omega

lemma aut_ext_GG {α β : MulAut GG} (hR : α R = β R) (hS : α S = β S) : α = β := by
  refine MulEquiv.ext fun p => ?_
  rcases normal_form_GG p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [map_pow, hR]
  · simp only [map_mul, map_pow, hR, hS]

lemma card_GG : Nat.card GG = 12 := by rw [Nat.card_eq_fintype_card]; rfl

lemma card_inn_GG : Nat.card (MulAut.conj : GG →* MulAut GG).range = 6 := by
  have hz : Nat.card (Subgroup.center GG) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight center_GG), Nat.card_eq_fintype_card]; rfl
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange
    (MulAut.conj : GG →* MulAut GG)).toEquiv, ker_conj]
  have := (Subgroup.center GG).card_mul_index
  rw [hz, card_GG] at this
  change (Subgroup.center GG).index = 6
  omega

lemma invol_mem_R (p : GG) (h2 : p ^ 2 = 1) (h1 : p ≠ 1) :
    (∃ k : Fin 6, p = R ^ (k : ℕ)) ↔ p = (1, cc) := by
  have key : ∀ k : Fin 6, (R ^ (k : ℕ)) ^ 2 = 1 → R ^ (k : ℕ) ≠ 1 → R ^ (k : ℕ) = (1, cc) := by
    unfold R; decide
  have h3 : ((1, cc) : GG) = R ^ 3 := by unfold R; decide
  constructor
  · rintro ⟨k, rfl⟩; exact key k h2 h1
  · intro h; exact ⟨3, h.trans h3⟩

def pairs : Finset (GG × GG) :=
  Finset.univ.filter fun p => (p.1 = R ∨ p.1 = (a ^ 2, cc)) ∧
    p.2 ^ 2 = 1 ∧ p.2 ≠ 1 ∧ ∀ k : Fin 6, p.2 ≠ R ^ (k : ℕ)

lemma card_pairs : pairs.card = 12 := by unfold pairs R; decide

lemma zpow_eq {p : GG} (h : p = R ∨ p = (a ^ 2, cc)) :
    Subgroup.zpowers p = Subgroup.zpowers R := by
  rcases h with rfl | h
  · rfl
  · have h5 : p = R ^ 5 := by rw [h]; unfold R; decide
    have h5' : p ^ 5 = R := by rw [h]; unfold R; decide
    apply le_antisymm
    · rw [Subgroup.zpowers_le, h5]; exact pow_mem (Subgroup.mem_zpowers _) _
    · rw [Subgroup.zpowers_le, ← h5']; exact pow_mem (Subgroup.mem_zpowers _) _

lemma S_not_mem : S ∉ Subgroup.zpowers R := by
  rw [mem_R]; unfold R S; decide

lemma aut_mem_pairs (α : MulAut GG) : (α R, α S) ∈ pairs := by
  have h6 : α R = R ∨ α R = (a ^ 2, cc) :=
    (order6_iff _).mp (by rw [MulEquiv.orderOf_eq, orderR])
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨h6, ?_, ?_, ?_⟩
  · rw [← map_pow, show S ^ 2 = 1 by unfold S; decide, map_one]
  · rw [Ne, map_eq_one_iff α α.injective]; unfold S; decide
  · intro k h
    have hm : α S ∈ Subgroup.zpowers (α R) := by
      rw [zpow_eq h6, mem_R]; exact ⟨k, h⟩
    obtain ⟨n, hn⟩ := hm
    dsimp only at hn
    rw [← map_zpow] at hn
    exact S_not_mem ⟨n, α.injective hn⟩

def autPair (α : MulAut GG) : pairs := ⟨(α R, α S), aut_mem_pairs α⟩

lemma autPair_inj : Function.Injective autPair := by
  intro α β h
  have h' := Prod.ext_iff.mp (Subtype.ext_iff.mp h)
  exact aut_ext_GG h'.1 h'.2

lemma card_aut_GG : Nat.card (MulAut GG) = 12 := by
  have hle : Nat.card (MulAut GG) ≤ 12 := by
    have := Nat.card_le_card_of_injective autPair autPair_inj
    rwa [Nat.card_eq_finsetCard, card_pairs] at this
  have hdvd := Subgroup.card_subgroup_dvd_card (MulAut.conj : GG →* MulAut GG).range
  rw [card_inn_GG] at hdvd
  have hne : Nat.card (MulAut GG) ≠ 6 := by
    intro h
    have htop := Subgroup.eq_top_of_card_eq (MulAut.conj : GG →* MulAut GG).range
      (by rw [card_inn_GG, h])
    exact phi_not_inner (htop ▸ Subgroup.mem_top _)
  have hpos : 0 < Nat.card (MulAut GG) := Nat.card_pos
  omega

def toG : DihedralGroup 6 → GG
  | .r i => R ^ i.val
  | .sr i => S * R ^ i.val

lemma toG_mul : ∀ x y : DihedralGroup 6, toG (x * y) = toG x * toG y := by
  unfold toG R S; decide

lemma toG_bij : Function.Bijective toG := by
  unfold toG R S; decide

/-- x.grp.zoo.symmetric-group-s3.15.solution -/
theorem s3_15 :
    -- generators
    orderOf R = 6 ∧ (∀ k : ℕ, R ^ k = 1 ↔ 3 ∣ k ∧ 2 ∣ k) ∧
    (Subgroup.zpowers R).index = 2 ∧ S ∉ Subgroup.zpowers R ∧
    (∀ p : GG, (∃ k : ℕ, p = R ^ k) ∨ ∃ k : ℕ, p = S * R ^ k) ∧
    -- upper bound
    (∀ α β : MulAut GG, α R = β R → α S = β S → α = β) ∧
    (∀ p : GG, orderOf p = Nat.lcm (orderOf p.1) (orderOf p.2)) ∧
    (∀ p : GG, orderOf p = 6 ↔ p = (a, cc) ∨ p = (a ^ 2, cc)) ∧ (a ^ 2, cc) = R ^ 5 ∧
    (∀ p : GG, orderOf p = 2 ↔ (p.1.IsSwap ∧ (p.2 = 1 ∨ p.2 = cc)) ∨ p = (1, cc)) ∧
    (∀ p : GG, orderOf p = 2 → (p ∈ Subgroup.zpowers R ↔ p = (1, cc))) ∧ (1, cc) = R ^ 3 ∧
    (∀ α : MulAut GG, orderOf (α R) = 6 ∧ orderOf (α S) = 2 ∧
      Subgroup.zpowers (α R) = Subgroup.zpowers R ∧ α S ∉ Subgroup.zpowers (α R)) ∧
    Nat.card (MulAut GG) ≤ 12 ∧
    -- inner automorphisms
    Nonempty (GG ⧸ Subgroup.center GG ≃* (MulAut.conj : GG →* MulAut GG).range) ∧
    Nat.card (Subgroup.center GG) = 2 ∧
    Nat.card (MulAut.conj : GG →* MulAut GG).range = 6 ∧
    -- lower bound
    phi ∉ (MulAut.conj : GG →* MulAut GG).range ∧
    Nat.card (MulAut GG) = 12 ∧
    -- remark
    Nonempty (DihedralGroup 6 ≃* GG) ∧ Nat.card (MulAut (DihedralGroup 6)) = 12 ∧
    (∀ x y : GG, orderOf x = 6 → orderOf y = 2 → y ∉ Subgroup.zpowers x →
      ∃ α : MulAut GG, α R = x ∧ α S = y) := by
  have h2 : ∀ p : GG, orderOf p = 2 ↔ p ^ 2 = 1 ∧ p ≠ 1 := by
    intro p
    constructor
    · intro h
      refine ⟨by have := pow_orderOf_eq_one p; rwa [h] at this, fun h1 => ?_⟩
      rw [h1, orderOf_one] at h; omega
    · rintro ⟨h, h1⟩; exact orderOf2 p h h1
  let e : DihedralGroup 6 ≃* GG :=
    { Equiv.ofBijective toG toG_bij with map_mul' := toG_mul }
  have hpow : ∀ α : MulAut GG, orderOf (α R) = 6 ∧ orderOf (α S) = 2 ∧
      Subgroup.zpowers (α R) = Subgroup.zpowers R ∧ α S ∉ Subgroup.zpowers (α R) := by
    intro α
    have hm := aut_mem_pairs α
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨h6, hs, hs1, hsk⟩ := hm
    refine ⟨by rw [MulEquiv.orderOf_eq, orderR], (h2 _).mpr ⟨hs, hs1⟩, zpow_eq h6, ?_⟩
    rw [zpow_eq h6, mem_R]
    rintro ⟨k, hk⟩
    exact hsk k hk
  refine ⟨orderR, ?_, ?_, S_not_mem, ?_, fun α β => aut_ext_GG, fun p => Prod.orderOf p, order6_iff,
    by unfold R; decide, ?_, ?_, by unfold R; decide, hpow, ?_, ?_, ?_, card_inn_GG,
    phi_not_inner, card_aut_GG, ⟨e⟩, ?_, ?_⟩
  · intro k
    rw [← orderOf_dvd_iff_pow_eq_one, orderR]; omega
  · have := (Subgroup.zpowers R).card_mul_index
    rw [Nat.card_zpowers, orderR, card_GG] at this; omega
  · intro p
    rcases normal_form_GG p with ⟨k, h⟩ | ⟨k, h⟩
    · exact Or.inl ⟨k, h⟩
    · exact Or.inr ⟨k, h⟩
  · intro p
    rw [h2]
    revert p
    unfold Equiv.Perm.IsSwap
    decide
  · intro p hp
    rw [mem_R]
    obtain ⟨hp2, hp1⟩ := (h2 p).mp hp
    exact invol_mem_R p hp2 hp1
  · have := Nat.card_le_card_of_injective autPair autPair_inj
    rwa [Nat.card_eq_finsetCard, card_pairs] at this
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq (ker_conj GG).symm).trans
      (QuotientGroup.quotientKerEquivRange _)⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight center_GG), Nat.card_eq_fintype_card]; rfl
  · rw [Nat.card_congr (MulAut.congr e).toEquiv, card_aut_GG]
  · intro x y hx hy hyx
    have hx' := (order6_iff x).mp hx
    obtain ⟨hy2, hy1⟩ := (h2 y).mp hy
    have hm : (x, y) ∈ pairs := by
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hx', hy2, hy1, fun k hk => hyx ?_⟩
      rw [zpow_eq hx', mem_R]; exact ⟨k, hk⟩
    have : Function.Bijective autPair := by
      rw [Nat.bijective_iff_injective_and_card]
      exact ⟨autPair_inj, by rw [card_aut_GG, Nat.card_eq_finsetCard, card_pairs]⟩
    obtain ⟨α, hα⟩ := this.2 ⟨(x, y), hm⟩
    exact ⟨α, Prod.ext_iff.mp (Subtype.ext_iff.mp hα)⟩

end Arche.Lessons.Sol.L8.B32
