import Arche.Drills.Items.InAndOut
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Quaternion

set_option autoImplicit false

namespace Arche.Drills.Items.MoreThanPairs

open Arche.Drills.Items.InAndOut

/-!
Certificates for the drills of
`library/drills/dev.grp.products.aut-of-product-factorwise.more-than-pairs.yaml`.

`S₃` is `Equiv.Perm (Fin 3)`, with the things `0, 1, 2` in place of `1, 2, 3`, and its products are
read from right to left. The quaternion group is `QuaternionGroup 2`, where `i = a 1`, `-1 = a 2`
and `j = xa 0`. The residues modulo `n` under addition are `ZMod n`, or, written as a multiplicative
group, `C n = Multiplicative (ZMod n)`. `MulAut G` is the group of the automorphisms of `G`.
-/

/-- The quaternion group. -/
abbrev Q8 : Type := QuaternionGroup 2

/-! ### Automorphisms that keep both factors -/

section Factors

variable {G H : Type*} [Group G] [Group H]

/-- The automorphism has the form `(g, h) ↦ (α(g), β(h))`, with automorphisms `α` and `β`. -/
def Factorwise (e : MulAut (G × H)) : Prop :=
  ∃ (α : MulAut G) (β : MulAut H), ∀ g h, e (g, h) = (α g, β h)

/-- An automorphism that carries each `(g, e)` to a pair `(·, e)` and each `(e, h)` to a pair
`(e, ·)` has this form. -/
theorem factorwise_of_axes (e : MulAut (G × H)) (h1 : ∀ g, (e (g, 1)).2 = 1)
    (h2 : ∀ h, (e (1, h)).1 = 1) : Factorwise e := by
  let a : G →* G := (MonoidHom.fst G H).comp (e.toMonoidHom.comp (MonoidHom.inl G H))
  let b : H →* H := (MonoidHom.snd G H).comp (e.toMonoidHom.comp (MonoidHom.inr G H))
  have ea : ∀ g, e (g, 1) = (a g, 1) := fun g => Prod.ext rfl (h1 g)
  have eb : ∀ h, e (1, h) = (1, b h) := fun h => Prod.ext (h2 h) rfl
  have eab : ∀ g h, e (g, h) = (a g, b h) := fun g h => by
    have : ((g, h) : G × H) = (g, 1) * (1, h) := by simp
    rw [this, map_mul, ea, eb]; simp
  have ba : Function.Bijective a := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · have : e (x, 1) = e (y, 1) := by rw [ea, ea, h]
      exact congrArg Prod.fst (e.injective this)
    · obtain ⟨⟨g, h⟩, hg⟩ := e.surjective (x, 1)
      rw [eab] at hg
      exact ⟨g, congrArg Prod.fst hg⟩
  have bb : Function.Bijective b := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · have : e (1, x) = e (1, y) := by rw [eb, eb, h]
      exact congrArg Prod.snd (e.injective this)
    · obtain ⟨⟨g, h⟩, hg⟩ := e.surjective (1, x)
      rw [eab] at hg
      exact ⟨h, congrArg Prod.snd hg⟩
  exact ⟨MulEquiv.ofBijective a ba, MulEquiv.ofBijective b bb, eab⟩

/-- If every automorphism has this form, the numbers of automorphisms are multiplied. -/
theorem card_of_factorwise (h : ∀ e : MulAut (G × H), Factorwise e) :
    Nat.card (MulAut (G × H)) = Nat.card (MulAut G) * Nat.card (MulAut H) := by
  rw [← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun p : MulAut G × MulAut H => (MulEquiv.prodCongr p.1 p.2 : MulAut (G × H)))
    ⟨?_, fun e => ?_⟩)).symm
  · rintro ⟨a, b⟩ ⟨a', b'⟩ e
    have e : ∀ p : G × H, (a p.1, b p.2) = (a' p.1, b' p.2) := fun p => DFunLike.congr_fun e p
    exact Prod.ext (MulEquiv.ext fun g => congrArg Prod.fst (e (g, 1)))
      (MulEquiv.ext fun h => congrArg Prod.snd (e (1, h)))
  · obtain ⟨a, b, hab⟩ := h e
    exact ⟨(a, b), MulEquiv.ext fun p => (hab p.1 p.2).symm⟩

/-- An element whose powers with two exponents without a common divisor are `e` is `e`. -/
theorem one_of_coprime {x : G} {m n : ℕ} (c : m.Coprime n) (hm : x ^ m = 1) (hn : x ^ n = 1) :
    x = 1 :=
  orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes c (orderOf_dvd_of_pow_eq_one hm)
    (orderOf_dvd_of_pow_eq_one hn))

/-- If the orders of two finite groups have no common divisor except `1`, every automorphism of the
product has this form. -/
theorem factorwise_of_coprime [Finite G] [Finite H] (c : (Nat.card G).Coprime (Nat.card H))
    (e : MulAut (G × H)) : Factorwise e := by
  refine factorwise_of_axes e (fun g => ?_) fun h => ?_
  · refine one_of_coprime c ?_ pow_card_eq_one'
    have : e (g, 1) ^ Nat.card G = 1 := by
      rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow]; exact map_one e
    exact congrArg Prod.snd this
  · refine one_of_coprime c pow_card_eq_one' ?_
    have : e (1, h) ^ Nat.card H = 1 := by
      rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow]; exact map_one e
    exact congrArg Prod.fst this

/-- If only `e` commutes with all elements of `G`, if `H` is abelian and there is only the trivial
homomorphism from `G` to `H`, every automorphism of the product has this form. -/
theorem factorwise_of_no_shear (hG : ∀ z : G, (∀ x, z * x = x * z) → z = 1)
    (hH : ∀ x y : H, x * y = y * x) (hf : ∀ f : G →* H, f = 1) (e : MulAut (G × H)) :
    Factorwise e := by
  refine factorwise_of_axes e (fun g => ?_) fun h => hG _ fun x => ?_
  · exact DFunLike.congr_fun
      (hf ((MonoidHom.snd G H).comp (e.toMonoidHom.comp (MonoidHom.inl G H)))) g
  · obtain ⟨p, hp⟩ := e.surjective (x, 1)
    have : (1, h) * p = p * (1, h) := Prod.ext (by simp) (hH _ _)
    have := congrArg (fun q => (e q).1) this
    simpa [hp] using this

/-- A finite cyclic group has as many automorphisms as generators. -/
theorem card_aut_cyclic [Finite G] [IsCyclic G] :
    Nat.card (MulAut G) = Nat.card {g : G // Subgroup.zpowers g = ⊤} := by
  classical
  have := Fintype.ofFinite G
  rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card (α := G),
    ← IsCyclic.card_orderOf_eq_totient (α := G) dvd_rfl, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
  rw [Finset.mem_filter, ← Nat.card_eq_fintype_card, ← Nat.card_zpowers,
    Subgroup.card_eq_iff_eq_top]
  simp

end Factors

/-! ### Automorphisms of a product of two groups of residues, by images -/

section Images

/-- The pairs of images of the two generators under an automorphism are the pairs `x`, `y` with
`x ^ m = y ^ n = e` and `x y = y x` such that `x ^ i y ^ j = e` only for `i = j = 0`. -/
theorem aut_images (m n : ℕ) [NeZero m] [NeZero n] :
    Function.Injective (fun e : MulAut (C m × C n) => images m n e.toMonoidHom) ∧
    ∀ p : (C m × C n) × (C m × C n),
      p ∈ Set.range (fun e : MulAut (C m × C n) => images m n e.toMonoidHom) ↔
      (p.1 ^ m = 1 ∧ p.2 ^ n = 1 ∧ p.1 * p.2 = p.2 * p.1) ∧
        ∀ t : C m × C n, p.1 ^ t.1.toAdd.val * p.2 ^ t.2.toAdd.val = 1 → t = 1 := by
  have pw : ∀ (k : ℕ) [NeZero k] (a : C k),
      a = Multiplicative.ofAdd (1 : ZMod k) ^ a.toAdd.val := by
    intro k _ a
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]; rfl
  have form : ∀ (φ : C m × C n →* C m × C n) (t : C m × C n),
      φ t = (images m n φ).1 ^ t.1.toAdd.val * (images m n φ).2 ^ t.2.toAdd.val := fun φ t => by
    change _ = φ _ ^ _ * φ _ ^ _
    rw [← map_pow, ← map_pow, ← map_mul]
    congr 1
    rw [Prod.pow_mk, Prod.pow_mk, one_pow, one_pow, ← pw, ← pw]
    simp
  refine ⟨fun e e' h => ?_, fun p => ⟨?_, ?_⟩⟩
  · have := (images_spec (G := C m × C n) m n).1 h
    exact MulEquiv.ext fun x => DFunLike.congr_fun this x
  · rintro ⟨e, rfl⟩
    refine ⟨((images_spec m n).2 _).1 ⟨_, rfl⟩, fun t ht => ?_⟩
    rw [← form] at ht
    exact e.injective (ht.trans (map_one e).symm)
  · rintro ⟨h, k⟩
    obtain ⟨φ, rfl⟩ := ((images_spec m n).2 p).2 h
    have inj : Function.Injective φ :=
      (injective_iff_map_eq_one φ).2 fun t ht => k t ((form φ t).symm.trans ht)
    exact ⟨MulEquiv.ofBijective φ (Finite.injective_iff_bijective.1 inj), rfl⟩

/-- So the automorphisms are counted by these pairs. -/
theorem card_auts (m n : ℕ) [NeZero m] [NeZero n] : Nat.card (MulAut (C m × C n)) =
    Nat.card {p : (C m × C n) × (C m × C n) //
      (p.1 ^ m = 1 ∧ p.2 ^ n = 1 ∧ p.1 * p.2 = p.2 * p.1) ∧
        ∀ t : C m × C n, p.1 ^ t.1.toAdd.val * p.2 ^ t.2.toAdd.val = 1 → t = 1} := by
  rw [Nat.card_congr (Equiv.ofInjective _ (aut_images m n).1)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (aut_images m n).2)

/-- `C₂ × C₂` has six automorphisms. -/
theorem card_aut_klein : Nat.card (MulAut (C 2 × C 2)) = 6 := by
  rw [card_auts, Nat.card_eq_fintype_card]; decide +kernel

/-- `S₃` has six automorphisms: the images of `(0 1)` and `(1 2)` determine an automorphism and are
two different elements of order two, and the six conjugations are different. -/
theorem card_aut_s3 : Nat.card (MulAut S3) = 6 := by
  have c6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  apply le_antisymm
  · let P := {p : S3 × S3 // (p.1 ^ 2 = 1 ∧ p.1 ≠ 1) ∧ (p.2 ^ 2 = 1 ∧ p.2 ≠ 1) ∧ p.1 ≠ p.2}
    have hP : Nat.card P = 6 := by rw [Nat.card_eq_fintype_card]; decide +kernel
    let s : S3 := Equiv.swap 0 1
    let t : S3 := Equiv.swap 1 2
    have two : ∀ (e : MulAut S3) (x : S3), x ^ 2 = 1 → x ≠ 1 → e x ^ 2 = 1 ∧ e x ≠ 1 :=
      fun e x h h' => ⟨by rw [← map_pow, h, map_one],
        fun k => h' (e.injective (k.trans (map_one e).symm))⟩
    rw [← hP]
    refine Nat.card_le_card_of_injective (fun e : MulAut S3 => (⟨(e s, e t),
      two e s (by decide) (by decide), two e t (by decide) (by decide),
      fun h => absurd (e.injective h) (by decide)⟩ : P)) fun e e' h => ?_
    have h : (e s, e t) = (e' s, e' t) := congrArg Subtype.val h
    have hs := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    change e (Equiv.swap 0 1) = e' (Equiv.swap 0 1) at hs
    change e (Equiv.swap 1 2) = e' (Equiv.swap 1 2) at ht
    refine MulEquiv.ext fun x => ?_
    rcases (by decide : ∀ x : S3, x = 1 ∨ x = Equiv.swap 0 1 ∨ x = Equiv.swap 1 2 ∨
      x = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ x = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      x = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) x with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [map_one, map_mul, hs, ht]
  · rw [← c6]
    refine Nat.card_le_card_of_injective (MulAut.conj : S3 →* MulAut S3) ?_
    rw [injective_iff_map_eq_one]
    intro x hx
    exact (by decide : ∀ x : S3, (∀ y, x * y * x⁻¹ = y) → x = 1) x fun y => DFunLike.congr_fun hx y

/-- `C₂ × C₆` is isomorphic to `(C₂ × C₂) × C₃`. -/
def splitSix : C 2 × C 6 ≃* (C 2 × C 2) × C 3 :=
  ((MulEquiv.refl (C 2)).prodCongr
    ((ZMod.chineseRemainder (by norm_num : Nat.Coprime 2 3)).toAddEquiv.toMultiplicative.trans
      (MulEquiv.prodMultiplicative _ _))).trans MulEquiv.prodAssoc.symm

theorem card_aut_residues (n : ℕ) [NeZero n] : Nat.card (MulAut (C n)) = n.totient := by
  rw [IsCyclic.card_mulAut, show Nat.card (C n) = n from Nat.card_zmod n]

/-- `C₂ × C₆` has twelve automorphisms. -/
theorem card_aut_two_six : Nat.card (MulAut (C 2 × C 6)) = 12 := by
  have c22 : Nat.card (C 2 × C 2) = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have c3 : Nat.card (C 3) = 3 := Nat.card_zmod 3
  rw [Nat.card_congr (MulAut.congr splitSix).toEquiv, card_of_factorwise (factorwise_of_coprime
    (by rw [c22, c3]; norm_num)), card_aut_klein, card_aut_residues]
  decide

end Images

/-- `count-automorphisms-by-parts`: `C₅ × C₈` has `16` automorphisms, `S₃ × C₅` has `24` and
`C₂ × C₆` has `12`. As the question says, `S₃` and `C₂ × C₂` have `6`. For finite groups whose
orders have no common divisor except `1` the numbers are multiplied. A finite cyclic group has as
many automorphisms as generators, `C₅` has `4`, and `C₈` has `4`, namely `1, 3, 5, 7`. `C₂ × C₆` is
isomorphic to `C₂ × C₂ × C₃`, and `C₃` has `2` automorphisms. -/
theorem count_automorphisms_by_parts :
    Nat.card (MulAut (C 5 × C 8)) = 16 ∧
    Nat.card (MulAut (S3 × C 5)) = 24 ∧
    Nat.card (MulAut (C 2 × C 6)) = 12 ∧
    (Nat.card (MulAut S3) = 6 ∧ Nat.card (MulAut (C 2 × C 2)) = 6) ∧
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
      (Nat.card G).Coprime (Nat.card H) →
      Nat.card (MulAut (G × H)) = Nat.card (MulAut G) * Nat.card (MulAut H)) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G],
      Nat.card (MulAut G) = Nat.card {g : G // Subgroup.zpowers g = ⊤}) ∧
    (Nat.card (MulAut (C 5)) = 4 ∧ Nat.card (MulAut (C 8)) = 4 ∧
      ∀ x : ZMod 8, AddSubgroup.zmultiples x = ⊤ ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧
    Nonempty (C 2 × C 6 ≃* (C 2 × C 2) × C 3) ∧ Nat.card (MulAut (C 3)) = 2 := by
  have mult : ∀ (G H : Type _) [Group G] [Group H] [Finite G] [Finite H],
      (Nat.card G).Coprime (Nat.card H) →
      Nat.card (MulAut (G × H)) = Nat.card (MulAut G) * Nat.card (MulAut H) :=
    fun G H _ _ _ _ c => card_of_factorwise (factorwise_of_coprime c)
  have c6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have c5 : Nat.card (C 5) = 5 := Nat.card_zmod 5
  have c8 : Nat.card (C 8) = 8 := Nat.card_zmod 8
  have a5 : Nat.card (MulAut (C 5)) = 4 := (card_aut_residues 5).trans (by decide)
  have a8 : Nat.card (MulAut (C 8)) = 4 := (card_aut_residues 8).trans (by decide)
  refine ⟨?_, ?_, card_aut_two_six, ⟨card_aut_s3, card_aut_klein⟩,
    fun G H _ _ _ _ c => card_of_factorwise (factorwise_of_coprime c),
    fun G _ _ _ => card_aut_cyclic, ⟨a5, a8, fun x => ?_⟩, ⟨splitSix⟩,
    (card_aut_residues 3).trans (by decide)⟩
  · rw [mult _ _ (by rw [c5, c8]; norm_num), a5, a8]
  · rw [mult _ _ (by rw [c6, c5]; norm_num), card_aut_s3, a5]
  · have h : AddSubgroup.zmultiples x = ⊤ ↔ ∃ k : Fin 8, k.val • x = 1 := by
      constructor
      · intro h
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top (1 : ZMod 8))
        have hk : k • x = 1 := hk
        refine ⟨⟨(k % 8).toNat, by omega⟩, ?_⟩
        have e : ((k % 8).toNat : ℤ) = k % 8 := Int.toNat_of_nonneg (by omega)
        change (k % 8).toNat • x = 1
        rw [← natCast_zsmul, e, ← hk]
        conv_rhs => rw [← Int.emod_add_mul_ediv k 8, add_zsmul, mul_comm, mul_zsmul]
        have : ((8 : ℤ) • x) = 0 := (by decide : ∀ x : ZMod 8, (8 : ℤ) • x = 0) x
        rw [this, zsmul_zero, add_zero]
      · rintro ⟨k, hk⟩
        refine (AddSubgroup.eq_top_iff' _).2 fun y => ?_
        have : (1 : ZMod 8) ∈ AddSubgroup.zmultiples x :=
          hk ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples x) _
        have := AddSubgroup.nsmul_mem _ this y.val
        rwa [nsmul_one, ZMod.natCast_zmod_val] at this
    rw [h]
    clear h
    revert x; decide

/-! ### Drill: pushing one entry -/

/-- The map is an automorphism: it is bijective and respects multiplication. -/
def IsAut {G : Type*} [Group G] (φ : G → G) : Prop :=
  Function.Bijective φ ∧ ∀ x y, φ (x * y) = φ x * φ y

/-- The map is an automorphism of a group that is written with addition. -/
def IsAddAut {G : Type*} [AddGroup G] (φ : G → G) : Prop :=
  Function.Bijective φ ∧ ∀ x y, φ (x + y) = φ x + φ y

/-- For every map `f` from `H` to `G`, the map `(g, h) ↦ (g f(h), h)` is an automorphism exactly
when `f` is a homomorphism whose values commute with all elements of `G`. -/
theorem push_iff {G H : Type*} [Group G] [Group H] (f : H → G) :
    IsAut (fun p : G × H => (p.1 * f p.2, p.2)) ↔
      (∀ h h', f (h * h') = f h * f h') ∧ ∀ h g, f h * g = g * f h := by
  constructor
  · rintro ⟨-, m⟩
    refine ⟨fun h h' => ?_, fun h g => ?_⟩
    · simpa using congrArg Prod.fst (m (1, h) (1, h'))
    · have := congrArg Prod.fst (m (1, h) (g, 1))
      have one : f 1 = 1 := by simpa using congrArg Prod.fst (m (1, 1) (1, 1))
      simpa [one] using this.symm
  · rintro ⟨m, c⟩
    refine ⟨⟨fun p q h => ?_, fun p => ⟨(p.1 * (f p.2)⁻¹, p.2), by simp⟩⟩, fun p q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h2] at h1
      exact Prod.ext (mul_right_cancel h1) h2
    · refine Prod.ext ?_ rfl
      change p.1 * q.1 * f (p.2 * q.2) = p.1 * f p.2 * (q.1 * f q.2)
      rw [m, mul_assoc, mul_assoc, ← mul_assoc q.1, ← c p.2 q.1, mul_assoc]

/-- `(-1)^y`, for a residue `y` modulo `2`, in the quaternion group. -/
def minusOnePow (y : C 2) : Q8 := .a 2 ^ y.toAdd.val

/-- `which-pushes-are-automorphisms`: the maps on `C₄ × C₂`, on `ℤ × ℤ` and on the product of the
quaternion group with `C₂` are automorphisms, the two maps on products with `S₃` are not. For all
groups and every map `f` from `H` to `G`, the map `(g, h) ↦ (g f(h), h)` is an automorphism exactly
when `f` is a homomorphism whose values commute with all elements of `G`. The identity of `S₃` and
`k ↦ (0 1)^k` are homomorphisms, but `(0 1)` does not commute with `(0 1)(1 2)`, a permutation that
moves the three things in a circle. In `C₄`, `2 + 2 = 0`, and `y ↦ 2 y` is a homomorphism from `C₂`.
In the quaternion group `-1` commutes with everything, its square is `1`, and `y ↦ (-1)^y` is a
homomorphism. In the first map the images of `(g, e)` and `(e, h)` do not always commute. -/
theorem which_pushes_are_automorphisms :
    ¬ IsAut (fun p : S3 × S3 => (p.1 * p.2, p.2)) ∧
    IsAddAut (fun p : ZMod 4 × ZMod 2 => (p.1 + 2 * (p.2.val : ZMod 4), p.2)) ∧
    IsAddAut (fun p : ℤ × ℤ => (p.1 + 5 * p.2, p.2)) ∧
    ¬ IsAut (fun p : S3 × Multiplicative ℤ => (p.1 * Equiv.swap 0 1 ^ p.2.toAdd, p.2)) ∧
    IsAut (fun p : Q8 × C 2 => (minusOnePow p.2 * p.1, p.2)) ∧
    (∀ (G H : Type*) [Group G] [Group H] (f : H → G),
      IsAut (fun p : G × H => (p.1 * f p.2, p.2)) ↔
        (∀ h h', f (h * h') = f h * f h') ∧ ∀ h g, f h * g = g * f h) ∧
    ((∀ k l : ℤ, (Equiv.swap 0 1 : S3) ^ (k + l) = Equiv.swap 0 1 ^ k * Equiv.swap 0 1 ^ l) ∧
      orderOf (Equiv.swap 0 1 * Equiv.swap 1 2 : S3) = 3 ∧
      (Equiv.swap 0 1 : S3) * (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
        Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) ∧
    ((2 * 2 : ZMod 4) = 0 ∧
      ∀ y y' : ZMod 2,
        (2 * ((y + y').val : ZMod 4)) = 2 * (y.val : ZMod 4) + 2 * (y'.val : ZMod 4)) ∧
    ((∀ q : Q8, .a 2 * q = q * .a 2) ∧ (.a 2 : Q8) ^ 2 = 1 ∧
      ∀ y y', minusOnePow (y * y') = minusOnePow y * minusOnePow y') ∧
    ∃ g h : S3, (g * 1, (1 : S3)) * (1 * h, h) ≠ (1 * h, h) * (g * 1, 1) := by
  have qc : ∀ q : Q8, .a 2 * q = q * .a 2 := by decide
  have qm : ∀ y y', minusOnePow (y * y') = minusOnePow y * minusOnePow y' := by decide
  have qz : ∀ y q, minusOnePow y * q = q * minusOnePow y := by decide
  refine ⟨fun h => ?_, ⟨by decide, by decide⟩, ⟨⟨fun p q h => ?_, fun p => ?_⟩, fun p q => ?_⟩,
    fun h => ?_, ?_, fun G H _ _ f => push_iff f, ⟨fun k l => zpow_add _ k l, ?_, by decide⟩,
    ⟨by decide, by decide⟩, ⟨qc, by decide, qm⟩, by decide⟩
  · exact s3_not_comm ((push_iff (G := S3) (H := S3) id).1 h).2
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext ?_ h2
    rw [h2] at h1
    exact add_right_cancel h1
  · exact ⟨(p.1 - 5 * p.2, p.2), by simp⟩
  · refine Prod.ext ?_ rfl
    change p.1 + q.1 + 5 * (p.2 + q.2) = p.1 + 5 * p.2 + (q.1 + 5 * q.2)
    ring
  · have := ((push_iff (G := S3) (H := Multiplicative ℤ) fun k => Equiv.swap 0 1 ^ k.toAdd).1 h).2
      (Multiplicative.ofAdd 1) (Equiv.swap 1 2)
    rw [toAdd_ofAdd, zpow_one] at this
    exact absurd this (by decide)
  · have := (push_iff (G := Q8) (H := C 2) minusOnePow).2 ⟨qm, qz⟩
    simpa only [qz] using this
  · exact orderOf_eq_prime_iff.2 (by decide)

/-! ### Drill: when there is nothing else -/

section Shear

variable {G H : Type*} [Group G] [Group H]

/-- For a homomorphism `f` from `G` whose values commute with all of `H`, the automorphism
`(g, h) ↦ (g, h f(g))`. -/
def shear (f : G →* H) (c : ∀ g h, f g * h = h * f g) : MulAut (G × H) where
  toFun p := (p.1, p.2 * f p.1)
  invFun p := (p.1, p.2 * (f p.1)⁻¹)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by
    refine Prod.ext rfl ?_
    change p.2 * q.2 * f (p.1 * q.1) = p.2 * f p.1 * (q.2 * f q.1)
    rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc q.2, ← c p.1 q.2, mul_assoc]

/-- It has the form `(g, h) ↦ (α(g), β(h))` only if `f` is trivial. -/
theorem shear_not_factorwise (f : G →* H) (c : ∀ g h, f g * h = h * f g) (hf : f ≠ 1) :
    ¬ Factorwise (shear f c) := by
  rintro ⟨α, β, h⟩
  refine hf (MonoidHom.ext fun g => ?_)
  have : (g, 1 * f g) = (α g, β 1) := h g 1
  simpa using congrArg Prod.snd this

/-- The exchange of the entries does not have this form, if the group has more than one element. -/
theorem exchange_not_factorwise [Nontrivial G] :
    ¬ Factorwise (MulEquiv.prodComm : MulAut (G × G)) := by
  rintro ⟨α, β, h⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have : ((1 : G), g) = (α g, β 1) := h g 1
  exact hg (by simpa using congrArg Prod.snd this)

end Shear

/-- A homomorphism from `S₃` to a group in which no element except `e` has the square `e` is
trivial, since `S₃` is generated by the three exchanges. -/
theorem trivial_from_s3 {H : Type*} [Group H] (hH : ∀ x : H, x ^ 2 = 1 → x = 1) (f : S3 →* H) :
    f = 1 := by
  have k : ∀ s : S3, s ^ 2 = 1 → f s = 1 := fun s hs => hH _ (by rw [← map_pow, hs, map_one])
  refine MonoidHom.ext fun x => ?_
  obtain ⟨s, t, hs, ht, rfl⟩ :=
    (by decide : ∀ x : S3, ∃ s t : S3, s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ x = s * t) x
  rw [map_mul, k s hs, k t ht, mul_one]; rfl

/-- The homomorphism from `C₂` to `C₄` that sends `1` to `2`. -/
def double : C 2 →* C 4 where
  toFun x := .ofAdd (2 * (x.toAdd.val : ZMod 4))
  map_one' := by decide
  map_mul' := by decide

/-- `only-pairs-of-automorphisms`: every automorphism has the form `(g, h) ↦ (α(g), β(h))` for
`S₃ × C₃` and `S₃ × C₅`, and not for `S₃ × C₂`, `S₃ × S₃` and `C₂ × C₄`. For all groups, this holds
if only `e` commutes with all elements of `G`, `H` is abelian and there is only the trivial
homomorphism from `G` to `H`; it holds for finite groups whose orders have no common divisor except
`1`; and it fails if there is a homomorphism from `G`, not trivial, whose values commute with all of
`H`. The other reasons of the explanation: `S₃` has only `e` that commutes with everything, it is
generated by its elements of order two, and there is only the trivial homomorphism to `C₃`. The
elements of `S₃ × C₃` that commute with everything are the pairs `(e, h)`. The sign is a
homomorphism from `S₃` onto `C₂`, there is one from `C₂` to `C₄` that sends `1` to `2`, and with it
one gets the automorphism `(x, y) ↦ (x, y + 2x)`. The exchange of the entries of `S₃ × S₃` is an
automorphism that does not have the form. -/
theorem only_pairs_of_automorphisms :
    (∀ e : MulAut (S3 × C 3), Factorwise e) ∧
    (∀ e : MulAut (S3 × C 5), Factorwise e) ∧
    (¬ ∀ e : MulAut (S3 × C 2), Factorwise e) ∧
    (¬ ∀ e : MulAut (S3 × S3), Factorwise e) ∧
    (¬ ∀ e : MulAut (C 2 × C 4), Factorwise e) ∧
    (∀ (G H : Type*) [Group G] [Group H],
      ((∀ z : G, (∀ x, z * x = x * z) → z = 1) → (∀ x y : H, x * y = y * x) →
        (∀ f : G →* H, f = 1) → ∀ e : MulAut (G × H), Factorwise e) ∧
      (Finite G → Finite H → (Nat.card G).Coprime (Nat.card H) →
        ∀ e : MulAut (G × H), Factorwise e) ∧
      ((∃ f : G →* H, f ≠ 1 ∧ ∀ g h, f g * h = h * f g) →
        ¬ ∀ e : MulAut (G × H), Factorwise e)) ∧
    ((∀ z : S3, (∀ x, z * x = x * z) → z = 1) ∧
      Subgroup.closure {s : S3 | orderOf s = 2} = ⊤ ∧ (∀ f : S3 →* C 3, f = 1) ∧
      ∀ p : S3 × C 3, (∀ q, p * q = q * p) ↔ p.1 = 1) ∧
    Function.Surjective parity ∧
    (double (.ofAdd 1) = .ofAdd 2 ∧ ∃ e : MulAut (C 2 × C 4), ¬ Factorwise e ∧
      ∀ x y, e (x, y) = (x, .ofAdd (y.toAdd + 2 * (x.toAdd.val : ZMod 4)))) ∧
    ∃ e : MulAut (S3 × S3), ¬ Factorwise e ∧ ∀ g h, e (g, h) = (h, g) := by
  have z : ∀ z : S3, (∀ x, z * x = x * z) → z = 1 := by decide
  have d1 : double ≠ 1 := fun h => absurd (DFunLike.congr_fun h (.ofAdd 1)) (by decide)
  have p1 : parity ≠ 1 := fun h => absurd (DFunLike.congr_fun h (Equiv.swap 0 1)) (by decide)
  have t3 : ∀ f : S3 →* C 3, f = 1 := trivial_from_s3 (by decide)
  refine ⟨factorwise_of_no_shear z mul_comm t3,
    factorwise_of_no_shear z mul_comm (trivial_from_s3 (by decide)),
    fun h => shear_not_factorwise parity (fun _ _ => mul_comm _ _) p1 (h _),
    fun h => exchange_not_factorwise (h _),
    fun h => shear_not_factorwise double (fun _ _ => mul_comm _ _) d1 (h _),
    fun G H _ _ => ⟨factorwise_of_no_shear, fun _ _ => factorwise_of_coprime,
      fun ⟨f, hf, c⟩ h => shear_not_factorwise f c hf (h _)⟩,
    ⟨z, ?_, t3, by decide +kernel⟩, by decide,
    ⟨by decide, shear double fun _ _ => mul_comm _ _, shear_not_factorwise _ _ d1,
      fun _ _ => rfl⟩, MulEquiv.prodComm, exchange_not_factorwise, fun _ _ => rfl⟩
  refine (Subgroup.eq_top_iff' _).2 fun x => ?_
  have k : ∀ s : S3, s ^ 2 = 1 → s ∈ Subgroup.closure {s : S3 | orderOf s = 2} := fun s hs => by
    by_cases h : s = 1
    · rw [h]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ((order_two_iff s).2 ⟨hs, h⟩)
  obtain ⟨s, t, hs, ht, rfl⟩ :=
    (by decide : ∀ x : S3, ∃ s t : S3, s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ x = s * t) x
  exact Subgroup.mul_mem _ (k s hs) (k t ht)

/-! ### Drill: homomorphisms in a square -/

/-- A homomorphism between abelian products consists of four homomorphisms, and any four will do. -/
def fourPlaces (A B : Type*) [CommGroup A] [CommGroup B] :
    (A × B →* A × B) ≃ ((A →* A) × (B →* A)) × ((A →* B) × (B →* B)) where
  toFun φ := ((((MonoidHom.fst A B).comp φ).comp (MonoidHom.inl A B),
      ((MonoidHom.fst A B).comp φ).comp (MonoidHom.inr A B)),
    (((MonoidHom.snd A B).comp φ).comp (MonoidHom.inl A B),
      ((MonoidHom.snd A B).comp φ).comp (MonoidHom.inr A B)))
  invFun f := (f.1.1.coprod f.1.2).prod (f.2.1.coprod f.2.2)
  left_inv φ := by
    refine MonoidHom.ext fun p => ?_
    have : p = (p.1, 1) * (1, p.2) := by simp
    conv_rhs => rw [this, map_mul]
    rfl
  right_inv f := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> ext <;> simp

/-- So the numbers of choices are multiplied. -/
theorem card_four (A B : Type*) [CommGroup A] [CommGroup B] : Nat.card (A × B →* A × B) =
    (Nat.card (A →* A) * Nat.card (B →* A)) * (Nat.card (A →* B) * Nat.card (B →* B)) := by
  rw [Nat.card_congr (fourPlaces A B), Nat.card_prod, Nat.card_prod, Nat.card_prod]

/-- The homomorphisms from the residues modulo `n` are counted by the images of `1`. -/
theorem card_homs_one (n : ℕ) (G : Type*) [Group G] :
    Nat.card (C n →* G) = Nat.card {x : G // x ^ n = 1} := by
  refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨f (.ofAdd 1), ?_⟩) ⟨fun f g h => ?_, ?_⟩)
  · rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; exact map_one f
  · have h : f (.ofAdd 1) = g (.ofAdd 1) := congrArg Subtype.val h
    refine MonoidHom.ext fun a => ?_
    obtain ⟨k, rfl⟩ := residue_pow n a
    rw [map_zpow, map_zpow, h]
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf⟩ := exists_hom n x hx
    exact ⟨f, Subtype.ext hf⟩

/-- `count-with-squares`: `C₃ × C₃` has `81` homomorphisms to itself and `48` automorphisms,
`C₂ × C₆` has `48` homomorphisms to itself and `12` automorphisms. For all abelian groups `A` and
`B` the homomorphisms from `A × B` to itself correspond to the choices of four homomorphisms, so the
numbers are multiplied. There are `3` homomorphisms from `C₃` to itself, and for `C₂ × C₆` the
places hold `2`, `2`, `2` and `6`. An automorphism of `C₃ × C₃` is known by the images `x` of
`(1, 0)` and `y` of `(0, 1)`, and those pairs occur in which `x` is not `(0, 0)` and `y` is not a
multiple of `x`. There are `8` such `x`, and for each of them `9 - 3 = 6` such `y`. `C₂ × C₆` is
isomorphic to `C₂ × C₂ × C₃`, with `6 · 2` automorphisms. -/
theorem count_with_squares :
    Nat.card (C 3 × C 3 →* C 3 × C 3) = 81 ∧
    Nat.card (MulAut (C 3 × C 3)) = 48 ∧
    Nat.card (C 2 × C 6 →* C 2 × C 6) = 48 ∧
    Nat.card (MulAut (C 2 × C 6)) = 12 ∧
    (∀ (A B : Type*) [CommGroup A] [CommGroup B],
      Function.Bijective (fourPlaces A B) ∧
      (∀ (φ : A × B →* A × B) (a : A) (b : B), φ (a, b) =
        ((fourPlaces A B φ).1.1 a * (fourPlaces A B φ).1.2 b,
          (fourPlaces A B φ).2.1 a * (fourPlaces A B φ).2.2 b)) ∧
      Nat.card (A × B →* A × B) = (Nat.card (A →* A) * Nat.card (B →* A)) *
        (Nat.card (A →* B) * Nat.card (B →* B))) ∧
    (Nat.card (C 3 →* C 3) = 3 ∧ 3 ^ 4 = 81) ∧
    (Nat.card (C 2 →* C 2) = 2 ∧ Nat.card (C 6 →* C 2) = 2 ∧ Nat.card (C 2 →* C 6) = 2 ∧
      Nat.card (C 6 →* C 6) = 6) ∧
    (Function.Injective (fun e : MulAut (C 3 × C 3) => (e (.ofAdd 1, 1), e (1, .ofAdd 1))) ∧
      (∀ x y : C 3 × C 3, (∃ e : MulAut (C 3 × C 3), e (.ofAdd 1, 1) = x ∧ e (1, .ofAdd 1) = y) ↔
        x ≠ 1 ∧ y ∉ Subgroup.zpowers x) ∧
      Nat.card {x : C 3 × C 3 // x ≠ 1} = 8 ∧
      ∀ x : C 3 × C 3, x ≠ 1 → Nat.card (Subgroup.zpowers x) = 3 ∧
        Nat.card {y : C 3 × C 3 // y ∉ Subgroup.zpowers x} = 9 - 3) ∧
    (Nonempty (C 2 × C 6 ≃* (C 2 × C 2) × C 3) ∧ Nat.card (MulAut (C 2 × C 2)) = 6 ∧
      Nat.card (MulAut (C 3)) = 2) := by
  have h33 : Nat.card (C 3 →* C 3) = 3 := by
    rw [card_homs_one, Nat.card_eq_fintype_card]; decide
  have h22 : Nat.card (C 2 →* C 2) = 2 := by
    rw [card_homs_one, Nat.card_eq_fintype_card]; decide
  have h62 : Nat.card (C 6 →* C 2) = 2 := by
    rw [card_homs_one, Nat.card_eq_fintype_card]; decide
  have h26 : Nat.card (C 2 →* C 6) = 2 := by
    rw [card_homs_one, Nat.card_eq_fintype_card]; decide
  have h66 : Nat.card (C 6 →* C 6) = 6 := by
    rw [card_homs_one, Nat.card_eq_fintype_card]; decide
  have cube : ∀ x : C 3 × C 3, x ^ 3 = 1 := by decide
  have mem : ∀ x y : C 3 × C 3, y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x ∨ y = x ^ 2 := by
    intro x y
    constructor
    · intro h
      have : IsOfFinOrder x := isOfFinOrder_of_finite x
      obtain ⟨k, hk⟩ := this.mem_powers_iff_mem_zpowers.2 h
      have hk : x ^ k = y := hk
      rw [← Nat.mod_add_div k 3, pow_add, pow_mul, cube, one_pow, mul_one] at hk
      have : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases k % 3
      · exact Or.inl (by simpa using hk.symm)
      · exact Or.inr (Or.inl (by simpa using hk.symm))
      · exact Or.inr (Or.inr hk.symm)
    · rintro (rfl | rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
      · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
  refine ⟨by rw [card_four, h33], ?_, by rw [card_four, h22, h62, h26, h66], card_aut_two_six,
    fun A B _ _ => ⟨(fourPlaces A B).bijective, fun φ a b => ?_, card_four A B⟩, ⟨h33, by norm_num⟩,
    ⟨h22, h62, h26, h66⟩, ⟨(aut_images 3 3).1, fun x y => ?_, ?_, fun x hx => ⟨?_, ?_⟩⟩,
    ⟨⟨splitSix⟩, card_aut_klein, (card_aut_residues 3).trans (by decide)⟩⟩
  · rw [card_auts, Nat.card_eq_fintype_card]; decide +kernel
  · conv_lhs => rw [← (fourPlaces A B).symm_apply_apply φ]
    rfl
  · have h : (∃ e : MulAut (C 3 × C 3), e (.ofAdd 1, 1) = x ∧ e (1, .ofAdd 1) = y) ↔
        (x, y) ∈ Set.range (fun e : MulAut (C 3 × C 3) => images 3 3 e.toMonoidHom) :=
      exists_congr fun e => ⟨fun h => Prod.ext h.1 h.2, fun h => Prod.mk.inj h⟩
    rw [h, (aut_images 3 3).2, mem]
    clear h
    revert x y; decide +kernel
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_zpowers]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (cube x) hx
  · simp only [mem, Nat.card_eq_fintype_card]
    revert x; decide +kernel

/-- `one-shear-after-the-other`: on the pairs of residues modulo `5`, first `(x, y) ↦ (x + y, y)`
and then `(x, y) ↦ (x, x + y)` send `(x, y)` to `(a x + b y, c x + d y)`, for numbers from `0` to
`4`, exactly for `a = b = c = 1` and `d = 2`. Together they give `(x + y, x + 2 y)`. In the other
order one gets `(2 x + y, x + y)`, which is another map. -/
theorem one_shear_after_the_other :
    let first : ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5 := fun p => (p.1 + p.2, p.2)
    let second : ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5 := fun p => (p.1, p.1 + p.2)
    (∀ a b c d : ℕ, a < 5 → b < 5 → c < 5 → d < 5 →
      ((∀ x y : ZMod 5, second (first (x, y)) = (a * x + b * y, c * x + d * y)) ↔
        a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 2)) ∧
    (∀ x y, second (first (x, y)) = (x + y, x + 2 * y)) ∧
    (∀ x y, first (second (x, y)) = (2 * x + y, x + y)) ∧
    second ∘ first ≠ first ∘ second := by
  intro first second
  have s : ∀ x y, second (first (x, y)) = (x + y, x + 2 * y) := fun x y =>
    Prod.ext rfl (by change x + y + y = _; ring)
  refine ⟨fun a b c d ha hb hc hd => ⟨fun h => ?_, ?_⟩, s,
    fun x y => Prod.ext (by change x + (x + y) = _; ring) rfl,
    fun h => absurd (congrFun h (1, 0)) (by decide)⟩
  · have h1 := h 1 0
    have h2 := h 0 1
    rw [s] at h1 h2
    simp only [mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq] at h1 h2
    have v : ∀ (n m : ℕ), n < 5 → m < 5 → (m : ZMod 5) = n → n = m := fun n m hn hm e => by
      have := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt hm] at this
      exact this.symm
    exact ⟨v a 1 ha (by norm_num) (by exact_mod_cast h1.1),
      v b 1 hb (by norm_num) (by exact_mod_cast h2.1),
      v c 1 hc (by norm_num) (by exact_mod_cast h1.2),
      v d 2 hd (by norm_num) (by exact_mod_cast h2.2)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ x y
    rw [s]; push_cast; rw [one_mul, one_mul]

end Arche.Drills.Items.MoreThanPairs
