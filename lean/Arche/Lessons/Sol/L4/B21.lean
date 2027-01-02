import Mathlib

/-! The witness that Iwasawa's criterion needs `G = G'`. -/

namespace Arche.Lessons.Sol.L4.B21

open MulAction Matrix
open scoped commutatorElement

set_option maxRecDepth 100000

/-- If the action is transitive and every element is a product of two elements each fixing a
point, then the conjugates of a point stabiliser generate the group. -/
lemma closure_stab_top {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X] (x : X)
    (h : ∀ g : G, ∃ a b : G, (∃ i : X, a • i = i) ∧ (∃ j : X, b • j = j) ∧ g = a * b) :
    Subgroup.normalClosure (stabilizer G x : Set G) = ⊤ := by
  have key : ∀ (a : G) (i : X), a • i = i →
      a ∈ Subgroup.normalClosure (stabilizer G x : Set G) := by
    intro a i ha
    obtain ⟨c, hc⟩ := exists_smul_eq G x i
    have h1 : c⁻¹ * a * c ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hc, ha, ← hc, inv_smul_smul]
    have h2 := Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.le_normalClosure (H := stabilizer G x) h1) c
    have e : c * (c⁻¹ * a * c) * c⁻¹ = a := by group
    rwa [e] at h2
  rw [eq_top_iff]
  intro g _
  obtain ⟨a, b, ⟨i, hi⟩, ⟨j, hj⟩, rfl⟩ := h g
  exact mul_mem (key a i hi) (key b j hj)

/-! ### `S₃` on three points -/

abbrev S3 := Equiv.Perm (Fin 3)

def A : Subgroup S3 := Subgroup.zpowers (Equiv.swap 0 1)

lemma mem_A (g : S3) : g ∈ A ↔ g = 1 ∨ g = Equiv.swap 0 1 := by
  have o : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
  constructor
  · rintro ⟨k, rfl⟩
    change Equiv.swap (0 : Fin 3) 1 ^ k = 1 ∨ Equiv.swap (0 : Fin 3) 1 ^ k = Equiv.swap 0 1
    rw [← zpow_mod_orderOf, o]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · left; rw [Nat.cast_ofNat, h, zpow_zero]
    · right; rw [Nat.cast_ofNat, h, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

lemma A_stab : A = stabilizer S3 (2 : Fin 3) := by
  ext g
  rw [mem_A, mem_stabilizer_iff]
  revert g
  decide

lemma S3_two (a b c d : Fin 3) (h : a ≠ b) (h' : c ≠ d) : ∃ g : S3, g a = c ∧ g b = d := by
  revert a b c d; decide

lemma two_prim {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ a b c d : X, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d) :
    IsPreprimitive G X :=
  isPreprimitive_of_is_two_pretransitive (is_two_pretransitive_iff.2 fun hab hcd =>
    h _ _ _ _ hab hcd)

lemma A3_card : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

lemma S3_commutator : commutator S3 = alternatingGroup (Fin 3) := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [Equiv.Perm.mem_alternatingGroup, map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  · intro g hg
    rw [Equiv.Perm.mem_alternatingGroup] at hg
    have key : ∀ g : S3, Equiv.Perm.sign g = 1 → ∃ a b : S3, ⁅a, b⁆ = g := by decide
    obtain ⟨a, b, rfl⟩ := key g hg
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma A3_ne_top : alternatingGroup (Fin 3) ≠ ⊤ := fun h => by
  have : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := h ▸ Subgroup.mem_top _
  rw [Equiv.Perm.mem_alternatingGroup] at this
  revert this; decide

lemma A3_ne_bot : alternatingGroup (Fin 3) ≠ ⊥ := fun h => by
  have := A3_card
  rw [h, Subgroup.card_bot] at this
  exact absurd this (by norm_num)

lemma S3_not_simple : ¬ IsSimpleGroup S3 := fun _ =>
  (Subgroup.Normal.eq_bot_or_eq_top (alternatingGroup (Fin 3))).elim
    A3_ne_bot A3_ne_top

lemma A_comm : IsMulCommutative A := by
  unfold A; infer_instance

lemma A_closure : Subgroup.normalClosure (A : Set S3) = ⊤ := by
  have : IsPretransitive S3 (Fin 3) := ⟨fun a b => ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩⟩
  rw [A_stab]
  refine closure_stab_top _ (fun g => ?_)
  have key : ∀ g : S3, ∃ a b : S3, (∃ i : Fin 3, a i = i) ∧ (∃ j : Fin 3, b j = j) ∧
      g = a * b := by decide
  exact key g

lemma S3_prim : IsPreprimitive S3 (Fin 3) := two_prim S3_two

lemma S3_product (g : S3) : ∃ n ∈ alternatingGroup (Fin 3), ∃ a ∈ A, g = n * a := by
  have key : ∀ g : S3, ∃ n a : S3, Equiv.Perm.sign n = 1 ∧ (a = 1 ∨ a = Equiv.swap 0 1) ∧
      g = n * a := by decide
  obtain ⟨n, a, hn, ha, h⟩ := key g
  exact ⟨n, Equiv.Perm.mem_alternatingGroup.2 hn, a, (mem_A a).2 ha, h⟩

lemma S3_quot :
    Nonempty (S3 ⧸ alternatingGroup (Fin 3) ≃* A ⧸ (alternatingGroup (Fin 3)).subgroupOf A) := by
  let f : A →* S3 ⧸ alternatingGroup (Fin 3) :=
    (QuotientGroup.mk' (alternatingGroup (Fin 3))).comp A.subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (alternatingGroup (Fin 3)) q
    obtain ⟨n, hn, a, ha, rfl⟩ := S3_product g
    refine ⟨⟨a, ha⟩, ?_⟩
    change QuotientGroup.mk' (alternatingGroup (Fin 3)) a = QuotientGroup.mk' _ (n * a)
    have h1 : QuotientGroup.mk' (alternatingGroup (Fin 3)) n = 1 :=
      (QuotientGroup.eq_one_iff n).2 hn
    rw [map_mul, h1, one_mul]
  have hk : f.ker = (alternatingGroup (Fin 3)).subgroupOf A := by
    ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact QuotientGroup.eq_one_iff _
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)).symm⟩

/-! ### The Frobenius group of order 20 on five points -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The affine permutations `x ↦ a x + b` of `𝔽₅`. -/
def F20 : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {s | ∃ a b : ZMod 5, ∀ x, s x = a * x + b}
  one_mem' := ⟨1, 0, fun x => by simp⟩
  mul_mem' := by
    rintro s t ⟨a, b, hs⟩ ⟨c, d, ht⟩
    exact ⟨a * c, a * d + b, fun x => by rw [Equiv.Perm.mul_apply, ht, hs]; ring⟩
  inv_mem' := by
    rintro s ⟨a, b, hs⟩
    have ha : a ≠ 0 := fun h => by
      have : s 0 = s 1 := by rw [hs, hs, h]; ring
      exact zero_ne_one (s.injective this)
    refine ⟨a⁻¹, -(a⁻¹ * b), fun x => s.injective ?_⟩
    rw [show ∀ y, s (s⁻¹ y) = y from s.apply_symm_apply, hs]
    field_simp
    ring

def aff (a b : ZMod 5) (ha : a ≠ 0) : F20 :=
  ⟨⟨fun x => a * x + b, fun y => a⁻¹ * (y - b),
    fun x => by field_simp; ring, fun y => by field_simp; ring⟩, a, b, fun _ => rfl⟩

lemma aff_smul (a b : ZMod 5) (ha : a ≠ 0) (x : ZMod 5) : aff a b ha • x = a * x + b := rfl

lemma F20_repr (g : F20) : ∃ a b : ZMod 5, ∃ ha : a ≠ 0, g = aff a b ha := by
  obtain ⟨a, b, h⟩ := g.2
  have ha : a ≠ 0 := fun h0 => by
    have : (g : Equiv.Perm (ZMod 5)) 0 = (g : Equiv.Perm (ZMod 5)) 1 := by rw [h, h, h0]; ring
    exact zero_ne_one ((g : Equiv.Perm (ZMod 5)).injective this)
  exact ⟨a, b, ha, Subtype.ext (Equiv.ext h)⟩

lemma F20_two (a b c d : ZMod 5) (h : a ≠ b) (h' : c ≠ d) :
    ∃ g : F20, g • a = c ∧ g • b = d := by
  have h1 : a - b ≠ 0 := sub_ne_zero.2 h
  have h2 : c - d ≠ 0 := sub_ne_zero.2 h'
  refine ⟨aff ((c - d) / (a - b)) (c - (c - d) / (a - b) * a) (div_ne_zero h2 h1), ?_, ?_⟩
  · rw [aff_smul]; ring
  · rw [aff_smul]; field_simp; ring

lemma F20_card : Nat.card F20 = 20 := by
  have e : {a : ZMod 5 // a ≠ 0} × ZMod 5 ≃ F20 := by
    refine Equiv.ofBijective (fun p => aff p.1.1 p.2 p.1.2) ⟨?_, ?_⟩
    · intro p q h
      have h0 := congrArg (fun g : F20 => g • (0 : ZMod 5)) h
      have h1 := congrArg (fun g : F20 => g • (1 : ZMod 5)) h
      simp only [aff_smul, mul_zero, zero_add, mul_one] at h0 h1
      rw [h0] at h1
      exact Prod.ext (Subtype.ext (add_right_cancel h1)) h0
    · intro g
      obtain ⟨a, b, ha, rfl⟩ := F20_repr g
      exact ⟨(⟨a, ha⟩, b), rfl⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rfl

/-- The translations. -/
def T : Subgroup F20 where
  carrier := {g | ∀ x : ZMod 5, g • x = x + g • (0 : ZMod 5)}
  one_mem' := fun x => by simp
  mul_mem' := fun {g h} hg hh x => by
    rw [mul_smul, mul_smul, hh x, hg (x + _), hg (h • (0 : ZMod 5))]; ring
  inv_mem' := fun {g} hg x => by
    have key : ∀ y : ZMod 5, g⁻¹ • y = y - g • (0 : ZMod 5) := fun y => by
      rw [inv_smul_eq_iff, hg (y - _), sub_add_cancel]
    rw [key, key]; ring

instance : T.Normal := by
  refine ⟨fun t ht g x => ?_⟩
  obtain ⟨a, b, ha, rfl⟩ := F20_repr g
  have key : ∀ y : ZMod 5, (aff a b ha * t * (aff a b ha)⁻¹) • y = y + a * t • (0 : ZMod 5) := by
    intro y
    have hi : (aff a b ha)⁻¹ • y = a⁻¹ * (y - b) := by
      rw [inv_smul_eq_iff, aff_smul]; field_simp; ring
    rw [mul_smul, mul_smul, hi, ht, aff_smul]
    field_simp
    ring
  rw [key, key, zero_add]

lemma aff_T (b : ZMod 5) : aff 1 b one_ne_zero ∈ T := fun x => by
  rw [aff_smul, aff_smul]; ring

lemma T_ne_bot : T ≠ ⊥ := fun h => by
  have := aff_T 1
  rw [h, Subgroup.mem_bot] at this
  have := congrArg (fun g : F20 => g • (0 : ZMod 5)) this
  simp only [aff_smul, one_smul, mul_zero, zero_add] at this
  exact one_ne_zero this

lemma two0 : (2 : ZMod 5) ≠ 0 := by decide

lemma T_ne_top : T ≠ ⊤ := fun h => by
  have : aff 2 0 two0 ∈ T := h ▸ Subgroup.mem_top _
  have := this 1
  rw [aff_smul, aff_smul] at this
  revert this; decide

lemma F20_not_simple : ¬ IsSimpleGroup F20 := fun _ =>
  (Subgroup.Normal.eq_bot_or_eq_top T).elim T_ne_bot T_ne_top

lemma F20_not_perfect : commutator F20 ≠ ⊤ := by
  have h : commutator F20 ≤ T := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _ x
    obtain ⟨a, b, ha, rfl⟩ := F20_repr g
    obtain ⟨c, d, hc, rfl⟩ := F20_repr h
    have hi : ∀ (a b : ZMod 5) (ha : a ≠ 0) (y : ZMod 5),
        (aff a b ha)⁻¹ • y = a⁻¹ * (y - b) := fun a b ha y => by
      rw [inv_smul_eq_iff, aff_smul]; field_simp; ring
    simp only [commutatorElement_def, mul_smul, hi, aff_smul]
    field_simp
    ring
  intro e
  rw [e, top_le_iff] at h
  exact T_ne_top h

lemma F20_stab_comm : IsMulCommutative (stabilizer F20 (0 : ZMod 5)) := by
  refine ⟨⟨fun g h => Subtype.ext ?_⟩⟩
  obtain ⟨a, b, ha, e1⟩ := F20_repr g.1
  obtain ⟨c, d, hc, e2⟩ := F20_repr h.1
  have hb : b = 0 := by
    have := g.2; rw [mem_stabilizer_iff, e1, aff_smul, mul_zero, zero_add] at this; exact this
  have hd : d = 0 := by
    have := h.2; rw [mem_stabilizer_iff, e2, aff_smul, mul_zero, zero_add] at this; exact this
  change g.1 * h.1 = h.1 * g.1
  rw [e1, e2]
  refine Subtype.ext (Equiv.ext fun x => ?_)
  change a * (c * x + d) + b = c * (a * x + b) + d
  rw [hb, hd]; ring

lemma F20_closure : Subgroup.normalClosure (stabilizer F20 (0 : ZMod 5) : Set F20) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hs : ∀ s : F20, s • (0 : ZMod 5) = 0 →
      s ∈ Subgroup.normalClosure (stabilizer F20 (0 : ZMod 5) : Set F20) := fun s h =>
    Subgroup.le_normalClosure h
  have ht : ∀ b : ZMod 5, aff 1 b one_ne_zero ∈
      Subgroup.normalClosure (stabilizer F20 (0 : ZMod 5) : Set F20) := by
    intro b
    have h2 : aff 2 0 two0 ∈ Subgroup.normalClosure (stabilizer F20 (0 : ZMod 5) : Set F20) :=
      hs _ (by rw [aff_smul]; ring)
    have e : aff 1 b one_ne_zero = aff 2 0 two0 *
        (aff 1 b one_ne_zero * (aff 2 0 two0)⁻¹ * (aff 1 b one_ne_zero)⁻¹) := by
      have : aff 1 b one_ne_zero * aff 1 b one_ne_zero * aff 2 0 two0 =
          aff 2 0 two0 * aff 1 b one_ne_zero := by
        refine Subtype.ext (Equiv.ext fun x => ?_)
        change 1 * (1 * (2 * x + 0) + b) + b = 2 * (1 * x + b) + 0
        ring
      simp only [← mul_assoc]
      rw [← this]
      group
    have h3 := Subgroup.normalClosure_normal.conj_mem _ (inv_mem h2) (aff 1 b one_ne_zero)
    have h4 := mul_mem h2 h3
    rwa [← e] at h4
  have e : g = aff 1 (g • 0) one_ne_zero * ((aff 1 (g • 0) one_ne_zero)⁻¹ * g) := by group
  rw [e]
  refine mul_mem (ht _) (hs _ ?_)
  rw [mul_smul, inv_smul_eq_iff, aff_smul]
  ring

/-! ### `A₄` on four points -/

abbrev A4 := alternatingGroup (Fin 4)

lemma A4_two (a b c d : Fin 4) (h : a ≠ b) (h' : c ≠ d) : ∃ g : A4, g • a = c ∧ g • b = d := by
  revert a b c d; decide +kernel

lemma A4_stab_comm : IsMulCommutative (stabilizer A4 (0 : Fin 4)) := by
  refine ⟨⟨fun g h => Subtype.ext ?_⟩⟩
  have key : ∀ g h : A4, g • (0 : Fin 4) = 0 → h • (0 : Fin 4) = 0 → g * h = h * g := by
    decide +kernel
  exact key g.1 h.1 g.2 h.2

lemma A4_closure : Subgroup.normalClosure (stabilizer A4 (0 : Fin 4) : Set A4) = ⊤ := by
  have : IsPretransitive A4 (Fin 4) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ a b : Fin 4, ∃ g : A4, g • a = b := by decide +kernel
    exact key a b
  refine closure_stab_top _ (fun g => ?_)
  have key : ∀ g : A4, ∃ a b : A4, (∃ i : Fin 4, a • i = i) ∧ (∃ j : Fin 4, b • j = j) ∧
      g = a * b := by decide +kernel
  exact key g

/-- The elements of `A₄` of order at most two. -/
def V : Subgroup A4 where
  carrier := {g | g * g = 1}
  one_mem' := mul_one 1
  mul_mem' := fun {a b} ha hb => by
    have key : ∀ a b : A4, a * a = 1 → b * b = 1 → (a * b) * (a * b) = 1 := by decide +kernel
    exact key a b ha hb
  inv_mem' := fun {a} ha => by
    show a⁻¹ * a⁻¹ = 1
    rw [← _root_.mul_inv_rev, show a * a = 1 from ha, inv_one]

instance : V.Normal := by
  refine ⟨fun n hn g => ?_⟩
  change (g * n * g⁻¹) * (g * n * g⁻¹) = 1
  have e : (g * n * g⁻¹) * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
  rw [e, show n * n = 1 from hn, mul_one, mul_inv_cancel]

lemma A4_not_simple : ¬ IsSimpleGroup A4 := fun _ => by
  rcases Subgroup.Normal.eq_bot_or_eq_top V with h | h
  · have key : ∃ g : A4, g * g = 1 ∧ g ≠ 1 := by decide +kernel
    obtain ⟨g, hg, hg1⟩ := key
    have : g ∈ V := hg
    rw [h, Subgroup.mem_bot] at this
    exact hg1 this
  · have key : ∃ g : A4, g * g ≠ 1 := by decide +kernel
    obtain ⟨g, hg⟩ := key
    exact hg (show g ∈ V from h ▸ Subgroup.mem_top _)

/-! ### `S₄` on the three splittings into two pairs -/

/-- A splitting of four points into two pairs, as the involution that swaps the members of each
pair. -/
abbrev Pairing := {s : Equiv.Perm (Fin 4) // s * s = 1 ∧ ∀ x, s x ≠ x}

instance : MulAction (Equiv.Perm (Fin 4)) Pairing where
  smul g s := ⟨g * s.1 * g⁻¹, by
    refine ⟨?_, fun x h => s.2.2 (g⁻¹ x) ?_⟩
    · have e : g * s.1 * g⁻¹ * (g * s.1 * g⁻¹) = g * (s.1 * s.1) * g⁻¹ := by group
      rw [e, s.2.1, mul_one, mul_inv_cancel]
    · have := congrArg (g⁻¹ : Equiv.Perm (Fin 4)) h
      simpa [Equiv.Perm.mul_apply] using this⟩
  one_smul s := Subtype.ext (by
    change 1 * s.1 * 1⁻¹ = s.1
    rw [one_mul, inv_one, mul_one])
  mul_smul g h s := Subtype.ext (by
    change (g * h) * s.1 * (g * h)⁻¹ = g * (h * s.1 * h⁻¹) * g⁻¹
    group)

lemma S4_pairs :
    Nat.card Pairing = 3 ∧ ¬ FaithfulSMul (Equiv.Perm (Fin 4)) Pairing ∧
    Function.Surjective (toPermHom (Equiv.Perm (Fin 4)) Pairing) := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · have key : ∀ s : Pairing,
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) • s = (1 : Equiv.Perm (Fin 4)) • s := by
      decide +kernel
    have ne : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 ≠ 1 := by decide
    exact ne (h.eq_of_smul_eq_smul key)
  · have key : ∀ p : Equiv.Perm Pairing, ∃ g : Equiv.Perm (Fin 4), ∀ s, g • s = p s := by
      decide +kernel
    intro p
    obtain ⟨g, hg⟩ := key p
    exact ⟨g, Equiv.ext hg⟩

/-! ### `SL₂(𝔽₃)` on the four points of the projective line -/

abbrev SL3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- Representatives of the four points. -/
def v : Fin 4 → (Fin 2 → ZMod 3) := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

def idx (w : Fin 2 → ZMod 3) : Fin 4 :=
  if w 1 = 0 then 0 else if w 0 = 0 then 1 else if w 0 = w 1 then 2 else 3

def act (g : SL3) (i : Fin 4) : Fin 4 := idx ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i)

def negI : SL3 := ⟨!![-1, 0; 0, -1], by simp [det_fin_two]⟩

lemma act_one (i : Fin 4) : act 1 i = i := by revert i; decide +kernel

lemma act_mul (g h : SL3) (i : Fin 4) : act (g * h) i = act g (act h i) := by
  revert g h i; decide +kernel

def φ0 : SL3 →* Equiv.Perm (Fin 4) where
  toFun g := ⟨act g, act g⁻¹, fun i => by rw [← act_mul, inv_mul_cancel, act_one],
    fun i => by rw [← act_mul, mul_inv_cancel, act_one]⟩
  map_one' := Equiv.ext act_one
  map_mul' g h := Equiv.ext (act_mul g h)

lemma φ0_even (g : SL3) : φ0 g ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  revert g; decide +kernel

def φ : SL3 →* A4 := φ0.codRestrict _ φ0_even

lemma φ_surj : Function.Surjective φ := by
  have key : ∀ s : A4, ∃ g : SL3, ∀ i : Fin 4, act g i = (s : Equiv.Perm (Fin 4)) i := by
    decide +kernel
  intro s
  obtain ⟨g, hg⟩ := key s
  exact ⟨g, Subtype.ext (Equiv.ext hg)⟩

lemma φ_ker (g : SL3) : φ g = 1 ↔ g = 1 ∨ g = negI := by
  have key : ∀ g : SL3, (∀ i : Fin 4, act g i = i) ↔ g = 1 ∨ g = negI := by decide +kernel
  rw [← key]
  constructor
  · intro h i
    exact congrArg (fun s : A4 => (s : Equiv.Perm (Fin 4)) i) h
  · intro h
    exact Subtype.ext (Equiv.ext h)

lemma v_ne (i : Fin 4) : v i ≠ 0 := by revert i; decide

lemma P1 : ∃ e : Fin 4 ≃ Projectivization (ZMod 3) (Fin 2 → ZMod 3),
    ∀ (g : SL3) (i : Fin 4),
      ∃ h : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i ≠ 0,
        Projectivization.mk (ZMod 3) ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i) h =
          e (act g i) := by
  let f : Fin 4 → Projectivization (ZMod 3) (Fin 2 → ZMod 3) :=
    fun i => Projectivization.mk _ (v i) (v_ne i)
  have inj : Function.Injective f := by
    intro i j h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ (v_ne i) (v_ne j)).1 h
    have key : ∀ (i j : Fin 4) (a : ZMod 3), a • v j = v i → i = j := by decide
    exact key i j a ha
  have surj : Function.Surjective f := by
    intro p
    induction p using Projectivization.ind with
    | _ w hw =>
      have key : ∀ w : Fin 2 → ZMod 3, w ≠ 0 → ∃ (i : Fin 4) (a : ZMod 3), a • v i = w := by
        decide
      obtain ⟨i, a, ha⟩ := key w hw
      exact ⟨i, ((Projectivization.mk_eq_mk_iff' _ _ _ hw (v_ne i)).2 ⟨a, ha⟩).symm⟩
  refine ⟨Equiv.ofBijective f ⟨inj, surj⟩, fun g i => ?_⟩
  have key : ∀ (g : SL3) (i : Fin 4), (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i ≠ 0 ∧
      ∃ a : ZMod 3, a • v (act g i) = (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i := by
    decide +kernel
  obtain ⟨h, a, ha⟩ := key g i
  exact ⟨h, (Projectivization.mk_eq_mk_iff' _ _ _ h (v_ne _)).2 ⟨a, ha⟩⟩

/-- grp.linear.false-iwasawa-without-perfect.witness -/
theorem iwasawaWithoutPerfect :
    -- `S₃` on three points, `A = ⟨(1 2)⟩`
    (A = stabilizer S3 (2 : Fin 3) ∧ FaithfulSMul S3 (Fin 3) ∧
      (∀ a b c d : Fin 3, a ≠ b → c ≠ d → ∃ g : S3, g a = c ∧ g b = d) ∧
      IsPreprimitive S3 (Fin 3) ∧ IsMulCommutative A ∧ (A.subgroupOf A).Normal ∧
      (∀ g : S3, ∃ i j : Fin 3, i ≠ j ∧
        A.map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (Equiv.swap i j)) ∧
      (∀ i j : Fin 3, i ≠ j → ∃ g : S3,
        A.map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (Equiv.swap i j)) ∧
      Subgroup.normalClosure (A : Set S3) = ⊤ ∧
      (alternatingGroup (Fin 3)).Normal ∧ Nat.card (alternatingGroup (Fin 3)) = 3 ∧
      ¬ IsSimpleGroup S3) ∧
    -- the step that fails
    ((∀ g : S3, ∃ n ∈ alternatingGroup (Fin 3), ∃ a ∈ A, g = n * a) ∧
      Nonempty (S3 ⧸ alternatingGroup (Fin 3) ≃*
        A ⧸ (alternatingGroup (Fin 3)).subgroupOf A) ∧
      (∀ x y : S3 ⧸ alternatingGroup (Fin 3), x * y = y * x) ∧
      commutator S3 = alternatingGroup (Fin 3) ∧ commutator S3 ≠ ⊤ ∧
      commutator S3 ≤ alternatingGroup (Fin 3) ∧ alternatingGroup (Fin 3) ≠ ⊤) ∧
    -- `F₂₀` on five points
    (Nat.card F20 = 20 ∧ FaithfulSMul F20 (ZMod 5) ∧ IsPreprimitive F20 (ZMod 5) ∧
      IsMulCommutative (stabilizer F20 (0 : ZMod 5)) ∧
      Subgroup.normalClosure (stabilizer F20 (0 : ZMod 5) : Set F20) = ⊤ ∧
      commutator F20 ≠ ⊤ ∧ ¬ IsSimpleGroup F20) ∧
    -- `S₄` on three points and its quotient by the kernel
    (Nat.card Pairing = 3 ∧ ¬ FaithfulSMul (Equiv.Perm (Fin 4)) Pairing ∧
      Function.Surjective (toPermHom (Equiv.Perm (Fin 4)) Pairing)) ∧
    -- `SL₂(𝔽₃)` on the projective line
    ((negI ≠ 1 ∧ ∀ i : Fin 4,
        ∃ h : (negI : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i ≠ 0,
          Projectivization.mk (ZMod 3) ((negI : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i) h =
            Projectivization.mk (ZMod 3) (v i) (v_ne i)) ∧
      (∃ e : Fin 4 ≃ Projectivization (ZMod 3) (Fin 2 → ZMod 3), ∀ (g : SL3) (i : Fin 4),
        ∃ h : (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i ≠ 0,
          Projectivization.mk (ZMod 3) ((g : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i) h =
            e ((φ g : Equiv.Perm (Fin 4)) i)) ∧
      Function.Surjective φ ∧ (∀ g : SL3, φ g = 1 ↔ g = 1 ∨ g = negI)) ∧
    -- `A₄` on four points
    (FaithfulSMul A4 (Fin 4) ∧ IsPreprimitive A4 (Fin 4) ∧
      IsMulCommutative (stabilizer A4 (0 : Fin 4)) ∧
      Subgroup.normalClosure (stabilizer A4 (0 : Fin 4) : Set A4) = ⊤ ∧
      ¬ IsSimpleGroup A4) ∧
    -- the claim is false
    (¬ ∀ (G X : Type) [Group G] [MulAction G X] [Nontrivial X],
      FaithfulSMul G X → IsPreprimitive G X → ∀ x : X, ∀ B : Subgroup G,
      B ≤ stabilizer G x → (B.subgroupOf (stabilizer G x)).Normal → IsMulCommutative B →
      Subgroup.normalClosure (B : Set G) = ⊤ → IsSimpleGroup G) := by
  have conj : ∀ g : S3, A.map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers (Equiv.swap (g 0) (g 1)) := by
    intro g
    rw [A, MonoidHom.map_zpowers]
    congr 1
    have key : ∀ g : S3, g * Equiv.swap 0 1 * g⁻¹ = Equiv.swap (g 0) (g 1) := by decide
    exact key g
  have hA : (A.subgroupOf A).Normal := by rw [Subgroup.subgroupOf_self]; infer_instance
  refine ⟨⟨A_stab, inferInstance, S3_two, S3_prim, A_comm, hA, fun g => ?_, fun i j h => ?_,
      A_closure, inferInstance, A3_card, S3_not_simple⟩,
    ⟨S3_product, S3_quot, fun x y => ?_, S3_commutator, S3_commutator ▸ A3_ne_top,
      S3_commutator.le, A3_ne_top⟩,
    ⟨F20_card, inferInstance, two_prim F20_two, F20_stab_comm, F20_closure, F20_not_perfect,
      F20_not_simple⟩,
    S4_pairs, ⟨?_, ?_, φ_surj, φ_ker⟩,
    ⟨inferInstance, two_prim A4_two, A4_stab_comm, A4_closure, A4_not_simple⟩, fun H => ?_⟩
  · exact ⟨g 0, g 1, g.injective.ne (by decide), conj g⟩
  · have key : ∀ i j : Fin 3, i ≠ j → ∃ g : S3, g 0 = i ∧ g 1 = j := by decide
    obtain ⟨g, h0, h1⟩ := key i j h
    exact ⟨g, by rw [conj, h0, h1]⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (alternatingGroup (Fin 3)) x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (alternatingGroup (Fin 3)) y
    have : ⁅a, b⁆ ∈ alternatingGroup (Fin 3) := by
      rw [← S3_commutator]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 this
  · have key : (∀ i, act negI i = i) ∧ negI ≠ 1 := by decide +kernel
    refine ⟨key.2, fun i => ?_⟩
    have k : ∀ i, (negI : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i ≠ 0 ∧
        ∃ a : ZMod 3, a • v i = (negI : Matrix (Fin 2) (Fin 2) (ZMod 3)) *ᵥ v i := by
      decide +kernel
    obtain ⟨h, a, ha⟩ := k i
    exact ⟨h, (Projectivization.mk_eq_mk_iff' _ _ _ h (v_ne i)).2 ⟨a, ha⟩⟩
  · exact P1
  · have : Subgroup.normalClosure (A : Set S3) = ⊤ := A_closure
    exact S3_not_simple (H S3 (Fin 3) inferInstance S3_prim 2 A A_stab.le
      (by rw [← A_stab]; exact hA) A_comm this)

end Arche.Lessons.Sol.L4.B21
