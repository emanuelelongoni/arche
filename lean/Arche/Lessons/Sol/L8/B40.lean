import Mathlib

/-!
Certificates for witnesses of false claims of the technique cluster.
-/

namespace Arche.Lessons.Sol.L8.B40

open Subgroup

/-! ### Common helpers -/

/-- A group of prime-power order `p ^ n` with `n ≤ 2` is commutative. -/
lemma comm_of_card_sq {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card G = p ^ 2) (a b : G) : a * b = b * a :=
  (IsPGroup.commGroupOfCardEqPrimeSq h).mul_comm a b

lemma comm_of_card_prime {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card G = p) (a b : G) : a * b = b * a := by
  haveI := isCyclic_of_prime_card h
  letI := IsCyclic.commGroup (α := G)
  exact mul_comm a b

lemma comm_of_card_lt_six {G : Type*} [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 := by omega
  rcases this with h1 | h1 | h1 | h1 | h1
  · haveI := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact comm_of_card_prime h1 a b
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact comm_of_card_prime h1 a b
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact comm_of_card_sq (p := 2) (by simpa using h1) a b
  · haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact comm_of_card_prime h1 a b

/-- The subgroups with a property, counted through their underlying finsets. -/
lemma ncard_subgroups {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (P : Subgroup G → Prop) (S : Finset (Finset G))
    (h1 : ∀ K : Subgroup G, P K → ∃ s ∈ S, (s : Set G) = K)
    (h2 : ∀ s ∈ S, ∃ K : Subgroup G, P K ∧ (s : Set G) = K) :
    {K : Subgroup G | P K}.ncard = S.card := by
  have : (fun K : Subgroup G => (K : Set G)) '' {K | P K}
      = (fun s : Finset G => (s : Set G)) '' (S : Set (Finset G)) := by
    ext t
    constructor
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨s, hs, e⟩ := h1 K hK
      exact ⟨s, hs, e⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨K, hK, e⟩ := h2 s hs
      exact ⟨K, hK, e.symm⟩
  have h3 := congrArg Set.ncard this
  rw [Set.ncard_image_of_injective _ SetLike.coe_injective,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset] at h3
  exact h3

/-- Each subgroup of prime order `p` holds `p - 1` elements of order `p`. -/
lemma count_order_p {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    {K : Subgroup G | Nat.card K = p}.ncard * (p - 1) = {x : G | orderOf x = p}.ncard := by
  classical
  have hp : p.Prime := Fact.out
  cases nonempty_fintype G
  let S : Finset (Subgroup G) := (Set.toFinite {K : Subgroup G | Nat.card K = p}).toFinset
  let E : Finset G := (Set.toFinite {x : G | orderOf x = p}).toFinset
  have hmap : ∀ x ∈ E, zpowers x ∈ S := by
    intro x hx
    simp only [E, S, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hx ⊢
    rw [Nat.card_zpowers, hx]
  have hfib : ∀ K ∈ S, (E.filter fun x => zpowers x = K).card = p - 1 := by
    intro K hK
    simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hK
    have : (E.filter fun x => zpowers x = K) = (Set.toFinite (K : Set G)).toFinset.erase 1 := by
      ext x
      simp only [E, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
        Finset.mem_erase, SetLike.mem_coe]
      constructor
      · rintro ⟨hx, rfl⟩
        refine ⟨?_, mem_zpowers x⟩
        rintro rfl
        rw [orderOf_one] at hx
        exact hp.one_lt.ne hx
      · rintro ⟨hx1, hx⟩
        have hdvd : orderOf x ∣ p := by
          have := orderOf_dvd_natCard (⟨x, hx⟩ : K)
          rwa [Subgroup.orderOf_mk, hK] at this
        have hox : orderOf x = p := by
          rcases (Nat.dvd_prime hp).1 hdvd with h | h
          · exact absurd (orderOf_eq_one_iff.1 h) hx1
          · exact h
        refine ⟨hox, ?_⟩
        apply Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hx)
        rw [Nat.card_zpowers, hox, hK]
    rw [this, Finset.card_erase_of_mem (by simp)]
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite (K : Set G)), ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) hK
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  change S.card * (p - 1) = E.card
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul]

/-! ### Many agreeing invariants -/

section Invariants

abbrev D4 := DihedralGroup 4
abbrev Q8 := QuaternionGroup 2

/-- The sizes of the conjugacy classes, with multiplicity. -/
noncomputable def classSizes (G : Type*) [Group G] [Finite G] : Multiset ℕ :=
  letI := Fintype.ofFinite (ConjClasses G)
  (Finset.univ : Finset (ConjClasses G)).val.map fun c => Nat.card c.carrier

/-- The number of normal subgroups of order `n`. -/
noncomputable def normalCount (G : Type*) [Group G] (n : ℕ) : ℕ :=
  {K : Subgroup G | K.Normal ∧ Nat.card K = n}.ncard

def IsSub {G : Type*} [Group G] (s : Finset G) : Prop :=
  1 ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, a⁻¹ ∈ s

instance {G : Type*} [Group G] [DecidableEq G] (s : Finset G) : Decidable (IsSub s) := by
  unfold IsSub; infer_instance

def IsNor {G : Type*} [Group G] [Fintype G] (s : Finset G) : Prop :=
  ∀ a ∈ s, ∀ g : G, g * a * g⁻¹ ∈ s

instance {G : Type*} [Group G] [Fintype G] [DecidableEq G] (s : Finset G) :
    Decidable (IsNor s) := by unfold IsNor; infer_instance

def toSub {G : Type*} [Group G] (s : Finset G) (h : IsSub s) : Subgroup G where
  carrier := s
  one_mem' := h.1
  mul_mem' ha hb := h.2.1 _ ha _ hb
  inv_mem' ha := h.2.2 _ ha

lemma card_toSub {G : Type*} [Group G] (s : Finset G) (h : IsSub s) :
    Nat.card (toSub s h) = s.card := by
  change Nat.card (s : Set G) = _
  simp

lemma ncard_sub {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ) :
    {K : Subgroup G | Nat.card K = n}.ncard =
      ((Finset.univ : Finset G).powerset.filter fun s => IsSub s ∧ s.card = n).card := by
  classical
  apply ncard_subgroups
  · intro K hK
    refine ⟨(K : Set G).toFinset, ?_, by simp⟩
    have h : IsSub (K : Set G).toFinset := by
      refine ⟨by simp, fun a ha b hb => ?_, fun a ha => ?_⟩
      · simp only [Set.mem_toFinset, SetLike.mem_coe] at *; exact mul_mem ha hb
      · simp only [Set.mem_toFinset, SetLike.mem_coe] at *; exact inv_mem ha
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨h, ?_⟩
    rw [← hK, Set.toFinset_card, Nat.card_eq_fintype_card]
    rfl
  · intro s hs
    simp only [Finset.mem_filter] at hs
    exact ⟨toSub s hs.2.1, by rw [card_toSub]; exact hs.2.2, rfl⟩

lemma normalCount_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ) :
    normalCount G n =
      (((Finset.univ : Finset G).powerset.filter fun s => IsSub s ∧ IsNor s).val.map
        Finset.card).count n := by
  classical
  have : normalCount G n = (((Finset.univ : Finset G).powerset.filter
      fun s => IsSub s ∧ IsNor s).filter fun s => n = s.card).card := by
    apply ncard_subgroups
    · rintro K ⟨hn, hK⟩
      refine ⟨(K : Set G).toFinset, ?_, by simp⟩
      have h : IsSub (K : Set G).toFinset := by
        refine ⟨by simp, fun a ha b hb => ?_, fun a ha => ?_⟩
        · simp only [Set.mem_toFinset, SetLike.mem_coe] at *; exact mul_mem ha hb
        · simp only [Set.mem_toFinset, SetLike.mem_coe] at *; exact inv_mem ha
      have h' : IsNor (K : Set G).toFinset := by
        intro a ha g
        simp only [Set.mem_toFinset, SetLike.mem_coe] at *
        exact hn.conj_mem a ha g
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨⟨h, h'⟩, ?_⟩
      rw [← hK, Set.toFinset_card, Nat.card_eq_fintype_card]
      rfl
    · intro s hs
      simp only [Finset.mem_filter] at hs
      refine ⟨toSub s hs.1.2.1, ⟨⟨fun a ha g => hs.1.2.2 a ha g⟩, ?_⟩, rfl⟩
      rw [card_toSub]; exact hs.2.symm
  rw [this, Multiset.count_map]
  rfl

lemma classSizes_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [DecidableRel (IsConj : G → G → Prop)] :
    classSizes G = (Finset.univ : Finset (ConjClasses G)).val.map
      fun c => (Finset.univ.filter fun g => ConjClasses.mk g = c).card := by
  classical
  unfold classSizes
  have : (Fintype.ofFinite (ConjClasses G)) = (inferInstance : Fintype (ConjClasses G)) :=
    Subsingleton.elim _ _
  rw [this]
  refine Multiset.map_congr rfl fun c _ => ?_
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun g => ConjClasses.mem_carrier_iff_mk_eq)

lemma invol_count {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {x : G // x ≠ 1 ∧ x * x = 1} = Nat.card {x : H // x ≠ 1 ∧ x * x = 1} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change _ ↔ e x ≠ 1 ∧ e x * e x = 1
    rw [← map_mul, Ne, Ne, e.map_eq_one_iff, e.map_eq_one_iff])

lemma klein {Q : Type*} [Group Q] (h4 : Nat.card Q = 4) (h2 : ∀ x : Q, x * x = 1) :
    Nonempty (Q ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  haveI : IsKleinFour Q := by
    refine ⟨h4, ?_⟩
    haveI : Finite Q := Nat.finite_of_card_ne_zero (by omega)
    haveI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
    intro g hg
    exact orderOf_eq_prime (by rw [pow_two]; exact h2 g) hg
  haveI : IsKleinFour (Multiplicative (ZMod 2 × ZMod 2)) := by
    refine ⟨by simp, ?_⟩
    rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
    intro g hg
    refine orderOf_eq_prime ?_ hg
    revert g; decide
  exact IsKleinFour.nonempty_mulEquiv

lemma struct8 {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (h8 : Fintype.card G = 8)
    (hz : (Finset.univ.filter fun z : G => ∀ g, g * z = z * g).card = 2)
    (hcc : ∀ a b g : G, g * (a * b * a⁻¹ * b⁻¹) = (a * b * a⁻¹ * b⁻¹) * g)
    (hzc : ∀ z : G, (∀ g, g * z = z * g) → ∃ a b : G, a * b * a⁻¹ * b⁻¹ = z)
    (hsq : ∀ x g : G, g * (x * x) = (x * x) * g) :
    Nat.card (center G) = 2 ∧ center G = commutator G ∧
      Nonempty (G ⧸ center G ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      Nonempty (Group.Abelianization G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have hc : Nat.card (center G) = 2 := by
    rw [← hz, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => mem_center_iff)
  have heq : center G = commutator G := by
    apply le_antisymm
    · intro z hz'
      obtain ⟨a, b, h⟩ := hzc z (mem_center_iff.1 hz')
      rw [commutator_def, ← h, ← commutatorElement_def]
      exact commutator_mem_commutator (mem_top a) (mem_top b)
    · rw [commutator_def, commutator_le]
      intro a _ b _
      rw [mem_center_iff, commutatorElement_def]
      exact hcc a b
  have hq : Nat.card (G ⧸ center G) = 4 := by
    have := card_eq_card_quotient_mul_card_subgroup (center G)
    rw [hc, Nat.card_eq_fintype_card, h8] at this
    omega
  have hk : Nonempty (G ⧸ center G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
    apply klein hq
    intro x
    induction x using QuotientGroup.induction_on with
    | H x =>
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, mem_center_iff]
      exact hsq x
  refine ⟨hc, heq, hk, ?_⟩
  obtain ⟨e⟩ := hk
  exact ⟨(QuotientGroup.quotientMulEquivOfEq heq.symm).trans e⟩

/-- Below order six everything is commutative, and a non-commutative group of order six is `S₃`. -/
lemma order_six {G : Type*} [Group G] [Finite G] (h : Nat.card G = 6)
    (hn : ¬ ∀ a b : G, a * b = b * a) : Nonempty (DihedralGroup 3 ≃* G) := by
  classical
  cases nonempty_fintype G
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h]; norm_num)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h]; norm_num)
  have hA : (zpowers a).index = 2 := by
    have := (zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, h] at this
    omega
  have hbA : b ∉ zpowers a := by
    intro hm
    have := orderOf_dvd_natCard (⟨b, hm⟩ : zpowers a)
    rw [Subgroup.orderOf_mk, hb, Nat.card_zpowers, ha] at this
    omega
  have ha3 : a ^ 3 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hb2 : b * b = 1 := by rw [← pow_two, ← hb]; exact pow_orderOf_eq_one b
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  haveI := normal_of_index_eq_two hA
  have hgen : Subgroup.closure {a, b} = ⊤ := by
    have h1 : zpowers a ≤ Subgroup.closure {a, b} := zpowers_le.2 (Subgroup.subset_closure (by simp))
    have h2 : zpowers a < Subgroup.closure {a, b} :=
      lt_of_le_of_ne h1 fun e => hbA (e ▸ Subgroup.subset_closure (by simp))
    have h3 := index_strictAnti h2
    rw [hA] at h3
    have h4 := (Subgroup.closure {a, b}).index_ne_zero_of_finite
    exact index_eq_one.1 (by omega)
  have hconj : b * a * b⁻¹ = a⁻¹ := by
    have hm : b * a * b⁻¹ ∈ zpowers a := (normal_of_index_eq_two hA).conj_mem a (mem_zpowers a) b
    rw [mem_zpowers_iff_mem_range_orderOf, ha] at hm
    simp only [Finset.mem_image, Finset.mem_range] at hm
    obtain ⟨k, hk, e⟩ := hm
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [pow_zero] at e
      have : a = 1 := by
        have := congrArg (fun t => b⁻¹ * t * b) e.symm
        simpa [mul_assoc] using this
      rw [this, orderOf_one] at ha; omega
    · rw [pow_one] at e
      exfalso
      apply hn
      have hab : Commute a b := by
        have := congrArg (· * b) e
        simpa [mul_assoc, Commute, SemiconjBy] using this
      have : ({a, b} : Set G).Pairwise Commute := by
        rintro x (rfl | rfl) y (rfl | rfl) _
        exacts [Commute.refl _, hab, hab.symm, Commute.refl _]
      haveI := isMulCommutative_closure this
      intro x y
      have hx : x ∈ Subgroup.closure {a, b} := hgen ▸ mem_top x
      have hy : y ∈ Subgroup.closure {a, b} := hgen ▸ mem_top y
      exact congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : Subgroup.closure {a, b}) ⟨y, hy⟩)
    · rw [← e, eq_comm, inv_eq_iff_mul_eq_one, ← pow_succ']
      exact ha3
  -- the homomorphism from `D₃`
  have hbab : ∀ n : ℕ, b * a ^ n = (a ^ n)⁻¹ * b := by
    intro n
    have h1 : b * a ^ n * b⁻¹ = (a ^ n)⁻¹ := by rw [← conj_pow, hconj, inv_pow]
    rw [← h1, inv_mul_cancel_right]
  have hpow : ∀ i j : ZMod 3, a ^ (i + j).val = a ^ i.val * a ^ j.val := by
    intro i j
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← pow_mod_orderOf, ha]
  have hsub : ∀ i j : ZMod 3, a ^ (j - i).val = (a ^ i.val)⁻¹ * a ^ j.val := by
    intro i j
    rw [eq_inv_mul_iff_mul_eq, ← hpow, add_sub_cancel]
  let f : DihedralGroup 3 → G := fun x => match x with
    | .r i => a ^ i.val
    | .sr i => b * a ^ i.val
  have hf : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · exact hpow i j
    · change b * a ^ (j - i).val = a ^ i.val * (b * a ^ j.val)
      rw [hsub, ← mul_assoc (a ^ i.val), ← mul_assoc b]
      congr 1
      have := congrArg (fun t => a ^ i.val * t * (a ^ i.val)⁻¹) (hbab i.val)
      simp [mul_assoc] at this
      exact this.symm
    · change b * a ^ (i + j).val = b * a ^ i.val * a ^ j.val
      rw [hpow, mul_assoc]
    · change a ^ (j - i).val = b * a ^ i.val * (b * a ^ j.val)
      rw [hsub, hbab, mul_assoc, ← mul_assoc b b, hb2, one_mul]
  let F : DihedralGroup 3 →* G := MonoidHom.mk' f hf
  have hsurj : Function.Surjective F := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, closure_le]
    rintro x (rfl | rfl)
    · refine ⟨.r 1, ?_⟩
      change x ^ (1 : ZMod 3).val = x
      rw [ZMod.val_one, pow_one]
    · refine ⟨.sr 0, ?_⟩
      change x * a ^ (0 : ZMod 3).val = x
      rw [ZMod.val_zero, pow_zero, mul_one]
  have hbij : Function.Bijective F := by
    rw [Nat.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by rw [h, DihedralGroup.nat_card]⟩
  exact ⟨MulEquiv.ofBijective F hbij⟩

universe u in
lemma small_iso (G H : Type u) [Group G] [Group H] [Finite G] [Finite H]
    (hGH : Nat.card G = Nat.card H) (h8 : Nat.card G < 8)
    (e : Group.Abelianization G ≃* Group.Abelianization H) : Nonempty (G ≃* H) := by
  have key : ∀ (K : Type u) [Group K] [Finite K], Nat.card (Group.Abelianization K) = Nat.card K →
      commutator K = ⊥ := by
    intro K _ _ hK
    have := card_eq_card_quotient_mul_card_subgroup (commutator K)
    have h2 : Nat.card (K ⧸ commutator K) = Nat.card K := hK
    rw [h2] at this
    have h3 : 0 < Nat.card K := Nat.card_pos
    exact card_eq_one.1 (Nat.eq_of_mul_eq_mul_left h3 (by rw [mul_one]; exact this.symm))
  have ofbot : ∀ (K : Type u) [Group K], commutator K = ⊥ → Nonempty (Group.Abelianization K ≃* K) := by
    intro K _ hK
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hK).trans QuotientGroup.quotientBot⟩
  have ofcomm : ∀ (K : Type u) [Group K], (∀ a b : K, a * b = b * a) → commutator K = ⊥ := by
    intro K _ hK
    rw [commutator_def, eq_bot_iff, commutator_le]
    intro a _ b _
    rw [mem_bot, commutatorElement_def, hK a b, mul_inv_cancel_right, mul_inv_cancel]
  have six : ∀ (K : Type u) [Group K] [Finite K], Nat.card K < 8 → (¬ ∀ a b : K, a * b = b * a) →
      Nat.card K = 6 := by
    intro K _ _ hK hn
    have h1 : ¬ Nat.card K < 6 := fun h => hn (comm_of_card_lt_six h)
    have h2 : Nat.card K ≠ 7 := fun h => by
      haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      exact hn (comm_of_card_prime h)
    omega
  have finish : ∀ (K L : Type u) [Group K] [Group L], commutator K = ⊥ → commutator L = ⊥ →
      (Group.Abelianization K ≃* Group.Abelianization L) → Nonempty (K ≃* L) := by
    intro K L _ _ hK hL f
    obtain ⟨eK⟩ := ofbot K hK
    obtain ⟨eL⟩ := ofbot L hL
    exact ⟨eK.symm.trans (f.trans eL)⟩
  have hab : Nat.card (Group.Abelianization G) = Nat.card (Group.Abelianization H) := Nat.card_congr e.toEquiv
  by_cases hG : ∀ a b : G, a * b = b * a
  · have h1 := ofcomm G hG
    obtain ⟨eG⟩ := ofbot G h1
    have h2 : commutator H = ⊥ := key H (by rw [← hab, Nat.card_congr eG.toEquiv, hGH])
    exact finish G H h1 h2 e
  · by_cases hH : ∀ a b : H, a * b = b * a
    · have h1 := ofcomm H hH
      obtain ⟨eH⟩ := ofbot H h1
      have h2 : commutator G = ⊥ := key G (by rw [hab, Nat.card_congr eH.toEquiv, hGH])
      exact finish G H h2 h1 e
    · obtain ⟨eG⟩ := order_six (six G h8 hG) hG
      obtain ⟨eH⟩ := order_six (six H (hGH ▸ h8) hH) hH
      exact ⟨eG.symm.trans eH⟩

/-- tech.distinguish-by-an-invariant.false-many-agreeing-invariants.witness -/
theorem many_agreeing_invariants :
    (Nat.card D4 = 8 ∧ Nat.card Q8 = 8) ∧
    (Nat.card (center D4) = 2 ∧ center D4 = commutator D4 ∧
      Nonempty (D4 ⧸ center D4 ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      Nonempty (Group.Abelianization D4 ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    (Nat.card (center Q8) = 2 ∧ center Q8 = commutator Q8 ∧
      Nonempty (Q8 ⧸ center Q8 ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      Nonempty (Group.Abelianization Q8 ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
    (classSizes D4 = {1, 1, 2, 2, 2} ∧ classSizes Q8 = {1, 1, 2, 2, 2}) ∧
    ({K : Subgroup D4 | Nat.card K = 4}.ncard = 3 ∧ (∀ K : Subgroup D4, Nat.card K = 4 → K.Normal) ∧
      {K : Subgroup Q8 | Nat.card K = 4}.ncard = 3 ∧
      (∀ K : Subgroup Q8, Nat.card K = 4 → K.Normal)) ∧
    (normalCount D4 2 = 1 ∧ normalCount Q8 2 = 1 ∧ ∀ n, normalCount D4 n = normalCount Q8 n) ∧
    (Nat.card {x : D4 // x ≠ 1 ∧ x * x = 1} = 5 ∧ Nat.card {x : Q8 // x ≠ 1 ∧ x * x = 1} = 1) ∧
    IsEmpty (D4 ≃* Q8) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card G = Nat.card H →
      Nat.card G < 8 → Nonempty (Group.Abelianization G ≃* Group.Abelianization H) → Nonempty (G ≃* H)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card G = Nat.card H →
      Nonempty (center G ≃* center H) → Nonempty (G ⧸ center G ≃* H ⧸ center H) →
      Nonempty (Group.Abelianization G ≃* Group.Abelianization H) → classSizes G = classSizes H →
      (∀ n, normalCount G n = normalCount H n) → Nonempty (G ≃* H)) := by
  have c1 : Nat.card D4 = 8 := by rw [DihedralGroup.nat_card]
  have c2 : Nat.card Q8 = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have s1 := struct8 (G := D4) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := struct8 (G := Q8) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cs1 : classSizes D4 = {1, 1, 2, 2, 2} := by rw [classSizes_eq]; decide
  have cs2 : classSizes Q8 = {1, 1, 2, 2, 2} := by rw [classSizes_eq]; decide
  have f1 : {K : Subgroup D4 | Nat.card K = 4}.ncard = 3 := by rw [ncard_sub]; decide
  have f2 : {K : Subgroup Q8 | Nat.card K = 4}.ncard = 3 := by rw [ncard_sub]; decide
  have nor : ∀ (G : Type) [Group G], Nat.card G = 8 → ∀ K : Subgroup G, Nat.card K = 4 →
      K.Normal := by
    intro G _ hG K hK
    apply normal_of_index_eq_two
    have := K.card_mul_index
    rw [hK, hG] at this
    omega
  have nn : ∀ n, normalCount D4 n = normalCount Q8 n := by
    intro n
    rw [normalCount_eq, normalCount_eq]
    exact congrArg (Multiset.count n) (by decide)
  have n1 : normalCount D4 2 = 1 := by rw [normalCount_eq]; decide
  have i1 : Nat.card {x : D4 // x ≠ 1 ∧ x * x = 1} = 5 := by
    rw [Nat.card_eq_fintype_card]; decide
  have i2 : Nat.card {x : Q8 // x ≠ 1 ∧ x * x = 1} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  have ne : IsEmpty (D4 ≃* Q8) := ⟨fun e => by
    have := invol_count e
    rw [i1, i2] at this
    omega⟩
  refine ⟨⟨c1, c2⟩, s1, s2, ⟨cs1, cs2⟩, ⟨f1, nor D4 c1, f2, nor Q8 c2⟩, ⟨n1, nn 2 ▸ n1, nn⟩,
    ⟨i1, i2⟩, ne, ?_, ?_⟩
  · intro G H _ _ _ _ h h8 ⟨e⟩
    exact small_iso G H h h8 e
  · intro h
    obtain ⟨_, _, ⟨q1⟩, ⟨a1⟩⟩ := id s1
    obtain ⟨_, _, ⟨q2⟩, ⟨a2⟩⟩ := id s2
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨e⟩ := h D4 Q8 (c1.trans c2.symm)
      ⟨mulEquivOfPrimeCardEq (p := 2) s1.1 s2.1⟩ ⟨q1.trans q2.symm⟩ ⟨a1.trans a2.symm⟩
      (cs1.trans cs2.symm) nn
    exact ne.false e

end Invariants

/-! ### Isomorphic to a proper subgroup -/

/-- The elements of 2-power order of `ℚ/ℤ`. -/
def Pru : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ n : ℕ, 2 ^ n • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [smul_add, pow_add]
    conv_lhs => arg 1; rw [mul_comm, mul_smul, hn, smul_zero]
    rw [mul_smul, hm, smul_zero, add_zero]
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

/-- tech.distinguish-by-an-invariant.false-never-isomorphic-to-a-proper-subgroup.witness -/
theorem proper_subgroup_isomorphic :
    (∃ e : ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ), ∀ n, (e n : ℤ) = 2 * n) ∧
    (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ) ∧
    (∃ N : AddSubgroup Pru, Nat.card N = 2 ∧ Nonempty (Pru ⧸ N ≃+ Pru)) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), H ≠ ⊤ → IsEmpty (H ≃* G)) := by
  have h1 : (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ) := by
    rw [Int.mem_zmultiples_iff]; omega
  have he : ∃ e : ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ), ∀ n, (e n : ℤ) = 2 * n := by
    let f : ℤ →+ AddSubgroup.zmultiples (2 : ℤ) :=
      AddMonoidHom.mk' (fun n => ⟨2 * n, Int.mem_zmultiples_iff.2 (dvd_mul_right _ _)⟩)
        (fun a b => Subtype.ext (mul_add 2 a b))
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        have : 2 * a = 2 * b := congrArg Subtype.val h
        omega
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.1 hx
        exact ⟨k, Subtype.ext hk.symm⟩
    exact ⟨AddEquiv.ofBijective f hf, fun _ => rfl⟩
  refine ⟨he, h1, ?_, ?_⟩
  · have zero_iff : ∀ q : ℚ, (q : AddCircle (1 : ℚ)) = 0 ↔ ∃ k : ℤ, (k : ℚ) = q := by
      intro q
      rw [AddCircle.coe_eq_zero_iff]
      simp
    let d : Pru →+ Pru := nsmulAddMonoidHom 2
    have dsurj : Function.Surjective d := by
      rintro ⟨x, n, hn⟩
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
      have h2 : 2 • ((q / 2 : ℚ) : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ)) := by
        rw [← AddCircle.coe_nsmul]; congr 1; rw [two_nsmul]; ring
      refine ⟨⟨((q / 2 : ℚ) : AddCircle (1 : ℚ)), n + 1, ?_⟩, Subtype.ext h2⟩
      rw [pow_succ, mul_smul, h2]; exact hn
    have hh : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
      rw [Ne, zero_iff]
      rintro ⟨k, hk⟩
      have : (2 * k : ℚ) = 1 := by rw [hk]; ring
      have : 2 * k = 1 := by exact_mod_cast this
      omega
    have h2h : 2 • ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      rw [← AddCircle.coe_nsmul, zero_iff]
      exact ⟨1, by norm_num⟩
    let z : Pru := ⟨((1 / 2 : ℚ) : AddCircle (1 : ℚ)), 1, by rw [pow_one]; exact h2h⟩
    have hker : (d.ker : Set Pru) = {0, z} := by
      ext ⟨x, hx⟩
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_insert_iff,
        Set.mem_singleton_iff, z, Subtype.ext_iff, d, nsmulAddMonoidHom_apply,
        AddSubgroupClass.coe_nsmul, ZeroMemClass.coe_zero]
      constructor
      · intro h
        rw [← AddCircle.coe_nsmul, zero_iff] at h
        obtain ⟨k, hk⟩ := h
        rw [two_nsmul] at hk
        obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd k
        · left
          change ((q : ℚ) : AddCircle (1 : ℚ)) = 0
          rw [zero_iff]
          refine ⟨m, ?_⟩
          push_cast at hk; linarith
        · right
          change ((q : ℚ) : AddCircle (1 : ℚ)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
          rw [← sub_eq_zero, ← AddCircle.coe_sub, zero_iff]
          refine ⟨m, ?_⟩
          push_cast at hk; linarith
      · rintro (h | h)
        · change ((q : ℚ) : AddCircle (1 : ℚ)) = 0 at h
          change 2 • ((q : ℚ) : AddCircle (1 : ℚ)) = 0
          rw [h, smul_zero]
        · change ((q : ℚ) : AddCircle (1 : ℚ)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) at h
          change 2 • ((q : ℚ) : AddCircle (1 : ℚ)) = 0
          rw [h, h2h]
    have hcard : Nat.card d.ker = 2 := by
      change Nat.card (d.ker : Set Pru) = 2
      rw [hker, Nat.card_coe_set_eq, Set.ncard_pair]
      intro h
      exact hh (congrArg Subtype.val h).symm
    exact ⟨d.ker, hcard, ⟨QuotientAddGroup.quotientKerEquivOfSurjective d dsurj⟩⟩
  · intro h
    obtain ⟨e, _⟩ := he
    have hne : AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ)) ≠ ⊤ := by
      intro ht
      have : Multiplicative.ofAdd (1 : ℤ) ∈
          AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ)) := ht ▸ mem_top _
      exact h1 this
    exact (h (Multiplicative ℤ) _ hne).false
      (AddEquiv.toMultiplicative e.symm)

/-! ### An abelian `p`-group is not a vector space -/

lemma ncard_order_p_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] (p : ℕ)
    (hp : p ∣ Nat.card G) : {K : Subgroup G | Nat.card K = p}.ncard = 1 := by
  letI := IsCyclic.commGroup (α := G)
  have hker : Nat.card (powMonoidHom p : G →* G).ker = p := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hp]
  rw [Set.ncard_eq_one]
  refine ⟨(powMonoidHom p : G →* G).ker, Set.eq_singleton_iff_unique_mem.2 ⟨hker, ?_⟩⟩
  intro K hK
  change Nat.card K = p at hK
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← hK]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : K)))
  · rw [hker, hK]

lemma count_two {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ)
    (h : (Finset.univ.filter fun x : G => x ≠ 1 ∧ x * x = 1).card = n) :
    {K : Subgroup G | Nat.card K = 2}.ncard = n := by
  have := count_order_p (G := G) 2
  have e : {x : G | orderOf x = 2} =
      ((Finset.univ.filter fun x : G => x ≠ 1 ∧ x * x = 1) : Set G) := by
    ext x
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    rw [orderOf_eq_prime_iff, pow_two, and_comm]
  rw [e, Set.ncard_coe_finset, h] at this
  simpa using this

/-- tech.do-linear-algebra-over-fp.false-abelian-p-group-is-a-vector-space.witness -/
theorem abelian_p_group_not_vector_space :
    ({K : Subgroup (Multiplicative (ZMod 4)) | Nat.card K = 2}.ncard = 1 ∧
      (2 ^ 2 - 1) / (2 - 1) = 3) ∧
    (∀ (p n : ℕ), p.Prime → ∀ (G : Type) [CommGroup G], Nat.card G = p ^ n → p ^ n < 4 →
      {K : Subgroup G | Nat.card K = p}.ncard = (p ^ n - 1) / (p - 1)) ∧
    {K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) | Nat.card K = 2}.ncard = 3 ∧
    ({K : Subgroup (Multiplicative (ZMod 4 × ZMod 2)) | Nat.card K = 2}.ncard = 3 ∧
      (2 ^ 3 - 1) / (2 - 1) = 7) ∧
    (∀ p : ℕ, p.Prime → {K : Subgroup (Multiplicative (ZMod (p ^ 2))) | Nat.card K = p}.ncard = 1) ∧
    ((1 : ℤ) ≡ 3 [ZMOD 2] ∧ (1 : ℤ) • (1 : ZMod 4) = 1 ∧ (3 : ℤ) • (1 : ZMod 4) = 3 ∧
      (1 : ZMod 4) ≠ 3 ∧ addOrderOf (1 : ZMod 4) = 4 ∧ addOrderOf (3 : ZMod 4) = 4) ∧
    (∀ x : ZMod 4 × ZMod 2, 2 • x = 0 ↔ x = (0, 0) ∨ x = (2, 0) ∨ x = (0, 1) ∨ x = (2, 1)) ∧
    (∀ (p r : ℕ), p.Prime → ∀ (A : Type) [CommGroup A] [Finite A],
      Nat.card (powMonoidHom p : A →* A).ker = p ^ r →
      (∀ x ∈ (powMonoidHom p : A →* A).ker, x ^ p = 1) ∧
      (∀ K : Subgroup A, Nat.card K = p → K ≤ (powMonoidHom p : A →* A).ker) ∧
      {K : Subgroup A | Nat.card K = p}.ncard = (p ^ r - 1) / (p - 1)) ∧
    ¬ (∀ (p n : ℕ), p.Prime → ∀ (G : Type) [CommGroup G], Nat.card G = p ^ n →
      {K : Subgroup G | Nat.card K = p}.ncard = (p ^ n - 1) / (p - 1)) := by
  have c4 : {K : Subgroup (Multiplicative (ZMod 4)) | Nat.card K = 2}.ncard = 1 :=
    count_two 1 (by decide)
  refine ⟨⟨c4, rfl⟩, ?_, count_two 3 (by decide), ⟨count_two 3 (by decide), rfl⟩, ?_, ?_,
    by decide, ?_, ?_⟩
  · intro p n hp G _ hG hlt
    have hp2 := hp.two_le
    haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    have hn : n = 0 ∨ n = 1 := by
      by_contra h
      have : 2 ^ 2 ≤ p ^ n := (Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
      omega
    rcases hn with rfl | rfl
    · have : {K : Subgroup G | Nat.card K = p} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro K hK
        have := K.card_subgroup_dvd_card
        rw [show Nat.card K = p from hK, hG, pow_zero, Nat.dvd_one] at this
        omega
      rw [this]
      simp
    · rw [pow_one] at hG ⊢
      haveI : Fact p.Prime := ⟨hp⟩
      haveI := isCyclic_of_prime_card hG
      rw [ncard_order_p_cyclic p (by rw [hG]), Nat.div_self (by omega)]
  · intro p hp
    haveI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact ncard_order_p_cyclic p
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; exact dvd_pow_self p two_ne_zero)
  · refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
    · exact ZMod.addOrderOf_one 4
    · exact (addOrderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩
  · intro p r hp A _ _ hA
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨fun x hx => hx, ?_⟩
    constructor
    · intro K hK x hx
      rw [MonoidHom.mem_ker, powMonoidHom_apply, ← hK]
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : K)))
    · have h := count_order_p (G := A) p
      have e : {x : A | orderOf x = p} = ((powMonoidHom p : A →* A).ker : Set A) \ {1} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_diff, SetLike.mem_coe, MonoidHom.mem_ker,
          powMonoidHom_apply, Set.mem_singleton_iff]
        exact orderOf_eq_prime_iff
      rw [e, Set.ncard_sdiff_singleton_of_mem (one_mem _)] at h
      replace h : _ = p ^ r - 1 := h.trans (congrArg (· - 1) (show ((powMonoidHom p : A →* A).ker : Set A).ncard = p ^ r by rw [← Nat.card_coe_set_eq]; exact hA))
      rw [← h, Nat.mul_div_cancel]
      have := hp.two_le
      omega
  · intro h
    have := h 2 2 Nat.prime_two (Multiplicative (ZMod 4)) (by simp)
    rw [c4] at this
    omega

/-! ### Exponent `p` is not enough -/

/-- The Heisenberg group over `ZMod 3`. -/
structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

namespace Heis

def equivProd : Heis ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun h := (h.a, h.b, h.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Heis := Fintype.ofEquiv _ equivProd.symm
instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] lemma mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : Heis) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma one_a : (1 : Heis).a = 0 := rfl
@[simp] lemma one_b : (1 : Heis).b = 0 := rfl
@[simp] lemma one_c : (1 : Heis).c = 0 := rfl

lemma ext' {x y : Heis} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : Group Heis :=
  Group.ofLeftAxioms
    (fun x y z => ext' (by simp [add_assoc]) (by simp [add_assoc]) (by simp; ring))
    (fun x => ext' (by simp) (by simp) (by simp))
    (fun x => ext' (by change -x.a + x.a = 0; ring) (by change -x.b + x.b = 0; ring)
      (by change -x.c + x.a * x.b + x.c + -x.a * x.b = 0; ring))

lemma card : Fintype.card Heis = 27 := by
  rw [Fintype.card_congr equivProd]; simp

lemma natCard : Nat.card Heis = 27 := by rw [Nat.card_eq_fintype_card, card]

lemma cube (x : Heis) : x ^ 3 = 1 := by revert x; decide

/-- The matrix of a triple. -/
def mat (x : Heis) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, x.a, x.c; 0, 1, x.b; 0, 0, 1]

lemma mat_mul (x y : Heis) : mat (x * y) = mat x * mat y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mat_inj : Function.Injective mat := by
  intro x y h
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 2
  have h3 := congrFun (congrFun h 0) 2
  simp [mat] at h1 h2 h3
  exact ext' h1 h2 h3

lemma mat_range (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (hd : ∀ i, M i i = 1)
    (hl : ∀ i j : Fin 3, j < i → M i j = 0) : ∃ x, mat x = M := by
  refine ⟨⟨M 0 1, M 1 2, M 0 2⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, hd, hl]

/-- The quotient map by the centre. -/
def pr : Heis →* Multiplicative (ZMod 3 × ZMod 3) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (x.a, x.b)) (fun _ _ => rfl)

lemma pr_surj : Function.Surjective pr := fun t =>
  ⟨⟨(Multiplicative.toAdd t).1, (Multiplicative.toAdd t).2, 0⟩, rfl⟩

lemma ker_pr : pr.ker = center Heis := by
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  revert x; decide

lemma card_center : Nat.card (center Heis) = 3 := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr
    (Equiv.subtypeEquivRight (p := fun z : Heis => ∀ g, g * z = z * g)
      fun z => (mem_center_iff (G := Heis)).symm)]
  decide

lemma card_comap (L : Subgroup (Multiplicative (ZMod 3 × ZMod 3))) :
    Nat.card (L.comap pr) = Nat.card L * 3 := by
  have h1 := (L.comap pr).card_mul_index
  have h2 := L.card_mul_index
  rw [index_comap_of_surjective _ pr_surj, natCard] at h1
  rw [show Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 by simp] at h2
  have h3 : L.index ≠ 0 := L.index_ne_zero_of_finite
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h3)
  rw [h1, mul_assoc, mul_comm 3, ← mul_assoc, h2]
  all_goals norm_num

lemma noncomm : (⟨1, 0, 0⟩ : Heis) * ⟨0, 1, 0⟩ ≠ ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by decide

lemma orderOf_line : orderOf (Multiplicative.ofAdd ((1, 0) : ZMod 3 × ZMod 3)) = 3 := by
  have h : ∀ x : Multiplicative (ZMod 3 × ZMod 3), x ^ 3 = 1 := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime (h _) fun e => ?_
  exact h10 (congrArg Prod.fst (ofAdd_eq_one.1 e))

/-- A subgroup of order nine contains the centre. -/
lemma center_le (K : Subgroup Heis) (hK : Nat.card K = 9) : center Heis ≤ K := by
  by_contra h
  have hlt : K < K ⊔ center Heis := lt_of_le_of_ne le_sup_left fun e => h (e ▸ le_sup_right)
  have htop : K ⊔ center Heis = ⊤ := by
    have h1 := index_strictAnti hlt
    have h2 := K.card_mul_index
    rw [hK, natCard] at h2
    have h3 : K.index = 3 := by omega
    rw [h3] at h1
    have h4 := index_dvd_of_le (le_of_lt hlt)
    rw [h3] at h4
    rcases (Nat.dvd_prime Nat.prime_three).1 h4 with h5 | h5
    · exact index_eq_one.1 h5
    · omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hKc : ∀ a b : K, a * b = b * a := comm_of_card_sq (p := 3) (by simpa using hK)
  have key : ∀ g : Heis, ∃ k ∈ K, ∃ z ∈ center Heis, k * z = g := by
    intro g
    exact mem_sup_of_normal_right.1 (htop ▸ mem_top g)
  have : ∀ x y : Heis, x * y = y * x := by
    intro x y
    obtain ⟨k, hk, z, hz, rfl⟩ := key x
    obtain ⟨l, hl, w, hw, rfl⟩ := key y
    have hkl : Commute k l := congrArg Subtype.val (hKc ⟨k, hk⟩ ⟨l, hl⟩)
    have hz' : ∀ g, Commute z g := fun g => (mem_center_iff.1 hz g).symm
    have hw' : ∀ g, Commute w g := fun g => (mem_center_iff.1 hw g).symm
    exact (Commute.mul_left (hkl.mul_right (hw' k).symm) (hz' _)).eq
  exact absurd (this ⟨1, 0, 0⟩ ⟨0, 1, 0⟩) noncomm

lemma eq_comap (K : Subgroup Heis) (hK : Nat.card K = 9) :
    (K.map pr).comap pr = K ∧ Nat.card (K.map pr) = 3 := by
  have h1 : (K.map pr).comap pr = K := by
    rw [comap_map_eq, ker_pr, sup_of_le_left (center_le K hK)]
  refine ⟨h1, ?_⟩
  have := card_comap (K.map pr)
  rw [h1, hK] at this
  omega

lemma card8 : (Finset.univ.filter
    fun x : Multiplicative (ZMod 3 × ZMod 3) => x ^ 3 = 1 ∧ x ≠ 1).card = 8 := by decide

lemma four : {K : Subgroup Heis | Nat.card K = 9}.ncard = 4 := by
  have h3 : {L : Subgroup (Multiplicative (ZMod 3 × ZMod 3)) | Nat.card L = 3}.ncard = 4 := by
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have := count_order_p (G := Multiplicative (ZMod 3 × ZMod 3)) 3
    have e : {x : Multiplicative (ZMod 3 × ZMod 3) | orderOf x = 3} =
        ((Finset.univ.filter fun x : Multiplicative (ZMod 3 × ZMod 3) => x ^ 3 = 1 ∧ x ≠ 1) :
          Set (Multiplicative (ZMod 3 × ZMod 3))) := by
      ext x
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      exact orderOf_eq_prime_iff
    rw [e, Set.ncard_coe_finset, card8] at this
    omega
  have himg : {K : Subgroup Heis | Nat.card K = 9} =
      comap pr '' {L : Subgroup (Multiplicative (ZMod 3 × ZMod 3)) | Nat.card L = 3} := by
    ext K
    constructor
    · intro hK
      exact ⟨K.map pr, (eq_comap K hK).2, (eq_comap K hK).1⟩
    · rintro ⟨L, hL, rfl⟩
      change Nat.card (L.comap pr) = 9
      rw [card_comap, show Nat.card L = 3 from hL]
  rw [himg, Set.ncard_image_of_injective _ (comap_injective pr_surj), h3]

lemma coatom_iff (K : Subgroup Heis) : IsCoatom K ↔ Nat.card K = 9 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have nine : ∀ K : Subgroup Heis, Nat.card K = 9 → IsCoatom K := by
    intro K hK
    have h2 := K.card_mul_index
    rw [hK, natCard] at h2
    have h3 : K.index = 3 := by omega
    refine ⟨fun h => by rw [h, index_top] at h3; omega, fun L hL => ?_⟩
    have h1 := index_strictAnti hL
    rw [h3] at h1
    have h4 := index_dvd_of_le (le_of_lt hL)
    rw [h3] at h4
    rcases (Nat.dvd_prime Nat.prime_three).1 h4 with h5 | h5
    · exact index_eq_one.1 h5
    · omega
  refine ⟨fun h => ?_, nine K⟩
  have hd := K.card_subgroup_dvd_card
  rw [natCard, show (27 : ℕ) = 3 ^ 3 by norm_num, Nat.dvd_prime_pow Nat.prime_three] at hd
  obtain ⟨m, hm, e⟩ := hd
  have hne : m ≠ 3 := fun h3 =>
    h.1 (eq_top_of_card_eq K (by rw [e, h3, natCard]; norm_num))
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with hm' | hm' | hm'
  rotate_right
  · rw [e, hm']; norm_num
  all_goals
    exfalso
    have hK3 : Nat.card K ∣ 3 := by rw [e, hm']; norm_num
    have hL : Nat.card (K.map pr) ∣ 3 := (card_map_dvd K pr).trans hK3
    obtain ⟨M, hM, hKM⟩ : ∃ M : Subgroup (Multiplicative (ZMod 3 × ZMod 3)),
        Nat.card M = 3 ∧ K.map pr ≤ M := by
      rcases (Nat.dvd_prime Nat.prime_three).1 hL with h1 | h1
      · refine ⟨zpowers (Multiplicative.ofAdd (1, 0)), ?_, ?_⟩
        · rw [Nat.card_zpowers]
          exact orderOf_line
        · rw [card_eq_one.1 h1]; exact bot_le
      · exact ⟨_, h1, le_rfl⟩
    have h9 : Nat.card (M.comap pr) = 9 := by rw [card_comap, hM]
    have hlt : K < M.comap pr := by
      refine lt_of_le_of_ne (map_le_iff_le_comap.1 hKM) fun heq => ?_
      rw [← heq] at h9
      rw [h9] at hK3
      exact absurd hK3 (by decide)
    exact (nine _ h9).1 (h.2 _ hlt)

lemma frattini_eq : frattini Heis = center Heis := by
  apply le_antisymm
  · intro x hx
    have mem : ∀ K : Subgroup Heis, Nat.card K = 9 → x ∈ K := by
      intro K hK
      exact (show frattini Heis ≤ K from Order.radical_le_coatom ((coatom_iff K).2 hK)) hx
    have line : ∀ f : Multiplicative (ZMod 3 × ZMod 3) →* Multiplicative (ZMod 3),
        Function.Surjective f → f (pr x) = 1 := by
      intro f hf
      have hc : Nat.card f.ker = 3 := by
        have h1 := f.ker.card_mul_index
        rw [index_ker, MonoidHom.range_eq_top.2 hf, card_top,
          show Nat.card (Multiplicative (ZMod 3)) = 3 by simp,
          show Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 by simp] at h1
        omega
      have := mem (f.ker.comap pr) (by rw [card_comap, hc])
      exact this
    have h1 := line (AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 3) (ZMod 3)))
      (fun t => ⟨Multiplicative.ofAdd (Multiplicative.toAdd t, 0), rfl⟩)
    have h2 := line (AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 3) (ZMod 3)))
      (fun t => ⟨Multiplicative.ofAdd (0, Multiplicative.toAdd t), rfl⟩)
    rw [← ker_pr, MonoidHom.mem_ker]
    change Multiplicative.ofAdd (x.a, x.b) = 1
    change Multiplicative.ofAdd x.a = 1 at h1
    change Multiplicative.ofAdd x.b = 1 at h2
    rw [ofAdd_eq_one] at h1 h2 ⊢
    rw [h1, h2]; rfl
  · change center Heis ≤ Order.radical (Subgroup Heis)
    rw [Order.radical]
    refine le_iInf₂ fun K hK => ?_
    exact center_le K ((coatom_iff K).1 hK)

/-! #### Automorphisms -/

def det (u v : Heis) : ZMod 3 := u.a * v.b - u.b * v.a

/-- The endomorphism sending the two standard generators to `u` and `v`. -/
def phi (u v : Heis) : Heis →* Heis :=
  MonoidHom.mk' (fun h => ⟨h.a * u.a + h.b * v.a, h.a * u.b + h.b * v.b,
      h.a * u.c + h.b * v.c + 2 * h.a * (h.a - 1) * u.a * u.b + 2 * h.b * (h.b - 1) * v.a * v.b
        + h.a * h.b * u.b * v.a + h.c * det u v⟩) (by
    intro x y
    have h3 : (3 : ZMod 3) = 0 := by decide
    refine ext' ?_ ?_ ?_
    · simp only [mul_a, mul_b]; ring
    · simp only [mul_a, mul_b]; ring
    · simp only [mul_a, mul_b, mul_c, det]
      linear_combination (x.a * y.a * u.a * u.b + x.b * y.b * v.a * v.b) * h3)

lemma phi_bij (u v : Heis) (h : det u v ≠ 0) : Function.Bijective (phi u v) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply Finite.injective_iff_bijective.1
  rw [injective_iff_map_eq_one]
  intro x hx
  have h1 : x.a * u.a + x.b * v.a = 0 := congrArg Heis.a hx
  have h2 : x.a * u.b + x.b * v.b = 0 := congrArg Heis.b hx
  have ha : x.a * det u v = 0 := by unfold det; linear_combination v.b * h1 - v.a * h2
  have hb : x.b * det u v = 0 := by unfold det; linear_combination u.a * h2 - u.b * h1
  have ha' := (mul_eq_zero.1 ha).resolve_right h
  have hb' := (mul_eq_zero.1 hb).resolve_right h
  have h3 := congrArg Heis.c hx
  change _ = (0 : ZMod 3) at h3
  simp only [phi, MonoidHom.mk'_apply, ha', hb'] at h3
  have hc : x.c * det u v = 0 := by simpa using h3
  exact ext' ha' hb' ((mul_eq_zero.1 hc).resolve_right h)

lemma phi_x (u v : Heis) : phi u v ⟨1, 0, 0⟩ = u := by
  refine ext' ?_ ?_ ?_ <;> simp [phi]

lemma phi_y (u v : Heis) : phi u v ⟨0, 1, 0⟩ = v := by
  refine ext' ?_ ?_ ?_ <;> simp [phi]

lemma gen : Subgroup.closure ({⟨1, 0, 0⟩, ⟨0, 1, 0⟩} : Set Heis) = ⊤ := by
  have word : ∀ h : Heis, h = (⟨1, 0, 0⟩ : Heis) ^ h.a.val * (⟨0, 1, 0⟩ : Heis) ^ h.b.val *
      ((⟨1, 0, 0⟩ : Heis) * ⟨0, 1, 0⟩ * (⟨1, 0, 0⟩ : Heis)⁻¹ * (⟨0, 1, 0⟩ : Heis)⁻¹)
        ^ (h.c - h.a * h.b).val := by decide
  rw [eq_top_iff]
  intro h _
  rw [word h]
  have hx : (⟨1, 0, 0⟩ : Heis) ∈ Subgroup.closure ({⟨1, 0, 0⟩, ⟨0, 1, 0⟩} : Set Heis) :=
    Subgroup.subset_closure (by simp)
  have hy : (⟨0, 1, 0⟩ : Heis) ∈ Subgroup.closure ({⟨1, 0, 0⟩, ⟨0, 1, 0⟩} : Set Heis) :=
    Subgroup.subset_closure (by simp)
  exact mul_mem (mul_mem (pow_mem hx _) (pow_mem hy _))
    (pow_mem (mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)) _)

lemma det_comm (u v : Heis) : u * v = v * u ↔ det u v = 0 := by
  unfold det
  constructor
  · intro h
    have := congrArg Heis.c h
    simp only [mul_c] at this
    linear_combination this
  · intro h
    refine ext' (by simp [add_comm]) (by simp [add_comm]) ?_
    simp only [mul_c]
    linear_combination h

lemma card_aut : Nat.card (MulAut Heis) = 432 := by
  have hdet : ∀ f : MulAut Heis, det (f ⟨1, 0, 0⟩) (f ⟨0, 1, 0⟩) ≠ 0 := by
    intro f h
    rw [← det_comm, ← map_mul, ← map_mul] at h
    exact absurd (f.injective h) (by decide)
  let F : MulAut Heis → {p : Heis × Heis // det p.1 p.2 ≠ 0} :=
    fun f => ⟨(f ⟨1, 0, 0⟩, f ⟨0, 1, 0⟩), hdet f⟩
  have hF : Function.Bijective F := by
    constructor
    · intro f g h
      have h1 : f ⟨1, 0, 0⟩ = g ⟨1, 0, 0⟩ := congrArg (fun p => p.1.1) h
      have h2 : f ⟨0, 1, 0⟩ = g ⟨0, 1, 0⟩ := congrArg (fun p => p.1.2) h
      have : f.toMonoidHom = g.toMonoidHom := by
        apply MonoidHom.eq_of_eqOn_dense gen
        rintro x (rfl | rfl)
        exacts [h1, h2]
      exact MulEquiv.ext fun x => DFunLike.congr_fun this x
    · rintro ⟨⟨u, v⟩, h⟩
      refine ⟨MulEquiv.ofBijective (phi u v) (phi_bij u v h), ?_⟩
      apply Subtype.ext
      exact Prod.ext (phi_x u v) (phi_y u v)
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card]
  decide +kernel

end Heis

abbrev V3 := Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)

def dot (w x : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 :=
  w.1 * x.1 + w.2.1 * x.2.1 + w.2.2 * x.2.2

def cross (u v : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

def plane (w : ZMod 3 × ZMod 3 × ZMod 3) : Finset V3 :=
  Finset.univ.filter fun x => dot w (Multiplicative.toAdd x) = 0

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma plane_eq : ∀ u v : V3, u ≠ 1 → v ≠ 1 → v ≠ u → v ≠ u ^ 2 →
    cross (Multiplicative.toAdd u) (Multiplicative.toAdd v) ≠ 0 ∧
    plane (cross (Multiplicative.toAdd u) (Multiplicative.toAdd v)) =
      (Finset.univ : Finset (Fin 3 × Fin 3)).image
        fun p => u ^ (p.1 : ℕ) * v ^ (p.2 : ℕ) := by decide +kernel

lemma nine_V3 : {K : Subgroup V3 | Nat.card K = 9}.ncard = 13 := by
  have planes : ((Finset.univ.filter fun w : ZMod 3 × ZMod 3 × ZMod 3 => w ≠ 0).image
      plane).card = 13 := by decide +kernel
  rw [← planes]
  apply ncard_subgroups
  · intro K hK
    have pick : ∀ s : Finset V3, s.card < 9 → ∃ x ∈ K, x ∉ s := by
      intro s hs
      by_contra h
      push Not at h
      have : (K : Set V3).ncard ≤ (s : Set V3).ncard := Set.ncard_le_ncard h s.finite_toSet
      rw [← Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
      change Nat.card K ≤ _ at this
      omega
    obtain ⟨u, hu, hu1⟩ := pick {1} (by simp)
    obtain ⟨v, hv, hv1⟩ := pick {1, u, u ^ 2}
      (lt_of_le_of_lt Finset.card_le_three (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu1 hv1
    obtain ⟨hw, hp⟩ := plane_eq u v hu1 hv1.1 hv1.2.1 hv1.2.2
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩), ?_⟩
    have sub : (plane (cross (Multiplicative.toAdd u) (Multiplicative.toAdd v)) : Set V3) ⊆ K := by
      rw [hp, Finset.coe_image]
      rintro _ ⟨p, _, rfl⟩
      exact mul_mem (pow_mem hu _) (pow_mem hv _)
    have size : ∀ w : ZMod 3 × ZMod 3 × ZMod 3, w ≠ 0 → (plane w).card = 9 := by decide +kernel
    refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
    rw [Set.ncard_coe_finset, size _ hw, ← Nat.card_coe_set_eq]
    exact le_of_eq hK
  · intro s hs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
    rw [Finset.mem_filter] at hw
    let K : Subgroup V3 :=
      { carrier := {x | dot w (Multiplicative.toAdd x) = 0}
        one_mem' := by change dot w 0 = 0; simp [dot]
        mul_mem' := by
          intro x y hx hy
          change dot w (Multiplicative.toAdd x + Multiplicative.toAdd y) = 0
          have : dot w (Multiplicative.toAdd x + Multiplicative.toAdd y) =
              dot w (Multiplicative.toAdd x) + dot w (Multiplicative.toAdd y) := by
            simp only [dot, Prod.fst_add, Prod.snd_add]; ring
          rw [this, hx, hy, add_zero]
        inv_mem' := by
          intro x hx
          change dot w (-Multiplicative.toAdd x) = 0
          have : dot w (-Multiplicative.toAdd x) = -dot w (Multiplicative.toAdd x) := by
            simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
          rw [this, hx, neg_zero] }
    have e : (plane w : Set V3) = K := by
      ext x
      change x ∈ plane w ↔ dot w (Multiplicative.toAdd x) = 0
      simp [plane]
    refine ⟨K, ?_, e⟩
    have size : ∀ w : ZMod 3 × ZMod 3 × ZMod 3, w ≠ 0 → (plane w).card = 9 := by decide +kernel
    change Nat.card (K : Set V3) = 9
    rw [← e, Nat.card_coe_set_eq, Set.ncard_coe_finset, size w hw.2]

lemma three_count {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ)
    (h : (Finset.univ.filter fun x : G => x ^ 3 = 1 ∧ x ≠ 1).card = n) :
    {K : Subgroup G | Nat.card K = 3}.ncard * 2 = n ∧ {x : G | orderOf x = 3}.ncard = n := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := count_order_p (G := G) 3
  have e : {x : G | orderOf x = 3} =
      ((Finset.univ.filter fun x : G => x ^ 3 = 1 ∧ x ≠ 1) : Set G) := by
    ext x
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    exact orderOf_eq_prime_iff
  have e2 : {x : G | orderOf x = 3}.ncard = n := by rw [e, Set.ncard_coe_finset, h]
  exact ⟨this.trans e2, e2⟩

/-- A group of exponent `p` and prime-power order below 27 is elementary abelian. -/
lemma small_exponent (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
    (hG : IsPrimePow (Nat.card G) ∨ Nat.card G = 1) (h27 : Nat.card G < 27)
    (hexp : ∀ x : G, x ^ p = 1) : ∃ n, Nonempty (G ≃* Multiplicative (Fin n → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hpg : IsPGroup p G := fun g => ⟨1, by rw [pow_one]; exact hexp g⟩
  obtain ⟨n, hn⟩ := hpg.exists_card_eq
  have hc : ∀ a b : G, a * b = b * a := by
    by_cases h2 : n ≤ 2
    · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl
      · intro a b
        rw [pow_zero] at hn
        haveI := (Nat.card_eq_one_iff_unique.1 hn).1
        exact Subsingleton.elim _ _
      · exact comm_of_card_prime (p := p) (by rw [hn, pow_one])
      · exact comm_of_card_sq hn
    · have hp2 : p = 2 := by
        by_contra hne
        have h3 : 3 ≤ p := by have := hp.two_le; omega
        have : 3 ^ 3 ≤ p ^ n :=
          (Nat.pow_le_pow_left h3 3).trans (Nat.pow_le_pow_right hp.pos (by omega))
        omega
      intro a b
      have inv : ∀ x : G, x⁻¹ = x := fun x => by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_two]; subst hp2; exact hexp x
      calc a * b = (a * b)⁻¹ := (inv _).symm
        _ = b * a := by rw [mul_inv_rev, inv, inv]
  letI : CommGroup G := { ‹Group G› with mul_comm := hc }
  letI : Module (ZMod p) (Additive G) :=
    AddCommGroup.zmodModule (n := p) fun x => hexp (Additive.toMul x)
  haveI : Finite (Additive G) := ‹Finite G›
  refine ⟨Module.finrank (ZMod p) (Additive G), ⟨?_⟩⟩
  exact AddEquiv.toMultiplicative (Module.finBasis (ZMod p) (Additive G)).equivFun.toAddEquiv

open Heis in
/-- tech.do-linear-algebra-over-fp.false-exponent-p-is-enough.witness -/
theorem exponent_p_not_enough :
    Nat.card Heis = 27 ∧
    (Function.Injective mat ∧ (∀ x y, mat (x * y) = mat x * mat y) ∧
      (∀ M : Matrix (Fin 3) (Fin 3) (ZMod 3), (∀ i, M i i = 1) → (∀ i j : Fin 3, j < i → M i j = 0) →
        ∃ x, mat x = M)) ∧
    (∀ x : Heis, x ^ 3 = 1) ∧
    ((⟨1, 0, 0⟩ : Heis) * ⟨0, 1, 0⟩ = ⟨1, 1, 1⟩ ∧ (⟨0, 1, 0⟩ : Heis) * ⟨1, 0, 0⟩ = ⟨1, 1, 0⟩) ∧
    ({K : Subgroup Heis | Nat.card K = 3}.ncard = 13 ∧
      {K : Subgroup V3 | Nat.card K = 3}.ncard = 13 ∧
      {x : Heis | orderOf x = 3}.ncard = 26 ∧ {x : V3 | orderOf x = 3}.ncard = 26) ∧
    ({K : Subgroup Heis | Nat.card K = 9}.ncard = 4 ∧
      {K : Subgroup V3 | Nat.card K = 9}.ncard = 13) ∧
    (Nat.card (MulAut Heis) = 432 ∧ Nat.card (GL (Fin 3) (ZMod 3)) = 11232 ∧
      26 * 24 * 18 = 11232) ∧
    (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
      (IsPrimePow (Nat.card G) ∨ Nat.card G = 1) → Nat.card G < 27 → (∀ x : G, x ^ p = 1) →
      ∃ n, Nonempty (G ≃* Multiplicative (Fin n → ZMod p))) ∧
    (frattini Heis = center Heis ∧
      Nonempty (Heis ⧸ center Heis ≃* Multiplicative (ZMod 3 × ZMod 3)) ∧
      (∀ K : Subgroup Heis, IsCoatom K ↔ Nat.card K = 9)) ∧
    ¬ (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], (∀ x : G, x ^ p = 1) →
      ∃ n, Nonempty (G ≃* Multiplicative (Fin n → ZMod p))) := by
  have t1 : {K : Subgroup Heis | Nat.card K = 3}.ncard * 2 = 26 ∧
      {x : Heis | orderOf x = 3}.ncard = 26 := three_count 26 (by decide +kernel)
  have t2 : {K : Subgroup V3 | Nat.card K = 3}.ncard * 2 = 26 ∧
      {x : V3 | orderOf x = 3}.ncard = 26 := three_count 26 (by decide +kernel)
  refine ⟨natCard, ⟨mat_inj, mat_mul, mat_range⟩, cube, by decide,
    ⟨by have := t1.1; omega, by have := t2.1; omega, t1.2, t2.2⟩, ⟨four, nine_V3⟩,
    ⟨card_aut, ?_, rfl⟩, ?_, ⟨frattini_eq, ?_, coatom_iff⟩, ?_⟩
  · haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_three, ZMod.card]
  · intro p hp G _ _ h1 h2 h3
    haveI : Fact p.Prime := ⟨hp⟩
    exact small_exponent p G h1 h2 h3
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq ker_pr.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective pr pr_surj)⟩
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := h 3 Nat.prime_three Heis cube
    have : (⟨1, 0, 0⟩ : Heis) * ⟨0, 1, 0⟩ = ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by
      apply e.injective
      rw [map_mul, map_mul, mul_comm]
    exact absurd this Heis.noncomm

/-! ### Irredundant generating sets -/

/-- A generating set from which nothing can be removed. -/
def Irr {G : Type*} [Group G] (S : Finset G) : Prop :=
  Subgroup.closure (S : Set G) = ⊤ ∧ ∀ T : Finset G, T ⊂ S → Subgroup.closure (T : Set G) ≠ ⊤

lemma irr_of_erase {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (h1 : Subgroup.closure (S : Set G) = ⊤) (h2 : ∀ s ∈ S, Subgroup.closure ((S.erase s : Finset G) : Set G) ≠ ⊤) :
    Irr S := by
  refine ⟨h1, fun T hT h => ?_⟩
  obtain ⟨s, hs, hsT⟩ := Finset.exists_of_ssubset hT
  have : T ⊆ S.erase s := fun t ht =>
    Finset.mem_erase.2 ⟨fun e => hsT (e ▸ ht), hT.1 ht⟩
  exact h2 s hs (top_unique (h ▸ closure_mono (by exact_mod_cast this)))

lemma irr_single {G : Type*} [Group G] {S : Finset G} (hS : Irr S) (s : G) (hs : s ∈ S)
    (h : Subgroup.closure ({s} : Set G) = ⊤) : S.card = 1 := by
  have : ({s} : Finset G) = S := by
    by_contra hne
    exact hS.2 {s} (lt_of_le_of_ne (Finset.singleton_subset_iff.2 hs) hne) (by simpa using h)
  rw [← this, Finset.card_singleton]

lemma irr_card_small {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 5) (S T : Finset G)
    (hS : Irr S) (hT : Irr T) : S.card = T.card := by
  classical
  have one_not : ∀ S : Finset G, Irr S → (1 : G) ∉ S := by
    intro S hS h1
    refine hS.2 (S.erase 1) (Finset.erase_ssubset h1) (top_unique (hS.1 ▸ (closure_le _).2 ?_))
    intro x hx
    by_cases e : x = 1
    · rw [e]; exact one_mem _
    · exact Subgroup.subset_closure (Finset.mem_erase.2 ⟨e, hx⟩)
  have empty : Nat.card G = 1 → ∀ S : Finset G, Irr S → S.card = 0 := by
    intro h1 S hS
    haveI := (Nat.card_eq_one_iff_unique.1 h1).1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact one_not S hS (Subsingleton.elim x 1 ▸ hx)
  have nonempty : Nat.card G ≠ 1 → ∀ S : Finset G, Irr S → ∃ x, x ∈ S := by
    intro h1 S hS
    rcases S.eq_empty_or_nonempty with rfl | h
    · exfalso
      have := hS.1
      rw [Finset.coe_empty, Subgroup.closure_empty] at this
      apply h1
      rw [← card_top (G := G), ← this, card_bot]
    · exact h
  have big : ∀ x : G, Nat.card G < 2 * orderOf x → Subgroup.closure ({x} : Set G) = ⊤ := by
    intro x hx
    rw [← zpowers_eq_closure]
    apply eq_top_of_card_eq
    obtain ⟨k, hk⟩ := (zpowers x).card_subgroup_dvd_card
    rw [Nat.card_zpowers] at hk ⊢
    have hpos : 0 < Nat.card G := Nat.card_pos
    have : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · rw [hk] at hx
        have : orderOf x * 2 ≤ orderOf x * (k + 2) := Nat.mul_le_mul_left _ (by omega)
        exact absurd hx (not_lt.2 (by rw [mul_comm]; exact this))
    rw [hk, this, mul_one]
  have prime : (Nat.card G).Prime → ∀ S : Finset G, Irr S → S.card = 1 := by
    intro hp S hS
    obtain ⟨x, hx⟩ := nonempty hp.one_lt.ne' S hS
    have hx1 : x ≠ 1 := fun e => one_not S hS (e ▸ hx)
    have : orderOf x = Nat.card G := by
      rcases (Nat.dvd_prime hp).1 (orderOf_dvd_natCard x) with h | h
      · exact absurd (orderOf_eq_one_iff.1 h) hx1
      · exact h
    refine irr_single hS x hx (big x ?_)
    have := hp.pos; omega
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 := by omega
  rcases this with h1 | h1 | h1 | h1 | h1
  · rw [empty h1 S hS, empty h1 T hT]
  · rw [prime (h1 ▸ Nat.prime_two) S hS, prime (h1 ▸ Nat.prime_two) T hT]
  · rw [prime (h1 ▸ Nat.prime_three) S hS, prime (h1 ▸ Nat.prime_three) T hT]
  swap
  · rw [prime (h1 ▸ Nat.prime_five) S hS, prime (h1 ▸ Nat.prime_five) T hT]
  by_cases hcyc : ∃ g : G, orderOf g = 4
  · have key : ∀ S : Finset G, Irr S → S.card = 1 := by
      intro S hS
      have : ∃ x ∈ S, orderOf x = 4 := by
        by_contra hno
        push Not at hno
        haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hcomm : ∀ a b : G, a * b = b * a := comm_of_card_sq (p := 2) (by simpa using h1)
        letI : CommGroup G := { ‹Group G› with mul_comm := hcomm }
        have hsub : Subgroup.closure (S : Set G) ≤ (powMonoidHom 2 : G →* G).ker := by
          rw [closure_le]
          intro x hx
          rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply]
          have hd : orderOf x ∣ 2 ^ 2 := by
            have := orderOf_dvd_natCard x
            rwa [h1] at this
          obtain ⟨m, hm, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
          have : m ≠ 2 := fun hm2 => hno x hx (by rw [e, hm2]; norm_num)
          apply orderOf_dvd_iff_pow_eq_one.1
          rw [e]
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> norm_num
        rw [hS.1] at hsub
        obtain ⟨g, hg⟩ := hcyc
        have : g ^ 2 = 1 := by simpa using hsub (mem_top g)
        have := orderOf_dvd_of_pow_eq_one this
        rw [hg] at this
        omega
      obtain ⟨x, hx, ho⟩ := this
      exact irr_single hS x hx (big x (by omega))
    rw [key S hS, key T hT]
  · have key : ∀ S : Finset G, Irr S → S.card = 2 := by
      intro S hS
      have ord : ∀ x : G, x ≠ 1 → orderOf x = 2 := by
        intro x hx
        have hd : orderOf x ∣ 2 ^ 2 := by
          have := orderOf_dvd_natCard x
          rwa [h1] at this
        obtain ⟨m, hm, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
        have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact absurd (orderOf_eq_one_iff.1 (by simpa using e)) hx
        · simpa using e
        · exact absurd ⟨x, by simpa using e⟩ hcyc
      have single : ∀ x : G, Subgroup.closure ({x} : Set G) ≠ ⊤ := by
        intro x hx
        rw [← zpowers_eq_closure] at hx
        have := Nat.card_zpowers x
        rw [hx, card_top, h1] at this
        by_cases e : x = 1
        · rw [e, orderOf_one] at this; omega
        · rw [ord x e] at this; omega
      obtain ⟨a, ha⟩ := nonempty (by omega) S hS
      have hb : ∃ b ∈ S, b ≠ a := by
        by_contra hb
        push Not at hb
        have : S = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, hb⟩
        have h2 := hS.1
        rw [this, Finset.coe_singleton] at h2
        exact single a h2
      obtain ⟨b, hb, hba⟩ := hb
      have ha1 : a ≠ 1 := fun e => one_not S hS (e ▸ ha)
      have hb1 : b ≠ 1 := fun e => one_not S hS (e ▸ hb)
      have hgen : Subgroup.closure ((({a, b} : Finset G)) : Set G) = ⊤ := by
        rw [Finset.coe_pair]
        apply eq_top_of_card_eq
        have ma : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
        have mb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
        have hsub : (({1, a, b} : Finset G) : Set G) ⊆ (Subgroup.closure ({a, b} : Set G) : Set G) := by
          intro x hx
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          exacts [one_mem _, ma, mb]
        have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [ha1.symm, hb1.symm]),
          Finset.card_pair hba.symm, ← Nat.card_coe_set_eq] at h3
        change 3 ≤ Nat.card (Subgroup.closure ({a, b} : Set G)) at h3
        obtain ⟨k, hk⟩ := (Subgroup.closure ({a, b} : Set G)).card_subgroup_dvd_card
        rw [h1] at hk ⊢
        have : k = 1 := by
          rcases k with _ | _ | k
          · omega
          · rfl
          · have : Nat.card (Subgroup.closure ({a, b} : Set G)) * 2 ≤
                Nat.card (Subgroup.closure ({a, b} : Set G)) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
            rw [← hk] at this
            omega
        rw [this, mul_one] at hk
        exact hk.symm
      have : ({a, b} : Finset G) = S := by
        by_contra hne
        refine hS.2 {a, b} (lt_of_le_of_ne ?_ hne) hgen
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ha
        · rw [Finset.mem_singleton.1 hx]; exact hb
      rw [← this, Finset.card_pair hba.symm]
    rw [key S hS, key T hT]

abbrev S4 := Equiv.Perm (Fin 4)

open Equiv in
lemma S4_adj : Subgroup.closure ({swap 0 1, swap 1 2, swap 2 3} : Set S4) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := Perm.mclosure_swap_castSucc_succ 3
  have hx : x ∈ Submonoid.closure (Set.range fun i : Fin 3 => swap i.castSucc i.succ) := by
    rw [h]; trivial
  refine (Submonoid.closure_le (S := (Subgroup.closure ({swap 0 1, swap 1 2, swap 2 3} : Set S4)).toSubmonoid)).2
    ?_ hx
  rintro _ ⟨i, rfl⟩
  apply Subgroup.subset_closure
  fin_cases i
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

open Equiv in
lemma S4_cyc : Subgroup.closure ({finRotate 4, swap 0 1} : Set S4) = ⊤ := by
  rw [eq_top_iff, ← S4_adj, closure_le]
  have mc : finRotate 4 ∈ Subgroup.closure ({finRotate 4, swap 0 1} : Set S4) := Subgroup.subset_closure (by simp)
  have ms : swap 0 1 ∈ Subgroup.closure ({finRotate 4, swap 0 1} : Set S4) := Subgroup.subset_closure (by simp)
  have e1 : swap (1 : Fin 4) 2 = finRotate 4 * swap 0 1 * (finRotate 4)⁻¹ := by decide
  have e2 : swap (2 : Fin 4) 3 = finRotate 4 * swap 1 2 * (finRotate 4)⁻¹ := by decide
  have m1 : swap (1 : Fin 4) 2 ∈ Subgroup.closure ({finRotate 4, swap 0 1} : Set S4) :=
    e1 ▸ mul_mem (mul_mem mc ms) (inv_mem mc)
  have m2 : swap (2 : Fin 4) 3 ∈ Subgroup.closure ({finRotate 4, swap 0 1} : Set S4) :=
    e2 ▸ mul_mem (mul_mem mc m1) (inv_mem mc)
  rintro x (rfl | rfl | rfl)
  exacts [ms, m1, m2]

lemma S4_noncomm : ¬ ∃ g : S4, Subgroup.closure ({g} : Set S4) = ⊤ := by
  rintro ⟨g, hg⟩
  have : ∀ x : S4, x ∈ zpowers g := fun x => by
    rw [zpowers_eq_closure, hg]; trivial
  have comm : ∀ x y : S4, x * y = y * x := by
    intro x y
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (this x)
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (this y)
    exact (Commute.zpow_zpow_self g m n).eq
  exact absurd (comm (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

lemma S4_coatom (x : Fin 4) : IsCoatom (MulAction.stabilizer S4 x) := by
  constructor
  · intro h
    have key : ∀ x : Fin 4, ∃ g : S4, g x ≠ x := by decide
    obtain ⟨g, hg⟩ := key x
    exact hg (MulAction.mem_stabilizer_iff.1 (h ▸ mem_top g : g ∈ MulAction.stabilizer S4 x))
  · intro K hK
    obtain ⟨g, hgK, hg⟩ := SetLike.exists_of_lt hK
    have hz : g x ≠ x := fun h => hg (MulAction.mem_stabilizer_iff.2 h)
    have inK : ∀ h : S4, h x = x → h ∈ K := fun h hh =>
      hK.le (MulAction.mem_stabilizer_iff.2 hh)
    have m1 : Equiv.swap x (g x) ∈ K := by
      have h1 : Equiv.swap x (g x) * g ∈ K :=
        inK _ (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right])
      have := mul_mem h1 (inv_mem hgK)
      rwa [mul_inv_cancel_right] at this
    have mx : ∀ y, y ≠ x → Equiv.swap x y ∈ K := by
      intro y hy
      by_cases e : y = g x
      · exact e ▸ m1
      have h2 : Equiv.swap (g x) y ∈ K :=
        inK _ (Equiv.swap_apply_of_ne_of_ne (Ne.symm hz) (Ne.symm hy))
      have h3 : Equiv.swap (g x) y * Equiv.swap x (g x) * Equiv.swap (g x) y = Equiv.swap x y := by
        have key : ∀ x z y : Fin 4, z ≠ x → y ≠ x → y ≠ z →
            Equiv.swap z y * Equiv.swap x z * Equiv.swap z y = Equiv.swap x y := by decide
        exact key x (g x) y hz hy e
      exact h3 ▸ mul_mem (mul_mem h2 m1) h2
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, closure_le]
    rintro s ⟨a, b, hab, rfl⟩
    by_cases ha : a = x
    · exact ha ▸ mx b (ha ▸ hab.symm)
    by_cases hb : b = x
    · rw [Equiv.swap_comm]; exact hb ▸ mx a (hb ▸ hab)
    exact inK _ (Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb))

lemma S4_frattini : frattini S4 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_bot]
  apply Equiv.ext
  intro x
  have : g ∈ MulAction.stabilizer S4 x :=
    (show frattini S4 ≤ _ from Order.radical_le_coatom (S4_coatom x)) hg
  exact MulAction.mem_stabilizer_iff.1 this

lemma S4_derived : commutator S4 ⊔ Subgroup.closure (Set.range fun x : S4 => x ^ 2) =
    alternatingGroup (Fin 4) := by
  apply le_antisymm
  · refine sup_le ?_ ((closure_le _).2 ?_)
    · rw [commutator_def, commutator_le]
      intro a _ b _
      rw [Equiv.Perm.mem_alternatingGroup, commutatorElement_def, map_mul, map_mul, map_mul,
        map_inv, map_inv, mul_comm (Equiv.Perm.sign a), mul_inv_cancel_right, mul_inv_cancel]
    · rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, map_pow]
      exact Int.units_sq _
  · refine le_trans ?_ le_sup_right
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating, closure_le]
    intro s hs
    have h3 : s ^ 3 = 1 := by rw [← hs.orderOf]; exact pow_orderOf_eq_one s
    have : s = (s ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, h3, one_mul, pow_one]
    rw [this]
    exact Subgroup.subset_closure ⟨s ^ 2, rfl⟩

lemma C6_coatoms (H : AddSubgroup (ZMod 6)) :
    IsCoatom H ↔ H = AddSubgroup.closure {2} ∨ H = AddSubgroup.closure {3} := by
  have c2 : ∀ x : ZMod 6, x ∈ AddSubgroup.closure ({2} : Set (ZMod 6)) ↔ 3 * x = 0 := by
    intro x
    rw [AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      rw [mul_smul_comm, show (3 : ZMod 6) * 2 = 0 by decide, smul_zero]
    · intro h
      have key : ∀ x : ZMod 6, 3 * x = 0 → x = 0 ∨ x = 2 ∨ x = 4 := by decide
      rcases key x h with rfl | rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by decide⟩]
  have c3 : ∀ x : ZMod 6, x ∈ AddSubgroup.closure ({3} : Set (ZMod 6)) ↔ 2 * x = 0 := by
    intro x
    rw [AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      rw [mul_smul_comm, show (2 : ZMod 6) * 3 = 0 by decide, smul_zero]
    · intro h
      have key : ∀ x : ZMod 6, 2 * x = 0 → x = 0 ∨ x = 3 := by decide
      rcases key x h with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  have top : ∀ K : AddSubgroup (ZMod 6), (1 : ZMod 6) ∈ K → K = ⊤ := by
    intro K h
    rw [eq_top_iff]
    intro x _
    have := K.nsmul_mem h x.val
    rwa [nsmul_one, ZMod.natCast_zmod_val] at this
  have gen : ∀ K : AddSubgroup (ZMod 6), ∀ x ∈ K, ∀ y ∈ K, 3 * x ≠ 0 → 2 * y ≠ 0 → K = ⊤ := by
    intro K x hx y hy h3 h2
    apply top
    have key : ∀ x y : ZMod 6, 3 * x ≠ 0 → 2 * y ≠ 0 →
        ∃ m n : Fin 6, (m : ℕ) • x + (n : ℕ) • y = 1 := by decide
    obtain ⟨m, n, e⟩ := key x y h3 h2
    exact e ▸ add_mem (K.nsmul_mem hx _) (K.nsmul_mem hy _)
  have below : ∀ K : AddSubgroup (ZMod 6), K ≠ ⊤ →
      K ≤ AddSubgroup.closure {2} ∨ K ≤ AddSubgroup.closure {3} := by
    intro K hK
    by_contra h
    rw [not_or, SetLike.not_le_iff_exists, SetLike.not_le_iff_exists] at h
    obtain ⟨⟨x, hx, h3⟩, ⟨y, hy, h2⟩⟩ := h
    rw [c2] at h3
    rw [c3] at h2
    exact hK (gen K x hx y hy h3 h2)
  have m2 : AddSubgroup.closure ({2} : Set (ZMod 6)) ≠ ⊤ := fun h => by
    have := (c2 1).1 (h ▸ AddSubgroup.mem_top _)
    exact absurd this (by decide)
  have m3 : AddSubgroup.closure ({3} : Set (ZMod 6)) ≠ ⊤ := fun h => by
    have := (c3 1).1 (h ▸ AddSubgroup.mem_top _)
    exact absurd this (by decide)
  have n23 : ¬ AddSubgroup.closure ({2} : Set (ZMod 6)) ≤ AddSubgroup.closure {3} := fun h => by
    have := (c3 2).1 (h (AddSubgroup.subset_closure rfl))
    exact absurd this (by decide)
  have n32 : ¬ AddSubgroup.closure ({3} : Set (ZMod 6)) ≤ AddSubgroup.closure {2} := fun h => by
    have := (c2 3).1 (h (AddSubgroup.subset_closure rfl))
    exact absurd this (by decide)
  constructor
  · intro h
    rcases below H h.1 with h' | h'
    · exact Or.inl ((h'.eq_or_lt).resolve_right fun hl => m2 (h.2 _ hl))
    · exact Or.inr ((h'.eq_or_lt).resolve_right fun hl => m3 (h.2 _ hl))
  · rintro (rfl | rfl)
    · refine ⟨m2, fun K hK => ?_⟩
      by_contra hne
      rcases below K hne with h | h
      · exact hK.not_ge h
      · exact n23 (hK.le.trans h)
    · refine ⟨m3, fun K hK => ?_⟩
      by_contra hne
      rcases below K hne with h | h
      · exact n32 (hK.le.trans h)
      · exact hK.not_ge h

abbrev C6 := Multiplicative (ZMod 6)

lemma C6_gen (S : Set C6) (h : Multiplicative.ofAdd (1 : ZMod 6) ∈ Subgroup.closure S) :
    Subgroup.closure S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have key : ∀ x : C6, x = Multiplicative.ofAdd (1 : ZMod 6) ^ (Multiplicative.toAdd x).val := by
    decide
  rw [key x]
  exact pow_mem h _

lemma C6_ne (g : C6) (k : ℕ) (hg : g ^ k = 1) (hk : Multiplicative.ofAdd (1 : ZMod 6) ^ k ≠ 1) :
    Subgroup.closure ({g} : Set C6) ≠ ⊤ := by
  intro h
  have : Multiplicative.ofAdd (1 : ZMod 6) ∈ zpowers g := by
    rw [zpowers_eq_closure, h]; trivial
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 this
  apply hk
  rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]

open Equiv Multiplicative in
/-- tech.do-linear-algebra-over-fp.false-irredundant-sets-have-one-size.witness -/
theorem irredundant_sizes :
    (Irr ({ofAdd 1} : Finset C6) ∧ Irr ({ofAdd 2, ofAdd 3} : Finset C6) ∧
      ({ofAdd 1} : Finset C6).card = 1 ∧ ({ofAdd 2, ofAdd 3} : Finset C6).card = 2) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ S T : Finset G, Irr S → Irr T →
      S.card = T.card) ∧
    (Irr ({finRotate 4, swap 0 1} : Finset S4) ∧
      Irr ({swap 0 1, swap 1 2, swap 2 3} : Finset S4) ∧
      ({finRotate 4, swap 0 1} : Finset S4).card = 2 ∧
      ({swap 0 1, swap 1 2, swap 2 3} : Finset S4).card = 3 ∧
      Nat.card (Subgroup.closure ({swap 0 1, swap 2 3} : Set S4)) = 4) ∧
    ((∀ H : AddSubgroup (ZMod 6),
        IsCoatom H ↔ H = AddSubgroup.closure {2} ∨ H = AddSubgroup.closure {3}) ∧
      frattini C6 = ⊥ ∧ (∀ p : ℕ, p.Prime → ¬ ∀ x : C6, x ^ p = 1)) ∧
    (∃ e : ZMod 6 ≃+ ZMod 2 × ZMod 3, (∀ x : ZMod 6, e x = ((x.val : ZMod 2), (x.val : ZMod 3))) ∧
      e 3 = (1, 0) ∧ e 2 = (0, 2) ∧ e 1 = (1, 1)) ∧
    (frattini S4 = ⊥ ∧ (¬ ∀ a b : S4, a * b = b * a) ∧
      (commutator S4 ⊔ Subgroup.closure (Set.range fun x : S4 => x ^ 2)).index = 2) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (S T : Finset G), Irr S → Irr T → S.card = T.card) := by
  have i1 : Irr ({ofAdd 1} : Finset C6) := by
    refine irr_of_erase _ (C6_gen _ (Subgroup.subset_closure (by simp))) fun s hs => ?_
    rw [Finset.mem_singleton.1 hs, Finset.erase_singleton, Finset.coe_empty, Subgroup.closure_empty]
    intro h
    have : ofAdd (1 : ZMod 6) ∈ (⊥ : Subgroup C6) := h ▸ mem_top _
    exact absurd (mem_bot.1 this) (by decide)
  have i2 : Irr ({ofAdd 2, ofAdd 3} : Finset C6) := by
    have g : ofAdd (1 : ZMod 6) ∈
        Subgroup.closure ((({ofAdd 2, ofAdd 3}) : Finset C6) : Set C6) := by
      have e : ofAdd (1 : ZMod 6) = ofAdd (3 : ZMod 6) * (ofAdd (2 : ZMod 6))⁻¹ := by decide
      rw [e]
      exact mul_mem (Subgroup.subset_closure (by simp)) (inv_mem (Subgroup.subset_closure (by simp)))
    refine irr_of_erase _ (C6_gen _ g) fun s hs => ?_
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · rw [show ({ofAdd 2, ofAdd 3} : Finset C6).erase (ofAdd 2) = {ofAdd 3} by decide,
          Finset.coe_singleton]
        exact C6_ne _ 2 (by decide) (by decide)
      · rw [Finset.mem_singleton.1 hs,
          show ({ofAdd 2, ofAdd 3} : Finset C6).erase (ofAdd 3) = {ofAdd 2} by decide,
          Finset.coe_singleton]
        exact C6_ne _ 3 (by decide) (by decide)
  have j1 : Irr ({finRotate 4, swap 0 1} : Finset S4) := by
    refine irr_of_erase _ (by rw [Finset.coe_pair]; exact S4_cyc) fun s hs h => ?_
    rcases Finset.mem_insert.1 hs with rfl | hs
    · rw [show ({finRotate 4, swap 0 1} : Finset S4).erase (finRotate 4) = {swap 0 1} by decide,
        Finset.coe_singleton] at h
      exact S4_noncomm ⟨_, h⟩
    · rw [Finset.mem_singleton.1 hs,
        show ({finRotate 4, swap 0 1} : Finset S4).erase (swap 0 1) = {finRotate 4} by decide,
        Finset.coe_singleton] at h
      exact S4_noncomm ⟨_, h⟩
  have fix : ∀ (T : Finset S4) (x : Fin 4), (∀ t ∈ T, t x = x) → Subgroup.closure (T : Set S4) ≠ ⊤ := by
    intro T x hT h
    have : Subgroup.closure (T : Set S4) ≤ MulAction.stabilizer S4 x :=
      (closure_le _).2 fun t ht => MulAction.mem_stabilizer_iff.2 (hT t ht)
    rw [h] at this
    exact (S4_coatom x).1 (top_unique this)
  have v4 : ∀ x ∈ Subgroup.closure ({swap 0 1, swap 2 3} : Set S4),
      x ∈ ({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset S4) := by
    intro x hx
    induction hx using closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl <;> simp
    | one => simp
    | mul y z _ _ hy hz =>
      have key : ∀ y ∈ ({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset S4),
          ∀ z ∈ ({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset S4),
          y * z ∈ ({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset S4) := by decide
      exact key y hy z hz
    | inv y _ hy =>
      have key : ∀ y ∈ ({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset S4),
          y⁻¹ ∈ ({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset S4) := by decide
      exact key y hy
  have j2 : Irr ({swap 0 1, swap 1 2, swap 2 3} : Finset S4) := by
    refine irr_of_erase _ (by
      rw [Finset.coe_insert, Finset.coe_pair]; exact S4_adj) fun s hs => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact fix _ 0 (by decide)
    · rw [show ({swap 0 1, swap 1 2, swap 2 3} : Finset S4).erase (swap 1 2) =
        {swap 0 1, swap 2 3} by decide, Finset.coe_pair]
      intro h
      exact absurd (v4 (swap 1 2) (h ▸ mem_top _)) (by decide)
    · exact fix _ 3 (by decide)
  have k4 : Nat.card (Subgroup.closure ({swap 0 1, swap 2 3} : Set S4)) = 4 := by
    have e : (Subgroup.closure ({swap 0 1, swap 2 3} : Set S4) : Set S4) =
        (({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset S4) : Set S4) := by
      apply Set.Subset.antisymm
      · exact v4
      · intro x hx
        have m1 : swap 0 1 ∈ Subgroup.closure ({swap 0 1, swap 2 3} : Set S4) := Subgroup.subset_closure (by simp)
        have m2 : swap 2 3 ∈ Subgroup.closure ({swap 0 1, swap 2 3} : Set S4) := Subgroup.subset_closure (by simp)
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [one_mem _, m1, m2, mul_mem m1 m2]
    change Nat.card (Subgroup.closure ({swap 0 1, swap 2 3} : Set S4) : Set S4) = 4
    rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  have d1 : ({ofAdd 2, ofAdd 3} : Finset C6).card = 2 := by decide
  refine ⟨⟨i1, i2, rfl, d1⟩, ?_, ⟨j1, j2, by decide, by decide, k4⟩,
    ⟨C6_coatoms, ?_, ?_⟩, ?_, ⟨S4_frattini, ?_, ?_⟩, ?_⟩
  · intro G _ _ h S T hS hT
    exact irr_card_small h S T hS hT
  · rw [eq_bot_iff]
    intro g hg
    have co : ∀ (A : AddSubgroup (ZMod 6)), IsCoatom A → g ∈ AddSubgroup.toSubgroup A := by
      intro A hA
      have : IsCoatom (AddSubgroup.toSubgroup A) :=
        (OrderIso.isCoatom_iff (AddSubgroup.toSubgroup (A := ZMod 6)) A).2 hA
      exact (show frattini C6 ≤ _ from Order.radical_le_coatom this) hg
    have h2 : toAdd g ∈ AddSubgroup.closure ({2} : Set (ZMod 6)) :=
      co _ ((C6_coatoms _).2 (Or.inl rfl))
    have h3 : toAdd g ∈ AddSubgroup.closure ({3} : Set (ZMod 6)) :=
      co _ ((C6_coatoms _).2 (Or.inr rfl))
    rw [AddSubgroup.mem_closure_singleton] at h2 h3
    obtain ⟨m, hm⟩ := h2
    obtain ⟨n, hn⟩ := h3
    have a : 3 * toAdd g = 0 := by
      rw [← hm, mul_smul_comm, show (3 : ZMod 6) * 2 = 0 by decide, smul_zero]
    have b : 2 * toAdd g = 0 := by
      rw [← hn, mul_smul_comm, show (2 : ZMod 6) * 3 = 0 by decide, smul_zero]
    have key : ∀ x : ZMod 6, 3 * x = 0 → 2 * x = 0 → x = 0 := by decide
    rw [mem_bot]
    exact toAdd_eq_zero.1 (key _ a b)
  · intro p hp h
    have h1 := orderOf_dvd_of_pow_eq_one (h (ofAdd 1))
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h1
    have a : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (dvd_trans (by norm_num) h1)
    have b : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (dvd_trans (by norm_num) h1)
    omega
  · let e : ZMod 6 ≃+ ZMod 2 × ZMod 3 :=
      (ZMod.chineseRemainder (m := 2) (n := 3) (by norm_num)).toAddEquiv
    have he : ∀ x : ZMod 6, e x = ((x.val : ZMod 2), (x.val : ZMod 3)) := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      change (ZMod.chineseRemainder (m := 2) (n := 3) (by norm_num)) (x.val : ZMod 6) = _
      rw [map_natCast]
      rfl
    refine ⟨e, he, ?_, ?_, ?_⟩ <;> rw [he] <;> decide
  · intro h
    exact absurd (h (swap 0 1) (swap 1 2)) (by decide)
  · rw [S4_derived, alternatingGroup.index_eq_two]
  · intro h
    have := h C6 _ _ i1 i2
    rw [d1] at this
    exact absurd this (by decide)

/-! ### Squaring, fibres, cosets -/

/-- tech.fibres-are-cosets.false-squaring-has-equal-fibres.witness -/
theorem squaring_unequal_fibres :
    (Finset.univ.filter (fun x : Equiv.Perm (Fin 3) => x * x = 1) =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}) ∧
    (finRotate 3 * finRotate 3 = (finRotate 3)⁻¹ ∧ (finRotate 3)⁻¹ * (finRotate 3)⁻¹ = finRotate 3) ∧
    (Nat.card {x : Equiv.Perm (Fin 3) // x * x = 1} = 4 ∧
      Nat.card {x : Equiv.Perm (Fin 3) // x * x = finRotate 3} = 1 ∧
      Nat.card {x : Equiv.Perm (Fin 3) // x * x = (finRotate 3)⁻¹} = 1) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ a : G, (∃ x : G, x * x = a) →
      Nat.card {x : G // x * x = a} = Nat.card {x : G // x * x = 1}) ∧
    ((Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 2 = (finRotate 3)⁻¹ ∧
      orderOf ((finRotate 3)⁻¹) = 3) ∧
    (¬ ∃ K : Subgroup (Equiv.Perm (Fin 3)), (K : Set (Equiv.Perm (Fin 3))) = {x | x * x = 1}) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], ∀ a b : G, (∃ x : G, x * x = a) → (∃ x : G, x * x = b) →
      Nat.card {x : G // x * x = a} = Nat.card {x : G // x * x = b}) := by
  have c1 : Nat.card {x : Equiv.Perm (Fin 3) // x * x = 1} = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c2 : Nat.card {x : Equiv.Perm (Fin 3) // x * x = finRotate 3} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨by decide, by decide, ⟨c1, c2, by rw [Nat.card_eq_fintype_card]; decide⟩, ?_, ?_, ?_, ?_⟩
  · rintro G _ _ hG a ⟨y, rfl⟩
    have hc := comm_of_card_lt_six (G := G) hG
    have key : ∀ x z : G, (x * z) * (x * z) = (x * x) * (z * z) := by
      intro x z
      rw [mul_assoc, ← mul_assoc z, hc z x, mul_assoc x z, ← mul_assoc]
    symm
    refine Nat.card_congr ((Equiv.mulLeft y).subtypeEquiv fun x => ?_)
    rw [Equiv.coe_mulLeft, key, mul_eq_left]
  · refine ⟨by decide, ?_⟩
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime ?_ (by decide)
    decide
  · rintro ⟨K, hK⟩
    have h1 : Nat.card K = 4 := by
      change Nat.card (K : Set (Equiv.Perm (Fin 3))) = 4
      rw [hK]; exact c1
    have := K.card_subgroup_dvd_card
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at this
    exact absurd this (by decide)
  · intro h
    have := h (Equiv.Perm (Fin 3)) 1 (finRotate 3) ⟨1, one_mul _⟩ ⟨(finRotate 3)⁻¹, by decide⟩
    rw [c1, c2] at this
    omega

/-- tech.fibres-are-cosets.false-every-fibre-is-non-empty.witness -/
theorem empty_fibre :
    (Nat.card {x : Multiplicative (ZMod 2) // x ^ 2 = 1} = 2 ∧
      Nat.card {x : Multiplicative (ZMod 2) // x ^ 2 = Multiplicative.ofAdd 1} = 0) ∧
    (∀ (G : Type) [CommGroup G] [Subsingleton G], ∀ n : ℕ, ∀ a : G,
      Nat.card {x : G // x ^ n = a} = Nat.card {x : G // x ^ n = 1}) ∧
    (∀ (A : Type) [CommGroup A] [Finite A], ∀ n : ℕ,
      (Set.range fun x : A => x ^ n).ncard * Nat.card {x : A // x ^ n = 1} = Nat.card A ∧
      ((∀ a : A, ∃! x : A, x ^ n = a) ∨ ∃ a : A, ∀ x : A, x ^ n ≠ a)) ∧
    ¬ (∀ (A : Type) [CommGroup A] [Finite A] (n : ℕ), 1 ≤ n → ∀ a : A,
      Nat.card {x : A // x ^ n = a} = Nat.card {x : A // x ^ n = 1}) := by
  have c1 : Nat.card {x : Multiplicative (ZMod 2) // x ^ 2 = 1} = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c2 : Nat.card {x : Multiplicative (ZMod 2) // x ^ 2 = Multiplicative.ofAdd 1} = 0 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨c1, c2⟩, ?_, ?_, ?_⟩
  · intro G _ _ n a
    rw [Subsingleton.elim a 1]
  · intro A _ _ n
    constructor
    · have h1 := card_eq_card_quotient_mul_card_subgroup (powMonoidHom n : A →* A).ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (powMonoidHom n : A →* A)).toEquiv]
        at h1
      exact h1.symm
    · by_cases h : Function.Injective fun x : A => x ^ n
      · left
        intro a
        obtain ⟨x, hx⟩ := Finite.surjective_of_injective h a
        exact ⟨x, hx, fun y hy => h (hy.trans hx.symm)⟩
      · right
        have : ¬ Function.Surjective fun x : A => x ^ n := fun hs =>
          h (Finite.injective_iff_surjective.2 hs)
        simpa [Function.Surjective] using this
  · intro h
    have := h (Multiplicative (ZMod 2)) 2 (by norm_num) (Multiplicative.ofAdd 1)
    rw [c1, c2] at this
    omega

/-- tech.fibres-are-cosets.false-a-right-coset-of-the-stabiliser.witness -/
theorem right_coset_of_source_stabiliser :
    let h : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let G1 : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter fun g => g 0 = 0
    let G2 : Finset (Equiv.Perm (Fin 3)) := Finset.univ.filter fun g => g 1 = 1
    h 0 = 1 ∧ G1 = {1, Equiv.swap 1 2} ∧
    Finset.univ.filter (fun g : Equiv.Perm (Fin 3) => g 0 = 1) = {h, finRotate 3} ∧
    G1.image (· * h) = {h, (finRotate 3)⁻¹} ∧
    (finRotate 3)⁻¹ 0 = 2 ∧
    (∀ k : Equiv.Perm (Fin 3), G1.image (· * k) ≠ {h, finRotate 3}) ∧
    (G2 = {1, Equiv.swap 0 2} ∧ G2.image (· * h) = {h, finRotate 3}) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] (x y : X) (k : G), k • x = y → ∀ g : G,
      (g • x = y ↔ k⁻¹ * g ∈ MulAction.stabilizer G x) ∧
      (g • x = y ↔ g * k⁻¹ ∈ MulAction.stabilizer G y)) ∧
    (∀ (G X : Type) [Group G] [MulAction G X], (∀ a b : G, a * b = b * a) ∨
        (Finite G ∧ Nat.card G < 6) → ∀ (x y : X) (k : G), k • x = y →
      {g : G | g • x = y} = (fun s => s * k) '' (MulAction.stabilizer G x : Set G)) ∧
    ¬ (∀ (G X : Type) [Group G] [MulAction G X] (x y : X) (k : G), k • x = y →
      {g : G | g • x = y} = (fun s => s * k) '' (MulAction.stabilizer G x : Set G)) := by
  intro h G1 G2
  have side : ∀ (G X : Type) [Group G] [MulAction G X] (x y : X) (k : G), k • x = y → ∀ g : G,
      (g • x = y ↔ k⁻¹ * g ∈ MulAction.stabilizer G x) ∧
      (g • x = y ↔ g * k⁻¹ ∈ MulAction.stabilizer G y) := by
    intro G X _ _ x y k hk g
    subst hk
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
      inv_smul_eq_iff, inv_smul_smul]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have img : G1.image (· * h) = {h, (finRotate 3)⁻¹} := by decide
  refine ⟨by decide, by decide, by decide, img, by decide, by decide, ⟨by decide, by decide⟩,
    side, ?_, ?_⟩
  · intro G X _ _ hG x y k hk
    have hc : ∀ a b : G, a * b = b * a := by
      rcases hG with hc | ⟨_, hlt⟩
      · exact hc
      · exact comm_of_card_lt_six hlt
    ext g
    rw [Set.mem_setOf_eq, (side G X x y k hk g).1]
    constructor
    · intro hg
      refine ⟨k⁻¹ * g, hg, ?_⟩
      change k⁻¹ * g * k = g
      rw [hc _ k, mul_inv_cancel_left]
    · rintro ⟨s, hs, rfl⟩
      change k⁻¹ * (s * k) ∈ _
      rw [hc s k, inv_mul_cancel_left]
      exact hs
  · intro H
    have e := H (Equiv.Perm (Fin 3)) (Fin 3) 0 1 h (by decide)
    have m : finRotate 3 ∈ {g : Equiv.Perm (Fin 3) | g • (0 : Fin 3) = 1} := by
      change finRotate 3 0 = 1
      decide
    rw [e] at m
    obtain ⟨s, hs, es⟩ := m
    have : finRotate 3 ∈ G1.image (· * h) :=
      Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩, es⟩
    rw [img] at this
    revert this
    decide

end Arche.Lessons.Sol.L8.B40
