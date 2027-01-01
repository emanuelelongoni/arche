import Mathlib
import Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout

/-!
Certificates for the worked solutions of exercises 7 to 14 on primary decomposition.
-/

namespace Arche.Lessons.Sol.L4.B3

open CommGroup
open Arche.Lessons.Astra.AbelianPrimaryDecomposition1.Bezout

/-! ### Exercise 7 -/

abbrev A7 := Multiplicative (ZMod 2 × ZMod 4 × ZMod 3 × ZMod 9)
abbrev P7 := Multiplicative (ZMod 2 × ZMod 4)
abbrev Q7 := Multiplicative (ZMod 3 × ZMod 9)

lemma ord_iff {M : Type*} [Monoid M] [Finite M] (x : M) (n : ℕ) (hn : 0 < n) :
    orderOf x = n ↔ x ^ n = 1 ∧ ∀ m < n, 0 < m → x ^ m ≠ 1 :=
  orderOf_eq_iff hn

lemma count_ord {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] (n : ℕ) (hn : 0 < n) (k : ℕ)
    (h : (Finset.univ.filter fun x : M => x ^ n = 1 ∧ ∀ m < n, 0 < m → x ^ m ≠ 1).card = k) :
    Nat.card {x : M // orderOf x = n} = k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← h]
  congr 1
  ext x
  simp [ord_iff x n hn]

set_option maxRecDepth 20000 in
/-- x.grp.abelian.primary-decomposition.07.solution -/
theorem exercise07 :
    Nat.card A7 = 216 ∧
    (∀ a : A7, a ∈ primaryComponent A7 2 ↔ a.toAdd.2.2.1 = 0 ∧ a.toAdd.2.2.2 = 0) ∧
    (∀ a : A7, a ∈ primaryComponent A7 3 ↔ a.toAdd.1 = 0 ∧ a.toAdd.2.1 = 0) ∧
    Nat.card (primaryComponent A7 2) = 8 ∧ Nat.card (primaryComponent A7 3) = 27 ∧
    (∀ a : A7, ∃! bc : primaryComponent A7 2 × primaryComponent A7 3,
      a = (bc.1 : A7) * (bc.2 : A7)) ∧
    (∀ (b : primaryComponent A7 2) (c : primaryComponent A7 3),
      orderOf ((b : A7) * (c : A7)) = orderOf (b : A7) * orderOf (c : A7)) ∧
    Nat.card {b : P7 // orderOf b = 2} = 3 ∧ Nat.card {b : P7 // orderOf b = 4} = 4 ∧
    Nat.card {c : Q7 // orderOf c = 3} = 8 ∧ Nat.card {c : Q7 // orderOf c = 9} = 18 ∧
    Nat.card {a : A7 // orderOf a = 6} = 24 ∧ Nat.card {a : A7 // orderOf a = 36} = 72 := by
  have h216 : ∀ a : A7, a ^ 216 = 1 := by
    intro a
    have : Nat.card A7 = 216 := by rw [Nat.card_eq_fintype_card]; rfl
    rw [← this]; exact pow_card_eq_one'
  have key2 : ∀ a : A7, a ^ 8 = 1 ↔ a.toAdd.2.2.1 = 0 ∧ a.toAdd.2.2.2 = 0 := by decide
  have key3 : ∀ a : A7, a ^ 27 = 1 ↔ a.toAdd.1 = 0 ∧ a.toAdd.2.1 = 0 := by decide
  have comp : ∀ (p q m : ℕ), Nat.Coprime p m → 216 = p ^ q * m → p.Prime →
      ∀ a : A7, a ∈ primaryComponent A7 p ↔ a ^ (p ^ q) = 1 := by
    intro p q m hcop h hp a
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun ha => ?_, fun ha => mem_primaryComponent.mpr ⟨_, ha⟩⟩
    obtain ⟨k, hk⟩ := mem_primaryComponent_iff_orderOf.mp ha
    rw [← orderOf_dvd_iff_pow_eq_one]
    have hd : orderOf a ∣ p ^ q * m := h ▸ orderOf_dvd_of_pow_eq_one (h216 a)
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ hd
    rw [hk]
    exact hcop.pow_left _
  have m2 : ∀ a : A7, a ∈ primaryComponent A7 2 ↔ a.toAdd.2.2.1 = 0 ∧ a.toAdd.2.2.2 = 0 :=
    fun a => (comp 2 3 27 (by norm_num) (by norm_num) Nat.prime_two a).trans (key2 a)
  have m3 : ∀ a : A7, a ∈ primaryComponent A7 3 ↔ a.toAdd.1 = 0 ∧ a.toAdd.2.1 = 0 :=
    fun a => (comp 3 3 8 (by norm_num) (by norm_num) Nat.prime_three a).trans (key3 a)
  have card2 : Nat.card (primaryComponent A7 2) = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight m2), Nat.card_eq_fintype_card]
    decide
  have card3 : Nat.card (primaryComponent A7 3) = 27 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight m3), Nat.card_eq_fintype_card]
    decide
  refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, m2, m3, card2, card3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have surj : Function.Surjective
        (fun bc : primaryComponent A7 2 × primaryComponent A7 3 => (bc.1 : A7) * (bc.2 : A7)) := by
      intro a
      have : ∀ a : A7, ∃ b c : A7, (b.toAdd.2.2.1 = 0 ∧ b.toAdd.2.2.2 = 0) ∧
          (c.toAdd.1 = 0 ∧ c.toAdd.2.1 = 0) ∧ b * c = a := by
        intro a
        refine ⟨Multiplicative.ofAdd (a.toAdd.1, a.toAdd.2.1, 0, 0),
          Multiplicative.ofAdd (0, 0, a.toAdd.2.2.1, a.toAdd.2.2.2), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
        apply Multiplicative.toAdd.injective
        simp [Prod.ext_iff]
      obtain ⟨b, c, hb, hc, h⟩ := this a
      exact ⟨(⟨b, (m2 b).mpr hb⟩, ⟨c, (m3 c).mpr hc⟩), h⟩
    have bij := (Nat.bijective_iff_surjective_and_card _).mpr ⟨surj, by
      rw [Nat.card_prod, card2, card3, Nat.card_eq_fintype_card]; rfl⟩
    intro a
    obtain ⟨x, hx⟩ := bij.2 a
    exact ⟨x, hx.symm, fun y hy => bij.1 (hy.symm.trans hx.symm)⟩
  · intro b c
    obtain ⟨j, hj⟩ := mem_primaryComponent_iff_orderOf.mp b.2
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨k, hk⟩ := mem_primaryComponent_iff_orderOf.mp c.2
    apply (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime
    rw [hj, hk]
    exact Nat.Coprime.pow _ _ (by norm_num)
  · exact count_ord 2 (by norm_num) 3 (by decide)
  · exact count_ord 4 (by norm_num) 4 (by decide)
  · exact count_ord 3 (by norm_num) 8 (by decide)
  · exact count_ord 9 (by norm_num) 18 (by decide)
  · exact count_ord 6 (by norm_num) 24 (by decide +kernel)
  · exact count_ord 36 (by norm_num) 72 (by decide +kernel)

/-! ### Common lemmas on primary components -/

section Common

variable {A : Type*} [CommGroup A] [Finite A]

omit [Finite A] in
lemma extend {s t : Finset ℕ} {a : A} {f : ℕ → A} (h : Pieces s f a) (hst : s ⊆ t)
    (ht : ∀ p ∈ t, p.Prime) : Pieces t f a := by
  refine ⟨fun p hp => ⟨ht p hp, ?_⟩, fun p hp => h.2.1 p (fun c => hp (hst c)), ?_⟩
  · by_cases c : p ∈ s
    · exact (h.1 p c).2
    · rw [h.2.1 p c]; exact Subgroup.one_mem _
  · exact (Finset.prod_subset hst (fun p _ hn => h.2.1 p hn)).symm.trans h.2.2

/-- The product map from the components over any set of primes containing those of `|A|`. -/
lemma prod_bij (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : (Nat.card A).primeFactors ⊆ s) :
    ∃ μ : ((p : s) → primaryComponent A p.val) ≃* A, ∀ x, μ x = ∏ p : s, (x p : A) := by
  let m : ((p : s) → primaryComponent A p.val) →* A :=
    { toFun := fun x => ∏ p : s, (x p : A)
      map_one' := by simp
      map_mul' := fun x y => by simp [Finset.prod_mul_distrib] }
  let ext (x : (p : s) → primaryComponent A p.val) (p : ℕ) : A :=
    if h : p ∈ s then (x ⟨p, h⟩ : A) else 1
  have hx (x) : Pieces s (ext x) (m x) := by
    refine ⟨fun p hp => ⟨hs p hp, by simp [ext, hp]⟩, fun p hp => by simp [ext, hp], ?_⟩
    show ∏ p ∈ s, ext x p = ∏ p : s, (x p : A)
    rw [← Finset.prod_coe_sort s]
    exact Finset.prod_congr rfl (fun p _ => by simp [ext])
  have inj : Function.Injective m := by
    intro x y he
    have e := unique (hx x) (show Pieces s (ext y) (m x) by rw [he]; exact hx y)
    funext p
    apply Subtype.ext
    simpa [ext, p.2] using congrFun e p.val
  have sur : Function.Surjective m := by
    intro a
    obtain ⟨f, hf, _⟩ := internal a
    have hf' := extend hf ht hs
    refine ⟨fun p => ⟨f p.val, (hf'.1 p.val p.2).2⟩, ?_⟩
    show ∏ p : s, f p.val = a
    rw [Finset.prod_coe_sort s f]
    exact hf'.2.2
  exact ⟨MulEquiv.ofBijective m ⟨inj, sur⟩, fun _ => rfl⟩

lemma prime_of_mem_primeFactors {n p : ℕ} (h : p ∈ n.primeFactors) : p.Prime :=
  (Nat.mem_primeFactors.mp h).1

end Common

/-! ### Exercise 8 -/

lemma mem_of_coprime_prod {P Q : Type*} [Group P] [Group Q] [Finite P] [Finite Q]
    (h : Nat.Coprime (Nat.card P) (Nat.card Q)) (H : Subgroup (P × Q)) {a : P} {b : Q}
    (hab : (a, b) ∈ H) : (a, 1) ∈ H ∧ (1, b) ∈ H := by
  have key : (a, (1 : Q)) ∈ H := by
    have c : Nat.Coprime (Nat.card Q) (orderOf a) :=
      (h.symm).coprime_dvd_right (orderOf_dvd_natCard a)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime c
    have := H.pow_mem (H.pow_mem hab (Nat.card Q)) m
    simpa [Prod.pow_mk, pow_card_eq_one', hm] using this
  refine ⟨key, ?_⟩
  have := H.mul_mem (H.inv_mem key) hab
  simpa using this

lemma prod_comap {P Q : Type*} [Group P] [Group Q] [Finite P] [Finite Q]
    (h : Nat.Coprime (Nat.card P) (Nat.card Q)) (H : Subgroup (P × Q)) :
    H = (H.comap (MonoidHom.inl P Q)).prod (H.comap (MonoidHom.inr P Q)) := by
  ext ⟨a, b⟩
  simp only [Subgroup.mem_prod, Subgroup.mem_comap, MonoidHom.inl_apply, MonoidHom.inr_apply]
  refine ⟨mem_of_coprime_prod h H, fun ⟨x, y⟩ => ?_⟩
  simpa using H.mul_mem x y

abbrev C (n : ℕ) := Multiplicative (ZMod n)

lemma card_C (n : ℕ) [NeZero n] : Nat.card (C n) = n :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)

lemma bot_or_top {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (h : Nat.card G = p)
    (H : Subgroup G) : H = ⊥ ∨ H = ⊤ :=
  H.eq_bot_or_eq_top_of_prime_card (hp := by rw [h]; infer_instance)

/-- x.grp.abelian.primary-decomposition.08.solution -/
theorem exercise08 :
    (∀ (A : Type*) [CommGroup A] [Finite A] (H : Subgroup A),
      (∀ a ∈ H, ∃! f : ℕ → A, Pieces (Nat.card A).primeFactors f a ∧ ∀ p, f p ∈ H) ∧
      (∀ f : ℕ → A, (∀ p, f p ∈ H) → ∏ p ∈ (Nat.card A).primeFactors, f p ∈ H) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card A → ¬ p ∣ Nat.card H → H ⊓ primaryComponent A p = ⊥)) ∧
    (∃ H : Subgroup (C 2 × C 2),
      (∀ g, g ∈ H ↔ g = 1 ∨ g = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)) ∧
      ∀ (H₁ H₂ : Subgroup (C 2)), H ≠ H₁.prod H₂) ∧
    ((∀ z : C 4 × C 3, (z ∈ primaryComponent (C 4 × C 3) 2 ↔ z.2 = 1) ∧
        (z ∈ primaryComponent (C 4 × C 3) 3 ↔ z.1 = 1)) ∧
      ∀ H : Subgroup (C 4 × C 3), ∃ (H₁ : Subgroup (C 4)) (H₂ : Subgroup (C 3)),
        H = H₁.prod H₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ H
    refine ⟨fun a ha => ?_, fun f hf => Subgroup.prod_mem _ (fun p _ => hf p), ?_⟩
    · have : ∃ f : ℕ → A, Pieces (Nat.card A).primeFactors f a ∧ ∀ p, f p ∈ H := by
        rcases eq_or_lt_of_le (show 1 ≤ Nat.card A from Nat.card_pos) with he | hl
        · have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp he.symm).1
          refine ⟨fun _ => 1, ⟨fun p hp => ?_, fun _ _ => rfl, ?_⟩, fun _ => H.one_mem⟩
          · rw [← he] at hp; simp at hp
          · exact Subsingleton.elim _ _
        · obtain ⟨c, hc⟩ := coefficients _ hl
          refine ⟨_, decompose hc a pow_card_eq_one', fun p => ?_⟩
          unfold split
          split_ifs
          · exact H.zpow_mem ha _
          · exact H.one_mem
      obtain ⟨f, hf, hH⟩ := this
      exact ⟨f, ⟨hf, hH⟩, fun g hg => unique hg.1 hf⟩
    · intro p hp _ hn
      have : Fact p.Prime := ⟨hp⟩
      rw [eq_bot_iff]
      rintro x ⟨hxH, hx⟩
      obtain ⟨k, hk⟩ := mem_primaryComponent_iff_orderOf.mp hx
      have hd : p ^ k ∣ Nat.card H := hk ▸ H.orderOf_dvd_natCard hxH
      cases k with
      | zero => simpa using orderOf_eq_one_iff.mp (by simpa using hk)
      | succ k => exact absurd ((dvd_pow_self p k.succ_ne_zero).trans hd) hn
  · let t : C 2 × C 2 := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    have tt : t * t = 1 := by decide
    let H : Subgroup (C 2 × C 2) :=
      { carrier := {g | g = 1 ∨ g = t}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro a b (rfl | rfl) (rfl | rfl)
          · exact Or.inl (one_mul _)
          · exact Or.inr (one_mul _)
          · exact Or.inr (mul_one _)
          · exact Or.inl tt
        inv_mem' := by
          rintro a (rfl | rfl)
          · exact Or.inl inv_one
          · exact Or.inr (inv_eq_of_mul_eq_one_left tt) }
    refine ⟨H, fun g => Iff.rfl, fun H₁ H₂ he => ?_⟩
    have ht : t ∈ H₁.prod H₂ := he ▸ (Or.inr rfl : t ∈ H)
    have h1 : (t.1, (1 : C 2)) ∈ H := he ▸ Subgroup.mem_prod.mpr ⟨ht.1, H₂.one_mem⟩
    have : (t.1, (1 : C 2)) = 1 ∨ (t.1, (1 : C 2)) = t := h1
    revert this
    decide
  · intro z
    have c4 : ∀ x : C 4, x ^ 4 = 1 := by decide
    have c3 : ∀ x : C 3, x ^ 3 = 1 := by decide
    have o4 : ∀ x : C 4, orderOf x ∣ 2 ^ 2 := fun x => orderOf_dvd_of_pow_eq_one (c4 x)
    have o3 : ∀ x : C 3, orderOf x ∣ 3 := fun x => orderOf_dvd_of_pow_eq_one (c3 x)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    constructor
    · constructor
      · intro hz
        obtain ⟨k, hk⟩ := mem_primaryComponent_iff_orderOf.mp hz
        have h2 : orderOf z.2 ∣ 2 ^ k := hk ▸ orderOf_dvd_of_pow_eq_one
          (congrArg Prod.snd (pow_orderOf_eq_one z))
        exact orderOf_eq_one_iff.mp
          (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_left k (by norm_num)) h2 (o3 _))
      · intro h
        refine mem_primaryComponent.mpr ⟨2, Prod.ext (c4 _) ?_⟩
        show z.2 ^ (2 ^ 2) = 1
        rw [h, one_pow]
    · constructor
      · intro hz
        obtain ⟨k, hk⟩ := mem_primaryComponent_iff_orderOf.mp hz
        have h1 : orderOf z.1 ∣ 3 ^ k := hk ▸ orderOf_dvd_of_pow_eq_one
          (congrArg Prod.fst (pow_orderOf_eq_one z))
        exact orderOf_eq_one_iff.mp
          (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow k 2 (by norm_num)) h1 (o4 _))
      · intro h
        refine mem_primaryComponent.mpr ⟨1, Prod.ext ?_ (by simpa using c3 _)⟩
        show z.1 ^ (3 ^ 1) = 1
        rw [h, one_pow]
  · intro H
    exact ⟨_, _, prod_comap (by rw [card_C, card_C]; norm_num) H⟩

/-! ### Exercise 9 -/

lemma card_ker_eq_index {A : Type*} [CommGroup A] [Finite A] (n : ℕ) :
    Nat.card (powMonoidHom n : A →* A).ker = (powMonoidHom n : A →* A).range.index := by
  have h1 := Subgroup.card_mul_index (powMonoidHom n : A →* A).ker
  rw [Subgroup.index_ker] at h1
  have h2 := Subgroup.card_mul_index (powMonoidHom n : A →* A).range
  rw [mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)

lemma cyclic_ker_quot (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] (n : ℕ) :
    Nonempty ((powMonoidHom n : G →* G).ker ≃* G ⧸ (powMonoidHom n : G →* G).range) :=
  ⟨mulEquivOfCyclicCardEq ((card_ker_eq_index n).trans (Subgroup.index_eq_card _))⟩

lemma ker_quot (A : Type*) [CommGroup A] [Finite A] (n : ℕ) :
    Nonempty ((powMonoidHom n : A →* A).ker ≃* A ⧸ (powMonoidHom n : A →* A).range) := by
  obtain ⟨ι, _, m, hm, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  let P := (i : ι) → C (m i)
  have key : Nonempty ((powMonoidHom n : P →* P).ker ≃* P ⧸ (powMonoidHom n : P →* P).range) := by
    have f (i : ι) := Classical.choice (cyclic_ker_quot (C (m i)) n)
    have e1 : (powMonoidHom n : P →* P).ker ≃*
        ((i : ι) → (powMonoidHom n : C (m i) →* C (m i)).ker) :=
      { toFun := fun x i => ⟨x.1 i, congrFun (show x.1 ^ n = 1 from x.2) i⟩
        invFun := fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let q : P →* ((i : ι) → C (m i) ⧸ (powMonoidHom n : C (m i) →* C (m i)).range) :=
      { toFun := fun x i => QuotientGroup.mk' _ (x i)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have qs : Function.Surjective q := by
      intro y
      choose x hx using fun i => QuotientGroup.mk'_surjective _ (y i)
      exact ⟨x, funext hx⟩
    have qk : (powMonoidHom n : P →* P).range = q.ker := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        funext i
        exact (QuotientGroup.eq_one_iff _).mpr ⟨y i, rfl⟩
      · intro h
        have h' : ∀ i, ∃ y : C (m i), y ^ n = x i := fun i =>
          (QuotientGroup.eq_one_iff _).mp (congrFun h i)
        choose y hy using h'
        exact ⟨y, funext hy⟩
    exact ⟨e1.trans ((MulEquiv.piCongrRight f).trans
      ((QuotientGroup.quotientKerEquivOfSurjective q qs).symm.trans
        (QuotientGroup.quotientMulEquivOfEq qk.symm)))⟩
  obtain ⟨k⟩ := key
  have hk : (powMonoidHom n : A →* A).ker.map (e : A →* P) = (powMonoidHom n : P →* P).ker := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show (e y) ^ n = 1
      rw [← map_pow, show y ^ n = 1 from hy, map_one]
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      show (e.symm x) ^ n = 1
      rw [← map_pow, show x ^ n = 1 from hx, map_one]
  have hr : (powMonoidHom n : A →* A).range.map (e : A →* P) = (powMonoidHom n : P →* P).range := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨e z, (map_pow e z n).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(e.symm z) ^ n, ⟨_, rfl⟩, by simp [map_pow]⟩
  exact ⟨(e.subgroupMap _).trans ((MulEquiv.subgroupCongr hk).trans
    (k.trans (QuotientGroup.congr _ _ e hr).symm))⟩

/-- x.grp.abelian.primary-decomposition.09.solution -/
theorem exercise09 :
    ((powMonoidHom 2 : Multiplicative ℤ →* _).ker = ⊥ ∧
      (powMonoidHom 2 : Multiplicative ℤ →* _).range ≠ ⊤ ∧
      (∀ x : Multiplicative ℤ, x ∈ (powMonoidHom 2 : Multiplicative ℤ →* _).range ↔
        Even x.toAdd) ∧
      (powMonoidHom 2 : Multiplicative ℤ →* _).range.index = 2 ∧
      Nat.card (powMonoidHom 2 : Multiplicative ℤ →* _).ker = 1) ∧
    ((powMonoidHom 2 : ℂˣ →* ℂˣ).ker ≠ ⊥ ∧ (-1 : ℂˣ) ≠ 1 ∧ (-1 : ℂˣ) ^ 2 = 1 ∧
      (powMonoidHom 2 : ℂˣ →* ℂˣ).range = ⊤) ∧
    (addOrderOf ((QuotientAddGroup.mk (1/2 : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 2 ∧
      ∀ x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), ∃ y, 2 • y = x) ∧
    (∀ (A : Type*) [CommGroup A] [Finite A] (n : ℕ),
      Nat.card (powMonoidHom n : A →* A).ker = (powMonoidHom n : A →* A).range.index ∧
      ((powMonoidHom n : A →* A).ker = ⊥ ↔ (powMonoidHom n : A →* A).range = ⊤) ∧
      Nonempty ((powMonoidHom n : A →* A).ker ≃* A ⧸ (powMonoidHom n : A →* A).range)) := by
  have z1 : (powMonoidHom 2 : Multiplicative ℤ →* _).ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h : (2 : ℕ) • x.toAdd = 0 := congrArg Multiplicative.toAdd (show x ^ 2 = 1 from hx)
    rw [Subgroup.mem_bot]
    apply Multiplicative.toAdd.injective
    simp at h
    simpa using h
  have zm : ∀ x : Multiplicative ℤ, x ∈ (powMonoidHom 2 : Multiplicative ℤ →* _).range ↔
      Even x.toAdd := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.toAdd, by simp [two_mul]⟩
    · rintro ⟨k, hk⟩
      refine ⟨Multiplicative.ofAdd k, Multiplicative.toAdd.injective ?_⟩
      simp [hk, two_mul]
  have zi : (powMonoidHom 2 : Multiplicative ℤ →* _).range.index = 2 := by
    have : (powMonoidHom 2 : Multiplicative ℤ →* _).range =
        AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ)) := by
      ext x
      rw [zm, even_iff_two_dvd, ← Int.mem_zmultiples_iff]
      rfl
    rw [this]
    exact Int.index_zmultiples 2
  refine ⟨⟨z1, ?_, zm, zi, by rw [z1]; simp⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h
    rw [h, Subgroup.index_top] at zi
    omega
  · have m1 : (-1 : ℂˣ) ≠ 1 := by
      intro h
      have := congrArg Units.val h
      norm_num at this
    refine ⟨?_, m1, by simp, ?_⟩
    · intro h
      have : (-1 : ℂˣ) ∈ (powMonoidHom 2 : ℂˣ →* ℂˣ).ker := by
        show (-1 : ℂˣ) ^ 2 = 1
        simp
      rw [h] at this
      exact m1 this
    · rw [eq_top_iff]
      intro z _
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (n := 2) (by norm_num)
      have w0 : w ≠ 0 := by
        rintro rfl
        exact z.ne_zero (by rw [← hw]; ring)
      exact ⟨Units.mk0 w w0, Units.ext (by simpa using hw)⟩
  · apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨1, by norm_num⟩
    · rw [Ne, QuotientAddGroup.eq_zero_iff]
      rintro ⟨k, hk⟩
      simp at hk
      have : (2 : ℚ) * k = 1 := by rw [hk]; norm_num
      have : (2 : ℤ) * k = 1 := by exact_mod_cast this
      omega
  · intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨QuotientAddGroup.mk (q / 2), ?_⟩
    rw [← QuotientAddGroup.mk_nsmul]
    congr 1
    simp
    ring
  · intro A _ _ n
    refine ⟨card_ker_eq_index n, ?_, ker_quot A n⟩
    rw [← Subgroup.card_eq_one, card_ker_eq_index, Subgroup.index_eq_one]

/-! ### Exercise 10 -/

lemma map_mem {A B : Type*} [CommGroup A] [CommGroup B] (p : ℕ) [Fact p.Prime] (f : A →* B)
    {a : A} (ha : a ∈ primaryComponent A p) : f a ∈ primaryComponent B p := by
  obtain ⟨n, hn⟩ := mem_primaryComponent.mp ha
  exact mem_primaryComponent.mpr ⟨n, by rw [← map_pow, hn, map_one]⟩

lemma map_eq {A B : Type*} [CommGroup A] [CommGroup B] (p : ℕ) [Fact p.Prime] (f : A ≃* B) :
    (primaryComponent A p).map f.toMonoidHom = primaryComponent B p := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact map_mem p f.toMonoidHom ha
  · intro b hb
    exact ⟨f.symm b, map_mem p f.symm.toMonoidHom hb, f.apply_symm_apply b⟩

/-- x.grp.abelian.primary-decomposition.10.solution -/
theorem exercise10 :
    (∀ (A B : Type*) [CommGroup A] [CommGroup B] (p : ℕ) [Fact p.Prime] (f : A →* B),
      (primaryComponent A p).map f ≤ primaryComponent B p) ∧
    (∀ (A B : Type*) [CommGroup A] [CommGroup B] (p : ℕ) [Fact p.Prime] (f : A ≃* B),
      (primaryComponent A p).map f.toMonoidHom = primaryComponent B p) ∧
    (∀ (A B : Type*) [CommGroup A] [CommGroup B] [Finite A] [Finite B],
      Nonempty (A ≃* B) ↔
        ∀ p : ℕ, p.Prime → Nonempty (primaryComponent A p ≃* primaryComponent B p)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro A B _ _ p _ f _ ⟨a, ha, rfl⟩
    exact map_mem p f ha
  · intro A B _ _ p _ f
    exact map_eq p f
  · intro A B _ _ _ _
    constructor
    · rintro ⟨f⟩ p hp
      have : Fact p.Prime := ⟨hp⟩
      exact ⟨(f.subgroupMap _).trans (MulEquiv.subgroupCongr (map_eq p f))⟩
    · intro h
      let s := (Nat.card A).primeFactors ∪ (Nat.card B).primeFactors
      have hs : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_union.mp hp).elim
        prime_of_mem_primeFactors prime_of_mem_primeFactors
      obtain ⟨μ, _⟩ := prod_bij (A := A) s hs Finset.subset_union_left
      obtain ⟨ν, _⟩ := prod_bij (A := B) s hs Finset.subset_union_right
      exact ⟨μ.symm.trans ((MulEquiv.piCongrRight fun p : s =>
        Classical.choice (h p.val (hs _ p.2))).trans ν)⟩

/-! ### Exercise 11 -/

/-- x.grp.abelian.primary-decomposition.11.solution -/
theorem exercise11.{u} :
    (∀ (A : Type u) [CommGroup A] [Finite A],
      IsCyclic A ↔ ∀ p : ℕ, p.Prime → IsCyclic (primaryComponent A p)) ∧
    ((∀ u : (ZMod 21)ˣ, u ∈ primaryComponent (ZMod 21)ˣ 2 ↔
        (u : ZMod 21) = 1 ∨ (u : ZMod 21) = 8 ∨ (u : ZMod 21) = 13 ∨ (u : ZMod 21) = 20) ∧
      (∀ u ∈ primaryComponent (ZMod 21)ˣ 2, u ^ 2 = 1) ∧
      Nat.card (primaryComponent (ZMod 21)ˣ 2) = 4 ∧
      ¬ IsCyclic (primaryComponent (ZMod 21)ˣ 2) ∧
      ¬ IsCyclic (ZMod 21)ˣ) := by
  have part1 : ∀ (A : Type u) [CommGroup A] [Finite A],
      IsCyclic A ↔ ∀ p : ℕ, p.Prime → IsCyclic (primaryComponent A p) := by
    intro A _ _
    refine ⟨fun _ p _ => inferInstance, fun h => ?_⟩
    let s := (Nat.card A).primeFactors
    have hs : ∀ p ∈ s, p.Prime := fun p hp => prime_of_mem_primeFactors hp
    obtain ⟨μ, _⟩ := prod_bij (A := A) s hs subset_rfl
    have gen : ∀ p : s, ∃ g : primaryComponent A p.val,
        orderOf g = Nat.card (primaryComponent A p.val) := by
      intro p
      have := h p.val (hs _ p.2)
      exact IsCyclic.exists_ofOrder_eq_natCard
    choose g hg using gen
    apply isCyclic_of_orderOf_eq_card (μ g)
    apply Nat.dvd_antisymm (orderOf_dvd_natCard _)
    rw [MulEquiv.orderOf_eq, ← Nat.card_congr μ.toEquiv, Nat.card_pi]
    apply Finset.prod_dvd_of_isRelPrime
    · intro p _ q _ hpq
      have : Fact p.val.Prime := ⟨hs _ p.2⟩
      have : Fact q.val.Prime := ⟨hs _ q.2⟩
      obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp
        (primaryComponent.isPGroup (G := A) (p := p.val))
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp
        (primaryComponent.isPGroup (G := A) (p := q.val))
      show IsRelPrime (Nat.card (primaryComponent A p.val)) (Nat.card (primaryComponent A q.val))
      rw [← Nat.coprime_iff_isRelPrime, hi, hj]
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs _ p.2) (hs _ q.2)).mpr
        (fun c => hpq (Subtype.ext c)))
    · intro p _
      rw [← hg p]
      exact orderOf_dvd_of_pow_eq_one (by
        rw [← Pi.pow_apply, pow_orderOf_eq_one, Pi.one_apply])
  refine ⟨part1, ?_⟩
  have h12 : ∀ u : (ZMod 21)ˣ, u ^ 12 = 1 := by decide
  have m : ∀ u : (ZMod 21)ˣ, u ∈ primaryComponent (ZMod 21)ˣ 2 ↔ u ^ 4 = 1 := by
    intro u
    refine ⟨fun h => ?_, fun h => mem_primaryComponent.mpr ⟨2, h⟩⟩
    obtain ⟨k, hk⟩ := mem_primaryComponent_iff_orderOf.mp h
    rw [← orderOf_dvd_iff_pow_eq_one]
    have hd : orderOf u ∣ 4 * 3 := orderOf_dvd_of_pow_eq_one (h12 u)
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ hd
    rw [hk]
    exact Nat.Coprime.pow_left _ (by norm_num)
  have list : ∀ u : (ZMod 21)ˣ, u ^ 4 = 1 ↔
      (u : ZMod 21) = 1 ∨ (u : ZMod 21) = 8 ∨ (u : ZMod 21) = 13 ∨ (u : ZMod 21) = 20 := by
    decide
  have sq : ∀ u : (ZMod 21)ˣ, u ^ 4 = 1 → u ^ 2 = 1 := by decide
  have c4 : Nat.card (primaryComponent (ZMod 21)ˣ 2) = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight m), Nat.card_eq_fintype_card]
    decide
  have nc : ¬ IsCyclic (primaryComponent (ZMod 21)ˣ 2) := by
    intro _
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := primaryComponent (ZMod 21)ˣ 2)
    rw [c4] at hg
    have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (sq _ ((m _).mp g.2)))
    rw [hg] at this
    exact absurd this (by decide)
  refine ⟨fun u => (m u).trans (list u), fun u hu => sq u ((m u).mp hu), c4, nc, fun h => ?_⟩
  exact nc inferInstance

/-! ### Exercise 12 -/

/-- Subgroups of a product of pairwise coprime finite groups are products of subgroups. -/
noncomputable def piSubgroups {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (h : Pairwise fun i j => Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    Subgroup ((i : ι) → G i) ≃ ((i : ι) → Subgroup (G i)) where
  toFun H i := H.comap (MonoidHom.mulSingle G i)
  invFun K := Subgroup.pi Set.univ K
  left_inv H := by
    apply le_antisymm
    · rw [Subgroup.pi_le_iff]
      intro i
      exact Subgroup.map_comap_le _ _
    · intro x hx i _
      show Pi.mulSingle i (x i) ∈ H
      let m := ∏ j ∈ Finset.univ.erase i, Nat.card (G j)
      have cop : Nat.Coprime m (orderOf (x i)) := by
        refine Nat.Coprime.coprime_dvd_right (orderOf_dvd_natCard _) ?_
        exact Nat.coprime_prod_left_iff.mpr (fun j hj => h (Finset.mem_erase.mp hj).1)
      obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime cop
      have e : (x ^ m) ^ n = Pi.mulSingle i (x i) := by
        funext j
        by_cases c : j = i
        · subst c; simpa using hn
        · have : x j ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
            ((orderOf_dvd_natCard _).trans (Finset.dvd_prod_of_mem _
              (Finset.mem_erase.mpr ⟨c, Finset.mem_univ _⟩)))
          simp [this, c]
      rw [← e]
      exact H.pow_mem (H.pow_mem hx _) _
  right_inv K := by
    funext i
    ext y
    show (∀ j ∈ Set.univ, Pi.mulSingle i y j ∈ K j) ↔ y ∈ K i
    constructor
    · intro hy
      simpa using hy i trivial
    · intro hy j _
      by_cases c : j = i
      · subst c; simpa using hy
      · simp [c]

lemma subgroups_prod {P Q : Type*} [Group P] [Group Q] [Finite P] [Finite Q]
    (h : Nat.Coprime (Nat.card P) (Nat.card Q)) :
    Nat.card (Subgroup (P × Q)) = Nat.card (Subgroup P) * Nat.card (Subgroup Q) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun H => (H.comap (MonoidHom.inl P Q), H.comap (MonoidHom.inr P Q))
      invFun := fun K => K.1.prod K.2
      left_inv := fun H => (prod_comap h H).symm
      right_inv := fun K => ?_ }
  refine Prod.ext (Subgroup.ext fun x => ?_) (Subgroup.ext fun x => ?_)
  · simp [Subgroup.mem_prod]
  · simp [Subgroup.mem_prod]

lemma subgroups_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (Subgroup G) = Nat.card (Subgroup H) :=
  Nat.card_congr e.mapSubgroup.toEquiv

lemma subgroups_prime {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (h : Nat.card G = p) :
    Nat.card (Subgroup G) = 2 := by
  have : Nontrivial G := by
    have : Finite G := Nat.finite_of_card_ne_zero (by
      rw [h]; exact (Fact.out : p.Prime).ne_zero)
    rw [← Finite.one_lt_card_iff_nontrivial, h]
    exact (Fact.out : p.Prime).one_lt
  rw [Nat.card_eq_two_iff]
  refine ⟨⊥, ⊤, bot_ne_top, ?_⟩
  ext H
  simpa using bot_or_top p h H

abbrev V := C 2 × C 2

lemma subgroups_V : Nat.card (Subgroup V) = 5 := by
  have e : Subgroup V ≃
      {f : V → Bool // f 1 = true ∧ ∀ a b, f a = true → f b = true → f (a * b) = true} := by
    classical
    exact
      { toFun := fun H => ⟨fun x => decide (x ∈ H), by simp [H.one_mem], fun a b ha hb => by
          simp only [decide_eq_true_eq] at ha hb ⊢
          exact H.mul_mem ha hb⟩
        invFun := fun f =>
          { carrier := {x | f.1 x = true}
            one_mem' := f.2.1
            mul_mem' := fun ha hb => f.2.2 _ _ ha hb
            inv_mem' := fun {x} hx => by
              have : x⁻¹ = x := (by decide : ∀ x : V, x⁻¹ = x) x
              rw [this]; exact hx }
        left_inv := fun H => by
          ext x
          exact decide_eq_true_iff
        right_inv := fun f => by
          apply Subtype.ext
          funext x
          rw [Bool.eq_iff_iff]
          exact decide_eq_true_iff }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- x.grp.abelian.primary-decomposition.12.solution -/
theorem exercise12 :
    (∀ (A : Type*) [CommGroup A] [Finite A],
      Nat.card (Subgroup A) =
        ∏ p ∈ (Nat.card A).primeFactors, Nat.card (Subgroup (primaryComponent A p))) ∧
    Nat.card (Subgroup V) = 5 ∧
    Nat.card (Subgroup (C 6 × C 2)) = 10 ∧
    Nat.card (Subgroup (C 6 × C 10)) = 20 := by
  have z6 : C 6 ≃* C 2 × C 3 :=
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder
      (show Nat.Coprime 2 3 by norm_num)).toAddEquiv).trans (MulEquiv.prodMultiplicative _ _)
  have z10 : C 10 ≃* C 2 × C 5 :=
    (AddEquiv.toMultiplicative (ZMod.chineseRemainder
      (show Nat.Coprime 2 5 by norm_num)).toAddEquiv).trans (MulEquiv.prodMultiplicative _ _)
  have z15 : C 3 × C 5 ≃* C 15 :=
    ((AddEquiv.toMultiplicative (ZMod.chineseRemainder
      (show Nat.Coprime 3 5 by norm_num)).toAddEquiv).trans
        (MulEquiv.prodMultiplicative _ _)).symm
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have cV : Nat.card V = 4 := by rw [Nat.card_prod, card_C]
  refine ⟨?_, subgroups_V, ?_, ?_⟩
  · intro A _ _
    let s := (Nat.card A).primeFactors
    have hs : ∀ p ∈ s, p.Prime := fun p hp => prime_of_mem_primeFactors hp
    obtain ⟨μ, _⟩ := prod_bij (A := A) s hs subset_rfl
    have cop : Pairwise fun p q : s => Nat.Coprime (Nat.card (primaryComponent A p.val))
        (Nat.card (primaryComponent A q.val)) := by
      intro p q hpq
      have : Fact p.val.Prime := ⟨hs _ p.2⟩
      have : Fact q.val.Prime := ⟨hs _ q.2⟩
      obtain ⟨i, hi⟩ := IsPGroup.iff_card.mp
        (primaryComponent.isPGroup (G := A) (p := p.val))
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp
        (primaryComponent.isPGroup (G := A) (p := q.val))
      rw [hi, hj]
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs _ p.2) (hs _ q.2)).mpr
        (fun c => hpq (Subtype.ext c)))
    rw [← subgroups_equiv μ, Nat.card_congr (piSubgroups _ cop), Nat.card_pi]
    exact Finset.prod_coe_sort s (fun p => Nat.card (Subgroup (primaryComponent A p)))
  · have e : C 6 × C 2 ≃* V × C 3 :=
      (z6.prodCongr (MulEquiv.refl _)).trans
        (MulEquiv.prodAssoc.trans (((MulEquiv.refl (C 2)).prodCongr MulEquiv.prodComm).trans
          MulEquiv.prodAssoc.symm))
    rw [subgroups_equiv e, subgroups_prod (by rw [cV, card_C]; norm_num), subgroups_V,
      subgroups_prime 3 (card_C 3)]
  · have e : C 6 × C 10 ≃* V × C 15 :=
      (z6.prodCongr z10).trans
        ((MulEquiv.prodProdProdComm _ _ _ _).trans ((MulEquiv.refl V).prodCongr z15))
    have c15 : Nat.card (Subgroup (C 15)) = 4 := by
      rw [← subgroups_equiv z15, subgroups_prod (by rw [card_C, card_C]; norm_num),
        subgroups_prime 3 (card_C 3), subgroups_prime 5 (card_C 5)]
    rw [subgroups_equiv e, subgroups_prod (by rw [cV, card_C]; norm_num), subgroups_V, c15]

/-! ### Exercise 13 -/

lemma aut_split (A : Type*) [CommGroup A] [Finite A] :
    Nonempty (MulAut A ≃*
      ((p : (Nat.card A).primeFactors) → MulAut (primaryComponent A p.val))) := by
  classical
  let s := (Nat.card A).primeFactors
  have hs : ∀ p ∈ s, p.Prime := fun p hp => prime_of_mem_primeFactors hp
  obtain ⟨μ, hμ⟩ := prod_bij (A := A) s hs subset_rfl
  have mem (p : s) (σ : MulAut A) (a : primaryComponent A p.val) :
      σ a ∈ primaryComponent A p.val := by
    have : Fact p.val.Prime := ⟨hs _ p.2⟩
    exact map_mem p.val σ.toMonoidHom a.2
  let r (σ : MulAut A) (p : s) : MulAut (primaryComponent A p.val) :=
    { toFun := fun a => ⟨σ a, mem p σ a⟩
      invFun := fun a => ⟨σ.symm a, mem p σ.symm a⟩
      left_inv := fun a => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun a => Subtype.ext (σ.apply_symm_apply _)
      map_mul' := fun a b => Subtype.ext (map_mul σ _ _) }
  let Φ : MulAut A →* ((p : s) → MulAut (primaryComponent A p.val)) :=
    { toFun := r
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective Φ := by
    intro σ τ h
    ext a
    obtain ⟨x, rfl⟩ := μ.surjective a
    rw [hμ, map_prod, map_prod]
    exact Finset.prod_congr rfl (fun p _ =>
      congrArg Subtype.val (DFunLike.congr_fun (congrFun h p) (x p)))
  have sur : Function.Surjective Φ := by
    intro τ
    refine ⟨μ.symm.trans ((MulEquiv.piCongrRight τ).trans μ), ?_⟩
    have single (p : s) (a : primaryComponent A p.val) : μ (Pi.mulSingle p a) = a := by
      rw [hμ, Finset.prod_eq_single p]
      · simp
      · intro q _ h; simp [h]
      · simp
    funext p
    ext a
    show μ (MulEquiv.piCongrRight τ (μ.symm (a : A))) = (τ p a : A)
    have e : μ.symm (a : A) = Pi.mulSingle p a := by
      rw [MulEquiv.symm_apply_eq, single]
    rw [e, ← single p (τ p a)]
    congr 1
    funext q
    by_cases c : q = p
    · subst c
      show (τ q) (Pi.mulSingle (M := fun p : s => primaryComponent A p.val) q a q) = _
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · show (τ q) (Pi.mulSingle (M := fun p : s => primaryComponent A p.val) p a q) = _
      rw [Pi.mulSingle_eq_of_ne c, Pi.mulSingle_eq_of_ne c, map_one]
  exact ⟨MulEquiv.ofBijective Φ ⟨inj, sur⟩⟩

lemma perm_V : ∀ σ : Equiv.Perm V, σ 1 = 1 → ∀ a b, σ (a * b) = σ a * σ b := by
  decide +kernel

lemma aut_V : Nat.card (MulAut V) = 6 := by
  have e : MulAut V ≃ {σ : Equiv.Perm V // σ 1 = 1} :=
    { toFun := fun f => ⟨f.toEquiv, map_one f⟩
      invFun := fun σ => { σ.1 with map_mul' := perm_V σ.1 σ.2 }
      left_inv := fun _ => MulEquiv.ext fun _ => rfl
      right_inv := fun _ => Subtype.ext (Equiv.ext fun _ => rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

lemma aut_prod {P Q : Type} [CommGroup P] [CommGroup Q] [Finite P] [Finite Q]
    (h : Nat.Coprime (Nat.card P) (Nat.card Q)) :
    Nat.card (MulAut (P × Q)) = Nat.card (MulAut P) * Nat.card (MulAut Q) := by
  have key : ∀ σ : MulAut (P × Q), (∀ a : P, (σ (a, 1)).2 = 1) ∧ (∀ b : Q, (σ (1, b)).1 = 1) := by
    intro σ
    constructor
    · intro a
      apply orderOf_eq_one_iff.mp
      refine Nat.eq_one_of_dvd_coprimes h ?_ (orderOf_dvd_natCard _)
      refine dvd_trans (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_natCard a)
      show ((σ (a, 1)) ^ orderOf a).2 = 1
      rw [← map_pow, Prod.pow_mk, pow_orderOf_eq_one, one_pow, Prod.mk_one_one, map_one]
      rfl
    · intro b
      apply orderOf_eq_one_iff.mp
      refine Nat.eq_one_of_dvd_coprimes h (orderOf_dvd_natCard _) ?_
      refine dvd_trans (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_natCard b)
      show ((σ (1, b)) ^ orderOf b).1 = 1
      rw [← map_pow, Prod.pow_mk, pow_orderOf_eq_one, one_pow, Prod.mk_one_one, map_one]
      rfl
  have decomp (σ : MulAut (P × Q)) (a : P) (b : Q) :
      σ (a, b) = ((σ (a, 1)).1, (σ (1, b)).2) := by
    have : σ (a, b) = σ (a, 1) * σ (1, b) := by rw [← map_mul]; simp
    rw [this]
    refine Prod.ext ?_ ?_
    · simp [(key σ).2 b]
    · simp [(key σ).1 a]
  have inl (σ : MulAut (P × Q)) (a : P) : σ (a, 1) = ((σ (a, 1)).1, 1) :=
    Prod.ext rfl ((key σ).1 a)
  have inr (σ : MulAut (P × Q)) (b : Q) : σ (1, b) = (1, (σ (1, b)).2) :=
    Prod.ext ((key σ).2 b) rfl
  let r1 (σ : MulAut (P × Q)) : MulAut P :=
    { toFun := fun a => (σ (a, 1)).1
      invFun := fun a => (σ.symm (a, 1)).1
      left_inv := fun a => by dsimp only; rw [← inl σ, σ.symm_apply_apply]
      right_inv := fun a => by dsimp only; rw [← inl σ.symm, σ.apply_symm_apply]
      map_mul' := fun a b => by
        show (σ (a * b, 1)).1 = (σ (a, 1)).1 * (σ (b, 1)).1
        rw [← Prod.fst_mul, ← map_mul]; simp }
  let r2 (σ : MulAut (P × Q)) : MulAut Q :=
    { toFun := fun a => (σ (1, a)).2
      invFun := fun a => (σ.symm (1, a)).2
      left_inv := fun a => by dsimp only; rw [← inr σ, σ.symm_apply_apply]
      right_inv := fun a => by dsimp only; rw [← inr σ.symm, σ.apply_symm_apply]
      map_mul' := fun a b => by
        show (σ (1, a * b)).2 = (σ (1, a)).2 * (σ (1, b)).2
        rw [← Prod.snd_mul, ← map_mul]; simp }
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun σ => (r1 σ, r2 σ)
      invFun := fun t => t.1.prodCongr t.2
      left_inv := fun σ => MulEquiv.ext fun x => (decomp σ x.1 x.2).symm
      right_inv := fun _ => Prod.ext (MulEquiv.ext fun _ => rfl) (MulEquiv.ext fun _ => rfl) }

/-- x.grp.abelian.primary-decomposition.13.solution -/
theorem exercise13 :
    (∀ (A : Type*) [CommGroup A] [Finite A], Nonempty (MulAut A ≃*
      ((p : (Nat.card A).primeFactors) → MulAut (primaryComponent A p.val)))) ∧
    (∀ σ : Equiv.Perm V, σ 1 = 1 → ∀ a b, σ (a * b) = σ a * σ b) ∧
    Nat.card (MulAut V) = 6 ∧ Nat.card (MulAut (C 3)) = 2 ∧
    Nat.card (MulAut (C 2 × C 6)) = 12 ∧ Nat.card (MulAut (C 12)) = 4 ∧
    Nat.card (ZMod 12)ˣ = 4 ∧
    (∀ x : ZMod 12, IsUnit x ↔ x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 11) := by
  have c3 : Nat.card (MulAut (C 3)) = 2 := by
    rw [IsCyclic.card_mulAut, card_C]; decide
  have c12 : Nat.card (MulAut (C 12)) = 4 := by
    rw [IsCyclic.card_mulAut, card_C]; decide
  refine ⟨fun A _ _ => aut_split A, perm_V, aut_V, c3, ?_, c12, ?_, ?_⟩
  · have z6 : C 6 ≃* C 2 × C 3 :=
      (AddEquiv.toMultiplicative (ZMod.chineseRemainder
        (show Nat.Coprime 2 3 by norm_num)).toAddEquiv).trans (MulEquiv.prodMultiplicative _ _)
    have e : C 2 × C 6 ≃* V × C 3 :=
      ((MulEquiv.refl _).prodCongr z6).trans MulEquiv.prodAssoc.symm
    rw [Nat.card_congr (MulAut.congr e).toEquiv,
      aut_prod (by rw [Nat.card_prod, card_C, card_C]; norm_num), aut_V, c3]
  · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  · intro x
    rw [isUnit_iff_exists_inv]
    revert x
    decide

/-! ### Exercise 14 -/

abbrev S3 := Equiv.Perm (Fin 3)

lemma s3_six : ∀ g : S3, g ^ 6 = 1 := by decide

lemma s3_hom (n : ℕ) : (∀ a b : S3, (a * b) ^ n = a ^ n * b ^ n) ↔ n % 6 = 0 ∨ n % 6 = 1 := by
  have red : ∀ g : S3, g ^ n = g ^ (n % 6) := fun g => by
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, s3_six, one_pow, one_mul]
  simp only [red]
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize n % 6 = r at this ⊢
  interval_cases r <;> decide

lemma q8_hom (n : ℕ) : (∀ a b : QuaternionGroup 2, (a * b) ^ n = a ^ n * b ^ n) ↔
    n % 4 = 0 ∨ n % 4 = 1 := by
  have f : ∀ g : QuaternionGroup 2, g ^ 4 = 1 := by decide
  have red : ∀ g : QuaternionGroup 2, g ^ n = g ^ (n % 4) := fun g => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, f, one_pow, one_mul]
  simp only [red]
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = r at this ⊢
  interval_cases r <;> decide

def IsSubgroupSet {G : Type*} [Group G] (s : Set G) : Prop := ∃ H : Subgroup G, (H : Set G) = s

lemma sub_of {G : Type*} [Group G] [Finite G] (s : Set G) (h1 : (1 : G) ∈ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) : IsSubgroupSet s := by
  let M : Submonoid G := { carrier := s, one_mem' := h1, mul_mem' := fun ha hb => h _ ha _ hb }
  refine ⟨{ M with inv_mem' := fun {x} hx => ?_ }, rfl⟩
  have : x⁻¹ ∈ Submonoid.powers x := by
    rw [(isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers x)
  obtain ⟨k, hk⟩ := this
  show x⁻¹ ∈ M
  rw [← hk]
  exact M.pow_mem hx k

lemma not_sub {G : Type*} [Group G] (s : Set G) (a b : G) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a * b ∉ s) : ¬ IsSubgroupSet s := by
  rintro ⟨H, rfl⟩
  exact hab (H.mul_mem ha hb)

/-- x.grp.abelian.primary-decomposition.14.solution -/
theorem exercise14 :
    -- (a)
    (¬ IsSubgroupSet {g : S3 | g ^ 2 = 1} ∧ IsSubgroupSet (Set.range fun g : S3 => g ^ 2) ∧
      IsSubgroupSet {g : S3 | g ^ 3 = 1} ∧ ¬ IsSubgroupSet (Set.range fun g : S3 => g ^ 3) ∧
      Nat.card {g : S3 // g ^ 2 = 1} = 4 ∧ {g : S3 | g ^ 3 = 1} = Set.range (fun g : S3 => g ^ 2) ∧
      {g : S3 | g ^ 2 = 1} = Set.range (fun g : S3 => g ^ 3)) ∧
    -- (b)
    (∀ n : ℕ, 1 ≤ n → ((∀ a b : S3, (a * b) ^ n = a ^ n * b ^ n) ↔ n % 6 = 0 ∨ n % 6 = 1)) ∧
    -- (c)
    ((∃ a b : QuaternionGroup 2, a * b ≠ b * a) ∧
      IsSubgroupSet {g : QuaternionGroup 2 | g ^ 2 = 1} ∧
      IsSubgroupSet (Set.range fun g : QuaternionGroup 2 => g ^ 2) ∧
      Nat.card {g : QuaternionGroup 2 // g ^ 2 = 1} = 2 ∧
      Nat.card (Set.range fun g : QuaternionGroup 2 => g ^ 2) = 2 ∧
      Nat.card (QuaternionGroup 2) = 8 ∧
      Nat.card (QuaternionGroup 2) ≠
        Nat.card {g : QuaternionGroup 2 // g ^ 2 = 1} *
          Nat.card (Set.range fun g : QuaternionGroup 2 => g ^ 2) ∧
      ¬ ∀ a b : QuaternionGroup 2, (a * b) ^ 2 = a ^ 2 * b ^ 2) ∧
    -- (d)
    (∀ (G : Type*) [Group G] (n : ℕ), (∀ a b : G, (a * b) ^ n = a ^ n * b ^ n) →
      ∃ (N H : Subgroup G) (_ : N.Normal), (N : Set G) = {g | g ^ n = 1} ∧
        (H : Set G) = Set.range (fun g : G => g ^ n) ∧ Nonempty (G ⧸ N ≃* H) ∧
        (Finite G → Nat.card G = Nat.card N * Nat.card H)) ∧
    -- further remarks
    ((∀ (G : Type*) [Group G], (∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2) → ∀ a b : G, a * b = b * a) ∧
      (∀ (G : Type*) [Group G], (∀ a b : G, (a * b)⁻¹ = a⁻¹ * b⁻¹) → ∀ a b : G, a * b = b * a) ∧
      (∃ (G : Type) (_ : Group G) (n : ℕ), (∃ a b : G, a * b ≠ b * a) ∧
        (∀ a b : G, (a * b) ^ n = a ^ n * b ^ n) ∧ (∃ g : G, g ^ n ≠ g) ∧ (∃ g : G, g ^ n ≠ 1)) ∧
      (∀ n : ℕ, (∀ a b : QuaternionGroup 2, (a * b) ^ n = a ^ n * b ^ n) ↔
        n % 4 = 0 ∨ n % 4 = 1)) := by
  refine ⟨?_, fun n _ => s3_hom n, ?_, ?_, ?_, ?_, ?_, q8_hom⟩
  · have r2 : ∀ g : S3, g ^ 3 = 1 ↔ ∃ x : S3, x ^ 2 = g := by decide
    have r3 : ∀ g : S3, g ^ 2 = 1 ↔ ∃ x : S3, x ^ 3 = g := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, Set.ext r2, Set.ext r3⟩
    · refine not_sub _ (Equiv.swap 0 1) (Equiv.swap 0 2) ?_ ?_ ?_
      · show (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1
        decide
      · show (Equiv.swap (0 : Fin 3) 2) ^ 2 = 1
        decide
      · show ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) ^ 2 = 1
        decide
    · refine sub_of _ ⟨1, one_pow _⟩ ?_
      show ∀ a : S3, (∃ x : S3, x ^ 2 = a) → ∀ b : S3, (∃ x : S3, x ^ 2 = b) →
        ∃ x : S3, x ^ 2 = a * b
      decide
    · refine sub_of _ (one_pow _) ?_
      show ∀ a : S3, a ^ 3 = 1 → ∀ b : S3, b ^ 3 = 1 → (a * b) ^ 3 = 1
      decide
    · have m : ∀ a : S3, a ∈ Set.range (fun g : S3 => g ^ 3) ↔ ∃ x : S3, x ^ 3 = a :=
        fun a => Iff.rfl
      refine not_sub _ (Equiv.swap 0 1) (Equiv.swap 0 2) ?_ ?_ ?_
      · rw [m]; decide
      · rw [m]; decide
      · rw [m]; decide
    · rw [Nat.card_eq_fintype_card]; decide
  · have nc : ∃ a b : QuaternionGroup 2, a * b ≠ b * a :=
      ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by decide⟩
    have k : Nat.card {g : QuaternionGroup 2 // g ^ 2 = 1} = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    have m : ∀ a : QuaternionGroup 2, a ∈ Set.range (fun g : QuaternionGroup 2 => g ^ 2) ↔
        ∃ x : QuaternionGroup 2, x ^ 2 = a := fun a => Iff.rfl
    have i : Nat.card (Set.range fun g : QuaternionGroup 2 => g ^ 2) = 2 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight m), Nat.card_eq_fintype_card]; decide
    have c8 : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    refine ⟨nc, ?_, ?_, k, i, c8, by rw [c8, k, i]; decide, ?_⟩
    · refine sub_of _ (one_pow _) ?_
      show ∀ a : QuaternionGroup 2, a ^ 2 = 1 → ∀ b : QuaternionGroup 2, b ^ 2 = 1 → (a * b) ^ 2 = 1
      decide
    · refine sub_of _ ⟨1, one_pow _⟩ ?_
      show ∀ a : QuaternionGroup 2, (∃ x : QuaternionGroup 2, x ^ 2 = a) →
        ∀ b : QuaternionGroup 2, (∃ x : QuaternionGroup 2, x ^ 2 = b) →
          ∃ x : QuaternionGroup 2, x ^ 2 = a * b
      decide
    · rw [q8_hom]; decide
  · intro G _ n h
    let π : G →* G := MonoidHom.mk' (fun g => g ^ n) h
    refine ⟨π.ker, π.range, inferInstance, rfl, rfl,
      ⟨QuotientGroup.quotientKerEquivRange π⟩, fun _ => ?_⟩
    rw [← Subgroup.card_mul_index π.ker, Subgroup.index_ker]
  · intro G _ h a b
    have h' := h a b
    rw [pow_two, pow_two, pow_two] at h'
    have : a * (b * a) * b = a * (a * b) * b := by
      simpa only [mul_assoc] using h'
    exact (mul_left_cancel (mul_right_cancel this)).symm
  · intro G _ h a b
    have := congrArg (·⁻¹) (h a b)
    simpa [mul_inv_rev] using this.trans (by simp [mul_inv_rev])
  · have h6 : ∀ g : S3 × C 5, g ^ 6 = (1, g.2) := by
      intro g
      have c5 : ∀ x : C 5, x ^ 6 = x := by decide
      exact Prod.ext (s3_six _) (c5 _)
    refine ⟨S3 × C 5, inferInstance, 6, ⟨(Equiv.swap 0 1, 1), (Equiv.swap 0 2, 1), ?_⟩, ?_,
      ⟨(Equiv.swap 0 1, 1), ?_⟩, ⟨(1, Multiplicative.ofAdd 1), ?_⟩⟩
    · intro h
      exact absurd (congrArg Prod.fst h)
        (show ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 = Equiv.swap 0 2 * Equiv.swap 0 1) by
          decide)
    · intro a b
      simp only [h6]
      exact Prod.ext (one_mul _).symm rfl
    · rw [h6]
      intro h
      exact absurd (congrArg Prod.fst h)
        (show ¬ ((1 : S3) = Equiv.swap (0 : Fin 3) 1) by decide)
    · rw [h6]
      intro h
      exact absurd (congrArg Prod.snd h)
        (show ¬ (Multiplicative.ofAdd (1 : ZMod 5) = 1) by decide)

end Arche.Lessons.Sol.L4.B3
