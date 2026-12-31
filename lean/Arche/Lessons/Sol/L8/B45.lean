import Mathlib

/-!
Certificates for the worked solutions of the exercises on Dedekind's modular law for a
factorisation `G = HK` (`x.tech.apply-dedekind-modular-law.05` to `.12`).
-/

namespace Arche.Lessons.Sol.L8.B45

open scoped Pointwise
open Equiv

section General

variable {G : Type*} [Group G]

/-- Dedekind's law on a factorisation. -/
lemma dedekind {H K L : Subgroup G} (hHK : (H : Set G) * (K : Set G) = Set.univ) (hHL : H ≤ L) :
    (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = L := by
  ext l
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact L.mul_mem (hHL hh) hk.2
  · intro hl
    have : l ∈ (H : Set G) * (K : Set G) := by rw [hHK]; trivial
    obtain ⟨h, hh, k, hk, rfl⟩ := this
    have : k ∈ L := by
      have := L.mul_mem (L.inv_mem (hHL hh)) hl
      simpa using this
    exact ⟨h, hh, k, ⟨hk, this⟩, rfl⟩

lemma card_of_factorisation {H M L : Subgroup G} (hH : H ≤ L) (hM : M ≤ L) (hd : H ⊓ M = ⊥)
    (hp : (H : Set G) * (M : Set G) = L) : Nat.card L = Nat.card H * Nat.card M := by
  have h : Subgroup.IsComplement' (H.subgroupOf L) (M.subgroupOf L) := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_iff_inf_le]
      intro x hx
      have : (x : G) ∈ H ⊓ M := ⟨hx.1, hx.2⟩
      rw [hd, Subgroup.mem_bot] at this
      rw [Subgroup.mem_bot]
      exact Subtype.ext this
    · apply Set.eq_univ_of_forall
      intro x
      have : (x : G) ∈ (H : Set G) * (M : Set G) := by rw [hp]; exact x.2
      obtain ⟨a, ha, b, hb, hab⟩ := this
      exact ⟨⟨a, hH ha⟩, ha, ⟨b, hM hb⟩, hb, Subtype.ext hab⟩
  have := h.card_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM).toEquiv] at this
  exact this.symm

end General

/-! ### Exercise 05 -/

/-- x.tech.apply-dedekind-modular-law.05.solution -/
theorem ex05 {G : Type*} [Group G] (hG : Nat.card G = 30) (N H : Subgroup G) [N.Normal]
    (hN : Nat.card N = 5) (hH : Nat.card H = 6) :
    N ⊓ H = ⊥ ∧ (N : Set G) * (H : Set G) = Set.univ ∧
    ∃ Q : Subgroup G, Q ≤ H ∧ Nat.card Q = 3 ∧
      (∀ Q' : Subgroup G, Q' ≤ H → Nat.card Q' = 3 → Q' = Q) ∧
      N ≤ N ⊔ Q ∧ ((N ⊔ Q : Subgroup G) : Set G) = (N : Set G) * (Q : Set G) ∧
      Nat.card (N ⊔ Q : Subgroup G) = 15 ∧
      ∀ L : Subgroup G, N ≤ L → Nat.card L = 15 →
        (L : Set G) = (N : Set G) * ((H ⊓ L : Subgroup G) : Set G) ∧
        Nat.card (H ⊓ L : Subgroup G) = 3 ∧ L = N ⊔ Q := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have cop : ∀ M : Subgroup G, Nat.Coprime 5 (Nat.card M) → N ⊓ M = ⊥ := by
    intro M hM
    exact (Subgroup.disjoint_of_coprime_natCard (by rwa [hN])).eq_bot
  have hNH : N ⊓ H = ⊥ := cop H (by rw [hH]; decide)
  have huniv : (N : Set G) * (H : Set G) = Set.univ := by
    have h : Subgroup.IsComplement' N H :=
      Subgroup.isComplement'_of_coprime (by rw [hN, hH, hG]) (by rw [hN, hH]; decide)
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨⟨a, b⟩, hab⟩ := h.2 g
    exact ⟨a, a.2, b, b.2, hab⟩
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  set Q : Subgroup G := Subgroup.zpowers (q : G) with hQdef
  have hQH : Q ≤ H := by rw [hQdef, Subgroup.zpowers_le]; exact q.2
  have hQ : Nat.card Q = 3 := by
    rw [hQdef, Nat.card_zpowers, Subgroup.orderOf_coe, hq]
  have uniq : ∀ Q' : Subgroup G, Q' ≤ H → Nat.card Q' = 3 → Q' = Q := by
    intro Q' hQ'H hQ'
    by_contra hne
    have hbot : Q' ⊓ Q = ⊥ := by
      have hd : Nat.card (Q' ⊓ Q : Subgroup G) ∣ 3 := hQ' ▸ Subgroup.card_dvd_of_le inf_le_left
      rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h1
      · exact Subgroup.card_eq_one.1 h1
      · exfalso
        have e1 : Q' ⊓ Q = Q' :=
          Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
        have e2 : Q' ≤ Q := e1 ▸ inf_le_right
        exact hne (Subgroup.eq_of_le_of_card_ge e2 (by omega))
    let f : Q' × Q → H := fun p => ⟨(p.1 : G) * p.2, H.mul_mem (hQ'H p.1.2) (hQH p.2.2)⟩
    have hf : Function.Injective f := by
      intro a b hab
      have := Subgroup.mul_injective_of_disjoint (disjoint_iff.2 hbot)
      exact this (congrArg Subtype.val hab)
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, hQ', hQ, hH] at this
    omega
  have hprod : ((N ⊔ Q : Subgroup G) : Set G) = (N : Set G) * (Q : Set G) := Subgroup.normal_mul N Q
  have hcard : Nat.card (N ⊔ Q : Subgroup G) = 15 := by
    rw [card_of_factorisation le_sup_left le_sup_right (cop Q (by rw [hQ]; decide)) hprod.symm,
      hN, hQ]
  refine ⟨hNH, huniv, Q, hQH, hQ, uniq, le_sup_left, hprod, hcard, ?_⟩
  intro L hNL hL
  have hD := dedekind (H := N) (K := H) huniv hNL
  have hbot : N ⊓ (H ⊓ L) = ⊥ := by rw [← inf_assoc, hNH, bot_inf_eq]
  have hc := card_of_factorisation hNL inf_le_right hbot hD
  rw [hL, hN] at hc
  have hc3 : Nat.card (H ⊓ L : Subgroup G) = 3 := by omega
  refine ⟨hD.symm, hc3, ?_⟩
  have hHL : H ⊓ L = Q := uniq _ inf_le_left hc3
  apply SetLike.coe_injective
  rw [hprod, ← hD, hHL]

/-! ### Exercise 07 -/

lemma zmod6_subgroups : ∀ S : Finset (ZMod 6), (0 : ZMod 6) ∈ S → (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) →
    S = {0} ∨ S = {0, 3} ∨ S = {0, 2, 4} ∨ S = Finset.univ := by decide

open DihedralGroup in
/-- x.tech.apply-dedekind-modular-law.07.solution -/
theorem ex07 (i : ZMod 6) :
    ∃ A B C : Subgroup (DihedralGroup 6),
      (A : Set (DihedralGroup 6)) = {r 0, sr i} ∧
      (B : Set (DihedralGroup 6)) = {r 0, r 3, sr i, sr (i + 3)} ∧
      (C : Set (DihedralGroup 6)) = {r 0, r 2, r 4, sr i, sr (i + 2), sr (i + 4)} ∧
      Nat.card A = 2 ∧ Nat.card B = 4 ∧ Nat.card C = 6 ∧
      Nat.card (⊤ : Subgroup (DihedralGroup 6)) = 12 ∧
      (∀ X : Subgroup (DihedralGroup 6), X ≤ Subgroup.zpowers (r 1) → X.Normal) ∧
      ∀ L : Subgroup (DihedralGroup 6), sr i ∈ L ↔ L = A ∨ L = B ∨ L = C ∨ L = ⊤ := by
  have normal : ∀ X : Subgroup (DihedralGroup 6), X ≤ Subgroup.zpowers (r 1) → X.Normal := by
    intro X hX
    constructor
    intro n hn g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hX hn)
    rw [r_one_zpow] at hk
    subst hk
    cases g with
    | r j =>
      rw [inv_r, r_mul_r, r_mul_r]
      convert hn using 2
      ring
    | sr j =>
      rw [inv_sr, sr_mul_r, sr_mul_sr]
      convert X.inv_mem hn using 1
      rw [inv_r]; congr 1; ring
  let mk (S : Finset (DihedralGroup 6)) (h1 : (1 : DihedralGroup 6) ∈ S)
      (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup (DihedralGroup 6) :=
    { carrier := S, one_mem' := h1, mul_mem' := fun ha hb => hm _ ha _ hb,
      inv_mem' := fun ha => hi _ ha }
  have pA : ∀ i : ZMod 6, let S : Finset (DihedralGroup 6) := {r 0, sr i}
      (1 : DihedralGroup 6) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S) ∧
      S.card = 2 := by decide
  have pB : ∀ i : ZMod 6, let S : Finset (DihedralGroup 6) := {r 0, r 3, sr i, sr (i + 3)}
      (1 : DihedralGroup 6) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S) ∧
      S.card = 4 := by decide
  have pC : ∀ i : ZMod 6, let S : Finset (DihedralGroup 6) :=
        {r 0, r 2, r 4, sr i, sr (i + 2), sr (i + 4)}
      (1 : DihedralGroup 6) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, a⁻¹ ∈ S) ∧
      S.card = 6 := by decide
  obtain ⟨a1, a2, a3, a4⟩ := pA i
  obtain ⟨b1, b2, b3, b4⟩ := pB i
  obtain ⟨c1, c2, c3, c4⟩ := pC i
  have card : ∀ (S : Finset (DihedralGroup 6)) h1 hm hi, Nat.card (mk S h1 hm hi) = S.card := by
    intro S h1 hm hi
    exact Nat.card_eq_finsetCard S
  refine ⟨mk _ a1 a2 a3, mk _ b1 b2 b3, mk _ c1 c2 c3, by simp [mk], by simp [mk], by simp [mk],
    (card _ _ _ _).trans a4, (card _ _ _ _).trans b4, (card _ _ _ _).trans c4,
    by rw [Subgroup.card_top, DihedralGroup.nat_card], normal, fun L => ⟨fun hs => ?_, ?_⟩⟩
  · classical
    let X : Finset (ZMod 6) := Finset.univ.filter fun k => r k ∈ L
    have hX : ∀ k, k ∈ X ↔ r k ∈ L := fun k => by simp [X]
    have hsr : ∀ j, sr j ∈ L ↔ j - i ∈ X := by
      intro j
      rw [hX]
      constructor
      · intro hj
        have := L.mul_mem hs hj
        rwa [sr_mul_sr] at this
      · intro hj
        have := L.mul_mem hs hj
        rwa [sr_mul_r, add_sub_cancel] at this
    have key : ∀ (S : Finset (DihedralGroup 6)) h1 hm hi,
        (∀ k, r k ∈ S ↔ k ∈ X) → (∀ j, sr j ∈ S ↔ j - i ∈ X) → L = mk S h1 hm hi := by
      intro S h1 hm hi hr hs'
      ext x
      change x ∈ L ↔ x ∈ S
      cases x with
      | r k => rw [hr, hX]
      | sr j => rw [hs', hsr]
    have h0 : (0 : ZMod 6) ∈ X := (hX 0).2 (by rw [← DihedralGroup.one_def]; exact L.one_mem)
    have hadd : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X := by
      intro a ha b hb
      rw [hX] at *
      rw [← r_mul_r]
      exact L.mul_mem ha hb
    rcases zmod6_subgroups X h0 hadd with h | h | h | h
    · refine Or.inl (key _ _ _ _ ?_ ?_) <;> rw [h]
      · have : ∀ i k : ZMod 6, r k ∈ ({r 0, sr i} : Finset (DihedralGroup 6)) ↔
            k ∈ ({0} : Finset (ZMod 6)) := by decide
        exact this i
      · have : ∀ i j : ZMod 6, sr j ∈ ({r 0, sr i} : Finset (DihedralGroup 6)) ↔
            j - i ∈ ({0} : Finset (ZMod 6)) := by decide
        exact this i
    · refine Or.inr (Or.inl (key _ _ _ _ ?_ ?_)) <;> rw [h]
      · have : ∀ i k : ZMod 6, r k ∈ ({r 0, r 3, sr i, sr (i + 3)} : Finset (DihedralGroup 6)) ↔
            k ∈ ({0, 3} : Finset (ZMod 6)) := by decide
        exact this i
      · have : ∀ i j : ZMod 6, sr j ∈ ({r 0, r 3, sr i, sr (i + 3)} : Finset (DihedralGroup 6)) ↔
            j - i ∈ ({0, 3} : Finset (ZMod 6)) := by decide
        exact this i
    · refine Or.inr (Or.inr (Or.inl (key _ _ _ _ ?_ ?_))) <;> rw [h]
      · have : ∀ i k : ZMod 6, r k ∈ ({r 0, r 2, r 4, sr i, sr (i + 2), sr (i + 4)} :
            Finset (DihedralGroup 6)) ↔ k ∈ ({0, 2, 4} : Finset (ZMod 6)) := by decide
        exact this i
      · have : ∀ i j : ZMod 6, sr j ∈ ({r 0, r 2, r 4, sr i, sr (i + 2), sr (i + 4)} :
            Finset (DihedralGroup 6)) ↔ j - i ∈ ({0, 2, 4} : Finset (ZMod 6)) := by decide
        exact this i
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [eq_top_iff]
      intro x _
      cases x with
      | r k => exact (hX k).1 (h ▸ Finset.mem_univ _)
      | sr j => exact (hsr j).2 (h ▸ Finset.mem_univ _)
  · rintro (rfl | rfl | rfl | rfl)
    · change sr i ∈ ({r 0, sr i} : Finset (DihedralGroup 6)); simp
    · change sr i ∈ ({r 0, r 3, sr i, sr (i + 3)} : Finset (DihedralGroup 6)); simp
    · change sr i ∈ ({r 0, r 2, r 4, sr i, sr (i + 2), sr (i + 4)} : Finset (DihedralGroup 6)); simp
    · trivial

/-! ### The symmetric group on four letters -/

/-- The subgroup carried by a finite set closed under the operations. -/
def ofFinset {G : Type*} [Group G] (S : Finset G) (h1 : (1 : G) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (hi : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup G :=
  { carrier := S, one_mem' := h1, mul_mem' := fun ha hb => hm _ ha _ hb,
    inv_mem' := fun ha => hi _ ha }

@[simp] lemma mem_ofFinset {G : Type*} [Group G] {S : Finset G} {h1 hm hi} {x : G} :
    x ∈ ofFinset S h1 hm hi ↔ x ∈ S := Iff.rfl

lemma card_ofFinset {G : Type*} [Group G] (S : Finset G) (h1 hm hi) :
    Nat.card (ofFinset S h1 hm hi) = S.card := Nat.card_eq_finsetCard S

abbrev S4 := Perm (Fin 4)

-- The points `0,1,2,3` stand for `1,2,3,4`.
def c : S4 := finRotate 4
def a : S4 := swap 0 1
def b : S4 := swap 1 2
def t : S4 := swap 0 2
def u : S4 := a * b

def CS : Finset S4 := {1, c, c ^ 2, c ^ 3}
def KS : Finset S4 := {1, a, b, t, u, u ^ 2}
def DS : Finset S4 := {1, c, c ^ 2, c ^ 3, t, c * t, c ^ 2 * t, c ^ 3 * t}
def VS : Finset S4 := {1, a * swap 2 3, t * swap 1 3, swap 0 3 * b}

def C : Subgroup S4 := ofFinset CS (by decide) (by decide) (by decide)
def D : Subgroup S4 := ofFinset DS (by decide) (by decide) (by decide)
def V : Subgroup S4 := ofFinset VS (by decide) (by decide) (by decide)
abbrev K : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)

lemma mem_K (x : S4) : x ∈ K ↔ x ∈ KS := by
  have : ∀ x : S4, x 3 = 3 ↔ x ∈ KS := by decide
  exact this x

lemma C_eq : Subgroup.closure {c} = C := by
  apply le_antisymm
  · rw [Subgroup.closure_le, Set.singleton_subset_iff]
    exact (by decide : c ∈ CS)
  · intro x hx
    have hc : c ∈ Subgroup.closure ({c} : Set S4) := Subgroup.subset_closure rfl
    change x ∈ CS at hx
    simp only [CS, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [one_mem _, hc, pow_mem hc 2, pow_mem hc 3]

lemma D_eq : Subgroup.closure {c, t} = D := by
  apply le_antisymm
  · rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(by decide : c ∈ DS), (by decide : t ∈ DS)⟩
  · intro x hx
    have hc : c ∈ Subgroup.closure ({c, t} : Set S4) := Subgroup.subset_closure (Or.inl rfl)
    have ht : t ∈ Subgroup.closure ({c, t} : Set S4) := Subgroup.subset_closure (Or.inr rfl)
    change x ∈ DS at hx
    simp only [DS, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, hc, pow_mem hc 2, pow_mem hc 3, ht, mul_mem hc ht,
      mul_mem (pow_mem hc 2) ht, mul_mem (pow_mem hc 3) ht]

lemma C_le_D : C ≤ D := fun x hx => (by decide : ∀ x ∈ CS, x ∈ DS) x hx

lemma K_le_of {M : Subgroup S4} (ha : a ∈ M) (hb : b ∈ M) : K ≤ M := by
  intro x hx
  rw [mem_K] at hx
  have ht : t = a * b * a := by decide
  simp only [KS, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact ha
  · exact hb
  · rw [ht]; exact mul_mem (mul_mem ha hb) ha
  · exact mul_mem ha hb
  · exact pow_mem (mul_mem ha hb) 2

/-- The subgroups of `K` and no others. -/
lemma subgroups_K (X : Subgroup S4) (hX : X ≤ K) :
    (X : Set S4) = {1} ∨ (X : Set S4) = {1, a} ∨ (X : Set S4) = {1, b} ∨
    (X : Set S4) = {1, t} ∨ (X : Set S4) = {1, u, u ^ 2} ∨ X = K := by
  have key : ∀ S ∈ KS.powerset, (1 : S4) ∈ S → (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) →
      S = {1} ∨ S = {1, a} ∨ S = {1, b} ∨ S = {1, t} ∨ S = {1, u, u ^ 2} ∨ S = KS := by decide
  classical
  let S : Finset S4 := Finset.univ.filter (· ∈ X)
  have hS : (X : Set S4) = S := by ext x; simp [S]
  have h := key S (Finset.mem_powerset.2 fun x hx => by
      rw [← mem_K]; exact hX (by simpa [S] using hx))
    (by simp [S]) (fun x hx y hy => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
      exact mul_mem hx hy)
  rcases h with h | h | h | h | h | h
  · exact Or.inl (by rw [hS, h]; simp)
  · exact Or.inr (Or.inl (by rw [hS, h]; simp))
  · exact Or.inr (Or.inr (Or.inl (by rw [hS, h]; simp)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hS, h]; simp))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hS, h]; simp)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    ext x
    rw [mem_K, ← SetLike.mem_coe, hS, h, Finset.mem_coe]

/-- Above `C`, a subgroup containing one of `a`, `b`, `u` contains `K`. -/
lemma K_le_over_C {L : Subgroup S4} (hC : C ≤ L) {x : S4} (hx : x = a ∨ x = b ∨ x = u)
    (hxL : x ∈ L) : K ≤ L := by
  have hc : c ∈ L := hC (by change c ∈ CS; decide)
  rcases hx with rfl | rfl | rfl
  · have e : b = c * c * a * c * a := by decide
    exact K_le_of hxL (e ▸ mul_mem (mul_mem (mul_mem (mul_mem hc hc) hxL) hc) hxL)
  · have e : a = c * c * c * b * c := by decide
    exact K_le_of (e ▸ mul_mem (mul_mem (mul_mem (mul_mem hc hc) hc) hxL) hc) hxL
  · have e1 : a = c * u * c * c := by decide
    have e2 : b = c * c * u * c := by decide
    exact K_le_of (e1 ▸ mul_mem (mul_mem (mul_mem hc hxL) hc) hc)
      (e2 ▸ mul_mem (mul_mem (mul_mem hc hc) hxL) hc)

lemma CK_univ : (C : Set S4) * (K : Set S4) = Set.univ := by
  have : ∀ g : S4, ∃ x ∈ CS, ∃ y ∈ KS, x * y = g := by decide
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨x, hx, y, hy, h⟩ := this g
  exact ⟨x, hx, y, (mem_K y).2 hy, h⟩

lemma C_inf_K : C ⊓ K = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have : ∀ x ∈ CS, x ∈ KS → x = 1 := by decide
  exact Subgroup.mem_bot.2 (this x hx.1 ((mem_K x).1 hx.2))

lemma D_inf_K : ((K ⊓ D : Subgroup S4) : Set S4) = {1, t} := by
  have : ∀ x : S4, (x ∈ KS ∧ x ∈ DS) ↔ (x = 1 ∨ x = t) := by decide
  ext x
  simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_K, D, mem_ofFinset,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact this x

/-! ### Exercise 06 -/

/-- A Hall subgroup for the set of primes `π`. -/
def IsHall {G : Type*} [Group G] (π : Set ℕ) (H : Subgroup G) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ Nat.card H → p ∈ π) ∧ (∀ p : ℕ, p.Prime → p ∣ H.index → p ∉ π)

lemma coprime_of_primes {π : Set ℕ} {a b : ℕ} (ha : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ π)
    (hb : ∀ p : ℕ, p.Prime → p ∣ b → p ∉ π) : Nat.Coprime a b :=
  Nat.coprime_of_dvd fun p hp h1 h2 => hb p hp h2 (ha p hp h1)

/-- The general statement of exercise 06. -/
lemma hall_general {G : Type*} [Group G] [Finite G] (π : Set ℕ) (H K : Subgroup G)
    (hH : IsHall π H) (hK : IsHall πᶜ K) :
    (∀ d, d ∣ Nat.card G → (∀ p : ℕ, p.Prime → p ∣ d → p ∈ π) → d ∣ Nat.card H) ∧
    Nat.card H * Nat.card K = Nat.card G ∧ H ⊓ K = ⊥ ∧ (H : Set G) * (K : Set G) = Set.univ ∧
    ∀ L : Subgroup G, H ≤ L →
      (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = L ∧
      Nat.card L = Nat.card H * Nat.card (K ⊓ L : Subgroup G) ∧
      IsHall πᶜ (K.subgroupOf L) := by
  obtain ⟨hH1, hH2⟩ := hH
  obtain ⟨hK1, hK2⟩ := hK
  have hK2' : ∀ p : ℕ, p.Prime → p ∣ K.index → p ∈ π := fun p hp h => by
    simpa using hK2 p hp h
  have cHK : Nat.Coprime (Nat.card H) (Nat.card K) := coprime_of_primes hH1 hK1
  have eH := H.card_mul_index
  have eK := K.card_mul_index
  have h1 : Nat.card K ∣ H.index :=
    Nat.Coprime.dvd_of_dvd_mul_left cHK.symm (eH ▸ K.card_subgroup_dvd_card)
  have h2 : H.index ∣ Nat.card K := by
    have c : Nat.Coprime H.index K.index := (coprime_of_primes hK2' hH2).symm
    refine c.dvd_of_dvd_mul_right ?_
    rw [eK]
    exact H.index_dvd_card
  have hidx : H.index = Nat.card K := Nat.dvd_antisymm h2 h1
  have hmul : Nat.card H * Nat.card K = Nat.card G := by rw [← hidx, eH]
  have hbot : H ⊓ K = ⊥ := (Subgroup.disjoint_of_coprime_natCard cHK).eq_bot
  have huniv : (H : Set G) * (K : Set G) = Set.univ := by
    have h := Subgroup.isComplement'_of_coprime hmul cHK
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨⟨a, b⟩, hab⟩ := h.2 g
    exact ⟨a, a.2, b, b.2, hab⟩
  refine ⟨?_, hmul, hbot, huniv, ?_⟩
  · intro d hd hdp
    have c : Nat.Coprime d H.index := coprime_of_primes hdp hH2
    exact c.dvd_of_dvd_mul_right (eH.symm ▸ hd)
  intro L hHL
  have hD := dedekind (H := H) (K := K) huniv hHL
  have hbot' : H ⊓ (K ⊓ L) = ⊥ := by rw [← inf_assoc, hbot, bot_inf_eq]
  have hc := card_of_factorisation hHL inf_le_right hbot' hD
  refine ⟨hD, hc, ?_⟩
  have e : Nat.card (K.subgroupOf L) = Nat.card (K ⊓ L : Subgroup G) := by
    rw [← Subgroup.inf_subgroupOf_right]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have hi : (K.subgroupOf L).index = Nat.card H := by
    have := (K.subgroupOf L).card_mul_index
    rw [e, hc, mul_comm (Nat.card H)] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
  constructor
  · intro p hp h
    rw [e] at h
    exact hK1 p hp (h.trans (Subgroup.card_dvd_of_le inf_le_left))
  · intro p hp h
    rw [hi] at h
    simpa using hH1 p hp h

/-- x.tech.apply-dedekind-modular-law.06.solution -/
theorem ex06.{u} :
    (∀ (G : Type u) [Group G] [Finite G] (π : Set ℕ) (H K : Subgroup G),
      IsHall π H → IsHall πᶜ K →
      (∀ d, d ∣ Nat.card G → (∀ p : ℕ, p.Prime → p ∣ d → p ∈ π) → d ∣ Nat.card H) ∧
      Nat.card H * Nat.card K = Nat.card G ∧ H ⊓ K = ⊥ ∧ (H : Set G) * (K : Set G) = Set.univ ∧
      ∀ L : Subgroup G, H ≤ L →
        (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = L ∧
        Nat.card L = Nat.card H * Nat.card (K ⊓ L : Subgroup G) ∧
        IsHall πᶜ (K.subgroupOf L)) ∧
    -- the example in `S4`: `H = ⟨(123)⟩`, `K = ⟨(1234), (13)⟩`
    (let H := Subgroup.zpowers u
     Subgroup.closure {c, t} = D ∧ IsHall {3} H ∧ IsHall ({3} : Set ℕ)ᶜ D ∧
     (∀ L : Subgroup S4, H ≤ L → Nat.card L = 3 * Nat.card (D ⊓ L : Subgroup S4) ∧
       (Nat.card L = 3 ∨ Nat.card L = 6 ∨ Nat.card L = 12 ∨ Nat.card L = 24)) ∧
     (∀ n ∈ ({3, 6, 12, 24} : Finset ℕ), ∃ L : Subgroup S4, H ≤ L ∧ Nat.card L = n)) := by
  refine ⟨fun G _ _ π H K hH hK => hall_general π H K hH hK, ?_⟩
  intro H
  have hu : orderOf u = 3 := orderOf_eq_prime (by decide) (by decide)
  have h3 : Nat.card H = 3 := by rw [Nat.card_zpowers, hu]
  have h8 : Nat.card D = 8 := (card_ofFinset _ _ _ _).trans (by decide)
  have h24 : Nat.card S4 = 24 := by rw [Nat.card_eq_fintype_card]; decide
  have i3 : H.index = 8 := by
    have := H.card_mul_index
    rw [h3, h24] at this; omega
  have i8 : D.index = 3 := by
    have := D.card_mul_index
    rw [h8, h24] at this; omega
  have p3 : ∀ p : ℕ, p.Prime → p ∣ 3 → p = 3 := fun p hp h =>
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
  have p8 : ∀ p : ℕ, p.Prime → p ∣ 8 → p ≠ 3 := by
    rintro p hp h rfl
    omega
  have hH : IsHall {3} H := by
    constructor
    · intro p hp h; rw [h3] at h; exact p3 p hp h
    · intro p hp h; rw [i3] at h; exact p8 p hp h
  have hK : IsHall ({3} : Set ℕ)ᶜ D := by
    constructor
    · intro p hp h; rw [h8] at h; exact p8 p hp h
    · intro p hp h; rw [i8] at h; exact not_not.2 (p3 p hp h)
  have main := (hall_general {3} H D hH hK).2.2.2.2
  have mul : ∀ L : Subgroup S4, H ≤ L → Nat.card L = 3 * Nat.card (D ⊓ L : Subgroup S4) := by
    intro L hL
    rw [← h3]; exact (main L hL).2.1
  refine ⟨D_eq, hH, hK, fun L hL => ⟨mul L hL, ?_⟩, ?_⟩
  · have hd : Nat.card (D ⊓ L : Subgroup S4) ∣ 8 := h8 ▸ Subgroup.card_dvd_of_le inf_le_left
    have hm := mul L hL
    have : ∀ n ∈ Nat.divisors 8, n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by decide
    rcases this _ (Nat.mem_divisors.2 ⟨hd, by norm_num⟩) with h | h | h | h <;> omega
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨H, le_rfl, h3⟩
    · refine ⟨K, ?_, ?_⟩
      · rw [Subgroup.zpowers_le, mem_K]; decide
      · have e : K = ofFinset KS (by decide) (by decide) (by decide) := by
          ext x; exact mem_K x
        rw [e, card_ofFinset]; decide
    · refine ⟨alternatingGroup (Fin 4), ?_, ?_⟩
      · rw [Subgroup.zpowers_le, Perm.mem_alternatingGroup]; decide
      · rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    · exact ⟨⊤, le_top, by rw [Subgroup.card_top, h24]⟩

/-! ### Exercise 08 -/

/-- x.tech.apply-dedekind-modular-law.08.solution -/
theorem ex08.{u} :
    -- steps 1, 2, 3
    (∀ (G : Type u) [Group G] (H K L : Subgroup G), (H : Set G) * (K : Set G) = Set.univ → H ≤ L →
      ∀ l ∈ L, ∃ h ∈ H, ∃ k ∈ K ⊓ L, l = h * k ∧
        ∀ x ∈ K ⊓ L, l * x * l⁻¹ = h * (k * x * k⁻¹) * h⁻¹ ∧ k * x * k⁻¹ ∈ K ⊓ L) ∧
    -- step 5 follows from step 4, and normality of `K` repairs the argument
    (∀ (G : Type u) [Group G] (H K L : Subgroup G), (H : Set G) * (K : Set G) = Set.univ → H ≤ L →
      ((∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) → ((K ⊓ L).subgroupOf L).Normal) ∧
      (K.Normal → ((K ⊓ L).subgroupOf L).Normal)) ∧
    -- the witness in `S4`
    (Subgroup.closure {c} = C ∧ (C : Set S4) * (K : Set S4) = Set.univ ∧ C ⊓ K = ⊥ ∧
      Subgroup.closure {c, t} = D ∧ C ≤ D ∧ ((K ⊓ D : Subgroup S4) : Set S4) = {1, t} ∧
      c * t * c⁻¹ = swap 1 3 ∧ c * t * c⁻¹ ∉ K ∧ ¬((K ⊓ D).subgroupOf D).Normal ∧
      (∃ h ∈ C, ∃ k ∈ K, h * k * h⁻¹ ∉ K) ∧ (∃ k ∈ K, ∃ h ∈ C, k * h * k⁻¹ ∉ C)) ∧
    -- the witness in `S3`
    (let A := alternatingGroup (Fin 3)
     let B := Subgroup.zpowers (swap 0 1 : Perm (Fin 3))
     (A : Set (Perm (Fin 3))) * (B : Set (Perm (Fin 3))) = Set.univ ∧ A ⊓ B = ⊥ ∧
       A ≤ ⊤ ∧ B ⊓ ⊤ = B ∧ ¬B.Normal ∧
       ¬((B ⊓ ⊤).subgroupOf (⊤ : Subgroup (Perm (Fin 3)))).Normal) := by
  have five : ∀ (G : Type u) [Group G] (H K L : Subgroup G), (H : Set G) * (K : Set G) = Set.univ →
      H ≤ L → (∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) → ((K ⊓ L).subgroupOf L).Normal := by
    intro G _ H K L hHK hHL h4
    constructor
    intro x hx l
    have hl : (l : G) ∈ (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) := by
      rw [dedekind hHK hHL]; exact l.2
    obtain ⟨h, hh, k, hk, e⟩ := hl
    change (l : G) * x * (l : G)⁻¹ ∈ K ⊓ L
    refine ⟨?_, L.mul_mem (L.mul_mem l.2 x.2) (L.inv_mem l.2)⟩
    have hx' : (x : G) ∈ K ⊓ L := hx
    have := h4 h hh _ (K.mul_mem (K.mul_mem hk.1 hx'.1) (K.inv_mem hk.1))
    rw [← e]
    simpa [mul_assoc] using this
  have ctc : c * t * c⁻¹ = swap 1 3 := by decide
  have ctK : c * t * c⁻¹ ∉ K := by rw [mem_K]; decide
  have cC : c ∈ C := by change c ∈ CS; decide
  have tK : t ∈ K := by rw [mem_K]; decide
  refine ⟨?_, ?_, ⟨C_eq, CK_univ, C_inf_K, D_eq, C_le_D, D_inf_K, ctc, ctK, ?_,
    ⟨c, cC, t, tK, ctK⟩, ?_⟩, ?_⟩
  · intro G _ H K L hHK hHL l hl
    have : l ∈ (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) := by rw [dedekind hHK hHL]; exact hl
    obtain ⟨h, hh, k, hk, rfl⟩ := this
    exact ⟨h, hh, k, hk, rfl, fun x hx => ⟨by group, mul_mem (mul_mem hk hx) (inv_mem hk)⟩⟩
  · intro G _ H K L hHK hHL
    exact ⟨five G H K L hHK hHL,
      fun hK => five G H K L hHK hHL fun h _ k hk => hK.conj_mem k hk h⟩
  · intro hn
    have tD : t ∈ D := by change t ∈ DS; decide
    have cD : c ∈ D := by change c ∈ DS; decide
    have := hn.conj_mem ⟨t, tD⟩ ⟨tK, tD⟩ ⟨c, cD⟩
    exact ctK this.1
  · refine ⟨a, by rw [mem_K]; decide, c, cC, ?_⟩
    change a * c * a⁻¹ ∉ CS
    decide
  · intro A B
    have hB : ∀ x, x ∈ B ↔ x = 1 ∨ x = swap 0 1 := by
      intro x
      constructor
      · intro hx
        let M : Subgroup (Perm (Fin 3)) := ofFinset {1, swap 0 1} (by decide) (by decide) (by decide)
        have : B ≤ M := by
          rw [Subgroup.zpowers_le]; change swap 0 1 ∈ ({1, swap 0 1} : Finset (Perm (Fin 3))); simp
        simpa [M] using this hx
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    have hnB : ¬B.Normal := by
      intro hn
      have := hn.conj_mem (swap 0 1) (Subgroup.mem_zpowers _) (swap 1 2)
      rw [hB] at this
      revert this; decide
    refine ⟨?_, ?_, le_top, inf_top_eq B, hnB, ?_⟩
    · apply Set.eq_univ_of_forall
      intro g
      have : ∀ g : Perm (Fin 3), ∃ x, Perm.sign x = 1 ∧ ∃ y, (y = 1 ∨ y = swap 0 1) ∧ x * y = g := by
        decide
      obtain ⟨x, hx, y, hy, h⟩ := this g
      exact ⟨x, Perm.mem_alternatingGroup.2 hx, y, (hB y).2 hy, h⟩
    · rw [eq_bot_iff]
      intro x hx
      rcases (hB x).1 hx.2 with h | h
      · exact Subgroup.mem_bot.2 h
      · have := Perm.mem_alternatingGroup.1 hx.1
        rw [h] at this
        exact absurd this (by decide)
    · intro hn
      apply hnB
      constructor
      intro n hnm g
      have := hn.conj_mem ⟨n, trivial⟩ ⟨hnm, trivial⟩ ⟨g, trivial⟩
      exact this.1

/-! ### Exercise 09 -/

/-- x.tech.apply-dedekind-modular-law.09.solution -/
theorem ex09 :
    (∀ (G : Type*) [Group G] (N H L : Subgroup G) [N.Normal], H ⊓ N = ⊥ →
      (N : Set G) * (H : Set G) = Set.univ → N ≤ L →
      (N : Set G) * ((H ⊓ L : Subgroup G) : Set G) = L ∧
      (L : Set G) = ((H ⊓ L : Subgroup G) : Set G) * (N : Set G) ∧
      Nonempty (L ⧸ N.subgroupOf L ≃* (H ⊓ L : Subgroup G))) ∧
    (V.Normal ∧ (V : Set S4) * (K : Set S4) = Set.univ ∧ K ⊓ V = ⊥ ∧
      Subgroup.closure {c, t} = D ∧ V ≤ D ∧ (V.subgroupOf D).index = 2 ∧
      ((K ⊓ D : Subgroup S4) : Set S4) = {1, t}) := by
  constructor
  · intro G _ N H L _ hd hu hNL
    have hD := dedekind hu hNL
    have hsup : (H ⊓ L) ⊔ N = L := by
      apply le_antisymm (sup_le inf_le_right hNL)
      intro l hl
      have : l ∈ (N : Set G) * ((H ⊓ L : Subgroup G) : Set G) := by rw [hD]; exact hl
      obtain ⟨n, hn, h, hh, rfl⟩ := this
      exact mul_mem (Subgroup.mem_sup_right hn) (Subgroup.mem_sup_left hh)
    refine ⟨hD, ?_, ?_⟩
    · rw [← Subgroup.mul_normal (H ⊓ L) N, hsup]
    · let f : (H ⊓ L : Subgroup G) →* L ⧸ N.subgroupOf L :=
        (QuotientGroup.mk' _).comp (Subgroup.inclusion inf_le_right)
      have hf : Function.Bijective f := by
        constructor
        · rw [injective_iff_map_eq_one]
          intro x hx
          have hx' : (x : G) ∈ N := by
            have := (QuotientGroup.eq_one_iff _).1 hx
            exact this
          have : (x : G) ∈ H ⊓ N := ⟨x.2.1, hx'⟩
          rw [hd, Subgroup.mem_bot] at this
          exact Subtype.ext this
        · intro q
          obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective q
          have : (l : G) ∈ (N : Set G) * ((H ⊓ L : Subgroup G) : Set G) := by rw [hD]; exact l.2
          obtain ⟨n, hn, h, hh, e⟩ := this
          refine ⟨⟨h, hh⟩, ?_⟩
          change (QuotientGroup.mk (Subgroup.inclusion inf_le_right ⟨h, hh⟩) : L ⧸ N.subgroupOf L)
            = QuotientGroup.mk l
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
          change h⁻¹ * (l : G) ∈ N
          rw [← e]
          change h⁻¹ * (n * h) ∈ N
          rw [← mul_assoc]
          exact Subgroup.Normal.conj_mem' ‹N.Normal› n hn h
      exact ⟨(MulEquiv.ofBijective f hf).symm⟩
  · have hV : V.Normal := by
      constructor
      intro n hn g
      have : ∀ n ∈ VS, ∀ g : S4, g * n * g⁻¹ ∈ VS := by decide
      exact this n hn g
    have hVD : V ≤ D := fun x hx => (by decide : ∀ x ∈ VS, x ∈ DS) x hx
    refine ⟨hV, ?_, ?_, D_eq, hVD, ?_, D_inf_K⟩
    · have : ∀ g : S4, ∃ x ∈ VS, ∃ y ∈ KS, x * y = g := by decide
      apply Set.eq_univ_of_forall
      intro g
      obtain ⟨x, hx, y, hy, h⟩ := this g
      exact ⟨x, hx, y, (mem_K y).2 hy, h⟩
    · rw [eq_bot_iff]
      intro x hx
      have : ∀ x ∈ VS, x ∈ KS → x = 1 := by decide
      exact Subgroup.mem_bot.2 (this x hx.2 ((mem_K x).1 hx.1))
    · have h := (V.subgroupOf D).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVD).toEquiv] at h
      have h1 : Nat.card V = 4 := (card_ofFinset _ _ _ _).trans (by decide)
      have h2 : Nat.card D = 8 := (card_ofFinset _ _ _ _).trans (by decide)
      rw [h1, h2] at h
      omega

/-! ### Exercise 10 -/

/-- A central involution that is a square lies in the Frattini subgroup. -/
lemma sq_mem_frattini {G : Type*} [Group G] (z x : G) (hz : ∀ g : G, g * z = z * g)
    (h2 : z * z = 1) (hx : x * x = z) : z ∈ frattini G := by
  rw [frattini, Order.radical, Subgroup.mem_iInf]
  intro M
  rw [Subgroup.mem_iInf]
  intro hM
  by_contra hzM
  have htop : M ⊔ Subgroup.zpowers z = ⊤ :=
    hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h =>
      hzM (h ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers z)))
  have : (Subgroup.zpowers z).Normal := by
    constructor
    intro n hn g
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    have : Commute g (z ^ k) := Commute.zpow_right (hz g) k
    rw [this.eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers z k
  have hxm : x ∈ (M : Set G) * (Subgroup.zpowers z : Set G) := by
    rw [← Subgroup.mul_normal, htop]; trivial
  obtain ⟨m, hm, y, hy, e⟩ := hxm
  have hy' : y = 1 ∨ y = z := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have hz2 : z ^ (2 : ℤ) = 1 := by rw [zpow_two, h2]
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left; rw [zpow_mul, hz2, one_zpow]
    · right; rw [zpow_add, zpow_mul, hz2, one_zpow, one_mul, zpow_one]
  have hmm : x * x = m * m := by
    rcases hy' with rfl | rfl
    · simp only [mul_one] at e; rw [← e]
    · have : x * x = (m * m) * (y * y) := by
        rw [← e]
        change m * y * (m * y) = m * m * (y * y)
        rw [mul_assoc, ← mul_assoc y, ← hz m, mul_assoc m y, ← mul_assoc]
      rw [this, h2, mul_one]
  exact hzM (hx ▸ hmm ▸ M.mul_mem hm hm)

lemma coatom_of_half {G : Type*} [Group G] [Finite G] (M : Subgroup G)
    (h : 2 * Nat.card M = Nat.card G) : IsCoatom M := by
  constructor
  · intro ht
    rw [ht, Subgroup.card_top] at h
    have : 0 < Nat.card G := Nat.card_pos
    omega
  · intro N hN
    obtain ⟨k, hk⟩ := N.card_subgroup_dvd_card
    have hlt : Nat.card M < Nat.card N := by
      by_contra hc
      exact hN.ne (Subgroup.eq_of_le_of_card_ge hN.le (by omega))
    have hpos : 0 < Nat.card M := Nat.card_pos
    have : k = 1 := by
      have hk0 : k ≠ 0 := by
        rintro rfl
        have : 0 < Nat.card G := Nat.card_pos
        omega
      by_contra hk1
      have : 2 ≤ k := by omega
      have : Nat.card N * 2 ≤ Nat.card N * k := Nat.mul_le_mul_left _ this
      omega
    apply Subgroup.eq_top_of_card_eq
    rw [hk, this, mul_one]

/-- The Frattini subgroup from a central involution that is a square and coatoms avoiding the rest. -/
lemma frattini_eq_pair {G : Type*} [Group G] [Fintype G] [DecidableEq G] (z x : G)
    (hz : ∀ g : G, g * z = z * g) (h2 : z * z = 1) (hx : x * x = z)
    (h : ∀ g : G, g ≠ 1 → g ≠ z → ∃ S : Finset G, (1 : G) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
      (∀ a ∈ S, a⁻¹ ∈ S) ∧ 2 * S.card = Fintype.card G ∧ g ∉ S) :
    (frattini G : Set G) = {1, z} := by
  ext g
  constructor
  · intro hg
    by_contra hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    obtain ⟨S, s1, sm, si, sc, sg⟩ := h g hc.1 hc.2
    have hco : IsCoatom (ofFinset S s1 sm si) :=
      coatom_of_half _ (by rw [card_ofFinset, Nat.card_eq_fintype_card, sc])
    exact sg (frattini_le_coatom hco hg)
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact sq_mem_frattini _ x hz h2 hx

/-- x.tech.apply-dedekind-modular-law.10.solution -/
theorem ex10 :
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
      (H : Set G) * (frattini G : Set G) = Set.univ →
      (∀ L : Subgroup G, H ≤ L → L = ⊤) ∧ H = ⊤) ∧
    (frattini (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, QuaternionGroup.a 2} ∧
    (frattini (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, DihedralGroup.r 2} ∧
    Nat.card (frattini (Multiplicative (ZMod 8))) = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ H h
    have key : ∀ L : Subgroup G, H ≤ L → L = ⊤ := by
      intro L hL
      apply frattini_nongenerating
      rw [eq_top_iff]
      intro g _
      have : g ∈ (H : Set G) * (frattini G : Set G) := by rw [h]; trivial
      obtain ⟨x, hx, y, hy, rfl⟩ := this
      exact mul_mem (Subgroup.mem_sup_left (hL hx)) (Subgroup.mem_sup_right hy)
    exact ⟨key, key H le_rfl⟩
  · refine frattini_eq_pair _ (QuaternionGroup.a 1) (by decide) (by decide) (by decide) ?_
    intro g h1 h2
    have : ∀ g : QuaternionGroup 2, g ≠ 1 → g ≠ QuaternionGroup.a 2 →
        ∃ y ∈ ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Finset (QuaternionGroup 2)),
        let S : Finset (QuaternionGroup 2) := {1, y, y * y, y * y * y}
        (1 : QuaternionGroup 2) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
        (∀ a ∈ S, a⁻¹ ∈ S) ∧ 2 * S.card = Fintype.card (QuaternionGroup 2) ∧ g ∉ S := by decide
    obtain ⟨y, _, h⟩ := this g h1 h2
    exact ⟨_, h⟩
  · refine frattini_eq_pair _ (DihedralGroup.r 1) (by decide) (by decide) (by decide) ?_
    intro g h1 h2
    have : ∀ g : DihedralGroup 4, g ≠ 1 → g ≠ DihedralGroup.r 2 →
        ∃ S ∈ ({{1, .r 1, .r 2, .r 3}, {1, .r 2, .sr 0, .sr 2}} :
          Finset (Finset (DihedralGroup 4))),
        (1 : DihedralGroup 4) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧
        (∀ a ∈ S, a⁻¹ ∈ S) ∧ 2 * S.card = Fintype.card (DihedralGroup 4) ∧ g ∉ S := by decide
    obtain ⟨S, _, h⟩ := this g h1 h2
    exact ⟨S, h⟩
  · let E : Subgroup (Multiplicative (ZMod 8)) :=
      ofFinset {1, .ofAdd 2, .ofAdd 4, .ofAdd 6} (by decide) (by decide) (by decide)
    have hE : Nat.card E = 4 := (card_ofFinset _ _ _ _).trans (by decide)
    have hco : IsCoatom E := coatom_of_half _ (by
      rw [hE, Nat.card_eq_fintype_card]; decide)
    have hfr : frattini (Multiplicative (ZMod 8)) = E := by
      apply le_antisymm (frattini_le_coatom hco)
      rw [frattini, Order.radical]
      refine le_iInf fun M => le_iInf fun hM => ?_
      have hME : M ≤ E := by
        intro g hg
        by_contra hgE
        have : ∀ g : Multiplicative (ZMod 8), g ∉ ({1, .ofAdd 2, .ofAdd 4, .ofAdd 6} :
            Finset (Multiplicative (ZMod 8))) → ∀ y, ∃ n ∈ Finset.range 8, g ^ n = y := by decide
        apply hM.out.1
        rw [eq_top_iff]
        intro y _
        obtain ⟨n, _, rfl⟩ := this g hgE y
        exact pow_mem hg n
      rcases hME.lt_or_eq with h | h
      · exact absurd (hM.out.2 E h) hco.1
      · exact h.ge
    rw [hfr, hE]

/-! ### Exercise 11 -/

/-- x.tech.apply-dedekind-modular-law.11.solution -/
theorem ex11 {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (K : Subgroup G) [MulAction.IsPretransitive K X] (x : X) (L : Subgroup G)
    (hL : MulAction.stabilizer G x ≤ L) :
    (∀ y : X, ∃ k ∈ K, y ∈ k • MulAction.orbit L x) ∧
    (∀ k ∈ K, ∀ k' ∈ K, k • MulAction.orbit L x = k' • MulAction.orbit L x ∨
      Disjoint (k • MulAction.orbit L x) (k' • MulAction.orbit L x)) ∧
    (K : Set G) * (MulAction.stabilizer G x : Set G) = Set.univ ∧
    ((K ⊓ L : Subgroup G) : Set G) * (MulAction.stabilizer G x : Set G) = L ∧
    MulAction.orbit L x = MulAction.orbit (K ⊓ L : Subgroup G) x := by
  have trans : ∀ y : X, ∃ k ∈ K, k • x = y := by
    intro y
    obtain ⟨⟨k, hk⟩, h⟩ := MulAction.exists_smul_eq K x y
    exact ⟨k, hk, h⟩
  have huniv : (K : Set G) * (MulAction.stabilizer G x : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨k, hk, h⟩ := trans (g • x)
    refine ⟨k, hk, k⁻¹ * g, ?_, mul_inv_cancel_left k g⟩
    change (k⁻¹ * g) • x = x
    rw [mul_smul, ← h, inv_smul_smul]
  have hD : ((K ⊓ L : Subgroup G) : Set G) * (MulAction.stabilizer G x : Set G) = L := by
    ext l
    constructor
    · rintro ⟨j, hj, s, hs, rfl⟩
      exact L.mul_mem hj.2 (hL hs)
    · intro hl
      have : l ∈ (K : Set G) * (MulAction.stabilizer G x : Set G) := by rw [huniv]; trivial
      obtain ⟨k, hk, s, hs, rfl⟩ := this
      have : k ∈ L := by
        have := L.mul_mem hl (L.inv_mem (hL hs))
        simpa using this
      exact ⟨k, ⟨hk, this⟩, s, hs, rfl⟩
  have stab : ∀ g : G, ∀ l ∈ L, ∀ l' ∈ L, (g * l) • x = l' • x → g ∈ L := by
    intro g l hl l' hl' h
    have h1 : l'⁻¹ * g * l ∈ L := by
      apply hL
      change (l'⁻¹ * g * l) • x = x
      rw [mul_assoc, mul_smul, h, inv_smul_smul]
    have := L.mul_mem (L.mul_mem hl' h1) (L.inv_mem hl)
    simpa [mul_assoc] using this
  have same : ∀ g ∈ L, g • MulAction.orbit L x = MulAction.orbit L x := by
    intro g hg
    exact MulAction.smul_orbit (⟨g, hg⟩ : L) x
  refine ⟨?_, ?_, huniv, hD, ?_⟩
  · intro y
    obtain ⟨k, hk, h⟩ := trans y
    exact ⟨k, hk, x, MulAction.mem_orbit_self x, h⟩
  · intro k _ k' _
    rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨y, ⟨_, ⟨⟨l, hl⟩, rfl⟩, h1⟩, ⟨_, ⟨⟨l', hl'⟩, rfl⟩, h2⟩⟩
    have : k'⁻¹ * k ∈ L := by
      refine stab _ l hl l' hl' ?_
      have h1' : k • l • x = y := h1
      have h2' : k' • l' • x = y := h2
      rw [mul_smul, mul_smul, h1', ← h2', inv_smul_smul]
    have := congrArg (k' • ·) (same _ this)
    simpa [smul_smul] using this
  · ext y
    constructor
    · rintro ⟨⟨l, hl⟩, rfl⟩
      rw [← SetLike.mem_coe, ← hD] at hl
      obtain ⟨j, hj, s, hs, rfl⟩ := hl
      refine ⟨⟨j, hj⟩, ?_⟩
      change j • x = (j * s) • x
      rw [mul_smul, show s • x = x from hs]
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨⟨j, hj.2⟩, rfl⟩

/-! ### Exercise 12 -/

/-- `X` is reached: it is `K ⊓ L` for a subgroup `L` above `H`. -/
def Reached {G : Type*} [Group G] (H K X : Subgroup G) : Prop := ∃ L, H ≤ L ∧ K ⊓ L = X

lemma reached_iff {G : Type*} [Group G] (H K X : Subgroup G)
    (hu : (H : Set G) * (K : Set G) = Set.univ) (hX : X ≤ K) :
    Reached H K X ↔ (∃ P : Subgroup G, (P : Set G) = (H : Set G) * (X : Set G)) ∧ H ⊓ K ≤ X := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨⟨L, (dedekind hu hL).symm⟩, le_inf inf_le_right (inf_le_left.trans hL)⟩
  · rintro ⟨⟨P, hP⟩, hle⟩
    have hHP : H ≤ P := by
      intro h hh
      rw [← SetLike.mem_coe, hP]
      exact ⟨h, hh, 1, X.one_mem, mul_one h⟩
    refine ⟨P, hHP, le_antisymm ?_ (le_inf hX ?_)⟩
    · rintro g ⟨hgK, hgP⟩
      change g ∈ (P : Set G) at hgP
      rw [hP] at hgP
      obtain ⟨h, hh, x, hx, rfl⟩ := hgP
      have : h ∈ K := by
        have := K.mul_mem hgK (K.inv_mem (hX hx))
        simpa using this
      exact X.mul_mem (hle ⟨hh, this⟩) hx
    · intro x hx
      rw [← SetLike.mem_coe, hP]
      exact ⟨1, H.one_mem, x, hx, one_mul x⟩

lemma subgroup_iff_comm {G : Type*} [Group G] (H X : Subgroup G) :
    (∃ P : Subgroup G, (P : Set G) = (H : Set G) * (X : Set G)) ↔
      (H : Set G) * (X : Set G) = (X : Set G) * (H : Set G) := by
  constructor
  · rintro ⟨P, hP⟩
    calc (H : Set G) * (X : Set G) = (P : Set G)⁻¹ := by rw [inv_coe_set, hP]
      _ = (X : Set G) * (H : Set G) := by rw [hP, mul_inv_rev, inv_coe_set, inv_coe_set]
  · intro h
    refine ⟨{ carrier := (H : Set G) * (X : Set G)
              one_mem' := ⟨1, H.one_mem, 1, X.one_mem, mul_one 1⟩
              mul_mem' := ?_
              inv_mem' := ?_ }, rfl⟩
    · intro p q hp hq
      have e : ((H : Set G) * (X : Set G)) * ((H : Set G) * (X : Set G))
          = (H : Set G) * (X : Set G) := by
        rw [mul_assoc, ← mul_assoc (X : Set G), ← h, mul_assoc, coe_mul_coe, ← mul_assoc,
          coe_mul_coe]
      rw [← e]
      exact Set.mul_mem_mul hp hq
    · intro p hp
      have : p⁻¹ ∈ ((H : Set G) * (X : Set G))⁻¹ := Set.inv_mem_inv.2 hp
      rw [mul_inv_rev, inv_coe_set, inv_coe_set, ← h] at this
      exact this

lemma reached_V (X : Subgroup S4) (hX : X ≤ K) : Reached V K X := by
  have hV : V.Normal := by
    constructor
    intro n hn g
    have : ∀ n ∈ VS, ∀ g : S4, g * n * g⁻¹ ∈ VS := by decide
    exact this n hn g
  have hu : (V : Set S4) * (K : Set S4) = Set.univ := by
    have : ∀ g : S4, ∃ x ∈ VS, ∃ y ∈ KS, x * y = g := by decide
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨x, hx, y, hy, h⟩ := this g
    exact ⟨x, hx, y, (mem_K y).2 hy, h⟩
  refine (reached_iff V K X hu hX).2 ⟨⟨V ⊔ X, Subgroup.normal_mul V X⟩, ?_⟩
  intro x hx
  have : ∀ x ∈ VS, x ∈ KS → x = 1 := by decide
  rw [this x hx.1 ((mem_K x).1 hx.2)]
  exact one_mem _

lemma reached_C (X : Subgroup S4) (hX : X ≤ K) :
    Reached C K X ↔ (X : Set S4) = {1} ∨ (X : Set S4) = {1, t} ∨ X = K := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    have big : ∀ x, x = a ∨ x = b ∨ x = u → x ∈ K ⊓ L → K ⊓ L = K := fun x hx h =>
      inf_eq_left.2 (K_le_over_C hL hx h.2)
    rcases subgroups_K (K ⊓ L) inf_le_left with h | h | h | h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inr (big a (Or.inl rfl) ?_))
      rw [← SetLike.mem_coe, h]; exact Or.inr rfl
    · refine Or.inr (Or.inr (big b (Or.inr (Or.inl rfl)) ?_))
      rw [← SetLike.mem_coe, h]; exact Or.inr rfl
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (big u (Or.inr (Or.inr rfl)) ?_))
      rw [← SetLike.mem_coe, h]; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | rfl)
    · refine ⟨C, le_rfl, ?_⟩
      apply SetLike.coe_injective
      rw [h, inf_comm, C_inf_K, Subgroup.coe_bot]
    · refine ⟨D, C_le_D, ?_⟩
      apply SetLike.coe_injective
      rw [h, D_inf_K]
    · exact ⟨⊤, le_top, inf_top_eq _⟩

/-- x.tech.apply-dedekind-modular-law.12.solution -/
theorem ex12 :
    -- (a)
    (Subgroup.closure {c} = C ∧ (C : Set S4) * (K : Set S4) = Set.univ ∧
      (∀ X : Subgroup S4, X ≤ K →
        (Reached C K X ↔ (X : Set S4) = {1} ∨ (X : Set S4) = {1, t} ∨ X = K)) ∧
      (∀ X : Subgroup S4, X ≤ K → (X : Set S4) = {1} ∨ (X : Set S4) = {1, a} ∨
        (X : Set S4) = {1, b} ∨ (X : Set S4) = {1, t} ∨ (X : Set S4) = {1, u, u ^ 2} ∨ X = K) ∧
      (∀ X : Subgroup S4, X ≤ K → Reached V K X) ∧ V.Normal ∧ K ⊓ V = ⊥ ∧
      Subgroup.closure {c, t} = D ∧ (C : Set S4) * ({1, t} : Set S4) = D ∧
      Nat.card ((C : Set S4) * ({1, a} : Set S4) : Set S4) = 8 ∧
      (C : Set S4) * ({1, a} : Set S4) ≠ D ∧
      (∀ L : Subgroup S4, C ≤ L → Nat.card L = 8 → L = D) ∧
      Nat.card ((C : Set S4) * ({1, u, u ^ 2} : Set S4) : Set S4) = 12 ∧
      c ∈ (C : Set S4) * ({1, u, u ^ 2} : Set S4) ∧ c ∉ alternatingGroup (Fin 4) ∧
      (∀ L : Subgroup S4, Nat.card L = 12 → L = alternatingGroup (Fin 4))) ∧
    -- (b)
    (∀ (G : Type*) [Group G] (H K X : Subgroup G), (H : Set G) * (K : Set G) = Set.univ →
      H ⊓ K = ⊥ → X ≤ K →
      (Reached H K X ↔ ∃ P : Subgroup G, (P : Set G) = (H : Set G) * (X : Set G)) ∧
      (Reached H K X ↔ (H : Set G) * (X : Set G) = (X : Set G) * (H : Set G))) ∧
    -- (c) and the closing remarks
    (∀ (G : Type*) [Group G] (H K : Subgroup G), (H : Set G) * (K : Set G) = Set.univ →
      (∀ X : Subgroup G, X ≤ K → (Reached H K X ↔
        (∃ P : Subgroup G, (P : Set G) = (H : Set G) * (X : Set G)) ∧ H ⊓ K ≤ X)) ∧
      (∀ L M : Subgroup G, H ≤ L → H ≤ M → (K ⊓ L ≤ K ⊓ M ↔ L ≤ M)) ∧
      (H.Normal → ∀ X : Subgroup G, X ≤ K → H ⊓ K ≤ X → Reached H K X) ∧
      (K : Set G) * (H : Set G) = Set.univ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hV : V.Normal := by
      constructor
      intro n hn g
      have : ∀ n ∈ VS, ∀ g : S4, g * n * g⁻¹ ∈ VS := by decide
      exact this n hn g
    have hKV : K ⊓ V = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have : ∀ x ∈ VS, x ∈ KS → x = 1 := by decide
      exact Subgroup.mem_bot.2 (this x hx.2 ((mem_K x).1 hx.1))
    have hC : (C : Set S4) = (CS : Set S4) := rfl
    have prod : ∀ T : Finset S4, (C : Set S4) * (T : Set S4) = ((CS * T : Finset S4) : Set S4) := by
      intro T; rw [hC, Finset.coe_mul]
    have p2 : ∀ y : S4, (C : Set S4) * ({1, y} : Set S4) = ((CS * {1, y} : Finset S4) : Set S4) := by
      intro y; rw [← prod]; simp
    have p3 : (C : Set S4) * ({1, u, u ^ 2} : Set S4)
        = ((CS * {1, u, u ^ 2} : Finset S4) : Set S4) := by
      rw [← prod]; simp
    have hD : (D : Set S4) = (DS : Set S4) := rfl
    refine ⟨C_eq, CK_univ, reached_C, subgroups_K, reached_V, hV, hKV, D_eq, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [p2, hD, Finset.coe_inj]; decide
    · rw [p2, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    · rw [p2, hD, Ne, Finset.coe_inj]; decide
    · intro L hL h8
      have hdd := dedekind CK_univ hL
      have hbot : C ⊓ (K ⊓ L) = ⊥ := by rw [← inf_assoc, C_inf_K, bot_inf_eq]
      have hc := card_of_factorisation hL inf_le_right hbot hdd
      have h4 : Nat.card C = 4 := (card_ofFinset _ _ _ _).trans (by decide)
      rw [h8, h4] at hc
      have h2 : Nat.card (K ⊓ L : Subgroup S4) = 2 := by omega
      rcases (reached_C _ inf_le_left).1 ⟨L, hL, rfl⟩ with h | h | h
      · rw [← SetLike.coe_sort_coe, h] at h2
        simp at h2
      · have h' : (D : Set S4) = (C : Set S4) * ((K ⊓ D : Subgroup S4) : Set S4) :=
          (dedekind CK_univ C_le_D).symm
        apply SetLike.coe_injective
        rw [h', D_inf_K, ← h, hdd]
      · rw [h] at h2
        have h6 : Nat.card K = 6 := by
          have e : K = ofFinset KS (by decide) (by decide) (by decide) := by
            ext x; exact mem_K x
          rw [e, card_ofFinset]; decide
        omega
    · rw [p3, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    · rw [p3, Finset.mem_coe]; decide
    · rw [Perm.mem_alternatingGroup]; decide
    · intro L h12
      apply Perm.eq_alternatingGroup_of_index_eq_two
      have h := L.card_mul_index
      have h24 : Nat.card S4 = 24 := by
        rw [Nat.card_eq_fintype_card]; decide
      rw [h12, h24] at h
      omega
  · intro G _ H K X hu hbot hX
    have h := reached_iff H K X hu hX
    have h' : Reached H K X ↔ ∃ P : Subgroup G, (P : Set G) = (H : Set G) * (X : Set G) := by
      rw [h, hbot]; exact and_iff_left bot_le
    exact ⟨h', h'.trans (subgroup_iff_comm H X)⟩
  · intro G _ H K hu
    refine ⟨fun X hX => reached_iff H K X hu hX, ?_, ?_, ?_⟩
    · intro L M hL hM
      constructor
      · intro h l hl
        rw [← SetLike.mem_coe, ← dedekind hu hL] at hl
        obtain ⟨x, hx, y, hy, rfl⟩ := hl
        exact M.mul_mem (hM hx) (h hy).2
      · exact fun h => inf_le_inf_left K h
    · intro _ X hX hle
      exact (reached_iff H K X hu hX).2 ⟨⟨H ⊔ X, Subgroup.normal_mul H X⟩, hle⟩
    · have := congrArg (·⁻¹) hu
      simpa [mul_inv_rev] using this

end Arche.Lessons.Sol.L8.B45
