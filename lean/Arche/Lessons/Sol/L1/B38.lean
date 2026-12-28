import Mathlib

/-!
Solutions of the exercises on Dedekind's modular law and on subgroups of index two.
-/

namespace Arche.Lessons.Sol.L1.B38

open Equiv Equiv.Perm Subgroup
open scoped Pointwise

/-! ### Helpers -/

lemma mem_closure_iff_of {G : Type*} [Group G] (s : Set G) (S : Finset G) (h1 : (1 : G) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) [Finite G] (hs : ∀ x ∈ s, x ∈ S)
    (hg : ∀ x ∈ S, x ∈ closure s) : (closure s : Set G) = (S : Set G) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submonoid.closure s := by
      rw [← Subgroup.closure_toSubmonoid_of_isOfFinOrder (fun x _ => isOfFinOrder_of_finite x)]
      exact hx
    let M : Submonoid G := { carrier := S, one_mem' := h1, mul_mem' := fun ha hb => hm _ ha _ hb }
    have : Submonoid.closure s ≤ M := Submonoid.closure_le.mpr hs
    exact this hx'
  · intro x hx
    exact hg x hx

/-! ### Dedekind's law, exercise 9 -/

def c4 : Perm (Fin 4) := swap 0 1 * swap 1 2
def d4 : Perm (Fin 4) := finRotate 4
def t4 : Perm (Fin 4) := swap 0 2

def Cfin : Finset (Perm (Fin 4)) := {1, c4, c4 * c4}
def Dfin : Finset (Perm (Fin 4)) :=
  {1, d4, d4 * d4, d4 * d4 * d4, t4, d4 * t4, d4 * d4 * t4, d4 * d4 * d4 * t4}

lemma C_eq : (zpowers c4 : Set (Perm (Fin 4))) = (Cfin : Set (Perm (Fin 4))) := by
  rw [zpowers_eq_closure]
  refine mem_closure_iff_of _ Cfin (by decide) (by decide) (by simp [Cfin]) ?_
  intro x hx
  have hc : c4 ∈ closure ({c4} : Set (Perm (Fin 4))) := subset_closure rfl
  simp only [Cfin, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  exacts [one_mem _, hc, mul_mem hc hc]

lemma D_eq : (closure ({d4, t4} : Set (Perm (Fin 4))) : Set (Perm (Fin 4))) =
    (Dfin : Set (Perm (Fin 4))) := by
  refine mem_closure_iff_of _ Dfin (by decide) (by decide) ?_ ?_
  · intro x hx
    rcases hx with rfl | rfl <;> decide
  intro x hx
  have hd : d4 ∈ closure ({d4, t4} : Set (Perm (Fin 4))) := subset_closure (Or.inl rfl)
  have ht : t4 ∈ closure ({d4, t4} : Set (Perm (Fin 4))) := subset_closure (Or.inr rfl)
  simp only [Dfin, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [one_mem _, hd, mul_mem hd hd, mul_mem (mul_mem hd hd) hd, ht, mul_mem hd ht,
    mul_mem (mul_mem hd hd) ht, mul_mem (mul_mem (mul_mem hd hd) hd) ht]

/-- x.grp.cosets.dedekind-law.09.solution -/
theorem dedekind_law_09 :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), (∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k) →
      H ⊓ K = ⊥ → H ≤ L →
      (L : Set G) = (H : Set G) * ((L ⊓ K : Subgroup G) : Set G) ∧ H ⊓ (L ⊓ K) = ⊥) ∧
    (let C : Subgroup (Perm (Fin 4)) := zpowers c4;
     let D : Subgroup (Perm (Fin 4)) := closure {d4, t4};
     let V : Set (Perm (Fin 4)) :=
       {1, swap 0 2 * swap 1 3, swap 0 1 * swap 2 3, swap 0 3 * swap 1 2};
     let E : Set (Perm (Fin 4)) := {1, swap 0 2};
     Nat.card D = 8 ∧ (C : Set (Perm (Fin 4))) * (D : Set (Perm (Fin 4))) = Set.univ ∧
     C ⊓ D = ⊥ ∧
     ((alternatingGroup (Fin 4) : Set (Perm (Fin 4))) ∩ D = V ∧
       (alternatingGroup (Fin 4) : Set (Perm (Fin 4))) = (C : Set (Perm (Fin 4))) * V ∧
       Nat.card C * V.ncard = 12) ∧
     ((MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) : Set (Perm (Fin 4))) ∩ D = E ∧
       (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) : Set (Perm (Fin 4))) =
         (C : Set (Perm (Fin 4))) * E ∧ Nat.card C * E.ncard = 6)) := by
  constructor
  · intro G _ H K L hf hHK hHL
    constructor
    · ext g
      constructor
      · intro hg
        obtain ⟨h, hh, k, hk, rfl⟩ := hf g
        have hkL : k ∈ L := by
          have := mul_mem (inv_mem (hHL hh)) hg
          simpa [mul_assoc] using this
        exact Set.mul_mem_mul hh ⟨hkL, hk⟩
      · rintro ⟨h, hh, k, hk, rfl⟩
        exact mul_mem (hHL hh) hk.1
    · rw [eq_bot_iff]
      intro x hx
      rw [← hHK]
      exact ⟨hx.1, hx.2.2⟩
  · intro C D V E
    have hC : (C : Set (Perm (Fin 4))) = (Cfin : Set _) := C_eq
    have hD : (D : Set (Perm (Fin 4))) = (Dfin : Set _) := D_eq
    have hCc : Nat.card C = 3 := by
      change Nat.card (C : Set (Perm (Fin 4))) = 3
      rw [hC, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    have hDc : Nat.card D = 8 := by
      change Nat.card (D : Set (Perm (Fin 4))) = 8
      rw [hD, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
    have hV : V = (({1, swap 0 2 * swap 1 3, swap 0 1 * swap 2 3, swap 0 3 * swap 1 2} :
        Finset (Perm (Fin 4))) : Set _) := by simp [V]
    have hE : E = (({1, swap 0 2} : Finset (Perm (Fin 4))) : Set _) := by simp [E]
    have hA : (alternatingGroup (Fin 4) : Set (Perm (Fin 4))) =
        ((Finset.univ.filter fun p : Perm (Fin 4) => sign p = 1) : Set _) := by
      ext p; simp [mem_alternatingGroup]
    have hS : (MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4) : Set (Perm (Fin 4))) =
        ((Finset.univ.filter fun p : Perm (Fin 4) => p 3 = 3) : Set _) := by
      ext p; simp [MulAction.mem_stabilizer_iff]
    refine ⟨hDc, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hC, hD, ← Finset.coe_mul, ← Finset.coe_univ, Finset.coe_inj]; decide
    · rw [eq_bot_iff]
      intro x hx
      have h1 : x ∈ Cfin := by
        have : x ∈ (C : Set (Perm (Fin 4))) := hx.1
        rwa [hC] at this
      have h2 : x ∈ Dfin := by
        have : x ∈ (D : Set (Perm (Fin 4))) := hx.2
        rwa [hD] at this
      have : ∀ y ∈ Cfin, y ∈ Dfin → y = 1 := by decide
      exact this x h1 h2
    · rw [hA, hD, hV, ← Finset.coe_inter, Finset.coe_inj]; decide
    · rw [hA, hC, hV, ← Finset.coe_mul, Finset.coe_inj]; decide
    · rw [hCc, hV, Set.ncard_coe_finset]; decide
    · rw [hS, hD, hE, ← Finset.coe_inter, Finset.coe_inj]; decide
    · rw [hS, hC, hE, ← Finset.coe_mul, Finset.coe_inj]; decide
    · rw [hCc, hE, Set.ncard_coe_finset]; decide

/-! ### Exercise 11 -/

lemma dedekind_11_half {G : Type*} [Group G] (H K N M : Subgroup G) [Finite H] [Finite K]
    [Finite N] (hH : (Nat.card N).Coprime (Nat.card H))
    (hK : (Nat.card N).Coprime (Nat.card K))
    (hM : (M : Set G) = (H : Set G) * (K : Set G))
    (hN : (H : Set G) * (N : Set G) = (K : Set G) * (N : Set G)) : H ≤ K ∧ K ≤ H := by
  have hHM : H ≤ M := fun x hx => by
    rw [← SetLike.mem_coe, hM]
    exact ⟨x, hx, 1, one_mem K, mul_one x⟩
  have hKM : K ≤ M := fun x hx => by
    rw [← SetLike.mem_coe, hM]
    exact ⟨1, one_mem H, x, hx, one_mul x⟩
  have hdvd : Nat.card M ∣ Nat.card H * Nat.card K := by
    have h1 : Nat.card M = Nat.card ((H : Set G) * (K : Set G) : Set G) := by
      change Nat.card (M : Set G) = _; rw [hM]
    have h2 : (QuotientGroup.mk : G → G ⧸ K) '' (H : Set G) =
        MulAction.orbit H ((1 : G) : G ⧸ K) := by
      ext q
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨⟨h, hh⟩, by change ((h * 1 : G) : G ⧸ K) = _; rw [mul_one]⟩
      · rintro ⟨⟨h, hh⟩, rfl⟩
        exact ⟨h, hh, by change _ = ((h * 1 : G) : G ⧸ K); rw [mul_one]⟩
    have h3 : Nat.card (MulAction.orbit H ((1 : G) : G ⧸ K)) ∣ Nat.card H := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H ((1 : G) : G ⧸ K))]
      exact Subgroup.index_dvd_card _
    rw [h1, Subgroup.card_mul_eq_card_subgroup_mul_card_quotient K (H : Set G), h2,
      mul_comm (Nat.card H)]
    exact mul_dvd_mul_left _ h3
  have hNM : ∀ x, x ∈ N → x ∈ M → x = 1 := by
    intro x hxN hxM
    have hc : (Nat.card N).Coprime (Nat.card M) :=
      Nat.Coprime.coprime_dvd_right hdvd (hH.mul_right hK)
    have h1 : orderOf x ∣ Nat.card N := Subgroup.orderOf_dvd_natCard N hxN
    have h2 : orderOf x ∣ Nat.card M := Subgroup.orderOf_dvd_natCard M hxM
    have : orderOf x ∣ 1 := hc ▸ Nat.dvd_gcd h1 h2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)
  have key : ∀ A B : Subgroup G, A ≤ M → B ≤ M →
      (A : Set G) * (N : Set G) = (B : Set G) * (N : Set G) → A ≤ B := by
    intro A B hA hB h a ha
    have : a ∈ (B : Set G) * (N : Set G) := h ▸ ⟨a, ha, 1, one_mem N, mul_one a⟩
    obtain ⟨b, hb, n, hn, rfl⟩ := this
    have hnM : n ∈ M := by
      have := mul_mem (inv_mem (hB hb)) (hA ha)
      simpa [mul_assoc] using this
    have := hNM n hn hnM
    subst this
    simpa using hb
  exact ⟨key H K hHM hKM hN, key K H hKM hHM hN.symm⟩

/-- x.grp.cosets.dedekind-law.11.solution -/
theorem dedekind_law_11 :
    (∀ (G : Type*) [Group G] (H K N : Subgroup G) [Finite H] [Finite K] [Finite N],
      (Nat.card N).Coprime (Nat.card H) → (Nat.card N).Coprime (Nat.card K) →
      (∃ M : Subgroup G, (M : Set G) = (H : Set G) * (K : Set G)) →
      (H : Set G) * (N : Set G) = (K : Set G) * (N : Set G) → H = K) ∧
    (let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1);
     let K : Subgroup (Perm (Fin 3)) := zpowers (swap 0 2);
     let c : Perm (Fin 3) := swap 0 1 * swap 1 2;
     let N : Subgroup (Perm (Fin 3)) := zpowers c;
     Nat.card N = 3 ∧ Nat.card H = 2 ∧ Nat.card K = 2 ∧
     (H : Set (Perm (Fin 3))) * (N : Set (Perm (Fin 3))) = Set.univ ∧
     (K : Set (Perm (Fin 3))) * (N : Set (Perm (Fin 3))) = Set.univ ∧ H ≠ K ∧
     (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) = {1, swap 0 1, swap 0 2, c * c} ∧
     ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))).ncard = 4 ∧
     (¬ ∃ M : Subgroup (Perm (Fin 3)), (M : Set (Perm (Fin 3))) =
       (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) ∧
     (N : Set (Perm (Fin 3))) ∩ ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) =
       {1, c * c}) ∧
    (∃ H K N : Subgroup (Multiplicative (ZMod 2)),
      (∃ M : Subgroup (Multiplicative (ZMod 2)), (M : Set (Multiplicative (ZMod 2))) =
        (H : Set (Multiplicative (ZMod 2))) * (K : Set (Multiplicative (ZMod 2)))) ∧
      Nat.card N = 2 ∧ Nat.card H = 1 ∧ (Nat.card N).Coprime (Nat.card H) ∧
      (H : Set (Multiplicative (ZMod 2))) * (N : Set (Multiplicative (ZMod 2))) =
        (K : Set (Multiplicative (ZMod 2))) * (N : Set (Multiplicative (ZMod 2))) ∧ H ≠ K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H K N _ _ _ hH hK ⟨M, hM⟩ hN
    have h := dedekind_11_half H K N M hH hK hM hN
    exact le_antisymm h.1 h.2
  · intro H K c N
    have two : ∀ x : Perm (Fin 3), x * x = 1 → x ≠ 1 →
        (zpowers x : Set (Perm (Fin 3))) = (({1, x} : Finset _) : Set _) := by
      intro x hx _
      rw [zpowers_eq_closure]
      refine mem_closure_iff_of _ {1, x} (by simp) ?_ (by simp) ?_
      · intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hx]
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        exacts [one_mem _, subset_closure rfl]
    have hH : (H : Set (Perm (Fin 3))) = (({1, swap 0 1} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) :=
      two (swap 0 1) (by decide) (by decide)
    have hK : (K : Set (Perm (Fin 3))) = (({1, swap 0 2} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) :=
      two (swap 0 2) (by decide) (by decide)
    have hNs : (N : Set (Perm (Fin 3))) = (({1, c, c * c} : Finset _) : Set _) := by
      change ((zpowers c : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) =
        (({1, c, c * c} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3)))
      rw [zpowers_eq_closure]
      refine mem_closure_iff_of _ {1, c, c * c} (by simp) (by decide) (by simp) ?_
      intro y hy
      have hc : c ∈ closure ({c} : Set (Perm (Fin 3))) := subset_closure rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [one_mem _, hc, mul_mem hc hc]
    have card : ∀ (A : Subgroup (Perm (Fin 3))) (S : Finset (Perm (Fin 3))),
        (A : Set (Perm (Fin 3))) = S → Nat.card A = S.card := by
      intro A S h
      change Nat.card (A : Set (Perm (Fin 3))) = _
      rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hHK : (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) =
        (({1, swap 0 1, swap 0 2, c * c} : Finset _) : Set _) := by
      rw [hH, hK, ← Finset.coe_mul, Finset.coe_inj]; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card N _ hNs]; decide
    · rw [card H _ hH]; decide
    · rw [card K _ hK]; decide
    · rw [hH, hNs, ← Finset.coe_mul, ← Finset.coe_univ, Finset.coe_inj]; decide
    · rw [hK, hNs, ← Finset.coe_mul, ← Finset.coe_univ, Finset.coe_inj]; decide
    · intro h
      have : (H : Set (Perm (Fin 3))) = (K : Set (Perm (Fin 3))) := by rw [h]
      rw [hH, hK, Finset.coe_inj] at this
      revert this; decide
    · rw [hHK]; simp
    · rw [hHK, Set.ncard_coe_finset]; decide
    · rintro ⟨M, hM⟩
      rw [hHK] at hM
      have h1 : swap 0 1 ∈ M := by
        rw [← SetLike.mem_coe, hM]; simp
      have h2 : swap 0 2 ∈ M := by
        rw [← SetLike.mem_coe, hM]; simp
      have h3 := inv_mem (mul_mem h1 h2)
      rw [← SetLike.mem_coe, hM, Finset.mem_coe] at h3
      revert h3; decide
    · rw [hHK, hNs, ← Finset.coe_inter]
      have : ({1, c, c * c} : Finset (Perm (Fin 3))) ∩ {1, swap 0 1, swap 0 2, c * c} =
          {1, c * c} := by decide
      rw [this]; simp
  · refine ⟨⊥, ⊤, ⊤, ⟨⊤, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · ext x; simp
    · rw [Subgroup.card_top]; simp
    · simp
    · simp
    · ext x; simp
    · exact bot_ne_top

/-! ### Exercises 12, 13: chains of subgroups -/

/-- The identity of the exercise. -/
def JoinId {G : Type*} [Group G] (H K L : Subgroup G) : Prop := H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L

lemma join_eq_self {G : Type*} [Group G] (H K : Subgroup G) : JoinId H K H := by
  unfold JoinId
  rw [sup_eq_left.mpr inf_le_right, inf_eq_right.mpr le_sup_left]

lemma join_top {G : Type*} [Group G] (H K : Subgroup G) : JoinId H K ⊤ := by
  unfold JoinId; simp

lemma join_bot {G : Type*} [Group G] (K L : Subgroup G) : JoinId ⊥ K L := by
  unfold JoinId; simp

lemma join_small {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 8)
    (H K L : Subgroup G) (hHL : H ≤ L) : JoinId H K L := by
  by_cases h1 : H = ⊥
  · subst h1; exact join_bot K L
  by_cases h2 : H = L
  · subst h2; exact join_eq_self H K
  by_cases h3 : L = ⊤
  · subst h3; exact join_top H K
  exfalso
  obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hHL
  obtain ⟨c, hc⟩ := Subgroup.card_subgroup_dvd_card L
  have hH1 : Nat.card H ≠ 1 := fun h => h1 (Subgroup.card_eq_one.mp h)
  have hH0 : 0 < Nat.card H := Nat.card_pos
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact h2 (Subgroup.eq_of_le_of_card_ge hHL (by omega))
  have hc1 : c ≠ 1 := by
    rintro rfl
    exact h3 (Subgroup.eq_top_of_card_eq L (by omega))
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : 0 < Nat.card L := Nat.card_pos
    omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : 0 < Nat.card G := Nat.card_pos
    omega
  have : 2 * 2 * 2 ≤ Nat.card H * b * c :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  rw [← hb, ← hc] at this
  omega

open DihedralGroup in
def H8 : Subgroup (DihedralGroup 4) := zpowers (sr 0)
open DihedralGroup in
def L8 : Subgroup (DihedralGroup 4) := closure {r 2, sr 0}
open DihedralGroup in
def K8 : Subgroup (DihedralGroup 4) := zpowers (sr 1)

open DihedralGroup in
lemma H8_eq : (H8 : Set (DihedralGroup 4)) = (({1, sr 0} : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) := by
  rw [H8, zpowers_eq_closure]
  refine mem_closure_iff_of _ {1, sr 0} (by decide) (by decide) (by simp) ?_
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  exacts [one_mem _, subset_closure rfl]

open DihedralGroup in
lemma K8_eq : (K8 : Set (DihedralGroup 4)) = (({1, sr 1} : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) := by
  rw [K8, zpowers_eq_closure]
  refine mem_closure_iff_of _ {1, sr 1} (by decide) (by decide) (by simp) ?_
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  exacts [one_mem _, subset_closure rfl]

open DihedralGroup in
lemma L8_eq : (L8 : Set (DihedralGroup 4)) = (({1, r 2, sr 0, sr 2} : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) := by
  rw [L8]
  refine mem_closure_iff_of _ {1, r 2, sr 0, sr 2} (by decide) (by decide)
    (by rintro x (rfl | rfl) <;> decide) ?_
  intro y hy
  have h1 : (r 2 : DihedralGroup 4) ∈ closure {r 2, sr 0} := subset_closure (Or.inl rfl)
  have h2 : (sr 0 : DihedralGroup 4) ∈ closure {r 2, sr 0} := subset_closure (Or.inr rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact h1
  · exact h2
  · have : (sr 2 : DihedralGroup 4) = sr 0 * r 2 := by decide
    rw [this]; exact mul_mem h2 h1

open DihedralGroup in
lemma d4_facts : H8 ≤ L8 ∧ H8 ⊔ (K8 ⊓ L8) = H8 ∧ (H8 ⊔ K8) = ⊤ ∧ (H8 ⊔ K8) ⊓ L8 = L8 ∧
    H8 ≠ L8 ∧ Nat.card H8 = 2 ∧ Nat.card L8 = 4 ∧ K8 ⊓ L8 = ⊥ := by
  have card : ∀ (A : Subgroup (DihedralGroup 4)) (S : Finset (DihedralGroup 4)),
      (A : Set (DihedralGroup 4)) = S → Nat.card A = S.card := by
    intro A S h
    change Nat.card (A : Set (DihedralGroup 4)) = _
    rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hHL : H8 ≤ L8 := by
    rw [← SetLike.coe_subset_coe, H8_eq, L8_eq, Finset.coe_subset]; decide
  have hKL : K8 ⊓ L8 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 : x ∈ (K8 : Set (DihedralGroup 4)) := hx.1
    have h2 : x ∈ (L8 : Set (DihedralGroup 4)) := hx.2
    rw [K8_eq, Finset.mem_coe] at h1
    rw [L8_eq, Finset.mem_coe] at h2
    have : ∀ y ∈ ({1, sr 1} : Finset (DihedralGroup 4)), y ∈ ({1, r 2, sr 0, sr 2} : Finset _) →
        y = 1 := by decide
    exact this x h1 h2
  have htop : H8 ⊔ K8 = ⊤ := by
    have hs : (sr 0 : DihedralGroup 4) ∈ H8 ⊔ K8 := Subgroup.mem_sup_left (mem_zpowers _)
    have ht : (sr 1 : DihedralGroup 4) ∈ H8 ⊔ K8 := Subgroup.mem_sup_right (mem_zpowers _)
    have hr : (r 1 : DihedralGroup 4) ∈ H8 ⊔ K8 := by
      have : (r 1 : DihedralGroup 4) = sr 0 * sr 1 := by decide
      rw [this]; exact mul_mem hs ht
    rw [eq_top_iff]
    intro x _
    have : ∀ y : DihedralGroup 4, y = 1 ∨ y = r 1 ∨ y = r 1 * r 1 ∨ y = r 1 * r 1 * r 1 ∨
        y = sr 0 ∨ y = sr 0 * r 1 ∨ y = sr 0 * r 1 * r 1 ∨ y = sr 0 * r 1 * r 1 * r 1 := by
      decide
    rcases this x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, hr, mul_mem hr hr, mul_mem (mul_mem hr hr) hr, hs, mul_mem hs hr,
      mul_mem (mul_mem hs hr) hr, mul_mem (mul_mem (mul_mem hs hr) hr) hr]
  have cH : Nat.card H8 = 2 := by rw [card _ _ H8_eq]; decide
  have cL : Nat.card L8 = 4 := by rw [card _ _ L8_eq]; decide
  refine ⟨hHL, by rw [hKL, sup_bot_eq], htop, by rw [htop, top_inf_eq], ?_, cH, cL, hKL⟩
  intro h
  rw [h, cL] at cH
  exact absurd cH (by decide)

/-- x.grp.cosets.dedekind-law.12.solution -/
theorem dedekind_law_12 :
    (Nat.card (DihedralGroup 4) = 8 ∧ H8 ≤ L8 ∧ K8 ⊓ L8 = ⊥ ∧ H8 ⊔ (K8 ⊓ L8) = H8 ∧
      Nat.card H8 = 2 ∧ H8 ⊔ K8 = ⊤ ∧ (H8 ⊔ K8) ⊓ L8 = L8 ∧ Nat.card L8 = 4 ∧
      H8 ⊔ (K8 ⊓ L8) ≠ (H8 ⊔ K8) ⊓ L8) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L →
      (H = L → H ⊔ (K ⊓ L) = H ∧ (H ⊔ K) ⊓ L = H) ∧
      (L = ⊤ → H ⊔ (K ⊓ L) = H ⊔ K ∧ (H ⊔ K) ⊓ L = H ⊔ K) ∧
      (H = ⊥ → H ⊔ (K ⊓ L) = K ⊓ L ∧ (H ⊔ K) ⊓ L = K ⊓ L)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ H K L : Subgroup G, H ≤ L →
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := d4_facts
  refine ⟨⟨by rw [DihedralGroup.nat_card], h1, h8, h2, h6, h3, h4, h7, ?_⟩, ?_, ?_⟩
  · rw [h2, h4]; exact h5
  · intro G _ H K L _
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact ⟨sup_eq_left.mpr inf_le_right, inf_eq_right.mpr le_sup_left⟩
    · rintro rfl; simp
    · rintro rfl; simp
  · intro G _ _ hG H K L hHL
    exact join_small hG H K L hHL

/-- Permuting subgroups. -/
def Permuting (G : Type*) [Group G] : Prop :=
  ∀ H K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)

lemma permuting_of_comm (G : Type*) [Group G] (h : ∀ a b : G, a * b = b * a) : Permuting G := by
  intro H K
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, h b a⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, h b a⟩

lemma join_of_permuting (G : Type*) [Group G] (hp : Permuting G) (H K L : Subgroup G)
    (hHL : H ≤ L) : H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L := by
  apply le_antisymm
  · exact le_inf (sup_le_sup_left inf_le_left _) (sup_le hHL inf_le_right)
  · rintro x ⟨hx, hxL⟩
    have hperm := hp H K
    let M : Subgroup G :=
      { carrier := (H : Set G) * (K : Set G)
        one_mem' := ⟨1, one_mem H, 1, one_mem K, mul_one 1⟩
        mul_mem' := by
          intro a b ha hb
          have e : (H : Set G) * (K : Set G) * ((H : Set G) * (K : Set G)) =
              (H : Set G) * (K : Set G) := by
            rw [mul_assoc, ← mul_assoc (K : Set G), ← hperm, mul_assoc (H : Set G),
              coe_mul_coe K, ← mul_assoc, coe_mul_coe H]
          rw [← e]; exact Set.mul_mem_mul ha hb
        inv_mem' := by
          rintro a ⟨h, hh, k, hk, rfl⟩
          rw [hperm]
          exact ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, (mul_inv_rev h k).symm⟩ }
    have hM : H ⊔ K ≤ M := sup_le
      (fun a ha => ⟨a, ha, 1, one_mem K, mul_one a⟩)
      (fun a ha => ⟨1, one_mem H, a, ha, one_mul a⟩)
    obtain ⟨h, hh, k, hk, rfl⟩ := hM hx
    have hkL : k ∈ L := by
      have := mul_mem (inv_mem (hHL hh)) hxL
      simpa [mul_assoc] using this
    exact mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right (show k ∈ K ⊓ L from ⟨hk, hkL⟩))

open QuaternionGroup in
lemma q8_permuting : Permuting (QuaternionGroup 2) := by
  have key1 : ∀ h k : QuaternionGroup 2, k * h = h * k ∨ k * h = h ^ 3 * k := by decide
  have key2 : ∀ h k : QuaternionGroup 2, h * k = k * h ∨ h * k = k ^ 3 * h := by decide
  intro H K
  ext x
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    change h * k ∈ (K : Set (QuaternionGroup 2)) * (H : Set (QuaternionGroup 2))
    rcases key2 h k with e | e
    · rw [e]; exact Set.mul_mem_mul hk hh
    · rw [e]; exact Set.mul_mem_mul (pow_mem hk 3) hh
  · rintro ⟨k, hk, h, hh, rfl⟩
    change k * h ∈ (H : Set (QuaternionGroup 2)) * (K : Set (QuaternionGroup 2))
    rcases key1 h k with e | e
    · rw [e]; exact Set.mul_mem_mul hh hk
    · rw [e]; exact Set.mul_mem_mul (pow_mem hh 3) hk

open QuaternionGroup in
lemma q8_subgroups (H : Subgroup (QuaternionGroup 2)) :
    H = ⊥ ∨ H = zpowers (a 2) ∨ H = zpowers (a 1) ∨ H = zpowers (xa 0) ∨
      H = zpowers (xa 1) ∨ H = ⊤ := by
  classical
  have cyc : ∀ g : QuaternionGroup 2, g ∈ H → zpowers g ≤ H := fun g hg => zpowers_le.mpr hg
  have gen : ∀ x y : QuaternionGroup 2, x ∈ H → y ∈ H →
      (∀ z : QuaternionGroup 2, ∃ i j : Fin 4, z = x ^ (i : ℕ) * y ^ (j : ℕ)) → H = ⊤ := by
    intro x y hx hy h
    rw [eq_top_iff]
    intro z _
    obtain ⟨i, j, rfl⟩ := h z
    exact mul_mem (pow_mem hx _) (pow_mem hy _)
  have mz : ∀ g z : QuaternionGroup 2, (∃ i : Fin 4, z = g ^ (i : ℕ)) → z ∈ zpowers g := by
    rintro g z ⟨i, rfl⟩; exact pow_mem (mem_zpowers g) _
  have four : ∀ g : QuaternionGroup 2, g ∈ H →
      (∀ h : QuaternionGroup 2, (∃ i : Fin 4, h = g ^ (i : ℕ)) ∨
        (∀ z : QuaternionGroup 2, ∃ i j : Fin 4, z = g ^ (i : ℕ) * h ^ (j : ℕ))) →
      H = zpowers g ∨ H = ⊤ := by
    intro g hg hh
    by_cases hle : H ≤ zpowers g
    · exact Or.inl (le_antisymm hle (cyc g hg))
    · obtain ⟨h, h1, h2⟩ := Set.not_subset.mp (fun c => hle c)
      rcases hh h with h3 | h3
      · exact absurd (mz g h h3) h2
      · exact Or.inr (gen g h hg h1 h3)
  by_cases h1 : (a 1 : QuaternionGroup 2) ∈ H
  · rcases four _ h1 (by decide) with h | h <;> simp [h]
  by_cases h2 : (xa 0 : QuaternionGroup 2) ∈ H
  · rcases four _ h2 (by decide) with h | h <;> simp [h]
  by_cases h3 : (xa 1 : QuaternionGroup 2) ∈ H
  · rcases four _ h3 (by decide) with h | h <;> simp [h]
  have only : ∀ z : QuaternionGroup 2, z ∈ H → z = 1 ∨ z = a 2 := by
    intro z hz
    have : ∀ z : QuaternionGroup 2, z = 1 ∨ z = a 2 ∨ a 1 = z ∨ a 1 = z ^ 3 ∨ xa 0 = z ∨
        xa 0 = z ^ 3 ∨ xa 1 = z ∨ xa 1 = z ^ 3 := by decide
    rcases this z with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hz) h1
    · exact absurd (h ▸ pow_mem hz 3) h1
    · exact absurd (h ▸ hz) h2
    · exact absurd (h ▸ pow_mem hz 3) h2
    · exact absurd (h ▸ hz) h3
    · exact absurd (h ▸ pow_mem hz 3) h3
  by_cases h4 : (a 2 : QuaternionGroup 2) ∈ H
  · refine Or.inr (Or.inl (le_antisymm (fun z hz => ?_) (cyc _ h4)))
    rcases only z hz with rfl | rfl
    exacts [one_mem _, mem_zpowers _]
  · refine Or.inl (eq_bot_iff.mpr (fun z hz => ?_))
    rcases only z hz with rfl | rfl
    exacts [one_mem _, absurd hz h4]

open DihedralGroup in
lemma d4_not_permuting :
    (zpowers (sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) * (K8 : Set _) =
      {1, sr 0, sr 1, r 1} ∧
    (K8 : Set (DihedralGroup 4)) * (zpowers (sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) =
      {1, sr 1, sr 0, r 3} ∧ ¬ Permuting (DihedralGroup 4) := by
  have a : (zpowers (sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) * (K8 : Set _) =
      (({1, sr 0, sr 1, r 1} : Finset (DihedralGroup 4)) : Set _) := by
    rw [show (zpowers (sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) = _ from H8_eq, K8_eq,
      ← Finset.coe_mul, Finset.coe_inj]; decide
  have b : (K8 : Set (DihedralGroup 4)) *
      (zpowers (sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) =
      (({1, sr 1, sr 0, r 3} : Finset (DihedralGroup 4)) : Set _) := by
    rw [show (zpowers (sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) = _ from H8_eq, K8_eq,
      ← Finset.coe_mul, Finset.coe_inj]; decide
  refine ⟨by rw [a]; simp, by rw [b]; simp, fun hp => ?_⟩
  have := hp (zpowers (sr 0)) K8
  rw [a, b, Finset.coe_inj] at this
  revert this; decide

/-- x.grp.cosets.dedekind-law.13.solution -/
theorem dedekind_law_13 :
    (Permuting (Multiplicative (ZMod 8)) ∧ Permuting (Multiplicative (ZMod 4 × ZMod 2)) ∧
      Permuting (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) ∧ Permuting (QuaternionGroup 2) ∧
      ¬ Permuting (DihedralGroup 4)) ∧
    (∀ H : Subgroup (QuaternionGroup 2), H = ⊥ ∨ H = zpowers (.a 2) ∨ H = zpowers (.a 1) ∨
      H = zpowers (.xa 0) ∨ H = zpowers (.xa 1) ∨ H = ⊤) ∧
    ((zpowers (DihedralGroup.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) * (K8 : Set _) =
      {1, .sr 0, .sr 1, .r 1} ∧
    (K8 : Set (DihedralGroup 4)) *
      (zpowers (DihedralGroup.sr 0 : DihedralGroup 4) : Set (DihedralGroup 4)) =
      {1, .sr 1, .sr 0, .r 3}) ∧
    (∀ (G : Type*) [Group G], Permuting G → ∀ H K L : Subgroup G, H ≤ L →
      H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    (let a : Perm (Fin 3) := swap 0 1;
     let b : Perm (Fin 3) := swap 0 2;
     a * b ∈ (zpowers a : Set (Perm (Fin 3))) * (zpowers b : Set (Perm (Fin 3))) ∧
     (a * b)⁻¹ ∉ (zpowers a : Set (Perm (Fin 3))) * (zpowers b : Set (Perm (Fin 3))) ∧
     b * a ∈ (zpowers b : Set (Perm (Fin 3))) * (zpowers a : Set (Perm (Fin 3))) ∧
     b * a = (a * b)⁻¹ ∧ ¬ Permuting (Perm (Fin 3)) ∧
     ∀ H K L : Subgroup (Perm (Fin 3)), H ≤ L → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
    (∃ H K L : Subgroup (DihedralGroup 4), H ≤ L ∧ H ⊔ (K ⊓ L) ≠ (H ⊔ K) ⊓ L) ∧
    (∀ (G : Type*) [Group G], (∀ H : Subgroup G, H.Normal) → Permuting G) := by
  obtain ⟨d1, d2, d3⟩ := d4_not_permuting
  refine ⟨⟨permuting_of_comm _ mul_comm, permuting_of_comm _ mul_comm,
    permuting_of_comm _ mul_comm, q8_permuting, d3⟩, q8_subgroups, ⟨d1, d2⟩,
    fun G _ hp H K L h => join_of_permuting G hp H K L h, ?_, ?_, ?_⟩
  · intro a b
    have two : ∀ x : Perm (Fin 3), x * x = 1 →
        (zpowers x : Set (Perm (Fin 3))) = (({1, x} : Finset _) : Set _) := by
      intro x hx
      rw [zpowers_eq_closure]
      refine mem_closure_iff_of _ {1, x} (by simp) ?_ (by simp) ?_
      · intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hx]
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        exacts [one_mem _, subset_closure rfl]
    have ha := two a (by decide)
    have hb := two b (by decide)
    have n : (a * b)⁻¹ ∉ (zpowers a : Set (Perm (Fin 3))) * (zpowers b : Set (Perm (Fin 3))) := by
      rw [ha, hb, ← Finset.coe_mul, Finset.mem_coe]; decide
    have m : b * a ∈ (zpowers b : Set (Perm (Fin 3))) * (zpowers a : Set (Perm (Fin 3))) :=
      Set.mul_mem_mul (mem_zpowers b) (mem_zpowers a)
    have e : b * a = (a * b)⁻¹ := by decide
    refine ⟨Set.mul_mem_mul (mem_zpowers a) (mem_zpowers b), n, m, e, ?_, ?_⟩
    · intro hp
      rw [hp (zpowers a) (zpowers b)] at n
      exact n (e ▸ m)
    · intro H K L h
      refine join_small ?_ H K L h
      rw [Nat.card_eq_fintype_card]; decide
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := d4_facts
    exact ⟨H8, K8, L8, h1, by rw [h2, h4]; exact h5⟩
  · intro G _ hn H K
    have := hn K
    exact Subgroup.set_mul_normal_comm (H : Set G) K

/-! ### Exercise 14: maximal chains -/

/-- A maximal chain from `x` to `y` of length `n`: each step is a covering. -/
inductive MaxChain {α : Type*} [Preorder α] : α → α → ℕ → Prop
  | nil (x : α) : MaxChain x x 0
  | snoc {x y z : α} {n : ℕ} : MaxChain x y n → y ⋖ z → MaxChain x z (n + 1)

lemma MaxChain.le {α : Type*} [Preorder α] {x y : α} {n : ℕ} (h : MaxChain x y n) : x ≤ y := by
  induction h with
  | nil => exact le_rfl
  | snoc _ h ih => exact ih.trans h.lt.le

lemma MaxChain.lt {α : Type*} [Preorder α] {x y : α} {n : ℕ} (h : MaxChain x y (n + 1)) :
    x < y := by
  cases h with
  | snoc h1 h2 => exact h1.le.trans_lt h2.lt

lemma MaxChain.exists {α : Type*} [PartialOrder α] [Finite α] {x y : α} (h : x ≤ y) :
    ∃ n, MaxChain x y n := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases h.eq_or_lt with rfl | hlt
    · exact ⟨0, .nil x⟩
    · obtain ⟨c, hxc, hc⟩ := exists_le_covBy_of_lt hlt
      obtain ⟨n, hn⟩ := ih c hc.lt hxc
      exact ⟨n + 1, .snoc hn hc⟩

/-- The Jordan–Dedekind condition in a finite modular lattice. -/
lemma chain_length_unique {α : Type*} [Lattice α] [IsModularLattice α] [Finite α] :
    ∀ (n : ℕ) (x y : α) (m : ℕ), MaxChain x y n → MaxChain x y m → n = m := by
  intro n
  induction n with
  | zero =>
    intro x y m h1 h2
    cases h1
    cases h2 with
    | nil => rfl
    | snoc h3 h4 => exact absurd (h3.le.trans_lt h4.lt) (lt_irrefl _)
  | succ n ih =>
    intro x y m h1 h2
    cases h2 with
    | nil => exact absurd h1.lt (lt_irrefl _)
    | @snoc b _ m' hB hby =>
      cases h1 with
      | @snoc a _ _ hA hay =>
        by_cases hab : a = b
        · subst hab
          rw [ih x a m' hA hB]
        · have hsup : a ⊔ b = y := by
            rcases hay.eq_or_eq le_sup_left (sup_le hay.le hby.le) with h | h
            · exfalso
              have hba : b ≤ a := h ▸ le_sup_right
              rcases hby.eq_or_eq hba hay.le with h' | h'
              · exact hab h'
              · exact hay.lt.ne h'
            · exact h
          have hDa : a ⊓ b ⋖ a := by
            rw [inf_comm]
            exact IsLowerModularLattice.inf_covBy_of_covBy_sup (by rw [sup_comm, hsup]; exact hby)
          have hDb : a ⊓ b ⋖ b :=
            IsLowerModularLattice.inf_covBy_of_covBy_sup (by rw [hsup]; exact hay)
          obtain ⟨d, hd⟩ := MaxChain.exists (le_inf hA.le hB.le)
          have e1 : n = d + 1 := ih x a _ hA (.snoc hd hDa)
          have hB' : MaxChain x b n := e1 ▸ .snoc hd hDb
          rw [ih x b m' hB' hB]

lemma isModular_of {G : Type*} [Group G]
    (h : ∀ H K L : Subgroup G, H ≤ L → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) :
    IsModularLattice (Subgroup G) :=
  ⟨fun {x} y {z} hxz => (h x y z hxz).ge⟩

/-- In a `p`-group every covering has index `p`, so a chain of length `n` multiplies by `p ^ n`. -/
lemma card_of_chain_two {G : Type*} [Group G] [Finite G] {k : ℕ} (hG : Nat.card G = 2 ^ k)
    {X Y : Subgroup G} {n : ℕ} (h : MaxChain X Y n) : Nat.card Y = 2 ^ n * Nat.card X := by
  induction h with
  | nil => simp
  | @snoc y z n _ hyz ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have pz : ∀ A : Subgroup G, ∃ j, Nat.card A = 2 ^ j := by
      intro A
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hG ▸ A.card_subgroup_dvd_card)
      exact ⟨j, hj⟩
    obtain ⟨i, hi⟩ := pz y
    obtain ⟨j, hj⟩ := pz z
    have hij : i < j := by
      rcases lt_or_ge i j with h | h
      · exact h
      · exfalso
        have : y = z := Subgroup.eq_of_le_of_card_ge hyz.lt.le
          (by rw [hi, hj]; exact Nat.pow_le_pow_right (by norm_num) h)
        exact hyz.lt.ne this
    obtain ⟨M, h3, h1, h2⟩ := Sylow.exists_subgroup_card_pow_prime_le_le (p := 2)
      Nat.prime_two (n := i + 1) (H := y) (L := z) (hi ▸ pow_dvd_pow 2 (Nat.le_succ i))
      (hj ▸ pow_dvd_pow 2 hij) hyz.lt.le
    rcases hyz.eq_or_eq h1 h2 with e | e
    · rw [e, hi] at h3
      have := Nat.pow_right_injective le_rfl h3
      omega
    · rw [e] at h3
      rw [h3, pow_succ', ← hi, ih, pow_succ', mul_assoc]

lemma two_chain_length {G : Type*} [Group G] [Finite G] {k : ℕ} (hG : Nat.card G = 2 ^ k)
    {n : ℕ} (h : MaxChain (⊥ : Subgroup G) ⊤ n) : n = k := by
  have := card_of_chain_two hG h
  rw [Subgroup.card_top, Subgroup.card_bot, mul_one, hG] at this
  exact (Nat.pow_right_injective le_rfl this).symm

/-- Chains from `⊥` to `⊤` in a group of order with at most three prime factors. -/
lemma MaxChain.eq_of_zero {α : Type*} [Preorder α] {x y : α} (h : MaxChain x y 0) : x = y := by
  cases h; rfl

lemma MaxChain.covBy_of_one {α : Type*} [Preorder α] {x y : α} (h : MaxChain x y 1) : x ⋖ y := by
  cases h with
  | snoc h1 h2 =>
    cases h1
    exact h2

lemma card_step {G : Type*} [Group G] [Finite G] {y z : Subgroup G} (h : y < z) :
    Nat.card y ∣ Nat.card z ∧ Nat.card y < Nat.card z := by
  refine ⟨card_dvd_of_le h.le, lt_of_le_of_ne (card_le_of_le h.le) (fun e => ?_)⟩
  exact h.ne (Subgroup.eq_of_le_of_card_ge h.le e.ge)

lemma prime_factors_grow {G : Type*} [Group G] [Finite G] {X Y : Subgroup G} {n : ℕ}
    (h : MaxChain X Y n) :
    ArithmeticFunction.cardFactors (Nat.card X) + n ≤
      ArithmeticFunction.cardFactors (Nat.card Y) := by
  induction h with
  | nil => simp
  | @snoc y z n _ hyz ih =>
    obtain ⟨⟨q, hq⟩, hlt⟩ := card_step hyz.lt
    have hy0 : Nat.card y ≠ 0 := Nat.card_pos.ne'
    have hq1 : 1 < q := by
      rcases q with _ | _ | q
      · simp at hq; have : 0 < Nat.card z := Nat.card_pos; omega
      · simp at hq; omega
      · omega
    have := ArithmeticFunction.cardFactors_mul hy0 (show q ≠ 0 by omega)
    have hpos : 0 < ArithmeticFunction.cardFactors q :=
      ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hq1
    rw [← hq] at this
    omega

lemma covBy_of_prime_index {G : Type*} [Group G] [Finite G] {A B : Subgroup G} (hAB : A ≤ B)
    {p : ℕ} (hp : p.Prime) (h : Nat.card B = p * Nat.card A) : A ⋖ B := by
  have hA : 0 < Nat.card A := Nat.card_pos
  refine ⟨lt_of_le_of_ne hAB (fun e => ?_), fun C h1 h2 => ?_⟩
  · rw [e] at h hA
    have := Nat.mul_le_mul_right (Nat.card B) hp.two_le
    omega
  · obtain ⟨⟨q, hq⟩, l1⟩ := card_step h1
    obtain ⟨d, l2⟩ := card_step h2
    rw [h, hq, mul_comm p] at d
    have d' : q ∣ p := Nat.dvd_of_mul_dvd_mul_left hA d
    rcases hp.eq_one_or_self_of_dvd q d' with e | e
    · rw [e, mul_one] at hq; omega
    · rw [e, mul_comm] at hq; omega

abbrev A4 := alternatingGroup (Fin 4)

def c3 : A4 := ⟨swap 0 1 * swap 1 2, mem_alternatingGroup.mpr (by decide)⟩
def v1 : A4 := ⟨swap 0 1 * swap 2 3, mem_alternatingGroup.mpr (by decide)⟩
def v2 : A4 := ⟨swap 0 2 * swap 1 3, mem_alternatingGroup.mpr (by decide)⟩

lemma cardA4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma A4_no_six (M : Subgroup A4) : Nat.card M ≠ 6 := by
  classical
  intro h
  have hi : M.index = 2 := by
    have := M.card_mul_index
    rw [h, cardA4] at this
    omega
  have hsub : Finset.univ.image (fun x : A4 => x ^ 2) ⊆ Finset.univ.filter (· ∈ M) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    simpa using Subgroup.sq_mem_of_index_two hi x
  have h9 : (Finset.univ.image (fun x : A4 => x ^ 2)).card = 9 := by decide
  have := Finset.card_le_card hsub
  rw [h9, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at this
  change 9 ≤ Nat.card M at this
  omega

lemma A4_orders :
    orderOf c3 = 3 ∧ orderOf v1 = 2 := by
  refine ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide)⟩

def V4 : Subgroup A4 where
  carrier := {x | x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v1 * v2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    have : ∀ a b : A4, (a = 1 ∨ a = v1 ∨ a = v2 ∨ a = v1 * v2) →
        (b = 1 ∨ b = v1 ∨ b = v2 ∨ b = v1 * v2) →
        (a * b = 1 ∨ a * b = v1 ∨ a * b = v2 ∨ a * b = v1 * v2) := by decide
    exact this a b ha hb
  inv_mem' := by
    intro a ha
    have : ∀ a : A4, (a = 1 ∨ a = v1 ∨ a = v2 ∨ a = v1 * v2) →
        (a⁻¹ = 1 ∨ a⁻¹ = v1 ∨ a⁻¹ = v2 ∨ a⁻¹ = v1 * v2) := by decide
    exact this a ha

lemma cardV4 : Nat.card V4 = 4 := by
  have : (V4 : Set A4) = (({1, v1, v2, v1 * v2} : Finset A4) : Set A4) := by
    ext x; simp [V4]
  change Nat.card (V4 : Set A4) = 4
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide

lemma A4_chains :
    MaxChain (⊥ : Subgroup A4) ⊤ 2 ∧ MaxChain (⊥ : Subgroup A4) ⊤ 3 ∧
      zpowers v1 ≤ V4 ∧ zpowers c3 ⊓ V4 = ⊥ ∧ zpowers v1 ⊔ zpowers c3 = ⊤ := by
  have hc : Nat.card (zpowers c3) = 3 := by rw [Nat.card_zpowers, A4_orders.1]
  have hv : Nat.card (zpowers v1) = 2 := by rw [Nat.card_zpowers, A4_orders.2]
  have hvV : zpowers v1 ≤ V4 := zpowers_le.mpr (Or.inr (Or.inl rfl))
  have big : ∀ M : Subgroup A4, 3 ∣ Nat.card M → 2 ∣ Nat.card M → M = ⊤ := by
    intro M h3 h2
    have h6 : 6 ∣ Nat.card M := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h2
    have h12 : Nat.card M ∣ 12 := cardA4 ▸ M.card_subgroup_dvd_card
    apply Subgroup.eq_top_of_card_eq
    rw [cardA4]
    have hle := Nat.le_of_dvd (by norm_num) h12
    have n6 := A4_no_six M
    obtain ⟨k, hk⟩ := h6
    have : 0 < Nat.card M := Nat.card_pos
    omega
  have c1 : (⊥ : Subgroup A4) ⋖ zpowers c3 :=
    covBy_of_prime_index bot_le Nat.prime_three (by rw [hc, Subgroup.card_bot])
  have c2 : zpowers c3 ⋖ ⊤ := by
    refine ⟨lt_top_iff_ne_top.mpr (fun e => ?_), fun M h1 h2 => ?_⟩
    · rw [e, Subgroup.card_top, cardA4] at hc; omega
    · have h12 : Nat.card M ∣ 12 := cardA4 ▸ M.card_subgroup_dvd_card
      obtain ⟨⟨q, hq⟩, l⟩ := card_step h1
      rw [hc] at hq l
      have : 2 ∣ Nat.card M := by
        have hle := Nat.le_of_dvd (by norm_num) h12
        have : q ≤ 4 := by omega
        have : 2 ≤ q := by omega
        interval_cases q <;> rw [hq] at h12 ⊢ <;> omega
      exact h2.ne (big M ⟨q, hq⟩ this)
  have v0 : (⊥ : Subgroup A4) ⋖ zpowers v1 :=
    covBy_of_prime_index bot_le Nat.prime_two (by rw [hv, Subgroup.card_bot])
  have w1 : zpowers v1 ⋖ V4 :=
    covBy_of_prime_index hvV Nat.prime_two (by rw [cardV4, hv])
  have w2 : V4 ⋖ ⊤ :=
    covBy_of_prime_index le_top Nat.prime_three (by rw [cardV4, Subgroup.card_top, cardA4])
  refine ⟨.snoc (.snoc (.nil _) c1) c2, .snoc (.snoc (.snoc (.nil _) v0) w1) w2, hvV, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    have h1 : orderOf x ∣ 3 := by
      have := Subgroup.orderOf_dvd_natCard _ hx.1
      rwa [hc] at this
    have h2 : orderOf x ∣ 4 := by
      have := Subgroup.orderOf_dvd_natCard _ hx.2
      rwa [cardV4] at this
    have : orderOf x ∣ 1 := Nat.dvd_gcd h1 h2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)
  · apply big
    · exact hc ▸ card_dvd_of_le le_sup_right
    · exact hv ▸ card_dvd_of_le le_sup_left

/-- x.grp.cosets.dedekind-law.14.solution -/
theorem dedekind_law_14 :
    -- the named chains of (a) and the named witness of (b)
    ((⊥ : Subgroup (Multiplicative (ZMod 12))) ⋖ zpowers (Multiplicative.ofAdd (6 : ZMod 12)) ∧
      zpowers (Multiplicative.ofAdd (6 : ZMod 12)) ⋖ zpowers (Multiplicative.ofAdd (3 : ZMod 12)) ∧
      zpowers (Multiplicative.ofAdd (3 : ZMod 12)) ⋖ ⊤ ∧
      (⊥ : Subgroup (Multiplicative (ZMod 12))) ⋖ zpowers (Multiplicative.ofAdd (4 : ZMod 12)) ∧
      zpowers (Multiplicative.ofAdd (4 : ZMod 12)) ⋖ zpowers (Multiplicative.ofAdd (2 : ZMod 12)) ∧
      zpowers (Multiplicative.ofAdd (2 : ZMod 12)) ⋖ ⊤) ∧
    ((⊥ : Subgroup (QuaternionGroup 2)) ⋖ zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) ∧
      zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) ⋖ zpowers (QuaternionGroup.a 1) ∧
      zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ⋖ ⊤ ∧
      ∀ M : Subgroup (QuaternionGroup 2), Nat.card M = 4 → QuaternionGroup.a 2 ∈ M) ∧
    (∀ M : Subgroup (DihedralGroup 4), Nat.card M = 2 →
      ∃ N : Subgroup (DihedralGroup 4), M ≤ N ∧ Nat.card N = 4) ∧
    (let v : alternatingGroup (Fin 4) := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩;
      let c : alternatingGroup (Fin 4) := ⟨c[0, 1, 2], by rw [mem_alternatingGroup]; decide⟩;
      let H := zpowers v;
      let K := zpowers c;
      ∃ L : Subgroup (alternatingGroup (Fin 4)),
        (L : Set (alternatingGroup (Fin 4))) =
          {x : alternatingGroup (Fin 4) | (x : Perm (Fin 4)) = 1 ∨ (x : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∨
            (x : Perm (Fin 4)) = swap 0 2 * swap 1 3 ∨
            (x : Perm (Fin 4)) = swap 0 3 * swap 1 2} ∧
        (⊥ : Subgroup (alternatingGroup (Fin 4))) ⋖ K ∧ K ⋖ ⊤ ∧
        (⊥ : Subgroup (alternatingGroup (Fin 4))) ⋖ H ∧ H ⋖ L ∧ L ⋖ ⊤ ∧
        H ≤ L ∧ K ⊓ L = ⊥ ∧ H ⊔ (K ⊓ L) = H ∧ H ⊔ K = ⊤ ∧ (H ⊔ K) ⊓ L = L ∧
        H ⊔ (K ⊓ L) ≠ (H ⊔ K) ⊓ L) ∧
    -- (a) Z/12
    ((∃ n, MaxChain (⊥ : Subgroup (Multiplicative (ZMod 12))) ⊤ n) ∧
      ∀ n, MaxChain (⊥ : Subgroup (Multiplicative (ZMod 12))) ⊤ n → n = 3) ∧
    -- (a) Q8
    ((∃ n, MaxChain (⊥ : Subgroup (QuaternionGroup 2)) ⊤ n) ∧
      ∀ n, MaxChain (⊥ : Subgroup (QuaternionGroup 2)) ⊤ n → n = 3) ∧
    -- (a) D4
    ((∃ n, MaxChain (⊥ : Subgroup (DihedralGroup 4)) ⊤ n) ∧
      ∀ n, MaxChain (⊥ : Subgroup (DihedralGroup 4)) ⊤ n → n = 3) ∧
    -- (a) A4
    (∀ n, MaxChain (⊥ : Subgroup (alternatingGroup (Fin 4))) ⊤ n ↔ n = 2 ∨ n = 3) ∧
    -- (b) A4 is not modular, and D4 refutes the converse
    (∃ H K L : Subgroup (alternatingGroup (Fin 4)), H ≤ L ∧ K ⊓ L = ⊥ ∧ H ⊔ (K ⊓ L) = H ∧
      H ⊔ K = ⊤ ∧ (H ⊔ K) ⊓ L = L ∧ H ⊔ (K ⊓ L) ≠ (H ⊔ K) ⊓ L) ∧
    (∃ H K L : Subgroup (DihedralGroup 4), H ≤ L ∧ H ⊔ (K ⊓ L) ≠ (H ⊔ K) ⊓ L) ∧
    -- (c) the theorem for every interval of a finite modular group
    (∀ (G : Type*) [Group G] [Finite G],
      (∀ H K L : Subgroup G, H ≤ L → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) →
      ∀ X Y : Subgroup G, X ≤ Y → (∃ n, MaxChain X Y n) ∧
        ∀ m n, MaxChain X Y m → MaxChain X Y n → m = n) ∧
    -- the same for finite modular lattices
    (∀ (α : Type*) [Lattice α] [IsModularLattice α] [Finite α] (x y : α) (m n : ℕ),
      MaxChain x y m → MaxChain x y n → m = n) ∧
    -- S3: every maximal chain has length 2
    (∀ n, MaxChain (⊥ : Subgroup (Perm (Fin 3))) ⊤ n → n = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have c12 : Nat.card (Multiplicative (ZMod 12)) = 12 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have ord : ∀ k : ℕ, orderOf (Multiplicative.ofAdd (k : ZMod 12)) = 12 / Nat.gcd 12 k := by
      intro k
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe k (by norm_num)]
    have o6 : Nat.card (zpowers (Multiplicative.ofAdd (6 : ZMod 12))) = 2 := by
      rw [Nat.card_zpowers]; exact ord 6
    have o3 : Nat.card (zpowers (Multiplicative.ofAdd (3 : ZMod 12))) = 4 := by
      rw [Nat.card_zpowers]; exact ord 3
    have o4 : Nat.card (zpowers (Multiplicative.ofAdd (4 : ZMod 12))) = 3 := by
      rw [Nat.card_zpowers]; exact ord 4
    have o2 : Nat.card (zpowers (Multiplicative.ofAdd (2 : ZMod 12))) = 6 := by
      rw [Nat.card_zpowers]; exact ord 2
    have le1 : zpowers (Multiplicative.ofAdd (6 : ZMod 12)) ≤
        zpowers (Multiplicative.ofAdd (3 : ZMod 12)) := by
      rw [zpowers_le]
      have : Multiplicative.ofAdd (6 : ZMod 12) = Multiplicative.ofAdd (3 : ZMod 12) ^ 2 := by
        decide
      rw [this]; exact pow_mem (mem_zpowers _) 2
    have le2 : zpowers (Multiplicative.ofAdd (4 : ZMod 12)) ≤
        zpowers (Multiplicative.ofAdd (2 : ZMod 12)) := by
      rw [zpowers_le]
      have : Multiplicative.ofAdd (4 : ZMod 12) = Multiplicative.ofAdd (2 : ZMod 12) ^ 2 := by
        decide
      rw [this]; exact pow_mem (mem_zpowers _) 2
    exact ⟨covBy_of_prime_index bot_le Nat.prime_two (by rw [o6, Subgroup.card_bot]),
      covBy_of_prime_index le1 Nat.prime_two (by rw [o6, o3]),
      covBy_of_prime_index le_top Nat.prime_three (by rw [o3, Subgroup.card_top, c12]),
      covBy_of_prime_index bot_le Nat.prime_three (by rw [o4, Subgroup.card_bot]),
      covBy_of_prime_index le2 Nat.prime_two (by rw [o4, o2]),
      covBy_of_prime_index le_top Nat.prime_two (by rw [o2, Subgroup.card_top, c12])⟩
  · have c8 : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have o2 : Nat.card (zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have o4 : Nat.card (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)) = 4 := by
      rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]
    have le : zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) ≤
        zpowers (QuaternionGroup.a 1) := by
      rw [zpowers_le]
      have : (QuaternionGroup.a 2 : QuaternionGroup 2) = QuaternionGroup.a 1 ^ 2 := by decide
      rw [this]; exact pow_mem (mem_zpowers _) 2
    refine ⟨covBy_of_prime_index bot_le Nat.prime_two (by rw [o2, Subgroup.card_bot]),
      covBy_of_prime_index le Nat.prime_two (by rw [o2, o4]),
      covBy_of_prime_index le_top Nat.prime_two (by rw [o4, Subgroup.card_top, c8]), ?_⟩
    intro M hM
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [hM]; norm_num)
    have inv : ∀ y : QuaternionGroup 2, y ^ 2 = 1 → y ≠ 1 → y = QuaternionGroup.a 2 := by decide
    have h1 : (x : QuaternionGroup 2) ^ 2 = 1 := by
      have := pow_orderOf_eq_one x
      rw [hx] at this
      exact_mod_cast this
    have h2 : (x : QuaternionGroup 2) ≠ 1 := by
      intro e
      have : x = 1 := by exact_mod_cast e
      rw [this, orderOf_one] at hx
      omega
    exact inv _ h1 h2 ▸ x.2
  · intro M hM
    have key : ∀ x : DihedralGroup 4, x ^ 2 = 1 → x ≠ 1 →
        ∃ y : DihedralGroup 4, y ^ 2 = 1 ∧ x * y = y * x ∧ y ≠ 1 ∧ y ≠ x := by
      decide
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := M) 2 (by rw [hM])
    have h1 : (x : DihedralGroup 4) ^ 2 = 1 := by
      have := pow_orderOf_eq_one x
      rw [hx] at this
      exact_mod_cast this
    have h2 : (x : DihedralGroup 4) ≠ 1 := by
      intro e
      have : x = 1 := by exact_mod_cast e
      rw [this, orderOf_one] at hx
      omega
    obtain ⟨y, y2, com, y1, yx⟩ := key _ h1 h2
    have Mx : M = zpowers (x : DihedralGroup 4) := by
      symm
      refine Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.2) ?_
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx, hM]
    set N : Subgroup (DihedralGroup 4) := closure {(x : DihedralGroup 4), y} with hN
    have xN : (x : DihedralGroup 4) ∈ N := subset_closure (Or.inl rfl)
    have yN : y ∈ N := subset_closure (Or.inr rfl)
    have MN : M ≤ N := by rw [Mx]; exact zpowers_le.mpr xN
    refine ⟨N, MN, ?_⟩
    have comm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
      have : IsMulCommutative (closure {(x : DihedralGroup 4), y}) := by
        apply Subgroup.isMulCommutative_closure
        intro a ha b hb _
        change a * b = b * a
        have ha' : a = (x : DihedralGroup 4) ∨ a = y := by simpa using ha
        have hb' : b = (x : DihedralGroup 4) ∨ b = y := by simpa using hb
        rcases ha' with h | h <;> rcases hb' with h' | h' <;> rw [h, h']
        exacts [com, com.symm]
      intro a ha b hb
      exact congrArg Subtype.val (this.is_comm.comm (⟨a, ha⟩ : N) ⟨b, hb⟩)
    have d8 : Nat.card N ∣ 8 := by
      have := N.card_subgroup_dvd_card
      rwa [DihedralGroup.nat_card] at this
    have d2 : 2 ∣ Nat.card N := hM ▸ card_dvd_of_le MN
    have n2 : Nat.card N ≠ 2 := by
      intro e
      have : M = N := Subgroup.eq_of_le_of_card_ge MN (by rw [e, hM])
      rw [← this, Mx] at yN
      have o : orderOf (x : DihedralGroup 4) = 2 := by rw [Subgroup.orderOf_coe, hx]
      rw [mem_zpowers_iff_mem_range_orderOf, o] at yN
      simp [Finset.range_add_one] at yN
      rcases yN with e1 | e1
      exacts [yx e1, y1 e1]
    have n8 : Nat.card N ≠ 8 := by
      intro e
      have t : N = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [e, DihedralGroup.nat_card])
      have := comm (.r 1) (t ▸ mem_top _) (.sr 0) (t ▸ mem_top _)
      exact absurd this (by decide)
    have le8 := Nat.le_of_dvd (by norm_num) d8
    have : 0 < Nat.card N := Nat.card_pos
    obtain ⟨k, hk⟩ := d2
    have : Nat.card N ≠ 6 := by
      intro e; rw [e] at d8; omega
    omega
  · intro v c H K
    have ev : v = v1 := by apply Subtype.ext; rfl
    have ec : c = c3 := by apply Subtype.ext; decide
    obtain ⟨a2, a3, a4, a5, a6⟩ := A4_chains
    have hc : Nat.card (zpowers c3) = 3 := by rw [Nat.card_zpowers, A4_orders.1]
    have hv : Nat.card (zpowers v1) = 2 := by rw [Nat.card_zpowers, A4_orders.2]
    have big : ∀ M : Subgroup A4, 3 ∣ Nat.card M → 2 ∣ Nat.card M → M = ⊤ := by
      intro M h3 h2
      have h6 : 6 ∣ Nat.card M := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h2
      have h12 : Nat.card M ∣ 12 := cardA4 ▸ M.card_subgroup_dvd_card
      apply Subgroup.eq_top_of_card_eq
      rw [cardA4]
      have hle := Nat.le_of_dvd (by norm_num) h12
      have n6 := A4_no_six M
      obtain ⟨k, hk⟩ := h6
      have : 0 < Nat.card M := Nat.card_pos
      omega
    have c2 : zpowers c3 ⋖ ⊤ := by
      refine ⟨lt_top_iff_ne_top.mpr (fun e => ?_), fun M h1 h2 => ?_⟩
      · rw [e, Subgroup.card_top, cardA4] at hc; omega
      · have h12 : Nat.card M ∣ 12 := cardA4 ▸ M.card_subgroup_dvd_card
        obtain ⟨⟨q, hq⟩, l⟩ := card_step h1
        rw [hc] at hq l
        have : 2 ∣ Nat.card M := by
          have hle := Nat.le_of_dvd (by norm_num) h12
          have : q ≤ 4 := by omega
          have : 2 ≤ q := by omega
          interval_cases q <;> rw [hq] at h12 ⊢ <;> omega
        exact h2.ne (big M ⟨q, hq⟩ this)
    have hsup : (zpowers v1 ⊔ zpowers c3) ⊓ V4 = V4 := by rw [a6, top_inf_eq]
    have hne : zpowers v1 ⊔ (zpowers c3 ⊓ V4) ≠ (zpowers v1 ⊔ zpowers c3) ⊓ V4 := by
      rw [a5, sup_bot_eq, hsup]
      intro e
      rw [e, cardV4] at hv
      omega
    have eH : H = zpowers v1 := congrArg zpowers ev
    have eK : K = zpowers c3 := congrArg zpowers ec
    rw [eH, eK]
    have eV : (V4 : Set A4) =
        {x : A4 | (x : Perm (Fin 4)) = 1 ∨ (x : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∨
          (x : Perm (Fin 4)) = swap 0 2 * swap 1 3 ∨ (x : Perm (Fin 4)) = swap 0 3 * swap 1 2} := by
      ext x
      change (x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v1 * v2) ↔ ((x : Perm (Fin 4)) = 1 ∨
        (x : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∨
        (x : Perm (Fin 4)) = swap 0 2 * swap 1 3 ∨ (x : Perm (Fin 4)) = swap 0 3 * swap 1 2)
      revert x; decide
    refine ⟨V4, eV, covBy_of_prime_index bot_le Nat.prime_three (by rw [hc, Subgroup.card_bot]),
      c2, covBy_of_prime_index bot_le Nat.prime_two (by rw [hv, Subgroup.card_bot]),
      covBy_of_prime_index a4 Nat.prime_two (by rw [cardV4, hv]),
      covBy_of_prime_index le_top Nat.prime_three (by rw [cardV4, Subgroup.card_top, cardA4]),
      a4, a5, by rw [a5, sup_bot_eq], a6, hsup, hne⟩
  have mod : ∀ (G : Type) [Group G] [Finite G], Permuting G →
      ∀ m n, MaxChain (⊥ : Subgroup G) ⊤ m → MaxChain (⊥ : Subgroup G) ⊤ n → m = n := by
    intro G _ _ hp m n h1 h2
    have := isModular_of (join_of_permuting G hp)
    exact chain_length_unique m _ _ n h1 h2
  obtain ⟨d1, d2, d3, d4', d5, -⟩ := d4_facts
  have two3 : ∀ (G : Type) [Group G] [Finite G], Nat.card G = 2 ^ 3 →
      (∃ n, MaxChain (⊥ : Subgroup G) ⊤ n) ∧
      ∀ n, MaxChain (⊥ : Subgroup G) ⊤ n → n = 3 := by
    intro G _ _ h
    exact ⟨MaxChain.exists bot_le, fun n hn => two_chain_length h hn⟩
  obtain ⟨a2, a3, a4, a5, a6⟩ := A4_chains
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨H8, K8, L8, d1, by rw [d2, d4']; exact d5⟩, ?_, ?_, ?_⟩
  · -- Z/12
    let g : Multiplicative (ZMod 12) := Multiplicative.ofAdd 1
    have o : ∀ (k : ℕ), (∀ d, d ∣ k → g ^ d = 1 → d = k) → g ^ k = 1 → orderOf g = k := by
      intro k h1 h2
      have hd := orderOf_dvd_of_pow_eq_one h2
      exact h1 _ hd (pow_orderOf_eq_one g)
    have c12 : Nat.card (Multiplicative (ZMod 12)) = 12 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have ord : ∀ k : ℕ, orderOf (Multiplicative.ofAdd (k : ZMod 12)) = 12 / Nat.gcd 12 k := by
      intro k
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe k (by norm_num)]
    have o6 : Nat.card (zpowers (Multiplicative.ofAdd (6 : ZMod 12))) = 2 := by
      rw [Nat.card_zpowers]; exact ord 6
    have o3 : Nat.card (zpowers (Multiplicative.ofAdd (3 : ZMod 12))) = 4 := by
      rw [Nat.card_zpowers]; exact ord 3
    have le : zpowers (Multiplicative.ofAdd (6 : ZMod 12)) ≤
        zpowers (Multiplicative.ofAdd (3 : ZMod 12)) := by
      rw [zpowers_le]
      have : Multiplicative.ofAdd (6 : ZMod 12) = Multiplicative.ofAdd (3 : ZMod 12) ^ 2 := by
        decide
      rw [this]; exact pow_mem (mem_zpowers _) 2
    have chain : MaxChain (⊥ : Subgroup (Multiplicative (ZMod 12))) ⊤ 3 := by
      refine .snoc (.snoc (.snoc (.nil _)
        (covBy_of_prime_index bot_le Nat.prime_two (by rw [o6, Subgroup.card_bot])))
        (covBy_of_prime_index le Nat.prime_two (by rw [o6, o3])))
        (covBy_of_prime_index le_top Nat.prime_three (by rw [o3, Subgroup.card_top, c12]))
    exact ⟨⟨3, chain⟩, fun n hn => mod _ (permuting_of_comm _ mul_comm) n 3 hn chain⟩
  · exact two3 _ (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num)
  · exact two3 _ (by rw [DihedralGroup.nat_card]; norm_num)
  · intro n
    constructor
    · intro h
      have hle := prime_factors_grow h
      rw [Subgroup.card_bot, Subgroup.card_top, cardA4] at hle
      have f12 : ArithmeticFunction.cardFactors 12 = 3 := by
        rw [show (12 : ℕ) = 2 * 2 * 3 by norm_num,
          ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
          ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
      rw [f12, ArithmeticFunction.cardFactors_one] at hle
      have n0 : n ≠ 0 := by
        rintro rfl
        have e : ∀ {x y : Subgroup A4}, MaxChain x y 0 → x = y := by
          intro x y h; cases h; rfl
        have : Nat.card (⊥ : Subgroup A4) = Nat.card (⊤ : Subgroup A4) := by rw [h.eq_of_zero]
        rw [Subgroup.card_bot, Subgroup.card_top, cardA4] at this
        omega
      have n1 : n ≠ 1 := by
        rintro rfl
        have h2 := h.covBy_of_one
        · have hc : Nat.card (zpowers c3) = 3 := by rw [Nat.card_zpowers, A4_orders.1]
          rcases h2.eq_or_eq (bot_le : ⊥ ≤ zpowers c3) le_top with e | e
          · rw [e, Subgroup.card_bot] at hc; omega
          · rw [e, Subgroup.card_top, cardA4] at hc; omega
      omega
    · rintro (rfl | rfl)
      exacts [a2, a3]
  · have hsup : (zpowers v1 ⊔ zpowers c3) ⊓ V4 = V4 := by rw [a6, top_inf_eq]
    have hinf : zpowers c3 ⊓ V4 = ⊥ := a5
    refine ⟨zpowers v1, zpowers c3, V4, a4, hinf, by rw [hinf, sup_bot_eq], a6, hsup, ?_⟩
    rw [hinf, sup_bot_eq, hsup]
    intro e
    have h1 : Nat.card (zpowers v1) = 2 := by rw [Nat.card_zpowers, A4_orders.2]
    rw [e, cardV4] at h1
    omega
  · intro G _ _ h X Y hXY
    have := isModular_of h
    exact ⟨MaxChain.exists hXY, fun m n h1 h2 => chain_length_unique m X Y n h1 h2⟩
  · intro α _ _ _ x y m n h1 h2
    exact chain_length_unique m x y n h1 h2
  · intro n hn
    have c6 : Nat.card (Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hle := prime_factors_grow hn
    rw [Subgroup.card_bot, Subgroup.card_top, c6, ArithmeticFunction.cardFactors_one,
      show (6 : ℕ) = 2 * 3 by norm_num,
      ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three] at hle
    have hs : Nat.card (zpowers (swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have n0 : n ≠ 0 := by
      rintro rfl
      have : Nat.card (⊥ : Subgroup (Perm (Fin 3))) =
          Nat.card (⊤ : Subgroup (Perm (Fin 3))) := by rw [hn.eq_of_zero]
      rw [Subgroup.card_bot, Subgroup.card_top, c6] at this
      omega
    have n1 : n ≠ 1 := by
      rintro rfl
      have h2 := hn.covBy_of_one
      · rcases h2.eq_or_eq (bot_le : ⊥ ≤ zpowers (swap (0 : Fin 3) 1)) le_top with e | e
        · rw [e, Subgroup.card_bot] at hs; omega
        · rw [e, Subgroup.card_top, c6] at hs; omega
    omega

/-! ### Index two, exercise 1 -/

def Vfin : Finset (Perm (Fin 4)) :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

/-- The conclusion for one subgroup: the intersection with `A4`, and inside or exactly half. -/
def Half (S : Subgroup (Perm (Fin 4))) (T : Finset (Perm (Fin 4))) : Prop :=
  (S : Set (Perm (Fin 4))) ∩ (alternatingGroup (Fin 4) : Set (Perm (Fin 4))) = T

lemma inter_A4 (S : Subgroup (Perm (Fin 4))) (F T : Finset (Perm (Fin 4)))
    (h : (S : Set (Perm (Fin 4))) = F) (hT : F.filter (fun p => sign p = 1) = T) :
    Half S T ∧ Nat.card S = F.card := by
  constructor
  · unfold Half
    rw [h, ← hT]
    ext p; simp [mem_alternatingGroup]
  · change Nat.card (S : Set (Perm (Fin 4))) = _
    rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]

lemma le_A4 (S : Subgroup (Perm (Fin 4))) (F : Finset (Perm (Fin 4)))
    (h : (S : Set (Perm (Fin 4))) = F) (hF : ∀ p ∈ F, sign p = 1) :
    S ≤ alternatingGroup (Fin 4) := by
  intro x hx
  have : x ∈ (S : Set (Perm (Fin 4))) := hx
  rw [h] at this
  exact mem_alternatingGroup.mpr (hF x this)

/-- x.grp.cosets.index-two.01.solution -/
theorem index_two_01 :
    (∀ p : Perm (Fin 4), (p.cycleType = {3} → sign p = 1) ∧ (p.cycleType = {2, 2} → sign p = 1) ∧
      (p.cycleType = {2} → sign p = -1) ∧ (p.cycleType = {4} → sign p = -1)) ∧
    -- (a)
    (let D : Subgroup (Perm (Fin 4)) := Subgroup.closure {d4, t4};
      Nat.card D = 8 ∧ Half D Vfin ∧ Vfin.card = 4) ∧
    -- (b)
    (let S : Subgroup (Perm (Fin 4)) := zpowers c4;
      Half S {1, c4, c4 * c4} ∧ Nat.card S = 3 ∧ S ≤ alternatingGroup (Fin 4)) ∧
    -- (c)
    (let S : Subgroup (Perm (Fin 4)) := MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4);
      Nat.card S = 6 ∧ Half S {1, swap 0 1 * swap 1 2, swap 0 2 * swap 1 2} ∧
      ({1, swap 0 1 * swap 1 2, swap 0 2 * swap 1 2} : Finset (Perm (Fin 4))).card = 3) ∧
    -- (d)
    (let S : Subgroup (Perm (Fin 4)) := zpowers d4;
      Nat.card S = 4 ∧ Half S {1, swap 0 2 * swap 1 3} ∧
      ({1, swap 0 2 * swap 1 3} : Finset (Perm (Fin 4))).card = 2) ∧
    -- (e)
    (let S : Subgroup (Perm (Fin 4)) := Subgroup.closure {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3};
      (S : Set (Perm (Fin 4))) = Vfin ∧ Half S Vfin ∧ S ≤ alternatingGroup (Fin 4)) ∧
    -- (f)
    (let S : Subgroup (Perm (Fin 4)) := Subgroup.closure {swap 0 1, swap 2 3};
      Nat.card S = 4 ∧ Half S {1, swap 0 1 * swap 2 3} ∧
      ({1, swap 0 1 * swap 2 3} : Finset (Perm (Fin 4))).card = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [sign_of_cycleType, h] <;> rfl
  · intro D
    have := inter_A4 D Dfin Vfin D_eq (by decide)
    exact ⟨this.2.trans (by decide), this.1, by decide⟩
  · intro S
    have := inter_A4 S Cfin {1, c4, c4 * c4} C_eq (by decide)
    exact ⟨this.1, this.2.trans (by decide), le_A4 S Cfin C_eq (by decide)⟩
  · intro S
    have hS : (S : Set (Perm (Fin 4))) =
        ((Finset.univ.filter fun p : Perm (Fin 4) => p 3 = 3) : Set _) := by
      ext p; simp [S, MulAction.mem_stabilizer_iff]
    have := inter_A4 S _ {1, swap 0 1 * swap 1 2, swap 0 2 * swap 1 2} hS (by decide)
    exact ⟨this.2.trans (by decide), this.1, by decide⟩
  · intro S
    have hS : (S : Set (Perm (Fin 4))) =
        (({1, d4, d4 * d4, d4 * d4 * d4} : Finset (Perm (Fin 4))) : Set (Perm (Fin 4))) := by
      change ((zpowers d4 : Subgroup (Perm (Fin 4))) : Set (Perm (Fin 4))) = _
      rw [zpowers_eq_closure]
      refine mem_closure_iff_of _ _ (by decide) (by decide) (by simp) ?_
      intro y hy
      have hd : d4 ∈ Subgroup.closure ({d4} : Set (Perm (Fin 4))) := subset_closure rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [one_mem _, hd, mul_mem hd hd, mul_mem (mul_mem hd hd) hd]
    have := inter_A4 S _ {1, swap 0 2 * swap 1 3} hS (by decide)
    exact ⟨this.2.trans (by decide), this.1, by decide⟩
  · intro S
    have hS : (S : Set (Perm (Fin 4))) = (Vfin : Set (Perm (Fin 4))) := by
      refine mem_closure_iff_of _ Vfin (by decide) (by decide) ?_ ?_
      · intro x hx
        rcases hx with rfl | rfl <;> decide
      intro y hy
      have h1 : (swap 0 1 * swap 2 3 : Perm (Fin 4)) ∈
          Subgroup.closure {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3} := subset_closure (Or.inl rfl)
      have h2 : (swap 0 2 * swap 1 3 : Perm (Fin 4)) ∈
          Subgroup.closure {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3} := subset_closure (Or.inr rfl)
      simp only [Vfin, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact h1
      · exact h2
      · have : (swap 0 3 * swap 1 2 : Perm (Fin 4)) =
            (swap 0 1 * swap 2 3) * (swap 0 2 * swap 1 3) := by decide
        rw [this]; exact mul_mem h1 h2
    have := inter_A4 S Vfin Vfin hS (by decide)
    exact ⟨hS, this.1, le_A4 S Vfin hS (by decide)⟩
  · intro S
    have hS : (S : Set (Perm (Fin 4))) =
        (({1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} : Finset (Perm (Fin 4))) :
          Set (Perm (Fin 4))) := by
      refine mem_closure_iff_of _ _ (by decide) (by decide) ?_ ?_
      · intro x hx
        rcases hx with rfl | rfl <;> decide
      intro y hy
      have h1 : (swap 0 1 : Perm (Fin 4)) ∈ Subgroup.closure {swap 0 1, swap 2 3} :=
        subset_closure (Or.inl rfl)
      have h2 : (swap 2 3 : Perm (Fin 4)) ∈ Subgroup.closure {swap 0 1, swap 2 3} :=
        subset_closure (Or.inr rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [one_mem _, h1, h2, mul_mem h1 h2]
    have := inter_A4 S _ {1, swap 0 1 * swap 2 3} hS (by decide)
    exact ⟨this.2.trans (by decide), this.1, by decide⟩

/-! ### Index two, exercises 2 and 3 -/

/-- x.grp.cosets.index-two.02.solution -/
theorem index_two_02 (G : Type*) [Group G] [Finite G] (H : Subgroup G)
    (hH : 2 * Nat.card H = Nat.card G) :
    (∀ a : G, a ∉ H → a • (H : Set G) = (H : Set G)ᶜ → a ^ 2 ∈ H) ∧ ∀ a : G, a ^ 2 ∈ H := by
  have hi : H.index = 2 := by
    have := H.card_mul_index
    rw [← hH, mul_comm 2] at this
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
  refine ⟨fun a ha hco => ?_, fun a => Subgroup.sq_mem_of_index_two hi a⟩
  by_contra h
  have : a ^ 2 ∈ a • (H : Set G) := by rw [hco]; exact h
  obtain ⟨x, hx, e⟩ := this
  have e' : a * x = a * a := by rw [← pow_two]; exact e
  exact ha (mul_left_cancel e' ▸ hx)

lemma odd_order_mem {G : Type*} [Group G] (H : Subgroup G) (hi : H.index = 2) (g : G)
    (hg : Odd (orderOf g)) : g ∈ H := by
  obtain ⟨k, hk⟩ := hg
  have h1 : g ^ (2 * k + 1) = 1 := hk ▸ pow_orderOf_eq_one g
  have h2 : (g ^ 2) ^ (k + 1) = g := by
    rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ, h1, one_mul]
  rw [← h2]
  exact pow_mem (Subgroup.sq_mem_of_index_two hi g) _

/-- x.grp.cosets.index-two.03.solution -/
theorem index_two_03 :
    -- (a)
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H.index = 2 → ∀ g ∉ H,
      Even (orderOf g)) ∧
    -- (b): false in Z with 2Z
    (let g : Multiplicative ℤ := Multiplicative.ofAdd 1;
     let H : Subgroup (Multiplicative ℤ) := zpowers (Multiplicative.ofAdd 2);
     H.index = 2 ∧ g ∉ H ∧ ¬ IsOfFinOrder g ∧ (∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1)) ∧
    -- the correct statement in any group
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 → ∀ g ∉ H,
      ¬ IsOfFinOrder g ∨ Even (orderOf g)) ∧
    -- (c)
    (∀ (G : Type*) [Group G] [Infinite G] (H : Subgroup G), H.index = 2 → Infinite H) ∧
    -- (d), in every group
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 2 → Odd (Nat.card K) → K ≤ H) ∧
    -- (e): false
    (let t : Perm (Fin 3) := swap 0 1;
     (alternatingGroup (Fin 3)).index = 2 ∧ orderOf t = 2 ∧ t ∉ alternatingGroup (Fin 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ H hi g hg
    exact Nat.not_odd_iff_even.mp fun h => hg (odd_order_mem H hi g h)
  · intro g H
    have mem : ∀ x : Multiplicative ℤ, x ∈ H ↔ (2 : ℤ) ∣ x.toAdd := by
      intro x
      rw [mem_zpowers_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_comm]⟩
      · rintro ⟨k, hk⟩
        refine ⟨k, Multiplicative.toAdd.injective ?_⟩
        rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, hk, mul_comm]
    have pw : ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1 := by
      intro n hn h
      have := congrArg Multiplicative.toAdd h
      simp [g] at this
      omega
    refine ⟨?_, ?_, ?_, pw⟩
    · rw [Subgroup.index_eq_two_iff]
      refine ⟨g, fun b => ?_⟩
      rw [mem, mem, toAdd_mul]
      simp only [g, toAdd_ofAdd]
      change (_ ∧ ¬ _) ∨ (_ ∧ ¬ _)
      omega
    · rw [mem]; simp [g]
    · rw [isOfFinOrder_iff_pow_eq_one]
      rintro ⟨n, hn, h⟩
      exact pw n hn h
  · intro G _ H hi g hg
    exact Or.inr (Nat.not_odd_iff_even.mp fun h => hg (odd_order_mem H hi g h))
  · intro G _ _ H hi
    rw [← not_finite_iff_infinite]
    intro hf
    have : H.FiniteIndex := ⟨by omega⟩
    have : Finite G := by
      have e := Subgroup.groupEquivQuotientProdSubgroup (s := H)
      have : Finite (G ⧸ H) := inferInstance
      exact Finite.of_equiv _ e.symm
    exact not_finite G
  · intro G _ H K hi hK x hx
    apply odd_order_mem H hi
    exact hK.of_dvd_nat (Subgroup.orderOf_dvd_natCard K hx)
  · intro t
    refine ⟨alternatingGroup.index_eq_two, orderOf_eq_prime (by decide) (by decide), ?_⟩
    rw [mem_alternatingGroup]; decide

/-! ### Index two, exercise 4 -/

def rot (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range DihedralGroup.r
  one_mem' := ⟨0, DihedralGroup.r_zero⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, (DihedralGroup.r_mul_r i j).symm⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, (DihedralGroup.inv_r i).symm⟩

lemma r_mem_rot {n : ℕ} (i : ZMod n) : DihedralGroup.r i ∈ rot n := ⟨i, rfl⟩

lemma sr_not_rot {n : ℕ} (i : ZMod n) : DihedralGroup.sr i ∉ rot n := by
  rintro ⟨j, h⟩; cases h

lemma rot_index (n : ℕ) : (rot n).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨.sr 0, fun b => ?_⟩
  cases b with
  | r i =>
    rw [DihedralGroup.r_mul_sr]
    exact Or.inr ⟨r_mem_rot i, sr_not_rot _⟩
  | sr i =>
    rw [DihedralGroup.sr_mul_sr]
    exact Or.inl ⟨r_mem_rot _, sr_not_rot i⟩

lemma rot_eq_zpowers (n : ℕ) : rot n = zpowers (DihedralGroup.r 1) := by
  apply le_antisymm
  · rintro _ ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨k, DihedralGroup.r_one_zpow k⟩
  · exact zpowers_le.mpr (r_mem_rot 1)

lemma rot_card (n : ℕ) : Nat.card (rot n) = n := by
  rw [rot_eq_zpowers, Nat.card_zpowers, DihedralGroup.orderOf_r_one]

abbrev O2 := Matrix.orthogonalGroup (Fin 2) ℝ

def detO : O2 →* ℝ := Matrix.detMonoidHom.comp (Matrix.orthogonalGroup (Fin 2) ℝ).subtype

def SO : Subgroup O2 := detO.ker

lemma mem_SO (x : O2) : x ∈ SO ↔ (x : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := Iff.rfl

lemma det_pm (x : O2) : (x : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∨
    (x : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp x.2
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at this
  exact mul_self_eq_one_iff.mp this

noncomputable def rotM (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]
noncomputable def refM (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; Real.sin t, -Real.cos t]

lemma rotM_mem (t : ℝ) : rotM t ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

lemma refM_mem (t : ℝ) : refM t ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [refM, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

lemma rotM_det (t : ℝ) : (rotM t).det = 1 := by
  simp [rotM, Matrix.det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma refM_det (t : ℝ) : (refM t).det = -1 := by
  simp [refM, Matrix.det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma exists_angle (a c : ℝ) (h : a * a + c * c = 1) :
    ∃ t, Real.cos t = a ∧ Real.sin t = c := by
  have hn : ‖(⟨a, c⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, h, Real.sqrt_one]
  refine ⟨Complex.arg ⟨a, c⟩, ?_, ?_⟩
  · have := Complex.norm_mul_cos_arg ⟨a, c⟩
    rw [hn, one_mul] at this
    exact this
  · have := Complex.norm_mul_sin_arg ⟨a, c⟩
    rw [hn, one_mul] at this
    exact this

lemma O2_form (x : O2) :
    ((x : Matrix (Fin 2) (Fin 2) ℝ).det = 1 → ∃ t, (x : Matrix (Fin 2) (Fin 2) ℝ) = rotM t) ∧
    ((x : Matrix (Fin 2) (Fin 2) ℝ).det = -1 → ∃ t, (x : Matrix (Fin 2) (Fin 2) ℝ) = refM t) := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp x.2
  set M : Matrix (Fin 2) (Fin 2) ℝ := x.1 with hM
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
  obtain ⟨t, hc, hs⟩ := exists_angle (M 0 0) (M 1 0) h00
  rw [Matrix.det_fin_two]
  refine ⟨fun hd => ⟨t, ?_⟩, fun hd => ⟨t, ?_⟩⟩
  · have e1 : M 1 1 = M 0 0 := by
      linear_combination (-(M 1 1)) * h00 + M 0 0 * hd + M 1 0 * h01
    have e2 : M 0 1 = -M 1 0 := by
      linear_combination (-(M 0 1)) * h00 - M 1 0 * hd + M 0 0 * h01
    rw [Matrix.eta_fin_two M]
    simp only [rotM, hc, hs, e1, e2]
  · have e1 : M 1 1 = -M 0 0 := by
      linear_combination (-(M 1 1)) * h00 + M 0 0 * hd + M 1 0 * h01
    have e2 : M 0 1 = M 1 0 := by
      linear_combination (-(M 0 1)) * h00 - M 1 0 * hd + M 0 0 * h01
    rw [Matrix.eta_fin_two M]
    simp only [refM, hc, hs, e1, e2]

noncomputable def refl0 : O2 := ⟨refM 0, refM_mem 0⟩

lemma SO_index : SO.index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨refl0, fun b => ?_⟩
  have h0 : ((b * refl0 : O2) : Matrix (Fin 2) (Fin 2) ℝ).det =
      -(b : Matrix (Fin 2) (Fin 2) ℝ).det := by
    change ((b : Matrix (Fin 2) (Fin 2) ℝ) * refM 0).det = _
    rw [Matrix.det_mul, refM_det, mul_neg_one]
  rw [mem_SO, mem_SO, h0]
  rcases det_pm b with h | h
  · rw [h]; exact Or.inr ⟨rfl, by norm_num⟩
  · rw [h]; exact Or.inl ⟨by norm_num, by norm_num⟩

lemma refl_prod (l : List O2) (hl : ∀ x ∈ l, (x : Matrix (Fin 2) (Fin 2) ℝ).det = -1) :
    detO l.prod = (-1) ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : detO a = -1 := hl a (by simp)
    rw [List.prod_cons, map_mul, ha, ih (fun x hx => hl x (by simp [hx])), List.length_cons,
      pow_succ']

/-- x.grp.cosets.index-two.04.solution -/
theorem index_two_04 :
    -- (a)
    (∀ n : ℕ, rot n = zpowers (DihedralGroup.r 1) ∧ Nat.card (rot n) = n ∧ (rot n).index = 2 ∧
      ((rot n : Set (DihedralGroup n))ᶜ = Set.range DihedralGroup.sr) ∧
      (∀ i j : ZMod n, DihedralGroup.sr i * DihedralGroup.sr j ∈ rot n) ∧
      (∀ i j : ZMod n, DihedralGroup.r i * DihedralGroup.sr j ∈ Set.range DihedralGroup.sr ∧
        DihedralGroup.sr j * DihedralGroup.r i ∈ Set.range DihedralGroup.sr)) ∧
    -- (b): reflections are the orthogonal matrices of determinant -1
    (SO.index = 2 ∧
      (∀ x : O2, x ∉ SO ↔ ∃ t, (x : Matrix (Fin 2) (Fin 2) ℝ) = refM t) ∧
      (∀ x : O2, x ∈ SO ↔ ∃ t, (x : Matrix (Fin 2) (Fin 2) ℝ) = rotM t) ∧
      (∀ x y : O2, x ∉ SO → y ∉ SO → x * y ∈ SO) ∧
      (∀ x y : O2, x ∈ SO → y ∉ SO → x * y ∉ SO ∧ y * x ∉ SO)) ∧
    -- (c)
    (∀ l : List O2, (∀ x ∈ l, ∃ t, (x : Matrix (Fin 2) (Fin 2) ℝ) = refM t) →
      (l.prod ∈ SO ↔ Even l.length) ∧ (Odd l.length → l.prod ∉ SO)) := by
  have nSO : ∀ x : O2, x ∉ SO ↔ ∃ t, (x : Matrix (Fin 2) (Fin 2) ℝ) = refM t := by
    intro x
    rw [mem_SO]
    constructor
    · intro h
      exact (O2_form x).2 ((det_pm x).resolve_left h)
    · rintro ⟨t, ht⟩ h
      rw [ht, refM_det] at h
      norm_num at h
  refine ⟨?_, ⟨SO_index, nSO, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    refine ⟨rot_eq_zpowers n, rot_card n, rot_index n, ?_, ?_, ?_⟩
    · ext x
      cases x with
      | r i =>
        exact iff_of_false (fun h => h (r_mem_rot i)) (by rintro ⟨j, h⟩; cases h)
      | sr i => exact iff_of_true (sr_not_rot i) ⟨i, rfl⟩
    · intro i j
      rw [DihedralGroup.sr_mul_sr]; exact r_mem_rot _
    · intro i j
      exact ⟨⟨_, (DihedralGroup.r_mul_sr i j).symm⟩, ⟨_, (DihedralGroup.sr_mul_r j i).symm⟩⟩
  · intro x
    rw [mem_SO]
    constructor
    · exact (O2_form x).1
    · rintro ⟨t, ht⟩
      rw [ht, rotM_det]
  · intro x y hx hy
    rw [Subgroup.mul_mem_iff_of_index_two SO_index]
    exact iff_of_false hx hy
  · intro x y hx hy
    rw [Subgroup.mul_mem_iff_of_index_two SO_index,
      Subgroup.mul_mem_iff_of_index_two SO_index]
    exact ⟨fun h => hy (h.mp hx), fun h => hy (h.mpr hx)⟩
  · intro l hl
    have h1 : detO l.prod = (-1) ^ l.length := by
      refine refl_prod l (fun x hx => ?_)
      obtain ⟨t, ht⟩ := hl x hx
      rw [ht, refM_det]
    have h2 : l.prod ∈ SO ↔ Even l.length := by
      change detO l.prod = 1 ↔ _
      rw [h1]
      exact neg_one_pow_eq_one_iff_even (by norm_num)
    exact ⟨h2, fun ho h => Nat.not_even_iff_odd.mpr ho (h2.mp h)⟩

/-! ### Index two, exercise 5 -/

lemma eq_of_le_index_two {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) (hH : H.index = 2)
    (hK : K.index = 2) : H = K := by
  have := Subgroup.relIndex_mul_index h
  rw [hH, hK] at this
  have h1 : H.relIndex K = 1 := by omega
  exact le_antisymm h (Subgroup.relIndex_eq_one.mp h1)

def E0 (n : ℕ) : Set (DihedralGroup n) := {x | ∃ j : ℤ, x = .r (2 * j) ∨ x = .sr (2 * j)}
def E1 (n : ℕ) : Set (DihedralGroup n) := {x | ∃ j : ℤ, x = .r (2 * j) ∨ x = .sr (2 * j + 1)}

section Dn
variable {n : ℕ} (hn : 2 ∣ n)

def par : ZMod n →+* ZMod 2 := ZMod.castHom hn (ZMod 2)

lemma par_zero_iff (i : ZMod n) : par hn i = 0 ↔ ∃ j : ℤ, i = 2 * j := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [hj]; push_cast; ring⟩
  · rintro ⟨j, hj⟩
    have := congrArg (par hn) hj
    rw [map_intCast, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact this

lemma par_one_iff (i : ZMod n) : par hn i = 1 ↔ ∃ j : ℤ, i = 2 * j + 1 := by
  have : par hn i = 1 ↔ par hn (i - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]
  rw [this, par_zero_iff]
  exact exists_congr fun j => sub_eq_iff_eq_add

/-- The homomorphism `r i ↦ i`, `sr i ↦ i + c` modulo 2. -/
def chi (c : ZMod 2) : DihedralGroup n →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun x => match x with
      | .r i => Multiplicative.ofAdd (par hn i)
      | .sr i => Multiplicative.ofAdd (par hn i + c))
    (by
      rintro (i | i) (j | j) <;>
        simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
          DihedralGroup.sr_mul_sr, map_add, map_sub, ← ofAdd_add] <;>
        congr 1 <;>
        (generalize par hn i = a; generalize par hn j = b; revert a b c; decide))

lemma chi_index (c : ZMod 2) : (chi hn c).ker.index = 2 := by
  rw [Subgroup.index_ker]
  have : (chi hn c).range = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
    rcases this y with rfl | rfl
    · exact one_mem _
    · refine ⟨.r 1, ?_⟩
      change Multiplicative.ofAdd (par hn 1) = _
      rw [map_one]
  rw [this, Subgroup.card_top, Nat.card_eq_fintype_card]
  rfl

lemma ker0 : ((chi hn 0).ker : Set (DihedralGroup n)) = E0 n := by
  ext x
  cases x with
  | r i =>
    change Multiplicative.ofAdd (par hn i) = 1 ↔ _
    rw [ofAdd_eq_one, par_zero_iff]
    simp [E0]
  | sr i =>
    change Multiplicative.ofAdd (par hn i + 0) = 1 ↔ _
    rw [ofAdd_eq_one, add_zero, par_zero_iff]
    simp [E0]

lemma ker1 : ((chi hn 1).ker : Set (DihedralGroup n)) = E1 n := by
  ext x
  cases x with
  | r i =>
    change Multiplicative.ofAdd (par hn i) = 1 ↔ _
    rw [ofAdd_eq_one, par_zero_iff]
    simp [E1]
  | sr i =>
    have h : ∀ a : ZMod 2, a + 1 = 0 ↔ a = 1 := by decide
    change Multiplicative.ofAdd (par hn i + 1) = 1 ↔ _
    rw [ofAdd_eq_one, h, par_one_iff]
    simp [E1]

end Dn

/-- x.grp.cosets.index-two.05.solution -/
theorem index_two_05 (n : ℕ) (_hn : 3 ≤ n) :
    (Odd n → ∀ H : Subgroup (DihedralGroup n), H.index = 2 ↔ H = zpowers (.r 1)) ∧
    (Even n →
      (∀ H : Subgroup (DihedralGroup n), H.index = 2 ↔
        (H = zpowers (.r 1) ∨ (H : Set (DihedralGroup n)) = E0 n ∨
          (H : Set (DihedralGroup n)) = E1 n)) ∧
      (Subgroup.closure {DihedralGroup.r (2 : ZMod n), DihedralGroup.sr 0} :
        Set (DihedralGroup n)) = E0 n ∧
      (Subgroup.closure {DihedralGroup.r (2 : ZMod n), DihedralGroup.sr 1} :
        Set (DihedralGroup n)) = E1 n ∧
      (∃ H K L : Subgroup (DihedralGroup n), H = zpowers (.r 1) ∧
        (K : Set (DihedralGroup n)) = E0 n ∧ (L : Set (DihedralGroup n)) = E1 n ∧
        H ≠ K ∧ H ≠ L ∧ K ≠ L)) := by
  have hR : (zpowers (.r 1 : DihedralGroup n)).index = 2 := rot_eq_zpowers n ▸ rot_index n
  have r2 : ∀ H : Subgroup (DihedralGroup n), H.index = 2 → (.r 2 : DihedralGroup n) ∈ H := by
    intro H hi
    have := Subgroup.sq_mem_of_index_two hi (.r 1 : DihedralGroup n)
    rwa [pow_two, DihedralGroup.r_mul_r, one_add_one_eq_two] at this
  have rot_case : ∀ H : Subgroup (DihedralGroup n), H.index = 2 → (.r 1 : DihedralGroup n) ∈ H →
      H = zpowers (.r 1) := fun H hi h => (eq_of_le_index_two (zpowers_le.mpr h) hR hi).symm
  have reven : ∀ H : Subgroup (DihedralGroup n), H.index = 2 → ∀ j : ℤ,
      (.r (2 * j) : DihedralGroup n) ∈ H := by
    intro H hi j
    have : (.r (2 * j) : DihedralGroup n) = (.r 2) ^ j := by
      have h2 : (.r 2 : DihedralGroup n) = (.r 1) ^ (2 : ℤ) := by
        rw [DihedralGroup.r_one_zpow]; norm_num
      rw [h2, ← zpow_mul, DihedralGroup.r_one_zpow]; push_cast; rfl
    rw [this]; exact zpow_mem (r2 H hi) j
  constructor
  · intro hodd H
    constructor
    · intro hi
      refine rot_case H hi ?_
      obtain ⟨k, hk⟩ := hodd
      have : (2 * ((k : ℤ) + 1) : ZMod n) = 1 := by
        have h0 : ((2 * k + 1 : ℕ) : ZMod n) = 0 := by rw [← hk]; exact ZMod.natCast_self n
        push_cast at h0 ⊢
        linear_combination h0
      have h := reven H hi ((k : ℤ) + 1)
      push_cast at h this
      rwa [this] at h
    · rintro rfl; exact hR
  · intro heven
    have h2n : 2 ∣ n := even_iff_two_dvd.mp heven
    have closE : ∀ (c : ℤ) (S : Set (DihedralGroup n)) (K : Subgroup (DihedralGroup n)),
        (K : Set (DihedralGroup n)) = S →
        S = {x | ∃ j : ℤ, x = .r (2 * j) ∨ x = .sr (2 * j + c)} →
        (.r 2 : DihedralGroup n) ∈ K → (.sr c : DihedralGroup n) ∈ K →
        (Subgroup.closure {DihedralGroup.r (2 : ZMod n), DihedralGroup.sr (c : ZMod n)} : Set (DihedralGroup n)) = S := by
      intro c S K hK hS h1 h2
      apply Set.Subset.antisymm
      · rw [← hK]
        exact (Subgroup.closure_le K).mpr (by rintro x (rfl | rfl); exacts [h1, h2])
      · intro x hx
        rw [hS] at hx
        obtain ⟨j, hj⟩ := hx
        have a : (.r 2 : DihedralGroup n) ∈ Subgroup.closure {DihedralGroup.r (2 : ZMod n), DihedralGroup.sr (c : ZMod n)} :=
          subset_closure (Or.inl rfl)
        have b : (.sr (c : ZMod n) : DihedralGroup n) ∈ Subgroup.closure {DihedralGroup.r (2 : ZMod n), DihedralGroup.sr (c : ZMod n)} :=
          subset_closure (Or.inr rfl)
        have e : (.r (2 * j) : DihedralGroup n) = (.r 2) ^ j := by
          have h2 : (.r 2 : DihedralGroup n) = (.r 1) ^ (2 : ℤ) := by
            rw [DihedralGroup.r_one_zpow]; norm_num
          rw [h2, ← zpow_mul, DihedralGroup.r_one_zpow]; push_cast; rfl
        rcases hj with rfl | rfl
        · rw [e]; exact zpow_mem a j
        · have : (.sr (2 * j + c) : DihedralGroup n) = .sr (c : ZMod n) * .r (2 * j) := by
            rw [DihedralGroup.sr_mul_r, add_comm]
          rw [this, e]; exact mul_mem b (zpow_mem a j)
    have c0 : (.sr ((0 : ℤ) : ZMod n) : DihedralGroup n) ∈ (chi h2n 0).ker := by
      rw [← SetLike.mem_coe, ker0]; exact ⟨0, Or.inr (by simp)⟩
    have c1 : (.sr ((1 : ℤ) : ZMod n) : DihedralGroup n) ∈ (chi h2n 1).ker := by
      rw [← SetLike.mem_coe, ker1]; exact ⟨0, Or.inr (by simp)⟩
    have C0 := closE 0 (E0 n) _ (ker0 h2n) (by simp [E0]) (r2 _ (chi_index h2n 0)) c0
    have C1 := closE 1 (E1 n) _ (ker1 h2n) (by simp [E1]) (r2 _ (chi_index h2n 1)) c1
    simp only [Int.cast_zero] at C0
    simp only [Int.cast_one] at C1
    refine ⟨fun H => ⟨fun hi => ?_, ?_⟩, C0, C1, ?_⟩
    · by_cases h1 : (.r 1 : DihedralGroup n) ∈ H
      · exact Or.inl (rot_case H hi h1)
      right
      have hs : ∀ c : ℤ, (.sr (c : ZMod n) : DihedralGroup n) ∈ H →
          Subgroup.closure {DihedralGroup.r (2 : ZMod n), DihedralGroup.sr (c : ZMod n)} ≤ H := fun c h =>
        (Subgroup.closure_le H).mpr (by rintro x (rfl | rfl); exacts [r2 H hi, h])
      have full : ∀ c : ℤ, (.sr (c : ZMod n) : DihedralGroup n) ∈ H →
          ∀ K : Subgroup (DihedralGroup n), K.index = 2 →
          (Subgroup.closure {DihedralGroup.r (2 : ZMod n), DihedralGroup.sr (c : ZMod n)} : Set (DihedralGroup n)) = K → H = K := by
        intro c h K hK e
        refine (eq_of_le_index_two ?_ hK hi).symm
        intro x hx
        exact hs c h (by rwa [← SetLike.mem_coe, e])
      by_cases h0 : (.sr 0 : DihedralGroup n) ∈ H
      · left
        have := full 0 (by simpa using h0) _ (chi_index h2n 0)
          (by rw [Int.cast_zero, C0, ker0])
        rw [this, ker0]
      · right
        have h1' : (.sr 1 : DihedralGroup n) ∈ H := by
          have e : (.sr 1 : DihedralGroup n) = .sr 0 * .r 1 := by
            rw [DihedralGroup.sr_mul_r, zero_add]
          rw [e, Subgroup.mul_mem_iff_of_index_two hi]
          exact iff_of_false h0 h1
        have := full 1 (by simpa using h1') _ (chi_index h2n 1)
          (by rw [Int.cast_one, C1, ker1])
        rw [this, ker1]
    · rintro (rfl | h | h)
      · exact hR
      · have : H = (chi h2n 0).ker := SetLike.coe_injective (by rw [h, ker0])
        rw [this]; exact chi_index h2n 0
      · have : H = (chi h2n 1).ker := SetLike.coe_injective (by rw [h, ker1])
        rw [this]; exact chi_index h2n 1
    · have r1 : (.r 1 : DihedralGroup n) ∈ zpowers (.r 1) := mem_zpowers _
      have nr : ∀ c : ZMod 2, (.r 1 : DihedralGroup n) ∉ (chi h2n c).ker := by
        intro c h
        have h' : Multiplicative.ofAdd (par h2n 1) = 1 := h
        rw [ofAdd_eq_one, map_one] at h'
        exact one_ne_zero h'
      refine ⟨_, (chi h2n 0).ker, (chi h2n 1).ker, rfl, ker0 h2n, ker1 h2n,
        fun e => nr 0 (e ▸ r1), fun e => nr 1 (e ▸ r1), fun e => ?_⟩
      have h0 : (.sr 0 : DihedralGroup n) ∈ (chi h2n 0).ker := by simpa using c0
      rw [e] at h0
      have h' : Multiplicative.ofAdd (par h2n 0 + 1) = 1 := h0
      rw [ofAdd_eq_one, map_zero, zero_add] at h'
      exact one_ne_zero h'

/-! ### Index two, exercise 6 -/

abbrev P := ZMod 4 × ZMod 2

def P1 : Finset P := {(0, 0), (2, 0), (0, 1), (2, 1)}
def P2 : Finset P := {(0, 0), (1, 0), (2, 0), (3, 0)}
def P3 : Finset P := {(0, 0), (2, 0), (1, 1), (3, 1)}

lemma P_sets : ∀ S ∈ (Finset.univ : Finset P).powerset, (0 : P) ∈ S →
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) → S.card = 4 → S = P1 ∨ S = P2 ∨ S = P3 := by
  decide +kernel

lemma P_index (H : AddSubgroup P) : H.index = 2 ↔ Nat.card H = 4 := by
  have := H.card_mul_index
  have c : Nat.card P = 8 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [c] at this
  constructor
  · intro h; rw [h] at this; omega
  · intro h; rw [h] at this; omega

lemma P_card (H : AddSubgroup P) (S : Finset P) (h : (H : Set P) = S) : Nat.card H = S.card := by
  change Nat.card (H : Set P) = _
  rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]

def Psub (S : Finset P) (h0 : (0 : P) ∈ S) (ha : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
    (hn : ∀ a ∈ S, -a ∈ S) : AddSubgroup P where
  carrier := S
  zero_mem' := h0
  add_mem' := fun x y => ha _ x _ y
  neg_mem' := fun x => hn _ x

abbrev B := A4 × Multiplicative (ZMod 2)

lemma A4_sq_top (M : Subgroup A4) (h : ∀ x : A4, x ^ 2 ∈ M) : M = ⊤ := by
  classical
  have hsub : Finset.univ.image (fun x : A4 => x ^ 2) ⊆ Finset.univ.filter (· ∈ M) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    simpa using h x
  have h9 : (Finset.univ.image (fun x : A4 => x ^ 2)).card = 9 := by decide
  have := Finset.card_le_card hsub
  rw [h9, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at this
  change 9 ≤ Nat.card M at this
  have h12 : Nat.card M ∣ 12 := cardA4 ▸ M.card_subgroup_dvd_card
  apply Subgroup.eq_top_of_card_eq
  rw [cardA4]
  have hle := Nat.le_of_dvd (by norm_num) h12
  obtain ⟨k, hk⟩ := h12
  have : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · have := Nat.mul_le_mul this (show 2 ≤ k + 1 + 1 by omega)
      omega
  subst this; omega

/-- x.grp.cosets.index-two.06.solution -/
theorem index_two_06 :
    -- (a)
    ((∀ H : AddSubgroup (ZMod 4 × ZMod 2), H.index = 2 ↔
        ((H : Set (ZMod 4 × ZMod 2)) = (P1 : Set (ZMod 4 × ZMod 2)) ∨ (H : Set (ZMod 4 × ZMod 2)) = (P2 : Set (ZMod 4 × ZMod 2)) ∨
          (H : Set (ZMod 4 × ZMod 2)) = (P3 : Set (ZMod 4 × ZMod 2)))) ∧
      (∃ H K L : AddSubgroup (ZMod 4 × ZMod 2), (H : Set (ZMod 4 × ZMod 2)) = (P1 : Set (ZMod 4 × ZMod 2)) ∧ (K : Set (ZMod 4 × ZMod 2)) = (P2 : Set (ZMod 4 × ZMod 2)) ∧
        (L : Set (ZMod 4 × ZMod 2)) = (P3 : Set (ZMod 4 × ZMod 2)) ∧ H ≠ K ∧ H ≠ L ∧ K ≠ L)) ∧
    -- (b)
    (∀ H : Subgroup (Perm (Fin 4)), H.index = 2 ↔ H = alternatingGroup (Fin 4)) ∧
    -- (c)
    ((∀ H : Subgroup (alternatingGroup (Fin 4) × Multiplicative (ZMod 2)), H.index = 2 ↔
        H = (MonoidHom.snd (alternatingGroup (Fin 4)) (Multiplicative (ZMod 2))).ker) ∧
      (∀ x : alternatingGroup (Fin 4) × Multiplicative (ZMod 2),
        x ∈ (MonoidHom.snd (alternatingGroup (Fin 4)) (Multiplicative (ZMod 2))).ker ↔
          x.2 = 1) ∧
      ∀ M : Subgroup (alternatingGroup (Fin 4)), M.index ≠ 2) := by
  refine ⟨?_, ?_, ?_, fun x => Iff.rfl, ?_⟩
  · let H1 := Psub P1 (by decide) (by decide) (by decide)
    let H2 := Psub P2 (by decide) (by decide) (by decide)
    let H3 := Psub P3 (by decide) (by decide) (by decide)
    refine ⟨fun H => ⟨fun h => ?_, fun h => ?_⟩, H1, H2, H3, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · classical
      have e : (H : Set P) = (Finset.univ.filter (· ∈ H) : Finset P) := by
        ext; simp
      have c := P_card H _ e
      rw [(P_index H).mp h] at c
      have := P_sets (Finset.univ.filter (· ∈ H)) (by simp) (by simp [zero_mem])
        (fun a ha b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
          exact add_mem ha hb) c.symm
      rcases this with t | t | t
      · exact Or.inl (by rw [e, t])
      · exact Or.inr (Or.inl (by rw [e, t]))
      · exact Or.inr (Or.inr (by rw [e, t]))
    · rw [P_index]
      rcases h with h | h | h <;> rw [P_card H _ h] <;> decide
    · intro e
      have : (0, 1) ∈ H1 := show (0, 1) ∈ P1 by decide
      rw [e] at this
      exact absurd (show (0, 1) ∈ P2 from this) (by decide)
    · intro e
      have : (0, 1) ∈ H1 := show (0, 1) ∈ P1 by decide
      rw [e] at this
      exact absurd (show (0, 1) ∈ P3 from this) (by decide)
    · intro e
      have : (1, 0) ∈ H2 := show (1, 0) ∈ P2 by decide
      rw [e] at this
      exact absurd (show (1, 0) ∈ P3 from this) (by decide)
  · intro H
    constructor
    · exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    · rintro rfl; exact alternatingGroup.index_eq_two
  · have hk : (MonoidHom.snd A4 (Multiplicative (ZMod 2))).ker.index = 2 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr Prod.snd_surjective, Subgroup.card_top,
        Nat.card_eq_fintype_card]
      rfl
    intro H
    constructor
    · intro h
      refine (eq_of_le_index_two ?_ hk h).symm
      have top : H.comap (MonoidHom.inl A4 (Multiplicative (ZMod 2))) = ⊤ := by
        apply A4_sq_top
        intro x
        rw [Subgroup.mem_comap, map_pow]
        exact Subgroup.sq_mem_of_index_two h _
      rintro ⟨a, c⟩ hx
      change c = 1 at hx
      subst hx
      have : a ∈ H.comap (MonoidHom.inl A4 (Multiplicative (ZMod 2))) := top ▸ trivial
      exact this
    · rintro rfl; exact hk
  · intro M h
    have := A4_sq_top M (fun x => Subgroup.sq_mem_of_index_two h x)
    rw [this, Subgroup.index_top] at h
    omega

/-! ### Index two, exercise 7 -/

lemma sq_le {G : Type*} [Group G] {H K : Subgroup G} (hK : K.index = 2)
    (hs : ∀ x ∈ K, ∃ y : G, y ^ 2 = x) (hH : H.index = 2) : H = K := by
  refine (eq_of_le_index_two (fun x hx => ?_) hK hH).symm
  obtain ⟨y, rfl⟩ := hs x hx
  exact Subgroup.sq_mem_of_index_two hH y

lemma pos_index (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (Units.posSubgroup R).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨-1, fun b => ?_⟩
  simp only [Units.mem_posSubgroup, Units.val_neg, mul_neg_one,
    neg_pos]
  rcases lt_or_gt_of_ne b.ne_zero with h | h
  · exact Or.inl ⟨h, not_lt.mpr h.le⟩
  · exact Or.inr ⟨h, not_lt.mpr h.le⟩

noncomputable def vhom (p : ℕ) [Fact p.Prime] : ℚˣ →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd ((padicValRat p (x : ℚ) : ℤ) : ZMod 2))
    (fun x y => by
      rw [← ofAdd_add, Units.val_mul, padicValRat.mul x.ne_zero y.ne_zero, Int.cast_add])

lemma mem_vhom (p : ℕ) [Fact p.Prime] (x : ℚˣ) :
    x ∈ (vhom p).ker ↔ Even (padicValRat p (x : ℚ)) := by
  change Multiplicative.ofAdd ((padicValRat p (x : ℚ) : ℤ) : ZMod 2) = 1 ↔ _
  rw [ofAdd_eq_one, ZMod.intCast_eq_zero_iff_even]

def pU (p : ℕ) [hp : Fact p.Prime] : ℚˣ := Units.mk0 (p : ℚ) (by exact_mod_cast hp.out.ne_zero)

lemma pU_self (p : ℕ) [hp : Fact p.Prime] : pU p ∉ (vhom p).ker := by
  rw [mem_vhom]
  change ¬ Even (padicValRat p (p : ℚ))
  rw [padicValRat.self hp.out.one_lt]
  decide

lemma pU_other (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (h : p ≠ q) :
    pU p ∈ (vhom q).ker := by
  rw [mem_vhom]
  change Even (padicValRat q (p : ℚ))
  rw [padicValRat.of_nat, Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr
    ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).not.mpr h.symm)))]
  exact ⟨0, rfl⟩

lemma vhom_index (p : ℕ) [Fact p.Prime] : (vhom p).ker.index = 2 := by
  rw [Subgroup.index_ker]
  have : (vhom p).range = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y ≠ 1 ∧ ∀ z : Multiplicative (ZMod 2),
        z ≠ 1 → z = y := by decide
    rcases this y with rfl | ⟨_, h⟩
    · exact one_mem _
    · exact ⟨pU p, h _ (pU_self p)⟩
  rw [this, Subgroup.card_top, Nat.card_eq_fintype_card]
  rfl

/-- x.grp.cosets.index-two.07.solution -/
theorem index_two_07 :
    -- (a)
    (∀ H : Subgroup ℝˣ, H.index = 2 ↔ H = Units.posSubgroup ℝ) ∧
    -- (b)
    (∀ H : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ), H.index = 2 ↔ H = SO) ∧
    -- (c)
    (∀ H : AddSubgroup ℝ, H.index ≠ 2) ∧
    -- (d)
    (∃ E2 T : Subgroup ℚˣ,
      (∀ x : ℚˣ, x ∈ E2 ↔ Even (padicValRat 2 (x : ℚ))) ∧
      (∀ x : ℚˣ, x ∈ T ↔ (0 < (x : ℚ) ∧ Even (padicValRat 2 (x : ℚ))) ∨
        ((x : ℚ) < 0 ∧ Odd (padicValRat 2 (x : ℚ)))) ∧
      (Units.posSubgroup ℚ).index = 2 ∧ E2.index = 2 ∧ T.index = 2 ∧
      Units.posSubgroup ℚ ≠ E2 ∧ Units.posSubgroup ℚ ≠ T ∧ E2 ≠ T) ∧
    (∃ E : Nat.Primes → Subgroup ℚˣ,
      (∀ (p : Nat.Primes) (x : ℚˣ), x ∈ E p ↔ Even (padicValRat p (x : ℚ))) ∧
      (∀ p, (E p).index = 2) ∧ Function.Injective E) ∧
    {H : Subgroup ℚˣ | H.index = 2}.Infinite := by
  have fp : ∀ p : Nat.Primes, Fact (p : ℕ).Prime := fun p => ⟨p.2⟩
  have inj : Function.Injective (fun p : Nat.Primes => (vhom p).ker) := by
    intro p q h
    by_contra hne
    have hne' : (p : ℕ) ≠ q := fun e => hne (Subtype.ext e)
    have h1 : pU p ∈ (vhom q).ker := pU_other p q hne'
    have h' : (vhom p).ker = (vhom q).ker := h
    rw [← h'] at h1
    exact pU_self p h1
  refine ⟨?_, ?_, ?_, ?_, ⟨fun p => (vhom p).ker, fun p x => mem_vhom p x,
    fun p => vhom_index p, inj⟩, ?_⟩
  · intro H
    constructor
    · intro h
      refine sq_le (pos_index ℝ) (fun x hx => ?_) h
      rw [Units.mem_posSubgroup] at hx
      have h0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      refine ⟨Units.mk0 _ h0, Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Real.sq_sqrt hx.le]
    · rintro rfl; exact pos_index ℝ
  · intro H
    constructor
    · intro h
      refine sq_le SO_index (fun x hx => ?_) h
      obtain ⟨t, ht⟩ := (O2_form x).1 hx
      refine ⟨⟨rotM (t / 2), rotM_mem _⟩, Subtype.ext ?_⟩
      change (rotM (t / 2)) ^ 2 = (x : Matrix (Fin 2) (Fin 2) ℝ)
      have c : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
        rw [← Real.cos_two_mul']; ring_nf
      have s : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        rw [← Real.sin_two_mul]; ring_nf
      rw [ht, pow_two, rotM, rotM, Matrix.mul_fin_two, c, s]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · rintro rfl; exact SO_index
  · intro H h
    have : ∀ x : ℝ, x ∈ H := by
      intro x
      have := (AddSubgroup.add_mem_iff_of_index_two h (a := x / 2) (b := x / 2)).mpr Iff.rfl
      rwa [add_halves] at this
    have e : H = ⊤ := (AddSubgroup.eq_top_iff' H).mpr this
    rw [e, AddSubgroup.index_top] at h
    omega
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let Q := Units.posSubgroup ℚ
    let E := (vhom 2).ker
    have hQ : Q.index = 2 := pos_index ℚ
    have hE : E.index = 2 := vhom_index 2
    let T : Subgroup ℚˣ :=
      { carrier := {x | x ∈ Q ↔ x ∈ E}
        one_mem' := iff_of_true (one_mem _) (one_mem _)
        mul_mem' := by
          intro a b (ha : a ∈ Q ↔ a ∈ E) (hb : b ∈ Q ↔ b ∈ E)
          change a * b ∈ Q ↔ a * b ∈ E
          rw [Subgroup.mul_mem_iff_of_index_two hQ, Subgroup.mul_mem_iff_of_index_two hE, ha, hb]
        inv_mem' := by
          intro a (ha : a ∈ Q ↔ a ∈ E)
          change a⁻¹ ∈ Q ↔ a⁻¹ ∈ E
          rw [inv_mem_iff, inv_mem_iff]; exact ha }
    have mT : ∀ x, x ∈ T ↔ (x ∈ Q ↔ x ∈ E) := fun _ => Iff.rfl
    have m1Q : (-1 : ℚˣ) ∉ Q := by
      simp only [Q, Units.mem_posSubgroup, Units.val_neg, Units.val_one]; norm_num
    have m1E : (-1 : ℚˣ) ∈ E := by
      simp only [E, mem_vhom, Units.val_neg, Units.val_one, padicValRat.neg, padicValRat.one]
      exact ⟨0, rfl⟩
    have twoQ : pU 2 ∈ Q := by
      change (0 : ℚ) < ((2 : ℕ) : ℚ)
      norm_num
    have twoE : pU 2 ∉ E := pU_self 2
    have hT : T.index = 2 := by
      rw [Subgroup.index_eq_two_iff]
      refine ⟨-1, fun b => ?_⟩
      rw [mT, mT, Subgroup.mul_mem_iff_of_index_two hQ, Subgroup.mul_mem_iff_of_index_two hE]
      simp only [m1Q, m1E, iff_false, iff_true]
      change (_ ∧ ¬ _) ∨ (_ ∧ ¬ _)
      tauto
    refine ⟨E, T, fun x => mem_vhom 2 x, fun x => ?_, hQ, hE, hT, ?_, ?_, ?_⟩
    · rw [mT]
      simp only [Q, E, Units.mem_posSubgroup, mem_vhom, ← Int.not_even_iff_odd]
      rcases lt_or_gt_of_ne x.ne_zero with h | h
      · have h' : ¬ (0 : ℚ) < x := not_lt.mpr h.le
        simp [h, h']
      · have h' : ¬ (x : ℚ) < 0 := not_lt.mpr h.le
        simp [h, h']
    · intro e
      exact m1Q (show (-1 : ℚˣ) ∈ Units.posSubgroup ℚ by rw [e]; exact m1E)
    · intro e
      have : pU 2 ∈ T := by rw [← e]; exact twoQ
      exact twoE (((mT _).mp this).mp twoQ)
    · intro e
      have h1 : (-1 : ℚˣ) ∈ T := by rw [← e]; exact m1E
      exact m1Q (((mT _).mp h1).mpr m1E)
  · have : Infinite Nat.Primes := Nat.Primes.infinite
    exact Set.infinite_of_injective_forall_mem inj (fun p => vhom_index p)

/-! ### Index two, exercises 8 and 9 -/

/-- x.grp.cosets.index-two.08.solution -/
theorem index_two_08 :
    -- the lines B, E, F, C, A
    (∀ (G : Type*) [Group G] [Finite G] (H S : Subgroup G), H.index = 2 → ¬ S ≤ H →
      (∃ s ∈ S, s ∉ H) ∧
      ∀ s ∈ S, s ∉ H →
        ((H : Set G) ⊆ (S : Set G) * (H : Set G) ∧ s • (H : Set G) ⊆ (S : Set G) * (H : Set G)) ∧
        (s • (H : Set G) ≠ (H : Set G) ∧ (H : Set G) ∪ s • (H : Set G) = Set.univ ∧
          (S : Set G) * (H : Set G) = Set.univ) ∧
        Nat.card G * Nat.card (S ⊓ H : Subgroup G) = Nat.card S * Nat.card H ∧
        Nat.card S = 2 * Nat.card (S ⊓ H : Subgroup G)) ∧
    -- lines D and G are false
    (let H : Subgroup (Perm (Fin 3)) := alternatingGroup (Fin 3);
     let S : Subgroup (Perm (Fin 3)) := ⊤;
     H.index = 2 ∧ H.Normal ∧ ¬ S ≤ H ∧ S ⊓ H = H ∧ S ⊓ H ≠ ⊥ ∧ Nat.card S = 6 ∧
       Nat.card H = 3 ∧ ¬ Nat.card S ∣ Nat.card H) := by
  constructor
  · intro G _ _ H S hi hS
    refine ⟨Set.not_subset.mp (fun c => hS c), fun s hs hsH => ?_⟩
    have sub1 : (H : Set G) ⊆ (S : Set G) * (H : Set G) := fun x hx =>
      ⟨1, one_mem S, x, hx, one_mul x⟩
    have sub2 : s • (H : Set G) ⊆ (S : Set G) * (H : Set G) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨s, hs, x, hx, rfl⟩
    have ne : s • (H : Set G) ≠ (H : Set G) := by
      intro e
      apply hsH
      have : s ∈ s • (H : Set G) := ⟨1, one_mem H, mul_one s⟩
      rwa [e] at this
    have un : (H : Set G) ∪ s • (H : Set G) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      by_cases hx : x ∈ H
      · exact Or.inl hx
      · refine Or.inr ⟨s⁻¹ * x, ?_, by simp [smul_eq_mul]⟩
        rw [SetLike.mem_coe, Subgroup.mul_mem_iff_of_index_two hi, inv_mem_iff]
        exact iff_of_false hsH hx
    have SH : (S : Set G) * (H : Set G) = Set.univ :=
      Set.eq_univ_of_univ_subset (un ▸ Set.union_subset sub1 sub2)
    have count : Nat.card G * Nat.card (S ⊓ H : Subgroup G) = Nat.card S * Nat.card H := by
      have h1 := Subgroup.card_mul_index (S ⊓ H)
      have hr : (S ⊓ H).relIndex S = 2 := by
        rw [Subgroup.inf_relIndex_left, Subgroup.relIndex, Subgroup.index_eq_two_iff]
        refine ⟨⟨s, hs⟩, fun b => ?_⟩
        simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
        rw [Subgroup.mul_mem_iff_of_index_two hi]
        by_cases hb : (b : G) ∈ H
        · exact Or.inr ⟨hb, fun h => hsH (h.mp hb)⟩
        · exact Or.inl ⟨iff_of_false hb hsH, hb⟩
      have h2 := Subgroup.relIndex_mul_index (inf_le_left : S ⊓ H ≤ S)
      rw [hr] at h2
      have h3 := H.card_mul_index
      rw [hi] at h3
      have h4 := S.card_mul_index
      rw [← h3]
      have h5 : Nat.card (S ⊓ H : Subgroup G) * 2 = Nat.card S := by
        have : Nat.card (S ⊓ H : Subgroup G) * (2 * S.index) = Nat.card S * S.index := by
          rw [h2, h1, h4]
        rw [← mul_assoc] at this
        exact Nat.eq_of_mul_eq_mul_right
          (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) this
      rw [← h5]; ring
    refine ⟨⟨sub1, sub2⟩, ⟨ne, un, SH⟩, count, ?_⟩
    have h3 := H.card_mul_index
    rw [hi] at h3
    rw [← h3] at count
    have : Nat.card H * (2 * Nat.card (S ⊓ H : Subgroup G)) = Nat.card H * Nat.card S := by
      rw [← mul_assoc, count, mul_comm]
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos this).symm
  · intro H S
    have hi : H.index = 2 := alternatingGroup.index_eq_two
    have c6 : Nat.card (Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have c3 : Nat.card H = 3 := by
      have := H.card_mul_index
      rw [hi, c6] at this
      omega
    have cS : Nat.card S = 6 := by simp only [S, Subgroup.card_top, c6]
    have inf : S ⊓ H = H := top_inf_eq H
    refine ⟨hi, inferInstance, fun h => ?_, inf, fun h => ?_, cS, c3, by rw [cS, c3]; decide⟩
    · have : H = ⊤ := top_le_iff.mp h
      rw [this, Subgroup.index_top] at hi
      omega
    · rw [inf] at h
      rw [h, Subgroup.card_bot] at c3
      omega

lemma lc {G : Type*} [Group G] (H : Subgroup G) (a x : G) :
    x ∈ a • (H : Set G) ↔ a⁻¹ * x ∈ H := Set.mem_smul_set_iff_inv_smul_mem

lemma rc {G : Type*} [Group G] (H : Subgroup G) (a x : G) :
    x ∈ MulOpposite.op a • (H : Set G) ↔ x * a⁻¹ ∈ H := Set.mem_smul_set_iff_inv_smul_mem

/-- x.grp.cosets.index-two.09.solution -/
theorem index_two_09 :
    -- steps (1) to (5) and (7) hold for every subgroup of index 3
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 3 →
      (∀ g ∈ H, g • (H : Set G) = H ∧ MulOpposite.op g • (H : Set G) = H) ∧
      (∀ g ∉ H, g • (H : Set G) ≠ H ∧ MulOpposite.op g • (H : Set G) ≠ H ∧
        g • (H : Set G) ⊆ (H : Set G)ᶜ ∧ MulOpposite.op g • (H : Set G) ⊆ (H : Set G)ᶜ ∧
        (∃ a b : G, a • (H : Set G) ≠ b • (H : Set G) ∧
          (H : Set G)ᶜ = a • (H : Set G) ∪ b • (H : Set G)) ∧
        (∃ a b : G, MulOpposite.op a • (H : Set G) ≠ MulOpposite.op b • (H : Set G) ∧
          (H : Set G)ᶜ = MulOpposite.op a • (H : Set G) ∪ MulOpposite.op b • (H : Set G))) ∧
      ((∀ g : G, g • (H : Set G) = MulOpposite.op g • (H : Set G)) → H.Normal)) ∧
    -- step (6) fails in S3
    (let H : Subgroup (Perm (Fin 3)) := zpowers (swap 0 1);
     let g : Perm (Fin 3) := swap 0 2;
     H.index = 3 ∧ g ∉ H ∧
     g • (H : Set (Perm (Fin 3))) = {swap 0 2, swap 0 1 * swap 1 2} ∧
     MulOpposite.op g • (H : Set (Perm (Fin 3))) = {swap 0 2, swap 0 2 * swap 1 2} ∧
     (H : Set (Perm (Fin 3)))ᶜ =
       {swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 0 2 * swap 1 2} ∧
     g • (H : Set (Perm (Fin 3))) ⊆ (H : Set (Perm (Fin 3)))ᶜ ∧
     MulOpposite.op g • (H : Set (Perm (Fin 3))) ⊆ (H : Set (Perm (Fin 3)))ᶜ ∧
     g ∈ g • (H : Set (Perm (Fin 3))) ∧ g ∈ MulOpposite.op g • (H : Set (Perm (Fin 3))) ∧
     g • (H : Set (Perm (Fin 3))) ≠ MulOpposite.op g • (H : Set (Perm (Fin 3))) ∧
     ¬ H.Normal) ∧
    -- with index 2 the step is valid
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 → ∀ g ∉ H,
      g • (H : Set G) = (H : Set G)ᶜ ∧ MulOpposite.op g • (H : Set G) = (H : Set G)ᶜ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ H hi
    refine ⟨fun g hg => ?_, fun g hg => ?_, fun h => ?_⟩
    · constructor
      · ext x
        rw [lc, SetLike.mem_coe, mul_mem_cancel_left (inv_mem hg)]
      · ext x
        rw [rc, SetLike.mem_coe, mul_mem_cancel_right (inv_mem hg)]
    · have l : g • (H : Set G) ⊆ (H : Set G)ᶜ := by
        intro x hx h
        rw [lc] at hx
        have := mul_mem h (inv_mem hx)
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
        exact hg this
      have r : MulOpposite.op g • (H : Set G) ⊆ (H : Set G)ᶜ := by
        intro x hx h
        rw [rc] at hx
        have := mul_mem (inv_mem hx) h
        rw [mul_inv_rev, inv_inv, inv_mul_cancel_right] at this
        exact hg this
      have gl : g ∈ g • (H : Set G) := by rw [lc]; simp
      have gr : g ∈ MulOpposite.op g • (H : Set G) := by rw [rc]; simp
      refine ⟨fun e => l gl (e ▸ gl), fun e => r gr (e ▸ gr), l, r, ?_, ?_⟩
      all_goals
        have : H.FiniteIndex := ⟨by omega⟩
      · have c3 : Nat.card (G ⧸ H) = 3 := hi
        classical
        have : Fintype (G ⧸ H) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at c3
        have h2 : (Finset.univ.erase ((1 : G) : G ⧸ H)).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, c3]
        obtain ⟨p, q, hpq, e⟩ := Finset.card_eq_two.mp h2
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        refine ⟨a, b, fun h => hpq ?_, ?_⟩
        · have ha : a ∈ a • (H : Set G) := by rw [lc]; simp
          rw [h, lc] at ha
          exact ((QuotientGroup.eq).mpr ha).symm
        · ext x
          have key : (x : G ⧸ H) ∈ Finset.univ.erase ((1 : G) : G ⧸ H) ↔ x ∉ H := by
            rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _), ne_comm, Ne,
              QuotientGroup.eq]
            simp
          rw [e, Finset.mem_insert, Finset.mem_singleton] at key
          rw [Set.mem_compl_iff, SetLike.mem_coe, ← key, Set.mem_union, lc, lc,
            eq_comm, QuotientGroup.eq, eq_comm, QuotientGroup.eq]
      · have c3 : Nat.card (G ⧸ H) = 3 := hi
        classical
        have : Fintype (G ⧸ H) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at c3
        have h2 : (Finset.univ.erase ((1 : G) : G ⧸ H)).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, c3]
        obtain ⟨p, q, hpq, e⟩ := Finset.card_eq_two.mp h2
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        refine ⟨a⁻¹, b⁻¹, fun h => hpq ?_, ?_⟩
        · have ha : a⁻¹ ∈ MulOpposite.op a⁻¹ • (H : Set G) := by rw [rc]; simp
          rw [h, rc, inv_inv] at ha
          exact ((QuotientGroup.eq).mpr (by simpa using inv_mem ha)).symm
        · ext x
          have key : ((x⁻¹ : G) : G ⧸ H) ∈ Finset.univ.erase ((1 : G) : G ⧸ H) ↔ x ∉ H := by
            rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _), ne_comm, Ne,
              QuotientGroup.eq]
            simp
          rw [e, Finset.mem_insert, Finset.mem_singleton] at key
          have conv : ∀ c : G, ((x⁻¹ : G) : G ⧸ H) = (c : G ⧸ H) ↔ x * c ∈ H := by
            intro c; rw [QuotientGroup.eq, inv_inv]
          rw [Set.mem_compl_iff, SetLike.mem_coe, ← key, Set.mem_union, rc, rc, inv_inv, inv_inv,
            conv, conv]
    · refine ⟨fun a ha x => ?_⟩
      have h1 : x * a ∈ x • (H : Set G) := by rw [lc]; simpa using ha
      rwa [h x, rc] at h1
  · intro H g
    have hH : (H : Set (Perm (Fin 3))) =
        (({1, swap 0 1} : Finset (Perm (Fin 3))) : Set (Perm (Fin 3))) := by
      change ((zpowers (swap 0 1) : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3))) = _
      rw [zpowers_eq_closure]
      refine mem_closure_iff_of _ _ (by decide) (by decide) (by simp) ?_
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      exacts [one_mem _, subset_closure rfl]
    have hl : g • (H : Set (Perm (Fin 3))) = {swap 0 2, swap 0 1 * swap 1 2} := by
      rw [hH, Finset.coe_pair, Set.smul_set_insert, Set.smul_set_singleton]
      have e : g • swap (0 : Fin 3) 1 = swap 0 1 * swap 1 2 := by decide
      rw [e, smul_eq_mul, mul_one]
    have hr : MulOpposite.op g • (H : Set (Perm (Fin 3))) =
        {swap 0 2, swap 0 2 * swap 1 2} := by
      rw [hH, Finset.coe_pair, Set.smul_set_insert, Set.smul_set_singleton]
      have e : MulOpposite.op g • swap (0 : Fin 3) 1 = swap 0 2 * swap 1 2 := by decide
      rw [e, op_smul_eq_mul, one_mul]
    have hc : (H : Set (Perm (Fin 3)))ᶜ =
        {swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 0 2 * swap 1 2} := by
      have : (({1, swap 0 1} : Finset (Perm (Fin 3))))ᶜ =
          {swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 0 2 * swap 1 2} := by decide
      rw [hH, ← Finset.coe_compl, this]
      simp
    have hg : g ∉ H := by
      rw [← SetLike.mem_coe, hH, Finset.mem_coe]; decide
    have ne : g • (H : Set (Perm (Fin 3))) ≠ MulOpposite.op g • (H : Set (Perm (Fin 3))) := by
      rw [hl, hr]
      intro e
      have : swap (0 : Fin 3) 1 * swap 1 2 ∈
          ({swap 0 2, swap 0 2 * swap 1 2} : Set (Perm (Fin 3))) := e ▸ Or.inr rfl
      rcases this with t | t
      · revert t; decide
      · rw [Set.mem_singleton_iff] at t; revert t; decide
    refine ⟨?_, hg, hl, hr, hc, ?_, ?_, ?_, ?_, ne, ?_⟩
    · have := H.card_mul_index
      have c2 : Nat.card H = 2 := by
        change Nat.card (H : Set (Perm (Fin 3))) = 2
        rw [hH, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide
      have c6 : Nat.card (Perm (Fin 3)) = 6 := by
        rw [Nat.card_eq_fintype_card]; decide
      rw [c2, c6] at this
      omega
    · rw [hl, hc]
      rintro x (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [hr, hc]
      rintro x (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rw [hl]; exact Or.inl rfl
    · rw [hr]; exact Or.inl rfl
    · intro n
      apply ne
      ext x
      rw [lc, rc]
      exact n.mem_comm_iff
  · intro G _ H hi g hg
    constructor
    · ext x
      rw [lc, Set.mem_compl_iff, SetLike.mem_coe, Subgroup.mul_mem_iff_of_index_two hi,
        inv_mem_iff]
      exact ⟨fun h hx => hg (h.mpr hx), fun h => iff_of_false hg h⟩
    · ext x
      rw [rc, Set.mem_compl_iff, SetLike.mem_coe, Subgroup.mul_mem_iff_of_index_two hi,
        inv_mem_iff]
      exact ⟨fun h hx => hg (h.mp hx), fun h => iff_of_false h hg⟩

end Arche.Lessons.Sol.L1.B38
