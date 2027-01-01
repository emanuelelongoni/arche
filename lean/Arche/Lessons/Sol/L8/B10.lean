import Mathlib

/-!
Solutions of exercises 4 to 11 of the lesson on the alternating group `A₄`.
The points 1, 2, 3, 4 are `0, 1, 2, 3` in `Fin 4`; products apply the right factor first.
-/

set_option maxRecDepth 10000

namespace Arche.Lessons.Sol.L8.B10

open Equiv
open scoped commutatorElement

abbrev G := alternatingGroup (Fin 4)

/-! ### Elements and subgroups -/

def a : G := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
def b : G := ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
def c : G := ⟨swap 0 3 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩
/-- the 3-cycle `i → j → k → i` -/
def c3 (i j k : Fin 4) (h : Perm.sign (swap i j * swap j k) = 1 := by decide) : G :=
  ⟨swap i j * swap j k, Perm.mem_alternatingGroup.mpr h⟩
/-- `(2 3 4)`, `(1 3 4)`, `(1 2 4)`, `(1 2 3)` -/
def t : Fin 4 → G := ![c3 1 2 3, c3 0 2 3, c3 0 1 3, c3 0 1 2]

def mkSub (S : Finset G) (h1 : (1 : G) ∈ S) (hm : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hi : ∀ x ∈ S, x⁻¹ ∈ S) : Subgroup G where
  carrier := S
  one_mem' := h1
  mul_mem' := fun {x y} hx hy => hm x hx y hy
  inv_mem' := fun {x} hx => hi x hx

def SA : Finset G := {1, a}
def SB : Finset G := {1, b}
def SC : Finset G := {1, c}
def SV : Finset G := {1, a, b, c}
def SP (i : Fin 4) : Finset G := {1, t i, t i * t i}

lemma SP_closed (i : Fin 4) :
    (∀ x ∈ SP i, ∀ y ∈ SP i, x * y ∈ SP i) ∧ (∀ x ∈ SP i, x⁻¹ ∈ SP i) := by
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> decide +kernel

def Aa : Subgroup G := mkSub SA (by decide) (by decide +kernel) (by decide +kernel)
def Ab : Subgroup G := mkSub SB (by decide) (by decide +kernel) (by decide +kernel)
def Ac : Subgroup G := mkSub SC (by decide) (by decide +kernel) (by decide +kernel)
def V : Subgroup G := mkSub SV (by decide) (by decide +kernel) (by decide +kernel)
def P (i : Fin 4) : Subgroup G :=
  mkSub (SP i) (by simp [SP]) (SP_closed i).1 (SP_closed i).2

lemma mem_Aa (x : G) : x ∈ Aa ↔ x ∈ SA := Iff.rfl
lemma mem_Ab (x : G) : x ∈ Ab ↔ x ∈ SB := Iff.rfl
lemma mem_Ac (x : G) : x ∈ Ac ↔ x ∈ SC := Iff.rfl
lemma mem_V (x : G) : x ∈ V ↔ x ∈ SV := Iff.rfl
lemma mem_P (i : Fin 4) (x : G) : x ∈ P i ↔ x ∈ SP i := Iff.rfl

lemma cardG : Nat.card G = 12 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma card_Aa : Nat.card Aa = 2 :=
  (Nat.card_eq_finsetCard SA).trans (by decide +kernel)
lemma card_Ab : Nat.card Ab = 2 :=
  (Nat.card_eq_finsetCard SB).trans (by decide +kernel)
lemma card_Ac : Nat.card Ac = 2 :=
  (Nat.card_eq_finsetCard SC).trans (by decide +kernel)
lemma card_V : Nat.card V = 4 :=
  (Nat.card_eq_finsetCard SV).trans (by decide +kernel)
lemma card_P (i : Fin 4) : Nat.card (P i) = 3 :=
  (Nat.card_eq_finsetCard (SP i)).trans (by revert i; decide +kernel)
lemma card_top : Nat.card (⊤ : Subgroup G) = 12 := by rw [Subgroup.card_top, cardG]

/-! ### Generation -/

/-- A subgroup with a 3-cycle `x` and an element outside `⟨x⟩` is everything. -/
lemma eq_top_of_gen (H : Subgroup G) (x u : G) (hx : x ∈ H) (hu : u ∈ H)
    (x3 : x ^ 3 = 1) (x1 : x ≠ 1) (u1 : u ≠ 1) (u2 : u ≠ x) (u3 : u ≠ x * x) : H = ⊤ := by
  classical
  have x2 : x * x ≠ 1 := fun h => x1 (by rw [pow_succ, pow_two, h, one_mul] at x3; exact x3)
  have x2' : x * x ≠ x := fun h => x1 (mul_left_cancel (a := x) (by rw [mul_one]; exact h))
  have count : ∀ S : Finset G, (∀ s ∈ S, s ∈ H) → S.card ≤ Nat.card H := by
    intro S hS
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective (fun s : S => (⟨s.1, hS s.1 s.2⟩ : H))
      (fun p q h => Subtype.ext (congrArg (fun z : H => (z : G)) h))
  have c4 : 4 ≤ Nat.card H := by
    refine le_of_eq_of_le ?_ (count {1, x, x * x, u} ?_)
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using u3.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨x2'.symm, u2.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨x1.symm, x2.symm, u1.symm⟩
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      exacts [H.one_mem, hx, H.mul_mem hx hx, hu]
  have d3 : 3 ∣ Nat.card H := by
    have h := Subgroup.orderOf_dvd_natCard H hx
    rwa [orderOf_eq_prime x3 x1] at h
  have d12 : Nat.card H ∣ 12 := cardG ▸ H.card_subgroup_dvd_card
  have le := Nat.le_of_dvd (by decide) d12
  have : Nat.card H = 6 ∨ Nat.card H = 12 := by
    obtain ⟨k, hk⟩ := d3
    have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl
    · omega
    · rw [hk] at d12; exact absurd d12 (by decide)
    · omega
  rcases this with h6 | h12
  · have i2 : H.index = 2 := by
      have h := H.card_mul_index
      rw [h6, cardG] at h; omega
    have nine : (Finset.univ.filter fun y : G => y ^ 3 = 1).card = 9 := by decide +kernel
    have h := count (Finset.univ.filter fun y : G => y ^ 3 = 1) (fun y hy => by
      have y3 : y ^ 3 = 1 := (Finset.mem_filter.mp hy).2
      have e : (y * y) * (y * y) = y := by
        calc (y * y) * (y * y) = y ^ 3 * y := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = y := by rw [y3, one_mul]
      exact e ▸ Subgroup.mul_self_mem_of_index_two i2 (y * y))
    omega
  · exact Subgroup.eq_top_of_card_eq H (by rw [h12, cardG])

lemma closure_top (x u : G) (x3 : x ^ 3 = 1) (x1 : x ≠ 1) (u1 : u ≠ 1) (u2 : u ≠ x)
    (u3 : u ≠ x * x) : Subgroup.closure ({x, u} : Set G) = ⊤ :=
  eq_top_of_gen _ x u (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    x3 x1 u1 u2 u3

/-! ### All subgroups -/

lemma three_fact : ∀ x : G, x ^ 3 = 1 → x ≠ 1 → ∃ i : Fin 4, x ∈ SP i ∧
    (∀ s ∈ SP i, s = 1 ∨ s = x ∨ s = x * x) ∧ 1 ∈ SP i ∧ x * x ∈ SP i := by
  decide +kernel

lemma V_or_three : ∀ x : G, x ∈ SV ∨ (x ^ 3 = 1 ∧ x ≠ 1) := by decide +kernel

lemma classify (H : Subgroup G) :
    H = ⊥ ∨ H = Aa ∨ H = Ab ∨ H = Ac ∨ (∃ i, H = P i) ∨ H = V ∨ H = ⊤ := by
  classical
  by_cases h3 : ∃ x ∈ H, x ^ 3 = 1 ∧ x ≠ 1
  · obtain ⟨x, hx, x3, x1⟩ := h3
    obtain ⟨i, hxi, hg, h1i, h2i⟩ := three_fact x x3 x1
    by_cases hall : ∀ u ∈ H, u ∈ SP i
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ?_⟩))))
      ext z
      refine ⟨fun hz => hall z hz, fun hz => ?_⟩
      rcases hg z hz with rfl | rfl | rfl
      exacts [H.one_mem, hx, H.mul_mem hx hx]
    · push Not at hall
      obtain ⟨u, huH, hun⟩ := hall
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_top_of_gen H x u hx huH x3 x1
        (fun e => hun (e ▸ h1i)) (fun e => hun (e ▸ hxi)) (fun e => hun (e ▸ h2i))))))))
  · have hV : ∀ z ∈ H, z = 1 ∨ z = a ∨ z = b ∨ z = c := by
      intro z hz
      rcases V_or_three z with h | h
      · simpa [SV] using h
      · exact absurd ⟨z, hz, h⟩ h3
    have abc : a * b = c := by decide +kernel
    have acb : a * c = b := by decide +kernel
    have bca : b * c = a := by decide +kernel
    have two : ∀ (x : G) (S : Finset G), S = {1, x} → x ∈ H → (∀ z ∈ H, z = 1 ∨ z = x) →
        ∀ z, z ∈ H ↔ z ∈ S := by
      intro x S hS hx h z
      subst hS
      rw [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨h z, ?_⟩
      rintro (rfl | rfl)
      exacts [H.one_mem, hx]
    have full : a ∈ H → b ∈ H → c ∈ H → H = V := by
      intro ha hb hc
      ext z
      rw [mem_V]
      simp only [SV, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨hV z, ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      exacts [H.one_mem, ha, hb, hc]
    by_cases ha : a ∈ H
    · by_cases hb : b ∈ H
      · have hc : c ∈ H := abc ▸ H.mul_mem ha hb
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (full ha hb hc))))))
      · have hc : c ∉ H := fun hc => hb (acb ▸ H.mul_mem ha hc)
        refine Or.inr (Or.inl (Subgroup.ext fun z => ?_))
        refine (two a SA rfl ha (fun z hz => ?_) z).trans (mem_Aa z).symm
        rcases hV z hz with h | h | h | h
        exacts [Or.inl h, Or.inr h, absurd (h ▸ hz) hb, absurd (h ▸ hz) hc]
    · by_cases hb : b ∈ H
      · have hc : c ∉ H := fun hc => ha (bca ▸ H.mul_mem hb hc)
        refine Or.inr (Or.inr (Or.inl (Subgroup.ext fun z => ?_)))
        refine (two b SB rfl hb (fun z hz => ?_) z).trans (mem_Ab z).symm
        rcases hV z hz with h | h | h | h
        exacts [Or.inl h, absurd (h ▸ hz) ha, Or.inr h, absurd (h ▸ hz) hc]
      · by_cases hc : c ∈ H
        · refine Or.inr (Or.inr (Or.inr (Or.inl (Subgroup.ext fun z => ?_))))
          refine (two c SC rfl hc (fun z hz => ?_) z).trans (mem_Ac z).symm
          rcases hV z hz with h | h | h | h
          exacts [Or.inl h, absurd (h ▸ hz) ha, absurd (h ▸ hz) hb, Or.inr h]
        · left
          rw [Subgroup.eq_bot_iff_forall]
          intro z hz
          rcases hV z hz with h | h | h | h
          exacts [h, absurd (h ▸ hz) ha, absurd (h ▸ hz) hb, absurd (h ▸ hz) hc]

lemma no_six (H : Subgroup G) : Nat.card H ≠ 6 := by
  rcases classify H with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl <;>
    simp only [Subgroup.card_bot, card_Aa, card_Ab, card_Ac, card_P, card_V, card_top, ne_eq,
      Nat.reduceEqDiff, not_false_eq_true]

lemma V_normal : V.Normal := by
  have h : ∀ n ∈ SV, ∀ g : G, g * n * g⁻¹ ∈ SV := by decide +kernel
  exact ⟨fun n hn g => h n hn g⟩

lemma not_normal (H : Subgroup G) (x g : G) (hx : x ∈ H) (h : g * x * g⁻¹ ∉ H) : ¬ H.Normal :=
  fun hn => h (hn.conj_mem x hx g)

lemma Aa_not : ¬ Aa.Normal :=
  not_normal _ a (t 3) (by rw [mem_Aa]; decide +kernel) (by rw [mem_Aa]; decide +kernel)
lemma Ab_not : ¬ Ab.Normal :=
  not_normal _ b (t 3) (by rw [mem_Ab]; decide +kernel) (by rw [mem_Ab]; decide +kernel)
lemma Ac_not : ¬ Ac.Normal :=
  not_normal _ c (t 3) (by rw [mem_Ac]; decide +kernel) (by rw [mem_Ac]; decide +kernel)
lemma P_not (i : Fin 4) : ¬ (P i).Normal := by
  have h : ∀ i : Fin 4, t i ∈ SP i ∧ ∃ g : G, g * t i * g⁻¹ ∉ SP i := by decide +kernel
  obtain ⟨h1, g, h2⟩ := h i
  exact not_normal _ (t i) g h1 h2

lemma normal_iff (H : Subgroup G) : H.Normal ↔ H = ⊥ ∨ H = V ∨ H = ⊤ := by
  constructor
  · intro hn
    rcases classify H with h | rfl | rfl | rfl | ⟨i, rfl⟩ | h | h
    · exact Or.inl h
    · exact absurd hn Aa_not
    · exact absurd hn Ab_not
    · exact absurd hn Ac_not
    · exact absurd hn (P_not i)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl)
    exacts [inferInstance, V_normal, inferInstance]

/-! ### Exercise 4 -/

lemma V_ne_top : V ≠ ⊤ := by
  intro h
  have := card_V
  rw [h, card_top] at this
  exact absurd this (by decide)

lemma join_proper {K : Type*} [Group K] (h : ¬ IsCyclic K) :
    (∀ g : K, ∃ H : Subgroup K, H ≠ ⊤ ∧ g ∈ H) ∧ sSup {H : Subgroup K | H ≠ ⊤} = ⊤ := by
  have key : ∀ g : K, ∃ H : Subgroup K, H ≠ ⊤ ∧ g ∈ H := by
    intro g
    refine ⟨Subgroup.zpowers g, fun e => h ⟨⟨g, fun x => ?_⟩⟩, Subgroup.mem_zpowers g⟩
    have : x ∈ Subgroup.zpowers g := e ▸ Subgroup.mem_top x
    exact this
  refine ⟨key, (Subgroup.eq_top_iff' _).mpr fun g => ?_⟩
  obtain ⟨H, hH, hg⟩ := key g
  exact le_sSup (a := H) hH hg

lemma noncomm : a * t 3 ≠ t 3 * a := by decide +kernel

lemma not_cyclic : ¬ IsCyclic G := by
  intro h
  let _ := h.commGroup
  exact noncomm (mul_comm _ _)

/-- `x.grp.zoo.alternating-group-a4.04.solution` -/
theorem sol04 :
    (∀ H : Subgroup G, H.Normal ↔ H = ⊥ ∨ H = V ∨ H = ⊤) ∧
    ((Finset.univ.image fun g : G => g * 1 * g⁻¹) = {1} ∧
      (Finset.univ.image fun g : G => g * a * g⁻¹) = {a, b, c} ∧
      (Finset.univ.image fun g : G => g * t 3 * g⁻¹).card = 4 ∧
      (Finset.univ.image fun g : G => g * (t 3 * t 3) * g⁻¹).card = 4 ∧
      Disjoint (Finset.univ.image fun g : G => g * t 3 * g⁻¹)
        (Finset.univ.image fun g : G => g * (t 3 * t 3) * g⁻¹) ∧
      {1} ∪ {a, b, c} ∪ (Finset.univ.image fun g : G => g * t 3 * g⁻¹) ∪
        (Finset.univ.image fun g : G => g * (t 3 * t 3) * g⁻¹) = Finset.univ) ∧
    ((∀ n : ℕ, (∃ x y z : Bool, n = 1 + x.toNat * 3 + y.toNat * 4 + z.toNat * 4) ↔
        n ∈ ({1, 4, 5, 8, 9, 12} : Finset ℕ)) ∧
      ({1, 4, 5, 8, 9, 12} : Finset ℕ).filter (· ∣ 12) = {1, 4, 12}) ∧
    (sSup {H : Subgroup G | H.Normal ∧ H ≠ ⊤} = V ∧ V ≠ ⊤ ∧
      (∀ H : Subgroup G, H.Normal → H ≠ ⊤ → H ≤ V)) ∧
    (V ⊔ Subgroup.zpowers (t 3) = ⊤ ∧ sSup {H : Subgroup G | H ≠ ⊤} = ⊤) ∧
    ((∀ (K : Type*) [Group K], ¬ IsCyclic K →
      (∀ g : K, ∃ H : Subgroup K, H ≠ ⊤ ∧ g ∈ H) ∧ sSup {H : Subgroup K | H ≠ ⊤} = ⊤) ∧
      ¬ IsCyclic G) := by
  have le : ∀ H : Subgroup G, H.Normal → H ≠ ⊤ → H ≤ V := by
    intro H hn ht
    rcases (normal_iff H).mp hn with rfl | rfl | rfl
    exacts [bot_le, le_rfl, absurd rfl ht]
  refine ⟨normal_iff, ?_, ⟨?_, by decide⟩, ⟨?_, V_ne_top, le⟩, ⟨?_, (join_proper not_cyclic).2⟩,
    fun K _ h => join_proper h, not_cyclic⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · intro n
    constructor
    · rintro ⟨x, y, z, rfl⟩
      revert x y z; decide
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨false, false, false, rfl⟩, ⟨true, false, false, rfl⟩, ⟨false, true, false, rfl⟩,
        ⟨true, true, false, rfl⟩, ⟨false, true, true, rfl⟩, ⟨true, true, true, rfl⟩]
  · exact le_antisymm (sSup_le fun H h => le H h.1 h.2) (le_sSup ⟨V_normal, V_ne_top⟩)
  · refine eq_top_of_gen _ (t 3) a (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
      (Subgroup.mem_sup_left ?_) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    rw [mem_V]; decide +kernel

/-! ### Exercise 5 -/

/-- `x.grp.zoo.alternating-group-a4.05.solution` -/
theorem sol05 :
    (¬ ∃ H : Subgroup G, (H : Set G) = {x : G | orderOf x ∣ 3}) ∧
    Nat.card {x : G | orderOf x ∣ 3} = 9 ∧
    (∀ x : G, orderOf x ∣ 3 ↔ x = 1 ∨ orderOf x = 3) ∧
    Nat.card {x : G | orderOf x = 3} = 8 ∧
    (∀ H : Subgroup G, Nat.card H ∣ 12) ∧ ¬ 9 ∣ 12 ∧
    c3 0 1 2 * c3 0 1 3 = b ∧
    orderOf (c3 0 1 2 * c3 0 1 3) = 2 ∧
    orderOf (c3 0 1 2) = 3 ∧ orderOf (c3 0 1 3) = 3 := by
  have o3 : ∀ x : G, orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := by
    intro x
    refine ⟨fun h => ⟨h ▸ pow_orderOf_eq_one x, fun e => ?_⟩, fun h => orderOf_eq_prime h.1 h.2⟩
    rw [e, orderOf_one] at h
    exact absurd h (by decide)
  have e9 : Nat.card {x : G | orderOf x ∣ 3} = 9 := by
    have : {x : G | orderOf x ∣ 3} = ↑(Finset.univ.filter fun x : G => x ^ 3 = 1) := by
      ext x; simp [orderOf_dvd_iff_pow_eq_one]
    rw [this]
    refine (Nat.card_eq_finsetCard _).trans ?_
    decide +kernel
  have e8 : Nat.card {x : G | orderOf x = 3} = 8 := by
    have : {x : G | orderOf x = 3} = ↑(Finset.univ.filter fun x : G => x ^ 3 = 1 ∧ x ≠ 1) := by
      ext x; simp [o3]
    rw [this]
    refine (Nat.card_eq_finsetCard _).trans ?_
    decide +kernel
  have dv : ∀ H : Subgroup G, Nat.card H ∣ 12 := fun H => cardG ▸ H.card_subgroup_dvd_card
  refine ⟨?_, e9, ?_, e8, dv, by decide, by decide +kernel,
    orderOf_eq_prime (by decide +kernel) (by decide +kernel),
    (o3 _).mpr (by decide +kernel), (o3 _).mpr (by decide +kernel)⟩
  · rintro ⟨H, hH⟩
    have : Nat.card H = 9 := by
      rw [← e9, ← hH]; rfl
    exact absurd (this ▸ dv H) (by decide)
  · intro x
    rw [Nat.dvd_prime Nat.prime_three, orderOf_eq_one_iff]

/-! ### Exercise 6 -/

lemma max_iff (M : Subgroup G) : IsCoatom M ↔ M = V ∨ ∃ i, M = P i := by
  have big : ∀ H K : Subgroup G, H < K → Nat.card H < Nat.card K := by
    intro H K h
    refine lt_of_le_of_ne (Subgroup.card_le_of_le h.le) fun e => h.ne ?_
    exact Subgroup.eq_of_le_of_card_ge h.le e.ge
  have mV : IsCoatom V := by
    refine ⟨V_ne_top, fun K hK => ?_⟩
    have h := big _ _ hK
    rw [card_V] at h
    rcases classify K with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl
    · simp at h
    · rw [card_Aa] at h; omega
    · rw [card_Ab] at h; omega
    · rw [card_Ac] at h; omega
    · rw [card_P] at h; omega
    · exact absurd hK (lt_irrefl _)
    · rfl
  have mP : ∀ i, IsCoatom (P i) := by
    intro i
    refine ⟨fun e => ?_, fun K hK => ?_⟩
    · have := card_P i
      rw [e, card_top] at this
      exact absurd this (by decide)
    have h := big _ _ hK
    rw [card_P] at h
    rcases classify K with rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | rfl | rfl
    · simp at h
    · rw [card_Aa] at h; omega
    · rw [card_Ab] at h; omega
    · rw [card_Ac] at h; omega
    · rw [card_P] at h; omega
    · have q : ∀ i : Fin 4, t i ∈ SP i ∧ t i ∉ SV := by decide +kernel
      exact absurd (hK.le (show t i ∈ P i from (q i).1)) (q i).2
    · rfl
  constructor
  · intro hM
    have notA : ∀ K : Subgroup G, Nat.card K = 2 → K ≤ V → M ≠ K := by
      intro K hK hle e
      subst e
      rcases hle.lt_or_eq with h | h
      · exact V_ne_top (hM.2 _ h)
      · rw [h, card_V] at hK; exact absurd hK (by decide)
    have sub : SA ⊆ SV ∧ SB ⊆ SV ∧ SC ⊆ SV := by decide +kernel
    rcases classify M with h | h | h | h | h | h | h
    · subst h
      have hb : (⊥ : Subgroup G) < V := by
        refine bot_lt_iff_ne_bot.mpr fun e => ?_
        have := card_V
        rw [e, Subgroup.card_bot] at this
        exact absurd this (by decide)
      exact absurd (hM.2 _ hb) V_ne_top
    · exact absurd h (notA Aa card_Aa fun x hx => sub.1 hx)
    · exact absurd h (notA Ab card_Ab fun x hx => sub.2.1 hx)
    · exact absurd h (notA Ac card_Ac fun x hx => sub.2.2 hx)
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd h hM.1
  · rintro (rfl | ⟨i, rfl⟩)
    exacts [mV, mP i]

lemma P_injective : Function.Injective P := by
  intro i j h
  have q : ∀ i j : Fin 4, t i ∈ SP j → i = j := by decide +kernel
  have m : t i ∈ P i := by
    have r : ∀ i : Fin 4, t i ∈ SP i := by decide +kernel
    exact r i
  rw [h] at m
  exact q i j m

/-- `x.grp.zoo.alternating-group-a4.06.solution` -/
theorem sol06 :
    (∀ g : G, g ≠ 1 → ∃! M : Subgroup G, IsCoatom M ∧ g ∈ M) ∧
    (∀ M : Subgroup G, IsCoatom M ↔ M = V ∨ ∃ i, M = P i) ∧
    (∀ x : G, orderOf x = 2 → x ∈ V ∧ ∀ i, x ∉ P i) ∧
    (∀ x : G, orderOf x = 3 → x ∉ V ∧ ∃! H : Subgroup G, (∃ i, H = P i) ∧ x ∈ H) ∧
    (Nat.card V - 1 = 3 ∧ (∀ i, Nat.card (P i) - 1 = 2) ∧ Nat.card G - 1 = 11) ∧
    (Function.Injective P ∧ (∀ i, V ≠ P i) ∧ ∀ i j, i ≠ j → P i ⊓ P j = ⊥) := by
  have u : ∀ g : G, g ≠ 1 → (g ∈ SV ∧ ∀ i, g ∉ SP i) ∨
      (g ∉ SV ∧ ∃ i, g ∈ SP i ∧ ∀ j, g ∈ SP j → SP j = SP i) := by decide +kernel
  have eqP : ∀ i j, SP i = SP j → P i = P j := by
    intro i j h
    ext x
    rw [mem_P, mem_P, h]
  have main : ∀ g : G, g ≠ 1 → ∃! M : Subgroup G, IsCoatom M ∧ g ∈ M := by
    intro g hg
    rcases u g hg with ⟨h1, h2⟩ | ⟨h1, i, h2, h3⟩
    · refine ⟨V, ⟨(max_iff V).mpr (Or.inl rfl), h1⟩, fun M ⟨hM, hgM⟩ => ?_⟩
      rcases (max_iff M).mp hM with h | ⟨j, rfl⟩
      · exact h
      · exact absurd hgM (h2 j)
    · refine ⟨P i, ⟨(max_iff _).mpr (Or.inr ⟨i, rfl⟩), h2⟩, fun M ⟨hM, hgM⟩ => ?_⟩
      rcases (max_iff M).mp hM with rfl | ⟨j, rfl⟩
      · exact absurd hgM h1
      · exact eqP _ _ (h3 j hgM)
  have dist : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ SP i, x ∈ SP j → x = 1 := by decide +kernel
  refine ⟨main, max_iff, ?_, ?_, ⟨by rw [card_V], fun i => by rw [card_P], by rw [cardG]⟩,
    P_injective, fun i e => ?_, fun i j h => ?_⟩
  rotate_left 2
  · have := card_P i
    rw [← e, card_V] at this
    exact absurd this (by decide)
  · rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    exact dist i j h x hx.1 hx.2
  · intro x hx
    have x2 : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
    have x1 : x ≠ 1 := fun e => by rw [e, orderOf_one] at hx; exact absurd hx (by decide)
    have q : ∀ x : G, x ^ 2 = 1 → x ≠ 1 → x ∈ SV ∧ ∀ i, x ∉ SP i := by decide +kernel
    exact q x x2 x1
  · intro x hx
    have x3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
    have x1 : x ≠ 1 := fun e => by rw [e, orderOf_one] at hx; exact absurd hx (by decide)
    have q : ∀ x : G, x ^ 3 = 1 → x ≠ 1 → x ∉ SV := by decide +kernel
    refine ⟨q x x3 x1, ?_⟩
    rcases u x x1 with ⟨h1, -⟩ | ⟨-, i, h2, h3⟩
    · exact absurd h1 (q x x3 x1)
    · refine ⟨P i, ⟨⟨i, rfl⟩, h2⟩, ?_⟩
      rintro H ⟨⟨j, rfl⟩, hj⟩
      exact eqP _ _ (h3 j hj)

/-! ### Exercise 7 -/

lemma o2 {x : G} (h : x ^ 2 = 1) (h' : x ≠ 1) : orderOf x = 2 := orderOf_eq_prime h h'
lemma o3 {x : G} (h : x ^ 3 = 1) (h' : x ≠ 1) : orderOf x = 3 := orderOf_eq_prime h h'

/-- `x.grp.zoo.alternating-group-a4.07.solution` -/
theorem sol07 :
    (orderOf (c3 0 1 2) = 3 ∧ orderOf (c3 0 1 3) = 3 ∧
      Subgroup.closure ({c3 0 1 2, c3 0 1 3} : Set G) = ⊤) ∧
    (orderOf a = 2 ∧ Subgroup.closure ({c3 0 1 2, a} : Set G) = ⊤) ∧
    (∀ x y : G, orderOf x = 2 → orderOf y = 2 →
      Subgroup.closure ({x, y} : Set G) ≤ V ∧ Subgroup.closure ({x, y} : Set G) ≠ ⊤) ∧
    (orderOf (c3 0 2 1) = 3 ∧ Subgroup.closure ({c3 0 1 2, c3 0 2 1} : Set G) = P 3 ∧
      Nat.card (P 3) = 3 ∧ P 3 ≠ ⊤) ∧
    (c3 0 1 2 ∈ P 3 ∧ c3 0 1 3 ∈ P 2 ∧ P 3 ≠ P 2 ∧ ∀ H : Subgroup G, Nat.card H ≠ 6) ∧
    ((∀ x : G, orderOf x = 2 ↔ x = a ∨ x = b ∨ x = c) ∧ a ∈ V ∧ b ∈ V ∧ c ∈ V) := by
  have q : ∀ x : G, x ^ 2 = 1 → x ∈ SV := by decide +kernel
  refine ⟨⟨o3 (by decide +kernel) (by decide +kernel), o3 (by decide +kernel) (by decide +kernel),
      closure_top _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)⟩,
    ⟨o2 (by decide +kernel) (by decide +kernel), closure_top _ _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩, ?_,
    ⟨o3 (by decide +kernel) (by decide +kernel), ?_, card_P 3, ?_⟩,
    ⟨show c3 0 1 2 ∈ SP 3 by decide +kernel, show c3 0 1 3 ∈ SP 2 by decide +kernel,
      fun e => absurd (P_injective e) (by decide), no_six⟩,
    ⟨fun x => ?_, show a ∈ SV by decide +kernel, show b ∈ SV by decide +kernel,
      show c ∈ SV by decide +kernel⟩⟩
  · intro x y hx hy
    have le : Subgroup.closure ({x, y} : Set G) ≤ V := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact q _ (hx ▸ pow_orderOf_eq_one _)
      · exact q _ (hy ▸ pow_orderOf_eq_one _)
    exact ⟨le, fun e => V_ne_top (top_le_iff.mp (e ▸ le))⟩
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · show c3 0 1 2 ∈ SP 3
        decide +kernel
      · show c3 0 2 1 ∈ SP 3
        decide +kernel
    · intro z hz
      have h : ∀ s ∈ SP 3, s = 1 ∨ s = c3 0 1 2 ∨ s = c3 0 2 1 := by decide +kernel
      rcases h z hz with rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
  · intro e
    have := card_P 3
    rw [e, card_top] at this
    exact absurd this (by decide)
  · have r : ∀ x : G, (x ^ 2 = 1 ∧ x ≠ 1) ↔ x = a ∨ x = b ∨ x = c := by decide +kernel
    rw [← r x]
    refine ⟨fun h => ⟨h ▸ pow_orderOf_eq_one x, fun e => ?_⟩, fun h => o2 h.1 h.2⟩
    rw [e, orderOf_one] at h
    exact absurd h (by decide)

/-! ### Exercise 8 -/

lemma D_eq : commutator G = V := by
  have hn : (commutator G).Normal := inferInstance
  have hle : commutator G ≤ V := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    have h : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ SV := by decide +kernel
    exact h x y
  have hne : commutator G ≠ ⊥ := by
    intro h
    have m : ⁅a, t 3⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at m
    exact noncomm m
  rcases (normal_iff _).mp hn with h | h | h
  · exact absurd h hne
  · exact h
  · rw [h] at hle; exact absurd (top_le_iff.mp hle) V_ne_top

lemma quotient_comm_iff {K : Type*} [Group K] (N : Subgroup K) [N.Normal] :
    (∀ x y : K ⧸ N, x * y = y * x) ↔ commutator K ≤ N := by
  have key : ∀ x y : K, (x : K ⧸ N) * y = y * x ↔ ⁅y⁻¹, x⁻¹⁆ ∈ N := by
    intro x y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    simp [commutatorElement_def, mul_assoc]
  rw [commutator_def, Subgroup.commutator_le]
  constructor
  · intro h x _ y _
    simpa using (key y⁻¹ x⁻¹).mp (h _ _)
  · intro h x y
    induction x using QuotientGroup.induction_on
    induction y using QuotientGroup.induction_on
    exact (key _ _).mpr (h _ (Subgroup.mem_top _) _ (Subgroup.mem_top _))

/-- `x.grp.zoo.alternating-group-a4.08.solution` -/
theorem sol08 :
    commutator G = V ∧
    (∃ _ : V.Normal, V.index = 3 ∧ Nat.card (G ⧸ V) = 3 ∧ IsCyclic (G ⧸ V) ∧
      (∀ x y : G ⧸ V, x * y = y * x)) ∧
    (∀ (K : Type*) [Group K] (N : Subgroup K) [N.Normal],
      (∀ x y : K ⧸ N, x * y = y * x) ↔ commutator K ≤ N) ∧
    ((commutator G).Normal ∧ (∀ H : Subgroup G, H.Normal ↔ H = ⊥ ∨ H = V ∨ H = ⊤) ∧
      commutator G ≤ V ∧ (commutator G = ⊥ ∨ commutator G = V)) ∧
    (c3 0 1 2 * a ≠ a * c3 0 1 2 ∧ commutator G ≠ ⊥) ∧
    ((∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧ commutator V = ⊥ ∧
      ¬ ∀ N : Subgroup G, (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → commutator G ≤ N) ∧
    (¬ (∀ x y : G, orderOf x = 3 → orderOf y = 3 → orderOf (x * y * x⁻¹ * y⁻¹) = 3) ∧
      c3 0 1 2 * c3 0 1 3 * (c3 0 1 2)⁻¹ * (c3 0 1 3)⁻¹ ∈ ({a, b, c} : Finset G) ∧
      (c3 0 1 2)⁻¹ * (c3 0 1 3)⁻¹ * c3 0 1 2 * c3 0 1 3 ∈ ({a, b, c} : Finset G) ∧
      (∀ x y : G, orderOf (x * y * x⁻¹ * y⁻¹) ≠ 3)) ∧
    (c3 0 1 2 * a = c3 0 2 3 ∧ a * c3 0 1 2 = c3 1 3 2) := by
  have hV : V.Normal := V_normal
  have idx : V.index = 3 := by
    have h := V.card_mul_index
    rw [card_V, cardG] at h; omega
  have cq : Nat.card (G ⧸ V) = 3 := idx
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cyc : IsCyclic (G ⧸ V) := isCyclic_of_prime_card cq
  have ab : ∀ x y : G ⧸ V, x * y = y * x := by
    let _ := cyc.commGroup
    exact fun x y => mul_comm x y
  have vab : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := by
    have h : ∀ x ∈ SV, ∀ y ∈ SV, x * y = y * x := by decide +kernel
    exact h
  have nb : commutator G ≠ ⊥ := by
    rw [D_eq]
    intro e
    have := card_V
    rw [e, Subgroup.card_bot] at this
    exact absurd this (by decide)
  have nc : ∀ x y : G, orderOf (x * y * x⁻¹ * y⁻¹) ≠ 3 := by
    intro x y h
    have q : ∀ x y : G, (x * y * x⁻¹ * y⁻¹) ^ 2 = 1 := by decide +kernel
    have := orderOf_dvd_of_pow_eq_one (q x y)
    rw [h] at this
    exact absurd this (by decide)
  refine ⟨D_eq, ⟨hV, idx, cq, cyc, ab⟩, fun K _ N _ => quotient_comm_iff N,
    ⟨inferInstance, normal_iff, D_eq.le, Or.inr D_eq⟩, ⟨by decide +kernel, nb⟩,
    ⟨vab, ?_, ?_⟩, ⟨?_, by decide +kernel, by decide +kernel, nc⟩, by decide +kernel, by decide +kernel⟩
  · rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (vab x x.2 y y.2)
  · intro h
    refine nb (le_bot_iff.mp (h ⊥ fun x hx y hy => ?_))
    rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy]
  · intro h
    exact nc _ _ (h (c3 0 1 2) (c3 0 1 3) (o3 (by decide +kernel) (by decide +kernel))
      (o3 (by decide +kernel) (by decide +kernel)))

/-! ### Exercise 9 -/

/-- `x.grp.zoo.alternating-group-a4.09.solution` -/
theorem sol09 :
    Subgroup.closure {x : G | orderOf x = 3} = ⊤ ∧
    Nat.card {x : G | x = 1 ∨ orderOf x = 3} = 9 ∧
    (∀ d : ℕ, d ∣ 12 → 9 ≤ d → d = 12) ∧
    (∀ (C : Type*) [Group C], Nat.card C = 2 → ∀ (f : G →* C) (x : G), f x = 1) := by
  have top : Subgroup.closure {x : G | orderOf x = 3} = ⊤ := by
    have m : ∀ i j k (h : Perm.sign (swap i j * swap j k) = 1),
        (c3 i j k h) ^ 3 = 1 → c3 i j k h ≠ 1 →
        c3 i j k h ∈ Subgroup.closure {x : G | orderOf x = 3} :=
      fun i j k h h1 h2 => Subgroup.subset_closure (o3 h1 h2)
    exact eq_top_of_gen _ (c3 0 1 2) (c3 0 1 3)
      (m _ _ _ _ (by decide +kernel) (by decide +kernel))
      (m _ _ _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨top, ?_, ?_, ?_⟩
  · have : {x : G | x = 1 ∨ orderOf x = 3} = ↑(Finset.univ.filter fun x : G => x ^ 3 = 1) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_prime Nat.prime_three, orderOf_eq_one_iff]
    rw [this]
    refine (Nat.card_eq_finsetCard _).trans ?_
    decide +kernel
  · intro d hd h9
    have le := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> omega
  · intro C _ hC f x
    have : Finite C := Nat.finite_of_card_ne_zero (by omega)
    have h : Subgroup.closure {x : G | orderOf x = 3} ≤ f.ker := by
      rw [Subgroup.closure_le]
      intro y hy
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      have h3 : orderOf (f y) ∣ 3 := by
        have := orderOf_map_dvd f y
        rwa [show orderOf y = 3 from hy] at this
      have h2 : orderOf (f y) ∣ 2 := hC ▸ orderOf_dvd_natCard (f y)
      have h1 : orderOf (f y) ∣ 1 := by
        have := Nat.dvd_gcd h3 h2
        simpa using this
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
    rw [top] at h
    exact h (Subgroup.mem_top x)

/-! ### Exercise 10 -/

section Twelve

variable {K : Type*} [Group K]

lemma sylow_card (hK : Nat.card K = 12) (p k m : ℕ) [Fact p.Prime] (h : 12 = p ^ k * m)
    (hm : ¬ p ∣ m) (P : Sylow p K) : Nat.card P = p ^ k := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have hp : p.Prime := Fact.out
  have m0 : m ≠ 0 := fun e => by simp [e] at h
  rw [P.card_eq_multiplicity, hK, h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0,
    add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

lemma order_twelve (hK : Nat.card K = 12) :
    (∀ P : Sylow 3 K, Nat.card P = 3) ∧ Nat.card (Sylow 3 K) ∣ 4 ∧ Nat.card (Sylow 3 K) % 3 = 1 ∧
    (Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 4) ∧
    (Nat.card (Sylow 3 K) = 4 →
      (∀ P Q : Sylow 3 K, P ≠ Q → (P : Subgroup K) ⊓ Q = ⊥) ∧
      Nat.card {x : K | orderOf x = 3} = 8 ∧
      (∀ Q : Sylow 2 K, Nat.card Q = 4 ∧ (∀ x ∈ Q, orderOf x ≠ 3)) ∧
      Nat.card (Sylow 2 K) = 1 ∧ (∀ Q : Sylow 2 K, (Q : Subgroup K).Normal)) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c3P : ∀ P : Sylow 3 K, Nat.card P = 3 := fun P =>
    sylow_card hK 3 1 4 (by norm_num) (by decide) P
  have c2P : ∀ P : Sylow 2 K, Nat.card P = 4 := fun P =>
    sylow_card hK 2 2 3 (by norm_num) (by decide) P
  have mod : Nat.card (Sylow 3 K) % 3 = 1 := card_sylow_modEq_one 3 K
  have dv : Nat.card (Sylow 3 K) ∣ 4 := by
    obtain ⟨P⟩ : Nonempty (Sylow 3 K) := inferInstance
    have h := P.card_dvd_index
    have h2 := (P : Subgroup K).card_mul_index
    rw [c3P P, hK] at h2
    have : (P : Subgroup K).index = 4 := by omega
    rwa [this] at h
  have n14 : Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 4 := by
    have le := Nat.le_of_dvd (by decide) dv
    interval_cases h : Nat.card (Sylow 3 K) <;> omega
  refine ⟨c3P, dv, mod, n14, fun h4 => ?_⟩
  have disj : ∀ P Q : Sylow 3 K, P ≠ Q → (P : Subgroup K) ⊓ Q = ⊥ := by
    intro P Q hne
    have d : Nat.card ((P : Subgroup K) ⊓ Q : Subgroup K) ∣ 3 :=
      by
        have h := Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup K) ⊓ Q ≤ P)
        rwa [c3P P] at h
    rcases (Nat.dvd_prime Nat.prime_three).mp d with h | h
    · exact Subgroup.card_eq_one.mp h
    · have e1 : (P : Subgroup K) ⊓ Q = P :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h, c3P P])
      have le : (P : Subgroup K) ≤ Q := e1 ▸ inf_le_right
      have e2 : (P : Subgroup K) = Q := Subgroup.eq_of_le_of_card_ge le (by rw [c3P P, c3P Q])
      exact absurd (Sylow.ext e2) hne
  have o3' : ∀ (P : Sylow 3 K) (x : K), x ∈ P → x ≠ 1 → orderOf x = 3 := by
    intro P x hx h1
    have d : orderOf x ∣ 3 := c3P P ▸ Subgroup.orderOf_dvd_natCard (P : Subgroup K) hx
    rcases (Nat.dvd_prime Nat.prime_three).mp d with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) h1
    · exact h
  have eight : Nat.card {x : K | orderOf x = 3} = 8 := by
    classical
    have : Fintype K := Fintype.ofFinite K
    have : Fintype (Sylow 3 K) := Fintype.ofFinite _
    let F : Sylow 3 K → Finset K := fun P => (Finset.univ.filter (· ∈ P)).erase 1
    have hF : ∀ P, (F P).card = 2 := by
      intro P
      have h : (Finset.univ.filter (· ∈ P)).card = 3 := by
        refine Eq.trans ?_ (c3P P)
        rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype]
        intro x
        simp
        exact Iff.rfl
      simp only [F]
      rw [Finset.card_erase_of_mem (by simp), h]
    have hU : Finset.univ.biUnion F = Finset.univ.filter (fun x : K => orderOf x = 3) := by
      ext x
      simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_filter]
      constructor
      · rintro ⟨P, h1, hx⟩
        exact o3' P x hx h1
      · intro hx
        have pg : IsPGroup 3 (Subgroup.zpowers x) :=
          IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
        obtain ⟨P, hP⟩ := pg.exists_le_sylow
        refine ⟨P, fun e => ?_, hP (Subgroup.mem_zpowers x)⟩
        rw [e, orderOf_one] at hx
        exact absurd hx (by decide)
    have hD : ∀ P ∈ (Finset.univ : Finset (Sylow 3 K)), ∀ Q ∈ Finset.univ, P ≠ Q →
        Disjoint (F P) (F Q) := by
      intro P _ Q _ hne
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [F, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have : x ∈ (P : Subgroup K) ⊓ Q := ⟨hx.2, hy.2⟩
      rw [disj P Q hne, Subgroup.mem_bot] at this
      exact hx.1 this
    have : Nat.card {x : K | orderOf x = 3} = (Finset.univ.biUnion F).card := by
      rw [hU, Nat.card_eq_fintype_card, Fintype.card_of_subtype]
      intro x
      simp
    rw [this, Finset.card_biUnion hD, Finset.sum_congr rfl (fun P _ => hF P), Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, h4]
    rfl
  have no3 : ∀ Q : Sylow 2 K, ∀ x ∈ Q, orderOf x ≠ 3 := by
    intro Q x hx h
    have d : orderOf x ∣ 4 := c2P Q ▸ Subgroup.orderOf_dvd_natCard (Q : Subgroup K) hx
    rw [h] at d
    exact absurd d (by decide)
  have sub : ∀ Q : Sylow 2 K, ((Q : Subgroup K) : Set K) = {x : K | orderOf x = 3}ᶜ := by
    intro Q
    apply Set.eq_of_subset_of_ncard_le
    · exact fun x hx => no3 Q x hx
    · have h1 := Set.ncard_add_ncard_compl {x : K | orderOf x = 3}
      rw [hK, ← Nat.card_coe_set_eq, eight] at h1
      have h2 : ((Q : Subgroup K) : Set K).ncard = 4 := (Nat.card_coe_set_eq _).symm.trans (c2P Q)
      omega
    · exact Set.toFinite _
  have uniq : ∀ Q R : Sylow 2 K, Q = R := fun Q R =>
    Sylow.ext (SetLike.coe_injective ((sub Q).trans (sub R).symm))
  obtain ⟨Q₀⟩ : Nonempty (Sylow 2 K) := inferInstance
  have one : Nat.card (Sylow 2 K) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨uniq⟩, ⟨Q₀⟩⟩
  refine ⟨disj, eight, fun Q => ⟨c2P Q, no3 Q⟩, one, fun Q => ?_⟩
  have : Subsingleton (Sylow 2 K) := ⟨uniq⟩
  exact Sylow.normal_of_subsingleton Q

end Twelve

/-- `x.grp.zoo.alternating-group-a4.10.solution` -/
theorem sol10 :
    (4 % 3 = 1 ∧ (3 + 1) % 3 = 1) ∧
    (¬ ∀ (K : Type) [Group K], Nat.card K = 12 → ∃ N : Subgroup K, N.Normal ∧ Nat.card N = 3) ∧
    (Nat.card G = 12 ∧ (∀ i, Nat.card (P i) = 3 ∧ ¬ (P i).Normal) ∧ Function.Injective P ∧
      (∀ H : Subgroup G, Nat.card H = 3 ↔ ∃ i, H = P i)) ∧
    (∀ (K : Type*) [Group K], Nat.card K = 12 →
      (∀ Q : Sylow 3 K, Nat.card Q = 3) ∧ Nat.card (Sylow 3 K) ∣ 4 ∧
      Nat.card (Sylow 3 K) % 3 = 1 ∧ (Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 4) ∧
      (Nat.card (Sylow 3 K) = 4 →
        (∀ P Q : Sylow 3 K, P ≠ Q → (P : Subgroup K) ⊓ Q = ⊥) ∧
        Nat.card {x : K | orderOf x = 3} = 8 ∧
        (∀ Q : Sylow 2 K, Nat.card Q = 4 ∧ (∀ x ∈ Q, orderOf x ≠ 3)) ∧
        Nat.card (Sylow 2 K) = 1 ∧ (∀ Q : Sylow 2 K, (Q : Subgroup K).Normal))) ∧
    (∀ (K : Type*) [Group K], Nat.card K = 12 →
      (∃ N : Subgroup K, N.Normal ∧ Nat.card N = 3) ∨ (∃ N : Subgroup K, N.Normal ∧ Nat.card N = 4)) ∧
    (V.Normal ∧ Nat.card V = 4 ∧ ∀ Q : Sylow 2 G, (Q : Subgroup G) = V) := by
  have three : ∀ H : Subgroup G, Nat.card H = 3 ↔ ∃ i, H = P i := by
    intro H
    constructor
    · intro h
      rcases classify H with rfl | rfl | rfl | rfl | hi | rfl | rfl
      · simp at h
      · rw [card_Aa] at h; omega
      · rw [card_Ab] at h; omega
      · rw [card_Ac] at h; omega
      · exact hi
      · rw [card_V] at h; omega
      · rw [card_top] at h; omega
    · rintro ⟨i, rfl⟩; exact card_P i
  refine ⟨by decide, ?_, ⟨cardG, fun i => ⟨card_P i, P_not i⟩, P_injective, three⟩,
    fun K _ hK => order_twelve hK, ?_, V_normal, card_V, ?_⟩
  · intro h
    obtain ⟨N, hN, c⟩ := h G cardG
    obtain ⟨i, rfl⟩ := (three N).mp c
    exact P_not i hN
  · intro K _ hK
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨c3P, -, -, n14, h4⟩ := order_twelve hK
    rcases n14 with h | h
    · left
      have : Subsingleton (Sylow 3 K) := (Nat.card_eq_one_iff_unique.mp h).1
      obtain ⟨Q⟩ : Nonempty (Sylow 3 K) := inferInstance
      exact ⟨Q, Sylow.normal_of_subsingleton Q, c3P Q⟩
    · right
      obtain ⟨-, -, c4, -, hn⟩ := h4 h
      obtain ⟨Q⟩ : Nonempty (Sylow 2 K) := inferInstance
      exact ⟨Q, hn Q, (c4 Q).1⟩
  · intro Q
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have c : Nat.card Q = 4 := sylow_card cardG 2 2 3 (by norm_num) (by decide) Q
    rcases classify (Q : Subgroup G) with h | h | h | h | ⟨i, h⟩ | h | h
    · change Nat.card (Q : Subgroup G) = 4 at c; rw [h] at c; simp at c
    · change Nat.card (Q : Subgroup G) = 4 at c; rw [h, card_Aa] at c; omega
    · change Nat.card (Q : Subgroup G) = 4 at c; rw [h, card_Ab] at c; omega
    · change Nat.card (Q : Subgroup G) = 4 at c; rw [h, card_Ac] at c; omega
    · change Nat.card (Q : Subgroup G) = 4 at c; rw [h, card_P] at c; omega
    · exact h
    · change Nat.card (Q : Subgroup G) = 4 at c; rw [h, card_top] at c; omega

/-! ### Exercise 11 -/

open Pointwise in
lemma conjugates_eq_index {K : Type*} [Group K] (H : Subgroup K) :
    (Set.range fun g : K => H.map (MulAut.conj g).toMonoidHom).ncard =
      (Subgroup.normalizer (H : Set K)).index := by
  let _ : MulAction K (Subgroup K) := MulAction.compHom _ (MulAut.conj : K →* MulAut K)
  have e : MulAction.stabilizer K H = Subgroup.normalizer (H : Set K) := by
    ext g
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_normalizer_iff]
    change H.map (MulAut.conj g).toMonoidHom = H ↔ _
    have m : ∀ h, g * h * g⁻¹ ∈ H.map (MulAut.conj g).toMonoidHom ↔ h ∈ H := fun h =>
      Subgroup.mem_map_iff_mem (MulAut.conj g).injective
    constructor
    · intro eq h
      rw [← m h, eq]
    · intro hn
      ext x
      obtain ⟨h, rfl⟩ : ∃ h, x = g * h * g⁻¹ := ⟨g⁻¹ * x * g, by simp [mul_assoc]⟩
      rw [m h]
      exact hn h
  rw [← e, MulAction.index_stabilizer]
  rfl

lemma normalizer_eq (H N : Subgroup G) (S T : Finset G) (hS : ∀ x, x ∈ H ↔ x ∈ S)
    (hT : ∀ x, x ∈ N ↔ x ∈ T) (h : ∀ g : G, (∀ x, x ∈ S ↔ g * x * g⁻¹ ∈ S) ↔ g ∈ T) :
    Subgroup.normalizer (H : Set G) = N := by
  ext g
  rw [Subgroup.mem_normalizer_iff, hT, ← h g]
  simp only [hS]

lemma conj_eq (H K : Subgroup G) (S T : Finset G) (hS : ∀ x, x ∈ H ↔ x ∈ S)
    (hT : ∀ x, x ∈ K ↔ x ∈ T) (g : G) (h : ∀ x : G, g⁻¹ * x * g ∈ S ↔ x ∈ T) :
    H.map (MulAut.conj g).toMonoidHom = K := by
  ext y
  rw [hT, ← h y, ← hS]
  have : y = (MulAut.conj g).toMonoidHom (g⁻¹ * y * g) := by
    simp [mul_assoc]
  conv_lhs => rw [this]
  exact Subgroup.mem_map_iff_mem (MulAut.conj g).injective

/-- `x.grp.zoo.alternating-group-a4.11.solution` -/
theorem sol11 :
    (∀ H : Subgroup G, H = ⊥ ∨ H = Aa ∨ H = Ab ∨ H = Ac ∨ (∃ i, H = P i) ∨ H = V ∨ H = ⊤) ∧
    (Subgroup.normalizer ((⊥ : Subgroup G) : Set G) = ⊤ ∧
      Subgroup.normalizer (Aa : Set G) = V ∧ Subgroup.normalizer (Ab : Set G) = V ∧
      Subgroup.normalizer (Ac : Set G) = V ∧ (∀ i, Subgroup.normalizer (P i : Set G) = P i) ∧
      Subgroup.normalizer (V : Set G) = ⊤ ∧ Subgroup.normalizer ((⊤ : Subgroup G) : Set G) = ⊤) ∧
    (∀ (K : Type*) [Group K] (H : Subgroup K),
      (Set.range fun g : K => H.map (MulAut.conj g).toMonoidHom).ncard =
        (Subgroup.normalizer (H : Set K)).index) ∧
    (let n := fun H : Subgroup G => (Set.range fun g : G => H.map (MulAut.conj g).toMonoidHom).ncard;
      n ⊥ = 1 ∧ n Aa = 3 ∧ n Ab = 3 ∧ n Ac = 3 ∧ (∀ i, n (P i) = 4) ∧ n V = 1 ∧ n ⊤ = 1) ∧
    (∀ H : Subgroup G, ∃! K : Subgroup G, K ∈ ({⊥, Aa, P 3, V, ⊤} : Set (Subgroup G)) ∧
      ∃ g : G, K.map (MulAut.conj g).toMonoidHom = H) ∧
    ({⊥, Aa, P 3, V, ⊤} : Set (Subgroup G)).ncard = 5 ∧
    (Aa.map (MulAut.conj (t 3)).toMonoidHom = Ac ∧ Ac.map (MulAut.conj (t 3)).toMonoidHom = Ab ∧
      (∀ (g : G) (i : Fin 4), (P i).map (MulAut.conj g).toMonoidHom = P (g.1 i)) ∧
      (∀ i j : Fin 4, ∃ g : G, g.1 i = j)) := by
  have nb : Subgroup.normalizer ((⊥ : Subgroup G) : Set G) = ⊤ := Subgroup.normalizer_eq_top ⊥
  have nt : Subgroup.normalizer ((⊤ : Subgroup G) : Set G) = ⊤ := Subgroup.normalizer_eq_top ⊤
  have nV : Subgroup.normalizer (V : Set G) = ⊤ := by
    have := V_normal
    exact Subgroup.normalizer_eq_top V
  have na : Subgroup.normalizer (Aa : Set G) = V :=
    normalizer_eq _ _ SA SV mem_Aa mem_V (by decide +kernel)
  have nbb : Subgroup.normalizer (Ab : Set G) = V :=
    normalizer_eq _ _ SB SV mem_Ab mem_V (by decide +kernel)
  have ncc : Subgroup.normalizer (Ac : Set G) = V :=
    normalizer_eq _ _ SC SV mem_Ac mem_V (by decide +kernel)
  have nP : ∀ i, Subgroup.normalizer (P i : Set G) = P i := fun i =>
    normalizer_eq _ _ (SP i) (SP i) (mem_P i) (mem_P i) (by revert i; decide +kernel)
  have it : (⊤ : Subgroup G).index = 1 := Subgroup.index_top
  have iV : V.index = 3 := by
    have h := V.card_mul_index
    rw [card_V, cardG] at h; omega
  have iP : ∀ i, (P i).index = 4 := by
    intro i
    have h := (P i).card_mul_index
    rw [card_P, cardG] at h; omega
  have cj : ∀ (H : Subgroup G) (g : G), Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H :=
    fun H g => Subgroup.card_map_of_injective (MulAut.conj g).injective
  have reps : ∀ K ∈ ({⊥, Aa, P 3, V, ⊤} : Set (Subgroup G)),
      ∀ L ∈ ({⊥, Aa, P 3, V, ⊤} : Set (Subgroup G)), Nat.card K = Nat.card L → K = L := by
    intro K hK L hL h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hK hL
    rcases hK with rfl | rfl | rfl | rfl | rfl <;> rcases hL with rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (simp only [Subgroup.card_bot, card_Aa, card_P, card_V, card_top] at h; omega)
  have ex : ∀ H : Subgroup G, ∃ K ∈ ({⊥, Aa, P 3, V, ⊤} : Set (Subgroup G)),
      ∃ g : G, K.map (MulAut.conj g).toMonoidHom = H := by
    have self : ∀ H : Subgroup G, H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
      intro H
      ext x
      simp
    have qb : ∃ g : G, ∀ x : G, g⁻¹ * x * g ∈ SA ↔ x ∈ SB := by decide +kernel
    have qc : ∃ g : G, ∀ x : G, g⁻¹ * x * g ∈ SA ↔ x ∈ SC := by decide +kernel
    have qp : ∀ i : Fin 4, ∃ g : G, ∀ x : G, g⁻¹ * x * g ∈ SP 3 ↔ x ∈ SP i := by decide +kernel
    intro H
    rcases classify H with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl
    · exact ⟨⊥, by simp, 1, self _⟩
    · exact ⟨Aa, by simp, 1, self _⟩
    · obtain ⟨g, hg⟩ := qb
      exact ⟨Aa, by simp, g, conj_eq _ _ SA SB mem_Aa mem_Ab g hg⟩
    · obtain ⟨g, hg⟩ := qc
      exact ⟨Aa, by simp, g, conj_eq _ _ SA SC mem_Aa mem_Ac g hg⟩
    · obtain ⟨g, hg⟩ := qp i
      exact ⟨P 3, by simp, g, conj_eq _ _ (SP 3) (SP i) (mem_P 3) (mem_P i) g hg⟩
    · exact ⟨V, by simp, 1, self _⟩
    · exact ⟨⊤, by simp, 1, self _⟩
  have q1 : ∀ x : G, (t 3)⁻¹ * x * t 3 ∈ SA ↔ x ∈ SC := by decide +kernel
  have q2 : ∀ x : G, (t 3)⁻¹ * x * t 3 ∈ SC ↔ x ∈ SB := by decide +kernel
  have q3 : ∀ (g : G) (i : Fin 4) (x : G), g⁻¹ * x * g ∈ SP i ↔ x ∈ SP (g.1 i) := by
    decide +kernel
  have q4 : ∀ i j : Fin 4, ∃ g : G, g.1 i = j := by decide +kernel
  refine ⟨classify, ⟨nb, na, nbb, ncc, nP, nV, nt⟩, fun K _ H => conjugates_eq_index H, ?_, ?_, ?_,
    conj_eq _ _ SA SC mem_Aa mem_Ac _ q1, conj_eq _ _ SC SB mem_Ac mem_Ab _ q2,
    fun g i => conj_eq _ _ (SP i) (SP (g.1 i)) (mem_P i) (mem_P _) g (q3 g i), q4⟩
  · simp only [conjugates_eq_index]
    rw [nb, na, nbb, ncc, nV, nt]
    exact ⟨it, iV, iV, iV, fun i => by rw [nP]; exact iP i, it, it⟩
  · intro H
    obtain ⟨K, hK, g, hg⟩ := ex H
    refine ⟨K, ⟨hK, g, hg⟩, ?_⟩
    rintro L ⟨hL, g', hg'⟩
    exact reps L hL K hK (by rw [← cj L g', hg', ← hg, cj])
  · have im : (fun H : Subgroup G => Nat.card H) '' {⊥, Aa, P 3, V, ⊤} = {1, 2, 3, 4, 12} := by
      simp only [Set.image_insert_eq, Set.image_singleton, Subgroup.card_bot, card_Aa, card_P,
        card_V, card_top]
    rw [← Set.InjOn.ncard_image (f := fun H : Subgroup G => Nat.card H)
      (s := {⊥, Aa, P 3, V, ⊤}) (fun K hK L hL h => reps K hK L hL h), im]
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]

end Arche.Lessons.Sol.L8.B10
