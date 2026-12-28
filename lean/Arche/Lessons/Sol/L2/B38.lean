import Mathlib
import Arche.Lessons.GroupProofs.Order.MaximalSubgroups
import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer

/-!
# Worked solutions of the exercises on Zorn's lemma, 3 to 10

As in the library, a chain is a nonempty totally ordered set.
-/

namespace Arche.Lessons.Sol.L2.B38

open Subgroup

universe u

/-- `M` is maximal with respect to avoiding `x`. -/
def AvoidMax {G : Type*} [Group G] (x : G) (M : Subgroup G) : Prop :=
  x ∉ M ∧ ∀ N : Subgroup G, M < N → x ∈ N

/-- The additive form of `AvoidMax`. -/
def AddAvoidMax {G : Type*} [AddGroup G] (x : G) (M : AddSubgroup G) : Prop :=
  x ∉ M ∧ ∀ N : AddSubgroup G, M < N → x ∈ N

/-! ## Subgroups of the integers -/

lemma int_sub (H : AddSubgroup ℤ) : ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) := by
  obtain ⟨a, ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.1 inferInstance
  refine ⟨a.natAbs, ?_⟩
  rw [Int.zmultiples_natAbs]
  exact ha.symm

lemma int_le (m n : ℤ) :
    AddSubgroup.zmultiples m ≤ AddSubgroup.zmultiples n ↔ n ∣ m := by
  rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]

lemma two_mul_lt (n : ℕ) (hn : n ≠ 0) :
    AddSubgroup.zmultiples ((2 * n : ℕ) : ℤ) < AddSubgroup.zmultiples (n : ℤ) ∧
      AddSubgroup.zmultiples ((2 * n : ℕ) : ℤ) ≠ ⊥ := by
  refine ⟨lt_of_le_not_ge ((int_le _ _).2 (by exact_mod_cast dvd_mul_left n 2)) ?_, ?_⟩
  · rw [int_le]
    intro h
    have h' : 2 * n ∣ n := by exact_mod_cast h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h'
    omega
  · rw [Ne, AddSubgroup.zmultiples_eq_bot]
    exact_mod_cast (by omega : 2 * n ≠ 0)

lemma no_min_int (H : AddSubgroup ℤ) (hH : H ≠ ⊥) : ∃ K : AddSubgroup ℤ, K ≠ ⊥ ∧ K < H := by
  obtain ⟨n, rfl⟩ := int_sub H
  have hn : n ≠ 0 := by
    rintro rfl
    exact hH (by simp)
  exact ⟨_, (two_mul_lt n hn).2, (two_mul_lt n hn).1⟩

/-! ## Exercise 3 -/

/-- `x.grp.order.zorn.03.solution`. -/
theorem zorn03 :
    -- the chain `2^k ℤ` of nontrivial subgroups has trivial intersection
    (IsChain (· ≤ ·) (Set.range fun k : ℕ => AddSubgroup.zmultiples ((2 : ℤ) ^ k)) ∧
      (∀ k : ℕ, AddSubgroup.zmultiples ((2 : ℤ) ^ k) ≠ ⊥) ∧
      (⨅ k : ℕ, AddSubgroup.zmultiples ((2 : ℤ) ^ k)) = ⊥) ∧
    -- every nontrivial `nℤ` strictly contains `2nℤ`, and there is no minimal nontrivial subgroup
    (∀ n : ℕ, n ≠ 0 →
      AddSubgroup.zmultiples ((2 * n : ℕ) : ℤ) < AddSubgroup.zmultiples (n : ℤ)) ∧
    (¬ ∃ H : AddSubgroup ℤ, H ≠ ⊥ ∧ ∀ K : AddSubgroup ℤ, K ≠ ⊥ → K ≤ H → K = H) ∧
    (¬ ∀ (G : Type) [Group G] [Nontrivial G],
      ∃ H : Subgroup G, H ≠ ⊥ ∧ ∀ K : Subgroup G, K ≠ ⊥ → K ≤ H → K = H) ∧
    -- steps 6 and 7: if step 5 holds, the claim follows
    (∀ (G : Type u) [Group G] [Nontrivial G],
      (∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C → (∀ H ∈ C, H ≠ ⊥) →
        sInf C ≠ ⊥) →
      ∃ H : Subgroup G, H ≠ ⊥ ∧ ∀ K : Subgroup G, K ≠ ⊥ → K ≤ H → K = H) ∧
    -- the claim holds when there is a non-identity element of finite order
    (∀ (G : Type u) [Group G] (g : G), IsOfFinOrder g → g ≠ 1 → ∀ q : ℕ, q.Prime → q ∣ orderOf g →
      Nat.card (zpowers (g ^ (orderOf g / q))) = q ∧
      zpowers (g ^ (orderOf g / q)) ≠ ⊥ ∧
      ∀ K : Subgroup G, K ≠ ⊥ → K ≤ zpowers (g ^ (orderOf g / q)) →
        K = zpowers (g ^ (orderOf g / q))) := by
  have nomin : ¬ ∃ H : AddSubgroup ℤ, H ≠ ⊥ ∧ ∀ K : AddSubgroup ℤ, K ≠ ⊥ → K ≤ H → K = H := by
    rintro ⟨H, hH, hmin⟩
    obtain ⟨K, hK, hlt⟩ := no_min_int H hH
    exact hlt.ne (hmin K hK hlt.le)
  refine ⟨⟨?_, ?_, ?_⟩, fun n hn => (two_mul_lt n hn).1, nomin, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ _
    rcases le_total k l with h | h
    · exact Or.inr ((int_le _ _).2 (pow_dvd_pow 2 h))
    · exact Or.inl ((int_le _ _).2 (pow_dvd_pow 2 h))
  · intro k
    rw [Ne, AddSubgroup.zmultiples_eq_bot]
    positivity
  · rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_bot]
    by_contra h0
    have h := AddSubgroup.mem_iInf.1 hx x.natAbs
    rw [Int.mem_zmultiples_iff] at h
    have h' : 2 ^ x.natAbs ∣ x.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 h
      simpa [Int.natAbs_pow] using this
    have h1 := Nat.le_of_dvd (by omega) h'
    exact absurd h1 (not_le.2 Nat.lt_two_pow_self)
  · intro h
    obtain ⟨H, hH, hmin⟩ := h (Multiplicative ℤ)
    refine nomin ⟨Subgroup.toAddSubgroup' H, ?_, fun K hK hle => ?_⟩
    · intro e
      refine hH (eq_bot_iff.2 fun x hx => ?_)
      have : Multiplicative.toAdd x ∈ Subgroup.toAddSubgroup' H := hx
      rw [e, AddSubgroup.mem_bot] at this
      exact Subgroup.mem_bot.2 (Multiplicative.toAdd.injective this)
    · have h1 := hmin (AddSubgroup.toSubgroup K) (fun e => hK (eq_bot_iff.2 fun x hx => by
        have : Multiplicative.ofAdd x ∈ AddSubgroup.toSubgroup K := hx
        rw [e, Subgroup.mem_bot] at this
        exact AddSubgroup.mem_bot.2 (Multiplicative.ofAdd.injective this))) (fun x hx => hle hx)
      rw [← h1]
      rfl
  · intro G _ _ hchain
    obtain ⟨m, hm⟩ := zorn_le₀ (α := (Subgroup G)ᵒᵈ) {H | OrderDual.ofDual H ≠ ⊥} (by
      intro C hC hc
      rcases C.eq_empty_or_nonempty with rfl | hne
      · refine ⟨OrderDual.toDual (⊤ : Subgroup G), ?_, by simp⟩
        exact (top_ne_bot : (⊤ : Subgroup G) ≠ ⊥)
      · let D : Set (Subgroup G) := OrderDual.toDual ⁻¹' C
        have hD : D.Nonempty := by
          obtain ⟨c, hc'⟩ := hne
          exact ⟨OrderDual.ofDual c, hc'⟩
        refine ⟨OrderDual.toDual (sInf D), hchain D hD ?_ fun H hH => hC hH, fun c hc' => ?_⟩
        · intro a ha b hb hab
          exact (hc ha hb hab).symm
        · exact (sInf_le (show OrderDual.ofDual c ∈ D from hc') : sInf D ≤ OrderDual.ofDual c))
    refine ⟨OrderDual.ofDual m, hm.prop, fun K hK hle => ?_⟩
    exact le_antisymm hle (hm.le_of_ge (y := OrderDual.toDual K) hK hle)
  · intro G _ g hg hg1 q hq hdvd
    have hn : orderOf g ≠ 0 := (orderOf_pos_iff.2 hg).ne'
    have hdiv : orderOf g / q ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hq.pos).ne'
    have hord : orderOf (g ^ (orderOf g / q)) = q := by
      rw [orderOf_pow_of_dvd hdiv (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd hn]
    have hcard : Nat.card (zpowers (g ^ (orderOf g / q))) = q := by
      rw [Nat.card_zpowers, hord]
    refine ⟨hcard, ?_, fun K hK hle => ?_⟩
    · intro e
      rw [zpowers_eq_bot] at e
      rw [e, orderOf_one] at hord
      exact hq.one_lt.ne hord
    · have : Finite (zpowers (g ^ (orderOf g / q))) :=
        Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq.ne_zero)
      have h1 := Subgroup.card_dvd_of_le hle
      rw [hcard] at h1
      rcases hq.eq_one_or_self_of_dvd _ h1 with h | h
      · exact absurd (Subgroup.card_eq_one.1 h) hK
      · exact Subgroup.eq_of_le_of_card_ge hle (by rw [h, hcard])

/-! ## Exercise 4 -/

def Abelian {G : Type*} [Group G] (H : Subgroup G) : Prop := ∀ a ∈ H, ∀ b ∈ H, a * b = b * a

def MaxAbelian {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  Abelian M ∧ ∀ B : Subgroup G, Abelian B → M ≤ B → B = M

lemma abelian_sSup {G : Type*} [Group G] {C : Set (Subgroup G)} (hne : C.Nonempty)
    (hc : IsChain (· ≤ ·) C) (h : ∀ H ∈ C, Abelian H) : Abelian (sSup C) := by
  intro a ha b hb
  obtain ⟨H, hH, haH⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).1 ha
  obtain ⟨K, hK, hbK⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).1 hb
  rcases hc.total hH hK with hle | hle
  · exact h K hK a (hle haH) b hbK
  · exact h H hH a haH b (hle hbK)

lemma exists_maxAbelian {G : Type*} [Group G] (A : Subgroup G) (hA : Abelian A) :
    ∃ M : Subgroup G, A ≤ M ∧ MaxAbelian M := by
  obtain ⟨M, hAM, hM⟩ := zorn_le_nonempty₀ {H : Subgroup G | A ≤ H ∧ Abelian H} (by
    intro C hC hc H0 hH0
    exact ⟨sSup C, ⟨(hC hH0).1.trans (le_sSup hH0),
      abelian_sSup ⟨H0, hH0⟩ hc fun H hH => (hC hH).2⟩, fun H hH => le_sSup hH⟩) A ⟨le_rfl, hA⟩
  exact ⟨M, hAM, hM.prop.2, fun B hB hMB =>
    le_antisymm (hM.le_of_ge ⟨hAM.trans hMB, hB⟩ hMB) hMB⟩

/-! ## The subgroups of `S₃` -/

abbrev S3 := Equiv.Perm (Fin 3)

def s12 : S3 := Equiv.swap 0 1
def s13 : S3 := Equiv.swap 0 2
def s23 : S3 := Equiv.swap 1 2
/-- The 3-cycle `(1 2 3)`. -/
def c3 : S3 := s12 * s23

def T : Fin 6 → Finset S3 :=
  ![{1}, {1, s12}, {1, s13}, {1, s23}, {1, c3, c3 * c3}, Finset.univ]

def sub : Fin 6 → Subgroup S3 :=
  ![⊥, zpowers s12, zpowers s13, zpowers s23, zpowers c3, ⊤]

lemma mem_zp6 (g y : S3) : y ∈ zpowers g ↔ ∃ n : Fin 6, g ^ (n : ℕ) = y := by
  have h6 : g ^ 6 = 1 := by
    revert g
    decide
  rw [← (isOfFinOrder_iff_pow_eq_one.2 ⟨6, by norm_num, h6⟩).mem_powers_iff_mem_zpowers,
    Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n % 6, Nat.mod_lt _ (by norm_num)⟩, (pow_eq_pow_mod n h6).symm⟩
  · rintro ⟨n, h⟩
    exact ⟨n, h⟩

lemma mem_sub (i : Fin 6) (y : S3) : y ∈ sub i ↔ y ∈ T i := by
  fin_cases i
  · change y ∈ (⊥ : Subgroup S3) ↔ y ∈ ({1} : Finset S3)
    simp
  · change y ∈ zpowers s12 ↔ y ∈ ({1, s12} : Finset S3)
    rw [mem_zp6]; revert y; decide
  · change y ∈ zpowers s13 ↔ y ∈ ({1, s13} : Finset S3)
    rw [mem_zp6]; revert y; decide
  · change y ∈ zpowers s23 ↔ y ∈ ({1, s23} : Finset S3)
    rw [mem_zp6]; revert y; decide
  · change y ∈ zpowers c3 ↔ y ∈ ({1, c3, c3 * c3} : Finset S3)
    rw [mem_zp6]; revert y; decide
  · change y ∈ (⊤ : Subgroup S3) ↔ y ∈ (Finset.univ : Finset S3)
    simp

lemma closed_S3 : ∀ S : Finset S3, (1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → ∃ i, S = T i := by
  decide +kernel

lemma all_S3 (H : Subgroup S3) : ∃ i, H = sub i := by
  classical
  obtain ⟨i, hi⟩ := closed_S3 (Finset.univ.filter (· ∈ H))
    ⟨by simp [H.one_mem], fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact H.mul_mem ha hb⟩
  refine ⟨i, Subgroup.ext fun y => ?_⟩
  rw [mem_sub, ← hi]
  simp

lemma sub_le (i j : Fin 6) : sub i ≤ sub j ↔ T i ⊆ T j :=
  ⟨fun h y hy => (mem_sub j y).1 (h ((mem_sub i y).2 hy)),
    fun h y hy => (mem_sub j y).2 (h ((mem_sub i y).1 hy))⟩

lemma sub_lt (i j : Fin 6) : sub i < sub j ↔ T i ⊂ T j := by
  rw [lt_iff_le_not_ge, sub_le, sub_le]
  rfl

lemma sub_eq (i j : Fin 6) : sub i = sub j ↔ T i = T j := by
  rw [le_antisymm_iff, sub_le, sub_le]
  exact Finset.Subset.antisymm_iff.symm

lemma sub_abelian (i : Fin 6) : Abelian (sub i) ↔ ∀ a ∈ T i, ∀ b ∈ T i, a * b = b * a := by
  simp only [Abelian, mem_sub]

set_option synthInstance.maxSize 2000 in
lemma maxAbelian_S3 (M : Subgroup S3) :
    MaxAbelian M ↔ M = zpowers c3 ∨ M = zpowers s12 ∨ M = zpowers s13 ∨ M = zpowers s23 := by
  have key : ∀ i : Fin 6,
      ((∀ a ∈ T i, ∀ b ∈ T i, a * b = b * a) ∧
        ∀ j, (∀ a ∈ T j, ∀ b ∈ T j, a * b = b * a) → T i ⊆ T j → T j = T i) ↔
      T i = T 4 ∨ T i = T 1 ∨ T i = T 2 ∨ T i = T 3 := by decide +kernel
  obtain ⟨i, rfl⟩ := all_S3 M
  change _ ↔ sub i = sub 4 ∨ sub i = sub 1 ∨ sub i = sub 2 ∨ sub i = sub 3
  simp only [sub_eq]
  rw [← key i, MaxAbelian, sub_abelian]
  refine and_congr_right fun _ => ⟨fun h j hj hle => ?_, fun h B hB hle => ?_⟩
  · exact (sub_eq _ _).1 (h (sub j) ((sub_abelian j).2 hj) ((sub_le _ _).2 hle))
  · obtain ⟨j, rfl⟩ := all_S3 B
    exact (sub_eq _ _).2 (h j ((sub_abelian j).1 hB) ((sub_le _ _).1 hle))

/-- The lines `A, …, H` are numbered `0, …, 7`; `pos l` is the place of line `l`. The inequalities
say which lines each line refers to. -/
def ValidOrder (pos : Fin 8 → Fin 8) : Prop :=
  Function.Injective pos ∧
    pos 2 < pos 0 ∧ pos 2 < pos 3 ∧ pos 0 < pos 4 ∧ pos 4 < pos 5 ∧
    pos 5 < pos 1 ∧ pos 3 < pos 1 ∧ pos 1 < pos 6 ∧ pos 6 < pos 7

/-- `x.grp.order.zorn.04.solution`. -/
theorem zorn04 :
    (∀ pos : Fin 8 → Fin 8, ValidOrder pos ↔
      pos = ![2, 5, 0, 1, 3, 4, 6, 7] ∨ pos = ![1, 5, 0, 2, 3, 4, 6, 7] ∨
      pos = ![1, 5, 0, 3, 2, 4, 6, 7] ∨ pos = ![1, 5, 0, 4, 2, 3, 6, 7]) ∧
    (∀ (G : Type u) [Group G] (A : Subgroup G), Abelian A →
      ∃ M : Subgroup G, A ≤ M ∧ MaxAbelian M) ∧
    (∀ (G : Type u) [CommGroup G] (A : Subgroup G), A ≤ ⊤ ∧ Abelian (⊤ : Subgroup G)) ∧
    -- line Y is false
    (MaxAbelian (zpowers c3) ∧ MaxAbelian (zpowers s12) ∧ MaxAbelian (zpowers s13) ∧
      MaxAbelian (zpowers s23) ∧
      (∀ M : Subgroup S3, MaxAbelian M →
        M = zpowers c3 ∨ M = zpowers s12 ∨ M = zpowers s13 ∨ M = zpowers s23) ∧
      ¬ ∃ M : Subgroup S3, MaxAbelian M ∧ ∀ B : Subgroup S3, Abelian B → ⊥ ≤ B → B ≤ M) := by
  refine ⟨fun pos => ⟨?_, ?_⟩, fun G _ A hA => exists_maxAbelian A hA,
    fun G _ A => ⟨le_top, fun a _ b _ => mul_comm a b⟩, ?_⟩
  · rintro ⟨inj, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have d0 : (pos 3).val ≠ (pos 0).val := fun e => by
      have := inj (Fin.ext e); exact absurd this (by decide)
    have d4 : (pos 3).val ≠ (pos 4).val := fun e => by
      have := inj (Fin.ext e); exact absurd this (by decide)
    have d5 : (pos 3).val ≠ (pos 5).val := fun e => by
      have := inj (Fin.ext e); exact absurd this (by decide)
    rw [Fin.lt_def] at h1 h2 h3 h4 h5 h6 h7 h8
    have b7 := (pos 7).isLt
    have hC : (pos 2).val = 0 := by omega
    have hG : (pos 6).val = 6 := by omega
    have hH : (pos 7).val = 7 := by omega
    have hB : (pos 1).val = 5 := by omega
    have cases : ((pos 3).val = 1 ∧ (pos 0).val = 2 ∧ (pos 4).val = 3 ∧ (pos 5).val = 4) ∨
        ((pos 3).val = 2 ∧ (pos 0).val = 1 ∧ (pos 4).val = 3 ∧ (pos 5).val = 4) ∨
        ((pos 3).val = 3 ∧ (pos 0).val = 1 ∧ (pos 4).val = 2 ∧ (pos 5).val = 4) ∨
        ((pos 3).val = 4 ∧ (pos 0).val = 1 ∧ (pos 4).val = 2 ∧ (pos 5).val = 3) := by omega
    rcases cases with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · refine Or.inl (funext fun i => Fin.ext ?_)
      fin_cases i <;> assumption
    · refine Or.inr (Or.inl (funext fun i => Fin.ext ?_))
      fin_cases i <;> assumption
    · refine Or.inr (Or.inr (Or.inl (funext fun i => Fin.ext ?_)))
      fin_cases i <;> assumption
    · refine Or.inr (Or.inr (Or.inr (funext fun i => Fin.ext ?_)))
      fin_cases i <;> assumption
  · rintro (rfl | rfl | rfl | rfl) <;> unfold ValidOrder Function.Injective <;> decide
  · refine ⟨(maxAbelian_S3 _).2 (Or.inl rfl), (maxAbelian_S3 _).2 (Or.inr (Or.inl rfl)),
      (maxAbelian_S3 _).2 (Or.inr (Or.inr (Or.inl rfl))),
      (maxAbelian_S3 _).2 (Or.inr (Or.inr (Or.inr rfl))), fun M => (maxAbelian_S3 M).1, ?_⟩
    rintro ⟨M, hM, hall⟩
    have h1 := hall _ ((maxAbelian_S3 _).2 (Or.inr (Or.inl rfl))).1 bot_le
    have h2 := hall _ ((maxAbelian_S3 _).2 (Or.inr (Or.inr (Or.inl rfl)))).1 bot_le
    obtain ⟨i, rfl⟩ := all_S3 M
    have key : ∀ i : Fin 6, T 1 ⊆ T i → T 2 ⊆ T i →
        ¬ (∀ a ∈ T i, ∀ b ∈ T i, a * b = b * a) := by decide +kernel
    exact key i ((sub_le 1 i).1 h1) ((sub_le 2 i).1 h2) ((sub_abelian i).1 hM.1)

/-! ## Exercise 5 -/

/-- `x.grp.order.zorn.05.solution`. -/
theorem zorn05 (P : Type u) [PartialOrder P]
    (h : ∀ C : Set P, C.Nonempty → IsChain (· ≤ ·) C → ∃ u, ∀ c ∈ C, c ≤ u) (x : P) :
    ∃ m, x ≤ m ∧ ∀ y, ¬ m < y := by
  obtain ⟨m, hxm, hm⟩ := zorn_le_nonempty₀ {y : P | x ≤ y} (by
    intro C hC hc y hy
    obtain ⟨u, hu⟩ := h C ⟨y, hy⟩ hc
    exact ⟨u, le_trans (hC hy) (hu y hy), hu⟩) x le_rfl
  exact ⟨m, hxm, fun y hy =>
    hy.not_ge (hm.le_of_ge (le_trans hxm hy.le) hy.le)⟩

/-! ## Exercise 6 -/

/-- `x.grp.order.zorn.06.solution`. -/
theorem zorn06 :
    (∀ (G : Type u) [Group G] (M : Subgroup G), MaxAbelian M →
      Subgroup.centralizer (M : Set G) = M) ∧
    (∀ (G : Type u) [Group G] (A : Subgroup G), Abelian A →
      Subgroup.centralizer (A : Set G) = A → MaxAbelian A) ∧
    (∀ (G : Type u) [Group G],
      (∀ M : Subgroup G, MaxAbelian M → Subgroup.center G ≤ M) ∧
      ∀ g : G, ∃ M : Subgroup G, MaxAbelian M ∧ g ∈ M) ∧
    (MaxAbelian (zpowers s12) ∧ ¬ (zpowers s12).Normal) := by
  have a : ∀ (G : Type u) [Group G] (M : Subgroup G), MaxAbelian M →
      Subgroup.centralizer (M : Set G) = M := by
    intro G _ M hM
    refine le_antisymm (fun g hg => ?_) (fun m hm => ?_)
    · rw [Subgroup.mem_centralizer_iff] at hg
      let S : Set G := insert g (M : Set G)
      have hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
        rintro x (rfl | hx) y (rfl | hy)
        · rfl
        · exact (hg y hy).symm
        · exact hg x hx
        · exact hM.1 x hx y hy
      have := Subgroup.isMulCommutative_closure fun x hx y hy _ => hS x hx y hy
      have hab : Abelian (Subgroup.closure S) := fun x hx y hy =>
        congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : Subgroup.closure S) ⟨y, hy⟩)
      have e := hM.2 _ hab fun m hm => Subgroup.subset_closure (Set.mem_insert_of_mem _ hm)
      rw [← e]
      exact Subgroup.subset_closure (Set.mem_insert _ _)
    · rw [Subgroup.mem_centralizer_iff]
      intro h hh
      exact hM.1 h hh m hm
  refine ⟨a, fun G _ A hA hC => ⟨hA, fun B hB hAB => ?_⟩, fun G _ => ⟨fun M hM => ?_, fun g => ?_⟩,
    (maxAbelian_S3 _).2 (Or.inr (Or.inl rfl)), fun hn => ?_⟩
  · refine le_antisymm (fun b hb => ?_) hAB
    rw [← hC, Subgroup.mem_centralizer_iff]
    intro h hh
    exact hB h (hAB hh) b hb
  · rw [← a G M hM]
    exact Subgroup.center_le_centralizer _
  · have hg : Abelian (zpowers g) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      simp only [← zpow_add, add_comm]
    obtain ⟨M, hle, hM⟩ := exists_maxAbelian _ hg
    exact ⟨M, hM, hle (mem_zpowers g)⟩
  · have h : s13 * s12 * s13⁻¹ ∈ sub 1 := hn.conj_mem s12 (mem_zpowers _) s13
    rw [mem_sub] at h
    revert h
    decide

/-! ## Exercise 7 -/

lemma dvd_six (n : ℕ) (hn : n ≠ 0) (hp : ∀ p, p.Prime → p ∣ n → p = 2 ∨ p = 3)
    (h4 : ¬ 4 ∣ n) (h9 : ¬ 9 ∣ n) : n ∣ 6 := by
  rw [← Nat.factorization_le_iff_dvd hn (by norm_num)]
  intro p
  by_cases hpp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hpp]
  by_cases hpn : p ∣ n
  swap
  · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  have h6 : p ∣ 6 := by
    rcases hp p hpp hpn with rfl | rfl <;> norm_num
  have h1 : 1 ≤ (6 : ℕ).factorization p :=
    (hpp.pow_dvd_iff_le_factorization (by norm_num)).1 (by simpa using h6)
  have h2 : ¬ 2 ≤ n.factorization p := by
    intro h
    have := (hpp.pow_dvd_iff_le_factorization hn).2 h
    rcases hp p hpp hpn with rfl | rfl
    · exact h4 (by simpa using this)
    · exact h9 (by simpa using this)
  omega

lemma int_avoid (x n : ℕ) :
    AddAvoidMax (x : ℤ) (AddSubgroup.zmultiples (n : ℤ)) ↔
      ¬ n ∣ x ∧ ∀ m : ℕ, m ∣ n → m ≠ n → m ∣ x := by
  unfold AddAvoidMax
  rw [Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
  refine and_congr_right fun _ => ⟨fun h m hm hne => ?_, fun h N hN => ?_⟩
  · have hlt : AddSubgroup.zmultiples (n : ℤ) < AddSubgroup.zmultiples (m : ℤ) := by
      refine lt_of_le_not_ge ((int_le _ _).2 (Int.natCast_dvd_natCast.2 hm)) fun h' => ?_
      rw [int_le, Int.natCast_dvd_natCast] at h'
      exact hne (Nat.dvd_antisymm hm h')
    have := h _ hlt
    rwa [Int.mem_zmultiples_iff, Int.natCast_dvd_natCast] at this
  · obtain ⟨m, rfl⟩ := int_sub N
    have h1 := Int.natCast_dvd_natCast.1 ((int_le _ _).1 hN.le)
    have h2 : m ≠ n := by
      rintro rfl
      exact lt_irrefl _ hN
    rw [Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
    exact h m h1 h2

lemma int_avoid_six (M : AddSubgroup ℤ) :
    AddAvoidMax (6 : ℤ) M ↔ M = AddSubgroup.zmultiples 4 ∨ M = AddSubgroup.zmultiples 9 ∨
      ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ M = AddSubgroup.zmultiples (p : ℤ) := by
  have key : ∀ n : ℕ, (¬ n ∣ 6 ∧ ∀ m : ℕ, m ∣ n → m ≠ n → m ∣ 6) ↔
      n = 4 ∨ n = 9 ∨ (n.Prime ∧ 5 ≤ n) := by
    intro n
    constructor
    · rintro ⟨h6, h⟩
      have hn : n ≠ 0 := by
        rintro rfl
        exact absurd (h 4 (dvd_zero _) (by norm_num)) (by norm_num)
      by_cases hbig : ∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ n
      · obtain ⟨p, hp, h5, hpn⟩ := hbig
        have hp6 : ¬ p ∣ 6 := by
          intro h'
          have := Nat.le_of_dvd (by norm_num) h'
          interval_cases p
          · omega
          · exact absurd hp (by norm_num)
        have : p = n := by
          by_contra hne
          exact hp6 (h p hpn hne)
        exact Or.inr (Or.inr (this ▸ ⟨hp, h5⟩))
      by_cases h4 : 4 ∣ n
      · left
        by_contra hne
        exact absurd (h 4 h4 (Ne.symm hne)) (by norm_num)
      by_cases h9 : 9 ∣ n
      · right; left
        by_contra hne
        exact absurd (h 9 h9 (Ne.symm hne)) (by norm_num)
      refine absurd (dvd_six n hn (fun p hp hpn => ?_) h4 h9) h6
      have h5 : p < 5 := by
        by_contra h'
        exact hbig ⟨p, hp, by omega, hpn⟩
      have := hp.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp (by norm_num)
    · rintro (rfl | rfl | ⟨hp, h5⟩)
      · refine ⟨by norm_num, fun m hm hne => ?_⟩
        have := Nat.le_of_dvd (by norm_num) hm
        interval_cases m <;> omega
      · refine ⟨by norm_num, fun m hm hne => ?_⟩
        have := Nat.le_of_dvd (by norm_num) hm
        interval_cases m <;> omega
      · refine ⟨fun h => ?_, fun m hm hne => ?_⟩
        · have := Nat.le_of_dvd (by norm_num) h
          interval_cases n
          · omega
          · exact absurd hp (by norm_num)
        · rcases hp.eq_one_or_self_of_dvd m hm with rfl | rfl
          · exact one_dvd _
          · exact absurd rfl hne
  obtain ⟨n, rfl⟩ := int_sub M
  have inj : ∀ k : ℕ, AddSubgroup.zmultiples (n : ℤ) = AddSubgroup.zmultiples (k : ℤ) ↔ n = k := by
    intro k
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ((int_le _ _).1 h.ge))
      (Int.natCast_dvd_natCast.1 ((int_le _ _).1 h.le))
  have h := int_avoid 6 n
  rw [Nat.cast_ofNat] at h
  rw [h, key, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl]
  simp only [inj]
  refine or_congr_right (or_congr_right ⟨fun ⟨hp, h5⟩ => ⟨n, hp, h5, rfl⟩, ?_⟩)
  rintro ⟨p, hp, h5, rfl⟩
  exact ⟨hp, h5⟩

lemma quotient_least {G : Type*} [AddCommGroup G] (x : G) (M : AddSubgroup G)
    (h : AddAvoidMax x M) :
    (QuotientAddGroup.mk x : G ⧸ M) ≠ 0 ∧
      ∀ L : AddSubgroup (G ⧸ M), L ≠ ⊥ → (QuotientAddGroup.mk x : G ⧸ M) ∈ L := by
  refine ⟨fun e => h.1 ((QuotientAddGroup.eq_zero_iff x).1 e), fun L hL => ?_⟩
  have hML : M ≤ L.comap (QuotientAddGroup.mk' M) := by
    intro m hm
    change (QuotientAddGroup.mk m : G ⧸ M) ∈ L
    rw [(QuotientAddGroup.eq_zero_iff m).2 hm]
    exact L.zero_mem
  refine h.2 (L.comap (QuotientAddGroup.mk' M)) (lt_of_le_of_ne hML fun e => hL ?_)
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
  have : g ∈ M := by
    rw [e]
    exact hy
  exact (AddSubgroup.mem_bot).2 ((QuotientAddGroup.eq_zero_iff g).2 this)

abbrev C12 := Multiplicative (ZMod 12)
def a12 : C12 := Multiplicative.ofAdd 1

lemma mem_zp12 (g y : C12) : y ∈ zpowers g ↔ ∃ n : Fin 12, g ^ (n : ℕ) = y := by
  have h12 : g ^ 12 = 1 := by
    revert g
    decide
  rw [← (isOfFinOrder_iff_pow_eq_one.2 ⟨12, by norm_num, h12⟩).mem_powers_iff_mem_zpowers,
    Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n % 12, Nat.mod_lt _ (by norm_num)⟩, (pow_eq_pow_mod n h12).symm⟩
  · rintro ⟨n, h⟩
    exact ⟨n, h⟩

lemma avoid_C12 (x t : C12)
    (key : ∀ g : C12, ((¬ ∃ n : Fin 12, g ^ (n : ℕ) = x) ∧
        ∀ k : C12, (∃ n : Fin 12, k ^ (n : ℕ) = g) → (¬ ∃ n : Fin 12, g ^ (n : ℕ) = k) →
          ∃ n : Fin 12, k ^ (n : ℕ) = x) ↔
      (∃ n : Fin 12, t ^ (n : ℕ) = g) ∧ ∃ n : Fin 12, g ^ (n : ℕ) = t)
    (M : Subgroup C12) : AvoidMax x M ↔ M = zpowers t := by
  have cyc : ∀ H : Subgroup C12, ∃ g, H = zpowers g := by
    intro H
    obtain ⟨g, hg⟩ := H.isCyclic_iff_exists_zpowers_eq.1 inferInstance
    exact ⟨g, hg.symm⟩
  obtain ⟨g, rfl⟩ := cyc M
  have le : ∀ a b : C12, zpowers a ≤ zpowers b ↔ ∃ n : Fin 12, b ^ (n : ℕ) = a := by
    intro a b
    rw [zpowers_le, mem_zp12]
  rw [le_antisymm_iff, le, le, ← key g]
  unfold AvoidMax
  rw [mem_zp12]
  refine and_congr_right fun _ => ⟨fun h k h1 h2 => ?_, fun h N hN => ?_⟩
  · rw [← mem_zp12]
    exact h _ (lt_of_le_not_ge ((le _ _).2 h1) fun c => h2 ((le _ _).1 c))
  · obtain ⟨k, rfl⟩ := cyc N
    rw [mem_zp12]
    exact h k ((le _ _).1 hN.le) fun c => hN.not_ge ((le _ _).2 c)

abbrev V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
def va : V4 := (Multiplicative.ofAdd 1, 1)
def vb : V4 := (1, Multiplicative.ofAdd 1)

def W : Fin 5 → Finset V4 := ![{1}, {1, va}, {1, vb}, {1, va * vb}, Finset.univ]

set_option synthInstance.maxSize 2000 in
lemma closed_V4 : ∀ S : Finset V4, (1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → ∃ i, S = W i := by
  decide +kernel

lemma mem_zp2 {G : Type*} [Group G] (g y : G) (h : g * g = 1) : y ∈ zpowers g ↔ y = 1 ∨ y = g := by
  have h2 : g ^ 2 = 1 := by rw [pow_two, h]
  rw [← (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, h2⟩).mem_powers_iff_mem_zpowers,
    Submonoid.mem_powers_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rw [pow_eq_pow_mod n h2]
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
  · rintro (rfl | rfl)
    · exact ⟨0, pow_zero _⟩
    · exact ⟨1, pow_one _⟩

lemma avoid_V4 (M : Subgroup V4) :
    AvoidMax (va * vb) M ↔ M = zpowers va ∨ M = zpowers vb := by
  classical
  have all : ∀ H : Subgroup V4, ∃ i, ∀ y, y ∈ H ↔ y ∈ W i := by
    intro H
    obtain ⟨i, hi⟩ := closed_V4 (Finset.univ.filter (· ∈ H))
      ⟨by simp [H.one_mem], fun a ha b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        exact H.mul_mem ha hb⟩
    exact ⟨i, fun y => by rw [← hi]; simp⟩
  have le : ∀ (H K : Subgroup V4) (i j), (∀ y, y ∈ H ↔ y ∈ W i) → (∀ y, y ∈ K ↔ y ∈ W j) →
      (H ≤ K ↔ W i ⊆ W j) := by
    intro H K i j hH hK
    exact ⟨fun h y hy => (hK y).1 (h ((hH y).2 hy)), fun h y hy => (hK y).2 (h ((hH y).1 hy))⟩
  have ha : ∀ y, y ∈ zpowers va ↔ y ∈ W 1 := by
    intro y
    rw [mem_zp2 _ _ (by decide)]
    revert y; decide
  have hb : ∀ y, y ∈ zpowers vb ↔ y ∈ W 2 := by
    intro y
    rw [mem_zp2 _ _ (by decide)]
    revert y; decide
  have ex : ∀ j : Fin 5, ∃ K : Subgroup V4, ∀ y, y ∈ K ↔ y ∈ W j := by
    intro j
    fin_cases j
    · exact ⟨⊥, fun y => by change y ∈ (⊥ : Subgroup V4) ↔ y ∈ ({1} : Finset V4); simp⟩
    · exact ⟨_, ha⟩
    · exact ⟨_, hb⟩
    · refine ⟨zpowers (va * vb), fun y => ?_⟩
      rw [mem_zp2 _ _ (by decide)]
      revert y; decide
    · exact ⟨⊤, fun y => by change y ∈ (⊤ : Subgroup V4) ↔ y ∈ (Finset.univ : Finset V4); simp⟩
  obtain ⟨i, hi⟩ := all M
  have key : ∀ i : Fin 5, (va * vb ∉ W i ∧ ∀ j, W i ⊂ W j → va * vb ∈ W j) ↔
      (W i ⊆ W 1 ∧ W 1 ⊆ W i) ∨ (W i ⊆ W 2 ∧ W 2 ⊆ W i) := by decide +kernel
  rw [le_antisymm_iff, le_antisymm_iff (a := M), le M _ i 1 hi ha, le _ M 1 i ha hi,
    le M _ i 2 hi hb, le _ M 2 i hb hi, ← key i]
  unfold AvoidMax
  rw [hi]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h N hN => ?_⟩
  · obtain ⟨K, hK⟩ := ex j
    rw [← hK]
    exact h K (lt_of_le_not_ge ((le M K i j hi hK).2 hj.1) fun c => hj.2 ((le K M j i hK hi).1 c))
  · obtain ⟨j, hj⟩ := all N
    rw [hj]
    exact h j ⟨(le M N i j hi hj).1 hN.le, fun c => hN.not_ge ((le N M j i hj hi).2 c)⟩

lemma avoid_sub (x : S3) (i : Fin 6) :
    AvoidMax x (sub i) ↔ x ∉ T i ∧ ∀ j, T i ⊂ T j → x ∈ T j := by
  unfold AvoidMax
  rw [mem_sub]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h N hN => ?_⟩
  · exact (mem_sub _ _).1 (h _ ((sub_lt _ _).2 hj))
  · obtain ⟨j, rfl⟩ := all_S3 N
    exact (mem_sub _ _).2 (h j ((sub_lt _ _).1 hN))

/-- `x.grp.order.zorn.07.solution`. -/
theorem zorn07 :
    (∀ M : AddSubgroup ℤ, AddAvoidMax (6 : ℤ) M ↔
      M = AddSubgroup.zmultiples 4 ∨ M = AddSubgroup.zmultiples 9 ∨
        ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ M = AddSubgroup.zmultiples (p : ℤ)) ∧
    (∀ M : Subgroup C12, AvoidMax (a12 ^ 6) M ↔ M = zpowers (a12 ^ 4)) ∧
    (∀ M : Subgroup C12, AvoidMax (a12 ^ 4) M ↔ M = zpowers (a12 ^ 3)) ∧
    (∀ M : Subgroup V4, AvoidMax (va * vb) M ↔ M = zpowers va ∨ M = zpowers vb) ∧
    (∀ M : Subgroup S3, AvoidMax c3 M ↔
      M = zpowers s12 ∨ M = zpowers s13 ∨ M = zpowers s23) ∧
    (∀ M : Subgroup S3, AvoidMax s12 M ↔
      M = zpowers s13 ∨ M = zpowers s23 ∨ M = alternatingGroup (Fin 3)) ∧
    (∀ M : AddSubgroup ℤ, AddAvoidMax (6 : ℤ) M →
      (QuotientAddGroup.mk 6 : ℤ ⧸ M) ≠ 0 ∧
        ∀ L : AddSubgroup (ℤ ⧸ M), L ≠ ⊥ → (QuotientAddGroup.mk 6 : ℤ ⧸ M) ∈ L) := by
  have alt : zpowers c3 = alternatingGroup (Fin 3) := by
    ext y
    rw [Equiv.Perm.mem_alternatingGroup, show zpowers c3 = sub 4 from rfl, mem_sub]
    revert y
    decide
  refine ⟨int_avoid_six, avoid_C12 _ _ (by decide +kernel), avoid_C12 _ _ (by decide +kernel),
    avoid_V4, fun M => ?_, fun M => ?_, fun M h => quotient_least _ M h⟩
  · obtain ⟨i, rfl⟩ := all_S3 M
    change _ ↔ sub i = sub 1 ∨ sub i = sub 2 ∨ sub i = sub 3
    rw [avoid_sub, sub_eq, sub_eq, sub_eq]
    revert i
    decide +kernel
  · obtain ⟨i, rfl⟩ := all_S3 M
    rw [← alt]
    change _ ↔ sub i = sub 2 ∨ sub i = sub 3 ∨ sub i = sub 4
    rw [avoid_sub, sub_eq, sub_eq, sub_eq]
    revert i
    decide +kernel

/-! ## Exercise 8 -/

lemma exists_avoidMax {G : Type*} [Group G] (H : Subgroup G) (g : G) (hg : g ∉ H) :
    ∃ M : Subgroup G, H ≤ M ∧ AvoidMax g M := by
  obtain ⟨M, hHM, hM⟩ := zorn_le_nonempty₀ {K : Subgroup G | H ≤ K ∧ g ∉ K} (by
    intro C hC hc K0 hK0
    refine ⟨sSup C, ⟨(hC hK0).1.trans (le_sSup hK0), fun h => ?_⟩, fun K hK => le_sSup hK⟩
    obtain ⟨K, hK, hgK⟩ := (Subgroup.mem_sSup_of_directedOn ⟨K0, hK0⟩ hc.directedOn).1 h
    exact (hC hK).2 hgK) H ⟨le_rfl, hg⟩
  refine ⟨M, hHM, hM.prop.2, fun N hN => ?_⟩
  by_contra h
  exact hN.not_ge (hM.le_of_ge ⟨hHM.trans hN.le, h⟩ hN.le)

/-- `x.grp.order.zorn.08.solution`. -/
theorem zorn08 :
    (∀ (G : Type u) [CommGroup G] (x : G) (M : Subgroup G), AvoidMax x M →
      (QuotientGroup.mk x : G ⧸ M) ≠ 1 ∧
      (∀ L : Subgroup (G ⧸ M), L ≠ ⊥ → (QuotientGroup.mk x : G ⧸ M) ∈ L) ∧
      zpowers (QuotientGroup.mk x : G ⧸ M) ≠ ⊥ ∧
      ∀ L : Subgroup (G ⧸ M), L ≠ ⊥ → zpowers (QuotientGroup.mk x : G ⧸ M) ≤ L) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G), H ≠ ⊤ →
      {M : Subgroup G | H ≤ M ∧ ∃ g, AvoidMax g M}.Nonempty ∧
      H = sInf {M : Subgroup G | H ≤ M ∧ ∃ g, AvoidMax g M}) ∧
    (AddSubgroup.zmultiples (6 : ℤ) =
        AddSubgroup.zmultiples 2 ⊓ AddSubgroup.zmultiples 3 ∧
      AddAvoidMax (2 : ℤ) (AddSubgroup.zmultiples 3) ∧
      AddAvoidMax (3 : ℤ) (AddSubgroup.zmultiples 2)) := by
  refine ⟨fun G _ x M h => ?_, fun G _ H hH => ?_, ?_, ?_, ?_⟩
  · have h1 : (QuotientGroup.mk x : G ⧸ M) ≠ 1 := fun e => h.1 ((QuotientGroup.eq_one_iff x).1 e)
    have h2 : ∀ L : Subgroup (G ⧸ M), L ≠ ⊥ → (QuotientGroup.mk x : G ⧸ M) ∈ L := by
      intro L hL
      have hML : M ≤ L.comap (QuotientGroup.mk' M) := by
        intro m hm
        change (QuotientGroup.mk m : G ⧸ M) ∈ L
        rw [(QuotientGroup.eq_one_iff m).2 hm]
        exact L.one_mem
      refine h.2 (L.comap (QuotientGroup.mk' M)) (lt_of_le_of_ne hML fun e => hL ?_)
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      have : g ∈ M := by
        rw [e]
        exact hy
      exact Subgroup.mem_bot.2 ((QuotientGroup.eq_one_iff g).2 this)
    refine ⟨h1, h2, fun e => h1 (zpowers_eq_bot.1 e), fun L hL => ?_⟩
    exact zpowers_le.2 (h2 L hL)
  · have ex : ∀ g ∉ H, ∃ M ∈ {M : Subgroup G | H ≤ M ∧ ∃ g, AvoidMax g M}, g ∉ M := by
      intro g hg
      obtain ⟨M, hHM, hM⟩ := exists_avoidMax H g hg
      exact ⟨M, ⟨hHM, g, hM⟩, hM.1⟩
    constructor
    · obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
        by_contra! h
        exact hH (eq_top_iff.2 fun g _ => h g)
      obtain ⟨M, hM, _⟩ := ex g hg
      exact ⟨M, hM⟩
    · refine le_antisymm (le_sInf fun M hM => hM.1) fun g hg => ?_
      by_contra h
      obtain ⟨M, hM, hgM⟩ := ex g h
      exact hgM (Subgroup.mem_sInf.1 hg M hM)
  · ext x
    simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
    omega
  · have h := (int_avoid 2 3).2 ⟨by norm_num, fun m hm hne => by
      rcases Nat.prime_three.eq_one_or_self_of_dvd m hm with rfl | rfl
      · exact one_dvd _
      · exact absurd rfl hne⟩
    simpa using h
  · have h := (int_avoid 3 2).2 ⟨by norm_num, fun m hm hne => by
      rcases Nat.prime_two.eq_one_or_self_of_dvd m hm with rfl | rfl
      · exact one_dvd _
      · exact absurd rfl hne⟩
    simpa using h

/-! ## Exercise 9 -/

/-- A maximal subgroup that is normal has prime index. -/
lemma prime_index {G : Type*} [Group G] (M : Subgroup G) [M.Normal] (hM : IsCoatom M) :
    M.index.Prime := by
  have htop : ∀ L : Subgroup (G ⧸ M), L = ⊥ ∨ L = ⊤ := by
    intro L
    have hML : M ≤ L.comap (QuotientGroup.mk' M) := by
      intro m hm
      change (QuotientGroup.mk m : G ⧸ M) ∈ L
      rw [(QuotientGroup.eq_one_iff m).2 hm]
      exact L.one_mem
    have e : (L.comap (QuotientGroup.mk' M)).map (QuotientGroup.mk' M) = L :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) L
    rcases hML.eq_or_lt with h | h
    · left
      rw [← e, ← h, QuotientGroup.map_mk'_self]
    · right
      rw [← e, hM.2 _ h]
      exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
  have : IsSimpleGroup (G ⧸ M) := ⟨fun L _ => htop L⟩
  obtain ⟨y, hy⟩ := exists_ne (1 : G ⧸ M)
  have hy' : zpowers y = ⊤ := (htop _).resolve_left fun e => hy (zpowers_eq_bot.1 e)
  have : IsCyclic (G ⧸ M) := ⟨⟨y, fun z => show z ∈ zpowers y by rw [hy']; trivial⟩⟩
  let _ : CommGroup (G ⧸ M) := IsCyclic.commGroup
  exact IsSimpleGroup.prime_card (α := G ⧸ M)

lemma pow_mem_of_coatom {G : Type*} [CommGroup G] (M : Subgroup G) (hM : IsCoatom M) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : G, x ^ p ∈ M :=
  ⟨M.index, prime_index M hM, fun x => M.pow_index_mem x⟩

lemma mem_of_coprime_zpow {G : Type*} [Group G] (H : Subgroup G) (x : G) {i j : ℤ}
    (h : IsCoprime i j) (hi : x ^ i ∈ H) (hj : x ^ j ∈ H) : x ∈ H := by
  obtain ⟨a, b, e⟩ := h
  have : (x ^ i) ^ a * (x ^ j) ^ b = x := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm i, mul_comm j, e, zpow_one]
  rw [← this]
  exact H.mul_mem (H.zpow_mem hi a) (H.zpow_mem hj b)

lemma not_mem_zpowers_pow {G : Type*} [Group G] (x : G) (p : ℕ) (hp : p.Prime)
    (h : p ∣ orderOf x) : x ∉ zpowers (x ^ p) := by
  rintro ⟨k, hk⟩
  have h1 : x ^ ((p : ℤ) * k - 1) = 1 := by
    have hk' : (x ^ p) ^ k = x := hk
    rw [zpow_sub_one, zpow_mul, zpow_natCast, hk', mul_inv_cancel]
  have h2 : (p : ℤ) ∣ (p : ℤ) * k - 1 :=
    (Int.natCast_dvd_natCast.2 h).trans (orderOf_dvd_iff_zpow_eq_one.2 h1)
  have h3 : (p : ℤ) ∣ 1 := by
    have := dvd_sub (dvd_mul_right (p : ℤ) k) h2
    simpa using this
  have h4 : p ∣ 1 := by exact_mod_cast h3
  exact hp.one_lt.ne' (Nat.dvd_one.1 h4)

/-- The maximal subgroups of a cyclic group. -/
lemma coatom_cyclic {G : Type*} [CommGroup G] (x : G) (hx : zpowers x = ⊤) (M : Subgroup G) :
    IsCoatom M ↔ ∃ p : ℕ, p.Prime ∧ p ∣ orderOf x ∧ M = zpowers (x ^ p) := by
  have gen : ∀ H : Subgroup G, x ∈ H → H = ⊤ := fun H h =>
    top_le_iff.1 (hx ▸ zpowers_le.2 h)
  have co : ∀ p : ℕ, p.Prime → p ∣ orderOf x → IsCoatom (zpowers (x ^ p)) := by
    intro p hp hd
    refine ⟨fun e => not_mem_zpowers_pow x p hp hd (e ▸ mem_top x), fun H hH => ?_⟩
    obtain ⟨y, hyH, hy⟩ := SetLike.exists_of_lt hH
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (show y ∈ zpowers x by rw [hx]; trivial)
    have hpm : ¬ (p : ℤ) ∣ m := by
      rintro ⟨k, rfl⟩
      exact hy ⟨k, by simp [zpow_mul]⟩
    refine gen H (mem_of_coprime_zpow H x (i := p) (j := m)
      (((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hpm) ?_ hyH)
    rw [zpow_natCast]
    exact hH.le (mem_zpowers _)
  constructor
  · intro hM
    obtain ⟨p, hp, h⟩ := pow_mem_of_coatom M hM
    have hle : zpowers (x ^ p) ≤ M := zpowers_le.2 (h x)
    have hd : p ∣ orderOf x := by
      by_contra hd
      have hc : IsCoprime (p : ℤ) (orderOf x : ℤ) :=
        Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
      refine hM.1 (gen M (mem_of_coprime_zpow M x hc ?_ ?_))
      · rw [zpow_natCast]
        exact h x
      · rw [zpow_natCast, pow_orderOf_eq_one]
        exact M.one_mem
    refine ⟨p, hp, hd, ?_⟩
    rcases hle.eq_or_lt with e | e
    · exact e.symm
    · exact absurd ((co p hp hd).2 M e) hM.1
  · rintro ⟨p, hp, hd, rfl⟩
    exact co p hp hd

lemma cyclic_of_unique_coatom (G : Type u) [Group G] (hG : Group.FG G)
    (h : ∃! M : Subgroup G, IsCoatom M) :
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ IsCyclic G ∧ Nat.card G = p ^ k := by
  obtain ⟨M, hM, huniq⟩ := h
  have inM : ∀ H : Subgroup G, H ≠ ⊤ → H ≤ M := by
    intro H hH
    obtain ⟨N, hN, hHN⟩ :=
      (Arche.Lessons.GroupProofs.Order.MaximalSubgroups.maximal_by_proper_subgroups.{u} G).2.1
        hG H hH
    rw [← huniq N hN]
    exact hHN
  obtain ⟨x, hx⟩ : ∃ x, x ∉ M := by
    by_contra! h
    exact hM.1 (eq_top_iff.2 fun g _ => h g)
  have hx' : zpowers x = ⊤ := by
    by_contra h
    exact hx (inM _ h (mem_zpowers x))
  have cyc : IsCyclic G := ⟨⟨x, fun z => show z ∈ zpowers x by rw [hx']; trivial⟩⟩
  have uniq : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ orderOf x → q ∣ orderOf x → p = q := by
    intro p q hp hq hpd hqd
    by_contra hne
    have proper : ∀ r : ℕ, r.Prime → r ∣ orderOf x → x ^ r ∈ M := by
      intro r hr hrd
      refine inM (zpowers (x ^ r)) (fun e => ?_) (mem_zpowers _)
      exact not_mem_zpowers_pow x r hr hrd (e ▸ mem_top x)
    have hc : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
    refine hx (mem_of_coprime_zpow M x hc ?_ ?_)
    · rw [zpow_natCast]; exact proper p hp hpd
    · rw [zpow_natCast]; exact proper q hq hqd
  have h0 : orderOf x ≠ 0 := by
    intro e
    exact absurd (uniq 2 3 Nat.prime_two Nat.prime_three (e ▸ dvd_zero _) (e ▸ dvd_zero _))
      (by norm_num)
  have h1 : orderOf x ≠ 1 := by
    intro e
    rw [orderOf_eq_one_iff] at e
    exact hx (e ▸ M.one_mem)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  have e := Nat.eq_prime_pow_of_unique_prime_dvd h0 (p := p)
    (fun {d} hd hdd => uniq d p hd hp hdd hpd)
  refine ⟨p, (orderOf x).primeFactorsList.length, hp, ?_, cyc, ?_⟩
  · rcases Nat.eq_zero_or_pos (orderOf x).primeFactorsList.length with hl | hl
    · rw [hl, pow_zero] at e
      exact absurd e h1
    · exact hl
  · rw [← e, ← Nat.card_zpowers, hx', Subgroup.card_top]

abbrev QC := Multiplicative (ℚ × ZMod 2)

def K0 : Subgroup QC := (AddMonoidHom.snd ℚ (ZMod 2)).toMultiplicative.ker

lemma mem_K0 (g : QC) : g ∈ K0 ↔ g.toAdd.2 = 0 := by
  unfold K0
  rw [MonoidHom.mem_ker]
  rfl

lemma coatom_QC (M : Subgroup QC) : IsCoatom M ↔ M = K0 := by
  have hK : IsCoatom K0 := by
    refine ⟨fun e => ?_, fun H hH => ?_⟩
    · have : (Multiplicative.ofAdd ((0 : ℚ), (1 : ZMod 2))) ∈ K0 := e ▸ mem_top _
      rw [mem_K0] at this
      exact one_ne_zero this
    · obtain ⟨y, hyH, hy⟩ := SetLike.exists_of_lt hH
      replace hy : y.toAdd.2 ≠ 0 := fun e => hy ((mem_K0 y).2 e)
      refine eq_top_iff.2 fun g _ => ?_
      by_cases hg : g ∈ K0
      · exact hH.le hg
      have two : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      have : g * y⁻¹ ∈ K0 := by
        rw [mem_K0] at hg ⊢
        rw [toAdd_mul, toAdd_inv, Prod.snd_add, Prod.snd_neg, two _ hg, two _ hy, add_neg_cancel]
      have := H.mul_mem (hH.le this) hyH
      rwa [inv_mul_cancel_right] at this
  refine ⟨fun hM => ?_, fun e => e ▸ hK⟩
  obtain ⟨p, hp, h⟩ := pow_mem_of_coatom M hM
  have hle : K0 ≤ M := by
    intro g hg
    rw [mem_K0] at hg
    have := h (Multiplicative.ofAdd (g.toAdd.1 / p, 0))
    have e : (Multiplicative.ofAdd (g.toAdd.1 / (p : ℚ), (0 : ZMod 2))) ^ p = g := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd]
      refine Prod.ext ?_ ?_
      · have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
        rw [Prod.smul_fst, nsmul_eq_mul]
        field_simp
      · rw [Prod.smul_snd, smul_zero, hg]
    rwa [e] at this
  rcases hle.eq_or_lt with e | e
  · exact e.symm
  · exact absurd (hK.2 M e) hM.1

lemma not_cyclic_QC : ¬ IsCyclic QC := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  have gen : ∀ q : ℚ, ∃ n : ℤ, (n : ℚ) * g.toAdd.1 = q := by
    intro q
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (hg (Multiplicative.ofAdd (q, 0)))
    refine ⟨n, ?_⟩
    have := congrArg (fun z : QC => z.toAdd.1) hn
    simpa using this
  obtain ⟨m, hm⟩ := gen 1
  have h0 : g.toAdd.1 ≠ 0 := by
    intro e
    rw [e, mul_zero] at hm
    exact zero_ne_one hm
  obtain ⟨n, hn⟩ := gen (g.toAdd.1 / 2)
  have : (n : ℚ) = 1 / 2 := by
    apply mul_right_cancel₀ h0
    rw [hn]
    ring
  have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [this]
    norm_num
  have h3 : (2 * n : ℤ) = 1 := Int.cast_injective h2
  omega

/-- `x.grp.order.zorn.09.solution`. -/
theorem zorn09 :
    -- (a)
    (¬ IsCyclic QC ∧ (∀ M : Subgroup QC, IsCoatom M ↔ M = K0) ∧
      (∀ g : QC, g ∈ K0 ↔ g.toAdd.2 = 0) ∧ (∃! M : Subgroup QC, IsCoatom M)) ∧
    -- (b)
    (∀ (G : Type u) [Group G], Group.FG G → (∃! M : Subgroup G, IsCoatom M) →
      ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ IsCyclic G ∧ Nat.card G = p ^ k) ∧
    -- the converse
    (∀ (G : Type u) [Group G] [IsCyclic G] (p k : ℕ), p.Prime → 1 ≤ k → Nat.card G = p ^ k →
      ∃! M : Subgroup G, IsCoatom M) ∧
    -- the maximal subgroups of cyclic groups
    (∀ (G : Type u) [CommGroup G] (x : G), zpowers x = ⊤ →
      (∀ M : Subgroup G, IsCoatom M ↔
        ∃ p : ℕ, p.Prime ∧ p ∣ orderOf x ∧ M = zpowers (x ^ p)) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card G → Nat.card G ≠ 0 →
        Nat.card (zpowers (x ^ p)) = Nat.card G / p) ∧
      (orderOf x = 0 → {M : Subgroup G | IsCoatom M}.Infinite)) := by
  refine ⟨⟨not_cyclic_QC, coatom_QC, mem_K0, K0, (coatom_QC _).2 rfl,
    fun M hM => (coatom_QC M).1 hM⟩, fun G _ => cyclic_of_unique_coatom G, ?_, ?_⟩
  · intro G _ _ p k hp hk hcard
    let _ : CommGroup G := IsCyclic.commGroup
    obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := G)
    have hx' : zpowers x = ⊤ := eq_top_iff.2 fun z _ => hx z
    have ho : orderOf x = p ^ k := by
      rw [← Nat.card_zpowers, hx', Subgroup.card_top, hcard]
    have hd : p ∣ orderOf x := ho ▸ dvd_pow_self p (by omega)
    refine ⟨zpowers (x ^ p), (coatom_cyclic x hx' _).2 ⟨p, hp, hd, rfl⟩, fun M hM => ?_⟩
    obtain ⟨q, hq, hqd, rfl⟩ := (coatom_cyclic x hx' M).1 hM
    rw [ho] at hqd
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)]
  · intro G _ x hx
    have ho : orderOf x = Nat.card G := by
      rw [← Nat.card_zpowers, hx, Subgroup.card_top]
    refine ⟨coatom_cyclic x hx, fun p hp hd h0 => ?_, fun h0 => ?_⟩
    · rw [Nat.card_zpowers, orderOf_pow_of_dvd hp.ne_zero (ho ▸ hd), ho]
    · have inj : Set.InjOn (fun p : ℕ => zpowers (x ^ p)) {p | p.Prime} := by
        intro p hp q hq e
        by_contra hne
        have h1 : x ^ p ∈ zpowers (x ^ q) := by
          have e' : zpowers (x ^ p) = zpowers (x ^ q) := e
          rw [← e']
          exact mem_zpowers _
        have hc : IsCoprime (p : ℤ) (q : ℤ) :=
          Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
        refine not_mem_zpowers_pow x q hq (h0 ▸ dvd_zero _)
          (mem_of_coprime_zpow _ x hc ?_ ?_)
        · rw [zpow_natCast]; exact h1
        · rw [zpow_natCast]; exact mem_zpowers _
      refine (Nat.infinite_setOfPred_prime.image inj).mono ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (coatom_cyclic x hx _).2 ⟨p, hp, h0 ▸ dvd_zero _, rfl⟩

/-! ## Exercise 10 -/

open Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Prufer in
lemma prufer_witness :
    ∃ (G : Type) (_ : CommGroup G), Infinite G ∧ ∀ H : Subgroup G, H ≠ ⊤ → Finite H := by
  refine ⟨Multiplicative (prufer two), inferInstance, ?_, fun H hH => ?_⟩
  · have : Infinite (prufer two) := by
      by_contra h
      rw [not_infinite_iff_finite] at h
      exact not_injective_infinite_finite (P two) (P_strictMono (p := two)).injective
    exact inferInstanceAs (Infinite (prufer two))
  · have hH' : Subgroup.toAddSubgroup' H ≠ ⊤ := by
      intro e
      refine hH (eq_top_iff.2 fun x _ => ?_)
      have : Multiplicative.toAdd x ∈ Subgroup.toAddSubgroup' H := e ▸ AddSubgroup.mem_top _
      exact this
    obtain ⟨m, hm⟩ := proper_eq_P _ hH'
    have : Finite (P two m) := Nat.finite_of_card_ne_zero (by
      rw [card_P]
      exact pow_ne_zero _ two.2.ne_zero)
    have : Finite (Subgroup.toAddSubgroup' H) := by
      rw [hm]
      exact this
    exact this

/-- A maximal normal subgroup. -/
def MaxNormal {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊤ ∧ ∀ N : Subgroup G, N.Normal → M < N → N = ⊤

/-- `x.grp.order.zorn.10.solution`. -/
theorem zorn10 :
    -- (a) false
    (¬ ∀ (G : Type) [Group G] [Nontrivial G], ∃ M : Subgroup G, MaxNormal M) ∧
    -- (b) true
    (∀ (G : Type u) [Group G] (M : Subgroup G) [M.Normal], IsCoatom M → M.index.Prime) ∧
    -- (c) false
    (¬ ∀ (G : Type) [Group G] [Infinite G], ∃ H : Subgroup G, H ≠ ⊤ ∧ Infinite H) ∧
    -- (d) false
    (¬ ∀ (G : Type) [Group G] [Nontrivial G],
      ∃ H : Subgroup G, H ≠ ⊥ ∧ ∀ K : Subgroup G, K ≠ ⊥ → K ≤ H → K = H) ∧
    -- (e) true
    (∀ (G : Type u) [Group G] [Nontrivial G], Group.FG G →
      ∃ (M : Subgroup G) (_ : M.Normal), IsSimpleGroup (G ⧸ M)) ∧
    -- (f) false, by the trivial group; true for nontrivial groups
    ((∀ H : Subgroup PUnit.{1}, ¬ H ≠ ⊤) ∧ (¬ ∃ M : Subgroup PUnit.{1}, IsCoatom M) ∧
      ¬ ∀ (G : Type) [Group G],
        (∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C → (∀ H ∈ C, H ≠ ⊤) →
          ∃ U : Subgroup G, U ≠ ⊤ ∧ ∀ H ∈ C, H ≤ U) → ∃ M : Subgroup G, IsCoatom M) ∧
    (∀ (G : Type u) [Group G] [Nontrivial G],
      (∀ C : Set (Subgroup G), C.Nonempty → IsChain (· ≤ ·) C → (∀ H ∈ C, H ≠ ⊤) →
        ∃ U : Subgroup G, U ≠ ⊤ ∧ ∀ H ∈ C, H ≤ U) → ∃ M : Subgroup G, IsCoatom M) := by
  have triv : ∀ H : Subgroup PUnit.{1}, ¬ H ≠ ⊤ := fun H h =>
    h (Subsingleton.elim _ _)
  have nocoatom : ¬ ∃ M : Subgroup PUnit.{1}, IsCoatom M := fun ⟨M, hM⟩ => triv M hM.1
  refine ⟨?_, fun G _ M _ hM => prime_index M hM, ?_, zorn03.{0}.2.2.2.1, ?_,
    ⟨triv, nocoatom, ?_⟩, ?_⟩
  · intro h
    obtain ⟨M, hMn, hMt, hM⟩ := h (Multiplicative ℚ)
    have co : IsCoatom M := ⟨hMt, fun N hN => hM N inferInstance hN⟩
    obtain ⟨p, hp, hpow⟩ := pow_mem_of_coatom M co
    refine hMt (eq_top_iff.2 fun g _ => ?_)
    have := hpow (Multiplicative.ofAdd (g.toAdd / p))
    have e : (Multiplicative.ofAdd (g.toAdd / (p : ℚ))) ^ p = g := by
      apply Multiplicative.toAdd.injective
      have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      field_simp
    rwa [e] at this
  · intro h
    obtain ⟨G, _, hinf, hfin⟩ := prufer_witness
    obtain ⟨H, hH, hHinf⟩ := h G
    have := hfin H hH
    exact not_finite H
  · intro G _ _ hG
    exact (Arche.Lessons.GroupProofs.Order.MaximalSubgroups.maximal_normal_and_simple_quotient
      G hG).2 inferInstance
  · intro h
    refine nocoatom (h PUnit fun C hne _ hC => ?_)
    obtain ⟨H, hH⟩ := hne
    exact absurd (hC H hH) (triv H)
  · intro G _ _ hchain
    obtain ⟨M, _, hM⟩ := zorn_le_nonempty₀ {H : Subgroup G | H ≠ ⊤} (by
      intro C hC hc H0 hH0
      obtain ⟨U, hU, hle⟩ := hchain C ⟨H0, hH0⟩ hc fun H hH => hC hH
      exact ⟨U, hU, hle⟩) ⊥ bot_ne_top
    refine ⟨M, hM.prop, fun N hN => ?_⟩
    by_contra h
    exact hN.not_ge (hM.le_of_ge h hN.le)

end Arche.Lessons.Sol.L2.B38
