import Mathlib
import Arche.Lessons.Actions.FactorialIndex
import Arche.Lessons.Permutations.AutOfSn
import Arche.Lessons.Permutations.SymmetricNormal
import Arche.Lessons.Catalogue.Actions.SimpleGroupIndex

/-! Worked solutions of the exercises on the `n!` theorem (`x.grp.actions.n-factorial.*`). -/

namespace Arche.Lessons.Sol.L3.B11

open Equiv MulAction Subgroup

/-- In a simple group, the order divides `[G : H]!` for a proper subgroup `H` of finite index. -/
lemma simple_card_dvd {G : Type*} [Group G] [IsSimpleGroup G] (H : Subgroup G) [H.FiniteIndex]
    (hH : H ≠ ⊤) : Nat.card G ∣ H.index.factorial := by
  have core : H.normalCore = ⊥ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right ?_
    intro h
    exact hH (top_le_iff.mp (h ▸ H.normalCore_le))
  obtain ⟨_, _, _, _, _, _, fin⟩ := Arche.Lessons.Actions.FactorialIndex.act H
  have d := (fin inferInstance).2.2.2.1
  rwa [core, index_bot] at d

/-- Atom: `x.grp.actions.n-factorial.05.solution`. -/
theorem primeIndexInSimple {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (p : ℕ) (hp : p.Prime) (h : H.index = p) :
    ¬ p ^ 2 ∣ Nat.card G ∧ p ∣ Nat.card G ∧
      ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p := by
  have ne : H ≠ ⊤ := by
    intro e
    rw [e, index_top] at h
    exact hp.one_lt.ne h
  have d := simple_card_dvd H ne
  rw [h] at d
  refine ⟨?_, h ▸ H.index_dvd_card, fun q hq hqG => (hq.dvd_factorial).mp (hqG.trans d)⟩
  intro h2
  have d2 := h2.trans d
  rw [← Nat.mul_factorial_pred hp.ne_zero, pow_two] at d2
  have := Nat.dvd_of_mul_dvd_mul_left hp.pos d2
  have := (hp.dvd_factorial).mp this
  have := hp.pos
  omega

/-! ### Exercise 8 -/

/-- Atom: `x.grp.actions.n-factorial.08.solution`. -/
theorem findTheFlaw :
    (∀ (G : Type*) [Group G] (H : Subgroup G), Nat.card G = 12 → H.index = 3 →
      (∃ f : G →* Perm (G ⧸ H), f.ker = H.normalCore) ∧
      H.normalCore.index ∣ 6 ∧
      H.normalCore.index = 3 * H.normalCore.relIndex H ∧
      H.normalCore.relIndex H ∣ 2 ∧
      H.normalCore.relIndex H ∣ 4 ∧
      (Nat.card H.normalCore = 4 ∨ Nat.card H.normalCore = 2)) ∧
    (∀ d : ℕ, d ∣ 2 → (∀ q : ℕ, q.Prime → q < 3 → ¬ q ∣ d) → d = 1) ∧
    (∃ K : Subgroup (DihedralGroup 6), Nat.card (DihedralGroup 6) = 12 ∧
      (K : Set (DihedralGroup 6)) =
        {1, DihedralGroup.r 3, DihedralGroup.sr 0, DihedralGroup.sr 3} ∧
      K.index = 3 ∧ (K.normalCore : Set (DihedralGroup 6)) = {1, DihedralGroup.r 3} ∧
      K.normalCore.relIndex K = 2 ∧ ¬ K.Normal) ∧
    (∃ V : Subgroup (alternatingGroup (Fin 4)), Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      Nat.card V = 4 ∧ V.index = 3 ∧ V.Normal) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ H hG h3
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hH : Nat.card H = 4 := by
      have := H.card_mul_index
      rw [h3, hG] at this
      omega
    obtain ⟨_, hk, _, _, _, _, fin⟩ := Arche.Lessons.Actions.FactorialIndex.act H
    have d6 := (fin inferInstance).2.2.2.1
    rw [h3] at d6
    have d6' : H.normalCore.index ∣ 6 := d6
    have mul : H.normalCore.index = 3 * H.normalCore.relIndex H := by
      rw [← h3, mul_comm]
      exact (relIndex_mul_index H.normalCore_le).symm
    have d2 : H.normalCore.relIndex H ∣ 2 := by
      rw [mul] at d6'
      exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by norm_num) d6'
    have d4 : H.normalCore.relIndex H ∣ 4 := by
      rw [← hH]
      exact (H.normalCore.subgroupOf H).index_dvd_card
    refine ⟨⟨_, hk⟩, d6', mul, d2, d4, ?_⟩
    have c := H.normalCore.card_mul_index
    rw [hG, mul] at c
    have r : H.normalCore.relIndex H = 1 ∨ H.normalCore.relIndex H = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp d2
    rcases r with r | r <;> rw [r] at c <;> omega
  · intro d hd hq
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact h
    · exact absurd (show 2 ∣ d by rw [h]) (hq 2 Nat.prime_two (by norm_num))
  · let K : Subgroup (DihedralGroup 6) :=
      { carrier := {1, DihedralGroup.r 3, DihedralGroup.sr 0, DihedralGroup.sr 3}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
        inv_mem' := by
          intro a ha
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
          rcases ha with rfl | rfl | rfl | rfl <;> decide }
    have hG : Nat.card (DihedralGroup 6) = 12 := by
      rw [DihedralGroup.nat_card]
    have memK : ∀ g, g ∈ K ↔ g = 1 ∨ g = DihedralGroup.r 3 ∨ g = DihedralGroup.sr 0 ∨
        g = DihedralGroup.sr 3 := fun g => by
      change g ∈ ({1, DihedralGroup.r 3, DihedralGroup.sr 0, DihedralGroup.sr 3} :
        Set (DihedralGroup 6)) ↔ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hK : Nat.card K = 4 := by
      have e : (K : Set (DihedralGroup 6)) =
          (({1, DihedralGroup.r 3, DihedralGroup.sr 0, DihedralGroup.sr 3} :
            Finset (DihedralGroup 6)) : Set (DihedralGroup 6)) := by
        simp only [Finset.coe_insert, Finset.coe_singleton]
        rfl
      change Nat.card (K : Set (DihedralGroup 6)) = 4
      rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
    have hi : K.index = 3 := by
      have := K.card_mul_index
      rw [hK, hG] at this
      omega
    have core : ∀ g, g ∈ K.normalCore ↔ g = 1 ∨ g = DihedralGroup.r 3 := by
      intro g
      constructor
      · intro hg
        have h1 := (memK _).mp (hg 1)
        have h2 := (memK _).mp (hg (DihedralGroup.r 1))
        simp only [one_mul, inv_one, mul_one] at h1
        rcases h1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · subst h; exact absurd h2 (by decide)
        · subst h; exact absurd h2 (by decide)
      · rintro (rfl | rfl) b
        · simp
        · rw [memK]
          revert b
          decide
    have coreSet : (K.normalCore : Set (DihedralGroup 6)) = {1, DihedralGroup.r 3} := by
      ext g
      simp only [SetLike.mem_coe, core, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hc : Nat.card K.normalCore = 2 := by
      change Nat.card (K.normalCore : Set (DihedralGroup 6)) = 2
      rw [coreSet, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
    have rel : K.normalCore.relIndex K = 2 := by
      have c := K.normalCore.card_mul_index
      have m := relIndex_mul_index K.normalCore_le
      rw [hc, hG] at c
      rw [hi] at m
      omega
    refine ⟨K, hG, rfl, hi, coreSet, rel, ?_⟩
    intro hn
    rw [K.normalCore_eq_self, relIndex_self] at rel
    omega
  · have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      rfl
    have hn : Nat.card (Fin 4) = 4 := Nat.card_fin 4
    have hc := alternatingGroup.kleinFour_card_of_card_eq_four hn
    refine ⟨alternatingGroup.kleinFour (Fin 4), hA, hc, ?_,
      alternatingGroup.normal_kleinFour hn⟩
    have := (alternatingGroup.kleinFour (Fin 4)).card_mul_index
    rw [hc, hA] at this
    omega

/-! ### Exercise 12 -/

lemma alternating_no_small_index (n : ℕ) (hn : 5 ≤ n) (H : Subgroup (alternatingGroup (Fin n)))
    (h1 : 1 < H.index) (h2 : H.index < n) : False := by
  have : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  have ne : H ≠ ⊤ := by
    intro e
    rw [e, index_top] at h1
    omega
  have d := simple_card_dvd H ne
  have le := Nat.le_of_dvd (Nat.factorial_pos _) d
  have le2 : H.index.factorial ≤ (n - 1).factorial := Nat.factorial_le (by omega)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have two : 2 * Nat.card (alternatingGroup (Fin n)) = n * (n - 1).factorial := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin,
      Nat.mul_factorial_pred (by omega)]
  have big : 5 * (n - 1).factorial ≤ n * (n - 1).factorial := Nat.mul_le_mul_right _ hn
  have := Nat.factorial_pos (n - 1)
  omega

lemma symmetric_small_index (n : ℕ) (hn : 5 ≤ n) (H : Subgroup (Perm (Fin n)))
    (h1 : 1 < H.index) (h2 : H.index < n) : H = alternatingGroup (Fin n) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  set A := alternatingGroup (Fin n) with hA
  have A2 : A.index = 2 := alternatingGroup.index_eq_two
  have h0 : H.relIndex ⊤ ≠ 0 := by rw [relIndex_top_right]; omega
  have le : H.relIndex A ≤ H.index := by
    have := relIndex_le_of_le_right (H := H) (le_top : A ≤ ⊤) h0
    rwa [relIndex_top_right] at this
  have pos : H.relIndex A ≠ 0 := fun e =>
    h0 (relIndex_eq_zero_of_le_right (le_top : A ≤ ⊤) e)
  have one : H.relIndex A = 1 := by
    by_contra c
    exact alternating_no_small_index n hn (H.subgroupOf A)
      (show 1 < H.relIndex A by omega) (show H.relIndex A < n by omega)
  have AH : A ≤ H := relIndex_eq_one.mp one
  have dv : H.index ∣ 2 := A2 ▸ index_dvd_of_le AH
  have two : H.index = 2 := by
    have := Nat.le_of_dvd (by norm_num) dv
    omega
  have m := relIndex_mul_index AH
  rw [two, A2] at m
  have : A.relIndex H = 1 := by omega
  exact le_antisymm (relIndex_eq_one.mp this) AH

/-- Atom: `x.grp.actions.n-factorial.12.solution`. -/
theorem noSmallIndexSubgroups :
    (∀ H : Subgroup (alternatingGroup (Fin 5)), H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4) ∧
    (∀ n, 5 ≤ n → ∀ H : Subgroup (alternatingGroup (Fin n)), ¬ (1 < H.index ∧ H.index < n)) ∧
    (∀ n, 5 ≤ n → (alternatingGroup (Fin n)).index = 2 ∧
      ∀ H : Subgroup (Perm (Fin n)), 1 < H.index → H.index < n → H = alternatingGroup (Fin n)) ∧
    (∃ H : Subgroup (alternatingGroup (Fin 4)), H.index = 3 ∧ H.Normal) ∧
    (∃ H : Subgroup (Perm (Fin 4)), H.index = 3 ∧ H ≠ alternatingGroup (Fin 4)) := by
  refine ⟨?_, fun n hn H h => alternating_no_small_index n hn H h.1 h.2, ?_, ?_, ?_⟩
  · intro H
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      exact alternating_no_small_index 5 le_rfl H (by omega) (by omega)
  · intro n hn
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact ⟨alternatingGroup.index_eq_two, symmetric_small_index n hn⟩
  · have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      rfl
    have hn : Nat.card (Fin 4) = 4 := Nat.card_fin 4
    have hc := alternatingGroup.kleinFour_card_of_card_eq_four hn
    refine ⟨alternatingGroup.kleinFour (Fin 4), ?_, alternatingGroup.normal_kleinFour hn⟩
    have := (alternatingGroup.kleinFour (Fin 4)).card_mul_index
    rw [hc, hA] at this
    omega
  · have card : Nat.card (Perm (Fin 4)) = 24 := by
      rw [Nat.card_perm, Nat.card_fin]
      rfl
    obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := Perm (Fin 4)) 2 (n := 3)
      (by rw [card]; norm_num)
    have hS' : Nat.card S = 8 := by rw [hS]; norm_num
    have hi : S.index = 3 := by
      have := S.card_mul_index
      rw [hS', card] at this
      omega
    refine ⟨S, hi, ?_⟩
    intro e
    have : (alternatingGroup (Fin 4)).index = 2 := alternatingGroup.index_eq_two
    rw [← e] at this
    omega

/-! ### Exercise 13 -/

lemma sign_translation {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    Perm.sign (Equiv.mulLeft g) = (-1) ^ (Fintype.card G + Fintype.card G / orderOf g) := by
  by_cases hg : g = 1
  · subst hg
    have e : Equiv.mulLeft (1 : G) = 1 := by
      ext x; simp
    rw [e, map_one, orderOf_one, Nat.div_one, Even.neg_one_pow ⟨_, rfl⟩]
  set p : Perm G := Equiv.mulLeft g with hp
  have pow : ∀ (j : ℕ) (x : G), (p ^ j) x = g ^ j * x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro x
      rw [pow_succ, Perm.mul_apply, ih, pow_succ, mul_assoc]
      rfl
  have moves : ∀ x, p x ≠ x := by
    intro x h
    change g * x = x at h
    exact hg (mul_eq_right.mp h)
  have supp : p.supportFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Perm.mem_supportFinset_iff.mpr (moves x)
  have all : ∀ m ∈ p.cycleType, m = orderOf g := by
    intro m hm
    rw [Perm.cycleType_def, Multiset.mem_map] at hm
    obtain ⟨c, hc, rfl⟩ := hm
    have hc' : c ∈ p.cycleFactorsFinset := hc
    obtain ⟨cyc, agree⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc'
    change c.supportFinset.card = orderOf g
    rw [← cyc.orderOf]
    obtain ⟨x, hx⟩ : c.supportFinset.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, Ne, Perm.supportFinset_eq_empty_iff]
      exact cyc.ne_one
    have cp : c = p.cycleOf x := Perm.cycle_is_cycleOf hx hc'
    have key : ∀ j : ℕ, c ^ j = 1 ↔ g ^ j = 1 := by
      intro j
      have val : (c ^ j) x = g ^ j * x := by
        rw [cp, Perm.cycleOf_pow_apply_self, pow]
      constructor
      · intro h
        rw [h] at val
        exact mul_eq_right.mp val.symm
      · intro h
        rw [cyc.pow_eq_one_iff' (Perm.mem_supportFinset_iff.mp hx), val, h, one_mul]
    exact orderOf_eq_orderOf_iff.mpr key
  have rep : p.cycleType = Multiset.replicate p.cycleType.card (orderOf g) :=
    Multiset.eq_replicate_card.mpr all
  have total : p.cycleType.sum = Fintype.card G := by
    rw [Perm.sum_cycleType, supp, Finset.card_univ]
  have count : p.cycleType.card = Fintype.card G / orderOf g := by
    have : p.cycleType.card * orderOf g = Fintype.card G := by
      rw [← total]
      conv_rhs => rw [rep]
      rw [Multiset.sum_replicate, smul_eq_mul]
    rw [← this, Nat.mul_div_cancel _ (orderOf_pos g)]
  rw [Perm.sign_of_cycleType, total, count]

/-- The sign of left translation, as a homomorphism. -/
def translationSign (G : Type*) [Group G] [Fintype G] [DecidableEq G] : G →* ℤˣ :=
  Perm.sign.comp (MulAction.toPermHom G G)

lemma translationSign_apply {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    translationSign G g = Perm.sign (Equiv.mulLeft g) := by
  change Perm.sign (MulAction.toPermHom G G g) = _
  congr 1

lemma translationSign_twelve {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (h : Fintype.card G = 12) (g : G) : translationSign G g = -1 ↔ 4 ∣ orderOf g := by
  rw [translationSign_apply, sign_translation, h]
  have d : orderOf g ∣ 12 := h ▸ orderOf_dvd_card
  have le := Nat.le_of_dvd (by norm_num) d
  have pos := orderOf_pos g
  generalize orderOf g = k at d le pos
  interval_cases k <;> first | decide | omega

lemma index_two_of_onto {G : Type*} [Group G] (ε : G →* ℤˣ) (g : G) (h : ε g = -1) :
    ε.ker.index = 2 := by
  have onto : Function.Surjective ε := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨g, h⟩
  rw [index_ker, ε.range_eq_top_of_surjective onto, card_top, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

/-- Atom: `x.grp.actions.n-factorial.13.solution`. -/
theorem translationParity :
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ), Odd m →
      Fintype.card G = 2 * m →
      (∃ t : G, orderOf t = 2) ∧
      (∀ t : G, orderOf t = 2 → Perm.sign (Equiv.mulLeft t) = -1) ∧
      (∃ N : Subgroup G, (∀ g, g ∈ N ↔ Perm.sign (Equiv.mulLeft g) = 1) ∧ N.Normal ∧
        N.index = 2) ∧
      (1 < m → ¬ IsSimpleGroup G) ∧
      (IsSimpleGroup G → Nat.card G = 2)) ∧
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g : G),
      Perm.sign (Equiv.mulLeft g) =
        (-1) ^ ((orderOf g - 1) * (Fintype.card G / orderOf g))) ∧
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], Fintype.card G = 12 →
      (∀ g : G, Perm.sign (Equiv.mulLeft g) = -1 ↔ 4 ∣ orderOf g) ∧
      ((∃ g : G, 4 ∣ orderOf g) → ∃ N : Subgroup G,
        (∀ g, g ∈ N ↔ Perm.sign (Equiv.mulLeft g) = 1) ∧ N.Normal ∧ N.index = 2) ∧
      ((∀ g : G, ¬ 4 ∣ orderOf g) → ∀ g : G, Perm.sign (Equiv.mulLeft g) = 1)) ∧
    (Nat.card (Multiplicative (ZMod 12)) = 12 ∧
      ∃ g : Multiplicative (ZMod 12), 4 ∣ orderOf g) ∧
    (Nat.card (QuaternionGroup 3) = 12 ∧ ∃ g : QuaternionGroup 3, orderOf g = 4) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∀ g : alternatingGroup (Fin 4), g ^ 6 = 1) ∧
      ∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧ (∀ g : DihedralGroup 6, g ^ 6 = 1) ∧
      ∃ H : Subgroup (DihedralGroup 6),
        (H : Set (DihedralGroup 6)) = Set.range DihedralGroup.r ∧ H.index = 2) ∧
    (Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 6)) = 12 ∧
      ∀ g : Multiplicative (ZMod 2) × Multiplicative (ZMod 6), g ^ 6 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ _ m hm hG
    have m0 : 0 < m := hm.pos
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card (G := G) 2 (hG ▸ dvd_mul_right 2 m)
    have odd : ∀ t : G, orderOf t = 2 → Perm.sign (Equiv.mulLeft t) = -1 := by
      intro t ht
      rw [sign_translation, ht, hG, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      exact Odd.neg_one_pow (Even.add_odd ⟨m, two_mul m⟩ hm)
    have eps : translationSign G t = -1 := by rw [translationSign_apply]; exact odd t ht
    have idx := index_two_of_onto _ t eps
    have notSimple : 1 < m → ¬ IsSimpleGroup G := by
      intro h1 hs
      have c := (translationSign G).ker.card_mul_index
      rw [idx, Nat.card_eq_fintype_card (α := G), hG] at c
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (translationSign G).ker with e | e
      · rw [e, card_bot] at c
        omega
      · rw [e, index_top] at idx
        omega
    refine ⟨⟨t, ht⟩, odd, ⟨(translationSign G).ker, ?_, inferInstance, idx⟩, notSimple, ?_⟩
    · intro g
      rw [MonoidHom.mem_ker, translationSign_apply]
    · intro hs
      rw [Nat.card_eq_fintype_card, hG]
      by_contra c
      exact notSimple (by omega) hs
  · intro G _ _ _ g
    rw [sign_translation]
    have k := orderOf_pos g
    have d : orderOf g ∣ Fintype.card G := orderOf_dvd_card
    obtain ⟨q, hq⟩ := d
    rw [hq, Nat.mul_div_cancel_left _ k]
    have e : orderOf g * q + q = (orderOf g - 1) * q + 2 * q := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
      rw [hj, Nat.succ_sub_one, Nat.succ_mul]
      ring
    rw [e, pow_add, pow_mul (-1 : ℤˣ) 2 q, neg_one_sq, one_pow, mul_one]
  · intro G _ _ _ hG
    refine ⟨fun g => ?_, ?_, ?_⟩
    · rw [← translationSign_apply]
      exact translationSign_twelve hG g
    · rintro ⟨g, hg⟩
      refine ⟨(translationSign G).ker, fun x => ?_, inferInstance,
        index_two_of_onto _ g ((translationSign_twelve hG g).mpr hg)⟩
      rw [MonoidHom.mem_ker, translationSign_apply]
    · intro h g
      rw [← translationSign_apply]
      rcases Int.units_eq_one_or (translationSign G g) with e | e
      · exact e
      · exact absurd ((translationSign_twelve hG g).mp e) (h g)
  · refine ⟨by simp, Multiplicative.ofAdd (1 : ZMod 12), ?_⟩
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    norm_num
  · refine ⟨?_, QuaternionGroup.xa 0, QuaternionGroup.orderOf_xa 0⟩
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      rfl
    have six : ∀ g : alternatingGroup (Fin 4), g ^ 6 = 1 := by decide
    refine ⟨hA, six, ?_⟩
    intro H h2
    have sq : ∀ g : alternatingGroup (Fin 4), g ^ 2 ∈ H := fun g => sq_mem_of_index_two h2 g
    -- every element of order three is a square, so `H` contains all eight of them
    have three : ∀ g : alternatingGroup (Fin 4), g ^ 3 = 1 → g ∈ H := by
      intro g hg
      have e : (g ^ 2) ^ 2 = g := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, hg, one_mul]
      rw [← e]
      exact sq _
    let S : Finset (alternatingGroup (Fin 4)) := Finset.univ.filter (fun g => g ^ 3 = 1)
    have S9 : S.card = 9 := by decide
    have sub : (S : Set (alternatingGroup (Fin 4))) ⊆ (H : Set (alternatingGroup (Fin 4))) := by
      intro g hg
      exact three g (Finset.mem_filter.mp hg).2
    have le := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_coe_finset, S9, ← Nat.card_coe_set_eq] at le
    have c := H.card_mul_index
    rw [h2, hA] at c
    change 9 ≤ Nat.card H at le
    omega
  · have hD : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
    refine ⟨hD, by decide, ?_⟩
    let R : Subgroup (DihedralGroup 6) :=
      { carrier := Set.range DihedralGroup.r
        one_mem' := ⟨0, rfl⟩
        mul_mem' := by
          rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
          exact ⟨i + j, (DihedralGroup.r_mul_r i j).symm⟩
        inv_mem' := by
          rintro _ ⟨i, rfl⟩
          exact ⟨-i, rfl⟩ }
    refine ⟨R, rfl, ?_⟩
    have hR : Nat.card R = 6 := by
      change Nat.card (Set.range (DihedralGroup.r : ZMod 6 → DihedralGroup 6)) = 6
      rw [Nat.card_range_of_injective (fun a b h => DihedralGroup.r.inj h), Nat.card_zmod]
    have := R.card_mul_index
    rw [hR, hD] at this
    omega
  · refine ⟨by simp, by decide⟩

/-! ### Exercise 14 -/

lemma card_A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  rfl

lemma A5_simple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
  alternatingGroup.isSimpleGroup (by simp)

lemma cyclic_simple_index (p : ℕ) [Fact p.Prime] (G : Type*) [Group G]
    (e : G ≃* Multiplicative (ZMod p)) :
    IsSimpleGroup G ∧ ∃ H : Subgroup G, H.index = p := by
  have c : Nat.card G = p := by
    rw [Nat.card_congr e.toEquiv]
    simp
  exact ⟨isSimpleGroup_of_prime_card c, ⊥, by rw [index_bot, c]⟩

lemma iso_cyclic (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (c : Nat.card G = p) :
    Nonempty (G ≃* Multiplicative (ZMod p)) :=
  ⟨mulEquivOfPrimeCardEq (p := p) c (by simp)⟩

/-- A simple group with a subgroup of index `n > 1` is finite, `n` divides its order, its order
divides `n!`, and if it has more than two elements it embeds in `A_n`. -/
lemma simple_index (G : Type*) [Group G] [IsSimpleGroup G] (H : Subgroup G) (n : ℕ)
    (h : H.index = n) (hn : 1 < n) :
    Finite G ∧ n ∣ Nat.card G ∧ Nat.card G ∣ n.factorial ∧
      (2 < Nat.card G → ∃ L : Subgroup (alternatingGroup (Fin n)), Nonempty (G ≃* L)) := by
  have : H.FiniteIndex := ⟨by omega⟩
  have ne : H ≠ ⊤ := by
    intro e
    rw [e, index_top] at h
    omega
  have d := simple_card_dvd H ne
  rw [h] at d
  have fin : Finite G := Nat.finite_of_card_ne_zero
    (ne_zero_of_dvd_ne_zero (Nat.factorial_pos _).ne' d)
  refine ⟨fin, h ▸ H.index_dvd_card, d, fun big => ?_⟩
  have big' : 2 < ENat.card G := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast big
  have r := (Arche.Lessons.Catalogue.Actions.SimpleGroupIndex.intersectWithEvenPermutations
    big' H (by omega)).1
  subst h
  exact r

lemma not_simple_four (G : Type*) [Group G] [Finite G] [IsSimpleGroup G] (c : Nat.card G = 4) :
    False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have comm : IsMulCommutative G :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [c]; norm_num)
  have : ∀ a b : G, a * b = b * a := comm.is_comm.comm
  let _ : CommGroup G := { ‹Group G› with mul_comm := this }
  have := IsSimpleGroup.prime_card (α := G)
  rw [c] at this
  exact absurd this (by decide)

/-- Atom: `x.grp.actions.n-factorial.14.solution`. -/
theorem simpleWithSmallIndex (G : Type*) [Group G] :
    ((IsSimpleGroup G ∧ ∃ H : Subgroup G, H.index = 2) ↔
      Nonempty (G ≃* Multiplicative (ZMod 2))) ∧
    ((IsSimpleGroup G ∧ ∃ H : Subgroup G, H.index = 3) ↔
      Nonempty (G ≃* Multiplicative (ZMod 3))) ∧
    ¬ (IsSimpleGroup G ∧ ∃ H : Subgroup G, H.index = 4) ∧
    ((IsSimpleGroup G ∧ ∃ H : Subgroup G, H.index = 5) ↔
      Nonempty (G ≃* Multiplicative (ZMod 5)) ∨ Nonempty (G ≃* alternatingGroup (Fin 5))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨⟨?_, fun ⟨e⟩ => cyclic_simple_index 2 G e⟩,
    ⟨?_, fun ⟨e⟩ => cyclic_simple_index 3 G e⟩, ?_, ⟨?_, ?_⟩⟩
  · rintro ⟨hs, H, h⟩
    obtain ⟨fin, d1, d2, _⟩ := simple_index G H 2 h (by norm_num)
    have d2' : Nat.card G ∣ 2 := d2
    exact iso_cyclic 2 G (Nat.dvd_antisymm d2' d1)
  · rintro ⟨hs, H, h⟩
    obtain ⟨fin, d1, d2, _⟩ := simple_index G H 3 h (by norm_num)
    have d6 : Nat.card G ∣ 6 := d2
    have pos : 0 < Nat.card G := Nat.card_pos
    have le := Nat.le_of_dvd (by norm_num) d6
    have c : Nat.card G = 3 ∨ Nat.card G = 6 := by omega
    rcases c with c | c
    · exact iso_cyclic 3 G c
    · exfalso
      obtain ⟨_, _, _, emb⟩ := simple_index G H 3 h (by norm_num)
      obtain ⟨L, ⟨e⟩⟩ := emb (by omega)
      have l := L.card_subgroup_dvd_card
      rw [← Nat.card_congr e.toEquiv, c, nat_card_alternatingGroup, Nat.card_fin] at l
      exact absurd l (by decide)
  · rintro ⟨hs, H, h⟩
    obtain ⟨fin, d1, d2, emb⟩ := simple_index G H 4 h (by norm_num)
    have pos : 0 < Nat.card G := Nat.card_pos
    have le := Nat.le_of_dvd pos d1
    obtain ⟨L, ⟨e⟩⟩ := emb (by omega)
    have l := L.card_subgroup_dvd_card
    have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      rfl
    rw [← Nat.card_congr e.toEquiv, hA] at l
    have le12 := Nat.le_of_dvd (by norm_num) l
    have c : Nat.card G = 4 ∨ Nat.card G = 12 := by
      obtain ⟨k, hk⟩ := d1
      have l' : 4 * k ∣ 4 * 3 := hk ▸ l
      rcases (Nat.dvd_prime Nat.prime_three).mp
        (Nat.dvd_of_mul_dvd_mul_left (show 0 < 4 by norm_num) l') with r | r
      · exact Or.inl (by rw [hk, r])
      · exact Or.inr (by rw [hk, r])
    rcases c with c | c
    · exact not_simple_four G c
    · have top : L = ⊤ := eq_top_of_card_eq L (by
        rw [← Nat.card_congr e.toEquiv, c, hA])
      let f : G ≃* alternatingGroup (Fin 4) :=
        e.trans ((MulEquiv.subgroupCongr top).trans topEquiv)
      have : IsSimpleGroup (alternatingGroup (Fin 4)) := f.symm.isSimpleGroup
      have hn : Nat.card (Fin 4) = 4 := Nat.card_fin 4
      have hc := alternatingGroup.kleinFour_card_of_card_eq_four hn
      have nV := alternatingGroup.normal_kleinFour hn
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
        (alternatingGroup.kleinFour (Fin 4)) with v | v
      · rw [v, card_bot] at hc
        omega
      · rw [v, card_top, hA] at hc
        omega
  · rintro ⟨hs, H, h⟩
    obtain ⟨fin, d1, _, emb⟩ := simple_index G H 5 h (by norm_num)
    have pos : 0 < Nat.card G := Nat.card_pos
    have le := Nat.le_of_dvd pos d1
    obtain ⟨L, ⟨e⟩⟩ := emb (by omega)
    have l := L.card_subgroup_dvd_card
    have cL : Nat.card L = Nat.card G := (Nat.card_congr e.toEquiv).symm
    rw [cL, card_A5] at l
    have idx := L.card_mul_index
    rw [cL, card_A5] at idx
    have small : ¬ (1 < L.index ∧ L.index < 5) := fun c =>
      alternating_no_small_index 5 le_rfl L c.1 c.2
    have le60 := Nat.le_of_dvd (by norm_num) l
    have c : Nat.card G = 5 ∨ Nat.card G = 10 ∨ Nat.card G = 60 := by
      have : Nat.card G ∈ Nat.divisors 60 := Nat.mem_divisors.mpr ⟨l, by norm_num⟩
      rw [show Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} by decide] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with c | c | c | c | c | c | c | c | c | c | c | c
      all_goals first
        | omega
        | (exfalso; rw [c] at idx; apply small; omega)
    rcases c with c | c | c
    · exact Or.inl (iso_cyclic 5 G c)
    · exfalso
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (c ▸ by norm_num)
      have cz : Nat.card (zpowers x) = 5 := by rw [Nat.card_zpowers, hx]
      have iz := (zpowers x).card_mul_index
      rw [cz, c] at iz
      have i2 : (zpowers x).index = 2 := by omega
      have := normal_of_index_eq_two i2
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (zpowers x) with v | v
      · rw [v, card_bot] at cz
        omega
      · rw [v, index_top] at i2
        omega
    · have top : L = ⊤ := eq_top_of_card_eq L (by rw [cL, c, card_A5])
      exact Or.inr ⟨e.trans ((MulEquiv.subgroupCongr top).trans topEquiv)⟩
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact cyclic_simple_index 5 G e
    · have := A5_simple
      refine ⟨e.isSimpleGroup, ?_⟩
      let S := stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)
      have : IsPretransitive (alternatingGroup (Fin 5)) (Fin 5) := ⟨fun x y => by
        have key : ∀ x y : Fin 5, ∃ g : alternatingGroup (Fin 5), (g : Perm (Fin 5)) x = y := by
          decide
        exact key x y⟩
      have hS : S.index = 5 := by
        rw [index_stabilizer_of_transitive, Nat.card_fin]
      refine ⟨S.comap e.toMonoidHom, ?_⟩
      rw [index_comap_of_surjective S e.surjective, hS]

/-! ### Exercise 15 -/

/-- Atom: `x.grp.actions.n-factorial.15.solution`. -/
theorem indexThreeAndFive :
    (∀ (G : Type*) [Group G], (∀ g : G, ∃ x : G, x ^ 2 = g) →
      ∀ H : Subgroup G, H.index = 3 → H.Normal) ∧
    (∀ (G : Type*) [Group G], Odd (Nat.card G) → ∀ g : G, ∃ x : G, x ^ 2 = g) ∧
    ((∀ H : Subgroup (alternatingGroup (Fin 5)), H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4) ∧
      ∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H = 12 ∧ H.index = 5 ∧ ¬ H.Normal) ∧
    ¬ (∀ (G : Type) [Group G],
        (∀ H : Subgroup G, H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4) →
        ∀ H : Subgroup G, H.index = 5 → H.Normal) := by
  have small : ∀ H : Subgroup (alternatingGroup (Fin 5)),
      H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4 := noSmallIndexSubgroups.1
  have wit : ∃ H : Subgroup (alternatingGroup (Fin 5)),
      Nat.card H = 12 ∧ H.index = 5 ∧ ¬ H.Normal := by
    have : IsPretransitive (alternatingGroup (Fin 5)) (Fin 5) := ⟨fun x y => by
      have key : ∀ x y : Fin 5, ∃ g : alternatingGroup (Fin 5), (g : Perm (Fin 5)) x = y := by
        decide
      exact key x y⟩
    have := A5_simple
    let S := stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)
    have hS : S.index = 5 := by
      rw [index_stabilizer_of_transitive, Nat.card_fin]
    have c := S.card_mul_index
    rw [hS, card_A5] at c
    refine ⟨S, by omega, hS, fun hn => ?_⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal S with v | v
    · rw [v, index_bot, card_A5] at hS
      omega
    · rw [v, index_top] at hS
      omega
  refine ⟨?_, ?_, ⟨small, wit⟩, ?_⟩
  · intro G _ sq H h3
    by_contra hn
    obtain ⟨_, K, _, K2⟩ := Arche.Lessons.Actions.FactorialIndex.three H h3 hn
    have top : K = ⊤ := by
      rw [eq_top_iff]
      intro g _
      obtain ⟨x, rfl⟩ := sq g
      exact sq_mem_of_index_two K2 x
    rw [top, index_top] at K2
    omega
  · intro G _ odd g
    have : Finite G := Nat.finite_of_card_ne_zero (fun h => by
      rw [h] at odd
      exact absurd odd (by decide))
    have d : Odd (orderOf g) := odd.of_dvd_nat (orderOf_dvd_natCard g)
    obtain ⟨k, hk⟩ := d
    refine ⟨g ^ (k + 1), ?_⟩
    rw [← pow_mul, show (k + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  · intro all
    obtain ⟨H, _, h5, nn⟩ := wit
    exact nn (all (alternatingGroup (Fin 5)) small H h5)

/-! ### Exercise 16 -/

def f (k m : ℤ) : Perm (ℤ × ℤ) where
  toFun p := ((m.negOnePow : ℤ) * p.1 + k, p.2 + m)
  invFun p := ((m.negOnePow : ℤ) * (p.1 - k), p.2 - m)
  left_inv p := by
    have s : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    ext
    · show (m.negOnePow : ℤ) * ((m.negOnePow : ℤ) * p.1 + k - k) = p.1
      rw [add_sub_cancel_right, ← mul_assoc, s, one_mul]
    · show p.2 + m - m = p.2
      omega
  right_inv p := by
    have s : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    ext
    · show (m.negOnePow : ℤ) * ((m.negOnePow : ℤ) * (p.1 - k)) + k = p.1
      rw [← mul_assoc, s, one_mul, sub_add_cancel]
    · show p.2 - m + m = p.2
      omega

lemma f_apply (k m x y : ℤ) : f k m (x, y) = ((m.negOnePow : ℤ) * x + k, y + m) := rfl

lemma f_mul (k m k' m' : ℤ) :
    f k m * f k' m' = f (k + (m.negOnePow : ℤ) * k') (m + m') := by
  refine Perm.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  rw [Perm.mul_apply, f_apply, f_apply, f_apply, Int.negOnePow_add, Units.val_mul]
  ext
  · dsimp only
    ring
  · dsimp only
    ring

lemma f_one : f 0 0 = 1 := by
  refine Perm.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  simp [f_apply]

lemma f_inj {k m k' m' : ℤ} (h : f k m = f k' m') : k = k' ∧ m = m' := by
  have := Equiv.congr_fun h (0, 0)
  simpa [f_apply] using this

lemma f_inv (k m : ℤ) : (f k m)⁻¹ = f (-((m.negOnePow : ℤ) * k)) (-m) := by
  apply inv_eq_of_mul_eq_one_right
  rw [f_mul, ← f_one]
  congr 1
  · have s : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [mul_neg, ← mul_assoc, s, one_mul, add_neg_cancel]
  · exact add_neg_cancel m

/-- The group of all the maps `f k m`. -/
def Klein : Subgroup (Perm (ℤ × ℤ)) where
  carrier := {g | ∃ k m, g = f k m}
  one_mem' := ⟨0, 0, f_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k, m, rfl⟩ ⟨k', m', rfl⟩
    exact ⟨_, _, f_mul _ _ _ _⟩
  inv_mem' := by
    rintro _ ⟨k, m, rfl⟩
    exact ⟨_, _, f_inv _ _⟩

def el (k m : ℤ) : Klein := ⟨f k m, k, m, rfl⟩

lemma el_surj (g : Klein) : ∃ k m, g = el k m := by
  obtain ⟨g, k, m, rfl⟩ := g
  exact ⟨k, m, rfl⟩

lemma el_mul (k m k' m' : ℤ) :
    el k m * el k' m' = el (k + (m.negOnePow : ℤ) * k') (m + m') :=
  Subtype.ext (f_mul _ _ _ _)

lemma el_inv (k m : ℤ) : (el k m)⁻¹ = el (-((m.negOnePow : ℤ) * k)) (-m) :=
  Subtype.ext (f_inv _ _)

lemma el_one : el 0 0 = 1 := Subtype.ext f_one

lemma el_inj {k m k' m' : ℤ} : el k m = el k' m' ↔ k = k' ∧ m = m' := by
  constructor
  · intro h
    exact f_inj (congrArg Subtype.val h)
  · rintro ⟨rfl, rfl⟩
    rfl

lemma sign_cases (m : ℤ) : (m.negOnePow : ℤ) = 1 ∨ (m.negOnePow : ℤ) = -1 := by
  rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h]

lemma el_pow_snd (k m : ℤ) (j : ℕ) : ∃ a, el k m ^ j = el a (j * m) := by
  induction j with
  | zero => exact ⟨0, by simp [el_one]⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + ((j * m : ℤ).negOnePow : ℤ) * k, ?_⟩
    rw [pow_succ, ha, el_mul]
    congr 1
    push_cast
    ring

lemma el_pow_translation (k : ℤ) (j : ℕ) : el k 0 ^ j = el (j * k) 0 := by
  induction j with
  | zero => simp [el_one]
  | succ j ih =>
    rw [pow_succ, ih, el_mul, el_inj]
    simp
    ring

def threeH : Subgroup Klein where
  carrier := {g | ∃ k m, (3 : ℤ) ∣ k ∧ g = el k m}
  one_mem' := ⟨0, 0, dvd_zero _, el_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k, m, h, rfl⟩ ⟨k', m', h', rfl⟩
    exact ⟨_, _, dvd_add h (h'.mul_left _), el_mul _ _ _ _⟩
  inv_mem' := by
    rintro _ ⟨k, m, h, rfl⟩
    exact ⟨_, _, (h.mul_left _).neg_right, el_inv _ _⟩

lemma mem_threeH (k m : ℤ) : el k m ∈ threeH ↔ (3 : ℤ) ∣ k := by
  constructor
  · rintro ⟨a, b, h, e⟩
    rw [(el_inj.mp e).1]
    exact h
  · intro h
    exact ⟨k, m, h, rfl⟩

lemma coset_iff (k m k' m' : ℤ) :
    (el k m : Klein ⧸ threeH) = el k' m' ↔ (3 : ℤ) ∣ k' - k := by
  rw [QuotientGroup.eq, el_inv, el_mul, mem_threeH]
  have e : -((m.negOnePow : ℤ) * k) + ((-m).negOnePow : ℤ) * k'
      = (m.negOnePow : ℤ) * (k' - k) := by
    rw [Int.negOnePow_neg]
    ring
  rw [e]
  rcases sign_cases m with s | s <;> rw [s]
  · rw [one_mul]
  · rw [neg_one_mul, dvd_neg]

lemma threeH_index : threeH.index = 3 := by
  let φ : ZMod 3 → Klein ⧸ threeH := fun a => (el (a.val : ℤ) 0 : Klein ⧸ threeH)
  have bij : Function.Bijective φ := by
    constructor
    · intro a b h
      have d := (coset_iff _ _ _ _).mp h
      have : ((b.val : ℤ) - (a.val : ℤ) : ZMod 3) = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr d
        push_cast at this ⊢
        simpa using this
      push_cast at this
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at this
      exact this.symm
    · intro q
      induction q using QuotientGroup.induction_on with
      | _ g =>
        obtain ⟨k, m, rfl⟩ := el_surj g
        refine ⟨(k : ZMod 3), (coset_iff _ _ _ _).mpr ?_⟩
        have : (((k - (((k : ZMod 3).val : ℕ) : ℤ)) : ℤ) : ZMod 3) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
  rw [index_eq_card, ← Nat.card_congr (Equiv.ofBijective φ bij), Nat.card_zmod]

lemma mem_core (k m : ℤ) : el k m ∈ threeH.normalCore ↔ (3 : ℤ) ∣ k ∧ Even m := by
  constructor
  · intro h
    have h1 := h 1
    simp only [one_mul, inv_one, mul_one] at h1
    have hk := (mem_threeH _ _).mp h1
    refine ⟨hk, ?_⟩
    have h2 := h (el 1 0)
    rw [el_inv, el_mul, el_mul, mem_threeH] at h2
    by_contra odd
    rw [Int.not_even_iff_odd] at odd
    rw [zero_add, Int.negOnePow_odd m odd, Int.negOnePow_zero] at h2
    simp at h2
    omega
  · rintro ⟨hk, hm⟩ b
    obtain ⟨j, n, rfl⟩ := el_surj b
    rw [el_inv, el_mul, el_mul, mem_threeH]
    have e : j + (n.negOnePow : ℤ) * k + ((n + m).negOnePow : ℤ) * -((n.negOnePow : ℤ) * j)
        = (n.negOnePow : ℤ) * k := by
      have s : (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      rw [Int.negOnePow_add, Int.negOnePow_even m hm, mul_one, mul_neg, ← mul_assoc, s, one_mul]
      ring
    rw [e]
    exact hk.mul_left _

def evenK : Subgroup Klein where
  carrier := {g | ∃ k m, Even m ∧ g = el k m}
  one_mem' := ⟨0, 0, Even.zero, el_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨k, m, h, rfl⟩ ⟨k', m', h', rfl⟩
    exact ⟨_, _, h.add h', el_mul _ _ _ _⟩
  inv_mem' := by
    rintro _ ⟨k, m, h, rfl⟩
    exact ⟨_, _, h.neg, el_inv _ _⟩

lemma mem_evenK (k m : ℤ) : el k m ∈ evenK ↔ Even m := by
  constructor
  · rintro ⟨a, b, h, e⟩
    rw [(el_inj.mp e).2]
    exact h
  · intro h
    exact ⟨k, m, h, rfl⟩

lemma evenK_index : evenK.index = 2 := by
  rw [index_eq_two_iff]
  refine ⟨el 0 1, fun b => ?_⟩
  obtain ⟨k, m, rfl⟩ := el_surj b
  rw [el_mul, mem_evenK, mem_evenK]
  by_cases h : Even m
  · exact Or.inr ⟨h, fun c => (Int.even_add_one.mp c) h⟩
  · exact Or.inl ⟨Int.even_add_one.mpr h, h⟩

/-- Atom: `x.grp.actions.n-factorial.16.solution`. -/
theorem torsionFreeExample :
    ∃ (G : Subgroup (Perm (ℤ × ℤ))) (H : Subgroup G),
      (∀ g : Perm (ℤ × ℤ), g ∈ G ↔
        ∃ k m : ℤ, ∀ x y : ℤ, g (x, y) = ((m.negOnePow : ℤ) * x + k, y + m)) ∧
      (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) ∧
      H.index = 3 ∧ ¬ H.Normal ∧
      (∀ k m k' m' : ℤ, f k m = f k' m' → k = k' ∧ m = m') ∧
      (∃ K : Subgroup G, K.index = 2 ∧ ∀ g : G, g ∈ K ↔ ∃ k m : ℤ, Even m ∧
        (g : Perm (ℤ × ℤ)) = f k m) ∧
      (∀ g : G, g ∈ H.normalCore ↔ ∃ k m : ℤ, (3 : ℤ) ∣ k ∧ Even m ∧
        (g : Perm (ℤ × ℤ)) = f k m) ∧
      Nonempty ((G ⧸ H.normalCore) ≃* Perm (Fin 3)) ∧
      ∃ u w : G, (∀ x y : ℤ, (u : Perm (ℤ × ℤ)) (x, y) = (x + 1, y)) ∧
        (∀ x y : ℤ, (w : Perm (ℤ × ℤ)) (x, y) = (-x, y + 1)) ∧
        w ∈ H ∧ u * w * u⁻¹ ∉ H ∧ w * u * w⁻¹ = u⁻¹ ∧ closure {u, w} = ⊤ := by
  have notNormal : el 1 0 * el 0 1 * (el 1 0)⁻¹ ∉ threeH := by
    rw [el_inv, el_mul, el_mul, mem_threeH]
    simp
  have wmem : el 0 1 ∈ threeH := (mem_threeH _ _).mpr (dvd_zero _)
  have nn : ¬ threeH.Normal := fun h => notNormal (h.conj_mem _ wmem _)
  obtain ⟨iso, _⟩ := Arche.Lessons.Actions.FactorialIndex.three threeH threeH_index nn
  have evens : ∀ g : Klein, g ∈ evenK ↔ ∃ k m : ℤ, Even m ∧ (g : Perm (ℤ × ℤ)) = f k m := by
    intro g
    constructor
    · rintro ⟨k, m, h, rfl⟩
      exact ⟨k, m, h, rfl⟩
    · rintro ⟨k, m, h, e⟩
      exact ⟨k, m, h, Subtype.ext e⟩
  have core : ∀ g : Klein, g ∈ threeH.normalCore ↔ ∃ k m : ℤ, (3 : ℤ) ∣ k ∧ Even m ∧
      (g : Perm (ℤ × ℤ)) = f k m := by
    intro g
    obtain ⟨k, m, rfl⟩ := el_surj g
    rw [mem_core]
    constructor
    · rintro ⟨h3, hm⟩
      exact ⟨k, m, h3, hm, rfl⟩
    · rintro ⟨a, b, h3, hm, e⟩
      obtain ⟨rfl, rfl⟩ := f_inj (show f k m = f a b from e)
      exact ⟨h3, hm⟩
  refine ⟨Klein, threeH, ?_, ?_, threeH_index, nn, fun _ _ _ _ h => f_inj h,
    ⟨evenK, evenK_index, evens⟩, core, iso, el 1 0, el 0 1, ?_, ?_, wmem, notNormal, ?_, ?_⟩
  · intro g
    constructor
    · rintro ⟨k, m, rfl⟩
      exact ⟨k, m, fun x y => rfl⟩
    · rintro ⟨k, m, h⟩
      exact ⟨k, m, Perm.ext fun p => h p.1 p.2⟩
  · intro g hg fin
    obtain ⟨k, m, rfl⟩ := el_surj g
    obtain ⟨j, hj, e⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    have hm : m = 0 := by
      obtain ⟨a, ha⟩ := el_pow_snd k m j
      rw [ha, ← el_one, el_inj] at e
      rcases mul_eq_zero.mp e.2 with h | h
      · exact absurd h (by exact_mod_cast hj.ne')
      · exact h
    subst hm
    rw [el_pow_translation, ← el_one, el_inj] at e
    rcases mul_eq_zero.mp e.1 with h | h
    · exact absurd h (by exact_mod_cast hj.ne')
    · subst h
      exact hg el_one
  · intro x y
    change f 1 0 (x, y) = _
    simp [f_apply]
  · intro x y
    change f 0 1 (x, y) = _
    simp [f_apply]
  · rw [el_inv, el_inv, el_mul, el_mul, el_inj]
    simp
  · rw [eq_top_iff]
    intro g _
    obtain ⟨k, m, rfl⟩ := el_surj g
    have e : el k m = el 1 0 ^ k * el 0 1 ^ m := by
      have hu : ∀ k : ℤ, el 1 0 ^ k = el k 0 := by
        intro k
        obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
        · rw [zpow_natCast, el_pow_translation, mul_one]
        · rw [zpow_neg, zpow_natCast, el_pow_translation, el_inv]
          simp
      have hw1 : ∀ n : ℕ, el 0 1 ^ n = el 0 n := by
        intro n
        induction n with
        | zero => simp [el_one]
        | succ n ih =>
          rw [pow_succ, ih, el_mul, el_inj]
          simp
      have hw : el 0 1 ^ m = el 0 m := by
        obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
        · rw [zpow_natCast, hw1]
        · rw [zpow_neg, zpow_natCast, hw1, el_inv]
          simp
      rw [hu, hw, el_mul, el_inj]
      simp
    rw [e]
    exact mul_mem (zpow_mem (subset_closure (Set.mem_insert _ _)) _)
      (zpow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

/-! ### Exercise 17 -/

lemma stabilizer_index (n : ℕ) (i : Fin n) : (stabilizer (Perm (Fin n)) i).index = n := by
  rw [index_stabilizer_of_transitive, Nat.card_fin]

lemma stabilizer_card (n : ℕ) (i : Fin n) :
    Nat.card (stabilizer (Perm (Fin n)) i) = (n - 1).factorial := by
  have n0 : 0 < n := i.pos
  have c := (stabilizer (Perm (Fin n)) i).card_mul_index
  rw [stabilizer_index, Nat.card_perm, Nat.card_fin, ← Nat.mul_factorial_pred n0.ne',
    mul_comm n] at c
  exact Nat.eq_of_mul_eq_mul_right n0 c

lemma eq_stabilizer_of_le (n : ℕ) (H : Subgroup (Perm (Fin n))) (i : Fin n) (hi : H.index = n)
    (le : H ≤ stabilizer (Perm (Fin n)) i) : H = stabilizer (Perm (Fin n)) i := by
  have n0 : 0 < n := i.pos
  refine eq_of_le_of_card_ge le (le_of_eq ?_)
  have c := H.card_mul_index
  rw [hi, Nat.card_perm, Nat.card_fin, ← Nat.mul_factorial_pred n0.ne', mul_comm n] at c
  rw [stabilizer_card]
  exact (Nat.eq_of_mul_eq_mul_right n0 c).symm

lemma point_three (H : Subgroup (Perm (Fin 3))) (h : H.index = 3) :
    ∃ j : Fin 3, H = stabilizer (Perm (Fin 3)) j := by
  have c := H.card_mul_index
  rw [h, Nat.card_perm, Nat.card_fin] at c
  have c2 : Nat.card H = 2 := by
    change _ = 6 at c
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨τ, hτ⟩, o⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (show 2 ∣ Nat.card H by rw [c2])
  rw [orderOf_mk] at o
  have key : ∀ τ : Perm (Fin 3), τ ^ 2 = 1 → ∃ j, τ j = j := by decide
  obtain ⟨j, hj⟩ := key τ (o ▸ pow_orderOf_eq_one τ)
  refine ⟨j, eq_stabilizer_of_le 3 H j h fun g hg => ?_⟩
  have z : zpowers τ = H := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr hτ) ?_
    rw [c2, Nat.card_zpowers, o]
  have le : zpowers τ ≤ stabilizer (Perm (Fin 3)) j := zpowers_le.mpr hj
  exact le (z ▸ hg)

lemma point_four (H : Subgroup (Perm (Fin 4))) (h : H.index = 4) :
    ∃ j : Fin 4, H = stabilizer (Perm (Fin 4)) j := by
  have c := H.card_mul_index
  rw [h, Nat.card_perm, Nat.card_fin] at c
  have c6 : Nat.card H = 6 := by
    change _ = 24 at c
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, o⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (c6 ▸ by norm_num)
  have cz : Nat.card (zpowers x) = 3 := by rw [Nat.card_zpowers, o]
  have i2 : (zpowers x).index = 2 := by
    have := (zpowers x).card_mul_index
    rw [cz, c6] at this
    omega
  have nz := normal_of_index_eq_two i2
  have o' : orderOf (x : Perm (Fin 4)) = 3 := by rw [orderOf_coe, o]
  have x3 : (x : Perm (Fin 4)) ^ 3 = 1 := o' ▸ pow_orderOf_eq_one _
  have x1 : (x : Perm (Fin 4)) ≠ 1 := by
    intro e
    rw [e, orderOf_one] at o'
    omega
  have fixes : ∀ y : Perm (Fin 4), y ^ 3 = 1 → ∃ d, y d = d := by decide
  obtain ⟨d, hd⟩ := fixes _ x3
  have key : ∀ y : Perm (Fin 4), y ^ 3 = 1 → y ≠ 1 → ∀ g : Perm (Fin 4),
      (g * y * g⁻¹ = y ∨ g * y * g⁻¹ = y ^ 2) → ∀ d, y d = d → g d = d := by
    decide +kernel
  refine ⟨d, eq_stabilizer_of_le 4 H d h fun g hg => ?_⟩
  refine key _ x3 x1 g ?_ d hd
  have m := nz.conj_mem x (mem_zpowers x) ⟨g, hg⟩
  rw [mem_zpowers_iff_mem_range_orderOf, o] at m
  obtain ⟨k, hk, e⟩ := Finset.mem_image.mp m
  have e' : (x : Perm (Fin 4)) ^ k = g * x * g⁻¹ := by
    have := congrArg Subtype.val e
    simpa using this
  have hk3 : k < 3 := Finset.mem_range.mp hk
  interval_cases k
  · rw [pow_zero] at e'
    exact absurd (conj_eq_one_iff.mp e'.symm) x1
  · rw [pow_one] at e'
    exact Or.inl e'.symm
  · exact Or.inr e'.symm

lemma core_trivial (n : ℕ) (hn : 3 ≤ n) (H : Subgroup (Perm (Fin n))) (h : H.index = n) :
    H.normalCore = ⊥ := by
  have point : n = 3 ∨ n = 4 → ∃ j : Fin n, H = stabilizer (Perm (Fin n)) j := by
    rintro (rfl | rfl)
    · exact point_three H h
    · exact point_four H h
  by_cases small : n = 3 ∨ n = 4
  · obtain ⟨j, hj⟩ := point small
    rw [eq_bot_iff]
    intro g hg
    rw [mem_bot]
    refine Perm.ext fun x => ?_
    have m := hg (Equiv.swap j x)⁻¹
    rw [inv_inv] at m
    have m' := hj ▸ m
    change ((Equiv.swap j x)⁻¹ * g * Equiv.swap j x) j = j at m'
    rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left, Perm.inv_eq_iff_eq,
      Equiv.swap_apply_left] at m'
    exact m'
  · have n5 : 5 ≤ n := by omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have cH : Nat.card H = (n - 1).factorial := by
      have c := H.card_mul_index
      rw [h, Nat.card_perm, Nat.card_fin, ← Nat.mul_factorial_pred (show n ≠ 0 by omega),
        mul_comm n] at c
      exact Nat.eq_of_mul_eq_mul_right (by omega) c
    have le : Nat.card H.normalCore ≤ (n - 1).factorial :=
      cH ▸ card_le_of_le H.normalCore_le
    have two : 2 * Nat.card (alternatingGroup (Fin n)) = n * (n - 1).factorial := by
      rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin,
        Nat.mul_factorial_pred (by omega)]
    have big : 5 * (n - 1).factorial ≤ n * (n - 1).factorial := Nat.mul_le_mul_right _ n5
    have pos := Nat.factorial_pos (n - 1)
    rcases (Arche.Lessons.Permutations.SymmetricNormal.normalSubgroupsFromFive n5
      H.normalCore).mp inferInstance with e | e | e
    · exact e
    · rw [e] at le
      omega
    · rw [e, card_top, Nat.card_perm, Nat.card_fin,
        ← Nat.mul_factorial_pred (show n ≠ 0 by omega)] at le
      omega

lemma from_automorphism (n : ℕ) (H : Subgroup (Perm (Fin n))) (h : H.index = n)
    (core : H.normalCore = ⊥) (i : Fin n) :
    ∃ α : MulAut (Perm (Fin n)), ∀ g, g ∈ H ↔ α g i = i := by
  have n0 : 0 < n := i.pos
  have : H.FiniteIndex := ⟨by omega⟩
  obtain ⟨b, ψ, eq, ker, _⟩ := Arche.Lessons.Actions.FactorialIndex.numbered H h
  have inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, ker, core]
  have bij : Function.Bijective ψ := Finite.injective_iff_bijective.mp inj
  set o : Fin n := b ((1 : Perm (Fin n)) : Perm (Fin n) ⧸ H) with ho
  let α : MulAut (Perm (Fin n)) :=
    (MulEquiv.ofBijective ψ bij).trans (MulAut.conj (Equiv.swap i o))
  refine ⟨α, fun g => ?_⟩
  have stab : ψ g o = o ↔ g ∈ H := by
    rw [ho, eq, b.injective.eq_iff, ← MulAction.mem_stabilizer_iff,
      MulAction.stabilizer_quotient]
  have v : α g i = Equiv.swap i o (ψ g o) := by
    change (Equiv.swap i o * ψ g * (Equiv.swap i o)⁻¹) i = _
    rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_left]
  rw [v, ← stab, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

lemma conj_stabilizer (n : ℕ) (H : Subgroup (Perm (Fin n))) (i : Fin n)
    (α : MulAut (Perm (Fin n))) (hα : ∀ g, g ∈ H ↔ α g i = i) (σ : Perm (Fin n))
    (hσ : ∀ g, α g = σ * g * σ⁻¹) : H = stabilizer (Perm (Fin n)) (σ⁻¹ i) := by
  ext g
  rw [hα, hσ, MulAction.mem_stabilizer_iff, Perm.smul_def, Perm.mul_apply, Perm.mul_apply,
    Perm.eq_inv_iff_eq]

/-! #### The exceptional subgroup of degree six -/

/-- The fractional linear map `x ↦ (a x + b) / (c x + d)` on the projective line over `ZMod 5`,
the point `5 : Fin 6` standing for infinity. Division is multiplication by the cube, which is the
inverse in `ZMod 5`. -/
def mob (a b c d : ZMod 5) (x : Fin 6) : Fin 6 :=
  if x.val < 5 then
    let y : ZMod 5 := (x.val : ZMod 5)
    if c * y + d = 0 then 5
    else ⟨((a * y + b) * (c * y + d) ^ 3).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩
  else if c = 0 then 5
  else ⟨(a * c ^ 3).val, Nat.lt_succ_of_lt (ZMod.val_lt _)⟩

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

lemma cube_eq_inv (u : ZMod 5) : u ^ 3 = u⁻¹ := by
  by_cases h : u = 0
  · subst h
    rw [inv_zero, zero_pow (by norm_num)]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ]
    exact ZMod.pow_card_sub_one_eq_one h

/-- The colour of the edge `ij`: which of five perfect matchings of the six points contains it. -/
def colour (i j : Fin 6) : Fin 5 :=
  (![![0, 3, 1, 4, 2, 0], ![3, 0, 4, 2, 0, 1], ![1, 4, 0, 0, 3, 2],
     ![4, 2, 0, 0, 1, 3], ![2, 0, 3, 1, 0, 4], ![0, 1, 2, 3, 4, 0]] :
    Fin 6 → Fin 6 → Fin 5) i j

/-- The point joined to `0` by an edge of the given colour. -/
def rep (t : Fin 5) : Fin 6 := (![5, 2, 4, 1, 3] : Fin 5 → Fin 6) t

/-- `g` permutes the five matchings. -/
def Keeps (g : Fin 6 → Fin 6) : Prop :=
  ∀ i j, i ≠ j → colour (g i) (g j) = colour (g 0) (g (rep (colour i j)))

instance (g : Fin 6 → Fin 6) : Decidable (Keeps g) := by unfold Keeps; infer_instance

lemma rep_ne (t : Fin 5) : (0 : Fin 6) ≠ rep t := by
  revert t; decide

lemma keeps_one : Keeps (1 : Perm (Fin 6)) := by
  unfold Keeps
  decide

lemma keeps_mul (g h : Perm (Fin 6)) (hg : Keeps g) (hh : Keeps h) :
    Keeps (g * h : Perm (Fin 6)) := by
  intro i j ij
  have ne : ∀ a b : Fin 6, a ≠ b → h a ≠ h b := fun a b c e => c (h.injective e)
  simp only [Perm.coe_mul, Function.comp_apply]
  rw [hg _ _ (ne _ _ ij), hg _ _ (ne _ _ (rep_ne _)), hh i j ij]

def exceptional : Subgroup (Perm (Fin 6)) where
  carrier := {g | Keeps g}
  one_mem' := keeps_one
  mul_mem' := fun hg hh => keeps_mul _ _ hg hh
  inv_mem' := by
    intro g hg
    have pow : ∀ k : ℕ, Keeps (g ^ k : Perm (Fin 6)) := by
      intro k
      induction k with
      | zero => rw [pow_zero]; exact keeps_one
      | succ k ih => rw [pow_succ]; exact keeps_mul _ _ ih hg
    have e : g⁻¹ = g ^ (orderOf g - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
    change Keeps (g⁻¹ : Perm (Fin 6))
    rw [e]
    exact pow _

set_option maxRecDepth 100000 in
lemma mob_keeps0 : ∀ b c d : ZMod 5, (0 : ZMod 5) * d - b * c ≠ 0 → Keeps (mob 0 b c d) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma mob_keeps1 : ∀ b c d : ZMod 5, (1 : ZMod 5) * d - b * c ≠ 0 → Keeps (mob 1 b c d) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma mob_keeps2 : ∀ b c d : ZMod 5, (2 : ZMod 5) * d - b * c ≠ 0 → Keeps (mob 2 b c d) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma mob_keeps3 : ∀ b c d : ZMod 5, (3 : ZMod 5) * d - b * c ≠ 0 → Keeps (mob 3 b c d) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma mob_keeps4 : ∀ b c d : ZMod 5, (4 : ZMod 5) * d - b * c ≠ 0 → Keeps (mob 4 b c d) := by
  decide +kernel

lemma mob_keeps (a b c d : ZMod 5) (h : a * d - b * c ≠ 0) : Keeps (mob a b c d) := by
  have cases : ∀ u : ZMod 5, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by decide
  rcases cases a with rfl | rfl | rfl | rfl | rfl
  · exact mob_keeps0 b c d h
  · exact mob_keeps1 b c d h
  · exact mob_keeps2 b c d h
  · exact mob_keeps3 b c d h
  · exact mob_keeps4 b c d h

set_option maxRecDepth 100000 in
lemma mob_injective : ∀ a b c d : ZMod 5, a * d - b * c ≠ 0 →
    Function.Injective (mob a b c d) := by
  unfold Function.Injective
  decide +kernel

/-- One matrix for each element of the projective group. -/
def reps : Finset (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  Finset.univ.filter fun q => q.1 * q.2.2.2 - q.2.1 * q.2.2.1 ≠ 0 ∧
    (q.2.2.1 = 1 ∨ (q.2.2.1 = 0 ∧ q.2.2.2 = 1))

/-- The images of `0`, `1` and infinity, written as one number. -/
def code (q : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) : ℕ :=
  (mob q.1 q.2.1 q.2.2.1 q.2.2.2 0).val + 6 * (mob q.1 q.2.1 q.2.2.1 q.2.2.2 1).val +
    36 * (mob q.1 q.2.1 q.2.2.1 q.2.2.2 5).val

set_option maxRecDepth 100000 in
lemma reps_distinct : (reps.image code).card = 120 := by
  decide +kernel

def maps : Set (Perm (Fin 6)) :=
  {g | ∃ a b c d : ZMod 5, a * d - b * c ≠ 0 ∧ ∀ x, g x = mob a b c d x}

lemma maps_subset : maps ⊆ (exceptional : Set (Perm (Fin 6))) := by
  rintro g ⟨a, b, c, d, h, hg⟩
  have e : (g : Fin 6 → Fin 6) = mob a b c d := funext hg
  change Keeps g
  rw [e]
  exact mob_keeps a b c d h

set_option maxRecDepth 100000 in
lemma frame : ∀ x y z : Fin 6, Keeps ![0, 1, x, y, z, 5] →
    Function.Injective ![0, 1, x, y, z, 5] → x = 2 ∧ y = 3 ∧ z = 4 := by
  unfold Function.Injective
  decide +kernel

lemma rigid (g : Perm (Fin 6)) (hg : g ∈ exceptional) (h0 : g 0 = 0) (h1 : g 1 = 1)
    (h5 : g 5 = 5) : g = 1 := by
  have e : (g : Fin 6 → Fin 6) = ![0, 1, g 2, g 3, g 4, 5] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · rfl
    · rfl
    · rfl
    · exact h5
  have k : Keeps g := hg
  have inj := g.injective
  rw [e] at k inj
  obtain ⟨a, b, c⟩ := frame _ _ _ k inj
  refine Perm.ext fun i => ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact a
  · exact b
  · exact c
  · exact h5

lemma exceptional_le : Nat.card exceptional ≤ 120 := by
  let T := {t : Fin 6 × Fin 6 × Fin 6 // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  let φ : exceptional → T := fun g =>
    ⟨((g : Perm (Fin 6)) 0, (g : Perm (Fin 6)) 1, (g : Perm (Fin 6)) 5),
      (g : Perm (Fin 6)).injective.ne (by decide), (g : Perm (Fin 6)).injective.ne (by decide),
      (g : Perm (Fin 6)).injective.ne (by decide)⟩
  have inj : Function.Injective φ := by
    intro g h e
    have v := congrArg Subtype.val e
    simp only [φ, Prod.mk.injEq] at v
    obtain ⟨v0, v1, v5⟩ := v
    have fix : ∀ x, (g : Perm (Fin 6)) x = (h : Perm (Fin 6)) x →
        ((g : Perm (Fin 6))⁻¹ * (h : Perm (Fin 6))) x = x := by
      intro x hx
      rw [Perm.mul_apply, ← hx, Perm.inv_eq_iff_eq]
    have one := rigid _ (mul_mem (inv_mem g.2) h.2) (fix 0 v0) (fix 1 v1) (fix 5 v5)
    exact Subtype.ext (inv_mul_eq_one.mp one)
  have le := Nat.card_le_card_of_injective φ inj
  have c : Nat.card T = 120 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  omega

lemma maps_ge : 120 ≤ maps.ncard := by
  let dec : Perm (Fin 6) → ℕ := fun g => (g 0).val + 6 * (g 1).val + 36 * (g 5).val
  have sub : ((reps.image code : Finset ℕ) : Set ℕ) ⊆ dec '' maps := by
    intro l hl
    rw [Finset.coe_image] at hl
    obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := hl
    have det := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
    let g : Perm (Fin 6) := Equiv.ofBijective (mob a b c d)
      (Finite.injective_iff_bijective.mp (mob_injective a b c d det))
    exact ⟨g, ⟨a, b, c, d, det, fun _ => rfl⟩, rfl⟩
  have le := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_coe_finset, reps_distinct] at le
  exact le.trans (Set.ncard_image_le (Set.toFinite maps))

lemma maps_eq : maps = (exceptional : Set (Perm (Fin 6))) := by
  refine Set.eq_of_subset_of_ncard_le maps_subset ?_ (Set.toFinite _)
  rw [← Nat.card_coe_set_eq]
  exact exceptional_le.trans maps_ge

lemma exceptional_card : Nat.card exceptional = 120 := by
  refine le_antisymm exceptional_le (maps_ge.trans ?_)
  rw [maps_eq, ← Nat.card_coe_set_eq]
  rfl

lemma exceptional_index : exceptional.index = 6 := by
  have c := exceptional.card_mul_index
  rw [exceptional_card, Nat.card_perm, Nat.card_fin] at c
  change _ = 720 at c
  omega

lemma exceptional_moves : ∀ j : Fin 6, ∃ g ∈ exceptional, g j ≠ j := by
  have h1 : ∀ a b c d : ZMod 5, a * d - b * c ≠ 0 → ∀ j, mob a b c d j ≠ j →
      ∃ g ∈ exceptional, g j ≠ j := by
    intro a b c d det j hj
    let g : Perm (Fin 6) := Equiv.ofBijective (mob a b c d)
      (Finite.injective_iff_bijective.mp (mob_injective a b c d det))
    exact ⟨g, maps_subset ⟨a, b, c, d, det, fun _ => rfl⟩, hj⟩
  intro j
  by_cases h : j = 5
  · subst h
    exact h1 0 4 1 0 (by decide) 5 (by decide)
  · refine h1 1 1 0 1 (by decide) j ?_
    revert h
    revert j
    decide

lemma exceptional_transitive : ∀ i j : Fin 6, ∃ g ∈ exceptional, g i = j := by
  have from5 : ∀ j : Fin 6, ∃ g ∈ exceptional, g 5 = j := by
    intro j
    by_cases h : j = 5
    · exact ⟨1, one_mem _, h.symm⟩
    have key : ∀ j : Fin 6, j ≠ 5 → ∃ a : ZMod 5, mob a 4 1 0 5 = j := by decide
    obtain ⟨a, ha⟩ := key j h
    have det : ∀ a : ZMod 5, a * 0 - 4 * 1 ≠ 0 := by decide
    let g : Perm (Fin 6) := Equiv.ofBijective (mob a 4 1 0)
      (Finite.injective_iff_bijective.mp (mob_injective a 4 1 0 (det a)))
    exact ⟨g, maps_subset ⟨a, 4, 1, 0, det a, fun _ => rfl⟩, ha⟩
  intro i j
  obtain ⟨g, hg, gi⟩ := from5 i
  obtain ⟨k, hk, kj⟩ := from5 j
  refine ⟨k * g⁻¹, mul_mem hk (inv_mem hg), ?_⟩
  rw [Perm.mul_apply, ← gi, Perm.inv_eq_iff_eq.mpr rfl, kj]

/-- Atom: `x.grp.actions.n-factorial.17.solution`. -/
theorem subgroupsOfIndexDegree :
    (∀ n : ℕ, 3 ≤ n → ∀ i : Fin n, (stabilizer (Perm (Fin n)) i).index = n) ∧
    (∀ H : Subgroup (Perm (Fin 3)), H.index = 3 → ∃ j : Fin 3, H = stabilizer (Perm (Fin 3)) j) ∧
    (∀ H : Subgroup (Perm (Fin 4)), H.index = 4 → ∃ j : Fin 4, H = stabilizer (Perm (Fin 4)) j) ∧
    (∀ (n : ℕ) (H : Subgroup (Perm (Fin n))), H.index = n → H.normalCore = ⊥ → ∀ i : Fin n,
      ∃ α : MulAut (Perm (Fin n)), (∀ g, g ∈ H ↔ α g i = i) ∧
        ∀ σ : Perm (Fin n), (∀ g, α g = σ * g * σ⁻¹) →
          H = stabilizer (Perm (Fin n)) (σ⁻¹ i)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ H : Subgroup (Perm (Fin n)), H.index = n → H.normalCore = ⊥) ∧
    (∀ n : ℕ, 3 ≤ n → n ≠ 6 → ∀ H : Subgroup (Perm (Fin n)), H.index = n →
      ∃ j : Fin n, H = stabilizer (Perm (Fin n)) j) ∧
    (∃ H : Subgroup (Perm (Fin 6)), H.index = 6 ∧ Nat.card H = 120 ∧
      (H : Set (Perm (Fin 6))) =
        {g | ∃ a b c d : ZMod 5, a * d - b * c ≠ 0 ∧ ∀ x, g x = mob a b c d x} ∧
      (∀ u : ZMod 5, u ^ 3 = u⁻¹) ∧
      (∀ i j : Fin 6, ∃ g ∈ H, g i = j) ∧
      (∀ j : Fin 6, ∃ g ∈ H, g j ≠ j) ∧
      (∀ j : Fin 6, H ≠ stabilizer (Perm (Fin 6)) j) ∧
      ∃ α : MulAut (Perm (Fin 6)), (∀ g, g ∈ H ↔ α g 0 = 0) ∧
        ∀ σ : Perm (Fin 6), ¬ ∀ g, α g = σ * g * σ⁻¹) := by
  refine ⟨fun n _ i => stabilizer_index n i, point_three, point_four, ?_, core_trivial, ?_, ?_⟩
  · intro n H h core i
    obtain ⟨α, hα⟩ := from_automorphism n H h core i
    exact ⟨α, hα, fun σ hσ => conj_stabilizer n H i α hα σ hσ⟩
  · intro n hn h6 H h
    have i : Fin n := ⟨0, by omega⟩
    obtain ⟨α, hα⟩ := from_automorphism n H h (core_trivial n hn H h) i
    obtain ⟨σ, hσ⟩ :=
      Arche.Lessons.Permutations.AutOfSn.symmetricAutomorphismsInner n h6 α
    exact ⟨σ⁻¹ i, conj_stabilizer n H i α hα σ hσ⟩
  · have notStab : ∀ j : Fin 6, exceptional ≠ stabilizer (Perm (Fin 6)) j := by
      intro j e
      obtain ⟨g, hg, ne⟩ := exceptional_moves j
      rw [e] at hg
      exact ne hg
    obtain ⟨α, hα⟩ := from_automorphism 6 exceptional exceptional_index
      (core_trivial 6 (by norm_num) _ exceptional_index) 0
    refine ⟨exceptional, exceptional_index, exceptional_card, maps_eq.symm, cube_eq_inv,
      exceptional_transitive, exceptional_moves,
      notStab, α, hα, fun σ hσ => ?_⟩
    exact notStab _ (conj_stabilizer 6 _ 0 α hα σ hσ)

end Arche.Lessons.Sol.L3.B11
