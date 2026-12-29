import Mathlib
import Arche.Lessons.Astra.PermutationsConjugacy1.Powers
import Arche.Lessons.Astra.PermutationsConjugacy2.Partitions
import Arche.Lessons.Cosets.Statements.ConjugatesOfSubgroupCount

/-! Solutions of the exercises `x.grp.permutations.conjugacy.11` to `18`. -/

namespace Arche.Lessons.Sol.L3.B37

open Equiv Equiv.Perm Subgroup
open scoped Nat

/-! ### Exercise 11 -/

/-- x.grp.permutations.conjugacy.11.solution -/
theorem sol11 :
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (α : Perm X), α.IsCycle →
      (∀ β : Perm X, Commute β α →
        α.supportFinset.image β = α.supportFinset ∧
        (∃ j : ℕ, ∀ x ∈ α.supportFinset, β x = (α ^ j) x) ∧
        (∃! p : Fin α.supportFinset.card × Perm X,
          (∀ a ∈ α.supportFinset, p.2 a = a) ∧ β = α ^ (p.1 : ℕ) * p.2) ∧
        (∀ j : ℕ, ∀ γ : Perm X, (∀ a ∈ α.supportFinset, γ a = a) → β = α ^ j * γ →
          Commute γ α ∧ ∀ x, α x = x → α (γ x) = γ x)) ∧
      (∀ (j : ℕ) (γ : Perm X), (∀ a ∈ α.supportFinset, γ a = a) → Commute (α ^ j * γ) α) ∧
      Nat.card {γ : Perm X // ∀ a ∈ α.supportFinset, γ a = a}
        = (Fintype.card X - α.supportFinset.card)! ∧
      Nat.card (centralizer ({α} : Set (Perm X)))
        = α.supportFinset.card * (Fintype.card X - α.supportFinset.card)! ∧
      (α.supportFinset.card = Fintype.card X → ∀ β : Perm X, Commute β α → ∃ j : ℕ, β = α ^ j) ∧
      (α.supportFinset.card + 1 = Fintype.card X → ∀ β : Perm X, Commute β α → ∃ j : ℕ, β = α ^ j) ∧
      (α.supportFinset.card + 2 ≤ Fintype.card X →
        ∃ β : Perm X, Commute β α ∧ ∀ j : ℤ, β ≠ α ^ j)) ∧
    (let α : Perm (Fin 6) := List.formPerm [0, 1, 2, 3]
     Commute (swap (4 : Fin 6) 5) α ∧ ∀ j : ℤ, swap (4 : Fin 6) 5 ≠ α ^ j) := by
  constructor
  swap
  · intro α
    refine ⟨by unfold Commute SemiconjBy; decide, fun j h => ?_⟩
    have h4 : α 4 = 4 := by decide
    have := congrArg (fun f : Perm (Fin 6) => f 4) h
    simp only [swap_apply_left] at this
    rw [zpow_apply_eq_self_of_apply_eq_self h4] at this
    exact absurd this (by decide)
  intro X _ _ α hα
  have fixcomm : ∀ γ : Perm X, (∀ a ∈ α.supportFinset, γ a = a) → Commute γ α := by
    intro γ hγ
    apply Disjoint.commute
    intro x
    by_cases hx : x ∈ α.supportFinset
    · exact Or.inl (hγ x hx)
    · exact Or.inr (by simpa using hx)
  have conv : ∀ (j : ℕ) (γ : Perm X), (∀ a ∈ α.supportFinset, γ a = a) → Commute (α ^ j * γ) α :=
    fun j γ hγ => (Commute.pow_self α j).mul_left (fixcomm γ hγ)
  have mem : ∀ x (j : ℕ), x ∈ α.supportFinset → (α ^ j) x ∈ α.supportFinset :=
    fun x j hx => pow_apply_mem_supportFinset.mpr hx
  have key : ∀ β : Perm X, Commute β α →
      ∃ j < α.supportFinset.card, ∀ x ∈ α.supportFinset, β x = (α ^ j) x := by
    intro β hβ
    obtain ⟨hc, hz⟩ := hα.commute_iff.mp hβ
    rw [mem_zpowers_iff_mem_range_orderOf] at hz
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hz
    refine ⟨j, hα.orderOf ▸ Finset.mem_range.mp hj, fun x hx => ?_⟩
    rw [e, ofSubtype_apply_of_mem _ hx]
    rfl
  have dec : ∀ β : Perm X, Commute β α → ∀ j : ℕ, (∀ x ∈ α.supportFinset, β x = (α ^ j) x) →
      ∀ a ∈ α.supportFinset, ((α ^ j)⁻¹ * β) a = a := by
    intro β _ j h a ha
    rw [Perm.mul_apply, h a ha]; exact (α ^ j).symm_apply_apply a
  have cnt : Nat.card {γ : Perm X // ∀ a ∈ α.supportFinset, γ a = a}
      = (Fintype.card X - α.supportFinset.card)! := by
    have e := Perm.subtypeEquivSubtypePerm (fun a : X => a ∉ α.supportFinset)
    have e' : {f : Perm X // ∀ a, ¬(a ∉ α.supportFinset) → f a = a}
        ≃ {γ : Perm X // ∀ a ∈ α.supportFinset, γ a = a} :=
      Equiv.subtypeEquivRight (fun f => by simp only [not_not])
    rw [← Nat.card_congr (e.trans e'), Nat.card_perm, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_coe]
  have hk : α.supportFinset.card ≤ Fintype.card X := Finset.card_le_univ _
  refine ⟨?_, conv, cnt, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨j, hj, h⟩ := key β hβ
    refine ⟨?_, ⟨j, h⟩, ?_, ?_⟩
    · apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [h x hx]; exact mem x j hx
      · rw [Finset.card_image_of_injective _ β.injective]
    · refine ⟨(⟨j, hj⟩, (α ^ j)⁻¹ * β), ⟨dec β hβ j h, by simp⟩, ?_⟩
      rintro ⟨⟨i, hi⟩, γ⟩ ⟨hγ, e⟩
      have : α ^ i = α ^ j := by
        obtain ⟨a, ha⟩ := hα.nonempty_supportFinset
        have ha' : α a ≠ a := by simpa using ha
        apply (hα.pow_eq_pow_iff).mpr
        refine ⟨a, ha', ?_⟩
        rw [← h a ha, e, Perm.mul_apply, hγ a ha]
      have hij : i = j := by
        have := pow_injOn_Iio_orderOf (x := α) (by simpa [hα.orderOf] using hi)
          (by simpa [hα.orderOf] using hj) this
        exact this
      subst hij
      simp [e]
    · intro i γ hγ e
      have hc := fixcomm γ hγ
      refine ⟨hc, fun x hx => ?_⟩
      have := congrArg (fun f : Perm X => f x) hc.eq
      simp only [Perm.mul_apply] at this
      rw [← this, hx]
  · have hsum := hα.cycleType
    rw [nat_card_centralizer, hsum]
    simp [mul_comm]
  · intro he β hβ
    obtain ⟨j, -, h⟩ := key β hβ
    refine ⟨j, Equiv.ext fun x => h x ?_⟩
    rw [Finset.eq_univ_of_card _ he]; exact Finset.mem_univ _
  · intro he β hβ
    obtain ⟨j, -, h⟩ := key β hβ
    refine ⟨j, ?_⟩
    have hγ := dec β hβ j h
    have h1 : (α ^ j)⁻¹ * β = 1 := by
      have hlt : ((α ^ j)⁻¹ * β).supportFinset.card ≤ 1 := by
        have sub : ((α ^ j)⁻¹ * β).supportFinset ⊆ α.supportFinsetᶜ := by
          intro x hx
          rw [Finset.mem_compl]
          intro hx'
          have hne : ((α ^ j)⁻¹ * β) x ≠ x := by simpa using hx
          exact hne (hγ x hx')
        have := Finset.card_le_card sub
        rw [Finset.card_compl] at this
        omega
      exact card_supportFinset_le_one.mp hlt
    exact (inv_mul_eq_one.mp h1).symm
  · intro he
    have : 1 < (α.supportFinsetᶜ).card := by rw [Finset.card_compl]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp this
    rw [Finset.mem_compl] at hx hy
    have hfix : ∀ a ∈ α.supportFinset, swap x y a = a := fun a ha =>
      swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) (fun h => hy (h ▸ ha))
    refine ⟨swap x y, fixcomm _ hfix, fun j h => ?_⟩
    have h1 : α x = x := by simpa using hx
    have := congrArg (fun f : Perm X => f x) h
    simp only [swap_apply_left] at this
    rw [zpow_apply_eq_self_of_apply_eq_self h1] at this
    exact hxy this.symm

/-! ### Exercise 12 -/

/-- x.grp.permutations.conjugacy.12.solution -/
theorem sol12 :
    (¬ ∀ (n : ℕ) (σ : Perm (Fin n)), IsConj σ (σ ^ 2)) ∧
    ((swap (0 : Fin 2) 1) ^ 2 = 1 ∧
      ∀ τ : Perm (Fin 2), IsConj ((swap (0 : Fin 2) 1) ^ 2) τ → τ = 1) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)) (k : ℤ), IsConj σ (σ ^ k) → k.gcd (orderOf σ) = 1) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)), IsConj σ (σ ^ 2) ↔ Odd (orderOf σ)) ∧
    (¬ ∀ (n : ℕ) (σ τ : Perm (Fin n)), σ ≠ τ → Commute σ τ → ¬ IsConj σ τ) ∧
    (let a : Perm (Fin 4) := swap 0 1 * swap 2 3
     let b : Perm (Fin 4) := swap 0 2 * swap 1 3
     Commute a b ∧ a ≠ b ∧ a.cycleType = b.cycleType ∧ swap 1 2 * a * (swap 1 2)⁻¹ = b) := by
  have sq : (swap (0 : Fin 2) 1) ^ 2 = 1 := by rw [sq, swap_mul_self]
  have only : ∀ τ : Perm (Fin 2), IsConj ((swap (0 : Fin 2) 1) ^ 2) τ → τ = 1 := by
    intro τ h
    rw [sq, isConj_one_right] at h
    exact h
  have partb : ∀ (n : ℕ) (σ : Perm (Fin n)) (k : ℤ), IsConj σ (σ ^ k) → k.gcd (orderOf σ) = 1 := by
    intro n σ k h
    have ho : orderOf (σ ^ k) = orderOf σ := by
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      rw [← hc]
      exact (MulAut.conj c).orderOf_eq σ
    have hn : orderOf (σ ^ k.natAbs) = orderOf σ := by
      rcases Int.natAbs_eq k with e | e
      · rw [e, zpow_natCast] at ho; simpa using ho
      · rw [e, zpow_neg, orderOf_inv, zpow_natCast] at ho; simpa using ho
    have hpos : 0 < orderOf σ := orderOf_pos σ
    rw [orderOf_pow] at hn
    have : (orderOf σ).gcd k.natAbs = 1 := by
      rcases Nat.div_eq_self.mp hn with h0 | h1
      · omega
      · exact h1
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, Nat.gcd_comm]
    exact this
  have partd : let a : Perm (Fin 4) := swap 0 1 * swap 2 3
      let b : Perm (Fin 4) := swap 0 2 * swap 1 3
      Commute a b ∧ a ≠ b ∧ a.cycleType = b.cycleType ∧ swap 1 2 * a * (swap 1 2)⁻¹ = b := by
    intro a b
    have hc : swap 1 2 * a * (swap 1 2)⁻¹ = b := by decide
    refine ⟨by unfold Commute SemiconjBy; decide, by decide, ?_, hc⟩
    rw [← hc, cycleType_conj]
  refine ⟨?_, ⟨sq, only⟩, partb, ?_, ?_, partd⟩
  · intro h
    have := only _ (h 2 (swap 0 1)).symm
    exact absurd this (by decide)
  · intro n σ
    constructor
    · intro h
      have := partb n σ 2 (by exact_mod_cast h)
      rw [Int.gcd_eq_natAbs] at this
      simp only [Int.natAbs_natCast] at this
      exact Nat.coprime_two_left.mp this
    · intro h
      have : (2 : ℤ).gcd (orderOf σ) = 1 := by
        rw [Int.gcd_eq_natAbs]
        simp only [Int.natAbs_natCast]
        exact Nat.coprime_two_left.mpr h
      have := ((Arche.Lessons.Astra.PermutationsConjugacy1.Powers.certificate σ).1 2 this).2
      exact_mod_cast this.symm
  · intro h
    obtain ⟨hc, hne, -, he⟩ := partd
    exact h 4 _ _ hne hc (isConj_iff.mpr ⟨_, he⟩)

/-! ### Exercise 13 -/

/-- x.grp.permutations.conjugacy.13.solution -/
theorem sol13 :
    (∀ (G : Type*) [Group G] [Finite G],
      Nat.card {p : G × G // Commute p.1 p.2} = Nat.card (ConjClasses G) * Nat.card G ∧
      (Nat.card {p : G × G // Commute p.1 p.2} : ℚ) / (Nat.card G : ℚ) ^ 2
        = (Nat.card (ConjClasses G) : ℚ) / Nat.card G) ∧
    (∀ n : ℕ, Nat.card (ConjClasses (Perm (Fin n))) = Nat.card (Nat.Partition n)) ∧
    Nat.card (Nat.Partition 3) = 3 ∧ Nat.card (Nat.Partition 4) = 5 ∧
    Nat.card (Nat.Partition 5) = 7 ∧
    (Nat.card {p : Perm (Fin 3) × Perm (Fin 3) // Commute p.1 p.2} : ℚ)
      / (Nat.card (Perm (Fin 3) × Perm (Fin 3))) = 1 / 2 ∧
    (Nat.card {p : Perm (Fin 4) × Perm (Fin 4) // Commute p.1 p.2} : ℚ)
      / (Nat.card (Perm (Fin 4) × Perm (Fin 4))) = 5 / 24 ∧
    (Nat.card {p : Perm (Fin 5) × Perm (Fin 5) // Commute p.1 p.2} : ℚ)
      / (Nat.card (Perm (Fin 5) × Perm (Fin 5))) = 7 / 120 := by
  obtain ⟨-, hn, -, -, h3, h4, h5, -⟩ :=
    Arche.Lessons.Astra.PermutationsConjugacy2.Partitions.certificate.{0}
  have val : ∀ n c : ℕ, Nat.card (Nat.Partition n) = c →
      (Nat.card {p : Perm (Fin n) × Perm (Fin n) // Commute p.1 p.2} : ℚ)
        / (Nat.card (Perm (Fin n) × Perm (Fin n))) = c / (n ! : ℚ) := by
    intro n c hc
    have hf : (n ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [card_comm_eq_card_conjClasses_mul_card, hn, hc, Nat.card_prod, Nat.card_perm, Nat.card_fin]
    push_cast
    field_simp
  refine ⟨fun G _ _ => ⟨card_comm_eq_card_conjClasses_mul_card G, ?_⟩, hn, h3, h4, h5, ?_, ?_, ?_⟩
  · have hf : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
    rw [card_comm_eq_card_conjClasses_mul_card]
    push_cast
    field_simp
  · rw [val 3 3 h3]; norm_num [Nat.factorial]
  · rw [val 4 5 h4]; norm_num [Nat.factorial]
  · rw [val 5 7 h5]; norm_num [Nat.factorial]

/-! ### Exercise 14 -/

lemma swapct {X : Type*} [Fintype X] [DecidableEq X] (a b : X) (h : a ≠ b) :
    (swap a b).cycleType = {2} := by
  rw [(isCycle_swap h).cycleType, card_supportFinset_swap h]

lemma mem_zp {G : Type*} [Group G] [Finite G] (x y : G) :
    y ∈ zpowers x ↔ ∃ i < orderOf x, x ^ i = y := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image]
  simp only [Finset.mem_range]

lemma conj_zpowers {G : Type*} [Group G] (g x : G) :
    (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers (g * x * g⁻¹) := by
  rw [MonoidHom.map_zpowers]; rfl

lemma norm_iff {G : Type*} [Group G] [Finite G] (x g : G) :
    g ∈ normalizer (zpowers x : Set G) ↔ g * x * g⁻¹ ∈ zpowers x := by
  constructor
  · intro h
    exact (mem_normalizer_iff.mp h x).mp (mem_zpowers x)
  · intro h
    apply mem_normalizer_fintype
    intro y hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    rw [← conj_zpow]
    exact zpow_mem h k

/-- The conjugates of `⟨c⟩` in `S_n` are the subgroups generated by the permutations of the
cycle type of `c`. -/
lemma conjugates_eq {n : ℕ} (c : Perm (Fin n)) :
    Set.range (fun g : Perm (Fin n) => (zpowers c).map (MulAut.conj g).toMonoidHom)
      = {K | ∃ d : Perm (Fin n), d.cycleType = c.cycleType ∧ K = zpowers d} := by
  ext K
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g * c * g⁻¹, cycleType_conj, conj_zpowers g c⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr hd.symm)
    exact ⟨g, by simp only [conj_zpowers, hg]⟩

lemma generators {n m : ℕ} (d : Perm (Fin n)) (hd : d.cycleType = {m}) :
    orderOf d = m := by
  rw [← lcm_cycleType, hd]; simp

lemma count_conj {n : ℕ} (c : Perm (Fin n)) (N : ℕ)
    (hN : Nat.card (normalizer (zpowers c : Set (Perm (Fin n)))) = N) :
    Nat.card (Set.range (fun g : Perm (Fin n) => (zpowers c).map (MulAut.conj g).toMonoidHom))
      * N = n ! := by
  have h := (Arche.Lessons.Cosets.Statements.ConjugatesOfSubgroupCount.conjugatesOfSubgroupCount
    (zpowers c)).1
  obtain ⟨e, -⟩ := h
  rw [← Nat.card_congr e, ← hN, mul_comm, ← Subgroup.index_eq_card, Subgroup.card_mul_index,
    Nat.card_perm, Nat.card_fin]

/-- x.grp.permutations.conjugacy.14.solution -/
theorem sol14 :
    (∀ (n : ℕ) (c : Perm (Fin n)),
      Set.range (fun g : Perm (Fin n) => (zpowers c).map (MulAut.conj g).toMonoidHom)
        = {K | ∃ d : Perm (Fin n), d.cycleType = c.cycleType ∧ K = zpowers d}) ∧
    (let c : Perm (Fin 4) := finRotate 4
     let H := zpowers c
     Nat.card (Set.range (fun g : Perm (Fin 4) => H.map (MulAut.conj g).toMonoidHom)) = 3 ∧
     Nat.card (normalizer (H : Set (Perm (Fin 4)))) = 8 ∧
     normalizer (H : Set (Perm (Fin 4))) = closure {c, swap 0 2} ∧
     Nat.card (closure ({c, swap 0 2} : Set (Perm (Fin 4)))) = 8 ∧
     swap 0 2 * c * (swap 0 2)⁻¹ = c⁻¹ ∧
     Nat.card {d : Perm (Fin 4) // d.cycleType = {4}} = 6 ∧
     (∀ d : Perm (Fin 4), d.cycleType = {4} →
        d ≠ d ^ 3 ∧ (d ^ 2).cycleType = {2, 2} ∧
        ∀ x ∈ zpowers d, (x.cycleType = {4} ↔ x = d ∨ x = d ^ 3))) ∧
    (let c : Perm (Fin 5) := finRotate 5
     let K := zpowers c
     let ρ : Perm (Fin 5) := List.formPerm [1, 2, 4, 3]
     Nat.card (Set.range (fun g : Perm (Fin 5) => K.map (MulAut.conj g).toMonoidHom)) = 6 ∧
     Nat.card (normalizer (K : Set (Perm (Fin 5)))) = 20 ∧
     orderOf ρ = 4 ∧ ρ * c * ρ⁻¹ = c ^ 2 ∧ ρ ∈ normalizer (K : Set (Perm (Fin 5))) ∧
     Nat.card {d : Perm (Fin 5) // d.cycleType = {5}} = 24 ∧
     (∀ d : Perm (Fin 5), d.cycleType = {5} →
        Nat.card {x : Perm (Fin 5) // x ∈ zpowers d ∧ x.cycleType = {5}} = 4)) := by
  refine ⟨fun n c => conjugates_eq c, ?_, ?_⟩
  · intro c H
    have hc : c.cycleType = {4} := by
      rw [show c = finRotate 4 from rfl, cycleType_finRotate_of_le (by norm_num)]
    have ho : orderOf c = 4 := generators c hc
    have mem : ∀ y, y ∈ H ↔ ∃ i : Fin 4, c ^ (i : ℕ) = y := by
      intro y
      rw [mem_zp, ho]
      exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, e⟩⟩
    have nm : ∀ g, g ∈ normalizer (H : Set (Perm (Fin 4)))
        ↔ ∃ i : Fin 4, c ^ (i : ℕ) = g * c * g⁻¹ := fun g => (norm_iff c g).trans (mem _)
    have N8 : Nat.card (normalizer (H : Set (Perm (Fin 4)))) = 8 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight nm), Nat.card_eq_fintype_card]
      decide
    have hsw : swap 0 2 * c * (swap 0 2)⁻¹ = c⁻¹ := by decide
    have cl : normalizer (H : Set (Perm (Fin 4))) = closure {c, swap 0 2} := by
      apply le_antisymm
      · intro g hg
        have key : ∀ g : Perm (Fin 4), (∃ i : Fin 4, c ^ (i : ℕ) = g * c * g⁻¹) →
            ∃ i : Fin 4, ∃ j : Fin 2, g = c ^ (i : ℕ) * swap 0 2 ^ (j : ℕ) := by decide
        obtain ⟨i, j, e⟩ := key g ((nm g).mp hg)
        rw [e]
        exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
          (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)
      · rw [closure_le]
        intro g hg
        rcases hg with rfl | hg
        · exact le_normalizer (mem_zpowers c)
        · rw [Set.mem_singleton_iff] at hg
          subst hg
          exact (norm_iff c _).mpr (hsw ▸ inv_mem (mem_zpowers c))
    refine ⟨?_, N8, cl, cl ▸ N8, hsw, ?_, ?_⟩
    · have := count_conj c 8 N8
      have f : (4 : ℕ)! = 24 := rfl
      rw [f] at this
      change Nat.card _ * 8 = 24 at this
      change Nat.card (Set.range (fun g : Perm (Fin 4) =>
        (zpowers c).map (MulAut.conj g).toMonoidHom)) = 3
      omega
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_of_cycleType]
      decide
    · intro d hd
      obtain ⟨g, rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (hc.trans hd.symm))
      have h2 : (c ^ 2).cycleType = {2, 2} := by
        have e : c ^ 2 = swap 0 2 * swap 1 3 := by decide
        have dj : Perm.Disjoint (swap (0 : Fin 4) 2) (swap 1 3) := by
          unfold Perm.Disjoint; decide
        rw [e, dj.cycleType_mul, swapct 0 2 (by decide), swapct 1 3 (by decide)]
        rfl
      have hd2 : ((g * c * g⁻¹) ^ 2).cycleType = {2, 2} := by
        rw [conj_pow, cycleType_conj, h2]
      have od : orderOf (g * c * g⁻¹) = 4 := generators _ hd
      have h3 : ((g * c * g⁻¹) ^ 3).cycleType = {4} := by
        have e : (g * c * g⁻¹) ^ 3 = (g * c * g⁻¹)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_succ]
          have := pow_orderOf_eq_one (g * c * g⁻¹)
          rwa [od] at this
        rw [e, cycleType_inv, hd]
      refine ⟨?_, hd2, ?_⟩
      · intro e
        have := pow_injOn_Iio_orderOf (x := g * c * g⁻¹) (show 1 ∈ Set.Iio _ by rw [od]; simp)
          (show 3 ∈ Set.Iio _ by rw [od]; simp) (by simpa only [pow_one] using e)
        omega
      · intro x hx
        constructor
        · intro hx4
          obtain ⟨i, hi, rfl⟩ := (mem_zp _ _).mp hx
          rw [od] at hi
          interval_cases i
          · rw [pow_zero, cycleType_one] at hx4
            exact absurd hx4.symm (Multiset.singleton_ne_zero _)
          · exact Or.inl (pow_one _)
          · rw [hd2] at hx4
            exact absurd hx4 (by decide)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact hd
          · exact h3
  · intro c K ρ
    have hc : c.cycleType = {5} := by
      rw [show c = finRotate 5 from rfl, cycleType_finRotate_of_le (by norm_num)]
    have ho : orderOf c = 5 := generators c hc
    have mem : ∀ y, y ∈ K ↔ ∃ i : Fin 5, c ^ (i : ℕ) = y := by
      intro y
      rw [mem_zp, ho]
      exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨i, e⟩ => ⟨i, i.2, e⟩⟩
    have nm : ∀ g, g ∈ normalizer (K : Set (Perm (Fin 5)))
        ↔ ∃ i : Fin 5, c ^ (i : ℕ) = g * c * g⁻¹ := fun g => (norm_iff c g).trans (mem _)
    have N20 : Nat.card (normalizer (K : Set (Perm (Fin 5)))) = 20 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight nm), Nat.card_eq_fintype_card]
      decide +kernel
    have hρ : ρ * c * ρ⁻¹ = c ^ 2 := by decide
    have oρ : orderOf ρ = 4 := by
      have h4 : ρ ^ 4 = 1 := by decide
      have h2 : ρ ^ 2 ≠ 1 := by decide
      exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
    refine ⟨?_, N20, oρ, hρ, (norm_iff c ρ).mpr (hρ ▸ pow_mem (mem_zpowers c) 2), ?_, ?_⟩
    · have := count_conj c 20 N20
      have f : (5 : ℕ)! = 120 := rfl
      rw [f] at this
      change Nat.card (Set.range (fun g : Perm (Fin 5) =>
        (zpowers c).map (MulAut.conj g).toMonoidHom)) = 6
      omega
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_of_cycleType]
      decide
    · intro d hd
      have od : orderOf d = 5 := generators _ hd
      have iff : ∀ x, (x ∈ zpowers d ∧ x.cycleType = {5})
          ↔ x ∈ (Finset.Ico 1 5).image (fun i => d ^ i) := by
        intro x
        rw [Finset.mem_image]
        have pw : ∀ i ∈ Finset.Ico 1 5, (d ^ i).cycleType = {5} := by
          intro i hi
          have cop : (i : ℤ).gcd (orderOf d) = 1 := by
            rw [od, Int.gcd_eq_natAbs]
            simp only [Int.natAbs_natCast]
            rw [Finset.mem_Ico] at hi
            obtain ⟨h1, h5⟩ := hi
            interval_cases i <;> rfl
          have := ((Arche.Lessons.Astra.PermutationsConjugacy1.Powers.certificate d).1 i cop).1
          rw [zpow_natCast] at this
          rw [this, hd]
        constructor
        · rintro ⟨hx, hx5⟩
          obtain ⟨i, hi, rfl⟩ := (mem_zp _ _).mp hx
          refine ⟨i, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_, od ▸ hi⟩, rfl⟩
          rintro rfl
          rw [pow_zero, cycleType_one] at hx5
          exact Multiset.singleton_ne_zero _ hx5.symm
        · rintro ⟨i, hi, rfl⟩
          exact ⟨pow_mem (mem_zpowers d) i, pw i hi⟩
      rw [Nat.card_congr (Equiv.subtypeEquivRight iff), Nat.card_eq_fintype_card,
        Fintype.card_coe, Finset.card_image_of_injOn, Nat.card_Ico]
      intro i hi j hj e
      rw [Finset.coe_Ico] at hi hj
      exact pow_injOn_Iio_orderOf (x := d) (show i < orderOf d by rw [od]; exact hi.2)
        (show j < orderOf d by rw [od]; exact hj.2) e

/-! ### Exercise 15 -/

/-- x.grp.permutations.conjugacy.15.solution -/
theorem sol15 :
    let V : Set (Perm (Fin 4)) :=
      {g | g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨ g = swap 0 3 * swap 1 2}
    let W : Set (Perm (Fin 4)) := {g | g = 1 ∨ g = swap 0 1 * swap 2 3}
    let c : Perm (Fin 4) := finRotate 4
    let T : Set (Perm (Fin 4)) := {g | g = 1 ∨ g.cycleType = {3}}
    (∀ N : Subgroup (Perm (Fin 4)), N.Normal → ∀ a b : Perm (Fin 4),
      a ∈ N → a.cycleType = b.cycleType → b ∈ N) ∧
    (∃ N : Subgroup (Perm (Fin 4)), (N : Set (Perm (Fin 4))) = V ∧ N.Normal) ∧
    (swap 1 2 : Perm (Fin 4)) * (swap 0 1 * swap 2 3) * (swap 1 2)⁻¹ = swap 0 2 * swap 1 3 ∧
    (¬ ∃ N : Subgroup (Perm (Fin 4)), (N : Set (Perm (Fin 4))) = W ∧ N.Normal) ∧
    swap 0 1 * c * (swap 0 1)⁻¹ ∉ zpowers c ∧
    (¬ (zpowers c).Normal) ∧
    Nat.card T = 9 ∧ (∀ a ∈ T, ∀ g : Perm (Fin 4), g * a * g⁻¹ ∈ T) ∧
    (¬ ∃ N : Subgroup (Perm (Fin 4)), (N : Set (Perm (Fin 4))) = T) := by
  intro V W c T
  have classes : ∀ N : Subgroup (Perm (Fin 4)), N.Normal → ∀ a b : Perm (Fin 4),
      a ∈ N → a.cycleType = b.cycleType → b ∈ N := by
    intro N hN a b ha h
    obtain ⟨g, rfl⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr h)
    exact hN.conj_mem a ha g
  have hV : swap 1 2 * (swap 0 1 * swap 2 3) * (swap 1 2)⁻¹
      = (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by decide
  have nc : swap 0 1 * c * (swap 0 1)⁻¹ ∉ zpowers c := by
    have ho : orderOf c = 4 := by
      have hc : c.cycleType = {4} := by
        rw [show c = finRotate 4 from rfl, cycleType_finRotate_of_le (by norm_num)]
      exact generators c hc
    rw [mem_zp, ho]
    rintro ⟨i, hi, e⟩
    have : ∀ i : Fin 4, c ^ (i : ℕ) ≠ swap 0 1 * c * (swap 0 1)⁻¹ := by decide
    exact this ⟨i, hi⟩ e
  have Tc : Nat.card T = 9 := by
    have h8 : ({g | g.cycleType = {3}} : Finset (Perm (Fin 4))).card = 8 := by
      rw [card_of_cycleType]; decide
    have e : T = ↑(insert (1 : Perm (Fin 4))
        ({g | g.cycleType = {3}} : Finset (Perm (Fin 4)))) := by
      ext g; simp [T]
    rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem, h8]
    rw [Finset.mem_filter, cycleType_one]
    exact fun h => Multiset.singleton_ne_zero _ h.2.symm
  refine ⟨classes, ?_, hV, ?_, nc, ?_, Tc, ?_, ?_⟩
  · have mul : ∀ a b : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (b = 1 ∨ b = swap 0 1 * swap 2 3 ∨ b = swap 0 2 * swap 1 3 ∨ b = swap 0 3 * swap 1 2) →
        (a * b = 1 ∨ a * b = swap 0 1 * swap 2 3 ∨ a * b = swap 0 2 * swap 1 3
          ∨ a * b = swap 0 3 * swap 1 2) := by decide
    have inv : ∀ a : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (a⁻¹ = 1 ∨ a⁻¹ = swap 0 1 * swap 2 3 ∨ a⁻¹ = swap 0 2 * swap 1 3
          ∨ a⁻¹ = swap 0 3 * swap 1 2) := by decide
    have conj : ∀ a g : Perm (Fin 4),
        (a = 1 ∨ a = swap 0 1 * swap 2 3 ∨ a = swap 0 2 * swap 1 3 ∨ a = swap 0 3 * swap 1 2) →
        (g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = swap 0 1 * swap 2 3
          ∨ g * a * g⁻¹ = swap 0 2 * swap 1 3 ∨ g * a * g⁻¹ = swap 0 3 * swap 1 2) := by
      decide +kernel
    exact ⟨{ carrier := V, one_mem' := Or.inl rfl, mul_mem' := fun ha hb => mul _ _ ha hb,
             inv_mem' := fun ha => inv _ ha }, rfl, ⟨fun a ha g => conj a g ha⟩⟩
  · rintro ⟨N, e, hN⟩
    have h1 : swap 0 1 * swap 2 3 ∈ N := by
      rw [← SetLike.mem_coe, e]; exact Or.inr rfl
    have h2 := hN.conj_mem _ h1 (swap 1 2)
    rw [hV, ← SetLike.mem_coe, e] at h2
    exact absurd h2 (show ¬ (_ = _ ∨ _ = _) by decide)
  · intro h
    exact nc (h.conj_mem c (mem_zpowers c) _)
  · rintro a (rfl | ha) g
    · exact Or.inl (by group)
    · exact Or.inr (by rw [cycleType_conj]; exact ha)
  · rintro ⟨N, e⟩
    have h := N.card_subgroup_dvd_card
    have : Nat.card N = 9 := by
      rw [← Tc, ← e]; rfl
    rw [this, Nat.card_perm, Nat.card_fin] at h
    exact absurd h (by decide)

/-! ### Exercise 16 -/

lemma lcm_eq_prod_iff (s : Finset ℕ) (h0 : ∀ a ∈ s, a ≠ 0) :
    s.lcm id = s.prod id ↔ (s : Set ℕ).Pairwise Nat.Coprime := by
  constructor
  · intro h a ha b hb hab
    have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    set t := (s.erase a).erase b with ht
    have hs : s = insert a (insert b t) := by
      rw [ht, Finset.insert_erase hb', Finset.insert_erase ha]
    have at1 : a ∉ insert b t := by simp [ht, hab]
    have bt : b ∉ t := by simp [ht]
    have hp : s.prod id = a * b * t.prod id := by
      conv_lhs => rw [hs]
      rw [Finset.prod_insert at1, Finset.prod_insert bt]
      simp [mul_assoc]
    have hd : s.lcm id ∣ Nat.lcm a b * t.prod id := by
      apply Finset.lcm_dvd
      intro x hx
      rw [hs] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (Nat.dvd_lcm_left _ _).mul_right _
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (Nat.dvd_lcm_right _ _).mul_right _
      · exact (Finset.dvd_prod_of_mem id hx).mul_left _
    rw [h, hp] at hd
    have ht0 : 0 < t.prod id := Finset.prod_pos fun x hx =>
      Nat.pos_of_ne_zero (h0 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    have hab' : a * b ∣ Nat.lcm a b := Nat.dvd_of_mul_dvd_mul_right ht0 hd
    have l0 : 0 < Nat.lcm a b := Nat.lcm_pos (Nat.pos_of_ne_zero (h0 a ha))
      (Nat.pos_of_ne_zero (h0 b hb))
    have : Nat.gcd a b * Nat.lcm a b ∣ 1 * Nat.lcm a b := by
      rw [Nat.gcd_mul_lcm, one_mul]; exact hab'
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right l0 this)
  · intro h
    exact Finset.lcm_eq_prod h

lemma criterion {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    centralizer ({σ} : Set (Perm X)) = zpowers σ ↔
      σ.partition.parts.Nodup ∧
      ∀ a ∈ σ.partition.parts, ∀ b ∈ σ.partition.parts, a ≠ b → Nat.Coprime a b := by
  have le : zpowers σ ≤ centralizer ({σ} : Set (Perm X)) := by
    rw [zpowers_le, mem_centralizer_singleton_iff]
    exact Commute.refl σ
  have eqiff : centralizer ({σ} : Set (Perm X)) = zpowers σ ↔
      Nat.card (centralizer ({σ} : Set (Perm X))) = orderOf σ := by
    rw [← Nat.card_zpowers]
    constructor
    · intro h; rw [h]
    · intro h
      exact (Subgroup.eq_of_le_of_card_ge le h.le).symm
  have two : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha => two_le_of_mem_cycleType ha
  have hsum : σ.cycleType.sum ≤ Fintype.card X := by
    rw [sum_cycleType]; exact Finset.card_le_univ _
  rw [eqiff, nat_card_centralizer, ← lcm_cycleType, parts_partition, ← sum_cycleType]
  set m := σ.cycleType with hm
  set f := Fintype.card X - m.sum with hf
  set F := ∏ n ∈ m.toFinset, (m.count n)! with hF
  have lcm_dvd : m.lcm ∣ m.prod := Multiset.lcm_dvd.mpr fun a ha => Multiset.dvd_prod ha
  have ppos : 0 < m.prod := Multiset.prod_pos fun a ha => by have := two a ha; omega
  have F1 : F = 1 ↔ m.Nodup := by
    rw [hF, Finset.prod_eq_one_iff, Multiset.nodup_iff_count_le_one]
    constructor
    · intro h a
      by_cases ha : a ∈ m
      · exact Nat.factorial_eq_one.mp (h a (Multiset.mem_toFinset.mpr ha))
      · rw [Multiset.count_eq_zero_of_notMem ha]; omega
    · exact fun h a _ => Nat.factorial_eq_one.mpr (h a)
  have pc : m.Nodup → (m.prod = m.lcm ↔ ∀ a ∈ m, ∀ b ∈ m, a ≠ b → Nat.Coprime a b) := by
    intro nd
    have h := lcm_eq_prod_iff m.toFinset (fun a ha => by
      have := two a (Multiset.mem_toFinset.mp ha); omega)
    have e1 : m.toFinset.lcm id = m.lcm := by
      rw [Finset.lcm_def, Multiset.toFinset_val, nd.dedup, Multiset.map_id]
    have e2 : m.toFinset.prod id = m.prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, nd.dedup, Multiset.map_id]
    rw [e1, e2] at h
    rw [eq_comm, h]
    constructor
    · intro g a ha b hb hab
      exact g (Multiset.mem_toFinset.mpr ha) (Multiset.mem_toFinset.mpr hb) hab
    · intro g a ha b hb hab
      exact g a (Multiset.mem_toFinset.mp ha) b (Multiset.mem_toFinset.mp hb) hab
  have main : f ! * m.prod * F = m.lcm ↔ f ≤ 1 ∧ F = 1 ∧ m.prod = m.lcm := by
    constructor
    · intro h
      have l0 : 0 < m.lcm := h ▸ Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) ppos)
        (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
      have le1 : m.lcm ≤ m.prod := Nat.le_of_dvd ppos lcm_dvd
      have e : f ! * F * m.prod = m.lcm := by rw [← h]; ring
      have pos : 0 < f ! * F := Nat.mul_pos (Nat.factorial_pos _)
        (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
      have le2 : f ! * F * m.prod ≤ 1 * m.prod := by omega
      have one : f ! * F = 1 := by
        have := Nat.le_of_mul_le_mul_right le2 ppos
        omega
      obtain ⟨a, b⟩ := mul_eq_one.mp one
      refine ⟨Nat.factorial_eq_one.mp a, b, ?_⟩
      rw [one, one_mul] at e
      exact e
    · rintro ⟨a, b, c⟩
      rw [Nat.factorial_eq_one.mpr a, b, c]; ring
  rw [main, F1, Multiset.nodup_add]
  constructor
  · rintro ⟨hf1, nd, hp⟩
    have co := (pc nd).mp hp
    refine ⟨⟨nd, ?_, ?_⟩, ?_⟩
    · exact Multiset.nodup_iff_count_le_one.mpr fun a => by
        rw [Multiset.count_replicate]; split <;> omega
    · rw [Multiset.disjoint_left]
      intro a ha h1
      have := Multiset.eq_of_mem_replicate h1
      have := two a ha
      omega
    · intro a ha b hb hab
      rcases Multiset.mem_add.mp ha with ha | ha
      · rcases Multiset.mem_add.mp hb with hb | hb
        · exact co a ha b hb hab
        · rw [Multiset.eq_of_mem_replicate hb]; exact Nat.coprime_one_right _
      · rw [Multiset.eq_of_mem_replicate ha]; exact Nat.coprime_one_left _
  · rintro ⟨⟨nd, ndr, -⟩, co⟩
    refine ⟨?_, nd, (pc nd).mpr fun a ha b hb => co a (Multiset.mem_add.mpr (Or.inl ha)) b
      (Multiset.mem_add.mpr (Or.inl hb))⟩
    have := Multiset.nodup_iff_count_le_one.mp ndr 1
    rwa [Multiset.count_replicate_self] at this

/-- x.grp.permutations.conjugacy.16.solution -/
theorem sol16 :
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (σ : Perm X),
      centralizer ({σ} : Set (Perm X)) = zpowers σ ↔
        σ.partition.parts.Nodup ∧
        ∀ a ∈ σ.partition.parts, ∀ b ∈ σ.partition.parts, a ≠ b → Nat.Coprime a b) ∧
    (∀ n, 1 ≤ n → n < 5 → ∀ σ : Perm (Fin n),
      centralizer ({σ} : Set (Perm (Fin n))) = zpowers σ →
        σ.partition.parts = {n} ∨ σ.partition.parts = {n - 1, 1}) ∧
    (let σ : Perm (Fin 5) := List.formPerm [0, 1, 2] * swap 3 4
     σ.partition.parts = {3, 2} ∧ orderOf σ = 6 ∧
     Nat.card (centralizer ({σ} : Set (Perm (Fin 5)))) = 6 ∧
     centralizer ({σ} : Set (Perm (Fin 5))) = zpowers σ) ∧
    (∀ σ : Perm (Fin 7), σ.cycleType = {3, 4} → centralizer {σ} = zpowers σ) ∧
    (∀ σ : Perm (Fin 8), σ.cycleType = {3, 4} → centralizer {σ} = zpowers σ) ∧
    (∀ σ : Perm (Fin 6), σ.cycleType = {3, 2} → centralizer {σ} = zpowers σ) ∧
    (∀ σ : Perm (Fin 9), σ.cycleType = {3, 6} → centralizer {σ} ≠ zpowers σ) ∧
    (∃ σ : Perm (Fin 7), σ.cycleType = {3, 4}) ∧ (∃ σ : Perm (Fin 8), σ.cycleType = {3, 4}) ∧
    (∃ σ : Perm (Fin 6), σ.cycleType = {3, 2}) ∧ (∃ σ : Perm (Fin 9), σ.cycleType = {3, 6}) := by
  have parts : ∀ (n : ℕ) (σ : Perm (Fin n)) (m : Multiset ℕ), σ.cycleType = m →
      σ.partition.parts = m + Multiset.replicate (n - m.sum) 1 := by
    intro n σ m h
    rw [parts_partition, ← sum_cycleType, h, Fintype.card_fin]
  refine ⟨fun X _ _ σ => criterion σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n h1 h5 σ h
    obtain ⟨nd, co⟩ := (criterion σ).mp h
    have key : ∀ k : Fin 5, 1 ≤ (k : ℕ) → ∀ u ∈ (Finset.Icc 1 4).powerset, u.sum id = (k : ℕ) →
        (∀ a ∈ u, ∀ b ∈ u, a ≠ b → Nat.gcd a b = 1) →
        u.val = {(k : ℕ)} ∨ u.val = {(k : ℕ) - 1, 1} := by decide +kernel
    have hsum : σ.partition.parts.sum = n := by rw [σ.partition.parts_sum, Fintype.card_fin]
    let u : Finset ℕ := ⟨σ.partition.parts, nd⟩
    have hu : u ∈ (Finset.Icc 1 4).powerset := by
      rw [Finset.mem_powerset]
      intro a ha
      have ha' : a ∈ σ.partition.parts := ha
      have h0 := σ.partition.parts_pos ha'
      have h1 := Multiset.le_sum_of_mem ha'
      rw [Finset.mem_Icc]; omega
    have hs : u.sum id = n := by
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id]; exact hsum
    exact key ⟨n, h5⟩ h1 u hu hs co
  · intro σ
    have dj : Perm.Disjoint (List.formPerm [(0 : Fin 5), 1, 2]) (swap 3 4) := by
      unfold Perm.Disjoint; decide
    have h3 : (List.formPerm [(0 : Fin 5), 1, 2]).cycleType = {3} := by
      have c : (List.formPerm [(0 : Fin 5), 1, 2]).IsThreeCycle := by
        have e : (List.formPerm [(0 : Fin 5), 1, 2]) = swap 0 1 * swap 1 2 := by decide
        rw [e, swap_comm 0 1]
        exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
      exact c.cycleType
    have ct : σ.cycleType = {3, 2} := by
      rw [dj.cycleType_mul, h3, swapct 3 4 (by decide)]
      rfl
    have pp : σ.partition.parts = {3, 2} := by
      rw [parts 5 σ _ ct]; rfl
    have eq : centralizer ({σ} : Set (Perm (Fin 5))) = zpowers σ :=
      (criterion σ).mpr (by rw [pp]; decide)
    have o : orderOf σ = 6 := by rw [← lcm_cycleType, ct]; simp; decide
    exact ⟨pp, o, by rw [eq, Nat.card_zpowers, o], eq⟩
  · intro σ h
    exact (criterion σ).mpr (by rw [parts 7 σ _ h]; decide)
  · intro σ h
    exact (criterion σ).mpr (by rw [parts 8 σ _ h]; decide)
  · intro σ h
    exact (criterion σ).mpr (by rw [parts 6 σ _ h]; decide)
  · intro σ h e
    have := (criterion σ).mp e
    rw [parts 9 σ _ h] at this
    exact absurd (this.2 3 (by decide) 6 (by decide) (by decide)) (by decide)
  · exact (exists_with_cycleType_iff (Fin 7)).mpr (by decide)
  · exact (exists_with_cycleType_iff (Fin 8)).mpr (by decide)
  · exact (exists_with_cycleType_iff (Fin 6)).mpr (by decide)
  · exact (exists_with_cycleType_iff (Fin 9)).mpr (by decide)

/-! ### Exercise 18 -/

/-- x.grp.permutations.conjugacy.18.solution -/
theorem sol18 (X : Type*) [Fintype X] [DecidableEq X] (σ : Perm X) :
    (∃ s t : Perm X, s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ t * s = σ ∧ s * σ * s⁻¹ = σ⁻¹) ∧
    IsConj σ σ⁻¹ := by
  let st := SameCycle.setoid σ
  let r : X → X := fun x => (Quotient.mk st x).out
  have hr : ∀ x, σ.SameCycle (r x) x := fun x => Quotient.mk_out (s := st) x
  choose k hk using hr
  have rinv : ∀ (m : ℤ) (x : X), r ((σ ^ m) x) = r x := by
    intro m x
    show (Quotient.mk st ((σ ^ m) x)).out = (Quotient.mk st x).out
    have : Quotient.mk st ((σ ^ m) x) = Quotient.mk st x :=
      Quotient.sound (show σ.SameCycle ((σ ^ m) x) x from
        sameCycle_zpow_left.mpr (SameCycle.refl σ x))
    rw [this]
  have neg : ∀ (a b : ℤ) (y : X), (σ ^ a) y = (σ ^ b) y → (σ ^ (-a)) y = (σ ^ (-b)) y := by
    intro a b y h
    have := congrArg (fun z => (σ ^ (-a - b)) z) h
    simp only [← Perm.mul_apply, ← zpow_add] at this
    rw [show -a - b + a = -b by ring, show -a - b + b = -a by ring] at this
    exact this.symm
  let f : X → X := fun x => (σ ^ (-(k x))) (r x)
  have key : ∀ (m : ℤ) (x : X), f ((σ ^ m) (r x)) = (σ ^ (-m)) (r x) := by
    intro m x
    have hrr : r (r x) = r x := by
      have := rinv (-(k x)) x
      have e : (σ ^ (-(k x))) x = r x := by
        conv_lhs => arg 2; rw [← hk x]
        rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
      rwa [e] at this
    set y := (σ ^ m) (r x) with hy
    have ry : r y = r x := by rw [hy, rinv, hrr]
    have h : (σ ^ (k y)) (r x) = (σ ^ m) (r x) := by rw [← ry, hk y]; rw [hy, ry]
    show (σ ^ (-(k y))) (r y) = _
    rw [ry]
    exact neg _ _ _ h
  have fx : ∀ x, f (f x) = x := by
    intro x
    show f ((σ ^ (-(k x))) (r x)) = x
    rw [key, neg_neg, hk x]
  let s : Perm X := ⟨f, f, fx, fx⟩
  have s2 : s * s = 1 := Equiv.ext fun x => fx x
  have conj : ∀ x, s (σ (s x)) = σ⁻¹ x := by
    intro x
    have h1 : σ (f x) = (σ ^ (1 + -(k x))) (r x) := by
      rw [zpow_add, zpow_one]; rfl
    show f (σ (f x)) = σ⁻¹ x
    rw [h1, key]
    conv_rhs => arg 2; rw [← hk x]
    rw [← zpow_neg_one, ← Perm.mul_apply, ← zpow_add]
    congr 2
    ring
  have c : s * σ * s⁻¹ = σ⁻¹ := by
    have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left s2
    rw [si]
    exact Equiv.ext fun x => conj x
  refine ⟨⟨s, σ * s, by rw [sq, s2], ?_, by rw [mul_assoc, s2, mul_one], c⟩,
    isConj_iff.mpr ⟨s, c⟩⟩
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left s2
  rw [sq]
  calc σ * s * (σ * s) = σ * (s * σ * s⁻¹) := by rw [si]; group
    _ = 1 := by rw [c, mul_inv_cancel]

/-! ### Exercise 17 -/

/-- The order of the centraliser in `S_n` of a permutation whose cycles of length `≥ 2`
have the lengths `m`. -/
def z (n : ℕ) (m : Multiset ℕ) : ℕ :=
  (n - m.sum)! * m.prod * ∏ a ∈ m.toFinset, (m.count a)!

/-- The size of the class of `σ`. -/
def cls {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  ({g : Perm (Fin n) | g.cycleType = σ.cycleType} : Finset (Perm (Fin n))).card

lemma cls_eq_conj {n : ℕ} (σ : Perm (Fin n)) : Nat.card {g : Perm (Fin n) // IsConj σ g} = cls σ := by
  rw [cls, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by
    rw [isConj_iff_cycleType_eq, eq_comm])

lemma valid {n : ℕ} (σ : Perm (Fin n)) :
    σ.cycleType.sum ≤ n ∧ ∀ a ∈ σ.cycleType, 2 ≤ a := by
  refine ⟨?_, fun a ha => two_le_of_mem_cycleType ha⟩
  rw [sum_cycleType]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

lemma cls_mul {n : ℕ} (σ : Perm (Fin n)) : cls σ * z n σ.cycleType = n ! := by
  have := card_of_cycleType_mul_eq (Fin n) σ.cycleType
  rw [Fintype.card_fin, ite_eq_left (valid σ)] at this
  exact this

def enum : ℕ → ℕ → ℕ → List (Multiset ℕ)
  | 0, _, _ => [0]
  | f + 1, n, lo => 0 :: (List.range (n + 1)).flatMap
      (fun a => if lo ≤ a then (enum f (n - a) a).map (a ::ₘ ·) else [])

lemma mem_enum (f n lo : ℕ) (m : Multiset ℕ) (h1 : ∀ a ∈ m, lo ≤ a) (h2 : m.sum ≤ n)
    (h3 : m.card ≤ f) : m ∈ enum f n lo := by
  induction f generalizing n lo m with
  | zero =>
    rw [Nat.le_zero, Multiset.card_eq_zero] at h3
    simp [enum, h3]
  | succ f ih =>
    rw [enum, List.mem_cons]
    by_cases h0 : m = 0
    · exact Or.inl h0
    right
    have ne : m.toFinset.Nonempty := by simpa using h0
    set a := m.toFinset.min' ne with ha
    have am : a ∈ m := Multiset.mem_toFinset.mp (m.toFinset.min'_mem ne)
    have e : a ::ₘ m.erase a = m := Multiset.cons_erase am
    have hs : a + (m.erase a).sum = m.sum := by rw [← Multiset.sum_cons, e]
    have hc : (m.erase a).card + 1 = m.card := by rw [← Multiset.card_cons a, e]
    rw [List.mem_flatMap]
    refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
    rw [ite_eq_left (h1 a am), List.mem_map]
    refine ⟨m.erase a, ih _ _ _ ?_ (by omega) (by omega), e⟩
    intro b hb
    exact m.toFinset.min'_le b (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hb))

lemma table (n : ℕ) (L : List (Multiset ℕ × ℕ))
    (h1 : ∀ m ∈ enum n n 2, m ∈ L.map Prod.fst)
    (h2 : ∀ e ∈ L, (e.1.sum ≤ n ∧ ∀ a ∈ e.1, 2 ≤ a) ∧ e.2 * z n e.1 = n !)
    (h3 : (L.map Prod.fst).Nodup) (h4 : (L.map Prod.snd).sum = n !) :
    (∀ σ : Perm (Fin n), (σ.cycleType, cls σ) ∈ L) ∧
    (∀ e ∈ L, ∃ σ : Perm (Fin n), σ.cycleType = e.1 ∧ cls σ = e.2) ∧
    (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).sum = n ! := by
  have zpos : ∀ e ∈ L, 0 < z n e.1 := fun e he => Nat.pos_of_ne_zero fun h => by
    have := (h2 e he).2
    rw [h, mul_zero] at this
    exact (Nat.factorial_pos n).ne this
  refine ⟨fun σ => ?_, fun e he => ?_, h3, h4⟩
  · have v := valid σ
    have c2 : σ.cycleType.card ≤ n := by
      have := Multiset.card_nsmul_le_sum (a := 2) v.2
      rw [smul_eq_mul] at this
      omega
    obtain ⟨e, he, h⟩ := List.mem_map.mp (h1 _ (mem_enum n n 2 _ v.2 v.1 c2))
    have : cls σ = e.2 := by
      have a := cls_mul σ
      rw [← h, ← (h2 e he).2] at a
      exact Nat.eq_of_mul_eq_mul_right (zpos e he) a
    rw [this, ← h]; exact he
  · obtain ⟨σ, hσ⟩ := (exists_with_cycleType_iff (Fin n)).mpr
      (show e.1.sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ e.1, 2 ≤ a by
        rw [Fintype.card_fin]; exact (h2 e he).1)
    refine ⟨σ, hσ, ?_⟩
    have a := cls_mul σ
    rw [hσ, ← (h2 e he).2] at a
    exact Nat.eq_of_mul_eq_mul_right (zpos e he) a

def T3 : List (Multiset ℕ × ℕ) := [(0, 1), ({2}, 3), ({3}, 2)]
def T4 : List (Multiset ℕ × ℕ) := [(0, 1), ({2}, 6), ({2, 2}, 3), ({3}, 8), ({4}, 6)]
def T5 : List (Multiset ℕ × ℕ) :=
  [(0, 1), ({2}, 10), ({2, 2}, 15), ({3}, 20), ({3, 2}, 20), ({4}, 30), ({5}, 24)]
def T6 : List (Multiset ℕ × ℕ) :=
  [(0, 1), ({2}, 15), ({2, 2}, 45), ({2, 2, 2}, 15), ({3}, 40), ({3, 2}, 120), ({3, 3}, 40),
    ({4}, 90), ({4, 2}, 90), ({5}, 144), ({6}, 120)]
def T7 : List (Multiset ℕ × ℕ) :=
  [(0, 1), ({2}, 21), ({2, 2}, 105), ({2, 2, 2}, 105), ({3}, 70), ({3, 2}, 420),
    ({3, 2, 2}, 210), ({3, 3}, 280), ({4}, 210), ({4, 2}, 630), ({4, 3}, 420), ({5}, 504),
    ({5, 2}, 504), ({6}, 840), ({7}, 720)]

/-- `L` is the full table of cycle types (fixed points omitted) and class sizes of `S_n`. -/
def IsTable (n : ℕ) (L : List (Multiset ℕ × ℕ)) : Prop :=
  (∀ σ : Perm (Fin n), (σ.cycleType, cls σ) ∈ L) ∧
  (∀ e ∈ L, ∃ σ : Perm (Fin n), σ.cycleType = e.1 ∧ cls σ = e.2) ∧
  (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).sum = n !

/-- `big` is the unique largest class in the table and the non-identity classes of the types in
`small` are exactly the smallest non-identity ones, of size `s`. -/
def Extremes (L : List (Multiset ℕ × ℕ)) (big : Multiset ℕ) (b : ℕ)
    (small : List (Multiset ℕ)) (s : ℕ) : Prop :=
  (big, b) ∈ L ∧ (∀ e ∈ L, e.1 ≠ big → e.2 < b) ∧
  (∀ t ∈ small, t ≠ 0 ∧ (t, s) ∈ L) ∧ (∀ e ∈ L, e.1 ≠ 0 → e.1 ∉ small → s < e.2)

lemma prod_ge_sum (m : Multiset ℕ) (h : ∀ a ∈ m, 2 ≤ a) (h0 : m ≠ 0) :
    m.sum ≤ m.prod := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl h0
  | cons a m ih =>
    by_cases hm : m = 0
    · simp [hm]
    have ha := h a (Multiset.mem_cons_self _ _)
    have h' : ∀ b ∈ m, 2 ≤ b := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have i := ih h' hm
    have s2 : 2 ≤ m.sum := by
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hm
      exact (h' b hb).trans (Multiset.le_sum_of_mem hb)
    rw [Multiset.sum_cons, Multiset.prod_cons]
    have : a + m.sum ≤ a * m.sum := Nat.add_le_mul ha s2
    exact this.trans (Nat.mul_le_mul_left _ i)

/-- Equality `product = sum` for two or more lengths only happens for `{2, 2}`. -/
lemma prod_eq_sum (m : Multiset ℕ) (h : ∀ a ∈ m, 2 ≤ a) (h0 : m ≠ 0) (e : m.prod = m.sum) :
    (∃ a, m = {a}) ∨ m = {2, 2} := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h0
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
  by_cases hr : r = 0
  · exact Or.inl ⟨a, by simp [hr]⟩
  right
  have a2 := h a (Multiset.mem_cons_self _ _)
  have h' : ∀ b ∈ r, 2 ≤ b := fun b hb => h b (Multiset.mem_cons_of_mem hb)
  have i := prod_ge_sum r h' hr
  have s2 : 2 ≤ r.sum := by
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hr
    exact (h' b hb).trans (Multiset.le_sum_of_mem hb)
  rw [Multiset.sum_cons, Multiset.prod_cons] at e
  have l : a * r.sum ≤ a + r.sum := e ▸ Nat.mul_le_mul_left _ i
  have a22 : a = 2 ∧ r.sum = 2 := by
    have : (a : ℤ) * r.sum ≤ a + r.sum := by exact_mod_cast l
    have x : (2 : ℤ) ≤ a := by exact_mod_cast a2
    have y : (2 : ℤ) ≤ r.sum := by exact_mod_cast s2
    constructor
    · have : (a : ℤ) ≤ 2 := by nlinarith
      omega
    · have : (r.sum : ℤ) ≤ 2 := by nlinarith
      omega
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hr
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
  have b2 := h' b (Multiset.mem_cons_self _ _)
  have hs := a22.2
  rw [Multiset.sum_cons] at hs
  have b2' : b = 2 := by omega
  have t0 : t = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro c hc
    have := h' c (Multiset.mem_cons_of_mem hc)
    have := Multiset.le_sum_of_mem hc
    omega
  rw [a22.1, b2', t0]; rfl

lemma z_gt (n : ℕ) (hn : 3 ≤ n) (m : Multiset ℕ) (h : ∀ a ∈ m, 2 ≤ a) (hs : m.sum ≤ n)
    (ne : m ≠ {n - 1}) : n - 1 < z n m := by
  set F := ∏ a ∈ m.toFinset, (m.count a)! with hF
  have Fpos : 0 < F := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have Ppos : 0 < m.prod := Multiset.prod_pos fun a ha => by have := h a ha; omega
  have zdef : z n m = (n - m.sum)! * m.prod * F := rfl
  have low : (n - m.sum)! * m.prod ≤ z n m := by
    rw [zdef]; exact Nat.le_mul_of_pos_right _ Fpos
  by_cases h0 : m = 0
  · subst h0
    have : n ≤ n ! := Nat.self_le_factorial n
    simp [z]; omega
  have ps := prod_ge_sum m h h0
  have s2 : 2 ≤ m.sum := by
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h0
    exact (h b hb).trans (Multiset.le_sum_of_mem hb)
  have Pz : m.prod ≤ z n m :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans low
  rcases Nat.lt_trichotomy (n - m.sum) 1 with f0 | f1 | f2
  · omega
  · have e : m.sum = n - 1 := by omega
    by_contra hc
    have zP : m.prod = m.sum := by omega
    rcases prod_eq_sum m h h0 zP with ⟨a, rfl⟩ | rfl
    · rw [Multiset.sum_singleton] at e
      exact ne (by rw [e])
    · have s4 : ({2, 2} : Multiset ℕ).sum = 4 := rfl
      rw [s4] at e f1
      have n5 : n = 5 := by omega
      subst n5
      exact hc (by decide)
  · have l1 : (n - m.sum) * m.sum ≤ z n m :=
      (Nat.mul_le_mul (Nat.self_le_factorial _) ps).trans low
    have : n - 1 < (n - m.sum) * m.sum := by
      have e : n = (n - m.sum) + m.sum := by omega
      generalize n - m.sum = f at e f2
      have : f + m.sum ≤ f * m.sum := Nat.add_le_mul f2 s2
      omega
    omega

lemma z_le (s : ℕ) (m : Multiset ℕ) (h : ∀ a ∈ m, 2 ≤ a) (hs : m.sum = s) :
    z s m ≤ s ! := by
  obtain ⟨g, hg⟩ := (exists_with_cycleType_iff (Fin s)).mpr
    (show m.sum ≤ Fintype.card (Fin s) ∧ ∀ a ∈ m, 2 ≤ a by
      rw [Fintype.card_fin]; exact ⟨hs.le, h⟩)
  have a := cls_mul g
  rw [hg] at a
  have : 0 < cls g := Finset.card_pos.mpr ⟨g, by simp⟩
  calc z s m ≤ cls g * z s m := Nat.le_mul_of_pos_left _ this
    _ = s ! := a

/-- The product `∏ iᵐⁱ mᵢ!` for a multiset of cycle lengths. -/
def w (m : Multiset ℕ) : ℕ := m.prod * ∏ a ∈ m.toFinset, (m.count a)!

lemma w_cons (a : ℕ) (m : Multiset ℕ) :
    w (a ::ₘ m) = a * (m.count a + 1) * w m := by
  have key : ∏ x ∈ (a ::ₘ m).toFinset, ((a ::ₘ m).count x)!
      = (m.count a + 1) * ∏ x ∈ m.toFinset, (m.count x)! := by
    have ext : ∏ x ∈ m.toFinset, (m.count x)! = ∏ x ∈ insert a m.toFinset, (m.count x)! := by
      apply Finset.prod_subset (Finset.subset_insert _ _)
      intro x _ hx
      rw [Multiset.count_eq_zero_of_notMem (by simpa using hx)]; rfl
    have am : a ∈ insert a m.toFinset := Finset.mem_insert_self _ _
    rw [Multiset.toFinset_cons, ext, ← Finset.mul_prod_erase _ _ am,
      ← Finset.mul_prod_erase _ (fun x => (m.count x)!) am, Multiset.count_cons_self,
      Nat.factorial_succ, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
  unfold w
  rw [Multiset.prod_cons, key]
  ring

lemma w_two (k : ℕ) (hk : 4 ≤ k) : w (Multiset.replicate k 2) < 2 * (2 * k - 2)! := by
  have e : ∀ k, w (Multiset.replicate k 2) = 2 ^ k * k ! := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Multiset.replicate_succ, w_cons, ih, Multiset.count_replicate_self,
        pow_succ, Nat.factorial_succ]
      ring
  rw [e]
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have e2 : 2 * (k + 1) - 2 = (2 * k - 2) + 1 + 1 := by omega
    rw [e2, Nat.factorial_succ (2 * k - 2 + 1), Nat.factorial_succ (2 * k - 2), pow_succ,
      Nat.factorial_succ k]
    have c : 2 * (k + 1) ≤ (2 * k - 2 + 1 + 1) * (2 * k - 2 + 1) := by
      have x : 2 * k - 2 + 1 + 1 = 2 * k := by omega
      rw [x]
      exact Nat.mul_le_mul (by omega) (by omega)
    calc 2 ^ k * 2 * ((k + 1) * k !) = 2 * (k + 1) * (2 ^ k * k !) := by ring
      _ < 2 * (k + 1) * (2 * (2 * k - 2)!) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ (2 * k - 2 + 1 + 1) * (2 * k - 2 + 1) * (2 * (2 * k - 2)!) := Nat.mul_le_mul_right _ c
      _ = 2 * ((2 * k - 2 + 1 + 1) * ((2 * k - 2 + 1) * (2 * k - 2)!)) := by ring

/-- For five or more moved points, `∏ iᵐⁱ mᵢ! < 2 (s - 2)!`, except for the type `2, 2, 2`. -/
lemma w_lt (s : ℕ) (hs5 : 5 ≤ s) (m : Multiset ℕ) (h : ∀ a ∈ m, 2 ≤ a) (hs : m.sum = s)
    (ne : m ≠ {2, 2, 2}) : w m < 2 * (s - 2)! := by
  by_cases big : ∃ a ∈ m, 3 ≤ a
  · obtain ⟨a, ha, a3⟩ := big
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.sum_cons] at hs
    have h' : ∀ b ∈ r, 2 ≤ b := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have wr : w r ≤ r.sum ! := by
      have := z_le r.sum r h' rfl
      simpa [z, w] using this
    have cnt : a * (r.count a + 1) ≤ s := by
      have : Multiset.replicate (r.count a) a ≤ r := Multiset.le_count_iff_replicate_le.mp le_rfl
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp this
      have := congrArg Multiset.sum ht
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
      rw [mul_add, mul_one, mul_comm]
      omega
    have le3 : r.sum ! ≤ (s - 3)! := Nat.factorial_le (by omega)
    have e : (s - 2)! = (s - 2) * (s - 3)! := by
      have : s - 2 = (s - 3) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rw [w_cons, e]
    calc a * (r.count a + 1) * w r ≤ s * (s - 3)! := Nat.mul_le_mul cnt (wr.trans le3)
      _ < 2 * (s - 2) * (s - 3)! := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
      _ = 2 * ((s - 2) * (s - 3)!) := by ring
  · push Not at big
    have e : m = Multiset.replicate m.card 2 :=
      Multiset.eq_replicate_card.mpr fun b hb => by
        have := h b hb; have := big b hb; omega
    have es : s = 2 * m.card := by
      rw [← hs]
      conv_lhs => rw [e]
      rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
    have k4 : 4 ≤ m.card := by
      rcases Nat.lt_or_ge m.card 4 with c | c
      · have c3 : m.card = 3 := by omega
        rw [c3] at e
        exact absurd e ne
      · exact c
    have := w_two m.card k4
    rw [← e, ← es] at this
    exact this

lemma z_lt (n : ℕ) (hn : n = 5 ∨ 7 ≤ n) (m : Multiset ℕ) (h : ∀ a ∈ m, 2 ≤ a) (hs : m.sum ≤ n)
    (h0 : m ≠ 0) (h2 : m ≠ {2}) : z n m < 2 * (n - 2)! := by
  have zdef : z n m = (n - m.sum)! * w m := by unfold z w; ring
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero h0
  have s2 : 2 ≤ m.sum := (h b hb).trans (Multiset.le_sum_of_mem hb)
  have s3 : m.sum ≠ 2 := by
    intro e
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hb
    have b2 := h b (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons] at e
    have r0 : r = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro c hc
      have := h c (Multiset.mem_cons_of_mem hc)
      have := Multiset.le_sum_of_mem hc
      omega
    have : b = 2 := by omega
    exact h2 (by rw [this, r0]; rfl)
  -- `(n - s)! (s - 2)! ≤ (n - 2)!`
  have mono : ∀ s, 2 ≤ s → s ≤ n → (n - s)! * (s - 2)! ≤ (n - 2)! := by
    intro s a c
    have := Nat.factorial_mul_factorial_dvd_factorial (show s - 2 ≤ n - 2 by omega)
    rw [show n - 2 - (s - 2) = n - s by omega, mul_comm] at this
    exact Nat.le_of_dvd (Nat.factorial_pos _) this
  -- three or four moved points
  have small : ∀ s, 3 ≤ s → s ≤ 4 → m.sum = s → w m * 1 ≤ 8 ∧ (s = 3 → w m = 3) := by
    intro s a c e
    have key : ∀ t ∈ enum 4 4 2, t.sum = s → w t * 1 ≤ 8 ∧ (t.sum = 3 → w t = 3) := by
      have : ∀ t ∈ enum 4 4 2, (t.sum = 3 ∨ t.sum = 4) → w t * 1 ≤ 8 ∧ (t.sum = 3 → w t = 3) := by
        decide
      intro t ht et
      exact this t ht (by omega)
    have cd : m.card ≤ 4 := by
      have := Multiset.card_nsmul_le_sum (a := 2) h
      rw [smul_eq_mul] at this
      omega
    have := key m (mem_enum 4 4 2 m h (by omega) cd) e
    exact ⟨this.1, fun x => this.2 (by omega)⟩
  rcases Nat.lt_or_ge m.sum 5 with lt | ge
  · have hsm := small m.sum (by omega) (by omega) rfl
    have e2 : (n - 2)! = (n - 2) * (n - 3)! := by
      have : n - 2 = (n - 3) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rcases (show m.sum = 3 ∨ m.sum = 4 by omega) with e | e
    · rw [zdef, e, hsm.2 e, e2, mul_comm]
      calc 3 * (n - 3)! < 2 * (n - 2) * (n - 3)! :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
        _ = 2 * ((n - 2) * (n - 3)!) := by ring
    · have e3 : (n - 3)! = (n - 3) * (n - 4)! := by
        have : n - 3 = (n - 4) + 1 := by omega
        rw [this, Nat.factorial_succ]
      have c : 8 < 2 * ((n - 2) * (n - 3)) := by
        have : 3 * 2 ≤ (n - 2) * (n - 3) := Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [zdef, e, e2, e3]
      calc (n - 4)! * w m ≤ (n - 4)! * 8 := Nat.mul_le_mul_left _ (by omega)
        _ = 8 * (n - 4)! := mul_comm _ _
        _ < 2 * ((n - 2) * (n - 3)) * (n - 4)! :=
            Nat.mul_lt_mul_of_pos_right c (Nat.factorial_pos _)
        _ = 2 * ((n - 2) * ((n - 3) * (n - 4)!)) := by ring
  · by_cases t : m = {2, 2, 2}
    · subst t
      have s6 : ({2, 2, 2} : Multiset ℕ).sum = 6 := rfl
      have w48 : w {2, 2, 2} = 48 := by decide
      rw [s6] at hs
      have n7 : 7 ≤ n := by omega
      have e : (n - 2)! = (n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6)! := by
        have step : ∀ k, 1 ≤ k → k ! = k * (k - 1)! := fun k hk => by
          rw [Nat.mul_factorial_pred (by omega)]
        rw [step (n - 2) (by omega), show n - 2 - 1 = n - 3 by omega,
          step (n - 3) (by omega), show n - 3 - 1 = n - 4 by omega,
          step (n - 4) (by omega), show n - 4 - 1 = n - 5 by omega,
          step (n - 5) (by omega), show n - 5 - 1 = n - 6 by omega]
        ring
      have c : 48 < 2 * ((n - 2) * (n - 3) * (n - 4) * (n - 5)) := by
        have : 5 * 4 * 3 * 2 ≤ (n - 2) * (n - 3) * (n - 4) * (n - 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
            (by omega)
        omega
      rw [zdef, s6, w48, e, mul_comm]
      calc 48 * (n - 6)! < 2 * ((n - 2) * (n - 3) * (n - 4) * (n - 5)) * (n - 6)! :=
            Nat.mul_lt_mul_of_pos_right c (Nat.factorial_pos _)
        _ = 2 * ((n - 2) * (n - 3) * (n - 4) * (n - 5) * (n - 6)!) := by ring
    · have := w_lt m.sum ge m h rfl t
      rw [zdef]
      calc (n - m.sum)! * w m < (n - m.sum)! * (2 * (m.sum - 2)!) :=
            Nat.mul_lt_mul_of_pos_left this (Nat.factorial_pos _)
        _ = 2 * ((n - m.sum)! * (m.sum - 2)!) := by ring
        _ ≤ 2 * (n - 2)! := Nat.mul_le_mul_left _ (mono _ s2 hs)

lemma cls_lt {n : ℕ} (σ τ : Perm (Fin n)) (h : z n τ.cycleType < z n σ.cycleType) :
    cls σ < cls τ := by
  have a := cls_mul σ
  have b := cls_mul τ
  have pos : 0 < cls σ := Finset.card_pos.mpr ⟨σ, by simp⟩
  by_contra c
  have : cls τ * z n τ.cycleType < cls σ * z n σ.cycleType :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (not_lt.mp c)) (Nat.mul_lt_mul_of_pos_left h pos)
  omega

/-- x.grp.permutations.conjugacy.17.solution -/
theorem sol17 :
    (∀ (n : ℕ) (σ : Perm (Fin n)), Nat.card {g : Perm (Fin n) // IsConj σ g} = cls σ) ∧
    IsTable 3 T3 ∧ IsTable 4 T4 ∧ IsTable 5 T5 ∧ IsTable 6 T6 ∧ IsTable 7 T7 ∧
    Extremes T3 {2} 3 [{3}] 2 ∧ Extremes T4 {3} 8 [{2, 2}] 3 ∧ Extremes T5 {4} 30 [{2}] 10 ∧
    Extremes T6 {5} 144 [{2}, {2, 2, 2}] 15 ∧ Extremes T7 {6} 840 [{2}] 21 ∧
    (∀ n, 3 ≤ n →
      (∃ τ : Perm (Fin n), τ.cycleType = {n - 1}) ∧
      ∀ τ : Perm (Fin n), τ.cycleType = {n - 1} →
        cls τ * (n - 1) = n ! ∧ cls τ = n * (n - 2)! ∧
        ∀ σ : Perm (Fin n), σ.cycleType ≠ {n - 1} → cls σ < cls τ) ∧
    (∀ n, (n = 5 ∨ 7 ≤ n) →
      (∃ τ : Perm (Fin n), τ.cycleType = {2}) ∧
      ∀ τ : Perm (Fin n), τ.cycleType = {2} →
        ∀ σ : Perm (Fin n), σ ≠ 1 → σ.cycleType ≠ {2} → cls τ < cls σ) ∧
    (∀ (n : ℕ) (σ : Perm (Fin n)),
      Nat.card (centralizer ({σ} : Set (Perm (Fin n)))) = z n σ.cycleType) ∧
    (∀ n, 5 ≤ n → z n {3} = 3 * (n - 3)! ∧ z n {2, 2} = 8 * (n - 4)! ∧
      3 * (n - 3)! < 2 * (n - 2)! ∧ 8 * (n - 4)! < 2 * (n - 2)!) ∧
    (∀ n, 6 ≤ n → z n {2, 2, 2} = 48 * (n - 6)!) ∧
    z 6 {2, 2, 2} = 2 * (6 - 2)! ∧ (∀ n, 7 ≤ n → 48 * (n - 6)! < 2 * (n - 2)!) := by
  have cen : ∀ (n : ℕ) (σ : Perm (Fin n)),
      Nat.card (centralizer ({σ} : Set (Perm (Fin n)))) = z n σ.cycleType := by
    intro n σ
    rw [nat_card_centralizer, Fintype.card_fin]; rfl
  have z3 : ∀ n, z n {3} = 3 * (n - 3)! := fun n => by simp [z, mul_comm]
  have z22 : ∀ n, z n {2, 2} = 8 * (n - 4)! := fun n => by
    have a : ({2, 2} : Multiset ℕ).sum = 4 := rfl
    have b : w {2, 2} = 8 := by decide
    have e : z n {2, 2} = (n - ({2, 2} : Multiset ℕ).sum)! * w {2, 2} := by unfold z w; ring
    rw [e, a, b, mul_comm]
  have z222 : ∀ n, z n {2, 2, 2} = 48 * (n - 6)! := fun n => by
    have a : ({2, 2, 2} : Multiset ℕ).sum = 6 := rfl
    have b : w {2, 2, 2} = 48 := by decide
    have e : z n {2, 2, 2} = (n - ({2, 2, 2} : Multiset ℕ).sum)! * w {2, 2, 2} := by
      unfold z w; ring
    rw [e, a, b, mul_comm]
  have lt3 : ∀ n, 5 ≤ n → 3 * (n - 3)! < 2 * (n - 2)! := by
    intro n hn
    have e : (n - 2)! = (n - 2) * (n - 3)! := by
      have : n - 2 = (n - 3) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rw [e, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
  have lt22 : ∀ n, 5 ≤ n → 8 * (n - 4)! < 2 * (n - 2)! := by
    intro n hn
    have e : (n - 2)! = (n - 2) * (n - 3) * (n - 4)! := by
      have a : n - 2 = (n - 3) + 1 := by omega
      have b : n - 3 = (n - 4) + 1 := by omega
      rw [a, Nat.factorial_succ, b, Nat.factorial_succ, mul_assoc]
    rw [e, ← mul_assoc]
    have : 3 * 2 ≤ (n - 2) * (n - 3) := Nat.mul_le_mul (by omega) (by omega)
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
  have lt222 : ∀ n, 7 ≤ n → 48 * (n - 6)! < 2 * (n - 2)! := by
    intro n hn
    have := z_lt n (Or.inr hn) {2, 2, 2} (by simp)
      (show ({2, 2, 2} : Multiset ℕ).sum ≤ n by change 6 ≤ n; omega) (by decide) (by decide)
    rwa [z222] at this
  have tab : ∀ n L, (∀ m ∈ enum n n 2, m ∈ L.map Prod.fst) →
      (∀ e ∈ L, (e.1.sum ≤ n ∧ ∀ a ∈ e.1, 2 ≤ a) ∧ e.2 * z n e.1 = n !) →
      (L.map Prod.fst).Nodup → (L.map Prod.snd).sum = n ! → IsTable n L :=
    fun n L a b c d => table n L a b c d
  refine ⟨fun n σ => cls_eq_conj σ,
    tab 3 T3 (by decide) (by decide) (by decide) (by decide),
    tab 4 T4 (by decide) (by decide) (by decide) (by decide),
    tab 5 T5 (by decide) (by decide) (by decide) (by decide),
    tab 6 T6 (by decide +kernel) (by decide +kernel) (by decide) (by decide),
    tab 7 T7 (by decide +kernel) (by decide +kernel) (by decide) (by decide),
    by unfold Extremes; decide, by unfold Extremes; decide, by unfold Extremes; decide,
    by unfold Extremes; decide, by unfold Extremes; decide, ?_, ?_, cen,
    fun n hn => ⟨z3 n, z22 n, lt3 n hn, lt22 n hn⟩, fun n _ => z222 n, by rw [z222]; rfl, lt222⟩
  · intro n hn
    refine ⟨(exists_with_cycleType_iff (Fin n)).mpr (by
      simp only [Multiset.sum_singleton, Multiset.mem_singleton, Fintype.card_fin]
      exact ⟨by omega, fun a ha => by omega⟩), fun τ hτ => ?_⟩
    have zt : z n τ.cycleType = n - 1 := by
      rw [hτ]
      simp [z, show n - (n - 1) = 1 by omega]
    have a := cls_mul τ
    rw [zt] at a
    refine ⟨a, ?_, fun σ hσ => ?_⟩
    · have e : n ! = n * (n - 2)! * (n - 1) := by
        have x : (n - 1)! = (n - 1) * (n - 2)! := by
          have : n - 1 = (n - 2) + 1 := by omega
          rw [this, Nat.factorial_succ]
        rw [← Nat.mul_factorial_pred (show n ≠ 0 by omega), x]; ring
      rw [e] at a
      exact Nat.eq_of_mul_eq_mul_right (by omega) a
    · exact cls_lt σ τ (zt ▸ z_gt n hn _ (valid σ).2 (valid σ).1 hσ)
  · intro n hn
    refine ⟨(exists_with_cycleType_iff (Fin n)).mpr (by
      simp only [Multiset.sum_singleton, Multiset.mem_singleton, Fintype.card_fin]
      exact ⟨by omega, fun a ha => by omega⟩), fun τ hτ σ h1 h2 => ?_⟩
    have zt : z n τ.cycleType = 2 * (n - 2)! := by
      rw [hτ]
      simp [z, mul_comm]
    exact cls_lt τ σ (zt ▸ z_lt n hn _ (valid σ).2 (valid σ).1 (mt cycleType_eq_zero.mp h1) h2)

end Arche.Lessons.Sol.L3.B37
