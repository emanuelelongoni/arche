import Mathlib

/-!
Witnesses of false claims about permutations (batch B23).
-/

namespace Arche.Lessons.Sol.L3.B23

open Equiv Equiv.Perm MulAction
open scoped Pointwise

/-! ### Normal subgroup of a primitive group -/

/-- The Klein four-group on four points: the identity and the three double transpositions. -/
def V4 : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
    g = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> decide

instance : DecidablePred (· ∈ V4) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
    g = swap 0 3 * swap 1 2))

/-- grp.permutations.false-normal-subgroup-of-primitive-is-primitive.witness -/
theorem normal_subgroup_of_primitive :
    (∀ a b x y : Fin 4, a ≠ b → x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → ∀ g : Perm (Fin 4),
      (g * swap x y) a = g a ∧ (g * swap x y) b = g b ∧ sign (g * swap x y) = -sign g) ∧
    IsMultiplyPretransitive (alternatingGroup (Fin 4)) (Fin 4) 2 ∧
    IsPreprimitive (alternatingGroup (Fin 4)) (Fin 4) ∧
    (∀ g : Perm (Fin 4), g ∈ V4 ↔ g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
      g = swap 0 3 * swap 1 2) ∧
    V4 ≤ alternatingGroup (Fin 4) ∧
    (V4.subgroupOf (alternatingGroup (Fin 4))).Normal ∧
    V4.subgroupOf (alternatingGroup (Fin 4)) ≠ ⊥ ∧
    (∀ g ∈ V4, ({0, 1} : Finset (Fin 4)).image g = {0, 1} ∨
      ({0, 1} : Finset (Fin 4)).image g = {2, 3}) ∧
    (∃ g ∈ V4, ({0, 1} : Finset (Fin 4)).image g = {2, 3}) ∧
    IsBlock (V4.subgroupOf (alternatingGroup (Fin 4))) ({0, 1} : Set (Fin 4)) ∧
    ¬ IsPreprimitive (V4.subgroupOf (alternatingGroup (Fin 4))) (Fin 4) ∧
    ¬ (∀ (α : Type) (G : Subgroup (Perm α)), IsPreprimitive G α →
        ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → IsPreprimitive N α) := by
  have hpar : ∀ a b x y : Fin 4, a ≠ b → x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      ∀ g : Perm (Fin 4),
      (g * swap x y) a = g a ∧ (g * swap x y) b = g b ∧ sign (g * swap x y) = -sign g := by
    intro a b x y _ hxy hxa hxb hya hyb g
    refine ⟨?_, ?_, ?_⟩
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxa.symm hya.symm]
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxb.symm hyb.symm]
    · rw [Perm.sign_mul, sign_swap hxy, mul_neg, mul_one]
  have h2t : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → ∃ g : Perm (Fin 4), sign g = 1 ∧ g a = c ∧ g b = d := by
    decide
  have h2 : IsMultiplyPretransitive (alternatingGroup (Fin 4)) (Fin 4) 2 := by
    rw [is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨g, hg, h1, h2⟩ := h2t a b c d hab hcd
    exact ⟨⟨g, mem_alternatingGroup.mpr hg⟩, h1, h2⟩
  have hprim : IsPreprimitive (alternatingGroup (Fin 4)) (Fin 4) :=
    isPreprimitive_of_is_two_pretransitive h2
  have hle : V4 ≤ alternatingGroup (Fin 4) := by
    intro g hg
    rw [mem_alternatingGroup]
    rcases hg with rfl | rfl | rfl | rfl <;> decide
  have hnormal : (V4.subgroupOf (alternatingGroup (Fin 4))).Normal := by
    constructor
    intro n hn g
    have key : ∀ g n : Perm (Fin 4), n ∈ V4 → g * n * g⁻¹ ∈ V4 := by decide
    exact key g.1 n.1 hn
  have hne : V4.subgroupOf (alternatingGroup (Fin 4)) ≠ ⊥ := by
    intro h
    have hm : (swap 0 1 * swap 2 3 : Perm (Fin 4)) ∈ V4 := Or.inr (Or.inl rfl)
    have : (⟨_, hle hm⟩ : alternatingGroup (Fin 4)) ∈ V4.subgroupOf (alternatingGroup (Fin 4)) := hm
    rw [h, Subgroup.mem_bot, Subtype.ext_iff] at this
    have key : (swap 0 1 * swap 2 3 : Perm (Fin 4)) ≠ 1 := by decide
    exact key this
  have htr : ∀ g ∈ V4, ({0, 1} : Finset (Fin 4)).image g = {0, 1} ∨
      ({0, 1} : Finset (Fin 4)).image g = {2, 3} := by decide
  have hocc : ∃ g ∈ V4, ({0, 1} : Finset (Fin 4)).image g = {2, 3} := by decide
  have hblock : IsBlock (V4.subgroupOf (alternatingGroup (Fin 4))) ({0, 1} : Set (Fin 4)) := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro g
    have hg : g.1.1 ∈ V4 := g.2
    have himg : g • ({0, 1} : Set (Fin 4)) = ((({0, 1} : Finset (Fin 4)).image g.1.1 : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [Finset.coe_image]
      simp only [Finset.coe_insert, Finset.coe_singleton]
      rfl
    rcases htr _ hg with h | h
    · left
      rw [himg, h]
      simp
    · right
      rw [himg, h, Set.disjoint_left]
      intro x hx hx'
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> exact absurd h (by decide)
  have hnot : ¬ IsPreprimitive (V4.subgroupOf (alternatingGroup (Fin 4))) (Fin 4) := by
    intro h
    rcases h.isTrivialBlock_of_isBlock hblock with hs | hu
    · exact absurd (hs (show (0 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) by simp)
        (show (1 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) by simp)) (by decide)
    · have : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := hu ▸ Set.mem_univ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h <;> exact absurd h (by decide)
  refine ⟨hpar, h2, hprim, fun _ => Iff.rfl, hle, hnormal, hne, htr, hocc, hblock, hnot, ?_⟩
  intro h
  exact hnot (h (Fin 4) (alternatingGroup (Fin 4)) hprim _ hnormal hne)

/-! ### Number of transpositions -/

theorem even_length_iff {α : Type*} [DecidableEq α] [Fintype α] (l : List (Perm α))
    (hl : ∀ τ ∈ l, τ.IsSwap) : Even l.length ↔ sign l.prod = 1 := by
  rw [sign_prod_list_swap hl, neg_one_pow_eq_one_iff_even (by decide)]

/-- grp.permutations.false-number-of-transpositions-is-determined.witness -/
theorem number_of_transpositions :
    let σ : Perm (Fin 3) := swap 0 2 * swap 0 1
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∧
    σ = swap 0 1 * swap 1 2 ∧
    σ = swap 1 2 * swap 0 1 * swap 1 2 * swap 0 1 ∧
    (∀ l : List (Perm (Fin 3)), (∀ τ ∈ l, τ.IsSwap) → l.prod = σ → 2 ≤ l.length ∧ Even l.length) ∧
    (∀ (α : Type*) [DecidableEq α] (l₁ l₂ : List (Perm α)) (τ : Perm α), τ.IsSwap →
      (l₁ ++ [τ, τ] ++ l₂).prod = (l₁ ++ l₂).prod ∧
      (l₁ ++ [τ, τ] ++ l₂).length = (l₁ ++ l₂).length + 2) ∧
    (∀ (α : Type*) [DecidableEq α] [Fintype α] (l₁ l₂ : List (Perm α)),
      (∀ τ ∈ l₁, τ.IsSwap) → (∀ τ ∈ l₂, τ.IsSwap) → l₁.prod = l₂.prod →
      (Even l₁.length ↔ Even l₂.length)) ∧
    ¬ (∀ (n : ℕ) (l₁ l₂ : List (Perm (Fin n))), (∀ τ ∈ l₁, τ.IsSwap) → (∀ τ ∈ l₂, τ.IsSwap) →
        l₁.prod = l₂.prod → l₁.length = l₂.length) := by
  intro σ
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro l hl hp
    have he : Even l.length := by
      rw [even_length_iff l hl, hp]; decide
    refine ⟨?_, he⟩
    obtain ⟨k, hk⟩ := he
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      exact absurd hp (by decide)
    · omega
  · intro α _ l₁ l₂ τ hτ
    obtain ⟨a, b, _, rfl⟩ := hτ
    constructor
    · simp [List.prod_append]
    · simp; omega
  · intro α _ _ l₁ l₂ h1 h2 hp
    rw [even_length_iff l₁ h1, even_length_iff l₂ h2, hp]
  · intro h
    have := h 3 [swap 0 2, swap 0 1] [swap 1 2, swap 0 1, swap 1 2, swap 0 1]
      (by
        intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl <;> exact ⟨_, _, by decide, rfl⟩)
      (by
        intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl | rfl <;> exact ⟨_, _, by decide, rfl⟩)
      (by decide)
    exact absurd this (by decide)

/-! ### Odd conjugator -/

/-- grp.permutations.false-odd-conjugator-means-not-conjugate-in-an.witness -/
theorem odd_conjugator :
    let x : Perm (Fin 5) := swap 0 1 * swap 1 2
    let y : Perm (Fin 5) := swap 0 2 * swap 2 1
    let g : Perm (Fin 5) := swap 1 2
    let h : Perm (Fin 5) := swap 1 2 * swap 3 4
    (x 0 = 1 ∧ x 1 = 2 ∧ x 2 = 0 ∧ x 3 = 3 ∧ x 4 = 4) ∧
    (y 0 = 2 ∧ y 2 = 1 ∧ y 1 = 0 ∧ y 3 = 3 ∧ y 4 = 4) ∧
    sign x = 1 ∧ sign y = 1 ∧
    sign g = -1 ∧ g * x * g⁻¹ = y ∧ sign h = 1 ∧ h * x * h⁻¹ = y ∧
    (∀ (α : Type*) [DecidableEq α] [Fintype α] (x y σ : Perm α), y = σ * x * σ⁻¹ →
      {g : Perm α | g * x * g⁻¹ = y} = (fun c => σ * c) '' {c | Commute c x} ∧
      (((∃ g : Perm α, g * x * g⁻¹ = y ∧ sign g = 1) ∧
        (∃ g : Perm α, g * x * g⁻¹ = y ∧ sign g = -1)) ↔
        ∃ c : Perm α, Commute c x ∧ sign c = -1)) ∧
    ¬ (∀ (n : ℕ) (x y : alternatingGroup (Fin n)),
        (∃ g : Perm (Fin n), sign g = -1 ∧ g * x.1 * g⁻¹ = y.1) → ¬ IsConj x y) := by
  intro x y g h
  have hx : sign x = 1 := by decide
  have hy : sign y = 1 := by decide
  have hg : sign g = -1 := by decide
  have hgc : g * x * g⁻¹ = y := by decide
  have hh : sign h = 1 := by decide
  have hhc : h * x * h⁻¹ = y := by decide
  refine ⟨by decide, by decide, hx, hy, hg, hgc, hh, hhc, ?_, ?_⟩
  · intro α _ _ x y σ hσ
    have key : ∀ g : Perm α, g * x * g⁻¹ = y ↔ Commute (σ⁻¹ * g) x := by
      intro g
      have : (σ⁻¹ * g) * x * (σ⁻¹ * g)⁻¹ = σ⁻¹ * (g * x * g⁻¹) * σ := by group
      rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, this, hσ]
      constructor
      · intro e; rw [e]; group
      · intro e
        have := congrArg (fun z => σ * z * σ⁻¹) e
        simpa [mul_assoc] using this
    have hset : {g : Perm α | g * x * g⁻¹ = y} = (fun c => σ * c) '' {c | Commute c x} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      rw [key]
      constructor
      · intro hc; exact ⟨σ⁻¹ * g, hc, by group⟩
      · rintro ⟨c, hc, rfl⟩
        rwa [inv_mul_cancel_left]
    refine ⟨hset, ?_⟩
    constructor
    · rintro ⟨⟨a, ha, sa⟩, ⟨b, hb, sb⟩⟩
      rw [key] at ha hb
      rcases Int.units_eq_one_or (sign σ) with s | s
      · exact ⟨_, hb, by rw [Perm.sign_mul, Perm.sign_inv, s, sb]; decide⟩
      · exact ⟨_, ha, by rw [Perm.sign_mul, Perm.sign_inv, s, sa]; decide⟩
    · rintro ⟨c, hc, sc⟩
      have h1 : σ * x * σ⁻¹ = y := hσ.symm
      have h2 : (σ * c) * x * (σ * c)⁻¹ = y := by
        rw [key, inv_mul_cancel_left]; exact hc
      have s2 : sign (σ * c) = -sign σ := by rw [Perm.sign_mul, sc, mul_neg, mul_one]
      rcases Int.units_eq_one_or (sign σ) with s | s
      · exact ⟨⟨σ, h1, s⟩, ⟨σ * c, h2, by rw [s2, s]⟩⟩
      · exact ⟨⟨σ * c, h2, by rw [s2, s]; decide⟩, ⟨σ, h1, s⟩⟩
  · intro H
    refine H 5 ⟨x, mem_alternatingGroup.mpr hx⟩ ⟨y, mem_alternatingGroup.mpr hy⟩ ⟨g, hg, hgc⟩ ?_
    rw [isConj_iff]
    exact ⟨⟨h, mem_alternatingGroup.mpr hh⟩, Subtype.ext hhc⟩

/-! ### Odd permutations -/

/-- grp.permutations.false-odd-permutations-form-a-subgroup.witness -/
theorem odd_permutations :
    (∀ σ : Perm (Fin 2), sign σ = -1 ↔ σ = swap 0 1) ∧
    ((swap 0 1 : Perm (Fin 2)) * swap 0 1 = 1 ∧ sign (1 : Perm (Fin 2)) = 1) ∧
    (∀ (α : Type*) [DecidableEq α] [Fintype α] (a b : α), a ≠ b →
      sign (1 : Perm α) = 1 ∧
      (1 : Perm α) ∉ {σ : Perm α | sign σ = -1} ∧
      (∀ σ τ : Perm α, sign σ = -1 → sign τ = -1 → sign (σ * τ) = 1) ∧
      (∀ σ τ : Perm α, (swap a b * σ) * (swap a b * τ) ≠ swap a b * (σ * τ)) ∧
      Set.BijOn (fun σ => swap a b * σ) {σ : Perm α | sign σ = 1} {σ : Perm α | sign σ = -1} ∧
      (∀ g : Perm α, g ∉ alternatingGroup α →
        (1 : Perm α) ∉ (fun σ => g * σ) '' (alternatingGroup α : Set (Perm α)))) ∧
    ¬ (∀ n : ℕ, 2 ≤ n → ∃ H : Subgroup (Perm (Fin n)), (H : Set (Perm (Fin n))) = {σ | sign σ = -1}) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro α _ _ a b hab
    refine ⟨Perm.sign_one, by simp, ?_, ?_, ?_, ?_⟩
    · intro σ τ hσ hτ
      rw [Perm.sign_mul, hσ, hτ]; decide
    · intro σ τ h
      rw [mul_assoc] at h
      have h' := mul_left_cancel h
      rw [← mul_assoc] at h'
      have h'' := mul_right_cancel h'
      have : swap a b = 1 := mul_left_cancel (h''.trans (mul_one σ).symm)
      exact hab (swap_eq_one_iff.mp this)
    · refine ⟨?_, ?_, ?_⟩
      · intro σ hσ
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        rw [Perm.sign_mul, sign_swap hab, hσ, mul_one]
      · exact fun σ _ τ _ e => mul_left_cancel e
      · intro τ hτ
        simp only [Set.mem_ofPred_eq] at hτ
        refine ⟨swap a b * τ, ?_, by simp⟩
        simp only [Set.mem_ofPred_eq]
        rw [Perm.sign_mul, sign_swap hab, hτ]; decide
    · rintro g hg ⟨σ, hσ, e⟩
      apply hg
      have : g = σ⁻¹ := eq_inv_of_mul_eq_one_left e
      rw [this]
      exact inv_mem hσ
  · intro h
    obtain ⟨H, hH⟩ := h 2 le_rfl
    have h1 : (1 : Perm (Fin 2)) ∈ (H : Set (Perm (Fin 2))) := H.one_mem
    rw [hH] at h1
    simp at h1

/-! ### Order at most n -/

/-- grp.permutations.false-order-at-most-n.witness -/
theorem order_at_most_n :
    let σ : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 3 4
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ σ 3 = 4 ∧ σ 4 = 3) ∧
    orderOf σ = 6 ∧ Nat.lcm 3 2 = 6 ∧ 5 < orderOf σ ∧
    (∀ n, 1 ≤ n → n ≤ 4 → ∀ τ : Perm (Fin n), orderOf τ ≤ n) ∧
    (∀ τ : Perm (Fin 6), orderOf τ ≤ 6) ∧ (∃ τ : Perm (Fin 6), orderOf τ = 6) ∧
    (∀ (n : ℕ) (τ : Perm (Fin n)), orderOf τ = τ.cycleType.lcm) ∧
    ¬ (∀ (n : ℕ) (τ : Perm (Fin n)), orderOf τ ≤ n) := by
  intro σ
  have h6 : orderOf σ = 6 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, ?_⟩
    intro m hm h0
    interval_cases m <;> decide
  have small : ∀ (n : ℕ) (τ : Perm (Fin n)), (∃ k ∈ Finset.Icc 1 n, τ ^ k = 1) → orderOf τ ≤ n := by
    rintro n τ ⟨k, hk, h⟩
    rw [Finset.mem_Icc] at hk
    exact (orderOf_le_of_pow_eq_one (by omega) h).trans hk.2
  have s1 : ∀ τ : Perm (Fin 1), ∃ k ∈ Finset.Icc 1 1, τ ^ k = 1 := by decide
  have s2 : ∀ τ : Perm (Fin 2), ∃ k ∈ Finset.Icc 1 2, τ ^ k = 1 := by decide
  have s3 : ∀ τ : Perm (Fin 3), ∃ k ∈ Finset.Icc 1 3, τ ^ k = 1 := by decide
  have s4 : ∀ τ : Perm (Fin 4), ∃ k ∈ Finset.Icc 1 4, τ ^ k = 1 := by decide +kernel
  have s6 : ∀ τ : Perm (Fin 6), ∃ k ∈ Finset.Icc 1 6, τ ^ k = 1 := by
    set_option maxRecDepth 20000 in decide +kernel
  refine ⟨by decide, h6, by decide, by omega, ?_, fun τ => small 6 τ (s6 τ), ?_,
    fun n τ => (lcm_cycleType τ).symm, ?_⟩
  · intro n h1 h4 τ
    apply small
    interval_cases n
    exacts [s1 τ, s2 τ, s3 τ, s4 τ]
  · refine ⟨swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4 * swap 4 5, ?_⟩
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, ?_⟩
    intro m hm h0
    interval_cases m <;> decide
  · intro h
    have := h 5 σ
    omega

/-! ### Groups of order four times odd -/

/-- grp.permutations.false-order-four-times-odd.witness -/
theorem order_four_times_odd :
    Nat.card (alternatingGroup (Fin 4)) = 4 * 3 ∧
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 6) ∧
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), H.index = 2) ∧
    (∀ g : alternatingGroup (Fin 4), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3) ∧
    (∀ g : alternatingGroup (Fin 4), orderOf g = 2 →
      (toPerm g : Perm (alternatingGroup (Fin 4))).cycleType = Multiset.replicate 6 2) ∧
    (∀ g : alternatingGroup (Fin 4), orderOf g = 3 →
      (toPerm g : Perm (alternatingGroup (Fin 4))).cycleType = Multiset.replicate 4 3) ∧
    (∀ g : alternatingGroup (Fin 4), sign (toPerm g : Perm (alternatingGroup (Fin 4))) = 1) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (m : ℕ), Odd m → Nat.card G = 4 * m →
        ∃ H : Subgroup G, H.index = 2) := by
  have hcard : Nat.card (alternatingGroup (Fin 4)) = 4 * 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hsq : ∀ H : Subgroup (alternatingGroup (Fin 4)), H.index = 2 → False := by
    intro H hH
    classical
    have hmem : ∀ a : alternatingGroup (Fin 4), a ^ 2 ∈ H := fun a =>
      Subgroup.sq_mem_of_index_two hH a
    have h8 : ∀ b : alternatingGroup (Fin 4), b ^ 3 = 1 → b ∈ H := by
      intro b hb
      have : (b ^ 2) ^ 2 = b := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hb, one_mul, pow_one]
      rw [← this]; exact hmem _
    have hc : Fintype.card {b : alternatingGroup (Fin 4) // b ^ 3 = 1} = 9 := by decide
    have hle : Nat.card {b : alternatingGroup (Fin 4) // b ^ 3 = 1} ≤ Nat.card H :=
      Nat.card_le_card_of_injective (fun b => ⟨b.1, h8 b.1 b.2⟩)
        (fun a b e => by
          simp only [Subtype.mk.injEq] at e
          exact Subtype.ext e)
    rw [Nat.card_eq_fintype_card, hc] at hle
    have := H.card_mul_index
    rw [hH, hcard] at this
    omega
  have hord : ∀ g : alternatingGroup (Fin 4), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by
    intro g
    have : ∀ g : alternatingGroup (Fin 4), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
    rcases this g with h | h
    · rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h) with h | h <;> omega
    · rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h) with h | h <;> omega
  have hcyc : ∀ (g : alternatingGroup (Fin 4)) (p k : ℕ), p.Prime → orderOf g = p → k * p = 12 →
      (toPerm g : Perm (alternatingGroup (Fin 4))).cycleType = Multiset.replicate k p := by
    intro g p k hp hg hk
    have hop : orderOf (toPerm g : Perm (alternatingGroup (Fin 4))) = p := by
      rw [← hg]
      exact orderOf_injective (toPermHom (alternatingGroup (Fin 4)) (alternatingGroup (Fin 4)))
        (fun a b e => by
          have := Equiv.congr_fun e 1
          simpa using this) g
    have hg1 : g ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hg
      exact hp.one_lt.ne hg
    have hsupp : (toPerm g : Perm (alternatingGroup (Fin 4))).supportFinset = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      simp only [supportFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e
      exact hg1 (mul_eq_right.mp e)
    have hrep := cycleType_prime_order (σ := (toPerm g : Perm (alternatingGroup (Fin 4))))
      (by rw [hop]; exact hp)
    obtain ⟨n, hn⟩ := hrep
    rw [hop] at hn
    have hs := sum_cycleType (toPerm g : Perm (alternatingGroup (Fin 4)))
    rw [hn, hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard,
      Multiset.sum_replicate, smul_eq_mul] at hs
    have : n + 1 = k := Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
    rw [hn, this]
  have h2 := fun g h => hcyc g 2 6 Nat.prime_two h (by norm_num)
  have h3 := fun g h => hcyc g 3 4 Nat.prime_three h (by norm_num)
  refine ⟨hcard, ?_, ?_, hord, h2, h3, ?_, ?_⟩
  · rintro ⟨H, hH⟩
    apply hsq H
    have := H.card_mul_index
    rw [hH, hcard] at this
    omega
  · rintro ⟨H, hH⟩
    exact hsq H hH
  · intro g
    rcases hord g with h | h | h
    · rw [orderOf_eq_one_iff] at h
      subst h
      have : (toPerm (1 : alternatingGroup (Fin 4)) : Perm (alternatingGroup (Fin 4))) = 1 := by
        ext x; simp
      rw [this, Perm.sign_one]
    · rw [sign_of_cycleType, h2 g h]; decide
    · rw [sign_of_cycleType, h3 g h]; decide
  · intro h
    obtain ⟨H, hH⟩ := h (alternatingGroup (Fin 4)) 3 (by decide) hcard
    exact hsq H hH

/-! ### Order is the product of the lengths -/

theorem lcm_lt_prod (a b : ℕ) (t : Multiset ℕ) (ha : 0 < a) (hb : 0 < b)
    (ht : ∀ x ∈ t, 0 < x) (h : Nat.gcd a b ≠ 1) :
    (a ::ₘ b ::ₘ t).lcm < (a ::ₘ b ::ₘ t).prod := by
  have htp : 0 < t.prod := Multiset.prod_induction (0 < ·) t (fun _ _ => Nat.mul_pos) one_pos ht
  have hd : (a ::ₘ b ::ₘ t).lcm ∣ Nat.lcm a b * t.prod := by
    rw [Multiset.lcm_cons, Multiset.lcm_cons, ← lcm_assoc]
    exact lcm_dvd (dvd_mul_right _ _)
      (dvd_mul_of_dvd_right (Multiset.lcm_dvd.mpr fun x hx => Multiset.dvd_prod hx) _)
  have hl : Nat.lcm a b < a * b := by
    have h1 := Nat.gcd_mul_lcm a b
    have h2 : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
    have h3 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
    have h4 : 1 < Nat.gcd a b := by omega
    have := (Nat.lt_mul_iff_one_lt_left h2).mpr h4
    omega
  calc (a ::ₘ b ::ₘ t).lcm ≤ Nat.lcm a b * t.prod :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos ha hb) htp) hd
    _ < a * b * t.prod := Nat.mul_lt_mul_of_pos_right hl htp
    _ = (a ::ₘ b ::ₘ t).prod := by simp [mul_assoc]

/-- grp.permutations.false-order-is-product-of-lengths.witness -/
theorem order_is_product :
    let σ : Perm (Fin 4) := swap 0 1 * swap 2 3
    σ.cycleType = {2, 2} ∧ orderOf σ = 2 ∧ orderOf σ ≠ 4 ∧
    σ ^ 2 = (swap 0 1) ^ 2 * (swap 2 3) ^ 2 ∧ σ ^ 2 = 1 ∧
    (∀ (α : Type*) [DecidableEq α] [Fintype α] (τ : Perm α),
      (∀ k ∈ τ.cycleType, k ∣ τ.cycleType.prod) ∧ τ ^ τ.cycleType.prod = 1 ∧
      orderOf τ = τ.cycleType.lcm ∧
      (∀ (a b : ℕ) (t : Multiset ℕ), τ.cycleType = a ::ₘ b ::ₘ t → Nat.gcd a b ≠ 1 →
        orderOf τ < τ.cycleType.prod)) ∧
    ¬ (∀ (n : ℕ) (τ : Perm (Fin n)), orderOf τ = τ.cycleType.prod) := by
  intro σ
  have hct : σ.cycleType = {2, 2} := by decide
  have h2 : σ ^ 2 = 1 := by decide
  have ho : orderOf σ = 2 := orderOf_eq_prime h2 (by decide)
  refine ⟨hct, ho, by omega, by decide, h2, ?_, ?_⟩
  · intro α _ _ τ
    have hdvd : τ.cycleType.lcm ∣ τ.cycleType.prod :=
      Multiset.lcm_dvd.mpr fun x hx => Multiset.dvd_prod hx
    refine ⟨fun k hk => Multiset.dvd_prod hk, ?_, (lcm_cycleType τ).symm, ?_⟩
    · apply orderOf_dvd_iff_pow_eq_one.mp
      rw [← lcm_cycleType]; exact hdvd
    · intro a b t e h
      have pos : ∀ x ∈ τ.cycleType, 0 < x := fun x hx =>
        lt_of_lt_of_le two_pos (two_le_of_mem_cycleType hx)
      rw [← lcm_cycleType, e]
      rw [e] at pos
      exact lcm_lt_prod a b t (pos a (by simp)) (pos b (by simp))
        (fun x hx => pos x (by simp [hx])) h
  · intro h
    have := h 4 σ
    rw [ho, hct] at this
    exact absurd this (by decide)

/-! ### Parity for any generating set -/

/-- grp.permutations.false-parity-for-any-generating-set.witness -/
theorem parity_any_generators :
    let c : Perm (Fin 3) := swap 0 1 * swap 1 2
    let d : Perm (Fin 3) := swap 0 2 * swap 2 1
    (c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ d 0 = 2 ∧ d 2 = 1 ∧ d 1 = 0) ∧
    (Subgroup.closure ({c, d} : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) = {1, c, d} ∧
    Subgroup.closure ({c} : Set (Perm (Fin 3))) = Subgroup.closure ({c, d} : Set (Perm (Fin 3))) ∧
    c = d * d ∧ c * d = 1 ∧ c * c * c = 1 ∧ c = c ^ 4 ∧ orderOf c = 3 ∧
    (∀ k l : ℕ, c ^ k = c ^ l ↔ k ≡ l [MOD 3]) ∧
    Subgroup.closure ({swap 0 1, c} : Set (Perm (Fin 3))) = ⊤ ∧
    (∀ (G : Type*) [Group G] (f : G →* ℤˣ) (g : G), g ^ 3 = 1 → f g = 1) ∧
    ¬ (∀ (G : Type) [Group G] (S : Set G), Subgroup.closure S = ⊤ →
        ∀ l₁ l₂ : List G, (∀ x ∈ l₁, x ∈ S) → (∀ x ∈ l₂, x ∈ S) → l₁.prod = l₂.prod →
          l₁.length ≡ l₂.length [MOD 2]) := by
  intro c d
  have hc3 : c * c * c = 1 := by decide
  have hdd : c = d * d := by decide
  have hcd : c * d = 1 := by decide
  have ho : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
  have hdc : d = c ^ 2 := by decide
  have hz : Subgroup.closure ({c} : Set (Perm (Fin 3))) = Subgroup.closure ({c, d} : Set (Perm (Fin 3))) := by
    apply le_antisymm
    · exact Subgroup.closure_mono (by simp)
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.subset_closure rfl
      · rw [hdc]
        exact pow_mem (Subgroup.subset_closure rfl) 2
  have hset : (Subgroup.closure ({c, d} : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) = {1, c, d} := by
    let H : Subgroup (Perm (Fin 3)) :=
      { carrier := {g | g = 1 ∨ g = c ∨ g = d}
        one_mem' := Or.inl rfl
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rcases ha with rfl | rfl | rfl <;> decide }
    apply Set.Subset.antisymm
    · have : Subgroup.closure ({c, d} : Set (Perm (Fin 3))) ≤ H := by
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      exact this
    · rintro x (rfl | rfl | rfl)
      exacts [one_mem _, Subgroup.subset_closure (Or.inl rfl), Subgroup.subset_closure (Or.inr rfl)]
  have htop : Subgroup.closure ({swap 0 1, c} : Set (Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have ha : swap 0 1 ∈ Subgroup.closure ({swap 0 1, c} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inl rfl)
    have hb : c ∈ Subgroup.closure ({swap 0 1, c} : Set (Perm (Fin 3))) :=
      Subgroup.subset_closure (Or.inr rfl)
    have : ∀ x : Perm (Fin 3), x = 1 ∨ x = c ∨ x = c * c ∨ x = swap 0 1 ∨ x = swap 0 1 * c ∨
        x = c * swap 0 1 := by
      change ∀ x : Perm (Fin 3), x = 1 ∨ x = swap 0 1 * swap 1 2 ∨
        x = (swap 0 1 * swap 1 2) * (swap 0 1 * swap 1 2) ∨ x = swap 0 1 ∨
        x = swap 0 1 * (swap 0 1 * swap 1 2) ∨ x = (swap 0 1 * swap 1 2) * swap 0 1
      decide
    rcases this x with h | h | h | h | h | h <;> rw [h]
    exacts [one_mem _, hb, mul_mem hb hb, ha, mul_mem ha hb, mul_mem hb ha]
  have hhom : ∀ (G : Type _) [Group G] (f : G →* ℤˣ) (g : G), g ^ 3 = 1 → f g = 1 := by
    intro G _ f g hg
    have h1 : f g ^ 3 = 1 := by rw [← map_pow, hg, map_one]
    rcases Int.units_eq_one_or (f g) with h | h
    · exact h
    · rw [h] at h1; exact absurd h1 (by decide)
  refine ⟨by decide, hset, hz, hdd, hcd, hc3, by decide, ho, ?_, htop, hhom, ?_⟩
  · intro k l
    rw [pow_eq_pow_iff_modEq, ho]
  · intro h
    let K := Subgroup.closure ({c, d} : Set (Perm (Fin 3)))
    let c' : K := ⟨c, Subgroup.subset_closure (Or.inl rfl)⟩
    let d' : K := ⟨d, Subgroup.subset_closure (Or.inr rfl)⟩
    have hS : Subgroup.closure ({c', d'} : Set K) = ⊤ := by
      have : ({c', d'} : Set K) = Subtype.val ⁻¹' ({c, d} : Set (Perm (Fin 3))) := by
        ext x
        simp [c', d', Subtype.ext_iff]
      rw [this]
      exact Subgroup.closure_closure_coe_preimage
    have := h K {c', d'} hS [c'] [d', d'] (by simp) (by simp)
      (by
        apply Subtype.ext
        simpa [c', d'] using hdd)
    exact absurd this (show ¬ (1 ≡ 2 [MOD 2]) by decide)

end Arche.Lessons.Sol.L3.B23
