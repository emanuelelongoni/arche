import Mathlib

/-!
Witnesses for false claims about permutations (conjugacy, cycles, centres).
The points `1, ..., n` of the atoms are `0, ..., n - 1` here; permutations compose right first.
-/

set_option maxRecDepth 20000

namespace Arche.Lessons.Sol.L3.B20

open Equiv Equiv.Perm

/-- `grp.permutations.false-centre-trivial-for-all-n.witness` -/
theorem centre_trivial_witness :
    Nat.card (Perm (Fin 2)) = 2 ∧
    (∀ σ : Perm (Fin 2), σ = 1 ∨ σ = swap 0 1) ∧
    (∀ σ τ : Perm (Fin 2), σ * τ = τ * σ) ∧
    Subgroup.center (Perm (Fin 2)) = ⊤ ∧
    (∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b) ∧
    2 ^ 1 * Nat.factorial 1 = Nat.factorial 2 ∧
    ¬ ∀ n : ℕ, 2 ≤ n → Subgroup.center (Perm (Fin n)) = ⊥ := by
  have hc : ∀ σ τ : Perm (Fin 2), σ * τ = τ * σ := by decide
  have ht : Subgroup.center (Perm (Fin 2)) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    rw [Subgroup.mem_center_iff]
    exact fun g => hc g σ
  refine ⟨?_, by decide, hc, ht, by decide, by decide, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro h
    have h2 := h 2 le_rfl
    rw [ht] at h2
    have : (swap 0 1 : Perm (Fin 2)) ∈ (⊥ : Subgroup (Perm (Fin 2))) := by
      rw [← h2]; trivial
    rw [Subgroup.mem_bot] at this
    exact absurd this (by decide)

/-- The conjugacy class of `g` in the symmetric group on five points. -/
def cl (g : Perm (Fin 5)) : Finset (Perm (Fin 5)) :=
  Finset.univ.image fun h => h * g * h⁻¹

lemma mem_cl (g x : Perm (Fin 5)) : x ∈ cl g ↔ IsConj g x := by
  simp [cl, isConj_iff]

lemma cl_closed (g x h : Perm (Fin 5)) (hx : x ∈ cl g) : h * x * h⁻¹ ∈ cl g := by
  rw [mem_cl] at hx ⊢
  exact hx.trans (isConj_iff.2 ⟨h, rfl⟩)

def g1 : Perm (Fin 5) := 1
def g2 : Perm (Fin 5) := swap 0 1
def g22 : Perm (Fin 5) := swap 0 1 * swap 2 3
def g3 : Perm (Fin 5) := swap 0 1 * swap 1 2
def g32 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 3 4
def g4 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3
def g5 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4

lemma c1 : (cl g1).card = 1 := by decide +kernel
lemma c2 : (cl g2).card = 10 := by decide +kernel
lemma c22 : (cl g22).card = 15 := by decide +kernel
lemma c3 : (cl g3).card = 20 := by decide +kernel
lemma c32 : (cl g32).card = 20 := by decide +kernel
lemma c4 : (cl g4).card = 30 := by decide +kernel
lemma c5 : (cl g5).card = 24 := by decide +kernel
lemma call : cl g1 ∪ cl g2 ∪ cl g22 ∪ cl g3 ∪ cl g32 ∪ cl g4 ∪ cl g5 = Finset.univ := by
  decide +kernel
lemma cA : (cl g1 ∪ cl g22 ∪ cl g5).card = 40 := by decide +kernel
lemma cB : (cl g1 ∪ cl g22 ∪ cl g32 ∪ cl g5).card = 60 := by decide +kernel

/-- `grp.permutations.false-class-arithmetic-proves-s5.witness` -/
theorem class_arithmetic_witness :
    Nat.card (Perm (Fin 5)) = 120 ∧
    ((cl g1).card = 1 ∧ (cl g2).card = 10 ∧ (cl g22).card = 15 ∧ (cl g3).card = 20 ∧
      (cl g32).card = 20 ∧ (cl g4).card = 30 ∧ (cl g5).card = 24) ∧
    cl g1 ∪ cl g2 ∪ cl g22 ∪ cl g3 ∪ cl g32 ∪ cl g4 ∪ cl g5 = Finset.univ ∧
    (∃ A B : Finset (Perm (Fin 5)),
      A = cl g1 ∪ cl g22 ∪ cl g5 ∧ B = cl g1 ∪ cl g22 ∪ cl g32 ∪ cl g5 ∧
      (1 : Perm (Fin 5)) ∈ A ∧ (1 : Perm (Fin 5)) ∈ B ∧
      (∀ x h : Perm (Fin 5), x ∈ A → h * x * h⁻¹ ∈ A) ∧
      (∀ x h : Perm (Fin 5), x ∈ B → h * x * h⁻¹ ∈ B) ∧
      A.card = 1 + 15 + 24 ∧ A.card = 40 ∧ 40 ∣ 120 ∧
      B.card = 1 + 15 + 20 + 24 ∧ B.card = 60 ∧ 60 ∣ 120 ∧
      swap 0 1 * swap 2 3 ∈ A ∧ swap 0 1 * swap 2 4 ∈ A ∧
      (swap 0 1 * swap 2 3) * (swap 0 1 * swap 2 4) = (swap 2 3 * swap 2 4 : Perm (Fin 5)) ∧
      ((swap 2 3 * swap 2 4 : Perm (Fin 5)) 2 = 4 ∧ (swap 2 3 * swap 2 4 : Perm (Fin 5)) 4 = 3 ∧
        (swap 2 3 * swap 2 4 : Perm (Fin 5)) 3 = 2) ∧
      (swap 2 3 * swap 2 4 : Perm (Fin 5)) ∉ A ∧
      g32 ∈ B ∧ g32 ^ 2 = swap 1 2 * swap 0 1 ∧ g32 ^ 2 ∉ B ∧
      (¬ ∃ K : Subgroup (Perm (Fin 5)), (K : Set (Perm (Fin 5))) = A) ∧
      (¬ ∃ K : Subgroup (Perm (Fin 5)), (K : Set (Perm (Fin 5))) = B)) := by
  have m1 : swap 0 1 * swap 2 3 ∈ cl g1 ∪ cl g22 ∪ cl g5 := by decide +kernel
  have m2 : swap 0 1 * swap 2 4 ∈ cl g1 ∪ cl g22 ∪ cl g5 := by decide +kernel
  have m3 : (swap 2 3 * swap 2 4 : Perm (Fin 5)) ∉ cl g1 ∪ cl g22 ∪ cl g5 := by decide +kernel
  have m4 : g32 ∈ cl g1 ∪ cl g22 ∪ cl g32 ∪ cl g5 := by decide +kernel
  have m5 : g32 ^ 2 ∉ cl g1 ∪ cl g22 ∪ cl g32 ∪ cl g5 := by decide +kernel
  have m6 : (swap 0 1 * swap 2 3) * (swap 0 1 * swap 2 4)
      = (swap 2 3 * swap 2 4 : Perm (Fin 5)) := by decide
  refine ⟨?_, ⟨c1, c2, c22, c3, c32, c4, c5⟩, call, _, _, rfl, rfl, by decide +kernel,
    by decide +kernel, ?_, ?_, cA, cA, by decide, cB, cB, by decide, m1, m2, m6,
    by decide, m3, m4, by decide, m5, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  · intro x h hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (cl_closed _ _ _ hx))
    · exact Or.inl (Or.inr (cl_closed _ _ _ hx))
    · exact Or.inr (cl_closed _ _ _ hx)
  · intro x h hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl (Or.inl (Or.inl (cl_closed _ _ _ hx)))
    · exact Or.inl (Or.inl (Or.inr (cl_closed _ _ _ hx)))
    · exact Or.inl (Or.inr (cl_closed _ _ _ hx))
    · exact Or.inr (cl_closed _ _ _ hx)
  · rintro ⟨K, hK⟩
    apply m3
    rw [← m6, ← Finset.mem_coe, ← hK]
    refine K.mul_mem ?_ ?_
    · rw [← SetLike.mem_coe, hK]; exact m1
    · rw [← SetLike.mem_coe, hK]; exact m2
  · rintro ⟨K, hK⟩
    apply m5
    rw [← Finset.mem_coe, ← hK]
    refine K.pow_mem ?_ 2
    rw [← SetLike.mem_coe, hK]; exact m4

/-- `grp.permutations.false-commuting-means-disjoint.witness` -/
theorem commuting_disjoint_witness :
    ∃ u v : Perm (Fin 4), u = swap 0 1 * swap 2 3 ∧ v = swap 0 2 * swap 1 3 ∧
      u * v = swap 0 3 * swap 1 2 ∧ v * u = swap 0 3 * swap 1 2 ∧ Commute u v ∧
      u.supportFinset = Finset.univ ∧ v.supportFinset = Finset.univ ∧ ¬ u.Disjoint v ∧
      u ^ 2 = 1 ∧ v ^ 2 = 1 ∧
      (∀ k : ℤ, u ^ k = 1 ∨ u ^ k = u) ∧ (∀ k : ℤ, v ≠ u ^ k) ∧ (∀ k : ℤ, u ≠ v ^ k) ∧
      (∀ (α : Type*) (σ τ : Perm α), Commute τ σ ↔ τ * σ * τ⁻¹ = σ) ∧
      v 0 = 2 ∧ v 2 = 0 ∧ v 1 = 3 ∧ v 3 = 1 ∧ v * u * v⁻¹ = u ∧
      ¬ ∀ (n : ℕ) (σ τ : Perm (Fin n)), Commute σ τ →
        σ.Disjoint τ ∨ (∃ k : ℤ, τ = σ ^ k) ∨ (∃ k : ℤ, σ = τ ^ k) := by
  have pow : ∀ w : Perm (Fin 4), w ^ 2 = 1 → ∀ k : ℤ, w ^ k = 1 ∨ w ^ k = w := by
    intro w hw k
    have h2 : w ^ (2 : ℤ) = 1 := by exact_mod_cast hw
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [hm, ← two_mul, zpow_mul, h2, one_zpow]
    · right
      rw [hm, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  set u : Perm (Fin 4) := swap 0 1 * swap 2 3 with hu
  set v : Perm (Fin 4) := swap 0 2 * swap 1 3 with hv
  have hc : Commute u v := by
    change u * v = v * u
    rw [hu, hv]; decide
  have hu2 : u ^ 2 = 1 := by rw [hu]; decide
  have hv2 : v ^ 2 = 1 := by rw [hv]; decide
  have hd : ¬ u.Disjoint v := by
    intro h
    rcases h 0 with h | h
    · rw [hu] at h; exact absurd h (by decide)
    · rw [hv] at h; exact absurd h (by decide)
  have h1 : ∀ k : ℤ, v ≠ u ^ k := by
    intro k h
    rcases pow u hu2 k with e | e <;> rw [e] at h <;> rw [hv] at h <;>
      (try rw [hu] at h) <;> exact absurd h (by decide)
  have h2 : ∀ k : ℤ, u ≠ v ^ k := by
    intro k h
    rcases pow v hv2 k with e | e <;> rw [e] at h <;> rw [hu] at h <;>
      (try rw [hv] at h) <;> exact absurd h (by decide)
  refine ⟨u, v, hu, hv, by rw [hu, hv]; decide, by rw [hu, hv]; decide, hc,
    by rw [hu]; decide, by rw [hv]; decide, hd, hu2, hv2, pow u hu2, h1, h2,
    fun _ σ τ => mul_inv_eq_iff_eq_mul.symm, by rw [hv]; decide, by rw [hv]; decide,
    by rw [hv]; decide, by rw [hv]; decide, by rw [hu, hv]; decide, ?_⟩
  intro h
  rcases h 4 u v hc with h | ⟨k, h⟩ | ⟨k, h⟩
  · exact hd h
  · exact h1 k h
  · exact h2 k h

/-- `grp.permutations.false-conjugacy-class-size-ignores-repeats.witness` -/
theorem class_size_repeats_witness :
    (swap 0 1 : Perm (Fin 4)).cycleType = {2} ∧
    (swap 0 1 : Perm (Fin 4)).supportFinsetᶜ.card = 2 ∧
    Nat.factorial 4 / (2 * 1 * 1) = 12 ∧
    {x : Perm (Fin 4) | IsConj (swap 0 1) x} = {x : Perm (Fin 4) | x.IsSwap} ∧
    Nat.card {x : Perm (Fin 4) | IsConj (swap 0 1 : Perm (Fin 4)) x} = 6 ∧
    Nat.card (Subgroup.centralizer {(swap 0 1 : Perm (Fin 4))}) = 2 * 1 ^ 2 * Nat.factorial 2 ∧
    (swap 2 3 : Perm (Fin 4)) ∈ Subgroup.centralizer {(swap 0 1 : Perm (Fin 4))} ∧
    ¬ ∀ (n : ℕ) (σ : Perm (Fin n)),
      Nat.card {x : Perm (Fin n) | IsConj σ x} = Nat.factorial n / σ.cycleType.prod := by
  have hct : (swap 0 1 : Perm (Fin 4)).cycleType = {2} := by
    have hne : (0 : Fin 4) ≠ 1 := by decide
    rw [(isCycle_swap hne).cycleType, card_supportFinset_swap hne]
  have hset : {x : Perm (Fin 4) | IsConj (swap 0 1) x} = {x : Perm (Fin 4) | x.IsSwap} := by
    ext x
    change IsConj (swap 0 1) x ↔ x.IsSwap
    rw [isConj_iff]
    unfold Equiv.Perm.IsSwap
    revert x
    decide +kernel
  have h6 : Nat.card {x : Perm (Fin 4) | IsConj (swap 0 1 : Perm (Fin 4)) x} = 6 := by
    have : {x : Perm (Fin 4) | IsConj (swap 0 1) x}
        = ↑(Finset.univ.image fun h : Perm (Fin 4) => h * swap 0 1 * h⁻¹) := by
      ext x
      simp [isConj_iff]
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide +kernel
  have h4 : Nat.card (Subgroup.centralizer {(swap 0 1 : Perm (Fin 4))})
      = 2 * 1 ^ 2 * Nat.factorial 2 := by
    have : (Subgroup.centralizer {(swap 0 1 : Perm (Fin 4))} : Set (Perm (Fin 4)))
        = ↑(Finset.univ.filter fun h : Perm (Fin 4) => swap 0 1 * h = h * swap 0 1) := by
      ext x
      simp [Subgroup.mem_centralizer_iff]
    change Nat.card (Subgroup.centralizer {(swap 0 1 : Perm (Fin 4))} : Set (Perm (Fin 4))) = _
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide +kernel
  refine ⟨hct, by decide, by decide, hset, h6, h4, ?_, ?_⟩
  · rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    decide
  · intro h
    have := h 4 (swap 0 1)
    rw [h6, hct] at this
    simp [Nat.factorial] at this

/-- `grp.permutations.false-conjugation-by-the-inverse.witness` -/
theorem conjugation_inverse_witness :
    ∃ σ τ : Perm (Fin 3), σ = swap 0 1 * swap 1 2 ∧ τ = swap 0 1 ∧
      σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧
      σ * τ * σ⁻¹ = swap (σ 0) (σ 1) ∧ σ * τ * σ⁻¹ = swap 1 2 ∧
      σ⁻¹ 1 = 0 ∧ τ 0 = 1 ∧ σ 1 = 2 ∧
      σ⁻¹ 0 = 2 ∧ σ⁻¹ 2 = 1 ∧ σ⁻¹ 1 = 0 ∧
      swap (σ⁻¹ 0) (σ⁻¹ 1) = swap 0 2 ∧ σ * τ * σ⁻¹ ≠ swap (σ⁻¹ 0) (σ⁻¹ 1) ∧
      σ⁻¹ * τ * σ = swap 0 2 ∧
      (∀ (n : ℕ) (π : Perm (Fin n)) (a b : Fin n), π * swap a b * π⁻¹ = swap (π a) (π b)) ∧
      ¬ ∀ (n : ℕ) (π : Perm (Fin n)) (a b : Fin n),
        π * swap a b * π⁻¹ = swap (π⁻¹ a) (π⁻¹ b) := by
  refine ⟨_, _, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun n π a b => (swap_apply_apply π a b).symm, ?_⟩
  intro h
  exact absurd (h 3 (swap 0 1 * swap 1 2) 0 1) (by decide)

/-- `grp.permutations.false-conjugator-is-unique.witness` -/
theorem conjugator_unique_witness :
    (∃ τ : Perm (Fin 3), τ = swap 0 1 * swap 1 2 ∧ τ ^ 2 = swap 1 2 * swap 0 1 ∧
      (1 : Perm (Fin 3)) ≠ τ ∧ (1 : Perm (Fin 3)) ≠ τ ^ 2 ∧ τ ≠ τ ^ 2 ∧
      (1 : Perm (Fin 3)) * τ * 1⁻¹ = τ ∧ τ * τ * τ⁻¹ = τ ∧ τ ^ 2 * τ * (τ ^ 2)⁻¹ = τ) ∧
    (∀ (n : ℕ) (τ ρ σ₀ : Perm (Fin n)), σ₀ * τ * σ₀⁻¹ = ρ →
      (∀ σ : Perm (Fin n), σ * τ * σ⁻¹ = ρ ↔ σ₀⁻¹ * σ ∈ Subgroup.centralizer {τ}) ∧
      Nat.card {σ : Perm (Fin n) | σ * τ * σ⁻¹ = ρ} = Nat.card (Subgroup.centralizer {τ})) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ τ : Perm (Fin n),
      (τ ≠ 1 → τ ∈ Subgroup.centralizer {τ}) ∧ (τ = 1 → Subgroup.centralizer {τ} = ⊤) ∧
      Subgroup.centralizer {τ} ≠ ⊥) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ τ ρ : Perm (Fin n), ¬ ∃! σ : Perm (Fin n), σ * τ * σ⁻¹ = ρ) ∧
    ¬ ∀ (n : ℕ) (τ ρ : Perm (Fin n)), IsConj τ ρ → ∃! σ : Perm (Fin n), σ * τ * σ⁻¹ = ρ := by
  have coset : ∀ (n : ℕ) (τ ρ σ₀ : Perm (Fin n)), σ₀ * τ * σ₀⁻¹ = ρ →
      ∀ σ : Perm (Fin n), σ * τ * σ⁻¹ = ρ ↔ σ₀⁻¹ * σ ∈ Subgroup.centralizer {τ} := by
    intro n τ ρ σ₀ h σ
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← h, mul_inv_eq_iff_eq_mul]
    constructor
    · intro e
      rw [mul_assoc, e]
      group
    · intro e
      have := congrArg (fun x => σ₀ * x) e
      simpa [mul_assoc] using this
  have ne_bot : ∀ n : ℕ, 2 ≤ n → ∀ τ : Perm (Fin n),
      (τ ≠ 1 → τ ∈ Subgroup.centralizer {τ}) ∧ (τ = 1 → Subgroup.centralizer {τ} = ⊤) ∧
      Subgroup.centralizer {τ} ≠ ⊥ := by
    intro n hn τ
    have a : τ ∈ Subgroup.centralizer {τ} := Subgroup.mem_centralizer_singleton_iff.2 rfl
    have b : τ = 1 → Subgroup.centralizer {τ} = ⊤ := by
      intro e
      rw [eq_top_iff]
      intro x _
      rw [Subgroup.mem_centralizer_singleton_iff, e]
      exact Commute.one_right x
    refine ⟨fun _ => a, b, fun h => ?_⟩
    by_cases e : τ = 1
    · have : swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ∈ (⊥ : Subgroup (Perm (Fin n))) := by
        rw [← h, b e]; trivial
      rw [Subgroup.mem_bot, swap_eq_one_iff] at this
      exact absurd (Fin.val_eq_of_eq this) (by simp)
    · rw [h, Subgroup.mem_bot] at a
      exact e a
  have nu : ∀ n : ℕ, 2 ≤ n → ∀ τ ρ : Perm (Fin n), ¬ ∃! σ : Perm (Fin n), σ * τ * σ⁻¹ = ρ := by
    rintro n hn τ ρ ⟨σ, hσ, uniq⟩
    apply (ne_bot n hn τ).2.2
    rw [Subgroup.eq_bot_iff_forall]
    intro c hc
    have : σ * c * τ * (σ * c)⁻¹ = ρ := by
      rw [coset n τ ρ σ hσ]
      simpa using hc
    have := uniq (σ * c) this
    simpa using this
  refine ⟨?_, ?_, ne_bot, nu, ?_⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro n τ ρ σ₀ h
    refine ⟨coset n τ ρ σ₀ h, ?_⟩
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft σ₀⁻¹) fun σ => ?_)
    exact coset n τ ρ σ₀ h σ
  · intro h
    exact nu 2 le_rfl 1 1 (h 2 1 1 (IsConj.refl 1))

/-- `grp.permutations.false-coprime-order-lies-in-any-subgroup.witness` -/
theorem coprime_order_witness :
    (∃ (H : Subgroup (Perm (Fin 3))) (x : Perm (Fin 3)),
      (H : Set (Perm (Fin 3))) = {1, swap 0 1} ∧ x = swap 0 2 ∧ H.index = 3 ∧ orderOf x = 2 ∧
      Nat.Coprime (orderOf x) H.index ∧ x ∉ H ∧ ¬ H.Normal ∧
      {z : Perm (Fin 3) | ∃ a ∈ Subgroup.zpowers x, ∃ b ∈ H, z = a * b}
        = {1, swap 0 1, swap 0 2, swap 0 2 * swap 0 1} ∧
      Nat.card {z : Perm (Fin 3) | ∃ a ∈ Subgroup.zpowers x, ∃ b ∈ H, z = a * b} = 4 ∧
      ¬ 4 ∣ Nat.card (Perm (Fin 3))) ∧
    Nat.card (Perm (Fin 3)) = 6 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
      (∀ a b : G, a * b = b * a) ∧ (∀ H : Subgroup G, H.Normal) ∧
      (∀ (H : Subgroup G) (x : G), Nat.Coprime (orderOf x) H.index → x ∈ H)) ∧
    ¬ ∀ (n : ℕ) (H : Subgroup (Perm (Fin n))) (x : Perm (Fin n)),
      Nat.Coprime (orderOf x) H.index → x ∈ H := by
  have h6 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  set t : Perm (Fin 3) := swap 0 1 with ht
  set x : Perm (Fin 3) := swap 0 2 with hx
  have ot : orderOf t = 2 := orderOf_eq_prime (by rw [ht]; decide) (by rw [ht]; decide)
  have ox : orderOf x = 2 := orderOf_eq_prime (by rw [hx]; decide) (by rw [hx]; decide)
  have mem2 : ∀ w : Perm (Fin 3), w * w = 1 → ∀ z, z ∈ Subgroup.zpowers w ↔ z = 1 ∨ z = w := by
    intro w hw z
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : w ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hw
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        change w ^ k = 1
        rw [hm, ← two_mul, zpow_mul, h2, one_zpow]
      · right
        change w ^ k = w
        rw [hm, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have mt := mem2 t (by rw [ht]; decide)
  have mx := mem2 x (by rw [hx]; decide)
  set H := Subgroup.zpowers t with hH
  have hidx : H.index = 3 := by
    have := H.card_mul_index
    rw [hH, Nat.card_zpowers, ot, h6] at this
    rw [hH]; omega
  have hxH : x ∉ H := by
    rw [mt, hx, ht]; decide
  have hcop : Nat.Coprime (orderOf x) H.index := by rw [ox, hidx]; decide
  have hset : {z : Perm (Fin 3) | ∃ a ∈ Subgroup.zpowers x, ∃ b ∈ H, z = a * b}
      = {1, t, x, x * t} := by
    ext z
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [mx] at ha
      rw [mt] at hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · intro hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
      · exact ⟨1, one_mem _, t, Subgroup.mem_zpowers _, by simp⟩
      · exact ⟨x, Subgroup.mem_zpowers _, 1, one_mem _, by simp⟩
      · exact ⟨x, Subgroup.mem_zpowers _, t, Subgroup.mem_zpowers _, rfl⟩
  refine ⟨⟨H, x, ?_, hx, hidx, ox, hcop, hxH, ?_, hset, ?_, by rw [h6]; decide⟩, h6, ?_, ?_⟩
  · ext z
    rw [SetLike.mem_coe, mt]
    simp
  · intro hn
    have := hn.conj_mem t (Subgroup.mem_zpowers _) x
    rw [mt, hx, ht] at this
    exact absurd this (by decide)
  · rw [hset]
    have : ({1, t, x, x * t} : Set (Perm (Fin 3)))
        = ↑({1, t, x, x * t} : Finset (Perm (Fin 3))) := by simp
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, ht, hx]
    decide
  · intro G _ _ hG
    have comm : ∀ a b : G, a * b = b * a := by
      have pos : 0 < Nat.card G := Nat.card_pos
      have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → ∀ a b : G, a * b = b * a := by
        intro p hp h a b
        have : Fact p.Prime := ⟨hp⟩
        have := isCyclic_of_prime_card h
        let := IsCyclic.commGroup (α := G)
        exact mul_comm a b
      have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
          Nat.card G = 5 := by omega
      rcases this with h | h | h | h | h
      · intro a b
        have := (Nat.card_eq_one_iff_unique.1 h).1
        exact Subsingleton.elim _ _
      · exact cyc 2 Nat.prime_two h
      · exact cyc 3 Nat.prime_three h
      · intro a b
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h]; rfl)
        exact mul_comm' a b
      · exact cyc 5 Nat.prime_five h
    have norm : ∀ K : Subgroup G, K.Normal := by
      intro K
      refine ⟨fun n hn g => ?_⟩
      rw [comm g n, mul_inv_cancel_right]
      exact hn
    refine ⟨comm, norm, fun K y hy => ?_⟩
    have := norm K
    have d1 : orderOf (QuotientGroup.mk' K y) ∣ orderOf y := orderOf_map_dvd _ _
    have d2 : orderOf (QuotientGroup.mk' K y) ∣ K.index := by
      rw [Subgroup.index]; exact orderOf_dvd_natCard _
    have := Nat.eq_one_of_dvd_coprimes hy d1 d2
    rw [orderOf_eq_one_iff] at this
    exact (QuotientGroup.eq_one_iff y).1 this
  · intro h
    exact hxH (h 3 H x hcop)

/-- `grp.permutations.false-cycles-commute.witness` -/
theorem cycles_commute_witness :
    ∃ s t : Perm (Fin 3), s = swap 0 1 ∧ t = swap 1 2 ∧ s.IsCycle ∧ t.IsCycle ∧
      (s * t) 0 = 1 ∧ (s * t) 1 = 2 ∧ (s * t) 2 = 0 ∧
      (t * s) 0 = 2 ∧ (t * s) 2 = 1 ∧ (t * s) 1 = 0 ∧
      t 0 = 0 ∧ s 0 = 1 ∧ t 1 = 2 ∧ s 1 ≠ 1 ∧ ¬ Commute s t ∧
      ¬ ∀ (n : ℕ) (σ τ : Perm (Fin n)), σ.IsCycle → τ.IsCycle → Commute σ τ := by
  have h1 : (swap 0 1 : Perm (Fin 3)).IsCycle := isCycle_swap (by decide)
  have h2 : (swap 1 2 : Perm (Fin 3)).IsCycle := isCycle_swap (by decide)
  have h3 : ¬ Commute (swap 0 1 : Perm (Fin 3)) (swap 1 2) := by
    intro h
    exact absurd h.eq (by decide)
  exact ⟨_, _, rfl, rfl, h1, h2, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, h3, fun h => h3 (h 3 _ _ h1 h2)⟩

end Arche.Lessons.Sol.L3.B20
