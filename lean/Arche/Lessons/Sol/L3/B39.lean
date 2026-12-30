import Mathlib

/-!
# Worked solutions: cycles of permutations, exercises 05 to 12

Permutations compose right to left, as in the exercises.
-/

namespace Arche.Lessons.Sol.L3.B39

open Equiv Equiv.Perm Finset
open scoped Nat

/-! ## Exercise 05 -/

/-- `x.grp.permutations.cycles.05.solution` -/
theorem supports :
    (∀ (X : Type*) (σ τ : Perm X),
      {x | σ⁻¹ x ≠ x} = {x | σ x ≠ x} ∧
      {x | (σ * τ) x ≠ x} ⊆ {x | σ x ≠ x} ∪ {x | τ x ≠ x} ∧
      (σ.Disjoint τ → {x | (σ * τ) x ≠ x} = {x | σ x ≠ x} ∪ {x | τ x ≠ x}) ∧
      (∀ k : ℕ, {x | (σ ^ k) x ≠ x} ⊆ {x | σ x ≠ x}) ∧
      {x | (τ * σ * τ⁻¹) x ≠ x} = τ '' {x | σ x ≠ x}) ∧
    (let s : Perm (Fin 3) := swap 0 1 * swap 1 2
     let t : Perm (Fin 3) := swap 0 1
     s * t = swap 0 2 ∧ (s * t).supportFinset = {0, 2} ∧ s.supportFinset ∪ t.supportFinset = {0, 1, 2} ∧
       (s * t).supportFinset ≠ s.supportFinset ∪ t.supportFinset) ∧
    (let s : Perm (Fin 5) := swap 0 1 * (swap 2 3 * swap 3 4)
     s ^ 2 = swap 2 4 * swap 4 3 ∧ s ^ 2 ≠ 1 ∧ (s ^ 2).supportFinset = {2, 3, 4} ∧
       (s ^ 2).supportFinset ≠ s.supportFinset) := by
  refine ⟨fun X σ τ => ?_, by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change σ⁻¹ x ≠ x ↔ σ x ≠ x
    rw [ne_eq, ne_eq, Perm.inv_eq_iff_eq, eq_comm]
  · intro x hx
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hx (by rw [Perm.mul_apply, h.2, h.1])
  · intro hd
    have key : ∀ x, (σ * τ) x = x ↔ σ x = x ∧ τ x = x := fun x => hd.mul_apply_eq_iff
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, key, not_and_or]
  · intro k x hx h
    exact hx (Perm.pow_apply_eq_self_of_apply_eq_self h k)
  · ext y
    obtain ⟨x, rfl⟩ := τ.surjective y
    rw [τ.injective.mem_set_image]
    simp [Perm.mul_apply]

/-! ## Exercise 06 -/

/-- `x.grp.permutations.cycles.06.solution` -/
theorem shapes :
    (∀ σ : Perm (Fin 5), σ.cycleType ∈
      ([0, {2}, {3}, {4}, {5}, {2, 2}, {3, 2}] : List (Multiset ℕ))) ∧
    ([0, {2}, {3}, {4}, {5}, {2, 2}, {3, 2}] : List (Multiset ℕ)).Nodup ∧
    #{g : Perm (Fin 5) | g.cycleType = 0} = 1 ∧
    #{g : Perm (Fin 5) | g.cycleType = {2}} = 10 ∧
    #{g : Perm (Fin 5) | g.cycleType = {3}} = 20 ∧
    #{g : Perm (Fin 5) | g.cycleType = {4}} = 30 ∧
    #{g : Perm (Fin 5) | g.cycleType = {5}} = 24 ∧
    #{g : Perm (Fin 5) | g.cycleType = {2, 2}} = 15 ∧
    #{g : Perm (Fin 5) | g.cycleType = {3, 2}} = 20 ∧
    1 + 10 + 20 + 30 + 24 + 15 + 20 = Nat.card (Perm (Fin 5)) ∧ Nat.card (Perm (Fin 5)) = 5 ! ∧
    (1 : Perm (Fin 5)).cycleType = 0 ∧
    (swap 0 1 : Perm (Fin 5)).cycleType = {2} ∧
    ([0, 1, 2].formPerm : Perm (Fin 5)).cycleType = {3} ∧
    ([0, 1, 2, 3].formPerm : Perm (Fin 5)).cycleType = {4} ∧
    ([0, 1, 2, 3, 4].formPerm : Perm (Fin 5)).cycleType = {5} ∧
    (swap 0 1 * swap 2 3 : Perm (Fin 5)).cycleType = {2, 2} ∧
    ([0, 1, 2].formPerm * swap 3 4 : Perm (Fin 5)).cycleType = {3, 2} := by
  have hc : Nat.card (Perm (Fin 5)) = 5 ! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  refine ⟨by decide +kernel, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hc]; decide, hc,
    cycleType_one, by decide, by decide, by decide, by decide, by decide, by decide⟩
  all_goals rw [card_of_cycleType]; decide

/-! ## Exercise 07 -/

open scoped Classical in
/-- `x.grp.permutations.cycles.07.solution` -/
theorem countCycles :
    (∀ (n k : ℕ), 2 ≤ k → k ≤ n →
      #{σ : Perm (Fin n) | σ.IsCycle ∧ #σ.supportFinset = k} = n ! / (k * (n - k)!) ∧
      Fintype.card (Fin k ↪ Fin n) = n ! / (n - k)! ∧
      n ! / (k * (n - k)!) = n.choose k * (k - 1)!) ∧
    (∀ n : ℕ, 1 ≤ n → n ! / (1 * (n - 1)!) = n ∧
      (∀ a : Fin n, [a].formPerm = 1) ∧ Fintype.card (Fin 1 ↪ Fin n) = n) ∧
    (5 ! / (2 * 3 !) = 10 ∧ 5 ! / (3 * 2 !) = 20 ∧ 5 ! / (4 * 1 !) = 30 ∧ 5 ! / 5 = 24) := by
  refine ⟨fun n k hk hkn => ?_, fun n hn => ?_, by decide⟩
  · have h1 : (univ.filter fun σ : Perm (Fin n) => σ.IsCycle ∧ #σ.supportFinset = k) =
        univ.filter fun σ : Perm (Fin n) => σ.cycleType = {k} := by
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩
        exact h.cycleType
      · intro h
        have hc : σ.IsCycle := card_cycleType_eq_one.1 (by rw [h, Multiset.card_singleton])
        refine ⟨hc, ?_⟩
        rw [hc.cycleType] at h
        exact Multiset.singleton_inj.1 h
    have h2 : #{σ : Perm (Fin n) | σ.cycleType = {k}} = n ! / (k * (n - k)!) := by
      rw [card_of_cycleType]
      simp [hk, hkn, mul_comm]
    refine ⟨(congrArg Finset.card h1).trans h2, ?_, ?_⟩
    · rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_eq_div hkn]
    · have h3 := Nat.choose_mul_factorial_mul_factorial hkn
      have h4 : k ! = k * (k - 1)! := (Nat.mul_factorial_pred (by omega)).symm
      apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by omega) (Nat.factorial_pos _))
      rw [← h3, h4]
      ring
  · refine ⟨?_, fun a => List.formPerm_singleton a, ?_⟩
    · rw [one_mul, ← Nat.mul_factorial_pred (show n ≠ 0 by omega)]
      exact Nat.mul_div_cancel _ (Nat.factorial_pos _)
    · rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_one]

/-! ## Exercise 08 (the points `1, …, 5` are `0, …, 4`) -/

/-- `x.grp.permutations.cycles.08.solution` -/
theorem equations :
    let σ : Perm (Fin 5) := [0, 1, 2].formPerm * swap 3 4
    let τ : Perm (Fin 5) := swap 0 3 * [1, 4, 2].formPerm
    let ρ : Perm (Fin 5) := [0, 1, 2, 3, 4].formPerm
    let a : Perm (Fin 5) := [0, 1, 3, 2, 4].formPerm
    let b : Perm (Fin 5) := [0, 4, 1, 3, 2].formPerm
    let c : Perm (Fin 5) := swap 0 3 * swap 1 4
    σ⁻¹ = [0, 2, 1].formPerm * swap 3 4 ∧ τ⁻¹ = swap 0 3 * [1, 2, 4].formPerm ∧
    (∀ x, x * σ = τ ↔ x = a) ∧ (∀ x, σ * x = τ ↔ x = b) ∧ (∀ x, σ * x * τ = ρ ↔ x = c) ∧
    a ≠ b ∧ c 2 = 2 := by
  intro σ τ ρ a b c
  have ha : τ * σ⁻¹ = a := by decide
  have hb : σ⁻¹ * τ = b := by decide
  have hc : σ⁻¹ * ρ * τ⁻¹ = c := by decide
  refine ⟨by decide, by decide, fun x => ?_, fun x => ?_, fun x => ?_, by decide, by decide⟩
  · rw [← ha, eq_mul_inv_iff_mul_eq]
  · rw [← hb, eq_inv_mul_iff_mul_eq]
  · rw [← hc, eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq, mul_assoc]

/-! ## Exercise 09 -/

section
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma peel (σ : Perm X) (a : X) (ha : σ a ≠ a) :
    ∃ m : ℕ, 2 ≤ m ∧ (σ ^ m) a = a ∧ (∀ k, 1 ≤ k → k < m → (σ ^ k) a ≠ a) ∧
      let L := (List.range m).map fun i => (σ ^ i) a
      let A := L.toFinset
      let c := L.formPerm
      let ρ := c⁻¹ * σ
      L.Nodup ∧ c.IsCycle ∧ c.supportFinset = A ∧ A.image σ = A ∧ A ⊆ σ.supportFinset ∧
      (∀ y ∈ A, ρ y = y) ∧ (∀ y ∉ A, σ y ∉ A ∧ ρ y = σ y) ∧
      ρ.supportFinset = σ.supportFinset \ A ∧ ρ.supportFinset.card < σ.supportFinset.card ∧
      σ = c * ρ ∧ c.Disjoint ρ := by
  set m := Function.minimalPeriod σ a with hm
  have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf σ, orderOf_pos σ, by
      change σ^[orderOf σ] a = a
      rw [← Perm.coe_pow, pow_orderOf_eq_one, Perm.one_apply]⟩
  have hper : (σ ^ m) a = a := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hm2 : 2 ≤ m := by
    have : m ≠ 1 := fun h => ha (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h)
    omega
  have hmin : ∀ k, 1 ≤ k → k < m → (σ ^ k) a ≠ a := by
    intro k hk hkm h
    rw [Perm.coe_pow] at h
    exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) hkm h
  refine ⟨m, hm2, hper, hmin, ?_⟩
  intro L A c ρ
  have hlen : L.length = m := by simp [L]
  have hget : ∀ (i : ℕ) (h : i < L.length), L[i] = (σ ^ i) a := by
    intro i h; simp [L]
  have hnd : L.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    rw [List.mem_range] at hi hj
    rw [Perm.coe_pow, Perm.coe_pow] at h
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  have hne : ∀ x, L ≠ [x] := by
    intro x h
    have := congrArg List.length h
    rw [hlen] at this
    simp at this
    omega
  have hcyc : c.IsCycle := List.isCycle_formPerm hnd (by omega)
  have hsupp : c.supportFinset = A := List.supportFinset_formPerm_of_nodup L hnd hne
  have hc : ∀ y ∈ A, c y = σ y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hy)
    change L.formPerm L[i] = σ L[i]
    rw [List.formPerm_apply_getElem L hnd i hi, hget, hget, ← Perm.mul_apply, ← pow_succ']
    rw [hlen] at hi ⊢
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.succ_eq_add_one] at h
      rw [h, Nat.mod_self, hper, pow_zero, Perm.one_apply]
  have hmaps : ∀ y ∈ A, σ y ∈ A := by
    intro y hy
    rw [← hc y hy, ← hsupp, apply_mem_supportFinset, hsupp]
    exact hy
  have himg : A.image σ = A := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact hmaps x hx
    · rw [card_image_of_injective _ σ.injective]
  have hsub : A ⊆ σ.supportFinset := by
    intro y hy
    rw [mem_supportFinset_iff, ← hc y hy, ← mem_supportFinset_iff, hsupp]
    exact hy
  have hfix : ∀ y ∈ A, ρ y = y := by
    intro y hy
    change c⁻¹ (σ y) = y
    rw [← hc y hy]; exact c.symm_apply_apply y
  have hout : ∀ y ∉ A, σ y ∉ A ∧ ρ y = σ y := by
    intro y hy
    have h1 : σ y ∉ A := by
      intro h
      rw [← himg] at h
      obtain ⟨x, hx, hxy⟩ := mem_image.1 h
      exact hy (σ.injective hxy ▸ hx)
    refine ⟨h1, ?_⟩
    have h2 : c (σ y) = σ y := notMem_supportFinset_iff.1 (hsupp ▸ h1)
    change c⁻¹ (σ y) = σ y
    rw [Perm.inv_eq_iff_eq, h2]
  have hρ : ρ.supportFinset = σ.supportFinset \ A := by
    ext y
    rw [mem_sdiff, mem_supportFinset_iff, mem_supportFinset_iff]
    by_cases hy : y ∈ A
    · simp [hfix y hy, hy]
    · simp [(hout y hy).2, hy]
  have haA : a ∈ A := by
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨0, List.mem_range.2 hpos, ?_⟩)
    rw [pow_zero, Perm.one_apply]
  refine ⟨hnd, hcyc, hsupp, himg, hsub, hfix, hout, hρ, ?_, ?_, ?_⟩
  · rw [hρ]
    exact card_lt_card (sdiff_ssubset hsub ⟨a, haA⟩)
  · exact (mul_inv_cancel_left c σ).symm
  · intro y
    by_cases hy : y ∈ A
    · exact Or.inr (hfix y hy)
    · exact Or.inl (notMem_supportFinset_iff.1 (hsupp ▸ hy))

private lemma factorisation (σ : Perm X) :
    ∃ l : List (Perm X), l.prod = σ ∧ (∀ d ∈ l, d.IsCycle) ∧ l.Pairwise Disjoint ∧
      ∀ d ∈ l, d.supportFinset ⊆ σ.supportFinset := by
  induction h : σ.supportFinset.card using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    by_cases hσ : σ = 1
    · exact ⟨[], by simp [hσ], by simp, List.Pairwise.nil, by simp⟩
    obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
      by_contra hh
      push Not at hh
      exact hσ (Perm.ext fun x => by simpa using hh x)
    obtain ⟨m, -, -, -, hP⟩ := peel σ a ha
    obtain ⟨-, hcyc, hsupp, -, hsub, -, -, hρ, hlt, hmul, hdis⟩ := hP
    set c := ((List.range m).map fun i => (σ ^ i) a).formPerm with hc
    obtain ⟨l, h1, h2, h3, h4⟩ := ih _ (h ▸ hlt) (c⁻¹ * σ) rfl
    refine ⟨c :: l, ?_, ?_, ?_, ?_⟩
    · rw [List.prod_cons, h1, mul_inv_cancel_left]
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hcyc
      · exact h2 d hd
    · refine List.pairwise_cons.2 ⟨fun d hd => ?_, h3⟩
      rw [disjoint_iff_disjoint_supportFinset]
      exact (disjoint_iff_disjoint_supportFinset.1 hdis).mono_right (h4 d hd)
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [hsupp]; exact hsub
      · exact (h4 d hd).trans (hρ ▸ sdiff_subset)

end

/-- `x.grp.permutations.cycles.09.solution` -/
theorem peelOff :
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (σ : Perm X),
      (σ.supportFinset = ∅ → σ = 1) ∧
      (∀ a : X, σ a ≠ a → ∃ m : ℕ, 2 ≤ m ∧ (σ ^ m) a = a ∧
        (∀ k, 1 ≤ k → k < m → (σ ^ k) a ≠ a) ∧
        let L := (List.range m).map fun i => (σ ^ i) a
        let A := L.toFinset
        let c := L.formPerm
        let ρ := c⁻¹ * σ
        L.Nodup ∧ c.IsCycle ∧ c.supportFinset = A ∧ A.image σ = A ∧ A ⊆ σ.supportFinset ∧
        (∀ y ∈ A, ρ y = y) ∧ (∀ y ∉ A, σ y ∉ A ∧ ρ y = σ y) ∧
        ρ.supportFinset = σ.supportFinset \ A ∧
        ρ.supportFinset.card < σ.supportFinset.card ∧ σ = c * ρ ∧ c.Disjoint ρ) ∧
      ∃ l : List (Perm X), l.prod = σ ∧ (∀ d ∈ l, d.IsCycle) ∧ l.Pairwise Disjoint ∧
        ∀ d ∈ l, d.supportFinset ⊆ σ.supportFinset) ∧
    -- lines H and I fail for `(1 2)(3 4)` and `a = 1`, written here with points `0, …, 3`
    (let σ : Perm (Fin 4) := swap 0 1 * swap 2 3
     let A : Finset (Fin 4) := {(σ ^ 0) 0, (σ ^ 1) 0}
     let c : Perm (Fin 4) := [0, σ 0].formPerm
     let ρ := c⁻¹ * σ
     σ 0 ≠ 0 ∧ (σ ^ 2) 0 = 0 ∧ A = {0, 1} ∧ ¬ (∀ x, x ∈ A) ∧
       ¬ (∀ x, σ x ≠ x → x ≠ 0 → ρ x ≠ x)) := by
  refine ⟨fun X _ _ σ => ⟨fun h => ?_, peel σ, factorisation σ⟩, by decide⟩
  exact supportFinset_eq_empty_iff.1 h

/-! ## Exercise 10 -/

/-- In a product of pairwise disjoint permutations, the factor that moves `z` alone decides
where `z` goes. -/
private lemma prod_apply_of_mem {X : Type*} {l : List (Perm X)} (h : l.Pairwise Disjoint)
    {d : Perm X} (hd : d ∈ l) {z : X} (hz : d z ≠ z) : l.prod z = d z := by
  have key : ∀ (l : List (Perm X)) (w : X), (∀ e ∈ l, e w = w) → l.prod w = w := by
    intro l w
    induction l with
    | nil => simp
    | cons e l ih =>
      intro H
      rw [List.prod_cons, Perm.mul_apply, ih (fun f hf => H f (List.mem_cons_of_mem _ hf))]
      exact H e List.mem_cons_self
  induction l with
  | nil => simp at hd
  | cons e l ih =>
    rw [List.pairwise_cons] at h
    rw [List.prod_cons, Perm.mul_apply]
    rcases List.mem_cons.1 hd with rfl | hd'
    · rw [key l z]
      intro f hf
      exact (h.1 f hf z).resolve_left hz
    · rw [ih h.2 hd']
      exact (h.1 d hd' (d z)).resolve_right fun hh => hz (d.injective hh)

/-- `x.grp.permutations.cycles.10.solution` -/
theorem fillStep :
    (∀ (X : Type*) [Finite X] (σ d : Perm X) (l₁ l₂ : List (Perm X)),
      (∀ e ∈ l₁ ++ d :: l₂, e.IsCycle) → (l₁ ++ d :: l₂).Pairwise Disjoint →
      σ = (l₁ ++ d :: l₂).prod →
      (∀ z, d z ≠ z → (∀ e ∈ l₁ ++ l₂, e z = z) ∧ l₂.prod z = z ∧
        (∀ e ∈ l₁, e (d z) = d z) ∧ σ z = d z) ∧
      (∀ z, d z ≠ z → ∀ k : ℕ, (σ ^ k) z = (d ^ k) z) ∧
      (∀ z, d z ≠ z → {y | ∃ k : ℕ, (d ^ k) z = y} = {y | d y ≠ y} ∧
        {y | ∃ k : ℕ, (σ ^ k) z = y} = {y | σ.SameCycle z y} ∧
        {y | σ.SameCycle z y} = {y | d y ≠ y}) ∧
      (∀ y, (d y ≠ y → d y = σ y) ∧ (¬ d y ≠ y → d y = y)) ∧
      (l₁ ++ d :: l₂).reverse.prod = σ) ∧
    -- without disjointness the step fails: `(1 2)(2 3)` at `z = 2`, points written `0, 1, 2`
    (let d₁ : Perm (Fin 3) := swap 0 1
     let d₂ : Perm (Fin 3) := swap 1 2
     d₁ 1 ≠ 1 ∧ d₂ 1 ≠ 1 ∧ (d₁ * d₂) 1 ≠ d₁ 1) := by
  refine ⟨fun X _ σ d l₁ l₂ hcyc hdis hσ => ?_, by decide⟩
  have hdmem : d ∈ l₁ ++ d :: l₂ := by simp
  have hsplit := List.pairwise_append.1 hdis
  have hcons := List.pairwise_cons.1 hsplit.2.1
  have hstep : ∀ z, d z ≠ z → σ z = d z := fun z hz => by
    rw [hσ]; exact prod_apply_of_mem hdis hdmem hz
  have hfix : ∀ z, d z ≠ z → ∀ e ∈ l₁ ++ l₂, e z = z := by
    intro z hz e he
    rcases List.mem_append.1 he with he | he
    · exact (hsplit.2.2 e he d List.mem_cons_self z).resolve_right hz
    · exact (hcons.1 e he z).resolve_left hz
  have hpow : ∀ z, d z ≠ z → ∀ k : ℕ, (σ ^ k) z = (d ^ k) z := by
    intro z hz k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      apply hstep
      intro h
      rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply] at h
      exact hz ((d ^ k).injective h)
  refine ⟨fun z hz => ⟨hfix z hz, ?_, ?_, hstep z hz⟩, hpow, fun z hz => ?_, fun y => ?_, ?_⟩
  · have : ∀ l : List (Perm X), (∀ e ∈ l, e z = z) → l.prod z = z := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        intro H
        rw [List.prod_cons, Perm.mul_apply, ih (fun f hf => H f (List.mem_cons_of_mem _ hf))]
        exact H e List.mem_cons_self
    exact this l₂ fun e he => hfix z hz e (List.mem_append_right _ he)
  · intro e he
    exact (hsplit.2.2 e he d List.mem_cons_self (d z)).resolve_right fun h => hz (d.injective h)
  · have hd : d.IsCycle := hcyc d hdmem
    have horb : {y | ∃ k : ℕ, (d ^ k) z = y} = {y | d y ≠ y} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩ h
        rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply] at h
        exact hz ((d ^ k).injective h)
      · intro hy
        exact (hd.sameCycle hz hy).exists_nat_pow_eq
    have h1 : {y | ∃ k : ℕ, (σ ^ k) z = y} = {y | σ.SameCycle z y} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by rw [zpow_natCast]⟩
      · intro h
        exact Perm.SameCycle.exists_nat_pow_eq h
    refine ⟨horb, h1, ?_⟩
    rw [← h1, ← horb]
    ext y
    simp only [Set.mem_ofPred_eq, hpow z hz]
  · refine ⟨fun h => (hstep y h).symm, fun h => not_not.1 h⟩
  · have hrev : (l₁ ++ d :: l₂).reverse.prod = (l₁ ++ d :: l₂).prod :=
      (List.reverse_perm _).prod_eq' <| by
        refine List.Pairwise.imp (fun h => Perm.Disjoint.commute h) ?_
        exact List.pairwise_reverse.2 (hdis.imp fun h => Perm.Disjoint.symm h)
    rw [hrev, hσ]

/-! ## Exercise 11 -/

/-- `x.grp.permutations.cycles.11.solution` -/
theorem findFlaw :
    (∀ (X : Type*) (c d : Perm X),
      (∀ x, c x ≠ x ∨ d x ≠ x ∨ (c x = x ∧ d x = x)) ∧
      (∀ x, c x = x → d x = x → (c * d) x = x ∧ (d * c) x = x) ∧
      (∀ x, d x ≠ x → d (d x) ≠ d x) ∧
      (∀ x, c x = x → c (d x) = d x → (c * d) x = d x ∧ (d * c) x = d x) ∧
      (c.Disjoint d → (∀ x, d x ≠ x → c x = x ∧ c (d x) = d x) ∧ c * d = d * c)) ∧
    -- the witness `c = (1 2)`, `d = (2 3)`, `x = 2`, points written `0, 1, 2`
    (let c : Perm (Fin 3) := swap 0 1
     let d : Perm (Fin 3) := swap 1 2
     c.IsCycle ∧ d.IsCycle ∧ c 1 ≠ 1 ∧ d 1 ≠ 1 ∧ ¬ (c 1 = 1 ∧ c (d 1) = d 1) ∧
       (c * d) 1 = 2 ∧ (d * c) 1 = 0 ∧ c * d ≠ d * c) ∧
    ¬ ∀ (n : ℕ) (c d : Perm (Fin n)), c.IsCycle → d.IsCycle → c * d = d * c := by
  have h1 : (swap 0 1 : Perm (Fin 3)).IsCycle := isCycle_swap (by decide)
  have h2 : (swap 1 2 : Perm (Fin 3)).IsCycle := isCycle_swap (by decide)
  have h3 : (swap 0 1 : Perm (Fin 3)) * swap 1 2 ≠ swap 1 2 * swap 0 1 := by decide
  refine ⟨fun X c d => ⟨fun x => ?_, fun x hc hd => ?_, fun x h hh => h (d.injective hh),
    fun x hc hcd => ?_, fun h => ⟨fun x hx => ?_, h.commute.eq⟩⟩, ?_, fun H => h3 (H 3 _ _ h1 h2)⟩
  · by_cases hc : c x = x
    · by_cases hd : d x = x
      · exact Or.inr (Or.inr ⟨hc, hd⟩)
      · exact Or.inr (Or.inl hd)
    · exact Or.inl hc
  · simp [hc, hd]
  · simp [hc, hcd]
  · exact ⟨(h x).resolve_right hx, (h (d x)).resolve_right fun hh => hx (d.injective hh)⟩
  · exact ⟨h1, h2, by decide, by decide, by decide, by decide, by decide, h3⟩

/-! ## Exercise 12 -/

/-- `x.grp.permutations.cycles.12.solution` -/
theorem maps :
    (∃ p : Perm (ZMod 9), (∀ x, p x = -x) ∧
      p = swap 1 8 * swap 2 7 * swap 3 6 * swap 4 5 ∧ p 0 = 0 ∧ ∀ x, p (p x) = x) ∧
    (∃ p : Perm (ZMod 8), (∀ x, p x = 3 * x + 1) ∧ (∀ x, p.symm x = 3 * (x - 1)) ∧
      p = [0, 1, 4, 5].formPerm * [2, 7, 6, 3].formPerm) ∧
    (∃ p : Perm (ZMod 9), (∀ x, p x = 2 * x) ∧
      p = [1, 2, 4, 8, 7, 5].formPerm * swap 3 6 ∧ p 0 = 0 ∧
      (∀ x : ZMod 9, x ∈ [1, 2, 4, 8, 7, 5] ↔ ∃ k : Fin 6, x = 2 ^ (k : ℕ)) ∧
      (∀ x : ZMod 9, x ∈ [3, 6] ↔ ∃ k : Fin 6, x = 3 * 2 ^ (k : ℕ))) ∧
    (Fin.revPerm : Perm (Fin 7)) = swap 0 6 * swap 1 5 * swap 2 4 ∧
    (Fin.revPerm : Perm (Fin 8)) = swap 0 7 * swap 1 6 * swap 2 5 * swap 3 4 ∧
    (∀ n : ℕ,
      let l := ((List.finRange n).filter fun i => 2 * i.val + 1 < n).map fun i => swap i i.rev
      (∀ i : Fin n, (Fin.revPerm i).val + 1 = n - i.val) ∧
      (∀ i : Fin n, Fin.revPerm (Fin.revPerm i) = i) ∧
      l.Pairwise Disjoint ∧ (∀ t ∈ l, t.IsSwap) ∧ Fin.revPerm = l.prod ∧
      (∀ i : Fin n, Fin.revPerm i = i ↔ 2 * i.val + 1 = n) ∧
      ((∃ i : Fin n, Fin.revPerm i = i) ↔ Odd n)) ∧
    (¬ Function.Injective (fun x : ZMod 10 => 4 * x + 3) ∧
      (4 * 0 + 3 : ZMod 10) = 4 * 5 + 3 ∧
      (∀ x : ZMod 10, Odd (4 * x + 3).val) ∧
      (Finset.univ.image fun x : ZMod 10 => 4 * x + 3).card ≤ 5) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, fun n => ?_, ?_⟩
  · exact ⟨Equiv.neg (ZMod 9), fun x => rfl, by decide, by decide, fun x => neg_neg x⟩
  · refine ⟨⟨fun x => 3 * x + 1, fun x => 3 * (x - 1), by unfold Function.LeftInverse; decide,
      by unfold Function.RightInverse Function.LeftInverse; decide⟩,
      fun x => rfl, fun x => rfl, by decide⟩
  · refine ⟨⟨fun x => 2 * x, fun x => 5 * x, by unfold Function.LeftInverse; decide,
      by unfold Function.RightInverse Function.LeftInverse; decide⟩,
      fun x => rfl, by decide, by decide, by decide, by decide⟩
  · intro l
    have hfixed : ∀ i : Fin n, Fin.revPerm i = i ↔ 2 * i.val + 1 = n := by
      intro i
      have := i.isLt
      rw [Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev]
      omega
    have hdis : l.Pairwise Disjoint := by
      refine List.pairwise_map.2 ?_
      refine List.Pairwise.imp_of_mem ?_ ((List.nodup_finRange n).filter _)
      intro i j hi hj hij x
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi hj
      by_cases h : x = i ∨ x = i.rev
      · right
        have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
        refine swap_apply_of_ne_of_ne ?_ ?_ <;>
        · rcases h with rfl | rfl <;>
          · simp only [ne_eq, Fin.ext_iff, Fin.val_rev]
            omega
      · left
        rw [not_or] at h
        exact swap_apply_of_ne_of_ne h.1 h.2
    have hmem : ∀ i : Fin n, 2 * i.val + 1 < n → swap i i.rev ∈ l := by
      intro i hi
      exact List.mem_map.2 ⟨i, by simp [hi], rfl⟩
    have hne : ∀ i : Fin n, 2 * i.val + 1 < n → i ≠ i.rev := by
      intro i hi h
      rw [Fin.ext_iff, Fin.val_rev] at h
      omega
    refine ⟨fun i => ?_, fun i => Fin.rev_rev i, hdis, ?_, ?_, hfixed, ?_⟩
    · have := i.isLt
      rw [Fin.revPerm_apply, Fin.val_rev]
      omega
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
      exact ⟨i, i.rev, hne i hi, rfl⟩
    · refine Perm.ext fun x => ?_
      have hx := x.isLt
      rcases lt_trichotomy (2 * x.val + 1) n with h | h | h
      · have hm : swap x x.rev x ≠ x := by
          rw [swap_apply_left]; exact (hne x h).symm
        rw [prod_apply_of_mem hdis (hmem x h) hm, swap_apply_left, Fin.revPerm_apply]
      · rw [(hfixed x).2 h]
        symm
        have : ∀ m : List (Perm (Fin n)), (∀ t ∈ m, t x = x) → m.prod x = x := by
          intro m
          induction m with
          | nil => simp
          | cons e m ih =>
            intro H
            rw [List.prod_cons, Perm.mul_apply,
              ih (fun f hf => H f (List.mem_cons_of_mem _ hf))]
            exact H e List.mem_cons_self
        refine this l fun t ht => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
        refine swap_apply_of_ne_of_ne ?_ ?_ <;>
        · simp only [ne_eq, Fin.ext_iff, Fin.val_rev]
          omega
      · have hr : 2 * x.rev.val + 1 < n := by rw [Fin.val_rev]; omega
        have hs : swap x.rev x.rev.rev x = x.rev := by
          rw [Fin.rev_rev, swap_apply_right]
        have hm : swap x.rev x.rev.rev x ≠ x := by
          rw [hs]
          intro e
          rw [Fin.ext_iff, Fin.val_rev] at e
          omega
        rw [prod_apply_of_mem hdis (hmem _ hr) hm, hs, Fin.revPerm_apply]
    · constructor
      · rintro ⟨i, hi⟩
        exact ⟨i.val, ((hfixed i).1 hi).symm⟩
      · rintro ⟨k, hk⟩
        exact ⟨⟨k, by omega⟩, (hfixed _).2 (by simp; omega)⟩
  · refine ⟨fun h => ?_, by decide, by decide, by decide⟩
    exact absurd (@h 0 5 (by decide)) (by decide)

end Arche.Lessons.Sol.L3.B39
