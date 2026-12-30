import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
Certificates for the solutions of Exercises 4 to 11 of the lesson on the alternating group.
The points `1, …, n` of the text are `0, …, n-1` in `Fin n`.
-/

namespace Arche.Lessons.Sol.L3.B29

open Equiv Equiv.Perm Subgroup

/-! ## Exercise 4 -/

/-- x.grp.permutations.alternating-group.04.solution -/
theorem normalDirect (n : ℕ) :
    ((1 : Perm (Fin n)) ∈ alternatingGroup (Fin n)) ∧
    (∀ x y : Perm (Fin n), x ∈ alternatingGroup (Fin n) → y ∈ alternatingGroup (Fin n) →
      x * y ∈ alternatingGroup (Fin n)) ∧
    (∀ x : Perm (Fin n), x ∈ alternatingGroup (Fin n) → x⁻¹ ∈ alternatingGroup (Fin n)) ∧
    (∀ g x : Perm (Fin n), x ∈ alternatingGroup (Fin n) →
      g * x * g⁻¹ ∈ alternatingGroup (Fin n)) ∧
    (∀ g x : Perm (Fin n), sign (g * x * g⁻¹) = sign x) ∧
    (∀ g x : Perm (Fin n), (g * x * g⁻¹).cycleType = x.cycleType) ∧
    (∀ x y : Perm (Fin n), x.cycleType = y.cycleType → sign x = sign y) := by
  have hs : ∀ g x : Perm (Fin n), sign (g * x * g⁻¹) = sign x := by
    intro g x
    rw [map_mul, map_mul, map_inv, mul_comm (sign g), mul_inv_cancel_right]
  refine ⟨one_mem _, fun x y hx hy => mul_mem hx hy, fun x hx => inv_mem hx, ?_, hs,
    fun g x => cycleType_conj, ?_⟩
  · intro g x hx
    rw [mem_alternatingGroup] at hx ⊢
    rw [hs, hx]
  · intro x y h
    rw [sign_of_cycleType, sign_of_cycleType, h]

/-! ## Exercise 5 -/

private lemma sq_sign {α : Type*} [Fintype α] [DecidableEq α] (h : Perm α) : sign (h ^ 2) = 1 := by
  rw [map_pow, Int.units_sq]

private lemma sign_of_odd_order {α : Type*} [Fintype α] [DecidableEq α] (g : Perm α)
    (hg : Odd (orderOf g)) : sign g = 1 := by
  obtain ⟨k, hk⟩ := hg
  have h : g = (g ^ (k + 1)) ^ 2 := by
    rw [← pow_mul, show (k + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  rw [h, sq_sign]

private lemma restrictSign {n : ℕ} (H : Subgroup (Perm (Fin n))) (hH : ∃ h ∈ H, sign h = -1) :
    Function.Surjective (sign.comp H.subtype) ∧
    (sign.comp H.subtype).ker = (alternatingGroup (Fin n)).subgroupOf H ∧
    ((alternatingGroup (Fin n)).subgroupOf H).Normal ∧
    Nat.card (H ⧸ (sign.comp H.subtype).ker) = 2 ∧
    ((alternatingGroup (Fin n)).subgroupOf H).index = 2 := by
  have hsur : Function.Surjective (sign.comp H.subtype) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · obtain ⟨h, hh, hs⟩ := hH
      exact ⟨⟨h, hh⟩, hs⟩
  have hker : (sign.comp H.subtype).ker = (alternatingGroup (Fin n)).subgroupOf H := by
    ext x
    simp [MonoidHom.mem_ker, mem_subgroupOf, mem_alternatingGroup]
  have hcard : Nat.card (H ⧸ (sign.comp H.subtype).ker) = 2 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsur).toEquiv]
    simp [Nat.card_eq_fintype_card]
  refine ⟨hsur, hker, hker ▸ inferInstance, hcard, ?_⟩
  rw [← hker]
  exact hcard

private lemma alt_no_index_two (n : ℕ) (K : Subgroup (alternatingGroup (Fin n))) : K.index ≠ 2 := by
  intro hK
  have hle : alternatingGroup (Fin n) ≤ K.map (alternatingGroup (Fin n)).subtype := by
    conv_lhs => rw [← closure_three_cycles_eq_alternating]
    rw [closure_le]
    intro c hc
    have h3 : c ^ 3 = 1 := by
      rw [← IsThreeCycle.orderOf hc]; exact pow_orderOf_eq_one c
    have hmem : c ^ 2 ∈ alternatingGroup (Fin n) :=
      pow_mem (IsThreeCycle.mem_alternatingGroup hc) 2
    have := sq_mem_of_index_two hK ⟨c ^ 2, hmem⟩
    refine ⟨_, this, ?_⟩
    change (c ^ 2) ^ 2 = c
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h3, one_mul]
  have htop : K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hxy⟩ := hle x.2
    rwa [show y = x from Subtype.ext hxy] at hy
  rw [htop, index_top] at hK
  exact absurd hK (by norm_num)

/-- x.grp.permutations.alternating-group.05.solution -/
theorem halfEvenAndOrders :
    (∀ (n : ℕ) (H : Subgroup (Perm (Fin n))), (∃ h ∈ H, sign h = -1) →
      Function.Surjective (sign.comp H.subtype) ∧
      (sign.comp H.subtype).ker = (alternatingGroup (Fin n)).subgroupOf H ∧
      ((alternatingGroup (Fin n)).subgroupOf H).Normal ∧
      Nat.card (H ⧸ (sign.comp H.subtype).ker) = 2 ∧
      ((alternatingGroup (Fin n)).subgroupOf H).index = 2) ∧
    (∀ (n : ℕ) (H : Subgroup (Perm (Fin n))), Odd (Nat.card H) → ∀ h ∈ H, sign h = 1) ∧
    (∀ (n : ℕ) (H : Subgroup (Perm (Fin n))), (∀ K : Subgroup H, K.index ≠ 2) →
      H ≤ alternatingGroup (Fin n)) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      ∀ n : ℕ, 4 ≤ n → Even (Nat.card (alternatingGroup (Fin n))) ∧
        ∀ K : Subgroup (alternatingGroup (Fin n)), K.index ≠ 2) ∧
    (∀ (n : ℕ) (g : Perm (Fin n)), Odd (orderOf g) → sign g = 1) ∧
    (∀ (n k : ℕ) (H : Subgroup (Perm (Fin n))), Nat.card H = 2 * k → Odd k →
      (∃ h ∈ H, sign h = -1) →
      Nat.card (H ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) = k ∧
      ∀ h ∈ H, (sign h = 1 ↔ Odd (orderOf h)) ∧ (sign h = -1 ↔ Even (orderOf h))) ∧
    (Nat.card (Perm (Fin 3)) = 2 * 3 ∧
      (∀ h : Perm (Fin 3), sign h = 1 ↔ h = 1 ∨ h = c[0, 1, 2] ∨ h = c[0, 2, 1]) ∧
      orderOf (1 : Perm (Fin 3)) = 1 ∧ orderOf (c[0, 1, 2] : Perm (Fin 3)) = 3 ∧
      orderOf (c[0, 2, 1] : Perm (Fin 3)) = 3 ∧
      (∀ h : Perm (Fin 3), sign h = -1 → h.IsSwap ∧ orderOf h = 2)) := by
  have half_idx : ∀ (n : ℕ) (H : Subgroup (Perm (Fin n))), (∃ h ∈ H, sign h = -1) →
      ((alternatingGroup (Fin n)).subgroupOf H).index = 2 :=
    fun n H h => (restrictSign H h).2.2.2.2
  have odd_of : ∀ (n : ℕ) (H : Subgroup (Perm (Fin n))) (h : Perm (Fin n)), h ∈ H → sign h ≠ 1 →
      ∃ h ∈ H, sign h = -1 :=
    fun n H h hh hs => ⟨h, hh, (Int.units_eq_one_or (sign h)).resolve_left hs⟩
  refine ⟨fun n H h => restrictSign H h, ?_, ?_, ⟨?_, ?_⟩, fun n g hg => sign_of_odd_order g hg,
    ?_, ?_⟩
  · intro n H hodd h hh
    by_contra hs
    have h2 := half_idx n H (odd_of n H h hh hs)
    have := index_dvd_card ((alternatingGroup (Fin n)).subgroupOf H)
    rw [h2] at this
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
  · intro n H hK h hh
    rw [mem_alternatingGroup]
    by_contra hs
    exact hK _ (half_idx n H (odd_of n H h hh hs))
  · rw [nat_card_alternatingGroup]
    simp [Nat.factorial]
  · intro n hn
    refine ⟨?_, alt_no_index_two n⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin n)
    have h4 : 4 ∣ Nat.card (Perm (Fin n)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      exact dvd_trans (by decide : 4 ∣ Nat.factorial 4) (Nat.factorial_dvd_factorial hn)
    rw [even_iff_two_dvd]
    omega
  · intro n k H hcard hk hodd
    have h2 := half_idx n H hodd
    have hE : Nat.card ((alternatingGroup (Fin n)).subgroupOf H) = k := by
      have := card_mul_index ((alternatingGroup (Fin n)).subgroupOf H)
      rw [h2, hcard] at this
      omega
    have hE' : Nat.card (H ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) = k := by
      rw [← hE, inf_comm, ← subgroupOf_map_subtype]
      exact card_map_of_injective H.subtype_injective
    refine ⟨hE', fun h hh => ?_⟩
    have key : sign h = 1 ↔ Odd (orderOf h) := by
      refine ⟨fun hs => ?_, sign_of_odd_order h⟩
      have hmem : h ∈ (H ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) :=
        ⟨hh, mem_alternatingGroup.mpr hs⟩
      have := orderOf_dvd_natCard
        (⟨h, hmem⟩ : (H ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))))
      rw [Subgroup.orderOf_mk, hE'] at this
      exact Odd.of_dvd_nat hk this
    refine ⟨key, ?_⟩
    rw [← Nat.not_odd_iff_even, ← key]
    rcases Int.units_eq_one_or (sign h) with e | e <;> rw [e] <;> decide
  · have c3 : ∀ h : Perm (Fin 3), h ^ 3 = 1 → h ≠ 1 → orderOf h = 3 :=
      fun h a b => orderOf_eq_prime a b
    refine ⟨?_, by decide, orderOf_one, c3 _ (by decide) (by decide), c3 _ (by decide) (by decide),
      fun h hs => ?_⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · have key : ∀ h : Perm (Fin 3), sign h = -1 →
          (∃ x y, x ≠ y ∧ h = swap x y) ∧ h ^ 2 = 1 ∧ h ≠ 1 := by decide
      obtain ⟨a, b, c⟩ := key h hs
      exact ⟨a, orderOf_eq_prime b c⟩

/-! ## Exercise 6 -/

private lemma swap_swap_shared {α : Type*} [DecidableEq α] (a b c : α) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : swap a b * swap a c = (List.formPerm [a, c, b]) := by
  have h : (List.formPerm [a, c, b] : Perm α) = swap a c * swap c b := by
    simp [List.formPerm_cons_cons]
  rw [h]
  have := swap_apply_apply (swap a c) c b
  rw [swap_apply_right, swap_apply_of_ne_of_ne hab.symm hbc, swap_inv] at this
  rw [this, mul_assoc, swap_mul_self, mul_one]

private lemma three_eq {α : Type*} [DecidableEq α] (a b c : α) :
    (List.formPerm [a, b, c] : Perm α) = swap a b * swap b c := by
  simp [List.formPerm_cons_cons]

private lemma swap_swap_disjoint {α : Type*} [DecidableEq α] (a b c d : α) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    swap a b * swap c d = (List.formPerm [a, c, b]) * (List.formPerm [a, c, d]) := by
  rw [← swap_swap_shared a b c hab hac hbc, three_eq a c d, mul_assoc,
    swap_mul_self_mul]

private lemma cycle_split {α : Type*} [DecidableEq α] [Fintype α] (p q i j : α)
    (h : [p, q, i, j].Nodup) : (List.formPerm [p, i, j] : Perm α) = (List.formPerm [p, q, j]) * (List.formPerm [p, q, i])⁻¹ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at h
  obtain ⟨⟨hpq, hpi, hpj⟩, ⟨hqi, hqj⟩, hij⟩ := h
  have h1 := swap_apply_apply (swap p q) q j
  rw [swap_apply_right, swap_apply_of_ne_of_ne (Ne.symm hpj) (Ne.symm hqj), swap_inv] at h1
  have h2 := swap_apply_apply (swap p q) q i
  rw [swap_apply_right, swap_apply_of_ne_of_ne (Ne.symm hpi) (Ne.symm hqi), swap_inv] at h2
  rw [← swap_swap_shared p j i hpj hpi (Ne.symm hij), h1, h2, three_eq p q j, three_eq p q i,
    mul_inv_rev, swap_inv, swap_inv]
  simp only [mul_assoc, swap_mul_self_mul]

/-- x.grp.permutations.alternating-group.06.solution -/
theorem sigmaAsThreeCycles :
    let σ : Perm (Fin 6) := c[0, 1, 2, 3] * c[4, 5]
    -- (a)
    (sign σ = 1 ∧ σ = c[0, 2, 3] * c[0, 4, 1] * c[0, 4, 5] ∧
      (c[0, 2, 3] : Perm (Fin 6)).IsThreeCycle ∧ (c[0, 4, 1] : Perm (Fin 6)).IsThreeCycle ∧
      (c[0, 4, 5] : Perm (Fin 6)).IsThreeCycle ∧
      (c[0, 1, 2, 3] : Perm (Fin 6)) = swap 0 3 * swap 0 2 * swap 0 1 ∧
      σ = swap 0 3 * swap 0 2 * (swap 0 1 * swap 4 5) ∧
      (swap 0 3 * swap 0 2 : Perm (Fin 6)) = c[0, 2, 3] ∧
      (swap 0 1 * swap 4 5 : Perm (Fin 6)) = c[0, 4, 1] * c[0, 4, 5]) ∧
    (∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → swap a b * swap a c = (List.formPerm [a, c, b])) ∧
    (∀ a b c d : Fin 6, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d →
      swap a b * swap c d = (List.formPerm [a, c, b]) * (List.formPerm [a, c, d])) ∧
    -- (b)
    ((c[0, 4, 1] : Perm (Fin 6)) = (c[0, 1, 4])⁻¹ ∧
      (∀ i j : Fin 6, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → i ≠ j →
        (List.formPerm [0, i, j] : Perm (Fin 6)) = (List.formPerm [0, 1, j]) * (List.formPerm [0, 1, i])⁻¹ ∧
        (List.formPerm [0, 1, i] : Perm (Fin 6))⁻¹ = (List.formPerm [0, i, 1])) ∧
      (c[0, 2, 3] : Perm (Fin 6)) = c[0, 1, 3] * (c[0, 1, 2])⁻¹ ∧
      (c[0, 4, 5] : Perm (Fin 6)) = c[0, 1, 5] * (c[0, 1, 4])⁻¹ ∧
      σ = c[0, 1, 3] * (c[0, 1, 2])⁻¹ * (c[0, 1, 4])⁻¹ * c[0, 1, 5] * (c[0, 1, 4])⁻¹) ∧
    -- (c)
    (σ = c[0, 1, 2] * c[2, 3, 4] * c[3, 4, 5] ∧
      (c[0, 1, 2] * c[2, 3, 4] : Perm (Fin 6)) = c[0, 1, 2, 3, 4] ∧
      (c[0, 1, 2, 3, 4] * c[3, 4, 5] : Perm (Fin 6)) = σ) := by
  intro σ
  have h3 : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → (List.formPerm [a, b, c] : Perm (Fin 6)).IsThreeCycle := by
    intro a b c hab hac hbc
    rw [three_eq]
    have := isThreeCycle_swap_mul_swap_same (a := b) (b := a) (c := c) hab.symm hbc hac
    rwa [swap_comm b a] at this
  have split : ∀ i j : Fin 6, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → i ≠ j →
      (List.formPerm [0, i, j] : Perm (Fin 6)) = (List.formPerm [0, 1, j]) * (List.formPerm [0, 1, i])⁻¹ ∧
      (List.formPerm [0, 1, i] : Perm (Fin 6))⁻¹ = (List.formPerm [0, i, 1]) := by
    intro i j a b c d e
    have inv : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 →
        (List.formPerm [0, 1, i])⁻¹ = List.formPerm [0, i, 1] := by decide
    refine ⟨cycle_split 0 1 i j ?_, inv i a b⟩
    simp [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, e]
  refine ⟨⟨by decide, by decide, h3 _ _ _ (by decide) (by decide) (by decide),
    h3 _ _ _ (by decide) (by decide) (by decide), h3 _ _ _ (by decide) (by decide) (by decide),
    by decide, by decide, by decide, by decide⟩, fun a b c => swap_swap_shared a b c,
    fun a b c d => swap_swap_disjoint a b c d, ⟨by decide, split, by decide, by decide, by decide⟩,
    by decide, by decide, by decide⟩

/-! ## Exercise 7 -/

/-- x.grp.permutations.alternating-group.07.solution -/
theorem stepByFixingAPoint (N : ℕ) (hN : 2 ≤ N)
    (hyp : ∀ π : Perm (Fin N), sign π = 1 →
      ∃ l : List (Perm (Fin N)), (∀ c ∈ l, c.IsThreeCycle) ∧ l.prod = π)
    (σ : Perm (Fin (N + 1))) (hσ : sign σ = 1) :
    -- the conclusion of the step
    (∃ l : List (Perm (Fin (N + 1))), (∀ c ∈ l, c.IsThreeCycle) ∧ l.prod = σ) ∧
    -- lines D, B, G, F, C
    (∃ ρ : Perm (Fin (N + 1)),
      (σ (Fin.last N) = Fin.last N → ρ = 1) ∧
      (σ (Fin.last N) ≠ Fin.last N → ∃ k, k ≠ σ (Fin.last N) ∧ k ≠ Fin.last N ∧
        ρ = (List.formPerm [σ (Fin.last N), Fin.last N, k]) ∧ ρ.IsThreeCycle ∧
        ρ (σ (Fin.last N)) = Fin.last N) ∧
      (ρ * σ) (Fin.last N) = Fin.last N ∧ sign ρ = 1 ∧ sign (ρ * σ) = 1 ∧
      (∃ τ' : Perm (Fin N), (∀ i, (ρ * σ) i.castSucc = (τ' i).castSucc) ∧
        (∀ i : Fin (N + 1), i < Fin.last N → ¬ (ρ * σ) (Fin.last N) < (ρ * σ) i) ∧
        (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ τ' p.2 < τ' p.1).card =
          (Finset.univ.filter fun p : Fin (N + 1) × Fin (N + 1) =>
            p.1 < p.2 ∧ (ρ * σ) p.2 < (ρ * σ) p.1).card ∧
        sign τ' = 1) ∧
      (∃ l : List (Perm (Fin (N + 1))), (∀ c ∈ l, c.IsThreeCycle) ∧ l.prod = ρ * σ) ∧
      σ = ρ⁻¹ * (ρ * σ) ∧ (ρ⁻¹ = 1 ∨ ρ⁻¹.IsThreeCycle)) ∧
    -- line H
    (σ (Fin.last N) ≠ Fin.last N →
      (swap (σ (Fin.last N)) (Fin.last N) * σ) (Fin.last N) = Fin.last N ∧
      sign (swap (σ (Fin.last N)) (Fin.last N) * σ) = -1) := by
  set z := Fin.last N with hz
  set m := σ z with hm
  have hρ : ∃ ρ : Perm (Fin (N + 1)), (m = z → ρ = 1) ∧
      (m ≠ z → ∃ k, k ≠ m ∧ k ≠ z ∧ ρ = (List.formPerm [m, z, k]) ∧ ρ.IsThreeCycle ∧ ρ m = z) ∧
      ρ m = z ∧ (ρ = 1 ∨ ρ.IsThreeCycle) := by
    by_cases h : m = z
    · exact ⟨1, fun _ => rfl, fun h' => absurd h h', h, Or.inl rfl⟩
    · have : ∃ k : Fin (N + 1), k ≠ m ∧ k ≠ z := by
        obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := {m, z}) (t := (Finset.univ : Finset (Fin (N + 1)))) (by
            rw [Finset.card_univ, Fintype.card_fin]
            exact lt_of_le_of_lt Finset.card_le_two (by omega))
        simp at hk
        exact ⟨k, hk.1, hk.2⟩
      obtain ⟨k, hkm, hkz⟩ := this
      have h3 : (List.formPerm [m, z, k] : Perm (Fin (N + 1))).IsThreeCycle := by
        rw [three_eq]
        have := isThreeCycle_swap_mul_swap_same (a := z) (b := m) (c := k)
          (Ne.symm h) hkz.symm hkm.symm
        rwa [swap_comm z m] at this
      have happ : (List.formPerm [m, z, k] : Perm (Fin (N + 1))) m = z := by
        rw [three_eq, Perm.mul_apply, swap_apply_of_ne_of_ne h hkm.symm, swap_apply_left]
      exact ⟨(List.formPerm [m, z, k]), fun h' => absurd h' h, fun _ => ⟨k, hkm, hkz, rfl, h3, happ⟩, happ,
        Or.inr h3⟩
  obtain ⟨ρ, hρ1, hρ2, hρm, hρ3⟩ := hρ
  have hfix : (ρ * σ) z = z := by rw [Perm.mul_apply, ← hm, hρm]
  have hsρ : sign ρ = 1 := by
    rcases hρ3 with h | h
    · rw [h, map_one]
    · exact h.sign
  have hsτ : sign (ρ * σ) = 1 := by rw [map_mul, hsρ, hσ, mul_one]
  set τ := ρ * σ with hτ
  have hmap : ∀ x, x ≠ z ↔ τ x ≠ z := by
    intro x
    constructor
    · intro h h'
      exact h (τ.injective (h'.trans hfix.symm))
    · rintro h rfl
      exact h hfix
  let f : Fin N ≃ {x : Fin (N + 1) // x ≠ z} := finSuccAboveEquiv z
  let τ' : Perm (Fin N) := f.symm.permCongr (τ.subtypePerm fun x => (hmap x).symm)
  have hf : ∀ i, (f i : Fin (N + 1)) = i.castSucc := by
    intro i
    simp [f, hz, finSuccAboveEquiv_apply]
  have hτ' : ∀ i, τ i.castSucc = (τ' i).castSucc := by
    intro i
    rw [← hf, ← hf]
    simp [τ', Equiv.permCongr_apply]
  have hext : extendDomain τ' f = τ := by
    ext x : 1
    by_cases hx : x = z
    · rw [hx, hfix, extendDomain_apply_not_subtype]
      simp
    · have : x = (f (f.symm ⟨x, hx⟩) : Fin (N + 1)) := by simp
      rw [this, extendDomain_apply_image, hf, hf, hτ']
  have hsτ' : sign τ' = 1 := by rw [← sign_extendDomain τ' f, hext, hsτ]
  have hlist : ∃ l : List (Perm (Fin (N + 1))), (∀ c ∈ l, c.IsThreeCycle) ∧ l.prod = τ := by
    obtain ⟨l, hl, hprod⟩ := hyp τ' hsτ'
    refine ⟨l.map (extendDomainHom f), ?_, ?_⟩
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      have := hl d hd
      unfold IsThreeCycle at this ⊢
      rw [extendDomainHom_apply, cycleType_extendDomain, this]
    · rw [← map_list_prod, hprod, extendDomainHom_apply, hext]
  have hinv : ρ⁻¹ = 1 ∨ ρ⁻¹.IsThreeCycle := by
    rcases hρ3 with h | h
    · left; rw [h, inv_one]
    · exact Or.inr h.inv
  have hσeq : σ = ρ⁻¹ * τ := by rw [hτ, inv_mul_cancel_left]
  have hno : ∀ i : Fin (N + 1), i < z → ¬ τ z < τ i := by
    intro i _
    rw [hfix]
    exact not_lt.mpr (Fin.le_last _)
  refine ⟨?_, ⟨ρ, hρ1, hρ2, hfix, hsρ, hsτ, ⟨τ', hτ', hno, ?_, hsτ'⟩, hlist, hσeq, hinv⟩, ?_⟩
  · obtain ⟨l, hl, hprod⟩ := hlist
    rcases hinv with h | h
    · refine ⟨l, hl, ?_⟩
      rw [hprod, hσeq, h, one_mul]
    · refine ⟨ρ⁻¹ :: l, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact h
        · exact hl c hc
      · rw [List.prod_cons, hprod, ← hσeq]
  · refine Finset.card_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [hτ', hτ']
      simpa using hp
    · intro p _ q _ h
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hb : b ≠ z := by
        intro h
        rw [h] at hp
        exact hno a hp.1 hp.2
      have ha : a ≠ z := fun h => by
        rw [h] at hp
        exact absurd hp.1 (not_lt.mpr (Fin.le_last _))
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
      refine ⟨(a', b'), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hτ', hτ'] at hp
      simpa using hp
  · intro h
    refine ⟨?_, ?_⟩
    · rw [Perm.mul_apply, ← hm, swap_apply_left]
    · rw [map_mul, sign_swap h, hσ, mul_one]

/-! ## Exercise 8 -/

/-- x.grp.permutations.alternating-group.08.solution -/
theorem missingStep (n : ℕ) [NeZero n] (hn : 3 ≤ n) (z : Fin n) (hz : z.val = n - 1)
    (one : Fin n) (hone : one.val = 1) (σ : Perm (Fin n)) :
    let H : Subgroup (Perm (Fin n)) :=
      closure {g | ∃ i : Fin n, i ≠ 0 ∧ i ≠ one ∧ g = (List.formPerm [0, one, i])}
    let m := σ z
    (m = z → (1 : Perm (Fin n)) ∈ H ∧ ((1 : Perm (Fin n)) * σ) z = z) ∧
    (m = 0 → (List.formPerm [0, one, z] : Perm (Fin n))⁻¹ = (List.formPerm [0, z, one]) ∧
      (List.formPerm [0, one, z])⁻¹ ∈ H ∧ ((List.formPerm [0, one, z])⁻¹ * σ) z = z) ∧
    (m = one → (List.formPerm [0, one, z]) ∈ H ∧ (List.formPerm [0, one, z] * σ) z = z) ∧
    (m ≠ 0 → m ≠ one → m ≠ z →
      (List.formPerm [0, one, m] : Perm (Fin n)) m = 0 ∧
      (List.formPerm [0, one, z])⁻¹ * (List.formPerm [0, one, m]) ∈ H ∧ ((List.formPerm [0, one, z])⁻¹ * (List.formPerm [0, one, m]) * σ) z = z) ∧
    (∃ ρ ∈ H, (ρ * σ) z = z) ∧
    (m = 0 ∨ m = one → ¬ [0, one, m].Nodup) := by
  intro H m
  have h01 : (0 : Fin n) ≠ one := by
    intro h
    have := congrArg Fin.val h
    rw [hone, Fin.val_zero] at this
    omega
  have hz0 : z ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [hz, Fin.val_zero] at this
    omega
  have hz1 : z ≠ one := by
    intro h
    have := congrArg Fin.val h
    rw [hz, hone] at this
    omega
  have gen : ∀ i : Fin n, i ≠ 0 → i ≠ one → (List.formPerm [0, one, i] : Perm (Fin n)) ∈ H :=
    fun i a b => subset_closure ⟨i, a, b, rfl⟩
  have a2 : ∀ i : Fin n, i ≠ 0 → i ≠ one → (List.formPerm [0, one, i] : Perm (Fin n)) one = i := by
    intro i a b
    rw [three_eq, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne a b]
  have a3 : ∀ i : Fin n, i ≠ 0 → i ≠ one → (List.formPerm [0, one, i] : Perm (Fin n)) i = 0 := by
    intro i a b
    rw [three_eq, Perm.mul_apply, swap_apply_right, swap_apply_right]
  have a1 : ∀ i : Fin n, i ≠ 0 → i ≠ one → (List.formPerm [0, one, i] : Perm (Fin n)) 0 = one := by
    intro i a b
    rw [three_eq, Perm.mul_apply, swap_apply_of_ne_of_ne h01 a.symm, swap_apply_left]
  have inv0 : (List.formPerm [0, one, z] : Perm (Fin n))⁻¹ 0 = z := by
    rw [Perm.inv_eq_iff_eq, a3 z hz0 hz1]
  have c1 : m = z → (1 : Perm (Fin n)) ∈ H ∧ ((1 : Perm (Fin n)) * σ) z = z :=
    fun h => ⟨one_mem _, by rw [one_mul]; exact h⟩
  have c2 : m = 0 → (List.formPerm [0, one, z] : Perm (Fin n))⁻¹ = (List.formPerm [0, z, one]) ∧
      (List.formPerm [0, one, z])⁻¹ ∈ H ∧ ((List.formPerm [0, one, z])⁻¹ * σ) z = z := by
    intro h
    refine ⟨?_, inv_mem (gen z hz0 hz1), by rw [Perm.mul_apply, show σ z = m from rfl, h, inv0]⟩
    rw [inv_eq_iff_mul_eq_one, three_eq 0 one z, three_eq 0 z one, swap_comm z one, mul_assoc,
      ← mul_assoc (swap one z), ]
    have := swap_apply_apply (swap one z) 0 z
    rw [swap_apply_of_ne_of_ne h01 hz0.symm, swap_apply_right, swap_inv] at this
    rw [← this, swap_mul_self]
  have c3 : m = one → (List.formPerm [0, one, z]) ∈ H ∧ (List.formPerm [0, one, z] * σ) z = z :=
    fun h => ⟨gen z hz0 hz1, by rw [Perm.mul_apply, show σ z = m from rfl, h, a2 z hz0 hz1]⟩
  have c4 : m ≠ 0 → m ≠ one → m ≠ z →
      (List.formPerm [0, one, m] : Perm (Fin n)) m = 0 ∧
      (List.formPerm [0, one, z])⁻¹ * (List.formPerm [0, one, m]) ∈ H ∧ ((List.formPerm [0, one, z])⁻¹ * (List.formPerm [0, one, m]) * σ) z = z := by
    intro a b _
    refine ⟨a3 m a b, mul_mem (inv_mem (gen z hz0 hz1)) (gen m a b), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply]
    rw [show σ z = m from rfl, a3 m a b, inv0]
  refine ⟨c1, c2, c3, c4, ?_, ?_⟩
  · by_cases h1 : m = z
    · exact ⟨_, c1 h1⟩
    by_cases h2 : m = 0
    · exact ⟨_, (c2 h2).2⟩
    by_cases h3 : m = one
    · exact ⟨_, c3 h3⟩
    exact ⟨_, (c4 h2 h3 h1).2⟩
  · rintro (h | h) <;> rw [h] <;> simp [h01]

/-! ## Exercise 9 -/

private lemma conj_three {α : Type*} [DecidableEq α] (σ : Perm α) (a b c : α) :
    σ * (List.formPerm [a, b, c]) * σ⁻¹ = (List.formPerm [σ a, σ b, σ c]) := by
  rw [three_eq, three_eq, swap_apply_apply σ a b, swap_apply_apply σ b c]
  group

/-- x.grp.permutations.alternating-group.09.solution -/
theorem theWrongStep :
    -- step 5 cannot be carried out
    (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      (Finset.univ \ {a, b, c} : Finset (Fin 4)).card = 1 ∧
      ¬ ∃ d e : Fin 4, d ≠ e ∧ d ∉ ({a, b, c} : Finset (Fin 4)) ∧ e ∉ ({a, b, c} : Finset (Fin 4))) ∧
    -- steps 2 and 3
    (∀ a b c a' b' c' : Fin 4, [a, b, c].Nodup → [a', b', c'].Nodup →
      (∃ σ : Perm (Fin 4), σ a = a' ∧ σ b = b' ∧ σ c = c') ∧
      ∀ σ : Perm (Fin 4), σ a = a' → σ b = b' → σ c = c' →
        σ * (List.formPerm [a, b, c]) * σ⁻¹ = (List.formPerm [σ a, σ b, σ c]) ∧ σ * (List.formPerm [a, b, c]) * σ⁻¹ = (List.formPerm [a', b', c'])) ∧
    -- step 6, given d and e
    (∀ (n : ℕ) (a b c d e : Fin n) (σ : Perm (Fin n)), d ≠ e → d ≠ a → d ≠ b → d ≠ c → e ≠ a →
      e ≠ b → e ≠ c → sign σ = -1 →
      sign (σ * swap d e) = 1 ∧ Commute (swap d e) (List.formPerm [a, b, c]) ∧
      σ * swap d e * (List.formPerm [a, b, c]) * (σ * swap d e)⁻¹ = σ * (List.formPerm [a, b, c]) * σ⁻¹) ∧
    -- the conclusion is false
    ((c[0, 1, 2] : Perm (Fin 4)).IsThreeCycle ∧ (c[0, 2, 1] : Perm (Fin 4)).IsThreeCycle ∧
      (∀ σ : Perm (Fin 4), σ * c[0, 1, 2] * σ⁻¹ = c[0, 2, 1] →
        (List.formPerm [σ 0, σ 1, σ 2] : Perm (Fin 4)) = c[0, 2, 1] ∧ σ 3 = 3 ∧
        ((σ 0, σ 1, σ 2) = (0, 2, 1) ∨ (σ 0, σ 1, σ 2) = (2, 1, 0) ∨
          (σ 0, σ 1, σ 2) = (1, 0, 2)) ∧
        (σ = swap 1 2 ∨ σ = swap 0 2 ∨ σ = swap 0 1) ∧ sign σ = -1) ∧
      ¬ ∀ x y : Perm (Fin 4), x.IsThreeCycle → y.IsThreeCycle →
        ∃ g ∈ alternatingGroup (Fin 4), g * x * g⁻¹ = y) ∧
    -- for five points or more the two spare points exist and the claim holds
    (∀ n : ℕ, 5 ≤ n → ∀ a b c : Fin n, ∃ d e : Fin n, d ≠ e ∧ d ∉ ({a, b, c} : Finset (Fin n)) ∧
      e ∉ ({a, b, c} : Finset (Fin n))) ∧
    (∀ n : ℕ, 5 ≤ n → ∀ x y : Perm (Fin n), x.IsThreeCycle → y.IsThreeCycle →
      ∃ g ∈ alternatingGroup (Fin n), g * x * g⁻¹ = y) := by
  have h3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → (List.formPerm [a, b, c] : Perm (Fin 4)).IsThreeCycle := by
    intro a b c hab hac hbc
    rw [three_eq]
    have := isThreeCycle_swap_mul_swap_same (a := b) (b := a) (c := c) hab.symm hbc hac
    rwa [swap_comm b a] at this
  have key : ∀ σ : Perm (Fin 4), σ * c[0, 1, 2] * σ⁻¹ = c[0, 2, 1] →
      σ 3 = 3 ∧ ((σ 0, σ 1, σ 2) = (0, 2, 1) ∨ (σ 0, σ 1, σ 2) = (2, 1, 0) ∨
          (σ 0, σ 1, σ 2) = (1, 0, 2)) ∧
        (σ = swap 1 2 ∨ σ = swap 0 2 ∨ σ = swap 0 1) ∧ sign σ = -1 := by
    decide
  have x3 := h3 0 1 2 (by decide) (by decide) (by decide)
  have y3 := h3 0 2 1 (by decide) (by decide) (by decide)
  have spare : ∀ n : ℕ, 5 ≤ n → ∀ a b c : Fin n, ∃ d e : Fin n, d ≠ e ∧
      d ∉ ({a, b, c} : Finset (Fin n)) ∧ e ∉ ({a, b, c} : Finset (Fin n)) := by
    intro n hn a b c
    have h1 : 1 < ({a, b, c} : Finset (Fin n))ᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_three (a := a) (b := b) (c := c)
      omega
    obtain ⟨d, hd, e, he, hde⟩ := Finset.one_lt_card.mp h1
    exact ⟨d, e, hde, Finset.mem_compl.mp hd, Finset.mem_compl.mp he⟩
  refine ⟨by decide, ?_, ?_, ⟨x3, y3, ?_, ?_⟩, spare, ?_⟩
  · intro a b c a' b' c' h h'
    constructor
    · have inj : ∀ p q r : Fin 4, [p, q, r].Nodup → Function.Injective ![p, q, r] := by
        intro p q r hpqr
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hpqr
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
      obtain ⟨σ, hσ⟩ := exists_extending_pair ![a, b, c] ![a', b', c'] (inj _ _ _ h) (inj _ _ _ h')
      exact ⟨σ, hσ 0, hσ 1, hσ 2⟩
    · intro σ ha hb hc
      refine ⟨conj_three σ a b c, ?_⟩
      rw [conj_three, ha, hb, hc]
  · intro n a b c d e σ hde hda hdb hdc hea heb hec hs
    have hcomm : Commute (swap d e) (List.formPerm [a, b, c]) := by
      have h := conj_three (swap d e) a b c
      rw [swap_apply_of_ne_of_ne hda.symm hea.symm, swap_apply_of_ne_of_ne hdb.symm heb.symm,
        swap_apply_of_ne_of_ne hdc.symm hec.symm] at h
      exact mul_inv_eq_iff_eq_mul.mp h
    refine ⟨by rw [map_mul, sign_swap hde, hs]; rfl, hcomm, ?_⟩
    rw [mul_inv_rev, show σ * swap d e * (List.formPerm [a, b, c]) * ((swap d e)⁻¹ * σ⁻¹) =
      σ * (swap d e * (List.formPerm [a, b, c]) * (swap d e)⁻¹) * σ⁻¹ by group, hcomm.eq, mul_inv_cancel_right]
  · intro σ h
    refine ⟨?_, key σ h⟩
    exact (conj_three σ 0 1 2).symm.trans h
  · intro h
    obtain ⟨g, hg, hgx⟩ := h _ _ x3 y3
    rw [mem_alternatingGroup, (key g hgx).2.2.2] at hg
    exact absurd hg (by decide)
  · intro n hn x y hx hy
    have := alternatingGroup.isThreeCycle_isConj (α := Fin n) (by simpa using hn)
      (σ := ⟨x, hx.mem_alternatingGroup⟩) (τ := ⟨y, hy.mem_alternatingGroup⟩) hx hy
    obtain ⟨g, hg⟩ := isConj_iff.mp this
    exact ⟨g.1, g.2, congrArg Subtype.val hg⟩

/-! ## Exercise 10 -/

/-- x.grp.permutations.alternating-group.10.solution -/
theorem doubleTranspositions :
    let P : (n : ℕ) → Set (Perm (Fin n)) := fun n =>
      {g | ∃ a b c d : Fin n, [a, b, c, d].Nodup ∧ g = swap a b * swap c d}
    let V : Set (Perm (Fin 4)) :=
      {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}
    (∀ n : ℕ, n ≤ 3 → P n = ∅ ∧ closure (P n) = ⊥) ∧
    (closure (P 1) = alternatingGroup (Fin 1) ∧ closure (P 2) = alternatingGroup (Fin 2) ∧
      closure (P 3) ≠ alternatingGroup (Fin 3) ∧ Nat.card (alternatingGroup (Fin 3)) = 3) ∧
    ((closure (P 4) : Set (Perm (Fin 4))) = V ∧ V = P 4 ∪ {1} ∧
      (∀ g ∈ P 4, g⁻¹ = g) ∧ (∀ g ∈ P 4, ∀ h ∈ P 4, g ≠ h → g * h ∈ P 4 ∧ g * h ≠ g ∧ g * h ≠ h) ∧
      Nat.card (closure (P 4)) = 4 ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      closure (P 4) ≠ alternatingGroup (Fin 4)) ∧
    ((∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup →
        (List.formPerm [c, d, e] : Perm (Fin 5)) = (swap a b * swap c d) * (swap a b * swap d e)) ∧
      (swap 0 1 * swap 2 3 * (swap 0 1 * swap 3 4) : Perm (Fin 5)) = c[2, 3, 4] ∧
      closure (P 5) = alternatingGroup (Fin 5)) := by
  intro P V
  have empty : ∀ n : ℕ, n ≤ 3 → P n = ∅ ∧ closure (P n) = ⊥ := by
    intro n hn
    have : P n = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro g ⟨a, b, c, d, h, -⟩
      have := h.length_le_card
      simp at this
      omega
    exact ⟨this, by rw [this, closure_empty]⟩
  have c3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hsmall : ∀ n : ℕ, n ≤ 2 → closure (P n) = alternatingGroup (Fin n) := by
    intro n hn
    rw [(empty n (by omega)).2]
    symm
    rw [eq_bot_iff_forall]
    intro x hx
    rw [mem_alternatingGroup] at hx
    revert hx
    interval_cases n <;> revert x <;> decide
  have mem4 : ∀ g : Perm (Fin 4), g ∈ P 4 ↔
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ g = swap a b * swap c d := fun g => Iff.rfl
  have hVP : ∀ g : Perm (Fin 4), g ∈ V ↔ g ∈ P 4 ∨ g = 1 := by
    intro g
    rw [mem4]
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert g
    decide
  have hV : V = P 4 ∪ {1} := by
    ext g
    rw [hVP]
    simp [or_comm]
  have hmul : ∀ g h : Perm (Fin 4), (g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
      g = swap 0 3 * swap 1 2) → (h = 1 ∨ h = swap 0 1 * swap 2 3 ∨ h = swap 0 2 * swap 1 3 ∨
      h = swap 0 3 * swap 1 2) → (g * h = 1 ∨ g * h = swap 0 1 * swap 2 3 ∨
      g * h = swap 0 2 * swap 1 3 ∨ g * h = swap 0 3 * swap 1 2) := by decide
  let K : Subgroup (Perm (Fin 4)) :=
    { carrier := V
      one_mem' := Set.mem_insert _ _
      mul_mem' := fun {g h} hg hh => hmul g h hg hh
      inv_mem' := by
        intro g hg
        have : ∀ g : Perm (Fin 4), (g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨
          g = swap 0 3 * swap 1 2) → (g⁻¹ = 1 ∨ g⁻¹ = swap 0 1 * swap 2 3 ∨
          g⁻¹ = swap 0 2 * swap 1 3 ∨ g⁻¹ = swap 0 3 * swap 1 2) := by decide
        exact this g hg }
  have hcl : closure (P 4) = K := by
    apply le_antisymm
    · rw [closure_le]
      intro g hg
      exact (hVP g).mpr (Or.inl hg)
    · intro g hg
      rcases (hVP g).mp hg with h | h
      · exact subset_closure h
      · rw [h]; exact one_mem _
  have hcard4 : Nat.card (closure (P 4)) = 4 := by
    rw [hcl]
    change Nat.card V = 4
    rw [Nat.card_coe_set_eq]
    have : V = (({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} :
        Finset (Perm (Fin 4))) : Set (Perm (Fin 4))) := by simp [V]
    rw [this, Set.ncard_coe_finset]
    decide
  have c4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have gens : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup →
      (List.formPerm [c, d, e] : Perm (Fin 5)) = (swap a b * swap c d) * (swap a b * swap d e) := by
    intro a b c d e h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨⟨-, hac, had, -⟩, ⟨hbc, hbd, -⟩, -⟩ := h
    have hcomm : swap a b * swap c d = swap c d * swap a b := by
      have := swap_apply_apply (swap a b) c d
      rw [swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc), swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd)]
        at this
      exact (mul_inv_eq_iff_eq_mul.mp this.symm)
    rw [three_eq, hcomm, mul_assoc, swap_mul_self_mul]
  have h5 : closure (P 5) = alternatingGroup (Fin 5) := by
    apply le_antisymm
    · rw [closure_le]
      rintro g ⟨a, b, c, d, h, rfl⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨⟨hab, -⟩, -, hcd, -⟩ := h
      rw [SetLike.mem_coe, mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hcd]
      rfl
    · rw [← closure_three_cycles_eq_alternating, closure_le]
      intro τ hτ
      obtain ⟨x, hx⟩ : τ.supportFinset.Nonempty := by
        rw [← Finset.card_pos, hτ.card_supportFinset]; norm_num
      have hnd := (hτ.nodup_iff_mem_supportFinset).mpr hx
      have heq := (hτ.eq_swap_mul_swap_iff_mem_supportFinset).mpr hx
      have others : ∀ c d e : Fin 5, [c, d, e].Nodup → ∃ a b : Fin 5, [a, b, c, d, e].Nodup := by
        decide
      obtain ⟨a, b, hab⟩ := others _ _ _ hnd
      rw [SetLike.mem_coe, heq, ← three_eq, gens a b _ _ _ hab]
      refine mul_mem (subset_closure ?_) (subset_closure ?_)
      · refine ⟨a, b, x, τ x, ?_, rfl⟩
        exact hab.sublist (by simp)
      · refine ⟨a, b, τ x, τ (τ x), ?_, rfl⟩
        exact hab.sublist (by simp)
  refine ⟨empty, ⟨hsmall 1 (by omega), hsmall 2 le_rfl, ?_, c3⟩,
    ⟨by rw [hcl]; rfl, hV, ?_, ?_, hcard4, c4, ?_⟩, gens, ?_, h5⟩
  · intro h
    rw [(empty 3 le_rfl).2] at h
    rw [← h] at c3
    simp at c3
  · intro g hg
    have : ∀ g : Perm (Fin 4), (∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ g = swap a b * swap c d) →
        g⁻¹ = g := by decide
    exact this g hg
  · intro g hg h hh hne
    have ne1 : ∀ g : Perm (Fin 4), (∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧
        g = swap a b * swap c d) → g ≠ 1 := by decide
    have inv : ∀ g : Perm (Fin 4), (∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧
        g = swap a b * swap c d) → g⁻¹ = g := by decide
    have hmemV : g * h ∈ V := K.mul_mem ((hVP g).mpr (Or.inl hg)) ((hVP h).mpr (Or.inl hh))
    refine ⟨?_, ?_, ?_⟩
    · rcases (hVP _).mp hmemV with m | m
      · exact m
      · exact absurd ((mul_eq_one_iff_inv_eq.mp m).symm.trans (inv g hg)).symm hne
    · intro e
      exact ne1 h hh (mul_left_cancel (e.trans (mul_one g).symm))
    · intro e
      exact ne1 g hg (mul_right_cancel (e.trans (one_mul h).symm))
  · intro h
    rw [h, c4] at hcard4
    omega
  · decide

/-! ## Exercise 11 -/

/-- x.grp.permutations.alternating-group.11.solution -/
theorem cyclesOfOneLength (n m : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    let H : Subgroup (Perm (Fin n)) := closure {g | g.IsCycle ∧ g.supportFinset.card = m}
    (Odd m → H = alternatingGroup (Fin n)) ∧ (Even m → H = ⊤) ∧ H.Normal ∧
    (3 ≤ m → ∃ (s t : Perm (Fin n)) (a b c : Fin n), a.val = 0 ∧ b.val = 1 ∧ c.val = 2 ∧
      s.IsCycle ∧ s.supportFinset.card = m ∧ s a = b ∧ s b = c ∧ t = swap a b ∧
      s * (t * s⁻¹ * t⁻¹) = swap b c * swap a b ∧
      swap b c * swap a b = (List.formPerm [a, c, b]) ∧
      s * (t * s⁻¹ * t⁻¹) ∈ H ∧ (s * (t * s⁻¹ * t⁻¹)).IsThreeCycle ∧
      alternatingGroup (Fin n) ≤ H) := by
  intro H
  have gen : ∀ g : Perm (Fin n), g.IsCycle → g.supportFinset.card = m → g ∈ H :=
    fun g a b => subset_closure ⟨a, b⟩
  have hnormal : H.Normal := by
    refine ⟨fun x hx g => ?_⟩
    have : H ≤ H.comap (MulAut.conj g).toMonoidHom := by
      refine (closure_le _).mpr ?_
      rintro c ⟨hc, hcard⟩
      change g * c * g⁻¹ ∈ H
      refine gen _ hc.conj ?_
      rw [card_supportFinset_conj, hcard]
    exact this hx
  have three : 3 ≤ m → ∃ (s t : Perm (Fin n)) (a b c : Fin n), a.val = 0 ∧ b.val = 1 ∧
      c.val = 2 ∧ s.IsCycle ∧ s.supportFinset.card = m ∧ s a = b ∧ s b = c ∧ t = swap a b ∧
      s * (t * s⁻¹ * t⁻¹) = swap b c * swap a b ∧
      swap b c * swap a b = (List.formPerm [a, c, b]) ∧
      s * (t * s⁻¹ * t⁻¹) ∈ H ∧ (s * (t * s⁻¹ * t⁻¹)).IsThreeCycle ∧
      alternatingGroup (Fin n) ≤ H := by
    intro h3
    set l := (List.finRange n).take m with hl
    have hlen : l.length = m := by simp [hl, hmn]
    have hnd : l.Nodup := (List.nodup_finRange n).sublist (List.take_sublist _ _)
    set s := l.formPerm with hs
    have hsc : s.IsCycle := List.isCycle_formPerm hnd (by omega)
    have hscard : s.supportFinset.card = m := by
      rw [hs, List.supportFinset_formPerm_of_nodup l hnd, List.toFinset_card_of_nodup hnd, hlen]
      intro x h
      have := congrArg List.length h
      rw [hlen] at this
      simp at this
      omega
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
    have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
    have hget : ∀ (i : ℕ) (h : i + 1 < m) (hi : i < n) (hi' : i + 1 < n),
        s ⟨i, hi⟩ = ⟨i + 1, hi'⟩ := by
      intro i h hi hi'
      have := List.formPerm_apply_lt_getElem l hnd i (by omega)
      simpa [hl] using this
    have sa : s a = b := hget 0 (by omega) _ _
    have sb : s b = c := hget 1 (by omega) _ _
    set t := swap a b with ht
    have hcalc : s * (t * s⁻¹ * t⁻¹) = swap b c * swap a b := by
      have := swap_apply_apply s a b
      rw [sa, sb] at this
      rw [this, ht, swap_inv]
      group
    have hmem : s * (t * s⁻¹ * t⁻¹) ∈ H := by
      refine mul_mem (gen _ hsc hscard) (hnormal.conj_mem _ (inv_mem (gen _ hsc hscard)) t)
    have h3c : (s * (t * s⁻¹ * t⁻¹)).IsThreeCycle := by
      rw [hcalc, swap_comm a b]
      exact isThreeCycle_swap_mul_swap_same hbc hab.symm hac.symm
    have hlist : swap b c * swap a b = (List.formPerm [a, c, b]) := by
      rw [swap_comm a b, swap_swap_shared b c a hbc hab.symm hac.symm]
      have : [b, a, c] = [a, c, b].rotate 2 := rfl
      rw [this, List.formPerm_rotate _ (by simp [hab, hab.symm, hbc, hbc.symm, hac, hac.symm])]
    refine ⟨s, t, a, b, c, rfl, rfl, rfl, hsc, hscard, sa, sb, rfl, hcalc, hlist, hmem, h3c, ?_⟩
    rw [← closure_three_cycles_eq_alternating, closure_le]
    intro τ hτ
    have : IsConj (s * (t * s⁻¹ * t⁻¹)) τ := by
      rw [isConj_iff_cycleType_eq, h3c, hτ]
    obtain ⟨g, hg⟩ := isConj_iff.mp this
    rw [SetLike.mem_coe, ← hg]
    exact hnormal.conj_mem _ hmem g
  have two : m = 2 → H = ⊤ := by
    intro h
    rw [eq_top_iff, ← closure_isSwap, closure_le]
    rintro g ⟨x, y, hxy, rfl⟩
    exact gen _ (isCycle_swap hxy) (by rw [h, card_supportFinset_swap hxy])
  have signm : ∀ g : Perm (Fin n), g.IsCycle → g.supportFinset.card = m → sign g = -(-1) ^ m := by
    intro g hg hc
    rw [hg.sign, hc]
  refine ⟨?_, ?_, hnormal, three⟩
  · intro hodd
    have h3 : 3 ≤ m := by
      rcases hodd with ⟨k, hk⟩; omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hA⟩ := three h3
    refine le_antisymm ((closure_le _).mpr ?_) hA
    rintro g ⟨hg, hc⟩
    rw [SetLike.mem_coe, mem_alternatingGroup, signm g hg hc, hodd.neg_one_pow, neg_neg]
  · intro heven
    by_cases h2 : m = 2
    · exact two h2
    have h3 : 3 ≤ m := by omega
    obtain ⟨s, _, _, _, _, _, _, _, hsc, hscard, _, _, _, _, _, _, _, hA⟩ := three h3
    have hsodd : sign s = -1 := by rw [signm s hsc hscard, heven.neg_one_pow]
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hidx : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
    rw [eq_top_iff]
    intro g _
    rcases Int.units_eq_one_or (sign g) with hg | hg
    · exact hA (mem_alternatingGroup.mpr hg)
    · have : g * s⁻¹ ∈ H := hA (mem_alternatingGroup.mpr (by
        rw [map_mul, map_inv, hg, hsodd]; rfl))
      have := mul_mem this (gen s hsc hscard)
      rwa [inv_mul_cancel_right] at this

end Arche.Lessons.Sol.L3.B29
