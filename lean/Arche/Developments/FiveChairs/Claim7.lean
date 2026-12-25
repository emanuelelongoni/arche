import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option autoImplicit false

namespace Arche.Developments.FiveChairs.Claim7

/-!
Certificate for the claim `m7` of `dev.grp.permutations.transposition-graph.five-chairs`, stated in
the problem "Rounds of neighbours".

The places are written `0, ..., n - 1`, the elements of `Fin n`, in place of `1, ..., n`.
-/

open Equiv

/-- The cycle `(i i+1 i+2)` of three places side by side: it sends `i` to `i + 1`, `i + 1` to
`i + 2` and `i + 2` to `i`. -/
def round {n : ℕ} (i : ℕ) (h : i + 2 < n) : Perm (Fin n) :=
  [⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, h⟩].formPerm

/-- The set of all these cycles. -/
def rounds (n : ℕ) : Set (Perm (Fin n)) := {σ | ∃ (i : ℕ) (h : i + 2 < n), σ = round i h}

/-- The round written as a product of two exchanges. -/
theorem round_eq {n i : ℕ} (h : i + 2 < n) : round i h =
    swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * swap ⟨i + 1, by omega⟩ ⟨i + 2, h⟩ := by
  simp [round, List.formPerm_cons_cons]

/-- The image of each place, by its number. -/
theorem round_val {n i : ℕ} (h : i + 2 < n) (x : Fin n) : (round i h x : ℕ) =
    if (x : ℕ) = i then i + 1 else if (x : ℕ) = i + 1 then i + 2 else
      if (x : ℕ) = i + 2 then i else x := by
  rw [round_eq, Perm.mul_apply, swap_apply_def, swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> simp_all

/-- Each round is even. -/
theorem sign_round {n i : ℕ} (h : i + 2 < n) : Perm.sign (round i h) = 1 := by
  rw [round_eq, Perm.sign_mul, Perm.sign_swap (by simp), Perm.sign_swap (by simp)]
  decide

/-- Rounds carry the person on a place `k ≤ m` to the place `m ≥ 2`, and leave everybody behind the
place `m` alone. -/
theorem exists_carry {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) (d : ℕ) :
    ∀ k : Fin n, (k : ℕ) + d = m → ∃ g ∈ Subgroup.closure (rounds n),
      (g k : ℕ) = m ∧ ∀ x : Fin n, m < x → g x = x := by
  induction d with
  | zero => exact fun k hk => ⟨1, one_mem _, hk, fun _ _ => rfl⟩
  | succ d ih =>
    intro k hk
    -- one round carries the person from `k` to `k + 1`
    obtain ⟨i, hi, him, hik⟩ : ∃ i, ∃ _ : i + 2 < n, i + 2 ≤ m ∧
        ((k : ℕ) = i ∨ (k : ℕ) = i + 1) := by
      by_cases h : (k : ℕ) + 2 ≤ m
      · exact ⟨k, by omega, h, .inl rfl⟩
      · exact ⟨k - 1, by omega, by omega, .inr (by omega)⟩
    have h1 : (round i hi k : ℕ) = k + 1 := by
      rw [round_val]
      split_ifs <;> omega
    obtain ⟨g, hg, hgk, hgx⟩ := ih (round i hi k) (by omega)
    refine ⟨g * round i hi, mul_mem hg (Subgroup.subset_closure ⟨i, hi, rfl⟩), hgk, fun x hx => ?_⟩
    have h2 : round i hi x = x := by
      apply Fin.ext
      rw [round_val]
      split_ifs <;> omega
    rw [Perm.mul_apply, h2, hgx x hx]

/-- An even permutation that leaves all places from `m` on alone is a product of rounds. -/
theorem mem_of_fixes {n : ℕ} (m : ℕ) (hmn : m ≤ n) :
    ∀ σ : Perm (Fin n), Perm.sign σ = 1 → (∀ x : Fin n, m ≤ x → σ x = x) →
      σ ∈ Subgroup.closure (rounds n) := by
  induction m with
  | zero =>
    intro σ _ h
    rw [show σ = 1 from Equiv.ext fun x => h x (Nat.zero_le _)]
    exact one_mem _
  | succ m ih =>
    intro σ hs h
    by_cases hm : 2 ≤ m
    · -- bring the right person to the place `m`
      have hle : (σ ⟨m, hmn⟩ : ℕ) ≤ m := by
        by_contra! hlt
        have := congrArg Fin.val (σ.injective (h _ hlt))
        simp only at this
        omega
      obtain ⟨g, hg, hgm, hgx⟩ := exists_carry hm hmn (m - σ ⟨m, hmn⟩) (σ ⟨m, hmn⟩) (by omega)
      have hgs : Perm.sign g = 1 := by
        have : Subgroup.closure (rounds n) ≤ alternatingGroup (Fin n) := by
          rw [Subgroup.closure_le]
          rintro _ ⟨i, hi, rfl⟩
          exact Perm.mem_alternatingGroup.2 (sign_round hi)
        exact Perm.mem_alternatingGroup.1 (this hg)
      have h1 : g * σ ∈ Subgroup.closure (rounds n) := by
        refine ih (by omega) _ (by rw [Perm.sign_mul, hgs, hs, one_mul]) fun x hx => ?_
        rw [Perm.mul_apply]
        rcases Nat.eq_or_lt_of_le hx with hx | hx
        · obtain rfl : x = ⟨m, hmn⟩ := Fin.ext hx.symm
          exact Fin.ext hgm
        · rw [h x hx, hgx x hx]
      simpa using mul_mem (inv_mem hg) h1
    · -- at most the first two places are left, and an exchange is odd
      have h1 : σ = 1 := by
        by_contra hne
        obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
          by_contra! hall
          exact hne (Equiv.ext hall)
        have hsmall : ∀ y, σ y ≠ y → (y : ℕ) < 2 := fun y hy => by
          by_contra! hy2
          exact hy (h y (by omega))
        have hx' : σ (σ x) ≠ σ x := σ.injective.ne hx
        have hswap : σ = swap x (σ x) := by
          have a1 := hsmall x hx
          have a2 := hsmall _ hx'
          have a3 : (σ x : ℕ) ≠ x := fun e => hx (Fin.ext e)
          ext1 y
          by_cases y1 : y = x
          · rw [y1, swap_apply_left]
          by_cases y2 : y = σ x
          · rw [y2, swap_apply_right]
            by_contra h3
            have a4 := hsmall (σ (σ x)) (σ.injective.ne hx')
            have a5 : (σ (σ x) : ℕ) ≠ x := fun e => h3 (Fin.ext e)
            have a6 : (σ (σ x) : ℕ) ≠ σ x := fun e => hx' (Fin.ext e)
            omega
          · rw [swap_apply_of_ne_of_ne y1 y2]
            by_contra h3
            have a4 := hsmall y h3
            have a5 : (y : ℕ) ≠ x := fun e => y1 (Fin.ext e)
            have a6 : (y : ℕ) ≠ σ x := fun e => y2 (Fin.ext e)
            omega
        rw [hswap, Perm.sign_swap hx.symm] at hs
        exact absurd hs (by decide)
      rw [h1]
      exact one_mem _

/-- The claim `m7`. -/
theorem certificate (n : ℕ) (_ : 3 ≤ n) :
    -- the generators are the cycles `(i i+1 i+2)`
    (∀ (i : ℕ) (h : i + 2 < n), round i h ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ ∧
      round i h ⟨i + 1, by omega⟩ = ⟨i + 2, h⟩ ∧ round i h ⟨i + 2, h⟩ = ⟨i, by omega⟩ ∧
      ∀ x : Fin n, (x : ℕ) ≠ i → (x : ℕ) ≠ i + 1 → (x : ℕ) ≠ i + 2 → round i h x = x) ∧
    -- what they generate are exactly the even permutations
    ∀ σ : Perm (Fin n), σ ∈ Subgroup.closure (rounds n) ↔ Perm.sign σ = 1 := by
  refine ⟨fun i h => ⟨?_, ?_, ?_, fun x h1 h2 h3 => ?_⟩, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact Fin.ext (by rw [round_val]; simp)
  · exact Fin.ext (by rw [round_val]; simp)
  · exact Fin.ext (by rw [round_val]; simp)
  · exact Fin.ext (by rw [round_val]; simp [h1, h2, h3])
  · have : Subgroup.closure (rounds n) ≤ alternatingGroup (Fin n) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Perm.mem_alternatingGroup.2 (sign_round hi)
    exact Perm.mem_alternatingGroup.1 (this hσ)
  · exact mem_of_fixes n le_rfl σ hσ fun x hx => absurd x.2 (by omega)

end Arche.Developments.FiveChairs.Claim7
