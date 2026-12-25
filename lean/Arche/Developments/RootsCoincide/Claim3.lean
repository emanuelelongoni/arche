import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

namespace Arche.Developments.RootsCoincide.Claim3

/-!
Certificate for the claim `m3` of `dev.fld.embeddings.perfect.roots-coincide`, stated in the section
"Are the suspects irreducible?".
-/

/-- The claim `m3`. -/
theorem certificate :
    -- in characteristic `p` the map `x ↦ x^p` is injective, and bijective if the field is finite
    (∀ (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p],
      Function.Injective (fun x : K => x ^ p) ∧
      (Finite K → Function.Bijective fun x : K => x ^ p)) ∧
    -- a field with four elements has an element `x` with `x² = x + 1`
    (∀ (K : Type*) [Field K], Nat.card K = 4 → (∃ x : K, x ^ 2 = x + 1) ∧
      -- for each such `x` the four different elements are `0`, `1`, `x`, `x + 1`
      ∀ x : K, x ^ 2 = x + 1 → [0, 1, x, x + 1].Nodup ∧ (∀ y : K, y ∈ [0, 1, x, x + 1]) ∧
        -- squaring fixes `0` and `1` and exchanges `x` and `x + 1`
        (0 : K) ^ 2 = 0 ∧ (1 : K) ^ 2 = 1 ∧ x ^ 2 = x + 1 ∧ (x + 1) ^ 2 = x) ∧
    -- and there is a field with four elements
    ∃ (K : Type) (_ : Field K), Nat.card K = 4 := by
  refine ⟨fun K _ p hp _ => ?_, fun K _ h4 => ?_,
    ⟨GaloisField 2 2, inferInstance, by rw [GaloisField.card 2 2 two_ne_zero]; norm_num⟩⟩
  · -- if `x^p = y^p`, then `(x - y)^p = 0`
    have inj : Function.Injective fun x : K => x ^ p := by
      intro x y hxy
      have : (x - y) ^ p = 0 := by rw [sub_pow_char, sub_eq_zero]; exact hxy
      exact sub_eq_zero.mp ((pow_eq_zero_iff hp.out.ne_zero).mp this)
    exact ⟨inj, fun _ => ⟨inj, Finite.injective_iff_surjective.mp inj⟩⟩
  · have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite K
    have hc : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card, h4]
    have h2 : (2 : K) = 0 := by
      have h := Nat.cast_card_eq_zero K
      rw [hc] at h
      have h' : (2 : K) * 2 = 0 := by norm_num at h ⊢; exact h
      exact mul_self_eq_zero.mp h'
    have pow (y : K) : y ^ 4 = y := by
      have := FiniteField.pow_card y
      rwa [hc] at this
    refine ⟨?_, fun x hx => ?_⟩
    · -- an element different from `0` and `1`
      classical
      obtain ⟨y, hy⟩ : ∃ y : K, y ∉ ({0, 1} : Finset K) := by
        by_contra! h
        have := Finset.card_le_card (fun y _ => h y : (Finset.univ : Finset K) ⊆ {0, 1})
        rw [Finset.card_univ, hc] at this
        have := this.trans Finset.card_le_two
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      refine ⟨y, ?_⟩
      have h : y * (y - 1) * (y ^ 2 + y + 1) = 0 := by linear_combination pow y
      have h := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hy.1 (sub_ne_zero.mpr hy.2))
      linear_combination h - (y + 1) * h2
    · have h0 : x ≠ 0 := by rintro rfl; simp at hx
      have h1 : x ≠ 1 := by
        rintro rfl
        exact one_ne_zero (α := K) (by linear_combination -hx)
      refine ⟨?_, fun y => ?_, by simp, by simp, hx, by linear_combination hx + (x + 1) * h2⟩
      · have h3 : x + 1 ≠ 0 := fun h => h1 (by linear_combination h - h2)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨zero_ne_one, h0.symm, h3.symm⟩, ⟨h1.symm, by simpa using h0⟩, by simp, by simp⟩
      · have h : y * (y - 1) * ((y - x) * (y - (x + 1))) = 0 := by
          linear_combination pow y + y * (y - 1) * hx -
            y * (y - 1) * ((x + 1) * y - x) * h2
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases mul_eq_zero.mp h with h | h <;> rcases mul_eq_zero.mp h with h | h
        · exact .inl h
        · exact .inr (.inl (sub_eq_zero.mp h))
        · exact .inr (.inr (.inl (sub_eq_zero.mp h)))
        · exact .inr (.inr (.inr (sub_eq_zero.mp h)))

end Arche.Developments.RootsCoincide.Claim3
