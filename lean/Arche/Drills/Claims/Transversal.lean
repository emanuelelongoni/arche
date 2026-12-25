import Arche.Drills.Items.Transversal

/-! Certificates for `library/pages/grp.cosets.transversal.mathematics.yaml`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.Transversal

open Arche.Drills.Items.Transversal (IsLeft IsRight IsAdd Coset mem_left mem_right mem_add mem_int
  pair infinite_of_ne_zero)

/-- The claim `four-examples`: `0, …, n − 1` for `nℤ` in `ℤ` with `n > 0`; the `x` with `0 ≤ x < 1`
for `ℤ` in `ℝ`; the positive numbers for `{1, −1}` in the non-zero real numbers; and
`e, (1 4), (2 4), (3 4)` for the permutations in `S₄` that leave 4 alone. -/
theorem four_examples :
    (∀ n : ℤ, 0 < n → IsAdd (AddSubgroup.zmultiples n) {x : ℤ | 0 ≤ x ∧ x < n}) ∧
    IsAdd (Int.castAddHom ℝ).range {x : ℝ | 0 ≤ x ∧ x < 1} ∧
    (∃ H : Subgroup ℝˣ, (H : Set ℝˣ) = {1, -1} ∧ IsLeft H {x : ℝˣ | 0 < (x : ℝ)}) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 4)), (∀ g, g ∈ H ↔ g 3 = 3) ∧
      IsLeft H {1, Equiv.swap 0 3, Equiv.swap 1 3, Equiv.swap 2 3}) := by
  refine ⟨fun n hn a => ?_, fun a => ?_, ⟨pair (-1) (by simp), rfl, fun g => ?_⟩,
    MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4), fun g => Iff.rfl, ?_⟩
  · simp only [mem_int, Set.mem_ofPred_eq]
    refine ⟨a % n, ⟨⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, ?_⟩, ?_⟩
    · exact ⟨-(a / n), by have := Int.emod_add_mul_ediv a n; linarith⟩
    · rintro y ⟨⟨h0, h1⟩, h⟩
      rw [← Int.emod_eq_of_lt h0 h1]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
  · simp only [mem_add, Set.mem_ofPred_eq, AddMonoidHom.mem_range, Int.coe_castAddHom]
    refine ⟨Int.fract a, ⟨⟨Int.fract_nonneg a, Int.fract_lt_one a⟩, -⌊a⌋, ?_⟩, ?_⟩
    · rw [Int.fract]; push_cast; ring
    · rintro y ⟨h, k, hk⟩
      rw [eq_comm, Int.fract_eq_iff]
      exact ⟨h.1, h.2, -k, by push_cast; linarith⟩
  · have m : ∀ t : ℝˣ, t ∈ g • ((pair (-1 : ℝˣ) (by simp) : Subgroup ℝˣ) : Set ℝˣ) ↔
        t = g ∨ t = -g := by
      intro t
      rw [mem_left]
      change g⁻¹ * t = 1 ∨ g⁻¹ * t = -1 ↔ _
      rw [inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul]; simp
    simp only [m, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne g.ne_zero with h | h
    · refine ⟨-g, ⟨by simpa using h, Or.inr rfl⟩, ?_⟩
      rintro y ⟨hy, rfl | rfl⟩
      · exact absurd hy (not_lt.mpr h.le)
      · rfl
    · refine ⟨g, ⟨h, Or.inl rfl⟩, ?_⟩
      rintro y ⟨hy, rfl | rfl⟩
      · rfl
      · rw [Units.val_neg] at hy; linarith
  · simp only [IsLeft, mem_left, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    unfold ExistsUnique
    decide +kernel

/-- The claim `both-halves`: `(t, h) ↦ t` is a bijection from the pairs in `T × H` with `th = g`
to the elements of `T` in `gH`. -/
theorem both_halves {G : Type*} [Group G] (H : Subgroup G) (T : Set G) (g : G) :
    Set.BijOn Prod.fst {p : G × G | p.1 ∈ T ∧ p.2 ∈ H ∧ p.1 * p.2 = g}
      {t | t ∈ T ∧ t ∈ g • (H : Set G)} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, h⟩ ⟨ht, hh, rfl⟩
    exact ⟨ht, by rw [mem_left]; simpa using hh⟩
  · rintro ⟨t, h⟩ ⟨-, -, e⟩ ⟨t', h'⟩ ⟨-, -, e'⟩ (rfl : t = t')
    exact Prod.ext rfl (mul_left_cancel (e.trans e'.symm))
  · rintro t ⟨ht, hm⟩
    rw [mem_left] at hm
    exact ⟨(t, t⁻¹ * g), ⟨ht, by simpa using H.inv_mem hm, by simp⟩, rfl⟩

/-- The claim `mirror`: `T` is a left transversal of `H` exactly when the set of the inverses of its
elements is a right transversal. -/
theorem mirror {G : Type*} [Group G] (H : Subgroup G) (T : Set G) :
    IsLeft H T ↔ IsRight H ((fun t => t⁻¹) '' T) :=
  Arche.Drills.Items.Transversal.mirror H T

/-- The claim `closed`: a finite non-empty subset of a group that is closed under products is a
subgroup; in particular a finite left transversal closed under products. -/
theorem closed {G : Type*} [Group G] (T : Set G) (fin : T.Finite)
    (mul : ∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) :
    (T.Nonempty → ∃ S : Subgroup G, (S : Set G) = T) ∧
    (∀ H : Subgroup G, IsLeft H T → ∃ S : Subgroup G, (S : Set G) = T) := by
  have main : T.Nonempty → ∃ S : Subgroup G, (S : Set G) = T := by
    rintro ⟨a, ha⟩
    have pow : ∀ t ∈ T, ∀ k : ℕ, t ^ (k + 1) ∈ T := by
      intro t ht k
      induction k with
      | zero => simpa using ht
      | succ k ih => rw [pow_succ]; exact mul _ ih _ ht
    have key : ∀ t ∈ T, 1 ∈ T ∧ t⁻¹ ∈ T := by
      intro t ht
      have ninj : ¬ Function.Injective (fun k : ℕ => t ^ (k + 1)) := fun inj =>
        Set.infinite_of_injective_forall_mem inj (pow t ht) fin
      have : ∃ k : ℕ, t ^ (k + 1) = 1 := by
        simp only [Function.Injective, not_forall] at ninj
        obtain ⟨i, j, e, ne⟩ := ninj
        have go : ∀ i j : ℕ, i < j → t ^ (i + 1) = t ^ (j + 1) → ∃ k : ℕ, t ^ (k + 1) = 1 := by
          intro i j lt e
          refine ⟨j - i - 1, mul_left_cancel (a := t ^ (i + 1)) ?_⟩
          rw [← pow_add, mul_one, e]; congr 1; omega
        rcases lt_or_gt_of_ne ne with h | h
        · exact go i j h e
        · exact go j i h e.symm
      obtain ⟨k, hk⟩ := this
      have one : (1 : G) ∈ T := hk ▸ pow t ht k
      refine ⟨one, ?_⟩
      have inv : t⁻¹ = t ^ k := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact hk)
      rw [inv]
      cases k with
      | zero => simpa using one
      | succ k => exact pow t ht k
    let S : Subgroup G :=
      { carrier := T
        mul_mem' := fun hx hy => mul _ hx _ hy
        one_mem' := (key a ha).1
        inv_mem' := fun ht => (key _ ht).2 }
    exact ⟨S, rfl⟩
  exact ⟨main, fun H hT => main ((hT 1).exists.imp fun _ h => h.1)⟩

/-- The claim `digits`: `7 + 5 = 2 + 10`; a subgroup of `ℤ` with a non-zero element is infinite, and
`ℤ` has no subgroup with ten elements. -/
theorem digits :
    (7 + 5 : ℤ) = 2 + 10 ∧ (10 : ℤ) ∈ AddSubgroup.zmultiples (10 : ℤ) ∧
    (∀ S : AddSubgroup ℤ, (∃ n ∈ S, n ≠ 0) → Infinite S) ∧
    ¬ ∃ S : AddSubgroup ℤ, Nat.card S = 10 := by
  have inf : ∀ S : AddSubgroup ℤ, (∃ n ∈ S, n ≠ 0) → Infinite S := fun S ⟨n, hn, h0⟩ =>
    infinite_of_ne_zero S n hn h0
  refine ⟨by norm_num, AddSubgroup.mem_zmultiples _, inf, ?_⟩
  rintro ⟨S, hS⟩
  by_cases h : ∃ n ∈ S, n ≠ 0
  · have := inf S h
    rw [Nat.card_eq_zero_of_infinite] at hS
    omega
  · push Not at h
    have : S = ⊥ := by rw [eq_bot_iff]; exact fun n hn => h n hn
    subst this
    simp at hS

/-- The claim `index-two`: if `[G : H] = 2`, the left transversals of `H` are the right
transversals. The group may be infinite. -/
theorem index_two {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) (T : Set G) :
    IsLeft H T ↔ IsRight H T := by
  have n : H.Normal := Subgroup.normal_of_index_eq_two hH
  simp only [IsLeft, IsRight, mem_left, mem_right, n.mem_comm_iff]

/-- The claim `sections`: if `σ` sends each left coset `C` to an element of `C`, its values form a
left transversal, and each left transversal is the set of values of exactly one such `σ`. -/
theorem sections {G : Type*} [Group G] (H : Subgroup G) :
    (∀ σ : Coset H → G, (∀ C, σ C ∈ C.1) → IsLeft H (Set.range σ)) ∧
    (∀ T : Set G, IsLeft H T → ∃! σ : Coset H → G, (∀ C, σ C ∈ C.1) ∧ Set.range σ = T) :=
  Arche.Drills.Items.Transversal.sections H

/-- The claim `shown-in-the-figure`: `{0, 1, −1}` contains exactly one element of each coset of
`3ℤ`. -/
theorem shown_in_the_figure : IsAdd (AddSubgroup.zmultiples (3 : ℤ)) {0, 1, -1} := by
  have e : ({0, 1, -1} : Set ℤ) = {-1, 0, 1} := by ext x; simp; tauto
  rw [e]; exact Arche.Drills.Items.Transversal.three_residues.1

end Arche.Drills.Claims.Transversal
