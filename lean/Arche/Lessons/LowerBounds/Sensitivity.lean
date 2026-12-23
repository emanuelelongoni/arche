import Arche.Lessons.LowerBounds.SignedCube

/-! Huang's bound for the degree by the sensitivity. -/

namespace Arche.Lessons.LowerBounds.Sensitivity

open Finset Query

variable {n : ℕ}

/-! ### Step 1: a part of the cube with the full degree -/

/-- The sum of the signs over `S ⊆ T ⊆ R` is `0` for `S ≠ R`: add and remove an element of `R`
outside `S`. -/
theorem signs {R S : Finset (Fin n)} (hS : S ⊂ R) :
    ∑ T ∈ R.powerset.filter (S ⊆ ·), (-1 : ℝ) ^ T.card = 0 := by
  obtain ⟨i, hiR, hiS⟩ := Finset.exists_of_ssubset hS
  have hmem : ∀ T : Finset (Fin n), ∀ j, j ∈ symmDiff T {i} ↔ if j = i then i ∉ T else j ∈ T :=
    fun T j => by
      by_cases h : j = i
      · subst h; simp [Finset.mem_symmDiff]
      · simp [Finset.mem_symmDiff, h]
  have hsign : ∀ T : Finset (Fin n), (-1 : ℝ) ^ (symmDiff T {i}).card = -(-1) ^ T.card := by
    intro T
    have h := SignedCube.odd_symmDiff T i
    rcases Nat.even_or_odd T.card with e | o
    · rw [e.neg_one_pow, (h.2 (Nat.not_odd_iff_even.2 e)).neg_one_pow]
    · rw [o.neg_one_pow, (Nat.not_odd_iff_even.1 fun h' => h.1 h' o).neg_one_pow, neg_neg]
  refine Finset.sum_involution (fun T _ => symmDiff T {i}) ?_ ?_ ?_ ?_
  · intro T _; rw [hsign, add_neg_cancel]
  · intro T _ _ h
    have := Finset.ext_iff.1 h i
    rw [hmem] at this; simp at this
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    constructor
    · intro j hj
      rw [hmem] at hj
      by_cases h : j = i
      · exact h ▸ hiR
      · simp only [h, ite_false] at hj; exact hT.1 hj
    · intro j hj
      have h : j ≠ i := fun e => hiS (e ▸ hj)
      rw [hmem]; simp only [h, ite_false]; exact hT.2 hj
  · intro T _; simp

theorem step1 (f : Cube n → Bool) (R : Finset (Fin n)) :
    ∑ T ∈ R.powerset, (-1 : ℝ) ^ T.card * Query.bit (f (point T)) =
      (-1) ^ R.card * coeff f R := by
  -- `g(T)` is the sum of the `c_S` with `S ⊆ T`
  have h1 : ∀ T ∈ R.powerset, (-1 : ℝ) ^ T.card * Query.bit (f (point T)) =
      ∑ S ∈ R.powerset, if S ⊆ T then (-1 : ℝ) ^ T.card * coeff f S else 0 := fun T hT => by
    rw [← coeff_spec, value_point, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter] at hT ⊢
    exact ⟨fun h => ⟨h.trans hT, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ S ∈ R.powerset, (∑ T ∈ R.powerset, if S ⊆ T then (-1 : ℝ) ^ T.card * coeff f S else 0)
      = if S = R then (-1) ^ R.card * coeff f R else 0 := fun S hS => by
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    by_cases h : S = R
    · subst h
      have : S.powerset.filter (S ⊆ ·) = {S} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun h => h.1.antisymm h.2, fun h => by simp [h]⟩
      simp [this]
    · rw [signs (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hS, h⟩), zero_mul,
        ite_eq_right h]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq', ite_eq_left (Finset.mem_powerset_self R)]

/-! ### Step 2: an unbalanced set -/

/-- The subsets `T` of `R` for which `g(T)` is equal to the parity of `|T|`. -/
def H (f : Cube n → Bool) (R : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  R.powerset.filter fun T => f (point T) = decide (Odd T.card)

/-- The other subsets of `R`. -/
def H' (f : Cube n → Bool) (R : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  R.powerset.filter fun T => ¬ f (point T) = decide (Odd T.card)

theorem step2 (f : Cube n → Bool) (R : Finset (Fin n)) (hR : 1 ≤ R.card) (hc : coeff f R ≠ 0) :
    2 ^ (R.card - 1) < (H f R).card ∨ 2 ^ (R.card - 1) < (H' f R).card := by
  have hterm : ∀ T : Finset (Fin n), (-1 : ℝ) ^ T.card * (1 - 2 * Query.bit (f (point T))) =
      if f (point T) = decide (Odd T.card) then 1 else -1 := fun T => by
    rcases Nat.even_or_odd T.card with e | o
    · rw [e.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.2 e)]
      cases f (point T) <;> norm_num [Query.bit]
    · rw [o.neg_one_pow, decide_eq_true o]
      cases f (point T) <;> norm_num [Query.bit]
  have hdiff : ((H f R).card : ℝ) - (H' f R).card =
      ∑ T ∈ R.powerset, (-1 : ℝ) ^ T.card -
        2 * ∑ T ∈ R.powerset, (-1 : ℝ) ^ T.card * Query.bit (f (point T)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : ∀ T ∈ R.powerset, (-1 : ℝ) ^ T.card - 2 * ((-1 : ℝ) ^ T.card * Query.bit (f (point T))) =
        if f (point T) = decide (Odd T.card) then 1 else -1 := fun T _ => by
      rw [← hterm]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_ite]
    simp [H, H', sub_eq_add_neg]
  have h0 : ∑ T ∈ R.powerset, (-1 : ℝ) ^ T.card = 0 := by
    have := signs (R := R) (S := ∅) (Finset.empty_ssubset.2 (Finset.card_pos.1 hR))
    simpa using this
  rw [h0, step1] at hdiff
  have hne : (H f R).card ≠ (H' f R).card := by
    intro h
    rw [h, sub_self, zero_sub, eq_comm, neg_eq_zero] at hdiff
    have : ((-1 : ℝ) ^ R.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_ne_zero two_ne_zero (mul_ne_zero this hc)) hdiff
  have hsum : (H f R).card + (H' f R).card = 2 ^ R.card := by
    rw [← Finset.card_powerset]; exact Finset.card_filter_add_card_filter_not _
  have : 2 ^ R.card = 2 * 2 ^ (R.card - 1) := by rw [← pow_succ']; congr 1; omega
  omega

/-! ### Step 3 -/

/-- The theorem on the cube, for the cube of the subsets of `R`. -/
theorem cube_of_subsets (R : Finset (Fin n)) (hR : 1 ≤ R.card) (K : Finset (Finset (Fin n)))
    (hK : K ⊆ R.powerset) (hc : 2 ^ (R.card - 1) < K.card) :
    ∃ T ∈ K, √(R.card : ℝ) ≤ ((R.filter fun i => symmDiff T {i} ∈ K).card : ℝ) := by
  classical
  let ι : Fin R.card ↪ Fin n := (R.orderEmbOfFin rfl).toEmbedding
  have hι : ∀ j, ι j ∈ R := fun j => R.orderEmbOfFin_mem rfl j
  let σ : Cube R.card → Finset (Fin n) := fun w => (univ.filter fun j => w j = true).map ι
  have hσ : ∀ w j, ι j ∈ σ w ↔ w j = true := fun w j => by simp [σ]
  -- every subset of `R` belongs to an element of the cube
  have hsurj : ∀ T ∈ K, ∃ w, σ w = T := fun T hT => by
    refine ⟨fun j => decide (ι j ∈ T), ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      simpa using hj
    · intro hi
      have hiR := Finset.mem_powerset.1 (hK hT) hi
      obtain ⟨j, rfl⟩ : ∃ j, ι j = i := by
        have : i ∈ Set.range (R.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hiR
        exact this
      rw [hσ]; simpa using hi
  let E : Finset (Cube R.card) := univ.filter fun w => σ w ∈ K
  have hE : K.card ≤ E.card := by
    refine (Finset.card_le_card fun T hT => ?_).trans (Finset.card_image_le (f := σ))
    obtain ⟨w, rfl⟩ := hsurj T hT
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_univ _, hT⟩)
  obtain ⟨u, hu, h⟩ := (SignedCube.certificate R.card hR).1 E (hc.trans_le hE)
  refine ⟨σ u, (Finset.mem_filter.1 hu).2, h.trans (Nat.cast_le.2 ?_)⟩
  have hflip : ∀ j, σ (change u j) = symmDiff (σ u) {ι j} := fun j => by
    simp only [σ]
    rw [SignedCube.ones_change]
    ext i
    by_cases hi : ∃ k, ι k = i
    · obtain ⟨k, rfl⟩ := hi
      simp [Finset.mem_symmDiff]
    · have h1 : ∀ k, ι k ≠ i := fun k e => hi ⟨k, e⟩
      simp [Finset.mem_symmDiff, h1, Ne.symm (h1 j)]
  -- the places at which `u` is changed
  calc (E.filter fun v => SignedCube.Neigh u v).card
      ≤ ((univ.filter fun j => change u j ∈ E).image (change u)).card := by
        refine Finset.card_le_card fun v hv => ?_
        obtain ⟨hvE, hN⟩ := Finset.mem_filter.1 hv
        obtain ⟨j, rfl⟩ := hN.eq_change
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_univ _, hvE⟩)
    _ ≤ (univ.filter fun j => change u j ∈ E).card := Finset.card_image_le
    _ = ((univ.filter fun j => change u j ∈ E).map ι).card := (Finset.card_map _).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun i hi => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        refine Finset.mem_filter.2 ⟨hι j, ?_⟩
        rw [← hflip]
        exact (Finset.mem_filter.1 (Finset.mem_filter.1 hj).2).2

theorem point_change (T : Finset (Fin n)) (i : Fin n) :
    point (symmDiff T {i}) = change (point T) i := by
  funext j
  by_cases h : j = i
  · subst h; simp [point, change, Finset.mem_symmDiff]
  · simp [point, change, Finset.mem_symmDiff, h]

/-- If `K` is `H` or `H'`, then `f` has different values at two neighbours in `K`. -/
theorem step3 (f : Cube n → Bool) (R : Finset (Fin n)) (hR : 1 ≤ R.card)
    (K : Finset (Finset (Fin n))) (hK : K ⊆ R.powerset) (hc : 2 ^ (R.card - 1) < K.card)
    (hdiff : ∀ T i, T ∈ K → symmDiff T {i} ∈ K → f (point (symmDiff T {i})) ≠ f (point T)) :
    √(R.card : ℝ) ≤ s f := by
  obtain ⟨T, hT, h⟩ := cube_of_subsets R hR K hK hc
  refine h.trans (Nat.cast_le.2 (le_trans (Finset.card_le_card fun i hi => ?_) (le_s f (point T))))
  refine Finset.mem_filter.2 ⟨mem_univ i, ?_⟩
  rw [← point_change]
  exact hdiff T i hT (Finset.mem_filter.1 hi).2

/-- `logic.lower-bounds.sensitivity.proof`. `deg f ≤ s(f)²`. -/
theorem certificate (n : ℕ) (_hn : 1 ≤ n) (f : Cube n → Bool) : deg f ≤ s f ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos (deg f) with h0 | hd
  · rw [h0]; exact Nat.zero_le _
  -- a set `R` with `|R| = d` and `c_R ≠ 0`
  have hne : (univ.filter fun S => coeff f S ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : deg f = 0 := by
      unfold deg
      convert Finset.sup_empty (α := ℕ) (f := (Finset.card : Finset (Fin n) → ℕ))
    omega
  obtain ⟨R, hR, hRd⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hRd : deg f = R.card := by rw [← hRd]; unfold deg; congr
  have hc : coeff f R ≠ 0 := (Finset.mem_filter.1 hR).2
  rw [hRd] at hd ⊢
  have key : √(R.card : ℝ) ≤ s f := by
    have hpar : ∀ (T : Finset (Fin n)) i,
        decide (Odd (symmDiff T {i}).card) = !decide (Odd T.card) := fun T i => by
      simp only [SignedCube.odd_symmDiff, decide_not]
    rcases step2 f R hd hc with h | h
    · refine step3 f R hd (H f R) (Finset.filter_subset _ _) h fun T i h1 h2 => ?_
      rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2, hpar]
      cases decide (Odd T.card) <;> decide
    · refine step3 f R hd (H' f R) (Finset.filter_subset _ _) h fun T i h1 h2 => ?_
      have e1 := (Finset.mem_filter.1 h1).2
      have e2 := (Finset.mem_filter.1 h2).2
      rw [hpar] at e2
      revert e1 e2
      cases f (point T) <;> cases f (point (symmDiff T {i})) <;> cases decide (Odd T.card) <;>
        decide
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)] at key
  exact_mod_cast key

end Arche.Lessons.LowerBounds.Sensitivity
