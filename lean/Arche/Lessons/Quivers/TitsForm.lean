import Arche.Lessons.Quivers.Orbits
import Mathlib.Analysis.SpecificLimits.Normed

/-! Finitely many indecomposable representations over a finite field force a positive form. -/

namespace Arche.Lessons.Quivers.TitsForm

open Finset Rep MulAction Orbits

universe u
variable {K : Type u} [Field K] {I A : Type} {Q : Quiv I A}

/-! ### The number of invertible matrices -/

/-- The partial products of `∏ (1 - 2⁻ᵏ)` are larger than `1/4`. -/
lemma prod_half (s : ℕ) : (1 / 4 : ℝ) + (1 / 2) ^ (s + 1) ≤ ∏ k ∈ range s, (1 - (1 / 2) ^ (k + 1)) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · norm_num
    have h1 : (1 / 2 : ℝ) ^ (s + 1) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (s + 1) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have h0 : (0 : ℝ) < (1 / 2) ^ (s + 1) := by positivity
    rw [prod_range_succ, pow_succ _ (s + 1)]
    set t := (1 / 2 : ℝ) ^ (s + 1)
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - t)]

/-- `|GL s| ≥ |K| ^ s² / 4`. -/
lemma card_GL_ge [Finite K] (s : ℕ) : Nat.card K ^ s ^ 2 ≤ 4 * Nat.card (GL (Fin s) K) := by
  classical
  have := Fintype.ofFinite K
  rw [Matrix.card_GL_field, Nat.card_eq_fintype_card]
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 : ((∏ i : Fin s, (q ^ s - q ^ (i : ℕ)) : ℕ) : ℝ) =
      q ^ s ^ 2 * ∏ k ∈ range s, (1 - (1 / q : ℝ) ^ (k + 1)) := by
    rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => ((q ^ s - q ^ i : ℕ) : ℝ)) s, sq,
      pow_mul, ← prod_range_reflect]
    have hc : ((q : ℝ) ^ s) ^ s = ∏ _k ∈ range s, (q : ℝ) ^ s := by rw [prod_const, card_range]
    rw [hc, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega)), mul_sub, mul_one]
    push_cast
    congr 1
    have : (q : ℝ) ^ s = q ^ (s - 1 - k) * q ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    rw [this, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have h2 : ∏ k ∈ range s, (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤
      ∏ k ∈ range s, (1 - (1 / q : ℝ) ^ (k + 1)) := by
    refine prod_le_prod₀ (fun k _ => ?_) fun k _ => ?_
    · exact sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    · refine sub_le_sub_left (pow_le_pow_left₀ (by positivity) ?_ _) _
      exact one_div_le_one_div_of_le (by norm_num) hq'
  have h3 := prod_half s
  have h4 : (0 : ℝ) < (1 / 2) ^ (s + 1) := by positivity
  have h5 : ((q ^ s ^ 2 : ℕ) : ℝ) ≤ ((4 * ∏ i : Fin s, (q ^ s - q ^ (i : ℕ)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, h1]
    push_cast
    have : (0 : ℝ) < q ^ s ^ 2 := by positivity
    nlinarith
  exact_mod_cast h5

/-! ### Step 3: many classes -/

section Count
variable [Fintype I] [Fintype A] [Finite K] {d : I → ℕ}

omit [Fintype I] [Finite K] in
lemma card_mats : Nat.card (Mats K Q d) = Nat.card K ^ ∑ a, d (Q.src a) * d (Q.tgt a) := by
  rw [Nat.card_pi, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun a _ => ?_
  rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap]
  simp

omit [Fintype A] in
lemma card_Gd_le : Nat.card (Gd K d) ≤ Nat.card K ^ ∑ i, d i ^ 2 := by
  rw [Nat.card_pi, ← prod_pow_eq_pow_sum]
  refine prod_le_prod fun i _ => ?_
  have : Nat.card ((Fin (d i) → K) →ₗ[K] (Fin (d i) → K)) = Nat.card K ^ d i ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap]
    simp [sq]
  rw [← this]
  have : Finite ((Fin (d i) → K) →ₗ[K] (Fin (d i) → K)) := Module.finite_of_finite K
  exact Nat.card_le_card_of_injective _ LinearEquiv.toLinearMap_injective

omit [Fintype I] in
/-- If all stabilizers have at least `g` elements, the orbits have at most `|G| / g` elements. -/
lemma card_mats_le [Finite I] {g : ℕ} (h : ∀ M : Mats K Q d, g ≤ Nat.card (stabilizer (Gd K d) M)) :
    Nat.card (Mats K Q d) * g ≤
      Nat.card (orbitRel.Quotient (Gd K d) (Mats K Q d)) * Nat.card (Gd K d) := by
  classical
  have : Finite (Mats K Q d) := Module.finite_of_finite K
  have := Fintype.ofFinite (orbitRel.Quotient (Gd K d) (Mats K Q d))
  rw [Nat.card_congr (selfEquivSigmaOrbits (Gd K d) (Mats K Q d)), Nat.card_sigma, sum_mul,
    Nat.card_eq_fintype_card (α := orbitRel.Quotient _ _), ← smul_eq_mul (Fintype.card _),
    ← card_univ, ← sum_const]
  refine sum_le_sum fun c _ => ?_
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizer (Gd K d) c.out),
    ← Nat.card_congr (orbitEquivQuotientStabilizer (Gd K d) c.out)]
  exact Nat.mul_le_mul_left _ (h _)

variable {N : ℕ} {W : Fin N → Rep K Q}

/-- `ring.quivers.tits-form.proof`, step 3. Here `D` bounds the total dimensions of the
indecomposable representations. With `c = |d| / (D N)` the number `s` is at least `c m`, and there
are at least `|K| ^ s² / 4` classes with the dimension vector `m d`. -/
theorem many_classes (hW : ∀ V : Rep K Q, V.Indec → ∃ k, V.Iso (W k)) {D : ℕ} (hD : 0 < D)
    (hWD : ∀ k, total (W k) ≤ D) (hN : 0 < N)
    (hq : ∑ i, d i ^ 2 ≤ ∑ a, d (Q.src a) * d (Q.tgt a)) (m : ℕ) :
    ∃ s : ℕ, m * ∑ i, d i ≤ s * (D * N) ∧ Nat.card K ^ s ^ 2 ≤
      4 * Nat.card (orbitRel.Quotient (Gd K fun i => m * d i) (Mats K Q fun i => m * d i)) := by
  classical
  -- the least `s` with `s ≥ m |d| / (D N)`
  have hex : ∃ s : ℕ, m * ∑ i, d i ≤ s * (D * N) :=
    ⟨m * ∑ i, d i, Nat.le_mul_of_pos_right _ (Nat.mul_pos hD hN)⟩
  obtain ⟨s, hs, hmin⟩ : ∃ s : ℕ, m * ∑ i, d i ≤ s * (D * N) ∧
      ∀ t < s, ¬ m * ∑ i, d i ≤ t * (D * N) := ⟨Nat.find hex, Nat.find_spec hex,
        fun t ht => Nat.find_min hex ht⟩
  refine ⟨s, hs, ?_⟩
  have hstab (M : Mats K Q fun i => m * d i) :
      Nat.card (GL (Fin s) K) ≤ Nat.card (stabilizer (Gd K fun i => m * d i) M) := by
    obtain ⟨r, σ, hσ, h⟩ := exists_kinds hW (ofMats M)
    -- there are at least `m |d| / D` summands
    have hr : m * ∑ i, d i ≤ r * D := by
      rw [mul_sum, ← total_ofMats M, total_iso h, total_dsum]
      simpa using sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin r))) => hWD (σ k)
    -- so some indecomposable one occurs at least `s` times
    obtain ⟨j, hj⟩ : ∃ j, s ≤ (univ.filter fun k => σ k = j).card := by
      by_contra hc
      push Not at hc
      have h1 : r = ∑ j, (univ.filter fun k => σ k = j).card := by
        simpa using card_eq_sum_card_fiberwise (f := σ) (s := univ) (t := univ) (by simp)
      have h2 : r ≤ N * (s - 1) := by
        rw [h1]
        simpa using sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin N))) =>
          Nat.le_sub_one_of_lt (hc j)
      have h3 := hc ⟨0, hN⟩
      refine hmin (s - 1) (by omega) (hr.trans ((Nat.mul_le_mul_right D h2).trans (le_of_eq ?_)))
      ring
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have : Nat.card (GL (Fin 0) K) = 1 := by simp
      rw [this]; exact Nat.card_pos
    obtain ⟨X, hX⟩ := exists_power h hj
    obtain ⟨k, hk⟩ := card_pos.1 (hs0.trans_le hj)
    exact card_GL_le ((mem_filter.1 hk).2 ▸ (hσ k).1) hX
  -- compare the numbers
  have h1 := card_mats_le hstab
  have h2 := card_Gd_le (K := K) (d := fun i => m * d i)
  have h3 := card_GL_ge (K := K) s
  rw [card_mats] at h1
  set C := Nat.card (orbitRel.Quotient (Gd K fun i => m * d i) (Mats K Q fun i => m * d i))
  set e := ∑ a, m * d (Q.src a) * (m * d (Q.tgt a))
  have he : ∑ i, (m * d i) ^ 2 ≤ e := by
    have := Nat.mul_le_mul_left (m ^ 2) hq
    rw [mul_sum, mul_sum] at this
    refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  have hK : 0 < Nat.card K := Nat.card_pos
  have h4 := h2.trans (Nat.pow_le_pow_right hK he)
  refine le_of_mul_le_mul_left ?_ (show 0 < Nat.card K ^ e by positivity)
  calc Nat.card K ^ e * Nat.card K ^ s ^ 2
      ≤ Nat.card K ^ e * (4 * Nat.card (GL (Fin s) K)) := Nat.mul_le_mul_left _ h3
    _ = 4 * (Nat.card K ^ e * Nat.card (GL (Fin s) K)) := by ring
    _ ≤ 4 * (C * Nat.card K ^ e) :=
      Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h4))
    _ = Nat.card K ^ e * (4 * C) := by ring

/-! ### Step 4: the contradiction -/

/-- An exponential function is larger than a polynomial. -/
lemma exists_large (c N : ℕ) : ∃ t : ℕ, 0 < t ∧ 4 * (c * t + 1) ^ N < 2 ^ t ^ 2 := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt N (one_lt_two (α := ℝ))
  have hpos : (0 : ℝ) < 1 / (4 * (c + 1) ^ N) := by positivity
  obtain ⟨t, ht, ht0⟩ := ((h.eventually_lt_const hpos).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨t, ht0, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at ht
  have h1 : t ^ N * (4 * (c + 1) ^ N) < 2 ^ t := by exact_mod_cast ht
  calc 4 * (c * t + 1) ^ N ≤ 4 * ((c + 1) * t) ^ N := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
        nlinarith
    _ = t ^ N * (4 * (c + 1) ^ N) := by rw [mul_pow]; ring
    _ < 2 ^ t := h1
    _ ≤ 2 ^ t ^ 2 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- Certifies `ring.quivers.tits-form.proof`: the form does not depend on the directions of the
arrows, and if every indecomposable representation of `Q` over the finite field `K` is isomorphic to
one of the finitely many `W k`, then `q(d) > 0` for all integer vectors `d ≠ 0`. -/
theorem tits_form :
    (∀ Q' : Quiv I A, (∀ a, (Q'.src a = Q.src a ∧ Q'.tgt a = Q.tgt a) ∨
      (Q'.src a = Q.tgt a ∧ Q'.tgt a = Q.src a)) → ∀ d : I → ℤ, form Q' d = form Q d) ∧
    ((∃ (N : ℕ) (W : Fin N → Rep K Q), ∀ V : Rep K Q, V.Indec → ∃ k, V.Iso (W k)) →
      ∀ d : I → ℤ, d ≠ 0 → 0 < form Q d) := by
  refine ⟨fun Q' h d => form_turn h d, ?_⟩
  rintro ⟨N, W, hW⟩ d hd
  by_contra hq
  -- step 1: pass to the absolute values
  let d' : I → ℕ := fun i => (d i).natAbs
  have hq' : ∑ i, d' i ^ 2 ≤ ∑ a, d' (Q.src a) * d' (Q.tgt a) := by
    have h1 := (form_abs_le Q d).trans (not_lt.1 hq)
    unfold form at h1
    have h2 := sub_nonpos.1 h1
    simp only [Int.abs_eq_natAbs] at h2
    exact_mod_cast h2
  have hd' : 0 < ∑ i, d' i := by
    by_contra h0
    refine hd (funext fun i => Int.natAbs_eq_zero.1 ?_)
    have := single_le_sum (f := d') (fun _ _ => Nat.zero_le _) (mem_univ i)
    change d' i = 0
    omega
  -- there is an indecomposable representation
  have hN : 0 < N := by
    obtain ⟨r, σ, -, h⟩ := exists_kinds hW (ofMats (0 : Mats K Q d'))
    by_contra h0
    obtain rfl : N = 0 := by omega
    have : IsEmpty (Fin r) := ⟨fun k => (σ k).elim0⟩
    have h1 := (total_ofMats (0 : Mats K Q d')).symm.trans ((total_iso h).trans (total_dsum _))
    exact hd'.ne' (h1.trans (Fintype.sum_empty _))
  let D := ∑ k, total (W k) + 1
  have hWD k : total (W k) ≤ D :=
    (single_le_sum (f := fun k => total (W k)) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans
      (Nat.le_succ _)
  -- the two bounds for `m = D N t` with a large `t`
  obtain ⟨t, ht0, ht⟩ := exists_large (D * N * ∑ i, d' i) N
  obtain ⟨s, hs, h3⟩ := many_classes hW (Nat.succ_pos _ : 0 < D) hWD hN hq' (D * N * t)
  have h2 := few_classes (d := fun i => D * N * t * d' i) hW
  have hts : t ≤ s := by
    have : t * (D * N) ≤ s * (D * N) := by
      refine le_trans ?_ hs
      rw [mul_comm t]
      exact Nat.le_mul_of_pos_right _ hd'
    exact Nat.le_of_mul_le_mul_right this (Nat.mul_pos (Nat.succ_pos _) hN)
  have hK : 2 ≤ Nat.card K := Finite.one_lt_card
  rw [← mul_sum] at h2
  have : 2 ^ t ^ 2 ≤ 4 * (D * N * (∑ i, d' i) * t + 1) ^ N := calc
    2 ^ t ^ 2 ≤ Nat.card K ^ t ^ 2 := Nat.pow_le_pow_left hK _
    _ ≤ Nat.card K ^ s ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hts 2)
    _ ≤ _ := h3
    _ ≤ 4 * (D * N * t * (∑ i, d' i) + 1) ^ N := Nat.mul_le_mul_left _ h2
    _ = _ := by ring_nf
  omega

end Count

end Arche.Lessons.Quivers.TitsForm
