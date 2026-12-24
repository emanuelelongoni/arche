import Arche.Lessons.LowerBounds.WideCircuit
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.ZMod

/-! Razborov's approximation of wide circuits by polynomials over the field with three elements. -/

namespace Arche.Lessons.LowerBounds.Approximation

open Finset MvPolynomial WideCircuit

variable {n m : ℕ}

/-- A bit as an element of a ring. -/
def bit {R : Type*} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- The value of a polynomial over `F` at an input. -/
noncomputable def at_ (x : Cube n) : MvPolynomial (Fin n) (ZMod 3) →+* ZMod 3 :=
  MvPolynomial.eval fun i => bit (x i)

/-! ### Step 1: one disjunction -/

/-- The polynomial `Q = 1 - ∏ (1 - (∑_{j ∈ T_i} P_j)²)`. -/
noncomputable def Q {t : ℕ} (P : Fin m → MvPolynomial (Fin n) (ZMod 3))
    (T : Fin t → Finset (Fin m)) : MvPolynomial (Fin n) (ZMod 3) :=
  1 - ∏ i, (1 - (∑ j ∈ T i, P j) ^ 2)

theorem degree_Q {t D : ℕ} (P : Fin m → MvPolynomial (Fin n) (ZMod 3))
    (T : Fin t → Finset (Fin m)) (h : ∀ i, ∀ j ∈ T i, (P j).totalDegree ≤ D) :
    (Q P T).totalDegree ≤ 2 * t * D := by
  have h1 : ∀ i, (1 - (∑ j ∈ T i, P j) ^ 2).totalDegree ≤ 2 * D := fun i => by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul le_rfl ?_)
    exact totalDegree_finsetSum_le (h i)
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

/-- Pair each subset `T` that does not contain `l` with `T ∪ {l}`: at most half of the subsets
have the sum `0`. -/
theorem half (U : Finset (Fin m)) (a : Fin m → ZMod 3) (l : Fin m) (hl : l ∈ U) (ha : a l = 1) :
    2 * (U.powerset.filter fun T => ∑ j ∈ T, a j = 0).card ≤ 2 ^ U.card := by
  classical
  let σ : Finset (Fin m) → Finset (Fin m) := fun T => if l ∈ T then T.erase l else insert l T
  have hσ : ∀ T, σ (σ T) = T := fun T => by
    by_cases h : l ∈ T <;> simp [σ, h]
  have hsum : ∀ T, ∑ j ∈ T, a j = 0 → ∑ j ∈ σ T, a j ≠ 0 := fun T h0 => by
    by_cases h : l ∈ T
    · have := Finset.add_sum_erase T a h
      simp only [σ, h, ite_true]
      intro h2; rw [h2, ha, h0] at this; revert this; decide
    · simp only [σ, h, ite_false]
      rw [Finset.sum_insert h, ha, h0]; decide
  have hle : (U.powerset.filter fun T => ∑ j ∈ T, a j = 0).card ≤
      (U.powerset.filter fun T => ¬ ∑ j ∈ T, a j = 0).card := by
    refine Finset.card_le_card_of_injOn σ (fun T hT => ?_) (fun S _ T _ h => ?_)
    · simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hT ⊢
      refine ⟨?_, hsum T hT.2⟩
      by_cases h : l ∈ T
      · simp only [σ, h, ite_true]; exact (Finset.erase_subset _ _).trans hT.1
      · simp only [σ, h, ite_false]; exact Finset.insert_subset hl hT.1
    · rw [← hσ S, ← hσ T, h]
  have := Finset.card_filter_add_card_filter_not (s := U.powerset) (fun T => ∑ j ∈ T, a j = 0)
  rw [Finset.card_powerset] at this
  omega

/-- The value of `Q` at `x` is wrong for at most `2^{-t}` of the choices of `T_1, …, T_t`. -/
theorem few_choices (t : ℕ) (U : Finset (Fin m)) (P : Fin m → MvPolynomial (Fin n) (ZMod 3))
    (x : Cube n) (v : Fin m → Bool) (hv : ∀ j ∈ U, at_ x (P j) = bit (v j)) :
    ((Fintype.piFinset fun _ : Fin t => U.powerset).filter fun T =>
        at_ x (Q P T) ≠ bit (decide (∃ j ∈ U, v j = true))).card * 2 ^ t ≤
      (Fintype.piFinset fun _ : Fin t => U.powerset).card := by
  classical
  have hval : ∀ T : Fin t → Finset (Fin m),
      at_ x (Q P T) = 1 - ∏ i, (1 - (∑ j ∈ T i, at_ x (P j)) ^ 2) := fun T => by
    simp [Q, map_sub, map_prod, map_sum, map_pow]
  by_cases h : ∃ l ∈ U, v l = true
  · obtain ⟨l, hl, hvl⟩ := h
    have ha : at_ x (P l) = 1 := by rw [hv l hl, hvl]; rfl
    have hd : decide (∃ j ∈ U, v j = true) = true := by simpa using ⟨l, hl, hvl⟩
    have hsub : ((Fintype.piFinset fun _ : Fin t => U.powerset).filter fun T =>
        at_ x (Q P T) ≠ bit (decide (∃ j ∈ U, v j = true))) ⊆
        Fintype.piFinset fun _ : Fin t =>
          U.powerset.filter fun T => ∑ j ∈ T, at_ x (P j) = 0 := by
      intro T hT
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hT
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      refine ⟨hT.1 i, ?_⟩
      by_contra h0
      apply hT.2
      rw [hval, hd, Finset.prod_eq_zero (Finset.mem_univ i)]
      · simp [bit]
      · have : ∀ z : ZMod 3, z ≠ 0 → 1 - z ^ 2 = 0 := by decide
        exact this _ h0
    refine (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans ?_
    rw [Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [prod_const, card_univ, Fintype.card_fin, card_powerset]
    rw [← mul_pow, mul_comm]
    exact Nat.pow_le_pow_left (half U _ l hl ha) t
  · have hd : decide (∃ j ∈ U, v j = true) = false := by simpa using h
    have : ((Fintype.piFinset fun _ : Fin t => U.powerset).filter fun T =>
        at_ x (Q P T) ≠ bit (decide (∃ j ∈ U, v j = true))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT
      rw [Fintype.mem_piFinset] at hT
      rw [not_not, hval, hd]
      have : ∀ i, ∑ j ∈ T i, at_ x (P j) = 0 := fun i => Finset.sum_eq_zero fun j hj => by
        have hj' := Finset.mem_powerset.1 (hT i) hj
        rw [hv j hj']
        have : v j ≠ true := fun h' => h ⟨j, hj', h'⟩
        simp [bit, this]
      simp [this, bit]
    rw [this]; simp

/-- Some choice of the sets is wrong at no more inputs than the average. -/
theorem one_disjunction (t : ℕ) (U : Finset (Fin m)) (P : Fin m → MvPolynomial (Fin n) (ZMod 3))
    (D : ℕ) (hD : ∀ j ∈ U, (P j).totalDegree ≤ D) (v : Cube n → Fin m → Bool)
    (E : Finset (Cube n)) (hE : ∀ x ∈ E, ∀ j ∈ U, at_ x (P j) = bit (v x j)) :
    ∃ R : MvPolynomial (Fin n) (ZMod 3), R.totalDegree ≤ 2 * t * D ∧
      (E.filter fun x => at_ x R ≠ bit (decide (∃ j ∈ U, v x j = true))).card * 2 ^ t
        ≤ 2 ^ n := by
  classical
  let Ω := Fintype.piFinset fun _ : Fin t => U.powerset
  have hne : Ω.Nonempty := ⟨fun _ => ∅, by simp [Ω, Fintype.mem_piFinset]⟩
  have hsum : ∑ T ∈ Ω, (E.filter fun x =>
      at_ x (Q P T) ≠ bit (decide (∃ j ∈ U, v x j = true))).card * 2 ^ t ≤ ∑ _T ∈ Ω, 2 ^ n := by
    rw [← Finset.sum_mul]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_mul]
    calc _ ≤ ∑ x ∈ E, Ω.card := Finset.sum_le_sum fun x hx => by
            have := few_choices t U P x (v x) (hE x hx)
            rwa [Finset.card_filter] at this
      _ = E.card * Ω.card := by simp
      _ ≤ 2 ^ n * Ω.card := by
            gcongr
            exact (Finset.card_le_univ E).trans (by simp [Cube])
      _ = _ := by simp [mul_comm]
  obtain ⟨T, hT, h⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨Q P T, degree_Q P T fun i j hj => hD j ?_, h⟩
  exact Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hT i) hj

/-! ### Step 2: all entries -/

/-- The inputs at which some polynomial has not the value of its entry. -/
noncomputable def wrong (c : Wide n m) (P : Fin m → MvPolynomial (Fin n) (ZMod 3)) :
    Finset (Cube n) := univ.filter fun x => ∃ i, at_ x (P i) ≠ bit (c.val x i)

/-- One more entry. The new polynomial is wrong, where all earlier ones are right, at no more
than `B` inputs. -/
theorem extend (c : Wide n m) (e : Entry n m) (P : Fin m → MvPolynomial (Fin n) (ZMod 3))
    (R : MvPolynomial (Fin n) (ZMod 3)) :
    (wrong (c.snoc e) (Fin.snoc (α := fun _ => MvPolynomial (Fin n) (ZMod 3)) P R)).card ≤
      (wrong c P).card +
        ((wrong c P)ᶜ.filter fun x => at_ x R ≠ bit (e.val x (c.val x))).card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [wrong, mem_filter, mem_univ, true_and] at hx
  obtain ⟨i, hi⟩ := hx
  by_cases hw : x ∈ wrong c P
  · exact Finset.mem_union_left _ hw
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_compl.2 hw, ?_⟩)
    revert hi
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · intro hi
      simp only [Fin.snoc_castSucc, val_snoc_castSucc] at hi
      exact absurd (Finset.mem_filter.2 ⟨mem_univ x, i, hi⟩) hw

theorem right_of {c : Wide n m} {P : Fin m → MvPolynomial (Fin n) (ZMod 3)} {x : Cube n}
    (hx : x ∈ (wrong c P)ᶜ) (i : Fin m) : at_ x (P i) = bit (c.val x i) := by
  by_contra h
  exact Finset.mem_compl.1 hx (Finset.mem_filter.2 ⟨mem_univ x, i, h⟩)

theorem bit_not (b : Bool) : (1 : ZMod 3) - bit b = bit (!b) := by cases b <;> simp [bit]

theorem all_entries (t : ℕ) (ht : 1 ≤ t) (c : Wide n m) :
    ∃ P : Fin m → MvPolynomial (Fin n) (ZMod 3),
      (∀ i, (P i).totalDegree ≤ (2 * t) ^ c.depths i) ∧
      (wrong c P).card * 2 ^ t ≤ c.size * 2 ^ n := by
  classical
  induction c with
  | nil => exact ⟨Fin.elim0, fun i => i.elim0, by simp [wrong]⟩
  | @snoc m c e ih =>
    obtain ⟨P, hP, hw⟩ := ih
    -- it is enough to find the polynomial of the new entry
    suffices h : ∃ R : MvPolynomial (Fin n) (ZMod 3),
        R.totalDegree ≤ (2 * t) ^ e.depth c.depths ∧
        ((wrong c P)ᶜ.filter fun x => at_ x R ≠ bit (e.val x (c.val x))).card * 2 ^ t
          ≤ e.gates * 2 ^ n by
      obtain ⟨R, hR, hb⟩ := h
      refine ⟨Fin.snoc (α := fun _ => MvPolynomial (Fin n) (ZMod 3)) P R, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hR
        · simpa using hP i
      · refine (Nat.mul_le_mul_right _ (extend c e P R)).trans ?_
        rw [Wide.size, add_mul, add_mul]
        exact Nat.add_le_add hw hb
    have hsup : ∀ (U : Finset (Fin m)), ∀ j ∈ U, (2 * t) ^ c.depths j ≤ (2 * t) ^ U.sup c.depths :=
      fun U j hj => Nat.pow_le_pow_right (by omega) (Finset.le_sup (f := c.depths) hj)
    cases e with
    | var i => exact ⟨X i, by simp [Entry.depth], by simp [Entry.val, at_]⟩
    | const b =>
      refine ⟨C (bit b), by simp [Entry.depth], by simp [Entry.val, at_]⟩
    | neg u =>
      refine ⟨1 - P u, (totalDegree_sub _ _).trans (max_le (by simp) (hP u)), ?_⟩
      rw [Finset.filter_eq_empty_iff.2]
      · simp
      · intro x hx
        rw [not_not, map_sub, map_one, right_of hx u, bit_not]; rfl
    | disj U =>
      obtain ⟨R, hR, hb⟩ := one_disjunction t U P _ (fun j hj => (hP j).trans (hsup U j hj))
        (fun x => c.val x) (wrong c P)ᶜ fun x hx j _ => right_of hx j
      refine ⟨R, hR.trans (le_of_eq (by simp only [Entry.depth]; ring)), ?_⟩
      simp only [Entry.gates, one_mul]
      refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) hb
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, fun h => hx.2 ?_⟩
      rw [h, Entry.val]
    | conj U =>
      -- `⋀ U = ¬ ⋁ ¬u`
      obtain ⟨R, hR, hb⟩ := one_disjunction t U (fun j => 1 - P j) ((2 * t) ^ U.sup c.depths)
        (fun j hj => (totalDegree_sub _ _).trans (max_le (by simp) ((hP j).trans (hsup U j hj))))
        (fun x j => !c.val x j) (wrong c P)ᶜ fun x hx j _ => by
          rw [map_sub, map_one, right_of hx j, bit_not]
      refine ⟨1 - R, ?_, ?_⟩
      · refine (totalDegree_sub _ _).trans (max_le (by simp) (hR.trans (le_of_eq ?_)))
        simp only [Entry.depth]; ring
      · simp only [Entry.gates, one_mul]
        refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) hb
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, fun h => hx.2 ?_⟩
        rw [map_sub, map_one, h, bit_not]
        congr 1
        simp only [Entry.val]
        by_cases hU : ∀ u ∈ U, c.val x u = true
        · have : ¬ ∃ j ∈ U, (!c.val x j) = true := by
            rintro ⟨j, hj, h'⟩; rw [hU j hj] at h'; simp at h'
          rw [decide_eq_false this, decide_eq_true hU]; rfl
        · have : ∃ j ∈ U, (!c.val x j) = true := by
            push Not at hU
            obtain ⟨j, hj, h'⟩ := hU
            exact ⟨j, hj, by simpa using h'⟩
          rw [decide_eq_true this, decide_eq_false hU]; rfl

/-- `logic.lower-bounds.approximation.proof`. If `f` is computed by a wide circuit of size `s` and
of depth at most `d`, then for `t ≥ 1` a polynomial of degree at most `(2t)^d` over the field with
three elements is equal to `f` up to at most `s · 2^(n-t)` inputs. -/
theorem certificate (n m d t : ℕ) (ht : 1 ≤ t) (f : Cube n → Bool) (c : Wide n (m + 1))
    (hc : c.Computes f) (hd : c.depth ≤ d) :
    ∃ P : MvPolynomial (Fin n) (ZMod 3), P.totalDegree ≤ (2 * t) ^ d ∧
      ((univ.filter fun x : Cube n =>
          MvPolynomial.eval (fun i => bit (x i)) P ≠ bit (f x)).card : ℝ)
        ≤ c.size * (2 : ℝ) ^ ((n : ℤ) - (t : ℤ)) := by
  obtain ⟨P, hP, hw⟩ := all_entries t ht c
  refine ⟨P (Fin.last m), (hP _).trans
    (Nat.pow_le_pow_right (by omega) ((depth_le_iff c d).1 hd _)), ?_⟩
  have hsub : (univ.filter fun x : Cube n =>
      MvPolynomial.eval (fun i => bit (x i)) (P (Fin.last m)) ≠ bit (f x)) ⊆ wrong c P := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_filter.2 ⟨mem_univ x, Fin.last m, by rw [hc x]; exact hx.2⟩
  have h : ((univ.filter fun x : Cube n =>
      MvPolynomial.eval (fun i => bit (x i)) (P (Fin.last m)) ≠ bit (f x)).card : ℝ) * 2 ^ t
      ≤ c.size * 2 ^ n := by
    exact_mod_cast (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans hw
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  exact h

end Arche.Lessons.LowerBounds.Approximation
