import Mathlib

/-!
Certificates for claims of the inquiry "Four pins" (batch P3082B01).
-/

namespace Arche.Lessons.Claims.P3082B01

open Polynomial

/-! ### Pins -/

/-- The polynomial with the pins `q`, at the time `t`. -/
def bern (q : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  q 0 * (1 - t) ^ 3 + 3 * q 1 * (1 - t) ^ 2 * t + 3 * q 2 * (1 - t) * t ^ 2 + q 3 * t ^ 3

/-- `q` is a list of pins of `p`. -/
def IsPins (p : ℝ[X]) (q : Fin 4 → ℝ) : Prop := ∀ t : ℝ, p.eval t = bern q t

theorem eval_cubic (p : ℝ[X]) (hp : p.natDegree ≤ 3) (t : ℝ) :
    p.eval t = p.coeff 0 + p.coeff 1 * t + p.coeff 2 * t ^ 2 + p.coeff 3 * t ^ 3 := by
  rw [eval_eq_sum_range' (show p.natDegree < 4 by omega)]
  simp [Finset.sum_range_succ]

theorem bern_inj (q q' : Fin 4 → ℝ) (h : ∀ t, bern q t = bern q' t) : q = q' := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h (-1)
  simp only [bern] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

theorem pins_formula (p : ℝ[X]) (a b c d : ℝ)
    (h : ∀ t : ℝ, p.eval t = a + b * t + c * t ^ 2 + d * t ^ 3) :
    IsPins p ![a, a + b / 3, a + 2 * b / 3 + c / 3, a + b + c + d] := by
  intro t
  rw [h t]
  simp [bern]
  ring

/-- Claim `pins-are-names`. -/
theorem pinsAreNames (p : ℝ[X]) (hp : p.natDegree ≤ 3) :
    (∃! q : Fin 4 → ℝ, IsPins p q) ∧
      ∀ a b c d : ℝ, (∀ t : ℝ, p.eval t = a + b * t + c * t ^ 2 + d * t ^ 3) →
        IsPins p ![a, a + b / 3, a + 2 * b / 3 + c / 3, a + b + c + d] := by
  refine ⟨?_, fun a b c d h => pins_formula p a b c d h⟩
  have h := pins_formula p _ _ _ _ (eval_cubic p hp)
  exact ⟨_, h, fun q hq => bern_inj _ _ fun t => (hq t).symm.trans (h t)⟩

/-! ### The function of three times -/

structure IsBlossom (p : ℝ[X]) (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  swap12 : ∀ u v w, F u v w = F v u w
  swap23 : ∀ u v w, F u v w = F u w v
  affine : ∀ u v, ∃ α β : ℝ, ∀ w, F u v w = α + β * w
  diag : ∀ t, F t t t = p.eval t

theorem blossom_interp {p : ℝ[X]} {F : ℝ → ℝ → ℝ → ℝ} (h : IsBlossom p F) (u v w : ℝ) :
    F u v w =
      (1 - u) * (1 - v) * (1 - w) * F 0 0 0 +
      ((1 - u) * (1 - v) * w + (1 - u) * v * (1 - w) + u * (1 - v) * (1 - w)) * F 0 0 1 +
      ((1 - u) * v * w + u * (1 - v) * w + u * v * (1 - w)) * F 0 1 1 +
      u * v * w * F 1 1 1 := by
  have h3 : ∀ u v w, F u v w = (1 - w) * F u v 0 + w * F u v 1 := by
    intro u v w
    obtain ⟨α, β, e⟩ := h.affine u v
    rw [e w, e 0, e 1]; ring
  have h2 : ∀ u v w, F u v w = (1 - v) * F u 0 w + v * F u 1 w := by
    intro u v w
    rw [h.swap23 u v w, h3 u w v, h.swap23 u w 0, h.swap23 u w 1]
  have h1 : ∀ u v w, F u v w = (1 - u) * F 0 v w + u * F 1 v w := by
    intro u v w
    rw [h.swap12 u v w, h2 v u w, h.swap12 v 0 w, h.swap12 v 1 w]
  have e010 : F 0 1 0 = F 0 0 1 := h.swap23 0 1 0
  have e100 : F 1 0 0 = F 0 0 1 := by rw [h.swap12 1 0 0, e010]
  have e101 : F 1 0 1 = F 0 1 1 := h.swap12 1 0 1
  have e110 : F 1 1 0 = F 0 1 1 := by rw [h.swap23 1 1 0, e101]
  rw [h1 u v w, h2 0 v w, h2 1 v w, h3 0 0 w, h3 0 1 w, h3 1 0 w, h3 1 1 w,
    e010, e100, e101, e110]
  ring

theorem blossom_pins {p : ℝ[X]} {F : ℝ → ℝ → ℝ → ℝ} (h : IsBlossom p F) :
    IsPins p ![F 0 0 0, F 0 0 1, F 0 1 1, F 1 1 1] := by
  intro t
  rw [← h.diag t, blossom_interp h t t t]
  simp [bern]
  ring

/-- Claim `pins-of-a-half`. -/
theorem pinsOfAHalf (p : ℝ[X]) (hp : p.natDegree ≤ 3) :
    (∃! F : ℝ → ℝ → ℝ → ℝ, IsBlossom p F) ∧
      ∀ F : ℝ → ℝ → ℝ → ℝ, IsBlossom p F →
        IsPins p ![F 0 0 0, F 0 0 1, F 0 1 1, F 1 1 1] ∧
        IsPins (p.comp (C (1 / 2) * X))
          ![F 0 0 0, F 0 0 (1 / 2), F 0 (1 / 2) (1 / 2), F (1 / 2) (1 / 2) (1 / 2)] := by
  constructor
  · have hF : IsBlossom p (fun u v w => p.coeff 0 + p.coeff 1 * ((u + v + w) / 3)
        + p.coeff 2 * ((u * v + u * w + v * w) / 3) + p.coeff 3 * (u * v * w)) := by
      refine ⟨fun u v w => by ring, fun u v w => by ring, fun u v => ?_, fun t => ?_⟩
      · exact ⟨p.coeff 0 + p.coeff 1 * ((u + v) / 3) + p.coeff 2 * (u * v / 3),
          p.coeff 1 / 3 + p.coeff 2 * ((u + v) / 3) + p.coeff 3 * (u * v), fun w => by ring⟩
      · rw [eval_cubic p hp t]; ring
    refine ⟨_, hF, fun G hG => ?_⟩
    have e := bern_inj _ _ fun t => (blossom_pins hG t).symm.trans (blossom_pins hF t)
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    have e3 := congrFun e 3
    simp only [Matrix.cons_val] at e0 e1 e2 e3
    funext u v w
    rw [blossom_interp hG u v w, blossom_interp hF u v w, e0, e1, e2, e3]
  · intro F hF
    refine ⟨blossom_pins hF, ?_⟩
    have hH : IsBlossom (p.comp (C (1 / 2) * X)) (fun u v w => F (u / 2) (v / 2) (w / 2)) := by
      refine ⟨fun u v w => hF.swap12 _ _ _, fun u v w => hF.swap23 _ _ _, fun u v => ?_,
        fun t => ?_⟩
      · obtain ⟨α, β, e⟩ := hF.affine (u / 2) (v / 2)
        exact ⟨α, β / 2, fun w => by rw [e (w / 2)]; ring⟩
      · rw [hF.diag, eval_comp]
        simp [div_eq_inv_mul]
    simpa only [zero_div] using blossom_pins hH

/-! ### The left edge -/

/-- Claim `left-edge`. -/
theorem leftEdge (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (h0 : A 0 = a)
    (hs : ∀ k n, A (k + 1) n = A k (n + 1) - A k n) (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A k 0 := by
  have hA : ∀ k, A k = (fwdDiff 1)^[k] a := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      funext m
      rw [hs, Function.iterate_succ_apply', ← ih, fwdDiff]
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) a n 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
  simpa only [hA] using h

/-! ### Whole values -/

noncomputable def binom (k : ℕ) (x : ℝ) : ℝ := (∏ i ∈ Finset.range k, (x - i)) / k.factorial

theorem binom_nat (j k : ℕ) : binom k (j : ℝ) = (j.choose k : ℝ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div, binom, descPochhammer_eval_eq_prod_range]

theorem binom_int (m : ℤ) (k : ℕ) : ∃ z : ℤ, binom k (m : ℝ) = z := by
  refine ⟨Ring.choose m k, ?_⟩
  have h := Ring.descPochhammer_eq_factorial_smul_choose m k
  have h' : (∏ i ∈ Finset.range k, (m - (i : ℤ))) = (k.factorial : ℤ) * Ring.choose m k := by
    rw [nsmul_eq_mul] at h
    rw [← h, ← Polynomial.eval_eq_smeval]
    clear h
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, descPochhammer_succ_eval, ih]
  have h'' := congrArg (fun z : ℤ => (z : ℝ)) h'
  push_cast at h''
  rw [binom, h'', mul_div_cancel_left₀]
  exact_mod_cast k.factorial_ne_zero

/-- Claim `whole-values`. -/
theorem wholeValues (d : ℕ) (c : ℕ → ℝ) (p : ℝ → ℝ)
    (hp : ∀ x, p x = ∑ k ∈ Finset.range (d + 1), c k * binom k x) :
    ((∀ m : ℤ, ∃ z : ℤ, p m = z) ↔ ∀ k ≤ d, ∃ z : ℤ, c k = z) ∧
    ((∀ m : ℤ, ∃ z : ℤ, p m = z) ↔ ∀ j : ℕ, j ≤ d → ∃ z : ℤ, p j = z) := by
  have hint : ∀ x : ℝ, x ∈ (Int.castRingHom ℝ).range ↔ ∃ z : ℤ, x = z := by
    intro x
    exact ⟨fun ⟨z, h⟩ => ⟨z, h.symm⟩, fun ⟨z, h⟩ => ⟨z, h.symm⟩⟩
  have A : (∀ k ≤ d, ∃ z : ℤ, c k = z) → ∀ m : ℤ, ∃ z : ℤ, p m = z := by
    intro h m
    rw [← hint, hp]
    refine Subring.sum_mem _ fun k hk => Subring.mul_mem _ ?_ ?_
    · exact (hint _).2 (h k (by simpa [Nat.lt_succ_iff] using hk))
    · exact (hint _).2 (binom_int m k)
  have B : (∀ j : ℕ, j ≤ d → ∃ z : ℤ, p j = z) → ∀ k ≤ d, ∃ z : ℤ, c k = z := by
    intro h k
    induction k using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have e : p j = (∑ k ∈ Finset.range j, c k * binom k j) + c j := by
        rw [hp]
        have hsub : Finset.range (j + 1) ⊆ Finset.range (d + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub, Finset.sum_range_succ, binom_nat, Nat.choose_self]
        · simp
        · intro x _ hx
          rw [binom_nat, Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hx)]
          simp
      have e' : c j = p j - ∑ k ∈ Finset.range j, c k * binom k j := by rw [e]; ring
      rw [← hint, e']
      refine Subring.sub_mem _ ((hint _).2 (h j hj))
        (Subring.sum_mem _ fun k hk => Subring.mul_mem _ ?_ ?_)
      · have hk' := Finset.mem_range.1 hk
        exact (hint _).2 (ih k hk' (by omega))
      · rw [binom_nat]; exact (hint _).2 ⟨(j.choose k : ℤ), by simp⟩
  have C' : (∀ m : ℤ, ∃ z : ℤ, p m = z) → ∀ j : ℕ, j ≤ d → ∃ z : ℤ, p j = z := by
    intro h j _
    simpa using h j
  exact ⟨⟨fun h => B (C' h), A⟩, ⟨C', fun h => A (B h)⟩⟩

/-! ### Waves -/

/-- Claim `ramp`. -/
theorem rampFromTwoWaves :
    (∃ (p q : ℝ → ℝ) (s t : ℝ), s ≠ 0 ∧ t ≠ 0 ∧ Function.Periodic p s ∧ Function.Periodic q t ∧
      ∀ x, p x + q x = x) ∧
    ¬ ∃ (p q : ℝ → ℝ) (s t : ℝ), Continuous p ∧ Continuous q ∧ s ≠ 0 ∧ t ≠ 0 ∧
      Function.Periodic p s ∧ Function.Periodic q t ∧ ∀ x, p x + q x = x := by
  constructor
  · have hli : LinearIndependent ℚ ![(1 : ℝ), √2] := by
      rw [LinearIndependent.pair_iff]
      intro a b h
      simp only [Rat.smul_def, mul_one] at h
      by_cases hb : b = 0
      · subst hb
        simp at h
        exact ⟨h, rfl⟩
      · exfalso
        apply irrational_sqrt_two
        refine ⟨-a / b, ?_⟩
        have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
        push_cast
        field_simp
        linarith
    obtain ⟨f, hf⟩ := LinearMap.exists_extend
      ((Module.Basis.span hli).constr ℚ ![(1 : ℚ), 0])
    have hfv : ∀ i, f (![(1 : ℝ), √2] i) = ![(1 : ℚ), 0] i := by
      intro i
      have := LinearMap.congr_fun hf (Module.Basis.span hli i)
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply,
        Module.Basis.span_apply] at this
      exact this
    have f1 : f 1 = 1 := by simpa using hfv 0
    have f2 : f √2 = 0 := by simpa using hfv 1
    refine ⟨fun x => (f x : ℝ), fun x => x - (f x : ℝ), √2, 1, by positivity, one_ne_zero,
      fun x => ?_, fun x => ?_, fun x => by ring⟩
    · simp [map_add, f2]
    · simp only [map_add, f1]; push_cast; ring
  · rintro ⟨p, q, s, t, hp, hq, hs, ht, pp, pq, h⟩
    obtain ⟨M, hM⟩ := (pp.isBounded_of_continuous hs hp).exists_norm_le
    obtain ⟨N, hN⟩ := (pq.isBounded_of_continuous ht hq).exists_norm_le
    have h1 := hM (p (M + N + 1)) ⟨_, rfl⟩
    have h2 := hN (q (M + N + 1)) ⟨_, rfl⟩
    have h3 := h (M + N + 1)
    rw [Real.norm_eq_abs] at h1 h2
    have := le_abs_self (p (M + N + 1))
    have := le_abs_self (q (M + N + 1))
    linarith

theorem waves_exist (n : ℕ) (hn : 1 ≤ n) :
    ∃ (f : Fin (n + 1) → ℝ → ℝ) (s : Fin (n + 1) → ℝ),
      (∀ i, s i ≠ 0 ∧ Function.Periodic (f i) (s i)) ∧ ∀ x, x ^ n = ∑ i, f i x := by
  classical
  have hinf : ¬ Module.Finite ℚ ℝ := by
    intro
    have : Countable ℝ := by
      have b := Module.finBasis ℚ ℝ
      exact b.equivFun.toEquiv.injective.countable
    exact not_countable (α := ℝ) this
  have hrank : (n + 1 : Cardinal) ≤ Module.rank ℚ ℝ := by
    by_contra h
    apply hinf
    have : Module.rank ℚ ℝ < Cardinal.aleph0 :=
      lt_trans (not_le.1 h) (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := n + 1))
    exact Module.rank_lt_aleph0_iff.1 this
  obtain ⟨b, hli⟩ := exists_linearIndependent_of_le_rank (R := ℚ) (M := ℝ) (n := n + 1)
    (by exact_mod_cast hrank)
  have hφ : ∀ i : Fin (n + 1), ∃ φ : ℝ →ₗ[ℚ] ℚ, ∀ j, φ (b j) = if j = i then 1 else 0 := by
    intro i
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
      ((Module.Basis.span hli).constr ℚ fun j => if j = i then (1 : ℚ) else 0)
    refine ⟨φ, fun j => ?_⟩
    have := LinearMap.congr_fun hφ (Module.Basis.span hli j)
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply,
      Module.Basis.span_apply] at this
    exact this
  choose φ hφ using hφ
  set A : Fin (n + 1) → ℝ → ℝ := Fin.lastCases
    (fun x => x - ∑ i : Fin n, (φ i.castSucc x : ℝ) * b i.castSucc)
    (fun i x => (φ i.castSucc x : ℝ) * b i.castSucc) with hA
  have hsum : ∀ x, ∑ j, A j x = x := by
    intro x
    simp [hA, Fin.sum_univ_castSucc]
  have hper : ∀ j k : Fin (n + 1), j ≠ k → Function.Periodic (A j) (b k) := by
    intro j k hjk x
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl hjk
      | cast k =>
        have h1 : ∀ i : Fin n, (φ i.castSucc (x + b k.castSucc) : ℝ) * b i.castSucc
            = (φ i.castSucc x : ℝ) * b i.castSucc + if i = k then b k.castSucc else 0 := by
          intro i
          rw [map_add, hφ]
          by_cases h : i = k
          · subst h; simp [add_mul]
          · have : k.castSucc ≠ i.castSucc := by
              simpa [Fin.castSucc_inj] using Ne.symm h
            simp [this, h]
        simp only [hA, Fin.lastCases_last, h1, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        ring
    | cast j =>
      have : k ≠ j.castSucc := Ne.symm hjk
      simp [hA, hφ, this]
  have miss : ∀ g : Fin n → Fin (n + 1), ∃ k, ∀ m, g m ≠ k := by
    intro g
    by_contra h
    push_neg at h
    have := Fintype.card_le_of_surjective g h
    simp at this
  choose μ hμ using miss
  refine ⟨fun k x => ∑ g ∈ Finset.univ.filter (fun g => μ g = k), ∏ m, A (g m) x, b,
    fun k => ⟨hli.ne_zero k, fun x => ?_⟩, fun x => ?_⟩
  · refine Finset.sum_congr rfl fun g hg => Finset.prod_congr rfl fun m _ => ?_
    have hk : μ g = k := (Finset.mem_filter.1 hg).2
    exact hper _ _ (hk ▸ hμ g m) x
  · rw [Finset.sum_fiberwise_of_maps_to (fun g _ => Finset.mem_univ (μ g))]
    conv_lhs => rw [← hsum x]
    rw [← Fin.prod_const n (∑ j, A j x), Fintype.prod_sum]

theorem not_waves (m : ℕ) : ∀ (P : ℝ[X]), P ≠ 0 → P.natDegree = m →
    ∀ (f : Fin m → ℝ → ℝ) (s : Fin m → ℝ),
      (∀ i, s i ≠ 0 ∧ Function.Periodic (f i) (s i)) → ¬ ∀ x, P.eval x = ∑ i, f i x := by
  induction m with
  | zero =>
    intro P hP hd f s _ h
    apply hP
    apply Polynomial.funext
    intro x
    simpa using h x
  | succ m ih =>
    intro P hP hd f s hf h
    set t := s (Fin.last m) with ht
    set Q := Polynomial.taylor t P - P with hQ
    have hcoeff : ∀ k, m ≤ k → Q.coeff k = if k = m then (m + 1) * P.leadingCoeff * t else 0 := by
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · have hdeg : (hasseDeriv m P).natDegree < 2 := by
          have := natDegree_hasseDeriv_le P m
          omega
        rw [if_pos rfl, hQ, coeff_sub, taylor_coeff, eval_eq_sum_range' hdeg]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, zero_add,
          pow_zero, mul_one, pow_one, Nat.choose_self, Nat.cast_one, one_mul]
        rw [show 1 + m = m + 1 by omega, Nat.choose_succ_self_right, leadingCoeff, hd]
        push_cast
        ring
      · rw [if_neg (by omega), hQ, coeff_sub, taylor_coeff]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with h1 | h1
        · have h2 : (hasseDeriv k P).natDegree < 1 := by
            have := natDegree_hasseDeriv_le P k
            omega
          rw [eval_eq_sum_range' h2]
          simp [hasseDeriv_coeff]
        · have h2 : P.natDegree < k := by omega
          rw [hasseDeriv_eq_zero_of_lt_natDegree P k h2, coeff_eq_zero_of_natDegree_lt h2]
          simp
    have hne : Q.coeff m ≠ 0 := by
      rw [hcoeff m le_rfl, if_pos rfl]
      have h1 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP
      have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero h2 h1) (hf (Fin.last m)).1
    have hQ0 : Q ≠ 0 := fun h0 => hne (by rw [h0, coeff_zero])
    have hQd : Q.natDegree = m := by
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hcoeff k (le_of_lt hk), if_neg (by omega)]
      · exact le_natDegree_of_ne_zero hne
    refine ih Q hQ0 hQd (fun i x => f i.castSucc (x + t) - f i.castSucc x)
      (fun i => s i.castSucc) (fun i => ⟨(hf _).1, fun x => ?_⟩) (fun x => ?_)
    · simp only
      rw [add_right_comm, (hf i.castSucc).2, (hf i.castSucc).2]
    · rw [hQ, eval_sub, taylor_eval, h, h, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        ht, (hf (Fin.last m)).2 x, Finset.sum_sub_distrib]
      ring

/-- Claim `powers-from-waves`. -/
theorem powersFromWaves (n : ℕ) (hn : 1 ≤ n) :
    (∃ (f : Fin (n + 1) → ℝ → ℝ) (s : Fin (n + 1) → ℝ),
      (∀ i, s i ≠ 0 ∧ Function.Periodic (f i) (s i)) ∧ ∀ x, x ^ n = ∑ i, f i x) ∧
    ¬ ∃ (f : Fin n → ℝ → ℝ) (s : Fin n → ℝ),
      (∀ i, s i ≠ 0 ∧ Function.Periodic (f i) (s i)) ∧ ∀ x, x ^ n = ∑ i, f i x := by
  refine ⟨waves_exist n hn, ?_⟩
  rintro ⟨f, s, hf, h⟩
  exact not_waves n (X ^ n) (pow_ne_zero _ X_ne_zero) (natDegree_X_pow n) f s hf
    (fun x => by simpa using h x)

/-! ### Cells cut out of a convex open set by lines -/

section Cells

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def cell (D : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (S σ : Finset ι) : Set E :=
  {x | x ∈ D ∧ ∀ i ∈ S, f i x ≠ 0 ∧ (0 < f i x ↔ i ∈ σ)}

open Classical in
noncomputable def cells (D : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (S : Finset ι) : Finset (Finset ι) :=
  S.powerset.filter fun σ => (cell D f S σ).Nonempty

omit [FiniteDimensional ℝ E] in
theorem aff_combo (g : E →ᵃ[ℝ] ℝ) (x y : E) (a b : ℝ) (h : a + b = 1) :
    g (a • x + b • y) = a * g x + b * g y := by
  have := Convex.combo_affine_apply (x := x) (y := y) (f := g) h
  simpa [smul_eq_mul] using this

theorem cell_convex {D : Set E} (hD : Convex ℝ D) (f : ι → E →ᵃ[ℝ] ℝ) (S σ : Finset ι) :
    Convex ℝ (cell D f S σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hD hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
  rw [aff_combo (f i) x y a b hab]
  obtain ⟨x0, xs⟩ := hx.2 i hi
  obtain ⟨y0, ys⟩ := hy.2 i hi
  have key : ∀ u v : ℝ, 0 < u → 0 < v → 0 < a * u + b * v := by
    intro u v hu hv
    rcases eq_or_lt_of_le ha with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; simpa using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
  by_cases hs : i ∈ σ
  · have := key _ _ (xs.2 hs) (ys.2 hs)
    exact ⟨this.ne', iff_of_true this hs⟩
  · have hxn : f i x < 0 := lt_of_le_of_ne (not_lt.1 (mt xs.1 hs)) x0
    have hyn : f i y < 0 := lt_of_le_of_ne (not_lt.1 (mt ys.1 hs)) y0
    have := key (-f i x) (-f i y) (by linarith) (by linarith)
    have hneg : a * f i x + b * f i y < 0 := by linarith
    exact ⟨hneg.ne, iff_of_false (not_lt.2 hneg.le) hs⟩

theorem cell_open {D : Set E} (hD : IsOpen D) (f : ι → E →ᵃ[ℝ] ℝ) (S σ : Finset ι) :
    IsOpen (cell D f S σ) := by
  have e : cell D f S σ = D ∩ ⋂ i ∈ S, {x | if i ∈ σ then 0 < f i x else f i x < 0} := by
    ext x
    simp only [cell, Set.mem_ite_empty_right, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq]
    refine and_congr_right fun _ => forall₂_congr fun i _ => ?_
    split_ifs with h
    · exact ⟨fun k => k.2.2 h, fun k => ⟨k.ne', iff_of_true k h⟩⟩
    · exact ⟨fun k => lt_of_le_of_ne (not_lt.1 (mt k.2.1 h)) k.1,
        fun k => ⟨k.ne, iff_of_false (not_lt.2 k.le) h⟩⟩
  rw [e]
  refine hD.inter (isOpen_biInter_finset fun i _ => ?_)
  have hc : Continuous (f i) := (f i).continuous_of_finiteDimensional
  split_ifs
  · exact isOpen_lt continuous_const hc
  · exact isOpen_lt hc continuous_const

theorem cells_insert {D : Set E} (hD : IsOpen D) (hC : Convex ℝ D) (f : ι → E →ᵃ[ℝ] ℝ)
    (S : Finset ι) (e : ι) (he : e ∉ S) (hnc : ∀ x, f e x = 0 → ∃ v, (f e).linear v ≠ 0)
    [DecidablePred fun σ => ∃ x ∈ cell D f S σ, f e x = 0] :
    (cells D f (insert e S)).card
      = (cells D f S).card + ((cells D f S).filter fun σ => ∃ x ∈ cell D f S σ, f e x = 0).card := by
  classical
  set A := S.powerset.filter fun σ => ∃ x ∈ cell D f S σ, f e x < 0 with hA
  set B := S.powerset.filter fun σ => ∃ x ∈ cell D f S σ, 0 < f e x with hB
  -- perturbation
  have pert : ∀ σ, ∀ x ∈ cell D f S σ, f e x = 0 →
      (∃ y ∈ cell D f S σ, f e y < 0) ∧ ∃ z ∈ cell D f S σ, 0 < f e z := by
    intro σ x hx h0
    obtain ⟨v, hv⟩ := hnc x h0
    obtain ⟨w, hw⟩ : ∃ w, 0 < (f e).linear w := by
      rcases lt_or_gt_of_ne hv with h | h
      · exact ⟨-v, by simpa using h⟩
      · exact ⟨v, h⟩
    have hval : ∀ t : ℝ, f e (x + t • w) = t * (f e).linear w := by
      intro t
      have := (f e).map_vadd x (t • w)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, h0, add_zero] at this
      rw [add_comm]; exact this
    have hopen : IsOpen {t : ℝ | x + t • w ∈ cell D f S σ} :=
      (cell_open hD f S σ).preimage (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa using hx)
    have h1 : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    have h2 : (-(ε / 2)) ∈ Metric.ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    refine ⟨⟨_, hball h2, ?_⟩, ⟨_, hball h1, ?_⟩⟩
    · rw [hval]; exact mul_neg_of_neg_of_pos (by linarith) hw
    · rw [hval]; exact mul_pos (by linarith) hw
  have hunion : A ∪ B = cells D f S := by
    ext σ
    simp only [hA, hB, cells, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, x, hx, -⟩ | ⟨h, x, hx, -⟩) <;> exact ⟨h, x, hx⟩
    · rintro ⟨h, x, hx⟩
      rcases lt_trichotomy (f e x) 0 with k | k | k
      · exact Or.inl ⟨h, x, hx, k⟩
      · exact Or.inl ⟨h, (pert σ x hx k).1⟩
      · exact Or.inr ⟨h, x, hx, k⟩
  have hinter : A ∩ B = (cells D f S).filter fun σ => ∃ x ∈ cell D f S σ, f e x = 0 := by
    ext σ
    simp only [hA, hB, cells, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, y, hy, hy0⟩, -, z, hz, hz0⟩
      refine ⟨⟨h, y, hy⟩, ?_⟩
      have hd : 0 < f e z - f e y := by linarith
      set a := f e z / (f e z - f e y) with ha
      set b := -f e y / (f e z - f e y) with hb
      have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
      refine ⟨a • y + b • z, cell_convex hC f S σ hy hz (by positivity)
        (div_nonneg (by linarith) hd.le) hab, ?_⟩
      rw [aff_combo _ _ _ _ _ hab, ha, hb]; field_simp; ring
    · rintro ⟨⟨h, -⟩, x, hx, h0⟩
      exact ⟨⟨h, (pert σ x hx h0).1⟩, h, (pert σ x hx h0).2⟩
  have hsub : ∀ σ ∈ S.powerset, e ∉ σ := fun σ h k => he (Finset.mem_powerset.1 h k)
  have hneg : ∀ σ ⊆ S, cell D f (insert e S) σ = {x | x ∈ cell D f S σ ∧ f e x < 0} := by
    intro σ hσ
    have hes : e ∉ σ := fun k => he (hσ k)
    ext x
    simp only [cell, Set.mem_setOf_eq, Finset.forall_mem_insert, hes, iff_false, not_lt]
    constructor
    · rintro ⟨d, ⟨h1, h2⟩, h3⟩; exact ⟨⟨d, h3⟩, lt_of_le_of_ne h2 h1⟩
    · rintro ⟨⟨d, h3⟩, h⟩; exact ⟨d, ⟨h.ne, h.le⟩, h3⟩
  have hpos : ∀ σ ⊆ S, cell D f (insert e S) (insert e σ)
      = {x | x ∈ cell D f S σ ∧ 0 < f e x} := by
    intro σ _
    have hin : ∀ i ∈ S, (i ∈ insert e σ ↔ i ∈ σ) := by
      intro i hi
      have : i ≠ e := fun k => he (k ▸ hi)
      simp [this]
    ext x
    simp only [cell, Set.mem_setOf_eq, Finset.forall_mem_insert, Finset.mem_insert_self, iff_true]
    constructor
    · rintro ⟨d, ⟨_, h2⟩, h3⟩
      exact ⟨⟨d, fun i hi => by rw [← hin i hi]; exact h3 i hi⟩, h2⟩
    · rintro ⟨⟨d, h3⟩, h⟩
      exact ⟨d, ⟨h.ne', h⟩, fun i hi => by rw [hin i hi]; exact h3 i hi⟩
  have hsplit : cells D f (insert e S) = A ∪ B.image (insert e) := by
    rw [cells, Finset.powerset_insert, Finset.filter_union, Finset.filter_image]
    congr 1
    · refine Finset.filter_congr fun σ hσ => ?_
      rw [hneg σ (Finset.mem_powerset.1 hσ)]; rfl
    · congr 1
      refine Finset.filter_congr fun σ hσ => ?_
      rw [hpos σ (Finset.mem_powerset.1 hσ)]; rfl
  have hdis : Disjoint A (B.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.1 h2
    exact hsub _ (Finset.mem_filter.1 h1).1 (Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (insert e) (B : Set (Finset ι)) := by
    intro x hx y hy h
    have h1 := hsub x (Finset.mem_filter.1 hx).1
    have h2 := hsub y (Finset.mem_filter.1 hy).1
    have := congrArg (fun s => Finset.erase s e) h
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  rw [hsplit, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj,
    ← Finset.card_union_add_card_inter, hunion, hinter]

theorem cells_empty {D : Set E} (f : ι → E →ᵃ[ℝ] ℝ) (hne : D.Nonempty) :
    (cells D f ∅).card = 1 := by
  classical
  have : cells D f ∅ = {∅} := by
    rw [cells, Finset.powerset_empty, Finset.filter_singleton, if_pos]
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  rw [this, Finset.card_singleton]

open Classical in
theorem cells_line {D : Set ℝ} (hD : IsOpen D) (hC : Convex ℝ D) (hne : D.Nonempty)
    (g : ι → ℝ →ᵃ[ℝ] ℝ) (S : Finset ι)
    (hnc : ∀ i ∈ S, ∀ x, g i x = 0 → ∃ v, (g i).linear v ≠ 0)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ D, g i x = 0 → g j x = 0 → i = j) :
    (cells D g S).card = 1 + (S.filter fun i => ∃ x ∈ D, g i x = 0).card := by
  induction S using Finset.induction_on with
  | empty => simp [cells_empty g hne]
  | insert e S he ih =>
    have hS : ∀ i ∈ S, i ∈ insert e S := fun i hi => Finset.mem_insert_of_mem hi
    rw [cells_insert hD hC g S e he (hnc e (Finset.mem_insert_self _ _)),
      ih (fun i hi => hnc i (hS i hi)) (fun i hi j hj => hdis i (hS i hi) j (hS j hj)),
      Finset.filter_insert]
    by_cases hz : ∃ x ∈ D, g e x = 0
    · obtain ⟨z, hzD, hz0⟩ := hz
      rw [if_pos ⟨z, hzD, hz0⟩, Finset.card_insert_of_notMem
        (fun h => he (Finset.mem_filter.1 h).1)]
      have : ((cells D g S).filter fun σ => ∃ x ∈ cell D g S σ, g e x = 0)
          = {S.filter fun i => 0 < g i z} := by
        have huniq : ∀ x, g e x = 0 → x = z := by
          intro x hx
          obtain ⟨v, hv⟩ := hnc e (Finset.mem_insert_self _ _) z hz0
          have := (g e).linearMap_vsub x z
          simp only [vsub_eq_sub, hx, hz0, sub_self] at this
          have h1 : (g e).linear (x - z) = (x - z) * (g e).linear 1 := by
            rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
          rw [h1] at this
          rcases mul_eq_zero.1 this with h | h
          · exact sub_eq_zero.1 h
          · exfalso
            apply hv
            have h2 : (g e).linear v = v * (g e).linear 1 := by
              rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
            rw [h2, h, mul_zero]
        have hzc : z ∈ cell D g S (S.filter fun i => 0 < g i z) := by
          refine ⟨hzD, fun i hi => ⟨fun h => ?_, by simp [hi]⟩⟩
          exact he (hdis i (hS i hi) e (Finset.mem_insert_self _ _) z hzD h hz0 ▸ hi)
        apply Finset.eq_singleton_iff_unique_mem.2
        refine ⟨?_, fun σ hσ => ?_⟩
        · rw [Finset.mem_filter, cells, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨⟨Finset.filter_subset _ _, z, hzc⟩, z, hzc, hz0⟩
        · rw [Finset.mem_filter, cells, Finset.mem_filter, Finset.mem_powerset] at hσ
          obtain ⟨⟨hσS, -⟩, x, hx, hx0⟩ := hσ
          rw [huniq x hx0] at hx
          ext i
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨hσS h, (hx.2 i (hσS h)).2.2 h⟩, fun h => (hx.2 i h.1).2.1 h.2⟩
      rw [this, Finset.card_singleton]
      omega
    · rw [if_neg hz]
      have : ((cells D g S).filter fun σ => ∃ x ∈ cell D g S σ, g e x = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro σ - ⟨x, hx, h0⟩
        exact hz ⟨x, hx.1, h0⟩
      rw [this, Finset.card_empty, add_zero]

open Classical in
noncomputable def crossings (D : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (S : Finset ι) :
    Finset (Finset ι) :=
  (S.powersetCard 2).filter fun T => ∃ x ∈ D, ∀ i ∈ T, f i x = 0

theorem cells_plane {D : Set E} (hD : IsOpen D) (hC : Convex ℝ D) (hne : D.Nonempty)
    (f : ι → E →ᵃ[ℝ] ℝ) (S : Finset ι)
    (hnc : ∀ i ∈ S, ∀ x, f i x = 0 → ∃ v, (f i).linear v ≠ 0)
    (hline : ∀ e ∈ S, ∃ γ : ℝ →ᵃ[ℝ] E, (∀ t, f e (γ t) = 0) ∧ (∀ x, f e x = 0 → ∃ t, γ t = x) ∧
      ∃ t, γ t ∈ D)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ γ : ℝ →ᵃ[ℝ] E, (∀ x, f i x = 0 → ∃ t, γ t = x) →
      (∀ t, f i (γ t) = 0) → ¬ ∀ t, f j (γ t) = 0)
    (h3 : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ x ∈ D, f i x = 0 → f j x = 0 → f k x = 0 →
      i = j ∨ i = k ∨ j = k) :
    (cells D f S).card = 1 + S.card + (crossings D f S).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cells_empty f hne, crossings, Finset.powersetCard_eq_empty.2]
  | insert e S he ih =>
    have hS : ∀ i ∈ S, i ∈ insert e S := fun i hi => Finset.mem_insert_of_mem hi
    have heS : e ∈ insert e S := Finset.mem_insert_self _ _
    obtain ⟨γ, hγ0, hγ1, t0, ht0⟩ := hline e heS
    have ih' := ih (fun i hi => hnc i (hS i hi)) (fun i hi => hline i (hS i hi))
      (fun i hi j hj => hdist i (hS i hi) j (hS j hj))
      (fun i hi j hj k hk => h3 i (hS i hi) j (hS j hj) k (hS k hk))
    -- the cells met by the new line
    set g : ι → ℝ →ᵃ[ℝ] ℝ := fun i => (f i).comp γ with hg
    set I : Set ℝ := γ ⁻¹' D with hI
    have hcell : ∀ σ, cell I g S σ = γ ⁻¹' cell D f S σ := by
      intro σ; rfl
    have hmet : ((cells D f S).filter fun σ => ∃ x ∈ cell D f S σ, f e x = 0) = cells I g S := by
      ext σ
      simp only [cells, Finset.mem_filter, hcell, and_assoc]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨-, x, hx, h0⟩
        obtain ⟨t, rfl⟩ := hγ1 x h0
        exact ⟨t, hx⟩
      · rintro ⟨t, ht⟩
        exact ⟨⟨_, ht⟩, _, ht, hγ0 t⟩
    have hline' : (cells I g S).card = 1 + (S.filter fun i => ∃ t ∈ I, g i t = 0).card := by
      refine cells_line (hD.preimage γ.continuous_of_finiteDimensional)
        (hC.affine_preimage γ) ⟨t0, ht0⟩ g S (fun i hi t ht => ?_) (fun i hi j hj t ht h1 h2 => ?_)
      · by_contra h
        push_neg at h
        refine hdist e heS i (hS i hi) (fun k => he (k ▸ hi)) γ hγ1 hγ0 (fun u => ?_)
        have h' := (g i).linearMap_vsub u t
        rw [h] at h'
        simp only [vsub_eq_sub, ht, sub_zero] at h'
        exact h'.symm
      · rcases h3 e heS i (hS i hi) j (hS j hj) (γ t) ht (hγ0 t) h1 h2 with k | k | k
        · exact absurd (k ▸ hi) he
        · exact absurd (k ▸ hj) he
        · exact k
    have hcross : (crossings D f (insert e S)).card
        = (crossings D f S).card + (S.filter fun i => ∃ t ∈ I, g i t = 0).card := by
      have h1 : (insert e S).powersetCard 2
          = S.powersetCard 2 ∪ S.image (fun i => {e, i}) := by
        rw [Finset.powersetCard_succ_insert he, Finset.powersetCard_one, Finset.map_eq_image,
          Finset.image_image]
        rfl
      have h2 : Disjoint (S.powersetCard 2) (S.image fun i => ({e, i} : Finset ι)) := by
        rw [Finset.disjoint_left]
        intro T hT hT'
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hT'
        exact he ((Finset.mem_powersetCard.1 hT).1 (Finset.mem_insert_self _ _))
      have h4 : Set.InjOn (fun i => ({e, i} : Finset ι))
          (S.filter fun i => ∃ t ∈ I, g i t = 0 : Set ι) := by
        intro i hi j _ h
        have hiS : i ∈ S := (Finset.mem_filter.1 hi).1
        have : i ∈ ({e, j} : Finset ι) := by
          have h' : ({e, i} : Finset ι) = {e, j} := h
          rw [← h']; simp
        rcases Finset.mem_insert.1 this with k | k
        · exact absurd (k ▸ hiS) he
        · exact Finset.mem_singleton.1 k
      rw [crossings, crossings, h1, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter h2), Finset.filter_image,
        Finset.card_image_of_injOn]
      · congr 2
        refine Finset.filter_congr fun i _ => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨x, hx, h0, hi0⟩
          obtain ⟨t, rfl⟩ := hγ1 x h0
          exact ⟨t, hx, hi0⟩
        · rintro ⟨t, ht, hi0⟩
          exact ⟨γ t, ht, hγ0 t, hi0⟩
      · refine h4.mono fun i hi => ?_
        rw [Finset.coe_filter] at hi ⊢
        obtain ⟨hiS, x, hx, h0⟩ := hi
        have h0e : f e x = 0 := h0 e (Finset.mem_insert_self _ _)
        obtain ⟨t, rfl⟩ := hγ1 x h0e
        exact ⟨hiS, t, hx, h0 i (by simp)⟩
    rw [cells_insert hD hC f S e he (hnc e heS), hmet, ih', hline', hcross,
      Finset.card_insert_of_notMem he]
    omega

theorem components_card {D : Set E} (hC : Convex ℝ D) (f : ι → E →ᵃ[ℝ] ℝ) (S : Finset ι) :
    Nat.card (ConnectedComponents ↥{x | x ∈ D ∧ ∀ i ∈ S, f i x ≠ 0}) = (cells D f S).card := by
  classical
  set U : Set E := {x | x ∈ D ∧ ∀ i ∈ S, f i x ≠ 0} with hU
  have hmemcell : ∀ x : U, (x : E) ∈ cell D f S (S.filter fun i => 0 < f i x) := by
    intro x
    exact ⟨x.2.1, fun i hi => ⟨x.2.2 i hi, by simp [hi]⟩⟩
  let sg : U → ↥(cells D f S) := fun x => ⟨S.filter fun i => 0 < f i x, by
    rw [cells, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.filter_subset _ _, x, hmemcell x⟩⟩
  letI : TopologicalSpace ↥(cells D f S) := ⊥
  haveI : DiscreteTopology ↥(cells D f S) := ⟨rfl⟩
  have hcont : Continuous sg := by
    refine (IsLocallyConstant.iff_exists_open sg).2 (fun x => ?_) |>.continuous
    set V := ⋂ i ∈ S, {y : U | (0 < f i y ↔ 0 < f i x)} with hV
    refine ⟨V, isOpen_biInter_finset fun i hi => ?_, ?_, fun y hy => ?_⟩
    · have hc : Continuous fun y : U => f i y :=
        (f i).continuous_of_finiteDimensional.comp continuous_subtype_val
      by_cases h : 0 < f i x
      · simp only [h, iff_true]
        exact isOpen_lt continuous_const hc
      · have e : {y : U | (0 < f i y ↔ 0 < f i x)} = {y : U | f i y < 0} := by
          ext y
          simp only [Set.mem_setOf_eq, h, iff_false, not_lt]
          exact ⟨fun k => lt_of_le_of_ne k (y.2.2 i hi), le_of_lt⟩
        rw [e]
        exact isOpen_lt hc continuous_const
    · simp [hV]
    · apply Subtype.ext
      refine Finset.filter_congr fun i hi => ?_
      exact Set.mem_iInter₂.1 hy i hi
  have hbij : Function.Bijective hcont.connectedComponentsLift := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      change sg x = sg y at hab
      have hσ : (S.filter fun i => 0 < f i x) = S.filter fun i => 0 < f i y :=
        congrArg Subtype.val hab
      set c := cell D f S (S.filter fun i => 0 < f i x) with hc
      have hsub : c ⊆ U := fun z hz => ⟨hz.1, fun i hi => (hz.2 i hi).1⟩
      have hpre : IsPreconnected (Subtype.val ⁻¹' c : Set U) := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
          Subtype.image_preimage_coe, Set.inter_eq_right.2 hsub]
        exact (cell_convex hC f S _).isPreconnected
      have hy : y ∈ (Subtype.val ⁻¹' c : Set U) := by
        change (y : E) ∈ c
        rw [hc, hσ]; exact hmemcell y
      have := hpre.subset_connectedComponent (x := x) (hmemcell x) hy
      rw [ConnectedComponents.coe_eq_coe]
      exact connectedComponent_eq this
    · rintro ⟨σ, hσ⟩
      rw [cells, Finset.mem_filter, Finset.mem_powerset] at hσ
      obtain ⟨hσS, x, hx⟩ := hσ
      have hxU : x ∈ U := ⟨hx.1, fun i hi => (hx.2 i hi).1⟩
      refine ⟨ConnectedComponents.mk ⟨x, hxU⟩, ?_⟩
      change sg ⟨x, hxU⟩ = _
      apply Subtype.ext
      ext i
      simp only [sg, Finset.mem_filter]
      exact ⟨fun h => (hx.2 i h.1).2.1 h.2, fun h => ⟨hσS h, (hx.2 i (hσS h)).2.2 h⟩⟩
  rw [Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

end Cells

/-! ### Chords of a circle -/

def disc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {x | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < r ^ 2}

theorem disc_open (c : ℝ × ℝ) (r : ℝ) : IsOpen (disc c r) :=
  isOpen_lt (by fun_prop) continuous_const

theorem combo_sq (x y c : ℝ × ℝ) (a b : ℝ) (h : a + b = 1) :
    ((a • x + b • y).1 - c.1) ^ 2 + ((a • x + b • y).2 - c.2) ^ 2
      = a * ((x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2) + b * ((y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2)
        - a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem disc_convex (c : ℝ × ℝ) (r : ℝ) : Convex ℝ (disc c r) := by
  intro x hx y hy a b ha hb hab
  simp only [disc, Set.mem_setOf_eq] at hx hy ⊢
  rw [combo_sq x y c a b hab]
  have h1 : 0 ≤ a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
  rcases eq_or_lt_of_le ha with h | h
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]; simpa using hy
  · have := mul_lt_mul_of_pos_left hx h
    have := mul_le_mul_of_nonneg_left hy.le hb
    have e : a * r ^ 2 + b * r ^ 2 = r ^ 2 := by rw [← add_mul, hab, one_mul]
    linarith

/-- The affine function that vanishes on the line through `p` and `q`. -/
def side (p q : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ where
  toFun x := (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1)
  linear := (q.1 - p.1) • LinearMap.snd ℝ ℝ ℝ - (q.2 - p.2) • LinearMap.fst ℝ ℝ ℝ
  map_vadd' x v := by
    simp [vadd_eq_add]
    ring

theorem side_apply (p q x : ℝ × ℝ) :
    side p q x = (q.1 - p.1) * (x.2 - p.2) - (q.2 - p.2) * (x.1 - p.1) := rfl

theorem side_linear (p q v : ℝ × ℝ) :
    (side p q).linear v = (q.1 - p.1) * v.2 - (q.2 - p.2) * v.1 := rfl

theorem side_left (p q : ℝ × ℝ) : side p q p = 0 := by simp [side_apply]

theorem side_right (p q : ℝ × ℝ) : side p q q = 0 := by rw [side_apply]; ring

theorem side_line (p q : ℝ × ℝ) (t : ℝ) : side p q (AffineMap.lineMap p q t) = 0 := by
  rw [AffineMap.apply_lineMap, side_left, side_right]; simp

theorem sq_pos_of_ne {p q : ℝ × ℝ} (h : p ≠ q) : 0 < (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
  rcases eq_or_ne p.1 q.1 with h1 | h1
  · have h2 : q.2 - p.2 ≠ 0 := sub_ne_zero.2 fun k => h (Prod.ext h1 k.symm)
    positivity
  · have h2 : q.1 - p.1 ≠ 0 := sub_ne_zero.2 h1.symm
    positivity

theorem side_zero {p q : ℝ × ℝ} (h : p ≠ q) (x : ℝ × ℝ) (hx : side p q x = 0) :
    ∃ t : ℝ, AffineMap.lineMap p q t = x := by
  have hN := sq_pos_of_ne h
  refine ⟨((q.1 - p.1) * (x.1 - p.1) + (q.2 - p.2) * (x.2 - p.2))
    / ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2), ?_⟩
  rw [side_apply] at hx
  rw [AffineMap.lineMap_apply_module]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    linear_combination (q.2 - p.2) * hx
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination (-(q.1 - p.1)) * hx

theorem side_nonconst {p q : ℝ × ℝ} (h : p ≠ q) : ∃ v, (side p q).linear v ≠ 0 := by
  refine ⟨(-(q.2 - p.2), q.1 - p.1), ?_⟩
  rw [side_linear]
  have := sq_pos_of_ne h
  intro k
  simp only at k
  nlinarith

theorem line_mem_disc {c p q : ℝ × ℝ} {r : ℝ} (h : p ≠ q)
    (hp : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = r ^ 2)
    (hq : (q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2 = r ^ 2) (t : ℝ) :
    AffineMap.lineMap p q t ∈ disc c r ↔ 0 < t ∧ t < 1 := by
  have hN : 0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := sq_pos_of_ne h.symm
  have e : AffineMap.lineMap p q t = (1 - t) • p + t • q := AffineMap.lineMap_apply_module _ _ _
  simp only [disc, Set.mem_setOf_eq]
  rw [e, combo_sq p q c (1 - t) t (by ring), hp, hq]
  have e2 : (1 - t) * r ^ 2 + t * r ^ 2 = r ^ 2 := by ring
  rw [e2, sub_lt_self_iff, mul_pos_iff_of_pos_right hN, mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, by linarith⟩
    · linarith
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨by linarith, h1⟩

theorem sine_id (a b g : ℝ) :
    (Real.cos b - Real.cos a) * (Real.sin g - Real.sin a)
      - (Real.sin b - Real.sin a) * (Real.cos g - Real.cos a)
    = 4 * Real.sin ((b - a) / 2) * Real.sin ((g - a) / 2) * Real.sin ((g - b) / 2) := by
  obtain ⟨x, hx⟩ : ∃ x, x = (b - a) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (g - b) / 2 := ⟨_, rfl⟩
  have e : (Real.cos b - Real.cos a) * (Real.sin g - Real.sin a)
      - (Real.sin b - Real.sin a) * (Real.cos g - Real.cos a)
      = Real.sin (2 * y) + Real.sin (2 * x) - Real.sin (2 * x + 2 * y) := by
    rw [show 2 * x + 2 * y = g - a by rw [hx, hy]; ring, show 2 * y = g - b by rw [hy]; ring,
      show 2 * x = b - a by rw [hx]; ring]
    simp only [Real.sin_sub]
    ring
  rw [e, ← hx, ← hy, show (g - a) / 2 = x + y by rw [hx, hy]; ring]
  simp only [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  linear_combination (-(2 * Real.sin y * Real.cos y)) * h1 - (2 * Real.sin x * Real.cos x) * h2

open Classical in
/-- The count for points listed in the order of their angles. -/
theorem regions_sorted (n : ℕ) (c : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (θ : Fin n → ℝ)
    (hθ : StrictMono θ) (hrange : ∀ i j, θ j - θ i < 2 * Real.pi)
    (Q : Fin n → ℝ × ℝ) (hQ : ∀ i, Q i = (c.1 + r * Real.cos (θ i), c.2 + r * Real.sin (θ i)))
    (hno : ∀ x ∈ disc c r, ∀ i j k l m p : Fin n, i < j → k < l → m < p →
      x ∈ segment ℝ (Q i) (Q j) → x ∈ segment ℝ (Q k) (Q l) → x ∈ segment ℝ (Q m) (Q p) →
      (i, j) = (k, l) ∨ (i, j) = (m, p) ∨ (k, l) = (m, p)) :
    Nat.card (ConnectedComponents
      ↥(disc c r \ ⋃ i, ⋃ j, ⋃ _ : i ≠ j, segment ℝ (Q i) (Q j)))
      = 1 + n.choose 2 + n.choose 4 := by
  have hcirc : ∀ i, ((Q i).1 - c.1) ^ 2 + ((Q i).2 - c.2) ^ 2 = r ^ 2 := by
    intro i
    rw [hQ]
    simp only [add_sub_cancel_left]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ i)
  set S : Finset (Fin n × Fin n) := Finset.univ.filter fun e => e.1 < e.2 with hSdef
  set f : Fin n × Fin n → (ℝ × ℝ) →ᵃ[ℝ] ℝ := fun e => side (Q e.1) (Q e.2) with hf
  have hS : ∀ e, e ∈ S ↔ e.1 < e.2 := by intro e; simp [hSdef]
  -- orientation
  have hsin : ∀ i j : Fin n, i < j → 0 < Real.sin ((θ j - θ i) / 2) := by
    intro i j h
    have h1 := hθ h
    have h2 := hrange i j
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hor : ∀ i j m, f (i, j) (Q m) = r ^ 2 * (4 * Real.sin ((θ j - θ i) / 2)
      * Real.sin ((θ m - θ i) / 2) * Real.sin ((θ m - θ j) / 2)) := by
    intro i j m
    rw [← sine_id]
    simp only [hf, side_apply, hQ]
    ring
  have hr2 : 0 < r ^ 2 := by positivity
  have hflip : ∀ x : ℝ, Real.sin (-x / 2) = -Real.sin (x / 2) := by
    intro x; rw [neg_div, Real.sin_neg]
  have hpos : ∀ i j m, i < j → (m < i ∨ j < m) → 0 < f (i, j) (Q m) := by
    intro i j m hij hm
    rw [hor]
    refine mul_pos hr2 ?_
    have a := hsin i j hij
    rcases hm with h | h
    · have b := hsin m i h
      have d := hsin m j (h.trans hij)
      rw [show θ m - θ i = -(θ i - θ m) by ring, show θ m - θ j = -(θ j - θ m) by ring,
        hflip, hflip]
      nlinarith [mul_pos (mul_pos a b) d]
    · have b := hsin i m (hij.trans h)
      have d := hsin j m h
      nlinarith [mul_pos (mul_pos a b) d]
  have hneg : ∀ i j m, i < m → m < j → f (i, j) (Q m) < 0 := by
    intro i j m h1 h2
    rw [hor]
    refine mul_neg_of_pos_of_neg hr2 ?_
    have a := hsin i j (h1.trans h2)
    have b := hsin i m h1
    have d := hsin m j h2
    rw [show θ m - θ j = -(θ j - θ m) by ring, hflip]
    nlinarith [mul_pos (mul_pos a b) d]
  have hne0 : ∀ i j m, i < j → m ≠ i → m ≠ j → f (i, j) (Q m) ≠ 0 := by
    intro i j m hij h1 h2
    rcases lt_or_gt_of_ne h1 with h | h
    · exact (hpos i j m hij (Or.inl h)).ne'
    · rcases lt_or_gt_of_ne h2 with k | k
      · exact (hneg i j m h k).ne
      · exact (hpos i j m hij (Or.inr k)).ne'
  have hQne : ∀ i j, i < j → Q i ≠ Q j := by
    intro i j hij h
    obtain ⟨m, hm1, hm2⟩ : ∃ m, m = j ∧ Q m = Q i := ⟨j, rfl, h.symm⟩
    have e1 : (Q j).1 = (Q i).1 := by rw [← h]
    have e2 : (Q j).2 = (Q i).2 := by rw [← h]
    rw [hQ, hQ] at e1 e2
    simp only [add_right_inj] at e1 e2
    have c1 := mul_left_cancel₀ hr.ne' e1
    have s1 := mul_left_cancel₀ hr.ne' e2
    have : Real.cos (θ j - θ i) = 1 := by
      rw [Real.cos_sub, c1, s1]
      linear_combination Real.sin_sq_add_cos_sq (θ i)
    have h0 := (Real.cos_eq_one_iff_of_lt_of_lt (x := θ j - θ i)
      (by have := hθ hij; have := Real.pi_pos; linarith) (hrange i j)).1 this
    have := hθ hij
    linarith
  -- chords are the lines inside the disc
  have hseg : ∀ i j, i < j → ∀ x ∈ disc c r, (x ∈ segment ℝ (Q i) (Q j) ↔ f (i, j) x = 0) := by
    intro i j hij x hx
    rw [segment_eq_image_lineMap]
    constructor
    · rintro ⟨t, -, rfl⟩
      exact side_line _ _ _
    · intro h
      obtain ⟨t, rfl⟩ := side_zero (hQne i j hij) x h
      obtain ⟨h1, h2⟩ := (line_mem_disc (hQne i j hij) (hcirc i) (hcirc j) t).1 hx
      exact ⟨t, ⟨h1.le, h2.le⟩, rfl⟩
  have hU : (disc c r \ ⋃ i, ⋃ j, ⋃ _ : i ≠ j, segment ℝ (Q i) (Q j))
      = {x | x ∈ disc c r ∧ ∀ e ∈ S, f e x ≠ 0} := by
    ext x
    simp only [Set.mem_diff, Set.mem_iUnion, not_exists, Set.mem_setOf_eq]
    refine and_congr_right fun hx => ⟨fun h e he k => ?_, fun h i j hij k => ?_⟩
    · have he' := (hS e).1 he
      exact h e.1 e.2 he'.ne ((hseg _ _ he' x hx).2 k)
    · rcases lt_or_gt_of_ne hij with l | l
      · exact h (i, j) ((hS _).2 l) ((hseg _ _ l x hx).1 k)
      · rw [segment_symm] at k
        exact h (j, i) ((hS _).2 l) ((hseg _ _ l x hx).1 k)
  have hne : (disc c r).Nonempty := ⟨c, by simp [disc]; positivity⟩
  have hplane : (cells (disc c r) f S).card = 1 + S.card + (crossings (disc c r) f S).card := by
    refine cells_plane (disc_open c r) (disc_convex c r) hne f S (fun e he x _ => ?_)
      (fun e he => ?_) (fun e he e' he' hee γ hγ1 hγ0 h => ?_) (fun a ha b hb d hd x hx h1 h2 h3 => ?_)
    · exact side_nonconst (hQne _ _ ((hS e).1 he))
    · have he1 := (hS e).1 he
      refine ⟨AffineMap.lineMap (Q e.1) (Q e.2), side_line _ _,
        fun x hx => side_zero (hQne _ _ he1) x hx, 1 / 2, ?_⟩
      exact (line_mem_disc (hQne _ _ he1) (hcirc _) (hcirc _) _).2 (by norm_num)
    · have he1 := (hS e).1 he
      have he2 := (hS e').1 he'
      have hon : ∀ m, f e (Q m) = 0 → f e' (Q m) = 0 := by
        intro m hm
        obtain ⟨t, ht⟩ := hγ1 _ hm
        rw [← ht]; exact h t
      have h1 : e.1 = e'.1 ∨ e.1 = e'.2 := by
        by_contra k
        push_neg at k
        exact hne0 e'.1 e'.2 e.1 he2 k.1 k.2 (hon _ (side_left _ _))
      have h2 : e.2 = e'.1 ∨ e.2 = e'.2 := by
        by_contra k
        push_neg at k
        exact hne0 e'.1 e'.2 e.2 he2 k.1 k.2 (hon _ (side_right _ _))
      apply hee
      apply Prod.ext <;> omega
    · exact hno x hx a.1 a.2 b.1 b.2 d.1 d.2 ((hS _).1 ha) ((hS _).1 hb) ((hS _).1 hd)
        ((hseg _ _ ((hS _).1 ha) x hx).2 h1) ((hseg _ _ ((hS _).1 hb) x hx).2 h2)
        ((hseg _ _ ((hS _).1 hd) x hx).2 h3)
  have hScard : S.card = n.choose 2 := by
    have : S.card = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
      refine Finset.card_bij (fun e _ => {e.1, e.2}) (fun e he => ?_) (fun a ha b hb h => ?_)
        (fun T hT => ?_)
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair ((hS e).1 he).ne⟩
      · have ha' := (hS a).1 ha
        have hb' := (hS b).1 hb
        have h1 : a.1 ∈ ({b.1, b.2} : Finset (Fin n)) := h ▸ by simp
        have h2 : a.2 ∈ ({b.1, b.2} : Finset (Fin n)) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        apply Prod.ext <;> omega
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hT).2
        rcases lt_or_gt_of_ne hxy with h | h
        · exact ⟨(x, y), (hS _).2 h, rfl⟩
        · exact ⟨(y, x), (hS _).2 h, Finset.pair_comm _ _⟩
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- when two chords cross
  have hcross : ∀ i j k l : Fin n, i < j → k < l → (i, j) ≠ (k, l) →
      ((∃ x ∈ disc c r, f (i, j) x = 0 ∧ f (k, l) x = 0) ↔
        (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j)) := by
    intro i j k l hij hkl hd
    constructor
    · rintro ⟨x, hx, h1, h2⟩
      have hx2 := (hseg k l hkl x hx).2 h2
      rw [segment_eq_image_lineMap] at hx2
      obtain ⟨t, -, rfl⟩ := hx2
      obtain ⟨t0, t1⟩ := (line_mem_disc (hQne k l hkl) (hcirc k) (hcirc l) t).1 hx
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module] at h1
      simp only [smul_eq_mul] at h1
      -- neither end of the second chord is an end of the first
      have key : ∀ m m' : Fin n, i < j → (m = i ∨ m = j) → f (i, j) (Q m) = 0 := by
        intro m _ _ hm
        rcases hm with rfl | rfl
        · exact side_left _ _
        · exact side_right _ _
      have hk : k ≠ i ∧ k ≠ j := by
        by_contra hc
        have hc' : k = i ∨ k = j := by
          by_contra h
          exact hc (not_or.1 h)
        rw [key k k hij hc', mul_zero, zero_add] at h1
        have h3 : f (i, j) (Q l) = 0 := by
          rcases mul_eq_zero.1 h1 with h | h
          · exact absurd h t0.ne'
          · exact h
        have hl : l = i ∨ l = j := by
          by_contra h
          exact hne0 i j l hij (not_or.1 h).1 (not_or.1 h).2 h3
        apply hd
        apply Prod.ext <;> (dsimp; omega)
      have hl : l ≠ i ∧ l ≠ j := by
        by_contra hc
        have hc' : l = i ∨ l = j := by
          by_contra h
          exact hc (not_or.1 h)
        rw [key l l hij hc', mul_zero, add_zero] at h1
        rcases mul_eq_zero.1 h1 with h | h
        · linarith
        · exact hne0 i j k hij hk.1 hk.2 h
      have h1t : 0 < 1 - t := by linarith
      have hIk : (i < k ∧ k < j) ∨ (k < i ∨ j < k) := by omega
      have hIl : (i < l ∧ l < j) ∨ (l < i ∨ j < l) := by omega
      rcases hIk with a | a <;> rcases hIl with b | b
      · have u := hneg i j k a.1 a.2
        have v := hneg i j l b.1 b.2
        have := mul_neg_of_pos_of_neg h1t u
        have := mul_neg_of_pos_of_neg t0 v
        linarith
      · omega
      · omega
      · have u := hpos i j k hij a
        have v := hpos i j l hij b
        have := mul_pos h1t u
        have := mul_pos t0 v
        linarith
    · intro h
      obtain ⟨y, z, hy, hz, hyz⟩ : ∃ y z : Fin n, (y = k ∧ z = l ∨ y = l ∧ z = k) ∧
          (i < y ∧ y < j) ∧ (z < i ∨ j < z) := by
        rcases h with ⟨a, b, d⟩ | ⟨a, b, d⟩
        · exact ⟨k, l, Or.inl ⟨rfl, rfl⟩, ⟨a, b⟩, Or.inr d⟩
        · exact ⟨l, k, Or.inr ⟨rfl, rfl⟩, ⟨b, d⟩, Or.inl a⟩
      have u := hneg i j y hz.1 hz.2
      have v := hpos i j z hij hyz
      set t := f (i, j) (Q k) / (f (i, j) (Q k) - f (i, j) (Q l)) with ht
      have htr : 0 < t ∧ t < 1 ∧ (1 - t) * f (i, j) (Q k) + t * f (i, j) (Q l) = 0 := by
        have hd' : f (i, j) (Q k) - f (i, j) (Q l) ≠ 0 := by
          rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro hc <;> linarith
        refine ⟨?_, ?_, ?_⟩
        · rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact div_pos_of_neg_of_neg u (by linarith)
          · exact div_pos v (by linarith)
        · have e : 1 - t = -f (i, j) (Q l) / (f (i, j) (Q k) - f (i, j) (Q l)) := by
            rw [ht]; field_simp; ring
          have : 0 < 1 - t := by
            rw [e]
            rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
            · exact div_pos (by linarith) (by linarith)
          linarith
        · rw [ht]; field_simp; ring
      obtain ⟨t0, t1, te⟩ := htr
      refine ⟨AffineMap.lineMap (Q k) (Q l) t,
        (line_mem_disc (hQne k l hkl) (hcirc k) (hcirc l) t).2 ⟨t0, t1⟩, ?_, side_line _ _ _⟩
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simpa only [smul_eq_mul] using te
  have hXcard : (crossings (disc c r) f S).card = n.choose 4 := by
    have h4 : ((Finset.univ : Finset (Fin n)).powersetCard 4).card
        = (crossings (disc c r) f S).card := by
      let o : (A : Finset (Fin n)) → A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4 →
          Fin 4 → Fin n :=
        fun A hA => A.orderEmbOfFin (Finset.mem_powersetCard.1 hA).2
      have omono : ∀ A hA, StrictMono (o A hA) := fun A hA =>
        (A.orderEmbOfFin _).strictMono
      have oimg : ∀ A hA, A = {o A hA 0, o A hA 1, o A hA 2, o A hA 3} := by
        intro A hA
        have h := Finset.image_orderEmbOfFin_univ A (Finset.mem_powersetCard.1 hA).2
        have u : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
        rw [u] at h
        simp only [Finset.image_insert, Finset.image_singleton] at h
        exact h.symm
      refine Finset.card_bij (fun A hA => {(o A hA 0, o A hA 2), (o A hA 1, o A hA 3)})
        (fun A hA => ?_) (fun A hA B hB h => ?_) (fun T hT => ?_)
      · have m := omono A hA
        have h01 : o A hA 0 < o A hA 1 := m (by decide)
        have h12 : o A hA 1 < o A hA 2 := m (by decide)
        have h23 : o A hA 2 < o A hA 3 := m (by decide)
        have h02 := h01.trans h12
        have h13 := h12.trans h23
        have hd : (o A hA 0, o A hA 2) ≠ (o A hA 1, o A hA 3) :=
          fun k => h01.ne (Prod.ext_iff.1 k).1
        rw [crossings, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, Finset.card_pair hd⟩, ?_⟩
        · intro e he
          rcases Finset.mem_insert.1 he with rfl | he
          · exact (hS _).2 h02
          · rw [Finset.mem_singleton] at he
            subst he
            exact (hS _).2 h13
        · obtain ⟨x, hx, a, b⟩ := (hcross _ _ _ _ h02 h13 hd).2 (Or.inl ⟨h01, h12, h23⟩)
          refine ⟨x, hx, fun e he => ?_⟩
          rcases Finset.mem_insert.1 he with rfl | he
          · exact a
          · rw [Finset.mem_singleton] at he
            subst he
            exact b
      · have e := congrArg (fun T : Finset (Fin n × Fin n) =>
          T.biUnion fun e => ({e.1, e.2} : Finset (Fin n))) h
        simp only [Finset.biUnion_insert, Finset.singleton_biUnion] at e
        have u : ∀ a b d g : Fin n, ({a, d} ∪ {b, g} : Finset (Fin n)) = {a, b, d, g} := by
          intro a b d g
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [u, u, ← oimg A hA, ← oimg B hB] at e
        exact e
      · rw [crossings, Finset.mem_filter, Finset.mem_powersetCard] at hT
        obtain ⟨⟨hTS, hT2⟩, x, hx, h0⟩ := hT
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT2
        have ha := (hS a).1 (hTS (by simp))
        have hb := (hS b).1 (hTS (by simp))
        have hc := (hcross a.1 a.2 b.1 b.2 ha hb hab).1
          ⟨x, hx, h0 a (by simp), h0 b (by simp)⟩
        have build : ∀ p q s u : Fin n, p < q → q < s → s < u →
            ∃ (A : Finset (Fin n)) (hA : A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4),
              ({(o A hA 0, o A hA 2), (o A hA 1, o A hA 3)} : Finset (Fin n × Fin n))
                = {(p, s), (q, u)} := by
          intro p q s u h1 h2 h3
          set w : Fin 4 → Fin n := ![p, q, s, u] with hw
          have wm : StrictMono w := by
            rw [Fin.strictMono_iff_lt_succ]
            intro i
            fin_cases i
            · exact h1
            · exact h2
            · exact h3
          set A : Finset (Fin n) := Finset.univ.image w with hAdef
          have hA : A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4 := by
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.subset_univ _, ?_⟩
            rw [hAdef, Finset.card_image_of_injective _ wm.injective]
            rfl
          have e : w = o A hA := Finset.orderEmbOfFin_unique _
            (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) wm
          refine ⟨A, hA, ?_⟩
          rw [← e]
          rfl
        rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · obtain ⟨A, hA, e⟩ := build a.1 b.1 a.2 b.2 h1 h2 h3
          exact ⟨A, hA, e⟩
        · obtain ⟨A, hA, e⟩ := build b.1 a.1 b.2 a.2 h1 h2 h3
          exact ⟨A, hA, e.trans (Finset.pair_comm _ _)⟩
    rw [← h4, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hU, components_card (disc_convex c r) f S, hplane, hScard, hXcard]

theorem sum_choose_five (m : ℕ) :
    1 + (m + 1).choose 2 + (m + 1).choose 4 = ∑ k ∈ Finset.range 5, m.choose k := by
  rw [Nat.choose_succ_succ' m 1, Nat.choose_succ_succ' m 3]
  simp [Finset.sum_range_succ]
  omega

/-- Claim `regions`. -/
theorem regions (n : ℕ) (hn : 1 ≤ n) (c : ℝ × ℝ) (r : ℝ) (hr : 0 < r)
    (Q : Fin n → ℝ × ℝ) (hQ : Function.Injective Q)
    (hcirc : ∀ i, ((Q i).1 - c.1) ^ 2 + ((Q i).2 - c.2) ^ 2 = r ^ 2)
    (hno : ∀ x ∈ disc c r, ∀ i j k l m p : Fin n, i < j → k < l → m < p →
      x ∈ segment ℝ (Q i) (Q j) → x ∈ segment ℝ (Q k) (Q l) → x ∈ segment ℝ (Q m) (Q p) →
      s(i, j) = s(k, l) ∨ s(i, j) = s(m, p) ∨ s(k, l) = s(m, p)) :
    Nat.card (ConnectedComponents
      ↥(disc c r \ ⋃ i, ⋃ j, ⋃ _ : i ≠ j, segment ℝ (Q i) (Q j)))
      = 1 + n.choose 2 + n.choose 4 ∧
    1 + n.choose 2 + n.choose 4 = ∑ k ∈ Finset.range 5, (n - 1).choose k := by
  refine ⟨?_, ?_⟩
  swap
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact sum_choose_five m
  set z : Fin n → ℂ := fun i => ⟨((Q i).1 - c.1) / r, ((Q i).2 - c.2) / r⟩ with hz
  have hznorm : ∀ i, ‖z i‖ = 1 := by
    intro i
    have h : Complex.normSq (z i) = 1 := by
      rw [Complex.normSq_apply]
      simp only [hz]
      field_simp
      linear_combination hcirc i
    rw [Complex.norm_def, h, Real.sqrt_one]
  have hQz : ∀ i, Q i = (c.1 + r * Real.cos (z i).arg, c.2 + r * Real.sin (z i).arg) := by
    intro i
    have h1 := Complex.norm_mul_cos_arg (z i)
    have h2 := Complex.norm_mul_sin_arg (z i)
    rw [hznorm, one_mul] at h1 h2
    rw [h1, h2]
    ext <;> simp only [hz] <;> field_simp <;> ring
  have hinj : Function.Injective fun i => (z i).arg := by
    intro i j h
    apply hQ
    rw [hQz i, hQz j]
    simp only at h
    rw [h]
  set e := Tuple.sort (fun i => (z i).arg) with he
  set θ : Fin n → ℝ := fun i => (z (e i)).arg with hθ
  have hmono : StrictMono θ :=
    (Tuple.monotone_sort (fun i => (z i).arg)).strictMono_of_injective (hinj.comp e.injective)
  have hU : (⋃ i, ⋃ j, ⋃ _ : i ≠ j, segment ℝ (Q i) (Q j))
      = ⋃ i, ⋃ j, ⋃ _ : i ≠ j, segment ℝ (Q (e i)) (Q (e j)) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, j, h, hx⟩
      exact ⟨e.symm i, e.symm j, e.symm.injective.ne h, by simpa using hx⟩
    · rintro ⟨i, j, h, hx⟩
      exact ⟨e i, e j, e.injective.ne h, hx⟩
  rw [hU]
  refine regions_sorted n c r hr θ hmono (fun i j => ?_) (fun i => Q (e i)) (fun i => hQz (e i))
    (fun x hx i j k l m p hij hkl hmp h1 h2 h3 => ?_)
  · have a := (z (e j)).arg_le_pi
    have b := (z (e i)).neg_pi_lt_arg
    simp only [hθ]
    linarith
  · have key : ∀ a b : Fin n, a < b → x ∈ segment ℝ (Q (e a)) (Q (e b)) →
        ∃ a' b', a' < b' ∧ s(a', b') = s(e a, e b) ∧ x ∈ segment ℝ (Q a') (Q b') := by
      intro a b hab hx
      rcases lt_or_gt_of_ne (e.injective.ne hab.ne) with h | h
      · exact ⟨_, _, h, rfl, hx⟩
      · exact ⟨_, _, h, Sym2.eq_swap, by rwa [segment_symm]⟩
    obtain ⟨i', j', a1, a2, a3⟩ := key i j hij h1
    obtain ⟨k', l', b1, b2, b3⟩ := key k l hkl h2
    obtain ⟨m', p', d1, d2, d3⟩ := key m p hmp h3
    have back : ∀ a b a' b' : Fin n, a < b → a' < b' → s(e a, e b) = s(e a', e b') →
        (a, b) = (a', b') := by
      intro a b a' b' h h' k
      have k' : s(a, b) = s(a', b') :=
        Sym2.map.injective e.injective (by simpa only [Sym2.map_mk] using k)
      rcases Sym2.eq_iff.1 k' with ⟨u, v⟩ | ⟨u, v⟩
      · rw [u, v]
      · omega
    rcases hno x hx i' j' k' l' m' p' a1 b1 d1 a3 b3 d3 with h | h | h
    · rw [a2, b2] at h
      exact Or.inl (back _ _ _ _ hij hkl h)
    · rw [a2, d2] at h
      exact Or.inr (Or.inl (back _ _ _ _ hij hmp h))
    · rw [b2, d2] at h
      exact Or.inr (Or.inr (back _ _ _ _ hkl hmp h))

end Arche.Lessons.Claims.P3082B01
