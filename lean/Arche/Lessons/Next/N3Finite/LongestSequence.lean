import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic

/-! The longest sequence with a short rule: linear recurrences over a finite field. -/

namespace Arche.Lessons.Next.N3Finite.LongestSequence

open Polynomial

universe u v

section Rule

variable {F : Type u} [Field F] {n : ℕ}

/-- `u` follows the rule `u (k+n) = c (n-1) u (k+n-1) + ⋯ + c 1 u (k+1) + c 0 u k`. -/
def Follows (c : Fin n → F) (u : ℕ → F) : Prop :=
  ∀ k, u (k + n) = ∑ i : Fin n, c i * u (k + i)

/-- The polynomial `X ^ n - c (n-1) X ^ (n-1) - ⋯ - c 0` of the rule. -/
noncomputable def rulePoly (c : Fin n → F) : F[X] :=
  X ^ n - ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

/-- The window `(u k, …, u (k+n-1))`. -/
def window (n : ℕ) (u : ℕ → F) (k : ℕ) : Fin n → F := fun i => u (k + i)

/-- `a` generates the group of the nonzero elements of `K`. -/
def Generates {K : Type v} [Field K] (a : K) : Prop :=
  ∃ g : Kˣ, (g : K) = a ∧ ∀ x : Kˣ, x ∈ Subgroup.zpowers g

/-- `r` is the least period of `u`. -/
def LeastPeriod (u : ℕ → F) (r : ℕ) : Prop :=
  IsLeast {r : ℕ | 1 ≤ r ∧ ∀ k, u (k + r) = u k} r

/-! ### Step 1 -/

/-- The map that takes each window to the next one. -/
def next (c : Fin n → F) (w : Fin n → F) : Fin n → F := fun i =>
  if h : (i : ℕ) + 1 < n then w ⟨i + 1, h⟩ else ∑ j, c j * w j

theorem next_window {c : Fin n → F} {u : ℕ → F} (hu : Follows c u) (k : ℕ) :
    next c (window n u k) = window n u (k + 1) := by
  funext i
  unfold next window
  split_ifs with h
  · exact congrArg u (by simp; omega)
  · rw [← hu k]
    exact congrArg u (by have := i.2; omega)

theorem window_iterate {c : Fin n → F} {u : ℕ → F} (hu : Follows c u) (k : ℕ) :
    window n u k = (next c)^[k] (window n u 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, next_window hu]

/-- The first `n` terms determine the sequence. -/
theorem eq_of_window [NeZero n] {c : Fin n → F} {u v : ℕ → F} (hu : Follows c u)
    (hv : Follows c v) (h : window n u 0 = window n v 0) : u = v := by
  funext k
  have := (window_iterate hu k).trans ((congrArg _ h).trans (window_iterate hv k).symm)
  simpa [window] using congrFun this 0

variable [NeZero n]

/-- Since `c 0 ≠ 0`, one can calculate a window from the next one. -/
theorem next_injective {c : Fin n → F} (hc : c 0 ≠ 0) : Function.Injective (next c) := by
  intro w w' h
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have tail : ∀ i : Fin n, i ≠ 0 → w i = w' i := by
    intro i hi
    have hi' : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext (by simpa using e))
    have := congrFun h ⟨i - 1, by omega⟩
    have e : (i : ℕ) - 1 + 1 = i := by omega
    simpa [next, e] using this
  have last := congrFun h ⟨n - 1, by omega⟩
  have e : ¬ (n - 1 + 1 < n) := by omega
  simp only [next, e, dite_false] at last
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)),
    Finset.sum_congr rfl (fun i hi => by rw [tail i (Finset.ne_of_mem_erase hi)])] at last
  have h0 : w 0 = w' 0 := mul_left_cancel₀ hc (add_right_cancel last)
  funext i
  by_cases hi : i = 0
  · rw [hi, h0]
  · exact tail i hi

omit [NeZero n] in
theorem next_zero (c : Fin n → F) : next c 0 = 0 := by
  funext i
  simp [next]

theorem iterate_ne_zero {c : Fin n → F} (hc : c 0 ≠ 0) {w : Fin n → F} (hw : w ≠ 0) (k : ℕ) :
    (next c)^[k] w ≠ 0 := by
  intro h
  apply hw
  apply (next_injective hc).iterate k
  rw [h, Function.iterate_fixed (next_zero c)]

theorem window_ne_zero {c : Fin n → F} (hc : c 0 ≠ 0) {u : ℕ → F} (hu : Follows c u)
    (h0 : ∃ k, u k ≠ 0) (k : ℕ) : window n u k ≠ 0 := by
  rw [window_iterate hu]
  refine iterate_ne_zero hc (fun h => ?_) k
  obtain ⟨m, hm⟩ := h0
  have := window_iterate hu m
  rw [h, Function.iterate_fixed (next_zero c)] at this
  exact hm (by simpa [window] using congrFun this 0)

/-- If two windows are equal, the sequence repeats after the difference of the places. -/
theorem repeats {c : Fin n → F} (hc : c 0 ≠ 0) {u : ℕ → F} (hu : Follows c u) {k l : ℕ}
    (hkl : k < l) (h : window n u k = window n u l) (m : ℕ) : u (m + (l - k)) = u m := by
  rw [window_iterate hu k, window_iterate hu l] at h
  have h1 : window n u 0 = (next c)^[l - k] (window n u 0) := by
    apply (next_injective hc).iterate k
    rw [h, ← Function.iterate_add_apply]
    congr 1
    omega
  have h2 : window n u (m + (l - k)) = window n u m := by
    rw [window_iterate hu (m + (l - k)), Function.iterate_add_apply, ← h1, ← window_iterate hu]
  simpa [window] using congrFun h2 0

omit [NeZero n] in
theorem card_nonzero [Fintype F] [DecidableEq F] :
    (Finset.univ.filter fun v : Fin n → F => v ≠ 0).card = Nat.card F ^ n - 1 := by
  rw [Finset.filter_ne' Finset.univ (0 : Fin n → F), Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem two_le_pow [Finite F] : 2 ≤ Nat.card F ^ n :=
  (Finite.one_lt_card (α := F)).trans_le (Nat.le_self_pow (NeZero.ne n) _)

theorem returns [Finite F] {c : Fin n → F} (hc : c 0 ≠ 0) {u : ℕ → F} (hu : Follows c u) :
    ∃ r, 1 ≤ r ∧ r ≤ Nat.card F ^ n - 1 ∧ ∀ k, u (k + r) = u k := by
  classical
  have := Fintype.ofFinite F
  have h2 := two_le_pow (F := F) (n := n)
  by_cases h0 : ∃ k, u k ≠ 0
  · obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (Nat.card F ^ n)) (t := Finset.univ.filter fun v : Fin n → F => v ≠ 0)
      (f := window n u) (by rw [card_nonzero, Finset.card_range]; omega)
      (fun k _ => by simpa using window_ne_zero hc hu h0 k)
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, by omega, repeats hc hu h e⟩
    · exact ⟨i - j, by omega, by omega, repeats hc hu h e.symm⟩
  · push Not at h0
    exact ⟨1, le_rfl, by omega, fun k => by rw [h0, h0]⟩

/-! ### Step 2 -/

omit [NeZero n] in
theorem rulePoly_monic (c : Fin n → F) : (rulePoly c).Monic :=
  monic_X_pow_sub (degree_sum_fin_lt c)

omit [NeZero n] in
theorem rulePoly_natDegree (c : Fin n → F) : (rulePoly c).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  rw [rulePoly, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact degree_sum_fin_lt c

omit [NeZero n] in
theorem root_pow (c : Fin n → F) : AdjoinRoot.root (rulePoly c) ^ n =
    ∑ i : Fin n, c i • AdjoinRoot.root (rulePoly c) ^ (i : ℕ) := by
  have h : AdjoinRoot.mk (rulePoly c) (rulePoly c) = 0 := AdjoinRoot.mk_self
  conv at h => lhs; arg 2; rw [rulePoly]
  rw [map_sub, map_pow, map_sum, sub_eq_zero] at h
  rw [AdjoinRoot.mk_X] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, Algebra.smul_def]
  rfl

omit [NeZero n] in
theorem follows_linear (c : Fin n → F) (l : AdjoinRoot (rulePoly c) →ₗ[F] F) :
    Follows c fun k => l (AdjoinRoot.root (rulePoly c) ^ k) := by
  intro k
  simp only
  rw [pow_add, root_pow, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, ← pow_add, smul_eq_mul]

/-- The powers `1, a, …, a ^ (n-1)` form a basis. -/
noncomputable def powers (c : Fin n → F) : Module.Basis (Fin n) F (AdjoinRoot (rulePoly c)) :=
  (AdjoinRoot.powerBasis (rulePoly_monic c).ne_zero).basis.reindex
    (finCongr (rulePoly_natDegree c))

omit [NeZero n] in
theorem powers_apply (c : Fin n → F) (i : Fin n) :
    powers c i = AdjoinRoot.root (rulePoly c) ^ (i : ℕ) := by
  rw [powers, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

theorem linear_form (c : Fin n → F) {u : ℕ → F} (hu : Follows c u) :
    ∃! l : AdjoinRoot (rulePoly c) →ₗ[F] F, ∀ k, u k = l (AdjoinRoot.root (rulePoly c) ^ k) := by
  refine ⟨(powers c).constr F fun i => u i, ?_, ?_⟩
  · refine congrFun (eq_of_window hu (follows_linear c _) ?_)
    funext i
    simp only [window, zero_add]
    rw [← powers_apply, Module.Basis.constr_basis]
  · intro l hl
    refine (powers c).ext fun i => ?_
    rw [Module.Basis.constr_basis, powers_apply, ← hl]

/-! ### Step 3 -/

section Irred

variable (c : Fin n → F) [Fact (Irreducible (rulePoly c))]

omit [NeZero n] in
theorem card_adjoin : Nat.card (AdjoinRoot (rulePoly c)) = Nat.card F ^ n := by
  have := Module.Finite.of_basis (powers c)
  rw [Module.natCard_eq_pow_finrank (K := F), Module.finrank_eq_card_basis (powers c),
    Fintype.card_fin]

variable {c}

theorem root_ne_zero (hc : c 0 ≠ 0) : AdjoinRoot.root (rulePoly c) ≠ 0 := by
  intro h
  have h1 := root_pow c
  rw [h, zero_pow (NeZero.ne n), Finset.sum_eq_single 0 (fun i _ hi => by
    rw [zero_pow (fun e => hi (Fin.ext (by simpa using e))), smul_zero]) (by simp)] at h1
  rw [Fin.val_zero, pow_zero] at h1
  exact (smul_ne_zero hc one_ne_zero) h1.symm

theorem period_iff {u : ℕ → F} (hu : Follows c u) (h0 : ∃ k, u k ≠ 0) (r : ℕ) :
    (∀ k, u (k + r) = u k) ↔ AdjoinRoot.root (rulePoly c) ^ r = 1 := by
  obtain ⟨l, hl, -⟩ := linear_form c hu
  set a := AdjoinRoot.root (rulePoly c) with ha
  constructor
  · intro h
    by_contra hne
    have hne' : a ^ r - 1 ≠ 0 := sub_ne_zero.2 hne
    have van : l ∘ₗ LinearMap.mulLeft F (a ^ r - 1) = 0 := by
      refine (powers c).ext fun i => ?_
      rw [powers_apply, ← ha, LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_mul, one_mul,
        ← pow_add, map_sub, ← hl, ← hl, add_comm r, h, sub_self, LinearMap.zero_apply]
    obtain ⟨k, hk⟩ := h0
    apply hk
    have := LinearMap.congr_fun van ((a ^ r - 1)⁻¹ * a ^ k)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_inv_cancel_left₀ hne', ← hl] at this
    exact this
  · intro h k
    rw [hl, hl, pow_add, h, mul_one]

theorem least_period [Finite F] (hc : c 0 ≠ 0) {u : ℕ → F} (hu : Follows c u)
    (h0 : ∃ k, u k ≠ 0) : LeastPeriod u (orderOf (AdjoinRoot.root (rulePoly c))) := by
  have : Finite (AdjoinRoot (rulePoly c)) := Nat.finite_of_card_ne_zero (by
    rw [card_adjoin]; have := two_le_pow (F := F) (n := n); omega)
  have hfin : IsOfFinOrder (AdjoinRoot.root (rulePoly c)) := by
    have := isOfFinOrder_of_finite (Units.mk0 _ (root_ne_zero hc))
    exact (Units.isOfFinOrder_val (u := Units.mk0 _ (root_ne_zero hc))).2 this
  refine ⟨⟨hfin.orderOf_pos, (period_iff hu h0 _).2 (pow_orderOf_eq_one _)⟩, ?_⟩
  rintro r ⟨hr, h⟩
  exact orderOf_le_of_pow_eq_one hr ((period_iff hu h0 r).1 h)

/-! ### Step 4 -/

omit [NeZero n] in
theorem Generates.orderOf_eq [Finite F] {a : AdjoinRoot (rulePoly c)} (h : Generates a) :
    orderOf a = Nat.card F ^ n - 1 := by
  obtain ⟨g, rfl, hg⟩ := h
  rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, card_adjoin]

theorem windows [Finite F] (hc : c 0 ≠ 0) (hg : Generates (AdjoinRoot.root (rulePoly c)))
    {u : ℕ → F} (hu : Follows c u) (h0 : ∃ k, u k ≠ 0) :
    (∀ k, window n u k ≠ 0) ∧
      ∀ v : Fin n → F, v ≠ 0 → ∃! k, k < Nat.card F ^ n - 1 ∧ window n u k = v := by
  classical
  have := Fintype.ofFinite F
  have least := least_period hc hu h0
  rw [hg.orderOf_eq] at least
  have key : ∀ k l, k < l → l < Nat.card F ^ n - 1 → window n u k ≠ window n u l := by
    intro k l hkl hl e
    have := least.2 ⟨by omega, repeats hc hu hkl e⟩
    omega
  have inj : Set.InjOn (window n u) (Finset.range (Nat.card F ^ n - 1)) := by
    intro k hk l hl e
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    rcases lt_trichotomy k l with h | h | h
    · exact (key k l h hl e).elim
    · exact h
    · exact (key l k h hk e.symm).elim
  have im : (Finset.range (Nat.card F ^ n - 1)).image (window n u) =
      Finset.univ.filter fun v : Fin n → F => v ≠ 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      simpa using window_ne_zero hc hu h0 k
    · rw [card_nonzero, Finset.card_image_of_injOn inj, Finset.card_range]
  refine ⟨window_ne_zero hc hu h0, fun v hv => ?_⟩
  have : v ∈ (Finset.range (Nat.card F ^ n - 1)).image (window n u) := by
    rw [im]; simpa using hv
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 this
  exact ⟨k, ⟨Finset.mem_range.1 hk, rfl⟩, fun l hl =>
    inj (by simpa using hl.1) (by simpa using hk) hl.2⟩

/-- An element whose order is the number of nonzero elements generates their group. -/
theorem generates_of_orderOf {K : Type v} [Field K] [Finite K] {a : K} (ha : a ≠ 0)
    (h : orderOf a = Nat.card K - 1) : Generates a := by
  refine ⟨Units.mk0 a ha, rfl, fun x => ?_⟩
  have : Subgroup.zpowers (Units.mk0 a ha) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, ← orderOf_units, Units.val_mk0, h, Nat.card_units]
  rw [this]
  trivial

end Irred

/-! ### Step 5 -/

/-- The rule whose polynomial is the minimal polynomial of `a`. -/
noncomputable def minRule (n : ℕ) {K : Type v} [Field K] [Algebra F K] (a : K) : Fin n → F :=
  fun i => -(minpoly F a).coeff i

theorem rule_of_generator [Finite F] {K : Type v} [Field K] [Algebra F K]
    (hK : Nat.card K = Nat.card F ^ n) {a : K} (ha : Generates a) :
    rulePoly (minRule n a : Fin n → F) = minpoly F a ∧ (minRule n a : Fin n → F) 0 ≠ 0 ∧
      ∃ _ : Fact (Irreducible (rulePoly (minRule n a : Fin n → F))),
        (∃ e : AdjoinRoot (rulePoly (minRule n a : Fin n → F)) ≃ₐ[F] K,
          e (AdjoinRoot.root _) = a) ∧
        Generates (AdjoinRoot.root (rulePoly (minRule n a : Fin n → F))) := by
  have h2 := two_le_pow (F := F) (n := n)
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Module.Finite F K := Module.Finite.of_finite
  have hint : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  obtain ⟨g, hg, gen⟩ := ha
  have ha0 : a ≠ 0 := hg ▸ g.ne_zero
  have rank : Module.finrank F K = n := by
    have h := Module.natCard_eq_pow_finrank (K := F) (V := K)
    rw [hK] at h
    exact (Nat.pow_right_injective (Finite.one_lt_card (α := F)) h).symm
  -- the powers of `a` are all nonzero elements, so `F(a) = K`
  have top : IntermediateField.adjoin F {a} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    obtain ⟨m, hm⟩ := gen (Units.mk0 x hx)
    have : a ^ m = x := by
      have := congrArg Units.val hm
      simpa [hg] using this
    rw [← this]
    exact zpow_mem (IntermediateField.mem_adjoin_simple_self F a) m
  have deg : (minpoly F a).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank hint, top, IntermediateField.finrank_top', rank]
  have poly : rulePoly (minRule n a : Fin n → F) = minpoly F a := by
    conv_rhs => rw [(minpoly.monic hint).as_sum, deg, Finset.sum_range]
    simp [rulePoly, minRule, sub_eq_add_neg, Finset.sum_neg_distrib]
  have irr : Fact (Irreducible (rulePoly (minRule n a : Fin n → F))) :=
    ⟨poly ▸ minpoly.irreducible hint⟩
  refine ⟨poly, ?_, irr, ?_⟩
  · simpa [minRule] using minpoly.coeff_zero_ne_zero hint ha0
  let φ : AdjoinRoot (rulePoly (minRule n a : Fin n → F)) →ₐ[F] K :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId F K) a (by
      rw [poly]; exact minpoly.aeval F a)
  have hφ : φ (AdjoinRoot.root _) = a := by simp [φ]
  have inj : Function.Injective φ := φ.toRingHom.injective
  have pow : ∀ x : K, x ≠ 0 → ∃ m : ℤ, a ^ m = x := by
    intro x hx
    obtain ⟨m, hm⟩ := gen (Units.mk0 x hx)
    exact ⟨m, by simpa [hg] using congrArg Units.val hm⟩
  have surj : Function.Surjective φ := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero]⟩
    obtain ⟨m, hm⟩ := pow x hx
    exact ⟨AdjoinRoot.root _ ^ m, by rw [map_zpow₀, hφ, hm]⟩
  refine ⟨⟨AlgEquiv.ofBijective φ ⟨inj, surj⟩, hφ⟩, ?_⟩
  have hr : AdjoinRoot.root (rulePoly (minRule n a : Fin n → F)) ≠ 0 := fun h =>
    ha0 (by rw [← hφ, h, map_zero])
  refine ⟨Units.mk0 _ hr, rfl, fun x => ?_⟩
  obtain ⟨m, hm⟩ := pow (φ x) (fun h => x.ne_zero (inj (by rw [h, map_zero])))
  refine ⟨m, Units.ext (inj ?_)⟩
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [map_zpow₀, hφ, hm]

/-- The nonzero elements of a finite field are the powers of one of them. -/
theorem exists_generator (K : Type v) [Field K] [Finite K] : ∃ a : K, Generates a := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  exact ⟨g, g, rfl, hg⟩

end Rule

/-- `fld.power.longest-sequence.proof`: parts (a) to (d), and the existence of a rule as in (d). -/
theorem longest_sequence (F : Type u) [Field F] [Finite F] (q : ℕ) (hq : Nat.card F = q)
    (n : ℕ) [NeZero n] :
    (∀ c : Fin n → F, c 0 ≠ 0 →
      -- (a)
      (∀ u, Follows c u → ∃ r, 1 ≤ r ∧ r ≤ q ^ n - 1 ∧ ∀ k, u (k + r) = u k) ∧
      ∀ _ : Fact (Irreducible (rulePoly c)),
        -- (b)
        (∀ u : ℕ → F, Follows c u ↔ ∃ l : AdjoinRoot (rulePoly c) →ₗ[F] F,
          ∀ k, u k = l (AdjoinRoot.root (rulePoly c) ^ k)) ∧
        (∀ l l' : AdjoinRoot (rulePoly c) →ₗ[F] F,
          (∀ k, l (AdjoinRoot.root (rulePoly c) ^ k) = l' (AdjoinRoot.root (rulePoly c) ^ k)) →
            l = l') ∧
        -- (c)
        (∀ u, Follows c u → (∃ k, u k ≠ 0) →
          LeastPeriod u (orderOf (AdjoinRoot.root (rulePoly c)))) ∧
        -- (d)
        (Generates (AdjoinRoot.root (rulePoly c)) → ∀ u, Follows c u → (∃ k, u k ≠ 0) →
          (∀ k, window n u k ≠ 0) ∧
          ∀ v : Fin n → F, v ≠ 0 → ∃! k, k < q ^ n - 1 ∧ window n u k = v)) ∧
    -- the minimal polynomial of a generator gives a rule as in (d)
    (∀ (K : Type v) [Field K] [Algebra F K], Nat.card K = q ^ n → ∀ a : K, Generates a →
      ∃ c : Fin n → F, rulePoly c = minpoly F a ∧ c 0 ≠ 0 ∧
        ∃ _ : Fact (Irreducible (rulePoly c)),
          (∃ e : AdjoinRoot (rulePoly c) ≃ₐ[F] K, e (AdjoinRoot.root _) = a) ∧
          Generates (AdjoinRoot.root (rulePoly c))) ∧
    -- there is a rule as in (d)
    ∃ c : Fin n → F, c 0 ≠ 0 ∧
      ∃ _ : Fact (Irreducible (rulePoly c)), Generates (AdjoinRoot.root (rulePoly c)) := by
  subst hq
  refine ⟨fun c hc => ⟨fun u hu => returns hc hu, fun _ => ⟨fun u => ⟨fun hu => ?_, ?_⟩, ?_,
    fun u hu h0 => least_period hc hu h0, fun hg u hu h0 => windows hc hg hu h0⟩⟩, ?_, ?_⟩
  · exact (linear_form c hu).exists
  · rintro ⟨l, hl⟩
    rw [funext hl]
    exact follows_linear c l
  · intro l l' h
    exact (linear_form c (follows_linear c l)).unique (fun _ => rfl) h
  · intro K _ _ hK a ha
    exact ⟨_, rule_of_generator hK ha⟩
  · obtain ⟨p, hp⟩ := CharP.exists F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    have hK := FiniteField.natCard_extension F p n
    have : Finite (FiniteField.Extension F p n) := Nat.finite_of_card_ne_zero (by
      rw [hK]; have := two_le_pow (F := F) (n := n); omega)
    obtain ⟨a, ha⟩ := exists_generator (FiniteField.Extension F p n)
    obtain ⟨-, h2, h3, -, h4⟩ := rule_of_generator hK ha
    exact ⟨_, h2, h3, h4⟩

end Arche.Lessons.Next.N3Finite.LongestSequence
