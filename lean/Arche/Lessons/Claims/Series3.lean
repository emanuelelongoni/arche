import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Arche.Lessons.SecondProofs.Rearrangement
import Mathlib.Tactic

/-! Certificates for claims of the inquiry on series (batch Series3). Index zero is the first term. -/

noncomputable section

namespace Arche.Lessons.Claims.Series3

open Filter Finset
open scoped Topology Nat

/-! ### The alternating harmonic series -/

/-- The terms `1, -1/2, 1/3, ...`. -/
def h (n : ℕ) : ℝ := (-1) ^ n * (1 / ((n : ℝ) + 1))

lemma h_conv : ∃ s, Tendsto (fun n => ∑ i ∈ range n, h i) atTop (𝓝 s) := by
  have anti : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  exact anti.tendsto_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat

lemma h_not_summable : ¬ Summable (fun n => |h n|) := by
  intro H
  have e : (fun n => |h n|) = fun n : ℕ => 1 / (((n + 1 : ℕ)) : ℝ) := by
    funext n
    rw [h, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]
    push_cast
    rfl
  rw [e] at H
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp H)

lemma h_any (s : ℝ) : ∃ σ : Equiv.Perm ℕ,
    Tendsto (fun n => ∑ i ∈ range n, h (σ i)) atTop (𝓝 s) :=
  (Arche.Lessons.SecondProofs.Rearrangement.rearrangement h h_conv h_not_summable).1 s

/-! ### three-examples -/

/-- The set of the sums of the convergent rearrangements. -/
def sums (x : ℕ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {S | ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 S)}

/-- The terms `(h n, 0), (0, h n)` in turn. -/
def turns (m : ℕ) : ℝ × ℝ := if m % 2 = 0 then (h (m / 2), 0) else (0, h (m / 2))

/-- Interleaving two permutations. -/
def weave (σ τ : Equiv.Perm ℕ) : Equiv.Perm ℕ :=
  Equiv.natSumNatEquivNat.symm.trans ((Equiv.sumCongr σ τ).trans Equiv.natSumNatEquivNat)

lemma weave_even (σ τ : Equiv.Perm ℕ) (n : ℕ) : weave σ τ (2 * n) = 2 * σ n := by
  have e : Equiv.natSumNatEquivNat.symm (2 * n) = Sum.inl n := by
    rw [Equiv.symm_apply_eq]; simp
  simp [weave, e]

lemma weave_odd (σ τ : Equiv.Perm ℕ) (n : ℕ) : weave σ τ (2 * n + 1) = 2 * τ n + 1 := by
  have e : Equiv.natSumNatEquivNat.symm (2 * n + 1) = Sum.inr n := by
    rw [Equiv.symm_apply_eq]; simp
  simp [weave, e]

lemma turns_even (n : ℕ) : turns (2 * n) = (h n, 0) := by
  have e1 : (2 * n) % 2 = 0 := by omega
  have e2 : (2 * n) / 2 = n := by omega
  simp [turns, e1, e2]

lemma turns_odd (n : ℕ) : turns (2 * n + 1) = (0, h n) := by
  have e1 : (2 * n + 1) % 2 = 1 := by omega
  have e2 : (2 * n + 1) / 2 = n := by omega
  simp [turns, e1, e2]

lemma weave_sum (σ τ : Equiv.Perm ℕ) (m : ℕ) :
    ∑ i ∈ range (2 * m), turns (weave σ τ i) =
      (∑ i ∈ range m, h (σ i), ∑ i ∈ range m, h (τ i)) := by
  induction m with
  | zero => simp [Prod.ext_iff]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      weave_even, weave_odd, turns_even, turns_odd, sum_range_succ, sum_range_succ]
    ext <;> simp

lemma whole_plane : sums turns = Set.univ := by
  refine Set.eq_univ_of_forall (fun p => ?_)
  obtain ⟨σ, hσ⟩ := h_any p.1
  obtain ⟨τ, hτ⟩ := h_any p.2
  refine ⟨weave σ τ, ?_⟩
  have half : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  have half' : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop :=
    half.comp (tendsto_add_atTop_nat 1)
  have key : ∀ n, ∑ i ∈ range n, turns (weave σ τ i) =
      (∑ i ∈ range ((n + 1) / 2), h (σ i), ∑ i ∈ range (n / 2), h (τ i)) := by
    intro n
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega, weave_sum]
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
        sum_range_succ, weave_sum, weave_even, turns_even, sum_range_succ (fun i => h (σ i))]
      ext <;> simp
  simp only [key]
  exact (hσ.comp half').prodMk_nhds (hτ.comp half)

/-- three-examples. -/
theorem three_examples :
    sums (fun n => (h n, h n)) = {p : ℝ × ℝ | ∃ t : ℝ, p = (t, t)} ∧
    (∃ p : ℝ × ℝ, sums (fun n => ((-1) ^ n * (1 / ((n : ℝ) + 1) ^ 2),
        (-1) ^ n * (1 / 2 ^ (n + 1)))) = {p}) ∧
    sums turns = Set.univ := by
  refine ⟨?_, ?_, whole_plane⟩
  · ext p
    constructor
    · rintro ⟨σ, hσ⟩
      have h1 := hσ.fst_nhds
      have h2 := hσ.snd_nhds
      simp only [Prod.fst_sum] at h1
      simp only [Prod.snd_sum] at h2
      exact ⟨p.1, Prod.ext rfl (tendsto_nhds_unique h2 h1)⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨σ, hσ⟩ := h_any t
      refine ⟨σ, (hσ.prodMk_nhds hσ).congr (fun n => ?_)⟩
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  · set x : ℕ → ℝ × ℝ := fun n => ((-1) ^ n * (1 / ((n : ℝ) + 1) ^ 2),
      (-1) ^ n * (1 / 2 ^ (n + 1))) with hx
    have s1 : Summable (fun n : ℕ => (-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1) ^ 2)) := by
      refine Summable.of_norm ?_
      have e : (fun n : ℕ => ‖(-1 : ℝ) ^ n * (1 / ((n : ℝ) + 1) ^ 2)‖) =
          fun n : ℕ => 1 / (((n + 1 : ℕ)) : ℝ) ^ 2 := by
        funext n
        rw [Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]
        push_cast
        rfl
      rw [e]
      exact (summable_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)
    have s2 : Summable (fun n : ℕ => (-1 : ℝ) ^ n * (1 / 2 ^ (n + 1))) := by
      refine Summable.of_norm ?_
      have e : (fun n : ℕ => ‖(-1 : ℝ) ^ n * (1 / 2 ^ (n + 1))‖) =
          fun n : ℕ => (1 / 2 : ℝ) / 2 ^ n := by
        funext n
        rw [Real.norm_eq_abs, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity),
          pow_succ]
        field_simp
      rw [e]
      exact summable_geometric_two' 1
    have sx : Summable x := (s1.hasSum.prodMk s2.hasSum).summable
    have all : ∀ σ : Equiv.Perm ℕ,
        Tendsto (fun n => ∑ i ∈ range n, x (σ i)) atTop (𝓝 (∑' n, x n)) := by
      intro σ
      have := (σ.hasSum_iff (f := x)).mpr sx.hasSum
      exact this.tendsto_sum_nat
    refine ⟨∑' n, x n, Set.ext (fun p => ⟨?_, ?_⟩)⟩
    · rintro ⟨σ, hσ⟩
      exact tendsto_nhds_unique hσ (all σ)
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨1, all 1⟩

/-! ### right-angles -/

/-- right-angles. -/
theorem right_angles (a : ℕ → ℝ) (_ha : ∀ n, 0 < a n) :
    Summable (fun n => a n • (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)) ↔
      Summable (fun n => a n ^ 2) := by
  have e : (fun n => a n • (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)) =
      fun n => lp.single 2 n (a n) := by
    funext n
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [e]
  have two : (2 : ENNReal).toReal = 2 := by norm_num
  have sq : (fun n => ‖a n‖ ^ (2 : ENNReal).toReal) = fun n => a n ^ 2 := by
    funext n
    rw [two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨s, hs⟩
    have coord : ∀ m, s m = a m := by
      intro m
      have h1 := hs.map (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 m) (ContinuousLinearMap.continuous _)
      have h2 : HasSum (fun n => (lp.single 2 n (a n) : lp (fun _ : ℕ => ℝ) 2) m) (a m) := by
        have := hasSum_single (f := fun n => (lp.single 2 n (a n) : lp (fun _ : ℕ => ℝ) 2) m) m
          (fun n hn => by simp [Ne.symm hn])
        simpa using this
      exact h1.unique h2
    have := (lp.memℓp s).summable (by rw [two]; norm_num)
    simp only [coord] at this
    rwa [sq] at this
  · intro hsum
    have mem : Memℓp a 2 := memℓp_gen (by rw [sq]; exact hsum)
    exact ⟨⟨a, mem⟩, lp.hasSum_single (by norm_num) ⟨a, mem⟩⟩

/-! ### heirs -/

/-- heirs. -/
theorem heirs :
    (¬ ∃ A B C : Set ℝ, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A ∪ B ∪ C = Set.range (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) ∧
      ∑' x : A, (x : ℝ) = ∑' x : B, (x : ℝ) ∧ ∑' x : B, (x : ℝ) = ∑' x : C, (x : ℝ)) ∧
    ∃ c : ℕ × Fin 2 → Fin 3, ∀ i : Fin 3,
      HasSum (fun p : {p // c p = i} => (1 / 2 : ℝ) ^ (p.1.1 + 1)) (2 / 3) := by
  constructor
  · rintro ⟨A, B, C, hAB, hAC, hBC, hU, e1, e2⟩
    set f : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1) with hf
    have inj : Function.Injective f := by
      intro m n hmn
      have := pow_right_injective₀ (M₀ := ℝ) (by norm_num : (0:ℝ) < 1 / 2) (by norm_num) hmn
      omega
    have half : HasSum f 1 := by
      have := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (1/2)
      have e : (fun i : ℕ => (1/2:ℝ) * (1/2) ^ i) = f := by
        funext i; rw [hf]; simp only [pow_succ]; ring
      rw [e] at this
      norm_num at this
      exact this
    have whole : HasSum (fun x : Set.range f => (x : ℝ)) 1 :=
      (hasSum_subtype_iff_indicator.mpr (by
        have := (inj.hasSum_iff (f := (Set.range f).indicator (fun x : ℝ => x)) (a := 1)
          (fun x hx => Set.indicator_of_notMem hx _)).mp
        exact this (by
          have c : (Set.range f).indicator (fun x : ℝ => x) ∘ f = f := by
            funext n
            exact Set.indicator_of_mem (Set.mem_range_self n) _
          rw [c]; exact half)))
    have sub : ∀ S : Set ℝ, S ⊆ Set.range f → Summable (fun x : S => (x : ℝ)) := by
      intro S hS
      exact whole.summable.comp_injective (Set.inclusion_injective hS)
    have sA : A ⊆ Set.range f := by rw [← hU]; exact fun x hx => Or.inl (Or.inl hx)
    have sB : B ⊆ Set.range f := by rw [← hU]; exact fun x hx => Or.inl (Or.inr hx)
    have sC : C ⊆ Set.range f := by rw [← hU]; exact fun x hx => Or.inr hx
    have total : ∑' x : A, (x : ℝ) + ∑' x : B, (x : ℝ) + ∑' x : C, (x : ℝ) = 1 := by
      have u1 := HasSum.add_disjoint (f := fun x : ℝ => x) hAB (sub A sA).hasSum (sub B sB).hasSum
      have u2 := HasSum.add_disjoint (f := fun x : ℝ => x)
        (Set.disjoint_union_left.mpr ⟨hAC, hBC⟩) u1 (sub C sC).hasSum
      rw [hU] at u2
      exact u2.unique whole
    have big : ∀ S : Set ℝ, S ⊆ Set.range f → (1/2 : ℝ) ∈ S → 1/2 ≤ ∑' x : S, (x : ℝ) := by
      intro S hS hm
      refine (sub S hS).le_tsum ⟨1/2, hm⟩ (fun j _ => ?_)
      obtain ⟨n, hn⟩ := hS j.2
      rw [← hn]; positivity
    have h0 : (1/2 : ℝ) ∈ A ∪ B ∪ C := by
      rw [hU]; exact ⟨0, by simp [hf]⟩
    rcases h0 with (h | h) | h
    · have := big A sA h; linarith
    · have := big B sB h; linarith
    · have := big C sC h; linarith
  · refine ⟨fun p => if p.1 % 2 = 0 then (if p.2 = 0 then 0 else 1) else 2, fun i => ?_⟩
    set c : ℕ × Fin 2 → Fin 3 := fun p => if p.1 % 2 = 0 then (if p.2 = 0 then 0 else 1) else 2
      with hc
    have geo : ∀ a : ℝ, HasSum (fun k : ℕ => a * (1/4 : ℝ) ^ k) (a * (4/3)) := by
      intro a
      have := (hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)).mul_left a
      norm_num at this ⊢
      exact this
    have evens : ∀ j : Fin 2, ∀ i : Fin 3, (∀ p : ℕ × Fin 2, c p = i ↔ p.1 % 2 = 0 ∧ p.2 = j) →
        HasSum (fun p : {p // c p = i} => (1 / 2 : ℝ) ^ (p.1.1 + 1)) (2 / 3) := by
      intro j i hi
      let g : ℕ → {p // c p = i} := fun k =>
        ⟨(2 * k, j), (hi _).mpr ⟨by change (2 * k) % 2 = 0; omega, rfl⟩⟩
      have gb : Function.Bijective g := by
        constructor
        · intro k l hkl
          have := congrArg (fun q : {p // c p = i} => q.1.1) hkl
          simp only [g] at this
          omega
        · rintro ⟨⟨n, j'⟩, hp⟩
          obtain ⟨h1, h2⟩ := (hi _).mp hp
          refine ⟨n / 2, ?_⟩
          simp only [g]
          apply Subtype.ext
          exact Prod.ext (by dsimp at h1 ⊢; omega) h2.symm
      refine (Equiv.ofBijective g gb).hasSum_iff.mp ?_
      have e : ((fun p : {p // c p = i} => (1 / 2 : ℝ) ^ (p.1.1 + 1)) ∘ Equiv.ofBijective g gb) =
          fun k : ℕ => (1/2 : ℝ) * (1/4) ^ k := by
        funext k
        change (1 / 2 : ℝ) ^ (2 * k + 1) = _
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [e]
      have := geo (1/2)
      norm_num at this ⊢
      exact this
    fin_cases i
    · refine evens 0 0 (fun p => ?_)
      obtain ⟨n, j⟩ := p
      fin_cases j <;> by_cases hn : n % 2 = 0 <;> simp [hc, hn]
    · refine evens 1 1 (fun p => ?_)
      obtain ⟨n, j⟩ := p
      fin_cases j <;> by_cases hn : n % 2 = 0 <;> simp [hc, hn]
    · change HasSum (fun p : {p // c p = 2} => (1 / 2 : ℝ) ^ (p.1.1 + 1)) (2 / 3)
      have hi : ∀ p : ℕ × Fin 2, c p = 2 ↔ p.1 % 2 = 1 := by
        rintro ⟨n, j⟩
        rcases Nat.mod_two_eq_zero_or_one n with hn | hn
        · fin_cases j <;> simp [hc, hn]
        · simp [hc, hn]
      let g : ℕ × Fin 2 → {p // c p = 2} := fun q =>
        ⟨(2 * q.1 + 1, q.2), (hi _).mpr (by change (2 * q.1 + 1) % 2 = 1; omega)⟩
      have gb : Function.Bijective g := by
        constructor
        · intro k l hkl
          have h1 := congrArg (fun q : {p // c p = 2} => q.1.1) hkl
          have h2 := congrArg (fun q : {p // c p = 2} => q.1.2) hkl
          simp only [g] at h1 h2
          exact Prod.ext (by omega) h2
        · rintro ⟨⟨n, j⟩, hp⟩
          have h1 := (hi _).mp hp
          refine ⟨(n / 2, j), ?_⟩
          simp only [g]
          apply Subtype.ext
          exact Prod.ext (by dsimp at h1 ⊢; omega) rfl
      refine (Equiv.ofBijective g gb).hasSum_iff.mp ?_
      have e : ((fun p : {p // c p = 2} => (1 / 2 : ℝ) ^ (p.1.1 + 1)) ∘ Equiv.ofBijective g gb) =
          fun q : ℕ × Fin 2 => (1/4 : ℝ) * (1/4) ^ q.1 := by
        funext q
        change (1 / 2 : ℝ) ^ (2 * q.1 + 1 + 1) = _
        rw [pow_succ, pow_succ, pow_mul]; norm_num; ring
      rw [e]
      have s1 := geo (1/4)
      have s2 : HasSum (fun _ : Fin 2 => (1 : ℝ)) 2 := by
        have := hasSum_fintype (fun _ : Fin 2 => (1 : ℝ))
        simpa using this
      have := s1.mul s2 (s1.summable.mul_of_nonneg s2.summable
        (fun k => by positivity) (fun _ => zero_le_one))
      norm_num at this ⊢
      exact this

/-! ### factorials -/

/-- factorials. -/
theorem factorials (A : Set ℕ) (hA : A.Infinite) (_hpos : ∀ n ∈ A, 0 < n) :
    Irrational (∑' n : A, (1 : ℝ) / ((n : ℕ)! : ℝ)) := by
  classical
  rw [tsum_subtype A (fun n : ℕ => (1 : ℝ) / (n ! : ℝ))]
  set f : ℕ → ℝ := A.indicator (fun n : ℕ => (1 : ℝ) / (n ! : ℝ)) with hf
  have fnn : ∀ n, 0 ≤ f n := fun n => Set.indicator_nonneg (fun m _ => by positivity) n
  have fs : Summable f := by
    have : Summable (fun n : ℕ => (1 : ℝ) / (n ! : ℝ)) := by
      simpa using Real.summable_pow_div_factorial 1
    exact this.indicator A
  rintro ⟨r, hr⟩
  obtain ⟨q, hq2, m, hm⟩ : ∃ q : ℕ, 2 ≤ q ∧ ∃ m : ℤ, (q ! : ℝ) * (r : ℝ) = m := by
    refine ⟨2 * r.den, by have := r.pos; omega, ?_⟩
    have d : r.den ∣ (2 * r.den)! := Nat.dvd_factorial r.pos (by omega)
    obtain ⟨k, hk⟩ := d
    refine ⟨(k : ℤ) * r.num, ?_⟩
    have : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    rw [hk, Rat.cast_def]
    push_cast
    field_simp
  have split := fs.sum_add_tsum_nat_add (q + 1)
  set T := ∑' k, f (k + (q + 1)) with hT
  have ts : Summable (fun k => f (k + (q + 1))) := (summable_nat_add_iff (q + 1)).mpr fs
  have head : ∃ z : ℤ, (q ! : ℝ) * ∑ i ∈ range (q + 1), f i = z := by
    have each : ∀ i ∈ range (q + 1), ∃ z : ℤ, (q ! : ℝ) * f i = z := by
      intro i hi
      have le : i ≤ q := by rw [mem_range] at hi; omega
      by_cases h : i ∈ A
      · obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial le
        refine ⟨k, ?_⟩
        have : (i ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
        rw [hf, Set.indicator_of_mem h, hk]
        push_cast
        field_simp
      · exact ⟨0, by rw [hf, Set.indicator_of_notMem h]; simp⟩
    choose! z hz using each
    refine ⟨∑ i ∈ range (q + 1), z i, ?_⟩
    rw [mul_sum]
    push_cast
    exact sum_congr rfl hz
  have pos : 0 < (q ! : ℝ) * T := by
    refine mul_pos (by exact_mod_cast Nat.factorial_pos q) ?_
    obtain ⟨n, hn, hlt⟩ := hA.exists_gt q
    have e : n - (q + 1) + (q + 1) = n := by omega
    refine ts.tsum_pos (fun k => fnn _) (n - (q + 1)) ?_
    rw [e, hf, Set.indicator_of_mem hn]
    have := Nat.factorial_pos n
    positivity
  have bound : ∀ k, (q ! : ℝ) * f (k + (q + 1)) ≤ (1 / (q + 1 : ℝ)) * (1 / (q + 1 : ℝ)) ^ k := by
    intro k
    have le1 : f (k + (q + 1)) ≤ 1 / ((k + (q + 1))! : ℝ) := by
      rw [hf]
      exact Set.indicator_le_self' (fun m _ => by positivity) _
    have le2 : q ! * (q + 1) ^ (k + 1) ≤ (k + (q + 1))! := by
      have := Nat.factorial_mul_pow_le_factorial (m := q) (n := k + 1)
      rwa [show q + (k + 1) = k + (q + 1) by ring] at this
    have le3 : (q ! : ℝ) * (q + 1 : ℝ) ^ (k + 1) ≤ ((k + (q + 1))! : ℝ) := by exact_mod_cast le2
    have p1 : (0 : ℝ) < ((k + (q + 1))! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    refine (mul_le_mul_of_nonneg_left le1 (by positivity)).trans ?_
    rw [← pow_succ', div_pow, one_pow, mul_one_div, div_le_div_iff₀ p1 (by positivity), one_mul]
    exact le3
  have small : (q ! : ℝ) * T < 1 := by
    have hq : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have r1 : (1 / (q + 1 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have geo := (hasSum_geometric_of_lt_one (r := 1 / (q + 1 : ℝ)) (by positivity) r1).mul_left
      (1 / (q + 1 : ℝ))
    have le := hasSum_le bound (ts.hasSum.mul_left (q ! : ℝ)) geo
    have val : (1 / (q + 1 : ℝ)) * (1 - 1 / (q + 1 : ℝ))⁻¹ = 1 / q := by
      have h0 : (q : ℝ) ≠ 0 := by positivity
      have h1 : (q : ℝ) + 1 ≠ 0 := by positivity
      have : 1 - 1 / (q + 1 : ℝ) = q / (q + 1) := by field_simp; ring
      rw [this, inv_div]
      field_simp
    rw [val] at le
    refine le.trans_lt ?_
    rw [div_lt_one (by linarith)]
    linarith
  obtain ⟨z, hz⟩ := head
  have eq : (q ! : ℝ) * T = ((m - z : ℤ) : ℝ) := by
    push_cast
    rw [← hm, ← hz, ← mul_sub]
    congr 1
    linarith [split, hr]
  rw [eq] at pos small
  have p : 0 < m - z := by exact_mod_cast pos
  have s : m - z < 1 := by exact_mod_cast small
  omega

/-! ### each-part -/

/-- each-part. -/
theorem each_part (a : ℕ → ℝ)
    (ha : ∀ n : ℕ → ℕ, StrictMono n →
      ∃ s, Tendsto (fun N => ∑ k ∈ range N, a (n k)) atTop (𝓝 s)) :
    Summable (fun n => |a n|) := by
  classical
  have key : ∀ b : ℕ → ℝ, (∀ n : ℕ → ℕ, StrictMono n →
      ∃ s, Tendsto (fun N => ∑ k ∈ range N, b (n k)) atTop (𝓝 s)) →
      Summable (fun n => max (b n) 0) := by
    intro b hb
    by_contra H
    obtain ⟨inf, t⟩ := Arche.Lessons.SecondProofs.Rearrangement.supply
      (f := fun n => max (b n) 0) (fun n => le_max_right _ _) (fun n => 0 ≤ b n)
      (fun n hn => max_eq_right (not_le.mp hn).le) H
    obtain ⟨s, hs⟩ := hb _ (Nat.nth_strictMono inf)
    refine not_tendsto_nhds_of_tendsto_atTop t s (hs.congr (fun N => ?_))
    refine sum_congr rfl (fun k _ => ?_)
    exact (max_eq_left (Nat.nth_mem_of_infinite inf k)).symm
  have h1 := key a ha
  have h2 := key (fun n => -a n) (fun n hn => by
    obtain ⟨s, hs⟩ := ha n hn
    exact ⟨-s, hs.neg.congr (fun N => by simp)⟩)
  refine (h1.add h2).congr (fun n => ?_)
  rcases le_total 0 (a n) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

/-! ### everywhere -/

/-- Indices not yet used can take the sum from `s` to within `ε` of any `t`. -/
lemma block (F : Finset ℕ) (s t ε : ℝ) (hε : 0 < ε) :
    ∃ B : List ℕ, B.Nodup ∧ (∀ i ∈ B, i ∉ F) ∧ |s + (B.map h).sum - t| < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  set N := M + F.sup id + 1 with hN
  -- one of the two signs, from `N` on
  have go : ∀ (r : ℕ) (σ : ℝ), (∀ k, h (2 * (k + N) + r) = σ * (1 / ((2 * (k + N) + r : ℕ) + 1 : ℝ))) →
      r < 2 → |σ| = 1 → 0 ≤ σ * (t - s) →
      ∃ B : List ℕ, B.Nodup ∧ (∀ i ∈ B, i ∉ F) ∧ |s + (B.map h).sum - t| < ε := by
    intro r σ hσ hr ha hd
    set idx : ℕ → ℕ := fun k => 2 * (k + N) + r with hidx
    set c : ℕ → ℝ := fun k => 1 / ((idx k : ℝ) + 1) with hc
    have cpos : ∀ k, 0 ≤ c k := fun k => by positivity
    have csmall : ∀ k, c k < ε := by
      intro k
      have : (1 : ℝ) / ε < (idx k : ℝ) + 1 := by
        have : M ≤ idx k := by simp only [hidx, hN]; omega
        have : (M : ℝ) ≤ idx k := by exact_mod_cast this
        linarith
      rw [hc]
      exact (one_div_lt hε (by positivity)).mp this
    have div : ¬ Summable c := by
      intro H
      have le : ∀ k, (1 / 2 : ℝ) * (1 / ((k + (N + 1) : ℕ) : ℝ)) ≤ c k := by
        intro k
        have h2 : (idx k : ℝ) + 1 ≤ 2 * ((k + (N + 1) : ℕ) : ℝ) := by
          have : idx k + 1 ≤ 2 * (k + (N + 1)) := by simp only [hidx]; omega
          exact_mod_cast this
        rw [hc, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) h2
      have := Summable.of_nonneg_of_le (fun k => by positivity) le H
      rw [summable_mul_left_iff (by norm_num : (1/2 : ℝ) ≠ 0)] at this
      exact Real.not_summable_one_div_natCast
        ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (N + 1)).mp this)
    have top := (not_summable_iff_tendsto_nat_atTop_of_nonneg cpos).mp div
    set d := σ * (t - s) with hdd
    have ex : ∃ n, d - ε < ∑ k ∈ range n, c k := (top.eventually_gt_atTop (d - ε)).exists
    classical
    set n := Nat.find ex with hn
    have low : d - ε < ∑ k ∈ range n, c k := Nat.find_spec ex
    have high : ∑ k ∈ range n, c k < d + ε := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0]; simp; linarith
      · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have := Nat.find_min ex (m := m) (by omega)
        rw [hm, sum_range_succ]
        linarith [csmall m]
    refine ⟨(List.range n).map idx, ?_, ?_, ?_⟩
    · refine List.nodup_range.map (fun a b hab => ?_)
      simp only [hidx] at hab; omega
    · intro i hi hF
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hi
      have : idx k ≤ F.sup id := Finset.le_sup (f := id) hF
      simp only [hidx, hN] at this
      omega
    · have sumeq : (((List.range n).map idx).map h).sum = σ * ∑ k ∈ range n, c k := by
        rw [List.map_map, mul_sum]
        have : ∀ m : ℕ, ((List.range m).map (h ∘ idx)).sum = ∑ k ∈ range m, σ * c k := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Function.comp]
            rw [show h (idx m) = σ * c m from hσ m]
        exact this n
      rw [sumeq]
      have ss : σ * σ = 1 := by
        have := abs_mul_abs_self σ
        rw [ha] at this; linarith
      have : s + σ * ∑ k ∈ range n, c k - t = σ * ((∑ k ∈ range n, c k) - d) := by
        rw [hdd]
        linear_combination (t - s) * ss
      rw [this, abs_mul, ha, one_mul, abs_lt]
      constructor <;> linarith
  rcases le_total s t with hst | hst
  · refine go 0 1 (fun k => ?_) (by omega) (by simp) (by linarith)
    rw [h, Even.neg_one_pow ⟨k + N, by omega⟩]
  · refine go 1 (-1) (fun k => ?_) (by omega) (by simp) (by linarith)
    rw [h, Odd.neg_one_pow ⟨k + N, by omega⟩]

/-- everywhere. -/
theorem everywhere : ∃ σ : Equiv.Perm ℕ, ∀ x : ℝ,
    MapClusterPt x atTop (fun N => ∑ i ∈ range N, h (σ i)) := by
  classical
  have fresh : ∀ L : List ℕ, ∃ m, m ∉ L := fun L => by
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset L.toFinset
    exact ⟨m, fun h => hm (List.mem_toFinset.mpr h)⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℚ, Function.Surjective e := exists_surjective_nat ℚ
  set t : ℕ → ℝ := fun k => (e (Nat.unpair k).1 : ℝ) with ht
  have ext : ∀ (L : List ℕ) (k : ℕ), L.Nodup → ∃ B : List ℕ, (L ++ B).Nodup ∧
      (∀ m, (∀ i < m, i ∈ L) → ∀ i < m + 1, i ∈ L ++ B) ∧ L.length < (L ++ B).length ∧
      |((L ++ B).map h).sum - t k| < 1 / ((k : ℝ) + 1) := by
    intro L k hL
    set m := Nat.find (fresh L) with hm
    have mn : m ∉ L := Nat.find_spec (fresh L)
    obtain ⟨B, b1, b2, b3⟩ := block (insert m L.toFinset) (((L ++ [m]).map h).sum) (t k)
      (1 / ((k : ℝ) + 1)) (by positivity)
    have n1 : (L ++ [m]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hL, List.nodup_singleton m, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      exact fun hab => mn (hb ▸ hab ▸ ha)
    refine ⟨[m] ++ B, ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc, List.nodup_append]
      refine ⟨n1, b1, fun a ha b hb hab => b2 b hb ?_⟩
      subst hab
      rw [Finset.mem_insert, List.mem_toFinset]
      rcases List.mem_append.mp ha with h | h
      · exact Or.inr h
      · exact Or.inl (List.mem_singleton.mp h)
    · intro j hj i hi
      by_cases hiL : i ∈ L
      · exact List.mem_append_left _ hiL
      · have h1 : j ≤ i := not_lt.mp (fun h => hiL (hj i h))
        have h2 : i = j := by omega
        have h3 : m = i := by
          refine (Nat.find_eq_iff (fresh L)).mpr ⟨hiL, fun n hn => ?_⟩
          exact not_not.mpr (hj n (by omega))
        exact List.mem_append_right _ (h3 ▸ List.mem_append_left _ (List.mem_singleton_self m))
    · simp
    · rw [← List.append_assoc, List.map_append, List.sum_append]
      exact b3
  choose! B hB using ext
  let L : ℕ → List ℕ := fun k => Nat.rec [] (fun k l => l ++ B l k) k
  have Ls : ∀ k, L (k + 1) = L k ++ B (L k) k := fun k => rfl
  have nd : ∀ k, (L k).Nodup := by
    intro k
    induction k with
    | zero => exact List.nodup_nil
    | succ k ih => rw [Ls]; exact (hB (L k) k ih).1
  have mem : ∀ k, ∀ i < k, i ∈ L k := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih => rw [Ls]; exact (hB (L k) k (nd k)).2.1 k ih
  have len : ∀ k, k ≤ (L k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := (hB (L k) k (nd k)).2.2.1
      rw [Ls]; omega
  have pre : ∀ k l, k ≤ l → L k <+: L l := by
    intro k l hkl
    induction hkl with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (by rw [Ls]; exact List.prefix_append _ _)
  have lt : ∀ n, n < (L (n + 1)).length := fun n => by have := len (n + 1); omega
  set σ : ℕ → ℕ := fun n => (L (n + 1))[n]'(lt n) with hσ
  have get : ∀ k n (hn : n < (L k).length), σ n = (L k)[n] := by
    intro k n hn
    rcases le_total k (n + 1) with hk | hk
    · exact ((pre _ _ hk).getElem hn).symm
    · exact (pre _ _ hk).getElem (lt n)
  have inj : Function.Injective σ := by
    intro a b hab
    set k := a + b + 1 with hk
    have ha : a < (L k).length := by have := len k; omega
    have hb : b < (L k).length := by have := len k; omega
    rw [get k a ha, get k b hb] at hab
    exact (nd k).getElem_inj_iff.mp hab
  have sur : Function.Surjective σ := by
    intro i
    obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp (mem (i + 1) i (by omega))
    exact ⟨n, (get (i + 1) n hn).trans e⟩
  have partial_sum : ∀ k, ∑ i ∈ range (L k).length, h (σ i) = ((L k).map h).sum := by
    intro k
    have e : (List.range (L k).length).map σ = L k := by
      refine List.ext_getElem (by simp) (fun n h1 h2 => ?_)
      rw [List.getElem_map, List.getElem_range]
      exact get k n h2
    have r : ∀ m : ℕ, ∑ i ∈ range m, h (σ i) = (((List.range m).map σ).map h).sum := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih, List.range_succ]
        simp
    rw [r, e]
  refine ⟨Equiv.ofBijective σ ⟨inj, sur⟩, fun x => ?_⟩
  change MapClusterPt x atTop (fun N => ∑ i ∈ range N, h (σ i))
  rw [mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.mp hU
  rw [frequently_atTop]
  intro N
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x - ε / 2 < x + ε / 2 by linarith)
  obtain ⟨j, hj⟩ := he r
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  set k := Nat.pair j (M + N) with hk
  have big : M + N ≤ k := Nat.right_le_pair _ _
  refine ⟨(L (k + 1)).length, by have := len (k + 1); omega, hε ?_⟩
  rw [partial_sum (k + 1), Ls]
  have near := (hB (L k) k (nd k)).2.2.2
  have tk : t k = r := by simp only [ht, hk, Nat.unpair_pair, hj]
  have small : 1 / ((k : ℝ) + 1) < ε / 2 := by
    have h1 : (M : ℝ) ≤ k := by exact_mod_cast (le_trans (Nat.le_add_right _ _) big)
    have h2 : 2 / ε < (k : ℝ) + 1 := by linarith
    have := (one_div_lt_one_div (by positivity) (by positivity)).mpr h2
    rwa [one_div_div] at this
  rw [tk] at near
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  rw [abs_lt] at near
  constructor <;> linarith [near.1, near.2]

end Arche.Lessons.Claims.Series3
