import Arche.Lessons.FiniteEquations.JacobiSums

noncomputable section
open Finset ComplexConjugate
open scoped Classical
namespace Arche.Lessons.FiniteEquations.Diagonal
open Shared

variable {F : Type*} [Field F] [Fintype F]
variable {ι : Type*} [Fintype ι]

local notation "q" => Fintype.card F

/-- The characters `χ` with `χ^n = ε`. -/
def chars (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finset (MulChar F ℂ) :=
  (Set.toFinite {χ : MulChar F ℂ | χ ^ n = 1}).toFinset

@[simp] lemma mem_chars {n : ℕ} {χ : MulChar F ℂ} : χ ∈ chars F n ↔ χ ^ n = 1 := by simp [chars]

lemma card_kernel {G : Type*} [CommGroup G] [IsCyclic G] [Finite G] {n : ℕ} (hn : n ∣ Nat.card G) :
    Nat.card {x : G // x ^ n = 1} = n := by
  have h := IsCyclic.card_powMonoidHom_ker G n
  rwa [Nat.gcd_eq_right hn] at h

lemma card_units : Nat.card Fˣ = q - 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_units]

/-- Step 1: `Fˣ` is cyclic, so there are `n` characters with `χ^n = ε`. -/
lemma card_chars {n : ℕ} (hn : n ∣ q - 1) : (chars F n).card = n := by
  obtain ⟨e⟩ := MulChar.mulEquiv_units F ℂ
  refine Eq.trans ?_ (card_kernel (G := Fˣ) (n := n) (by rwa [card_units]))
  rw [chars, ← Set.ncard_eq_toFinset_card, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun χ => ?_)
  rw [Set.mem_ofPred_eq, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_pow, map_eq_one_iff e e.injective]

omit [Fintype F] in
lemma val_npow {χ : MulChar F ℂ} {n : ℕ} (h : χ ^ n = 1) {a : F} (ha : a ≠ 0) :
    val χ (a ^ n) = 1 := by
  have := val_prod (range n) (fun _ => χ) ha
  rw [prod_const, prod_const, card_range, h, val_eps] at this
  rw [val_pow, ← this]

/-- Step 1: if `t` is no `n`-th power, some character with `χ^n = ε` has `χ(t) ≠ 1`. -/
lemma detect {n : ℕ} (hn : n ∣ q - 1) {t : F} (ht : t ≠ 0) (h : ∀ x, x ^ n ≠ t) :
    ∃ χ ∈ chars F n, val χ t ≠ 1 := by
  obtain ⟨m, hm⟩ := hn
  have pos : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [hm, e] at pos
  have power : t ^ m ≠ 1 := by
    intro e
    obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers.mpr (hz (Units.mk0 t ht)))
    have e' : z ^ (j * m) = 1 := by
      change z ^ j = _ at hj
      rw [pow_mul, hj]; ext; simpa using e
    have d := orderOf_dvd_of_pow_eq_one e'
    rw [orderOf_eq_card_of_forall_mem_zpowers hz, card_units, hm] at d
    obtain ⟨c, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right m0 d
    refine h ((z ^ c : Fˣ) : F) ?_
    change z ^ (n * c) = _ at hj
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hj, Units.val_mk0]
  obtain ⟨η, hη⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity F ℂ power
  refine ⟨η ^ m, ?_, ?_⟩
  · rw [mem_chars, ← pow_mul, mul_comm, ← hm, ← card_units,
      ← MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ]
    exact pow_card_eq_one'
  · rw [val_unit _ ht, MulChar.pow_apply' _ m0.ne', ← map_pow]
    exact hη

/-- Step 1. The equation `x^n = t` has `∑ χ(t)` solutions, over the characters with `χ^n = ε`. -/
lemma roots {n : ℕ} (hn : n ∣ q - 1) (t : F) :
    (#{x : F | x ^ n = t} : ℂ) = ∑ χ ∈ chars F n, val χ t := by
  have pos : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have n0 : n ≠ 0 := fun e => by rw [e, zero_dvd_iff] at hn; omega
  by_cases ht : t = 0
  · subst ht
    have one : ({x : F | x ^ n = 0} : Finset F) = {0} := by ext; simp [n0]
    rw [one, card_singleton, sum_eq_single (1 : MulChar F ℂ)]
    · simp
    · exact fun χ _ h => val_zero h
    · exact fun h => absurd (mem_chars.mpr (one_pow n)) h
  by_cases hx : ∃ x, x ^ n = t
  · obtain ⟨x, rfl⟩ := hx
    have x0 : x ≠ 0 := fun e => ht (by rw [e, zero_pow n0])
    rw [sum_congr rfl fun χ hχ => val_npow (mem_chars.mp hχ) x0, sum_const, card_chars hn, nsmul_one]
    refine congrArg Nat.cast (Eq.trans ?_ (card_kernel (G := Fˣ) (n := n) (by rwa [card_units])))
    rw [← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun y => ⟨Units.mk0 (y.1 / x) (div_ne_zero (fun e => ht ?_) x0), ?_⟩,
      fun u => ⟨x * u.1, ?_⟩, fun y => ?_, fun u => ?_⟩
    · rw [← y.2, e, zero_pow n0]
    · ext; simp [div_pow, y.2, x0]
    · rw [mul_pow, ← Units.val_pow_eq_pow_val, u.2, Units.val_one, mul_one]
    · ext; simp [mul_div_cancel₀, x0]
    · ext; simp [x0]
  · push Not at hx
    obtain ⟨η, hη, ne⟩ := detect hn ht hx
    have none : ({x : F | x ^ n = t} : Finset F) = ∅ := by ext x; simp [hx x]
    have perm : val η t * ∑ χ ∈ chars F n, val χ t = ∑ χ ∈ chars F n, val χ t := by
      rw [mul_sum]
      refine sum_equiv (Equiv.mulLeft η) (fun χ => ?_) fun χ _ => ?_
      · simp [mul_pow, mem_chars.mp hη]
      · rw [Equiv.coe_mulLeft, val_unit _ ht, val_unit _ ht, val_unit _ ht, MulChar.mul_apply]
    rw [none, card_empty, Nat.cast_zero]
    by_contra h
    exact ne (mul_eq_right₀ (Ne.symm h) |>.mp perm)

/-- Step 2: if `χ_j = ε`, the `t_i` with `i ≠ j` are free, and the sum is a product. -/
lemma free (b : F) (χ : ι → MulChar F ℂ) (j : ι) (hj : χ j = 1) :
    J b χ = ∏ i : {i // i ≠ j}, ∑ t, val (χ i) t := by
  rw [prod_univ_sum, Fintype.piFinset_univ, J]
  refine sum_bij' (fun t _ => fun i : {i // i ≠ j} => t i)
    (fun v _ => fun i => if h : i = j then b - ∑ i, v i else v ⟨i, h⟩)
    (fun _ _ => mem_univ _) (fun v _ => ?_) (fun t ht => ?_) (fun v _ => ?_) (fun t _ => ?_)
  · rw [mem_filter, Fintype.sum_eq_add_sum_subtype_ne _ j]
    refine ⟨mem_univ _, ?_⟩
    rw [dite_eq_left rfl, sum_congr rfl fun (i : {i // i ≠ j}) _ => dite_eq_right i.2]
    exact sub_add_cancel _ _
  · funext i
    by_cases h : i = j
    · subst h
      have e := (mem_filter.mp ht).2
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at e
      simp only [dite_true]
      exact sub_eq_of_eq_add e.symm
    · simp [h]
  · funext i
    simp [i.2]
  · rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, hj, val_eps, one_mul]

/-- Step 2: all characters are `ε`. -/
lemma allConstant [Nonempty ι] (b : F) :
    J b (fun _ : ι => (1 : MulChar F ℂ)) = (q : ℂ) ^ (Fintype.card ι - 1) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  rw [free b _ j rfl]
  simp [Fintype.card_subtype_compl]

/-- Step 2: some characters are `ε` and some are not. -/
lemma mixed (b : F) (χ : ι → MulChar F ℂ) {i j : ι} (hj : χ j = 1) (hi : χ i ≠ 1) : J b χ = 0 := by
  rw [free b χ j hj]
  exact prod_eq_zero (mem_univ ⟨i, fun e => hi (e ▸ hj)⟩) (sum_val hi)

/-- The families of characters `χ_i ≠ ε` with `χ_i^{n_i} = ε`. -/
def families (F : Type*) [Field F] [Fintype F] (n : ι → ℕ) : Finset (ι → MulChar F ℂ) :=
  (Set.toFinite {χ : ι → MulChar F ℂ | ∀ i, χ i ≠ 1 ∧ χ i ^ n i = 1}).toFinset

@[simp] lemma mem_families {n : ι → ℕ} {χ : ι → MulChar F ℂ} :
    χ ∈ families F n ↔ ∀ i, χ i ≠ 1 ∧ χ i ^ n i = 1 := by simp [families]

lemma card_families {n : ι → ℕ} (hn : ∀ i, n i ∣ q - 1) :
    (families F n).card = ∏ i, (n i - 1) := by
  have : families F n = Fintype.piFinset fun i => (chars F (n i)).erase 1 := by ext; simp
  rw [this, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  rw [card_erase_of_mem (mem_chars.mpr (one_pow _)), card_chars (hn i)]

/-- Step 2. The formula for every `b`, also for `b = 0`. -/
lemma formula [Nonempty ι] {n : ι → ℕ} (hn : ∀ i, n i ∣ q - 1) {a : ι → F} (ha : ∀ i, a i ≠ 0)
    (b : F) :
    (Nat.card {x : ι → F // ∑ i, a i * x i ^ n i = b} : ℂ) = (q : ℂ) ^ (Fintype.card ι - 1) +
      ∑ χ ∈ families F n, (∏ i, conj (val (χ i) (a i))) * J b χ := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have sizes : #{x : ι → F | ∑ i, a i * x i ^ n i = b} =
      ∑ t : ι → F with ∑ i, t i = b, ∏ i, #{x : F | x ^ n i = (a i)⁻¹ * t i} := by
    rw [card_eq_sum_card_fiberwise (f := fun x i => a i * x i ^ n i)
      (t := {t : ι → F | ∑ i, t i = b}) (fun x hx => by simpa using hx)]
    refine sum_congr rfl fun t ht => ?_
    rw [← Fintype.card_piFinset]
    congr 1
    ext x
    have e (i : ι) : a i * x i ^ n i = t i ↔ x i ^ n i = (a i)⁻¹ * t i :=
      (eq_inv_mul_iff_mul_eq₀ (ha i)).symm
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, ← e, funext_iff]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [sum_congr rfl fun i _ => h i]
    exact (mem_filter.mp ht).2
  have all : (#{x : ι → F | ∑ i, a i * x i ^ n i = b} : ℂ) =
      ∑ χ ∈ Fintype.piFinset fun i => chars F (n i), (∏ i, conj (val (χ i) (a i))) * J b χ := by
    rw [sizes]
    push_cast
    simp only [roots (hn _), prod_univ_sum]
    rw [sum_comm]
    refine sum_congr rfl fun χ _ => ?_
    rw [J, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [val_mul, val_inv _ (ha i)]
  have out : (fun _ => 1) ∉ families F n := fun h =>
    (mem_families.mp h (Classical.arbitrary ι)).1 rfl
  rw [all, ← allConstant (F := F) (ι := ι) b]
  have ins : (∏ i, conj (val (1 : MulChar F ℂ) (a i))) * J b (fun _ : ι => (1 : MulChar F ℂ)) =
      J b (fun _ : ι => (1 : MulChar F ℂ)) := by simp
  rw [← ins, ← sum_insert (f := fun χ : ι → MulChar F ℂ => (∏ i, conj (val (χ i) (a i))) * J b χ) out]
  symm
  refine sum_subset (fun χ hχ => ?_) fun χ hχ no => ?_
  · rw [Fintype.mem_piFinset]
    rcases mem_insert.mp hχ with rfl | h
    · simp
    · exact fun i => mem_chars.mpr (mem_families.mp h i).2
  · rw [mem_insert, not_or, mem_families] at no
    obtain ⟨i, hi⟩ : ∃ i, χ i ≠ 1 := by
      by_contra h; push Not at h; exact no.1 (funext h)
    obtain ⟨j, hj⟩ : ∃ j, χ j = 1 := by
      by_contra h
      push Not at h
      exact no.2 fun i => ⟨h i, mem_chars.mp (Fintype.mem_piFinset.mp hχ i)⟩
    rw [mixed b χ hj hi, mul_zero]

/-- Step 2: the size of the Jacobi sums. -/
lemma bound [Nonempty ι] {χ : ι → MulChar F ℂ} (hχ : ∀ i, χ i ≠ 1) {b : F} (hb : b ≠ 0)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖J b χ‖ ≤ (q : ℝ) ^ (((Fintype.card ι : ℝ) - 1) / 2) := by
  obtain ⟨h₁, h₂⟩ := JacobiSums.general hψ hχ
  by_cases h : ∏ i, χ i = 1
  · rw [(h₂ h).2.2 b hb]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.one_lt_card.le) (by linarith)
  · exact ((h₁ h).2.2 b hb).le

/-- nt.finite-equations.diagonal.proof. -/
theorem diagonal (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn : ∀ i, n i ∣ Fintype.card F - 1) (a : Fin k → F) (ha : ∀ i, a i ≠ 0) (b : F) (hb : b ≠ 0) :
    (Nat.card {x : Fin k → F // ∑ i, a i * x i ^ n i = b} : ℂ) = (Fintype.card F : ℂ) ^ (k - 1) +
      ∑ χ ∈ families F n, (∏ i, conj (val (χ i) (a i))) * J b χ ∧
    |(Nat.card {x : Fin k → F // ∑ i, a i * x i ^ n i = b} : ℝ) - (Fintype.card F : ℝ) ^ (k - 1)| ≤
      (∏ i, ((n i : ℝ) - 1)) * (Fintype.card F : ℝ) ^ (((k : ℝ) - 1) / 2) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have f := formula hn ha b
  rw [Fintype.card_fin] at f
  refine ⟨f, ?_⟩
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let := ZMod.algebra F p
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_natCast, f, add_sub_cancel_left]
  refine (norm_sum_le_of_le (families F n) (f := fun χ => (∏ i, conj (val (χ i) (a i))) * J b χ)
    (n := fun _ => (Fintype.card F : ℝ) ^ (((k : ℝ) - 1) / 2)) fun χ hχ => ?_).trans ?_
  · rw [norm_mul, norm_prod, prod_eq_one fun i _ => by rw [Complex.norm_conj, norm_val _ (ha i)],
      one_mul]
    simpa using bound (fun i => (mem_families.mp hχ i).1) hb (psi_ne_one F p)
  · have pos (i : Fin k) : 1 ≤ n i := Nat.pos_of_ne_zero fun e => by
      have := hn i
      rw [e, zero_dvd_iff] at this
      have := Fintype.one_lt_card (α := F)
      omega
    rw [sum_const, card_families hn, nsmul_eq_mul, Nat.cast_prod,
      prod_congr rfl fun i _ => by rw [Nat.cast_sub (pos i), Nat.cast_one]]

end Arche.Lessons.FiniteEquations.Diagonal
