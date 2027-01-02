import Mathlib
import Arche.Lessons.Ergodic.Mixing

/-! `ana.orbit-means.triangle-of-coins.proof`: Ledrappier's example on a half plane. Each cell is the
value of a Laurent polynomial over the field with two elements at the row of coins. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open LaurentPolynomial (T)
open scoped ENNReal

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.Triangle

/-- The field with two elements. -/
abbrev K := ZMod 2

/-- The space `K[u,u⁻¹]`; `T k` is `u^k`. -/
abbrev V := LaurentPolynomial K

/-- `c(r) = ∑ r_k c(k,0)`, for the row `x` of the coins `c(k,0)`. -/
def val (x : ℤ → K) : V →ₗ[K] K :=
  Finsupp.linearCombination K x ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma val_apply (x : ℤ → K) (r : V) : val x r = r.coeff.sum fun k a => a * x k := rfl

lemma val_T (x : ℤ → K) (k : ℤ) : val x (T k) = x k := by
  rw [val_apply]
  change (Finsupp.single k (1 : K)).sum _ = _
  simp

/-- The rule `c(i,j+1) = c(i,j) + c(i+1,j)`, beginning with the row `x`. -/
def cell (x : ℤ → K) : ℤ → ℕ → K
  | i, 0 => x i
  | i, j + 1 => cell x i j + cell x (i + 1) j

/-- The polynomial `u^i (1+u)^j`. -/
def poly (i : ℤ) (j : ℕ) : V := T i * (1 + T 1) ^ j

lemma poly_succ (i : ℤ) (j : ℕ) : poly i (j + 1) = poly i j + poly (i + 1) j := by
  rw [poly, poly, poly, LaurentPolynomial.T_add]; ring

theorem cell_eq (x : ℤ → K) (i : ℤ) (j : ℕ) : cell x i j = val x (poly i j) := by
  induction j generalizing i with
  | zero => simp [cell, poly, val_T]
  | succ j ih => rw [cell, ih, ih, poly_succ, map_add]

lemma poly_mul (a i : ℤ) (b j : ℕ) : poly a b * poly i j = poly (i + a) (j + b) := by
  simp only [poly, LaurentPolynomial.T_add]; ring

/-! ### The highest and the lowest exponent -/

def High (r : V) (n : ℤ) : Prop := r.coeff n ≠ 0 ∧ ∀ k, n < k → r.coeff k = 0
def Low (r : V) (n : ℤ) : Prop := r.coeff n ≠ 0 ∧ ∀ k, k < n → r.coeff k = 0

lemma High.unique {r : V} {m n : ℤ} (h : High r m) (h' : High r n) : m = n :=
  le_antisymm (not_lt.1 fun l => h.1 (h'.2 _ l)) (not_lt.1 fun l => h'.1 (h.2 _ l))

lemma Low.unique {r : V} {m n : ℤ} (h : Low r m) (h' : Low r n) : m = n :=
  le_antisymm (not_lt.1 fun l => h'.1 (h.2 _ l)) (not_lt.1 fun l => h.1 (h'.2 _ l))

lemma exists_high {r : V} (h : r ≠ 0) : ∃ n, High r n := by
  have ne : r.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using h)
  refine ⟨r.coeff.support.max' ne, Finsupp.mem_support_iff.1 (Finset.max'_mem _ ne), fun k hk => ?_⟩
  by_contra hn
  exact (Finset.le_max' _ k (Finsupp.mem_support_iff.2 hn)).not_gt hk

lemma exists_low {r : V} (h : r ≠ 0) : ∃ n, Low r n := by
  have ne : r.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using h)
  refine ⟨r.coeff.support.min' ne, Finsupp.mem_support_iff.1 (Finset.min'_mem _ ne), fun k hk => ?_⟩
  by_contra hn
  exact (Finset.min'_le _ k (Finsupp.mem_support_iff.2 hn)).not_gt hk

lemma coeff_T_mul (a k : ℤ) (r : V) : (T a * r).coeff k = r.coeff (k - a) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (k - a) (fun m _ => by omega), one_mul]

lemma High.T_mul {r : V} {n : ℤ} (h : High r n) (a : ℤ) : High (T a * r) (n + a) :=
  ⟨by rw [coeff_T_mul, add_sub_cancel_right]; exact h.1,
    fun k hk => by rw [coeff_T_mul]; exact h.2 _ (by omega)⟩

lemma Low.T_mul {r : V} {n : ℤ} (h : Low r n) (a : ℤ) : Low (T a * r) (n + a) :=
  ⟨by rw [coeff_T_mul, add_sub_cancel_right]; exact h.1,
    fun k hk => by rw [coeff_T_mul]; exact h.2 _ (by omega)⟩

lemma coeff_one_add (k : ℤ) (r : V) : ((1 + T 1) * r).coeff k = r.coeff k + r.coeff (k - 1) := by
  rw [add_mul, one_mul, AddMonoidAlgebra.coeff_add, add_apply, coeff_T_mul]

/-- Multiplication by `u^a (1+u)^b` raises the highest exponent by `a + b`. -/
lemma High.poly_mul {r : V} {n : ℤ} (h : High r n) (a : ℤ) (b : ℕ) :
    High (poly a b * r) (n + a + b) := by
  have e (b : ℕ) : High ((1 + T 1) ^ b * r) (n + b) := by
    induction b with
    | zero => simpa using h
    | succ b ih =>
      rw [pow_succ', mul_assoc]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [coeff_one_add, ih.2 _ (by push_cast; omega), zero_add]
        convert ih.1 using 2; push_cast; ring
      · push_cast at hk
        rw [coeff_one_add, ih.2 _ (by omega), ih.2 _ (by omega), add_zero]
  rw [poly, mul_assoc]
  convert (e b).T_mul a using 1; ring

/-- It raises the lowest exponent by `a`. -/
lemma Low.poly_mul {r : V} {n : ℤ} (h : Low r n) (a : ℤ) (b : ℕ) : Low (poly a b * r) (n + a) := by
  have e (b : ℕ) : Low ((1 + T 1) ^ b * r) n := by
    induction b with
    | zero => simpa using h
    | succ b ih =>
      rw [pow_succ', mul_assoc]
      refine ⟨?_, fun k hk => ?_⟩
      · rw [coeff_one_add, ih.2 (n - 1) (by omega), add_zero]; exact ih.1
      · rw [coeff_one_add, ih.2 _ hk, ih.2 _ (by omega), add_zero]
  rw [poly, mul_assoc]
  exact (e b).T_mul a

lemma poly_ne_zero (a : ℤ) (b : ℕ) : poly a b ≠ 0 := by
  have h1 : Low (1 : V) 0 := by
    rw [← LaurentPolynomial.T_zero]
    exact ⟨by simp, fun k hk => by rw [LaurentPolynomial.T_apply, ite_eq_right hk.ne]⟩
  intro h
  have := (h1.poly_mul a b).1
  simp [h] at this

/-! ### Step 1: linearly independent polynomials give independent coins -/

/-- The coins: independent, each `0` or `1` with the chance `1/2`. -/
structure Coins {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → K) : Prop where
  meas : ∀ k, Measurable (X k)
  indep : iIndepFun X P
  fair : ∀ k v, P {ω | X k ω = v} = 1 / 2

/-- The row of the coins at `ω`. -/
abbrev row {Ω : Type*} (X : ℤ → Ω → K) (ω : Ω) : ℤ → K := fun k => X k ω

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → K}

omit [IsProbabilityMeasure P] in
lemma measurable_val (hX : Coins P X) (r : V) : Measurable fun ω => val (row X ω) r := by
  simp only [val_apply, Finsupp.sum]
  exact Finset.measurable_fun_sum _ fun k _ =>
    (Measurable.of_discrete (f := fun a : K => r.coeff k * a)).comp (hX.meas k)

/-- The rows of a linear map that are linearly independent make it surjective. -/
lemma rows_onto {ι : Type*} [Fintype ι] {r : ι → V} (hr : LinearIndependent K r) (N : Finset ℤ)
    (hN : ∀ i, (r i).coeff.support ⊆ N) :
    Function.Surjective (LinearMap.pi fun i => ∑ k : N, (r i).coeff k • LinearMap.proj k :
      (N → K) →ₗ[K] (ι → K)) := by
  classical
  set L : (N → K) →ₗ[K] (ι → K) := LinearMap.pi fun i => ∑ k : N, (r i).coeff k • LinearMap.proj k
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply f0
  have rel : ∑ i, f (Pi.single i 1) • r i = 0 := by
    ext k
    rw [AddMonoidAlgebra.coeff_sum, sum_apply]
    by_cases hk : k ∈ N
    · have h0 : f (L (Pi.single ⟨k, hk⟩ 1)) = 0 := hf ⟨_, rfl⟩
      have h1 : L (Pi.single ⟨k, hk⟩ 1) = fun i => (r i).coeff k := by
        funext i
        simp [L, Pi.single_apply]
      rw [h1, LinearMap.pi_apply_eq_sum_univ f] at h0
      rw [AddMonoidAlgebra.coeff_zero, zero_apply, ← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (fun j => if i = j then (1 : K) else 0) = Pi.single i 1 := by
        funext j; simp [Pi.single_apply, eq_comm]
      rw [this]
      simp [mul_comm]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have : (r i).coeff k = 0 := Finsupp.notMem_support_iff.1 fun h => hk (hN i h)
      simp [this]
  have h := Fintype.linearIndependent_iff.1 hr _ rel
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  simpa using h i

omit [IsProbabilityMeasure P] in
/-- Step 1, by counting the outcomes of the finitely many coins that occur. -/
theorem uniform (hX : Coins P X) {ι : Type*} [Fintype ι] {r : ι → V} (hr : LinearIndependent K r)
    (v : ι → K) : P {ω | ∀ i, val (row X ω) (r i) = v i} = (1 / 2) ^ Fintype.card ι := by
  classical
  let N : Finset ℤ := Finset.univ.biUnion fun i => (r i).coeff.support
  have hN (i : ι) : (r i).coeff.support ⊆ N :=
    Finset.subset_biUnion_of_mem (fun i => (r i).coeff.support) (Finset.mem_univ i)
  let L : (N → K) →ₗ[K] (ι → K) := LinearMap.pi fun i => ∑ k : N, (r i).coeff k • LinearMap.proj k
  have hL : Function.Surjective L := rows_onto hr N hN
  have hval (ω : Ω) (i : ι) : val (row X ω) (r i) = L (fun k => X k ω) i := by
    rw [val_apply, Finsupp.sum_of_support_subset _ (hN i) _ (by simp)]
    simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact (Finset.sum_coe_sort N fun k => (r i).coeff k * X k ω).symm
  -- each outcome of the `N` coins has the chance `2^{-N}`
  have outcome (w : N → K) : P {ω | (fun k : N => X k ω) = w} = (1 / 2) ^ N.card := by
    let s : ℤ → Set K := fun k => if h : k ∈ N then {w ⟨k, h⟩} else univ
    have e : {ω | (fun k : N => X k ω) = w} = ⋂ k ∈ N, X k ⁻¹' s k := by
      ext ω
      simp only [mem_ofPred_eq, funext_iff, mem_iInter, mem_preimage, Subtype.forall]
      exact forall₂_congr fun k hk => by simp [s, hk]
    rw [e, hX.indep.measure_inter_preimage_eq_mul N fun _ _ => MeasurableSet.of_discrete,
      ← Finset.prod_const]
    refine Finset.prod_congr rfl fun k hk => ?_
    have : X k ⁻¹' s k = {ω | X k ω = w ⟨k, hk⟩} := by ext; simp [s, hk]
    rw [this, hX.fair]
  -- each value is taken by the same number of outcomes
  let F (v : ι → K) : Finset (N → K) := Finset.univ.filter fun w => L w = v
  have count : (F v).card * 2 ^ Fintype.card ι = 2 ^ N.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := L) (s := Finset.univ) (t := Finset.univ)
      fun _ _ => by simp
    rw [Finset.sum_congr rfl fun u _ => AddMonoidHom.card_fiber_eq_of_mem_range L (hL u) (hL v)]
      at h
    simp only [Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.sum_const,
      smul_eq_mul, Fintype.card_coe] at h
    rw [h, mul_comm]
  have split : {ω | ∀ i, val (row X ω) (r i) = v i} =
      ⋃ w ∈ F v, {ω | (fun k : N => X k ω) = w} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, F, Finset.mem_filter, Finset.mem_univ, true_and, hval]
    exact ⟨fun h => ⟨_, funext h, rfl⟩, by rintro ⟨w, h, rfl⟩ i; exact congrFun h i⟩
  have mw (w : N → K) : MeasurableSet {ω | (fun k : N => X k ω) = w} :=
    (Measurable.of_eval fun k : N => hX.meas k) (measurableSet_singleton w)
  rw [split, measure_biUnion_finset
    (fun w _ w' _ h => disjoint_left.2 fun ω (h1 : (fun k : N => X k ω) = w)
      (h2 : (fun k : N => X k ω) = w') => h (h1.symm.trans h2))
    fun w _ => mw w,
    Finset.sum_congr rfl fun w _ => outcome w, Finset.sum_const, nsmul_eq_mul]
  have two (n : ℕ) : (2 : ℝ≥0∞) ^ n * (1 / 2) ^ n = 1 := by
    rw [← mul_pow, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  calc ((F v).card : ℝ≥0∞) * (1 / 2) ^ N.card
      = ((F v).card * 2 ^ Fintype.card ι : ℕ) * (1 / 2) ^ N.card * (1 / 2) ^ Fintype.card ι := by
        push_cast
        rw [mul_right_comm, mul_assoc ((F v).card : ℝ≥0∞), two, mul_one]
    _ = _ := by rw [count]; push_cast; rw [two, one_mul]

omit [IsProbabilityMeasure P] in
/-- Each single value is a fair coin. -/
theorem fair (hX : Coins P X) {r : V} (hr : r ≠ 0) (v : K) :
    P {ω | val (row X ω) r = v} = 1 / 2 := by
  simpa using uniform hX (ι := Unit) (r := fun _ => r)
    (linearIndependent_unique_iff.2 hr) fun _ => v

/-- And the values are independent. -/
theorem independent (hX : Coins P X) {ι : Type*} {r : ι → V} (hr : LinearIndependent K r) :
    iIndepFun (fun i ω => val (row X ω) (r i)) P := by
  rw [iIndepFun_iff_finset]
  intro s
  change iIndepFun (fun (i : s) ω => val (row X ω) (r i)) P
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_val hX _).aemeasurable]
  refine Measure.ext_of_singleton fun v => ?_
  rw [Measure.map_apply (Measurable.of_eval fun i => measurable_val hX _)
    (measurableSet_singleton _), Measure.pi_singleton]
  have h := uniform hX (hr.comp ((↑) : s → ι) Subtype.val_injective) v
  convert h using 1
  · congr 1; ext ω; simp [funext_iff]
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.map_apply (measurable_val hX _) (measurableSet_singleton _)]
    exact fair hX (hr.ne_zero _) _

/-! ### Step 2: moving is multiplication -/

/-- A largest linearly independent part, by which the others are expressed. -/
lemma exists_part {ι : Type*} [Fintype ι] (r : ι → V) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ι) (g : ι → κ → K), LinearIndependent K (r ∘ a) ∧
      Submodule.span K (range (r ∘ a)) = Submodule.span K (range r) ∧
      ∀ i, r i = ∑ j, g i j • r (a j) := by
  classical
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' K r
  have : Finite κ := Finite.of_injective a ha
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have hs' : Submodule.span K (range (r ∘ (a ∘ e.symm))) = Submodule.span K (range r) := by
    rw [← hs, ← Function.comp_assoc, e.symm.surjective.range_comp]
  have hm (i : ι) : ∃ c : Fin n → K, ∑ j, c j • (r ∘ (a ∘ e.symm)) j = r i :=
    (Submodule.mem_span_range_iff_exists_fun K).1 (hs' ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose g hg using hm
  exact ⟨Fin n, inferInstance, a ∘ e.symm, g, hl.comp _ e.symm.injective, hs',
    fun i => (hg i).symm⟩

lemma mul_independent {ι : Type*} {r : ι → V} (hr : LinearIndependent K r) {m : V} (hm : m ≠ 0) :
    LinearIndependent K fun i => m * r i :=
  hr.map' (LinearMap.mulLeft K m)
    (LinearMap.ker_eq_bot.2 fun _ _ h => mul_left_cancel₀ hm h)

omit [IsProbabilityMeasure P] in
/-- The values of a finite family and of its multiple by `m ≠ 0` have the same joint law. -/
theorem same_law (hX : Coins P X) {ι : Type*} [Fintype ι] (r : ι → V) {m : V} (hm : m ≠ 0) :
    P.map (fun ω i => val (row X ω) (m * r i)) = P.map fun ω i => val (row X ω) (r i) := by
  obtain ⟨κ, _, a, g, hl, -, hg⟩ := exists_part r
  let G : (κ → K) → ι → K := fun w i => ∑ j, g i j * w j
  have base : P.map (fun ω j => val (row X ω) (m * r (a j))) =
      P.map fun ω j => val (row X ω) (r (a j)) := by
    refine Measure.ext_of_singleton fun v => ?_
    rw [Measure.map_apply (Measurable.of_eval fun i => measurable_val hX _)
      (measurableSet_singleton _), Measure.map_apply
      (Measurable.of_eval fun i => measurable_val hX _) (measurableSet_singleton _)]
    have h1 := uniform hX hl v
    have h2 := uniform hX (mul_independent hl hm) v
    simpa only [preimage, mem_singleton_iff, funext_iff, Function.comp_apply] using h2.trans h1.symm
  have e1 : (fun ω i => val (row X ω) (m * r i)) = G ∘ fun ω j => val (row X ω) (m * r (a j)) := by
    funext ω i
    conv_lhs => rw [hg i, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, map_smul, smul_eq_mul]
  have e2 : (fun ω i => val (row X ω) (r i)) = G ∘ fun ω j => val (row X ω) (r (a j)) := by
    funext ω i
    conv_lhs => rw [hg i, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  rw [e1, e2, ← Measure.map_map (Measurable.of_discrete)
    (Measurable.of_eval fun i => measurable_val hX _), base, Measure.map_map Measurable.of_discrete
    (Measurable.of_eval fun i => measurable_val hX _)]

/-- All cells together. An event that is described by the cells is `{ω | cells X ω ∈ S}`. -/
def cells (X : ℤ → Ω → K) (ω : Ω) : ℤ × ℕ → K := fun c => cell (row X ω) c.1 c.2

/-- Replace each `c(i,j)` by `c(i+a,j+b)`. The event moved by `d` is `{ω | move d (cells X ω) ∈ S}`. -/
def move (d : ℤ × ℕ) (z : ℤ × ℕ → K) : ℤ × ℕ → K := fun c => z (c.1 + d.1, c.2 + d.2)

lemma measurable_move (d : ℤ × ℕ) : Measurable (move d) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

omit [IsProbabilityMeasure P] in
lemma measurable_cells (hX : Coins P X) : Measurable (cells X) :=
  Measurable.of_eval fun c => by simpa only [cells, cell_eq] using measurable_val hX _

omit [MeasurableSpace Ω] in
/-- Moving the event by `d` multiplies the polynomials by `u^a (1+u)^b`. -/
lemma move_cells (d : ℤ × ℕ) (ω : Ω) (c : ℤ × ℕ) :
    move d (cells X ω) c = val (row X ω) (poly d.1 d.2 * poly c.1 c.2) := by
  rw [poly_mul, ← cell_eq]; rfl

/-- Finitely many cells and the moved cells have the same law, and so have all. -/
theorem law_moved (hX : Coins P X) (d : ℤ × ℕ) :
    MeasurePreserving (move d) (P.map (cells X)) (P.map (cells X)) := by
  have hc := measurable_cells hX
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hc.aemeasurable).2 inferInstance
  refine ⟨measurable_move d, ?_⟩
  refine IsProjectiveLimit.unique (P := fun J => (P.map (cells X)).map J.restrict)
    (fun J => ?_) fun J => rfl
  change _ = (P.map (cells X)).map J.restrict
  rw [Measure.map_map (measurable_move d) hc, Measure.map_map (Finset.measurable_restrict J)
    ((measurable_move d).comp hc), Measure.map_map (Finset.measurable_restrict J) hc]
  have h := same_law hX (fun c : J => poly c.1.1 c.1.2) (poly_ne_zero d.1 d.2)
  convert h using 2
  · funext ω c; exact move_cells d ω c
  · funext ω c; exact cell_eq _ _ _

/-- The powers `u^i` are linearly independent, and so are the polynomials of one row. -/
lemma row_independent (j : ℕ) : LinearIndependent K fun i => poly i j := by
  have h : LinearIndependent K (fun i : ℤ => (T i : V)) :=
    LinearIndependent.of_comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
      (Finsupp.linearIndependent_single_one K ℤ)
  have := mul_independent h (m := (1 + T 1 : V) ^ j) (by simpa [poly] using poly_ne_zero 0 j)
  simpa only [poly, mul_comm] using this

/-! ### Step 3: two far windows -/

/-- For all but finitely many `(a,b)` the two spaces have only `0` in common. -/
lemma finite_exceptions (E F : Submodule K V) [Finite E] [Finite F] :
    {d : ℤ × ℕ | ¬ Disjoint (E.map (LinearMap.mulLeft K (poly d.1 d.2))) F}.Finite := by
  have sub : {d : ℤ × ℕ | ¬ Disjoint (E.map (LinearMap.mulLeft K (poly d.1 d.2))) F} ⊆
      ⋃ p : E × F, {d | (p.1 : V) ≠ 0 ∧ poly d.1 d.2 * p.1 = p.2} := by
    intro d hd
    rw [mem_ofPred_eq, Submodule.disjoint_def] at hd
    push Not at hd
    obtain ⟨s, ⟨r, hr, e⟩, hs, s0⟩ := hd
    refine mem_iUnion.2 ⟨(⟨r, hr⟩, ⟨s, hs⟩), ?_, e⟩
    rintro (rfl : r = 0)
    exact s0 (by rw [← e, map_zero])
  refine (finite_iUnion fun p => Set.Subsingleton.finite ?_).subset sub
  rintro d ⟨r0, hd⟩ d' ⟨-, hd'⟩
  obtain ⟨n, hn⟩ := exists_high r0
  obtain ⟨l, hl⟩ := exists_low r0
  have h1 := (hn.poly_mul d.1 d.2).unique (by rw [hd, ← hd']; exact hn.poly_mul d'.1 d'.2)
  have h2 := (hl.poly_mul d.1 d.2).unique (by rw [hd, ← hd']; exact hl.poly_mul d'.1 d'.2)
  exact Prod.ext (by omega) (by omega)

/-- If the two spaces have only `0` in common, the moved event and the other are independent. -/
lemma windows_independent (hX : Coins P X) {ι ι' : Type*} [Fintype ι] [Fintype ι'] (r : ι → V)
    (r' : ι' → V) {m : V} (hm : m ≠ 0) (hd : Disjoint
      ((Submodule.span K (range r)).map (LinearMap.mulLeft K m)) (Submodule.span K (range r'))) :
    IndepFun (fun ω i => val (row X ω) (m * r i)) (fun ω i => val (row X ω) (r' i)) P := by
  classical
  obtain ⟨κ, _, a, g, hl, hs, hg⟩ := exists_part r
  obtain ⟨κ', _, a', g', hl', hs', hg'⟩ := exists_part r'
  have both : LinearIndependent K (Sum.elim (fun j => m * r (a j)) (r' ∘ a')) := by
    refine (mul_independent hl hm).sum_type hl' ?_
    rw [hs']
    convert hd using 1
    rw [← hs, Submodule.map_span, ← range_comp]
    rfl
  let S : Finset (κ ⊕ κ') := Finset.univ.image Sum.inl
  let S' : Finset (κ ⊕ κ') := Finset.univ.image Sum.inr
  have dS : Disjoint S S' := by
    rw [Finset.disjoint_left]; simp [S, S']
  have h := (independent hX both).indepFun_finset S S' dS fun _ => measurable_val hX _
  have h2 := h.comp
    (φ := fun w i => ∑ j, g i j * w ⟨Sum.inl j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    (ψ := fun w i => ∑ j, g' i j * w ⟨Sum.inr j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    Measurable.of_discrete Measurable.of_discrete
  convert h2 using 1
  · funext ω i
    conv_lhs => rw [hg i, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, map_smul, smul_eq_mul]; rfl
  · funext ω i
    conv_lhs => rw [hg' i, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; rfl

/-- Part (b) for events that are described by finitely many cells: the chance is equal to the
product for all but finitely many `(a,b)`. -/
lemma finite_windows (hX : Coins P X) {A B : Set (ℤ × ℕ → K)}
    (hA : A ∈ measurableCylinders fun _ : ℤ × ℕ => K)
    (hB : B ∈ measurableCylinders fun _ : ℤ × ℕ => K) :
    ∀ᶠ d in cofinite, (P.map (cells X)).real (move d ⁻¹' A ∩ B) =
      (P.map (cells X)).real A * (P.map (cells X)).real B := by
  obtain ⟨J, S, mS, rfl⟩ := (mem_measurableCylinders _).1 hA
  obtain ⟨J', S', mS', rfl⟩ := (mem_measurableCylinders _).1 hB
  have hc := measurable_cells hX
  let r (J : Finset (ℤ × ℕ)) : J → V := fun c => poly c.1.1 c.1.2
  have fin (J : Finset (ℤ × ℕ)) : Finite (Submodule.span K (range (r J))) :=
    have := FiniteDimensional.span_of_finite K (finite_range (r J))
    Module.finite_of_finite K
  have := fin J
  have := fin J'
  filter_upwards [(finite_exceptions (Submodule.span K (range (r J)))
    (Submodule.span K (range (r J')))).compl_mem_cofinite] with d hd
  rw [mem_compl_iff, mem_ofPred_eq, not_not] at hd
  have h := windows_independent hX (r J) (r J') (poly_ne_zero d.1 d.2) hd
  have h1 := h.measure_inter_preimage_eq_mul S S' mS mS'
  have mA : MeasurableSet (cylinder (α := fun _ : ℤ × ℕ => K) J S) :=
    mS.preimage (Finset.measurable_restrict (X := fun _ : ℤ × ℕ => K) J)
  have mB : MeasurableSet (cylinder (α := fun _ : ℤ × ℕ => K) J' S') :=
    mS'.preimage (Finset.measurable_restrict (X := fun _ : ℤ × ℕ => K) J')
  have eA : (fun ω i => val (row X ω) (poly d.1 d.2 * r J i)) ⁻¹' S =
      cells X ⁻¹' (move d ⁻¹' cylinder J S) := by
    ext ω
    simp only [mem_preimage, mem_cylinder]
    exact iff_of_eq (congrArg (· ∈ S) (funext fun c => (move_cells d ω c).symm))
  have eB : (fun ω i => val (row X ω) (r J' i)) ⁻¹' S' = cells X ⁻¹' cylinder J' S' := by
    ext ω
    simp only [mem_preimage, mem_cylinder]
    exact iff_of_eq (congrArg (· ∈ S') (funext fun c => (cell_eq _ _ _).symm))
  rw [eA, eB, ← preimage_inter, ← Measure.map_apply hc ((measurable_move d mA).inter mB),
    ← Measure.map_apply hc (measurable_move d mA), ← Measure.map_apply hc mB,
    (law_moved hX d).measure_preimage mA.nullMeasurableSet] at h1
  rw [measureReal_def, h1, ENNReal.toReal_mul]; rfl

open Arche.Lessons.Ergodic.Mixing in
/-- Part (b): every event is approximated by events that are described by finitely many cells, and
the passage is the one for the mixing maps. -/
theorem two_places (hX : Coins P X) {A B : Set (ℤ × ℕ → K)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Tendsto (fun d => (P.map (cells X)).real (move d ⁻¹' A ∩ B)) cofinite
      (𝓝 ((P.map (cells X)).real A * (P.map (cells X)).real B)) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P)
    (measurable_cells hX).aemeasurable).2 inferInstance
  set μ := P.map (cells X)
  have mc : ∀ U ∈ measurableCylinders fun _ : ℤ × ℕ => K, MeasurableSet U :=
    fun U hU => MeasurableSet.of_mem_measurableCylinders hU
  have dense : DenseFamily μ (measurableCylinders fun _ : ℤ × ℕ => K) := by
    intro A hA ε he
    obtain ⟨U, hU, h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      (C := measurableCylinders fun _ : ℤ × ℕ => K)
      ⟨empty_mem_measurableCylinders _, fun _ _ => union_mem_measurableCylinders,
        fun _ _ => sdiff_mem_measurableCylinders⟩
      ⟨{univ}, countable_singleton _,
        singleton_subset_iff.2 (univ_mem_measurableCylinders fun _ : ℤ × ℕ => K), by simp⟩
      generateFrom_measurableCylinders.symm hA (ENNReal.ofReal_pos.2 he)
    refine ⟨1, fun _ => U, fun _ => hU, fun i j h => (h (Subsingleton.elim _ _)).elim, ?_⟩
    rw [iUnion_const, measureReal_def]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h
  have one (A : Set (ℤ × ℕ → K)) : μ.real A ≤ 1 :=
    (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  -- count the pairs `(a,b)`
  let e : ℕ ≃ ℤ × ℕ := (Denumerable.eqv (ℤ × ℕ)).symm
  have he : Tendsto e atTop cofinite := Nat.cofinite_eq_atTop ▸ e.injective.tendsto_cofinite
  have first (W) (hW : W ∈ measurableCylinders fun _ : ℤ × ℕ => K) :=
    extendOne mc dense (fun n => move (e n)) (fun _ => W) (fun n => law_moved hX _)
      (fun _ => mc W hW) _ measureReal_nonneg (one W) (fun U hU => tendsto_const_nhds.congr'
        ((he.eventually (finite_windows hX hU hW)).mono fun _ h => h.symm)) A hA
  have second := extendOne mc dense (fun _ => id) (fun n => move (e n) ⁻¹' A)
    (fun _ => MeasurePreserving.id μ) (fun n => measurable_move _ hA) _ measureReal_nonneg (one A)
    (fun U hU => by
      simpa only [preimage_id, inter_comm U, mul_comm (μ.real U)] using first U hU) B hB
  have back : Tendsto e.symm cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ e.symm.injective.tendsto_cofinite
  have h := second.comp back
  simpa only [Function.comp_def, preimage_id, inter_comm B, mul_comm (μ.real B),
    Equiv.apply_symm_apply] using h

/-! ### Step 4: three places -/

/-- In characteristic two the square of a sum is the sum of the squares. -/
lemma sq_add (r s : V) : (r + s) ^ 2 = r ^ 2 + s ^ 2 := by
  have : CharP V 2 := charP_of_injective_algebraMap (algebraMap K V).injective 2
  exact CharTwo.add_sq r s

lemma one_add_pow (n : ℕ) : (1 + T 1 : V) ^ 2 ^ n = 1 + T (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, sq_add, one_pow, LaurentPolynomial.T_pow]
    congr 2; push_cast; ring

lemma poly_three (n : ℕ) (i : ℤ) (j : ℕ) : poly i (j + 2 ^ n) = poly i j + poly (i + 2 ^ n) j := by
  rw [poly, pow_add, one_add_pow, poly, poly, LaurentPolynomial.T_add]; ring

/-- ana.orbit-means.triangle-of-coins.proof. All parts of the statement, for coins on any probability
space. (a) An event `cells X ∈ S` and the moved event have the same chance, and each row consists of
independent fair coins. (b) If `(a,b)` leaves every finite set, the chance of the moved event
together with another tends to the product. (c) Three far places depend on each other: the third is
the sum of the two others, and the chance that all three are `0` is `1/4`, and not `1/8`. -/
theorem triangle_of_coins (hX : Coins P X) :
    ((∀ (d : ℤ × ℕ) (S : Set (ℤ × ℕ → K)), MeasurableSet S →
        P {ω | move d (cells X ω) ∈ S} = P {ω | cells X ω ∈ S}) ∧
      ∀ j : ℕ, iIndepFun (fun i ω => cell (row X ω) i j) P ∧
        ∀ i v, P {ω | cell (row X ω) i j = v} = 1 / 2) ∧
    (∀ S S' : Set (ℤ × ℕ → K), MeasurableSet S → MeasurableSet S' →
      Tendsto (fun d => P.real ({ω | move d (cells X ω) ∈ S} ∩ {ω | cells X ω ∈ S'})) cofinite
        (𝓝 (P.real {ω | cells X ω ∈ S} * P.real {ω | cells X ω ∈ S'}))) ∧
    ∀ (n : ℕ) (i : ℤ) (j : ℕ),
      (∀ x : ℤ → K, cell x i (j + 2 ^ n) = cell x i j + cell x (i + 2 ^ n) j) ∧
      P {ω | cell (row X ω) i j = 0 ∧ cell (row X ω) (i + 2 ^ n) j = 0 ∧
        cell (row X ω) i (j + 2 ^ n) = 0} = 1 / 4 ∧ (1 / 4 : ℝ≥0∞) ≠ 1 / 8 := by
  have hc := measurable_cells hX
  refine ⟨⟨fun d S hS => ?_, fun j => ⟨?_, fun i v => ?_⟩⟩, fun S S' hS hS' => ?_, fun n i j => ?_⟩
  · have h := (law_moved hX d).measure_preimage hS.nullMeasurableSet
    rwa [Measure.map_apply hc (measurable_move d hS), Measure.map_apply hc hS] at h
  · simpa only [cell_eq] using independent hX (row_independent j)
  · simpa only [cell_eq] using fair hX (poly_ne_zero i j) v
  · have h := two_places hX hS hS'
    simp only [measureReal_def] at h ⊢
    rw [Measure.map_apply hc hS, Measure.map_apply hc hS'] at h
    exact h.congr fun d => by rw [Measure.map_apply hc ((measurable_move d hS).inter hS')]; rfl
  have three (x : ℤ → K) : cell x i (j + 2 ^ n) = cell x i j + cell x (i + 2 ^ n) j := by
    rw [cell_eq, poly_three, map_add, ← cell_eq, ← cell_eq]
  refine ⟨three, ?_, ?_⟩
  · have inj : Function.Injective ![i, i + 2 ^ n] := by
      have : (0 : ℤ) < 2 ^ n := by positivity
      intro a b h
      fin_cases a <;> fin_cases b <;> simp at h ⊢
    have h := uniform hX ((row_independent j).comp _ inj) 0
    simp only [Fin.forall_fin_two, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← cell_eq, Pi.zero_apply, Fintype.card_fin] at h
    have e : {ω | cell (row X ω) i j = 0 ∧ cell (row X ω) (i + 2 ^ n) j = 0 ∧
        cell (row X ω) i (j + 2 ^ n) = 0} =
        {ω | cell (row X ω) i j = 0 ∧ cell (row X ω) (i + 2 ^ n) j = 0} := by
      ext ω
      simp only [mem_ofPred_eq, three]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [h.1, h.2, add_zero]⟩⟩
    rw [e, h, one_div, one_div, ← ENNReal.inv_pow]
    norm_num
  · rw [one_div, one_div, Ne, inv_inj]
    norm_num

end Arche.Lessons.Next.N14Ergodic.Triangle
