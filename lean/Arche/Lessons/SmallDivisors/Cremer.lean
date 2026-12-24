import Mathlib
import Arche.Lessons.SmallDivisors.Shared

open Set Metric Filter Topology Function Polynomial
noncomputable section
namespace Arche.Lessons.SmallDivisors.Cremer

/-- The places of the digits `1`. The index starts at `0` instead of `1`. -/
def n : ℕ → ℕ
  | 0 => 1
  | k + 1 => n k + 4 ^ 2 ^ n k

def α : ℝ := ∑' k, (1 / 2 : ℝ) ^ n k
def lam : ℂ := Complex.exp (2 * Real.pi * Complex.I * α)
def f (z : ℂ) : ℂ := lam * z + z ^ 2

lemma step (k : ℕ) : n k + 1 ≤ n (k + 1) := by
  have : 0 < 4 ^ 2 ^ n k := by positivity
  simp only [n]; omega

lemma mono : StrictMono n := strictMono_nat_of_lt_succ fun k => step k

lemma shift (k j : ℕ) : n k + j ≤ n (k + j) := by
  induction j with
  | zero => simp
  | succ j ih => have := step (k + j); rw [← add_assoc, ← add_assoc]; omega

/-- The part of the sum from the place `k` on. -/
def tail (k : ℕ) : ℝ := ∑' j, (1 / 2 : ℝ) ^ n (j + k)

lemma termBound (k j : ℕ) : (1 / 2 : ℝ) ^ n (j + k) ≤ (1 / 2) ^ n k * (1 / 2) ^ j := by
  rw [← pow_add, add_comm j k]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (shift k j)

lemma summ (k : ℕ) : Summable fun j => (1 / 2 : ℝ) ^ n (j + k) :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (termBound k)
    (summable_geometric_two.mul_left _)

lemma tailBound (k : ℕ) : tail k ≤ 2 * (1 / 2) ^ n k := by
  refine ((summ k).tsum_le_tsum (termBound k) (summable_geometric_two.mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_geometric_two, mul_comm]

lemma tailPos (k : ℕ) : 0 ≤ tail k := tsum_nonneg fun _ => by positivity

lemma split (k : ℕ) : α = ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ n j + tail k := by
  simpa [α, tail] using ((summ 0).sum_add_tsum_nat_add k).symm

/-- `2^M` times a digit at a place up to `M` is an integer. -/
lemma whole {M m : ℕ} (h : m ≤ M) : (2 : ℝ) ^ M * (1 / 2) ^ m = ((2 ^ (M - m) : ℤ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, one_div, inv_pow]
  push_cast
  field_simp

lemma head {M k : ℕ} (h : ∀ j < k, n j ≤ M) :
    ∃ a : ℤ, (2 : ℝ) ^ M * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ n j = a := by
  refine ⟨∑ j ∈ Finset.range k, 2 ^ (M - n j), ?_⟩
  rw [Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j hj => whole (h j (Finset.mem_range.mp hj))

/-- After the place `M` the digits of a rational number repeat with some period `p`. -/
lemma period (h : ¬ Irrational α) :
    ∃ M p : ℕ, 0 < p ∧ ∀ K ≥ M, ∃ a : ℤ, (2 : ℝ) ^ (K + p) * α - 2 ^ K * α = a := by
  obtain ⟨x, hx⟩ := not_not.mp h
  have : NeZero x.den := ⟨x.den_nz⟩
  have key {i j : ℕ} (lt : i < j) (e : ((2 : ZMod x.den) ^ i) = 2 ^ j) :
      ∃ M p : ℕ, 0 < p ∧ ∀ K ≥ M, ∃ a : ℤ, (2 : ℝ) ^ (K + p) * α - 2 ^ K * α = a := by
    refine ⟨i, j - i, by omega, fun K hK => ?_⟩
    have dv : (x.den : ℤ) ∣ 2 ^ j - 2 ^ i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [e, sub_self]
    obtain ⟨c, hc⟩ := dv
    refine ⟨2 ^ (K - i) * c * x.num, ?_⟩
    have hc' : (2 : ℝ) ^ j - 2 ^ i = x.den * c := by exact_mod_cast hc
    have a1 : (2 : ℝ) ^ (K + (j - i)) = 2 ^ (K - i) * 2 ^ j := by
      rw [← pow_add]; congr 1; omega
    have a2 : (2 : ℝ) ^ K = 2 ^ (K - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
    have den : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_nz
    have ex : α = x.num / x.den := by rw [← hx]; exact_mod_cast (Rat.num_div_den x).symm
    rw [a1, a2, ← sub_mul, ← mul_sub, hc', ex]
    push_cast
    field_simp
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (2 : ZMod x.den) ^ i
  rcases lt_or_gt_of_ne ne with h | h
  · exact key h e
  · exact key h e.symm

/-- The gaps between the digits `1` grow, so the digits are not periodic from some place on. -/
lemma irrational : Irrational α := by
  by_contra h
  obtain ⟨M, p, hp, H⟩ := period h
  let k := M + p + 1
  have big : M + p + 1 ≤ n k := by have := shift 0 k; simp only [zero_add] at this; omega
  have gap : n k + p + 2 ≤ n (k + 1) := by
    have a : n k < 2 ^ n k := Nat.lt_two_pow_self
    have b : 2 ^ n k < 4 ^ 2 ^ n k := Nat.lt_pow_self (by norm_num)
    simp only [n]; omega
  obtain ⟨a, ha⟩ := H (n k - 1) (by omega)
  -- the digit at the place `n k` is `1`
  obtain ⟨b, hb⟩ := head (M := n k - 1) (k := k) fun j hj => by have := mono hj; omega
  -- the digit at the place `n k + p` is `0`
  obtain ⟨c, hc⟩ := head (M := n k - 1 + p) (k := k + 1) fun j hj => by
    have := mono.monotone (Nat.lt_succ_iff.mp hj); omega
  have one : (2 : ℝ) ^ (n k - 1) * (1 / 2) ^ n k = 1 / 2 := by
    have : n k = n k - 1 + 1 := by omega
    conv_lhs => rw [this]
    rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have small : (2 : ℝ) ^ (n k - 1 + p) * tail (k + 1) ≤ 1 / 4 := by
    have t := mul_le_mul_of_nonneg_left (tailBound (k + 1))
      (by positivity : (0 : ℝ) ≤ 2 ^ (n k - 1 + p))
    have l : (1 / 2 : ℝ) ^ n (k + 1) ≤ (1 / 2) ^ (n k - 1 + p + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (n k - 1 + p) * (1 / 2) ^ (n k - 1 + p + 3) = 1 / 8 := by
      rw [pow_add _ _ 3, ← mul_assoc, ← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_left l (by positivity : (0 : ℝ) ≤ 2 ^ (n k - 1 + p))
    linarith
  have less : (2 : ℝ) ^ (n k - 1) * tail (k + 1) ≤ 2 ^ (n k - 1 + p) * tail (k + 1) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (tailPos _)
  have nn : (0 : ℝ) ≤ 2 ^ (n k - 1) * tail (k + 1) := mul_nonneg (by positivity) (tailPos _)
  have e1 : (2 : ℝ) ^ (n k - 1) * α = b + 1 / 2 + 2 ^ (n k - 1) * tail (k + 1) := by
    rw [split (k + 1), Finset.sum_range_succ, mul_add, mul_add, hb, one]
  have e2 : (2 : ℝ) ^ (n k - 1 + p) * α = c + 2 ^ (n k - 1 + p) * tail (k + 1) := by
    rw [split (k + 1), mul_add, hc]
  rw [e1, e2] at ha
  have u : ((c - b - a : ℤ) : ℝ) < 1 := by push_cast; linarith
  have l : (0 : ℝ) < ((c - b - a : ℤ) : ℝ) := by push_cast; linarith
  have : c - b - a < 1 := by exact_mod_cast u
  have : 0 < c - b - a := by exact_mod_cast l
  omega

lemma unit : ‖lam‖ = 1 := Shared.normRotation α

lemma power (q : ℕ) : lam ^ q = Complex.exp (2 * Real.pi * Complex.I * (q * α)) := by
  rw [lam, ← Complex.exp_natCast_mul]; congr 1; ring

lemma notRoot {q : ℕ} (hq : 0 < q) : lam ^ q ≠ 1 := by
  rw [power]
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have nz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have e : (q * α : ℂ) = m := mul_left_cancel₀ nz (by rw [hm]; ring)
  have e' : (q : ℝ) * α = m := by exact_mod_cast e
  refine irrational ⟨(m : ℚ) / q, ?_⟩
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp
  linarith

/-- `q α` is near an integer, so `λ^q` is near `1`. -/
lemma nearOne (k : ℕ) :
    ‖lam ^ 2 ^ n k - 1‖ ≤ 4 * Real.pi * (1 / 2) ^ 4 ^ 2 ^ n k := by
  obtain ⟨a, ha⟩ := head (M := n k) (k := k + 1) fun j hj =>
    mono.monotone (Nat.lt_succ_iff.mp hj)
  have e : (2 : ℝ) ^ n k * α = a + 2 ^ n k * tail (k + 1) := by
    rw [split (k + 1), mul_add, ha]
  have t : (2 : ℝ) ^ n k * tail (k + 1) ≤ 2 * (1 / 2) ^ 4 ^ 2 ^ n k := by
    refine (mul_le_mul_of_nonneg_left (tailBound (k + 1)) (by positivity)).trans (le_of_eq ?_)
    simp only [n]
    rw [pow_add, show (2 : ℝ) ^ n k * (2 * ((1 / 2) ^ n k * (1 / 2) ^ 4 ^ 2 ^ n k)) =
      (2 * (1 / 2)) ^ n k * (2 * (1 / 2) ^ 4 ^ 2 ^ n k) by rw [mul_pow]; ring]
    norm_num
  have nn : (0 : ℝ) ≤ 2 ^ n k * tail (k + 1) := mul_nonneg (by positivity) (tailPos _)
  have p : lam ^ 2 ^ n k =
      Complex.exp (Complex.I * ((2 * Real.pi * (2 ^ n k * tail (k + 1)) : ℝ) : ℂ)) := by
    have e' : ((2 : ℂ) ^ n k) * α = a + 2 ^ n k * tail (k + 1) := by exact_mod_cast e
    rw [power]
    push_cast
    rw [e', mul_add, Complex.exp_add,
      show 2 * Real.pi * Complex.I * (a : ℂ) = a * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]
    congr 1; ring
  rw [p]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [Real.pi_pos]

/-- The polynomial of the map `f`. -/
def P : ℂ[X] := X ^ 2 + C lam * X

lemma evalP : (fun z => P.eval z) = f := by ext z; simp [P, f]; ring

lemma degP : P.natDegree = 2 := by unfold P; compute_degree!
lemma monicP : P.Monic := by unfold P; monicity!

/-- The polynomial `f^q(z) - z`. -/
def D (q : ℕ) : ℂ[X] := P.comp^[q] X - X

lemma evalD (q : ℕ) (z : ℂ) : (D q).eval z = f^[q] z - z := by
  simp [D, iterate_comp_eval, evalP]

lemma monicIter (q : ℕ) : (P.comp^[q] X).Monic ∧ (P.comp^[q] X).natDegree = 2 ^ q := by
  have deg (q : ℕ) : (P.comp^[q] X).natDegree = 2 ^ q := by simp [natDegree_iterate_comp, degP]
  refine ⟨?_, deg q⟩
  induction q with
  | zero => exact monic_X
  | succ q ih =>
    rw [iterate_succ_apply']
    exact monicP.comp ih (by rw [deg]; positivity)

lemma monicD {q : ℕ} (hq : 0 < q) : (D q).Monic ∧ (D q).natDegree = 2 ^ q := by
  obtain ⟨m, d⟩ := monicIter q
  have lt : (X : ℂ[X]).natDegree < (P.comp^[q] X).natDegree := by
    rw [d, natDegree_X]; exact Nat.one_lt_two_pow hq.ne'
  exact ⟨m.sub_of_left (degree_lt_degree lt), by rw [D, natDegree_sub_eq_left_of_natDegree_lt lt, d]⟩

lemma slope (q : ℕ) : HasDerivAt f^[q] (lam ^ q) 0 ∧ f^[q] 0 = 0 := by
  have z : f 0 = 0 := by simp [f]
  have d : HasDerivAt f lam 0 := by
    have := ((hasDerivAt_id' (0 : ℂ)).const_mul lam).add ((hasDerivAt_id' (0 : ℂ)).pow 2)
    exact this.congr_deriv (by simp)
  exact ⟨HasDerivAt.iterate _ d z q, iterate_fixed z q⟩

/-- `f^q(z) - z` is `z` times a polynomial with the constant term `λ^q - 1`. -/
lemma factor (q : ℕ) : D q = (D q).divX * X ∧ (D q).divX.coeff 0 = lam ^ q - 1 := by
  obtain ⟨d, z⟩ := slope q
  constructor
  · have : (D q).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, evalD, z, sub_zero]
    conv_lhs => rw [← divX_mul_X_add (D q), this, C_0, add_zero]
  · rw [coeff_divX, zero_add]
    have a := (D q).hasDerivAt 0
    have b : HasDerivAt (fun z => (D q).eval z) (lam ^ q - 1) 0 := by
      simp only [evalD]
      exact d.sub (hasDerivAt_id' (0 : ℂ))
    rw [← a.unique b, ← coeff_zero_eq_eval_zero, coeff_derivative]
    simp

lemma powLe {b : ℝ} (hb : 0 ≤ b) (s : Multiset ℂ) :
    (∀ z ∈ s, b ≤ ‖z‖) → b ^ s.card ≤ (s.map fun z => ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro h
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (by positivity) (norm_nonneg a)

/-- One of the `2^q - 1` zeros of the second factor is small. -/
lemma smallRoot {q : ℕ} (hq : 0 < q) :
    ∃ z, z ≠ 0 ∧ f^[q] z = z ∧ ‖z‖ ^ (2 ^ q - 1) ≤ ‖lam ^ q - 1‖ := by
  obtain ⟨e, c⟩ := factor q
  obtain ⟨m, d⟩ := monicD hq
  have mQ : (D q).divX.Monic := by
    rw [e] at m
    exact Monic.of_mul_monic_right monic_X m
  have dQ : (D q).divX.natDegree = 2 ^ q - 1 := by rw [natDegree_divX_eq_natDegree_tsub_one, d]
  have sp := IsAlgClosed.splits (D q).divX
  have card : (D q).divX.roots.card = 2 ^ q - 1 := by rw [← sp.natDegree_eq_card_roots, dQ]
  have prod : ((D q).divX.roots.map fun z => ‖z‖).prod = ‖lam ^ q - 1‖ := by
    rw [← c, sp.coeff_zero_eq_prod_roots_of_monic mQ, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).symm
  have ex : ∃ z ∈ (D q).divX.roots, ‖z‖ ^ (2 ^ q - 1) ≤ ‖lam ^ q - 1‖ := by
    by_contra! no
    have ne : (D q).divX.roots ≠ 0 := by
      intro h; rw [h] at card
      have := Nat.one_lt_two_pow hq.ne'
      simp at card; omega
    obtain ⟨z, hz, le⟩ := (D q).divX.roots.toFinset.exists_min_image (fun z => ‖z‖)
      (Multiset.toFinset_nonempty.mpr ne)
    have hz' := Multiset.mem_toFinset.mp hz
    have := powLe (norm_nonneg z) (D q).divX.roots
      fun y hy => le y (Multiset.mem_toFinset.mpr hy)
    rw [card, prod] at this
    exact (no z hz').not_ge this
  obtain ⟨z, hz, le⟩ := ex
  have root : (D q).divX.eval z = 0 := (mem_roots'.mp hz).2
  refine ⟨z, ?_, ?_, le⟩
  · rintro rfl
    rw [← coeff_zero_eq_eval_zero, c] at root
    exact notRoot hq (sub_eq_zero.mp root)
  · rw [← sub_eq_zero, ← evalD, e, eval_mul, root, zero_mul]

/-- The logarithm of the bound tends to `-∞`. -/
lemma toZero {ε : ℝ} (hε : 0 < ε) : ∃ k, ∀ x : ℝ, 0 < x →
    x ^ (2 ^ 2 ^ n k - 1) ≤ 4 * Real.pi * (1 / 2) ^ 4 ^ 2 ^ n k → x < ε := by
  have t : Tendsto (fun m : ℕ => Real.log (4 * Real.pi) - m * Real.log 2) atTop atBot := by
    apply tendsto_const_nhds.add_atBot
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num)))
  obtain ⟨m₀, h₀⟩ := (t.eventually (eventually_lt_atBot (Real.log ε))).exists_forall_of_atTop
  refine ⟨m₀, fun x hx h => ?_⟩
  set q := 2 ^ n m₀ with hq
  have big : m₀ ≤ 2 ^ q - 1 := by
    have a : m₀ ≤ n m₀ := by have := shift 0 m₀; simp only [zero_add] at this; omega
    have b : n m₀ < q := Nat.lt_two_pow_self
    have c : q < 2 ^ q := Nat.lt_two_pow_self
    omega
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ q - 1 := ⟨_, rfl⟩
  have one : 1 ≤ m := by
    have : 1 < 2 ^ q := Nat.one_lt_two_pow (by positivity)
    omega
  have four : 4 ^ q = (m + 1) ^ 2 := by
    rw [hm, Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← hm, four] at h
  have L := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div,
    Real.log_inv] at L
  push_cast at L
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lp : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast one
  have key : (m : ℝ) * Real.log x ≤ m * (Real.log (4 * Real.pi) - m * Real.log 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr m1) lp]
  exact (Real.log_lt_log_iff hx hε).mp
    ((le_of_mul_le_mul_left key (by linarith)).trans_lt (h₀ m (by omega)))

/-- There are periodic points of `f` as near to `0` as one likes. -/
theorem periodic {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℂ) (q : ℕ), 0 < q ∧ z ≠ 0 ∧ ‖z‖ < ε ∧ f^[q] z = z := by
  obtain ⟨k, hk⟩ := toZero hε
  obtain ⟨z, nz, e, b⟩ := smallRoot (q := 2 ^ n k) (by positivity)
  exact ⟨z, _, by positivity, nz, hk _ (norm_pos_iff.mpr nz) (b.trans (nearOne k)), e⟩

/-- ana.conformal.false-siegel.witness. The number `α` is irrational, `f z = λ z + z²` satisfies
the conditions of the claim, and no function `h` as in the claim exists. -/
theorem cremer : Irrational α ∧ AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧
    deriv f 0 = Complex.exp (2 * Real.pi * Complex.I * α) ∧
    ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, f (h z) = h (Complex.exp (2 * Real.pi * Complex.I * α) * z) := by
  refine ⟨irrational, by unfold f; fun_prop, by simp [f], ((slope 1).1.deriv.trans (pow_one _)), ?_⟩
  rintro ⟨h, an, h0, d, eq⟩
  obtain ⟨r, hr, inj, -⟩ := Shared.injectiveNear an (by rw [d]; exact one_ne_zero)
  obtain ⟨s, hs, H⟩ := Metric.eventually_nhds_iff_ball.mp eq
  have hm : 0 < min r s := lt_min hr hs
  have op : h '' ball 0 (min r s) ∈ 𝓝 (0 : ℂ) := by
    have := an.hasStrictDerivAt.map_nhds_eq (by rw [d]; exact one_ne_zero)
    rw [h0] at this
    rw [← this]
    exact image_mem_map (ball_mem_nhds _ hm)
  obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp op
  obtain ⟨z, q, hq, nz, small, per⟩ := periodic hε
  obtain ⟨u, hu, rfl⟩ := sub (show z ∈ ball 0 ε by simpa using small)
  have u0 : u ≠ 0 := fun e => nz (by rw [e, h0])
  obtain ⟨mem, it⟩ := Shared.iterate (l := lam) unit
    (fun z hz => H z (ball_subset_ball (min_le_right _ _) hz)) q hu
  have le := ball_subset_ball (x := (0 : ℂ)) (min_le_left r s)
  have same : lam ^ q * u = u := inj (le mem) (le hu) (it.symm.trans per)
  exact notRoot hq (mul_right_cancel₀ u0 (same.trans (one_mul u).symm))

/-- The refuted claim, for all irrational numbers and all functions, is false. -/
theorem refuted : ¬ ∀ a : ℝ, Irrational a → ∀ g : ℂ → ℂ, AnalyticAt ℂ g 0 → g 0 = 0 →
    deriv g 0 = Complex.exp (2 * Real.pi * Complex.I * a) →
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ deriv h 0 = 1 ∧
      ∀ᶠ z in 𝓝 0, g (h z) = h (Complex.exp (2 * Real.pi * Complex.I * a) * z) := fun H =>
  cremer.2.2.2.2 (H α cremer.1 f cremer.2.1 cremer.2.2.1 cremer.2.2.2.1)

end Arche.Lessons.SmallDivisors.Cremer
