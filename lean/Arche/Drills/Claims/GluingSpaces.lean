import Mathlib

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/gluing-spaces.yaml` assert. -/

namespace Arche.Drills.Claims.GluingSpaces

open Filter Topology Set

/-! ### When are two polynomials near to each other? -/

section Polynomials

open Polynomial

/-- The topology of values on the set of all real polynomials: the coarsest one for which each
instrument `p ↦ p(a)` is continuous. -/
@[instance_reducible] def byValues : TopologicalSpace ℝ[X] :=
  .induced (fun p (a : ℝ) => p.eval a) inferInstance

/-- The topology of coefficients: the coarsest one for which each instrument that shows the coefficient
of `x ^ n` is continuous. -/
@[instance_reducible] def byCoefficients : TopologicalSpace ℝ[X] :=
  .induced (fun p (n : ℕ) => p.coeff n) inferInstance

/-- For a topology given by instruments, finitely many of them decide that a point lies in an open set
that holds it. -/
theorem finitely_many_decide {P I : Type*} (f : P → I → ℝ) {U : Set P}
    (hU : IsOpen[.induced f inferInstance] U) {p : P} (hp : p ∈ U) :
    ∃ A : Finset I, ∀ q, (∀ a ∈ A, f q a = f p a) → q ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨A, u, hu, h⟩ := isOpen_pi_iff.1 hV (f p) hp
  refine ⟨A, fun q hq => h fun a ha => ?_⟩
  rw [hq a ha]
  exact (hu a ha).2

/-- Assignment `polynomials`, the note: if `p` lies in an open set of the first kind, then its values at
finitely many numbers already guarantee this. -/
theorem values_decide {U : Set ℝ[X]} (hU : IsOpen[byValues] U) {p : ℝ[X]} (hp : p ∈ U) :
    ∃ A : Finset ℝ, ∀ q : ℝ[X], (∀ a ∈ A, q.eval a = p.eval a) → q ∈ U :=
  finitely_many_decide _ hU hp

/-- The same for the coefficients. -/
theorem coefficients_decide {U : Set ℝ[X]} (hU : IsOpen[byCoefficients] U) {p : ℝ[X]}
    (hp : p ∈ U) : ∃ A : Finset ℕ, ∀ q : ℝ[X], (∀ n ∈ A, q.coeff n = p.coeff n) → q ∈ U :=
  finitely_many_decide _ hU hp

/-- Assignment `polynomials`, the answer to the question in the note: any values at finitely many places
other than `0` and any finitely many coefficients can be prescribed at once. -/
theorem prescribe (A : Finset ℝ) (hA : (0 : ℝ) ∉ A) (v : ℝ → ℝ) (N : Finset ℕ) (c : ℕ → ℝ) :
    ∃ p : ℝ[X], (∀ a ∈ A, p.eval a = v a) ∧ ∀ n ∈ N, p.coeff n = c n := by
  classical
  let d := N.sup id + 1
  let b : ℝ[X] := ∑ n ∈ Finset.range d, monomial n (c n)
  let q := Lagrange.interpolate A id fun a => (v a - b.eval a) / a ^ d
  refine ⟨b + q * X ^ d, fun a ha => ?_, fun n hn => ?_⟩
  · have a0 : a ≠ 0 := fun e => hA (e ▸ ha)
    have e : q.eval a = (v a - b.eval a) / a ^ d :=
      Lagrange.eval_interpolate_at_node (v := id) _ (Function.injective_id.injOn) ha
    rw [eval_add, eval_mul, eval_pow, eval_X, e, div_mul_cancel₀ _ (pow_ne_zero _ a0)]
    ring
  · have h : n < d := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
    rw [coeff_add, coeff_mul_X_pow', ite_eq_right (by omega), add_zero, finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq (Finset.range d) n c, ite_eq_left (Finset.mem_range.2 h)]

/-- Assignment `polynomials`, part 1: neither of the two topologies is finer than the other. (In Mathlib
`t ≤ s` says that `t` is finer than `s`.) -/
theorem neither_finer : ¬ byValues ≤ byCoefficients ∧ ¬ byCoefficients ≤ byValues := by
  constructor
  · intro h
    have o : IsOpen[byCoefficients] {p : ℝ[X] | p.coeff 1 < 1} :=
      isOpen_induced_iff.2 ⟨{f | f 1 < 1}, isOpen_lt (continuous_apply 1) continuous_const, rfl⟩
    obtain ⟨A, hA⟩ := values_decide (h _ o) (p := 0) (by simp)
    obtain ⟨p, hp, hc⟩ := prescribe (A.erase 0) (by simp) 0 {0, 1} fun n => n
    have := hA p fun a ha => by
      by_cases a0 : a = 0
      · rw [a0, ← coeff_zero_eq_eval_zero, hc 0 (by simp)]; simp
      · simpa using hp a (Finset.mem_erase.2 ⟨a0, ha⟩)
    rw [mem_ofPred_eq, hc 1 (by simp)] at this
    simp at this
  · intro h
    have o : IsOpen[byValues] {p : ℝ[X] | p.eval 1 < 1} :=
      isOpen_induced_iff.2 ⟨{f | f 1 < 1}, isOpen_lt (continuous_apply 1) continuous_const, rfl⟩
    obtain ⟨N, hN⟩ := coefficients_decide (h _ o) (p := 0) (by simp)
    obtain ⟨p, hp, hc⟩ := prescribe {1} (by simp) 1 N 0
    have := hN p fun n hn => by simpa using hc n hn
    rw [mem_ofPred_eq, hp 1 (by simp)] at this
    simp at this

/-- The degree as a map to the real numbers, with the value `-1` for the polynomial `0`. -/
noncomputable def deg (p : ℝ[X]) : ℝ := if p = 0 then -1 else p.natDegree

/-- The polynomials `1 + x / n`, for `n = 1, 2, 3, …`. -/
noncomputable def nearOne (n : ℕ) : ℝ[X] := 1 + C (1 / ((n : ℝ) + 1)) * X

theorem nearOne_values : Tendsto nearOne atTop (@nhds _ byValues 1) := by
  rw [byValues, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro a
  simpa [nearOne] using
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const a).const_add 1

theorem nearOne_coefficients : Tendsto nearOne atTop (@nhds _ byCoefficients 1) := by
  rw [byCoefficients, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro k
  simpa [nearOne, coeff_C_mul] using
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      ((X : ℝ[X]).coeff k)).const_add ((1 : ℝ[X]).coeff k)

theorem deg_nearOne (n : ℕ) : deg (nearOne n) = 1 := by
  have h : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
  have d : (nearOne n).natDegree = 1 := by
    rw [nearOne, add_comm, ← C_1]; exact natDegree_linear h
  rw [deg, ite_eq_right (fun e => by simp [e] at d), d, Nat.cast_one]

theorem deg_one : deg 1 = 0 := by simp [deg]

/-- Assignment `polynomials`, part 3: the degree is continuous neither for the topology of values nor for
that of coefficients. For both, `1 + x / n` tends to `1`, but the degrees are `1` and not `0`. -/
theorem deg_not_continuous :
    ¬ Continuous[byValues, inferInstance] deg ∧ ¬ Continuous[byCoefficients, inferInstance] deg := by
  have key (t : TopologicalSpace ℝ[X]) (h : Tendsto nearOne atTop (@nhds _ t 1)) :
      ¬ Continuous[t, inferInstance] deg := fun c => by
    have l := (c.tendsto 1).comp h
    rw [deg_one, show deg ∘ nearOne = fun _ => 1 from funext deg_nearOne] at l
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds l)
  exact ⟨key _ nearOne_values, key _ nearOne_coefficients⟩

end Polynomials

/-! ### An arm with two joints

The table is `ℂ`, and the first part turns around `0`. A position is a pair of directions, one for each
part; a direction is a point of the unit circle. -/

section Arm

/-- The place of the hand of the arm with parts of the lengths `a` and `b` in a position. -/
noncomputable def hand (a b : ℝ) (s : Circle × Circle) : ℂ := a * s.1 + b * s.2

/-- The cosine of the angle at the fixed point in the triangle with sides `a`, `b` and `r`. -/
noncomputable def cosine (a b r : ℝ) : ℝ := (r ^ 2 + a ^ 2 - b ^ 2) / (2 * a * r)

variable {a b : ℝ}

theorem circle_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe u
  rw [Complex.normSq_apply] at this
  linarith

/-- The positions with the hand at `p`, seen from the direction of `p`: the first part has a direction
with the given cosine, and each such direction belongs to exactly one position. -/
theorem positions (ha : 0 < a) (hb : 0 < b) {p : ℂ} (hp : p ≠ 0) :
    ({s | hand a b s = p}).ncard =
      ({q : ℂ | q.re = cosine a b ‖p‖ ∧ q.re ^ 2 + q.im ^ 2 = 1}).ncard := by
  have hr : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hrc : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  let e : ℂ := p / ‖p‖
  have he : ‖e‖ = 1 := by simp [e, hr.ne']
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have pe : p = ‖p‖ * e := by simp only [e]; field_simp
  -- the length of what is left for the second part
  have L (q : ℂ) (hq : q.re ^ 2 + q.im ^ 2 = 1) :
      ‖p - a * (e * q)‖ ^ 2 = ‖p‖ ^ 2 + a ^ 2 - 2 * a * ‖p‖ * q.re := by
    have : p - a * (e * q) = e * (‖p‖ - a * q) := by
      conv_lhs => rw [pe]
      ring
    rw [this, norm_mul, he, one_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    linear_combination a ^ 2 * hq
  symm
  apply Set.ncard_congr'
  refine (Equiv.ofBijective (fun s : {s | hand a b s = p} =>
    (⟨(s.1.1 : ℂ) / e, ?_⟩ : {q : ℂ | q.re = cosine a b ‖p‖ ∧ q.re ^ 2 + q.im ^ 2 = 1})) ?_).symm
  · obtain ⟨⟨u, w⟩, h⟩ := s
    have h : (a * u + b * w : ℂ) = p := h
    have n : ((u : ℂ) / e).re ^ 2 + ((u : ℂ) / e).im ^ 2 = 1 := by
      have : Complex.normSq ((u : ℂ) / e) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_div, he, Circle.norm_coe]; norm_num
      rw [Complex.normSq_apply] at this
      linarith
    refine ⟨?_, n⟩
    have l := L _ n
    rw [mul_div_cancel₀ _ he0, show p - a * u = b * w by rw [← h]; ring, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hb.le] at l
    rw [cosine, eq_div_iff (by positivity)]
    linarith
  · constructor
    · rintro ⟨⟨u, w⟩, h⟩ ⟨⟨u', w'⟩, h'⟩ k
      have h : (a * u + b * w : ℂ) = p := h
      have h' : (a * u' + b * w' : ℂ) = p := h'
      have k : (u : ℂ) / e = u' / e := congrArg Subtype.val k
      have uu : (u : ℂ) = u' := by rwa [div_left_inj₀ he0] at k
      have ww : (w : ℂ) = w' := by
        apply mul_left_cancel₀ hbc
        rw [← uu] at h'
        linear_combination h - h'
      have uu := Circle.ext uu
      have ww := Circle.ext ww
      subst uu ww
      rfl
    · rintro ⟨q, hq, n⟩
      have qn : ‖q‖ = 1 := by
        have : ‖q‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith
        nlinarith [norm_nonneg q]
      have l := L q n
      have c : 2 * a * ‖p‖ * q.re = ‖p‖ ^ 2 + a ^ 2 - b ^ 2 := by
        rw [hq, cosine, mul_div_cancel₀ _ (by positivity)]
      have wn : ‖p - a * (e * q)‖ = b := by
        have : ‖p - a * (e * q)‖ ^ 2 = b ^ 2 := by rw [l, c]; ring
        exact (pow_left_inj₀ (norm_nonneg _) hb.le two_ne_zero).1 this
      refine ⟨⟨(⟨e * q, mem_sphere_zero_iff_norm.2 (by rw [norm_mul, he, qn, one_mul])⟩,
        ⟨(p - a * (e * q)) / b, mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, wn, Complex.norm_real, Real.norm_of_nonneg hb.le, div_self hb.ne'])⟩), ?_⟩, ?_⟩
      · change (a * (e * q) + b * ((p - a * (e * q)) / b) : ℂ) = p
        rw [mul_div_cancel₀ _ hbc]; ring
      · apply Subtype.ext
        change e * q / e = q
        rw [mul_div_cancel_left₀ _ he0]

/-- The points of the unit circle with first coordinate `x`. -/
theorem level_eq {x : ℝ} (hx : x ^ 2 ≤ 1) :
    {q : ℂ | q.re = x ∧ q.re ^ 2 + q.im ^ 2 = 1} = {⟨x, √(1 - x ^ 2)⟩, ⟨x, -√(1 - x ^ 2)⟩} := by
  have s := Real.sq_sqrt (sub_nonneg.2 hx)
  ext q
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Complex.ext_iff]
  constructor
  · rintro ⟨rfl, h⟩
    have : q.im ^ 2 = √(1 - q.re ^ 2) ^ 2 := by rw [s]; linarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 this).imp (⟨rfl, ·⟩) (⟨rfl, ·⟩)
  · rintro (⟨h, k⟩ | ⟨h, k⟩) <;> refine ⟨h, ?_⟩ <;> rw [h, k] <;> linarith

theorem one_sub_cosine_sq (ha : 0 < a) {r : ℝ} (hr : 0 < r) : 1 - cosine a b r ^ 2 =
    (b - (r - a)) * (b + (r - a)) * ((r + a - b) * (r + a + b)) / (2 * a * r) ^ 2 := by
  rw [cosine]; field_simp; ring

/-- Assignment `arm`, part 1: strictly inside the ring, two positions belong to each place. -/
theorem two_positions (hb : 0 < b) (hab : b < a) {p : ℂ} (h1 : a - b < ‖p‖) (h2 : ‖p‖ < a + b) :
    ({s | hand a b s = p}).ncard = 2 := by
  have hr : 0 < ‖p‖ := by linarith
  have ha := hb.trans hab
  have c : 0 < 1 - cosine a b ‖p‖ ^ 2 := by
    rw [one_sub_cosine_sq ha hr]
    have : 0 < b - (‖p‖ - a) := by linarith
    have : 0 < b + (‖p‖ - a) := by linarith
    have : 0 < ‖p‖ + a - b := by linarith
    positivity
  rw [positions ha hb (norm_pos_iff.1 hr), level_eq (by linarith), Set.ncard_pair]
  intro h
  have := congrArg Complex.im h
  have := Real.sqrt_pos.2 c
  simp only at *
  linarith

/-- Assignment `arm`, part 1: on each of the two circles that bound the ring, one position belongs to
each place. -/
theorem one_position (hb : 0 < b) (hab : b < a) {p : ℂ} (h : ‖p‖ = a - b ∨ ‖p‖ = a + b) :
    ({s | hand a b s = p}).ncard = 1 := by
  have ha := hb.trans hab
  have hr : 0 < ‖p‖ := by rcases h with h | h <;> linarith
  have c : 1 - cosine a b ‖p‖ ^ 2 = 0 := by
    rw [one_sub_cosine_sq ha hr]
    rcases h with h | h <;> rw [h] <;> simp
  rw [positions ha hb (norm_pos_iff.1 hr), level_eq (by linarith), c]
  simp

/-- Assignment `arm`, part 1: the hand reaches exactly the places of the ring
`a - b ≤ |p| ≤ a + b`. -/
theorem range_hand (hb : 0 < b) (hab : b < a) :
    range (hand a b) = {p | a - b ≤ ‖p‖ ∧ ‖p‖ ≤ a + b} := by
  have ha := hb.trans hab
  ext p
  constructor
  · rintro ⟨⟨u, w⟩, rfl⟩
    have e1 : ‖(a * u : ℂ)‖ = a := by simp [abs_of_pos ha]
    have e2 : ‖(b * w : ℂ)‖ = b := by simp [abs_of_pos hb]
    have l := norm_sub_le_norm_add (a * u : ℂ) (b * w)
    have m := norm_add_le (a * u : ℂ) (b * w)
    rw [e1, e2] at l m
    exact ⟨l, m⟩
  · rintro ⟨h1, h2⟩
    have : ({s | hand a b s = p}).ncard ≠ 0 := by
      rcases h1.eq_or_lt with h | h
      · rw [one_position hb hab (.inl h.symm)]; exact one_ne_zero
      rcases h2.eq_or_lt with k | k
      · rw [one_position hb hab (.inr k)]; exact one_ne_zero
      · rw [two_positions hb hab h k]; exact two_ne_zero
    exact Set.nonempty_of_ncard_ne_zero this

/-- Assignment `arm`, the note: the hand is on the outer circle exactly if the arm is straight, and on
the inner one exactly if it is folded. -/
theorem border_positions (hb : 0 < b) (hab : b < a) (u w : Circle) :
    (‖hand a b (u, w)‖ = a + b ↔ (w : ℂ) = u) ∧ (‖hand a b (u, w)‖ = a - b ↔ (w : ℂ) = -u) := by
  have ha := hb.trans hab
  have hu := circle_sq u
  have hw := circle_sq w
  have n : ‖hand a b (u, w)‖ ^ 2 =
      a ^ 2 + b ^ 2 + 2 * a * b * ((u : ℂ).re * (w : ℂ).re + (u : ℂ).im * (w : ℂ).im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hand]
    simp
    linear_combination a ^ 2 * hu + b ^ 2 * hw
  have ab : 0 < 2 * a * b := by positivity
  rw [← pow_left_inj₀ (norm_nonneg _) (by linarith : 0 ≤ a + b) two_ne_zero,
    ← pow_left_inj₀ (norm_nonneg _) (by linarith : 0 ≤ a - b) two_ne_zero, n,
    Complex.ext_iff, Complex.ext_iff, Complex.neg_re, Complex.neg_im]
  constructor
  · constructor
    · intro h
      have k : (u : ℂ).re * (w : ℂ).re + (u : ℂ).im * (w : ℂ).im = 1 :=
        mul_left_cancel₀ ab.ne' (by linarith)
      constructor <;>
        nlinarith [sq_nonneg ((w : ℂ).re - (u : ℂ).re), sq_nonneg ((w : ℂ).im - (u : ℂ).im)]
    · rintro ⟨h, k⟩
      rw [h, k]; linear_combination 2 * a * b * hu
  · constructor
    · intro h
      have k : (u : ℂ).re * (w : ℂ).re + (u : ℂ).im * (w : ℂ).im = -1 :=
        mul_left_cancel₀ ab.ne' (by linarith)
      constructor <;>
        nlinarith [sq_nonneg ((w : ℂ).re + (u : ℂ).re), sq_nonneg ((w : ℂ).im + (u : ℂ).im)]
    · rintro ⟨h, k⟩
      rw [h, k]; linear_combination -2 * a * b * hu

end Arm

/-! ### The space of all chords -/

section Chords

/-- The notes: real pitches, where twelve half steps count as nothing. -/
abbrev Note := AddCircle (12 : ℝ)

/-- The chord that belongs to a point of the plane: two notes without an order. -/
def chord (p : ℝ × ℝ) : Sym2 Note := s((p.1 : Note), (p.2 : Note))

/-- The triangle that is left of the square after folding it. -/
def triangle : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 12}

/-- Assignment `chords`, the note: the exchange of the two notes folds the square along its diagonal.
Each unordered pair of numbers in `[0, 12]` has exactly one representative with `x ≤ y`. -/
theorem fold_square (z : Sym2 (Icc (0 : ℝ) 12)) :
    ∃! p : Icc (0 : ℝ) 12 × Icc (0 : ℝ) 12, p.1 ≤ p.2 ∧ s(p.1, p.2) = z := by
  induction z using Sym2.ind with
  | _ x y =>
    wlog h : x ≤ y generalizing x y
    · rw [Sym2.eq_swap]; exact this y x (le_of_not_ge h)
    refine ⟨(x, y), ⟨h, rfl⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨h', e⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have := le_antisymm h h'
      simp_all

/-- Two numbers of `[0, 12]` are the same note only if they are equal or the two ends. -/
theorem note_eq {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 12) (hy : y ∈ Icc (0 : ℝ) 12) :
    (x : Note) = y ↔ x = y ∨ (x = 0 ∧ y = 12) ∨ (x = 12 ∧ y = 0) := by
  have per : ((12 : ℝ) : Note) = 0 := AddCircle.coe_period 12
  constructor
  · intro h
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    rw [zsmul_eq_mul] at hn
    have h1 : (n : ℝ) < 2 := by linarith [hx.2, hy.1]
    have h2 : (-2 : ℝ) < n := by linarith [hx.1, hy.2]
    have h1 : n < 2 := by exact_mod_cast h1
    have h2 : -2 < n := by exact_mod_cast h2
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · right; left; push_cast at hn; constructor <;> linarith [hx.1, hy.2]
    · left; push_cast at hn; linarith
    · right; right; push_cast at hn; constructor <;> linarith [hx.2, hy.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [per]; rfl
    · rw [per]; rfl

/-- Assignment `chords`, part 1 and the note: each chord has a point in the triangle. -/
theorem triangle_covers (z : Sym2 Note) : ∃ p ∈ triangle, chord p = z := by
  have : Fact ((0 : ℝ) < 12) := ⟨by norm_num⟩
  induction z using Sym2.ind with
  | _ u v =>
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico u
    obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico v
    rcases le_total x y with h | h
    · exact ⟨(x, y), ⟨hx.1, h, hy.2.le⟩, rfl⟩
    · exact ⟨(y, x), ⟨hy.1, h, hx.2.le⟩, Sym2.eq_swap⟩

/-- Assignment `chords`, part 1 and the note: two sides of the triangle still have to be glued, and
nothing else. The point `(0, t)` of one side goes to the point `(t, 12)` of the other; hence the three
corners become one point. -/
theorem triangle_gluing {p q : ℝ × ℝ} (hp : p ∈ triangle) (hq : q ∈ triangle) :
    chord p = chord q ↔ p = q ∨ (∃ t, p = (0, t) ∧ q = (t, 12)) ∨ (∃ t, q = (0, t) ∧ p = (t, 12)) ∨
      (p = (0, 0) ∧ q = (12, 12)) ∨ (p = (12, 12) ∧ q = (0, 0)) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨k1, k2, k3⟩ := hq
  simp only at h1 h2 h3 k1 k2 k3
  have X : x ∈ Icc (0 : ℝ) 12 := ⟨h1, h2.trans h3⟩
  have Y : y ∈ Icc (0 : ℝ) 12 := ⟨h1.trans h2, h3⟩
  have X' : x' ∈ Icc (0 : ℝ) 12 := ⟨k1, k2.trans k3⟩
  have Y' : y' ∈ Icc (0 : ℝ) 12 := ⟨k1.trans k2, k3⟩
  simp only [chord, Sym2.eq_iff, note_eq X X', note_eq Y Y', note_eq X Y', note_eq Y X',
    Prod.mk.injEq]
  constructor
  · rintro (⟨a | ⟨a, a'⟩ | ⟨a, a'⟩, b | ⟨b, b'⟩ | ⟨b, b'⟩⟩ |
      ⟨a | ⟨a, a'⟩ | ⟨a, a'⟩, b | ⟨b, b'⟩ | ⟨b, b'⟩⟩) <;> grind
  · rintro (⟨rfl, rfl⟩ | ⟨t, ⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨t, ⟨rfl, rfl⟩, rfl, rfl⟩ |
      ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩) <;> simp

/-- Assignment `chords`, part 3, the line of pitches: two voices that exchange their notes sound the same
note at some time. -/
theorem exchange_on_line {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h0 : f 1 = g 0) (h1 : g 1 = f 0) : ∃ t ∈ Icc (0 : ℝ) 1, f t = g t := by
  have hd : ContinuousOn (fun t => f t - g t) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact hf.sub hg
  have z : (0 : ℝ) ∈ uIcc (f 0 - g 0) (f 1 - g 1) := by
    rw [h0, h1, mem_uIcc]
    rcases le_total (f 0) (g 0) with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨t, ht, e⟩ := intermediate_value_uIcc hd z
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨t, ht, sub_eq_zero.1 e⟩

/-- Assignment `chords`, part 3, the circle: two voices can exchange their notes without ever sounding
the same note. They start at the distance of six half steps, and both go up by six. -/
theorem exchange_on_circle : ∃ f g : ℝ → Note, Continuous f ∧ Continuous g ∧
    f 1 = g 0 ∧ g 1 = f 0 ∧ ∀ t, f t ≠ g t := by
  refine ⟨fun t => ((6 * t : ℝ) : Note), fun t => ((6 * t + 6 : ℝ) : Note),
    (AddCircle.continuous_mk' 12).comp (by fun_prop),
    (AddCircle.continuous_mk' 12).comp (by fun_prop), by norm_num, ?_, fun t h => ?_⟩
  · have : ((12 : ℝ) : Note) = 0 := AddCircle.coe_period 12
    norm_num [this]
  · have h : ((6 * t : ℝ) : Note) = ((6 * t + 6 : ℝ) : Note) := h
    rw [AddCircle.coe_add, left_eq_add] at h
    have := (note_eq (x := 6) (y := 0) (by norm_num) (by norm_num)).1 (by simpa using h)
    norm_num at this

end Chords

end Arche.Drills.Claims.GluingSpaces
