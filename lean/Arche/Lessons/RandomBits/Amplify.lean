import Arche.Lessons.RandomBits.PolyTime
import Arche.Lessons.FiniteChance.Hoeffding

/-!
# Repeating makes errors rare

The majority of `t` independent runs is wrong with probability at most `e ^ (-t / 18)`, by the
inequality of Hoeffding. One word of `18 p m` random bits is cut into `18 p` pieces, and a machine
tests them all in polynomial time.
-/

namespace Arche.Lessons.RandomBits.Amplify

open Shared PolyTime Finset Arche.Lessons.LowerBounds.Shannon Arche.Lessons.FiniteChance

section runs
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {t : ℕ}

/-- Expectations of products for independent uniform choices. -/
lemma avg_prod (g : Fin t → Ω → ℝ) :
    Hoeffding.avg (Space.uniform (Fin t → Ω)) (fun w => ∏ i, g i (w i)) =
      ∏ i, (∑ a, g i a) / Fintype.card Ω := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin t => (univ : Finset Ω)) g
  rw [Fintype.piFinset_univ] at h
  rw [Finset.prod_div_distrib, h]
  simp [Hoeffding.avg, Space.uniform, ← Finset.mul_sum, div_eq_inv_mul]

lemma avg_one (g : Ω → ℝ) (i : Fin t) :
    Hoeffding.avg (Space.uniform (Fin t → Ω)) (fun w => g (w i)) =
      (∑ a, g a) / Fintype.card Ω := by
  classical
  have p : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := avg_prod (Ω := Ω) fun j a => if j = i then g a else 1
  have e₁ : ∀ w : Fin t → Ω, (∏ j, if j = i then g (w j) else 1) = g (w i) := by
    intro w; rw [Finset.prod_ite_eq' univ i fun j => g (w j)]; simp
  have e₂ : (∏ j, (∑ a, if j = i then g a else 1) / (Fintype.card Ω : ℝ)) =
      ∏ j, if j = i then (∑ a, g a) / (Fintype.card Ω : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    split
    · rfl
    · simp [p]
  simp only [e₁] at h
  rw [h, e₂, Finset.prod_ite_eq' univ i fun _ => (∑ a, g a) / (Fintype.card Ω : ℝ)]
  simp

open Classical in
/-- `logic.complexity.bpp-amplify.proof`, step 1, without the words: if `A` has probability at most
`1/3`, then in `t` independent uniform choices `A` occurs at least `t/2` times with probability at
most `e ^ (-t / 18)`. -/
theorem half (A : Ω → Prop) (hA : chance A ≤ 1 / 3) (ht : 1 ≤ t) :
    (chance fun w : Fin t → Ω => t ≤ 2 * (univ.filter fun i => A (w i)).card) ≤
      Real.exp (-t / 18) := by
  -- `X i = 1` if the run `i` is wrong
  let X : Fin t → (Fin t → Ω) → ℝ := fun i w => if A (w i) then 1 else 0
  let P := Space.uniform (Fin t → Ω)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have ind : Hoeffding.Independent P X := by
    intro f
    refine (avg_prod fun i a => f i (if A a then 1 else 0)).trans ?_
    exact Finset.prod_congr rfl fun i _ =>
      (avg_one (fun a => f i (if A a then 1 else 0)) i).symm
  -- the expectation of the sum
  have mean : Hoeffding.avg P (fun w => ∑ i, X i w) ≤ t / 3 := by
    have e : Hoeffding.avg P (fun w => ∑ i, X i w) = ∑ i, Hoeffding.avg P (X i) := by
      simp only [Hoeffding.avg, Finset.mul_sum]
      exact Finset.sum_comm
    have each : ∀ i, Hoeffding.avg P (X i) = chance A := by
      intro i
      refine (avg_one (fun a => if A a then (1 : ℝ) else 0) i).trans ?_
      rw [chance_eq, Finset.sum_boole]
    rw [e, Finset.sum_congr rfl fun i _ => each i]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have H := Hoeffding.independentSum P X ind (fun _ => 0) (fun _ => 1)
    (fun i w => by dsimp only [X]; split <;> simp) t (by simp) ht' (t / 6) (by positivity)
  have e : -2 * ((t : ℝ) / 6) ^ 2 / t = -t / 18 := by field_simp; norm_num
  rw [e] at H
  refine le_trans ?_ H
  -- a wrong majority is a deviation of at least `t/6`
  have sub : ∀ w : Fin t → Ω, t ≤ 2 * (univ.filter fun i => A (w i)).card →
      (t : ℝ) / 6 ≤ (∑ i, X i w) - Hoeffding.avg P (fun y => ∑ i, X i y) := by
    intro w hw
    have s : ∑ i, X i w = ((univ.filter fun i => A (w i)).card : ℝ) := Finset.sum_boole _ _
    have hw' : (t : ℝ) ≤ 2 * (univ.filter fun i => A (w i)).card := by exact_mod_cast hw
    rw [s]; linarith
  refine (chance_mono sub).trans (le_of_eq ?_)
  rw [chance_eq]
  simp only [Hoeffding.mass, P, Space.uniform, sum_const, nsmul_eq_mul]
  rw [div_eq_mul_inv]

end runs

open Classical in
/-- More than half of the runs with the random bits `w 0, …, w (t - 1)` accept. -/
def Majority (R : Set Word) (x : Word) {t : ℕ} (w : Fin t → Word) : Prop :=
  t < 2 * (univ.filter fun i => pair x (w i) ∈ R).card

/-- If the majority is wrong, then at least half of the runs are wrong. -/
lemma wrong_half {L R : Set Word} {x : Word} {t : ℕ} {w : Fin t → Word}
    [DecidablePred fun i => Wrong L R x (w i)]
    (h : ¬ (Majority R x w ↔ x ∈ L)) : t ≤ 2 * (univ.filter fun i => Wrong L R x (w i)).card := by
  classical
  have total := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
    fun i => pair x (w i) ∈ R
  rw [Finset.card_univ, Fintype.card_fin] at total
  by_cases hx : x ∈ L
  · have e : (univ.filter fun i => Wrong L R x (w i)) =
        univ.filter fun i => ¬ pair x (w i) ∈ R := by ext; simp [Wrong, hx]
    have : ¬ t < 2 * (univ.filter fun i => pair x (w i) ∈ R).card := by
      simp only [hx, iff_true, Majority] at h
      convert h
    rw [e]; omega
  · have e : (univ.filter fun i => Wrong L R x (w i)) =
        univ.filter fun i => pair x (w i) ∈ R := by ext; simp [Wrong, hx]
    have : t < 2 * (univ.filter fun i => pair x (w i) ∈ R).card := by
      simp only [hx, iff_false, not_not, Majority] at h
      convert h
    rw [e]; omega

/-- `logic.complexity.bpp-amplify.proof`, part (a) and step 1. The majority of `t` independent runs
is wrong with probability at most `e ^ (-t / 18)`. -/
theorem partA {L R : Set Word} {m : ℕ → ℕ} (h : Coins L R m) {t : ℕ} (ht : 1 ≤ t) (x : Word) :
    (chance fun w : Fin t → Cube (m x.length) =>
      ¬ (Majority R x (fun i => List.ofFn (w i)) ↔ x ∈ L)) ≤ Real.exp (-t / 18) := by
  classical
  refine (chance_mono fun w hw => ?_).trans
    (half (fun v : Cube (m x.length) => Wrong L R x (List.ofFn v)) (h.wrong x) ht)
  have := wrong_half hw
  convert this

/-! ### Step 2: one long word of random bits -/

/-- The test `R'`: the pairs `(x, w)` with `|w| = 18 p(|x|) m(|x|)` for which more than half of the
`18 p(|x|)` pieces `w_i` satisfy `(x, w_i) ∈ R`. -/
def repeated (R : Set Word) (p m : ℕ → ℕ) : Set Word :=
  {y | ∃ x w, y = pair x w ∧ w.length = 18 * p x.length * m x.length ∧
    Majority R x fun i : Fin (18 * p x.length) => piece (m x.length) w i}

lemma mem_repeated {R : Set Word} {p m : ℕ → ℕ} {x w : Word}
    (hw : w.length = 18 * p x.length * m x.length) : pair x w ∈ repeated R p m ↔
      Majority R x fun i : Fin (18 * p x.length) => piece (m x.length) w i := by
  constructor
  · rintro ⟨x', w', e, -, h⟩
    obtain ⟨rfl, rfl⟩ := pair_inj e
    exact h
  · exact fun h => ⟨x, w, rfl, hw, h⟩

/-- Cutting is a bijection: the pieces of a uniform word are independent and uniform. -/
def cut (t m : ℕ) : Cube (t * m) ≃ (Fin t → Cube m) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

lemma piece_cut {t m : ℕ} (w : Cube (t * m)) (i : Fin t) :
    piece m (List.ofFn w) i = List.ofFn (cut t m w i) := by
  have le : i.val * m + m ≤ t * m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m i.2
  refine List.ext_getElem (by simp [piece]; omega) fun j h₁ h₂ => ?_
  simp only [piece, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  change _ = w (finProdFinEquiv (i, _))
  congr 1
  ext
  simp [finProdFinEquiv]
  ring

lemma mem_cut {R : Set Word} {p m : ℕ → ℕ} {x : Word} {n : ℕ} (hx : x.length = n)
    (w : Cube (18 * p n * m n)) : pair x (List.ofFn w) ∈ repeated R p m ↔
      Majority R x fun i : Fin (18 * p n) => List.ofFn (cut _ _ w i) := by
  subst hx
  rw [mem_repeated (by simp)]
  simp only [piece_cut]

/-- `logic.complexity.bpp-amplify.proof`, part (b) and step 2. With `m'(n) = 18 p(n) m(n)` random
bits the error of the test `R'` is at most `2 ^ (-p(n))`. -/
theorem partB {L R : Set Word} {m : ℕ → ℕ} (h : Coins L R m) (p : ℕ → ℕ) (hp : ∀ n, 1 ≤ p n)
    (x : Word) :
    (chance fun w : Cube (18 * p x.length * m x.length) =>
      Wrong L (repeated R p m) x (List.ofFn w)) ≤ (2 : ℝ)⁻¹ ^ p x.length := by
  have e : ∀ w : Cube (18 * p x.length * m x.length), Wrong L (repeated R p m) x (List.ofFn w) ↔
      ¬ (Majority R x (fun i => List.ofFn (cut _ _ w i)) ↔ x ∈ L) := by
    intro w
    unfold Wrong
    rw [mem_cut rfl]
  simp only [e]
  rw [chance_equiv (cut _ _) fun v : Fin (18 * p x.length) → Cube (m x.length) =>
    ¬ (Majority R x (fun i => List.ofFn (v i)) ↔ x ∈ L)]
  refine (partA h (by have := hp x.length; omega) x).trans ?_
  have e₁ : -((18 * p x.length : ℕ) : ℝ) / 18 = p x.length * (-1) := by push_cast; ring
  rw [e₁, Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
  rw [Real.exp_neg]
  gcongr
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- To decide `R'` one computes the lengths, cuts the word into pieces, carries out all tests and
counts. So `R'` is in `P` if `R` is. -/
theorem repeated_mem {R : Set Word} (hR : R ∈ PTime) {p m : ℕ → ℕ} (hp : IsPolynomial p)
    (hm : IsPolynomial m) : repeated R p m ∈ PTime := by
  obtain ⟨d, hd, e⟩ := ptime_iff_poly.mp hR
  have ht : IsPolynomial fun n => 18 * p n := (IsPolynomial.const 18).mul hp
  let x (y : Word) : Word := (split y).1
  let w (y : Word) : Word := (split y).2
  have hx : Complexity.Poly x := (poly_split .id).fst'
  have hw : Complexity.Poly w := (poly_split .id).snd'
  -- the pieces that are accepted
  let good (y : Word) : List Word :=
    (pieces (m (x y).length) (18 * p (x y).length) (w y)).filter fun v => d (pair (x y) v)
  have hgood : Complexity.Poly fun y => List.replicate (good y).length true := by
    refine poly_count (l := fun y => pieces (m (x y).length) (18 * p (x y).length) (w y)) ?_
      (f := fun y v => d (pair (x y) v)) (hd.comp (poly_pair (hx.comp .fst) .snd))
    simpa only [List.length_replicate] using
      poly_pieces (poly_clock hm hx) (poly_clock ht hx) hw
  refine ptime_iff_poly.mpr ⟨fun y => isPair y &&
    (decide ((w y).length = (List.replicate (18 * p (x y).length * m (x y).length) true).length) &&
      decide ((List.replicate (18 * p (x y).length) true).length <
        (List.replicate (good y).length true ++ List.replicate (good y).length true).length)),
    (poly_isPair .id).and ((poly_lengthEq hw (poly_clock (ht.mul hm) hx)).and
      (poly_lt (poly_clock ht hx) (hgood.append hgood))), fun y => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.length_replicate,
    isPair_iff, good]
  have count (x w : Word) : Majority R x (fun i : Fin (18 * p x.length) => piece (m x.length) w i) ↔
      18 * p x.length < ((pieces (m x.length) (18 * p x.length) w).filter fun v => d (pair x v)).length
        + ((pieces (m x.length) (18 * p x.length) w).filter fun v => d (pair x v)).length := by
    rw [count_pieces, Majority, ← two_mul]
    simp only [e]
  constructor
  · rintro ⟨x', w', rfl, hl, h⟩
    refine ⟨⟨x', w', rfl⟩, ?_⟩
    simp only [x, w, split_pair]
    exact ⟨hl, (count x' w').mp h⟩
  · rintro ⟨⟨x', w', rfl⟩, hl, h⟩
    simp only [x, w, split_pair] at hl h
    exact ⟨x', w', rfl, hl, (count x' w').mpr h⟩

/-- `logic.complexity.bpp-amplify.proof`. Let `R` in `P` and `m(n) = C (n + 1) ^ k` be as in the
definition of `BPP`. (a) The majority of `t ≥ 1` independent runs is wrong with probability at most
`e ^ (-t / 18)`. (b) For `p(n) = D (n + 1) ^ l` there is `R'` in `P` such that with
`18 p(n) m(n)` random bits the answer by `R'` is wrong with probability at most `2 ^ (-p(n))`; it is
the test `repeated`, the majority of `18 p(n)` tests of `R` on pieces of length `m(n)`. -/
theorem certificate {L R : Set Word} (hR : R ∈ PTime) {C k : ℕ} (h : Coins L R (poly C k)) :
    (∀ t : ℕ, 1 ≤ t → ∀ x : Word,
      (chance fun w : Fin t → Cube (poly C k x.length) =>
        ¬ (Majority R x (fun i => List.ofFn (w i)) ↔ x ∈ L)) ≤ Real.exp (-t / 18)) ∧
    ∀ D l : ℕ, 1 ≤ D → ∃ R' ∈ PTime, R' = repeated R (poly D l) (poly C k) ∧ ∀ x : Word,
      (chance fun w : Cube (18 * poly D l x.length * poly C k x.length) =>
        ¬ (pair x (List.ofFn w) ∈ R' ↔ x ∈ L)) ≤ (2 : ℝ)⁻¹ ^ poly D l x.length :=
  ⟨fun _ ht x => partA h ht x, fun D l hD =>
    ⟨_, repeated_mem hR (isPolynomial_poly D l) (isPolynomial_poly C k), rfl, fun x =>
      partB h (poly D l) (fun n => Nat.mul_pos hD (Nat.pow_pos n.succ_pos)) x⟩⟩

end Arche.Lessons.RandomBits.Amplify
