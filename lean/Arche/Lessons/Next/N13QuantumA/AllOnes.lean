import Arche.Lessons.Next.N13QuantumA.Polynomials
import Arche.Lessons.Next.N13QuantumA.SearchUnknown
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! x.ana.quantum.all-ones.solution: are all bits one? The method of part (b) consists of `k`
independent trials. A trial chooses `r < m` by chance, makes the search with `r` questions, looks, and
asks for the bit at the place that was found. The search is a method in the sense of `Methods`. -/

open scoped InnerProductSpace
open Finset Matrix
open Arche.Lessons.LowerBounds.Query (Cube bit value deg coeff coeff_unique)
open Arche.Lessons.Next.N13QuantumA.Methods
open Arche.Lessons.Quantum.Shared (ketbra mean ketbra_mulVec)
open Arche.Lessons.Quantum.Grover (O D s)

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.AllOnes

variable {n : ℕ}

/-- Whether all bits are 1. -/
def allOnes (x : Cube n) : Bool := decide (∀ i, x i = true)

/-- Step 1. The function is `x_1 ⋯ x_n`, and its degree is `n`. -/
theorem degree : n ≤ deg (allOnes : Cube n → Bool) := by
  classical
  have h : coeff (allOnes : Cube n → Bool) = fun S => if S = univ then 1 else 0 := by
    refine coeff_unique _ _ fun x => ?_
    simp only [value, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [Arche.Lessons.LowerBounds.Query.prod_bit]
    simp [bit, allOnes]
  calc n = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := Finset.le_sup (f := Finset.card) (by simp [h])

theorem step1 {T : ℕ} (M : Method n T Bool) (h : M.Always allOnes) : (n : ℝ) / 2 ≤ T := by
  have := degree.trans (Polynomials.step3 M _ h)
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : n ≤ T * 2)

/-! ### One trial -/

/-- A vector of the space of ana.quantum.grover as a vector of the space of a method; the coordinate
at the idle place is 0. -/
def embed (v : Fin n → ℂ) : Sp n Unit := WithLp.toLp 2 fun p => p.1.elim 0 v

theorem embed_inner (v w : Fin n → ℂ) : ⟪embed v, embed w⟫_ℂ = star v ⬝ᵥ w := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp [embed, dotProduct, mul_comm]

/-- The places with the bit 0 are marked. -/
def zeros (x : Cube n) : Finset (Fin n) := univ.filter fun i => x i = false

/-- The operator `O` is `-O_x` on the span of the `e_i`, `i ≥ 1`. -/
theorem ask_embed (x : Cube n) (w : Fin n → ℂ) : ask x (embed w) = -embed (O (zeros x) *ᵥ w) := by
  ext ⟨p, j⟩
  cases p with
  | none => simp [ask_apply, embed]
  | some i => cases h : x i <;> simp [ask_apply, embed, sign, O, mulVec_diagonal, zeros, h]

theorem s_unit (hn : 0 < n) : star (s n) ⬝ᵥ s n = 1 := by
  rw [Arche.Lessons.Quantum.Grover.s_eq]
  exact Arche.Lessons.Quantum.Grover.uniform_unit (by simpa using hn)

/-- The operator that is `-D` on the span of the `e_i`, `i ≥ 1`, and 1 at the idle place: the
reflection that changes the sign of `s`. -/
def back (n : ℕ) : Sp n Unit ≃ₗᵢ[ℂ] Sp n Unit := (ℂ ∙ embed (s n))ᗮ.reflection

theorem norm_embed_s (hn : 0 < n) : ‖embed (s n)‖ = 1 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (embed (s n))
  rw [embed_inner, s_unit hn] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h.symm.trans (by simp))

theorem back_embed (hn : 0 < n) (w : Fin n → ℂ) : back n (-embed w) = embed (D n *ᵥ w) := by
  rw [map_neg, back, Submodule.reflection_orthogonal_apply, neg_neg,
    Submodule.reflection_singleton_apply, norm_embed_s hn, embed_inner, D, sub_mulVec, one_mulVec,
    smul_mulVec, ketbra_mulVec]
  ext ⟨p, j⟩
  cases p <;> simp [embed]

/-- The search with `r` questions, measured in the basis. -/
def search (hn : 0 < n) (r : ℕ) : Method n r (Option (Fin n)) where
  J := Unit
  φ := embed (s n)
  unit := norm_embed_s hn
  U
    | 0 => LinearIsometryEquiv.refl ℂ _
    | _ + 1 => back n
  E := label Prod.fst
  meas := label_meas _

/-- The state after `t` questions is `(DO)^t s`. -/
theorem search_state (hn : 0 < n) (r : ℕ) (x : Cube n) (t : ℕ) :
    (search hn r).state x t = embed ((D n * O (zeros x)) ^ t *ᵥ s n) := by
  induction t with
  | zero => rw [pow_zero, one_mulVec]; rfl
  | succ t ih =>
    rw [Method.state, ih]
    change back n (ask x (embed _)) = _
    rw [ask_embed, back_embed hn, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]

/-- The probability of a place is the one in ana.quantum.grover. -/
theorem search_prob (hn : 0 < n) (r : ℕ) (x : Cube n) (i : Fin n) :
    (search hn r).prob x (some i) = ‖((D n * O (zeros x)) ^ r *ᵥ s n) i‖ ^ 2 := by
  have h : (search hn r).prob x (some i) =
      (⟪(search hn r).final x, label Prod.fst (some i) ((search hn r).final x)⟫_ℂ).re := rfl
  rw [h, label_prob, Complex.ofReal_re, Method.final, search_state]
  change ∑ p : Option (Fin n) × Unit, _ = _
  rw [Fintype.sum_prod_type]
  simp [embed]

/-- The number `m` of the possible values of `r`. -/
abbrev m (n : ℕ) : ℕ := SearchUnknown.steps n

/-- The bit at the place that was found is 0. The idle place never gives a zero. -/
def sees (x : Cube n) (p : Option (Fin n)) : Bool := p.elim false fun i => !x i

/-- The probability that a trial chooses `r` and finds the place `p`. -/
def trial (hn : 0 < n) (x : Cube n) (q : Fin (m n) × Option (Fin n)) : ℝ :=
  1 / (m n : ℝ) * (search hn q.1).prob x q.2

theorem trial_nonneg (hn : 0 < n) (x : Cube n) (q) : 0 ≤ trial hn x q :=
  mul_nonneg (by positivity) (Method.prob_nonneg _ _ _)

theorem m_pos (hn : 2 ≤ n) : 0 < m n := by
  refine Nat.ceil_pos.2 (div_pos (by positivity) (mul_pos two_pos (Real.sqrt_pos.2 ?_)))
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem trial_sum (hn : 2 ≤ n) (x : Cube n) : ∑ q, trial (by omega) x q = 1 := by
  have := m_pos hn
  rw [Fintype.sum_prod_type]
  simp only [trial, ← Finset.mul_sum, Method.prob_sum]
  simp; field_simp

/-- Step 2. If some bit is 0, a trial finds a zero with a probability of at least `1/4`. -/
theorem step2 (hn : 2 ≤ n) (x : Cube n) (hx : ∃ i, x i = false) :
    1 / 4 ≤ ∑ q, if sees x q.2 then trial (by omega) x q else 0 := by
  have hn0 : 0 < n := by omega
  have hm := m_pos hn
  have hm' : (0 : ℝ) < m n := by exact_mod_cast hm
  have e : (∑ q, if sees x q.2 then trial (by omega) x q else 0) =
      ∑ r ∈ range (m n), 1 / (m n : ℝ) *
        ∑ i ∈ zeros x, ‖((D n * O (zeros x)) ^ r *ᵥ s n) i‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_option, zeros, Finset.sum_filter, Finset.mul_sum]
    simp only [sees, Option.elim, Bool.false_eq_true, ite_false, zero_add, trial, search_prob]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : x i <;> simp [zeros]
  have h0 : 0 < (zeros x).card := by
    obtain ⟨i, hi⟩ := hx
    exact Finset.card_pos.2 ⟨i, by simp [zeros, hi]⟩
  rw [e]
  rcases Nat.lt_or_ge (zeros x).card n with h1 | h1
  · -- some bits are 0 and some are 1
    obtain ⟨θ, ⟨hs, hθ, hθ'⟩, -⟩ := Arche.Lessons.Quantum.Grover.angle h0 h1
    obtain ⟨h, -, hb⟩ := SearchUnknown.search_unknown (zeros x) h0 h1 θ hs hθ hθ'
    obtain ⟨h2, h3⟩ := h (m n) hm
    refine (h3 hb).trans (le_of_eq ?_)
    apply Complex.ofReal_injective
    rw [← h2]
    simp only [Arche.Lessons.Quantum.Shared2.prob_coord]
    push_cast
    rfl
  · -- all bits are 0: the state stays `s` up to the sign
    have hz : zeros x = univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using h1))
    have h2 (r : ℕ) : ∑ i ∈ zeros x, ‖((D n * O (zeros x)) ^ r *ᵥ s n) i‖ ^ 2 = 1 := by
      rw [hz, (Arche.Lessons.Quantum.Grover.extreme hn0 r).2]
      have h3 := s_unit hn0
      have h4 : ((∑ i, ‖s n i‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h3, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun i _ => by
          simpa using (Complex.conj_mul' (s n i)).symm
      have h5 : ∑ i, ‖s n i‖ ^ 2 = 1 := by exact_mod_cast h4
      simpa using h5
    simp only [h2]
    simp only [mul_one, sum_const, card_range, nsmul_eq_mul]
    rw [mul_one_div_cancel hm'.ne']
    norm_num

/-! ### The whole method -/

/-- The result of `k` trials: the numbers `r` and the places found. -/
abbrev Runs (n k : ℕ) := Fin k → Fin (m n) × Option (Fin n)

/-- The probability of a result: the trials are independent. -/
def weight (hn : 0 < n) {k : ℕ} (x : Cube n) (ω : Runs n k) : ℝ := ∏ l, trial hn x (ω l)

/-- The number of questions: `r` for each search, and one for the bit at the place found. -/
def questions {k : ℕ} (ω : Runs n k) : ℕ := ∑ l, (((ω l).1 : ℕ) + 1)

/-- The answer: "all bits are 1" exactly if no bit 0 has been seen. -/
def answer {k : ℕ} (x : Cube n) (ω : Runs n k) : Bool := decide (∀ l, sees x (ω l).2 = false)

/-- The probability that the method gives the answer `b`. -/
def prob (hn : 0 < n) (k : ℕ) (x : Cube n) (b : Bool) : ℝ :=
  ∑ ω : Runs n k, if answer x ω = b then weight hn x ω else 0

theorem weight_sum (hn : 2 ≤ n) (k : ℕ) (x : Cube n) :
    ∑ ω : Runs n k, weight (by omega) x ω = 1 := by
  have := Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset (Fin (m n) × Option (Fin n))))
    fun _ q => trial (by omega) x q
  simp only [trial_sum hn, prod_const_one, Fintype.piFinset_univ] at this
  exact this.symm

/-- Step 3. If some bit is 0, all trials fail with probability at most `(3/4)^k`. -/
theorem step3 (hn : 2 ≤ n) (k : ℕ) (x : Cube n) (hx : ∃ i, x i = false) :
    prob (by omega) k x true ≤ (3 / 4) ^ k := by
  have hn0 : 0 < n := by omega
  let fail (q : Fin (m n) × Option (Fin n)) : ℝ := if sees x q.2 then 0 else trial hn0 x q
  have h1 : ∑ q, fail q ≤ 3 / 4 := by
    have h2 := step2 hn x hx
    have h3 : ∑ q, fail q + (∑ q, if sees x q.2 then trial hn0 x q else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← trial_sum hn x]
      exact Finset.sum_congr rfl fun q _ => by simp only [fail]; split_ifs <;> simp
    linarith
  have h0 : 0 ≤ ∑ q, fail q := Finset.sum_nonneg fun q _ => by
    simp only [fail]; split_ifs
    · exact le_rfl
    · exact trial_nonneg _ _ _
  have e : prob hn0 k x true = (∑ q, fail q) ^ k := by
    have h4 := Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset (Fin (m n) × Option (Fin n))))
      fun _ q => fail q
    rw [prod_const, card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h4
    rw [h4, prob]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ∀ l, sees x (ω l).2 = false
    · simp [answer, weight, fail, h]
    · have h' := h
      push Not at h'
      obtain ⟨l, hl⟩ := h'
      rw [Finset.prod_eq_zero (mem_univ l) (by simp only [fail, hl]; simp)]
      simp [answer, h]
  rw [e]
  exact pow_le_pow_left₀ h0 h1 k

/-- x.ana.quantum.all-ones.solution. Part (b): the numbers `weight` are probabilities, every result
uses at most `km` questions, the answer is right with certainty if all bits are 1, and otherwise it is
wrong with probability at most `(3/4)^k`. -/
theorem all_ones (hn : 2 ≤ n) :
    (∀ (T : ℕ) (A : Type) [Fintype A] (M : Method n T A) (bits : Bool ↪ A),
      M.AlwaysBit bits allOnes → (n : ℝ) / 2 ≤ T) ∧
    ∀ k : ℕ, 1 ≤ k →
      (∀ ω : Runs n k, questions ω ≤ k * ⌈(n : ℝ) / (2 * √((n : ℝ) - 1))⌉₊) ∧
      (∀ x, (∀ ω : Runs n k, 0 ≤ weight (two_pos.trans_le hn) x ω) ∧
        ∑ ω : Runs n k, weight (two_pos.trans_le hn) x ω = 1) ∧
      (∀ x, (∀ i, x i = true) →
        (∀ ω : Runs n k, answer x ω = true) ∧ prob (two_pos.trans_le hn) k x true = 1) ∧
      ∀ x, (∃ i, x i = false) → prob (two_pos.trans_le hn) k x true ≤ (3 / 4) ^ k := by
  refine ⟨fun T A _ M bits h => step1 _ (Method.toBit_always h), fun k _ => ⟨fun ω => ?_, fun x => ⟨fun ω =>
    Finset.prod_nonneg fun l _ => trial_nonneg _ _ _, weight_sum hn k x⟩, fun x hx => ?_,
    step3 hn k⟩⟩
  · calc questions ω ≤ ∑ _l : Fin k, m n := Finset.sum_le_sum fun l _ => (ω l).1.2
      _ = _ := by simp [SearchUnknown.steps]
  · have h (ω : Runs n k) : answer x ω = true := by
      simp only [answer, decide_eq_true_eq]
      intro l
      cases h : (ω l).2 <;> simp [sees, hx]
    refine ⟨h, ?_⟩
    simp only [prob, h, ite_true]
    exact weight_sum hn k x

end Arche.Lessons.Next.N13QuantumA.AllOnes
