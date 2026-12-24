import Arche.Lessons.Knots.AlternatingFaces
import Arche.Lessons.Knots.Exponents
import Arche.Lessons.Knots.Jones

/-! The number of crossings of a reduced alternating diagram of a knot. The circles of the states are
counted in `AlternatingCircles` and `AlternatingFaces`, the exponents in `Exponents`. -/

namespace Arche.Lessons.Knots.Alternating
open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb LaurentPolynomial
open StateCircles AlternatingCircles AlternatingFaces Exponents

variable {n : ℕ} {D : PDCode n}

/-- The state in which all smoothings are of one kind: `s_A` for `true`, `s_B` for `false`. -/
def pure (n : ℕ) (x : Bool) : Fin n → Bool := fun _ => x

/-- The number of smoothings of `s` of the kind other than `x`. -/
def others (s : Fin n → Bool) (x : Bool) : ℕ := (Finset.univ.filter fun i => s i = !x).card

theorem balance_eq (s : Fin n → Bool) :
    balance s = n - 2 * others s true ∧ balance s = -n + 2 * others s false := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => s i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  simp only [balance, others, Bool.not_true, Bool.not_false]
  omega

theorem differ (D : PDCode n) (s : Fin n → Bool) (x : Bool) (i : Fin n) :
    D.smoothingChoice s i ≠ D.smoothingChoice (pure n x) i ↔
      i ∈ Finset.univ.filter fun i => s i = !x := by
  rw [Finset.mem_filter]
  simp only [smoothingChoice, pure, Finset.mem_univ, true_and]
  cases s i <;> cases x <;> cases D.overPair i <;> decide

/-- top.knots.alternating.proof, step 3: if one passes from an extreme state to `s` by changing one
smoothing after the other, each change gives at most one more circle. -/
theorem loops_le (D : PDCode n) (s : Fin n → Bool) (x : Bool) :
    D.stateLoopCount s ≤ D.stateLoopCount (pure n x) + others s x := by
  rw [loops, loops]
  have := grow (D := D) (D.smoothingChoice (pure n x)) _ (D.smoothingChoice s) (differ D s x)
  unfold others
  omega

theorem loops_pos (h : Connected D) (s : Fin n → Bool) : 1 ≤ D.stateLoopCount s := by
  rcases connected_iff.mp h with ⟨rfl, h⟩ | ⟨hn, -⟩
  · simp [h]
  · exact D.one_le_stateLoopCount hn s

/-- The largest exponent that the state `s_A` contributes. -/
noncomputable def top (D : PDCode n) : ℤ := n + 2 * D.stateLoopCount (pure n true) - 2
/-- The smallest exponent that the state `s_B` contributes. -/
noncomputable def bottom (D : PDCode n) : ℤ := -n - 2 * D.stateLoopCount (pure n false) + 2

/-- top.knots.alternating.proof, step 3: all exponents of the bracket lie between those two. -/
theorem bounds (h : Connected D) : Within (bracket D) (bottom D) (top D) := by
  rw [bracket_sum]
  refine Within.sum _ _ fun s _ => (term_within _ _).mono ?_ ?_ <;>
  · have h1 := loops_pos h s
    have hA := loops_le D s true
    have hB := loops_le D s false
    have b := balance_eq s
    simp only [top, bottom]
    omega

/-- top.knots.alternating.proof, step 3: part (b). -/
theorem span_le_four (h : Connected D) : span (bracket D) ≤ 4 * n := by
  refine (span_le (bracket_ne_zero D) (bounds h)).trans ?_
  have := sum_le h
  unfold top bottom pure
  omega

/-- top.knots.alternating.proof, step 4: every state except the extreme one stays below the extreme
exponent. The first change joins two circles, so it lowers the exponent by `4`. After that the
exponent does not grow. -/
theorem loops_less (ha : Alternating D) (hr : Reduced D) (s : Fin n → Bool) (x : Bool)
    (hs : s ≠ pure n x) :
    D.stateLoopCount s + 2 ≤ D.stateLoopCount (pure n x) + others s x := by
  have e : D.smoothingChoice (pure n x) = extreme D (!x) := by
    funext i
    cases x <;> simp [smoothingChoice, pure, extreme]
  have hne : (Finset.univ.filter fun i => s i = !x).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hs (funext fun i => by simpa [pure] using h (Finset.mem_univ i))
  have := grow_less (D := D) (D.smoothingChoice (pure n x))
    (by rw [e]; exact first_change ha hr (!x)) _ hne (D.smoothingChoice s) (differ D s x)
  rw [loops, loops]
  unfold others
  omega

/-- top.knots.alternating.proof, step 4: the two extreme coefficients are `± 1`. -/
theorem extreme_coefficients (h : Connected D) (ha : Alternating D) (hr : Reduced D) :
    (bracket D).coeff (top D) = (-1) ^ (D.stateLoopCount (pure n true) - 1) ∧
    (bracket D).coeff (bottom D) = (-1) ^ (D.stateLoopCount (pure n false) - 1) := by
  have pick : ∀ (x : Bool) (k : ℤ), (∀ s : Fin n → Bool, s ≠ pure n x →
      (T (balance s) * jonesDelta A ^ (D.stateLoopCount s - 1) : Poly).coeff k = 0) →
      (bracket D).coeff k = (T (balance (pure n x)) *
        jonesDelta A ^ (D.stateLoopCount (pure n x) - 1) : Poly).coeff k := by
    intro x k hk
    rw [bracket_sum, AddMonoidAlgebra.coeff_sum, sum_apply]
    exact Finset.sum_eq_single _ (fun s _ hs => hk s hs) (by simp)
  have o : ∀ x, others (pure n x) x = 0 := fun x => by simp [others, pure]
  constructor
  · rw [pick true]
    · rw [← term_top (balance (pure n true))]
      congr 1
      have := loops_pos h (pure n true)
      have := (balance_eq (pure n true)).1
      rw [o] at this
      unfold top
      omega
    · intro s hs
      by_contra k
      have := term_within _ _ _ k
      have := loops_less ha hr s true hs
      have := loops_pos h s
      have := (balance_eq s).1
      unfold top at *
      omega
  · rw [pick false]
    · rw [← term_bottom (balance (pure n false))]
      congr 1
      have := loops_pos h (pure n false)
      have := (balance_eq (pure n false)).2
      rw [o] at this
      unfold bottom
      omega
    · intro s hs
      by_contra k
      have := term_within _ _ _ k
      have := loops_less ha hr s false hs
      have := loops_pos h s
      have := (balance_eq s).2
      unfold bottom at *
      omega

/-- top.knots.alternating.proof, step 4: part (c). -/
theorem span_eq_four (hp : D.IsPlanar) (h : Connected D) (ha : Alternating D) (hr : Reduced D) :
    span (bracket D) = 4 * n := by
  have c := extreme_coefficients h ha hr
  rw [span_eq (bounds h) (by rw [c.2]; exact pow_ne_zero _ (by decide))
    (by rw [c.1]; exact pow_ne_zero _ (by decide))]
  have := sum_eq hp h ha
  unfold top bottom pure
  omega

/-- top.knots.alternating.proof, step 1: part (a). By `top.knots.jones` the bracket is determined up
to a factor `± A ^ (3 w)`. It is never `0`, and such a factor does not change the span. -/
theorem span_invariant {m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : OrientedPDCode.ReidemeisterEquiv D D') :
    span (bracket D.toPDCode) = span (bracket D'.toPDCode) := by
  have key : ∀ {k : ℕ} (E : OrientedPDCode k),
      span (E.normalizedKauffmanBracket A) = span (bracket E.toPDCode) := by
    intro k E
    obtain ⟨e, he, h⟩ := factor (-E.writhe)
    rw [OrientedPDCode.normalizedKauffmanBracket_def, h, mul_assoc]
    exact span_shift he _ (bracket_ne_zero E.toPDCode)
  rw [← key, ← key, Jones.invariant h]

/-- The number of components does not change under a deformation. -/
theorem knot_of_equiv {m : ℕ} {D : OrientedPDCode n} {D' : OrientedPDCode m}
    (h : OrientedPDCode.ReidemeisterEquiv D D') (hD : D.toPDCode.componentCount = 1) :
    D'.toPDCode.componentCount = 1 := h.componentCount_eq ▸ hD

/-- top.knots.alternating.proof. The span of the bracket: (a) it is the same for equivalent diagrams,
(b) it is at most `4 c` for a connected diagram with `c` crossings, and (c) it is `4 c` if the
diagram is in addition alternating and reduced. So a reduced alternating diagram of a knot with `n`
crossings is not equivalent to a diagram with fewer crossings. -/
theorem certificate :
    (∀ {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m),
      OrientedPDCode.ReidemeisterEquiv D D' →
        bracket D.toPDCode ≠ 0 ∧ bracket D'.toPDCode ≠ 0 ∧
        span (bracket D.toPDCode) = span (bracket D'.toPDCode)) ∧
    (∀ {n : ℕ} (D : PDCode n), Connected D → span (bracket D) ≤ 4 * n) ∧
    (∀ {n : ℕ} (D : PDCode n), D.IsPlanar → Connected D → Alternating D → Reduced D →
      span (bracket D) = 4 * n) ∧
    (∀ {n m : ℕ} (D : OrientedPDCode n) (D' : OrientedPDCode m), D.toPDCode.IsPlanar →
      D.toPDCode.componentCount = 1 → Alternating D.toPDCode → Reduced D.toPDCode →
      m < n → ¬ OrientedPDCode.ReidemeisterEquiv D D') := by
  refine ⟨fun D D' h => ⟨bracket_ne_zero _, bracket_ne_zero _, span_invariant h⟩,
    fun D h => span_le_four h, fun D hp h ha hr => span_eq_four hp h ha hr, ?_⟩
  intro n m D D' hp hD ha hr hlt h
  have h1 := span_eq_four hp (connected_of_knot D hD) ha hr
  have h2 := span_le_four (connected_of_knot D' (knot_of_equiv h hD))
  rw [← span_invariant h, h1] at h2
  omega

end Arche.Lessons.Knots.Alternating
