import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.FromWhatYouKnow.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.rank.factor.from-what-you-know`, stated in
the problem "A secret in several hands".

A vector `u : K × K` stands for the pair `(a, b)` of coefficients of one person.
-/

/-- The number that the person with the coefficients `u = (a, b)` gets: `a x + b y`. -/
def share {K : Type*} [Field K] (u : K × K) (s : K × K) : K := u.1 * s.1 + u.2 * s.2

/-- Any two different members of the family are linearly independent. -/
def AnyTwoIndependent (K : Type*) [Field K] {ι : Type*} (u : ι → K × K) : Prop :=
  ∀ i j, i ≠ j → LinearIndependent K ![u i, u j]

/-- Two vectors `(a, b)` and `(c, d)` are independent exactly if `a d - b c` is not 0. -/
theorem indep_iff {K : Type*} [Field K] (u w : K × K) :
    LinearIndependent K ![u, w] ↔ u.1 * w.2 - u.2 * w.1 ≠ 0 := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := w
  rw [LinearIndependent.pair_iff]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero]
  constructor
  · intro h h0
    have h1 := h d (-b) ⟨by linear_combination h0, by ring⟩
    have h2 := h c (-a) ⟨by ring, by linear_combination -h0⟩
    have h3 := h 1 0 ⟨by linear_combination -h2.2, by linear_combination -h1.2⟩
    exact one_ne_zero h3.1
  · rintro h s t ⟨h1, h2⟩
    refine ⟨(mul_eq_zero.1 ?_).resolve_right h, (mul_eq_zero.1 ?_).resolve_right h⟩
    · linear_combination d * h1 - c * h2
    · linear_combination a * h2 - b * h1

/-- Two persons can compute the secret exactly if their vectors are independent. -/
theorem compute_iff {K : Type*} [Field K] (u w : K × K) :
    (∃ φ : K × K → K × K, ∀ s, φ (share u s, share w s) = s) ↔ LinearIndependent K ![u, w] := by
  rw [indep_iff]
  constructor
  · rintro ⟨φ, h⟩ h0
    have hz : ∀ s, share u s = 0 → share w s = 0 → s = 0 := by
      intro s h1 h2
      have e0 := h 0
      have e1 := h s
      rw [h1, h2] at e1
      simp only [share, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at e0
      exact e1.symm.trans e0
    have h1 := hz (w.2, -w.1) (by simp only [share]; linear_combination h0)
      (by simp only [share]; ring)
    have h2 := hz (u.2, -u.1) (by simp only [share]; ring)
      (by simp only [share]; linear_combination -h0)
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h1 h2
    have h3 := hz (1, 0) (by simp [share, h2.2]) (by simp [share, h1.2])
    simp at h3
  · intro h
    refine ⟨fun t => ((w.2 * t.1 - u.2 * t.2) / (u.1 * w.2 - u.2 * w.1),
      (u.1 * t.2 - w.1 * t.1) / (u.1 * w.2 - u.2 * w.1)), fun s => ?_⟩
    refine Prod.ext ?_ ?_
    · change _ / _ = _
      rw [div_eq_iff h]
      simp only [share]
      ring
    · change _ / _ = _
      rw [div_eq_iff h]
      simp only [share]
      ring

/-- The slope `a / b` of a vector `(a, b)`, and `none` if `b = 0`. -/
noncomputable def slope {K : Type*} [Field K] (u : K × K) : Option K :=
  open Classical in if u.2 = 0 then none else some (u.1 / u.2)

/-- Independent vectors have different slopes. -/
theorem slope_ne {K : Type*} [Field K] {u w : K × K} (h : LinearIndependent K ![u, w]) :
    slope u ≠ slope w := by
  rw [indep_iff] at h
  intro he
  unfold slope at he
  split_ifs at he with h1 h2 h2
  · exact h (by rw [h1, h2]; ring)
  · rw [Option.some.injEq, div_eq_div_iff h1 h2] at he
    exact h (by linear_combination he)

/-- The claim `m6`. -/
theorem certificate :
    -- two persons can compute the secret, by any function at all, exactly if their vectors
    -- are independent
    (∀ (K : Type*) [Field K] (a b c d : K),
      (∃ φ : K × K → K × K, ∀ x y : K, φ (a * x + b * y, c * x + d * y) = (x, y)) ↔
        LinearIndependent K ![(a, b), (c, d)]) ∧
    -- the four vectors over the rational numbers
    AnyTwoIndependent ℚ ![((1, 0) : ℚ × ℚ), (0, 1), (1, 1), (1, 2)] ∧
    -- one person with `b ≠ 0` can exclude no value of `x`
    (∀ (K : Type*) [Field K] (a b : K), b ≠ 0 → ∀ t x : K, ∃! y : K, a * x + b * y = t) ∧
    -- a field with `q` elements: `q + 1` is the greatest number of vectors
    (∀ (K : Type*) [Field K] [Fintype K],
      (∃ u : Fin (Fintype.card K + 1) → K × K, AnyTwoIndependent K u) ∧
      (∀ (n : ℕ) (u : Fin n → K × K), AnyTwoIndependent K u → n ≤ Fintype.card K + 1)) ∧
    -- and `q` is the greatest number if no `b` is 0
    (∀ (K : Type*) [Field K] [Fintype K],
      (∃ u : Fin (Fintype.card K) → K × K, AnyTwoIndependent K u ∧ ∀ i, (u i).2 ≠ 0) ∧
      (∀ (n : ℕ) (u : Fin n → K × K), AnyTwoIndependent K u → (∀ i, (u i).2 ≠ 0) →
        n ≤ Fintype.card K)) := by
  refine ⟨fun K _ a b c d => ?_, ?_, fun K _ a b hb t x => ?_, fun K _ _ => ⟨?_, ?_⟩,
    fun K _ _ => ⟨?_, ?_⟩⟩
  · rw [← compute_iff]
    exact ⟨fun ⟨φ, h⟩ => ⟨φ, fun s => h s.1 s.2⟩, fun ⟨φ, h⟩ => ⟨φ, fun x y => h (x, y)⟩⟩
  · intro i j hij
    rw [indep_iff]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
  · refine ⟨(t - a * x) / b, ?_, fun y hy => ?_⟩
    · change a * x + b * ((t - a * x) / b) = t
      rw [mul_div_cancel₀ _ hb]
      ring
    · rw [eq_div_iff hb]
      linear_combination hy
  · -- `(1, 0)` and all `(k, 1)`
    have e : Fin (Fintype.card K + 1) ≃ Option K :=
      (Fintype.equivFinOfCardEq (Fintype.card_option)).symm
    refine ⟨fun i => (e i).elim (1, 0) fun k => (k, 1), fun i j hij => ?_⟩
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    rw [indep_iff]
    dsimp only
    revert hne
    generalize e i = p
    generalize e j = r
    intro hne
    cases p <;> cases r
    · exact absurd rfl hne
    · simp
    · simp
    · rename_i k l
      have hkl : k ≠ l := fun h => hne (by rw [h])
      simpa [sub_eq_zero] using hkl
  · intro n u hu
    have hinj : Function.Injective fun i => slope (u i) := fun i j h => by
      by_contra hij
      exact slope_ne (hu i j hij) h
    simpa using Fintype.card_le_of_injective _ hinj
  · have e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
    refine ⟨fun i => (e i, 1), fun i j hij => ?_, fun i => one_ne_zero⟩
    rw [indep_iff]
    simpa [sub_eq_zero] using hij
  · intro n u hu hb
    have hinj : Function.Injective fun i => (u i).1 / (u i).2 := fun i j h => by
      by_contra hij
      have h1 := (indep_iff _ _).1 (hu i j hij)
      have h2 : (u i).1 / (u i).2 = (u j).1 / (u j).2 := h
      rw [div_eq_div_iff (hb i) (hb j)] at h2
      exact h1 (by linear_combination h2)
    simpa using Fintype.card_le_of_injective _ hinj

end Arche.Developments.FromWhatYouKnow.Claim6
