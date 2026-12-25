import Arche.Lessons.First.W2Structures.OneClass
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Arche.Developments.EightCases.Claim9
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.OneClass

/-!
Certificate for the claim `m9` of `dev.alg.structures.distributive.eight-cases`, stated in the problem
"A real number as a set of answers".

The real numbers with "the smaller" and "the larger" of two numbers are the algebra `latAlg ℝ`, and
the lattice `0 < 1` is `latAlg (Fin 2)`.
-/

/-- The window `w_q`: the value at `x` is 1 if `q < x`, and 0 otherwise. -/
noncomputable def w (q x : ℝ) : Fin 2 := if q < x then 1 else 0

lemma w_mono (q : ℝ) : Monotone (w q) := by
  intro x y h
  unfold w
  by_cases hx : q < x
  · rw [ite_eq_left hx, ite_eq_left (hx.trans_le h)]
  · rw [ite_eq_right hx]
    exact Fin.zero_le _

/-- For `x < y` the window `w_q` tells `x` and `y` apart exactly when `x ≤ q < y`. -/
lemma w_ne_iff {x y : ℝ} (h : x < y) (q : ℝ) : w q x ≠ w q y ↔ x ≤ q ∧ q < y := by
  unfold w
  by_cases hx : q < x
  · simp [hx, hx.trans h]
  · by_cases hy : q < y <;> simp [hx, hy, not_lt.mp hx]

/-- The windows `w_q` with `q` in `Q` tell any two different real numbers apart. -/
def Separates (Q : Set ℝ) : Prop := ∀ x y : ℝ, x ≠ y → ∃ q ∈ Q, w q x ≠ w q y

lemma separates_iff_half_open (Q : Set ℝ) :
    Separates Q ↔ ∀ x y : ℝ, x < y → ∃ q ∈ Q, x ≤ q ∧ q < y := by
  constructor
  · intro h x y l
    obtain ⟨q, hq, ne⟩ := h x y l.ne
    exact ⟨q, hq, (w_ne_iff l q).mp ne⟩
  · intro h x y ne
    rcases lt_or_gt_of_ne ne with l | l
    · obtain ⟨q, hq, k⟩ := h x y l
      exact ⟨q, hq, (w_ne_iff l q).mpr k⟩
    · obtain ⟨q, hq, k⟩ := h y x l
      exact ⟨q, hq, ((w_ne_iff l q).mpr k).symm⟩

/-- One can make the interval a little smaller. -/
lemma separates_iff_open (Q : Set ℝ) :
    Separates Q ↔ ∀ x y : ℝ, x < y → ∃ q ∈ Q, x < q ∧ q < y := by
  rw [separates_iff_half_open]
  constructor
  · intro h x y l
    obtain ⟨z, h1, h2⟩ := exists_between l
    obtain ⟨q, hq, k1, k2⟩ := h z y h2
    exact ⟨q, hq, h1.trans_le k1, k2⟩
  · intro h x y l
    obtain ⟨q, hq, k1, k2⟩ := h x y l
    exact ⟨q, hq, k1.le, k2⟩

/-- The claim `m9`. -/
theorem certificate :
    -- `w_q(x)` is 1 if `q < x`, and 0 otherwise
    (∀ q x : ℝ, (q < x → w q x = 1) ∧ (¬ q < x → w q x = 0)) ∧
    -- `w_q` is a homomorphism onto `{0, 1}`; both values occur, at `q` and at `q + 1`
    (∀ q : ℝ, (∃ f : Hom (latAlg ℝ) (latAlg (Fin 2)), (∀ x : ℝ, f x = w q x) ∧
      Function.Surjective f) ∧ w q q = 0 ∧ w q (q + 1) = 1) ∧
    -- for `x < y` it takes different values at `x` and `y` if and only if `x ≤ q < y`
    (∀ x y q : ℝ, x < y → (w q x ≠ w q y ↔ x ≤ q ∧ q < y)) ∧
    -- the rational windows tell any two different real numbers apart
    (∀ x y : ℝ, x ≠ y → ∃ q : ℚ, w q x ≠ w q y) ∧
    -- the whole ones do not: they show no difference between 1/3 and 1/2
    ((1 / 3 : ℝ) ≠ 1 / 2 ∧ ∀ n : ℤ, w n (1 / 3) = w n (1 / 2)) ∧
    -- the windows with `q` in `Q` tell any two different real numbers apart if and only if every
    -- interval `x < q < y` with `x < y` contains an element of `Q`
    (∀ Q : Set ℝ, (∀ x y : ℝ, x ≠ y → ∃ q ∈ Q, w q x ≠ w q y) ↔
      ∀ x y : ℝ, x < y → ∃ q ∈ Q, x < q ∧ q < y) ∧
    -- the same with the intervals `x ≤ q < y`, and this means that `Q` is dense in the line
    (∀ Q : Set ℝ, ((∀ x y : ℝ, x ≠ y → ∃ q ∈ Q, w q x ≠ w q y) ↔
      ∀ x y : ℝ, x < y → ∃ q ∈ Q, x ≤ q ∧ q < y) ∧
      ((∀ x y : ℝ, x ≠ y → ∃ q ∈ Q, w q x ≠ w q y) ↔ Dense Q)) ∧
    -- so a real number is determined by the set of the rational numbers below it
    Function.Injective fun x : ℝ => {q : ℚ | (q : ℝ) < x} := by
  have rat (x y : ℝ) (ne : x ≠ y) : ∃ q : ℚ, w q x ≠ w q y := by
    rcases lt_or_gt_of_ne ne with l | l
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn l
      exact ⟨q, (w_ne_iff l q).mpr ⟨h1.le, h2⟩⟩
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn l
      exact ⟨q, ((w_ne_iff l q).mpr ⟨h1.le, h2⟩).symm⟩
  have zero (q : ℝ) : w q q = 0 := ite_eq_right (lt_irrefl q)
  have one (q : ℝ) : w q (q + 1) = 1 := ite_eq_left (lt_add_one q)
  refine ⟨fun q x => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩,
    fun q => ⟨⟨monoHom (w q) (w_mono q), fun _ => rfl,
      Fin.forall_fin_two.mpr ⟨⟨q, zero q⟩, ⟨(q + 1 : ℝ), one q⟩⟩⟩, zero q, one q⟩,
    fun x y q h => w_ne_iff h q, rat, ⟨by norm_num, fun n => ?_⟩, separates_iff_open,
    fun Q => ⟨separates_iff_half_open Q, (separates_iff_open Q).trans
      ⟨dense_of_exists_between, fun h x y l => h.exists_between l⟩⟩, fun x y e => ?_⟩
  · by_contra ne
    obtain ⟨h1, h2⟩ := (w_ne_iff (by norm_num) _).mp ne
    have a : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) h1
    have b : (n : ℝ) < 1 := h2.trans (by norm_num)
    have a' : 0 < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega
  · by_contra ne
    obtain ⟨q, hq⟩ := rat x y ne
    refine hq ?_
    have k : (q : ℝ) < x ↔ (q : ℝ) < y := Set.ext_iff.mp e q
    unfold w
    simp only [k]

end Arche.Developments.EightCases.Claim9
