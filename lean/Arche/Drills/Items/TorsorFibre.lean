import Mathlib.Algebra.Torsor.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.actions.torsors.fibre-of-multiplication`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.TorsorFibre

/-- `dev.grp.actions.torsors.fibre-of-multiplication/two-calendars`. The days are any torsor for the
integers, and `d -ᵥ o` is the number that a person with the zero `o` gives to the day `d`. All days are
in one week: Wednesday, Thursday and Saturday are `2`, `3` and `5` days after Monday.
First part: Ann calls Saturday `5`. Ben calls it `2`, Ann calls Ben's zero `3`, and from Wednesday to
Saturday there are `3` days for both, from `2` to `5` and from `-1` to `2`.
Second part: the difference of the names of two days is the same for every zero, and the names
themselves are different for any two different zeros.
Third part: the week matters. If Ben's Thursday is `k` weeks later, he calls the Saturday `2 - 7k`, and
Ann calls his zero `3 + 7k`. -/
theorem two_calendars {Day : Type*} [AddTorsor ℤ Day] (mon wed thu sat : Day)
    (hw : wed = (2 : ℤ) +ᵥ mon) (ht : thu = (3 : ℤ) +ᵥ mon) (hs : sat = (5 : ℤ) +ᵥ mon) :
    (sat -ᵥ mon = (5 : ℤ) ∧
      (sat -ᵥ thu = (2 : ℤ) ∧ thu -ᵥ mon = (3 : ℤ) ∧
        (sat -ᵥ mon) - (wed -ᵥ mon) = (3 : ℤ) ∧ (sat -ᵥ thu) - (wed -ᵥ thu) = (3 : ℤ)) ∧
      wed -ᵥ mon = (2 : ℤ) ∧ wed -ᵥ thu = (-1 : ℤ)) ∧
    ((∀ o o' d d' : Day, (d' -ᵥ o : ℤ) - (d -ᵥ o) = (d' -ᵥ o') - (d -ᵥ o')) ∧
      (∀ o o' d : Day, o ≠ o' → (d -ᵥ o : ℤ) ≠ d -ᵥ o')) ∧
    (∀ (k : ℤ) (thu' : Day), thu' = (7 * k) +ᵥ thu →
      sat -ᵥ thu' = 2 - 7 * k ∧ thu' -ᵥ mon = 3 + 7 * k) := by
  subst hw ht hs
  refine ⟨?_, ⟨fun o o' d d' => ?_, fun o o' d h e => h (vsub_right_injective d e)⟩, ?_⟩
  · simp only [vadd_vsub, vadd_vsub_vadd_cancel_right]
    norm_num
  · simp
  · rintro k _ rfl
    simp only [vadd_vadd, vadd_vsub, vadd_vsub_vadd_cancel_right]
    constructor <;> ring

/-- A family of `D`-torsors: `p` reaches every point of `B`, the action of `D` on `E` stays in the
fibres of `p`, and for any two points of one fibre exactly one `d` carries the first to the second. -/
def IsFamily (D : Type*) {E B : Type*} [Group D] [MulAction D E] (p : E → B) : Prop :=
  Function.Surjective p ∧ (∀ (d : D) (x : E), p (d • x) = p x) ∧
    ∀ x y : E, p x = p y → ∃! d : D, d • x = y

/-- The sections of `p`: they choose one point in each fibre. -/
def sections {E B : Type*} (p : E → B) : Set (B → E) := {s | ∀ b, p (s b) = b}

section

variable {D E B : Type*} [Group D] [MulAction D E] {p : E → B}

/-- A family of torsors has a section. -/
theorem IsFamily.exists_section (h : IsFamily D p) : ∃ s, s ∈ sections p :=
  ⟨fun b => (h.1 b).choose, fun b => (h.1 b).choose_spec⟩

/-- Each fibre has as many points as `D`. -/
theorem IsFamily.fibre (h : IsFamily D p) (b : B) : Nat.card {x // p x = b} = Nat.card D := by
  obtain ⟨x, rfl⟩ := h.1 b
  refine (Nat.card_congr (Equiv.ofBijective (fun d : D => ⟨d • x, h.2.1 d x⟩) ⟨?_, ?_⟩)).symm
  · intro d d' e
    exact (h.2.2 x (d • x) (h.2.1 d x).symm).unique rfl (congrArg Subtype.val e).symm
  · rintro ⟨y, hy⟩
    obtain ⟨d, hd, -⟩ := h.2.2 x y hy.symm
    exact ⟨d, Subtype.ext hd⟩

/-- A section is the choice of a point in each fibre, and these choices are independent. -/
def sectionsEquiv (p : E → B) : sections p ≃ (∀ b, {x // p x = b}) where
  toFun s b := ⟨s.1 b, s.2 b⟩
  invFun c := ⟨fun b => c b, fun b => (c b).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sections that agree with `s` over `b` are the choices of a point in each of the other fibres. -/
theorem agreeing [Finite B] [DecidableEq B] (s : B → E) (hs : s ∈ sections p) (b : B) :
    Nat.card {t // t ∈ sections p ∧ t b = s b} =
      Nat.card (∀ c : {c // c ≠ b}, {x // p x = c}) := by
  refine Nat.card_congr ⟨fun t c => ⟨t.1 c, t.2.1 c⟩,
    fun f => ⟨fun c => if hc : c = b then s c else f ⟨c, hc⟩, fun c => ?_, by simp⟩, ?_, ?_⟩
  · by_cases hc : c = b
    · simpa [hc] using hs b
    · simpa [hc] using (f ⟨c, hc⟩).2
  · rintro ⟨t, ht, e⟩
    apply Subtype.ext
    funext c
    by_cases hc : c = b
    · subst hc; simp [e]
    · simp [hc]
  · intro f
    funext ⟨c, hc⟩
    apply Subtype.ext
    simp [hc]

end

/-- `dev.grp.actions.torsors.fibre-of-multiplication/three-fibres`. For every family of `D`-torsors over
`3` points, with `|D| = 4`: `E` has `12` points, there are `64` sections, and for every section `s` and
every point `b` there are `16` that agree with `s` over `b`, with `s` itself among them. Each fibre has `4`
points; the sections are the choices of one point in every fibre; and `B` has `2` points besides `b`.
Such a family exists, and it has a section. -/
theorem three_fibres :
    (∀ (D E B : Type*) [Group D] [MulAction D E] (p : E → B), IsFamily D p → Nat.card B = 3 →
      Nat.card D = 4 →
      (Nat.card E = 12 ∧ (sections p).ncard = 64 ∧
        ∀ s ∈ sections p, ∀ b, {t | t ∈ sections p ∧ t b = s b}.ncard = 16) ∧
      (∀ b, Nat.card {x // p x = b} = 4) ∧ Nonempty (sections p ≃ ∀ b, {x // p x = b}) ∧
      (∀ b : B, Nat.card {c // c ≠ b} = 2) ∧ (sections p).Nonempty) ∧
    (∃ (D E B : Type) (_ : Group D) (_ : MulAction D E) (p : E → B), IsFamily D p ∧
      Nat.card B = 3 ∧ Nat.card D = 4) := by
  classical
  constructor
  · intro D E B _ _ p h hB hD
    have : Finite B := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite B
    have fib : ∀ b, Nat.card {x // p x = b} = 4 := fun b => (h.fibre b).trans hD
    have two : ∀ b : B, Nat.card {c // c ≠ b} = 2 := by
      intro b
      rw [Nat.card_eq_fintype_card] at hB ⊢
      rw [Fintype.card_subtype_compl, hB, Fintype.card_subtype_eq]
    refine ⟨⟨?_, ?_, fun s hs b => ?_⟩, fib, ⟨sectionsEquiv p⟩, two, h.exists_section⟩
    · have : ∀ b, Finite {x // p x = b} := fun b =>
        Nat.finite_of_card_ne_zero (by rw [fib b]; decide)
      rw [← Nat.card_congr (Equiv.sigmaFiberEquiv p), Nat.card_sigma]
      simp only [fib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hB]
      rfl
    · rw [← Nat.card_coe_set_eq, Nat.card_congr (sectionsEquiv p), Nat.card_pi]
      simp only [fib, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hB]
      rfl
    · rw [← Nat.card_coe_set_eq]
      refine (agreeing s hs b).trans ?_
      rw [Nat.card_pi]
      simp only [fib, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, two]
      rfl
  · let D := Multiplicative (ZMod 4)
    let act : MulAction D (Fin 3 × D) :=
      { smul := fun d x => (x.1, d * x.2)
        one_smul := fun x => Prod.ext rfl (one_mul _)
        mul_smul := fun a b x => Prod.ext rfl (mul_assoc _ _ _) }
    refine ⟨D, Fin 3 × D, Fin 3, inferInstance, act, Prod.fst, ⟨fun b => ⟨(b, 1), rfl⟩,
      fun _ _ => rfl, ?_⟩, by simp, by simp [D]⟩
    rintro ⟨b, x⟩ ⟨_, y⟩ rfl
    refine ⟨y * x⁻¹, Prod.ext rfl (inv_mul_cancel_right y x), fun d hd => ?_⟩
    exact eq_mul_inv_of_mul_eq (congrArg Prod.snd hd)

end Arche.Drills.Items.TorsorFibre
