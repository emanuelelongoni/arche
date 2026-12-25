import Arche.Drills.Items.AllOrNone
import Arche.Lessons.First.W7Embeddings.FalseCount
import Arche.Lessons.First.W7Embeddings.Generator
import Mathlib.FieldTheory.KummerPolynomial

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.fld.embeddings.count.consistent-choices.yaml`.

`K⟮a⟯` is the smallest field that contains `K` and `a`, and `adjoin K S` the one that contains `K` and
`S`. `finrank K L` is `[L : K]`; in Mathlib it is `0` for an infinite dimension, and so is `Nat.card` of
an infinite set. `L →ₐ[K] Ω` is the set of the embeddings of `L` into `Ω` over `K`, and `L →+* Ω` the
set of all embeddings. `EgCount.L` is `ℚ(√2, √3)` inside `ℝ`, with the elements `EgCount.s2` and
`EgCount.s3`.
-/

namespace Arche.Drills.Items.ConsistentChoices

open Module IntermediateField Polynomial
open Arche.Lessons.First
open Arche.Lessons.First.W7Embeddings
open Arche.Lessons.First.W7Embeddings.SharedCount
open Arche.Lessons.First.W7Extensions.FourNumbers (sq2 sq3 root6 num)
open Arche.Drills.Items.RoomToDivide (cbrt cbrt_cube sq5 sq6)
open Arche.Drills.Items.NoPreferredRoot (s2 c2 M2 s2_sq c2_cube deg2 min_cbrt pair two_roots
  card_embeddings)

universe u v w

noncomputable section

/-! ### Which signs may be changed? -/

/-- The list `r` of real numbers, with the signs `e`. -/
def signed {n : ℕ} (r : Fin n → ℝ) (e : Fin n → ℤˣ) (i : Fin n) : ℝ := ((e i : ℤ) : ℝ) * r i

/-- The choice `e` of signs is good for the list `r`: every polynomial equation with rational
coefficients that is true for the numbers of the list stays true. -/
def Good {n : ℕ} (r : Fin n → ℝ) (e : Fin n → ℤˣ) : Prop :=
  ∀ f : MvPolynomial (Fin n) ℚ, MvPolynomial.aeval r f = 0 → MvPolynomial.aeval (signed r e) f = 0

section Signs

variable {n : ℕ} {r : Fin n → ℝ}

/-- The numbers of the list as elements of the field that they generate. -/
def gen (r : Fin n → ℝ) (i : Fin n) : adjoin ℚ (Set.range r) := ⟨r i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem ext_gen {τ τ' : adjoin ℚ (Set.range r) →ₐ[ℚ] ℂ} (h : ∀ i, τ (gen r i) = τ' (gen r i)) :
    τ = τ' := by
  refine algHom_ext_of_eq_adjoin ℚ (s := Set.range r) rfl fun x hx => ?_
  obtain ⟨i, rfl⟩ := hx
  exact h i

theorem coe_eval (r : Fin n → ℝ) (f : MvPolynomial (Fin n) ℚ) :
    ((MvPolynomial.aeval (gen r) f : adjoin ℚ (Set.range r)) : ℝ) = MvPolynomial.aeval r f :=
  (MvPolynomial.comp_aeval_apply (gen r) (adjoin ℚ (Set.range r)).val f)

/-- A choice of signs is good exactly if it belongs to an embedding of the field of the list. -/
theorem good_iff (ha : ∀ i, IsAlgebraic ℚ (r i)) (e : Fin n → ℤˣ) :
    Good r e ↔ ∃ τ : adjoin ℚ (Set.range r) →ₐ[ℚ] ℂ, ∀ i, τ (gen r i) = (signed r e i : ℝ) := by
  have real (f : MvPolynomial (Fin n) ℚ) :
      MvPolynomial.aeval (fun i => ((signed r e i : ℝ) : ℂ)) f =
        ((MvPolynomial.aeval (signed r e) f : ℝ) : ℂ) :=
    (MvPolynomial.comp_aeval_apply (signed r e) (Complex.ofRealAm.restrictScalars ℚ) f).symm
  constructor
  · intro h
    have onto : Function.Surjective (MvPolynomial.aeval (R := ℚ) (gen r)) := by
      rintro ⟨x, hx⟩
      have hx : x ∈ (adjoin ℚ (Set.range r)).toSubalgebra := hx
      rw [adjoin_toSubalgebra_of_isAlgebraic (by rintro _ ⟨i, rfl⟩; exact ha i),
        Algebra.adjoin_range_eq_range_aeval] at hx
      obtain ⟨f, hf⟩ := hx
      exact ⟨f, Subtype.ext ((coe_eval r f).trans hf)⟩
    have ker : RingHom.ker (MvPolynomial.aeval (R := ℚ) (gen r)).toRingHom ≤
        RingHom.ker (MvPolynomial.aeval (R := ℚ) fun i => ((signed r e i : ℝ) : ℂ)).toRingHom := by
      intro f hf
      have h0 : MvPolynomial.aeval r f = 0 := by
        rw [← coe_eval, show MvPolynomial.aeval (gen r) f = 0 from hf]
        rfl
      change MvPolynomial.aeval _ f = 0
      rw [real, h f h0, Complex.ofReal_zero]
    refine ⟨AlgHom.liftOfSurjective _ onto _ ker, fun i => ?_⟩
    simpa using AlgHom.liftOfSurjective_apply _ onto _ ker (MvPolynomial.X i)
  · rintro ⟨τ, hτ⟩ f hf
    have h0 : MvPolynomial.aeval (gen r) f = 0 := Subtype.ext ((coe_eval r f).trans hf)
    have := MvPolynomial.comp_aeval_apply (gen r) τ f
    rw [h0, map_zero, funext hτ, real] at this
    exact (Complex.ofReal_eq_zero.1 this.symm)

/-- For square roots of rational numbers, the number of good choices is the degree of the field. -/
theorem good_card (h0 : ∀ i, r i ≠ 0) (hq : ∀ i, ∃ q : ℚ, r i ^ 2 = q) :
    {e | Good r e}.ncard = finrank ℚ (adjoin ℚ (Set.range r)) := by
  have int (i : Fin n) : IsIntegral ℚ (r i) := by
    obtain ⟨q, h⟩ := hq i
    exact ⟨X ^ 2 - C q, monic_X_pow_sub_C q two_ne_zero, by simp [h]⟩
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range r)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact int i)
  have good := good_iff fun i => (int i).isAlgebraic
  rw [← Count.complex, Nat.card_congr (RingHom.equivRatAlgHom _ _)]
  choose t ht using fun e : {e // Good r e} => (good e.1).1 e.2
  refine Nat.card_congr (Equiv.ofBijective t ⟨fun e e' h => ?_, fun τ => ?_⟩)
  · refine Subtype.ext (funext fun i => ?_)
    have h1 := (ht e i).symm.trans ((congrArg (fun τ => τ (gen r i)) h).trans (ht e' i))
    have h2 := mul_right_cancel₀ (h0 i) (Complex.ofReal_injective h1)
    exact Units.ext (by exact_mod_cast h2)
  · have sign (i : Fin n) : ∃ ε : ℤˣ, τ (gen r i) = ((((ε : ℤ) : ℝ) * r i : ℝ) : ℂ) := by
      obtain ⟨q, h⟩ := hq i
      obtain ⟨ε, h'⟩ := EgCount.sign_of_sq (z := τ (gen r i)) (r := r i) (by
        have : gen r i ^ 2 = algebraMap ℚ _ q := Subtype.ext (by simpa [gen] using h)
        rw [← map_pow, this, AlgHom.commutes, ← Complex.ofReal_pow, h]
        simp)
      exact ⟨ε, by rw [h']; push_cast; rfl⟩
    choose e he using sign
    exact ⟨⟨e, (good e).2 ⟨τ, he⟩⟩, ext_gen fun i => (ht _ i).trans (he i).symm⟩

end Signs

/-- If `a² = p` and `b² = q`, and `p`, `q`, `pq` are not squares in `ℚ`, the degree is `4`. -/
theorem four {a b : ℝ} {p q : ℚ} (ha : a ^ 2 = p) (hb : b ^ 2 = q) (hp : ¬ IsSquare p)
    (hq : ¬ IsSquare q) (hpq : ¬ IsSquare (p * q)) : finrank ℚ (adjoin ℚ {a, b}) = 4 := by
  have ha' : a ^ 2 = algebraMap ℚ ℝ p := by simpa using ha
  have da := (OneRoot.square hp ha').2.2
  have db : finrank ℚ⟮a⟯ ℚ⟮a⟯⟮b⟯ = 2 := by
    refine (OneRoot.square (d := algebraMap ℚ ℚ⟮a⟯ q) ?_ (by simpa using hb)).2.2
    rintro ⟨z, hz⟩
    obtain ⟨x, y, h⟩ := (W7Extensions.Quadratic.mem_iff hp ha' z).1 z.2
    have h1 : (q : ℝ) = z * z := by simpa using congrArg (Subtype.val : ℚ⟮a⟯ → ℝ) hz
    rw [h] at h1
    have h2 : algebraMap ℚ ℝ (x ^ 2 + p * y ^ 2 - q) + algebraMap ℚ ℝ (2 * x * y) * a = 0 := by
      simp only [eq_ratCast] at h1 ⊢
      push_cast
      linear_combination -h1 - (y : ℝ) ^ 2 * ha
    obtain ⟨h3, h4⟩ := W7Extensions.Quadratic.coords_zero
      (W7Extensions.Quadratic.not_mem hp ha') h2
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h5 : x = 0 := by linarith
      exact hpq ⟨p * y, by rw [h5] at h3; linear_combination -p * h3⟩
    · exact hq ⟨x, by rw [h5] at h3; linear_combination -h3⟩
  have t := finrank_mul_finrank ℚ ℚ⟮a⟯ ℚ⟮a⟯⟮b⟯
  rw [da, db] at t
  rw [← adjoin_simple_adjoin_simple]
  exact t.symm

/-- Drill `dev.fld.embeddings.count.consistent-choices/good-choices-of-signs`. The numbers of good
choices are `4`, `2` and `4`. Then the explanation: in the first list all choices are good; in the
second `√8 = 2√2`, and a choice is good exactly if both signs are equal; in the third
`√6 · √10 = 2√15`, and a choice is good exactly if the third sign is the product of the first two,
which are free. For every list of square roots of rational numbers other than `0` the number of good
choices is the degree of the field that the roots generate. -/
theorem good_choices_of_signs :
    ({e | Good ![√2, √5] e}.ncard = 4 ∧ {e | Good ![√2, √8] e}.ncard = 2 ∧
      {e | Good ![√6, √10, √15] e}.ncard = 4) ∧
    (∀ e, Good ![√2, √5] e) ∧
    (√8 = 2 * √(2 : ℝ) ∧ ∀ e, Good ![√2, √8] e ↔ e 1 = e 0) ∧
    (√6 * √10 = 2 * √(15 : ℝ) ∧ ∀ e, Good ![√6, √10, √15] e ↔ e 2 = e 0 * e 1) ∧
    ∀ (n : ℕ) (r : Fin n → ℝ), (∀ i, r i ≠ 0) → (∀ i, ∃ q : ℚ, r i ^ 2 = q) →
      {e | Good r e}.ncard = finrank ℚ (adjoin ℚ (Set.range r)) := by
  have sq (k : ℕ) : √(k : ℝ) ^ 2 = ((k : ℚ) : ℝ) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg k), Rat.cast_natCast]
  have pos (k : ℕ) (h : 0 < k) : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast h)).ne'
  have p2 := pos 2 (by norm_num); have p5 := pos 5 (by norm_num); have p8 := pos 8 (by norm_num)
  have p6 := pos 6 (by norm_num); have p10 := pos 10 (by norm_num)
  have p15 := pos 15 (by norm_num)
  have q2 := sq 2; have q5 := sq 5; have q8 := sq 8; have q6 := sq 6; have q10 := sq 10
  have q15 := sq 15
  simp only [Nat.cast_ofNat] at p2 p5 p8 p6 p10 p15 q2 q5 q8 q6 q10 q15
  have e8 : √8 = 2 * √(2 : ℝ) := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have e15 : √6 * √10 = 2 * √(15 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num), show (6 * 10 : ℝ) = 2 ^ 2 * 15 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have g1 : {e | Good ![√2, √5] e}.ncard = 4 := by
    rw [good_card (by simp [Fin.forall_fin_two, p2, p5])
      (by simp only [Fin.forall_fin_two]; exact ⟨⟨_, q2⟩, ⟨_, q5⟩⟩), Matrix.range_cons,
      Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
    exact four q2 q5 (by norm_num) (by norm_num) (by norm_num)
  have g2 : {e | Good ![√2, √8] e}.ncard = 2 := by
    rw [good_card (by simp [Fin.forall_fin_two, p2, p8])
      (by simp only [Fin.forall_fin_two]; exact ⟨⟨_, q2⟩, ⟨_, q8⟩⟩), Matrix.range_cons,
      Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
    have m := mem_adjoin_simple_self ℚ √(2 : ℝ)
    have : adjoin ℚ {√2, √8} = ℚ⟮√(2 : ℝ)⟯ := by
      refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_simple_le_iff.2 (subset_adjoin ℚ _ (by simp)))
      rintro x (rfl | rfl)
      · exact m
      · rw [e8, two_mul]
        exact add_mem m m
    rw [this]
    exact (OneRoot.square (d := 2) (by norm_num) (by rw [sq2, map_ofNat])).2.2
  have g3 : {e | Good ![√6, √10, √15] e}.ncard = 4 := by
    rw [good_card (by simp [Fin.forall_fin_succ, p6, p10, p15])
      (by simp only [Fin.forall_fin_succ]; exact ⟨⟨_, q6⟩, ⟨_, q10⟩, ⟨_, q15⟩, by simp⟩)]
    have : adjoin ℚ (Set.range ![√6, √10, √15]) = adjoin ℚ {√6, √(10 : ℝ)} := by
      have m6 : √6 ∈ adjoin ℚ {√6, √(10 : ℝ)} := subset_adjoin ℚ _ (by simp)
      have m10 : √10 ∈ adjoin ℚ {√6, √(10 : ℝ)} := subset_adjoin ℚ _ (by simp)
      apply le_antisymm <;> rw [adjoin_le_iff]
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact m6
        · exact m10
        · have : √15 = √6 * √10 * algebraMap ℚ ℝ (1 / 2) := by rw [e15]; norm_num; ring
          change √15 ∈ adjoin ℚ {√6, √(10 : ℝ)}
          rw [this]
          exact mul_mem (mul_mem m6 m10) (IntermediateField.algebraMap_mem _ _)
      · rintro x (rfl | rfl)
        exacts [subset_adjoin ℚ _ ⟨0, rfl⟩, subset_adjoin ℚ _ ⟨1, rfl⟩]
    rw [this]
    exact four q6 q10 (by norm_num) (by norm_num) (by norm_num)
  -- a condition that every good choice meets, and that has the right number of solutions
  have same {n k : ℕ} {r : Fin n → ℝ} {P : (Fin n → ℤˣ) → Prop} (h : {e | Good r e}.ncard = k)
      (hP : ∀ e, Good r e → P e) (hk : {e | P e}.ncard = k) (e : Fin n → ℤˣ) : Good r e ↔ P e := by
    have : {e | Good r e} = {e | P e} :=
      Set.eq_of_subset_of_ncard_le hP (hk.trans h.symm).le (Set.toFinite _)
    exact Set.ext_iff.1 this e
  refine ⟨⟨g1, g2, g3⟩, fun e => (same (P := fun _ => True) g1 (fun _ _ => trivial) ?_ e).2 trivial,
    ⟨e8, same g2 (fun e he => ?_) ?_⟩, ⟨e15, same g3 (fun e he => ?_) ?_⟩,
    fun n r => good_card⟩
  · rw [Set.ncard_eq_toFinset_card']; decide
  · have h := he (MvPolynomial.X 1 - 2 * MvPolynomial.X 0) (by simp [e8])
    have h : ((e 1 : ℤ) : ℝ) * √8 - 2 * (((e 0 : ℤ) : ℝ) * √2) = 0 := by
      simpa [signed] using h
    rw [e8] at h
    have h : (((e 1 : ℤ) : ℝ) - ((e 0 : ℤ) : ℝ)) * (2 * √2) = 0 := by linear_combination h
    have := (mul_eq_zero.1 h).resolve_right (mul_ne_zero two_ne_zero p2)
    exact Units.ext (by exact_mod_cast sub_eq_zero.1 this)
  · rw [Set.ncard_eq_toFinset_card']; decide
  · have h := he (MvPolynomial.X 0 * MvPolynomial.X 1 - 2 * MvPolynomial.X 2) (by simp [e15])
    have h : ((e 0 : ℤ) : ℝ) * √6 * (((e 1 : ℤ) : ℝ) * √10) - 2 * (((e 2 : ℤ) : ℝ) * √15) = 0 := by
      simpa [signed] using h
    have h : (((e 2 : ℤ) : ℝ) - ((e 0 : ℤ) : ℝ) * ((e 1 : ℤ) : ℝ)) * (2 * √15) = 0 := by
      linear_combination ((e 0 : ℤ) : ℝ) * ((e 1 : ℤ) : ℝ) * e15 - h
    have := (mul_eq_zero.1 h).resolve_right (mul_ne_zero two_ne_zero p15)
    exact Units.ext (by push_cast; exact_mod_cast sub_eq_zero.1 this)
  · rw [Set.ncard_eq_toFinset_card']; decide

/-- The value of an embedding with the signs `ε`, `δ` at an element of `ℚ(√2, √3)`. -/
theorem value {τ : EgCount.L →+* ℂ} {ε δ : ℤˣ} (h2 : τ EgCount.s2 = ((ε : ℤ) : ℂ) * (√2 : ℝ))
    (h3 : τ EgCount.s3 = ((δ : ℤ) : ℂ) * (√3 : ℝ)) {a : EgCount.L} {w x y z : ℚ}
    (ha : (a : ℝ) = num w x y z) :
    τ a = (num w (x * (ε : ℤ)) (y * (δ : ℤ)) (z * ((ε : ℤ) * (δ : ℤ))) : ℝ) := by
  have : a = (w : EgCount.L) + x * EgCount.s2 + y * EgCount.s3 + z * (EgCount.s2 * EgCount.s3) :=
    Subtype.ext (by rw [ha, num, root6]; push_cast; rfl)
  rw [this]
  simp only [num, map_add, map_mul, map_ratCast, h2, h3, root6]
  push_cast
  ring

/-- Drill `dev.fld.embeddings.count.consistent-choices/image-of-a-sum`, for every embedding with
these values; there is exactly one. The number goes to `1 - √2 + √3 - √6`, and this is not one of the two
other options. Then the explanation: `√6` goes to `τ(√2) τ(√3) = -√6`, and `1` goes to `1`. -/
theorem image_of_a_sum :
    (∀ τ : EgCount.L →+* ℂ, τ EgCount.s2 = -(√2 : ℝ) → τ EgCount.s3 = (√3 : ℝ) →
      (∀ a : EgCount.L, (a : ℝ) = 1 + √2 + √3 + √6 →
        τ a = ((1 - √2 + √3 - √6 : ℝ) : ℂ) ∧ τ a ≠ ((1 - √2 + √3 + √6 : ℝ) : ℂ) ∧
        τ a ≠ ((-1 - √2 - √3 - √6 : ℝ) : ℂ)) ∧
      (∀ b : EgCount.L, (b : ℝ) = √6 →
        τ b = τ EgCount.s2 * τ EgCount.s3 ∧ τ b = -((√6 : ℝ) : ℂ)) ∧ τ 1 = 1) ∧
    (∃! τ : EgCount.L →+* ℂ, τ EgCount.s2 = -(√2 : ℝ) ∧ τ EgCount.s3 = (√3 : ℝ)) ∧
    (∃ a : EgCount.L, (a : ℝ) = 1 + √2 + √3 + √6) ∧ ∃ b : EgCount.L, (b : ℝ) = √6 := by
  have e6 : ((EgCount.s2 * EgCount.s3 : EgCount.L) : ℝ) = √6 := root6.symm
  refine ⟨fun τ h2 h3 => ⟨fun a ha => ?_, fun b hb => ?_, map_one τ⟩, ?_,
    ⟨1 + EgCount.s2 + EgCount.s3 + EgCount.s2 * EgCount.s3, by rw [root6]; rfl⟩, _, e6⟩
  · have h := value (τ := τ) (ε := -1) (δ := 1) (by simpa using h2) (by simpa using h3) (a := a)
      (w := 1) (x := 1) (y := 1) (z := 1) (by rw [ha, num]; push_cast; ring)
    have k (w x y z : ℚ) : ((num w x y z : ℝ) : ℂ) = ((w + x * √2 + y * √3 + z * √6 : ℝ) : ℂ) := rfl
    refine ⟨?_, fun h' => ?_, fun h' => ?_⟩
    · rw [h]; simp [num]; ring
    · have := Generator.compare (h.symm.trans (h'.trans (by
        rw [k 1 (-1) 1 1]; push_cast; ring)))
      norm_num at this
    · have := Generator.compare (h.symm.trans (h'.trans (by
        rw [k (-1) (-1) (-1) (-1)]; push_cast; ring)))
      norm_num at this
  · obtain rfl : b = EgCount.s2 * EgCount.s3 := Subtype.ext (hb.trans e6.symm)
    rw [map_mul, h2, h3, root6]
    exact ⟨rfl, by push_cast; ring⟩
  · obtain ⟨τ, hτ, uni⟩ := EgCount.all_signs (-1) 1
    refine ⟨τ.toRingHom, by simpa using hτ, fun τ' h => ?_⟩
    have := uni (RingHom.toRatAlgHom τ') (by simpa using h)
    exact RingHom.ext fun x => DFunLike.congr_fun this x

/-! ### Count the branches -/

/-- The different roots of `Xⁿ - a`, after `a` has been carried along by `σ`. -/
theorem card_roots_pow {M : Type u} {Ω : Type v} [Field M] [Field Ω] [DecidableEq Ω] (σ : M →+* Ω)
    {n : ℕ} (hn : 0 < n) (a : M) :
    ((X ^ n - C a : M[X]).map σ).roots.toFinset.card = {x : Ω | x ^ n = σ a}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  have h0 : (X ^ n - C a : M[X]).map σ ≠ 0 :=
    Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hn a)
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0]
  simp [sub_eq_zero]

/-- The two steps of the tree: the embeddings of `ℚ(√2, ∛2)` are the pairs of a square root and a cube
root of `2` in the target. -/
theorem tree (Ω : Type u) [Field Ω] [CharZero Ω] :
    Nat.card (adjoin ℚ {s2, c2} →+* Ω) = {x : Ω | x ^ 2 = 2}.ncard * {x : Ω | x ^ 3 = 2}.ncard := by
  classical
  have m2 := OneRoot.square FalseExtend.ns2 (s := s2) (by rw [s2_sq, map_ofNat])
  let σ : ℚ →+* Ω := algebraMap ℚ Ω
  obtain ⟨f1, h1⟩ := card_oneRoot σ m2.1.isIntegral
  have h2 (τ : Ext σ M2) : Finite (Ext τ.1 M2⟮c2⟯) ∧
      Nat.card (Ext τ.1 M2⟮c2⟯) = {x : Ω | x ^ 3 = 2}.ncard := by
    obtain ⟨f, h⟩ := card_oneRoot τ.1 min_cbrt.1.isIntegral
    refine ⟨f, ?_⟩
    rw [h, min_cbrt.2, card_roots_pow τ.1 three_pos, map_ofNat]
  have h := Count.card_eq (N := M2⟮c2⟯) σ f1 h2
  rw [h1, m2.2.1, card_roots_pow σ two_pos, map_ofNat] at h
  rw [← h, ← pair]
  exact Nat.card_congr ⟨fun τ => ⟨τ, Subsingleton.elim _ _⟩, fun τ => τ.1, fun _ => rfl, fun _ => rfl⟩

theorem ncard_two {F : Type v} [Field F] [CharZero F] {t : F} (ht : t ^ 2 = 2) :
    {x : F | x ^ 2 = 2}.ncard = 2 := two_roots ht two_ne_zero

/-- Drill `dev.fld.embeddings.count.consistent-choices/embeddings-into-three-fields`, for the real `c`
with `c³ = 2`; there is such a number. The numbers of embeddings are `6`, `2` and `0`. Then the
explanation: `[L : ℚ] = 6`; in each of the three fields `2` has two square roots; the minimal polynomial of
`c` over `ℚ(√2)` is `X³ - 2`; this has three roots in `ℂ`, one in `ℝ` and none in `ℚ(√2)`, where every
element has the degree `1` or `2`; and the number of embeddings into a field is the product of the
two numbers of roots. -/
theorem embeddings_into_three_fields :
    (∀ c : ℝ, c ^ 3 = 2 →
      (Nat.card (adjoin ℚ {s2, (c : ℂ)} →+* ℂ) = 6 ∧ Nat.card (adjoin ℚ {s2, (c : ℂ)} →+* ℝ) = 2 ∧
        IsEmpty (adjoin ℚ {s2, (c : ℂ)} →+* ℚ⟮s2⟯)) ∧
      finrank ℚ (adjoin ℚ {s2, (c : ℂ)}) = 6 ∧ minpoly ℚ⟮s2⟯ (c : ℂ) = X ^ 3 - C 2 ∧
      ∀ (Ω : Type u) [Field Ω] [CharZero Ω], Nat.card (adjoin ℚ {s2, (c : ℂ)} →+* Ω) =
        {x : Ω | x ^ 2 = 2}.ncard * {x : Ω | x ^ 3 = 2}.ncard) ∧
    (∃ c : ℝ, c ^ 3 = 2) ∧
    ({x : ℂ | x ^ 2 = 2}.ncard = 2 ∧ {x : ℝ | x ^ 2 = 2}.ncard = 2 ∧
      {x : ℚ⟮s2⟯ | x ^ 2 = 2}.ncard = 2) ∧
    ({x : ℂ | x ^ 3 = 2}.ncard = 3 ∧ {x : ℝ | x ^ 3 = 2}.ncard = 1 ∧
      ∀ x : ℚ⟮s2⟯, x ^ 3 ≠ 2) ∧
    ∀ x : ℚ⟮s2⟯, finrank ℚ ℚ⟮x⟯ = 1 ∨ finrank ℚ ℚ⟮x⟯ = 2 := by
  have t1 := ncard_two s2_sq
  have t2 := ncard_two (F := ℝ) sq2
  have t3 : {x : ℚ⟮s2⟯ | x ^ 2 = 2}.ncard = 2 :=
    ncard_two (t := ⟨s2, mem_adjoin_simple_self ℚ _⟩) (Subtype.ext s2_sq)
  have u1 : {x : ℂ | x ^ 3 = 2}.ncard = 3 := AllOrNone.card_cubes two_ne_zero
  have only {x : ℝ} (hx : x ^ 3 = 2) : x = cbrt := EgCount.real_unique hx cbrt_cube
  have u2 : {x : ℝ | x ^ 3 = 2}.ncard = 1 :=
    Set.ncard_eq_one.2 ⟨cbrt, Set.ext fun x => ⟨only, by rintro rfl; exact cbrt_cube⟩⟩
  have deg (x : ℚ⟮s2⟯) : finrank ℚ ℚ⟮x⟯ = 1 ∨ finrank ℚ ℚ⟮x⟯ = 2 :=
    (Nat.dvd_prime Nat.prime_two).1 ⟨_, (deg2.symm.trans (finrank_mul_finrank ℚ ℚ⟮x⟯ ℚ⟮s2⟯).symm)⟩
  have u3 (x : ℚ⟮s2⟯) : x ^ 3 ≠ 2 := by
    intro h
    have := (OneRoot.cubic h).2.2
    have := deg x
    omega
  refine ⟨fun c hc => ?_, ⟨cbrt, cbrt_cube⟩, ⟨t1, t2, t3⟩, ⟨u1, u2, u3⟩, deg⟩
  obtain rfl := only hc
  refine ⟨⟨by rw [tree, t1, u1], by rw [tree, t2, u2], ⟨fun τ => ?_⟩⟩,
    AllOrNone.six deg2 (OneRoot.cubic c2_cube).2.2, min_cbrt.2, fun Ω _ _ => tree Ω⟩
  refine u3 (τ ⟨c2, subset_adjoin ℚ _ (by simp)⟩) ?_
  rw [← map_pow, show (⟨c2, subset_adjoin ℚ _ (by simp)⟩ : adjoin ℚ {s2, c2}) ^ 3 = 2 from
    Subtype.ext c2_cube, map_ofNat]

/-- Drill `dev.fld.embeddings.count.consistent-choices/numbers-that-cannot-be`. If `[L : K] = 6`, there are
at most six embeddings of `L` into `Ω` over `K`, so not `7` and not `12`. The numbers `0`, `2` and `6`
occur, for `K = ℚ`, `L = ℚ(c)` with a real `c` such that `c⁶ = 2`, and `Ω = ℚ, ℝ, ℂ`; there is such a `c`.
Then the explanation: `X⁶ - 2` has no root in `ℚ`, two in `ℝ` and six in `ℂ`. -/
theorem numbers_that_cannot_be :
    (∀ (K : Type u) (L : Type v) (Ω : Type w) [Field K] [Field L] [Field Ω] [Algebra K L]
      [Algebra K Ω], finrank K L = 6 → Finite (L →ₐ[K] Ω) ∧ Nat.card (L →ₐ[K] Ω) ≤ 6 ∧
        Nat.card (L →ₐ[K] Ω) ≠ 7 ∧ Nat.card (L →ₐ[K] Ω) ≠ 12) ∧
    (∀ c : ℝ, c ^ 6 = 2 → finrank ℚ ℚ⟮c⟯ = 6 ∧ IsEmpty (ℚ⟮c⟯ →ₐ[ℚ] ℚ) ∧
      Nat.card (ℚ⟮c⟯ →ₐ[ℚ] ℝ) = 2 ∧ Nat.card (ℚ⟮c⟯ →ₐ[ℚ] ℂ) = 6) ∧
    (∃ c : ℝ, c ^ 6 = 2) ∧
    (∀ x : ℚ, x ^ 6 ≠ 2) ∧ {x : ℝ | x ^ 6 = 2}.ncard = 2 ∧ {x : ℂ | x ^ 6 = 2}.ncard = 6 := by
  have none (x : ℚ) : x ^ 6 ≠ 2 := fun h =>
    W7Extensions.SamePolynomial.no_root (x ^ 2) (by rw [← pow_mul]; exact h)
  have ex : ∃ c : ℝ, c ^ 6 = 2 := by
    refine ⟨(2 : ℝ) ^ (1 / 6 : ℝ), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have reals {c : ℝ} (hc : c ^ 6 = 2) : {x : ℝ | x ^ 6 = 2}.ncard = 2 := by
    have c0 : c ^ 2 ≠ 0 := by
      intro h
      rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, h] at hc
      norm_num at hc
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)).trans (two_roots (t := c) rfl c0)
    refine ⟨fun hx => (Odd.strictMono_pow (by decide : Odd 3)).injective ?_, fun hx => ?_⟩
    · have hx : x ^ 6 = 2 := hx
      change (x ^ 2) ^ 3 = (c ^ 2) ^ 3
      rw [← pow_mul, ← pow_mul, hx, hc]
    · have hx : x ^ 2 = c ^ 2 := hx
      change x ^ 6 = 2
      rw [show x ^ 6 = (x ^ 2) ^ 3 by ring, hx, ← pow_mul, hc]
  have key {c : ℝ} (hc : c ^ 6 = 2) : IsIntegral ℚ c ∧ minpoly ℚ c = X ^ 6 - C 2 ∧
      finrank ℚ ℚ⟮c⟯ = 6 := by
    have hm : (X ^ 6 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 (by norm_num)
    have h0 : aeval c (X ^ 6 - C 2 : ℚ[X]) = 0 := by simp [hc]
    refine ⟨⟨_, hm, h0⟩, (minpoly.eq_of_irreducible_of_monic ?_ h0 hm).symm,
      (W7Extensions.FalseFinite.finrank_root Nat.prime_two (by norm_num) (by simpa using hc)).2⟩
    exact W7Extensions.FalseFinite.irreducible_X_pow_sub Nat.prime_two (by norm_num)
  have count {c : ℝ} (hc : c ^ 6 = 2) (Ω : Type) [Field Ω] [Algebra ℚ Ω] :
      Nat.card (ℚ⟮c⟯ →ₐ[ℚ] Ω) = {x : Ω | x ^ 6 = 2}.ncard := by
    rw [card_embeddings (key hc).1, (key hc).2.1]
    congr 1
    ext x
    simp [sub_eq_zero]
  have complex {c : ℝ} (hc : c ^ 6 = 2) : Nat.card (ℚ⟮c⟯ →ₐ[ℚ] ℂ) = 6 := by
    have : FiniteDimensional ℚ ℚ⟮c⟯ := adjoin.finiteDimensional (key hc).1
    rw [← Nat.card_congr (RingHom.equivRatAlgHom _ _), Count.complex, (key hc).2.2]
  refine ⟨fun K L Ω _ _ _ _ _ h => ?_, fun c hc => ⟨(key hc).2.2, ⟨fun τ => ?_⟩, ?_, complex hc⟩, ex,
    none, reals ex.choose_spec, by rw [← count ex.choose_spec, complex ex.choose_spec]⟩
  · have : FiniteDimensional K L := .of_finrank_pos (by omega)
    obtain ⟨f, le⟩ := Count.step1 (L := L) (algebraMap K Ω)
    rw [Nat.card_congr Ext.algHom, h] at le
    exact ⟨Finite.of_equiv _ Ext.algHom, le, by omega, by omega⟩
  · refine none (τ (AdjoinSimple.gen ℚ c)) ?_
    rw [← map_pow, show (AdjoinSimple.gen ℚ c) ^ 6 = 2 from Subtype.ext hc, map_ofNat]
  · rw [count hc, reals hc]

/-! ### Where roots fall together -/

/-- Drill `dev.fld.embeddings.count.consistent-choices/one-cube-root`. `FalseCount.Base 3` is the field
of fractions of polynomials with coefficients modulo `3`, and `RatFunc.X` is the variable `t`. For
every `b` with `b³ = t`, in any extension of `K`, the three numbers are `3`, `2`, `1`; there is such a
`b`. Then the explanation: `b = (b²)² / t`, so `K(b²) = K(b)`; this has the degree `3`, and `X³ - t` is
the minimal polynomial of `b` and has no root in `K`; in `K(b)` one has `3 = 0`, and cubes of sums and
of differences may be taken term by term; `X⁶ - t² = (X² - b²)³`, its roots are `b` and `-b`, and these
are different; and `X³ - 1 = (X - 1)³`, with the only root `1`. -/
theorem one_cube_root :
    (∀ (E : Type u) [Field E] [Algebra (FalseCount.Base 3) E] (b : E),
      b ^ 3 = algebraMap (FalseCount.Base 3) E RatFunc.X →
      (finrank (FalseCount.Base 3) (FalseCount.Base 3)⟮b ^ 2⟯ = 3 ∧
        {x : (FalseCount.Base 3)⟮b⟯ |
          aeval x (X ^ 6 - C (RatFunc.X ^ 2) : (FalseCount.Base 3)[X]) = 0}.ncard = 2 ∧
        {x : (FalseCount.Base 3)⟮b⟯ | aeval x (X ^ 3 - 1 : (FalseCount.Base 3)[X]) = 0}.ncard = 1) ∧
      (b = (b ^ 2) ^ 2 / algebraMap (FalseCount.Base 3) E RatFunc.X ∧
        (FalseCount.Base 3)⟮b ^ 2⟯ = (FalseCount.Base 3)⟮b⟯ ∧
        finrank (FalseCount.Base 3) (FalseCount.Base 3)⟮b⟯ = 3 ∧
        minpoly (FalseCount.Base 3) b = X ^ 3 - C RatFunc.X) ∧
      ((3 : (FalseCount.Base 3)⟮b⟯) = 0 ∧
        ∀ x y : (FalseCount.Base 3)⟮b⟯[X], (x + y) ^ 3 = x ^ 3 + y ^ 3 ∧
          (x - y) ^ 3 = x ^ 3 - y ^ 3) ∧
      ((X ^ 6 - C (RatFunc.X ^ 2) : (FalseCount.Base 3)[X]).map
          (algebraMap _ (FalseCount.Base 3)⟮b⟯) =
          (X ^ 2 - C (AdjoinSimple.gen (FalseCount.Base 3) b ^ 2)) ^ 3 ∧
        (∀ x : (FalseCount.Base 3)⟮b⟯,
          aeval x (X ^ 6 - C (RatFunc.X ^ 2) : (FalseCount.Base 3)[X]) = 0 ↔
          x = AdjoinSimple.gen (FalseCount.Base 3) b ∨
            x = -AdjoinSimple.gen (FalseCount.Base 3) b) ∧
        AdjoinSimple.gen (FalseCount.Base 3) b ≠ -AdjoinSimple.gen (FalseCount.Base 3) b) ∧
      (X ^ 3 - 1 : (FalseCount.Base 3)⟮b⟯[X]) = (X - 1) ^ 3 ∧
      ∀ x : (FalseCount.Base 3)⟮b⟯,
        aeval x (X ^ 3 - 1 : (FalseCount.Base 3)[X]) = 0 ↔ x = 1) ∧
    (∀ x : FalseCount.Base 3, x ^ 3 ≠ RatFunc.X) ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra (FalseCount.Base 3) E) (b : E),
      b ^ 3 = algebraMap (FalseCount.Base 3) E RatFunc.X := by
  have p3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun E _ _ b hb => ?_, no_root 3, FalseCount.exists_root 3⟩
  have ch : CharP (FalseCount.Base 3)⟮b⟯ 3 :=
    charP_of_injective_algebraMap (algebraMap (FalseCount.Base 3) (FalseCount.Base 3)⟮b⟯).injective 3
  have t0 : algebraMap (FalseCount.Base 3) E RatFunc.X ≠ 0 :=
    (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  have back : b = (b ^ 2) ^ 2 / algebraMap (FalseCount.Base 3) E RatFunc.X := by
    rw [eq_div_iff t0, ← hb]
    ring
  have same : (FalseCount.Base 3)⟮b ^ 2⟯ = (FalseCount.Base 3)⟮b⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self _ b) 2))
      (adjoin_simple_le_iff.2 ?_)
    have m := mem_adjoin_simple_self (FalseCount.Base 3) (b ^ 2)
    have := div_mem (pow_mem m 2) ((FalseCount.Base 3)⟮b ^ 2⟯.algebraMap_mem RatFunc.X)
    rwa [← back] at this
  have three : (3 : (FalseCount.Base 3)⟮b⟯) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (FalseCount.Base 3)⟮b⟯ 3
  set g := AdjoinSimple.gen (FalseCount.Base 3) b with hg
  have g3 : g ^ 3 = algebraMap (FalseCount.Base 3) (FalseCount.Base 3)⟮b⟯ RatFunc.X := Subtype.ext hb
  have g0 : g ≠ 0 := by
    intro h
    rw [h, zero_pow three_ne_zero] at g3
    exact (_root_.map_ne_zero _).2 RatFunc.X_ne_zero g3.symm
  have ne : g ≠ -g := fun h => g0 (by linear_combination g * three - h)
  have six (x : (FalseCount.Base 3)⟮b⟯) :
      aeval x (X ^ 6 - C (RatFunc.X ^ 2) : (FalseCount.Base 3)[X]) = 0 ↔ x = g ∨ x = -g := by
    have : aeval x (X ^ 6 - C (RatFunc.X ^ 2) : (FalseCount.Base 3)[X]) = (x ^ 2 - g ^ 2) ^ 3 := by
      rw [sub_pow_char, map_sub, aeval_C, map_pow, map_pow, ← g3, aeval_X]
      ring
    rw [this, pow_eq_zero_iff three_ne_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  have one (x : (FalseCount.Base 3)⟮b⟯) :
      aeval x (X ^ 3 - 1 : (FalseCount.Base 3)[X]) = 0 ↔ x = 1 := by
    have : aeval x (X ^ 3 - 1 : (FalseCount.Base 3)[X]) = (x - 1) ^ 3 := by
      rw [sub_pow_char]; simp
    rw [this, pow_eq_zero_iff three_ne_zero, sub_eq_zero]
  refine ⟨⟨by rw [same, FalseCount.degree hb], ?_, ?_⟩, ⟨back, same, FalseCount.degree hb, ?_⟩,
    ⟨three, fun x y => ⟨add_pow_char x y 3, sub_pow_char x y⟩⟩, ⟨?_, six, ne⟩, ?_, one⟩
  · rw [show {x | _} = {g, -g} from Set.ext six, Set.ncard_pair ne]
  · exact Set.ncard_eq_one.2 ⟨1, Set.ext one⟩
  · exact Polynomial.map_injective _ (algebraMap (FalseCount.Base 3) E).injective
      ((FalseCount.minpoly_eq hb).trans (FalseCount.factor hb).symm)
  · rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_pow, ← g3, ← C_pow]
    ring_nf
  · rw [sub_pow_char, one_pow]

/-- Drill `dev.fld.embeddings.count.consistent-choices/where-two-is-zero`, for every field `F` with
`1 + 1 = 0`. The first and the second statement hold. The third fails for the fractions of polynomials
with coefficients modulo `2`, where the variable has no square root. The fourth is false for every
such `F`: in no extension has `X² + X + 1` a double root. Then the explanation: `2xy = 0`, and
`x² = y²` gives `(x - y)² = 0`; and if `r` and `s` are the two roots of `X² + X + 1`, then
`r + s = -1 ≠ 0`, while `r + r = 0`. -/
theorem where_two_is_zero :
    (∀ (F : Type u) [Field F], (1 : F) + 1 = 0 →
      (∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2) ∧ (∀ x y : F, x ^ 2 = y ^ 2 → x = y) ∧
      (¬ ∃ (E : Type v) (_ : Field E) (_ : Algebra F E) (r : E),
        (X - C r) ^ 2 ∣ (X ^ 2 + X + 1 : F[X]).map (algebraMap F E)) ∧
      (∀ x y : F, (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 ∧ 2 * x * y = 0) ∧
      (∀ x y : F, x ^ 2 = y ^ 2 → (x - y) ^ 2 = 0) ∧
      ∀ (E : Type v) [Field E] [Algebra F E] (r s : E),
        (X ^ 2 + X + 1 : F[X]).map (algebraMap F E) = (X - C r) * (X - C s) →
        r + s = -1 ∧ (-1 : E) ≠ 0 ∧ r + r = 0) ∧
    ∃ (F : Type) (_ : Field F), (1 : F) + 1 = 0 ∧ ∃ t : F, ¬ ∃ x : F, x ^ 2 = t := by
  refine ⟨fun F _ h => ?_, ?_⟩
  · have two (x : F) : 2 * x = 0 := by linear_combination x * h
    have sub (x y : F) (e : x ^ 2 = y ^ 2) : (x - y) ^ 2 = 0 := by
      linear_combination e + two (y ^ 2) - two (x * y)
    have sum (E : Type v) [Field E] [Algebra F E] (r s : E)
        (e : (X ^ 2 + X + 1 : F[X]).map (algebraMap F E) = (X - C r) * (X - C s)) :
        r + s = -1 ∧ (-1 : E) ≠ 0 ∧ r + r = 0 := by
      have h' : (1 : E) + 1 = 0 := by simpa using congrArg (algebraMap F E) h
      have e0 := congrArg (eval 0) e
      have e1 := congrArg (eval 1) e
      simp at e0 e1
      exact ⟨by linear_combination e1 - e0, by simp, by linear_combination r * h'⟩
    refine ⟨fun x y => by linear_combination two (x * y), fun x y e =>
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sub x y e)), ?_, fun x y =>
      ⟨by ring, by linear_combination two (x * y)⟩, sub, sum⟩
    rintro ⟨E, _, _, r, hr⟩
    have hm : ((X ^ 2 + X + 1 : F[X]).map (algebraMap F E)).Monic :=
      Monic.map _ (by monicity!)
    have hd : ((X ^ 2 + X + 1 : F[X]).map (algebraMap F E)).natDegree = 2 := by
      rw [natDegree_map]; compute_degree!
    have e := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C r).pow 2) hm hr (by
      rw [hd, natDegree_pow, natDegree_X_sub_C])
    obtain ⟨h1, h2, h3⟩ := sum E r r (by rw [e, sq])
    exact h2 (h1.symm.trans h3)
  · have p2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨RatFunc (ZMod 2), inferInstance, ?_, RatFunc.X, fun ⟨x, hx⟩ => no_root 2 x hx⟩
    have := CharP.cast_eq_zero (RatFunc (ZMod 2)) 2
    rw [one_add_one_eq_two]
    exact_mod_cast this

/-! ### From the generators to all -/

section OneGenerator

variable {K : Type u} {L : Type v} {Ω : Type w} [Field K] [Field L] [Field Ω] [Algebra K L]
  [Algebra K Ω] {a : L}

/-- Line 4: the embeddings of `L = K(a)` over `K` are the roots of the minimal polynomial. -/
theorem line_four (top : K⟮a⟯ = ⊤) (ha : IsIntegral K a) :
    (∀ τ : L →ₐ[K] Ω, aeval (τ a) (minpoly K a) = 0) ∧
    ∀ b : Ω, aeval b (minpoly K a) = 0 → ∃! τ : L →ₐ[K] Ω, τ a = b := by
  refine ⟨fun τ => by rw [aeval_algHom_apply, minpoly.aeval, map_zero], fun b hb => ?_⟩
  obtain ⟨ρ, hρ⟩ := Normal.send ha hb
  let e : L →ₐ[K] K⟮a⟯ := (AlgHom.id K L).codRestrict K⟮a⟯.toSubalgebra fun x =>
    show x ∈ K⟮a⟯ from top ▸ mem_top
  exact ⟨ρ.comp e, hρ, fun τ hτ => Generator.step1 top (hτ.trans hρ.symm)⟩

/-- So their number is the number of different roots. -/
theorem number_of_roots (top : K⟮a⟯ = ⊤) (ha : IsIntegral K a) :
    Nat.card (L →ₐ[K] Ω) = {b : Ω | aeval b (minpoly K a) = 0}.ncard := by
  obtain ⟨h1, h2⟩ := line_four (Ω := Ω) top ha
  refine Nat.card_congr (Equiv.ofBijective (fun τ : L →ₐ[K] Ω => ⟨τ a, h1 τ⟩)
    ⟨fun τ τ' h => Generator.step1 top (congrArg Subtype.val h), fun b => ?_⟩)
  obtain ⟨τ, hτ, -⟩ := h2 b.1 b.2
  exact ⟨τ, Subtype.ext hτ⟩

/-- If `a` is separable and the minimal polynomial splits, it has as many different roots as its
degree. -/
theorem separable_roots (hs : SepElt K a) (h : ((minpoly K a).map (algebraMap K Ω)).Splits) :
    {b : Ω | aeval b (minpoly K a) = 0}.ncard = (minpoly K a).natDegree := by
  classical
  obtain ⟨h1, h2⟩ := sepElt_iff.1 hs
  have h0 := minpoly.ne_zero h1.isIntegral
  have h0' : (minpoly K a).map (algebraMap K Ω) ≠ 0 := Polynomial.map_ne_zero h0
  have nd := (nodup_roots_iff_of_splits h0' h).2 ((separable_map _).2 h2)
  have e : {b : Ω | aeval b (minpoly K a) = 0} =
      (((minpoly K a).map (algebraMap K Ω)).roots.toFinset : Set Ω) := by
    ext b
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0', IsRoot, eval_map_algebraMap]
    rfl
  rw [e, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup nd, ← h.natDegree_eq_card_roots,
    natDegree_map]

end OneGenerator

/-- If `K` has the characteristic `p` and `aᵖ = t` for a `t` in `K` without a `p`-th root in `K`, the
minimal polynomial of `a` is `Xᵖ - t = (X - a)ᵖ`. -/
theorem pure {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {p : ℕ} [hp : Fact p.Prime]
    [CharP K p] {a : L} {t : K} (ha : a ^ p = algebraMap K L t) (ht : ∀ s : K, s ^ p ≠ t) :
    IsIntegral K a ∧ minpoly K a = X ^ p - C t ∧
      (minpoly K a).map (algebraMap K L) = (X - C a) ^ p ∧ finrank K K⟮a⟯ = p := by
  have hm : (X ^ p - C t : K[X]).Monic := monic_X_pow_sub_C t hp.out.ne_zero
  have h0 : aeval a (X ^ p - C t : K[X]) = 0 := by simp [ha]
  have e : minpoly K a = X ^ p - C t :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hp.out ht) h0 hm).symm
  have ch : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  refine ⟨⟨_, hm, h0⟩, e, ?_, ?_⟩
  · rw [e, sub_pow_char, ← C_pow, ha]
    simp
  · rw [adjoin.finrank ⟨_, hm, h0⟩, e, natDegree_X_pow_sub_C]

/-- Then it has at most one root in every extension of `K`. -/
theorem pure_root {K : Type u} {Ω : Type w} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] {t : K} {x y : Ω} (hx : aeval x (X ^ p - C t : K[X]) = 0)
    (hy : aeval y (X ^ p - C t : K[X]) = 0) : x = y := by
  have ch : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hx : x ^ p = algebraMap K Ω t := by simpa [sub_eq_zero] using hx
  have hy : y ^ p = algebraMap K Ω t := by simpa [sub_eq_zero] using hy
  have : (x - y) ^ p = 0 := by rw [sub_pow_char, hx, hy, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff hp.out.ne_zero |>.1 this)

/-- Drill `dev.fld.embeddings.count.consistent-choices/n-roots-fault`. For every `L = K(a)` of finite
degree `n` the lines 1, 2 and 4 are true, and with `n` different roots in `Ω` there are `n` embeddings.
Line 3 does not follow, and the claim is false: for every prime number `p` there is such an extension
of degree `p` whose minimal polynomial has one root in every `Ω` over which it splits, and which never
has `p` embeddings. Then the explanation: if `K` has the characteristic `p` and `aᵖ = t` for a `t` in `K`
without a `p`-th root in `K`, then `m = Xᵖ - t = (X - a)ᵖ`, and `a` is the only root; and if `a` is
separable over `K`, line 3 and the claim are true. -/
theorem n_roots_fault :
    (∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (a : L) (n : ℕ), K⟮a⟯ = ⊤ →
      0 < n → finrank K L = n →
      (minpoly K a).natDegree = n ∧
      (∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω), ((minpoly K a).map (algebraMap K Ω)).Splits ∧
        ((minpoly K a).map (algebraMap K Ω)).roots.card = n) ∧
      (∀ (Ω : Type w) [Field Ω] [Algebra K Ω],
        (∀ τ : L →ₐ[K] Ω, aeval (τ a) (minpoly K a) = 0) ∧
        (∀ b : Ω, aeval b (minpoly K a) = 0 → ∃! τ : L →ₐ[K] Ω, τ a = b) ∧
        ({b : Ω | aeval b (minpoly K a) = 0}.ncard = n → Nat.card (L →ₐ[K] Ω) = n)) ∧
      (SepElt K a →
        (∀ (Ω : Type w) [Field Ω] [Algebra K Ω], ((minpoly K a).map (algebraMap K Ω)).Splits →
          {b : Ω | aeval b (minpoly K a) = 0}.ncard = n) ∧
        ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω), Nat.card (L →ₐ[K] Ω) = n)) ∧
    (∀ p : ℕ, p.Prime → ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L) (a : L),
      K⟮a⟯ = ⊤ ∧ finrank K L = p ∧ ∀ (Ω : Type w) [Field Ω] [Algebra K Ω],
        (((minpoly K a).map (algebraMap K Ω)).Splits →
          {b : Ω | aeval b (minpoly K a) = 0}.ncard = 1) ∧ Nat.card (L →ₐ[K] Ω) ≠ p) ∧
    ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (p : ℕ) [CharP K p] (a : L) (t : K),
      p.Prime → a ^ p = algebraMap K L t → (∀ s : K, s ^ p ≠ t) →
      minpoly K a = X ^ p - C t ∧ (minpoly K a).map (algebraMap K L) = (X - C a) ^ p ∧
      (∀ b : L, aeval b (minpoly K a) = 0 ↔ b = a) ∧
      ∀ (Ω : Type w) [Field Ω] [Algebra K Ω] (x y : Ω), aeval x (minpoly K a) = 0 →
        aeval y (minpoly K a) = 0 → x = y := by
  refine ⟨fun K L _ _ _ a n top pos d => ?_, fun p hp => ?_, fun K L _ _ _ p _ a t hp ha ht => ?_⟩
  · have fin : FiniteDimensional K L := .of_finrank_pos (d ▸ pos)
    have int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
    have dn : (minpoly K a).natDegree = n := by
      rw [← adjoin.finrank int, top, finrank_top', d]
    have sp := SplittingField.splits (minpoly K a)
    refine ⟨dn, ⟨(minpoly K a).SplittingField, inferInstance, inferInstance, sp, ?_⟩,
      fun Ω _ _ => ?_, fun hs => ⟨fun Ω _ _ h => (separable_roots hs h).trans dn, ?_⟩⟩
    · rw [← sp.natDegree_eq_card_roots, natDegree_map, dn]
    · obtain ⟨h1, h2⟩ := line_four (Ω := Ω) top int
      exact ⟨h1, h2, fun h => (number_of_roots top int).trans h⟩
    · exact ⟨(minpoly K a).SplittingField, inferInstance, inferInstance,
        (number_of_roots top int).trans ((separable_roots hs sp).trans dn)⟩
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨E, _, _, b, hb⟩ := FalseCount.exists_root p
    let F := (FalseCount.Base p)⟮b⟯
    let g : F := AdjoinSimple.gen (FalseCount.Base p) b
    have hg : g ^ p = algebraMap (FalseCount.Base p) F RatFunc.X := Subtype.ext hb
    obtain ⟨int, e, -, -⟩ := pure hg (no_root p)
    have top : (FalseCount.Base p)⟮g⟯ = ⊤ := adjoin_top _ (by simp [g])
    have few (Ω : Type w) [Field Ω] [Algebra (FalseCount.Base p) Ω] :
        {b : Ω | aeval b (minpoly (FalseCount.Base p) g) = 0}.Subsingleton := by
      intro x hx y hy
      rw [e] at hx hy
      exact pure_root hx hy
    refine ⟨_, F, inferInstance, inferInstance, inferInstance, g, top, FalseCount.degree hb,
      fun Ω _ _ => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨x, hx⟩ := h.exists_eval_eq_zero (by
        rw [e, degree_map, degree_X_pow_sub_C hp.pos]
        exact_mod_cast hp.ne_zero)
      rw [eval_map_algebraMap] at hx
      exact Set.ncard_eq_one.2 ⟨x, (few Ω).eq_singleton_of_mem hx⟩
    · rw [number_of_roots top int]
      have := (few Ω).finite.to_subtype
      exact ((Set.ncard_le_one_iff_subsingleton.2 (few Ω)).trans_lt hp.one_lt).ne
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨-, e, e', -⟩ := pure ha ht
    refine ⟨e, e', fun b => ?_, fun Ω _ _ x y hx hy => ?_⟩
    · rw [← eval_map_algebraMap, e', eval_pow, pow_eq_zero_iff hp.ne_zero]
      simp [sub_eq_zero]
    · rw [e] at hx hy
      exact pure_root hx hy

/-- Drill `dev.fld.embeddings.count.consistent-choices/separable-together`, for all `a`, `b` in any
extension of any field `K` that are separable over `K`. The element `a² + ab + b³` is separable over `K`.
Then the explanation: it lies in `K(a, b)`; this extension has the full number of embeddings over `K` into some
field `Ω`; and every element of it is separable over `K`. -/
theorem separable_together (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] (a b : E)
    (ha : SepElt K a) (hb : SepElt K b) :
    SepElt K (a ^ 2 + a * b + b ^ 3) ∧ a ^ 2 + a * b + b ^ 3 ∈ K⟮a, b⟯ ∧
    (FiniteDimensional K K⟮a, b⟯ ∧ ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω),
      Nat.card (K⟮a, b⟯ →ₐ[K] Ω) = finrank K K⟮a, b⟯) ∧
    ∀ c ∈ K⟮a, b⟯, SepElt K c := by
  have down (x : K⟮a, b⟯) : SepElt K x ↔ SepElt K (x : E) := by
    rw [SepElt, SepElt, minpoly_eq]
    exact and_congr_left fun _ => (isAlgebraic_algebraMap_iff (algebraMap K⟮a, b⟯ E).injective).symm
  have ma : a ∈ K⟮a, b⟯ := subset_adjoin K _ (by simp)
  have mb : b ∈ K⟮a, b⟯ := subset_adjoin K _ (by simp)
  have fin : FiniteDimensional K K⟮a, b⟯ := finiteDimensional_adjoin (by
    rintro x (rfl | rfl)
    exacts [ha.1.isIntegral, hb.1.isIntegral])
  let g : Fin 2 → K⟮a, b⟯ := ![⟨a, ma⟩, ⟨b, mb⟩]
  have top : adjoin K (Set.range g) = ⊤ := adjoin_top _ (by
    rw [← Set.range_comp]
    ext x
    simp [g, Fin.exists_fin_two, eq_comm])
  have sep (i : Fin 2) : SepElt K (g i) := by
    fin_cases i
    exacts [(down ⟨a, ma⟩).2 ha, (down ⟨b, mb⟩).2 hb]
  let f : K[X] := minpoly K (g 0) * minpoly K (g 1)
  have h0 (i : Fin 2) : minpoly K (g i) ≠ 0 := minpoly.ne_zero (sep i).1.isIntegral
  have sp : (f.map (algebraMap K f.SplittingField)).Splits := SplittingField.splits f
  have hf : f.map (algebraMap K f.SplittingField) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero (h0 0) (h0 1))
  have count := Count.step3 (algebraMap K f.SplittingField) g top (by
    simp only [Fin.forall_fin_two]
    exact ⟨sp.of_dvd hf (Polynomial.map_dvd _ (dvd_mul_right _ _)),
      sp.of_dvd hf (Polynomial.map_dvd _ (dvd_mul_left _ _))⟩) sep
  have all (c : E) (hc : c ∈ K⟮a, b⟯) : SepElt K c := (down ⟨c, hc⟩).1 (Count.step2 _ count ⟨c, hc⟩)
  have mem : a ^ 2 + a * b + b ^ 3 ∈ K⟮a, b⟯ :=
    add_mem (add_mem (pow_mem ma 2) (mul_mem ma mb)) (pow_mem mb 3)
  exact ⟨all _ mem, mem, ⟨fin, f.SplittingField, inferInstance, inferInstance,
    (Nat.card_congr Ext.algHom).symm.trans count⟩, all⟩

/-! ### How many values? -/

/-- The values of the element `w + x√2 + y√3 + z√6`, one for each choice of two signs. -/
theorem values {a : EgCount.L} {w x y z : ℚ} (ha : (a : ℝ) = num w x y z) :
    (Set.range fun τ : EgCount.L →+* ℂ => τ a) = Set.range fun e : ℤˣ × ℤˣ =>
      ((num w (x * (e.1 : ℤ)) (y * (e.2 : ℤ)) (z * ((e.1 : ℤ) * (e.2 : ℤ))) : ℝ) : ℂ) := by
  ext c
  constructor
  · rintro ⟨τ, rfl⟩
    obtain ⟨e, h2, h3⟩ := EgCount.signs (RingHom.toRatAlgHom τ)
    exact ⟨e, (value (τ := τ) h2 h3 ha).symm⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨τ, ⟨h2, h3⟩, -⟩ := EgCount.all_signs e.1 e.2
    exact ⟨τ.toRingHom, value (τ := τ.toRingHom) h2 h3 ha⟩

/-- If only the sign of `√6` matters, the values are `w ± z√6`. -/
theorem two_values {a : EgCount.L} {w z : ℚ} (ha : (a : ℝ) = num w 0 0 z) :
    (Set.range fun τ : EgCount.L →+* ℂ => τ a) =
      {((num w 0 0 z : ℝ) : ℂ), ((num w 0 0 (-z) : ℝ) : ℂ)} := by
  rw [values ha]
  ext c
  constructor
  · rintro ⟨⟨ε, δ⟩, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp
  · rintro (rfl | rfl)
    · exact ⟨(1, 1), by simp⟩
    · exact ⟨(1, -1), by simp⟩

/-- Drill `dev.fld.embeddings.count.consistent-choices/number-of-values`. The field `ℚ(√2, √3)` has four
embeddings into `ℂ`; its elements `a`, `b`, `c`, `d` that are equal to the four given numbers take `2`, `4`, `2`
and `1` different values; there are such elements. Then the explanation: `(√2 + √3)² = 5 + 2√6`; the
values of the first are `1 ± √6` and those of the third `5 ± 2√6`; those of the second are
`ε√2 + δ√3 + εδ√6` with signs `ε`, `δ`, which are different; `√2`, `√3`, `√6` are linearly independent over `ℚ`;
and the last element is `-1`. -/
theorem number_of_values :
    Nat.card (EgCount.L →+* ℂ) = 4 ∧
    (∀ a b c d : EgCount.L, (a : ℝ) = 1 + √6 → (b : ℝ) = √2 + √3 + √6 → (c : ℝ) = (√2 + √3) ^ 2 →
      (d : ℝ) = (1 + √2) * (1 - √2) →
      ((Set.range fun τ : EgCount.L →+* ℂ => τ a).ncard = 2 ∧
        (Set.range fun τ : EgCount.L →+* ℂ => τ b).ncard = 4 ∧
        (Set.range fun τ : EgCount.L →+* ℂ => τ c).ncard = 2 ∧
        (Set.range fun τ : EgCount.L →+* ℂ => τ d).ncard = 1) ∧
      (Set.range fun τ : EgCount.L →+* ℂ => τ a) =
        {((1 + √6 : ℝ) : ℂ), ((1 - √6 : ℝ) : ℂ)} ∧
      ((Set.range fun τ : EgCount.L →+* ℂ => τ b) = Set.range fun e : ℤˣ × ℤˣ =>
        (((e.1 : ℤ) * √2 + (e.2 : ℤ) * √3 + (e.1 : ℤ) * (e.2 : ℤ) * √6 : ℝ) : ℂ)) ∧
      (Set.range fun τ : EgCount.L →+* ℂ => τ c) =
        {((5 + 2 * √6 : ℝ) : ℂ), ((5 - 2 * √6 : ℝ) : ℂ)} ∧ d = -1) ∧
    (∃ a b c d : EgCount.L, (a : ℝ) = 1 + √6 ∧ (b : ℝ) = √2 + √3 + √6 ∧ (c : ℝ) = (√2 + √3) ^ 2 ∧
      (d : ℝ) = (1 + √2) * (1 - √2)) ∧
    (Function.Injective fun e : ℤˣ × ℤˣ =>
      ((e.1 : ℤ) * √2 + (e.2 : ℤ) * √3 + (e.1 : ℤ) * (e.2 : ℤ) * √6 : ℝ)) ∧
    (√2 + √3) ^ 2 = 5 + 2 * √(6 : ℝ) ∧ (1 + √2) * (1 - √2) = (-1 : ℝ) ∧
    ∀ x y z : ℚ, x * √2 + y * √3 + z * √6 = (0 : ℝ) → x = 0 ∧ y = 0 ∧ z = 0 := by
  have e5 : (√2 + √3) ^ 2 = 5 + 2 * √(6 : ℝ) := by
    rw [root6]; linear_combination sq2 + sq3
  have e1 : (1 + √2) * (1 - √2) = (-1 : ℝ) := by linear_combination -sq2
  have indep (x y z : ℚ) (h : x * √2 + y * √3 + z * √6 = (0 : ℝ)) : x = 0 ∧ y = 0 ∧ z = 0 :=
    (W7Extensions.FourNumbers.compare (w := 0) (x := x) (y := y) (z := z)
      (by rw [num]; push_cast; linear_combination h)).2
  have inj : Function.Injective fun e : ℤˣ × ℤˣ =>
      ((e.1 : ℤ) * √2 + (e.2 : ℤ) * √3 + (e.1 : ℤ) * (e.2 : ℤ) * √6 : ℝ) := by
    rintro ⟨ε, δ⟩ ⟨ε', δ'⟩ h
    have h : ((ε : ℤ) * √2 + (δ : ℤ) * √3 + (ε : ℤ) * (δ : ℤ) * √6 : ℝ) =
      (ε' : ℤ) * √2 + (δ' : ℤ) * √3 + (ε' : ℤ) * (δ' : ℤ) * √6 := h
    obtain ⟨h1, h2, -⟩ := indep ((ε : ℤ) - (ε' : ℤ)) ((δ : ℤ) - (δ' : ℤ))
      ((ε : ℤ) * (δ : ℤ) - (ε' : ℤ) * (δ' : ℤ)) (by push_cast; linear_combination h)
    exact Prod.ext (Generator.sign_ext (sub_eq_zero.1 h1)) (Generator.sign_ext (sub_eq_zero.1 h2))
  have six : (√6 : ℝ) = ((EgCount.s2 * EgCount.s3 : EgCount.L) : ℝ) := root6
  refine ⟨by rw [Count.complex, EgCount.degree_L], fun a b c d ha hb hc hd => ?_,
    ⟨1 + EgCount.s2 * EgCount.s3, EgCount.s2 + EgCount.s3 + EgCount.s2 * EgCount.s3,
      (EgCount.s2 + EgCount.s3) ^ 2, (1 + EgCount.s2) * (1 - EgCount.s2),
      by rw [six]; rfl, by rw [six]; rfl, rfl, rfl⟩, inj, e5, e1, indep⟩
  have hd : d = -1 := Subtype.ext (hd.trans e1)
  have va := two_values (a := a) (w := 1) (z := 1) (by rw [ha, num]; push_cast; ring)
  have vc := two_values (a := c) (w := 5) (z := 2) (by rw [hc, e5, num]; push_cast; ring)
  have vb := values (a := b) (w := 0) (x := 1) (y := 1) (z := 1) (by
    rw [hb, num]; push_cast; ring)
  have vb' : (Set.range fun τ : EgCount.L →+* ℂ => τ b) = Set.range fun e : ℤˣ × ℤˣ =>
      (((e.1 : ℤ) * √2 + (e.2 : ℤ) * √3 + (e.1 : ℤ) * (e.2 : ℤ) * √6 : ℝ) : ℂ) := by
    rw [vb]
    congr 1
    funext e
    rw [num]
    push_cast
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, vb', ?_, hd⟩
  · rw [va, Set.ncard_pair fun h => by have := (Generator.compare h).2.2.2; norm_num at this]
  · rw [vb']
    refine (Nat.card_range_of_injective fun e e' h => inj (Complex.ofReal_injective h)).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide
  · rw [vc, Set.ncard_pair fun h => by have := (Generator.compare h).2.2.2; norm_num at this]
  · rw [hd]
    simp only [map_neg, map_one]
    obtain ⟨τ, -⟩ := EgCount.all_signs 1 1
    have : Nonempty (EgCount.L →+* ℂ) := ⟨τ.toRingHom⟩
    rw [Set.range_const, Set.ncard_singleton]
  · rw [va]
    congr 3 <;> · rw [num]; push_cast; ring
  · rw [vc]
    congr 3 <;> · rw [num]; push_cast; ring

end

end Arche.Drills.Items.ConsistentChoices
