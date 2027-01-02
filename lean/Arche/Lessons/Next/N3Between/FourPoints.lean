import Arche.Lessons.Galois.SixFunctions
import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

/-!
Certificate for `fld.between.four-points.proof`.

The projective line over `F` is Mathlib's `ℙ F (Fin 2 → F)`, and a projective map is `pmap T` for a
linear bijection `T`. The cross-ratio is the one of `Arche.Lessons.First.G1Infinity.CrossRatio`: four
points `K a`, `K b`, `K (a + b)`, `K (t a + b)` have the cross-ratio `t`. This is the value at the
fourth point of the projective map that carries the first three to `∞`, `0`, `1`.
-/

namespace Arche.Lessons.Next.N3Between.FourPoints

open Polynomial Module
open scoped LinearAlgebra.Projectivization OnePoint
open Arche.Lessons.First.G1Infinity.CrossRatio

/-- `j(t) = (t² - t + 1)³ / (t² (t - 1)²)`. -/
def j {K : Type*} [Field K] (t : K) : K := (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)

/-- The six values `g₁(t), …, g₆(t)`. -/
def six {K : Type*} [Field K] (t : K) : Fin 6 → K :=
  ![t, 1 - t, 1 / t, 1 / (1 - t), (t - 1) / t, t / (t - 1)]

section Identity
variable {k : Type*} [Field k]

local notation "x" => (RatFunc.X : RatFunc k)

theorem x_ne : x ≠ 0 := RatFunc.X_ne_zero

/-- A polynomial that is not `0` does not vanish at `x`. -/
theorem aeval_ne {p : k[X]} (hp : p ≠ 0) : aeval x p ≠ 0 := by
  rw [RatFunc.aeval_X_left_eq_algebraMap]
  exact RatFunc.algebraMap_ne_zero hp

theorem x_sub_one : x - 1 ≠ 0 := by
  simpa using aeval_ne (k := k) (X_sub_C_ne_zero 1)

/-- Step 1: `j(gᵢ(x)) = j(x)`, from the two generators `x ↦ 1 - x` and `x ↦ 1/x`. -/
theorem j_six (i : Fin 6) : j (six x i) = j x := by
  have hx := x_ne (k := k)
  have hy := x_sub_one (k := k)
  have inv : ∀ t : RatFunc k, t ≠ 0 → t - 1 ≠ 0 → j (1 - t) = j t ∧ j (1 / t) = j t :=
    Galois.SixFunctions.invariant
  have h1 : 1 - x ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hy).symm
  have h2 : (x - 1) / x ≠ 0 := div_ne_zero hy hx
  have h3 : (x - 1) / x - 1 ≠ 0 := by rw [div_sub_one hx]; simp [hx]
  have h4 : 1 / x - 1 ≠ 0 := by rw [div_sub_one hx]; exact div_ne_zero h1 hx
  have e4 : j ((x - 1) / x) = j x := by
    rw [← one_sub_div hx, (inv _ (one_div_ne_zero hx) h4).1, (inv _ hx hy).2]
  fin_cases i
  · rfl
  · exact (inv _ hx hy).1
  · exact (inv _ hx hy).2
  · exact ((inv _ h1 (by simpa using hx)).2).trans (inv _ hx hy).1
  · exact e4
  · have := (inv _ h2 h3).2.trans e4
    rwa [one_div_div] at this

/-- Step 1: the six functions are different, over every field `k`. -/
theorem six_injective : Function.Injective (six x) := by
  have hx := x_ne (k := k)
  have hy := x_sub_one (k := k)
  have h1 : 1 - x ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hy).symm
  have hne (p : k[X]) (n : ℕ) (hp : p.coeff n ≠ 0) : aeval x p ≠ 0 :=
    aeval_ne fun h => hp (by rw [h, coeff_zero])
  -- the four polynomials that decide the fifteen comparisons
  have c2 : RatFunc.C (2 : k) = 2 := map_ofNat _ 2
  have n1 : 2 * x - 1 ≠ 0 := by
    have := hne (C 2 * X - 1) 0 (by simp)
    simpa [c2] using this
  have n2 : x + 1 ≠ 0 := by
    have := hne (X + 1) 0 (by simp)
    simpa using this
  have n3 : x ^ 2 - x + 1 ≠ 0 := by
    have := hne (X ^ 2 - X + 1) 0 (by simp)
    simpa using this
  have n4 : x - 2 ≠ 0 := by
    have := hne (X - C 2) 1 (by simp)
    simpa [c2] using this
  have key : ∀ a b : Fin 6, a < b → six x a ≠ six x b := by
    intro a b hab h
    fin_cases a <;> fin_cases b <;>
      try exact absurd hab (by decide)
    all_goals simp only [six, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at h
    · exact n1 (by linear_combination h)
    · rw [eq_div_iff hx] at h
      exact mul_ne_zero hy n2 (by linear_combination h)
    · rw [eq_div_iff h1] at h
      exact n3 (by linear_combination -h)
    · rw [eq_div_iff hx] at h
      exact n3 (by linear_combination h)
    · rw [eq_div_iff hy] at h
      exact mul_ne_zero hx n4 (by linear_combination h)
    · rw [eq_div_iff hx] at h
      exact n3 (by linear_combination -h)
    · rw [eq_div_iff h1] at h
      exact mul_ne_zero hx n4 (by linear_combination h)
    · rw [eq_div_iff hx] at h
      exact mul_ne_zero hy n2 (by linear_combination -h)
    · rw [eq_div_iff hy] at h
      exact n3 (by linear_combination -h)
    · rw [div_eq_div_iff hx h1] at h
      exact n1 (by linear_combination -h)
    · rw [div_eq_div_iff hx hx] at h
      exact mul_ne_zero hx n4 (by linear_combination -h)
    · rw [div_eq_div_iff hx hy] at h
      exact n3 (by linear_combination -h)
    · rw [div_eq_div_iff h1 hx] at h
      exact n3 (by linear_combination h)
    · rw [div_eq_div_iff h1 hy] at h
      exact mul_ne_zero hy n2 (by linear_combination h)
    · rw [div_eq_div_iff hx hy] at h
      exact n1 (by linear_combination -h)
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hab
  exacts [absurd h (key _ _ hab), hab, absurd h.symm (key _ _ hab)]

/-- Step 1: the identity in `k(x)[T]`. Both sides are monic of degree `6`, and the six different
functions `gᵢ(x)` are roots of the left side. -/
theorem identity : ((X ^ 2 - X + 1) ^ 3 - C (j x) * (X ^ 2 * (X - 1) ^ 2) : (RatFunc k)[X]) =
    ∏ i, (X - C (six x i)) := by
  set P : (RatFunc k)[X] := (X ^ 2 - X + 1) ^ 3 - C (j x) * (X ^ 2 * (X - 1) ^ 2) with hP
  have hm : P.Monic := by rw [hP]; monicity!
  have hd : P.natDegree = 6 := by rw [hP]; compute_degree!
  have hx := x_ne (k := k)
  have hy := x_sub_one (k := k)
  have h1 : 1 - x ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hy).symm
  have root : ∀ i, P.IsRoot (six x i) := by
    intro i
    have h0 : six x i ≠ 0 ∧ six x i - 1 ≠ 0 := by
      fin_cases i
      · exact ⟨hx, hy⟩
      · exact ⟨h1, by simpa [six] using hx⟩
      · exact ⟨one_div_ne_zero hx, by
          change 1 / x - 1 ≠ 0
          rw [div_sub_one hx]; exact div_ne_zero h1 hx⟩
      · exact ⟨one_div_ne_zero h1, by
          change 1 / (1 - x) - 1 ≠ 0
          rw [div_sub_one h1]; exact div_ne_zero (by simpa using hx) h1⟩
      · exact ⟨div_ne_zero hy hx, by
          change (x - 1) / x - 1 ≠ 0
          rw [div_sub_one hx]; exact div_ne_zero (by simp) hx⟩
      · exact ⟨div_ne_zero hx hy, by
          change x / (x - 1) - 1 ≠ 0
          rw [div_sub_one hy]; exact div_ne_zero (by simp) hy⟩
    rw [IsRoot.def, hP, ← j_six i]
    simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_C]
    rw [j, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 h0.1) (pow_ne_zero 2 h0.2)), sub_self]
  have dvd : (∏ i, (X - C (six x i))) ∣ P :=
    Finset.prod_dvd_of_coprime (fun a _ b _ hab => pairwise_coprime_X_sub_C six_injective hab)
      fun i _ => dvd_iff_isRoot.2 (root i)
  have hm' : (∏ i, (X - C (six x i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hd' : (∏ i, (X - C (six x i))).natDegree = 6 := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  exact (eq_of_monic_of_dvd_of_natDegree_le hm' hm dvd (by rw [hd, hd']))

/-- The identity, multiplied by the denominators: products of powers of `x` and `x - 1`. It holds for
polynomials in `T` with coefficients in `k[x]`. -/
theorem identity_cleared :
    (C (X ^ 2 * (X - 1) ^ 2) * (X ^ 2 - X + 1) ^ 3 -
        C ((X ^ 2 - X + 1) ^ 3) * (X ^ 2 * (X - 1) ^ 2) : k[X][X]) =
      -((X - C X) * (X - C (1 - X)) * (C X * X - 1) * (C (1 - X) * X - 1) *
        (C X * X - C (X - 1)) * (C (X - 1) * X - C X)) := by
  apply map_injective (algebraMap k[X] (RatFunc k)) (RatFunc.algebraMap_injective k)
  have hx := x_ne (k := k)
  have hy := x_sub_one (k := k)
  have h1 : 1 - x ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hy).symm
  have lin : ∀ n d : RatFunc k, d ≠ 0 → (C d * X - C n : (RatFunc k)[X]) = C d * (X - C (n / d)) := by
    intro n d hd
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hd]
  have l1 := lin 1 x hx
  have l2 := lin 1 (1 - x) h1
  have l3 := lin (x - 1) x hx
  have l4 := lin x (x - 1) hy
  have hj : (C ((x ^ 2 - x + 1) ^ 3) : (RatFunc k)[X]) = C (x ^ 2 * (x - 1) ^ 2) * C (j x) := by
    rw [← C_mul, j, mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hy))]
  have id := identity (k := k)
  rw [Fin.prod_univ_six] at id
  simp only [six, Matrix.cons_val] at id
  have hX : algebraMap k[X] (RatFunc k) X = x := RatFunc.algebraMap_X
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_neg, Polynomial.map_one, map_X, map_C, map_sub (algebraMap k[X] (RatFunc k)),
    map_mul (algebraMap k[X] (RatFunc k)), map_pow (algebraMap k[X] (RatFunc k)),
    map_add (algebraMap k[X] (RatFunc k)), map_one (algebraMap k[X] (RatFunc k)), hX]
  rw [C_1] at l1 l2
  rw [hj, l1, l2, l3, l4, mul_assoc (C _) (C _), ← mul_sub, id]
  have e : (C (x ^ 2 * (x - 1) ^ 2) : (RatFunc k)[X]) = -(C x * C (1 - x) * C x * C (x - 1)) := by
    simp only [← C_mul, ← C_neg]
    congr 1; ring
  rw [e]
  ring

end Identity

section Values
variable {F : Type*} [Field F]

/-- Step 2: we put `λ = l` for `x` and `μ = m` for `T`. The coefficients come from the smallest
subfield of `F`. -/
theorem identity_values {l : F} (hl : l ≠ 0) (hl1 : l ≠ 1) (m : F) :
    (m ^ 2 - m + 1) ^ 3 - j l * (m ^ 2 * (m - 1) ^ 2) = ∏ i, (m - six l i) := by
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 hl1
  have h1' : 1 - l ≠ 0 := sub_ne_zero.2 hl1.symm
  have D := congrArg (eval₂ (eval₂RingHom (⊥ : Subfield F).subtype l) m)
    (identity_cleared (k := (⊥ : Subfield F)))
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_add, eval₂_neg, eval₂_one, eval₂_X, eval₂_C,
    coe_eval₂RingHom] at D
  have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 2 h1)
  apply mul_left_cancel₀ hd
  have L : l ^ 2 * (l - 1) ^ 2 * ((m ^ 2 - m + 1) ^ 3 - j l * (m ^ 2 * (m - 1) ^ 2)) =
      l ^ 2 * (l - 1) ^ 2 * (m ^ 2 - m + 1) ^ 3 - (l ^ 2 - l + 1) ^ 3 * (m ^ 2 * (m - 1) ^ 2) := by
    rw [mul_sub, ← mul_assoc _ (j l), j, mul_div_cancel₀ _ hd]
  have lin : ∀ n d : F, d ≠ 0 → d * m - n = d * (m - n / d) := by
    intro n d hd
    rw [mul_sub, mul_div_cancel₀ _ hd]
  rw [L, D, lin 1 l hl, lin 1 (1 - l) h1', lin (l - 1) l hl, lin l (l - 1) h1, Fin.prod_univ_six]
  simp only [six, Matrix.cons_val]
  ring

/-- Step 2, part (a). We divide by `μ² (μ - 1)²`. -/
theorem j_eq_iff {l m : F} (hl : l ≠ 0) (hl1 : l ≠ 1) (hm : m ≠ 0) (hm1 : m ≠ 1) :
    j l = j m ↔ ∃ i, m = six l i := by
  have hd : m ^ 2 * (m - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 (sub_ne_zero.2 hm1))
  have e : j m - j l = (∏ i, (m - six l i)) / (m ^ 2 * (m - 1) ^ 2) := by
    rw [← identity_values hl hl1, sub_div, mul_div_cancel_right₀ _ hd, j]
  rw [eq_comm, ← sub_eq_zero, e, div_eq_zero_iff, or_iff_left hd, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- The six values are closed under `t ↦ 1/t` and `t ↦ 1 - t`. -/
theorem six_closed {l : F} (hl : l ≠ 0) (hl1 : l ≠ 1) (i : Fin 6) :
    (∃ i', 1 / six l i = six l i') ∧ ∃ i', 1 - six l i = six l i' := by
  have h1 : l - 1 ≠ 0 := sub_ne_zero.2 hl1
  have h1' : 1 - l ≠ 0 := sub_ne_zero.2 hl1.symm
  have e1 : 1 - 1 / (1 - l) = l / (l - 1) := by
    rw [one_sub_div h1', div_eq_div_iff h1' h1]; ring
  have e2 : 1 - l / (l - 1) = 1 / (1 - l) := by
    rw [one_sub_div h1, div_eq_div_iff h1 h1']; ring
  have e3 : 1 - (l - 1) / l = 1 / l := by rw [one_sub_div hl]; ring
  fin_cases i
  · exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨⟨3, rfl⟩, ⟨0, sub_sub_cancel 1 l⟩⟩
  · exact ⟨⟨0, one_div_one_div l⟩, ⟨4, one_sub_div hl⟩⟩
  · exact ⟨⟨1, one_div_one_div _⟩, ⟨5, e1⟩⟩
  · exact ⟨⟨5, one_div_div _ _⟩, ⟨2, e3⟩⟩
  · exact ⟨⟨4, one_div_div _ _⟩, ⟨3, e2⟩⟩

end Values

section Orderings
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- The ordered points `a 0`, `a 1`, `a 2`, `a 3` have the cross-ratio `t`, an element of `F`. -/
def Cr (a : Fin 4 → ℙ F W) (t : F) : Prop :=
  HasCrossRatio (a 0) (a 1) (a 2) (a 3) (t : OnePoint F)

theorem Cr.frame {a : Fin 4 → ℙ F W} {t : F} (h : Cr a t) :
    ∃ v w : W, IsPt (a 0) v ∧ IsPt (a 1) w ∧ IsPt (a 2) (v + w) ∧ IsPt (a 3) (t • v + w) := by
  rcases h with ⟨h, -⟩ | ⟨s, v, w, h, h'⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · obtain rfl := OnePoint.coe_injective h
    exact ⟨v, w, h'⟩

theorem Cr.of_frame {a : Fin 4 → ℙ F W} {t : F} {v w : W} (h0 : IsPt (a 0) v) (h1 : IsPt (a 1) w)
    (h2 : IsPt (a 2) (v + w)) (h3 : IsPt (a 3) (t • v + w)) : Cr a t :=
  Or.inr ⟨t, v, w, rfl, h0, h1, h2, h3⟩

/-- Four different points of a line have a cross-ratio in `F`, and it is not `0` and not `1`. -/
theorem exists_cr (hW : finrank F W = 2) {a : Fin 4 → ℙ F W} (ha : Function.Injective a) :
    ∃ t : F, Cr a t := by
  have top : finrank F (⊤ : Submodule F W) = 2 := by rw [finrank_top, hW]
  obtain ⟨y, hy⟩ := exists_hasCrossRatio (A := a 0) (B := a 1) (C := a 2) (D := a 3) top
    le_top le_top le_top le_top (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  induction y using OnePoint.rec with
  | infty =>
    rcases hy with ⟨-, h⟩ | ⟨t, _, _, h, -⟩
    · exact absurd h (ha.ne (by decide))
    · exact absurd h (OnePoint.infty_ne_coe _)
  | coe t => exact ⟨t, hy⟩

theorem Cr.ne {a : Fin 4 → ℙ F W} (ha : Function.Injective a) {t : F} (h : Cr a t) :
    t ≠ 0 ∧ t ≠ 1 := by
  obtain ⟨v, w, -, h1, h2, h3⟩ := h.frame
  constructor
  · rintro rfl
    rw [zero_smul, zero_add] at h3
    exact ha.ne (show (1 : Fin 4) ≠ 3 by decide) (h1.eq h3)
  · rintro rfl
    rw [one_smul] at h3
    exact ha.ne (show (2 : Fin 4) ≠ 3 by decide) (h2.eq h3)

/-- Exchange of the first and the second point: `1/t`. -/
theorem Cr.swap01 {a : Fin 4 → ℙ F W} {t : F} (h : Cr a t) (ht : t ≠ 0) :
    Cr (a ∘ Equiv.swap 0 1) (1 / t) := by
  obtain ⟨v, w, h0, h1, h2, h3⟩ := h.frame
  refine Cr.of_frame (v := w) (w := v) h1 h0 (add_comm v w ▸ h2) ?_
  have := h3.smul (one_div_ne_zero ht)
  rwa [smul_add, smul_smul, one_div_mul_cancel ht, one_smul, add_comm] at this

/-- Exchange of the second and the third point: `1 - t`. -/
theorem Cr.swap12 {a : Fin 4 → ℙ F W} {t : F} (h : Cr a t) :
    Cr (a ∘ Equiv.swap 1 2) (1 - t) := by
  obtain ⟨v, w, h0, h1, h2, h3⟩ := h.frame
  refine Cr.of_frame (v := -v) (w := v + w) ?_ h2 ?_ ?_
  · change IsPt (a 0) _
    simpa using h0.smul (neg_ne_zero.2 one_ne_zero)
  · change IsPt (a 1) _
    simpa using h1
  · change IsPt (a 3) _
    rw [show (1 - t) • -v + (v + w) = t • v + w by module]
    exact h3

/-- Exchange of the third and the fourth point: `1/t`. -/
theorem Cr.swap23 {a : Fin 4 → ℙ F W} {t : F} (h : Cr a t) (ht : t ≠ 0) :
    Cr (a ∘ Equiv.swap 2 3) (1 / t) := by
  obtain ⟨v, w, h0, h1, h2, h3⟩ := h.frame
  refine Cr.of_frame (v := t • v) (w := w) (h0.smul ht) h1 h3 ?_
  rw [smul_smul, one_div_mul_cancel ht, one_smul]
  exact h2

/-- Every ordering has one of the six cross-ratios. -/
theorem Cr.perm {a : Fin 4 → ℙ F W} (ha : Function.Injective a) {t : F} (h : Cr a t)
    (σ : Equiv.Perm (Fin 4)) : ∃ i, Cr (a ∘ σ) (six t i) := by
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  obtain ⟨t0, t1⟩ := h.ne ha
  induction hσ using Submonoid.closure_induction_right with
  | one => exact ⟨0, h⟩
  | mul_right σ _ τ hτ ih =>
    obtain ⟨i, hi⟩ := ih
    have h0 := (hi.ne (ha.comp σ.injective)).1
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := six_closed t0 t1 i
    obtain ⟨n, rfl⟩ := hτ
    fin_cases n
    · exact ⟨p, hp ▸ hi.swap01 h0⟩
    · exact ⟨q, hq ▸ hi.swap12⟩
    · exact ⟨p, hp ▸ hi.swap23 h0⟩

/-- Each of the six values is the cross-ratio of an ordering. -/
theorem Cr.exists_perm {a : Fin 4 → ℙ F W} (ha : Function.Injective a) {t : F} (h : Cr a t)
    (i : Fin 6) : ∃ σ : Equiv.Perm (Fin 4), Cr (a ∘ σ) (six t i) := by
  obtain ⟨t0, t1⟩ := h.ne ha
  have h1 : 1 - t ≠ 0 := sub_ne_zero.2 t1.symm
  have h2 : (t - 1) / t ≠ 0 := div_ne_zero (sub_ne_zero.2 t1) t0
  have c4 : Cr (a ∘ (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ((t - 1) / t) :=
    one_sub_div t0 ▸ (h.swap01 t0).swap12
  have c3 : Cr (a ∘ (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4))) (1 / (1 - t)) :=
    h.swap12.swap01 h1
  have c5 : Cr (a ∘ (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)))
      (t / (t - 1)) := by
    rw [← one_div_div (t - 1) t]
    exact c4.swap01 h2
  fin_cases i
  · exact ⟨1, h⟩
  · exact ⟨_, h.swap12⟩
  · exact ⟨_, h.swap01 t0⟩
  · exact ⟨_, c3⟩
  · exact ⟨_, c4⟩
  · exact ⟨_, c5⟩

/-- A projective map carries one ordering to another exactly if the cross-ratios agree. -/
theorem carries_iff (hW : finrank F W = 2) {a b : Fin 4 → ℙ F W} (ha : Function.Injective a)
    (hb : Function.Injective b) {s t : F} (hs : Cr a s) (ht : Cr b t) :
    (∃ T : W ≃ₗ[F] W, pmap T ∘ a = b) ↔ s = t := by
  constructor
  · rintro ⟨T, rfl⟩
    exact OnePoint.coe_injective ((HasCrossRatio.pmap T hs).unique (hb.ne (by decide)) ht)
  · rintro rfl
    obtain ⟨v, w, h0, h1, h2, h3⟩ := hs.frame
    obtain ⟨v', w', h0', h1', h2', h3'⟩ := ht.frame
    obtain ⟨T, rfl, rfl⟩ := exists_equiv hW hW
      (LinearIndependent.pair_iff.2 fun p q e => h0.indep h1 (ha.ne (by decide)) e)
      (LinearIndependent.pair_iff.2 fun p q e => h0'.indep h1' (hb.ne (by decide)) e)
    refine ⟨T, funext fun i => ?_⟩
    fin_cases i
    · exact (h0.pmap T).eq h0'
    · exact (h1.pmap T).eq h1'
    · exact (h2.pmap T).eq (by simpa using h2')
    · exact (h3.pmap T).eq (by simpa using h3')

/-- Step 3: a projective map carries the set `A` to the set `B` exactly if `μ = m` is one of the six
values of `λ = l`. -/
theorem sets_iff (hW : finrank F W = 2) {a b : Fin 4 → ℙ F W} (ha : Function.Injective a)
    (hb : Function.Injective b) {l m : F} (hl : Cr a l) (hm : Cr b m) :
    (∃ T : W ≃ₗ[F] W, pmap T '' Set.range a = Set.range b) ↔ ∃ i, m = six l i := by
  constructor
  · rintro ⟨T, hT⟩
    -- `T` carries some ordering `a ∘ σ` of `A` to the ordering `b`
    have hc : ∀ i, ∃ i', pmap T (a i') = b i := by
      intro i
      obtain ⟨_, ⟨i', rfl⟩, h⟩ := hT.symm ▸ Set.mem_range_self (f := b) i
      exact ⟨i', h⟩
    choose σ hσ using hc
    have inj : Function.Injective σ := fun p q h => hb (by rw [← hσ, ← hσ, h])
    let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj)
    obtain ⟨i, hi⟩ := hl.perm ha ρ
    exact ⟨i, ((carries_iff hW (ha.comp ρ.injective) hb hi hm).1 ⟨T, funext hσ⟩).symm⟩
  · rintro ⟨i, hi⟩
    obtain ⟨σ, hσ⟩ := hl.exists_perm ha i
    obtain ⟨T, hT⟩ := (carries_iff hW (ha.comp σ.injective) hb hσ hm).2 hi.symm
    refine ⟨T, ?_⟩
    rw [← hT, ← Set.range_comp, ← Function.comp_assoc, σ.surjective.range_comp]

end Orderings

/-- Certifies `fld.between.four-points.proof`. In (b) the maps `a` and `b` are the chosen orderings of
the sets `A` and `B` of four points; their cross-ratios `l` and `m` exist and are not `0` or `1`. -/
theorem four_points (F : Type*) [Field F] :
    -- (a)
    (∀ l m : F, l ≠ 0 → l ≠ 1 → m ≠ 0 → m ≠ 1 →
      ((l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) = (m ^ 2 - m + 1) ^ 3 / (m ^ 2 * (m - 1) ^ 2) ↔
        m = l ∨ m = 1 - l ∨ m = 1 / l ∨ m = 1 / (1 - l) ∨ m = (l - 1) / l ∨ m = l / (l - 1))) ∧
    -- (b)
    (∀ (A B : Set (ℙ F (Fin 2 → F))) (a b : Fin 4 → ℙ F (Fin 2 → F)),
      Function.Injective a → Set.range a = A → Function.Injective b → Set.range b = B →
      ∃ l m : F, (l ≠ 0 ∧ l ≠ 1) ∧ (m ≠ 0 ∧ m ≠ 1) ∧
        cr (a 0) (a 1) (a 2) (a 3) = (l : OnePoint F) ∧
        cr (b 0) (b 1) (b 2) (b 3) = (m : OnePoint F) ∧
        ((∃ T : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F), pmap T '' A = B) ↔
          (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) =
            (m ^ 2 - m + 1) ^ 3 / (m ^ 2 * (m - 1) ^ 2))) := by
  refine ⟨fun l m hl hl1 hm hm1 => ?_, ?_⟩
  · refine (j_eq_iff hl hl1 hm hm1).trans ?_
    simp [Fin.exists_fin_succ, six]
  · rintro _ _ a b ha rfl hb rfl
    have hW : finrank F (Fin 2 → F) = 2 := by simp
    obtain ⟨l, hl⟩ := exists_cr hW ha
    obtain ⟨m, hm⟩ := exists_cr hW hb
    have nl := hl.ne ha
    have nm := hm.ne hb
    exact ⟨l, m, nl, nm, hl.cr_eq (ha.ne (by decide)), hm.cr_eq (hb.ne (by decide)),
      (sets_iff hW ha hb hl hm).trans (j_eq_iff nl.1 nl.2 nm.1 nm.2).symm⟩

end Arche.Lessons.Next.N3Between.FourPoints
