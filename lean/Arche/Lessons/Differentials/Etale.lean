import Mathlib.RingTheory.FinitePresentation
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic
import Arche.Lessons.Differentials.Lifting
import Arche.Lessons.Differentials.SquareZero

/-!
# Adjoin a simple root: small corrections and liftings

Steps 1 and 2 of `ring.differentials.etale.proof`, which are parts (b) and (a) of the statement.
Step 3 and the certificate are in `EtaleField.lean`.
-/

namespace Arche.Lessons.Differentials.Etale

open Arche.Lessons.Differentials Polynomial
open scoped Polynomial.Bivariate KaehlerDifferential

universe u v w

theorem isUnit_of_mul {B : Type u} [CommRing B] {a b : B} (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, (mul_comm b a).trans h⟩, rfl⟩

section Root

variable {C : Type w} [CommRing C] {N : Ideal C}

/-- An element that is invertible modulo a nilpotent ideal is invertible. -/
theorem isUnit_of_mod {m : ℕ} (hN : N ^ m = ⊥) {u : C} (hu : IsUnit (Ideal.Quotient.mk N u)) :
    IsUnit u := by
  obtain ⟨v', hv'⟩ := hu.exists_right_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  have hn : u * v - 1 ∈ N := by
    rw [← Ideal.Quotient.eq, map_mul, hv', map_one]
  have h0 : IsNilpotent (u * v - 1) := ⟨m, by
    have := Ideal.pow_mem_pow hn m
    rwa [hN, Ideal.mem_bot] at this⟩
  have h1 : IsUnit (u * v) := by
    have := h0.isUnit_one_add
    rwa [add_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left h1

/-- `f(a + n) = f(a) + f'(a) n` modulo `N^(k+1)` for `n` in `N^k`, `k ≥ 1`. -/
theorem eval_add_mod (f : C[X]) (a : C) {k : ℕ} (hk : 1 ≤ k) {n : C} (hn : n ∈ N ^ k) :
    f.eval (a + n) - (f.eval a + f.derivative.eval a * n) ∈ N ^ (k + 1) := by
  obtain ⟨q, hq⟩ := f.binom_expansion a n
  have h2 : n ^ 2 ∈ N ^ (k + 1) := by
    have := Ideal.pow_mem_pow hn 2
    rw [← pow_mul] at this
    exact Ideal.pow_le_pow_right (by omega) this
  rw [hq, add_sub_cancel_left]
  exact Ideal.mul_mem_left _ q h2

/-- Step 1 in the ring `C/N^k`, written with representatives in `C`: there is a root `b` in the
class of `a` modulo `N`, and every other one agrees with it modulo `N^k`. -/
theorem root_mod (f : C[X]) (a : C) {m : ℕ} (hN : N ^ m = ⊥) (ha : f.eval a ∈ N)
    (hd : IsUnit (Ideal.Quotient.mk N (f.derivative.eval a))) (k : ℕ) (hk : 1 ≤ k) :
    ∃ b, b - a ∈ N ∧ f.eval b ∈ N ^ k ∧
      ∀ b', b' - a ∈ N → f.eval b' ∈ N ^ k → b' - b ∈ N ^ k := by
  -- at every point of the class of `a` the derivative is invertible
  have unit (b : C) (hb : b - a ∈ N) : IsUnit (f.derivative.eval b) := by
    apply isUnit_of_mod hN
    have : Ideal.Quotient.mk N (f.derivative.eval b) =
        Ideal.Quotient.mk N (f.derivative.eval a) :=
      Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ (sub_dvd_eval_sub b a _) hb)
    rwa [this]
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨a, by rw [sub_self]; exact N.zero_mem, by rwa [pow_one], fun b' hb' _ => ?_⟩
    rwa [pow_one]
  | succ k hk ih =>
    obtain ⟨b, hb, hfb, hub⟩ := ih
    obtain ⟨v, hv⟩ := (unit b hb).exists_right_inv
    -- the only possible correction over `b`
    have hn : -(v * f.eval b) ∈ N ^ k := neg_mem (Ideal.mul_mem_left _ v hfb)
    have hkN : N ^ k ≤ N := Ideal.pow_le_self (by omega)
    set b₁ := b + -(v * f.eval b) with hb₁
    have hba : b₁ - a ∈ N := by
      have : b₁ - a = (b - a) + -(v * f.eval b) := by rw [hb₁]; ring
      rw [this]; exact add_mem hb (hkN hn)
    have hroot : f.eval b₁ ∈ N ^ (k + 1) := by
      have h := eval_add_mod f b hk hn
      have h0 : f.eval b + f.derivative.eval b * -(v * f.eval b) = 0 := by
        linear_combination -f.eval b * hv
      rwa [h0, sub_zero] at h
    refine ⟨b₁, hba, hroot, fun b' hb' hfb' => ?_⟩
    have hbb : b' - b₁ ∈ N ^ k := by
      have : b' - b₁ = (b' - b) - -(v * f.eval b) := by rw [hb₁]; ring
      rw [this]
      exact sub_mem (hub b' hb' (Ideal.pow_le_pow_right (by omega) hfb')) hn
    have h := eval_add_mod f b₁ hk hbb
    rw [add_sub_cancel] at h
    obtain ⟨v₁, hv₁⟩ := (unit b₁ hba).exists_right_inv
    have h3 : f.derivative.eval b₁ * (b' - b₁) ∈ N ^ (k + 1) := by
      have := sub_mem (sub_mem hfb' hroot) h
      convert this using 1
      ring
    have := Ideal.mul_mem_left _ v₁ h3
    convert this using 1
    linear_combination -(b' - b₁) * hv₁

/-- **Step 1**, `ring.differentials.etale` (b). -/
theorem existsUnique_root (f : C[X]) (a : C) {m : ℕ} (hm : 1 ≤ m) (hN : N ^ m = ⊥)
    (ha : f.eval a ∈ N) (hd : IsUnit (Ideal.Quotient.mk N (f.derivative.eval a))) :
    ∃! b, b - a ∈ N ∧ f.eval b = 0 := by
  obtain ⟨b, hb, hfb, hu⟩ := root_mod f a hN ha hd m hm
  rw [hN, Ideal.mem_bot] at hfb
  refine ⟨b, ⟨hb, hfb⟩, fun b' ⟨hb', hfb'⟩ => ?_⟩
  have := hu b' hb' (by rw [hfb']; exact zero_mem _)
  rwa [hN, Ideal.mem_bot, sub_eq_zero] at this

end Root

section Algebra

variable {R : Type u} [CommRing R] (f g : R[X])

/-- The ideal `(f(x), g(x) y - 1)` of `R[x][y]`. -/
noncomputable def relations : Ideal R[X][Y] := Ideal.span {C f, C g * Y - 1}

/-- The algebra `B = R[x, y]/(f(x), g(x) y - 1)`. -/
def Alg : Type u := R[X][Y] ⧸ relations f g

noncomputable instance : CommRing (Alg f g) := inferInstanceAs (CommRing (R[X][Y] ⧸ relations f g))
noncomputable instance : Algebra R (Alg f g) :=
  inferInstanceAs (Algebra R (R[X][Y] ⧸ relations f g))

/-- The projection of `R[x, y]` to `B`. -/
noncomputable def proj : R[X][Y] →ₐ[R] Alg f g := Ideal.Quotient.mkₐ R (relations f g)

theorem proj_surjective : Function.Surjective (proj f g) := Ideal.Quotient.mk_surjective

theorem proj_eq_zero {t : R[X][Y]} (ht : t ∈ relations f g) : proj f g t = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 ht

/-- The class of `x`. -/
noncomputable def root : Alg f g := proj f g (C X)

/-- The class of `y`. -/
noncomputable def inv : Alg f g := proj f g Y

theorem aeval_root (p : R[X]) :
    aeval (root f g) p = proj f g (C p) := by
  have h : aeval (root f g) = (proj f g).comp Polynomial.CAlgHom :=
    Polynomial.algHom_ext (by rw [aeval_X]; rfl)
  rw [h]; rfl

theorem aeval_root_f : aeval (root f g) f = 0 := by
  rw [aeval_root]
  exact proj_eq_zero f g (Ideal.subset_span (Or.inl rfl))

theorem aeval_root_g : aeval (root f g) g * inv f g = 1 := by
  rw [aeval_root, inv, ← map_mul, ← sub_eq_zero, ← map_one (proj f g),
    ← map_sub]
  exact proj_eq_zero f g (Ideal.subset_span (Or.inr rfl))

theorem isUnit_g : IsUnit (aeval (root f g) g) :=
  isUnit_of_mul (B := Alg f g) (aeval_root_g f g)

variable {f g} {S : Type v} [CommRing S] [Algebra R S]

/-- A homomorphism from `B` is given by a root of `f` at which `g` is invertible. -/
theorem exists_hom (s : S) (hf : aeval s f = 0) (hg : IsUnit (aeval s g)) :
    ∃ φ : Alg f g →ₐ[R] S, φ (root f g) = s := by
  obtain ⟨t, ht⟩ := hg.exists_right_inv
  have h (a : R[X][Y]) (ha : a ∈ relations f g) : aevalAeval s t a = 0 := by
    have hle : relations f g ≤ RingHom.ker (aevalAeval (R := R) s t).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | rfl)
      · exact (aevalAeval_C s t _).trans hf
      · change aevalAeval s t (C g * Y - 1) = 0
        rw [map_sub, map_mul, aevalAeval_C, aevalAeval_Y, ht, map_one, sub_self]
    exact hle ha
  exact ⟨Ideal.Quotient.liftₐ _ (aevalAeval s t) h, aevalAeval_X s t⟩

/-- The image of `y` is the inverse, so the homomorphism is determined by the image of `x`. -/
theorem hom_ext {φ ψ : Alg f g →ₐ[R] S} (h : φ (root f g) = ψ (root f g)) : φ = ψ := by
  have hy : φ (inv f g) = ψ (inv f g) := by
    have h1 := congrArg φ (aeval_root_g f g)
    have h2 := congrArg ψ (aeval_root_g f g)
    rw [map_mul, map_one, ← aeval_algHom_apply] at h1 h2
    rw [h] at h1
    calc φ (inv f g) = φ (inv f g) * (aeval (ψ (root f g)) g * ψ (inv f g)) := by
          rw [h2, mul_one]
      _ = (aeval (ψ (root f g)) g * φ (inv f g)) * ψ (inv f g) := by ring
      _ = ψ (inv f g) := by rw [h1, one_mul]
  have hp : φ.comp (proj f g) = ψ.comp (proj f g) :=
    Polynomial.algHom_ext' (Polynomial.algHom_ext h) hy
  ext z
  obtain ⟨t, rfl⟩ := proj_surjective f g z
  exact AlgHom.congr_fun hp t

variable (f g)

/-- `B` is finitely presented by definition. -/
theorem finitePresentation : Algebra.FinitePresentation R (Alg f g) := by
  have : Algebra.FinitePresentation R R[X][Y] := Algebra.FinitePresentation.trans R R[X] R[X][Y]
  exact Algebra.FinitePresentation.quotient ((Submodule.fg_span (by simp)))

/-- **Step 2**: exactly one lifting. -/
theorem etale (hf' : IsUnit (aeval (root f g) (derivative f))) : Etale'.{u, u, w} R (Alg f g) := by
  intro C _ _ N hN φ
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φ (root f g))
  have key (p : R[X]) (c : C) (hc : Ideal.Quotient.mk N c = φ (root f g)) :
      Ideal.Quotient.mk N (aeval c p) = φ (aeval (root f g) p) := by
    have h1 := aeval_algHom_apply (Ideal.Quotient.mkₐ R N) c p
    have h2 := aeval_algHom_apply φ (root f g) p
    rw [← hc] at h2
    exact h1.symm.trans h2
  have ev (p : R[X]) (c : C) : (p.map (algebraMap R C)).eval c = aeval c p :=
    eval_map_algebraMap p c
  have h1 : (f.map (algebraMap R C)).eval a ∈ N := by
    rw [ev, ← Ideal.Quotient.eq_zero_iff_mem, key f a ha, aeval_root_f, map_zero]
  have h2 : IsUnit (Ideal.Quotient.mk N ((f.map (algebraMap R C)).derivative.eval a)) := by
    rw [derivative_map, ev, key _ a ha]
    exact hf'.map φ
  obtain ⟨b, ⟨hb, hfb⟩, hu⟩ := existsUnique_root _ a one_le_two hN h1 h2
  have hb' : Ideal.Quotient.mk N b = φ (root f g) := (Ideal.Quotient.eq.2 hb).trans ha
  have hgb : IsUnit (aeval b g) := by
    apply isUnit_of_mod hN
    rw [key g b hb']
    exact (isUnit_g f g).map φ
  obtain ⟨ψ, hψ⟩ := exists_hom b ((ev f b).symm.trans hfb) hgb
  refine ⟨ψ, ?_, fun ψ' hψ' => ?_⟩
  · have : (Ideal.Quotient.mkₐ R N).comp ψ = φ := hom_ext (by
      rw [AlgHom.comp_apply, hψ]; exact hb')
    exact fun x => AlgHom.congr_fun this x
  · apply hom_ext
    rw [hψ]
    refine hu _ ⟨?_, ?_⟩
    · rw [← Ideal.Quotient.eq, hψ', ha]
    · rw [ev, aeval_algHom_apply, aeval_root_f, map_zero]

/-- Step 2, the end: there is at most one lifting, so the differentials vanish. -/
theorem differentials (hf' : IsUnit (aeval (root f g) (derivative f))) :
    Subsingleton Ω[Alg f g⁄R] :=
  SquareZero.unramified_iff.1 (etale'_iff.1 (etale f g hf')).2

end Algebra

end Arche.Lessons.Differentials.Etale
