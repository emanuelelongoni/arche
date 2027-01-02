import Arche.Lessons.First.W6Polynomials.Universal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Aut

/-!
# Which substitutions can be undone?

Certificate for `x.ring.free.substitutions.solution`.  The homomorphism `φ_p` is the one of the
certified `ring.free.universal`.  Automorphisms of `K[X]` are multiplied by composition.
-/

namespace Arche.Lessons.First.W6Polynomials.Substitutions

open Polynomial Finset

variable {K : Type*} [Field K]

/-- `φ_p`, the homomorphism `K[X] → K[X]` that fixes `K` and sends `X` to `p`. -/
noncomputable def sub (p : K[X]) : K[X] →+* K[X] := Universal.hom C p fun _ => mul_comm _ _

theorem sub_C (p : K[X]) (c : K) : sub p (C c) = C c := Universal.hom_C _ _ _ c

theorem sub_X (p : K[X]) : sub p X = p := Universal.hom_X _ _ _

/-- `φ_p` is the only homomorphism that fixes every constant and sends `X` to `p`. -/
theorem eq_sub {F : K[X] →+* K[X]} {p : K[X]} (hC : ∀ c, F (C c) = C c) (hX : F X = p) :
    F = sub p :=
  Universal.unique (fun c => (hC c).trans (sub_C p c).symm) (hX.trans (sub_X p).symm)

/-- `φ_p(f) = f(p)`. -/
theorem sub_apply (p f : K[X]) : sub p f = ∑ i ∈ f.support, C (f.coeff i) * p ^ i := rfl

/-- The value of `f(p)` at `x` is `f(p(x))`. -/
theorem eval_sub (p f : K[X]) (x : K) : (sub p f).eval x = f.eval (p.eval x) := by
  rw [sub_apply, eval_finsetSum, eval_eq_sum, Polynomial.sum]
  exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C, eval_pow]

/-- Step 1: if `p` is constant, then all values are constants. -/
theorem sub_const (c : K) (f : K[X]) : ∃ d, sub (C c) f = C d :=
  ⟨∑ i ∈ f.support, f.coeff i * c ^ i, by
    rw [sub_apply, map_sum]
    exact sum_congr rfl fun i _ => by rw [C_mul, C_pow]⟩

/-- Step 1: `deg pⁱ = di`. -/
theorem degree_pow_eq {p : K[X]} {d : ℕ} (hp : p.degree = d) (i : ℕ) :
    (p ^ i).degree = ((d * i : ℕ) : WithBot ℕ) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, degree_mul, ih, hp, ← Nat.cast_add, Nat.mul_succ]

/-- Step 1: `deg f(p) = dn`, because the term with `pⁿ` has a larger degree than the others. -/
theorem degree_sub {p f : K[X]} {d n : ℕ} (hd : 1 ≤ d) (hp : p.degree = d) (hf : f.degree = n) :
    (sub p f).degree = ((d * n : ℕ) : WithBot ℕ) := by
  have hn : n ∈ f.support := mem_support_iff.2 (coeff_ne_zero_of_eq_degree hf)
  have hterm : ∀ i ∈ f.support, (C (f.coeff i) * p ^ i).degree = ((d * i : ℕ) : WithBot ℕ) :=
    fun i hi => by
      rw [degree_mul, degree_C (mem_support_iff.1 hi), zero_add, degree_pow_eq hp]
  rw [sub_apply, ← add_sum_erase _ _ hn, degree_add_eq_left_of_degree_lt, hterm n hn]
  rw [hterm n hn]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
  have hi' := mem_erase.1 hi
  rw [hterm i hi'.2]
  have h1 : i ≤ n := Nat.cast_le.1 (hf ▸ le_degree_of_mem_supp i hi'.2)
  exact Nat.cast_lt.2 (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne h1 hi'.1) hd)

/-- Step 1: if `φ_p` is surjective, then `p` has degree `1`. -/
theorem degree_one {p : K[X]} (h : Function.Surjective (sub p)) : p.degree = 1 := by
  obtain ⟨f, hf⟩ := h X
  by_cases h0 : p.degree ≤ 0
  · rw [eq_C_of_degree_le_zero h0] at hf
    obtain ⟨d, hd⟩ := sub_const (p.coeff 0) f
    have := congrArg degree (hf.symm.trans hd)
    rw [degree_X] at this
    exact absurd (this ▸ degree_C_le (a := d)) (by decide)
  · have hp0 : p ≠ 0 := fun h => h0 (by rw [h, degree_zero]; exact bot_le)
    have hf0 : f ≠ 0 := fun h => X_ne_zero (hf.symm.trans (by rw [h, map_zero]))
    have hp := degree_eq_natDegree hp0
    have hd : 1 ≤ p.natDegree := by
      by_contra h1
      exact h0 (hp.trans_le (Nat.cast_le.2 (by omega)))
    have := degree_sub hd hp (degree_eq_natDegree hf0)
    rw [hf, degree_X] at this
    have h1 : p.natDegree * f.natDegree = 1 := (Nat.cast_injective (R := WithBot ℕ)
      (by rw [← this, Nat.cast_one]))
    rw [hp, Nat.eq_one_of_mul_eq_one_right h1, Nat.cast_one]

/-- Step 2: the two composites fix `K` and `X`. -/
theorem linear_inverse {a : K} (ha : a ≠ 0) (b : K) :
    (sub (C a * X + C b)).comp (sub (C a⁻¹ * (X - C b))) = RingHom.id K[X] ∧
    (sub (C a⁻¹ * (X - C b))).comp (sub (C a * X + C b)) = RingHom.id K[X] := by
  have h : (C a : K[X]) * C a⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
  constructor
  · refine Universal.unique (fun c => ?_) ?_
    · rw [RingHom.comp_apply, sub_C, sub_C]; rfl
    · rw [RingHom.comp_apply, sub_X, map_mul, map_sub, sub_C, sub_C, sub_X]
      show _ = X
      linear_combination X * h
  · refine Universal.unique (fun c => ?_) ?_
    · rw [RingHom.comp_apply, sub_C, sub_C]; rfl
    · rw [RingHom.comp_apply, sub_X, map_add, map_mul, sub_C, sub_C, sub_X]
      show _ = X
      linear_combination (X - C b) * h

theorem linear_bijective {a : K} (ha : a ≠ 0) (b : K) :
    Function.Bijective (sub (C a * X + C b)) :=
  Function.bijective_iff_has_inverse.2 ⟨sub (C a⁻¹ * (X - C b)),
    RingHom.congr_fun (linear_inverse ha b).2, RingHom.congr_fun (linear_inverse ha b).1⟩

/-- A polynomial of degree `1` is `aX + b` with `a ≠ 0`. -/
theorem exists_linear {p : K[X]} (h : p.degree = 1) : ∃ a b, a ≠ 0 ∧ p = C a * X + C b :=
  ⟨p.coeff 1, p.coeff 0, coeff_ne_zero_of_eq_degree h, eq_X_add_C_of_degree_le_one h.le⟩

/-- Part (a). -/
theorem bijective_iff (p : K[X]) : Function.Bijective (sub p) ↔ p.degree = 1 := by
  refine ⟨fun h => degree_one h.2, fun h => ?_⟩
  obtain ⟨a, b, ha, rfl⟩ := exists_linear h
  exact linear_bijective ha b

/-- The bijective substitutions, as a group under composition. -/
def Subst (K : Type*) [Field K] : Subgroup (RingAut K[X]) where
  carrier := {θ | ∃ p, ∀ f, θ f = sub p f}
  mul_mem' := by
    rintro θ η ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨sub p q, fun f => ?_⟩
    have : (sub p).comp (sub q) = sub (sub p q) := eq_sub
      (fun c => by rw [RingHom.comp_apply, sub_C, sub_C]) (by rw [RingHom.comp_apply, sub_X])
    rw [RingAut.mul_apply, hq, hp]
    exact RingHom.congr_fun this f
  one_mem' := ⟨X, fun f => RingHom.congr_fun
    (eq_sub (F := RingHom.id K[X]) (fun _ => rfl) rfl) f⟩
  inv_mem' := by
    rintro θ ⟨p, hp⟩
    refine ⟨θ⁻¹ X, fun f => RingHom.congr_fun
      (eq_sub (F := ((θ⁻¹ : RingAut K[X]) : K[X] →+* K[X])) (fun c => ?_) rfl) f⟩
    exact (RingEquiv.symm_apply_eq θ).2 (by rw [hp, sub_C])

/-- Step 3: the maps `x ↦ ax + b` with `a ≠ 0` are a group under composition. -/
def Aff (K : Type*) [Field K] : Subgroup (Equiv.Perm K) where
  carrier := {g | ∃ a b : K, a ≠ 0 ∧ ∀ x, g x = a * x + b}
  mul_mem' := by
    rintro g h ⟨a, b, ha, hg⟩ ⟨a', b', ha', hh⟩
    exact ⟨a * a', a * b' + b, mul_ne_zero ha ha', fun x => by
      rw [Equiv.Perm.mul_apply, hh, hg]; ring⟩
  one_mem' := ⟨1, 0, one_ne_zero, fun x => by rw [Equiv.Perm.one_apply]; ring⟩
  inv_mem' := by
    rintro g ⟨a, b, ha, hg⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hg]
    field_simp
    ring

/-- An element of `Subst K` is `φ_p` for `p` its value at `X`. -/
theorem subst_apply (θ : Subst K) (f : K[X]) : θ.1 f = sub (θ.1 X) f := by
  obtain ⟨p, hp⟩ := θ.2
  rw [hp X, sub_X, hp f]

theorem subst_degree (θ : Subst K) : (θ.1 X).degree = 1 :=
  degree_one fun f => by
    obtain ⟨g, hg⟩ := θ.1.surjective f
    exact ⟨g, by rw [← subst_apply, hg]⟩

/-- `ℓ_p` for `p = aX + b`, `a ≠ 0`, as a bijection of `K`. -/
noncomputable def ell (p : K[X]) (h : p.degree = 1) : Aff K :=
  ⟨Equiv.ofBijective (fun x => p.eval x) (by
      obtain ⟨a, b, ha, rfl⟩ := exists_linear h
      refine Function.bijective_iff_has_inverse.2 ⟨fun y => a⁻¹ * (y - b), fun x => ?_, fun y => ?_⟩
      · simp [ha]
      · simp [ha]), by
    obtain ⟨a, b, ha, rfl⟩ := exists_linear h
    exact ⟨a, b, ha, fun x => by simp⟩⟩

theorem ell_apply (p : K[X]) (h : p.degree = 1) (x : K) : (ell p h).1 x = p.eval x := rfl

/-- Step 3: `ℓ_p` determines `b = ℓ_p(0)` and `a = ℓ_p(1) - ℓ_p(0)`, hence `p`. -/
theorem ell_injective {p q : K[X]} (hp : p.degree = 1) (hq : q.degree = 1)
    (h : ∀ x, p.eval x = q.eval x) : p = q := by
  obtain ⟨a, b, -, rfl⟩ := exists_linear hp
  obtain ⟨a', b', -, rfl⟩ := exists_linear hq
  have h0 := h 0
  have h1 := h 1
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, mul_one] at h0 h1
  rw [h0] at h1 ⊢
  rw [add_right_cancel h1]

/-- Step 3: the map `φ_p ↦ ℓ_p`. -/
noncomputable def toEll (θ : Subst K) : Aff K := ell (θ.1 X) (subst_degree θ)

/-- Step 3: `φ_p φ_q ↦ ℓ_{q(p)} = ℓ_q ∘ ℓ_p`. -/
theorem toEll_mul (θ η : Subst K) : toEll (θ * η) = toEll η * toEll θ := by
  refine Subtype.ext (Equiv.ext fun x => ?_)
  show (θ.1 (η.1 X)).eval x = (η.1 X).eval ((θ.1 X).eval x)
  rw [subst_apply θ, eval_sub]

theorem toEll_bijective : Function.Bijective (toEll (K := K)) := by
  constructor
  · intro θ η h
    have hX : θ.1 X = η.1 X := ell_injective (subst_degree θ) (subst_degree η)
      fun x => congrArg (fun g : Aff K => g.1 x) h
    refine Subtype.ext (RingEquiv.ext fun f => ?_)
    rw [subst_apply θ, subst_apply η, hX]
  · rintro ⟨g, a, b, ha, hg⟩
    refine ⟨⟨RingEquiv.ofBijective (sub (C a * X + C b)) (linear_bijective ha b),
      ⟨_, fun f => rfl⟩⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
    show (sub (C a * X + C b) X).eval x = g x
    rw [sub_X, hg]
    simp

/-- Step 3 and part (b): `φ_p ↦ ℓ_p⁻¹` is an isomorphism. -/
noncomputable def iso (K : Type*) [Field K] : Subst K ≃* Aff K :=
  MulEquiv.ofBijective (MonoidHom.mk' (fun θ => (toEll θ)⁻¹) fun θ η => by
    rw [toEll_mul, mul_inv_rev]) ((Equiv.inv (Aff K)).bijective.comp toEll_bijective)

/-- `x.ring.free.substitutions.solution`. -/
theorem substitutions (K : Type*) [Field K] :
    -- `φ_p` is the homomorphism of the problem, and `φ_p(f) = f(p)`
    (∀ (p : K[X]) (F : K[X] →+* K[X]), ((∀ c, F (C c) = C c) ∧ F X = p) ↔ F = sub p) ∧
    (∀ p f : K[X], sub p f = ∑ i ∈ f.support, C (f.coeff i) * p ^ i) ∧
    -- (a)
    (∀ p : K[X], Function.Bijective (sub p) ↔ p.degree = 1) ∧
    (∀ a b : K, a ≠ 0 → Function.LeftInverse (sub (C a⁻¹ * (X - C b))) (sub (C a * X + C b)) ∧
      Function.RightInverse (sub (C a⁻¹ * (X - C b))) (sub (C a * X + C b))) ∧
    -- (b) the two groups, and the isomorphism
    (∀ θ : RingAut K[X], θ ∈ Subst K ↔ ∃ p, ∀ f, θ f = sub p f) ∧
    (∀ g : Equiv.Perm K, g ∈ Aff K ↔ ∃ a b : K, a ≠ 0 ∧ ∀ x, g x = a * x + b) ∧
    (∃ e : Subst K ≃* Aff K, ∀ (θ : Subst K) (p : K[X]), (∀ f, θ.1 f = sub p f) →
      ∀ x, (e θ)⁻¹.1 x = p.eval x) ∧
    -- without the inverse the order is reversed
    ∀ (p q : K[X]) (x : K), sub p (sub q X) = sub p q ∧
      (sub p q).eval x = q.eval (p.eval x) := by
  refine ⟨fun p F => ⟨fun h => eq_sub h.1 h.2, ?_⟩, sub_apply, bijective_iff,
    fun a b ha => ⟨RingHom.congr_fun (linear_inverse ha b).2,
      RingHom.congr_fun (linear_inverse ha b).1⟩,
    fun _ => Iff.rfl, fun _ => Iff.rfl, ⟨iso K, fun θ p hp x => ?_⟩,
    fun p q x => ⟨by rw [sub_X], eval_sub p q x⟩⟩
  · rintro rfl
    exact ⟨sub_C p, sub_X p⟩
  · show ((toEll θ)⁻¹)⁻¹.1 x = _
    rw [inv_inv]
    show (θ.1 X).eval x = _
    rw [hp, sub_X]

end Arche.Lessons.First.W6Polynomials.Substitutions
