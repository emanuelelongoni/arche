import Arche.Lessons.RealClosed.ProductSums
import Arche.Lessons.RealClosed.RingCones
import Arche.Lessons.RealClosed.Points
import Arche.Lessons.RealClosed.ClosureExists

/-! # The Positivstellensatz (logic.real.positivstellensatz.proof) -/

namespace Arche.Lessons.RealClosed.Positivstellensatz
open Shared ClosureExists Points ProductSums RingCones

universe u

/-! ### Step 2: no solution -/

section Main
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n m : ℕ}

/-- The elements of `T` are `≥ 0` on `W`. -/
lemma eval_nonneg_of_mem {g : Fin m → MvPolynomial (Fin n) R} {x : Fin n → R}
    (hx : ∀ i, 0 ≤ MvPolynomial.eval x (g i)) {t : MvPolynomial (Fin n) R} (ht : t ∈ T g) :
    0 ≤ MvPolynomial.eval x t := by
  refine T_subset (Q := {t | 0 ≤ MvPolynomial.eval x t}) g ?_ ?_ ?_ hx ht
  · intro a ha b hb; rw [Set.mem_ofPred_eq, map_add]; exact add_nonneg ha hb
  · intro a ha b hb; rw [Set.mem_ofPred_eq, map_mul]; exact mul_nonneg ha hb
  · intro a; simpa using mul_self_nonneg (MvPolynomial.eval x a)

/-- Part (a). -/
theorem empty_iff [IsRealClosed R] (g : Fin m → MvPolynomial (Fin n) R) :
    (¬ ∃ x : Fin n → R, ∀ i, 0 ≤ MvPolynomial.eval x (g i)) ↔ -1 ∈ T g := by
  refine ⟨fun hW => ?_, fun h ⟨x, hx⟩ => ?_⟩
  swap
  · have := eval_nonneg_of_mem hx h
    rw [map_neg, map_one] at this
    linarith
  by_contra hT
  -- `T` lies in a largest cone `P`.
  obtain ⟨P, hTP, hP⟩ := IsRingCone.exists_maximal
    (T := T g) ⟨T_add g, T_mul g, T_sq g, hT⟩
  have := IsRingCone.isPrime hP
  let A := MvPolynomial (Fin n) R
  let K := FractionRing (A ⧸ IsRingCone.support hP)
  obtain ⟨o, ho, hle⟩ := IsRingCone.exists_order hP K
  obtain ⟨S, _, _, _, _, hS⟩ := exists_realClosure K
  have := hS.closed
  let j : A →+* S := (algebraMap K S).comp (algebraMap A K)
  let _ : Algebra R S := (j.comp MvPolynomial.C).toAlgebra
  have hj : ∀ f, MvPolynomial.aeval (fun i => j (.X i)) f = j f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [RingHom.algebraMap_toAlgebra]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
  obtain ⟨x, hx, -⟩ := exists_point (S := S) (List.ofFn g) [] (fun i => j (.X i)) (by
    intro f hf
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hf
    rw [hj]
    have h1 := (hle (g i) 1 (by simp)).2 (by rw [mul_one]; exact hTP (T_mem g i))
    rw [map_one, div_one] at h1
    have := (hS.le_iff 0 (algebraMap A K (g i))).2 h1
    rwa [map_zero] at this) (by simp)
  exact hW ⟨x, fun i => hx _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)⟩

/-! ### Steps 3 and 4 -/

/-- Part (b). -/
theorem pos_iff [IsRealClosed R] (g : Fin m → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R) :
    (∀ x : Fin n → R, (∀ i, 0 ≤ MvPolynomial.eval x (g i)) → 0 < MvPolynomial.eval x f) ↔
      ∃ p ∈ T g, ∃ q ∈ T g, p * f = 1 + q := by
  constructor
  · intro h
    -- The system `g₁ ≥ 0, …, g_m ≥ 0, -f ≥ 0` has no solution.
    have hno : ¬ ∃ x : Fin n → R, ∀ i,
        0 ≤ MvPolynomial.eval x ((Fin.cons (-f) g : Fin (m + 1) → MvPolynomial (Fin n) R) i) := by
      rintro ⟨x, hx⟩
      have h1 := h x fun i => by simpa using hx i.succ
      have h2 := hx 0
      rw [Fin.cons_zero, map_neg] at h2
      linarith
    obtain ⟨q, hq, p, hp, h⟩ := T_cons g ((empty_iff _).1 hno)
    exact ⟨p, hp, q, hq, by linear_combination h⟩
  · rintro ⟨p, hp, q, hq, h⟩ x hx
    have h1 := congrArg (MvPolynomial.eval x) h
    rw [map_mul, map_add, map_one] at h1
    have h2 := eval_nonneg_of_mem hx hp
    have h3 := eval_nonneg_of_mem hx hq
    exact pos_of_mul_pos_right (by rw [h1]; linarith) h2

section Insert
variable {f : MvPolynomial (Fin n) R}

/-- Insert `Y = 1/f` in a polynomial with one more variable `Y`. -/
noncomputable def insert (f : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] FractionRing (MvPolynomial (Fin n) R) :=
  MvPolynomial.aeval (Fin.cons (algebraMap (MvPolynomial (Fin n) R) _ f)⁻¹
    fun i => algebraMap (MvPolynomial (Fin n) R) _ (.X i) :
      Fin (n + 1) → FractionRing (MvPolynomial (Fin n) R))

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma insert_zero : insert f (.X 0) = (algebraMap (MvPolynomial (Fin n) R) _ f)⁻¹ := by
  rw [insert, MvPolynomial.aeval_X, Fin.cons_zero]

omit [LinearOrder R] [IsStrictOrderedRing R] in
lemma insert_rename (p : MvPolynomial (Fin n) R) :
    insert f (MvPolynomial.rename Fin.succ p) = algebraMap _ _ p := by
  rw [insert, MvPolynomial.aeval_rename]
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact IsScalarTower.algebraMap_apply R _ _ a
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]; rfl

/-- After multiplication by a high power of `f` the result is a polynomial. -/
lemma exists_clear (hf : f ≠ 0) (a : MvPolynomial (Fin (n + 1)) R) : ∃ (k : ℕ)
    (c : MvPolynomial (Fin n) R), algebraMap _ _ f ^ k * insert f a = algebraMap _ _ c := by
  have hF : algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hf
  induction a using MvPolynomial.induction_on with
  | C a => exact ⟨0, .C a, by
      rw [pow_zero, one_mul, insert, MvPolynomial.aeval_C]
      exact IsScalarTower.algebraMap_apply R _ _ a⟩
  | add p q hp hq =>
    obtain ⟨k, c, h⟩ := hp
    obtain ⟨l, d, h'⟩ := hq
    exact ⟨k + l, f ^ l * c + f ^ k * d, by simp only [map_add, map_mul, map_pow, ← h, ← h']; ring⟩
  | mul_X p i hp =>
    obtain ⟨k, c, h⟩ := hp
    refine Fin.cases ⟨k + 1, c, ?_⟩ (fun i => ⟨k, c * .X i, ?_⟩) i
    · rw [map_mul, ← h, insert_zero, pow_succ]
      calc _ = algebraMap _ _ f ^ k * insert f p * (algebraMap _ _ f * (algebraMap _ _ f)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hF, mul_one]
    · rw [map_mul, map_mul, ← h, insert, MvPolynomial.aeval_X, Fin.cons_succ]
      ring

/-- The squares become squares: `f^{2k} t(1/f)` is an element of `T` for a suitable `k`. -/
lemma exists_clear_T (hf : f ≠ 0) (g : Fin m → MvPolynomial (Fin n) R)
    {t : MvPolynomial (Fin (n + 1)) R} (ht : t ∈ T fun i => MvPolynomial.rename Fin.succ (g i)) :
    ∃ k : ℕ, ∃ t' ∈ T g, algebraMap _ _ f ^ (2 * k) * insert f t = algebraMap _ _ t' := by
  refine T_subset (Q := {t | ∃ k : ℕ, ∃ t' ∈ T g,
    algebraMap _ _ f ^ (2 * k) * insert f t = algebraMap _ _ t'}) _ ?_ ?_ ?_ ?_ ht
  · rintro a ⟨k, c, hc, h⟩ b ⟨l, d, hd, h'⟩
    refine ⟨k + l, (f ^ l) ^ 2 * c + (f ^ k) ^ 2 * d,
      T_add g (T_mul g (T_sq g _) hc) (T_mul g (T_sq g _) hd), ?_⟩
    simp only [map_add, map_mul, map_pow, ← h, ← h']; ring
  · rintro a ⟨k, c, hc, h⟩ b ⟨l, d, hd, h'⟩
    refine ⟨k + l, c * d, T_mul g hc hd, ?_⟩
    simp only [map_mul, ← h, ← h']; ring
  · intro a
    obtain ⟨k, c, h⟩ := exists_clear hf a
    refine ⟨k, c * c, T_of_isSumSq g (.mul_self c), ?_⟩
    simp only [map_mul, ← h]; ring
  · exact fun i => ⟨0, g i, T_mem g i, by simp [insert_rename]⟩

end Insert

/-- Part (c). -/
theorem nonneg_iff [IsRealClosed R] (g : Fin m → MvPolynomial (Fin n) R)
    (f : MvPolynomial (Fin n) R) :
    (∀ x : Fin n → R, (∀ i, 0 ≤ MvPolynomial.eval x (g i)) → 0 ≤ MvPolynomial.eval x f) ↔
      ∃ p ∈ T g, ∃ q ∈ T g, ∃ k : ℕ, p * f = f ^ (2 * k) + q := by
  constructor
  swap
  · rintro ⟨p, hp, q, hq, k, h⟩ x hx
    by_contra! hneg
    have h1 := congrArg (MvPolynomial.eval x) h
    rw [map_mul, map_add, map_pow, pow_mul] at h1
    have h2 := mul_nonpos_of_nonneg_of_nonpos (eval_nonneg_of_mem hx hp) hneg.le
    have h3 := eval_nonneg_of_mem hx hq
    have h4 : 0 < (MvPolynomial.eval x f ^ 2) ^ k := pow_pos (by have := hneg.ne; positivity) k
    linarith
  intro h
  by_cases hf : f = 0
  · have h0 : (0 : MvPolynomial (Fin n) R) ∈ T g := T_of_isSumSq g .zero
    exact ⟨0, h0, 0, h0, 1, by simp [hf]⟩
  -- One more variable `Y`, and the conditions `-f ≥ 0` and `-(fY - 1)² ≥ 0`.
  let ι : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1)) R := MvPolynomial.rename Fin.succ
  let e : MvPolynomial (Fin (n + 1)) R := -(ι f * .X 0 - 1) ^ 2
  have hno : ¬ ∃ x : Fin (n + 1) → R, ∀ i, 0 ≤ MvPolynomial.eval x
      ((Fin.cons e (Fin.cons (-ι f) fun i => ι (g i) : Fin (m + 1) → MvPolynomial (Fin (n + 1)) R) :
        Fin (m + 2) → MvPolynomial (Fin (n + 1)) R) i) := by
    rintro ⟨x, hx⟩
    have hι : ∀ p, MvPolynomial.eval x (ι p) = MvPolynomial.eval (x ∘ Fin.succ) p := fun p =>
      MvPolynomial.eval_rename _ _ _
    have h1 := h (x ∘ Fin.succ) fun i => by simpa [hι] using hx i.succ.succ
    have h2 := hx (Fin.succ 0)
    rw [Fin.cons_succ, Fin.cons_zero, map_neg, hι] at h2
    have h3 : MvPolynomial.eval (x ∘ Fin.succ) f = 0 := by linarith
    have h4 := hx 0
    simp only [Fin.cons_zero, e, map_neg, map_pow, map_sub, map_mul, hι, h3, map_one] at h4
    norm_num at h4
  obtain ⟨a, ha, r, -, h1⟩ := T_cons _ ((empty_iff _).1 hno)
  obtain ⟨q, hq, p, hp, rfl⟩ := T_cons _ ha
  -- Insert `Y = 1/f`, and multiply by a power of `f`.
  have hF : algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hf
  have he : insert f e = 0 := by
    simp only [e, ι, map_neg, map_pow, map_sub, map_mul, map_one, insert_rename, insert_zero]
    rw [mul_inv_cancel₀ hF]
    simp
  have h2 := congrArg (insert f) h1
  simp only [map_add, map_mul, he, map_neg, map_one, ι, insert_rename] at h2
  obtain ⟨k, q', hq', h3⟩ := exists_clear_T hf g hq
  obtain ⟨l, p', hp', h4⟩ := exists_clear_T hf g hp
  refine ⟨(f ^ k) ^ 2 * p', T_mul g (T_sq g _) hp', (f ^ l) ^ 2 * q', T_mul g (T_sq g _) hq', k + l,
    IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin n) R)) ?_⟩
  simp only [map_add, map_mul, map_pow, ← h3, ← h4]
  linear_combination (algebraMap _ (FractionRing (MvPolynomial (Fin n) R)) f ^ (2 * (k + l))) * h2

/-- logic.real.positivstellensatz.proof. Let `R` be a real closed field, `g₁, …, g_m` and `f`
polynomials in `R[X₁, …, X_n]`, `W` the set of the `x ∈ R^n` with all `gᵢ(x) ≥ 0`, and `T` the set of the
sums `∑ s_e g₁^{e₁} ⋯ g_m^{e_m}` over `e ∈ {0,1}^m` with sums of squares `s_e`. (a) `W` is empty if and
only if `-1 ∈ T`. (b) `f > 0` on `W` if and only if `pf = 1 + q` for some `p, q ∈ T`. (c) `f ≥ 0` on `W`
if and only if `pf = f^{2k} + q` for some `p, q ∈ T` and `k ≥ 0`. -/
theorem positivstellensatz (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R)
    (W : Set (Fin n → R)) (hW : W = {x | ∀ i, 0 ≤ MvPolynomial.eval x (g i)}) :
    (W = ∅ ↔ -1 ∈ T g) ∧
    ((∀ x ∈ W, 0 < MvPolynomial.eval x f) ↔ ∃ p ∈ T g, ∃ q ∈ T g, p * f = 1 + q) ∧
    ((∀ x ∈ W, 0 ≤ MvPolynomial.eval x f) ↔
      ∃ p ∈ T g, ∃ q ∈ T g, ∃ k : ℕ, p * f = f ^ (2 * k) + q) := by
  subst hW
  refine ⟨?_, pos_iff g f, nonneg_iff g f⟩
  rw [← empty_iff, Set.eq_empty_iff_forall_notMem, not_exists]
  exact Iff.rfl

end Main
end Arche.Lessons.RealClosed.Positivstellensatz
