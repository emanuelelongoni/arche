import Arche.Lessons.RealClosed.OddDegree
import Arche.Lessons.RealClosed.AdjoinI

/-! # Real closed fields (logic.real.closed.proof) -/

open Polynomial IntermediateField
namespace Arche.Lessons.RealClosed.Closed
open Shared

universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Property (b): a polynomial that changes its sign has a root in between. -/
def RootsBetween (R : Type*) [Field R] [LinearOrder R] : Prop :=
  ∀ (f : R[X]) (a b : R), a < b →
    (f.eval a < 0 ∧ 0 < f.eval b ∨ 0 < f.eval a ∧ f.eval b < 0) → ∃ c, a < c ∧ c < b ∧ f.eval c = 0

/-- Property (d): the order does not extend to any algebraic extension `L ≠ R`. -/
def NoOrderedExtension (R : Type u) [Field R] [LinearOrder R] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra R L], Algebra.IsAlgebraic R L → OrderExtends R L →
    Function.Surjective (algebraMap R L)

/-! ### Step 1: from (a) to (b) -/

section StepOne
variable {E : Type*} [Field E] [Algebra R E] {i : E}

lemma eval_quadratic_pos (c b x : R) (hb : b ≠ 0) :
    0 < ((X - C c) ^ 2 + C (b ^ 2) : R[X]).eval x := by
  simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
  positivity

lemma natDegree_quadratic (c d : R) : ((X - C c) ^ 2 + C d : R[X]).natDegree = 2 := by
  compute_degree!

lemma irreducible_quadratic {c b : R} (hb : b ≠ 0) :
    Irreducible ((X - C c) ^ 2 + C (b ^ 2) : R[X]) := by
  have hd := natDegree_quadratic c (b ^ 2)
  refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2 ?_
  exact Multiset.eq_zero_of_forall_notMem fun x hx =>
    (eval_quadratic_pos c b x hb).ne' (isRoot_of_mem_roots hx)

/-- If `R(i)` is algebraically closed, an irreducible polynomial over `R` has the degree `1` or is, up
to a factor, of the form `(X-u)² + v²` with `v ≠ 0`. -/
lemma irreducible_form [IsAlgClosed E] (hi : i ^ 2 = -1) (hE : R⟮i⟯ = ⊤) {f : R[X]}
    (hf : Irreducible f) : f.natDegree = 1 ∨
      ∃ c u v : R, c ≠ 0 ∧ v ≠ 0 ∧ f = C c * ((X - C u) ^ 2 + C (v ^ 2)) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero E f (degree_pos_of_irreducible hf).ne'
  obtain ⟨u, v, rfl⟩ := exists_eq_add_mul hi hE z
  by_cases hv : v = 0
  · left
    have hu : f.IsRoot u := by
      have : algebraMap R E (f.eval u) = 0 := by
        rw [← aeval_algebraMap_apply_eq_algebraMap_eval]; simpa [hv] using hz
      exact (map_eq_zero _).1 this
    exact natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hf hu)
  · right
    refine ⟨f.leadingCoeff, u, v, leadingCoeff_ne_zero.2 hf.ne_zero, hv, ?_⟩
    have h1 := minpoly.eq_of_irreducible hf hz
    have h2 : ((X - C u) ^ 2 + C (v ^ 2) : R[X]) =
        minpoly R (algebraMap R E u + algebraMap R E v * i) := by
      refine minpoly.eq_of_irreducible_of_monic (irreducible_quadratic hv) ?_ (by monicity!)
      simp only [map_add, map_pow, map_sub, aeval_X, aeval_C]
      linear_combination algebraMap R E v ^ 2 * hi
    rw [h2, ← h1, mul_comm, mul_assoc, ← C_mul,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hf.ne_zero), C_1, mul_one]

/-- If `f` has different signs at `a` and `b`, so has some irreducible factor; it is not positive or
negative everywhere, so it has the degree `1` and a root between `a` and `b`. -/
lemma rootsBetween_of_isAlgClosed [IsAlgClosed E] (hi : i ^ 2 = -1) (hE : R⟮i⟯ = ⊤) :
    RootsBetween R := by
  intro f a b hab hf
  have hf' : f.eval a * f.eval b < 0 := by
    rcases hf with h | h
    · exact mul_neg_of_neg_of_pos h.1 h.2
    · exact mul_neg_of_pos_of_neg h.1 h.2
  clear hf
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hf'
  | unit f hu =>
    obtain ⟨c, -, rfl⟩ := isUnit_iff.1 hu
    simp only [eval_C] at hf'
    exact absurd hf' (not_lt.2 (mul_self_nonneg c))
  | mul g p _ hp ih =>
    by_cases hg : g.eval a * g.eval b < 0
    · obtain ⟨c, h1, h2, h3⟩ := ih hg
      exact ⟨c, h1, h2, by simp [h3]⟩
    have hp' : p.eval a * p.eval b < 0 := by
      simp only [eval_mul] at hf'
      by_contra! h
      push Not at hg
      nlinarith [mul_nonneg h hg]
    rcases irreducible_form hi hE hp with h1 | ⟨c, u, v, hc, hv, rfl⟩
    · obtain ⟨α, hα, β, rfl⟩ := natDegree_eq_one.1 h1
      simp only [eval_add, eval_mul, eval_C, eval_X] at hp'
      have h0 : α * (-β / α) + β = 0 := by field_simp; ring
      refine ⟨-β / α, ?_, ?_, by simp [h0]⟩
      · by_contra! h
        have e1 : (α * a + β) * (α * b + β) = α ^ 2 * ((a - -β / α) * (b - -β / α)) := by
          field_simp; ring
        rw [e1] at hp'
        have : 0 ≤ (a - -β / α) * (b - -β / α) := mul_nonneg (by linarith) (by linarith)
        nlinarith [mul_nonneg (sq_nonneg α) this]
      · by_contra! h
        have e1 : (α * a + β) * (α * b + β) = α ^ 2 * ((-β / α - a) * (-β / α - b)) := by
          field_simp; ring
        rw [e1] at hp'
        have : 0 ≤ (-β / α - a) * (-β / α - b) := mul_nonneg (by linarith) (by linarith)
        nlinarith [mul_nonneg (sq_nonneg α) this]
    · exfalso
      have h1 := eval_quadratic_pos u v a hv
      have h2 := eval_quadratic_pos u v b hv
      rw [eval_C_mul, eval_C_mul] at hp'
      nlinarith [mul_nonneg (mul_self_nonneg c) (mul_pos h1 h2).le]

end StepOne

/-! ### Step 2: from (b) to (c) -/

lemma squaresAndOddRoots_of_rootsBetween (h : RootsBetween R) : SquaresAndOddRoots R where
  square a ha := by
    obtain ⟨c, -, -, hc⟩ := h (X ^ 2 - C a) 0 (1 + a) (by linarith)
      (Or.inl ⟨by simpa using ha, by simp; nlinarith⟩)
    exact ⟨c, by simpa [sub_eq_zero] using hc⟩
  root f hf := by
    have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    obtain ⟨M, hM1, hM⟩ := exists_forall_sign_eval hf0
    have hpos : 0 < M := by linarith
    have h1 := hM M (le_abs_self M)
    have h2 := hM (-M) (by rw [abs_neg]; exact le_abs_self M)
    rw [hf.neg_pow, mul_neg] at h2
    rcases (leadingCoeff_ne_zero.2 hf0).lt_or_gt with hc | hc
    · rw [sign_neg (mul_neg_of_neg_of_pos hc (pow_pos hpos _)), sign_eq_neg_one_iff] at h1
      rw [sign_pos (neg_pos.2 (mul_neg_of_neg_of_pos hc (pow_pos hpos _))), sign_eq_one_iff] at h2
      obtain ⟨c, -, -, hc⟩ := h f (-M) M (by linarith) (Or.inr ⟨h2, h1⟩)
      exact ⟨c, hc⟩
    · rw [sign_pos (mul_pos hc (pow_pos hpos _)), sign_eq_one_iff] at h1
      rw [sign_neg (neg_neg_iff_pos.2 (mul_pos hc (pow_pos hpos _))), sign_eq_neg_one_iff] at h2
      obtain ⟨c, -, -, hc⟩ := h f (-M) M (by linarith) (Or.inl ⟨h2, h1⟩)
      exact ⟨c, hc⟩

/-! ### Step 3: from (c) to (a) and (d) -/

lemma isAlgClosed_withI (h : SquaresAndOddRoots R) : IsAlgClosed (WithI R) :=
  AdjoinI.isAlgClosed_adjoin_i h.square h.root WithI.i_sq WithI.adjoin_i

/-- An algebraic extension embeds in `R(i)`. If it is larger than `R`, it contains `i`, and `-1` is a
square there. -/
lemma noOrderedExtension (h : SquaresAndOddRoots R) : NoOrderedExtension R := by
  intro L _ _ _ hext x
  have := isAlgClosed_withI h
  let φ : L →ₐ[R] WithI R := IsAlgClosed.lift
  have hφ : Function.Injective φ := φ.toRingHom.injective
  obtain ⟨u, v, huv⟩ := exists_eq_add_mul WithI.i_sq WithI.adjoin_i (φ x)
  by_cases hv : v = 0
  · exact ⟨u, hφ (by rw [huv, hv, φ.commutes]; simp)⟩
  · exfalso
    obtain ⟨_, _, -⟩ := hext
    refine not_exists_sq ((x - algebraMap R L u) / algebraMap R L v) (hφ ?_)
    have hv' : algebraMap R (WithI R) v ≠ 0 := (_root_.map_ne_zero _).2 hv
    simp only [map_pow, map_div₀, map_sub, map_neg, map_one, φ.commutes, huv]
    rw [← WithI.i_sq (R := R)]
    congr 1
    field_simp
    ring

/-! ### Step 4: from (d) to (c) -/

lemma squaresAndOddRoots_of_noOrderedExtension (h : NoOrderedExtension R) :
    SquaresAndOddRoots R where
  square a ha := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R (AlgebraicClosure R) a)
      (n := 2) (by norm_num)
    obtain ⟨b, hb⟩ := h R⟮s⟯ inferInstance (OddDegree.extends_sqrt ha hs) (AdjoinSimple.gen R s)
    refine ⟨b, (algebraMap R (AlgebraicClosure R)).injective ?_⟩
    have := congrArg (algebraMap R⟮s⟯ (AlgebraicClosure R)) hb
    rw [AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply] at this
    rw [map_pow, this, hs]
  root f hf := by
    obtain ⟨p, hp, hpf, hodd⟩ := exists_irreducible_factor_odd _ f rfl hf
    have : Fact (Irreducible p) := ⟨hp⟩
    have : FiniteDimensional R (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
    obtain ⟨b, hb⟩ := h (AdjoinRoot p) inferInstance (OddDegree.extends_odd hodd)
      (AdjoinRoot.root p)
    refine ⟨b, eval_eq_zero_of_dvd_of_eval_eq_zero hpf ?_⟩
    apply (algebraMap R (AdjoinRoot p)).injective
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hb, map_zero]
    exact AdjoinRoot.eval₂_root p

/-! ### The theorem, and the consequences for later use -/

/-- For every model `E` of `R(i)`. -/
lemma isAlgClosed_iff {E : Type*} [Field E] [Algebra R E] {i : E} (hi : i ^ 2 = -1)
    (hE : R⟮i⟯ = ⊤) : IsAlgClosed E ↔ IsRealClosed R := by
  rw [← squaresAndOddRoots_iff_isRealClosed]
  exact ⟨fun _ => squaresAndOddRoots_of_rootsBetween (rootsBetween_of_isAlgClosed hi hE),
    fun h => AdjoinI.isAlgClosed_adjoin_i h.square h.root hi hE⟩

lemma tfae : List.TFAE [IsAlgClosed (WithI R), RootsBetween R, SquaresAndOddRoots R,
    NoOrderedExtension R] := by
  tfae_have 1 → 2 := fun _ => rootsBetween_of_isAlgClosed WithI.i_sq WithI.adjoin_i
  tfae_have 2 → 3 := squaresAndOddRoots_of_rootsBetween
  tfae_have 3 → 1 := isAlgClosed_withI
  tfae_have 3 → 4 := noOrderedExtension
  tfae_have 4 → 3 := squaresAndOddRoots_of_noOrderedExtension
  tfae_finish

lemma isRealClosed_of_noOrderedExtension (h : NoOrderedExtension R) : IsRealClosed R :=
  squaresAndOddRoots_iff_isRealClosed.1 (squaresAndOddRoots_of_noOrderedExtension h)

lemma le_of_sq_eq_sub {x y z : R} (h : z ^ 2 = y - x) : x ≤ y :=
  sub_nonneg.1 (h ▸ sq_nonneg z)

section Consequences
variable [hR : IsRealClosed R]

/-- Property (b) of a real closed field. -/
lemma rootsBetween : RootsBetween R :=
  (tfae.out 2 3).2 (squaresAndOddRoots_iff_isRealClosed.2 hR)

/-- A polynomial without a root in `[a, b]` has the same sign at `a` and at `b`. -/
lemma sign_eq_of_no_root {f : R[X]} {a b : R} (hab : a ≤ b)
    (h : ∀ c, a ≤ c → c ≤ b → f.eval c ≠ 0) :
    SignType.sign (f.eval a) = SignType.sign (f.eval b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have key := fun hs => rootsBetween f a b hab hs
  have hc : ¬ ∃ c, a < c ∧ c < b ∧ f.eval c = 0 := fun ⟨c, h1, h2, h3⟩ => h c h1.le h2.le h3
  rcases (h a le_rfl hab.le).lt_or_gt with h1 | h1 <;>
    rcases (h b hab.le le_rfl).lt_or_gt with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · exact absurd (key (Or.inl ⟨h1, h2⟩)) hc
  · exact absurd (key (Or.inr ⟨h1, h2⟩)) hc
  · rw [sign_pos h1, sign_pos h2]

lemma nonneg_iff (x : R) : 0 ≤ x ↔ ∃ y, y ^ 2 = x := by
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => hy ▸ sq_nonneg y⟩
  obtain ⟨b, -, hb⟩ := (squaresAndOddRoots_iff_isRealClosed.2 hR).exists_sqrt hx
  exact ⟨b, hb⟩

lemma exists_sq_eq_sub {x y : R} (h : x ≤ y) : ∃ z, z ^ 2 = y - x :=
  (nonneg_iff _).1 (sub_nonneg.2 h)

omit [LinearOrder R] [IsStrictOrderedRing R] hR in
/-- In every other order the squares are `≥ 0` too. So the orders agree. -/
lemma order_unique (o₁ o₂ : LinearOrder R) (h₁ : @IsStrictOrderedRing R _ o₁.toPartialOrder)
    (h₂ : @IsStrictOrderedRing R _ o₂.toPartialOrder) (hR : IsRealClosed R) (x y : R) :
    o₂.le x y ↔ o₁.le x y := by
  have key : ∀ x y : R, o₁.le x y → o₂.le x y := by
    intro x y hxy
    obtain ⟨z, hz⟩ := @exists_sq_eq_sub R _ o₁ h₁ hR x y hxy
    exact @le_of_sq_eq_sub R _ o₂ h₂ x y z hz
  refine ⟨fun h => ?_, key x y⟩
  rcases o₁.le_total x y with h' | h'
  · exact h'
  · rw [o₂.le_antisymm _ _ h (key _ _ h')]
    exact o₁.le_refl _

/-- The irreducible polynomials over a real closed field. -/
lemma irreducible_iff (f : R[X]) : Irreducible f ↔ f.natDegree = 1 ∨
    ∃ c u v : R, c ≠ 0 ∧ v ≠ 0 ∧ f = C c * ((X - C u) ^ 2 + C (v ^ 2)) := by
  constructor
  · have := isAlgClosed_withI (squaresAndOddRoots_iff_isRealClosed.2 hR)
    exact irreducible_form WithI.i_sq WithI.adjoin_i
  · rintro (h | ⟨c, u, v, hc, hv, rfl⟩)
    · exact irreducible_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2 h)
    · exact (irreducible_isUnit_mul (isUnit_C.2 hc.isUnit)).2 (irreducible_quadratic hv)

end Consequences

/-- logic.real.closed.proof. For an ordered field `R` the properties (a) to (d) are equivalent, and
they mean that `R` is real closed in the sense of Mathlib. In this case the elements `≥ 0` are the
squares, the order is the only one, and the irreducible polynomials are those of degree `1` and the
`c((X-u)² + v²)` with `c, v ≠ 0`. -/
theorem closed (R : Type u) [Field R] [order : LinearOrder R] [IsStrictOrderedRing R] :
    List.TFAE [
      IsAlgClosed (WithI R),
      ∀ (f : R[X]) (a b : R), a < b →
        (f.eval a < 0 ∧ 0 < f.eval b ∨ 0 < f.eval a ∧ f.eval b < 0) →
        ∃ c, a < c ∧ c < b ∧ f.eval c = 0,
      (∀ a : R, 0 < a → ∃ b, b ^ 2 = a) ∧ ∀ f : R[X], Odd f.natDegree → ∃ x, f.eval x = 0,
      ∀ (L : Type u) [Field L] [Algebra R L], Algebra.IsAlgebraic R L → OrderExtends R L →
        Function.Surjective (algebraMap R L),
      IsRealClosed R] ∧
    (IsRealClosed R →
      (∀ x : R, 0 ≤ x ↔ ∃ y, y ^ 2 = x) ∧
      (∀ o : LinearOrder R, @IsStrictOrderedRing R _ o.toPartialOrder →
        ∀ x y : R, o.le x y ↔ order.le x y) ∧
      ∀ f : R[X], Irreducible f ↔ f.natDegree = 1 ∨
        ∃ c u v : R, c ≠ 0 ∧ v ≠ 0 ∧ f = C c * ((X - C u) ^ 2 + C (v ^ 2))) := by
  refine ⟨?_, fun hR => ⟨nonneg_iff,
    fun o ho => order_unique order o inferInstance ho hR, irreducible_iff⟩⟩
  have h := tfae (R := R)
  have h3 : SquaresAndOddRoots R ↔
      (∀ a : R, 0 < a → ∃ b, b ^ 2 = a) ∧ ∀ f : R[X], Odd f.natDegree → ∃ x, f.eval x = 0 :=
    ⟨fun h => ⟨h.square, h.root⟩, fun h => ⟨h.1, h.2⟩⟩
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := (h.out 1 3).trans h3
  tfae_have 1 ↔ 4 := h.out 1 4
  tfae_have 1 ↔ 5 := isAlgClosed_iff WithI.i_sq WithI.adjoin_i
  tfae_finish

end Arche.Lessons.RealClosed.Closed
