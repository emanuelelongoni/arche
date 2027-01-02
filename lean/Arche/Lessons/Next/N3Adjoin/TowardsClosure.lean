import Arche.Lessons.Next.N3Adjoin.OneRootEach
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# What one round contains

Certifies `x.fld.adjoin.towards-closure.solution`.
-/

namespace Arche.Lessons.Next.N3Adjoin.TowardsClosure

open Polynomial

universe u

/-! ### Step 1 -/

/-- Step 1. The product with the polynomial that has `-√2` in the place of `√2` is `X⁴ + 1`. -/
theorem step1 :
    (X ^ 2 + 1 - C √2 * X : ℝ[X]) * (X ^ 2 + 1 + C √2 * X) = (X ^ 2 + 1) ^ 2 - 2 * X ^ 2 ∧
    ((X ^ 2 + 1) ^ 2 - 2 * X ^ 2 : ℝ[X]) = X ^ 4 + 1 ∧
    0 < (X ^ 4 + 1 : ℚ[X]).natDegree ∧
    (X ^ 2 - C √2 * X + 1 : ℝ[X]) ∣ (X ^ 4 + 1 : ℚ[X]).map (algebraMap ℚ ℝ) := by
  have h2 : (C √2 : ℝ[X]) ^ 2 = 2 := by
    rw [← C_pow, Real.sq_sqrt (by norm_num)]; rfl
  have h1 : (X ^ 2 + 1 - C √2 * X : ℝ[X]) * (X ^ 2 + 1 + C √2 * X) =
      (X ^ 2 + 1) ^ 2 - 2 * X ^ 2 := by
    linear_combination -(X ^ 2 : ℝ[X]) * h2
  have h3 : ((X ^ 2 + 1) ^ 2 - 2 * X ^ 2 : ℝ[X]) = X ^ 4 + 1 := by ring
  refine ⟨h1, h3, ?_, X ^ 2 + 1 + C √2 * X, ?_⟩
  · rw [← C_1, natDegree_X_pow_add_C]; norm_num
  · rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one, ← h3, ← h1]
    ring

/-! ### Step 2 -/

/-- The equation `Y² = t` has no solution in the field of rational functions: in `t b² = a²` the
left side has odd degree and the right side has even degree. -/
theorem no_root {F : Type*} [Field F] (r : RatFunc F) : r ^ 2 ≠ RatFunc.X := by
  intro h
  let a := r.num
  let b := r.denom
  have hb : b ≠ 0 := r.denom_ne_zero
  have hb' : algebraMap F[X] (RatFunc F) b ≠ 0 := RatFunc.algebraMap_ne_zero hb
  have e : X * b ^ 2 = a ^ 2 := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X, ← h]
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hb')
  have hd := congrArg natDegree e
  rw [natDegree_X_mul (pow_ne_zero 2 hb), natDegree_pow, natDegree_pow] at hd
  omega

/-- Step 2. For an algebraic closure `C` of `ℚ` and `E = C(t)`: every nonconstant polynomial over
`ℚ` has a root in `E`, but `Y² - t` has none, so `E` is not algebraically closed. This is no
contradiction, because `E` is not algebraic over `ℚ`. -/
theorem step2 (F : Type*) [Field F] [Algebra ℚ F] [IsAlgClosure ℚ F] :
    (∀ f : ℚ[X], 0 < f.natDegree → ∃ x : RatFunc F, f.eval₂ (algebraMap ℚ (RatFunc F)) x = 0) ∧
    (∀ x : RatFunc F, (X ^ 2 - C RatFunc.X : (RatFunc F)[X]).eval x ≠ 0) ∧
    ¬ IsAlgClosed (RatFunc F) ∧ ¬ Algebra.IsAlgebraic ℚ (RatFunc F) := by
  have hF : IsAlgClosed F := IsAlgClosure.isAlgClosed ℚ
  have hr (x : RatFunc F) : (X ^ 2 - C RatFunc.X : (RatFunc F)[X]).eval x ≠ 0 := by
    rw [eval_sub, eval_pow, eval_X, eval_C]
    exact sub_ne_zero.mpr (no_root x)
  refine ⟨fun f hf => ?_, hr, fun hc => ?_, fun halg => ?_⟩
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero F f (natDegree_pos_iff_degree_pos.mp hf).ne'
    refine ⟨algebraMap F (RatFunc F) x, ?_⟩
    have h1 := congrArg (algebraMap F (RatFunc F)) hx
    rwa [aeval_def, hom_eval₂, map_zero, Subsingleton.elim
      ((algebraMap F (RatFunc F)).comp (algebraMap ℚ F)) (algebraMap ℚ (RatFunc F))] at h1
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 2 - C RatFunc.X : (RatFunc F)[X])
      (by rw [degree_X_pow_sub_C two_pos]; decide)
    exact hr x hx
  · obtain ⟨p, hp, h0⟩ := halg.isAlgebraic (RatFunc.X : RatFunc F)
    refine RatFunc.transcendental_X (K := F) ⟨p.map (algebraMap ℚ F), Polynomial.map_ne_zero hp, ?_⟩
    rwa [aeval_def, eval₂_map, Subsingleton.elim
      ((algebraMap F (RatFunc F)).comp (algebraMap ℚ F)) (algebraMap ℚ (RatFunc F)), ← aeval_def]

/-! ### Step 3 -/

section Tower

variable {K : Type u} [Field K]

/-- The fields `K = K₀, K₁, K₂, …` for the list `f₀, f₁, f₂, …`: the field `K_{n+1}` contains `K_n`
and is generated over it by one root `a_n` of `f_n`. -/
structure Tower (f : ℕ → K[X]) where
  /-- The field `K_n`. -/
  F : ℕ → Type u
  [field : ∀ n, Field (F n)]
  /-- The inclusion of `K_n` in `K_{n+1}`. -/
  next : ∀ n, F n →+* F (n + 1)
  /-- The inclusion of `K` in `K_n`. -/
  base : ∀ n, K →+* F n
  base_zero : Function.Bijective (base 0)
  base_succ : ∀ n, base (n + 1) = (next n).comp (base n)
  /-- The root of `f_n` that is adjoined. -/
  a : ∀ n, F (n + 1)
  root : ∀ n, (f n).eval₂ (base (n + 1)) (a n) = 0
  generated : ∀ n, Subfield.closure (Set.range (next n) ∪ {a n}) = ⊤

attribute [instance] Tower.field

/-- `C`, with maps `ι_n : K_n → C`, is the union of the chain. -/
structure Tower.Union {f : ℕ → K[X]} (T : Tower f) (C : Type u) [Field C] where
  /-- The inclusion of `K_n` in the union. -/
  ι : ∀ n, T.F n →+* C
  compat : ∀ n, (ι (n + 1)).comp (T.next n) = ι n
  covers : ∀ x : C, ∃ n y, ι n y = x

/-- One uses only that a single nonconstant polynomial has a root in some extension, which may be
taken to be generated by the root. -/
theorem one_step (L : Type u) [Field L] (g : L[X]) (hg : 0 < g.natDegree) :
    ∃ (M : Type u) (_ : Field M) (e : L →+* M) (a : M), g.eval₂ e a = 0 ∧
      Subfield.closure (Set.range e ∪ {a}) = ⊤ := by
  have : Fact (Irreducible g.factor) := ⟨irreducible_factor g⟩
  refine ⟨AdjoinRoot g.factor, inferInstance, AdjoinRoot.of g.factor, AdjoinRoot.root g.factor,
    eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (factor_dvd_of_natDegree_ne_zero hg.ne')
      (AdjoinRoot.eval₂_root _), ?_⟩
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
    (pow_mem (Subfield.subset_closure (Or.inr rfl)) i)

/-- The tower exists: repeat the single step. -/
theorem exists_tower (f : ℕ → K[X]) (hf : ∀ n, 0 < (f n).natDegree) : Nonempty (Tower f) := by
  classical
  choose M hM e a hroot hgen using one_step.{u}
  -- an extension of `K`
  let S := Σ' (L : Type u) (_ : Field L), K →+* L
  have hdeg (n : ℕ) (s : S) : letI := s.2.1; 0 < ((f n).map s.2.2).natDegree := by
    let _ := s.2.1
    rw [natDegree_map]; exact hf n
  let step (n : ℕ) (s : S) : S :=
    let _ := s.2.1
    ⟨M s.1 _ (hdeg n s), hM s.1 _ (hdeg n s), (e s.1 _ (hdeg n s)).comp s.2.2⟩
  let st : ℕ → S := fun n => Nat.rec ⟨K, inferInstance, RingHom.id K⟩ step n
  let _ (n : ℕ) : Field (st n).1 := (st n).2.1
  exact ⟨{
    F := fun n => (st n).1
    next := fun n => e (st n).1 _ (hdeg n (st n))
    base := fun n => (st n).2.2
    base_zero := Function.bijective_id
    base_succ := fun n => rfl
    a := fun n => a (st n).1 _ (hdeg n (st n))
    root := fun n => by
      have := hroot (st n).1 _ (hdeg n (st n))
      rw [eval₂_map] at this
      exact this
    generated := fun n => hgen (st n).1 _ (hdeg n (st n)) }⟩

variable {f : ℕ → K[X]} (T : Tower f)

/-- The inclusion of `K_i` in `K_j` for `i ≤ j`. -/
def Tower.trans (i j : ℕ) (h : i ≤ j) : T.F i →+* T.F j :=
  Nat.leRec (motive := fun m _ => T.F i →+* T.F m) (RingHom.id _)
    (fun k _ g => (T.next k).comp g) h

theorem Tower.trans_self (i : ℕ) : T.trans i i le_rfl = RingHom.id _ := by
  simp [Tower.trans, Nat.leRec_self]

theorem Tower.trans_succ (i j : ℕ) (h : i ≤ j) :
    T.trans i (j + 1) (Nat.le_succ_of_le h) = (T.next j).comp (T.trans i j h) :=
  Nat.leRec_succ (motive := fun m _ => T.F i →+* T.F m) (RingHom.id _)
    (fun k _ g => (T.next k).comp g) h

instance Tower.directed : DirectedSystem T.F (fun i j h => ⇑(T.trans i j h)) where
  map_self := fun i x => by rw [T.trans_self]; rfl
  map_map := by
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => rw [T.trans_self]; rfl
    | succ k h ih =>
      rw [T.trans_succ j k h, T.trans_succ i k (hij.trans h), RingHom.comp_apply,
        RingHom.comp_apply, ih]

/-- The union of a chain of fields is a field. -/
theorem exists_union : ∃ (C : Type u) (_ : Field C), Nonempty (T.Union C) := by
  let _ : Field (Ring.DirectLimit T.F fun i j h => ⇑(T.trans i j h)) :=
    Field.DirectLimit.field T.F T.trans
  refine ⟨Ring.DirectLimit T.F fun i j h => ⇑(T.trans i j h), inferInstance, ⟨{
    ι := Ring.DirectLimit.of T.F fun i j h => ⇑(T.trans i j h)
    compat := fun n => RingHom.ext fun x => ?_
    covers := fun x => Ring.DirectLimit.exists_of x }⟩⟩
  have := Ring.DirectLimit.of_f (G := T.F) (f := fun i j h => ⇑(T.trans i j h)) (Nat.le_succ n) x
  rw [T.trans_succ n n le_rfl, T.trans_self] at this
  exact this

variable {T} {C : Type u} [Field C]

theorem ι_base (U : T.Union C) (n : ℕ) : (U.ι n).comp (T.base n) = (U.ι 0).comp (T.base 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [T.base_succ, ← RingHom.comp_assoc, U.compat, ih]

/-- Step 3. The union `C` of all `K_n` is an algebraic closure of `K`. -/
theorem step3 (hall : ∀ p : K[X], 0 < p.natDegree → ∃ n, f n = p) (hf : ∀ n, 0 < (f n).natDegree)
    (U : T.Union C) :
    letI : Algebra K C := ((U.ι 0).comp (T.base 0)).toAlgebra
    IsAlgClosure K C := by
  let _ : Algebra K C := ((U.ι 0).comp (T.base 0)).toAlgebra
  -- the root of `f_n` in `C`
  have hroot (n : ℕ) : aeval (U.ι (n + 1) (T.a n)) (f n) = 0 := by
    have h := congrArg (U.ι (n + 1)) (T.root n)
    rw [hom_eval₂, map_zero, ι_base] at h
    exact h
  -- each `K_n` is generated over `K` by finitely many algebraic elements
  have halg (n : ℕ) (y : T.F n) : U.ι n y ∈ algebraicClosure K C := by
    induction n with
    | zero =>
      obtain ⟨c, rfl⟩ := T.base_zero.2 y
      exact (algebraicClosure K C).algebraMap_mem c
    | succ n ih =>
      have hle : Subfield.closure (Set.range (T.next n) ∪ {T.a n}) ≤
          (algebraicClosure K C).toSubfield.comap (U.ι (n + 1)) := by
        refine Subfield.closure_le.mpr ?_
        rintro x (⟨z, rfl⟩ | rfl)
        · have := RingHom.congr_fun (U.compat n) z
          change U.ι (n + 1) (T.next n z) ∈ algebraicClosure K C
          rw [RingHom.comp_apply] at this
          rw [this]
          exact ih z
        · refine mem_algebraicClosure_iff.mpr ⟨f n, fun h => ?_, hroot n⟩
          have := hf n
          rw [h] at this
          simp at this
      rw [T.generated] at hle
      exact hle (Subfield.mem_top y)
  have : Algebra.IsAlgebraic K C := ⟨fun x => by
    obtain ⟨n, y, rfl⟩ := U.covers x
    exact mem_algebraicClosure_iff.mp (halg n y)⟩
  refine (OneRootEach.one_root_each fun p hp => ?_).2
  obtain ⟨n, rfl⟩ := hall p hp
  exact ⟨_, hroot n⟩

/-- The nonconstant polynomials over a countable field can be listed. -/
theorem exists_list (K : Type u) [Field K] [Countable K] : ∃ f : ℕ → K[X],
    (∀ n, 0 < (f n).natDegree) ∧ ∀ p : K[X], 0 < p.natDegree → ∃ n, f n = p := by
  have : Nonempty {p : K[X] // 0 < p.natDegree} := ⟨X, by rw [natDegree_X]; exact one_pos⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat {p : K[X] // 0 < p.natDegree}
  exact ⟨fun n => (g n).1, fun n => (g n).2, fun p hp =>
    (hg ⟨p, hp⟩).imp fun n h => congrArg Subtype.val h⟩

end Tower

/-- `x.fld.adjoin.towards-closure.solution`. (a) `X⁴ + 1` is divisible by `X² - √2 X + 1`.
(b) `C(t)` has a root of every nonconstant polynomial over `ℚ` and is not algebraically closed; it
is not algebraic over `ℚ`. (c) For a countable field `K` there is a list of the nonconstant
polynomials; for each list there are fields `K_n` as in the text; they have a union; and each union
is an algebraic closure of `K`. -/
theorem solution :
    ((X ^ 2 + 1 - C √2 * X : ℝ[X]) * (X ^ 2 + 1 + C √2 * X) = (X ^ 2 + 1) ^ 2 - 2 * X ^ 2 ∧
      ((X ^ 2 + 1) ^ 2 - 2 * X ^ 2 : ℝ[X]) = X ^ 4 + 1 ∧
      0 < (X ^ 4 + 1 : ℚ[X]).natDegree ∧
      (X ^ 2 - C √2 * X + 1 : ℝ[X]) ∣ (X ^ 4 + 1 : ℚ[X]).map (algebraMap ℚ ℝ)) ∧
    (∀ (F : Type*) [Field F] [Algebra ℚ F] [IsAlgClosure ℚ F],
      (∀ f : ℚ[X], 0 < f.natDegree →
        ∃ x : RatFunc F, f.eval₂ (algebraMap ℚ (RatFunc F)) x = 0) ∧
      (∀ x : RatFunc F, (X ^ 2 - C RatFunc.X : (RatFunc F)[X]).eval x ≠ 0) ∧
      ¬ IsAlgClosed (RatFunc F) ∧ ¬ Algebra.IsAlgebraic ℚ (RatFunc F)) ∧
    ∀ (K : Type u) [Field K] [Countable K],
      (∃ f : ℕ → K[X], (∀ n, 0 < (f n).natDegree) ∧
        ∀ p : K[X], 0 < p.natDegree → ∃ n, f n = p) ∧
      ∀ f : ℕ → K[X], (∀ n, 0 < (f n).natDegree) →
        (∀ p : K[X], 0 < p.natDegree → ∃ n, f n = p) →
        Nonempty (Tower f) ∧ ∀ T : Tower f,
          (∃ (C : Type u) (_ : Field C), Nonempty (T.Union C)) ∧
          ∀ (C : Type u) [Field C] (U : T.Union C),
            letI : Algebra K C := ((U.ι 0).comp (T.base 0)).toAlgebra
            IsAlgClosure K C :=
  ⟨step1, fun F _ _ _ => step2 F, fun K _ _ => ⟨exists_list K, fun f hf hall =>
    ⟨exists_tower f hf, fun T => ⟨exists_union T, fun _ _ U => step3 hall hf U⟩⟩⟩⟩

end Arche.Lessons.Next.N3Adjoin.TowardsClosure
