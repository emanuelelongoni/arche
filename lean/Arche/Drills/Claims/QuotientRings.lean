import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Int.GCD
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

open Polynomial

namespace Arche.Drills.Claims.QuotientRings

/-!
Certificates for the claims of `library/pages/ring.quotient.ring.mathematics.yaml`.

Rings have a `1` and need not commute. A two-sided ideal is defined as on the page, as a subset
(`IsTwoSidedIdeal`), and so is a congruence (`IsCongruence`). The quotient ring itself is Mathlib's
`R ⧸ J`, where the class of `a` is `Ideal.Quotient.mk J a`.
-/

/-- The page's definition of an ideal: a subset that contains `0`, the sums and negatives of its
elements, and the products `r * a` and `a * r` for `a` in it and `r` in the ring. -/
structure IsTwoSidedIdeal {R : Type*} [Ring R] (I : Set R) : Prop where
  zero : (0 : R) ∈ I
  add : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I
  neg : ∀ a ∈ I, -a ∈ I
  left : ∀ r, ∀ a ∈ I, r * a ∈ I
  right : ∀ r, ∀ a ∈ I, a * r ∈ I

/-- A congruence: an equivalence relation that respects sums and products. -/
structure IsCongruence {R : Type*} [Ring R] (r : R → R → Prop) : Prop where
  equiv : Equivalence r
  add : ∀ a a' b b', r a a' → r b b' → r (a + b) (a' + b')
  mul : ∀ a a' b b', r a a' → r b b' → r (a * b) (a' * b')

/-- The set `I` is a two-sided ideal, and the quotient of `R` by it is isomorphic to `S` in such a way
that the class of `a` goes to `f a`. -/
def IsQuotientBy {R S : Type*} [Ring R] [Ring S] (I : Set R) (f : R →+* S) : Prop :=
  IsTwoSidedIdeal I ∧ ∃ (J : Ideal R) (_ : J.IsTwoSided), (J : Set R) = I ∧
    ∃ e : R ⧸ J ≃+* S, ∀ a, e (Ideal.Quotient.mk J a) = f a

/-- A ring map onto `S` that sends exactly `I` to zero makes `S` the quotient by `I`. -/
theorem isQuotientBy_of_surjective {R S : Type*} [Ring R] [Ring S] (I : Set R) (f : R →+* S)
    (hf : Function.Surjective f) (hI : ∀ a, f a = 0 ↔ a ∈ I) : IsQuotientBy I f := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, RingHom.ker f, inferInstance, ?_,
    RingHom.quotientKerEquivOfSurjective hf, fun _ => rfl⟩
  · simp [← hI]
  · intro a ha b hb
    rw [← hI] at *
    simp [ha, hb]
  · intro a ha
    rw [← hI] at *
    simp [ha]
  · intro r a ha
    rw [← hI] at *
    simp [ha]
  · intro r a ha
    rw [← hI] at *
    simp [ha]
  · ext a
    exact hI a

/-! ### Dual numbers -/

/-- The real polynomials modulo the multiples of `X ^ 2`. -/
abbrev Tile : Type := ℝ[X] ⧸ Ideal.span {(X : ℝ[X]) ^ 2}

/-- The class of `X`. -/
noncomputable def eps : Tile := Ideal.Quotient.mk _ X

/-- The class of the constant polynomial `a`. -/
noncomputable def re (a : ℝ) : Tile := Ideal.Quotient.mk _ (C a)

theorem eps_sq : eps ^ 2 = 0 := by
  rw [eps, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem sq_dvd_sub (p : ℝ[X]) : (X : ℝ[X]) ^ 2 ∣ p - (C (p.coeff 0) + C (p.coeff 1) * X) := by
  rw [X_pow_dvd_iff]
  intro d hd
  interval_cases d <;> simp

theorem re_add_eq (a b c d : ℝ) (h : re a + re b * eps = re c + re d * eps) : a = c ∧ b = d := by
  simp only [re, eps, ← map_mul, ← map_add] at h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [coeff_sub, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_succ,
    mul_zero, mul_one, add_zero, zero_add] at h0 h1
  exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩

/-- The claim `epsilon`. -/
theorem epsilon :
    eps ^ 2 = 0 ∧ eps ≠ 0 ∧
    (∀ c : Tile, ∃! p : ℝ × ℝ, c = re p.1 + re p.2 * eps) ∧
    (∀ a b c d : ℝ,
      (re a + re b * eps) * (re c + re d * eps) = re (a * c) + re (a * d + b * c) * eps) ∧
    ∀ r : ℝ, r ^ 2 = 0 → r = 0 := by
  refine ⟨eps_sq, ?_, ?_, ?_, fun r => pow_eq_zero_iff (two_ne_zero) |>.1⟩
  · intro h
    have := re_add_eq 0 1 0 0 (by simp [re, h])
    exact one_ne_zero this.2
  · intro c
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨(p.coeff 0, p.coeff 1), ?_, ?_⟩
    · simp only [re, eps, ← map_mul, ← map_add]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact sq_dvd_sub p
    · rintro ⟨a, b⟩ h
      have h' : Ideal.Quotient.mk (Ideal.span {(X : ℝ[X]) ^ 2}) p
          = re (p.coeff 0) + re (p.coeff 1) * eps := by
        simp only [re, eps, ← map_mul, ← map_add]
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact sq_dvd_sub p
      have := re_add_eq _ _ _ _ (h.symm.trans h')
      exact Prod.ext this.1 this.2
  · intro a b c d
    have e : re (a * c) = re a * re c := by simp [re]
    have e' : re (a * d + b * c) = re a * re d + re b * re c := by simp [re]
    rw [e, e']
    linear_combination re b * re d * eps_sq

/-! ### The table -/

/-- The ring of the real numbers `a + b√2` with rational `a`, `b`. -/
noncomputable def RootTwo : Subring ℝ where
  carrier := {r | ∃ a b : ℚ, r = a + b * √2}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    push_cast
    linear_combination (b * d : ℝ) * this

/-- The ring of the convergent sequences of real numbers, with the operations term by term. -/
def Convergent : Subring (ℕ → ℝ) where
  carrier := {s | ∃ l, Filter.Tendsto s Filter.atTop (nhds l)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.mul k⟩

/-- The limit of a convergent sequence, as a ring map. -/
noncomputable def limit : Convergent →+* ℝ where
  toFun s := s.2.choose
  map_zero' := tendsto_nhds_unique (0 : Convergent).2.choose_spec tendsto_const_nhds
  map_one' := tendsto_nhds_unique (1 : Convergent).2.choose_spec tendsto_const_nhds
  map_add' s t := tendsto_nhds_unique (s + t).2.choose_spec (s.2.choose_spec.add t.2.choose_spec)
  map_mul' s t := tendsto_nhds_unique (s * t).2.choose_spec (s.2.choose_spec.mul t.2.choose_spec)

theorem tendsto_limit (s : Convergent) : Filter.Tendsto s.1 Filter.atTop (nhds (limit s)) :=
  s.2.choose_spec

/-- The ring of the real matrices `(a b; 0 d)`. -/
def Upper : Subring (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {M | M 1 0 = 0}
  zero_mem' := rfl
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    simp [ha]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, ha, hb]

/-- The matrix `(a b; 0 d)`. -/
def upper (a b d : ℝ) : Upper := ⟨!![a, b; 0, d], show !![a, b; 0, d] 1 0 = 0 by simp⟩

/-- The two entries on the diagonal, as a ring map. -/
def diagonal : Upper →+* ℝ × ℝ where
  toFun M := (M.1 0 0, M.1 1 1)
  map_zero' := rfl
  map_one' := by ext <;> simp
  map_add' _ _ := rfl
  map_mul' M N := by
    have hM : M.1 1 0 = 0 := M.2
    have hN : N.1 1 0 = 0 := N.2
    ext <;> simp [Matrix.mul_apply, hM, hN]

/-- Restriction of the functions on `S` to a part `T`, as a ring map. -/
def restrict {S : Type*} (T : Set S) : (S → ℝ) →+* (T → ℝ) where
  toFun f t := f t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem aeval_eps (p : ℝ[X]) : aeval (DualNumber.eps : DualNumber ℝ) p
    = algebraMap ℝ _ (p.coeff 0) + algebraMap ℝ _ (p.coeff 1) * DualNumber.eps := by
  obtain ⟨q, hq⟩ := sq_dvd_sub p
  have := congrArg (aeval (DualNumber.eps : DualNumber ℝ)) hq
  simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, pow_two,
    DualNumber.eps_mul_eps, zero_mul] at this
  exact sub_eq_zero.1 this

theorem root_two_indep (a b : ℚ) (h : (a : ℝ) + b * √2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    refine irrational_sqrt_two ⟨-a / b, ?_⟩
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linarith
  subst hb
  exact ⟨by simpa using h, rfl⟩

theorem divide_by_sq_sub_two (p : ℚ[X]) :
    ∃ (q : ℚ[X]) (a b : ℚ), p = (X ^ 2 - C 2) * q + (C a + C b * X) := by
  have hm : (X ^ 2 - C 2 : ℚ[X]).Monic := monic_X_pow_sub_C 2 two_ne_zero
  have hd : (p %ₘ (X ^ 2 - C 2)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm (by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C] at this
      simp at this)
    rw [natDegree_X_pow_sub_C] at this
    omega
  obtain ⟨b, a, h⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  refine ⟨p /ₘ (X ^ 2 - C 2), a, b, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (X ^ 2 - C 2), h]
  ring

/-- `p ↦ p(√2)`, from the rational polynomials to the numbers `a + b√2`. -/
noncomputable def atRootTwo : ℚ[X] →+* RootTwo :=
  (aeval √2 : ℚ[X] →ₐ[ℚ] ℝ).toRingHom.codRestrict RootTwo fun p => by
    obtain ⟨q, a, b, rfl⟩ := divide_by_sq_sub_two p
    exact ⟨a, b, by simp⟩

theorem atRootTwo_val (p : ℚ[X]) : (atRootTwo p : ℝ) = aeval √2 p := rfl

/-- The claim `table`, one part for each row. -/
theorem table :
    -- whole numbers modulo the multiples of ten: ten classes, named by the last digit
    (IsQuotientBy {n : ℤ | 10 ∣ n} (Int.castRingHom (ZMod 10)) ∧ Nat.card (ZMod 10) = 10 ∧
      ∀ n d : ℕ, d < 10 → (Int.castRingHom (ZMod 10) n = Int.castRingHom (ZMod 10) d ↔ d = n % 10)) ∧
    -- real polynomials modulo the multiples of `X ^ 2`
    (IsQuotientBy {p : ℝ[X] | X ^ 2 ∣ p}
      (aeval (DualNumber.eps : DualNumber ℝ) : ℝ[X] →ₐ[ℝ] DualNumber ℝ).toRingHom ∧
      (DualNumber.eps : DualNumber ℝ) ^ 2 = 0) ∧
    -- rational polynomials modulo the multiples of `X ^ 2 - 2`
    (IsQuotientBy {p : ℚ[X] | X ^ 2 - C 2 ∣ p} atRootTwo ∧
      (∀ r : ℝ, r ∈ RootTwo ↔ ∃ a b : ℚ, r = a + b * √2) ∧
      ∀ p, (atRootTwo p : ℝ) = aeval √2 p) ∧
    -- convergent sequences modulo null sequences
    (IsQuotientBy {s : Convergent | Filter.Tendsto s.1 Filter.atTop (nhds 0)} limit ∧
      ∀ s : Convergent, Filter.Tendsto s.1 Filter.atTop (nhds (limit s))) ∧
    -- functions on `S` modulo those that vanish on `T`
    (∀ (S : Type*) (T : Set S), IsQuotientBy {f : S → ℝ | ∀ t ∈ T, f t = 0} (restrict T)) ∧
    -- upper triangular matrices modulo those with zero diagonal
    (IsQuotientBy {M : Upper | M.1 0 0 = 0 ∧ M.1 1 1 = 0} diagonal ∧
      (∀ M : Upper, diagonal M = (M.1 0 0, M.1 1 1)) ∧
      ∃ M N : Upper, M * N ≠ N * M) := by
  refine ⟨⟨isQuotientBy_of_surjective _ _ (ZMod.ringHom_surjective _) fun n => ?_, by simp, ?_⟩,
    ⟨isQuotientBy_of_surjective _ _ (fun c => ?_) fun p => ?_, ?_⟩,
    ⟨isQuotientBy_of_surjective _ _ ?_ fun p => ?_, fun _ => Iff.rfl, atRootTwo_val⟩,
    ⟨isQuotientBy_of_surjective _ _ (fun l => ?_) fun s => ?_, tendsto_limit⟩,
    fun S T => isQuotientBy_of_surjective _ _ (fun g => ?_) fun f => ?_,
    ⟨isQuotientBy_of_surjective _ _ (fun c => ?_) fun M => ?_, fun _ => rfl,
      upper 1 0 0, upper 0 1 0, fun h => ?_⟩⟩
  · exact ZMod.intCast_zmod_eq_zero_iff_dvd n 10
  · intro n d hd
    simp only [eq_intCast, Int.cast_natCast]
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hd, eq_comm]
  · refine ⟨C c.fst + C c.snd * X, ?_⟩
    change aeval _ _ = _
    rw [aeval_eps]
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  · change aeval _ _ = _ ↔ _
    rw [aeval_eps, Set.mem_ofPred_eq, X_pow_dvd_iff]
    constructor
    · intro h d hd
      have h0 := congrArg TrivSqZeroExt.fst h
      have h1 := congrArg TrivSqZeroExt.snd h
      simp [TrivSqZeroExt.algebraMap_eq_inl] at h0 h1
      interval_cases d <;> assumption
    · intro h
      simp [h 0 (by norm_num), h 1 (by norm_num)]
  · rw [pow_two, DualNumber.eps_mul_eps]
  · rintro ⟨_, a, b, rfl⟩
    exact ⟨C a + C b * X, Subtype.ext (by simp [atRootTwo_val])⟩
  · rw [← Subtype.coe_inj, atRootTwo_val]
    constructor
    · intro h
      obtain ⟨q, a, b, rfl⟩ := divide_by_sq_sub_two p
      have := root_two_indep a b (by simpa using h)
      exact ⟨q, by simp [this.1, this.2]⟩
    · rintro ⟨q, rfl⟩
      simp
  · exact ⟨⟨fun _ => l, l, tendsto_const_nhds⟩,
      tendsto_nhds_unique (tendsto_limit _) tendsto_const_nhds⟩
  · exact ⟨fun h => h ▸ tendsto_limit s, fun h => tendsto_nhds_unique (tendsto_limit s) h⟩
  · classical
    exact ⟨fun s => if h : s ∈ T then g ⟨s, h⟩ else 0, funext fun t => by simp [restrict]⟩
  · exact ⟨fun h t ht => congrFun h ⟨t, ht⟩, fun h => funext fun t => h t t.2⟩
  · exact ⟨upper c.1 0 c.2, rfl⟩
  · exact Prod.ext_iff
  · have := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    simp [upper, Matrix.mul_apply] at this

/-- The claim `seven`. The list gives the third powers of `0, …, 6` in `ℤ/7`. -/
theorem seven :
    (¬ ∃ x y : ℤ, 7 * x ^ 3 + 2 = y ^ 3) ∧
    ([0, 1, 2, 3, 4, 5, 6].map fun a : ZMod 7 => a ^ 3) = [0, 1, 1, 6, 1, 6, 6] := by
  refine ⟨?_, by decide⟩
  rintro ⟨x, y, h⟩
  have h7 : ((7 * x ^ 3 + 2 : ℤ) : ZMod 7) = ((y ^ 3 : ℤ) : ZMod 7) := by rw [h]
  push_cast at h7
  have key : ∀ a b : ZMod 7, 7 * a ^ 3 + 2 ≠ b ^ 3 := by decide
  exact key _ _ h7

/-- The claim `tangent`: the value at `x + ε`, and the rule for products that comes from comparing
the coefficients of `ε` in `(fg)(x + ε) = f(x + ε) g(x + ε)`. -/
theorem tangent :
    (∀ (f : ℝ[X]) (x : ℝ),
      aeval (re x + eps) f = re (f.eval x) + re (f.derivative.eval x) * eps) ∧
    (∀ (f g : ℝ[X]) (x : ℝ), aeval (re x + eps) (f * g)
      = re (f.eval x * g.eval x)
        + re (f.eval x * g.derivative.eval x + f.derivative.eval x * g.eval x) * eps) ∧
    ∀ f g : ℝ[X], derivative (f * g) = f * derivative g + derivative f * g := by
  have key : ∀ (f : ℝ[X]) (x : ℝ),
      aeval (re x + eps) f = re (f.eval x) + re (f.derivative.eval x) * eps := by
    intro f x
    rw [aeval_add_of_sq_eq_zero _ _ _ eps_sq]
    have h : ∀ p : ℝ[X], aeval (re x) p = re (p.eval x) := fun p =>
      aeval_algebraMap_apply_eq_algebraMap_eval x p
    rw [h, h]
  have prod : ∀ (f g : ℝ[X]) (x : ℝ), aeval (re x + eps) (f * g)
      = re (f.eval x * g.eval x)
        + re (f.eval x * g.derivative.eval x + f.derivative.eval x * g.eval x) * eps := by
    intro f g x
    rw [map_mul, key, key, epsilon.2.2.2.1]
  refine ⟨key, prod, fun f g => Polynomial.funext fun x => ?_⟩
  have := (re_add_eq _ _ _ _ ((key (f * g) x).symm.trans (prod f g x))).2
  simpa using this

theorem IsTwoSidedIdeal.congruence {R : Type*} [Ring R] {I : Set R} (h : IsTwoSidedIdeal I) :
    IsCongruence fun a b => a - b ∈ I where
  equiv :=
    { refl := fun a => by simpa using h.zero
      symm := fun {a b} k => by simpa using h.neg _ k
      trans := fun {a b c} k l => by simpa using h.add _ k _ l }
  add a a' b b' k l := by
    have := h.add _ k _ l
    rwa [show a - a' + (b - b') = a + b - (a' + b') by abel] at this
  mul a a' b b' k l := by
    have := h.add _ (h.left a _ l) _ (h.right b' _ k)
    rwa [show a * (b - b') + (a - a') * b' = a * b - a' * b' by noncomm_ring] at this

theorem IsCongruence.ideal {R : Type*} [Ring R] {r : R → R → Prop} (h : IsCongruence r) :
    IsTwoSidedIdeal {a | r a 0} where
  zero := h.equiv.refl 0
  add a ha b hb := by simpa using h.add _ _ _ _ ha hb
  neg a ha := by simpa using h.mul _ _ _ _ (h.equiv.refl (-1)) ha
  left s a ha := by simpa using h.mul _ _ _ _ (h.equiv.refl s) ha
  right s a ha := by simpa using h.mul _ _ _ _ ha (h.equiv.refl s)

theorem IsCongruence.iff_sub {R : Type*} [Ring R] {r : R → R → Prop} (h : IsCongruence r) (a b : R) :
    r a b ↔ r (a - b) 0 := by
  constructor
  · intro k
    simpa [sub_eq_add_neg] using h.add _ _ _ _ k (h.equiv.refl (-b))
  · intro k
    simpa using h.add _ _ _ _ k (h.equiv.refl b)

/-- Congruences and two-sided ideals correspond one to one: a congruence goes to its class of `0`, an
ideal `I` to the relation `a - b ∈ I`. -/
def congruenceEquivIdeal (R : Type*) [Ring R] :
    {r : R → R → Prop // IsCongruence r} ≃ {I : Set R // IsTwoSidedIdeal I} where
  toFun r := ⟨{a | r.1 a 0}, r.2.ideal⟩
  invFun I := ⟨fun a b => a - b ∈ I.1, I.2.congruence⟩
  left_inv r := Subtype.ext (funext fun a => funext fun b => propext (r.2.iff_sub a b).symm)
  right_inv I := Subtype.ext (Set.ext fun a => by simp)

/-- The claim `congruences-are-ideals`. -/
theorem congruences_are_ideals (R : Type*) [Ring R] :
    (∀ r : R → R → Prop, IsCongruence r →
      IsTwoSidedIdeal {a | r a 0} ∧ ∀ a b, r a b ↔ a - b ∈ {a | r a 0}) ∧
    (∀ I : Set R, IsTwoSidedIdeal I →
      IsCongruence (fun a b => a - b ∈ I) ∧ {a | a - 0 ∈ I} = I) ∧
    ∃ e : {r : R → R → Prop // IsCongruence r} ≃ {I : Set R // IsTwoSidedIdeal I},
      (∀ r, (e r).1 = {a | r.1 a 0}) ∧ ∀ I a b, (e.symm I).1 a b ↔ a - b ∈ I.1 :=
  ⟨fun _ h => ⟨h.ideal, h.iff_sub⟩, fun _ h => ⟨h.congruence, by simp⟩,
    congruenceEquivIdeal R, fun _ => rfl, fun _ _ _ => Iff.rfl⟩

/-- The claim `rivals`, one part for each row of the table of changes. -/
theorem rivals :
    -- `ℤ` in `ℚ`
    ((∀ a ∈ Set.range (Int.cast : ℤ → ℚ), ∀ b ∈ Set.range (Int.cast : ℤ → ℚ),
        a + b ∈ Set.range (Int.cast : ℤ → ℚ)) ∧
      (∀ a ∈ Set.range (Int.cast : ℤ → ℚ), -a ∈ Set.range (Int.cast : ℤ → ℚ)) ∧
      (1 : ℚ) - 0 ∈ Set.range (Int.cast : ℤ → ℚ) ∧
      (1 / 2 : ℚ) * 1 - 1 / 2 * 0 ∉ Set.range (Int.cast : ℤ → ℚ)) ∧
    -- the matrices whose second column is zero
    (let L : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | ∀ i, M i 1 = 0}
      let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
      let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
      0 ∈ L ∧ (∀ M ∈ L, ∀ N ∈ L, M + N ∈ L) ∧ (∀ M ∈ L, -M ∈ L) ∧ (∀ N, ∀ M ∈ L, N * M ∈ L) ∧
      A ∈ L ∧ A * B = B ∧ B ∉ L) ∧
    -- products of two even numbers
    ({n : ℤ | ∃ a b, Even a ∧ Even b ∧ n = a * b} = {n | 4 ∣ n} ∧
      Even (2 : ℤ) ∧ ¬ ∃ a b : ℤ, Even a ∧ Even b ∧ 2 = a * b) ∧
    -- an ideal that contains `1`
    ∀ (R : Type*) [Ring R] (I : Ideal R) [I.IsTwoSided], (1 : R) ∈ I →
      (∀ r, r ∈ I) ∧ Nat.card (R ⧸ I) = 1 := by
  have four : {n : ℤ | ∃ a b, Even a ∧ Even b ∧ n = a * b} = {n | 4 ∣ n} := by
    ext n
    constructor
    · rintro ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, rfl⟩
      exact ⟨a * b, by ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨2, 2 * k, even_two, even_two_mul k, by ring⟩
  refine ⟨⟨?_, ?_, ⟨1, by simp⟩, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨four, even_two, ?_⟩, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, by simp⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp⟩
  · rintro ⟨n, hn⟩
    have h : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
    have := Int.cast_injective h
    omega
  · intro i
    rfl
  · intro M hM N hN i
    simp [hM i, hN i]
  · intro M hM i
    simp [hM i]
  · intro N M hM i
    simp [Matrix.mul_apply, hM 0, hM 1]
  · intro i
    fin_cases i <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · intro h
    simpa using h 0
  · intro h
    have h' : (2 : ℤ) ∈ {n : ℤ | 4 ∣ n} := four ▸ h
    have h'' : (4 : ℤ) ∣ 2 := h'
    omega
  · intro R _ I _ h
    have all : ∀ r, r ∈ I := fun r => by simpa using I.mul_mem_left r h
    refine ⟨all, ?_⟩
    have : Subsingleton (R ⧸ I) := Ideal.Quotient.subsingleton_iff.2 ((Ideal.eq_top_iff_one I).2 h)
    exact Nat.card_unique

open scoped Pointwise in
/-- The claim `neighbours`. The class of `a` in a group is `{x | [x] = [a]}`, and the product of two
sets is the set of all products of their members. -/
theorem neighbours :
    IsEmpty (ZMod 10 →+* ℤ) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (a b : G),
      {x : G | (x : G ⧸ N) = a} * {x : G | (x : G ⧸ N) = b} = {x : G | (x : G ⧸ N) = a * b}) ∧
    ∀ k : ℤ, 1 ≤ k → ∀ m n : ℤ,
      Ideal.Quotient.mk (Ideal.span {(C k * X : ℤ[X])}) (C m)
        = Ideal.Quotient.mk (Ideal.span {(C k * X : ℤ[X])}) (C n) → m = n := by
  refine ⟨⟨fun f => ?_⟩, ?_, ?_⟩
  · have h : f 10 = 0 := by rw [show (10 : ZMod 10) = 0 from rfl, map_zero]
    rw [map_ofNat] at h
    norm_num at h
  · intro G _ N _ a b
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      simp only [Set.mem_ofPred_eq] at *
      simp [hy, hz]
    · intro hx
      simp only [Set.mem_ofPred_eq] at hx
      exact ⟨a, rfl, a⁻¹ * x, by simp [hx], by simp⟩
  · intro k _ m n h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
    obtain ⟨q, hq⟩ := h
    have := congrArg (eval 0) hq
    simp at this
    linarith

/-- The claim `no-way-back`. -/
theorem no_way_back :
    (∀ n : ℕ, 1 ≤ n → ∃ x : ZMod n, (2 * x - 1) * (3 * x - 1) = 0) ∧
    ¬ ∃ x : ℤ, (2 * x - 1) * (3 * x - 1) = 0 := by
  constructor
  · intro n hn
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
    obtain ⟨c, rfl⟩ := hm
    obtain ⟨p, q, hpq⟩ : IsCoprime ((2 : ℤ) ^ k) (2 * c + 1) :=
      IsCoprime.pow_left ⟨-c, 1, by ring⟩
    obtain ⟨v, w, hv⟩ : IsCoprime (3 : ℤ) (2 ^ k) := IsCoprime.pow_right ⟨1, -1, by norm_num⟩
    -- `u = c + 1` is the inverse of `2` modulo `m = 2c + 1`, and `v` that of `3` modulo `2 ^ k`
    let x : ℤ := (c + 1) * (p * 2 ^ k) + v * (q * (2 * c + 1))
    refine ⟨(x : ZMod _), ?_⟩
    have h1 : (2 * (c : ℤ) + 1) ∣ 2 * x - 1 :=
      ⟨1 - 2 * (c + 1) * q + 2 * v * q, by
        simp only [x]
        linear_combination (2 * ((c : ℤ) + 1)) * hpq⟩
    have h2 : (2 : ℤ) ^ k ∣ 3 * x - 1 :=
      ⟨3 * (c + 1) * p - 3 * v * p - w, by
        simp only [x]
        linear_combination (3 * v) * hpq + hv⟩
    have h3 : ((2 ^ k * (2 * c + 1) : ℕ) : ℤ) ∣ (2 * x - 1) * (3 * x - 1) := by
      push_cast
      rw [mul_comm (2 * x - 1)]
      exact mul_dvd_mul h2 h1
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h3
    push_cast at this ⊢
    exact this
  · rintro ⟨x, hx⟩
    rcases mul_eq_zero.1 hx with h | h <;> omega

end Arche.Drills.Claims.QuotientRings
