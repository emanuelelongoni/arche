import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Arche.Lessons.Differentials.Separable

namespace Arche.Lessons.Differentials.FalseSeparable
open IntermediateField Polynomial
open scoped KaehlerDifferential

variable (p : ℕ) [hp : Fact p.Prime]

/-- `t` is not a `p`-th power in `𝔽_p(t)`: `t v ^ p = u ^ p` would give `1 + p deg v = p deg u`. -/
theorem no_root (x : RatFunc (ZMod p)) : x ^ p ≠ RatFunc.X := by
  intro h
  have hv : x.denom ≠ 0 := x.denom_ne_zero
  have hv' : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hv
  have h1 : (X : (ZMod p)[X]) * x.denom ^ p = x.num ^ p := by
    refine RatFunc.algebraMap_injective (ZMod p) ?_
    rw [map_mul, map_pow, map_pow, RatFunc.algebraMap_X, ← h, ← mul_pow]
    congr 1
    nth_rewrite 1 [← x.num_div_denom]
    field_simp
  have h2 := congrArg natDegree h1
  rw [natDegree_mul X_ne_zero (pow_ne_zero _ hv), natDegree_X, natDegree_pow, natDegree_pow] at h2
  have h3 : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_right p _)).mp (h2 ▸ dvd_mul_right p _)
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp h3)

/-- A `p`-th root of an element `c` that is not a `p`-th power is a multiple root of its minimal
polynomial `x ^ p - c`. -/
theorem not_separable_root {M L : Type*} [Field M] [Field L] [Algebra M L] [CharP M p] [CharP L p]
    {a : L} {c : M} (hc : algebraMap M L c = a ^ p) (h : ∀ m : M, m ^ p ≠ c) :
    minpoly M a = X ^ p - C c ∧ ¬ IsSeparable M a := by
  have hmin := Separable.minpoly_pthRoot p (a := a) (c := c)
    (fun m hm => h m ((algebraMap M L).injective (by rw [map_pow, hm, hc]))) hc
  refine ⟨hmin, fun hs => ?_⟩
  have hd : derivative (minpoly M a) = 0 := by
    rw [hmin, derivative_sub, derivative_X_pow, CharP.cast_eq_zero]; simp
  have h1 : aeval a (derivative (minpoly M a)) ≠ 0 :=
    hs.aeval_derivative_ne_zero (minpoly.aeval M a)
  exact h1 (by rw [hd, map_zero])

/-- `K₀ = 𝔽_p(t)`. -/
abbrev Base : Type := RatFunc (ZMod p)

/-- An algebraic closure of `K₀`. -/
abbrev Big : Type := AlgebraicClosure (Base p)

/-- `t₀ = t`, and `t_{n+1}` is a root of `x ^ p - t_n`. -/
noncomputable def root : ℕ → Big p
  | 0 => algebraMap (Base p) (Big p) RatFunc.X
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (root n) hp.out.pos).choose

lemma root_succ (n : ℕ) : root p (n + 1) ^ p = root p n :=
  (IsAlgClosed.exists_pow_nat_eq (root p n) hp.out.pos).choose_spec

/-- The field `𝔽_p(t_n)`. -/
noncomputable abbrev stage (n : ℕ) : IntermediateField (ZMod p) (Big p) := adjoin (ZMod p) {root p n}

lemma stage_mono : Monotone (stage p) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [adjoin_le_iff, Set.singleton_subset_iff]
  change root p n ∈ stage p (n + 1)
  rw [← root_succ]
  exact pow_mem (mem_adjoin_simple_self _ _) _

lemma mem_union (z : Big p) : z ∈ (⨆ n, stage p n) ↔ ∃ n, z ∈ stage p n := by
  have h := coe_iSup_of_directed (stage_mono p).directed_le
  rw [← SetLike.mem_coe, h, Set.mem_iUnion]; rfl

lemma base_mem (x : Base p) : algebraMap (Base p) (Big p) x ∈ stage p 0 := by
  have h (q : (ZMod p)[X]) :
      algebraMap (Base p) (Big p) (algebraMap _ _ q) = aeval (root p 0) q := by
    rw [root, aeval_algebraMap_apply]
    congr 1
    rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  rw [mem_adjoin_simple_iff]
  exact ⟨x.num, x.denom, by rw [← h, ← h, ← map_div₀, x.num_div_denom]⟩

/-- `L`, the union of the fields `𝔽_p(t_n)`, as an extension of `K₀ = 𝔽_p(t₀)`. -/
noncomputable def union : IntermediateField (Base p) (Big p) :=
  { (⨆ n, stage p n).toSubfield with
    algebraMap_mem' := fun x => (mem_union p _).mpr ⟨0, base_mem p x⟩ }

lemma mem_L (z : Big p) : z ∈ union p ↔ ∃ n, z ∈ stage p n := mem_union p z

/-- A quotient of polynomials in `t_n = t_{n+1} ^ p` is the `p`-th power of the same quotient in
`t_{n+1}`, as `a ^ p = a` for the coefficients. -/
theorem pth_power (z : union p) : ∃ c : union p, c ^ p = z := by
  obtain ⟨n, hn⟩ := (mem_L p z).mp z.2
  obtain ⟨u, v, huv⟩ := (mem_adjoin_simple_iff _ _).mp hn
  have h (q : (ZMod p)[X]) : aeval (root p (n + 1)) q ^ p = aeval (root p n) q := by
    rw [← map_pow, ← ZMod.expand_card, expand_aeval, root_succ]
  refine ⟨⟨aeval (root p (n + 1)) u / aeval (root p (n + 1)) v,
    (mem_L p _).mpr ⟨n + 1, (mem_adjoin_simple_iff _ _).mpr ⟨u, v, rfl⟩⟩⟩, Subtype.ext ?_⟩
  change (_ / _) ^ p = (z : Big p)
  rw [div_pow, h, h, huv]

omit hp in
/-- If every element is a `p`-th power in characteristic `p`, there are no differentials:
`d(c ^ p) = p c ^ (p - 1) dc = 0`. -/
theorem no_differentials {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP L p]
    (h : ∀ z : L, ∃ c, c ^ p = z) : Subsingleton (Ω[L⁄K]) := by
  rw [← Submodule.subsingleton_iff L, ← subsingleton_iff_bot_eq_top,
    ← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, rfl⟩ := h b
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]

/-- The root `t₁` as an element of `L`, and `t`. -/
noncomputable def elt (n : ℕ) : union p :=
  ⟨root p n, (mem_L p _).mpr ⟨n, mem_adjoin_simple_self _ _⟩⟩

lemma elt_zero : elt p 0 = algebraMap (Base p) (union p) RatFunc.X := rfl

lemma elt_one : algebraMap (Base p) (union p) RatFunc.X = elt p 1 ^ p :=
  Subtype.ext (root_succ p 0).symm

instance : CharP (Base p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (Base p)).injective p
instance : CharP (union p) p := charP_of_injective_algebraMap (algebraMap (Base p) (union p)).injective p

/-- `t₁` is not separable over `K₀`. -/
theorem not_separable : ¬ IsSeparable (Base p) (elt p 1) :=
  (not_separable_root p (elt_one p) (no_root p)).2

/-- `t` is transcendental over `𝔽_p`. -/
theorem transcendental : Transcendental (ZMod p) (elt p 0) := by
  rw [elt_zero, transcendental_algebraMap_iff (algebraMap (Base p) (union p)).injective,
    ← RatFunc.algebraMap_X, transcendental_algebraMap_iff (RatFunc.algebraMap_injective (ZMod p))]
  exact Polynomial.transcendental_X (ZMod p)

/-- The refuted claim. -/
def Claim : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Subsingleton (Ω[L⁄K]) →
  ∀ z : L, IsAlgebraic K z ∧ IsSeparable K z

/-- ring.differentials.false-separable.witness -/
theorem certificate :
    -- the field `L`, for every prime `p`
    (∀ (p : ℕ) [Fact p.Prime],
      (∀ z : union p, ∃ c, c ^ p = z) ∧
      -- over `𝔽_p`
      Subsingleton (Ω[union p⁄ZMod p]) ∧ Transcendental (ZMod p) (elt p 0) ∧
      -- over `K₀ = 𝔽_p(t)`
      Subsingleton (Ω[union p⁄Base p]) ∧ (∀ z : union p, IsAlgebraic (Base p) z) ∧
      ¬ IsSeparable (Base p) (elt p 1) ∧
      -- infinitely many generators are needed
      (¬ ∃ s : Finset (union p), adjoin (ZMod p) (s : Set (union p)) = ⊤) ∧
      ¬ ∃ s : Finset (union p), adjoin (Base p) (s : Set (union p)) = ⊤) ∧
    ¬ Claim := by
  have main (p : ℕ) [Fact p.Prime] : Subsingleton (Ω[union p⁄Base p]) :=
    no_differentials p (pth_power p)
  constructor
  · intro p _
    have h1 : Subsingleton (Ω[union p⁄ZMod p]) := no_differentials p (pth_power p)
    refine ⟨pth_power p, h1, transcendental p, main p, fun z => ?_, not_separable p,
      fun hs => ?_, fun hs => ?_⟩
    · exact Algebra.IsAlgebraic.isAlgebraic z
    · exact transcendental p (((Separable.certificate _ _ hs).mp h1).2 (elt p 0)).isIntegral.isAlgebraic
    · exact not_separable p (((Separable.certificate _ _ hs).mp (main p)).2 _)
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact not_separable 2 (h (Base 2) (union 2) (main 2) (elt 2 1)).2

end Arche.Lessons.Differentials.FalseSeparable
