import Arche.Lessons.RiemannSurfaces.AlgebraicKummer
import Arche.Lessons.RiemannSurfaces.AlgebraicLift
import Arche.Lessons.RiemannSurfaces.Canonical
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Certificate for `x.geo.riemann-surfaces.fermat.solution`. -/

namespace Arche.Lessons.RiemannSurfaces.Fermat
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicModel AlgebraicKummer
  RiemannHurwitz Arche.Lessons.RiemannSurfaces.Canonical Arche.Lessons.RiemannSurfaces.Forms
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

/-- The polynomial `x ^ n + y ^ n - 1`. -/
def fermatPoly (n : ℕ) : ℂ[X][X] := C (X ^ n) + X ^ n - 1

lemma poly_eq (n : ℕ) : fermatPoly n = kum n (1 - X ^ n) := by
  rw [fermatPoly, kum, C_sub, C_1]; ring

variable {n : ℕ}

lemma eval_poly (a : ℂ) : (1 - X ^ n : ℂ[X]).eval a = 1 - a ^ n := by simp

/-- Each zero of `1 - x ^ n` is simple. -/
lemma simple (hn : n ≠ 0) {a : ℂ} (h : a ^ n = 1) : (1 - X ^ n : ℂ[X]).derivative.eval a ≠ 0 := by
  have a0 : a ≠ 0 := by rintro rfl; rw [zero_pow hn] at h; exact zero_ne_one h
  rw [derivative_sub, derivative_one, zero_sub, derivative_X_pow]
  simp [hn, a0]

lemma irreducible (hn : n ≠ 0) : Irreducible (fermatPoly n) := by
  rw [poly_eq]
  exact kum_irreducible hn (a := 1) (by simp) (simple hn (one_pow n))

lemma natDeg (hn : n ≠ 0) : (1 - X ^ n : ℂ[X]).natDegree = n ∧ (1 - X ^ n : ℂ[X]) ≠ 0 := by
  have e : (1 - X ^ n : ℂ[X]) = -(X ^ n - C 1) := by rw [C_1]; ring
  rw [e, natDegree_neg, natDegree_X_pow_sub_C]
  exact ⟨rfl, neg_ne_zero.mpr (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1)⟩

section step1
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {x y : X → OnePoint ℂ}

/-- Step 1: the canonical degree of the surface of `x ^ n + y ^ n - 1` is `n (n - 3)`. -/
theorem surface (hn : n ≠ 0) (M : Model (fermatPoly n) x y) :
    (¬ ∃ q, ∀ p, x p = q) ∧ IsDegree x n ∧
    (∀ a : ℂ, a ^ n = 1 → ∃ p, x ⁻¹' {(a : OnePoint ℂ)} = {p} ∧ ram x p = n) ∧
    (∀ p, (¬ ∃ a : ℂ, a ^ n = 1 ∧ x p = a) → ram x p = 1) ∧
    Nonzero (pull x dzSphere) ∧ ∀ w : Form X, Nonzero w → deg w = n * ((n : ℤ) - 3) := by
  have irr := irreducible hn
  have dg : (fermatPoly n).natDegree = n := by rw [poly_eq, kum_degree]
  have nc := M.nonconstant irr (by rwa [dg])
  have hd := M.degree irr (by rwa [dg])
  rw [dg] at hd
  have r0 p : ram x p ≠ 0 := (ram_pos M.hx nc p).ne'
  rw [poly_eq] at M
  have one (a : ℂ) (ha : a ^ n = 1) : ∃ p, x ⁻¹' {(a : OnePoint ℂ)} = {p} ∧ ram x p = n :=
    single hd hn a (fun p hp => ram_zero M hn hp (by rw [eval_poly, ha, sub_self]) (simple hn ha)
      (r0 p)) r0
  have other (p) (h : ¬ ∃ a : ℂ, a ^ n = 1 ∧ x p = a) : ram x p = 1 := by
    by_cases hp : x p = OnePoint.infty
    · exact ram_infty_one M hn nc (natDeg hn).2 (by rw [(natDeg hn).1]) hp
    · refine ram_other M hn nc hp fun e => h ⟨toC (x p), ?_, (coe_toC hp).symm⟩
      rw [eval_poly, sub_eq_zero] at e; exact e.symm
  obtain ⟨n1, -, e⟩ := stepThree M.hx hd sphere.1
  refine ⟨nc, hd, one, other, n1, fun w hw => ?_⟩
  let R : Finset (OnePoint ℂ) := (nthRootsFinset n (1 : ℂ)).map ⟨(↑), OnePoint.coe_injective⟩
  have mR (q) : q ∈ R ↔ ∃ a : ℂ, a ^ n = 1 ∧ q = a := by
    simp only [R, Finset.mem_map, mem_nthRootsFinset (Nat.pos_of_ne_zero hn)]
    exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩, fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩⟩
  have cR : R.card = n := by
    rw [Finset.card_map, (Complex.isPrimitiveRoot_exp n hn).card_nthRootsFinset]
  rw [Canonical.stepOne hw n1, e, sphere.2, sum_ram (R := R) (d := n), cR]
  · ring
  · intro q hq
    obtain ⟨a, ha, rfl⟩ := (mR q).mp hq
    exact one a ha
  · exact fun p hp => other p fun h => hp ((mR _).mpr h)

/-- The degrees of forms on the two surfaces of a nonconstant map. -/
lemma compare {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ConnectedSpace Z] [CompactSpace Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z] {f : Z → X} (hf : Holo f)
    (nf : ¬ ∃ q, ∀ t, f t = q) {v : Form Z} {w : Form X} (hv : Nonzero v) (hw : Nonzero w) :
    ∃ δ : ℕ, 1 ≤ δ ∧ (δ : ℤ) * deg w ≤ deg v := by
  obtain ⟨-, -, δ, h1, hδ⟩ := stepTwo hf nf
  obtain ⟨n1, -, e⟩ := stepThree hf hδ hw
  refine ⟨δ, h1, ?_⟩
  rw [Canonical.stepOne hv n1, e]
  have : 0 ≤ ∑ᶠ p, ((ram f p : ℤ) - 1) := finsum_nonneg fun p => by
    have := ram_pos hf nf p
    omega
  omega

end step1

/-! ### Step 2 -/

lemma holo_of_rat (u : RatFunc ℂ) : ∃ U : OnePoint ℂ → OnePoint ℂ, Holo U ∧
    (∃ t, U t ≠ OnePoint.infty) ∧ Sphere.IsQuotient U u.num u.denom ∧
    ((∃ q, ∀ t, U t = q) → ∃ c, u = RatFunc.C c) := by
  obtain ⟨U, hU, nU, qU, -⟩ := Sphere.exists_map u.num u.denom_ne_zero
  refine ⟨U, hU, nU, qU, ?_⟩
  rintro ⟨q, hq⟩
  obtain ⟨t, ht⟩ := nU
  obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (hq t ▸ ht)
  refine ⟨c, ?_⟩
  have e : u.num = C c * u.denom := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Infinite.mono (fun z hz => ?_)
      (Polynomial.finite_setOfPred_isRoot u.denom_ne_zero).infinite_compl
    have h0 : u.denom.eval z ≠ 0 := hz
    have := qU.2 z h0
    rw [hq, OnePoint.coe_eq_coe] at this
    change u.num.eval z = (C c * u.denom).eval z
    rw [eval_mul, eval_C, this, div_mul_cancel₀ _ h0]
  rw [← RatFunc.num_div_denom u]
  nth_rw 1 [e]
  rw [map_mul, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero u.denom_ne_zero),
    RatFunc.algebraMap_C]

lemma eval_eq {u v : RatFunc ℂ} (h : u ^ n + v ^ n = 1) {z : ℂ} (hu : u.denom.eval z ≠ 0)
    (hv : v.denom.eval z ≠ 0) :
    (u.num.eval z / u.denom.eval z) ^ n + (v.num.eval z / v.denom.eval z) ^ n = 1 := by
  have e : u.num ^ n * v.denom ^ n + v.num ^ n * u.denom ^ n = u.denom ^ n * v.denom ^ n := by
    apply RatFunc.algebraMap_injective ℂ
    have a := RatFunc.algebraMap_ne_zero u.denom_ne_zero
    have b := RatFunc.algebraMap_ne_zero v.denom_ne_zero
    rw [← RatFunc.num_div_denom u, ← RatFunc.num_div_denom v] at h
    simp only [map_add, map_mul, map_pow]
    rw [div_pow, div_pow, div_add_div _ _ (pow_ne_zero n a) (pow_ne_zero n b),
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero n a) (pow_ne_zero n b))] at h
    linear_combination h
  have := congrArg (Polynomial.eval z) e
  simp only [eval_add, eval_mul, eval_pow] at this
  rw [div_pow, div_pow, div_add_div _ _ (pow_ne_zero n hu) (pow_ne_zero n hv),
    div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero n hu) (pow_ne_zero n hv))]
  linear_combination this

lemma fermat_eval (a b : ℂ) : (fermatPoly n).evalEval a b = a ^ n + b ^ n - 1 := by
  rw [poly_eq, kum_eval, eval_poly]; ring

/-- Step 2 for `u` not constant. -/
lemma no_solution (hn : 3 ≤ n) {u v : RatFunc ℂ} (hu : ¬ ∃ c, u = RatFunc.C c) (h : u ^ n + v ^ n = 1) :
    False := by
  have n0 : n ≠ 0 := by omega
  obtain ⟨U, hU, -, qU, cU⟩ := holo_of_rat u
  obtain ⟨V, hV, -, qV, -⟩ := holo_of_rat v
  obtain ⟨X, _, _, _, _, _, _, x, y, M⟩ := exists_model (fermatPoly n) (irreducible n0)
    (by rw [poly_eq, kum_degree]; omega)
  obtain ⟨nc, -, -, -, nw, k⟩ := surface n0 M
  let S : Set (OnePoint ℂ) := {OnePoint.infty} ∪ (↑) '' ({z : ℂ | u.denom.IsRoot z} ∪ {z | v.denom.IsRoot z})
  have fS : S.Finite := (finite_singleton _).union (((finite_setOfPred_isRoot u.denom_ne_zero).union
    (finite_setOfPred_isRoot v.denom_ne_zero)).image _)
  obtain ⟨f, hf, nf, -, -⟩ := AlgebraicLift.lift M nc hU hV (fun e => hu (cU e)) fS fun t ht => by
    simp only [S, mem_union, not_or, mem_singleton_iff] at ht
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp ht.1
    have z1 : u.denom.eval z ≠ 0 := fun e => ht.2 ⟨z, .inl e, rfl⟩
    have z2 : v.denom.eval z ≠ 0 := fun e => ht.2 ⟨z, .inr e, rfl⟩
    rw [qU.2 z z1, qV.2 z z2, toC_coe, toC_coe, fermat_eval, eval_eq h z1 z2, sub_self]
    simp
  obtain ⟨δ, -, le⟩ := compare hf nf sphere.1 nw
  rw [sphere.2, k _ nw] at le
  have : (0 : ℤ) ≤ δ * (n * ((n : ℤ) - 3)) := by
    have : (0 : ℤ) ≤ (n : ℤ) - 3 := by omega
    positivity
  omega

/-- The solution for `n = 2`. -/
lemma explicit : ((1 - RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℂ) ^ 2 +
    (2 * RatFunc.X / (1 + RatFunc.X ^ 2)) ^ 2 = 1 ∧
    ¬ ∃ c, ((1 - RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℂ) = RatFunc.C c := by
  have ne : (1 + RatFunc.X ^ 2 : RatFunc ℂ) ≠ 0 := by
    have : (1 + X ^ 2 : ℂ[X]) ≠ 0 := fun e => by simpa using congrArg (Polynomial.eval 0) e
    simpa [RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero this
  refine ⟨by field_simp; ring, ?_⟩
  rintro ⟨c, hc⟩
  rw [div_eq_iff ne] at hc
  have : (1 - X ^ 2 : ℂ[X]) = C c * (1 + X ^ 2) := by
    apply RatFunc.algebraMap_injective ℂ
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hc
  have a := congrArg (Polynomial.eval 0) this
  have b := congrArg (Polynomial.eval 1) this
  simp at a b
  rw [← a] at b
  norm_num at b

/-- Certificate for `x.geo.riemann-surfaces.fermat.solution`: Fermat's equation has a solution in
rational functions, not both constant, only for `n = 2`; the surface of the equation has the
canonical degree `n (n - 3)`; and a nonconstant map does not increase the genus. -/
theorem fermat :
    (∀ n : ℕ, 2 ≤ n → ((∃ u v : RatFunc ℂ, ¬ ((∃ c, u = RatFunc.C c) ∧ ∃ c, v = RatFunc.C c) ∧
      u ^ n + v ^ n = 1) ↔ n = 2)) ∧
    ((1 - RatFunc.X ^ 2) / (1 + RatFunc.X ^ 2) : RatFunc ℂ) ^ 2 +
      (2 * RatFunc.X / (1 + RatFunc.X ^ 2)) ^ 2 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → Irreducible (fermatPoly n) ∧
      ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
        [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (x y : X → OnePoint ℂ), Model (fermatPoly n) x y →
        IsDegree x n ∧ (∃ w : Form X, Nonzero w) ∧
          ∀ w : Form X, Nonzero w → deg w = n * ((n : ℤ) - 3)) ∧
    ∀ (X Y : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
      [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] (a b : ℕ), IsGenus X a →
      IsGenus Y b → (∃ h : Y → OnePoint ℂ, Holo h ∧ ¬ ∃ q, ∀ p, h p = q) →
      ∀ f : X → Y, Holo f → (¬ ∃ q, ∀ p, f p = q) → b ≤ a := by
  refine ⟨fun n hn => ⟨?_, ?_⟩, explicit.1, fun n hn => ⟨irreducible (by omega), ?_⟩, ?_⟩
  · rintro ⟨u, v, nc, h⟩
    by_contra h2
    by_cases hu : ∃ c, u = RatFunc.C c
    · exact no_solution (n := n) (by omega) (fun hv => nc ⟨hu, hv⟩) ((add_comm _ _).trans h)
    · exact no_solution (by omega) hu h
  · rintro rfl
    exact ⟨_, _, fun h => explicit.2 h.1, explicit.1⟩
  · intro X _ _ _ _ _ _ x y M
    obtain ⟨-, a, -, -, b, c⟩ := surface (by omega) M
    exact ⟨a, ⟨_, b⟩, c⟩
  · rintro X Y _ _ _ _ _ _ _ _ _ _ _ _ a b ⟨⟨𝒯⟩, gX⟩ ⟨⟨𝒯'⟩, gY⟩ ⟨h, hh, nh⟩ f hf nf
    obtain ⟨-, sur, -⟩ := stepTwo hf nf
    obtain ⟨⟨w, hw⟩, kw⟩ := canonical_euler hh nh 𝒯'
    obtain ⟨⟨v, hv⟩, kv⟩ := canonical_euler (h := h ∘ f) (ContMDiff.comp hh hf)
      (fun ⟨q, hq⟩ => nh ⟨q, fun p => by obtain ⟨t, rfl⟩ := sur p; exact hq t⟩) 𝒯
    obtain ⟨δ, h1, le⟩ := compare hf nf hv hw
    rw [kv v hv, kw w hw, gX, gY] at le
    by_contra hlt
    have : (δ : ℤ) * -(2 - 2 * b) ≥ 1 * -(2 - 2 * b) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by omega)
    omega

end
end Arche.Lessons.RiemannSurfaces.Fermat
