import Arche.Lessons.Invariants.KleinOrbits
import Arche.Lessons.Invariants.Invariant
import Arche.Lessons.Invariants.Shared
namespace Arche.Lessons.Invariants.KleinForms
noncomputable section
open MvPolynomial Arche.Lessons.Invariants.Invariant Arche.Lessons.Invariants.KleinGroup
open Arche.Lessons.Invariants.Shared (component_mul)

abbrev Form := MvPolynomial (Fin 2) ℂ

/-! ### Zeros of forms in two variables -/

/-- Homogeneous polynomials and multiplication of the variables by a common factor. -/
lemma scale {S : Type*} [CommRing S] [Algebra ℂ S] {F : Form} {d : ℕ} (hF : F.IsHomogeneous d)
    (c : S) (a : Fin 2 → S) : aeval (fun i => c * a i) F = c ^ d * aeval a F := by
  rw [as_sum F, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  have h : m 0 + m 1 = d := by
    have := hF (mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_two]
  rw [← h, Fin.prod_univ_two, Fin.prod_univ_two]
  ring

lemma eval_scale {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) (c : ℂ) (v : Fin 2 → ℂ) :
    eval (c • v) F = c ^ d * eval v F := scale hF c v

/-- The linear form `v₁ x - v₀ y`, which vanishes at the point `v`. -/
def line (v : Fin 2 → ℂ) : Form := C (v 1) * X 0 - C (v 0) * X 1

lemma eval_line (v w : Fin 2 → ℂ) : eval w (line v) = v 1 * w 0 - v 0 * w 1 := by simp [line]

lemma line_homogeneous (v : Fin 2 → ℂ) : (line v).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)

lemma line_ne {v : Fin 2 → ℂ} (hv : v ≠ 0) : line v ≠ 0 := by
  intro h
  apply hv
  have h0 := eval_line v ![1, 0]
  have h1 := eval_line v ![0, 1]
  rw [h] at h0 h1
  simp at h0 h1
  ext i; fin_cases i
  · exact h1
  · exact h0.symm

/-- A form that vanishes at `v` is divisible by the linear form of `v`. -/
lemma line_dvd {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h : eval v F = 0) : line v ∣ F := by
  obtain ⟨s, t, st⟩ : ∃ s t : ℂ, s * v 0 + t * v 1 = 1 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> assumption)
      exact ⟨0, (v 1)⁻¹, by rw [zero_mul, zero_add, inv_mul_cancel₀ h1]⟩
    · exact ⟨(v 0)⁻¹, 0, by rw [zero_mul, add_zero, inv_mul_cancel₀ h0]⟩
  have hst : C s * C (v 0) + C t * C (v 1) = (1 : Form) := by
    rw [← C_mul, ← C_mul, ← C_add, st, C_1]
  let Y : Form := C s * X 0 + C t * X 1
  let I := Ideal.span {line v}
  have e : Ideal.Quotient.mkₐ ℂ I =
      (Ideal.Quotient.mkₐ ℂ I).comp (aeval fun i => Y * C (v i)) := by
    ext i : 1
    rw [AlgHom.comp_apply, aeval_X]
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    fin_cases i
    · refine ⟨C t, ?_⟩
      simp only [Y, line, Fin.zero_eta]
      linear_combination -X 0 * hst
    · refine ⟨- C s, ?_⟩
      simp only [Y, line, Fin.mk_one]
      linear_combination -X 1 * hst
  have z : aeval (fun i => Y * C (v i)) F = 0 := by
    have : aeval (fun i => (C (v i) : Form)) F = C (eval v F) :=
      (aeval_algebraMap_apply (B := Form) v F)
    rw [scale hF, this, h, C_0, mul_zero]
  have := DFunLike.congr_fun e F
  rw [AlgHom.comp_apply, z, map_zero] at this
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

/-- The quotient of two forms is a form. -/
lemma cofactor {F a b : Form} {d e : ℕ} (hF : F.IsHomogeneous d) (nz : F ≠ 0)
    (ha : a.IsHomogeneous e) (h : F = a * b) : ∃ k, d = e + k ∧ b.IsHomogeneous k := by
  have c := component_mul ha d b
  rw [mul_comm, ← h, homogeneousComponent_eq_self hF] at c
  split at c
  · next le =>
    refine ⟨d - e, by omega, ?_⟩
    have a0 : a ≠ 0 := by rintro rfl; exact nz (by rw [h, zero_mul])
    rw [h, mul_comm] at c
    rw [mul_right_cancel₀ a0 c]
    exact homogeneousComponent_isHomogeneous _ _
  · exact absurd c nz

/-- A form that is not constant has a zero. -/
lemma exists_zero {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) (hd : 0 < d) :
    ∃ p : Pt, eval p.rep F = 0 := by
  obtain ⟨v, hv, h⟩ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ eval v F = 0 := by
    let A : Polynomial ℂ := aeval ![Polynomial.X, 1] F
    let B : Polynomial ℂ := aeval ![1, Polynomial.X] F
    have eA (t : ℂ) : A.eval t = eval ![t, 1] F := by
      have : (Polynomial.aeval t).comp (aeval ![Polynomial.X, 1]) = (aeval ![t, 1] : Form →ₐ[ℂ] ℂ) := by
        ext i : 1; fin_cases i <;> simp
      exact DFunLike.congr_fun this F
    have eB (t : ℂ) : B.eval t = eval ![1, t] F := by
      have : (Polynomial.aeval t).comp (aeval ![1, Polynomial.X]) = (aeval ![1, t] : Form →ₐ[ℂ] ℂ) := by
        ext i : 1; fin_cases i <;> simp
      exact DFunLike.congr_fun this F
    by_cases hA : A.degree = 0
    · -- no zero with `y = 1`, so `F = c y ^ d`
      obtain ⟨c, hc⟩ : ∃ c, A = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_eq_zero hA⟩
      refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
      have : Polynomial.X * (B - Polynomial.C c * Polynomial.X ^ d) = 0 := by
        apply Polynomial.funext
        intro t
        by_cases ht : t = 0
        · simp [ht]
        have : t • ![t⁻¹, 1] = ![1, t] := by
          ext i; fin_cases i <;> simp [ht]
        have := eval_scale hF t ![t⁻¹, 1]
        rw [‹t • ![t⁻¹, 1] = _›, ← eA, hc, Polynomial.eval_C] at this
        simp [eB, this]; right; ring
      have := (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
      rw [← eB, sub_eq_zero.mp this]
      simp [hd.ne']
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root A hA
      exact ⟨![t, 1], fun h => one_ne_zero (congrFun h 1), by rw [← eA]; exact ht⟩
  refine ⟨Projectivization.mk ℂ v hv, ?_⟩
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  change eval ((a : ℂ) • v) F = 0
  rw [eval_scale hF, h, mul_zero]

/-- Vanishing does not depend on the coordinates of the point. -/
lemma zero_mk {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    eval (Projectivization.mk ℂ v hv).rep F = 0 ↔ eval v F = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  change eval ((a : ℂ) • v) F = 0 ↔ _
  rw [eval_scale hF, mul_eq_zero, or_iff_right (pow_ne_zero _ a.ne_zero)]

lemma line_zero {p q : Pt} : eval q.rep (line p.rep) = 0 ↔ p = q := by
  rw [eval_line, sub_eq_zero]
  constructor
  · intro h
    rw [← p.mk_rep, ← q.mk_rep, mk_eq_iff]
    linear_combination -h
  · rintro rfl; ring

/-- The form with simple zeros at the points of a finite set. -/
def product (S : Finset Pt) : Form := ∏ p ∈ S, line p.rep

lemma product_homogeneous (S : Finset Pt) : (product S).IsHomogeneous S.card := by
  have := IsHomogeneous.prod S (fun p : Pt => line p.rep) (fun _ => 1) fun p _ => line_homogeneous _
  simpa [product] using this

lemma product_ne (S : Finset Pt) : product S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ => line_ne p.rep_ne_zero

lemma product_dvd {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) (S : Finset Pt)
    (h : ∀ p ∈ S, eval p.rep F = 0) : product S ∣ F := by
  classical
  by_cases nz : F = 0
  · rw [nz]; exact dvd_zero _
  induction S using Finset.induction_on with
  | empty => simp [product]
  | insert q S hq ih =>
    obtain ⟨E, hE⟩ := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
    obtain ⟨k, -, hk⟩ := cofactor hF nz (product_homogeneous S) hE
    have z := h q (Finset.mem_insert_self _ _)
    rw [hE, map_mul, mul_eq_zero] at z
    have z := z.resolve_left (by
      rw [product, map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun p hp e => ?_
      exact hq (line_zero.mp e ▸ hp))
    rw [product, Finset.prod_insert hq, mul_comm]
    rw [hE]
    exact mul_dvd_mul_left _ (line_dvd hk q.rep_ne_zero z)

/-! ### The action of the group on forms -/

/-- `G` acts on `ℂ[x, y]` by `g F = F ∘ g⁻¹`. -/
def act : Action ℂ G (Fin 2) := ofMatrices (Matrix.SpecialLinearGroup.toGL.comp G.subtype)

lemma eval_act (g : G) (F : Form) (v : Fin 2 → ℂ) :
    eval v (act.act g F) = eval ((g⁻¹).1.val.mulVec v) F := by
  change eval v (pullback (g⁻¹).1.val F) = _
  have : (aeval v : Form →ₐ[ℂ] ℂ).comp (pullback (g⁻¹).1.val) = aeval ((g⁻¹).1.val.mulVec v) := by
    ext i : 1
    fin_cases i <;> simp [pullback]
  exact DFunLike.congr_fun this F

lemma zero_act (g : G) {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) (p : Pt) :
    eval (g • p).rep (act.act g F) = 0 ↔ eval p.rep F = 0 := by
  have h : g • p = Projectivization.mk ℂ (g.1.val.mulVec p.rep)
      ((smul_ne_zero_iff_ne g.1).mpr p.rep_ne_zero) := by
    conv_lhs => rw [← p.mk_rep]
    exact Projectivization.smul_mk _ _
  rw [h, zero_mk (graded act g hF), eval_act, Matrix.mulVec_mulVec]
  have : (g⁻¹).1.val * g.1.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  rw [this, Matrix.one_mulVec]

lemma act_ne (g : G) {F : Form} (h : F ≠ 0) : act.act g F ≠ 0 := by
  intro e
  apply h
  have : act.act g⁻¹ (act.act g F) = F := by
    rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  rw [← this, e, map_zero]

lemma orbit_finite (p : Pt) : (MulAction.orbit G p).Finite := Set.finite_range fun g : G => g • p

/-- The points of an orbit. -/
def points (p : Pt) : Finset Pt := (orbit_finite p).toFinset

lemma mem_points {p q : Pt} : q ∈ points p ↔ q ∈ MulAction.orbit G p := by simp [points]

lemma card_points (p : Pt) : (points p).card = Nat.card (MulAction.orbit G p) := by
  rw [points, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (orbit_finite p)]

/-- The form with simple zeros at the points of the orbit of `p`. -/
def orbitForm (p : Pt) : Form := product (points p)

lemma orbitForm_eq {p q : Pt} (h : q ∈ MulAction.orbit G p) : orbitForm q = orbitForm p := by
  have : points q = points p := by
    ext r; rw [mem_points, mem_points, MulAction.orbit_eq_iff.mpr h]
  rw [orbitForm, this, orbitForm]

/-- `G` permutes the zeros, so it multiplies the form of an orbit by a character, and every character
is trivial. -/
lemma orbitForm_fixed (p : Pt) : orbitForm p ∈ fixed act := by
  have nz : orbitForm p ≠ 0 := product_ne _
  have hom : (orbitForm p).IsHomogeneous (points p).card := product_homogeneous _
  have ex (g : G) : ∃ c : ℂ, act.act g (orbitForm p) = C c * orbitForm p := by
    have dv : orbitForm p ∣ act.act g (orbitForm p) := by
      apply product_dvd (graded act g hom)
      intro q hq
      rw [mem_points] at hq
      have : eval (g • g⁻¹ • q).rep (act.act g (orbitForm p)) = 0 := by
        rw [zero_act g hom, orbitForm, product, map_prod]
        apply Finset.prod_eq_zero (i := g⁻¹ • q)
        · rw [mem_points]; obtain ⟨h, rfl⟩ := hq
          exact ⟨g⁻¹ * h, mul_smul _ _ _⟩
        · exact line_zero.mpr rfl
      rwa [smul_inv_smul] at this
    obtain ⟨b, hb⟩ := dv
    obtain ⟨k, hk, h0⟩ := cofactor (graded act g hom) (act_ne g nz) hom hb
    have : k = 0 := by omega
    subst this
    refine ⟨b.coeff 0, ?_⟩
    rw [hb, mul_comm]
    congr 1
    exact totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h0.totalDegree_le)
  choose χ hχ using ex
  have inj {a b : ℂ} (h : C a * orbitForm p = C b * orbitForm p) : a = b :=
    C_injective _ _ (mul_right_cancel₀ nz h)
  let χ' : G →* ℂ :=
    { toFun := χ
      map_one' := inj (by rw [← hχ, map_one, C_1, one_mul]; rfl)
      map_mul' := fun g h => inj (by
        rw [← hχ, map_mul, AlgHom.mul_apply, hχ h, map_mul, hχ g, C_mul]
        rw [show act.act g (C (χ h)) = C (χ h) from (act.act g).commutes _]
        ring) }
  intro g
  have := congrArg Units.val (character_trivial χ'.toHomUnits g)
  have h1 : χ g = 1 := this
  rw [hχ, h1, C_1, one_mul]

/-- An invariant form that vanishes at `p` is divisible by the form of the orbit, and the quotient is
an invariant form. -/
lemma divide {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) (inv : F ∈ fixed act) (nz : F ≠ 0) {p : Pt}
    (h : eval p.rep F = 0) : ∃ E k, F = orbitForm p * E ∧ E ∈ fixed act ∧ E.IsHomogeneous k ∧ E ≠ 0 ∧
      d = Nat.card (MulAction.orbit G p) + k := by
  obtain ⟨E, hE⟩ : orbitForm p ∣ F := by
    apply product_dvd hF
    intro q hq
    obtain ⟨g, rfl⟩ := mem_points.mp hq
    have := (zero_act g hF p).mpr h
    rwa [inv g] at this
  obtain ⟨k, hk, hom⟩ := cofactor hF nz (product_homogeneous _) hE
  rw [card_points] at hk
  refine ⟨E, k, hE, fun g => ?_, hom, ?_, hk⟩
  · have := inv g
    rw [hE, map_mul, orbitForm_fixed p g] at this
    exact mul_left_cancel₀ (product_ne _) this
  · rintro rfl; exact nz (by rw [hE, mul_zero])

/-- The degree of an invariant form is `12 a + 20 b + 30 c + 60 e`, with the numbers of orbits of
zeros. -/
lemma degrees (d : ℕ) : ∀ F : Form, F.IsHomogeneous d → F ∈ fixed act → F ≠ 0 →
    ∃ a b c e : ℕ, 12 * a + 20 * b + 30 * c + 60 * e = d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro F hF inv nz
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, 0, 0, 0, rfl⟩
    obtain ⟨p, hp⟩ := exists_zero hF hd
    obtain ⟨E, k, -, h1, h2, h3, h4⟩ := divide hF inv nz hp
    have oc := KleinOrbits.orbit_card p
    obtain ⟨a, b, c, e, h⟩ := ih k (by omega) E h2 h1 h3
    rcases oc with o | o | o | o
    · exact ⟨a + 1, b, c, e, by omega⟩
    · exact ⟨a, b + 1, c, e, by omega⟩
    · exact ⟨a, b, c + 1, e, by omega⟩
    · exact ⟨a, b, c, e + 1, by omega⟩

/-- A form of degree `0` is a constant. -/
lemma constant {E : Form} (h : E.IsHomogeneous 0) : ∃ c, E = C c :=
  ⟨E.coeff 0, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h.totalDegree_le)⟩

end
end Arche.Lessons.Invariants.KleinForms
