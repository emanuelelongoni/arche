import Arche.Lessons.Invariants.KleinForms

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.OrbitForms
noncomputable section

open MvPolynomial Arche.Lessons.Invariants.Invariant
open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open Arche.Lessons.Invariants.KleinForms (Form line product line_zero line_ne line_homogeneous
  product_homogeneous product_ne product_dvd cofactor exists_zero eval_scale zero_mk constant)

-- Use the determinant-one matrices, with the orbit and generator data of the poles theorem.
-- The substitutions and the first divisibility argument generalize KleinForms to any finite group.
variable (G : Subgroup SL)

def act : Action ℂ G (Fin 2) := ofMatrices (Matrix.SpecialLinearGroup.toGL.comp G.subtype)

lemma eval_act (g : G) (F : Form) (v : Fin 2 → ℂ) :
    eval v ((act G).act g F) = eval ((g⁻¹).1.val.mulVec v) F := by
  change eval v (pullback (g⁻¹).1.val F) = _
  have : (aeval v : Form →ₐ[ℂ] ℂ).comp (pullback (g⁻¹).1.val) = aeval ((g⁻¹).1.val.mulVec v) := by
    ext i : 1
    fin_cases i <;> simp [pullback]
  exact DFunLike.congr_fun this F

lemma zero_act (g : G) {F : Form} {d : ℕ} (hF : F.IsHomogeneous d) (p : Pt) :
    eval (g • p).rep ((act G).act g F) = 0 ↔ eval p.rep F = 0 := by
  have h : g • p = Projectivization.mk ℂ (g.1.val.mulVec p.rep)
      ((smul_ne_zero_iff_ne g.1).mpr p.rep_ne_zero) := by
    conv_lhs => rw [← p.mk_rep]
    exact Projectivization.smul_mk _ _
  rw [h, zero_mk (graded (act G) g hF), eval_act, Matrix.mulVec_mulVec]
  have : (g⁻¹).1.val * g.1.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  rw [this, Matrix.one_mulVec]

lemma act_ne (g : G) {F : Form} (h : F ≠ 0) : (act G).act g F ≠ 0 := by
  intro e
  apply h
  have : (act G).act g⁻¹ ((act G).act g F) = F := by
    rw [← AlgHom.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  rw [← this, e, map_zero]

variable [Finite G]

lemma orbit_finite (p : Pt) : (MulAction.orbit G p).Finite := Set.finite_range fun g : G => g • p

/-- The points of an orbit. -/
def points (p : Pt) : Finset Pt := (orbit_finite G p).toFinset

lemma mem_points {p q : Pt} : q ∈ points G p ↔ q ∈ MulAction.orbit G p := by simp [points]

lemma card_points (p : Pt) : (points G p).card = Nat.card (MulAction.orbit G p) := by
  rw [points, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (orbit_finite G p)]

/-- The form with simple zeros at the points of the orbit of `p`. -/
def orbitForm (p : Pt) : Form := product (points G p)

lemma orbitForm_eq {p q : Pt} (h : q ∈ MulAction.orbit G p) : orbitForm G q = orbitForm G p := by
  have : points G q = points G p := by
    ext r; rw [mem_points G, mem_points G, MulAction.orbit_eq_iff.mpr h]
  rw [orbitForm, this, orbitForm]


def Eigen (F : Form) (χ : G → ℂ) : Prop :=
  ∀ g, (act G).act g F = C (χ g) * F

lemma character (p : Pt) : ∃ χ : G →* ℂˣ, Eigen G (orbitForm G p) (fun g => χ g) := by
  have nz : orbitForm G p ≠ 0 := product_ne _
  have hom : (orbitForm G p).IsHomogeneous (points G p).card := product_homogeneous _
  have ex (g : G) : ∃ c : ℂ, (act G).act g (orbitForm G p) = C c * orbitForm G p := by
    have dv : orbitForm G p ∣ (act G).act g (orbitForm G p) := by
      apply product_dvd (graded (act G) g hom)
      intro q hq
      rw [mem_points G] at hq
      have : eval (g • g⁻¹ • q).rep ((act G).act g (orbitForm G p)) = 0 := by
        rw [zero_act G g hom, orbitForm, product, map_prod]
        apply Finset.prod_eq_zero (i := g⁻¹ • q)
        · rw [mem_points G]; obtain ⟨h, rfl⟩ := hq
          exact ⟨g⁻¹ * h, mul_smul _ _ _⟩
        · exact line_zero.mpr rfl
      rwa [smul_inv_smul] at this
    obtain ⟨b, hb⟩ := dv
    obtain ⟨k, hk, h0⟩ := cofactor (graded (act G) g hom) (act_ne G g nz) hom hb
    have : k = 0 := by omega
    subst this
    refine ⟨b.coeff 0, ?_⟩
    rw [hb, mul_comm]
    congr 1
    exact totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h0.totalDegree_le)
  choose χ hχ using ex
  have inj {a b : ℂ} (h : C a * orbitForm G p = C b * orbitForm G p) : a = b :=
    C_injective _ _ (mul_right_cancel₀ nz h)
  let χ' : G →* ℂ :=
    { toFun := χ
      map_one' := inj (by rw [← hχ, map_one, C_1, one_mul]; rfl)
      map_mul' := fun g h => inj (by
        rw [← hχ, map_mul, AlgHom.mul_apply, hχ h, map_mul, hχ g, C_mul]
        rw [show (act G).act g (C (χ h)) = C (χ h) from ((act G).act g).commutes _]
        ring) }
  exact ⟨χ'.toHomUnits, hχ⟩

lemma eval_zero (p q : Pt) : eval p.rep (orbitForm G q) = 0 ↔ p ∈ points G q := by
  classical
  simp [orbitForm, product, map_prod, Finset.prod_eq_zero_iff, line_zero]

def angle (n : ℕ) : ℂ := Real.pi * Complex.I / n

/-- Input of geo.quotient-surfaces.poles. Use n = 1 off the poles.
Each element is a power of a pole generator, including ±1. -/
structure Poles (N : ℕ) where
  positive : 2 ≤ N
  n : Pt → ℕ
  size : ∀ p, (points G p).card * n p = N
  gen : Pt → G
  turn : ∀ p, 2 ≤ n p →
    (gen p).val.val.mulVec p.rep = Complex.exp (angle (n p)) • p.rep
  powers : ∀ g : G, ∃ p, 2 ≤ n p ∧ ∃ m : ℕ, gen p ^ m = g

omit [Finite G] in
lemma line_action (g : G) (v : Fin 2 → ℂ) :
    (act G).act g (line v) = line (g.val.val.mulVec v) := by
  change pullback (g⁻¹).val.val _ = _
  rw [Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [line, pullback, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

variable {G} {N : ℕ} (D : Poles G N)

lemma eval_turn (p : Pt) (hp : 2 ≤ D.n p) {d : ℕ} {F : Form} (h : F.IsHomogeneous d) :
    eval p.rep ((act G).act (D.gen p) F) =
      Complex.exp (-angle (D.n p) * d) * eval p.rep F := by
  have E := D.turn p hp
  have Ei : ((D.gen p)⁻¹).val.val.mulVec p.rep = Complex.exp (-angle (D.n p)) • p.rep := by
    have mul : ((D.gen p)⁻¹).val.val * (D.gen p).val.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
    have z := congrArg (fun v => ((D.gen p)⁻¹).val.val.mulVec v) E
    simp only [Matrix.mulVec_mulVec, mul, Matrix.one_mulVec, Matrix.mulVec_smul] at z
    rw [Complex.exp_neg, eq_inv_smul_iff₀ (Complex.exp_ne_zero _)]
    exact z.symm
  rw [eval_act, Ei, eval_scale h, mul_comm (-angle _), Complex.exp_natCast_mul]

lemma npos (p : Pt) : 0 < D.n p := by
  have sz := D.size p
  have nn := D.positive
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, mul_zero] at sz
  omega

lemma degree (p : Pt) : 0 < (points G p).card :=
  Finset.card_pos.mpr ⟨p, (mem_points G).mpr (MulAction.mem_orbit_self p)⟩

open scoped Classical
/-- Step 1. At a simple zero, cancel the vanishing linear factor first.
Its cofactor evaluated at the pole gives the nonzero first coefficient. -/
lemma char_at (q p : Pt) (hp : 2 ≤ D.n p) (χ : G →* ℂˣ)
    (e : Eigen G (orbitForm G q) (fun g => χ g)) :
    (χ (D.gen p) : ℂ) = Complex.exp
      (-angle (D.n p) * ((points G q).card - (if p ∈ points G q then 2 else 0) : ℂ)) := by
  classical
  by_cases same : p ∈ points G q
  · rw [ite_eq_left same]
    let S := (points G q).erase p
    have eq : orbitForm G q = line p.rep * product S :=
      (Finset.mul_prod_erase _ _ same).symm
    have nz : eval p.rep (product S) ≠ 0 := by
      rw [product, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r hr hr0 =>
        (Finset.mem_erase.mp hr).1 (line_zero.mp hr0)
    have turn : (act G).act (D.gen p) (line p.rep) =
        C (Complex.exp (angle (D.n p))) * line p.rep := by
      rw [line_action, D.turn p hp]
      simp [line]
      ring
    have edge := e (D.gen p)
    rw [eq, map_mul, turn, mul_assoc, mul_left_comm _ (line p.rep),
      mul_left_comm _ (line p.rep)] at edge
    have coeff := congrArg (eval p.rep) (mul_left_cancel₀ (line_ne p.rep_ne_zero) edge)
    rw [map_mul, map_mul, eval_C, eval_C, eval_turn D p hp (product_homogeneous S),
      ← mul_assoc] at coeff
    rw [← mul_right_cancel₀ nz coeff, ← Complex.exp_add]
    have sz : ((points G q).card : ℂ) = S.card + 1 := by
      exact_mod_cast (Finset.card_erase_add_one same).symm
    rw [sz]
    congr 1
    ring
  · have nz := mt (eval_zero G p q).mp same
    have val := congrArg (eval p.rep) (e (D.gen p))
    rw [map_mul, eval_C, eval_turn D p hp (show (orbitForm G q).IsHomogeneous (points G q).card from product_homogeneous _)] at val
    rw [ite_eq_right same, sub_zero]
    exact (mul_right_cancel₀ nz val).symm

def high (p : Pt) := orbitForm G p ^ D.n p

lemma high_degree (p : Pt) : (high D p).IsHomogeneous N :=
  by simpa only [D.size, high, orbitForm] using (product_homogeneous (points G p)).pow (D.n p)

lemma high_ne (p : Pt) : high D p ≠ 0 := pow_ne_zero _ (product_ne _)

lemma high_zero (p q : Pt) : eval p.rep (high D q) = 0 ↔ p ∈ points G q := by
  rw [high, map_pow, pow_eq_zero_iff (npos D q).ne', eval_zero]

/-- Step 2. Compare the powers of the characters on all pole generators. -/
lemma common : ∃ ε : G →* ℂˣ, ∀ q : Pt, Eigen G (high D q) (fun g => ε g) := by
  classical
  choose χ e using character G
  let ψ := fun q : Pt => (χ q) ^ (D.n q)
  have gen (q p : Pt) (hp : 2 ≤ D.n p) :
      (ψ q (D.gen p) : ℂ) = Complex.exp (-angle (D.n p) * N) := by
    simp only [ψ, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, char_at D q p hp (χ q) (e q),
      ← Complex.exp_natCast_mul]
    have size : (N : ℂ) = (points G q).card * (D.n q : ℂ) := by exact_mod_cast (D.size q).symm
    split_ifs with same
    · have eq : points G p = points G q := by
        ext t; rw [mem_points, mem_points, MulAction.orbit_eq_iff.mpr ((mem_points G).mp same)]
      have ns : D.n p = D.n q := Nat.eq_of_mul_eq_mul_left (degree (G := G) p) (by
        rw [D.size, eq, D.size])
      have cancel : angle (D.n p) * (D.n q : ℂ) = Real.pi * Complex.I := by
        rw [← ns, angle, div_mul_cancel₀ _ (by have := npos D p; positivity)]
      rw [show (D.n q : ℂ) * (-angle (D.n p) * ((points G q).card - 2)) =
        -angle (D.n p) * N + 2 * Real.pi * Complex.I by rw [size]; linear_combination 2 * cancel,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · rw [size]
      congr 1
      ring
  let r : Pt := Projectivization.mk ℂ ![1, 0] (fun h => one_ne_zero (congrFun h 0))
  refine ⟨ψ r, fun q g => ?_⟩
  have agree : ψ q g = ψ r g := by
    obtain ⟨p, hp, m, rfl⟩ := D.powers g
    rw [map_pow, map_pow, show ψ q (D.gen p) = ψ r (D.gen p) from
      Units.ext ((gen q p hp).trans (gen r p hp).symm)]
  dsimp only
  rw [← agree]
  simp only [high, map_pow, e q g, mul_pow, ψ, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
lemma self_mem (p : Pt) : p ∈ points G p :=
  (mem_points G).mpr (MulAction.mem_orbit_self p)

lemma disjoint_eval (p q : Pt) (hp : p ∉ points G q) :
    eval p.rep (high D q) ≠ 0 ∧ eval q.rep (high D p) ≠ 0 := by
  refine ⟨mt (high_zero D p q).mp hp, fun h => ?_⟩
  have pq := (mem_points G).mp ((high_zero D q p).mp h)
  apply hp
  rw [mem_points, MulAction.orbit_eq_iff.mpr pq]
  exact MulAction.mem_orbit_self _

variable {χ : G → ℂ} {F : Form} {d : ℕ}

lemma div_orbit (hom : F.IsHomogeneous d) (inv : Eigen G F χ) (nz : F ≠ 0) {p : Pt}
    (h : eval p.rep F = 0) : ∃ E k, F = orbitForm G p * E ∧
      E.IsHomogeneous k ∧ E ≠ 0 ∧ d = (points G p).card + k := by
  obtain ⟨E, hE⟩ : orbitForm G p ∣ F := by
    apply product_dvd hom
    intro q hq
    obtain ⟨g, rfl⟩ := (mem_points G).mp hq
    have z := (zero_act G g hom p).mpr h
    rw [inv g, map_mul, eval_C] at z
    apply (mul_eq_zero.mp z).resolve_left
    intro he
    have z' := inv g
    rw [he, C_0, zero_mul] at z'
    exact act_ne G g nz z'
  obtain ⟨k, hk, h'⟩ := cofactor hom nz (product_homogeneous _) hE
  exact ⟨E, k, hE, h', fun z => nz (by rw [hE, z, mul_zero]), hk⟩

lemma regular_multiple (hom : F.IsHomogeneous N) (inv : Eigen G F χ)
    (r : Pt) (hr : D.n r = 1) (zero : eval r.rep F = 0) :
    ∃ c : ℂ, F = C c * high D r := by
  by_cases nz : F = 0
  · exact ⟨0, by simp [nz]⟩
  obtain ⟨E,k,e,hE,_,deg⟩ := div_orbit hom inv nz zero
  have sz := D.size r
  rw [hr, mul_one] at sz
  have : k = 0 := by omega
  subst k
  obtain ⟨c,rfl⟩ := constant hE
  exact ⟨c, by rw [high, hr, pow_one, e, mul_comm]⟩

lemma Eigen.sub {T : Form} (h : Eigen G F χ) (k : Eigen G T χ) (c : ℂ) :
    Eigen G (F - C c * T) χ := by
  intro g
  rw [map_sub, map_mul, h g, k g, show (act G).act g (C c) = C c from
    ((act G).act g).commutes c]
  ring

lemma hom_sub {T : Form} (h : F.IsHomogeneous d) (k : T.IsHomogeneous d) (c : ℂ) :
    (F - C c * T).IsHomogeneous d := by
  rw [C_mul']
  exact h.sub (k.smul _)

lemma cancel_at (p : Pt) (F T : Form) (nz : eval p.rep T ≠ 0) :
    ∃ c : ℂ, eval p.rep (F - C c * T) = 0 := by
  refine ⟨eval p.rep F / eval p.rep T, ?_⟩
  rw [map_sub, map_mul, eval_C, div_mul_cancel₀ _ nz, sub_self]
