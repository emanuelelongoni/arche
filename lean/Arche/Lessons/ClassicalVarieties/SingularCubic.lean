import Arche.Lessons.ClassicalVarieties.Secant

/-!
# Plane cubics with a parametrisation
-/

namespace Arche.Lessons.ClassicalVarieties.SingularCubic

open MvPolynomial hiding C
open Module Shared Quadric Secant

variable {K : Type*} [Field K]

abbrev Vec (K : Type*) := Fin 3 → K
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 3) K

/-- `P` represents a singular point of `F`. -/
def Singular (F : Poly K) (P : Vec K) : Prop := P ≠ 0 ∧ ∀ i, eval P (pderiv i F) = 0

/-- `x` and `y` represent the same point of the plane. -/
def SamePoint3 (x y : Vec K) : Prop := ∃ k : K, k ≠ 0 ∧ y = k • x

/-! ### Forms of degree 3 as trilinear forms -/

/-- `F(x) = Φ(x,x,x)` with a symmetric trilinear form, and `Σ vᵢ ∂ᵢF(x) = 3Φ(v,x,x)`. -/
theorem trilinear [CharZero K] {F : Poly K} (h : F.IsHomogeneous 3) :
    ∃ Φ : Vec K →ₗ[K] LinearMap.BilinForm K (Vec K), (∀ x y z, Φ x y z = Φ x z y) ∧
      (∀ x y z, Φ x y z = Φ y x z) ∧ (∀ x, eval x F = Φ x x x) ∧
      ∀ i x, eval x (pderiv i F) = 3 * Φ (Pi.single i 1) x x := by
  have three : (3 : K) ≠ 0 := three_ne_zero
  have two : (2 : K) ≠ 0 := two_ne_zero
  choose B sym val part using fun i : Fin 3 => bilinear (h.pderiv (i := i))
  let Φ : Vec K →ₗ[K] LinearMap.BilinForm K (Vec K) :=
    (3⁻¹ : K) • Fintype.linearCombination K B
  have ev (x y z) : Φ x y z = 3⁻¹ * ∑ i, x i * B i y z := by
    simp [Φ, Fintype.linearCombination_apply, LinearMap.sum_apply]
  have single (i y z) : Φ (Pi.single i 1) y z = 3⁻¹ * B i y z := by
    rw [ev, Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [ne]
    · simp
  refine ⟨Φ, fun x y z => ?_, fun x y z => ?_, fun x => ?_, fun i x => ?_⟩
  · rw [ev, ev]; simp only [sym _ y z]
  · have e : Φ = Φ.flip := by
      apply (Pi.basisFun K (Fin 3)).ext
      intro i
      apply (Pi.basisFun K (Fin 3)).ext
      intro j
      ext k
      simp only [Pi.basisFun_apply, LinearMap.flip_apply, LinearMap.comp_apply,
        LinearMap.single_apply]
      rw [single, single]
      congr 1
      apply mul_left_cancel₀ two
      rw [← part, ← part, pderiv_comm]
    exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun e x) y) z
  · have e := congrArg (eval x) h.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, val] at e
    rw [ev, e]
    simp [three]
  · rw [single, val]; field_simp

/-- An irreducible form of degree 3 is not 0 on a line. -/
theorem no_line [CharZero K] {F : Poly K} (h : F.IsHomogeneous 3) (irr : Irreducible F)
    {l : Vec K →ₗ[K] K} (nl : l ≠ 0) : ∃ x, l x = 0 ∧ eval x F ≠ 0 := by
  by_contra! z
  obtain ⟨i, hi⟩ : ∃ i, l (Pi.single i 1) ≠ 0 := by
    by_contra! e
    exact nl ((Pi.basisFun K (Fin 3)).ext fun i => by simpa using e i)
  -- the linear form as a polynomial
  let m : Poly K := ∑ j, MvPolynomial.C (l (Pi.single j 1)) * X j
  have em (x) : eval x m = l x := by
    have d : x = ∑ j, x j • (Pi.single j 1 : Vec K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [d]
    simp only [m, map_sum, map_mul, eval_C, eval_X, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- replace `xᵢ` by the value that makes the linear form 0
  let g : Fin 3 → Poly K := fun j =>
    X j - MvPolynomial.C ((Pi.single i 1 : Vec K) j / l (Pi.single i 1)) * m
  have zero : aeval g F = 0 := by
    refine MvPolynomial.funext fun x => ?_
    have e : eval x (aeval g F) = eval (fun j => eval x (g j)) F := by
      rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
      exact comp_aeval_apply _ (aeval x) F
    rw [e, map_zero]
    apply z
    have : (fun j => eval x (g j)) = x - (l x / l (Pi.single i 1)) • (Pi.single i 1 : Vec K) := by
      ext j
      simp only [g, map_sub, map_mul, eval_X, eval_C, em, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self]
  have dvd : m ∣ F := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    have same : (Ideal.Quotient.mkₐ K (Ideal.span {m})).comp (aeval g) =
        Ideal.Quotient.mkₐ K (Ideal.span {m}) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, aeval_X]
      refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-MvPolynomial.C
        ((Pi.single i 1 : Vec K) j / l (Pi.single i 1)), ?_⟩)
      simp only [g]; ring
    have := AlgHom.congr_fun same F
    rw [AlgHom.comp_apply, zero, map_zero] at this
    exact this.symm
  obtain ⟨G, e⟩ := dvd
  rcases irr.isUnit_or_isUnit e with u | u
  · have := (u.map (eval (0 : Vec K))).ne_zero
    rw [em, map_zero] at this
    exact this rfl
  · -- then `F` is a multiple of the linear form, against the degree
    obtain ⟨c, -, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u
    apply irr.ne_zero
    refine MvPolynomial.funext fun x => ?_
    obtain ⟨Φ, -, -, val, -⟩ := trilinear h
    have a := val ((2 : K) • x)
    have b := val x
    rw [e, map_mul, em, eval_C] at a b
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at a
    rw [val, map_zero]
    have two : (6 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ two
    linear_combination 2 * b - a

/-! ### Step 1: from a singular point to a map -/

/-- Coordinates that put `P` at `[0:0:1]`. -/
lemma frame {P : Vec K} (nP : P ≠ 0) : ∃ A : Vec K ≃ₗ[K] Vec K, A (Pi.single 2 1) = P := by
  have ne : (Pi.single 2 1 : Vec K) ≠ 0 := by simp
  let e := (LinearEquiv.toSpanNonzeroSingleton K (Vec K) _ ne).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton K (Vec K) _ nP)
  obtain ⟨A, hA⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨A, ?_⟩
  have := hA (LinearEquiv.toSpanNonzeroSingleton K (Vec K) _ ne 1)
  rw [show e (LinearEquiv.toSpanNonzeroSingleton K (Vec K) _ ne 1) =
    LinearEquiv.toSpanNonzeroSingleton K (Vec K) _ nP 1 by
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]] at this
  simpa using this.symm

/-- The data of Step 1: `P` is singular, and the coordinates `A` put it at `[0:0:1]`. -/
structure Data (F : Poly K) (P : Vec K) (A : Vec K ≃ₗ[K] Vec K)
    (Φ : Vec K →ₗ[K] LinearMap.BilinForm K (Vec K)) : Prop where
  s23 : ∀ x y z, Φ x y z = Φ x z y
  s12 : ∀ x y z, Φ x y z = Φ y x z
  val : ∀ x, eval x F = Φ x x x
  sing : ∀ v, Φ v P P = 0
  last : A (Pi.single 2 1) = P

/-- The gradient at a singular point is 0 in all directions. -/
lemma singular_iff [CharZero K] {F : Poly K} {Φ : Vec K →ₗ[K] LinearMap.BilinForm K (Vec K)}
    (part : ∀ i x, eval x (pderiv i F) = 3 * Φ (Pi.single i 1) x x) {x : Vec K}
    (h : ∀ i, eval x (pderiv i F) = 0) (v : Vec K) : Φ v x x = 0 := by
  have three : (3 : K) ≠ 0 := three_ne_zero
  have : (Φ.flip x).flip x = 0 := (Pi.basisFun K (Fin 3)).ext fun i => by
    have := h i
    rw [part] at this
    simpa [three] using this
  exact LinearMap.congr_fun this v

/-- The point `s a + t b`. -/
def base (A : Vec K ≃ₗ[K] Vec K) : (Fin 2 → K) →ₗ[K] Vec K where
  toFun w := A ![w 0, w 1, 0]
  map_add' v w := by rw [← map_add]; congr 1; ext i; fin_cases i <;> simp
  map_smul' c v := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext i; fin_cases i <;> simp

/-- The form `q` of degree 2. -/
def q (A : Vec K ≃ₗ[K] Vec K) (Φ : Vec K →ₗ[K] LinearMap.BilinForm K (Vec K)) (P : Vec K)
    (w : Fin 2 → K) : K := 3 * Φ P (base A w) (base A w)

/-- The form `c` of degree 3. -/
def c (F : Poly K) (A : Vec K ≃ₗ[K] Vec K) (w : Fin 2 → K) : K := eval (base A w) F

section steps
variable {F : Poly K} {P : Vec K} {A : Vec K ≃ₗ[K] Vec K}
  {Φ : Vec K →ₗ[K] LinearMap.BilinForm K (Vec K)}

lemma split (d : Data F P A Φ) (y : Vec K) : A y = base A ![y 0, y 1] + y 2 • P := by
  rw [← d.last, ← map_smul]
  change _ = A _ + _
  rw [← map_add]
  congr 1
  ext i; fin_cases i <;> simp

/-- Step 1: `F = z q(x,y) + c(x,y)`; the terms with `z³` and `z²` are 0. -/
lemma normal (d : Data F P A Φ) (y : Vec K) :
    eval (A y) F = y 2 * q A Φ P ![y 0, y 1] + c F A ![y 0, y 1] := by
  rw [split d, d.val, c, d.val, q]
  generalize base A ![y 0, y 1] = b
  have h1 : Φ b P P = 0 := d.sing b
  have h2 : Φ P P P = 0 := d.sing P
  have h3 : Φ P b P = 0 := (d.s12 _ _ _).trans h1
  have h4 : Φ P P b = 0 := (d.s23 _ _ _).trans h3
  have h5 : Φ b P b = Φ P b b := d.s12 _ _ _
  have h6 : Φ b b P = Φ P b b := (d.s23 _ _ _).trans h5
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2, h3,
    h4, h5, h6]
  ring

lemma q_smul (k : K) (w : Fin 2 → K) : q A Φ P (k • w) = k ^ 2 * q A Φ P w := by
  simp only [q, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

lemma c_smul (d : Data F P A Φ) (k : K) (w : Fin 2 → K) : c F A (k • w) = k ^ 3 * c F A w := by
  simp only [c, d.val, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Step 1: `q` and `c` have no common zero, since a linear form would divide both. -/
lemma no_common [CharZero K] (d : Data F P A Φ) (h : F.IsHomogeneous 3) (irr : Irreducible F)
    {w : Fin 2 → K} (nw : w ≠ 0) (hq : q A Φ P w = 0) (hc : c F A w = 0) : False := by
  let l : Vec K →ₗ[K] K := ((w 1 • LinearMap.proj 0 - w 0 • LinearMap.proj 1 : Vec K →ₗ[K] K)).comp
    (A.symm : Vec K →ₗ[K] Vec K)
  have ev (y : Vec K) : l (A y) = w 1 * y 0 - w 0 * y 1 := by simp [l]
  have nl : l ≠ 0 := by
    intro e
    have e0 := ev ![1, 0, 0]
    have e1 := ev ![0, 1, 0]
    simp [e] at e0 e1
    rcases nonzero nw with z | z <;> simp_all
  obtain ⟨x, lx, nx⟩ := no_line h irr nl
  obtain ⟨y, rfl⟩ := A.surjective x
  rw [ev] at lx
  apply nx
  rw [normal d]
  by_cases z : (![y 0, y 1] : Fin 2 → K) = 0
  · have e := q_smul (A := A) (Φ := Φ) (P := P) 0 w
    have e' := c_smul d 0 w
    rw [zero_smul] at e e'
    rw [z, e, e']; ring
  · obtain ⟨k, -, e⟩ := proportional nw z (by simp; linear_combination -lx)
    rw [e, q_smul, c_smul d, hq, hc]; ring

/-- The value of the map `[s:t] ↦ (s q, t q, -c)`, in the given coordinates. -/
def map (F : Poly K) (P : Vec K) (A : Vec K ≃ₗ[K] Vec K)
    (Φ : Vec K →ₗ[K] LinearMap.BilinForm K (Vec K)) (w : Fin 2 → K) : Vec K :=
  A ![w 0 * q A Φ P w, w 1 * q A Φ P w, -c F A w]

/-- `F(u,v,w) = -c q³ + q³ c = 0`. -/
lemma map_zero' (d : Data F P A Φ) (w : Fin 2 → K) : eval (map F P A Φ w) F = 0 := by
  rw [map, normal d]
  have e : (![(![w 0 * q A Φ P w, w 1 * q A Φ P w, -c F A w] : Vec K) 0,
      (![w 0 * q A Φ P w, w 1 * q A Φ P w, -c F A w] : Vec K) 1] : Fin 2 → K) =
      q A Φ P w • w := by
    ext i; fin_cases i <;> simp [mul_comm]
  rw [e, q_smul, c_smul d]
  simp; ring

lemma map_ne_zero' [CharZero K] (d : Data F P A Φ) (h : F.IsHomogeneous 3) (irr : Irreducible F)
    {w : Fin 2 → K} (nw : w ≠ 0) : map F P A Φ w ≠ 0 := by
  intro z
  have z' : (![w 0 * q A Φ P w, w 1 * q A Φ P w, -c F A w] : Vec K) = 0 :=
    (LinearEquiv.map_eq_zero_iff A).mp z
  have z0 : w 0 * q A Φ P w = 0 := congrFun z' 0
  have z1 : w 1 * q A Φ P w = 0 := congrFun z' 1
  have z2 : -c F A w = 0 := congrFun z' 2
  have hq : q A Φ P w = 0 := by
    rcases nonzero nw with n | n
    exacts [(mul_eq_zero.mp z0).resolve_left n, (mul_eq_zero.mp z1).resolve_left n]
  exact no_common d h irr nw hq (neg_eq_zero.mp z2)

/-- The coefficients of `q`. -/
def qc (A : Vec K ≃ₗ[K] Vec K) (Φ : Vec K →ₗ[K] LinearMap.BilinForm K (Vec K)) (P : Vec K) :
    Fin 3 → K :=
  ![3 * Φ P (base A ![1, 0]) (base A ![1, 0]), 6 * Φ P (base A ![1, 0]) (base A ![0, 1]),
    3 * Φ P (base A ![0, 1]) (base A ![0, 1])]

lemma q_eq (d : Data F P A Φ) (w : Fin 2 → K) : q A Φ P w = Secant.val (qc A Φ P) w := by
  have e : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by ext i; fin_cases i <;> simp
  have s := d.s23 P (base A ![0, 1]) (base A ![1, 0])
  conv_lhs => rw [e]
  simp only [q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Secant.val, qc, Matrix.cons_val, s]
  ring

/-- Step 2: every zero of `F` is reached. -/
lemma onto [IsAlgClosed K] [CharZero K] (d : Data F P A Φ) (h : F.IsHomogeneous 3)
    (irr : Irreducible F) {x : Vec K} (hx : eval x F = 0) :
    ∃ w, w ≠ 0 ∧ ∃ k : K, x = k • map F P A Φ w := by
  obtain ⟨y, rfl⟩ := A.surjective x
  rw [normal d] at hx
  by_cases z : (![y 0, y 1] : Fin 2 → K) = 0
  · -- the singular point is the image of the zeros of `q`
    obtain ⟨w, nw, hw⟩ : ∃ w, w ≠ 0 ∧ q A Φ P w = 0 := by
      by_cases f : qc A Φ P = 0
      · exact ⟨![1, 0], one_ne, by rw [q_eq d, f]; simp [Secant.val]⟩
      · obtain ⟨k, u, u', -, nu, -, e⟩ := factor f
        exact ⟨u, nu, by rw [q_eq d, e, val_prod]; ring⟩
    have nc : c F A w ≠ 0 := no_common d h irr nw hw
    refine ⟨w, nw, -(y 2 / c F A w), ?_⟩
    rw [map, ← map_smul]
    congr 1
    have y0 : y 0 = 0 := congrFun z 0
    have y1 : y 1 = 0 := congrFun z 1
    ext i; fin_cases i <;> simp [hw, y0, y1, nc]
  · have nq : q A Φ P ![y 0, y 1] ≠ 0 := by
      intro e
      rw [e, mul_zero, zero_add] at hx
      exact no_common d h irr z e hx
    refine ⟨_, z, (q A Φ P ![y 0, y 1])⁻¹, ?_⟩
    rw [map, ← map_smul]
    congr 1
    ext i; fin_cases i <;> simp <;> field_simp
    linear_combination hx

/-- Step 2: a zero other than `P` is the image of one point only. -/
lemma injective [CharZero K] (d : Data F P A Φ) (h : F.IsHomogeneous 3) (irr : Irreducible F)
    {w w' : Fin 2 → K} (nw : w ≠ 0) (nw' : w' ≠ 0) {k : K}
    (e : map F P A Φ w' = k • map F P A Φ w) (away : ∀ r : K, map F P A Φ w ≠ r • P) :
    ∃ r : K, r ≠ 0 ∧ w' = r • w := by
  have nk : k ≠ 0 := by
    rintro rfl
    exact map_ne_zero' d h irr nw' (by rw [e, zero_smul])
  have nq : q A Φ P w ≠ 0 := by
    intro z
    apply away (-c F A w)
    rw [map, z, ← d.last, ← map_smul]
    congr 1
    ext i; fin_cases i <;> simp
  rw [map, map, ← map_smul] at e
  have e' := A.injective e
  have e0 : w' 0 * q A Φ P w' = k * (w 0 * q A Φ P w) := congrFun e' 0
  have e1 : w' 1 * q A Φ P w' = k * (w 1 * q A Φ P w) := congrFun e' 1
  apply proportional nw nw'
  apply mul_left_cancel₀ (mul_ne_zero nk nq)
  linear_combination w' 0 * e1 - w' 1 * e0

lemma span_pair_finrank {n : ℕ} {x y : Fin n → K} (h : LinearIndependent K ![x, y]) :
    finrank K (Submodule.span K {x, y}) = 2 := by
  have := finrank_span_eq_card h
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

/-- Step 2: a second singular point would give a line on which `F` is 0. -/
lemma singular_unique [CharZero K] (h : F.IsHomogeneous 3) (irr : Irreducible F) {P P' : Vec K}
    (hP : Singular F P) (hP' : Singular F P') : ∃ k : K, P' = k • P := by
  by_contra! n
  obtain ⟨Φ, s23, s12, val, part⟩ := trilinear h
  have z := singular_iff part hP.2
  have z' := singular_iff part hP'.2
  have ind : LinearIndependent K ![P, P'] := by
    rw [LinearIndependent.pair_iff' hP.1]
    exact fun a e => n a e.symm
  have dim := span_pair_finrank ind
  have lt : Submodule.span K {P, P'} < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e => ?_
    rw [e, finrank_top, finrank_fin_fun] at dim
    omega
  obtain ⟨l, nl, le⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  have eq : Submodule.span K {P, P'} = LinearMap.ker l := by
    refine Submodule.eq_of_le_of_finrank_eq le ?_
    have r := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective nl), finrank_top] at r
    simp only [finrank_self, finrank_fin_fun] at r
    rw [dim]; omega
  obtain ⟨x, lx, nx⟩ := no_line h irr nl
  have mx : x ∈ Submodule.span K {P, P'} := eq ▸ lx
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp mx
  apply nx
  -- two double zeros
  have h1 := z P
  have h2 := z P'
  have h3 := z' P
  have h4 := z' P'
  have h5 : Φ P P' P = 0 := (s12 _ _ _).trans h2
  have h6 : Φ P P P' = 0 := (s23 _ _ _).trans h5
  have h7 : Φ P' P P' = 0 := (s12 _ _ _).trans h3
  have h8 : Φ P' P' P = 0 := (s23 _ _ _).trans h7
  rw [val]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2, h3,
    h4, h5, h6, h7, h8]
  ring

/-- The map of Step 1 is given by forms of degree 3. -/
lemma map_forms (d : Data F P A Φ) (h : F.IsHomogeneous 3) :
    ∃ φ : Fin 3 → MvPolynomial (Fin 2) K, (∀ i, (φ i).IsHomogeneous 3) ∧
      ∀ w i, eval w (φ i) = map F P A Φ w i := by
  let Q : MvPolynomial (Fin 2) K := MvPolynomial.C (qc A Φ P 0) * X 0 ^ 2 +
    MvPolynomial.C (qc A Φ P 1) * (X 0 * X 1) + MvPolynomial.C (qc A Φ P 2) * X 1 ^ 2
  have hX (i : Fin 2) : (X i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := isHomogeneous_X K i
  have hC (a : K) {f : MvPolynomial (Fin 2) K} {n : ℕ} (hf : f.IsHomogeneous n) :
      (MvPolynomial.C a * f).IsHomogeneous n := by
    simpa using (isHomogeneous_C (Fin 2) a).mul hf
  have hQ : Q.IsHomogeneous 2 := by
    refine ((hC _ ?_).add (hC _ ?_)).add (hC _ ?_)
    exacts [by simpa using (hX 0).pow 2, (hX 0).mul (hX 1), by simpa using (hX 1).pow 2]
  have eQ (w) : eval w Q = q A Φ P w := by
    rw [q_eq d]; simp [Q, Secant.val]; ring
  let u : Fin 3 → MvPolynomial (Fin 2) K := ![X 0 * Q, X 1 * Q, -pull (base A) F]
  have hu (j) : (u j).IsHomogeneous 3 := by
    fin_cases j
    exacts [(hX 0).mul hQ, (hX 1).mul hQ, (pull_homogeneous _ h).neg]
  have eu (w) : (fun j => eval w (u j)) = ![w 0 * q A Φ P w, w 1 * q A Φ P w, -c F A w] := by
    ext j; fin_cases j <;> simp [u, eQ, eval_pull, c]
  refine ⟨fun i => ∑ j, MvPolynomial.C (A (Pi.single j 1) i) * u j,
    fun i => IsHomogeneous.sum _ _ _ fun j _ => hC _ (hu j), fun w i => ?_⟩
  rw [map, ← eu]
  have e : (fun j => eval w (u j)) = ∑ j, eval w (u j) • (Pi.single j 1 : Vec K) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  simp only [map_sum, map_mul, eval_C, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end steps

/-! ### The three conditions -/

/-- (2): `F(u,v,w) = 0` for polynomials in one variable, not all constant and without a common
zero. -/
def HasPolynomials (F : Poly K) : Prop := ∃ γ : Fin 3 → Polynomial K,
  (¬ ∀ i, ∃ a, γ i = Polynomial.C a) ∧ (∀ t, ∃ i, (γ i).eval t ≠ 0) ∧ aeval γ F = 0

/-- The forms `φ` of degree 3 in two variables have no common zero except 0 and map `P¹` onto
the set of the zeros of `F`. -/
def Parametrises (φ : Fin 3 → MvPolynomial (Fin 2) K) (F : Poly K) : Prop :=
  (∀ i, (φ i).IsHomogeneous 3) ∧ (∀ w, w ≠ 0 → (fun i => eval w (φ i)) ≠ 0) ∧
  (∀ w, w ≠ 0 → eval (fun i => eval w (φ i)) F = 0) ∧
  ∀ x, x ≠ 0 → eval x F = 0 → ∃ w, w ≠ 0 ∧ SamePoint3 (fun i => eval w (φ i)) x

/-- Step 2: (1) implies (3) and the additional claims. -/
theorem parametrised [IsAlgClosed K] [CharZero K] {F : Poly K} (h : F.IsHomogeneous 3)
    (irr : Irreducible F) {P : Vec K} (hP : Singular F P) :
    ∃ φ, Parametrises φ F ∧ ∀ x, x ≠ 0 → eval x F = 0 → ¬ SamePoint3 P x →
      ∀ w w', w ≠ 0 → w' ≠ 0 → SamePoint3 (fun i => eval w (φ i)) x →
        SamePoint3 (fun i => eval w' (φ i)) x → ∃ r : K, r ≠ 0 ∧ w' = r • w := by
  obtain ⟨Φ, s23, s12, val, part⟩ := trilinear h
  obtain ⟨A, hA⟩ := frame hP.1
  have d : Data F P A Φ := ⟨s23, s12, val, singular_iff part hP.2, hA⟩
  obtain ⟨φ, hφ, eφ⟩ := map_forms d h
  have e (w) : (fun i => eval w (φ i)) = map F P A Φ w := funext (eφ w)
  refine ⟨φ, ⟨hφ, fun w nw => ?_, fun w nw => ?_, fun x nx hx => ?_⟩, ?_⟩
  · rw [e]; exact map_ne_zero' d h irr nw
  · rw [e]; exact map_zero' d w
  · obtain ⟨w, nw, k, ek⟩ := onto d h irr hx
    exact ⟨w, nw, k, fun z => nx (by rw [ek, z, zero_smul]), by rw [e]; exact ek⟩
  · rintro x nx hx np w w' nw nw' ⟨k, nk, ek⟩ ⟨k', nk', ek'⟩
    rw [e] at ek ek'
    refine injective d h irr nw nw' (k := k'⁻¹ * k) ?_ fun r er => np ?_
    · rw [mul_smul, ← ek, ek', inv_smul_smul₀ nk']
    · have nr : r ≠ 0 := by
        rintro rfl
        exact map_ne_zero' d h irr nw (by rw [er, zero_smul])
      exact ⟨k * r, mul_ne_zero nk nr, by rw [ek, er, smul_smul]⟩

/-- Step 3: (3) implies (2), with `s = 1`. -/
theorem polynomials_of_forms [CharZero K] {F : Poly K} {φ : Fin 3 → MvPolynomial (Fin 2) K}
    (h : Parametrises φ F) : HasPolynomials F := by
  obtain ⟨hom, ne, zero, -⟩ := h
  let γ : Fin 3 → Polynomial K := fun i => aeval ![1, Polynomial.X] (φ i)
  have ev (t : K) (i) : (γ i).eval t = eval ![1, t] (φ i) := by
    have := comp_aeval_apply (f := (![1, Polynomial.X] : Fin 2 → Polynomial K))
      (Polynomial.aeval t) (φ i)
    rw [← Polynomial.coe_aeval_eq_eval, this, ← coe_aeval_eq_eval]
    refine congrArg (fun v : Fin 2 → K => aeval v (φ i)) ?_
    ext j; fin_cases j <;> simp
  have nz (t : K) : (![1, t] : Fin 2 → K) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  refine ⟨γ, fun const => ?_, fun t => ?_, ?_⟩
  · -- the forms would be multiples of `s³`, with the common zero `(0,1)`
    apply ne ![0, 1] ne_one
    ext i
    obtain ⟨a, ha⟩ := const i
    have val (t : K) : eval ![1, t] (φ i) = a := by rw [← ev, ha, Polynomial.eval_C]
    have eq : φ i = MvPolynomial.C a * X 0 ^ 3 := by
      have x0 : (X 0 : MvPolynomial (Fin 2) K) ≠ 0 := X_ne_zero 0
      apply mul_left_cancel₀ x0
      refine MvPolynomial.funext fun w => ?_
      simp only [map_mul, eval_X, map_pow, eval_C]
      by_cases z : w 0 = 0
      · simp [z]
      · have e : w = w 0 • ![1, w 1 / w 0] := by
          ext j; fin_cases j <;> simp; field_simp
        have := (hom i).eval_smul (w 0) ![1, w 1 / w 0]
        conv_lhs => rw [e]
        rw [this, val]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]; ring
    simp [eq]
  · by_contra! z
    exact ne _ (nz t) (funext fun i => (ev t i).symm.trans (z i))
  · refine Polynomial.funext fun t => ?_
    have := comp_aeval_apply (f := γ) (Polynomial.aeval t) F
    rw [← Polynomial.coe_aeval_eq_eval, this, map_zero]
    have z := zero _ (nz t)
    rw [← coe_aeval_eq_eval] at z
    rw [← z]
    refine congrArg (fun v : Vec K => aeval v F) ?_
    ext i
    rw [Polynomial.coe_aeval_eq_eval, ev]

/-! ### Step 4: a smooth cubic has no parametrisation

The argument of `geo.plane-curves.no-parametrisation.proof`, for the degree 3. -/

open Polynomial in
/-- The chain rule. -/
lemma chain (γ : Fin 3 → Polynomial K) (F : Poly K) :
    derivative (MvPolynomial.aeval γ F) = ∑ i, derivative (γ i) * MvPolynomial.aeval γ (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg, mul_add, Finset.sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul, derivative_mul, hf, MvPolynomial.aeval_X]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, MvPolynomial.aeval_X, pderiv_X, mul_add,
      Finset.sum_add_distrib]
    have one : ∑ x, derivative (γ x) * (MvPolynomial.aeval γ f *
        MvPolynomial.aeval γ ((Pi.single x 1 : Fin 3 → Poly K) j)) =
        derivative (γ j) * MvPolynomial.aeval γ f := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ ne; simp [Pi.single_eq_of_ne ne.symm]
      · simp
    rw [one, Finset.sum_mul, add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring

/-- The coefficient of `t^(2e)` of a quadratic form in polynomials of degree at most `e`. -/
lemma top_coeff [CharZero K] {G : Poly K} (h : G.IsHomogeneous 2) (γ : Fin 3 → Polynomial K)
    {e : ℕ} (deg : ∀ i, (γ i).natDegree ≤ e) :
    (aeval γ G).coeff (e + e) = eval (fun i => (γ i).coeff e) G := by
  obtain ⟨B, -, val, -⟩ := bilinear h
  have expand : G = ∑ i, ∑ j,
      MvPolynomial.C (B (Pi.single i 1) (Pi.single j 1)) * (X i * X j) := by
    refine MvPolynomial.funext fun x => ?_
    have d : x = ∑ j, x j • (Pi.single j 1 : Vec K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [val]
    conv_lhs => rw [d]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
      eval_C, eval_X, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [expand]
  simp only [map_sum, map_mul, aeval_X, eval_X, eval_C, aeval_C, Polynomial.finsetSum_coeff,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_add_eq_of_natDegree_le (deg _) (deg _)]

open Polynomial in
/-- If `f g' = g f'` and the degree of `g` is at most the degree of `f`, then `g = c f`. -/
lemma ratio [CharZero K] {f g : Polynomial K} (pos : 1 ≤ f.natDegree)
    (deg : g.natDegree ≤ f.natDegree) (w : f * derivative g = g * derivative f) :
    ∃ a : K, g = Polynomial.C a * f := by
  have nf : f ≠ 0 := by rintro rfl; simp at pos
  have lf : f.coeff f.natDegree ≠ 0 := by simpa using nf
  let a := g.coeff f.natDegree / f.coeff f.natDegree
  refine ⟨a, sub_eq_zero.mp ?_⟩
  by_contra n
  set r := g - Polynomial.C a * f with hr
  have wr : f * derivative r = r * derivative f := by
    simp only [hr, derivative_sub, derivative_mul, derivative_C]
    linear_combination w
  have top : r.coeff f.natDegree = 0 := by
    simp only [hr, coeff_sub, Polynomial.coeff_C_mul, a]; field_simp; ring
  have dr : r.natDegree ≤ f.natDegree :=
    (natDegree_sub_le _ _).trans (max_le deg (natDegree_C_mul_le _ _))
  have lt : r.natDegree < f.natDegree := lt_of_le_of_ne dr fun e => by
    apply n; rw [← leadingCoeff_eq_zero, leadingCoeff, e, top]
  have lr : r.coeff r.natDegree ≠ 0 := by simpa using n
  obtain ⟨m, hm⟩ : ∃ m, f.natDegree = m + 1 := ⟨f.natDegree - 1, by omega⟩
  have right : (r * derivative f).coeff (r.natDegree + m) =
      r.coeff r.natDegree * (f.coeff f.natDegree * (m + 1)) := by
    rw [coeff_mul_add_eq_of_natDegree_le le_rfl
      ((natDegree_derivative_le f).trans (by omega)), coeff_derivative, hm]
  rcases Nat.eq_zero_or_pos r.natDegree with z | z
  · have : derivative r = 0 := derivative_of_natDegree_zero z
    rw [← wr, this, mul_zero, coeff_zero] at right
    have hm' : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact mul_ne_zero lr (mul_ne_zero lf hm') right.symm
  · obtain ⟨l, hl⟩ : ∃ l, r.natDegree = l + 1 := ⟨r.natDegree - 1, by omega⟩
    have left : (f * derivative r).coeff (f.natDegree + l) =
        f.coeff f.natDegree * (r.coeff r.natDegree * (l + 1)) := by
      rw [coeff_mul_add_eq_of_natDegree_le le_rfl
        ((natDegree_derivative_le r).trans (by omega)), coeff_derivative, hl]
    rw [wr, show f.natDegree + l = r.natDegree + m by omega, right] at left
    have : (m : K) = l := by
      apply mul_left_cancel₀ (mul_ne_zero lr lf)
      linear_combination left
    have : m = l := by exact_mod_cast this
    omega

open Polynomial in
/-- `geo.plane-curves.no-parametrisation` for the degree 3. -/
theorem no_parametrisation [IsAlgClosed K] [CharZero K] {F : Poly K} (h : F.IsHomogeneous 3)
    (smooth : Smooth F) {γ : Fin 3 → Polynomial K} (common : ∀ t, ∃ i, (γ i).eval t ≠ 0)
    (zero : MvPolynomial.aeval γ F = 0) : ∀ i, ∃ a, γ i = Polynomial.C a := by
  let N : Fin 3 → Polynomial K := fun i => MvPolynomial.aeval γ (pderiv i F)
  -- `γ` and `γ'` are perpendicular to the gradient
  have e1 : γ 0 * N 0 + γ 1 * N 1 + γ 2 * N 2 = 0 := by
    have := congrArg (MvPolynomial.aeval γ) h.sum_X_mul_pderiv
    simpa [Fin.sum_univ_three, zero] using this
  have e2 : derivative (γ 0) * N 0 + derivative (γ 1) * N 1 + derivative (γ 2) * N 2 = 0 := by
    have := chain γ F
    rw [zero, derivative_zero, Fin.sum_univ_three] at this
    exact this.symm
  -- the cross product
  let W : Fin 3 → Polynomial K := ![γ 1 * derivative (γ 2) - γ 2 * derivative (γ 1),
    γ 2 * derivative (γ 0) - γ 0 * derivative (γ 2), γ 0 * derivative (γ 1) - γ 1 * derivative (γ 0)]
  have w01 : W 0 * N 1 = W 1 * N 0 := by
    simp only [W, Matrix.cons_val]
    linear_combination derivative (γ 2) * e1 - γ 2 * e2
  have w02 : W 0 * N 2 = W 2 * N 0 := by
    simp only [W, Matrix.cons_val]
    linear_combination γ 1 * e2 - derivative (γ 1) * e1
  have w12 : W 1 * N 2 = W 2 * N 1 := by
    simp only [W, Matrix.cons_val]
    linear_combination derivative (γ 0) * e1 - γ 0 * e2
  -- `W = H N` with a polynomial `H`, since the `Nᵢ` have no common zero
  have evN (t : K) (i) : (N i).eval t = MvPolynomial.eval (fun j => (γ j).eval t) (pderiv i F) := by
    have := comp_aeval_apply (f := γ) (Polynomial.aeval t) (pderiv i F)
    rw [← Polynomial.coe_aeval_eq_eval, this, ← MvPolynomial.coe_aeval_eq_eval]
    rfl
  have unit : Ideal.span (Set.range N) = ⊤ := by
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range N))).principal
    have dvd (i) : g ∣ N i := Ideal.mem_span_singleton.mp
      ((show Ideal.span (Set.range N) = Ideal.span {g} from hg) ▸ Ideal.subset_span ⟨i, rfl⟩)
    by_cases dg : g.degree = 0
    · rw [hg]; exact Ideal.span_singleton_eq_top.mpr (isUnit_iff_degree_eq_zero.mpr dg)
    · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g dg
      exfalso
      obtain ⟨i, hi⟩ := common t
      refine hi (congrFun (smooth (fun j => (γ j).eval t) fun k => ?_) i)
      rw [← evN]
      exact (ht.dvd (dvd k))
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Polynomial K, ∑ i, b i * N i = 1 := by
    have : (1 : Polynomial K) ∈ Ideal.span (Set.range N) := unit ▸ Submodule.mem_top
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp this
    exact ⟨b, by simpa using hb⟩
  rw [Fin.sum_univ_three] at hb
  let H := b 0 * W 0 + b 1 * W 1 + b 2 * W 2
  have WH (i) : W i = H * N i := by
    fin_cases i
    · change W 0 = H * N 0; linear_combination -W 0 * hb + b 1 * w01 + b 2 * w02
    · change W 1 = H * N 1; linear_combination -W 1 * hb - b 0 * w01 + b 2 * w12
    · change W 2 = H * N 2; linear_combination -W 2 * hb - b 0 * w02 - b 1 * w12
  -- the greatest degree
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => (γ i).natDegree) ⟨0, by simp⟩
  have deg (i) : (γ i).natDegree ≤ (γ m).natDegree := hm i (Finset.mem_univ i)
  by_cases small : (γ m).natDegree = 0
  · intro i
    exact ⟨_, eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (small ▸ deg i))⟩
  exfalso
  have pos : 1 ≤ (γ m).natDegree := Nat.one_le_iff_ne_zero.mpr small
  -- `H = 0` by the degrees
  have H0 : H = 0 := by
    by_contra nH
    let top : Vec K := fun i => (γ i).coeff (γ m).natDegree
    have nt : top ≠ 0 := by
      intro z
      have : (γ m).coeff (γ m).natDegree = 0 := congrFun z m
      rw [coeff_natDegree, leadingCoeff_eq_zero] at this
      rw [this] at small; simp at small
    obtain ⟨j, hj⟩ : ∃ j, MvPolynomial.eval top (pderiv j F) ≠ 0 := by
      by_contra! z; exact nt (smooth _ z)
    have big : (γ m).natDegree + (γ m).natDegree ≤ (N j).natDegree := by
      apply le_natDegree_of_ne_zero
      rw [top_coeff (h.pderiv (i := j)) γ deg]
      exact hj
    have nN : N j ≠ 0 := by intro z; rw [z, natDegree_zero] at big; omega
    have dW : (W j).natDegree ≤ (γ m).natDegree + ((γ m).natDegree - 1) := by
      have t (a b) : (γ a * derivative (γ b)).natDegree ≤
          (γ m).natDegree + ((γ m).natDegree - 1) :=
        natDegree_mul_le.trans (add_le_add (deg a)
          ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right (deg b) 1)))
      fin_cases j <;> exact (natDegree_sub_le _ _).trans (max_le (t _ _) (t _ _))
    rw [WH, natDegree_mul nH nN] at dW
    omega
  -- so `γ` is a constant vector times one component
  have cross (i j) : γ i * derivative (γ j) = γ j * derivative (γ i) := by
    have z (k) : W k = 0 := by rw [WH, H0, zero_mul]
    have z0 : γ 1 * derivative (γ 2) - γ 2 * derivative (γ 1) = 0 := z 0
    have z1 : γ 2 * derivative (γ 0) - γ 0 * derivative (γ 2) = 0 := z 1
    have z2 : γ 0 * derivative (γ 1) - γ 1 * derivative (γ 0) = 0 := z 2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | linear_combination z0 | linear_combination -z0 | linear_combination z1 |
        linear_combination -z1 | linear_combination z2 | linear_combination -z2
  have nd : (γ m).degree ≠ 0 := by
    intro e; rw [natDegree_eq_of_degree_eq_some e] at small; exact small rfl
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (γ m) nd
  obtain ⟨i, hi⟩ := common t
  obtain ⟨a, ea⟩ := ratio pos (deg i) (cross m i)
  apply hi
  rw [ea, Polynomial.eval_mul, show (γ m).eval t = 0 from ht, mul_zero]

/-- `geo.classical-varieties.cubic-parametric.proof`. For an irreducible form `F` of degree 3 in
three variables the conditions (1), (2), (3) are equivalent; a singular point is unique, and then
the map in (3) can be chosen injective away from it. The twisted cubic has a parametrisation,
and `ν` and its two partial derivatives span a line at each point: it has no singular point. -/
theorem cubic_parametric [IsAlgClosed K] [CharZero K] {F : Poly K} (h : F.IsHomogeneous 3)
    (irr : Irreducible F) :
    [∃ P, Singular F P, HasPolynomials F, ∃ φ, Parametrises φ F].TFAE ∧
    (∀ P, Singular F P → (∀ P', Singular F P' → SamePoint3 P P') ∧
      ∃ φ, Parametrises φ F ∧ ∀ x, x ≠ 0 → eval x F = 0 → ¬ SamePoint3 P x →
        ∃ w, w ≠ 0 ∧ SamePoint3 (fun i => eval w (φ i)) x ∧
          ∀ w', w' ≠ 0 → SamePoint3 (fun i => eval w' (φ i)) x → ∃ r : K, r ≠ 0 ∧ w' = r • w) ∧
    ∀ w : Fin 2 → K, w ≠ 0 → nu w ≠ 0 ∧
      finrank K (Submodule.span K {nu w, nuS w, nuT w}) = 2 := by
  refine ⟨?_, fun P hP => ⟨fun P' hP' => ?_, ?_⟩, fun w nw => ⟨nu_ne_zero nw, ?_⟩⟩
  · tfae_have 1 → 3 := by
      rintro ⟨P, hP⟩
      obtain ⟨φ, hφ, -⟩ := parametrised h irr hP
      exact ⟨φ, hφ⟩
    tfae_have 3 → 2 := fun ⟨φ, hφ⟩ => polynomials_of_forms hφ
    tfae_have 2 → 1 := by
      rintro ⟨γ, nc, common, zero⟩
      by_contra! none
      refine nc (no_parametrisation h (fun x hx => ?_) common zero)
      by_contra nx
      exact none x ⟨nx, hx⟩
    tfae_finish
  · obtain ⟨k, e⟩ := singular_unique h irr hP hP'
    exact ⟨k, fun z => hP'.1 (by rw [e, z, zero_smul]), e⟩
  · obtain ⟨φ, hφ, inj⟩ := parametrised h irr hP
    refine ⟨φ, hφ, fun x nx hx np => ?_⟩
    obtain ⟨w, nw, s⟩ := hφ.2.2.2 x nx hx
    exact ⟨w, nw, s, fun w' nw' s' => inj x nx hx np w w' nw nw' s s'⟩
  · rw [Submodule.span_insert_eq_span (nu_mem_tangentAt w)]
    exact tangentAt_isLine nw

end Arche.Lessons.ClassicalVarieties.SingularCubic
