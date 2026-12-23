import Arche.Lessons.CircleInversion.SharedB
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.QuadraticDiscriminant

/-! geo.inversion.apollonius.proof. Circles are sets of points of the plane, and touching means:
different, with exactly one common point. The signed equations are derived from this. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.Apollonius
open Complex Metric SharedB

/-- Two circles touch if they are different and have exactly one common point. -/
def Touches (C K : Set ℂ) := C ≠ K ∧ ∃! z, z ∈ C ∩ K

def IsSign (e : ℝ) := e = 1 ∨ e = -1

/-- Equation (1). -/
def Eqn (a : ℂ) (r e : ℝ) (x : ℂ) (ρ : ℝ) := ‖x - a‖ ^ 2 = (ρ + e * r) ^ 2

/-! ### Step 1 -/

/-- Exactly one common point means that the distance of the centres is the sum or the difference
of the radii. -/
lemma distances {a x : ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (n : sphere x ρ ≠ sphere a r) :
    (∃! z, z ∈ sphere x ρ ∩ sphere a r) ↔ ‖x - a‖ = ρ + r ∨ ‖x - a‖ = |ρ - r| := by
  by_cases h : x = a
  · subst h
    have ne : ρ ≠ r := fun e => n (by rw [e])
    rw [sub_self, norm_zero]
    constructor
    · rintro ⟨z, ⟨h₁, h₂⟩, -⟩
      exact (ne ((mem_sphere.mp h₁).symm.trans (mem_sphere.mp h₂))).elim
    · rintro (h | h)
      · linarith
      · exact (ne (sub_eq_zero.mp (abs_eq_zero.mp h.symm))).elim
  have d : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have sw : (∃! z, z ∈ sphere x ρ ∩ sphere a r) ↔ ∃! z, z ∈ sphere a r ∧ z ∈ sphere x ρ :=
    existsUnique_congr fun z => and_comm
  rw [sw, oneCommon h hr.le hρ.le]
  have f := heightFactor (r := r) (s := ρ) d
  have p : 0 < 4 * ‖x - a‖ ^ 4 := by positivity
  rw [← mul_left_inj' p.ne', f, zero_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sq_eq_sq₀ (by positivity) hρ.le, eq_comm (a := ρ ^ 2), sq_eq_sq_iff_abs_eq_abs]
  rw [abs_of_pos hρ]
  constructor
  · rintro (h | h)
    · right; rw [abs_of_pos (by linarith)]; linarith
    · rcases abs_cases (‖x - a‖ - r) with ⟨e, _⟩ | ⟨e, _⟩
      · left; linarith
      · right; rw [abs_of_neg (by linarith)]; linarith
  · rintro (h | h)
    · right; rw [h]; simp [abs_of_pos hρ]
    · rcases abs_cases (ρ - r) with ⟨e, _⟩ | ⟨e, _⟩
      · left; linarith
      · right; rw [h, e]; simp [abs_of_pos hρ]

/-- The two equations cannot both hold. -/
lemma signUnique {a x : ℂ} {r ρ e e' : ℝ} (hr : 0 < r) (hρ : ρ ≠ 0) (s : IsSign e) (s' : IsSign e')
    (h : Eqn a r e x ρ) (h' : Eqn a r e' x ρ) : e = e' := by
  unfold Eqn at h h'
  have : 4 * (ρ * r) ≠ 0 := by positivity
  rcases s with rfl | rfl <;> rcases s' with rfl | rfl
  · rfl
  · exact (this (by linarith)).elim
  · exact (this (by linarith)).elim
  · rfl

/-- Part (a): touching is one of the two signed equations. -/
theorem partA {a x : ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    (Touches (sphere x ρ) (sphere a r) ↔
      sphere x ρ ≠ sphere a r ∧ ∃ e, IsSign e ∧ Eqn a r e x ρ) ∧
    ∀ e e', IsSign e → IsSign e' → Eqn a r e x ρ → Eqn a r e' x ρ → e = e' := by
  refine ⟨and_congr_right fun n => ?_, fun e e' s s' => signUnique hr hρ.ne' s s'⟩
  rw [distances hr hρ n]
  unfold Eqn
  constructor
  · rintro (h | h)
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h, sq_abs]; ring⟩
  · rintro ⟨e, rfl | rfl, h⟩
    · left
      rwa [one_mul, sq_eq_sq₀ (norm_nonneg _) (by positivity)] at h
    · right
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, h]; ring

/-! ### Step 2 -/

/-- Real part of `conj u * x`. -/
def dot (u x : ℂ) : ℝ := u.re * x.re + u.im * x.im

/-- Two linear equations with independent coefficients have exactly one solution. -/
lemma linear {u v : ℂ} (h : u.re * v.im - u.im * v.re ≠ 0) (c d : ℝ) :
    ∃ p, dot u p = c ∧ dot v p = d ∧ ∀ x, dot u x = c → dot v x = d → x = p := by
  refine ⟨⟨(c * v.im - d * u.im) / (u.re * v.im - u.im * v.re),
    (d * u.re - c * v.re) / (u.re * v.im - u.im * v.re)⟩, ?_, ?_, ?_⟩
  · simp only [dot]; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]; ring
  · simp only [dot]; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]; ring
  · intro x hx hy
    simp only [dot] at hx hy
    refine Complex.ext ?_ ?_
    · rw [eq_div_iff h]; linear_combination v.im * hx - u.im * hy
    · rw [eq_div_iff h]; linear_combination u.re * hy - v.re * hx

/-- An equation of degree at most 2 has at most two solutions, unless all coefficients are 0. -/
lemma quadratic {A B C : ℝ} (h : ¬ (A = 0 ∧ B = 0 ∧ C = 0)) :
    {t : ℝ | A * t ^ 2 + B * t + C = 0}.encard ≤ 2 := by
  by_contra! k
  obtain ⟨s, sub, hs⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt k)
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := Set.encard_eq_three.mp (hs.trans (by norm_num))
  have hx : A * x ^ 2 + B * x + C = 0 := sub (by simp)
  have hy : A * y ^ 2 + B * y + C = 0 := sub (by simp)
  have hz : A * z ^ 2 + B * z + C = 0 := sub (by simp)
  have e₁ : A * (x + y) + B = 0 := by
    apply (mul_eq_zero.mp (show (x - y) * _ = 0 from ?_)).resolve_left (sub_ne_zero.mpr xy)
    linear_combination hx - hy
  have e₂ : A * (x + z) + B = 0 := by
    apply (mul_eq_zero.mp (show (x - z) * _ = 0 from ?_)).resolve_left (sub_ne_zero.mpr xz)
    linear_combination hx - hz
  have a : A = 0 := by
    apply (mul_eq_zero.mp (show (y - z) * _ = 0 from ?_)).resolve_left (sub_ne_zero.mpr yz)
    linear_combination e₁ - e₂
  subst a
  have b : B = 0 := by linarith
  subst b
  exact h ⟨rfl, rfl, by linarith⟩

lemma independent {a : Fin 3 → ℂ} (h : ¬ Collinear ℝ (Set.range a)) :
    (a 1 - a 0).re * (a 2 - a 0).im - (a 1 - a 0).im * (a 2 - a 0).re ≠ 0 := by
  intro z
  apply h
  by_cases n : a 1 = a 0
  · rw [collinear_iff_of_mem (Set.mem_range_self 0)]
    refine ⟨a 2 - a 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [n]⟩
    · exact ⟨1, by simp⟩
  rw [collinear_iff_of_mem (Set.mem_range_self 0)]
  refine ⟨a 1 - a 0, ?_⟩
  rintro _ ⟨i, rfl⟩
  have m : normSq (a 1 - a 0) ≠ 0 := normSq_eq_zero.not.mpr (sub_ne_zero.mpr n)
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨dot (a 1 - a 0) (a 2 - a 0) / normSq (a 1 - a 0), ?_⟩
    simp only [Fin.reduceFinMk, vadd_eq_add]
    rw [← sub_eq_iff_eq_add]
    generalize a 2 - a 0 = v at *
    generalize a 1 - a 0 = u at *
    refine Complex.ext ?_ ?_ <;>
      simp only [real_smul, re_ofReal_mul, im_ofReal_mul] <;> field_simp <;>
      simp only [normSq_apply, dot]
    · linear_combination -u.im * z
    · linear_combination u.re * z

/-- The solutions of the three equations (1). -/
def Sol (a : Fin 3 → ℂ) (r e : Fin 3 → ℝ) : Set (ℂ × ℝ) :=
  {s | ∀ i, Eqn (a i) (r i) (e i) s.1 s.2}

/-- Part (b): at most two solutions for each choice of signs. The centre is `p + ρ q`, and `ρ`
satisfies an equation of degree at most 2 whose coefficients are not all 0. -/
theorem partB {a : Fin 3 → ℂ} {r e : Fin 3 → ℝ} (h : ¬ Collinear ℝ (Set.range a))
    (hs : ∀ i, IsSign (e i)) : (Sol a r e).encard ≤ 2 := by
  have es (i) : e i ^ 2 = 1 := by rcases hs i with h | h <;> rw [h] <;> norm_num
  have ind := independent h
  let c (i : Fin 3) : ℝ :=
    ((a i).re ^ 2 + (a i).im ^ 2 - (a 0).re ^ 2 - (a 0).im ^ 2 + r 0 ^ 2 - r i ^ 2) / 2
  let d (i : Fin 3) : ℝ := e 0 * r 0 - e i * r i
  -- the differences of the equations are linear
  have diff {x : ℂ} {ρ : ℝ} (hx : (x, ρ) ∈ Sol a r e) (i) :
      dot (a i - a 0) x = c i + ρ * d i := by
    have h₀ := hx 0
    have h₁ := hx i
    simp only [Eqn, normSqXY, sub_re, sub_im] at h₀ h₁
    simp only [dot, c, d, sub_re, sub_im]
    linear_combination (h₀ - h₁) / 2 + r 0 ^ 2 / 2 * es 0 - r i ^ 2 / 2 * es i
  obtain ⟨p, p₁, p₂, -⟩ := linear ind (c 1) (c 2)
  obtain ⟨q, q₁, q₂, -⟩ := linear ind (d 1) (d 2)
  have centre {x : ℂ} {ρ : ℝ} (hx : (x, ρ) ∈ Sol a r e) : x = p + ρ * q := by
    obtain ⟨y, _, _, u⟩ := linear ind (c 1 + ρ * d 1) (c 2 + ρ * d 2)
    rw [u x (diff hx 1) (diff hx 2)]
    refine (u _ ?_ ?_).symm
    · rw [← p₁, ← q₁]; simp [dot]; ring
    · rw [← p₂, ← q₂]; simp [dot]; ring
  have pi (i) : dot (a i - a 0) p = c i := by
    fin_cases i
    · simp [dot, c]
    · exact p₁
    · exact p₂
  have qi (i) : dot (a i - a 0) q = d i := by
    fin_cases i
    · simp [dot, d]
    · exact q₁
    · exact q₂
  -- the coefficients of the equation for ρ
  let A := q.re ^ 2 + q.im ^ 2 - 1
  let B := 2 * (dot q (p - a 0) - e 0 * r 0)
  let C := (p - a 0).re ^ 2 + (p - a 0).im ^ 2 - r 0 ^ 2
  have quad {x : ℂ} {ρ : ℝ} (hx : (x, ρ) ∈ Sol a r e) : A * ρ ^ 2 + B * ρ + C = 0 := by
    have h₀ := hx 0
    rw [centre hx] at h₀
    simp only [Eqn, normSqXY, sub_re, sub_im, add_re, add_im, re_ofReal_mul, im_ofReal_mul] at h₀
    simp only [A, B, C, dot, sub_re, sub_im]
    linear_combination h₀ + r 0 ^ 2 * es 0
  have nz : ¬ (A = 0 ∧ B = 0 ∧ C = 0) := by
    rintro ⟨hA, hB, hC⟩
    apply h
    -- compare the coefficients for each i
    have hq : q.re ^ 2 + q.im ^ 2 = 1 := by linarith
    have b (i) : dot q (p - a i) = e i * r i := by
      have := qi i
      simp only [B, d, dot, sub_re, sub_im] at this hB ⊢
      linarith
    have k (i) : (p - a i).re ^ 2 + (p - a i).im ^ 2 = r i ^ 2 := by
      have := pi i
      simp only [C, c, dot, sub_re, sub_im] at this hC ⊢
      linear_combination hC - 2 * this
    -- so `conj q * (p - a i)` is real
    have im (i) : q.re * (p - a i).im - q.im * (p - a i).re = 0 := by
      have s : (q.re * (p - a i).im - q.im * (p - a i).re) ^ 2 = 0 := by
        have b := b i
        unfold dot at b
        linear_combination ((p - a i).re ^ 2 + (p - a i).im ^ 2) * hq + k i - r i ^ 2 * es i -
          (q.re * (p - a i).re + q.im * (p - a i).im + e i * r i) * b
      exact pow_eq_zero_iff two_ne_zero |>.mp s
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q, ?_⟩
    rintro _ ⟨i, rfl⟩
    refine ⟨-(e i * r i), ?_⟩
    have b := b i
    have im := im i
    unfold dot at b
    rw [vadd_eq_add]
    refine Complex.ext ?_ ?_ <;>
      simp only [real_smul, add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im] at *
    · linear_combination (p.re - (a i).re) * hq - q.re * b + q.im * im
    · linear_combination (p.im - (a i).im) * hq - q.im * b - q.re * im
  calc (Sol a r e).encard ≤ ((fun ρ : ℝ => (p + ρ * q, ρ)) ''
        {t : ℝ | A * t ^ 2 + B * t + C = 0}).encard :=
        Set.encard_le_encard fun ⟨x, ρ⟩ hx => ⟨ρ, quad hx, by rw [centre hx]⟩
    _ ≤ _ := Set.encard_image_le _ _
    _ ≤ 2 := quadratic nz

/-! ### Step 3 -/

/-- The set of circles that touch the three circles with centres `a i` and radii `r i`. -/
def Touching (a : Fin 3 → ℂ) (r : Fin 3 → ℝ) : Set (Set ℂ) :=
  {C | ∃ x ρ, 0 < ρ ∧ C = sphere x ρ ∧ ∀ i, Touches C (sphere (a i) (r i))}

lemma flip {a x : ℂ} {r e ρ : ℝ} (h : Eqn a r e x ρ) : Eqn a r (-e) x (-ρ) := by
  unfold Eqn at *; rw [h]; ring

lemma negSign {e : ℝ} (h : IsSign e) : IsSign (-e) := by
  rcases h with rfl | rfl
  · exact .inr rfl
  · exact .inl (neg_neg _)

/-- The four choices of signs with first sign 1. -/
def sg (b : Bool) : ℝ := bif b then 1 else -1
def signs (b : Bool × Bool) : Fin 3 → ℝ := ![1, sg b.1, sg b.2]

lemma sgSign (b : Bool) : IsSign (sg b) := by cases b <;> simp [sg, IsSign]
lemma signsSign (b : Bool × Bool) (i) : IsSign (signs b i) := by
  fin_cases i
  · exact .inl rfl
  · exact sgSign _
  · exact sgSign _

lemma sgAll {e : ℝ} (h : IsSign e) : ∃ b, sg b = e := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

lemma signsAll {e : Fin 3 → ℝ} (h : ∀ i, IsSign (e i)) (h₀ : e 0 = 1) : ∃ b, signs b = e := by
  obtain ⟨b, hb⟩ := sgAll (h 1)
  obtain ⟨c, hc⟩ := sgAll (h 2)
  refine ⟨(b, c), funext fun i => ?_⟩
  fin_cases i
  · exact h₀.symm
  · exact hb
  · exact hc

/-- Part (c), first half: at most eight circles touch the three circles. -/
theorem atMostEight {a : Fin 3 → ℂ} {r : Fin 3 → ℝ} (hr : ∀ i, 0 < r i)
    (h : ¬ Collinear ℝ (Set.range a)) : (Touching a r).encard ≤ 8 := by
  have cover : Touching a r ⊆
      ⋃ b ∈ (Finset.univ : Finset (Bool × Bool)),
        (fun s : ℂ × ℝ => sphere s.1 |s.2|) '' Sol a r (signs b) := by
    rintro _ ⟨x, ρ, hρ, rfl, t⟩
    choose e he hE using fun i => (((partA (hr i) hρ).1).mp (t i)).2
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    rcases he 0 with h₀ | h₀
    · obtain ⟨b, hb⟩ := signsAll he h₀
      exact ⟨b, (x, ρ), by rw [hb]; exact hE, by simp [abs_of_pos hρ]⟩
    · obtain ⟨b, hb⟩ := signsAll (fun i => negSign (he i)) (by simp [h₀])
      exact ⟨b, (x, -ρ), by rw [hb]; exact fun i => flip (hE i), by simp [abs_of_pos hρ]⟩
  refine (Set.encard_le_encard cover).trans ((Finset.set_encard_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun b _ =>
    (Set.encard_image_le _ _).trans (partB h (signsSign b))).trans ?_
  simp; norm_num

/-! ### Step 4 -/

def exCentre : Fin 3 → ℂ := ![0, 4, 4 * I]

lemma exNot : ¬ Collinear ℝ (Set.range exCentre) := by
  rw [collinear_iff_of_mem (Set.mem_range_self 0)]
  rintro ⟨v, h⟩
  obtain ⟨s, hs⟩ := h _ (Set.mem_range_self 1)
  obtain ⟨t, ht⟩ := h _ (Set.mem_range_self 2)
  simp only [exCentre, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vadd_eq_add,
    add_zero, real_smul] at hs ht
  have a := congrArg re hs
  have b := congrArg im hs
  have c := congrArg re ht
  have d := congrArg im ht
  simp at a b c d
  rcases b with b | b
  · simp [b] at a
  · simp [b] at d

/-- `e_i = (1 - ε_i) / 2`. -/
def ee (b : Bool) : ℝ := bif b then 0 else 1

/-- The left side of the quadratic equation for the radius. -/
def eightPoly (e ρ : ℝ) := (1 - e / 4) * ρ ^ 2 + 2 * (1 - e) * ρ - 7

/-- The product of the roots is negative: one positive and one negative root. -/
lemma roots {A B : ℝ} (hA : 0 < A) (s : Bool) :
    ∃ ρ : ℝ, 0 < sg s * ρ ∧ A * ρ ^ 2 + 2 * B * ρ - 7 = 0 := by
  have p : 0 < B ^ 2 + 7 * A := by positivity
  have sq := Real.sq_sqrt p.le
  have big : |B| < √(B ^ 2 + 7 * A) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  obtain ⟨b₁, b₂⟩ := abs_lt.mp big
  generalize √(B ^ 2 + 7 * A) = S at *
  cases s
  · refine ⟨(-B - S) / A, ?_, ?_⟩
    · have : 0 < (S + B) / A := div_pos (by linarith) hA
      simp only [sg, Bool.cond_false]; convert this using 1; ring
    · field_simp; linear_combination sq
  · refine ⟨(-B + S) / A, ?_, ?_⟩
    · have : 0 < (S - B) / A := div_pos (by linarith) hA
      simp only [sg, Bool.cond_true]; convert this using 1; ring
    · field_simp; linear_combination sq

lemma eePos (b : Bool × Bool) : 0 < 1 - (ee b.1 + ee b.2) / 4 := by
  rcases b with ⟨_ | _, _ | _⟩ <;> norm_num [ee]

def rad (b : Bool × Bool) (s : Bool) : ℝ :=
  (roots (B := 1 - (ee b.1 + ee b.2)) (eePos b) s).choose
lemma radSign (b s) : 0 < sg s * rad b s :=
  (roots (B := 1 - (ee b.1 + ee b.2)) (eePos b) s).choose_spec.1
lemma radEq (b s) : eightPoly (ee b.1 + ee b.2) (rad b s) = 0 :=
  (roots (B := 1 - (ee b.1 + ee b.2)) (eePos b) s).choose_spec.2
lemma radNe (b s) : rad b s ≠ 0 := fun h => by simpa [h] using radSign b s

/-- Neither 1 nor -1 is a root. -/
lemma radOne (b s) : |rad b s| ≠ 1 := by
  intro h
  have e := radEq b s
  rcases (abs_eq one_pos.le).mp h with h | h <;> rw [h] at e <;>
    rcases b with ⟨_ | _, _ | _⟩ <;> norm_num [eightPoly, ee] at e

def cen (b : Bool × Bool) (ρ : ℝ) : ℂ := ⟨2 + ρ / 2 * ee b.1, 2 + ρ / 2 * ee b.2⟩

lemma cenSol (b s) : (cen b (rad b s), rad b s) ∈ Sol exCentre (fun _ => 1) (signs b) := by
  have e := radEq b s
  intro i
  generalize rad b s = ρ at e
  fin_cases i <;> rcases b with ⟨_ | _, _ | _⟩ <;>
    norm_num [Eqn, normSqXY, exCentre, cen, signs, sg, ee, eightPoly] at e ⊢ <;>
    linear_combination -e

/-- The eight circles. -/
def eight (t : (Bool × Bool) × Bool) : Set ℂ := sphere (cen t.1 (rad t.1 t.2)) |rad t.1 t.2|

lemma eightTouch (t) : eight t ∈ Touching exCentre (fun _ => 1) := by
  obtain ⟨b, s⟩ := t
  have p : 0 < |rad b s| := abs_pos.mpr (radNe b s)
  refine ⟨_, _, p, rfl, fun i => (partA one_pos p).1.mpr ⟨fun h => radOne b s
    (sphereInj p one_pos h).2, ?_⟩⟩
  have h := cenSol b s i
  rcases abs_choice (rad b s) with e | e
  · exact ⟨_, signsSign b i, by rw [e]; exact h⟩
  · exact ⟨_, negSign (signsSign b i), by rw [e]; exact flip h⟩

lemma sgInj {b c : Bool} (h : sg b = sg c) : b = c := by
  cases b <;> cases c <;> norm_num [sg] at h <;> rfl

/-- The signs of a circle tell which choice was made and whether ρ is positive. -/
lemma eightInj : Function.Injective eight := by
  rintro ⟨b, s⟩ ⟨c, t⟩ h
  obtain ⟨hx, hr⟩ := sphereInj (abs_pos.mpr (radNe b s)) (abs_pos.mpr (radNe c t)) h
  have h₁ := cenSol b s
  have h₂ := cenSol c t
  dsimp only at hx hr
  simp only [Sol, Set.mem_ofPred_eq] at h₁ h₂
  rw [← hx] at h₂
  rcases abs_eq_abs.mp hr with e | e
  · rw [← e] at h₂
    have k (i) : signs b i = signs c i :=
      signUnique one_pos (radNe b s) (signsSign b i) (signsSign c i) (h₁ i) (h₂ i)
    have bc : b = c := Prod.ext (sgInj (k 1)) (sgInj (k 2))
    have st : s = t := by
      have p := radSign b s
      have q := radSign c t
      rw [← e] at q
      cases s <;> cases t <;> simp only [sg, Bool.cond_true, Bool.cond_false] at p q <;>
        first | rfl | (exfalso; linarith)
    rw [bc, st]
  · have h₃ := flip (h₂ 0)
    rw [← e] at h₃
    have := signUnique one_pos (radNe b s) (signsSign b 0) (negSign (signsSign c 0)) (h₁ 0) h₃
    norm_num [signs] at this

theorem exactlyEight : (Touching exCentre (fun _ => 1)).encard = 8 := by
  apply le_antisymm (atMostEight (fun _ => one_pos) exNot)
  have : (Set.range eight).encard = 8 := by
    rw [← Set.image_univ, eightInj.encard_image, Set.encard_univ]; simp
  rw [← this]
  exact Set.encard_le_encard (by rintro _ ⟨t, rfl⟩; exact eightTouch t)

/-! ### Step 5 -/

/-- Part (d), first example: no circle touches the circles with centre 0 and radii 1, 2, 3. -/
theorem noCircle : Touching (fun _ => 0) ![1, 2, 3] = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨x, ρ, hρ, rfl, t⟩
  have d (i) (hr : 0 < (![1, 2, 3] : Fin 3 → ℝ) i) :=
    (distances hr hρ (t i).1).mp (t i).2
  have d₁ := d 0 (by norm_num)
  have d₂ := d 1 (by norm_num)
  have d₃ := d 2 (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero] at d₁ d₂ d₃
  -- the first and the third circle leave two cases
  have two : (ρ = 1 ∧ ‖x‖ = 2) ∨ (ρ = 2 ∧ ‖x‖ = 1) := by
    rcases d₁ with d₁ | d₁ <;> rcases d₃ with d₃ | d₃ <;>
      rcases abs_cases (ρ - 1) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases abs_cases (ρ - 3) with ⟨f, _⟩ | ⟨f, _⟩ <;>
      first | (exfalso; linarith) | (left; constructor <;> linarith) |
        (right; constructor <;> linarith)
  rcases two with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at d₂ <;> norm_num at d₂

/-- Part (d), second example: infinitely many circles touch the circles with centres and radii
1, 2, 3, because they all pass through 0 with the same tangent. -/
theorem manyCircles : (Touching ![1, 2, 3] ![1, 2, 3]).Infinite := by
  refine Set.infinite_of_injective_forall_mem (α := ℕ)
    (f := fun n => sphere (((n : ℝ) + 4 : ℝ) : ℂ) ((n : ℝ) + 4)) ?_ ?_
  · intro m n h
    have := (sphereInj (by positivity) (by positivity) h).2
    exact_mod_cast add_right_cancel this
  · intro n
    have p : (0 : ℝ) < (n : ℝ) + 4 := by positivity
    have c (k : ℝ) (hk : 0 < k) (l : k ≤ 3) :
        Touches (sphere (((n : ℝ) + 4 : ℝ) : ℂ) ((n : ℝ) + 4)) (sphere (k : ℂ) k) := by
      have q : (0 : ℝ) ≤ n := n.cast_nonneg
      refine (partA hk p).1.mpr ⟨fun h => ?_, -1, .inr rfl, ?_⟩
      · linarith [(sphereInj p hk h).2]
      · rw [Eqn, ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]; ring
    refine ⟨_, _, p, rfl, fun i => ?_⟩
    fin_cases i
    · simpa using c 1 (by norm_num) (by norm_num)
    · simpa using c 2 (by norm_num) (by norm_num)
    · simpa using c 3 (by norm_num) (by norm_num)

lemma realLine {s : Set ℂ} (h : ∀ z ∈ s, z.im = 0) : Collinear ℝ s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  exact ⟨0, 1, fun z hz => ⟨z.re, Complex.ext (by simp) (by simp [h z hz])⟩⟩

/-- geo.inversion.apollonius.proof. Parts (a) to (d). -/
theorem certificate :
    (∀ (a x : ℂ) (r ρ : ℝ), 0 < r → 0 < ρ →
      (Touches (sphere x ρ) (sphere a r) ↔
        sphere x ρ ≠ sphere a r ∧ ∃ e, IsSign e ∧ ‖x - a‖ ^ 2 = (ρ + e * r) ^ 2) ∧
      ∀ e e', IsSign e → IsSign e' → ‖x - a‖ ^ 2 = (ρ + e * r) ^ 2 →
        ‖x - a‖ ^ 2 = (ρ + e' * r) ^ 2 → e = e') ∧
    (∀ (a : Fin 3 → ℂ) (r : Fin 3 → ℝ), (∀ i, 0 < r i) → ¬ Collinear ℝ (Set.range a) →
      (∀ e : Fin 3 → ℝ, (∀ i, IsSign (e i)) →
        {s : ℂ × ℝ | ∀ i, ‖s.1 - a i‖ ^ 2 = (s.2 + e i * r i) ^ 2}.encard ≤ 2) ∧
      (Touching a r).encard ≤ 8) ∧
    (¬ Collinear ℝ (Set.range ![(0 : ℂ), 4, 4 * I]) ∧
      (Touching ![0, 4, 4 * I] fun _ => 1).encard = 8) ∧
    (∃ (a : Fin 3 → ℂ) (r : Fin 3 → ℝ), (∀ i, 0 < r i) ∧ Collinear ℝ (Set.range a) ∧
      Touching a r = ∅) ∧
    (∃ (a : Fin 3 → ℂ) (r : Fin 3 → ℝ), (∀ i, 0 < r i) ∧ Collinear ℝ (Set.range a) ∧
      (Touching a r).Infinite) := by
  refine ⟨fun a x r ρ hr hρ => partA hr hρ, fun a r hr h => ⟨fun e he => partB h he,
    atMostEight hr h⟩, ⟨exNot, exactlyEight⟩, ⟨_, _, ?_, ?_, noCircle⟩, ⟨_, _, ?_, ?_, manyCircles⟩⟩
  · intro i; fin_cases i <;> norm_num
  · exact realLine (by rintro _ ⟨i, rfl⟩; rfl)
  · intro i; fin_cases i <;> norm_num
  · exact realLine (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp)

end Arche.Lessons.CircleInversion.Apollonius
