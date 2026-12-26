import Arche.Lessons.Next.N3Reach.TotallyReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Which roots can a stick find?

Certifies `x.fld.reach.stick-roots.solution`: the numbers found with ruler and stick form a field
with `√(a² + b²)`; it does not contain `√(1 + √2)` and contains `√(2 + √2)`, as a sum of two
squares shows; and the vertex of the regular pentagon can be found.
-/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.StickRoots
open Polynomial IntermediateField Module Arche.Lessons.Constructions Ruler Stick TotallyReal

/-! ### Step 1 -/

/-- `r = √(a² + b²)` from the point `(a/r, b/r)` that the stick marks. -/
theorem sqrt_mem_F {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) : √(a ^ 2 + b ^ 2) ∈ F := by
  obtain ⟨⟨K, hK⟩, pt⟩ := calculate
  have mK {x : ℝ} : x ∈ F ↔ x ∈ K := by rw [← hK]; rfl
  by_cases h : a = 0
  · rw [h, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    rcases abs_choice b with k | k <;> rw [k]
    · exact hb
    · exact mK.2 (K.neg_mem (mK.1 hb))
  have pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have sq := Real.sq_sqrt pos.le
  have r0 := (Real.sqrt_pos.2 pos).ne'
  set r := √(a ^ 2 + b ^ 2)
  have p : Found (a / r, b / r) := by
    refine Found.stick (A := (0, 0)) (B := (a, b)) (by simpa using found_rational 0 0)
      ((pt a b).2 ⟨ha, hb⟩) (fun e => h (Prod.ext_iff.1 e).1.symm) ?_ ?_
    · simp only [Line, Set.mem_ofPred_eq, sub_zero]; ring
    · simp only [Circ, Set.mem_ofPred_eq, sub_zero]; field_simp; exact sq.symm
  have q : a / r ∈ K := mK.1 ((pt _ _).1 p).1
  rw [mK, show r = a / (a / r) by field_simp]
  exact K.div_mem (mK.1 ha) q

/-! ### Step 2 -/

/-- The number `√(1 + √2)`. -/
def z : ℝ := √(1 + √2)

theorem z_sq : z ^ 2 = 1 + √2 := Real.sq_sqrt (by positivity)

theorem z_root : aeval z (X ^ 4 - 2 * X ^ 2 - 1 : ℚ[X]) = 0 := by
  have : z ^ 4 - 2 * z ^ 2 - 1 = 0 := by
    linear_combination (z ^ 2 - 1 + √2) * z_sq + sq2
  simpa [map_ofNat] using this

/-- The elements of `ℚ(√2)`. -/
theorem mem_sqrt_two {x : ℝ} (h : x ∈ ℚ⟮√2⟯) : ∃ u v : ℚ, x = u + v * √2 := by
  have i : IsIntegral ℚ √2 := ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 (by decide), by simp⟩
  have : √2 ∈ ℚ⟮√2⟯ := mem_adjoin_simple_self ℚ _
  let b := (adjoin.powerBasis i)
  have dim : b.dim = 2 := by
    rw [adjoin.powerBasis_dim, minpoly_sqrt_two, natDegree_X_pow_sub_C]
  have e := b.basis.sum_repr ⟨x, h⟩
  have e' := congrArg (algebraMap ℚ⟮√2⟯ ℝ) e
  rw [← (finCongr dim).symm.sum_comp, Fin.sum_univ_two] at e'
  refine ⟨b.basis.repr ⟨x, h⟩ ((finCongr dim).symm 0), b.basis.repr ⟨x, h⟩ ((finCongr dim).symm 1),
    e'.symm.trans ?_⟩
  simp [b, Algebra.smul_def]

/-- `1 + √2` is not a square in `ℚ(√2)`: otherwise `1 - √2 < 0` would be a square. -/
theorem z_not_mem : z ∉ ℚ⟮√2⟯ := by
  intro h
  obtain ⟨u, v, huv⟩ := mem_sqrt_two h
  have h1 : ((u ^ 2 + 2 * v ^ 2 - 1 : ℚ) : ℝ) = ((1 - 2 * u * v : ℚ) : ℝ) * √2 := by
    have := z_sq
    rw [huv] at this
    push_cast
    linear_combination this - (v : ℝ) ^ 2 * sq2
  have h2 : (1 - 2 * u * v : ℚ) = 0 := by
    by_contra h0
    refine irrational_sqrt_two ⟨(u ^ 2 + 2 * v ^ 2 - 1) / (1 - 2 * u * v), ?_⟩
    rw [Rat.cast_div, h1, mul_div_cancel_left₀ _ (by exact_mod_cast h0)]
  rw [h2, Rat.cast_zero, zero_mul] at h1
  have h2' : (1 - 2 * u * v : ℝ) = 0 := by exact_mod_cast h2
  push_cast at h1
  have : (u - v * √2 : ℝ) ^ 2 = 1 - √2 := by
    linear_combination h1 + √2 * h2' + (v : ℝ) ^ 2 * sq2
  nlinarith [sq_nonneg (u - v * √2 : ℝ), sq2, Real.sqrt_nonneg 2]

/-- `X⁴ - 2X² - 1` is the minimal polynomial of `z`, as in the third step of
`x.fld.reach.two-quartics.solution`: `ℚ(z)` has degree `2` over `ℚ(√2)`. -/
theorem minpoly_z : minpoly ℚ z = X ^ 4 - 2 * X ^ 2 - 1 := by
  have mon : (X ^ 4 - 2 * X ^ 2 - 1 : ℚ[X]).Monic := by monicity!
  have deg : (X ^ 4 - 2 * X ^ 2 - 1 : ℚ[X]).natDegree = 4 := by compute_degree!
  have int : IsIntegral ℚ z := ⟨_, mon, z_root⟩
  have i2 : IsIntegral ℚ √2 := ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 (by decide), by simp⟩
  have m2 : √2 ∈ ℚ⟮√2⟯ := mem_adjoin_simple_self ℚ _
  have mz : z ∈ ℚ⟮z⟯ := mem_adjoin_simple_self ℚ _
  have top : finrank ℚ⟮√2⟯ ℚ⟮√2⟯⟮z⟯ = 2 :=
    Arche.Straightedge.quadratic (by rw [z_sq]; exact add_mem (one_mem _) m2) z_not_mem
  have bottom : finrank ℚ ℚ⟮√2⟯ = 2 := by
    rw [adjoin.finrank i2, minpoly_sqrt_two, natDegree_X_pow_sub_C]
  have eq : ℚ⟮√2⟯⟮z⟯.restrictScalars ℚ = ℚ⟮z⟯ := by
    rw [restrictScalars_adjoin_eq_sup, sup_eq_right, adjoin_simple_le_iff,
      show √2 = z ^ 2 - 1 by rw [z_sq]; ring]
    exact sub_mem (pow_mem mz 2) (one_mem _)
  have four : finrank ℚ ℚ⟮z⟯ = 4 := by
    rw [← eq]
    exact (finrank_mul_finrank ℚ ℚ⟮√2⟯ ℚ⟮√2⟯⟮z⟯).symm.trans (by rw [top, bottom])
  rw [adjoin.finrank int] at four
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) mon (minpoly.dvd ℚ z z_root)
    (by rw [deg, four])).symm

/-- The root `√(1 - √2)` is not real. -/
theorem z_not_totReal : ¬ TotReal z := by
  intro h
  have neg : 1 - √2 < 0 := by nlinarith [sq2, Real.sqrt_nonneg 2]
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (((1 - √2 : ℝ) : ℂ)) (n := 2) (by norm_num)
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast sq2
  have root : aeval w (minpoly ℚ z) = 0 := by
    have : w ^ 4 - 2 * w ^ 2 - 1 = 0 := by
      push_cast at hw
      linear_combination (w ^ 2 - 1 - (√2 : ℝ)) * hw + h2
    rw [minpoly_z]; simpa [map_ofNat] using this
  obtain ⟨t, rfl⟩ := h.2 w root
  have : t ^ 2 = 1 - √2 := by exact_mod_cast hw
  nlinarith [sq_nonneg t]

theorem z_not_mem_F : √(1 + √2) ∉ F := fun h => z_not_totReal (found h).1

theorem sqrt_two_mem : √2 ∈ F := by
  have one : (1 : ℝ) ∈ F := by simpa [F] using found_rational 1 0
  have := sqrt_mem_F one one
  rwa [show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num] at this

theorem second_mem : √(2 + √2) = √((1 + √2) ^ 2 + 1 ^ 2) / √2 ∧ √(2 + √2) ∈ F := by
  have e : √(2 + √2) = √((1 + √2) ^ 2 + 1 ^ 2) / √2 := by
    rw [show (1 + √2) ^ 2 + 1 ^ 2 = 2 * (2 + √2) by linear_combination sq2,
      Real.sqrt_mul (by norm_num), mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨e, ?_⟩
  obtain ⟨⟨K, hK⟩, -⟩ := calculate
  have mK {x : ℝ} : x ∈ F ↔ x ∈ K := by rw [← hK]; rfl
  have s := mK.1 sqrt_two_mem
  rw [e, mK]
  exact K.div_mem (mK.1 (sqrt_mem_F (mK.2 (K.add_mem K.one_mem s)) (mK.2 K.one_mem))) s

/-! ### Step 3 -/

theorem sq5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

/-- `cos 72° = (√5 - 1)/4`, by doubling the angle of `36°`. -/
theorem cos72 : Real.cos (2 * Real.pi / 5) = (√5 - 1) / 4 := by
  rw [mul_div_assoc, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination sq5 / 8

theorem two_squares : 10 + 2 * √5 = (1 + √5) ^ 2 + 2 ^ 2 := by linear_combination -sq5

theorem sin72 : Real.sin (2 * Real.pi / 5) = √(10 + 2 * √5) / 4 := by
  have pos : 0 ≤ Real.sin (2 * Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [cos72] at h
  rw [eq_div_iff (by norm_num), eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  linear_combination -16 * h + sq5

theorem pentagon : Found (Real.cos (2 * Real.pi / 5), Real.sin (2 * Real.pi / 5)) := by
  obtain ⟨⟨K, hK⟩, pt⟩ := calculate
  have mK {x : ℝ} : x ∈ F ↔ x ∈ K := by rw [← hK]; rfl
  have two : (2 : ℝ) ∈ F := mK.2 (ofNat_mem K 2)
  have m5 : √5 ∈ F := by
    have := sqrt_mem_F two (mK.2 K.one_mem)
    rwa [show (2 : ℝ) ^ 2 + 1 ^ 2 = 5 by norm_num] at this
  have m : √(10 + 2 * √5) ∈ F := by
    rw [two_squares]
    exact sqrt_mem_F (mK.2 (K.add_mem K.one_mem (mK.1 m5))) two
  rw [pt, cos72, sin72, mK, mK]
  exact ⟨K.div_mem (K.sub_mem (mK.1 m5) K.one_mem) (ofNat_mem K 4),
    K.div_mem (mK.1 m) (ofNat_mem K 4)⟩

/-- `x.fld.reach.stick-roots.solution`. (a) `F` is a field with `√(a² + b²)` for `a, b ∈ F`, and a
point can be found if and only if both coordinates lie in `F`. (b) `√(1 + √2)` is not in `F`, and
`√(2 + √2)` is. (c) The vertex of the regular pentagon at `72° = 2π/5` can be found, with its
coordinates and the sum of two squares of the answer. -/
theorem stick_roots :
    ((∃ K : Subfield ℝ, (K : Set ℝ) = F) ∧ (∀ a ∈ F, ∀ b ∈ F, √(a ^ 2 + b ^ 2) ∈ F) ∧
      ∀ x y : ℝ, Found (x, y) ↔ x ∈ F ∧ y ∈ F) ∧
    (√(1 + √2) ∉ F ∧ √(2 + √2) ∈ F) ∧
    (Found (Real.cos (2 * Real.pi / 5), Real.sin (2 * Real.pi / 5)) ∧
      Real.cos (2 * Real.pi / 5) = (√5 - 1) / 4 ∧
      Real.sin (2 * Real.pi / 5) = √(10 + 2 * √5) / 4 ∧
      10 + 2 * √5 = (1 + √5) ^ 2 + 2 ^ 2) :=
  ⟨⟨calculate.1, fun _ ha _ hb => sqrt_mem_F ha hb, calculate.2⟩, ⟨z_not_mem_F, second_mem.2⟩,
    pentagon, cos72, sin72, two_squares⟩

end Arche.Lessons.Next.N3Reach.StickRoots
