import Arche.Lessons.Invariants.KleinSphere
namespace Arche.Lessons.Invariants.KleinVertices
noncomputable section
open Matrix Arche.Lessons.Invariants.KleinGroup Arche.Lessons.Invariants.KleinSphere
open scoped ComplexConjugate

/-! ### The vertices -/

/-- The twelve points `∞`, `0` and the zeros of `z ^ 10 + 11 z ^ 5 - 1` on the sphere. -/
def vertices : Set (Fin 3 → ℝ) :=
  sphere '' ({![1, 0], ![0, 1]} ∪ {v | ∃ z : ℂ, z ^ 10 + 11 * z ^ 5 - 1 = 0 ∧ v = ![z, 1]})

lemma root_iff (z : ℂ) : z ^ 10 + 11 * z ^ 5 - 1 = 0 ↔
    ∃ k < 5, z = ε ^ k * (ε ^ 2 + ε ^ 3) ∨ z = ε ^ k * (ε + ε ^ 4) := by
  have sum := ring_sum
  have pr := ring_prod
  have fac : z ^ 10 + 11 * z ^ 5 - 1 =
      (z ^ 5 - (ε ^ 2 + ε ^ 3) ^ 5) * (z ^ 5 - (ε + ε ^ 4) ^ 5) := by
    linear_combination z ^ 5 * sum - pr
  have key {w : ℂ} (hw : w ≠ 0) (h : z ^ 5 = w ^ 5) : ∃ k < 5, z = ε ^ k * w := by
    obtain ⟨k, hk, e⟩ := prim.eq_pow_of_pow_eq_one (ξ := z / w) (by
      rw [div_pow, h, div_self (pow_ne_zero _ hw)])
    exact ⟨k, hk, by rw [e, div_mul_cancel₀ _ hw]⟩
  rw [fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · obtain ⟨k, hk, e⟩ := key v_ne h; exact ⟨k, hk, Or.inl e⟩
    · obtain ⟨k, hk, e⟩ := key w_ne h; exact ⟨k, hk, Or.inr e⟩
  · rintro ⟨k, -, rfl | rfl⟩
    · left; rw [ring_pow]
    · right; rw [ring_pow]

lemma vertices_eq : vertices = Set.range fun i => sphere (KleinGroup.vec i) := by
  have : ({![1, 0], ![0, 1]} ∪ {v | ∃ z : ℂ, z ^ 10 + 11 * z ^ 5 - 1 = 0 ∧ v = ![z, 1]} :
      Set (Fin 2 → ℂ)) = Set.range KleinGroup.vec := by
    ext v
    constructor
    · rintro ((rfl | rfl) | ⟨z, hz, rfl⟩)
      · exact ⟨0, by simp [KleinGroup.vec]⟩
      · exact ⟨1, by simp [KleinGroup.vec]⟩
      · obtain ⟨k, hk, rfl | rfl⟩ := (root_iff z).mp hz
        · refine ⟨⟨2 + k, by omega⟩, ?_⟩
          simp [KleinGroup.vec, show 2 + k ≠ 1 by omega, show 2 + k < 7 by omega]
        · refine ⟨⟨7 + k, by omega⟩, ?_⟩
          simp [KleinGroup.vec, show 7 + k ≠ 1 by omega]
    · rintro ⟨i, rfl⟩
      rcases vec_cases i with ⟨-, e⟩ | ⟨-, e⟩ | ⟨k, hk, -, e⟩ | ⟨k, hk, -, e⟩
      · rw [e]; simp
      · rw [e]; simp
      · exact Or.inr ⟨_, (root_iff _).mpr ⟨k, hk, Or.inl rfl⟩, e⟩
      · exact Or.inr ⟨_, (root_iff _).mpr ⟨k, hk, Or.inr rfl⟩, e⟩
  rw [vertices, this, ← Set.range_comp]
  rfl

/-! ### The coordinates of the vertices -/

/-- The golden ratio. -/
def τ : ℝ := (1 + √5) / 2

lemma tau_sq : τ ^ 2 = τ + 1 := Real.goldenRatio_sq
lemma tau_pos : 0 < τ := Real.goldenRatio_pos
lemma tau_lt : τ < 2 := Real.goldenRatio_lt_two

/-- `s = √(τ + 2) = 2 sin 72°`. -/
def side : ℝ := Real.sqrt (τ + 2)

lemma side_sq : side ^ 2 = τ + 2 := Real.sq_sqrt (by have := tau_pos; linarith)
lemma side_pos : 0 < side := Real.sqrt_pos.mpr (by have := tau_pos; linarith)

lemma eps_re : ε.re = (τ - 1) / 2 := by
  have h : ε = Complex.exp ((2 * (Real.pi / 5) : ℝ) * Complex.I) := by
    unfold ε; congr 1; push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Real.cos_pi_div_five]
  have : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [τ]
  linear_combination (1 / 8 : ℝ) * this

lemma eps_im : ε.im = side / 2 := by
  have h : ε = Complex.exp ((2 * (Real.pi / 5) : ℝ) * Complex.I) := by
    unfold ε; congr 1; push_cast; ring
  have pos : 0 < ε.im := by
    rw [h, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have n : ε.re ^ 2 + ε.im ^ 2 = 1 := by
    rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; exact Real.cos_sq_add_sin_sq _
  rw [eps_re] at n
  have := side_sq
  have e : ε.im ^ 2 = (side / 2) ^ 2 := by
    linear_combination n - this / 4 - tau_sq / 4
  exact (sq_eq_sq₀ pos.le (by have := side_pos; positivity)).mp e

/-- The powers of `ε`. -/
lemma pow_coords : (ε ^ 2 = ⟨-τ / 2, side * (τ - 1) / 2⟩) ∧ (ε ^ 3 = ⟨-τ / 2, -(side * (τ - 1) / 2)⟩) ∧
    (ε ^ 4 = ⟨(τ - 1) / 2, -(side / 2)⟩) := by
  have e1 : ε = ⟨(τ - 1) / 2, side / 2⟩ := Complex.ext eps_re eps_im
  have g := tau_sq
  have q := side_sq
  have e2 : ε ^ 2 = ⟨-τ / 2, side * (τ - 1) / 2⟩ := by
    rw [sq, e1]
    apply Complex.ext
    · simp only [Complex.mul_re]; linear_combination g / 4 - q / 4
    · simp only [Complex.mul_im]; ring
  have e3 : ε ^ 3 = conj (ε ^ 2) := by
    rw [map_pow, conj_eps]; linear_combination -ε ^ 3 * eps_pow
  have e4 : ε ^ 4 = conj ε := conj_eps.symm
  refine ⟨e2, ?_, ?_⟩
  · rw [e3, e2]; rfl
  · rw [e4]; exact Complex.ext eps_re (congrArg Neg.neg eps_im)

lemma v_real : ε ^ 2 + ε ^ 3 = ((-τ : ℝ) : ℂ) := by
  obtain ⟨e2, e3, -⟩ := pow_coords
  rw [e2, e3]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re]; ring
  · simp only [Complex.add_im, Complex.ofReal_im]; ring

lemma w_real : ε + ε ^ 4 = ((τ - 1 : ℝ) : ℂ) := by
  obtain ⟨-, -, e4⟩ := pow_coords
  apply Complex.ext
  · rw [Complex.add_re, e4, eps_re, Complex.ofReal_re]; ring
  · rw [Complex.add_im, e4, eps_im, Complex.ofReal_im]; ring

/-- The point of the sphere for `z = u r` with a real number `r` and `|u| = 1`. -/
lemma sphere_ring (u : ℂ) (r : ℝ) (hu : u.re ^ 2 + u.im ^ 2 = 1) :
    sphere ![u * r, 1] = (r ^ 2 + 1)⁻¹ • ![2 * r * u.re, 2 * r * u.im, r ^ 2 - 1] := by
  have n : Complex.normSq (u * r) = r ^ 2 := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination r ^ 2 * hu
  unfold sphere
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, n, map_one, mul_one, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  congr 1
  ext i; fin_cases i <;> simp <;> ring

lemma unit_pow (k : ℕ) : (ε ^ k).re ^ 2 + (ε ^ k).im ^ 2 = 1 := by
  have h : Complex.normSq (ε ^ k) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, prim.norm'_eq_one (by norm_num)]; simp
  rw [← h, Complex.normSq_apply]; ring

lemma sphere_inf : sphere ![1, 0] = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [sphere]

lemma sphere_zero : sphere ![0, 1] = ![0, 0, -1] := by
  ext i; fin_cases i <;> simp [sphere]

lemma sphere_v (k : ℕ) : sphere ![ε ^ k * (ε ^ 2 + ε ^ 3), 1] =
    (τ + 2)⁻¹ • ![-2 * τ * (ε ^ k).re, -2 * τ * (ε ^ k).im, τ] := by
  rw [v_real, sphere_ring _ _ (unit_pow k), neg_sq, tau_sq]
  congr 1
  · ring
  · ext i; fin_cases i <;> simp

lemma sphere_w (k : ℕ) : sphere ![ε ^ k * (ε + ε ^ 4), 1] =
    (τ + 2)⁻¹ • ![2 * τ * (ε ^ k).re, 2 * τ * (ε ^ k).im, -τ] := by
  have g := tau_sq
  have h2 : τ + 2 ≠ 0 := by have := tau_pos; positivity
  have e : ((τ - 1) ^ 2 + 1)⁻¹ = (τ + 2)⁻¹ * (τ + 1) := by
    have : (τ - 1) ^ 2 + 1 = 3 - τ := by linear_combination g
    have h3 : 3 - τ ≠ 0 := by have := tau_lt; intro h; linarith
    rw [this]; field_simp; linear_combination g
  rw [w_real, sphere_ring _ _ (unit_pow k), e, mul_smul]
  congr 1
  ext i; fin_cases i <;> simp
  · linear_combination 2 * (ε ^ k).re * g
  · linear_combination 2 * (ε ^ k).im * g
  · linear_combination τ * g

/-! ### The vertices form a regular icosahedron -/

/-- The twelve vertices `(0, ±1, ±τ)`, `(±1, ±τ, 0)`, `(±τ, 0, ±1)` of the standard icosahedron. -/
def standard : Set (Fin 3 → ℝ) :=
  {x | ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    (x = ![0, s, t * τ] ∨ x = ![s, t * τ, 0] ∨ x = ![s * τ, 0, t])}

/-- A rotation that brings the vertex `(0, 1, τ)` to the north pole. -/
def turn : Matrix (Fin 3) (Fin 3) ℝ := !![0, τ / side, -1 / side; -1, 0, 0; 0, 1 / side, τ / side]

lemma turn_mem : turn ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h := side_pos.ne'
  have g := tau_sq
  have q := side_sq
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;>
      first
      | ring1
      | linear_combination g - q
  · rw [turn, Matrix.det_fin_three]
    simp
    field_simp
    linear_combination g - q

def order : Fin 12 → Fin 3 → ℝ :=
  ![![0, 1, 1 * τ], ![0, -1, -1 * τ], ![0, -1, 1 * τ], ![1 * τ, 0, 1], ![1, 1 * τ, 0], ![-1, 1 * τ, 0],
    ![-1 * τ, 0, 1], ![0, 1, -1 * τ], ![-1 * τ, 0, -1], ![-1, -1 * τ, 0], ![1, -1 * τ, 0], ![1 * τ, 0, -1]]

lemma standard_eq : standard = Set.range order := by
  ext x
  constructor
  · rintro ⟨s, t, rfl | rfl, rfl | rfl, rfl | rfl | rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨8, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, 1, by simp, by simp, by simp [order]⟩
    · exact ⟨-1, -1, by simp, by simp, by simp [order]⟩
    · exact ⟨-1, 1, by simp, by simp, by simp [order]⟩
    · exact ⟨1, 1, by simp, by simp, by simp [order]⟩
    · exact ⟨1, 1, by simp, by simp, by simp [order]⟩
    · exact ⟨-1, 1, by simp, by simp, by simp [order]⟩
    · exact ⟨-1, 1, by simp, by simp, by simp [order]⟩
    · exact ⟨1, -1, by simp, by simp, by simp [order]⟩
    · exact ⟨-1, -1, by simp, by simp, by simp [order]⟩
    · exact ⟨-1, -1, by simp, by simp, by simp [order]⟩
    · exact ⟨1, -1, by simp, by simp, by simp [order]⟩
    · exact ⟨1, -1, by simp, by simp, by simp [order]⟩

lemma turn_apply (x : Fin 3 → ℝ) : side⁻¹ • turn.mulVec x =
    (τ + 2)⁻¹ • ![τ * x 1 - x 2, -side * x 0, x 1 + τ * x 2] := by
  have h := side_pos.ne'
  rw [← side_sq]
  ext j
  fin_cases j <;> simp [turn, dotProduct, Fin.sum_univ_three] <;> field_simp
  ring

lemma turn_order (i : Fin 12) : side⁻¹ • turn.mulVec (order i) = sphere (KleinGroup.vec i) := by
  have g := tau_sq
  have h2 : τ + 2 ≠ 0 := by have := tau_pos; positivity
  obtain ⟨e2, e3, e4⟩ := pow_coords
  have unit (z : ℝ) : ![0, 0, z] = (τ + 2)⁻¹ • ![0, 0, (τ + 2) * z] := by
    ext j; fin_cases j <;> simp [h2]
  rw [turn_apply]
  have re0 : (ε ^ 0).re = 1 := by simp
  have im0 : (ε ^ 0).im = 0 := by simp
  have re1 : (ε ^ 1).re = (τ - 1) / 2 := by rw [pow_one, eps_re]
  have im1 : (ε ^ 1).im = side / 2 := by rw [pow_one, eps_im]
  have cv (k : ℕ) (x : Fin 3 → ℝ) (h0 : τ * x 1 - x 2 = -2 * τ * (ε ^ k).re)
      (h1 : -side * x 0 = -2 * τ * (ε ^ k).im) (h2 : x 1 + τ * x 2 = τ) :
      (τ + 2)⁻¹ • ![τ * x 1 - x 2, -side * x 0, x 1 + τ * x 2] =
        sphere ![ε ^ k * (ε ^ 2 + ε ^ 3), 1] := by rw [sphere_v, h0, h1, h2]
  have cw (k : ℕ) (x : Fin 3 → ℝ) (h0 : τ * x 1 - x 2 = 2 * τ * (ε ^ k).re)
      (h1 : -side * x 0 = 2 * τ * (ε ^ k).im) (h2 : x 1 + τ * x 2 = -τ) :
      (τ + 2)⁻¹ • ![τ * x 1 - x 2, -side * x 0, x 1 + τ * x 2] =
        sphere ![ε ^ k * (ε + ε ^ 4), 1] := by rw [sphere_w, h0, h1, h2]
  fin_cases i
  · change _ = sphere ![1, 0]
    rw [sphere_inf, unit]
    congr 1
    ext j; fin_cases j <;> simp [order]
    linear_combination g
  · change _ = sphere ![0, 1]
    rw [sphere_zero, unit]
    congr 1
    ext j; fin_cases j <;> simp [order]
    linear_combination -g
  · exact cv 0 _ (by rw [re0]; simp [order]; ring) (by rw [im0]; simp [order])
      (by simp [order]; linear_combination g)
  · exact cv 1 _ (by rw [re1]; simp [order]; first | linear_combination g | linear_combination -(g))
      (by rw [im1]; simp [order]; ring) (by simp [order])
  · exact cv 2 _ (by rw [e2]; simp [order]; ring)
      (by rw [e2]; simp [order]; first | linear_combination side * g | linear_combination -(side * g)) (by simp [order])
  · exact cv 3 _ (by rw [e3]; simp [order]; ring)
      (by rw [e3]; simp [order]; first | linear_combination side * g | linear_combination -(side * g)) (by simp [order])
  · exact cv 4 _ (by rw [e4]; simp [order]; first | linear_combination g | linear_combination -(g))
      (by rw [e4]; simp [order]; ring) (by simp [order])
  · exact cw 0 _ (by rw [re0]; simp [order]; ring) (by rw [im0]; simp [order])
      (by simp [order]; first | linear_combination g | linear_combination -(g))
  · exact cw 1 _ (by rw [re1]; simp [order]; first | linear_combination g | linear_combination -(g))
      (by rw [im1]; simp [order]; ring) (by simp [order])
  · exact cw 2 _ (by rw [e2]; simp [order]; ring)
      (by rw [e2]; simp [order]; first | linear_combination side * g | linear_combination -(side * g)) (by simp [order])
  · exact cw 3 _ (by rw [e3]; simp [order]; ring)
      (by rw [e3]; simp [order]; first | linear_combination side * g | linear_combination -(side * g)) (by simp [order])
  · exact cw 4 _ (by rw [e4]; simp [order]; first | linear_combination g | linear_combination -(g))
      (by rw [e4]; simp [order]; ring) (by simp [order])

/-- Up to a rotation and a scaling the twelve points are the vertices of the standard icosahedron. -/
lemma icosahedron : ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ c : ℝ, 0 < c ∧
    vertices = (fun x => c • Q.mulVec x) '' standard := by
  refine ⟨turn, turn_mem, side⁻¹, inv_pos.mpr side_pos, ?_⟩
  rw [vertices_eq, standard_eq, ← Set.range_comp]
  congr 1
  ext i : 1
  exact (turn_order i).symm

end
end Arche.Lessons.Invariants.KleinVertices
