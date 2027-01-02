import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.geo.infinity.cross-ratio.the-car`, the problem "A lens is a
projective map".

The place `a` is the vector `![1, a]`, with the height first, and the point at infinity is `![0, 1]`.
`IsPt P w` says that `P = K w` with `w ≠ 0`, and `pmap T` is the projective map of a linear
bijection `T`. The page takes `f > 0`; here `f` is any number that is not `0`, in any field.
-/

namespace Arche.Developments.TheCar.Claim7

open scoped LinearAlgebra.Projectivization Matrix
open Arche.Lessons.First.G1Infinity.CrossRatio

section
variable {K : Type*} [Field K]

/-- The matrix of the lens with the focal length `f`. -/
def M (f : K) : Matrix (Fin 2) (Fin 2) K := !![-f, 1; 0, f]

/-- The matrix of the change of sign `b ↦ -b`. -/
def N : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, -1]

theorem M_mulVec (f x y : K) : M f *ᵥ ![x, y] = ![y - f * x, f * y] := by
  ext i
  fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem N_mulVec (x y : K) : (N : Matrix (Fin 2) (Fin 2) K) *ᵥ ![x, y] = ![x, -y] := by
  ext i
  fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- An invertible matrix as a linear bijection. -/
noncomputable def equiv (A : Matrix (Fin 2) (Fin 2) K) (h : A.det ≠ 0) :
    (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
  A.toLinearEquiv' (A.invertibleOfIsUnitDet h.isUnit)

theorem equiv_apply (A : Matrix (Fin 2) (Fin 2) K) (h : A.det ≠ 0) (v : Fin 2 → K) :
    equiv A h v = A *ᵥ v := rfl

theorem det_M {f : K} (hf : f ≠ 0) : (M f).det ≠ 0 := by
  simp [M, Matrix.det_fin_two, hf]

theorem det_N : (N : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
  simp [N, Matrix.det_fin_two]

/-- The projective map of the lens. -/
noncomputable def lens (f : K) (hf : f ≠ 0) : ℙ K (Fin 2 → K) → ℙ K (Fin 2 → K) :=
  pmap (equiv (M f) (det_M hf))

/-- The projective map of the change of sign. -/
noncomputable def sign : ℙ K (Fin 2 → K) → ℙ K (Fin 2 → K) := pmap (equiv N det_N)

/-- The place `a` as a point of the projective line. -/
def place (a : K) : ℙ K (Fin 2 → K) :=
  Projectivization.mk K ![1, a] fun h => one_ne_zero (congrFun h 0)

/-- The point at infinity. -/
def inf : ℙ K (Fin 2 → K) :=
  Projectivization.mk K ![0, 1] fun h => one_ne_zero (congrFun h 1)

theorem isPt_place (a : K) : IsPt (place a) ![1, a] := ⟨_, rfl⟩

theorem isPt_inf : IsPt (inf : ℙ K (Fin 2 → K)) ![0, 1] := ⟨_, rfl⟩

theorem isPt_lens {f : K} (hf : f ≠ 0) {P : ℙ K (Fin 2 → K)} {x y : K} (h : IsPt P ![x, y]) :
    IsPt (lens f hf P) ![y - f * x, f * y] := by
  have := h.pmap (equiv (M f) (det_M hf))
  rwa [equiv_apply, M_mulVec] at this

theorem isPt_sign {P : ℙ K (Fin 2 → K)} {x y : K} (h : IsPt P ![x, y]) :
    IsPt (sign P) ![x, -y] := by
  have := h.pmap (equiv N det_N)
  rwa [equiv_apply, N_mulVec] at this

theorem eq_place {P : ℙ K (Fin 2 → K)} {x y : K} (h : IsPt P ![x, y]) (hx : x ≠ 0) :
    P = place (y / x) := by
  refine h.eq ?_
  have := (isPt_place (y / x)).smul hx
  simpa [mul_div_cancel₀ _ hx] using this

theorem eq_inf {P : ℙ K (Fin 2 → K)} {y : K} (h : IsPt P ![0, y]) : P = inf := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact h.ne_zero (by ext i; fin_cases i <;> rfl)
  refine h.eq ?_
  simpa using isPt_inf.smul hy

/-- The equation of the lens, solved for `b`. -/
theorem lens_iff {f a : K} (hf : f ≠ 0) (ha : a ≠ 0) (haf : a ≠ f) (b : K) :
    (b ≠ 0 ∧ 1 / a + 1 / b = 1 / f) ↔ b = f * a / (a - f) := by
  have h : a - f ≠ 0 := sub_ne_zero.2 haf
  constructor
  · rintro ⟨hb, e⟩
    field_simp at e
    rw [eq_div_iff h]
    linear_combination -e
  · rintro rfl
    refine ⟨div_ne_zero (mul_ne_zero hf ha) h, ?_⟩
    field_simp
    ring

end

/-- The claim `m7`. -/
theorem certificate {K : Type*} [Field K] :
    (∀ f : K, ∀ hf : f ≠ 0,
      -- the equation solved for `b`; for `a = f` there is no `b`
      (∀ a b : K, a ≠ 0 → a ≠ f → ((b ≠ 0 ∧ 1 / a + 1 / b = 1 / f) ↔ b = f * a / (a - f))) ∧
      (∀ b : K, b ≠ 0 → 1 / f + 1 / b ≠ 1 / f) ∧
      -- the matrix on the vectors
      M f = !![-f, 1; 0, f] ∧ (M f).det ≠ 0 ∧
      (∀ a : K, M f *ᵥ ![1, a] = ![a - f, f * a]) ∧
      M f *ᵥ ![0, 1] = ![1, f] ∧ M f *ᵥ ![1, f] = ![0, f ^ 2] ∧
      M f *ᵥ ![1, 0] = (-f) • ![1, 0] ∧
      -- the projective map: it is the lens, infinity goes to `f`, `f` goes to infinity, and the place
      -- `0` of the lens is kept
      (∀ a : K, a ≠ f → lens f hf (place a) = place (f * a / (a - f))) ∧
      (∀ a b : K, a ≠ 0 → b ≠ 0 → 1 / a + 1 / b = 1 / f → lens f hf (place a) = place b) ∧
      lens f hf inf = place f ∧ lens f hf (place f) = inf ∧ lens f hf (place 0) = place 0 ∧
      -- with `u = 1/a` and `w = 1/b` the lens is `w = 1/f - u`
      (∀ a b u w : K, u = 1 / a → w = 1 / b → (1 / a + 1 / b = 1 / f ↔ w = 1 / f - u))) ∧
    -- two lenses, one directly behind the other
    (∀ f g : K, ∀ hf : f ≠ 0, ∀ hg : g ≠ 0,
      -- the change of sign sends the place `b` to `-b`
      (∀ b : K, N *ᵥ ![1, b] = ![1, -b]) ∧ (∀ b : K, sign (place b) = place (-b)) ∧
      (N : Matrix (Fin 2) (Fin 2) K) = Matrix.diagonal ![1, -1] ∧
      M g * N * M f = !![f * g, -(f + g); 0, -(f * g)] ∧
      (f + g ≠ 0 → ∀ k : K, k = f * g / (f + g) →
        M g * N * M f = (-(f + g)) • M k ∧ 1 / k = 1 / f + 1 / g ∧
        ∃ hk : k ≠ 0, ∀ P, lens g hg (sign (lens f hf P)) = lens k hk P) ∧
      -- if `f + g = 0`, the matrix is a multiple of the change of sign: the two lenses together send
      -- every point to its partner under `a ↦ -a`, the place `a` to `-a` and infinity to infinity
      (f + g = 0 →
        M g * N * M f = (f * g) • N ∧
        (∀ a : K, (M g * N * M f) *ᵥ ![1, a] = (f * g) • ![1, -a]) ∧
        (∀ P, lens g hg (sign (lens f hf P)) = sign P) ∧
        (∀ a : K, lens g hg (sign (lens f hf (place a))) = place (-a)) ∧
        lens g hg (sign (lens f hf inf)) = inf ∧
        -- the same with the two equations: the image `c` of the image is at `-a`
        ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → 1 / a + 1 / b = 1 / f → 1 / (-b) + 1 / c = 1 / g →
          c = -a) ∧
      -- the same with the equations
      (∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → 1 / a + 1 / b = 1 / f → 1 / (-b) + 1 / c = 1 / g →
        1 / a + 1 / c = 1 / f + 1 / g) ∧
      -- and with `u = 1/a`: the second lens gets `-w` for the `w` of the first
      ∀ u : K, 1 / g - -(1 / f - u) = 1 / f + 1 / g - u) := by
  refine ⟨fun f hf => ⟨fun a b ha haf => lens_iff hf ha haf b, fun b hb h => ?_, rfl, det_M hf,
    fun a => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun f g hf hg => ?_⟩
  · exact one_div_ne_zero hb (by linear_combination h)
  · rw [M_mulVec, mul_one]
  · rw [M_mulVec, mul_zero, sub_zero, mul_one]
  · rw [M_mulVec, mul_one, sub_self, sq]
  · rw [M_mulVec]; ext i; fin_cases i <;> simp
  · intro a haf
    have := isPt_lens hf (isPt_place a)
    rw [mul_one] at this
    exact eq_place this (sub_ne_zero.2 haf)
  · intro a b ha hb e
    have haf : a ≠ f := by
      rintro rfl
      exact one_div_ne_zero hb (by linear_combination e)
    have := isPt_lens hf (isPt_place a)
    rw [mul_one] at this
    rw [eq_place this (sub_ne_zero.2 haf), ← (lens_iff hf ha haf b).1 ⟨hb, e⟩]
  · have := isPt_lens hf (isPt_inf (K := K))
    rw [mul_zero, sub_zero, mul_one] at this
    simpa using eq_place this one_ne_zero
  · have := isPt_lens hf (isPt_place f)
    rw [mul_one, sub_self] at this
    exact eq_inf this
  · have := isPt_lens hf (isPt_place (0 : K))
    rw [mul_one, mul_zero, zero_sub] at this
    simpa using eq_place this (neg_ne_zero.2 hf)
  · rintro a b u w rfl rfl
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have hprod : M g * N * M f = !![f * g, -(f + g); 0, -(f * g)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨fun b => N_mulVec 1 b, fun b => (isPt_sign (isPt_place b)).eq (isPt_place (-b)), ?_, hprod,
    ?_, fun hfg => ?_, ?_, fun u => by ring⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [N]
  · rintro hfg k rfl
    have hk : f * g / (f + g) ≠ 0 := div_ne_zero (mul_ne_zero hf hg) hfg
    refine ⟨?_, by field_simp; ring, hk, fun P => ?_⟩
    · rw [hprod]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M] <;> field_simp <;> ring
    · obtain ⟨v, hv⟩ := IsPt.exists P
      obtain ⟨x, y, rfl⟩ : ∃ x y, v = ![x, y] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
      refine (isPt_lens hg (isPt_sign (isPt_lens hf hv))).eq ?_
      convert (isPt_lens hk hv).smul (neg_ne_zero.2 hfg) using 1
      ext i
      fin_cases i <;> simp <;> field_simp <;> ring
  · have hm : M g * N * M f = (f * g) • N := by
      rw [hprod, hfg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N]
    have all : ∀ P, lens g hg (sign (lens f hf P)) = sign P := by
      intro P
      obtain ⟨v, hv⟩ := IsPt.exists P
      obtain ⟨x, y, rfl⟩ : ∃ x y, v = ![x, y] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
      refine (isPt_lens hg (isPt_sign (isPt_lens hf hv))).eq ?_
      convert (isPt_sign hv).smul (mul_ne_zero hf hg) using 1
      ext i
      fin_cases i <;> simp <;> first | ring1 | linear_combination (-y) * hfg
    refine ⟨hm, fun a => ?_, all, fun a => ?_, ?_, fun a b c ha _ hc e e' => ?_⟩
    · rw [hm, Matrix.smul_mulVec, N_mulVec]
    · rw [all]
      exact (isPt_sign (isPt_place a)).eq (isPt_place (-a))
    · rw [all]
      exact eq_inf (isPt_sign isPt_inf)
    · obtain rfl : g = -f := by linear_combination hfg
      rw [one_div_neg_eq_neg_one_div, one_div_neg_eq_neg_one_div] at e'
      have h : 1 / a + 1 / c = 0 := by linear_combination e + e'
      field_simp at h
      linear_combination h
  · intro a b c _ _ _ e e'
    rw [one_div_neg_eq_neg_one_div] at e'
    linear_combination e + e'

end Arche.Developments.TheCar.Claim7
