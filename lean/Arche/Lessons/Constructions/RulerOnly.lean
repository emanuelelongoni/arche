import Arche.Lessons.Constructions.Invariant
import Arche.Lessons.Straightedge
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Module.Cardinality

/-! The midpoint and the centre cannot be found with a ruler, `geo.constructions.ruler-only`.
A point `p` has homogeneous coordinates `(ev r p, ev s p, ev t p)`, where `r`, `s`, `t` are the rows
of an invertible matrix. `Adm K r s t` is the set of the points whose homogeneous coordinates are,
up to a common factor, in the field `K`. -/

noncomputable section
namespace Arche.Lessons.Constructions.RulerOnly
open Ruler Invariant

abbrev Tri := ℝ × ℝ × ℝ

def ev (r : Tri) (p : Pt) : ℝ := r.1 * p.1 + r.2.1 * p.2 + r.2.2

def det (r s t : Tri) : ℝ := r.1 * (s.2.1 * t.2.2 - s.2.2 * t.2.1)
  - r.2.1 * (s.1 * t.2.2 - s.2.2 * t.1) + r.2.2 * (s.1 * t.2.1 - s.2.1 * t.1)

def Adm (K : Subfield ℝ) (r s t : Tri) : Set Pt :=
  {p | ∃ l : ℝ, l ≠ 0 ∧ l * ev r p ∈ K ∧ l * ev s p ∈ K ∧ l * ev t p ∈ K}

/-- The coefficients of a line are a cross product. -/
def wedge (u v : Tri) : Tri :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

theorem wedge_mem {K : Subfield ℝ} {u v : Tri} (hu : u.1 ∈ K ∧ u.2.1 ∈ K ∧ u.2.2 ∈ K)
    (hv : v.1 ∈ K ∧ v.2.1 ∈ K ∧ v.2.2 ∈ K) :
    (wedge u v).1 ∈ K ∧ (wedge u v).2.1 ∈ K ∧ (wedge u v).2.2 ∈ K :=
  ⟨K.sub_mem (K.mul_mem hu.2.1 hv.2.2) (K.mul_mem hu.2.2 hv.2.1),
    K.sub_mem (K.mul_mem hu.2.2 hv.1) (K.mul_mem hu.1 hv.2.2),
    K.sub_mem (K.mul_mem hu.1 hv.2.1) (K.mul_mem hu.2.1 hv.1)⟩

theorem det_ev (r s t : Tri) (a b x : Pt) :
    det (ev r a, ev s a, ev t a) (ev r b, ev s b, ev t b) (ev r x, ev s x, ev t x) =
      det r s t * ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) := by
  simp only [det, ev]; ring

/-- The common solution of two equations with coefficients in `K` is in `K`, up to a factor. So
`Adm K r s t` contains the intersections of its lines. -/
theorem adm_lines {K : Subfield ℝ} {r s t : Tri} (hd : det r s t ≠ 0) :
    ∀ a ∈ Adm K r s t, ∀ b ∈ Adm K r s t, ∀ c ∈ Adm K r s t, ∀ d ∈ Adm K r s t,
      a ≠ b → c ≠ d → Line a b ≠ Line c d →
      ∀ q, q ∈ Line a b → q ∈ Line c d → q ∈ Adm K r s t := by
  rintro a ⟨i, hi, a1, a2, a3⟩ b ⟨j, hj, b1, b2, b3⟩ c ⟨k, hk, c1, c2, c3⟩ d ⟨l, hl, d1, d2, d3⟩
    ab cd ne q h1 h2
  have m0 : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0 :=
    fun h => ne (line_eq ab cd h1 h2 (sub_eq_zero.mp h))
  obtain ⟨τ, rfl⟩ := param cd h2
  have mem := wedge_mem
    (wedge_mem (u := (i * ev r a, i * ev s a, i * ev t a))
      (v := (j * ev r b, j * ev s b, j * ev t b)) ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩)
    (wedge_mem (u := (k * ev r c, k * ev s c, k * ev t c))
      (v := (l * ev r d, l * ev s d, l * ev t d)) ⟨c1, c2, c3⟩ ⟨d1, d2, d3⟩)
  have hc := det_ev r s t a b c
  have hd' := det_ev r s t a b d
  have hq : (1 - τ) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) +
      τ * ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) = 0 := by
    simp only [Line, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h1
    linear_combination h1
  have hm : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) =
      ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) -
      ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
  have hev : ∀ u : Tri, ev u (c + τ • (d - c)) = (1 - τ) * ev u c + τ * ev u d := by
    intro u; simp only [ev, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
  refine ⟨i * j * k * l * (det r s t *
    ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1))), by positivity, ?_⟩
  rw [hm, hev, hev, hev]
  generalize (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = lc at *
  generalize (b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1) = ld at *
  generalize det r s t = δ at *
  simp only [det] at hc hd'
  refine ⟨?_, ?_, ?_⟩
  · convert mem.1 using 1
    simp only [wedge]
    linear_combination i * j * k * l * (ev r d - ev r c) * δ * hq
      + i * j * k * l * (ev r d * hc - ev r c * hd')
  · convert mem.2.1 using 1
    simp only [wedge]
    linear_combination i * j * k * l * (ev s d - ev s c) * δ * hq
      + i * j * k * l * (ev s d * hc - ev s c * hd')
  · convert mem.2.2 using 1
    simp only [wedge]
    linear_combination i * j * k * l * (ev t d - ev t c) * δ * hq
      + i * j * k * l * (ev t d * hc - ev t c * hd')

/-- Approximate the coordinates of a point by elements of `K`. -/
theorem dense_of_coordinates {K : Subfield ℝ} (hK : Dense (K : Set ℝ)) {M : Set Pt}
    {F : Tri → Pt} {D : Tri → ℝ} (hD : Continuous D) (hF : ∀ v, D v ≠ 0 → ContinuousAt F v)
    (onto : ∀ p, ∃ v, D v ≠ 0 ∧ F v = p)
    (img : ∀ v : Tri, D v ≠ 0 → v.1 ∈ K → v.2.1 ∈ K → v.2.2 ∈ K → F v ∈ M) : Dense M := by
  intro p
  obtain ⟨v, hv, rfl⟩ := onto p
  have o : IsOpen {v | D v ≠ 0} := isOpen_ne_fun hD continuous_const
  have h := (hK.prod (hK.prod hK)).open_subset_closure_inter o hv
  refine closure_mono ?_ (mem_closure_image (hF v hv) h)
  rintro _ ⟨u, ⟨hu, h1, h2, h3⟩, rfl⟩
  exact img u hu h1 h2 h3

theorem quot {f g : Tri → ℝ} {v : Tri} (hf : Continuous f) (hg : Continuous g) (h : g v ≠ 0) :
    ContinuousAt (fun v => f v / g v) v := hf.continuousAt.div hg.continuousAt h

/-! ### Step 1: the midpoint -/

def rat : Subfield ℝ := (algebraMap ℚ ℝ).fieldRange

theorem rat_dense : Dense (rat : Set ℝ) := by
  have h : (rat : Set ℝ) = Set.range ((↑) : ℚ → ℝ) := by ext; rfl
  rw [h]
  exact Rat.denseRange_cast

/-- Part (a). The homogeneous coordinates belong to `A`, `√2 B` and `C`, where `C` is the point for
which `AC` is perpendicular to `AB` and as long. -/
theorem midpoint_not {A B : Pt} (h : A ≠ B) : ¬ Con ∅ {A, B} (midpoint ℝ A B) := by
  obtain ⟨a, b⟩ := A
  obtain ⟨d, e, rfl⟩ : ∃ d e, B = (a + d, b + e) :=
    ⟨B.1 - a, B.2 - b, Prod.ext (by simp) (by simp)⟩
  have hσ : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have irr := irrational_sqrt_two
  have σ0 : √2 ≠ (0 : ℝ) := by positivity
  generalize √2 = σ at *
  have n0 : d ^ 2 + e ^ 2 ≠ 0 := by
    intro k
    have hd : d = 0 := by nlinarith [sq_nonneg d, sq_nonneg e]
    have he : e = 0 := by nlinarith [sq_nonneg d, sq_nonneg e]
    exact h (by simp [hd, he])
  let r : Tri := (e - d, -d - e, d ^ 2 + e ^ 2 + (d * a + e * b) + (d * b - e * a))
  let s : Tri := (σ / 2 * d, σ / 2 * e, -(σ / 2) * (d * a + e * b))
  let t : Tri := (-e, d, -(d * b - e * a))
  have hdet : det r s t ≠ 0 := by
    have : det r s t = σ / 2 * (d ^ 2 + e ^ 2) ^ 2 := by simp only [det, r, s, t]; ring
    rw [this]; positivity
  have dense : Dense (Adm rat r s t) := by
    refine dense_of_coordinates rat_dense (D := fun v => v.1 + σ * v.2.1 + v.2.2)
      (F := fun v => ((v.1 * a + σ * v.2.1 * (a + d) + v.2.2 * (a - e)) / (v.1 + σ * v.2.1 + v.2.2),
        (v.1 * b + σ * v.2.1 * (b + e) + v.2.2 * (b + d)) / (v.1 + σ * v.2.1 + v.2.2)))
      (by fun_prop) ?_ ?_ ?_
    · intro v hv
      refine ContinuousAt.prodMk (quot ?_ ?_ hv) (quot ?_ ?_ hv) <;> fun_prop
    · rintro ⟨x, y⟩
      have k : ev r (x, y) + σ * ev s (x, y) + ev t (x, y) = d ^ 2 + e ^ 2 := by
        simp only [ev, r, s, t]
        linear_combination (d * (x - a) + e * (y - b)) / 2 * hσ
      refine ⟨(ev r (x, y), ev s (x, y), ev t (x, y)), by simpa only [k], ?_⟩
      simp only [k]
      refine Prod.ext ?_ ?_ <;> simp only [div_eq_iff n0, ev, r, s, t]
      · linear_combination (d * (x - a) + e * (y - b)) / 2 * (a + d) * hσ
      · linear_combination (d * (x - a) + e * (y - b)) / 2 * (b + e) * hσ
    · rintro ⟨x, y, z⟩ hv hx hy hz
      dsimp only at hv hx hy hz ⊢
      refine ⟨(x + σ * y + z) / (d ^ 2 + e ^ 2), div_ne_zero hv n0, ?_, ?_, ?_⟩
      · convert hx using 1; simp only [ev, r]; field_simp; ring
      · convert hy using 1; simp only [ev, s]; field_simp
        linear_combination (d ^ 2 + e ^ 2) * y * hσ
      · convert hz using 1; simp only [ev, t]; field_simp; ring
  intro con
  have hS : ({(a, b), (a + d, b + e)} : Set Pt) ⊆ Adm rat r s t := by
    rintro p (rfl | rfl)
    · refine ⟨(d ^ 2 + e ^ 2)⁻¹, inv_ne_zero n0, ?_, ?_, ?_⟩
      · convert rat.one_mem using 1; simp only [ev, r]; field_simp; ring
      · convert rat.zero_mem using 1; simp only [ev, s]; ring
      · convert rat.zero_mem using 1; simp only [ev, t]; ring
    · refine ⟨σ * (d ^ 2 + e ^ 2)⁻¹, mul_ne_zero σ0 (inv_ne_zero n0), ?_, ?_, ?_⟩
      · convert rat.zero_mem using 1; simp only [ev, r]; ring
      · convert rat.one_mem using 1; simp only [ev, s]; field_simp
        linear_combination (d ^ 2 + e ^ 2) * hσ
      · convert rat.zero_mem using 1; simp only [ev, t]; ring
  obtain ⟨l, hl, h1, h2, -⟩ := invariant dense (adm_lines hdet) (by simp) (by simp) hS con
  have e1 : ev r (midpoint ℝ (a, b) (a + d, b + e)) = (d ^ 2 + e ^ 2) / 2 := by
    simp only [midpoint_eq_smul_add, ev, r]; simp; ring
  have e2 : ev s (midpoint ℝ (a, b) (a + d, b + e)) = σ * ((d ^ 2 + e ^ 2) / 4) := by
    simp only [midpoint_eq_smul_add, ev, s]; simp; ring
  rw [e1] at h1
  rw [e2] at h2
  have : σ ∈ rat := by
    convert rat.mul_mem (rat.div_mem h2 h1) (show (2 : ℝ) ∈ rat from ofNat_mem rat 2) using 1
    field_simp; norm_num
  obtain ⟨q, hq⟩ := this
  exact irr ⟨q, hq⟩

/-! ### Step 2: the centre -/

abbrev alg : IntermediateField ℚ ℝ := algebraicClosure ℚ ℝ

theorem alg_closed : Straightedge.Closed alg := fun _ h =>
  mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp h).of_pow (by norm_num))

theorem alg_dense : Dense (alg.toSubfield : Set ℝ) :=
  rat_dense.mono (by rintro _ ⟨q, rfl⟩; exact alg.algebraMap_mem q)

theorem transcendental : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ c ∉ alg := by
  have h : Dense {x : ℝ | IsAlgebraic ℚ x}ᶜ := (Algebraic.countable ℚ ℝ).dense_compl ℝ
  obtain ⟨c, hc, hn⟩ := h.inter_open_nonempty (Set.Ioo 0 1) isOpen_Ioo ⟨1 / 2, by norm_num⟩
  exact ⟨c, hc.1, hc.2, fun k => hn (mem_algebraicClosure_iff.mp k)⟩

/-- Part (b), for the circle with centre `O` and radius `ρ`. -/
theorem centre_not (O : Pt) {ρ : ℝ} (hρ : 0 < ρ) : ¬ Con (Circ O ρ) ∅ O := by
  obtain ⟨o, u⟩ := O
  obtain ⟨c, c0, c1, trans⟩ := transcendental
  have m0 : 0 < 1 - c ^ 2 := by nlinarith
  obtain ⟨k, k0, hk⟩ : ∃ k : ℝ, 0 < k ∧ k ^ 2 = 1 - c ^ 2 :=
    ⟨√(1 - c ^ 2), Real.sqrt_pos.mpr m0, Real.sq_sqrt m0.le⟩
  let r : Tri := (1, 0, -o - c * ρ)
  let s : Tri := (0, k, -(k * u))
  let t : Tri := (-c, 0, ρ + c * o)
  have hdet : det r s t ≠ 0 := by
    have : det r s t = k * (ρ * (1 - c ^ 2)) := by simp only [det, r, s, t]; ring
    rw [this]; positivity
  -- The equation of the circle in the new coordinates.
  have circle (p : Pt) : p ∈ Circ (o, u) ρ ↔ ev r p ^ 2 + ev s p ^ 2 = ev t p ^ 2 := by
    have : ev r p ^ 2 + ev s p ^ 2 - ev t p ^ 2 =
        (1 - c ^ 2) * ((p.1 - o) ^ 2 + (p.2 - u) ^ 2 - ρ ^ 2) := by
      simp only [ev, r, s, t]; linear_combination (p.2 - u) ^ 2 * hk
    rw [← sub_eq_zero, this, mul_eq_zero, or_iff_right m0.ne', sub_eq_zero]
    rfl
  let D : Tri → ℝ := fun v => v.2.2 + c * v.1
  let F : Tri → Pt := fun v =>
    (o + ρ * (v.1 + c * v.2.2) / D v, u + ρ * (k * v.2.1) / D v)
  have evF (v : Tri) (hv : D v ≠ 0) : ρ * (1 - c ^ 2) ≠ 0 ∧
      D v * ev r (F v) = ρ * (1 - c ^ 2) * v.1 ∧ D v * ev s (F v) = ρ * (1 - c ^ 2) * v.2.1 ∧
      D v * ev t (F v) = ρ * (1 - c ^ 2) * v.2.2 := by
    refine ⟨by positivity, ?_, ?_, ?_⟩ <;> simp only [ev, r, s, t, F] <;> field_simp <;>
      simp only [D]
    · ring
    · linear_combination ρ * v.2.1 * hk
    · ring
  have inM (v : Tri) (hv : D v ≠ 0) (h1 : v.1 ∈ alg) (h2 : v.2.1 ∈ alg) (h3 : v.2.2 ∈ alg) :
      F v ∈ Adm alg.toSubfield r s t := by
    obtain ⟨n0, e1, e2, e3⟩ := evF v hv
    refine ⟨D v / (ρ * (1 - c ^ 2)), div_ne_zero hv n0, ?_, ?_, ?_⟩
    · rwa [div_mul_eq_mul_div, e1, mul_div_cancel_left₀ _ n0]
    · rwa [div_mul_eq_mul_div, e2, mul_div_cancel_left₀ _ n0]
    · rwa [div_mul_eq_mul_div, e3, mul_div_cancel_left₀ _ n0]
  have contF (v : Tri) (hv : D v ≠ 0) : ContinuousAt F v := by
    have cD : Continuous D := by simp only [D]; fun_prop
    exact ContinuousAt.prodMk
      (continuousAt_const.add (quot (f := fun v => ρ * (v.1 + c * v.2.2)) (by fun_prop) cD hv))
      (continuousAt_const.add (quot (f := fun v => ρ * (k * v.2.1)) (by fun_prop) cD hv))
  have back (p : Pt) : D (ev r p, ev s p, ev t p) = ρ * (1 - c ^ 2) := by
    simp only [D, ev, r, t]; ring
  have Fback (p : Pt) : F (ev r p, ev s p, ev t p) = p := by
    have n0 : ρ * (1 - c ^ 2) ≠ 0 := by positivity
    simp only [F, back]
    refine Prod.ext ?_ ?_ <;> simp only [ev, r, s, t] <;> field_simp
    · ring
    · linear_combination (p.2 - u) * hk
  have scale (l : ℝ) (hl : l ≠ 0) (v : Tri) : F (l * v.1, l * v.2.1, l * v.2.2) = F v := by
    have : D (l * v.1, l * v.2.1, l * v.2.2) = l * D v := by simp only [D]; ring
    simp only [F, this]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> congr 1
    · rw [← mul_div_mul_left _ (D v) hl]; congr 1; ring
    · rw [← mul_div_mul_left _ (D v) hl]; congr 1; ring
  have dense : Dense (Adm alg.toSubfield r s t) :=
    dense_of_coordinates alg_dense (D := D) (F := F) (by simp only [D]; fun_prop) contF
      (fun p => ⟨_, by rw [back]; positivity, Fback p⟩) inM
  have denseCircle : Circ (o, u) ρ ⊆ closure (Adm alg.toSubfield r s t ∩ Circ (o, u) ρ) := by
    -- the rational points of the circle `x² + y² = z²`
    let g : ℝ → Tri := fun a => (1 - a ^ 2, 2 * a, 1 + a ^ 2)
    have Dg (a : ℝ) : D (g a) ≠ 0 := by
      have : D (g a) = (1 + c) + (1 - c) * a ^ 2 := by simp only [D, g]; ring
      rw [this]; have : 0 < 1 - c := by linarith
      positivity
    have onΓ (v : Tri) (hv : D v ≠ 0) (h : v.1 ^ 2 + v.2.1 ^ 2 = v.2.2 ^ 2) :
        F v ∈ Circ (o, u) ρ := by
      obtain ⟨n0, e1, e2, e3⟩ := evF v hv
      rw [circle]
      apply mul_left_cancel₀ (pow_ne_zero 2 hv)
      linear_combination (D v * ev r (F v) + ρ * (1 - c ^ 2) * v.1) * e1
        + (D v * ev s (F v) + ρ * (1 - c ^ 2) * v.2.1) * e2
        - (D v * ev t (F v) + ρ * (1 - c ^ 2) * v.2.2) * e3 + (ρ * (1 - c ^ 2)) ^ 2 * h
    intro p hp
    have hx := (circle p).mp hp
    have hb := back p
    have hF := Fback p
    generalize ev r p = x at *
    generalize ev s p = y at *
    generalize ev t p = z at *
    have hz : z ≠ 0 := by
      rintro rfl
      have : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      simp only [D, this] at hb
      have : 0 < ρ * (1 - c ^ 2) := by positivity
      linarith
    by_cases hs : x + z = 0
    · have hy : y = 0 := by
        have : y ^ 2 = 0 := by linear_combination hx - (x - z) * hs
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      apply subset_closure
      refine ⟨?_, hp⟩
      have := scale z hz (-1, 0, 1)
      rw [show (z * (-1, 0, 1).1, z * (-1, 0, 1).2.1, z * ((-1, 0, 1) : Tri).2.2) = (x, y, z) from
        Prod.ext (by simp; linarith) (Prod.ext (by simp [hy]) (by simp)), hF] at this
      rw [this]
      exact inM _ (by simp only [D]; linarith) (alg.neg_mem alg.one_mem) alg.zero_mem alg.one_mem
    · have hg : F (g (y / (x + z))) = p := by
        rw [← hF, ← scale (2 / (x + z)) (div_ne_zero two_ne_zero hs) (x, y, z)]
        congr 1
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [g] <;> field_simp
        · linear_combination -hx
        · linear_combination hx
      rw [← hg]
      have cont : ContinuousAt (fun a => F (g a)) (y / (x + z)) :=
        ContinuousAt.comp (contF _ (Dg _)) (by simp only [g]; fun_prop)
      refine closure_mono ?_ (mem_closure_image (f := fun a => F (g a)) cont (rat_dense _))
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      have hq : (algebraMap ℚ ℝ q) ∈ alg := alg.algebraMap_mem q
      exact ⟨inM _ (Dg _) (alg.sub_mem alg.one_mem (alg.pow_mem hq 2))
        (alg.mul_mem (by norm_num) hq) (alg.add_mem alg.one_mem (alg.pow_mem hq 2)),
        onΓ _ (Dg _) (by simp only [g]; ring)⟩
  have onCircle : ∀ a ∈ Adm alg.toSubfield r s t, ∀ b ∈ Adm alg.toSubfield r s t, a ≠ b →
      ∀ q ∈ Circ (o, u) ρ, q ∈ Line a b → q ∈ Adm alg.toSubfield r s t := by
    rintro a ⟨i, hi, a1, a2, a3⟩ b ⟨j, hj, b1, b2, b3⟩ ab q hq hl
    obtain ⟨τ, rfl⟩ := param ab hl
    by_cases hτ : τ = 0
    · rw [hτ, zero_smul, add_zero]
      exact ⟨i, hi, a1, a2, a3⟩
    have hev : ∀ v : Tri, ev v (a + τ • (b - a)) = (1 - τ) * ev v a + τ * ev v b := by
      intro v; simp only [ev, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    have hq' := (circle _).mp hq
    rw [hev, hev, hev] at hq'
    -- The coefficients of the quadratic equation are not all zero.
    have nz : ¬ (ev r a ^ 2 + ev s a ^ 2 - ev t a ^ 2 = 0 ∧
        ev r a * ev r b + ev s a * ev s b - ev t a * ev t b = 0 ∧
        ev r b ^ 2 + ev s b ^ 2 - ev t b ^ 2 = 0) := by
      rintro ⟨h1, h2, h3⟩
      have pa : a ∈ Circ (o, u) ρ := (circle _).mpr (by linarith)
      have pb : b ∈ Circ (o, u) ρ := (circle _).mpr (by linarith)
      have pc : a + (2 : ℝ) • (b - a) ∈ Circ (o, u) ρ := by
        rw [circle]
        have hev' : ∀ v : Tri, ev v (a + (2 : ℝ) • (b - a)) = 2 * ev v b - ev v a := by
          intro v; simp only [ev, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
        rw [hev', hev', hev']
        linear_combination h1 - 4 * h2 + 4 * h3
      simp only [Circ, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at pa pb pc
      have : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = 0 := by linear_combination (pc - 2 * pb + pa) / 2
      rcases coord_ne ab with h | h
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (b.2 - a.2)]
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (b.1 - a.1)]
    simp only [Adm, Set.mem_ofPred_eq, hev]
    clear hev
    generalize ev r a = x at *
    generalize ev s a = y at *
    generalize ev t a = z at *
    generalize ev r b = x' at *
    generalize ev s b = y' at *
    generalize ev t b = z' at *
    have hn : j * (1 - τ) / (τ * i) ∈ alg := by
      have root : ((i * x) ^ 2 + (i * y) ^ 2 - (i * z) ^ 2) * (j * (1 - τ) / (τ * i)) ^ 2 +
          2 * ((i * x) * (j * x') + (i * y) * (j * y') - (i * z) * (j * z')) *
            (j * (1 - τ) / (τ * i)) + ((j * x') ^ 2 + (j * y') ^ 2 - (j * z') ^ 2) = 0 := by
        field_simp
        linear_combination j ^ 2 * hq'
      have ca := alg.sub_mem (alg.add_mem (alg.pow_mem a1 2) (alg.pow_mem a2 2)) (alg.pow_mem a3 2)
      have cb := alg.sub_mem (alg.add_mem (alg.mul_mem a1 b1) (alg.mul_mem a2 b2))
        (alg.mul_mem a3 b3)
      have cc := alg.sub_mem (alg.add_mem (alg.pow_mem b1 2) (alg.pow_mem b2 2)) (alg.pow_mem b3 2)
      have two : (2 : ℝ) ∈ alg := by norm_num
      by_cases h1 : (i * x) ^ 2 + (i * y) ^ 2 - (i * z) ^ 2 = 0
      · by_cases h2 : (i * x) * (j * x') + (i * y) * (j * y') - (i * z) * (j * z') = 0
        · refine absurd ⟨?_, ?_, ?_⟩ nz
          · apply mul_left_cancel₀ (pow_ne_zero 2 hi); linear_combination h1
          · apply mul_left_cancel₀ (mul_ne_zero hi hj); linear_combination h2
          · rw [h1, h2] at root
            apply mul_left_cancel₀ (pow_ne_zero 2 hj); linear_combination root
        · rw [h1, zero_mul, zero_add] at root
          rw [show j * (1 - τ) / (τ * i) = -((j * x') ^ 2 + (j * y') ^ 2 - (j * z') ^ 2) /
            (2 * ((i * x) * (j * x') + (i * y) * (j * y') - (i * z) * (j * z'))) from
              (eq_div_iff (mul_ne_zero two_ne_zero h2)).mpr (by linear_combination root)]
          exact alg.div_mem (alg.neg_mem cc) (alg.mul_mem two cb)
      · exact Straightedge.squareTrick alg_closed ca (alg.mul_mem two cb) cc h1 root
    refine ⟨j / τ, div_ne_zero hj hτ, ?_, ?_, ?_⟩ <;> change _ ∈ alg
    · convert alg.add_mem (alg.mul_mem hn a1) b1 using 1; field_simp
    · convert alg.add_mem (alg.mul_mem hn a2) b2 using 1; field_simp
    · convert alg.add_mem (alg.mul_mem hn a3) b3 using 1; field_simp
  intro con
  obtain ⟨l, hl, h1, -, h3⟩ :=
    invariant dense (adm_lines hdet) onCircle denseCircle (Set.empty_subset _) con
  apply trans
  have := alg.neg_mem (alg.div_mem h1 h3)
  rwa [show l * ev r (o, u) = -c * (l * ρ) by simp only [ev, r]; ring,
    show l * ev t (o, u) = l * ρ by simp only [ev, t]; ring,
    mul_div_cancel_right₀ _ (mul_ne_zero hl hρ.ne'), neg_neg] at this

/-- `geo.constructions.ruler-only.proof`. -/
theorem ruler_only : (∀ A B : Pt, A ≠ B → ¬ Con ∅ {A, B} (midpoint ℝ A B)) ∧
    ∀ (O : Pt) (ρ : ℝ), 0 < ρ → ¬ Con (Circ O ρ) ∅ O :=
  ⟨fun _ _ => midpoint_not, fun O _ => centre_not O⟩

end Arche.Lessons.Constructions.RulerOnly
