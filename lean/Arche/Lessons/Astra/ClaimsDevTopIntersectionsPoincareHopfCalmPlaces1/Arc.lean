import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Medians

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Arc
open Complex Set Arche.Lessons.VectorFields
open Rotation SelfIntersection TriangleCorner Surfaces PoincareHopf
open scoped Real ComplexConjugate
noncomputable section

private def flow (A B : ℂ) (s q d u v : ℝ) :=
  (s*(1-u-v)*u) • A + (q*(1-u-v)*v) • B + (d*u*v) • (B-A)

private lemma imag (A B : ℂ) (s q d u v : ℝ) :
    (flow A B s q d u v * conj ((u:ℂ)*A + v*B)).im =
    u*v*((q-s)*(1-u-v)+d*(u+v))*cross A B := by
  simp [flow, cross]
  ring

private lemma axisEval (A : ℂ) (s u : ℝ) :
    ((s*(1-u)*u) • A) * conj ((u:ℂ)*A) = (s:ℂ) * Complex.ofReal ((1-u)*u^2*‖A‖^2) := by
  rw [Complex.sq_norm]
  apply Complex.ext <;> simp [Complex.normSq_apply, pow_two] <;> ring

private lemma halfPlane {g : ℝ → ℂ} {a s q d x y : ℝ}
    (ha : 0 ≤ a) (hc : ContinuousOn g (Icc 0 a)) (hn : ∀ t ∈ Icc 0 a, g t ≠ 0)
    (hx : 0 < x) (hy : 0 < y)
    (e₀ : g 0 = ↑s * ↑x) (e₁ : g a = ↑q * ↑y)
    (hd : d = 1 ∨ d = -1) (up : ∀ t ∈ Icc 0 a, 0 ≤ d*(g t).im) :
    rot g 0 a = d * ((arg (q:ℂ) - arg (s:ℂ)) / (2 * π)) := by
  rcases hd with rfl | rfl
  · rw [rot_upper ha hc hn (by simpa using up), e₀, e₁, arg_mul_ofReal _ hx,
      arg_mul_ofReal _ hy, one_mul]
  · have c := continuous_conj.comp_continuousOn hc
    have e := rot_upper (c := fun t => conj (g t)) ha c
      (fun t ht => (map_ne_zero _).mpr (hn t ht)) (by simpa using up)
    rw [rot_conj ha hc hn, e₀, e₁] at e
    simp only [map_mul, conj_ofReal, arg_mul_ofReal _ hx, arg_mul_ofReal _ hy] at e
    linarith

variable {ι : Type*} {S : Surface ι} (f : S.Field) {r : ℝ}

private theorem sector (hr : S.Small r) (a : ι × Fin 3) (s q d : ℝ)
    (hd : d = 1 ∨ d = -1) (hs : 0 ≤ d*(q-s))
    (hf : ∀ u v : ℝ, f.v a.1 (S.fst a + u * (S.lst a - S.fst a) +
      v * (S.corner a.1 (a.2+2) - S.fst a)) =
      flow (S.lst a - S.fst a) (S.corner a.1 (a.2+2) - S.fst a) s q d u v) :
    S.rho f r a = d * ((arg (q:ℂ) - arg (s:ℂ)) / (2 * π)) := by
  let A := S.lst a - S.fst a
  let B := S.corner a.1 (a.2+2) - S.fst a
  have K : 0 < cross A B := pos_at a
  have kr := pos_at (M := S) a

  obtain ⟨h₁,_,h₂⟩ := small_at hr a
  obtain ⟨l₁,l₂⟩ := radius_lt h₁ h₂
  have pos (X : ℂ) (h : 2*r < ‖X‖) : 0 < (1-r/‖X‖)*(r/‖X‖)^2*‖X‖^2 := by
    have r0 := hr.1
    have x0 : 0 < ‖X‖ := by linarith
    have l : 0 < 1-r/‖X‖ := sub_pos.mpr ((div_lt_one x0).mpr (by linarith))
    positivity
  obtain ⟨c₁,c₂,n₁,n₂⟩ := rho_path f hr a
  unfold Surface.rho
  refine halfPlane (angle_pos kr).1.le (c₁.mul c₂) (fun t ht => mul_ne_zero (n₁ t ht) (n₂ t))
    (pos A l₁) (pos B l₂) ?_ ?_ hd ?_
  · rw [arc_start, add_sub_cancel_left]
    have e := hf (r/‖A‖) 0
    simp only [flow, ofReal_zero, zero_mul, mul_zero, zero_smul, add_zero, sub_zero] at e
    rw [e]
    exact axisEval A s (r/‖A‖)
  · rw [arc_end kr, add_sub_cancel_left]
    have e := hf 0 (r/‖B‖)
    simp only [flow, ofReal_zero, zero_mul, mul_zero, zero_smul, add_zero, zero_add, sub_zero] at e
    rw [e]
    exact axisEval B q (r/‖B‖)
  · intro t ht
    have mem := (arc_cut hr a ht).1
    rw [S.tri_at a.1 a.2] at mem
    obtain ⟨u,v,hu,hv,hl,e⟩ := mem_hull.mp mem
    change _ = S.fst a + (u:ℂ)*A + v*B at e
    rw [e,hf u v, add_assoc, add_sub_cancel_left, imag]
    have m : 0 ≤ 1-u-v := by linarith
    have n : 0 ≤ d*d := mul_self_nonneg _
    have p : 0 ≤ u*v*((d*(q-s))*(1-u-v)+(d*d)*(u+v))*cross A B := by positivity
    convert p using 1
    unfold A B
    ring

set_option maxHeartbeats 1500000 in
theorem turn (hr : S.Small r) (i : ι) (b : Bool)
    (h : ∀ p m c : ℝ, p+m+c=1 →
      f.v i (p • S.corner i (if b then 1 else 0) + m • S.corner i (if b then 0 else 1) +
        c • S.corner i 2) =
      Medians.wind (S.corner i (if b then 1 else 0)) (S.corner i (if b then 0 else 1))
        (S.corner i 2) p m c) (k : Fin 3) :
    S.rho f r (i,k) = if k = (if b then 0 else 1) then -1/2 else 0 := by
  cases b <;> fin_cases k <;> norm_num at h ⊢
  -- Counterclockwise orders PMC, MCP, CPM and MPC, PCM, CMP respectively.
  · rw [sector f hr _ 1 1 1 (by norm_num) (by norm_num)]
    · simp
    intro u v
    convert! h (1-u-v) u v (by ring) using 1
    · congr 1
      norm_num [Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
    · norm_num [Medians.wind, flow, Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
  · rw [sector f hr _ 1 (-1) (-1) (by norm_num) (by norm_num)]
    · simp [arg_neg_one]
      field_simp
    intro u v
    convert! h v (1-u-v) u (by ring) using 1
    · congr 1
      norm_num [Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
    · norm_num [Medians.wind, flow, Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
  · rw [sector f hr _ (-1) (-1) 1 (by norm_num) (by norm_num)]
    · simp
    intro u v
    convert! h u v (1-u-v) (by ring) using 1
    · congr 1
      norm_num [Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
    · norm_num [Medians.wind, flow, Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
  · rw [sector f hr _ (-1) 1 1 (by norm_num) (by norm_num)]
    · simp [arg_neg_one]
      field_simp
    intro u v
    convert! h u (1-u-v) v (by ring) using 1
    · congr 1
      norm_num [Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
    · norm_num [Medians.wind, flow, Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
  · rw [sector f hr _ 1 1 (-1) (by norm_num) (by norm_num)]
    · simp
    intro u v
    convert! h (1-u-v) v u (by ring) using 1
    · congr 1
      norm_num [Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
    · norm_num [Medians.wind, flow, Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
  · rw [sector f hr _ (-1) (-1) (-1) (by norm_num) (by norm_num)]
    · simp
    intro u v
    convert! h v u (1-u-v) (by ring) using 1
    · congr 1
      norm_num [Surface.fst, Surface.lst, Fin.reduceAdd]
      ring
    · norm_num [Medians.wind, flow, Surface.fst, Surface.lst, Fin.reduceAdd]
      ring

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Arc
