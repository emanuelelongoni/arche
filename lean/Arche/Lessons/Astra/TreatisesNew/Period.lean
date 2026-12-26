import Mathlib

/-! Lagrange's theorem in *A name for a shape*. -/

namespace Arche.Lessons.Astra.TreatisesNew.Period

noncomputable section

/-- After taking all the squares that fit, turn the strip. -/
def cut (x : ℝ) : ℝ := (x - ⌊x⌋)⁻¹

/-- The successive digits of the simple continued fraction. -/
def digit (x : ℝ) (n : ℕ) : ℤ := ⌊cut^[n] x⌋

private structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  x : ℝ
  y : ℝ
  ha : (a : ℝ) ≠ 0
  hx : Irrational x
  hy : Irrational y
  sum : (a : ℝ) * (x+y) = -b
  prod : (a : ℝ) * x * y = c

namespace Form

private def disc (s : Form) := s.b^2 - 4*s.a*s.c

private theorem leading (s : Form) (m : ℤ) :
    ((s.a*m^2 + s.b*m + s.c : ℤ) : ℝ) =
      s.a * (s.x-m) * (s.y-m) := by
  push_cast
  linear_combination (m : ℝ)*s.sum - s.prod

/-- Replace X by m + 1/X and clear denominators. -/
private def step (s : Form) : Form := by
  let m := ⌊s.x⌋
  have hx := (s.hx.sub_intCast m).ne_zero
  have hy := (s.hy.sub_intCast m).ne_zero
  refine ⟨s.a*m^2 + s.b*m + s.c, 2*s.a*m+s.b, s.a, (s.x-m)⁻¹, (s.y-m)⁻¹,
    ?_, (s.hx.sub_intCast m).inv, (s.hy.sub_intCast m).inv, ?_, ?_⟩
  · rw [leading]
    exact mul_ne_zero (mul_ne_zero s.ha hx) hy
  · rw [leading]
    push_cast
    calc
      _ = s.a * ((s.x-m)+(s.y-m)) := by field_simp; ring
      _ = _ := by linear_combination s.sum
  · rw [leading]
    field_simp

private theorem disc_step (s : Form) : s.step.disc = s.disc := by
  unfold disc step
  dsimp only
  ring

private theorem one_lt (s : Form) : 1 < s.step.x := by
  apply one_lt_inv₀ (sub_pos.mpr ((Int.floor_le s.x).lt_of_ne (s.hx.ne_int _).symm)) |>.mpr
  linarith [Int.lt_floor_add_one s.x]

private theorem floor_pos (s : Form) (h : 1 < s.x) : 1 ≤ (⌊s.x⌋ : ℝ) := by
  have h' : (1 : ℤ) ≤ ⌊s.x⌋ := Int.le_floor.mpr (by simpa using h.le)
  exact_mod_cast h'

private theorem neg_step (s : Form) (hx : 1 < s.x) (hy : s.y < 0) : s.step.y < 0 := by
  change (s.y - ⌊s.x⌋)⁻¹ < 0
  exact inv_lt_zero.mpr (by linarith [s.floor_pos hx])

private theorem shrink (s : Form) (hp : 0 < s.step.y) (hpp : 0 < s.step.step.y) :
    s.step.a.natAbs < s.a.natAbs := by
  change 0 < (s.y - ⌊s.x⌋)⁻¹ at hp
  change 0 < (s.step.y - ⌊s.step.x⌋)⁻¹ at hpp
  have hpy := inv_pos.mp hp
  have hgy : 1 < (s.y - ⌊s.x⌋)⁻¹ :=
    lt_of_le_of_lt (s.step.floor_pos s.one_lt) (sub_pos.mp (inv_pos.mp hpp))
  have hly := (one_lt_inv₀ hpy).mp hgy
  have hpx : 0 < s.x - ⌊s.x⌋ := sub_pos.mpr ((Int.floor_le _).lt_of_ne (s.hx.ne_int _).symm)
  have hlx : s.x - ⌊s.x⌋ < 1 := by linarith [Int.lt_floor_add_one s.x]
  suffices |(s.step.a : ℝ)| < |(s.a : ℝ)| by
    have he : |s.step.a| < |s.a| := by exact_mod_cast this
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at he
    exact_mod_cast he
  change |((s.a*⌊s.x⌋^2+s.b*⌊s.x⌋+s.c : ℤ) : ℝ)| < _
  rw [leading, abs_mul, abs_mul, abs_of_pos hpx, abs_of_pos hpy]
  have ha := abs_pos.mpr s.ha
  exact (mul_lt_of_lt_one_right (mul_pos ha hpx) hly).trans (mul_lt_of_lt_one_right ha hlx)

private theorem negative_tail (s : Form) :
    ∃ k : ℕ, ∀ n : ℕ, 1 < (step^[k+n] s).x ∧ (step^[k+n] s).y < 0 := by
  have he : ∃ k : ℕ, (step^[k+1] s).y < 0 := by
    by_contra! h
    have hpos (k : ℕ) := (h k).lt_of_ne (step^[k+1] s).hy.ne_zero.symm
    apply not_strictAnti_of_wellFoundedLT (fun k : ℕ => (step^[k] s).a.natAbs)
    apply strictAnti_nat_of_succ_lt
    intro k
    have hp := hpos k
    have hpp := hpos (k+1)
    rw [Function.iterate_succ_apply'] at hp
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hpp
    rw [Function.iterate_succ_apply']
    exact shrink _ hp hpp
  obtain ⟨k, hk⟩ := he
  refine ⟨k+1, fun n => ?_⟩
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨by rw [Function.iterate_succ_apply']; exact one_lt _, hk⟩
  | succ n ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact ⟨one_lt _, neg_step _ ih.1 ih.2⟩

private theorem disc_iter (s : Form) (n : ℕ) : (step^[n] s).disc = s.disc := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', disc_step, ih]

/-- Opposite signs of the roots force opposite signs of the outer coefficients,
so the discriminant bounds both the leading and middle coefficients. -/
private theorem bounded (s : Form) (hx : 1 < s.x) (hy : s.y < 0) :
    (s.a,s.b) ∈ Set.Icc (-s.disc) s.disc ×ˢ Set.Icc (-s.disc) s.disc := by
  have hp : s.a * s.c < 0 := by
    have h : (s.a : ℝ) * s.c < 0 := by
      rw [← s.prod]
      calc
        _ = (s.a : ℝ)^2 * (s.x*s.y) := by ring
        _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero s.ha)
          (mul_neg_of_pos_of_neg (by linarith) hy)
    exact_mod_cast h
  have h1 : |s.a| ≤ -(s.a*s.c) := by
    rw [← abs_of_neg hp, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by
      have hc : s.c ≠ 0 := by intro hh; simp [hh] at hp
      have := abs_pos.mpr hc
      omega)
  have h2 := abs_le.mp h1
  simp only [Set.mem_prod, Set.mem_Icc, disc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg s.b, sq_nonneg (s.b-1), sq_nonneg (s.b+1)]

private theorem unique (s t : Form) (hy : s.y < 0) (hx : 1 < t.x)
    (hd : s.disc = t.disc) (he : (s.a,s.b) = (t.a,t.b)) : s.x = t.x := by
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  have hc : s.c = t.c := by
    unfold disc at hd
    rw [ha,hb] at hd
    apply mul_left_cancel₀ (show t.a ≠ 0 by exact_mod_cast t.ha)
    linarith
  have hs := s.sum
  have hp := s.prod
  rw [ha,hb] at hs
  rw [ha,hc] at hp
  have hz : (t.a : ℝ) * ((s.x-t.x)*(s.y-t.x)) = 0 := by
    linear_combination hp - t.prod - t.x*(hs - t.sum)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left t.ha)).resolve_right
    (by linarith))

private theorem iterate_x (s : Form) (n : ℕ) : (step^[n] s).x = cut^[n] s.x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem repeats (s : Form) : ∃ i j : ℕ, i < j ∧ cut^[i] s.x = cut^[j] s.x := by
  obtain ⟨k, hk⟩ := s.negative_tail
  let f (n : ℕ) := ((step^[k+n] s).a, (step^[k+n] s).b)
  have hb (n : ℕ) : f n ∈ Set.Icc (-s.disc) s.disc ×ˢ Set.Icc (-s.disc) s.disc := by
    have h := bounded _ (hk n).1 (hk n).2
    rw [disc_iter] at h
    exact h
  obtain ⟨i,j,hij,he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hb
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))
  refine ⟨k+i, k+j, by omega, ?_⟩
  rw [← iterate_x, ← iterate_x]
  exact unique _ _ (hk i).2 (hk j).1 (by rw [disc_iter, disc_iter]) he

end Form

/-- Every irrational real root of an integral quadratic has eventually
periodic simple continued fraction digits. -/
theorem lagrange (x : ℝ) (hx : Irrational x) (a b c : ℤ) (ha : a ≠ 0)
    (hq : a*x^2 + b*x + c = 0) :
    ∃ k p : ℕ, 0 < p ∧ ∀ n : ℕ, digit x (k+n+p) = digit x (k+n) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  let y := -(b : ℝ) / a - x
  have hy : Irrational y := by
    simpa [y] using hx.ratCast_sub (-(b : ℚ) / a)
  have hs : (a : ℝ)*(x+y) = -b := by unfold y; field_simp; ring
  have hp : (a : ℝ)*x*y = c := by linear_combination x*hs - hq
  let s : Form := ⟨a,b,c,x,y,ha',hx,hy,hs,hp⟩
  obtain ⟨i,j,hij,he⟩ := s.repeats
  change cut^[i] x = cut^[j] x at he
  refine ⟨i, j-i, by omega, fun n => ?_⟩
  unfold digit
  rw [show i+n+(j-i) = n+j by omega, show i+n = n+i by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, he]

end

end Arche.Lessons.Astra.TreatisesNew.Period
