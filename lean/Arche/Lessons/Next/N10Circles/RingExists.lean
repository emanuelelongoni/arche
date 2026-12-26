import Arche.Lessons.Next.N10Circles.EgSixBalls
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! geo.circles.ring-exists.proof: the curvatures of a ring of six balls around three, and the
three balls that have a ring. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.RingExists

open Module SharedC SixBalls
open EgSixBalls (ball_of_vec)
open Real (cos sin)
open scoped Real

variable {A B C : Ball}

/-- The sum `S` of the three curvatures. -/
def S₁ (A B C : Ball) : ℝ := 1 / A.r + 1 / B.r + 1 / C.r

/-- The sum `Σ` of their products in pairs. -/
def S₂ (A B C : Ball) : ℝ := 1 / (A.r * B.r) + 1 / (B.r * C.r) + 1 / (C.r * A.r)

lemma S₂_pos : 0 < S₂ A B C := by
  have := A.pos; have := B.pos; have := C.pos
  rw [S₂]; positivity

/-! ### Step 1 -/

/-- The vectors `n + t` with `t ∈ W`, `⟨t, t⟩ = 4` and a positive first entry are the vectors of the
balls that touch the three. -/
lemma around_iff (h : Three A B C) (u : F) :
    (∃ X : Ball, vec X = u ∧ Touches X A ∧ Touches X B ∧ Touches X C) ↔
      u - n A B C ∈ Wt A B C ∧ form (u - n A B C) (u - n A B C) = 4 ∧ 0 < u.1 := by
  constructor
  · rintro ⟨X, rfl, a, b, c⟩
    exact ⟨(t_mem h a b c).1, (t_mem h a b c).2, one_div_pos.mpr X.pos⟩
  · rintro ⟨ht, h4, hk⟩
    obtain ⟨n1, n2, n3, nn⟩ := (tri h).sum
    change form (n A B C) _ = _ at n1 n2 n3
    change form (n A B C) (n A B C) = _ at nn
    obtain ⟨t1, t2, t3⟩ := mem_W.mp ht
    obtain ⟨t, rfl⟩ : ∃ t, u = n A B C + t := ⟨u - n A B C, by abel⟩
    rw [add_sub_cancel_left] at h4 t1 t2 t3
    have tn : form t (n A B C) = 0 := by rw [n, map_add, map_add, t1, t2, t3]; norm_num
    have uu : form (n A B C + t) (n A B C + t) = 1 := by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, nn, h4, tn,
        form_comm (n A B C) t, tn]; norm_num
    obtain ⟨X, hX⟩ := ball_of_vec uu hk
    refine ⟨X, hX, ?_, ?_, ?_⟩ <;> rw [touches_iff, hX, map_add, LinearMap.add_apply]
    · rw [n1, t1]; norm_num
    · rw [n2, t2]; norm_num
    · rw [n3, t3]; norm_num

/-! ### Step 2 -/

/-- The vector `(0, 0, 1)`. -/
def e₀ : F := (0, 0, 1)

lemma form_e₀ (x : F) : x.1 = -2 * form x e₀ := by
  rw [form_eq]; simp [e₀]; ring

/-- The combination `p` of the three vectors. -/
def p (A B C : Ball) : F := ((S₁ A B C - 1 / A.r) / 4) • vec A +
  ((S₁ A B C - 1 / B.r) / 4) • vec B + ((S₁ A B C - 1 / C.r) / 4) • vec C

lemma exists_q (h : Three A B C) : ∃ q ∈ Wt A B C, form q q = S₂ A B C / 4 ∧
    ∀ t ∈ Wt A B C, (n A B C + t).1 = S₁ A B C - 2 * form t q := by
  obtain ⟨p1, p2, p3⟩ := (tri h).comb ((S₁ A B C - 1 / A.r) / 4) ((S₁ A B C - 1 / B.r) / 4)
    ((S₁ A B C - 1 / C.r) / 4)
  change form (p A B C) _ = _ at p1 p2 p3
  -- the products of `p` and of `e` with the three vectors
  have q1 : form (p A B C) (vec A) = -(1 / A.r) / 2 := by rw [p1, S₁]; ring
  have q2 : form (p A B C) (vec B) = -(1 / B.r) / 2 := by rw [p2, S₁]; ring
  have q3 : form (p A B C) (vec C) = -(1 / C.r) / 2 := by rw [p3, S₁]; ring
  have ev (X : Ball) : form e₀ (vec X) = -(1 / X.r) / 2 := by
    have : 1 / X.r = -2 * form (vec X) e₀ := form_e₀ (vec X)
    rw [form_comm]; linarith
  have hq : e₀ - p A B C ∈ Wt A B C := by
    refine mem_W.mpr ⟨?_, ?_, ?_⟩ <;> rw [map_sub, LinearMap.sub_apply, ev]
    · rw [q1, sub_self]
    · rw [q2, sub_self]
    · rw [q3, sub_self]
  -- `p` is orthogonal to `W`
  have orth {t : F} (ht : t ∈ Wt A B C) : form t (p A B C) = 0 := by
    obtain ⟨t1, t2, t3⟩ := mem_W.mp ht
    rw [p, map_add, map_add, map_smul, map_smul, map_smul, t1, t2, t3]; simp
  have ee : form e₀ e₀ = 0 := by rw [form_eq]; simp [e₀]
  have pp : form (p A B C) (p A B C) = -(S₂ A B C) / 4 := by
    have a := A.pos.ne'
    have b := B.pos.ne'
    have c := C.pos.ne'
    nth_rw 2 [p]
    rw [map_add, map_add, map_smul, map_smul, map_smul, q1, q2, q3]
    simp only [S₁, S₂, smul_eq_mul]
    field_simp; ring
  refine ⟨_, hq, ?_, fun t ht => ?_⟩
  · have o := orth hq
    rw [map_sub, LinearMap.sub_apply] at o
    have : form (e₀ - p A B C) (e₀ - p A B C) = form e₀ e₀ - form (p A B C) (p A B C) := by
      rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, form_comm (p A B C) e₀]
      linarith
    rw [this, ee, pp]; ring
  · rw [Prod.fst_add, form_e₀ t, map_sub, orth ht]
    change S₁ A B C + _ = _
    ring

/-! ### Step 3 -/

/-- An orthonormal basis `f, g` of `W`, where `f` has the direction of `-q`: the first entry of `f`
is `√Σ`, and that of `g` is `0`. -/
structure Frame (A B C : Ball) (f g : F) : Prop where
  hf : f ∈ Wt A B C
  hg : g ∈ Wt A B C
  ff : form f f = 1
  gg : form g g = 1
  fg : form f g = 0
  entry : ∀ t ∈ Wt A B C, (n A B C + t).1 = S₁ A B C + √(S₂ A B C) * form t f

lemma Frame.neg {f g : F} (s : Frame A B C f g) : Frame A B C f (-g) :=
  ⟨s.hf, Submodule.neg_mem _ s.hg, s.ff, by simp [s.gg], by simp [s.fg], s.entry⟩

lemma exists_frame (h : Three A B C) : ∃ f g, Frame A B C f g := by
  obtain ⟨q, hq, qq, en⟩ := exists_q h
  have s : 0 < √(S₂ A B C) := Real.sqrt_pos.mpr S₂_pos
  have s2 : √(S₂ A B C) ^ 2 = S₂ A B C := Real.sq_sqrt S₂_pos.le
  obtain ⟨f, hf⟩ : ∃ f, f = (-2 / √(S₂ A B C)) • q := ⟨_, rfl⟩
  have fW : f ∈ Wt A B C := hf ▸ Submodule.smul_mem _ _ hq
  have ff : form f f = 1 := by
    rw [hf, map_smul, map_smul, LinearMap.smul_apply, qq, smul_eq_mul, smul_eq_mul]
    field_simp; rw [s2]; ring
  -- `W` has dimension 2, so it is not spanned by `f`
  obtain ⟨y, hy, hny⟩ : ∃ y ∈ Wt A B C, y ∉ Submodule.span ℝ {f} := by
    by_contra! le
    have a := Submodule.finrank_mono (show Wt A B C ≤ Submodule.span ℝ {f} from le)
    have b : finrank ℝ (Submodule.span ℝ {f}) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({f} : Set F)
    rw [(plane h).1] at a
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = y - form y f • f := ⟨_, rfl⟩
  have zW : z ∈ Wt A B C := hz ▸ Submodule.sub_mem _ hy (Submodule.smul_mem _ _ fW)
  have z0 : z ≠ 0 := fun e => hny (by
    rw [sub_eq_zero.mp (hz.symm.trans e)]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f))
  have fz : form f z = 0 := by
    rw [hz, map_sub, map_smul, ff, form_comm f y, smul_eq_mul, mul_one, sub_self]
  have zz := (plane h).2 z zW z0
  have r := Real.sqrt_pos.mpr zz
  refine ⟨f, (1 / √(form z z)) • z, fW, Submodule.smul_mem _ _ zW, ff, ?_, ?_, fun t ht => ?_⟩
  · rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    nth_rw 3 [← Real.sq_sqrt zz.le]
    field_simp
  · rw [map_smul, fz, smul_zero]
  · rw [en t ht, hf, map_smul, smul_eq_mul]; field_simp; ring

/-- The vector of length 2 in `W` with the angle `θ` from `-q`. -/
def T (f g : F) (θ : ℝ) : F := (2 * cos θ) • f + (2 * sin θ) • g

namespace Frame

variable {f g : F}

lemma T_mem (s : Frame A B C f g) (θ : ℝ) : T f g θ ∈ Wt A B C := by
  rw [T]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ s.hf) (Submodule.smul_mem _ _ s.hg)

lemma prod (s : Frame A B C f g) (θ η : ℝ) : form (T f g θ) (T f g η) = 4 * cos (θ - η) := by
  simp only [T, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, s.ff,
    s.gg, s.fg, form_comm g f]
  rw [Real.cos_sub]; ring

/-- The first entry of `n + t` for the angle `θ`. -/
lemma first (s : Frame A B C f g) (θ : ℝ) :
    (n A B C + T f g θ).1 = S₁ A B C + 2 * √(S₂ A B C) * cos θ := by
  rw [s.entry _ (s.T_mem θ), T]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, s.ff,
    form_comm g f, s.fg]
  ring

/-- Every vector of length 2 in `W` has an angle. -/
lemma angle (h : Three A B C) (s : Frame A B C f g) {t : F} (ht : t ∈ Wt A B C)
    (h4 : form t t = 4) : ∃ θ, t = T f g θ := by
  obtain ⟨a, b, rfl⟩ := coordinates h s.hf s.hg ht (by rw [s.ff]; norm_num)
    (by rw [s.gg]; norm_num) s.fg
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, s.ff,
    s.gg, s.fg, form_comm g f] at h4
  have nr : ‖(⟨a, b⟩ : ℂ)‖ = 2 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_two two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    dsimp only; linarith
  have c := Complex.norm_mul_cos_arg ⟨a, b⟩
  have d := Complex.norm_mul_sin_arg ⟨a, b⟩
  rw [nr] at c d
  exact ⟨Complex.arg ⟨a, b⟩, by rw [T, c, d]⟩

end Frame

lemma T_period (f g : F) (θ : ℝ) (k : ℤ) : T f g (θ + k * (2 * π)) = T f g θ := by
  rw [T, T, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma T_neg (f g : F) (θ : ℝ) : T f (-g) (-θ) = T f g θ := by
  rw [T, T, Real.cos_neg, Real.sin_neg]; module

/-- Two turns by 60 degrees. -/
lemma T_turn (f g : F) (θ : ℝ) :
    T f g (θ + π / 3 + π / 3) = T f g (θ + π / 3) - T f g θ := by
  obtain ⟨m, rfl⟩ : ∃ m, θ = m - π / 3 := ⟨θ + π / 3, by ring⟩
  rw [sub_add_cancel, T, T, T, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_three]
  module

/-- If the angles are measured in the right direction, then the second vector is turned by 60
degrees from the first one. -/
lemma direction (h : Three A B C) {x y : F} (hx : x ∈ Wt A B C) (hy : y ∈ Wt A B C)
    (xy : Sixty x y) : ∃ f g, Frame A B C f g ∧ ∃ φ, x = T f g φ ∧ y = T f g (φ + π / 3) := by
  obtain ⟨f, g, s⟩ := exists_frame h
  obtain ⟨xx, yy, pr⟩ := xy
  obtain ⟨φ, rfl⟩ := s.angle h hx xx
  obtain ⟨η, rfl⟩ := s.angle h hy yy
  rw [form_comm, s.prod] at pr
  have c : cos (π / 3) = cos (η - φ) := by rw [Real.cos_pi_div_three]; linarith
  obtain ⟨k, e | e⟩ := Real.cos_eq_cos_iff.mp c
  · refine ⟨f, g, s, φ, rfl, ?_⟩
    rw [← T_period f g (φ + π / 3) k]; congr 1; linarith
  · refine ⟨f, -g, s.neg, -φ, (T_neg f g φ).symm, ?_⟩
    rw [show -φ + π / 3 = -(φ - π / 3) by ring, T_neg, ← T_period f g (φ - π / 3) k]
    congr 1; linarith

/-- In a ring the vectors are turned by 60 degrees in each step. -/
lemma turned (h : Three A B C) {S : ℕ → Ball} (hS : Ring A B C S) :
    ∃ f g, Frame A B C f g ∧ ∃ φ, ∀ j ≤ 5, t A B C S j = T f g (φ + j * (π / 3)) := by
  obtain ⟨a0, b0, c0⟩ := hS.around 0 (by omega)
  obtain ⟨a1, b1, c1⟩ := hS.around 1 (by omega)
  obtain ⟨f, g, s, φ, e0, e1⟩ := direction h (t_mem h a0 b0 c0).1 (t_mem h a1 b1 c1).1
    (t_next h a0 b0 c0 a1 b1 c1 (hS.chain 0 (by omega)))
  refine ⟨f, g, s, φ, ?_⟩
  have both : ∀ j ≤ 4, t A B C S j = T f g (φ + j * (π / 3)) ∧
      t A B C S (j + 1) = T f g (φ + (j + 1 : ℕ) * (π / 3)) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨by simpa [t] using e0, by simpa [t] using e1⟩
    | succ j ih =>
      intro hj
      obtain ⟨i0, i1⟩ := ih (by omega)
      refine ⟨i1, ?_⟩
      rw [turn h hS (by omega), i0, i1]
      have := T_turn f g (φ + j * (π / 3))
      rw [show φ + ((j + 1 : ℕ) : ℝ) * (π / 3) = φ + j * (π / 3) + π / 3 by push_cast; ring,
        show φ + ((j + 1 + 1 : ℕ) : ℝ) * (π / 3) = φ + j * (π / 3) + π / 3 + π / 3 by
          push_cast; ring, this]
  intro j hj
  rcases Nat.lt_or_ge j 5 with k | k
  · exact (both j (by omega)).1
  · obtain rfl : j = 5 := by omega
    exact (both 4 le_rfl).2

/-- Part (a). -/
lemma curvatures (h : Three A B C) {S : ℕ → Ball} (hS : Ring A B C S) :
    ∃ φ, ∀ j ≤ 5, 1 / (S j).r = S₁ A B C + 2 * √(S₂ A B C) * cos (φ + j * (π / 3)) := by
  obtain ⟨f, g, s, φ, e⟩ := turned h hS
  refine ⟨φ, fun j hj => ?_⟩
  rw [← s.first, ← e j hj, t, add_sub_cancel]; rfl

/-! ### Step 4 -/

/-- Vectors turned by 60 degrees in each step give a ring if their first entries are positive. -/
lemma ring_of_pos (h : Three A B C) {f g : F} (s : Frame A B C f g) (φ : ℝ)
    (hp : ∀ j : ℕ, 0 < S₁ A B C + 2 * √(S₂ A B C) * cos (φ + j * (π / 3))) :
    ∃ S, Ring A B C S := by
  have balls (j : ℕ) := (around_iff h (n A B C + T f g (φ + j * (π / 3)))).mpr (by
    rw [add_sub_cancel_left, s.first, s.prod, sub_self, Real.cos_zero, mul_one]
    exact ⟨s.T_mem _, rfl, hp j⟩)
  choose S hS a b c using balls
  have nn : form (n A B C) (n A B C) = -3 := (tri h).sum.2.2.2
  have tn (θ : ℝ) : form (T f g θ) (n A B C) = 0 := by
    obtain ⟨t1, t2, t3⟩ := mem_W.mp (s.T_mem θ)
    rw [n, map_add, map_add, t1, t2, t3]; norm_num
  have pr (i j : ℕ) : form (vec (S i)) (vec (S j)) = -3 + 4 * cos ((i - j) * (π / 3)) := by
    rw [hS, hS, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, nn, tn,
      form_comm (n A B C), tn, s.prod]
    ring_nf
  refine ⟨S, fun j _ => ⟨a j, b j, c j⟩, fun j _ => ?_, fun j hj _ e => ?_⟩
  · rw [touches_iff, pr, show ((j : ℝ) - (j + 1 : ℕ)) * (π / 3) = -(π / 3) by push_cast; ring,
      Real.cos_neg, Real.cos_pi_div_three]; norm_num
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := pr (i + 1 + 1) (i + 1 - 1)
    rw [e, form_self, Nat.add_sub_cancel,
      show (((i + 1 + 1 : ℕ) : ℝ) - i) * (π / 3) = π - π / 3 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at this
    norm_num at this

/-- One of the six angles differs from 180 degrees by at most 30 degrees. -/
lemma smallest (φ : ℝ) : ∃ j : ℕ, j ≤ 5 ∧ cos (φ + j * (π / 3)) ≤ -(√3 / 2) := by
  have pi := Real.pi_pos
  -- the number of steps to the angle nearest to 180 degrees
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = round ((π - φ) / (π / 3)) := ⟨_, rfl⟩
  have near : |π - φ - N * (π / 3)| ≤ π / 6 := by
    have r := abs_sub_round ((π - φ) / (π / 3))
    rw [← hN] at r
    have e : π - φ - N * (π / 3) = ((π - φ) / (π / 3) - N) * (π / 3) := by field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < π / 3)]
    nlinarith
  refine ⟨(N % 6).toNat, by omega, ?_⟩
  have c : (((N % 6).toNat : ℕ) : ℝ) = N - 6 * (N / 6 : ℤ) := by
    have : (((N % 6).toNat : ℕ) : ℤ) = N - 6 * (N / 6) := by omega
    exact_mod_cast this
  have e : cos (φ + ((N % 6).toNat : ℕ) * (π / 3)) = -cos (π - φ - N * (π / 3)) := by
    rw [← Real.cos_pi_sub, ← Real.cos_add_int_mul_two_pi _ (N / 6), c]
    congr 1; ring
  rw [e, neg_le_neg_iff, ← Real.cos_pi_div_six, ← Real.cos_abs (π - φ - _)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) near

/-- For the start `30` degrees the smallest of the cosines is `-√3 / 2`. -/
lemma best (j : ℕ) : -(√3 / 2) ≤ cos (π / 6 + j * (π / 3)) := by
  have e := Real.cos_three_mul (π / 6 + j * (π / 3))
  rw [show 3 * (π / 6 + j * (π / 3)) = j * π + π / 2 by ring, Real.cos_add_pi_div_two,
    Real.sin_nat_mul_pi, neg_zero] at e
  set x := cos (π / 6 + j * (π / 3))
  have s := Real.sqrt_nonneg 3
  have s2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_contra! lt
  have : 3 / 4 < x ^ 2 := by nlinarith
  nlinarith

/-- `S² - 3 Σ` is half the sum of the squares of the differences. -/
lemma squares : S₁ A B C ^ 2 - 3 * S₂ A B C = 1 / 2 * ((1 / A.r - 1 / B.r) ^ 2 +
    (1 / B.r - 1 / C.r) ^ 2 + (1 / C.r - 1 / A.r) ^ 2) := by
  have a := A.pos.ne'
  have b := B.pos.ne'
  have c := C.pos.ne'
  rw [S₁, S₂]; field_simp; ring

lemma unequal_iff : √3 * √(S₂ A B C) < S₁ A B C ↔ ¬(A.r = B.r ∧ B.r = C.r) := by
  have s : 0 < S₁ A B C := by
    have := A.pos; have := B.pos; have := C.pos
    rw [S₁]; positivity
  rw [← Real.sqrt_mul (by norm_num), Real.sqrt_lt' s, ← sub_pos, squares, ← not_iff_not, not_not,
    not_lt]
  constructor
  · intro le
    have ab : 1 / A.r - 1 / B.r = 0 := by
      nlinarith [sq_nonneg (1 / A.r - 1 / B.r), sq_nonneg (1 / B.r - 1 / C.r),
        sq_nonneg (1 / C.r - 1 / A.r)]
    have bc : 1 / B.r - 1 / C.r = 0 := by
      nlinarith [sq_nonneg (1 / A.r - 1 / B.r), sq_nonneg (1 / B.r - 1 / C.r),
        sq_nonneg (1 / C.r - 1 / A.r)]
    exact ⟨by simpa using sub_eq_zero.mp ab, by simpa using sub_eq_zero.mp bc⟩
  · rintro ⟨ab, bc⟩
    rw [ab, bc]; simp

/-- geo.circles.ring-exists.proof. `Ring A B C S` are the conditions of geo.circles.six-balls on
`S 0, ..., S 6`; by that theorem `S 6 = S 0`, so that `S 0, ..., S 5` are the six balls. The angle of
60 degrees is `π / 3`. -/
theorem ring_exists (h : Three A B C) :
    -- (a)
    (∀ S : ℕ → Ball, Ring A B C S → ∃ φ : ℝ, ∀ j : ℕ, j ≤ 5 →
      1 / (S j).r = (1 / A.r + 1 / B.r + 1 / C.r) +
        2 * √(1 / (A.r * B.r) + 1 / (B.r * C.r) + 1 / (C.r * A.r)) * cos (φ + j * (π / 3))) ∧
    -- (b)
    ((∃ S : ℕ → Ball, Ring A B C S ∧ S 6 = S 0) ↔ ¬(A.r = B.r ∧ B.r = C.r)) := by
  refine ⟨fun S hS => curvatures h hS, ?_⟩
  rw [← unequal_iff]
  have s := Real.sqrt_pos.mpr (S₂_pos (A := A) (B := B) (C := C))
  constructor
  · rintro ⟨S, hS, -⟩
    obtain ⟨φ, e⟩ := curvatures h hS
    obtain ⟨j, hj, le⟩ := smallest φ
    have pos := one_div_pos.mpr (S j).pos
    rw [e j hj] at pos
    nlinarith
  · intro lt
    obtain ⟨f, g, fr⟩ := exists_frame h
    obtain ⟨S, hS⟩ := ring_of_pos h fr (π / 6) fun j => by nlinarith [best j]
    exact ⟨S, hS, (six_balls h hS).1⟩

end Arche.Lessons.Next.N10Circles.RingExists
end
