import Arche.Lessons.Astra.NtRemaindersNumbers1.Shared

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Positive
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared


variable {P : Form} {g : Numbering}

/-- A negative leading coefficient would give negative values far along
the ray. -/
theorem ray_nonneg (h : Fits P g) (u v : ℕ) : 0 ≤ P.Q u v := by
  by_contra! neg
  obtain ⟨t,ht⟩ := exists_nat_gt ((|P.L u v| + P.f) / (-P.Q u v))
  have pf := h.nonneg
  have pos : 0 < (t : ℝ) := lt_of_le_of_lt (div_nonneg (add_nonneg (abs_nonneg _) pf) (by linarith)) ht
  have one : (1 : ℝ) ≤ t := by exact_mod_cast (Nat.one_le_of_lt (Nat.cast_pos.mp pos))
  have lt := (div_lt_iff₀ (by linarith : 0 < -P.Q u v)).mp ht
  have e := h (t*u) (t*v)
  push_cast at e
  rw [ray] at e
  have z : 0 ≤ (g (t*u,t*v) : ℝ) := by positivity
  nlinarith only [z,e,mul_lt_mul_of_pos_right lt pos,
    mul_le_mul_of_nonneg_right (le_abs_self (P.L u v)) pos.le,
    mul_le_mul_of_nonneg_left one pf]

/-- On a nonzero flat ray the linear coefficient is a positive integer. -/
theorem slope (h : Fits P g) (u v : ℕ) (nz : 0 < u+v) (flat : P.Q u v = 0) :
    ∃ w : ℕ, 0 < w ∧ P.L u v = w := by
  have e := h u v
  rw [Form.val, flat,zero_add,← h.zero] at e
  have pos : 0 < P.L u v := by
    rcases lt_trichotomy (P.L u v) 0 with lt | eq | gt
    · obtain ⟨t,ht⟩ := exists_nat_gt (P.f / (-P.L u v))
      have low := (div_lt_iff₀ (by linarith : 0 < -P.L u v)).mp ht
      have E := h (t*u) (t*v)
      push_cast at E
      rw [ray,flat,zero_mul] at E
      linarith [show (0:ℝ) ≤ g (t*u,t*v) by positivity]
    · rw [eq,zero_add] at e
      have he := g.injective (Nat.cast_injective (R := ℝ) e)
      simp only [Prod.mk.injEq] at he
      omega
    · exact gt
  have n : g (0,0) < g (u,v) := Nat.cast_lt (α := ℝ) |>.mp (by linarith)
  exact ⟨g (u,v)-g (0,0),by omega, by rw [Nat.cast_sub n.le]; linarith⟩

/-- Compare the arithmetic progression on the ray with a large even
multiple of a transverse axis. Injectivity alone ensures that a multiple
with value larger than the constant term exists. This also handles a
vanishing quadratic part. -/
theorem no_flat (h : Fits P g) (u v : ℕ) (pv : 0 < v) (flat : P.Q u v = 0) : False := by
  obtain ⟨w,pw,hw⟩ := slope h u v (by omega) flat
  let z := fun n : ℕ => g (2*w*n,0)
  have zinj : Injective z := by
    intro i j e
    have eq : 2*w*i = 2*w*j := congrArg Prod.fst (g.injective e)
    exact Nat.eq_of_mul_eq_mul_left (by positivity) eq
  obtain ⟨_,⟨n,rfl⟩,high⟩ := (Set.infinite_range_of_injective zinj).exists_gt (g (0,0))
  let s := h.data
  let k : ℤ := 2*s.A*w*n^2 + s.D*n
  have hk : (z n : ℝ) = (w : ℝ)*k + P.f := by
    unfold z k
    rw [h _ _]
    push_cast
    rw [s.a,s.d]
    unfold Form.val Form.Q Form.L
    ring
  have pos : (0:ℝ) < k := by
    have hlt : (g (0,0) : ℝ) < z n := by exact_mod_cast high
    rw [h.zero,hk] at hlt
    exact pos_of_mul_pos_right (by linarith : (0:ℝ) < (w:ℝ)*k) (by positivity)
  have ki : 0 < k := by exact_mod_cast pos
  let m := k.toNat
  have hm : (m : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg ki.le
  have eq : z n = g (m*u,m*v) := by
    apply Nat.cast_injective (R := ℝ)
    rw [hk,h _ _]
    push_cast
    rw [ray, flat, hw,hm]
    ring
  have hard : 0 = m*v := congrArg Prod.snd (g.injective eq)
  have pm : 0 < m := by unfold m; omega
  exact (Nat.mul_pos pm pv).ne hard

theorem on_grid (h : Fits P g) (u v : ℕ) (nz : 0 < u+v) : 0 < P.Q u v := by
  refine lt_of_le_of_ne (ray_nonneg h u v) ?_
  intro e
  by_cases hv : 0 < v
  · exact no_flat h u v hv e.symm
  · apply no_flat h.swap v u (by omega)
    rw [e]
    unfold Form.Q Form.swap
    ring
/-- Complete the square at the possible interior minimum. Its slope is
rational, so for negative b the grid already tests the minimizing ray. -/
theorem positive (h : Fits P g) : Positive P := by
  have ha : 0 < P.a := by simpa [Form.Q] using on_grid h 1 0 (by decide)
  have hc : 0 < P.c := by simpa [Form.Q] using on_grid h 0 1 (by decide)
  intro x y hx hy nz
  rcases eq_or_lt_of_le hx with e | px
  · subst x
    have py : 0 < y := by simpa using nz
    simp only [Form.Q, zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add]
    positivity
  rcases le_or_gt 0 P.b with hb | hb
  · unfold Form.Q
    positivity
  let s := h.data
  have pc : 0 < s.C := by exact_mod_cast (show (0:ℝ) < s.C by rwa [s.c])
  have pb : 0 < -s.B := by exact_mod_cast (show (0:ℝ) < -s.B by rw [s.b]; linarith)
  have c : (s.C.toNat : ℝ) = P.c :=
    (show (s.C.toNat : ℝ) = s.C by exact_mod_cast Int.toNat_of_nonneg pc.le).trans s.c
  have b : ((-s.B).toNat : ℝ) = -P.b := by
    have : ((-s.B).toNat : ℝ) = -s.B := by exact_mod_cast Int.toNat_of_nonneg pb.le
    rwa [s.b] at this
  have pos := on_grid h s.C.toNat (-s.B).toNat
    (by omega)
  rw [c,b,Form.Q] at pos
  have D : 0 < P.a * P.c - P.b ^ 2 := by
    apply pos_of_mul_pos_right _ hc.le
    linarith
  have eq : 2*P.c * P.Q x y =
      (P.c*y + P.b*x)^2 + (P.a*P.c-P.b^2)*x^2 := by unfold Form.Q; ring
  exact pos_of_mul_pos_right (by rw [eq]; positivity : 0 < 2*P.c * P.Q x y) (by positivity)

/-- The positive minimum on the unit segment of the quadrant. -/
theorem coercive (pos : Positive P) :
    ∃ k : ℝ, 0 < k ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → k*(x+y)^2 ≤ P.Q x y := by
  have cont : Continuous (fun t : ℝ => P.Q t (1-t)) := by unfold Form.Q; fun_prop
  obtain ⟨t,ht,least⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) cont.continuousOn
  refine ⟨_,pos t (1-t) ht.1 (sub_nonneg.mpr ht.2) (by linarith),?_⟩
  intro x y hx hy
  by_cases z : x+y = 0
  · have : x = 0 := by linarith
    have : y = 0 := by linarith
    subst x y
    simp [Form.Q]
  have hxy : 0 < x+y := lt_of_le_of_ne (by linarith) (Ne.symm z)
  have hm := least (show x/(x+y) ∈ Set.Icc (0:ℝ) 1 from
    ⟨by positivity, (div_le_one hxy).mpr (by linarith)⟩)
  refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (le_of_eq ?_)
  dsimp
  unfold Form.Q
  field_simp
  ring

/-- Uniform in the level: one can use t = ceil(sqrt n). -/
theorem bound (h : Fits P g) :
    ∃ C : ℕ, ∀ t x y : ℕ, 1 ≤ t → g (x,y) ≤ t^2 → x+y ≤ C*t := by
  obtain ⟨k,pk,lower⟩ := coercive (positive h)
  let l := |P.d|+|P.e|
  obtain ⟨C,c⟩ := exists_nat_gt (max 1 ((l+1)/k))
  obtain ⟨pc,cl⟩ := max_lt_iff.mp c
  rw [div_lt_iff₀ pk] at cl
  refine ⟨C,?_⟩
  intro t x y ht le
  have tt : (1:ℝ) ≤ t := by exact_mod_cast ht
  have xx : 0 ≤ (x:ℝ) := by positivity
  have yy : 0 ≤ (y:ℝ) := by positivity
  have l1 : -l ≤ P.d := by unfold l; linarith [neg_abs_le P.d,abs_nonneg P.e]
  have l2 : -l ≤ P.e := by unfold l; linarith [neg_abs_le P.e,abs_nonneg P.d]
  have s : P.val x y ≤ (t:ℝ)^2 := by rw [← h x y]; exact_mod_cast le
  have z : k*((x:ℝ)+y)^2-l*((x:ℝ)+y) ≤ (t:ℝ)^2 := by
    unfold Form.val Form.L at s
    linarith only [s,lower x y xx yy,h.nonneg,mul_le_mul_of_nonneg_right l1 xx,
      mul_le_mul_of_nonneg_right l2 yy]
  by_contra! big
  have gt : (C:ℝ)*t < (x:ℝ)+y := by exact_mod_cast big
  have st : (t:ℝ) < (x:ℝ)+y := by nlinarith
  have pl : 0 ≤ l := by unfold l; positivity
  have lt : l + (t:ℝ) < k*((x:ℝ)+y) := by
    nlinarith only [mul_lt_mul_of_pos_right cl (show 0 < (t:ℝ) by linarith),
      mul_lt_mul_of_pos_left gt pk, mul_le_mul_of_nonneg_left tt pl]
  nlinarith only [z, mul_lt_mul_of_pos_right lt (show 0 < (x:ℝ)+y by linarith),
    mul_lt_mul_of_pos_left st (show 0 < (t:ℝ) by linarith)]

end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Positive

