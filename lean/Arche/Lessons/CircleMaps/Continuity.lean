import Arche.Lessons.CircleMaps.Shared

/-! The rotation number is monotone and continuous. -/

namespace Arche.Lessons.CircleMaps.Continuity
open Set Filter Topology Function Shared
noncomputable section

/-- Step 1: an inequality at one point is repeated by the powers. -/
lemma climbAt (L : Lift) {x : ℝ} {p : ℤ} (h : x + p ≤ L x) : (p:ℝ) ≤ L.rho := by
  apply L.le_rho (x := x)
  intro n
  suffices x + n * (p:ℝ) ≤ L^[n] x by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have := L.strictMono.monotone ih
    rw [← Int.cast_natCast n (R := ℝ), ← Int.cast_mul, L.map_add_int] at this
    push_cast at *
    linarith

lemma fallAt (L : Lift) {x : ℝ} {p : ℤ} (h : L x ≤ x + p) : L.rho ≤ p := by
  apply L.rho_le (x := x)
  intro n
  suffices L^[n] x ≤ x + n * (p:ℝ) by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have := L.strictMono.monotone ih
    rw [← Int.cast_natCast n (R := ℝ), ← Int.cast_mul, L.map_add_int] at this
    push_cast at *
    linarith

/-- A lift that moves every point by at least `c`. -/
lemma climb (L : Lift) {c : ℝ} (h : ∀ x, x + c ≤ L x) : c ≤ L.rho := by
  apply L.le_rho (x := 0)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have := h (L^[n] 0)
    push_cast
    linarith

lemma fall (L : Lift) {c : ℝ} (h : ∀ x, L x ≤ x + c) : L.rho ≤ c := by
  apply L.rho_le (x := 0)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have := h (L^[n] 0)
    push_cast
    linarith

/-- Step 1, for the lift `L = F^q`. -/
lemma above (L : Lift) (p : ℤ) : (p:ℝ) < L.rho ↔ ∀ x, x + p < L x := by
  constructor
  · intro h x
    by_contra! no
    exact h.not_ge (fallAt L no)
  · intro h
    obtain ⟨e,he,low⟩ := lower (d := fun x => L x - x - p)
      ((L.continuous.sub continuous_id).sub continuous_const) (fun x => by rw [L.map_add_one]; ring)
      (fun x => by linarith [h x])
    have := climb L (c := p + e) (fun x => by linarith [low x])
    linarith

lemma below (L : Lift) (p : ℤ) : L.rho < p ↔ ∀ x, L x < x + p := by
  constructor
  · intro h x
    by_contra! no
    exact h.not_ge (climbAt L no)
  · intro h
    obtain ⟨e,he,low⟩ := lower (d := fun x => x + p - L x)
      ((continuous_id.add continuous_const).sub L.continuous) (fun x => by rw [L.map_add_one]; ring)
      (fun x => by linarith [h x])
    have := fall L (c := p - e) (fun x => by linarith [low x])
    linarith

/-- Part (a). -/
lemma fractions (F : Lift) (q : ℕ) (p : ℤ) (hq : 1 ≤ q) :
    (p / (q:ℝ) < F.rho ↔ ∀ x, x + p < F^[q] x) ∧
    (F.rho < p / (q:ℝ) ↔ ∀ x, F^[q] x < x + p) := by
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  have a := above (F ^ q) p
  have b := below (F ^ q) p
  rw [F.rho_pow, F.coe_pow] at a b
  exact ⟨by rw [div_lt_iff₀' pos, a], by rw [lt_div_iff₀' pos, b]⟩

/-- Step 2: iterates of two maps are compared by induction. -/
lemma compare {F G : Lift} (h : ∀ x, F x ≤ G x) (n : ℕ) (x : ℝ) : F^[n] x ≤ G^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact (F.strictMono.monotone ih).trans (h _)

lemma monotone {F G : Lift} (h : ∀ x, F x ≤ G x) : F.rho ≤ G.rho :=
  le_of_tendsto_of_tendsto' (F.rho_limit 0) (G.rho_limit 0) fun n =>
    div_le_div_of_nonneg_right (sub_le_sub_right (compare h n 0) 0) (by positivity)

lemma strict {F G : Lift} (h : ∀ x, F x < G x) (irr : Irrational F.rho) : F.rho < G.rho := by
  obtain ⟨d,hd,low⟩ := lower (d := fun x => G x - F x) (G.continuous.sub F.continuous)
    (fun x => by rw [F.map_add_one, G.map_add_one]; ring) (fun x => sub_pos.mpr (h x))
  obtain ⟨n,p,hn,h1,h2⟩ := Approximation.Kronecker.smallSteps irr (neg_lt_zero.mpr hd)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hn)
  have hq : 1 ≤ q := by exact_mod_cast hn
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  rw [Int.cast_natCast] at h1 h2
  have ex : ∃ x, x + p - d < F^[q] x := by
    by_contra! no
    have := fall (F ^ q) (c := p - d) (fun x => by rw [F.pow_apply]; linarith [no x])
    rw [F.rho_pow] at this
    linarith
  obtain ⟨x,hx⟩ := ex
  have key : x + p ≤ (G ^ q) x := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hq
    rw [G.pow_apply, iterate_succ_apply']
    rw [iterate_succ_apply'] at hx
    have a := G.strictMono.monotone (compare (fun y => (h y).le) r x)
    have b := low (F^[r] x)
    linarith
  have := climbAt (G ^ q) key
  rw [G.rho_pow] at this
  exact lt_of_mul_lt_mul_left (by linarith : (q:ℝ) * F.rho < q * G.rho) pos.le

/-- A lift is uniformly continuous. -/
lemma uniform (F : Lift) {e : ℝ} (he : 0 < e) :
    ∃ d > 0, ∀ x y, |x - y| < d → |F x - F y| < e := by
  have uc := isCompact_Icc (a := (-1:ℝ)) (b := 2) |>.uniformContinuousOn_of_continuous
    F.continuous.continuousOn
  obtain ⟨d,hd,H⟩ := Metric.uniformContinuousOn_iff.mp uc e he
  refine ⟨min d 1, by positivity, fun x y h => ?_⟩
  have h1 := h.trans_le (min_le_left _ _)
  obtain ⟨h2,h3⟩ := abs_lt.mp (h.trans_le (min_le_right _ _))
  have := H (x + (-⌊x⌋ : ℤ)) (by push_cast; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x])
    (y + (-⌊x⌋ : ℤ)) (by push_cast; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x])
    (by rw [Real.dist_eq]; simpa using h1)
  rw [Real.dist_eq, F.map_add_int, F.map_add_int] at this
  simpa using this

/-- Step 3: an iterate depends continuously on the map. -/
lemma near (F : Lift) (n : ℕ) : ∀ e > 0, ∃ d > 0, ∀ G : Lift, (∀ x, |G x - F x| < d) →
    ∀ x, |G^[n] x - F^[n] x| < e := by
  induction n with
  | zero => exact fun e he => ⟨1, one_pos, fun G _ x => by simpa using he⟩
  | succ n ih =>
    intro e he
    obtain ⟨a,ha,A⟩ := uniform F (half_pos he)
    obtain ⟨d,hd,D⟩ := ih a ha
    refine ⟨min d (e/2), by positivity, fun G hG x => ?_⟩
    rw [iterate_succ_apply', iterate_succ_apply']
    have h1 := (hG (G^[n] x)).trans_le (min_le_right _ _)
    have h2 := A _ _ (D G (fun y => (hG y).trans_le (min_le_left _ _)) x)
    have := abs_sub_le (G (G^[n] x)) (F (G^[n] x)) (F (F^[n] x))
    linarith

lemma continuous (F : Lift) (e : ℝ) (he : 0 < e) :
    ∃ d > 0, ∀ G : Lift, (∀ x, |G x - F x| < d) → |G.rho - F.rho| < e := by
  obtain ⟨u,u1,u2⟩ := exists_rat_btwn (sub_lt_self F.rho he)
  obtain ⟨v,v1,v2⟩ := exists_rat_btwn (lt_add_of_pos_right F.rho he)
  rw [Rat.cast_def] at u1 u2 v1 v2
  have a := (fractions F u.den u.num u.pos).1.mp u2
  have b := (fractions F v.den v.num v.pos).2.mp v1
  have ci (n : ℕ) : Continuous F^[n] := F.continuous.iterate n
  have per (n : ℕ) (x : ℝ) : F^[n] (x+1) = F^[n] x + 1 := by
    rw [← F.coe_pow, Lift.map_add_one]
  obtain ⟨s,hs,S⟩ := lower (d := fun x => F^[u.den] x - x - u.num)
    (((ci _).sub continuous_id).sub continuous_const) (fun x => by rw [per]; ring)
    (fun x => by linarith [a x])
  obtain ⟨t,ht,T⟩ := lower (d := fun x => x + v.num - F^[v.den] x)
    ((continuous_id.add continuous_const).sub (ci _)) (fun x => by rw [per]; ring)
    (fun x => by linarith [b x])
  obtain ⟨d1,p1,D1⟩ := near F u.den s hs
  obtain ⟨d2,p2,D2⟩ := near F v.den t ht
  refine ⟨min d1 d2, by positivity, fun G hG => ?_⟩
  have g1 := (fractions G u.den u.num u.pos).1.mpr fun x => by
    have := (abs_lt.mp (D1 G (fun y => (hG y).trans_le (min_le_left _ _)) x)).1
    linarith [S x]
  have g2 := (fractions G v.den v.num v.pos).2.mpr fun x => by
    have := (abs_lt.mp (D2 G (fun y => (hG y).trans_le (min_le_right _ _)) x)).2
    linarith [T x]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `h(x) - x` is bounded for a nondecreasing `h` with `h(x+1) = h(x)+1`. -/
lemma bounded {h : ℝ → ℝ} (m : Monotone h) (p : ∀ x, h (x+1) = h x + 1) (x : ℝ) :
    |h x - x - h 0| ≤ 1 := by
  have P : Periodic (fun x => h x - x) 1 := fun x => by simp only [p]; ring
  have e := P.sub_int_mul_eq (x := x) ⌊x⌋
  rw [mul_one] at e
  change h (Int.fract x) - Int.fract x = h x - x at e
  have a := m (Int.fract_nonneg x)
  have b := m (Int.fract_lt_one x).le
  have c := p 0
  rw [zero_add] at c
  have := Int.fract_nonneg x
  have := Int.fract_lt_one x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Step 4: a change of variable keeps the rotation number. -/
lemma change {F G : Lift} {h : ℝ → ℝ} (m : Monotone h) (p : ∀ x, h (x+1) = h x + 1)
    (s : ∀ x, h (F x) = G (h x)) : F.rho = G.rho := by
  have it (n : ℕ) : h (F^[n] 0) = G^[n] (h 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', s, ih, iterate_succ_apply']
  symm
  apply G.rho_unique (x := h 0)
  apply (F.rho_limit 0).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← it]
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert bounded m p (F^[n] 0) using 2
  ring

/-- top.circle-maps.continuity.proof -/
theorem continuity (F G : Lift) :
    (∀ (q : ℕ) (p : ℤ), 1 ≤ q →
      ((p / (q:ℝ) < F.rho ↔ ∀ x, x + p < F^[q] x) ∧
       (F.rho < p / (q:ℝ) ↔ ∀ x, F^[q] x < x + p))) ∧
    ((∀ x, F x ≤ G x) → F.rho ≤ G.rho) ∧
    ((∀ x, F x < G x) → Irrational F.rho → F.rho < G.rho) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ G : Lift, (∀ x, |G x - F x| < δ) → |G.rho - F.rho| < ε) ∧
    (∀ h : ℝ → ℝ, Monotone h → (∀ x, h (x+1) = h x + 1) → (∀ x, h (F x) = G (h x)) →
      F.rho = G.rho) :=
  ⟨fractions F, monotone, strict, continuous F, fun _ m p s => change m p s⟩

end
end Arche.Lessons.CircleMaps.Continuity
