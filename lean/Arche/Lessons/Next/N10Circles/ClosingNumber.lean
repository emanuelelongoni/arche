import Arche.Lessons.CircleInversion.Steiner

/-! Certificate for `geo.circles.closing-number.proof`: which rings of beads between two circles
close is read off from a number that no inversion changes. Circles, beads and chains are those of
`geo.inversion.steiner`. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.ClosingNumber

open Complex OnePoint
open Arche.Lessons.CircleInversion
open Shared Touching Coaxal Steiner

/-- The number `g = (R² + r² - δ²) / (2 R r)` of two circles. -/
def number (K L : Circ) : ℝ := (K.2 ^ 2 + L.2 ^ 2 - ‖K.1 - L.1‖ ^ 2) / (2 * K.2 * L.2)

/-! ### Step 1 -/

/-- The closed disc of `L` lies in the open disc of `K`: this says `δ + r < R`. -/
lemma nested_iff {K L : Circ} : Nested K L ↔ 0 < K.2 ∧ 0 < L.2 ∧ ‖K.1 - L.1‖ + L.2 < K.2 := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    by_cases he : K.1 = L.1
    · rw [he, sub_self, norm_zero, zero_add]; exact concentric_lt h he
    -- the point of `L` that is farthest from the centre of `K`
    have hd : 0 < ‖L.1 - K.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    have h0 : 0 ≤ L.2 / ‖L.1 - K.1‖ := div_nonneg h.2.1.le hd.le
    have m : L.1 + ((L.2 / ‖L.1 - K.1‖ : ℝ) : ℂ) * (L.1 - K.1) ∈ K.disc := h.2.2 (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg h0, div_mul_cancel₀ _ hd.ne'])
    rw [mem_ball_iff_norm, show L.1 + ((L.2 / ‖L.1 - K.1‖ : ℝ) : ℂ) * (L.1 - K.1) - K.1 =
      ((1 + L.2 / ‖L.1 - K.1‖ : ℝ) : ℂ) * (L.1 - K.1) by push_cast; ring, norm_mul, norm_real,
      Real.norm_of_nonneg (by linarith), add_mul, one_mul, div_mul_cancel₀ _ hd.ne'] at m
    rwa [norm_sub_rev]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, Metric.closedBall_subset_ball' ?_⟩
    rw [dist_eq_norm, norm_sub_rev]; linarith

lemma number_comm (K L : Circ) : number K L = number L K := by
  rw [number, number, norm_sub_rev]; congr 1 <;> ring

lemma one_lt_number {K L : Circ} (h : Nested K L) : 1 < number K L := by
  obtain ⟨h1, h2, h3⟩ := nested_iff.mp h
  have : ‖K.1 - L.1‖ ^ 2 < (K.2 - L.2) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (norm_nonneg _) two_ne_zero
  rw [number, one_lt_div (by positivity)]
  linarith

/-- The number is the inner product of the vectors with positive curvatures. -/
lemma number_eq_form {K L : Circ} (hK : 0 < K.2) (hL : 0 < L.2) :
    number K L = form (cv K) (cv L) := (form_vec _ _ hK.ne' hL.ne').symm

/-- An inversion that carries `K` and `L` to two circles, one inside the other, does not change the
number. -/
lemma number_inversion {C : Set Plane} {I : Plane → Plane} (hI : InversionIn C I)
    {K L K' L' : Circ} (h : Nested K L) (h' : Nested K' L' ∨ Nested L' K')
    (eK : I '' K.set = K'.set) (eL : I '' L.set = L'.set) : number K' L' = number K L := by
  have gen : GenCircle C := by
    rcases hI with ⟨c, r, hr, e, -⟩ | ⟨w, t, hw, e, -⟩
    · exact Or.inl ⟨c, r, hr, e⟩
    · exact Or.inr ⟨w, t, hw, e⟩
  obtain ⟨n, hn, rfl⟩ := exists_oriented gen
  rw [eq_invVec hn hI] at eK eL
  have pos : 0 < K'.2 ∧ 0 < L'.2 := h'.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.2.1, h.1⟩)
  have big : 1 < number K' L' :=
    h'.elim one_lt_number (fun h => by rw [number_comm]; exact one_lt_number h)
  have old := one_lt_number h
  -- the new vectors are the images of the old ones or their negatives
  have sign {b b' : Circ} (hb : 0 < b.2) (hb' : 0 < b'.2) (e : invVec n '' b.set = b'.set) :
      cv b' = sigma n (cv b) ∨ cv b' = -sigma n (cv b) := by
    rw [Circ.set, Circ.set, ← K_vec _ hb, ← K_vec _ hb', image_K hn] at e
    exact (K_eq_iff (sigma_oriented hn (vec_oriented _ hb.ne')) (vec_oriented _ hb'.ne')).mp e
  rw [number_eq_form pos.1 pos.2] at big ⊢
  rw [number_eq_form h.1 h.2.1] at old ⊢
  rcases sign h.1 pos.1 eK with e | e <;> rcases sign h.2.1 pos.2 eL with e' | e' <;>
    rw [e, e'] at big ⊢ <;>
    simp only [form_neg_left, form_neg_right, form_sigma hn, neg_neg] at big ⊢ <;> linarith

/-! ### Step 2: one centre -/

section Concentric
variable {a : ℂ} {R r : ℝ}

lemma number_concentric (hr : 0 < r) (hR : r < R) :
    number (a, R) (a, r) = (R / r + 1 / (R / r)) / 2 := by
  have := hr.trans hR
  simp only [number, sub_self, norm_zero]; field_simp; ring

lemma sine_number (hr : 0 < r) (hR : r < R) :
    ((R - r) / (R + r)) ^ 2 = (number (a, R) (a, r) - 1) / (number (a, R) (a, r) + 1) := by
  have hR0 := hr.trans hR
  have h1 : 0 < R + r := by linarith
  have h2 : R ^ 2 + r ^ 2 + 2 * R * r ≠ 0 := by positivity
  have e1 : number (a, R) (a, r) - 1 = (R - r) ^ 2 / (2 * R * r) := by
    rw [number_concentric hr hR]; field_simp; ring
  have e2 : number (a, R) (a, r) + 1 = (R + r) ^ 2 / (2 * R * r) := by
    rw [number_concentric hr hR]; field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ (by positivity), div_pow]

lemma tan_alpha (hr : 0 < r) (hR : r < R) :
    Real.tan (alpha R r) ^ 2 = (number (a, R) (a, r) - 1) / 2 := by
  obtain ⟨a0, a1, a2⟩ := alpha_spec hr hR
  have hc : 0 < Real.cos (alpha R r) := Real.cos_pos_of_mem_Ioo ⟨by linarith, a1⟩
  have hs := sine_number (a := a) hr hR
  have hg : 0 < number (a, R) (a, r) + 1 := by
    rw [number_concentric hr hR]; have := hr.trans hR; positivity
  rw [Real.tan_eq_sin_div_cos, div_pow, Real.cos_sq', a2, hs]
  field_simp
  ring

/-- Two angles between `0` and `π / 2` are equal if the squares of their tangents are. -/
lemma tan_sq_inj {x y : ℝ} (x0 : 0 < x) (x1 : x < Real.pi / 2) (y0 : 0 < y)
    (y1 : y < Real.pi / 2) (h : Real.tan x ^ 2 = Real.tan y ^ 2) : x = y :=
  Real.injOn_tan ⟨by linarith, x1⟩ ⟨by linarith, y1⟩
    ((pow_left_inj₀ (Real.tan_pos_of_pos_of_lt_pi_div_two x0 x1).le
      (Real.tan_pos_of_pos_of_lt_pi_div_two y0 y1).le two_ne_zero).mp h)

lemma angle_range {n : ℕ} (hn : 1 ≤ n) {q : ℤ} (q0 : 0 < q) (q1 : (q : ℝ) < n / 2) :
    0 < Real.pi * q / n ∧ Real.pi * q / n < Real.pi / 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  have := Real.pi_pos
  exact ⟨by positivity, by rw [div_lt_iff₀ n0]; nlinarith⟩

lemma closing_concentric (hr : 0 < r) (hR : r < R) {n : ℕ} (hn : 1 ≤ n) {B : ℕ → Circ}
    (hB : Chain (a, R) (a, r) B) : B n = B 0 ↔ ∃ q : ℤ, 0 < q ∧ (q : ℝ) < n / 2 ∧
      number (a, R) (a, r) = 1 + 2 * Real.tan (Real.pi * q / n) ^ 2 := by
  obtain ⟨a0, a1, a2⟩ := alpha_spec hr hR
  have nested : Nested (a, R) (a, r) := nested_iff.mpr ⟨hr.trans hR, hr, by simpa using hR⟩
  rw [(steiner nested).2.2 rfl n hn B hB]
  refine exists_congr fun q => and_congr_right fun q0 => and_congr_right fun q1 => ?_
  obtain ⟨b0, b1⟩ := angle_range hn q0 q1
  have t := tan_alpha (a := a) hr hR
  constructor
  · intro h
    have e : Real.pi * q / n = alpha R r :=
      Real.injOn_sin ⟨by linarith, b1.le⟩ ⟨by linarith, a1.le⟩ (h.trans a2.symm)
    rw [e, t]; ring
  · intro h
    rw [tan_sq_inj b0 b1 a0 a1 (by rw [t, h]; ring)]; exact a2

end Concentric

/-! ### Step 3: the general case -/

/-- Two open discs are disjoint if and only if the interiors of the vectors are. -/
lemma disjoint_disc {b b' : Circ} (hb : 0 < b.2) (hb' : 0 < b'.2) :
    Disjoint b.disc b'.disc ↔ Disjoint (D (cv b)) (D (cv b')) := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h z h1 h2
    induction z using OnePoint.rec with
    | infty => exact infty_notMem_D_vec _ hb h1
    | coe x =>
      exact h (mem_ball_iff_norm.mpr ((mem_D_vec_coe _ _ hb).mp h1))
        (mem_ball_iff_norm.mpr ((mem_D_vec_coe _ _ hb').mp h2))
  · intro h x h1 h2
    exact h ((mem_D_vec_coe _ x hb).mpr (mem_ball_iff_norm.mp h1))
      ((mem_D_vec_coe _ x hb').mpr (mem_ball_iff_norm.mp h2))

/-- An inversion `I` whose centre is outside carries chains to chains. It does not change which
beads are equal and which open discs are disjoint. -/
lemma chain_move {K L : Circ} (h : Nested K L) {c : ℂ} (hc : K.2 < ‖c - K.1‖)
    (hL : L.2 < ‖c - L.1‖) (h' : Nested (move c K) (move c L)) {B : ℕ → Circ}
    (hB : Chain K L B) : Chain (move c K) (move c L) (fun j => move c (B j)) ∧
      ∀ i j, (move c (B i) = move c (B j) ↔ B i = B j) ∧
        (Disjoint (move c (B i)).disc (move c (B j)).disc ↔ Disjoint (B i).disc (B j).disc) := by
  have bead (j : ℕ) : Bead K L (B j) := (hB.1 j).1
  have spec (j : ℕ) := move_spec (bead j).1 (bead_outside h hc (bead j))
  have inj (i j : ℕ) : move c (B i) = move c (B j) ↔ B i = B j :=
    ⟨fun e => by rw [← (spec i).2.2.2.1, e, (spec j).2.2.2.1], fun e => by rw [e]⟩
  refine ⟨⟨fun j => neighbours_move h hc hL h' (hB.1 j), fun j hj e =>
    hB.2 j hj ((inj _ _).mp e)⟩, fun i j => ⟨inj i j, ?_⟩⟩
  rw [disjoint_disc (spec i).2.1 (spec j).2.1, disjoint_disc (bead i).1 (bead j).1,
    ← (spec i).2.2.2.2.2, ← (spec j).2.2.2.2.2,
    Set.disjoint_image_iff (invVec_invol (unitAt_oriented c)).injective]

/-- Every pair can be replaced by a pair with one centre and the same number. The chains of the one
pair correspond to chains of the other. -/
lemma one_centre {K L : Circ} (h : Nested K L) : ∃ (a : ℂ) (R r : ℝ) (m : Circ → Circ),
    0 < r ∧ r < R ∧ number (a, R) (a, r) = number K L ∧
    (∀ B, Chain K L B → Chain (a, R) (a, r) (fun j => m (B j)) ∧
      ∀ i j, (m (B i) = m (B j) ↔ B i = B j) ∧
        (Disjoint (m (B i)).disc (m (B j)).disc ↔ Disjoint (B i).disc (B j).disc)) ∧
    ∀ B, Chain (a, R) (a, r) B → ∃ B', Chain K L B' := by
  by_cases he : K.1 = L.1
  · have e : ((K.1, L.2) : Circ) = L := by rw [he]
    refine ⟨K.1, K.2, L.2, id, h.2.1, concentric_lt h he, ?_, ?_, ?_⟩ <;> rw [e]
    · exact fun B hB => ⟨hB, fun i j => ⟨Iff.rfl, Iff.rfl⟩⟩
    · exact fun B hB => ⟨B, hB⟩
  obtain ⟨c, hc, e⟩ := exists_centre h he
  obtain ⟨hL, h'⟩ := nested_move h hc e
  obtain ⟨-, -, hc', kk, iK, -⟩ := move_spec h.1 hc
  obtain ⟨-, -, hL', ll, iL, -⟩ := move_spec h.2.1 hL
  have e' : (((move c K).1, (move c L).2) : Circ) = move c L := Prod.ext e rfl
  refine ⟨(move c K).1, (move c K).2, (move c L).2, move c, h'.2.1, concentric_lt h' e,
    ?_, ?_, ?_⟩ <;> rw [e']
  · exact number_inversion (invVec_in (unitAt_oriented c)) h (Or.inl h') iK iL
  · exact fun B hB => chain_move h hc hL h' hB
  · intro B hB
    have := (chain_move h' hc' hL' (by rw [kk, ll]; exact h) hB).1
    rw [kk, ll] at this
    exact ⟨_, this⟩

/-- There are chains, so that the theorem speaks about something. -/
lemma exists_chain {K L : Circ} (h : Nested K L) : ∃ B, Chain K L B := by
  obtain ⟨a, R, r, m, hr, hR, -, -, back⟩ := one_centre h
  have nested : Nested (a, R) (a, r) := nested_iff.mpr ⟨hr.trans hR, hr, by simpa using hR⟩
  have nb := (neighbours_concentric (a := a) hr hR 0 _).mpr (Or.inl rfl)
  obtain ⟨B, ⟨hB, -⟩, -⟩ := (steiner nested).1.2 _ _ nb
  exact back B hB

/-- `geo.circles.closing-number.proof`. -/
theorem closing_number {K L : Circ} (h : Nested K L) :
    1 < number K L ∧
    (∀ n : ℕ, 1 ≤ n → ∀ B, Chain K L B → (B n = B 0 ↔ ∃ q : ℤ, 0 < q ∧ (q : ℝ) < n / 2 ∧
      number K L = 1 + 2 * Real.tan (Real.pi * q / n) ^ 2)) ∧
    (∀ (n : ℕ) (q : ℤ), number K L = 1 + 2 * Real.tan (Real.pi * q / n) ^ 2 ↔
      (K.2 - L.2) ^ 2 - ‖K.1 - L.1‖ ^ 2 = 4 * K.2 * L.2 * Real.tan (Real.pi * q / n) ^ 2) ∧
    ∃ B, Chain K L B := by
  refine ⟨one_lt_number h, fun n hn B hB => ?_, fun n q => ?_, exists_chain h⟩
  · obtain ⟨a, R, r, m, hr, hR, e, fwd, -⟩ := one_centre h
    obtain ⟨hB', same⟩ := fwd B hB
    rw [← e, ← closing_concentric hr hR hn hB', (same n 0).1]
  · have h1 := h.1
    have h2 := h.2.1
    rw [number, div_eq_iff (by positivity)]
    constructor <;> intro h <;> linarith

/-! ### The numbers in the remarks -/

lemma tan_sq_three : Real.tan (Real.pi / 3) ^ 2 = 3 := by
  rw [Real.tan_pi_div_three, Real.sq_sqrt (by norm_num)]

lemma tan_sq_six : Real.tan (Real.pi / 6) ^ 2 = 1 / 3 := by
  rw [Real.tan_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The remarks of `geo.circles.closing-number.proof`: the numbers for `q = 1` and three, four and
six beads, and three pairs of circles that have them. -/
theorem examples :
    (1 + 2 * Real.tan (Real.pi / 3) ^ 2 = 7 ∧ 1 + 2 * Real.tan (Real.pi / 4) ^ 2 = 3 ∧
      1 + 2 * Real.tan (Real.pi / 6) ^ 2 = 5 / 3) ∧
    ∀ K L : Circ, (K.2 = 15 → L.2 = 1 → ‖K.1 - L.1‖ = 4 → Nested K L ∧ number K L = 7) ∧
      (K.2 = 6 → L.2 = 1 → ‖K.1 - L.1‖ = 1 → Nested K L ∧ number K L = 3) ∧
      (K.2 = 10 → L.2 = 3 → ‖K.1 - L.1‖ = 3 → Nested K L ∧ number K L = 5 / 3) := by
  refine ⟨⟨by rw [tan_sq_three]; norm_num, by rw [Real.tan_pi_div_four]; norm_num,
    by rw [tan_sq_six]; norm_num⟩, fun K L => ⟨?_, ?_, ?_⟩⟩ <;>
  · intro h1 h2 h3
    rw [nested_iff, number, h1, h2, h3]
    norm_num

end Arche.Lessons.Next.N10Circles.ClosingNumber
end
