import Arche.Lessons.SecondProofs.Crossing
import Mathlib.Analysis.Convex.PathConnected
noncomputable section
namespace Arche.Lessons.SecondProofs.FourPoints
open Set Board Complex
open scoped Real

/-- The point of the unit circle at the angle `θ`. -/
def circ (θ : ℝ) : ℂ := exp (θ * I)

lemma norm_circ (θ : ℝ) : ‖circ θ‖ = 1 := norm_exp_ofReal_mul_I θ
@[fun_prop] lemma continuous_circ : Continuous circ := by unfold circ; fun_prop
lemma circ_turn (θ : ℝ) : circ (θ + 2 * π) = circ θ := by
  unfold circ; push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]

/-- Four points of the circle in this order, counterclockwise: they have increasing angles
within one turn. -/
def Turn (a b c d : ℂ) : Prop := ∃ α β γ δ : ℝ, α < β ∧ β < γ ∧ γ < δ ∧ δ < α + 2 * π ∧
  a = circ α ∧ b = circ β ∧ c = circ γ ∧ d = circ δ
/-- Four points of the circle in this order, in one of the two directions. -/
def InOrder (a b c d : ℂ) : Prop := Turn a b c d ∨ Turn a d c b

/-- It runs from `0` to `1` with constant speed on `[l,r]` and is constant elsewhere. -/
def ramp (l r θ : ℝ) : ℝ := max 0 (min 1 ((θ - l) / (r - l)))
@[fun_prop] lemma continuous_ramp (l r : ℝ) : Continuous (ramp l r) := by unfold ramp; fun_prop
lemma ramp_before {l r θ : ℝ} (h : l < r) (hθ : θ ≤ l) : ramp l r θ = 0 := by
  have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hθ) (sub_pos.mpr h).le
  exact max_eq_left ((min_le_right _ _).trans this)
lemma ramp_after {l r θ : ℝ} (h : l < r) (hθ : r ≤ θ) : ramp l r θ = 1 := by
  have : 1 ≤ (θ - l) / (r - l) := (one_le_div (sub_pos.mpr h)).mpr (by linarith)
  unfold ramp; rw [min_eq_left this]; exact max_eq_right zero_le_one
lemma ramp_on {l r t : ℝ} (h : l < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ramp l r (l + t * (r - l)) = t := by
  have : (l + t * (r - l) - l) / (r - l) = t := by
    rw [add_sub_cancel_left, mul_div_assoc, div_self (sub_pos.mpr h).ne', mul_one]
  unfold ramp; rw [this, min_eq_right ht.2, max_eq_right ht.1]

/-- Four angles in one turn. -/
structure Angles where
  (α β γ δ : ℝ)
  ab : α < β
  bc : β < γ
  cd : γ < δ
  da : δ < α + 2 * π
variable (A : Angles)

/-- The map `k` from the circle to the boundary of the square, in terms of the angle: each of
the four arcs goes to a side with constant speed. -/
def kx (θ : ℝ) : ℝ := -1 + 2 * ramp A.α A.β θ - 2 * ramp A.γ A.δ θ
def ky (θ : ℝ) : ℝ := -1 + 2 * ramp A.β A.γ θ - 2 * ramp A.δ (A.α + 2 * π) θ
@[fun_prop] lemma continuous_kx : Continuous (kx A) := by unfold kx; fun_prop
@[fun_prop] lemma continuous_ky : Continuous (ky A) := by unfold ky; fun_prop

/-- `k` on the four arcs. -/
def Side (θ x y : ℝ) : Prop := ∃ t ∈ Icc (0 : ℝ) 1,
  (θ = A.α + t * (A.β - A.α) ∧ x = -1 + 2 * t ∧ y = -1) ∨
  (θ = A.β + t * (A.γ - A.β) ∧ x = 1 ∧ y = -1 + 2 * t) ∨
  (θ = A.γ + t * (A.δ - A.γ) ∧ x = 1 - 2 * t ∧ y = 1) ∨
  (θ = A.δ + t * (A.α + 2 * π - A.δ) ∧ x = -1 ∧ y = 1 - 2 * t)

lemma side_iff {θ x y : ℝ} (h : Side A θ x y) : x = kx A θ ∧ y = ky A θ := by
  obtain ⟨α, β, γ, δ, ab, bc, cd, da⟩ := A
  obtain ⟨t, ht, h⟩ := h
  have t0 := ht.1
  have t1 := ht.2
  simp only [kx, ky] at *
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have : α + t * (β - α) ≤ β := by nlinarith
    rw [ramp_on ab ht, ramp_before cd (by linarith), ramp_before bc this,
      ramp_before da (by linarith)]
    constructor <;> ring
  · have h1 : β + t * (γ - β) ≤ γ := by nlinarith
    have h2 : β ≤ β + t * (γ - β) := by nlinarith
    rw [ramp_on bc ht, ramp_after ab h2, ramp_before cd h1, ramp_before da (by linarith)]
    constructor <;> ring
  · have h1 : γ + t * (δ - γ) ≤ δ := by nlinarith
    have h2 : γ ≤ γ + t * (δ - γ) := by nlinarith
    rw [ramp_on cd ht, ramp_after ab (by linarith), ramp_after bc h2, ramp_before da h1]
    constructor <;> ring
  · have h2 : δ ≤ δ + t * (α + 2 * π - δ) := by nlinarith
    rw [ramp_on da ht, ramp_after ab (by linarith), ramp_after bc (by linarith),
      ramp_after cd h2]
    constructor <;> ring

lemma on_arc {l r θ : ℝ} (h : l < r) (h1 : l ≤ θ) (h2 : θ ≤ r) :
    ∃ t ∈ Icc (0 : ℝ) 1, θ = l + t * (r - l) := by
  have p := sub_pos.mpr h
  refine ⟨(θ - l) / (r - l), ⟨div_nonneg (by linarith) p.le, (div_le_one p).mpr (by linarith)⟩, ?_⟩
  rw [div_mul_cancel₀ _ p.ne']; ring

lemma side_exists {θ : ℝ} (h1 : A.α ≤ θ) (h2 : θ ≤ A.α + 2 * π) :
    Side A θ (kx A θ) (ky A θ) := by
  have key : ∃ x y, Side A θ x y := by
    rcases le_total θ A.β with h | h
    · obtain ⟨t, ht, e⟩ := on_arc A.ab h1 h
      exact ⟨_, _, t, ht, Or.inl ⟨e, rfl, rfl⟩⟩
    rcases le_total θ A.γ with h' | h'
    · obtain ⟨t, ht, e⟩ := on_arc A.bc h h'
      exact ⟨_, _, t, ht, Or.inr (Or.inl ⟨e, rfl, rfl⟩)⟩
    rcases le_total θ A.δ with h'' | h''
    · obtain ⟨t, ht, e⟩ := on_arc A.cd h' h''
      exact ⟨_, _, t, ht, Or.inr (Or.inr (Or.inl ⟨e, rfl, rfl⟩))⟩
    · obtain ⟨t, ht, e⟩ := on_arc A.da h'' h2
      exact ⟨_, _, t, ht, Or.inr (Or.inr (Or.inr ⟨e, rfl, rfl⟩))⟩
  obtain ⟨x, y, h⟩ := key
  obtain ⟨rfl, rfl⟩ := side_iff A h
  exact h

/-- `k` has its values on the boundary of the square. -/
lemma side_norm {θ x y : ℝ} (h : Side A θ x y) : max |x| |y| = 1 := by
  obtain ⟨t, ⟨t0, t1⟩, h⟩ := h
  have a : |-1 + 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have b : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [abs_neg, abs_one]; exact max_eq_right a
  · rw [abs_one]; exact max_eq_left a
  · rw [abs_one]; exact max_eq_right b
  · rw [abs_neg, abs_one]; exact max_eq_left b

/-- `k` is injective: two angles with the same value are equal or the two ends of the turn. -/
lemma side_injective {θ θ' x y : ℝ} (h : Side A θ x y) (h' : Side A θ' x y) :
    θ = θ' ∨ (θ = A.α ∧ θ' = A.α + 2 * π) ∨ (θ = A.α + 2 * π ∧ θ' = A.α) := by
  obtain ⟨t, ⟨t0, t1⟩, h⟩ := h
  obtain ⟨u, ⟨u0, u1⟩, h'⟩ := h'
  rcases h with ⟨rfl, e, f⟩ | ⟨rfl, e, f⟩ | ⟨rfl, e, f⟩ | ⟨rfl, e, f⟩ <;>
    rcases h' with ⟨rfl, e', f'⟩ | ⟨rfl, e', f'⟩ | ⟨rfl, e', f'⟩ | ⟨rfl, e', f'⟩ <;>
    first
    | (exfalso; linarith)
    | (obtain rfl : t = u := by linarith
       left; rfl)
    | (obtain rfl : t = 0 := by linarith
       obtain rfl : u = 1 := by linarith
       first
       | (left; ring1)
       | (right; left; constructor <;> ring1))
    | (obtain rfl : t = 1 := by linarith
       obtain rfl : u = 0 := by linarith
       first
       | (left; ring1)
       | (right; right; constructor <;> ring1))

/-- `k` reaches every point of the boundary of the square. -/
lemma side_surjective {x y : ℝ} (h : max |x| |y| = 1) :
    ∃ θ, A.α ≤ θ ∧ θ ≤ A.α + 2 * π ∧ Side A θ x y := by
  have hx := abs_le.mp ((le_max_left |x| |y|).trans h.le)
  have hy := abs_le.mp ((le_max_right |x| |y|).trans h.le)
  obtain ⟨α, β, γ, δ, ab, bc, cd, da⟩ := A
  have B : ∀ {l r t : ℝ}, l < r → 0 ≤ t → t ≤ 1 →
      l ≤ l + t * (r - l) ∧ l + t * (r - l) ≤ r := by
    intro l r t h h0 h1
    constructor <;> nlinarith
  have cases4 : y = -1 ∨ x = 1 ∨ y = 1 ∨ x = -1 := by
    rcases max_choice |x| |y| with e | e
    · rcases abs_choice x with a | a <;> rw [e, a] at h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · rcases abs_choice y with a | a <;> rw [e, a] at h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (by linarith)
  simp only [Side]
  rcases cases4 with rfl | rfl | rfl | rfl
  · obtain ⟨p, q⟩ := B (t := (x + 1) / 2) ab (by linarith) (by linarith)
    exact ⟨_, p, by linarith, (x + 1) / 2, ⟨by linarith, by linarith⟩,
      Or.inl ⟨rfl, by ring, rfl⟩⟩
  · obtain ⟨p, q⟩ := B (t := (y + 1) / 2) bc (by linarith) (by linarith)
    exact ⟨_, by linarith, by linarith, (y + 1) / 2, ⟨by linarith, by linarith⟩,
      Or.inr (Or.inl ⟨rfl, rfl, by ring⟩)⟩
  · obtain ⟨p, q⟩ := B (t := (1 - x) / 2) cd (by linarith) (by linarith)
    exact ⟨_, by linarith, by linarith, (1 - x) / 2, ⟨by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inl ⟨rfl, by ring, rfl⟩))⟩
  · obtain ⟨p, q⟩ := B (t := (1 - y) / 2) da (by linarith) (by linarith)
    exact ⟨_, by linarith, by linarith, (1 - y) / 2, ⟨by linarith, by linarith⟩,
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by ring⟩))⟩

/-- Pairs `(t, θ)` with `0 ≤ t ≤ 1` and an angle in one turn. -/
abbrev Polar := Icc (0 : ℝ) 1 × Icc A.α (A.α + 2 * π)
/-- The point `t z` of the disc, where `z` has the angle `θ`. -/
def toDisc (p : Polar A) : Disc := ⟨(p.1 : ℝ) * circ p.2, by
  rw [norm_mul, norm_circ, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
  exact p.1.2.2⟩
lemma scaled {t x y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : max |x| |y| = 1) :
    t * x ∈ Icc (-1 : ℝ) 1 ∧ t * y ∈ Icc (-1 : ℝ) 1 := by
  have key : ∀ x : ℝ, |x| ≤ 1 → t * x ∈ Icc (-1 : ℝ) 1 := fun x hx => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 hx).trans ht.2
  exact ⟨key x ((le_max_left _ _).trans h.le), key y ((le_max_right _ _).trans h.le)⟩
/-- The point `t k(z)` of the square. -/
def toSquare (p : Polar A) : J × J :=
  (⟨p.1 * kx A p.2, (scaled p.1.2 (side_norm A (side_exists A p.2.2.1 p.2.2.2))).1⟩,
   ⟨p.1 * ky A p.2, (scaled p.1.2 (side_norm A (side_exists A p.2.2.1 p.2.2.2))).2⟩)

lemma toDisc_continuous : Continuous (toDisc A) := by unfold toDisc; fun_prop
lemma toSquare_continuous : Continuous (toSquare A) := by unfold toSquare; fun_prop

lemma toDisc_surjective : Function.Surjective (toDisc A) := by
  intro z
  have h := toIcoMod_mem_Ico Real.two_pi_pos A.α (arg z.1)
  refine ⟨(⟨‖z.1‖, norm_nonneg _, z.2⟩, ⟨_, h.1, h.2.le⟩), Subtype.ext ?_⟩
  have e : circ (toIcoMod Real.two_pi_pos A.α (arg z.1)) = exp (arg z.1 * I) := by
    unfold circ
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨-toIcoDiv Real.two_pi_pos A.α (arg z.1), ?_⟩
    rw [toIcoMod, zsmul_eq_mul]; push_cast; ring
  simp only [toDisc, e]
  exact norm_mul_exp_arg_mul_I z.1

lemma toSquare_surjective : Function.Surjective (toSquare A) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have t0 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  have t1 : max |x| |y| ≤ 1 := max_le (abs_le.mpr hx) (abs_le.mpr hy)
  rcases t0.eq_or_lt with h | h
  · have a : x = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans h.ge)
    have b : y = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans h.ge)
    refine ⟨(⟨0, by simp⟩, ⟨A.α, le_rfl, by linarith [Real.pi_pos]⟩), ?_⟩
    ext <;> simp [toSquare, a, b]
  · have n1 : max (|x / (max |x| |y|)|) (|y / (max |x| |y|)|) = 1 := by
      rw [abs_div, abs_div, abs_of_pos h, max_div_div_right h.le, div_self h.ne']
    obtain ⟨θ, h1, h2, S⟩ := side_surjective A n1
    obtain ⟨e, f⟩ := side_iff A S
    refine ⟨(⟨_, h.le, t1⟩, ⟨θ, h1, h2⟩), ?_⟩
    ext
    · simp only [toSquare, ← e]; exact mul_div_cancel₀ _ h.ne'
    · simp only [toSquare, ← f]; exact mul_div_cancel₀ _ h.ne'

/-- Two pairs give the same point of the disc exactly if they give the same point of the
square. -/
def Same (p q : Polar A) : Prop := (p.1 : ℝ) = q.1 ∧ ((p.1 : ℝ) = 0 ∨ (p.2 : ℝ) = q.2 ∨
  ((p.2 : ℝ) = A.α ∧ (q.2 : ℝ) = A.α + 2 * π) ∨ ((p.2 : ℝ) = A.α + 2 * π ∧ (q.2 : ℝ) = A.α))

lemma disc_same (p q : Polar A) : toDisc A p = toDisc A q ↔ Same A p q := by
  obtain ⟨⟨t, t0, t1⟩, ⟨θ, h1, h2⟩⟩ := p
  obtain ⟨⟨u, u0, u1⟩, ⟨η, h3, h4⟩⟩ := q
  simp only [toDisc, Same, Subtype.mk.injEq]
  constructor
  · intro h
    have n := congrArg norm h
    simp only [norm_mul, norm_circ, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg t0,
      abs_of_nonneg u0] at n
    subst n
    refine ⟨rfl, ?_⟩
    rcases eq_or_ne t 0 with z | z
    · exact Or.inl z
    right
    have e := mul_left_cancel₀ (ofReal_ne_zero.mpr z) h
    unfold circ at e
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp e
    have hn : θ = η + n * (2 * π) := by
      have := congrArg im hn
      simpa using this
    have p := Real.pi_pos
    have l : (n : ℝ) < 2 := by by_contra! H; nlinarith
    have g : (-2 : ℝ) < n := by by_contra! H; nlinarith
    have l : n < 2 := by exact_mod_cast l
    have g : -2 < n := by exact_mod_cast g
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · right; left; push_cast at hn; constructor <;> linarith
    · left; simpa using hn
    · right; right; push_cast at hn; constructor <;> linarith
  · rintro ⟨rfl, rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp
    · rfl
    · rw [circ_turn]
    · rw [circ_turn]

lemma ends : kx A (A.α + 2 * π) = kx A A.α ∧ ky A (A.α + 2 * π) = ky A A.α := by
  have a := side_iff A (θ := A.α + 2 * π) (x := -1) (y := -1)
    ⟨1, by simp, Or.inr (Or.inr (Or.inr ⟨by ring, rfl, by ring⟩))⟩
  have b := side_iff A (θ := A.α) (x := -1) (y := -1)
    ⟨0, by simp, Or.inl ⟨by ring, by ring, rfl⟩⟩
  exact ⟨a.1.symm.trans b.1, a.2.symm.trans b.2⟩

lemma square_same (p q : Polar A) : toSquare A p = toSquare A q ↔ Same A p q := by
  obtain ⟨⟨t, t0, t1⟩, ⟨θ, h1, h2⟩⟩ := p
  obtain ⟨⟨u, u0, u1⟩, ⟨η, h3, h4⟩⟩ := q
  have S := side_exists A h1 h2
  have S' := side_exists A h3 h4
  simp only [toSquare, Same, Prod.mk.injEq, Subtype.mk.injEq]
  constructor
  · rintro ⟨e, f⟩
    have size : ∀ {t θ : ℝ}, 0 ≤ t → Side A θ (kx A θ) (ky A θ) →
        max |t * kx A θ| |t * ky A θ| = t := by
      intro t θ h S
      rw [abs_mul, abs_mul, abs_of_nonneg h, ← mul_max_of_nonneg _ _ h, side_norm A S, mul_one]
    have n : t = u := by rw [← size t0 S, e, f, size u0 S']
    subst n
    refine ⟨rfl, ?_⟩
    rcases eq_or_ne t 0 with z | z
    · exact Or.inl z
    right
    rw [← mul_left_cancel₀ z e, ← mul_left_cancel₀ z f] at S'
    exact side_injective A S S'
  · rintro ⟨rfl, rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp
    · exact ⟨rfl, rfl⟩
    · rw [(ends A).1, (ends A).2]; exact ⟨rfl, rfl⟩
    · rw [(ends A).1, (ends A).2]; exact ⟨rfl, rfl⟩

/-- The homeomorphism `h(tz) = t k(z)`. -/
lemma radial : ∃ h : Disc ≃ₜ J × J, ∀ p, h (toDisc A p) = toSquare A p := by
  let e : C(Polar A, Disc) := ⟨toDisc A, toDisc_continuous A⟩
  have quot : Topology.IsQuotientMap e :=
    .of_surjective_continuous (toDisc_surjective A) (toDisc_continuous A)
  let s : C(Polar A, J × J) := ⟨toSquare A, toSquare_continuous A⟩
  have fac : Function.FactorsThrough s e := fun p q h =>
    (square_same A p q).mpr ((disc_same A p q).mp h)
  let g : C(Disc, J × J) := quot.lift s fac
  have hg : ∀ p, g (toDisc A p) = toSquare A p := fun p =>
    DFunLike.congr_fun (quot.lift_comp s fac) p
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      obtain ⟨p, rfl⟩ := toDisc_surjective A x
      obtain ⟨q, rfl⟩ := toDisc_surjective A y
      rw [hg, hg] at h
      exact (disc_same A p q).mpr ((square_same A p q).mp h)
    · intro y
      obtain ⟨p, rfl⟩ := toSquare_surjective A y
      exact ⟨_, hg p⟩
  have : CompactSpace Disc := (toDisc_surjective A).compactSpace (toDisc_continuous A)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) g.continuous, hg⟩

/-- A point of the square by its coordinates. -/
def At (p : J × J) (x y : ℝ) : Prop := (p.1 : ℝ) = x ∧ (p.2 : ℝ) = y

lemma step1_turn {a b c d : Disc} (h : Turn a b c d) : ∃ h : Disc ≃ₜ J × J,
    At (h a) (-1) (-1) ∧ At (h b) 1 (-1) ∧ At (h c) 1 1 ∧ At (h d) (-1) 1 := by
  obtain ⟨α, β, γ, δ, ab, bc, cd, da, ea, eb, ec, ed⟩ := h
  let A : Angles := ⟨α, β, γ, δ, ab, bc, cd, da⟩
  obtain ⟨h, hh⟩ := radial A
  have key : ∀ (z : Disc) (θ x y : ℝ), α ≤ θ → θ ≤ α + 2 * π → z.1 = circ θ → Side A θ x y →
      At (h z) x y := by
    intro z θ x y h1 h2 e S
    have : z = toDisc A (⟨1, by simp⟩, ⟨θ, h1, h2⟩) := Subtype.ext (by simp [toDisc, e])
    rw [this, hh]
    obtain ⟨rfl, rfl⟩ := side_iff A S
    constructor <;> simp [toSquare]
  refine ⟨h, key a α _ _ (by linarith) (by linarith) ea ?_,
    key b β _ _ (by linarith) (by linarith) eb ?_,
    key c γ _ _ (by linarith) (by linarith) ec ?_, key d δ _ _ (by linarith) (by linarith) ed ?_⟩
  · exact ⟨0, by simp, Or.inl ⟨by simp [A], by ring, rfl⟩⟩
  · exact ⟨0, by simp, Or.inr (Or.inl ⟨by simp [A], rfl, by ring⟩)⟩
  · exact ⟨0, by simp, Or.inr (Or.inr (Or.inl ⟨by simp [A], by ring, rfl⟩))⟩
  · exact ⟨0, by simp, Or.inr (Or.inr (Or.inr ⟨by simp [A], rfl, by ring⟩))⟩

/-- The reflection of the disc in the real axis. -/
def mirror : Disc ≃ₜ Disc where
  toFun z := ⟨(starRingEnd ℂ) z.1, (norm_conj z.1).trans_le z.2⟩
  invFun z := ⟨(starRingEnd ℂ) z.1, (norm_conj z.1).trans_le z.2⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  continuous_toFun := (continuous_conj.comp continuous_subtypeVal).subtype_mk
    fun z => (norm_conj z.1).trans_le z.2
  continuous_invFun := (continuous_conj.comp continuous_subtypeVal).subtype_mk
    fun z => (norm_conj z.1).trans_le z.2

lemma mirror_val (z : Disc) : (mirror z).1 = (starRingEnd ℂ) z.1 := rfl

lemma circ_conj (θ : ℝ) : (starRingEnd ℂ) (circ θ) = circ (-θ) := by
  unfold circ; rw [← exp_conj]; simp

/-- Step 1. A homeomorphism from the disc to the square sends the four points in their order to
the corners. If the order is clockwise, first reflect the disc. -/
lemma step1 {a b c d : Disc} (h : InOrder a b c d) : ∃ h : Disc ≃ₜ J × J,
    At (h a) (-1) (-1) ∧ At (h b) 1 (-1) ∧ At (h c) 1 1 ∧ At (h d) (-1) 1 := by
  rcases h with h | ⟨α, δ, γ, β, h1, h2, h3, h4, ea, ed, ec, eb⟩
  · exact step1_turn h
  · obtain ⟨h, H⟩ := step1_turn (a := mirror a) (b := mirror b) (c := mirror c) (d := mirror d)
      ⟨-(α + 2 * π), -β, -γ, -δ, by linarith, by linarith, by linarith, by linarith,
        by rw [mirror_val, ea, ← circ_conj, circ_turn],
        by rw [mirror_val, eb, circ_conj],
        by rw [mirror_val, ec, circ_conj],
        by rw [mirror_val, ed, circ_conj]⟩
    exact ⟨mirror.trans h, H⟩

/-- Step 2. In part (a) the paths have a common point. -/
lemma step2 {a b c d : Disc} (h : InOrder a b c d) (γ : Path a c) (δ : Path b d) :
    ∃ t u, γ t = δ u := by
  obtain ⟨h, ⟨a1, -⟩, ⟨-, b2⟩, ⟨c1, -⟩, ⟨-, d2⟩⟩ := step1 h
  let j : Disc → ℝ × ℝ := fun z => ((h z).1, (h z).2)
  have cj : Continuous j := by unfold j; fun_prop
  obtain ⟨t, u, e⟩ := Crossing.meetPath (a := -1) (b := 1) (c := -1) (d := 1) (by norm_num)
    (by norm_num) (γ.map cj) (δ.map cj) (fun t => ⟨(h (γ t)).1.2, (h (γ t)).2.2⟩)
    (fun t => ⟨(h (δ t)).1.2, (h (δ t)).2.2⟩) a1 c1 b2 d2
  refine ⟨t, u, h.injective ?_⟩
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)

/-- Step 3. In part (b) the paths can be disjoint. -/
lemma step3 : InOrder 1 I (-1) (-I) ∧ ∃ (γ : Path (1 : ℂ) (-1)) (δ : Path I (-I)),
    ∀ t u, γ t ≠ δ u := by
  constructor
  · have p := Real.pi_pos
    refine Or.inl ⟨0, π / 2, π, π + π / 2, by linarith, by linarith, by linarith, by linarith,
      ?_, ?_, ?_, ?_⟩
    · simp [circ]
    · simp [circ, exp_pi_div_two_mul_I]
    · simp [circ, exp_pi_mul_I]
    · simp [circ, add_mul, exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]
  · refine ⟨.segment _ _, ((Path.segment I (2 + I)).trans (.segment _ (2 - I))).trans
      (.segment _ _), fun t u e => ?_⟩
    have h1 := mem_range_self (f := Path.segment (1 : ℂ) (-1)) t
    have h2 := mem_range_self (f := ((Path.segment I (2 + I)).trans
      (.segment _ (2 - I))).trans (.segment _ (-I))) u
    rw [e, Path.range_segment, segment_eq_image'] at h1
    rw [Path.trans_range, Path.trans_range, Path.range_segment, Path.range_segment,
      Path.range_segment] at h2
    generalize (((Path.segment I (2 + I)).trans (.segment _ (2 - I))).trans
      (.segment _ (-I))) u = q at h1 h2
    obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := h1
    simp only [segment_eq_image'] at h2
    rcases h2 with (⟨r, ⟨r0, r1⟩, h⟩ | ⟨r, ⟨r0, r1⟩, h⟩) | ⟨r, ⟨r0, r1⟩, h⟩ <;>
      have h1 := congrArg re h <;> have h2 := congrArg im h <;> first | (simp at h1 h2; done) | (simp at h1 h2; linarith)

/-- x.top.second-proofs.four-points.solution. (a) Inside the disc a path from `a` to `c` and a
path from `b` to `d` meet. (b) In the plane they can be disjoint. -/
theorem fourPoints :
    (∀ a b c d : Disc, InOrder a b c d → ∀ (γ : Path a c) (δ : Path b d), ∃ t u, γ t = δ u) ∧
    ∃ a b c d : ℂ, InOrder a b c d ∧ ∃ (γ : Path a c) (δ : Path b d), ∀ t u, γ t ≠ δ u :=
  ⟨fun _ _ _ _ h => step2 h, 1, I, -1, -I, step3⟩

end Arche.Lessons.SecondProofs.FourPoints
