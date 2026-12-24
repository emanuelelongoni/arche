import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic

/-! Two reflections whose lines meet at the angle `π/m`: the images of the sector fill the plane,
and have only border lines in common. A point is described by its (signed) distances `p`, `q` to
the two lines, up to a common factor. (Step 2 of geo.tilings.poincare.proof at a corner.) -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Dihedral
open Real

/-- The point in the direction `t` at the distance `R`: its distances to the two lines. -/
def Polar (θ R t p q : ℝ) : Prop := p = R * sin t ∧ q = R * sin (θ - t)

lemma polar_exists {θ : ℝ} (hθ : sin θ ≠ 0) (p q : ℝ) :
    ∃ R t, 0 ≤ R ∧ -π < t ∧ t ≤ π ∧ Polar θ R t p q := by
  let z : ℂ := ⟨(q + cos θ * p)/sin θ, p⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_, ?_⟩
  · rw [Complex.norm_mul_sin_arg]
  · have e : ‖z‖ * sin (θ - z.arg) = sin θ * (‖z‖ * cos z.arg) - cos θ * (‖z‖ * sin z.arg) := by
      rw [sin_sub]; ring
    rw [e, Complex.norm_mul_sin_arg, Complex.norm_mul_cos_arg]
    simp only [z]; field_simp; ring

/-- A point of the sector other than the corner has a direction between `0` and `θ`. -/
lemma polar_sector {θ p q : ℝ} (h0 : 0 < θ) (h1 : θ < π) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ne : ¬ (p = 0 ∧ q = 0)) : ∃ R t, 0 < R ∧ 0 ≤ t ∧ t ≤ θ ∧ Polar θ R t p q := by
  obtain ⟨R, t, R0, t0, t1, a, b⟩ := polar_exists (sin_pos_of_pos_of_lt_pi h0 h1).ne' p q
  have Rp : 0 < R := lt_of_le_of_ne R0 fun h => ne ⟨by rw [a, ← h, zero_mul], by rw [b, ← h, zero_mul]⟩
  have s1 : 0 ≤ sin t := nonneg_of_mul_nonneg_right (a ▸ hp) Rp
  have s2 : 0 ≤ sin (θ - t) := nonneg_of_mul_nonneg_right (b ▸ hq) Rp
  have t2 : 0 ≤ t := by
    by_contra! k
    exact absurd s1 (not_le.mpr (sin_neg_of_neg_of_neg_pi_lt k t0))
  refine ⟨R, t, Rp, t2, ?_, a, b⟩
  by_contra! k
  exact absurd s2 (not_le.mpr (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)))

lemma polar_unique {θ R t R' t' p q : ℝ} (hθ : sin θ ≠ 0) (hR : 0 < R) (hR' : 0 < R')
    (h : Polar θ R t p q) (h' : Polar θ R' t' p q) : ∃ n : ℤ, t' - t = 2 * π * n := by
  have s : R * sin t = R' * sin t' := h.1.symm.trans h'.1
  have c : R * cos t = R' * cos t' := by
    have e : R * sin (θ - t) = R' * sin (θ - t') := h.2.symm.trans h'.2
    rw [sin_sub, sin_sub] at e
    refine mul_left_cancel₀ hθ ?_
    linear_combination e + cos θ * s
  have r : R = R' := by
    refine (pow_left_inj₀ hR.le hR'.le two_ne_zero).mp ?_
    linear_combination (R * sin t + R' * sin t') * s + (R * cos t + R' * cos t') * c
      - R^2 * sin_sq_add_cos_sq t + R'^2 * sin_sq_add_cos_sq t'
  subst r
  have := Real.Angle.cos_sin_inj (mul_left_cancel₀ hR.ne' c).symm (mul_left_cancel₀ hR.ne' s).symm
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp this

variable {W X : Type*} [Group W] (ρ : W →* Equiv.Perm X)

lemma mul_app (u v : W) (x : X) : ρ (u * v) x = ρ u (ρ v x) := by rw [map_mul]; rfl

/-- The two reflections `a`, `b` in lines at the angle `π/m`, with the distances `φ`, `ψ` to the
lines. -/
structure Lines (a b : W) (φ ψ : X → ℝ) (m : ℕ) : Prop where
  two : 2 ≤ m
  aa : a * a = 1
  bb : b * b = 1
  φa : ∀ x, φ (ρ a x) = -φ x
  ψa : ∀ x, ψ (ρ a x) = ψ x + 2 * cos (π/m) * φ x
  φb : ∀ x, φ (ρ b x) = φ x + 2 * cos (π/m) * ψ x
  ψb : ∀ x, ψ (ρ b x) = -ψ x

/-- Two such reflections with the relation `(a b)^m = 1`. -/
structure Pair (a b : W) (φ ψ : X → ℝ) (m : ℕ) : Prop extends Lines ρ a b φ ψ m where
  rel : (a * b) ^ m = 1

variable {ρ} {a b : W} {φ ψ : X → ℝ} {m : ℕ}

section
variable (P : Lines ρ a b φ ψ m)
include P

lemma Lines.range : 0 < π/m ∧ π/m < π ∧ sin (π/m) ≠ 0 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast P.two
  have p := pi_pos
  have h0 : 0 < π/m := by positivity
  have h1 : π/m < π := div_lt_self p (by linarith)
  exact ⟨h0, h1, (sin_pos_of_pos_of_lt_pi h0 h1).ne'⟩

lemma Lines.turn_a {x : X} {R t : ℝ} (h : Polar (π/m) R t (φ x) (ψ x)) :
    Polar (π/m) R (-t) (φ (ρ a x)) (ψ (ρ a x)) := by
  constructor
  · rw [P.φa, h.1, sin_neg]; ring
  · rw [P.ψa, h.1, h.2, sub_neg_eq_add, sin_sub, sin_add]; ring

lemma Lines.turn_b {x : X} {R t : ℝ} (h : Polar (π/m) R t (φ x) (ψ x)) :
    Polar (π/m) R (2*(π/m) - t) (φ (ρ b x)) (ψ (ρ b x)) := by
  constructor
  · rw [P.φb, h.1, h.2]
    have e : sin (2*(π/m) - t) = sin (π/m) * cos (π/m - t) + cos (π/m) * sin (π/m - t) := by
      rw [← sin_add]; congr 1; ring
    have e' : sin t = sin (π/m) * cos (π/m - t) - cos (π/m) * sin (π/m - t) := by
      rw [← sin_sub]; congr 1; ring
    rw [e, e']; ring
  · rw [P.ψb, h.2, show π/m - (2*(π/m) - t) = -(π/m - t) by ring, sin_neg]; ring

/-- `ba` is the rotation by `2π/m`. -/
lemma Lines.turn {x : X} {R t : ℝ} (h : Polar (π/m) R t (φ x) (ψ x)) (k : ℤ) :
    Polar (π/m) R (t + 2*(π/m)*k) (φ (ρ ((b*a)^k) x)) (ψ (ρ ((b*a)^k) x)) := by
  have one : ∀ {x : X} {t : ℝ}, Polar (π/m) R t (φ x) (ψ x) →
      Polar (π/m) R (t + 2*(π/m)) (φ (ρ (b*a) x)) (ψ (ρ (b*a) x)) := by
    intro x t h
    have := P.turn_b (P.turn_a h)
    rw [mul_app]
    convert this using 1
    ring
  have back : ∀ {x : X} {t : ℝ}, Polar (π/m) R t (φ x) (ψ x) →
      Polar (π/m) R (t - 2*(π/m)) (φ (ρ (b*a)⁻¹ x)) (ψ (ρ (b*a)⁻¹ x)) := by
    intro x t h
    have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_right P.aa
    have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_right P.bb
    have := P.turn_a (P.turn_b h)
    rw [mul_inv_rev, ai, bi, mul_app]
    convert this using 1
    ring
  induction k using Int.induction_on with
  | zero => simpa using h
  | succ n ih =>
    have := one ih
    rw [add_comm (n:ℤ) 1, zpow_one_add, mul_app]
    convert this using 1
    push_cast; ring
  | pred n ih =>
    have := back ih
    rw [sub_eq_add_neg, add_comm (-(n:ℤ)) (-1), zpow_add, zpow_neg_one, mul_app]
    convert this using 1
    push_cast; ring

/-- After `m` turns each point is back in its direction. -/
lemma Lines.full (x : X) : φ (ρ ((b*a)^m) x) = φ x ∧ ψ (ρ ((b*a)^m) x) = ψ x := by
  obtain ⟨-, -, hs⟩ := P.range
  have m0 : (m:ℝ) ≠ 0 := by have := P.two; positivity
  obtain ⟨R, t, -, -, -, h⟩ := polar_exists hs (φ x) (ψ x)
  have k := P.turn h m
  have e : t + 2*(π/m)*((m:ℤ):ℝ) = t + 2*π := by push_cast; field_simp
  rw [e, zpow_natCast] at k
  rw [k.1, k.2, h.1, h.2, sin_add_two_pi, show π/m - (t + 2*π) = π/m - t - 2*π by ring, sin_sub_two_pi]
  exact ⟨rfl, rfl⟩

end

variable (P : Pair ρ a b φ ψ m)
include P

/-- Every point of the plane is carried into the sector. -/
lemma Pair.reach (x : X) : ∃ u ∈ Subgroup.closure ({a, b} : Set W),
    0 ≤ φ (ρ u x) ∧ 0 ≤ ψ (ρ u x) := by
  obtain ⟨h0, h1, hs⟩ := P.range
  obtain ⟨R, t, R0, -, -, h⟩ := polar_exists hs (φ x) (ψ x)
  have ma : a ∈ Subgroup.closure ({a, b} : Set W) := Subgroup.subset_closure (by simp)
  have mb : b ∈ Subgroup.closure ({a, b} : Set W) := Subgroup.subset_closure (by simp)
  set θ := π/m
  -- turn the direction into the interval from `-θ` to `θ`
  let n : ℤ := ⌊(t + θ)/(2*θ)⌋
  have n1 := Int.floor_le ((t + θ)/(2*θ))
  have n2 := Int.lt_floor_add_one ((t + θ)/(2*θ))
  rw [le_div_iff₀ (by positivity)] at n1
  rw [div_lt_iff₀ (by positivity)] at n2
  have h' := P.turn h (-n)
  have e : t + 2*θ*((-n : ℤ):ℝ) = t - n*(2*θ) := by push_cast; ring
  rw [e] at h'
  have mz := zpow_mem (mul_mem mb ma) (-n)
  have sg : ∀ {s}, 0 ≤ s → s ≤ θ → 0 ≤ R * sin s ∧ 0 ≤ R * sin (θ - s) := fun a b =>
    ⟨mul_nonneg R0 (sin_nonneg_of_nonneg_of_le_pi a (by linarith)),
      mul_nonneg R0 (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩
  by_cases c : 0 ≤ t - n*(2*θ)
  · refine ⟨_, mz, ?_⟩
    rw [h'.1, h'.2]
    exact sg c (by simp only [n]; linarith)
  · refine ⟨a * (b*a)^(-n), mul_mem ma mz, ?_⟩
    have k := P.turn_a h'
    rw [mul_app, k.1, k.2]
    exact sg (by linarith) (by simp only [n]; linarith)

/-- By the relations each element is a power of `ba`, or such a power times `a`. -/
lemma Pair.words {u : W} (hu : u ∈ Subgroup.closure ({a, b} : Set W)) :
    ∃ k : ℕ, k < m ∧ (u = (b*a)^k ∨ u = (b*a)^k * a) := by
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_right P.aa
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_right P.bb
  have inv : (b*a)⁻¹ = a*b := by rw [mul_inv_rev, ai, bi]
  have rel : (b*a)^m = 1 := by rw [← inv_inj, ← inv_pow, inv, P.rel, inv_one]
  -- conjugation by `a` inverts `ba`
  have conj : ∀ k : ℤ, a * (b*a)^k = (b*a)^(-k) * a := by
    intro k
    have h : a * (b*a) * a⁻¹ = (b*a)⁻¹ := by rw [inv, ai, mul_assoc, mul_assoc, P.aa, mul_one]
    have := congrArg (·^k) h
    beta_reduce at this
    rw [conj_zpow, inv_zpow, ← zpow_neg] at this
    rw [← this]; group
  have key : ∃ k : ℤ, u = (b*a)^k ∨ u = (b*a)^k * a := by
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨0, Or.inr (by simp)⟩
      · exact ⟨1, Or.inr (by rw [zpow_one, mul_assoc, P.aa, mul_one])⟩
    | one => exact ⟨0, Or.inl (by simp)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, rfl | rfl⟩ := hx <;> obtain ⟨l, rfl | rfl⟩ := hy
      · exact ⟨k+l, Or.inl (by rw [zpow_add])⟩
      · exact ⟨k+l, Or.inr (by rw [zpow_add, mul_assoc])⟩
      · exact ⟨k-l, Or.inr (by rw [mul_assoc, conj, ← mul_assoc, ← zpow_add, sub_eq_add_neg])⟩
      · exact ⟨k-l, Or.inl (by
          rw [mul_assoc, ← mul_assoc a, conj, mul_assoc ((b*a)^(-l)), P.aa, mul_one, ← zpow_add,
            sub_eq_add_neg])⟩
    | inv x _ hx =>
      obtain ⟨k, rfl | rfl⟩ := hx
      · exact ⟨-k, Or.inl (by rw [zpow_neg])⟩
      · exact ⟨k, Or.inr (by rw [mul_inv_rev, ai, ← zpow_neg, conj, neg_neg])⟩
  obtain ⟨k, hk⟩ := key
  have m0 : (m:ℤ) ≠ 0 := by have := P.two; omega
  have r0 := Int.emod_nonneg k m0
  have r1 := Int.emod_lt_of_pos k (by have := P.two; omega : (0:ℤ) < m)
  have e : (b*a)^k = (b*a)^(k % m).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg r0]
    nth_rw 1 [← Int.mul_ediv_add_emod k m]
    rw [zpow_add, zpow_mul, zpow_natCast, rel, one_zpow, one_mul]
  exact ⟨(k % m).toNat, by omega, by rwa [e] at hk⟩

/-- Two points of the sector are exchanged only by the reflections in the lines that contain
them. -/
lemma Pair.meet {u : W} (hu : u ∈ Subgroup.closure ({a, b} : Set W)) {x : X} (h1 : 0 ≤ φ x)
    (h2 : 0 ≤ ψ x) (h3 : 0 ≤ φ (ρ u x)) (h4 : 0 ≤ ψ (ρ u x)) :
    (φ x = 0 ∧ ψ x = 0) ∨ u = 1 ∨ (u = a ∧ φ x = 0) ∨ (u = b ∧ ψ x = 0) := by
  by_cases z : φ x = 0 ∧ ψ x = 0
  · exact Or.inl z
  right
  obtain ⟨p0, p1, hs⟩ := P.range
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast P.two
  have mθ : π = m * (π/m) := by field_simp
  obtain ⟨R, t, R0, t0, t1, h⟩ := polar_sector p0 p1 h1 h2 z
  obtain ⟨k, km, hk⟩ := P.words hu
  -- the image is not the corner
  have pol : ∃ t'', Polar (π/m) R t'' (φ (ρ u x)) (ψ (ρ u x)) ∧
      ((u = (b*a)^k ∧ t'' = t + 2*(π/m)*k) ∨ (u = (b*a)^k * a ∧ t'' = -t + 2*(π/m)*k)) := by
    rcases hk with rfl | rfl
    · have := P.turn h k
      rw [zpow_natCast] at this
      exact ⟨_, this, Or.inl ⟨rfl, by push_cast; rfl⟩⟩
    · have := P.turn (P.turn_a h) k
      rw [zpow_natCast] at this
      rw [mul_app]
      exact ⟨_, this, Or.inr ⟨rfl, by push_cast; rfl⟩⟩
  obtain ⟨t'', hp, ht⟩ := pol
  have z' : ¬ (φ (ρ u x) = 0 ∧ ψ (ρ u x) = 0) := by
    rintro ⟨e1, e2⟩
    rw [e1, e2] at hp
    have s1 : sin t'' = 0 := (mul_eq_zero.mp hp.1.symm).resolve_left R0.ne'
    have s2 : sin (π/m - t'') = 0 := (mul_eq_zero.mp hp.2.symm).resolve_left R0.ne'
    rw [sin_sub, s1, mul_zero, sub_zero] at s2
    have c := (mul_eq_zero.mp s2).resolve_left hs
    have := sin_sq_add_cos_sq t''
    rw [s1, c] at this; norm_num at this
  obtain ⟨R', t', R0', t0', t1', h'⟩ := polar_sector p0 p1 h3 h4 z'
  obtain ⟨n, hn⟩ := polar_unique hs R0 R0' hp h'
  have kk : (k:ℤ) < m := by exact_mod_cast km
  have k0 : (0:ℤ) ≤ k := Int.natCast_nonneg k
  have mm : (2:ℤ) ≤ m := by exact_mod_cast P.two
  -- the difference of the directions is a multiple of `2π/m`
  have small : ∀ N : ℤ, N = k + m*n → (0 ≤ N → N ≤ 1 → (N = 0 ∧ k = 0) ∨ (N = 1 ∧ k = 1)) := by
    intro N hN a b
    have n0 : n = 0 := by
      rcases lt_trichotomy n 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [n0, mul_zero, add_zero] at hN
    omega
  rcases ht with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  · have e : t' - t = 2*(π/m) * ((k + m*n : ℤ):ℝ) := by
      push_cast; rw [ht] at hn
      nth_rw 2 [mθ] at hn
      linarith
    have N0 : (k + m*n : ℤ) = 0 := by
      have u1 : ((k + m*n : ℤ):ℝ) < 1 := by nlinarith
      have u2 : (-1:ℝ) < ((k + m*n : ℤ):ℝ) := by nlinarith
      have u1 : (k + m*n : ℤ) < 1 := by exact_mod_cast u1
      have u2 : -1 < (k + m*n : ℤ) := by exact_mod_cast u2
      omega
    rcases small _ rfl (by omega) (by omega) with ⟨-, rfl⟩ | ⟨h, -⟩
    · left; simp
    · omega
  · have e : t' + t = 2*(π/m) * ((k + m*n : ℤ):ℝ) := by
      push_cast; rw [ht] at hn
      nth_rw 2 [mθ] at hn
      linarith
    have u1 : ((k + m*n : ℤ):ℝ) ≤ 1 := by nlinarith
    have u2 : (0:ℝ) ≤ ((k + m*n : ℤ):ℝ) := by nlinarith
    rcases small _ rfl (by exact_mod_cast u2) (by exact_mod_cast u1) with ⟨hN, rfl⟩ | ⟨hN, rfl⟩
    · rw [hN] at e
      have : t = 0 := by push_cast at e; linarith
      right; left
      exact ⟨by simp, by rw [h.1, this, sin_zero, mul_zero]⟩
    · rw [hN] at e
      have : t = π/m := by push_cast at e; linarith
      right; right
      exact ⟨by rw [pow_one, mul_assoc, P.aa, mul_one], by rw [h.2, this, sub_self, sin_zero, mul_zero]⟩

end Arche.Lessons.GeoPlane.Dihedral
