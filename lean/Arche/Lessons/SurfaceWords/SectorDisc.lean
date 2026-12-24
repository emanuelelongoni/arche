import Arche.Lessons.SurfaceWords.WordGroup

/-! top.surfaces.words.proof, Step 1: sectors that are arranged in a cycle form a disc.

`Star W k` lists the `k` half discs around the preimages `circ n (u m)` of a point of `|W|`. The half disc
`m` is passed from the side `u m + e m * ρ` to the side `u m - e m * ρ`, which is glued to the first side of
the half disc `m + 1`; the numbers are read modulo `k`. `saturated` and `of_a` compare the points of the half
discs with the sectors of a disc; `disc` in StarDisc.lean says that they form an open disc in `|W|`. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing Arche.Lessons.SurfaceWords.Points
open Arche.Lessons.SurfaceWords.WordGroup
namespace Arche.Lessons.SurfaceWords.SectorDisc
noncomputable section

/-- The point `x` has an open neighbourhood that is homeomorphic to an open disc. -/
def Flat {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Metric.ball (0 : ℂ) 1)

/-- The point of the disc in the direction `x` with the distance `y` to the border. -/
def pol (n : ℕ) (x y : ℝ) : Disc :=
  ⟨((1 - (projIcc 0 1 zero_le_one y : ℝ) : ℝ) : ℂ) * circ n x, by
    have h := (projIcc (0 : ℝ) 1 zero_le_one y).2
    rw [mem_closedBall_zero_iff, norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [h.2])]
    linarith [h.1]⟩

@[fun_prop]
lemma continuous_pol (n : ℕ) : Continuous fun p : ℝ × ℝ => pol n p.1 p.2 := by
  unfold pol
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun p : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one p.2 : Icc (0 : ℝ) 1) : ℝ) :=
    continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd)
  have k : Continuous fun p : ℝ × ℝ => (circ n p.1 : ℂ) :=
    continuous_subtypeVal.comp ((continuous_circ n).comp continuous_fst)
  fun_prop

lemma pol_val {n : ℕ} {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : (pol n x y : ℂ) = ((1 - y : ℝ) : ℂ) * circ n x := by
  change ((1 - (projIcc 0 1 zero_le_one y : ℝ) : ℝ) : ℂ) * _ = _
  rw [projIcc_of_mem _ hy]

lemma pol_zero (n : ℕ) (x : ℝ) : pol n x 0 = circ n x := Subtype.ext (by rw [pol_val (by simp)]; simp)

lemma norm_pol {n : ℕ} {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ‖(pol n x y : ℂ)‖ = 1 - y := by
  rw [pol_val hy, norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hy.2])]

lemma pol_inj {n : ℕ} {x x' y y' : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (h : pol n x y = pol n x' y') : y = y' ∧ circ n x = circ n x' := by
  have e := congrArg (fun z : Disc => ‖(z : ℂ)‖) h
  simp only [norm_pol ⟨hy.1, hy.2.le⟩, norm_pol hy'] at e
  obtain rfl : y = y' := by linarith
  refine ⟨rfl, Subtype.ext ?_⟩
  have e := congrArg Subtype.val h
  rw [pol_val hy', pol_val hy'] at e
  refine mul_left_cancel₀ ?_ e
  exact_mod_cast (by linarith [hy.2] : (1 - y : ℝ) ≠ 0)

lemma pol_surj {n : ℕ} (hn : 0 < n) (z : Disc) : ∃ x, ∃ y ∈ Icc (0 : ℝ) 1, z = pol n x y := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have hy : 1 - ‖(z : ℂ)‖ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [norm_nonneg (z : ℂ)]⟩
  by_cases h : (z : ℂ) = 0
  · exact ⟨0, 1, by simp, Subtype.ext (by rw [pol_val (by simp), h]; simp)⟩
  · have h' : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr h
    obtain ⟨x, -, e⟩ := circ_surj hn (z := (z : ℂ) / ‖(z : ℂ)‖) (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self h'])
    refine ⟨x, _, hy, Subtype.ext ?_⟩
    rw [pol_val hy, e, sub_sub_cancel]
    field_simp

lemma circ_iff {n : ℕ} (hn : 0 < n) {x y : ℝ} : circ n x = circ n y ↔ ∃ m : ℤ, x = y + m * n := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have := Real.pi_pos
  rw [Subtype.ext_iff, circ_val, circ_val, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · have h : (2 * Real.pi * x / n : ℝ) = 2 * Real.pi * y / n + m * (2 * Real.pi) := by
      simpa using congrArg Complex.im h
    field_simp at h; linarith
  · have h : (2 * Real.pi * x / n : ℝ) = 2 * Real.pi * y / n + m * (2 * Real.pi) := by
      rw [h]; field_simp
    rw [h]; push_cast; ring

/-- An inner point of the disc is not glued to another point. -/
lemma inner_eq {α : Type*} {W : Word α} {p q : Disc} (hp : ‖(p : ℂ)‖ < 1)
    (h : (poly W).pt p = (poly W).pt q) : p = q := by
  rcases (pt_eq (regular_poly W)).mp h with h | ⟨i, j, t, -, h, -⟩ | ⟨⟨i, t, -, h⟩, -⟩
  · exact h
  all_goals exact absurd ((congrArg (fun z : Disc => ‖(z : ℂ)‖) h).trans (norm_circ _ _)) hp.ne

/-- An inner point of the disc has a small disc around it. -/
lemma flat_inner {α : Type*} {W : Word α} {p : Disc} (hp : ‖(p : ℂ)‖ < 1) : Flat ((poly W).pt p) := by
  let ι : Metric.ball (0 : ℂ) 1 → Disc := fun z => ⟨z, Metric.ball_subset_closedBall z.2⟩
  have hι (z) : ‖(ι z : ℂ)‖ < 1 := mem_ball_zero_iff.mp z.2
  have cι : Continuous ι := continuous_subtypeVal.subtype_mk _
  have o : IsOpenMap ((poly W).pt ∘ ι) := by
    intro O hO
    obtain ⟨O', hO', rfl⟩ := hO
    refine isOpen_coinduced.mpr ?_
    have : (poly W).pt ⁻¹' ((poly W).pt ∘ ι '' (Subtype.val ⁻¹' O')) =
        {z : Disc | (z : ℂ) ∈ O' ∩ Metric.ball 0 1} := by
      ext z
      constructor
      · rintro ⟨y, hy, h⟩
        obtain rfl := inner_eq (hι y) h
        exact ⟨hy, y.2⟩
      · rintro ⟨h, k⟩; exact ⟨⟨z, k⟩, h, rfl⟩
    exact this ▸ (hO'.inter Metric.isOpen_ball).preimage continuous_subtypeVal
  have e : IsOpenEmbedding ((poly W).pt ∘ ι) := .of_continuous_injective_isOpenMap
    ((continuous_pt W).comp cι) (fun y z h => Subtype.ext (congrArg (fun w : Disc => (w : ℂ)) (inner_eq (hι y) h))) o
  exact ⟨_, e.isOpen_range, ⟨⟨p, mem_ball_zero_iff.mpr hp⟩, rfl⟩, ⟨e.toHomeomorph.symm⟩⟩

/-- An injective continuous map of the disc gives a neighbourhood if the image of the open disc is open. -/
lemma flat_of {X : Type*} [TopologicalSpace X] [T2Space X] {g : Disc → X} (cg : Continuous g)
    (ig : Function.Injective g) (o : IsOpen (g '' {z | ‖(z : ℂ)‖ < 1})) {z : Disc} (hz : ‖(z : ℂ)‖ < 1) :
    Flat (g z) := by
  have emb := (cg.isClosedEmbedding ig).isEmbedding
  let e : {z : Disc | ‖(z : ℂ)‖ < 1} ≃ₜ Metric.ball (0 : ℂ) 1 :=
    { toFun := fun z => ⟨z.1.1, mem_ball_zero_iff.mpr z.2⟩
      invFun := fun z => ⟨⟨z.1, Metric.ball_subset_closedBall z.2⟩, mem_ball_zero_iff.mp z.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨_, o, ⟨z, hz, rfl⟩, ⟨(emb.homeomorphImage _).symm.trans e⟩⟩

/-! ### Sectors in a cycle -/

/-- The `k` half discs with the radius `r` around the preimages of a point of `|W|`. -/
structure Star {α : Type*} (W : Word α) (k : ℕ) where
  u : ℕ → ℝ
  e : ℕ → ℝ
  r : ℝ
  pos : 0 < k
  two : 2 ≤ W.length
  r0 : 0 < r
  r1 : r < 1
  sign : ∀ m, e m = 1 ∨ e m = -1
  uper : ∀ m, u (m + k) = u m
  eper : ∀ m, e (m + k) = e m
  /-- the half discs do not meet -/
  sep : ∀ m m' x x', |x| ≤ r → |x'| ≤ r → circ W.length (u m + x) = circ W.length (u m' + x') →
    m ≡ m' [MOD k] ∧ x = x'
  /-- the second side of `m` is glued to the first side of `m + 1` -/
  glue : ∀ m, ∀ ρ ∈ Icc 0 r, (poly W).pt (circ W.length (u m - e m * ρ)) =
    (poly W).pt (circ W.length (u (m + 1) + e (m + 1) * ρ))
  /-- nothing else is glued -/
  only : ∀ m, ∀ ρ ∈ Icc 0 r, ∀ q,
    ((poly W).pt (circ W.length (u m + e m * ρ)) = (poly W).pt q →
      q = circ W.length (u m + e m * ρ) ∨
      (∃ m', m' + 1 ≡ m [MOD k] ∧ q = circ W.length (u m' - e m' * ρ)) ∨
      ρ = 0 ∧ ∃ m', q = circ W.length (u m')) ∧
    ((poly W).pt (circ W.length (u m - e m * ρ)) = (poly W).pt q →
      q = circ W.length (u m - e m * ρ) ∨ q = circ W.length (u (m + 1) + e (m + 1) * ρ) ∨
      ρ = 0 ∧ ∃ m', q = circ W.length (u m'))

namespace Star
variable {α : Type*} {W : Word α} {k : ℕ} (s : Star W k)

/-- The point with the polar coordinates `r ρ` and `π θ` in the half disc `m`. -/
def h (m : ℕ) (ρ θ : ℝ) : Disc :=
  pol W.length (s.u m + s.e m * (s.r * ρ * Real.cos (Real.pi * θ))) (s.r * ρ * Real.sin (Real.pi * θ))

/-- The point in the sector `m` of a disc with `k` sectors. -/
def a (k m : ℕ) (ρ θ : ℝ) : ℂ := ρ * (circ k (m + θ) : ℂ)

lemma u_mod {m m' : ℕ} (h : m ≡ m' [MOD k]) : s.u m = s.u m' ∧ s.e m = s.e m' := by
  have key (m : ℕ) : s.u m = s.u (m % k) ∧ s.e m = s.e (m % k) := by
    have per (q r : ℕ) : s.u (r + k * q) = s.u r ∧ s.e (r + k * q) = s.e r := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← add_assoc, s.uper, s.eper]; exact ih
    have := per (m / k) (m % k)
    rwa [Nat.mod_add_div] at this
  rw [(key m).1, (key m).2, (key m').1, (key m').2, show m % k = m' % k from h]
  exact ⟨rfl, rfl⟩

lemma a_mod (hk : 0 < k) {m m' : ℕ} (h : m ≡ m' [MOD k]) (ρ θ : ℝ) : a k m ρ θ = a k m' ρ θ := by
  unfold a
  rw [show circ k (m + θ) = circ k (m' + θ) from ?_]
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd.mp h.symm)
  refine (circ_iff hk).mpr ⟨c, ?_⟩
  have : (m : ℝ) - m' = k * c := by exact_mod_cast hc
  linarith

lemma y_mem {ρ θ : ℝ} (hρ : ρ ∈ I) (hθ : θ ∈ I) : s.r * ρ * Real.sin (Real.pi * θ) ∈ Ico (0 : ℝ) 1 := by
  have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hθ.1)
    (mul_le_of_le_one_right Real.pi_pos.le hθ.2)
  have h2 := Real.sin_le_one (Real.pi * θ)
  have h3 : 0 ≤ s.r * ρ := mul_nonneg s.r0.le hρ.1
  have h4 : s.r * ρ < 1 := by nlinarith [s.r0, s.r1, hρ.1, hρ.2]
  exact ⟨mul_nonneg h3 h1, by nlinarith⟩

lemma x_mem (m : ℕ) {ρ : ℝ} (θ : ℝ) (hρ : ρ ∈ I) : |s.e m * (s.r * ρ * Real.cos (Real.pi * θ))| ≤ s.r := by
  have h1 := Real.abs_cos_le_one (Real.pi * θ)
  have : |s.e m| = 1 := by rcases s.sign m with h | h <;> rw [h] <;> simp
  rw [abs_mul, this, one_mul, abs_mul, abs_of_nonneg (mul_nonneg s.r0.le hρ.1)]
  have := s.r0
  calc _ ≤ s.r * ρ * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg s.r0.le hρ.1)
    _ ≤ s.r := by nlinarith [hρ.2]

/-- The half discs are injective and do not meet. -/
lemma h_inj {m m' : ℕ} {ρ ρ' θ θ' : ℝ} (hρ : ρ ∈ I) (hθ : θ ∈ I) (hρ' : ρ' ∈ I) (hθ' : θ' ∈ I)
    (e : s.h m ρ θ = s.h m' ρ' θ') : ρ = ρ' ∧ a k m ρ θ = a k m' ρ' θ' := by
  have y := s.y_mem hρ' hθ'
  obtain ⟨h1, h2⟩ := pol_inj (s.y_mem hρ hθ) ⟨y.1, y.2.le⟩ e
  obtain ⟨h3, h4⟩ := s.sep _ _ _ _ (s.x_mem m θ hρ) (s.x_mem m' θ' hρ') h2
  rw [← (s.u_mod h3).2] at h4
  have ne : s.e m ≠ 0 := by rcases s.sign m with h | h <;> rw [h] <;> norm_num
  have h4 := mul_left_cancel₀ ne h4
  have r0 := s.r0.ne'
  have c : ρ * Real.cos (Real.pi * θ) = ρ' * Real.cos (Real.pi * θ') :=
    mul_left_cancel₀ r0 (by linarith)
  have d : ρ * Real.sin (Real.pi * θ) = ρ' * Real.sin (Real.pi * θ') :=
    mul_left_cancel₀ r0 (by linarith)
  have sq : ρ ^ 2 = ρ' ^ 2 := by
    calc ρ ^ 2 = (ρ * Real.cos (Real.pi * θ)) ^ 2 + (ρ * Real.sin (Real.pi * θ)) ^ 2 := by
          linear_combination (-ρ ^ 2) * Real.cos_sq_add_sin_sq (Real.pi * θ)
      _ = ρ' ^ 2 := by
          rw [c, d]; linear_combination (ρ' ^ 2) * Real.cos_sq_add_sin_sq (Real.pi * θ')
  obtain rfl : ρ = ρ' := (sq_eq_sq₀ hρ.1 hρ'.1).mp sq
  refine ⟨rfl, ?_⟩
  by_cases h0 : ρ = 0
  · simp [a, h0]
  · have pp := Real.pi_pos
    have := Real.injOn_cos ⟨mul_nonneg pp.le hθ.1, mul_le_of_le_one_right pp.le hθ.2⟩
      ⟨mul_nonneg pp.le hθ'.1, mul_le_of_le_one_right pp.le hθ'.2⟩ (mul_left_cancel₀ h0 c)
    obtain rfl := mul_left_cancel₀ pp.ne' this
    exact a_mod s.pos h3 _ _

lemma h_start (m : ℕ) (ρ : ℝ) : s.h m ρ 0 = circ W.length (s.u m + s.e m * (s.r * ρ)) := by
  simp [h, pol_zero]
lemma h_end (m : ℕ) (ρ : ℝ) : s.h m ρ 1 = circ W.length (s.u m - s.e m * (s.r * ρ)) := by
  simp [h, pol_zero, sub_eq_add_neg]
lemma h_mid (m : ℕ) (θ : ℝ) : s.h m 0 θ = circ W.length (s.u m) := by simp [h, pol_zero]

lemma a_next (k m : ℕ) (ρ : ℝ) : a k m ρ 1 = a k (m + 1) ρ 0 := by simp [a]

lemma mem_r {ρ : ℝ} (hρ : ρ ∈ I) : s.r * ρ ∈ Icc 0 s.r :=
  ⟨mul_nonneg s.r0.le hρ.1, mul_le_of_le_one_right s.r0.le hρ.2⟩

/-- A point that is glued to a point of a half disc is the same point of the disc with `k` sectors. -/
lemma saturated {m : ℕ} {ρ θ : ℝ} (hρ : ρ ∈ I) (hθ : θ ∈ I) {q : Disc}
    (e : (poly W).pt (s.h m ρ θ) = (poly W).pt q) :
    ∃ m', ∃ θ' ∈ I, q = s.h m' ρ θ' ∧ a k m' ρ θ' = a k m ρ θ := by
  have i0 : (0 : ℝ) ∈ I := by simp
  have i1 : (1 : ℝ) ∈ I := by simp
  have y := s.y_mem hρ hθ
  by_cases b : 0 < s.r * ρ * Real.sin (Real.pi * θ)
  · -- an inner point
    refine ⟨m, θ, hθ, (inner_eq ?_ e).symm, rfl⟩
    rw [h, norm_pol ⟨y.1, y.2.le⟩]; linarith
  · have b : s.r * ρ * Real.sin (Real.pi * θ) = 0 := le_antisymm (not_lt.mp b) y.1
    have zero (h0 : s.r * ρ = 0) : ρ = 0 := (mul_eq_zero.mp h0).resolve_left s.r0.ne'
    have mid (h0 : ρ = 0) {m'} (hq : q = circ W.length (s.u m')) :
        ∃ m', ∃ θ' ∈ I, q = s.h m' ρ θ' ∧ a k m' ρ θ' = a k m ρ θ :=
      ⟨m', 0, i0, by rw [hq, h0, h_mid], by simp [a, h0]⟩
    have start (h0 : θ = 0) : ∃ m', ∃ θ' ∈ I, q = s.h m' ρ θ' ∧ a k m' ρ θ' = a k m ρ θ := by
      subst h0
      rw [h_start] at e
      rcases (s.only m _ (s.mem_r hρ) q).1 e with hq | ⟨m', hm, hq⟩ | ⟨h0, m', hq⟩
      · exact ⟨m, 0, i0, by rw [hq, h_start], rfl⟩
      · exact ⟨m', 1, i1, by rw [hq, h_end], by rw [a_next]; exact a_mod s.pos hm _ _⟩
      · exact mid (zero h0) hq
    rcases mul_eq_zero.mp b with b | b
    · have := zero b
      subst this
      obtain ⟨m', θ', h1, h2, -⟩ : ∃ m', ∃ θ' ∈ I, q = s.h m' 0 θ' ∧ a k m' 0 θ' = a k m 0 0 := by
        rw [h_mid, ← s.h_mid m 0, h_start] at e
        rcases (s.only m _ (s.mem_r hρ) q).1 e with hq | ⟨m', hm, hq⟩ | ⟨h0, m', hq⟩
        · exact ⟨m, 0, i0, by rw [hq, h_start], rfl⟩
        · exact ⟨m', 1, i1, by rw [hq, h_end], by simp [a]⟩
        · exact ⟨m', 0, i0, by rw [hq, h_mid], by simp [a]⟩
      exact ⟨m', θ', h1, h2, by simp [a]⟩
    · have pp := Real.pi_pos
      by_cases h0 : θ = 0
      · exact start h0
      · have h1 : θ = 1 := by
          by_contra h1
          refine absurd b (Real.sin_pos_of_pos_of_lt_pi (mul_pos pp (lt_of_le_of_ne hθ.1 (Ne.symm h0))) ?_).ne'
          exact mul_lt_of_lt_one_right pp (lt_of_le_of_ne hθ.2 h1)
        subst h1
        rw [h_end] at e
        rcases (s.only m _ (s.mem_r hρ) q).2 e with hq | hq | ⟨h0, m', hq⟩
        · exact ⟨m, 1, i1, by rw [hq, h_end], rfl⟩
        · exact ⟨m + 1, 0, i0, by rw [hq, h_start], (a_next k m ρ).symm⟩
        · exact mid (zero h0) hq

/-- The second side of a half disc is glued to the first side of the next one. -/
lemma glue_h (m : ℕ) {ρ : ℝ} (hρ : ρ ∈ I) : (poly W).pt (s.h m ρ 1) = (poly W).pt (s.h (m + 1) ρ 0) := by
  rw [h_end, h_start]; exact s.glue m _ (s.mem_r hρ)

lemma h_mod {m m' : ℕ} (h : m ≡ m' [MOD k]) (ρ θ : ℝ) : s.h m ρ θ = s.h m' ρ θ := by
  unfold Star.h; rw [(s.u_mod h).1, (s.u_mod h).2]

/-- The centers of the half discs are one point of `|W|`. -/
lemma center (m : ℕ) : (poly W).pt (circ W.length (s.u m)) = (poly W).pt (circ W.length (s.u 0)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, ← s.h_mid (m + 1) 0, ← s.h_mid m 1]
    exact (s.glue_h m (by simp)).symm

/-- Points of the half discs that are the same point of the disc with `k` sectors are glued. -/
lemma of_a {m m' : ℕ} {ρ ρ' θ θ' : ℝ} (hρ : ρ ∈ I) (hθ : θ ∈ I) (hρ' : ρ' ∈ I) (hθ' : θ' ∈ I)
    (hm : m < k) (hm' : m' < k) (e : a k m ρ θ = a k m' ρ' θ') :
    (poly W).pt (s.h m ρ θ) = (poly W).pt (s.h m' ρ' θ') := by
  have e0 := congrArg norm e
  simp only [a, norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1,
    abs_of_nonneg hρ'.1] at e0
  subst e0
  by_cases h0 : ρ = 0
  · rw [h0, h_mid, h_mid, center, s.center m']
  have e : circ k (m + θ) = circ k (m' + θ') :=
    Subtype.ext (mul_left_cancel₀ (by exact_mod_cast h0) e)
  have mk : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
  have mk' : (m' : ℝ) + 1 ≤ k := by exact_mod_cast hm'
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have m0' : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
  have key {m m' : ℕ} {θ θ' : ℝ} (hθ : θ ∈ I) (hθ' : θ' ∈ I) (l : m < m') (e : (m : ℝ) + θ = m' + θ') :
      (poly W).pt (s.h m ρ θ) = (poly W).pt (s.h m' ρ θ') := by
    have l' : (m : ℝ) + 1 ≤ m' := by exact_mod_cast l
    obtain rfl : θ = 1 := by linarith [hθ.2, hθ'.1]
    obtain rfl : θ' = 0 := by linarith [hθ.2, hθ'.1]
    obtain rfl : m + 1 = m' := by exact_mod_cast (by linarith : (m : ℝ) + 1 = m')
    exact s.glue_h m hρ
  -- the last sector is followed by the first one
  have last {m m' : ℕ} {θ θ' : ℝ} (hθ : θ ∈ I) (hθ' : θ' ∈ I) (hm' : m' < k) (h1 : (m : ℝ) + θ = 0)
      (h2 : (m' : ℝ) + θ' = k) : (poly W).pt (s.h m ρ θ) = (poly W).pt (s.h m' ρ θ') := by
    have mk' : (m' : ℝ) + 1 ≤ k := by exact_mod_cast hm'
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    obtain rfl : θ = 0 := by linarith [hθ.1]
    obtain rfl : θ' = 1 := by linarith [hθ'.2]
    obtain rfl : m = 0 := by exact_mod_cast (by linarith : (m : ℝ) = 0)
    obtain rfl : m' + 1 = k := by exact_mod_cast h2
    rw [s.glue_h m' hρ]
    exact congrArg _ (s.h_mod (by simp [Nat.ModEq]) _ _)
  rcases circ_eq s.pos ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩ e
    with e | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases lt_trichotomy m m' with l | rfl | l
    · exact key hθ hθ' l e
    · rw [add_left_cancel e]
    · exact (key hθ' hθ l e.symm).symm
  · exact last hθ hθ' hm' h1 h2
  · exact (last hθ' hθ hm h2 h1).symm

end Star
end
end Arche.Lessons.SurfaceWords.SectorDisc
