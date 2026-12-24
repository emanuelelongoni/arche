import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Waves with viscosity between two constant values

The certificate of `ana.conservation.viscous-profile.proof`. One integration turns the equation for the
profile into `w' = f(w) - cw - A`, an equation of the first order between two zeros of its right side.
-/

open Set Filter Topology
open scoped NNReal

namespace Arche.Lessons.ConservationLaws.Profile
noncomputable section

variable {f w : ℝ → ℝ} {c ε um up m b : ℝ}

/-- `u_t + f(u)_x = ε u_xx` at every point of the plane. -/
def Viscous (f : ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, deriv (fun t => u x t) t + deriv (fun x => f (u x t)) x
    = ε * deriv (deriv (fun x => u x t)) x

/-- `u_ε(x,t) = w((x-ct)/ε)`. -/
def wave (w : ℝ → ℝ) (c ε : ℝ) : ℝ → ℝ → ℝ := fun x t => w ((x - c * t) / ε)

/-- Condition (a) for a given profile `w`. -/
structure IsProfile (f : ℝ → ℝ) (um up c : ℝ) (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 w
  bot : Tendsto w atBot (𝓝 um)
  top : Tendsto w atTop (𝓝 up)
  eq : ∀ ε, 0 < ε → Viscous f ε (wave w c ε)

/-! ### Step 1 -/

/-- Step 1. The function `u_ε` satisfies the equation iff `w' = f(w) - cw - A` for a constant `A`. -/
theorem step1 (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 2 w) (hε : 0 < ε) :
    Viscous f ε (wave w c ε) ↔ ∃ A, ∀ y, deriv w y = f (w y) - c * w y - A := by
  have dw : ∀ y, HasDerivAt w (deriv w y) y := fun y =>
    (hw.differentiable (by norm_num) y).hasDerivAt
  have hw' : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) w by simpa [one_add_one_eq_two] using hw)).2.2
  have ddw : ∀ y, HasDerivAt (deriv w) (deriv (deriv w) y) y := fun y =>
    (hw'.differentiable (by norm_num) y).hasDerivAt
  have dfw : ∀ y, HasDerivAt (fun y => f (w y)) (deriv f (w y) * deriv w y) y := fun y =>
    (hf.differentiable (by norm_num) (w y)).hasDerivAt.comp y (dw y)
  have ix : ∀ x t, HasDerivAt (fun x => (x - c * t) / ε) (1 / ε) x := fun x t =>
    ((hasDerivAt_id x).sub_const _).div_const _
  have it : ∀ x t, HasDerivAt (fun t => (x - c * t) / ε) (-c / ε) t := fun x t => by
    simpa using (((hasDerivAt_id t).const_mul c).const_sub x).div_const ε
  -- With `y = (x-ct)/ε` the equation is `(1/ε)(-cw' + f(w)') = (1/ε) w''`.
  have key : Viscous f ε (wave w c ε) ↔
      ∀ y, -c * deriv w y + deriv f (w y) * deriv w y = deriv (deriv w) y := by
    have pt : ∀ x t, (deriv (fun t => wave w c ε x t) t + deriv (fun x => f (wave w c ε x t)) x
        = ε * deriv (deriv (fun x => wave w c ε x t)) x) ↔
        -c * deriv w ((x - c*t)/ε) + deriv f (w ((x - c*t)/ε)) * deriv w ((x - c*t)/ε)
          = deriv (deriv w) ((x - c*t)/ε) := by
      intro x t
      have h1 : deriv (fun t => wave w c ε x t) t = deriv w ((x - c*t)/ε) * (-c/ε) :=
        ((dw _).comp t (it x t)).deriv
      have h2 : deriv (fun x => f (wave w c ε x t)) x =
          deriv f (w ((x - c*t)/ε)) * deriv w ((x - c*t)/ε) * (1/ε) :=
        ((dfw _).comp x (ix x t)).deriv
      have h3 : deriv (fun x => wave w c ε x t) = fun x => deriv w ((x - c*t)/ε) * (1/ε) :=
        funext fun x => ((dw _).comp x (ix x t)).deriv
      have h4 : deriv (deriv (fun x => wave w c ε x t)) x =
          deriv (deriv w) ((x - c*t)/ε) * (1/ε) * (1/ε) := by
        rw [h3]
        exact (((ddw _).comp x (ix x t)).mul_const _).deriv
      rw [h1, h2, h4]
      field_simp
    constructor
    · intro h y
      simpa [hε.ne'] using (pt (ε * y) 0).mp (h _ _)
    · exact fun h x t => (pt x t).mpr (h _)
  -- So `w' - f(w) + cw` has the derivative `0`.
  have dH : ∀ y, HasDerivAt (fun y => deriv w y - f (w y) + c * w y)
      (deriv (deriv w) y - deriv f (w y) * deriv w y + c * deriv w y) y := fun y =>
    ((ddw y).sub (dfw y)).add ((dw y).const_mul c)
  rw [key]
  constructor
  · intro h
    refine ⟨-(deriv w 0 - f (w 0) + c * w 0), fun y => ?_⟩
    have := is_const_of_deriv_eq_zero (fun y => (dH y).differentiableAt)
      (fun y => by rw [(dH y).deriv, ← h y]; ring) y 0
    linarith
  · rintro ⟨A, h⟩ y
    have e : (fun y => deriv w y - f (w y) + c * w y) = fun _ => -A :=
      funext fun y => by rw [h y]; ring
    have := (dH y).deriv
    rw [e, deriv_const] at this
    linarith

/-! ### Step 2 -/

lemma reflect {w w' : ℝ → ℝ} (hd : ∀ y, HasDerivAt w (w' y) y) (y : ℝ) :
    HasDerivAt (fun y => w (-y)) (-w' (-y)) y := by
  have := (hd (-y)).comp y (hasDerivAt_neg y)
  rwa [mul_neg_one] at this

/-- If `w` has a finite limit and `w'` has a limit at `∞`, the second limit is `0`. -/
lemma slope_limit {w w' : ℝ → ℝ} (hd : ∀ y, HasDerivAt w (w' y) y) {l d : ℝ}
    (hl : Tendsto w atTop (𝓝 l)) (h' : Tendsto w' atTop (𝓝 d)) : d = 0 := by
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have mv : ∀ y : ℝ, ∃ ξ ∈ Ioo y (y+1), w' ξ = w (y+1) - w y := fun y => by
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope w w' (by linarith : y < y+1)
      hc.continuousOn (fun x _ => hd x)
    exact ⟨ξ, hξ, by rw [e]; simp⟩
  choose ξ hξ e using mv
  have t1 : Tendsto (fun y => w' (ξ y)) atTop (𝓝 d) :=
    h'.comp (tendsto_atTop_mono (fun y => (hξ y).1.le) tendsto_id)
  have t2 : Tendsto (fun y => w (y+1) - w y) atTop (𝓝 (l - l)) :=
    (hl.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).sub hl
  rw [sub_self] at t2
  exact tendsto_nhds_unique (t1.congr e) t2

lemma slope_limit_bot {w w' : ℝ → ℝ} (hd : ∀ y, HasDerivAt w (w' y) y) {l d : ℝ}
    (hl : Tendsto w atBot (𝓝 l)) (h' : Tendsto w' atBot (𝓝 d)) : d = 0 := by
  have := slope_limit (w := fun y => w (-y)) (w' := fun y => -w' (-y))
    (reflect hd)
    (hl.comp tendsto_neg_atTop_atBot) (h'.comp tendsto_neg_atTop_atBot).neg
  linarith

/-- Two solutions of `w' = G(w)` with values in a bounded interval that agree at a point are equal. -/
lemma unique {G v w : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {a b : ℝ}
    (hv : ∀ y, HasDerivAt v (G (v y)) y) (hvs : ∀ y, v y ∈ Icc a b)
    (hw : ∀ y, HasDerivAt w (G (w y)) y) (hws : ∀ y, w y ∈ Icc a b) {y₀ : ℝ}
    (h : v y₀ = w y₀) : v = w := by
  obtain ⟨K, hK⟩ := (hG.locallyLipschitz.locallyLipschitzOn
    (s := Icc a b)).exists_lipschitzOnWith_of_compact isCompact_Icc
  exact ODE_solution_unique_univ (v := fun _ => G) (s := fun _ => Icc a b) (K := K)
    (fun _ => hK) (fun t => ⟨hv t, hvs t⟩) (fun t => ⟨hw t, hws t⟩) h

lemma bounded_of_limits {w : ℝ → ℝ} (hc : Continuous w) {l r : ℝ} (hl : Tendsto w atBot (𝓝 l))
    (hr : Tendsto w atTop (𝓝 r)) : ∃ a b, ∀ y, w y ∈ Icc a b := by
  obtain ⟨p, hp⟩ := eventually_atBot.mp (hl.eventually (Ioo_mem_nhds (sub_one_lt l) (lt_add_one l)))
  obtain ⟨q, hq⟩ := eventually_atTop.mp (hr.eventually (Ioo_mem_nhds (sub_one_lt r) (lt_add_one r)))
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := p) (b := q)).bddAbove_image hc.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := p) (b := q)).bddBelow_image hc.continuousOn
  refine ⟨min B (min (l-1) (r-1)), max A (max (l+1) (r+1)), fun y => ?_⟩
  rcases le_total y p with h | h
  · have := hp y h; constructor
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans this.1.le)
    · exact this.2.le.trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_total q y with h' | h'
  · have := hq y h'; constructor
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans this.1.le)
    · exact this.2.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact ⟨(min_le_left _ _).trans (hB ⟨y, ⟨h, h'⟩, rfl⟩), (hA ⟨y, ⟨h, h'⟩, rfl⟩).trans (le_max_left _ _)⟩

/-- Condition (b): `c` is the slope `m` of the chord `ℓ(k) = mk + b`, and the graph of `f` lies strictly
above the chord if `u_- < u_+`, strictly below it if `u_- > u_+`. -/
def Gap (f : ℝ → ℝ) (um up c m b : ℝ) : Prop :=
  c = m ∧ (um < up → ∀ k ∈ Ioo um up, m * k + b < f k) ∧
    (up < um → ∀ k ∈ Ioo up um, f k < m * k + b)

/-- Step 2. Part (a) implies (b). -/
theorem step2 (hf : ContDiff ℝ 1 f) (hne : um ≠ up) (hm : m * um + b = f um)
    (hp : m * up + b = f up) (h : IsProfile f um up c w) : Gap f um up c m b := by
  obtain ⟨A, hA⟩ := (step1 hf h.smooth one_pos).mp (h.eq 1 one_pos)
  let G : ℝ → ℝ := fun k => f k - c * k - A
  have hG : ContDiff ℝ 1 G := (hf.sub (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hd : ∀ y, HasDerivAt w (G (w y)) y := fun y => by
    have := (h.smooth.differentiable (by norm_num) y).hasDerivAt
    rwa [hA y] at this
  have cw : Continuous w := h.smooth.continuous
  have zp : G up = 0 := slope_limit hd h.top ((hG.continuous.tendsto _).comp h.top)
  have zm : G um = 0 := slope_limit_bot hd h.bot ((hG.continuous.tendsto _).comp h.bot)
  -- `c` is the slope of the chord, and `G = f - ℓ`.
  have hc : c = m := by
    have : (c - m) * (up - um) = 0 := by simp only [G] at zp zm; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne.symm))
  have gap : ∀ k, G k = f k - (m * k + b) := fun k => by
    simp only [G] at zm ⊢; rw [hc] at zm ⊢; linarith
  -- `G(w)` has no zeros, since otherwise `w` is constant.
  obtain ⟨p, q, hb⟩ := bounded_of_limits cw h.bot h.top
  have nz : ∀ y, G (w y) ≠ 0 := by
    intro y₀ h0
    have e : w = fun _ => w y₀ := unique hG hd hb
      (fun y => by simpa only [h0] using hasDerivAt_const y (w y₀)) (fun _ => hb y₀) rfl
    have h1 := h.bot; have h2 := h.top
    rw [e] at h1 h2
    exact hne ((tendsto_nhds_unique h1 tendsto_const_nhds).trans
      (tendsto_nhds_unique h2 tendsto_const_nhds).symm)
  -- So it has a constant sign.
  have cG : Continuous fun y => G (w y) := hG.continuous.comp cw
  have sign : (∀ y, 0 < G (w y)) ∨ ∀ y, G (w y) < 0 := by
    by_contra! hcon
    obtain ⟨⟨y₁, h1⟩, y₂, h2⟩ := hcon
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge cG ⟨y₁, h1⟩ ⟨y₂, h2⟩
    exact nz y hy
  refine ⟨hc, fun hlt k hk => ?_, fun hlt k hk => ?_⟩
  · obtain ⟨y, rfl⟩ : k ∈ range w := mem_range_of_exists_le_of_exists_ge cw
      ((h.bot.eventually (gt_mem_nhds hk.1)).exists.imp fun _ => le_of_lt)
      ((h.top.eventually (lt_mem_nhds hk.2)).exists.imp fun _ => le_of_lt)
    rcases sign with s | s
    · have := s y; rw [gap] at this; linarith
    · have an : Antitone w := antitone_of_hasDerivAt_nonpos hd fun y => (s y).le
      exact absurd ((an.le_of_tendsto h.top 0).trans (an.ge_of_tendsto h.bot 0)) (not_le.mpr hlt)
  · obtain ⟨y, rfl⟩ : k ∈ range w := mem_range_of_exists_le_of_exists_ge cw
      ((h.top.eventually (gt_mem_nhds hk.1)).exists.imp fun _ => le_of_lt)
      ((h.bot.eventually (lt_mem_nhds hk.2)).exists.imp fun _ => le_of_lt)
    rcases sign with s | s
    · have mo : Monotone w := monotone_of_hasDerivAt_nonneg hd fun y => (s y).le
      exact absurd ((mo.le_of_tendsto h.bot 0).trans (mo.ge_of_tendsto h.top 0)) (not_le.mpr hlt)
    · have := s y; rw [gap] at this; linarith

/-! ### Step 3 -/

/-- A bounded Lipschitz right side: the local solutions of Picard's theorem exist on every interval
`[-n,n]`, and by uniqueness they fit together. -/
lemma global {H : ℝ → ℝ} {K B : ℝ≥0} (hK : LipschitzWith K H) (hB : ∀ k, ‖H k‖ ≤ B) (k₀ : ℝ) :
    ∃ w : ℝ → ℝ, w 0 = k₀ ∧ ∀ y, HasDerivAt w (H (w y)) y := by
  have loc : ∀ n : ℕ, ∃ α : ℝ → ℝ, α 0 = k₀ ∧
      ∀ t ∈ Ioo (-(n+1) : ℝ) (n+1), HasDerivAt α (H (α t)) t := by
    intro n
    have z : (0:ℝ) ∈ Icc (-(n+1) : ℝ) (n+1) := ⟨by linarith [n.cast_nonneg (α := ℝ)], by positivity⟩
    have P : IsPicardLindelof (fun _ => H) (tmin := -(n+1)) (tmax := n+1) ⟨0, z⟩ k₀
        (B * (n+1)) 0 B K :=
      { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ k _ => hB k
        mul_max_le := by simp }
    obtain ⟨α, h0, h⟩ := P.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h0, fun t ht => (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 h using loc
  have agree : ∀ n m : ℕ, n ≤ m → ∀ t ∈ Ioo (-(n+1) : ℝ) (n+1), α n t = α m t := by
    intro n m hnm t ht
    have hc : (n:ℝ) ≤ m := by exact_mod_cast hnm
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => H) (s := fun _ => univ) (K := K)
      (t₀ := 0) (fun _ _ => hK.lipschitzOnWith) ⟨by linarith [n.cast_nonneg (α := ℝ)], by positivity⟩
      (fun t ht => ⟨h n t ht, trivial⟩)
      (fun t ht => ⟨h m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩) ((h0 n).trans (h0 m).symm) ht
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simpa using h0 0, fun y => ?_⟩
  let N := ⌈|y|⌉₊ + 1
  have near : ∀ᶠ t in 𝓝 y, α ⌈|t|⌉₊ t = α N t := by
    have : ∀ᶠ t in 𝓝 y, |t| < (N:ℝ) := (continuous_abs.tendsto y).eventually
      (gt_mem_nhds (by push_cast [N]; linarith [Nat.le_ceil |y|]))
    filter_upwards [this] with t ht
    refine agree _ _ (Nat.ceil_le.mpr ht.le) t ?_
    have := abs_le.mp (Nat.le_ceil |t|)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hy : y ∈ Ioo (-(N+1) : ℝ) (N+1) := by
    have := abs_le.mp (Nat.le_ceil |y|)
    push_cast [N]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have := (h N y hy).congr_of_eventuallyEq near
  rwa [← near.self_of_nhds] at this

/-- The solution through a point strictly between two zeros `p < q` of `G` exists for all times and stays
strictly between them. -/
lemma between {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {p q k₀ : ℝ} (hk : k₀ ∈ Ioo p q)
    (zp : G p = 0) (zq : G q = 0) :
    ∃ w : ℝ → ℝ, w 0 = k₀ ∧ (∀ y, HasDerivAt w (G (w y)) y) ∧ ∀ y, w y ∈ Ioo p q := by
  have hpq : p ≤ q := (hk.1.trans hk.2).le
  obtain ⟨K, hK⟩ := (hG.locallyLipschitz.locallyLipschitzOn
    (s := Icc p q)).exists_lipschitzOnWith_of_compact isCompact_Icc
  let H : ℝ → ℝ := fun k => G (projIcc p q hpq k)
  have hH : LipschitzWith K H := by
    have := (hK.to_restrict).comp (LipschitzWith.projIcc hpq)
    rwa [mul_one] at this
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := p) (b := q)).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB p ⟨le_rfl, hpq⟩)
  obtain ⟨w, w0, hw⟩ := global hH (B := ⟨B, B0⟩) (fun k => hB _ (projIcc p q hpq k).2) k₀
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun y => (hw y).continuousAt
  -- The constants `p` and `q` are solutions, and solutions do not cross.
  have ne : ∀ r, H r = 0 → r ≠ k₀ → ∀ y, w y ≠ r := by
    intro r hr hrk y hy
    have : w = fun _ => r := ODE_solution_unique_univ (v := fun _ => H) (s := fun _ => univ) (K := K)
      (t₀ := y) (fun _ => hH.lipschitzOnWith) (fun t => ⟨hw t, trivial⟩)
      (fun t => ⟨by simpa only [hr] using hasDerivAt_const t r, trivial⟩) hy
    exact hrk (by rw [← w0, this])
  have Hp : H p = 0 := by simp only [H]; rw [projIcc_left]; exact zp
  have Hq : H q = 0 := by simp only [H]; rw [projIcc_right]; exact zq
  have stay : ∀ y, w y ∈ Ioo p q := by
    intro y
    constructor
    · by_contra! hc
      obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge cw ⟨y, hc⟩ ⟨0, w0 ▸ hk.1.le⟩
      exact ne p Hp hk.1.ne z hz
    · by_contra! hc
      obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge cw ⟨0, w0 ▸ hk.2.le⟩ ⟨y, hc⟩
      exact ne q Hq hk.2.ne' z hz
  refine ⟨w, w0, fun y => ?_, stay⟩
  have := hw y
  simp only [H] at this
  rwa [projIcc_of_mem hpq (Ioo_subset_Icc_self (stay y))] at this

/-- An increasing solution that stays between two zeros with no zero in between runs from one to the
other. -/
lemma limits {G : ℝ → ℝ} (hG : Continuous G) {p q : ℝ} (pos : ∀ k ∈ Ioo p q, 0 < G k) {w : ℝ → ℝ}
    (hw : ∀ y, HasDerivAt w (G (w y)) y) (hs : ∀ y, w y ∈ Ioo p q) :
    Tendsto w atBot (𝓝 p) ∧ Tendsto w atTop (𝓝 q) := by
  have mo : StrictMono w := strictMono_of_hasDerivAt_pos hw fun y => pos _ (hs y)
  obtain ⟨l, hl⟩ : ∃ l, Tendsto w atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciSup mo.monotone ⟨q, by rintro _ ⟨y, rfl⟩; exact (hs y).2.le⟩⟩
  obtain ⟨r, hr⟩ : ∃ l, Tendsto w atBot (𝓝 l) :=
    ⟨_, tendsto_atBot_ciInf mo.monotone ⟨p, by rintro _ ⟨y, rfl⟩; exact (hs y).1.le⟩⟩
  have zl : G l = 0 := slope_limit hw hl ((hG.tendsto _).comp hl)
  have zr : G r = 0 := slope_limit_bot hw hr ((hG.tendsto _).comp hr)
  have l1 : w 0 ≤ l := mo.monotone.ge_of_tendsto hl 0
  have r1 : r ≤ w 0 := mo.monotone.le_of_tendsto hr 0
  have l2 : l ≤ q := le_of_tendsto' hl fun y => (hs y).2.le
  have r2 : p ≤ r := ge_of_tendsto' hr fun y => (hs y).1.le
  have el : l = q := l2.eq_of_not_lt fun h => (pos l ⟨(hs 0).1.trans_le l1, h⟩).ne' zl
  have er : r = p := (r2.eq_of_not_lt fun h => (pos r ⟨h, r1.trans_lt (hs 0).2⟩).ne' zr).symm
  exact ⟨er ▸ hr, el ▸ hl⟩

/-- Step 3, first half. Part (b) implies (a). -/
theorem step3 (hf : ContDiff ℝ 1 f) (hne : um ≠ up) (hm : m * um + b = f um)
    (hp : m * up + b = f up) (h : Gap f um up c m b) : ∃ w, IsProfile f um up c w := by
  obtain ⟨rfl, h1, h2⟩ := h
  let G : ℝ → ℝ := fun k => f k - (c * k + b)
  have hG : ContDiff ℝ 1 G := hf.sub ((contDiff_const.mul contDiff_id).add contDiff_const)
  have zm : G um = 0 := by simp only [G]; linarith
  have zp : G up = 0 := by simp only [G]; linarith
  have fin : ∀ w : ℝ → ℝ, (∀ y, HasDerivAt w (G (w y)) y) → Tendsto w atBot (𝓝 um) →
      Tendsto w atTop (𝓝 up) → IsProfile f um up c w := by
    intro w hw hb ht
    have e : deriv w = fun y => G (w y) := funext fun y => (hw y).deriv
    have d : Differentiable ℝ w := fun y => (hw y).differentiableAt
    have c1 : ContDiff ℝ 1 w := contDiff_one_iff_deriv.mpr ⟨d, by
      rw [e]; exact hG.continuous.comp d.continuous⟩
    have c2 : ContDiff ℝ 2 w := by
      rw [← one_add_one_eq_two]
      exact contDiff_succ_iff_deriv.mpr ⟨d, by simp, by rw [e]; exact hG.comp c1⟩
    exact ⟨c2, hb, ht, fun ε hε => (step1 hf c2 hε).mpr
      ⟨b, fun y => by rw [(hw y).deriv]; simp only [G]; ring⟩⟩
  rcases hne.lt_or_gt with hlt | hlt
  · obtain ⟨w, -, hw, hs⟩ := between hG (k₀ := (um+up)/2) ⟨by linarith, by linarith⟩ zm zp
    obtain ⟨l1, l2⟩ := limits hG.continuous (fun k hk => sub_pos.mpr (h1 hlt k hk)) hw hs
    exact ⟨w, fin w hw l1 l2⟩
  · -- The solution decreases; read it backwards.
    obtain ⟨w, -, hw, hs⟩ := between hG (k₀ := (um+up)/2) ⟨by linarith, by linarith⟩ zp zm
    obtain ⟨l1, l2⟩ := limits (G := fun k => -G k) (w := fun y => w (-y)) hG.continuous.neg
      (fun k hk => neg_pos.mpr (sub_neg.mpr (h2 hlt k hk)))
      (reflect hw) (fun y => hs _)
    refine ⟨w, fin w hw ?_ ?_⟩
    · simpa [Function.comp_def] using l2.comp tendsto_neg_atBot_atTop
    · simpa [Function.comp_def] using l1.comp tendsto_neg_atTop_atBot

/-- Step 3, second half. The limits for `ε → 0`. -/
theorem vanishing (hb : Tendsto w atBot (𝓝 um)) (ht : Tendsto w atTop (𝓝 up)) (x t : ℝ) :
    (x < c * t → Tendsto (fun ε => wave w c ε x t) (𝓝[>] 0) (𝓝 um)) ∧
    (c * t < x → Tendsto (fun ε => wave w c ε x t) (𝓝[>] 0) (𝓝 up)) := by
  constructor <;> intro h
  · refine hb.comp (g := w) (f := fun ε => (x - c*t)/ε) ?_
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr h)
  · refine ht.comp (g := w) (f := fun ε => (x - c*t)/ε) ?_
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr h)

/-- ana.conservation.viscous-profile.proof. Here `k ↦ mk + b` is the linear function `ℓ` with
`ℓ(u_±) = f(u_±)`. -/
theorem viscous_profile (hf : ContDiff ℝ 1 f) (hne : um ≠ up) (hm : m * um + b = f um)
    (hp : m * up + b = f up) :
    ((∃ w, IsProfile f um up c w) ↔ Gap f um up c m b) ∧
    ∀ w, IsProfile f um up c w → ∀ x t,
      (x < c * t → Tendsto (fun ε => wave w c ε x t) (𝓝[>] 0) (𝓝 um)) ∧
      (c * t < x → Tendsto (fun ε => wave w c ε x t) (𝓝[>] 0) (𝓝 up)) :=
  ⟨⟨fun ⟨_, h⟩ => step2 hf hne hm hp h, step3 hf hne hm hp⟩, fun _ h => vanishing h.bot h.top⟩

/-- ana.conservation.viscous-profile, the flux `u²/2`: condition (b) says `u_- > u_+` and
`c = (u_- + u_+)/2`. -/
theorem burgers_gap (hne : um ≠ up) (hm : m * um + b = um^2/2) (hp : m * up + b = up^2/2) :
    Gap (fun k => k^2/2) um up c m b ↔ up < um ∧ c = (um + up)/2 := by
  have em : m = (um + up)/2 := by
    have : (m - (um+up)/2) * (um - up) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne))
  have gap : ∀ k, k^2/2 - (m*k + b) = (k - um)*(k - up)/2 := fun k => by
    have : b = um^2/2 - m*um := by linarith
    rw [this, em]; ring
  constructor
  · rintro ⟨rfl, h1, -⟩
    refine ⟨hne.lt_or_gt.resolve_left fun hlt => ?_, em⟩
    have := h1 hlt ((um+up)/2) ⟨by linarith, by linarith⟩
    have g := gap ((um+up)/2)
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt)]
  · rintro ⟨hlt, hc⟩
    refine ⟨hc.trans em.symm, fun h => absurd h hlt.not_gt, fun _ k hk => ?_⟩
    have := mul_pos (sub_pos.mpr hk.2) (sub_pos.mpr hk.1)
    linarith [gap k]

/-- ana.conservation.viscous-profile, the wave for `u_- = 1`, `u_+ = -1`, `c = 0`. -/
theorem burgers_wave : IsProfile (fun k => k^2/2) 1 (-1) 0
    (fun y => -((Real.exp (y/2) - Real.exp (-y/2)) / (Real.exp (y/2) + Real.exp (-y/2)))) := by
  have pos : ∀ y : ℝ, 0 < Real.exp (y/2) + Real.exp (-y/2) := fun y => by positivity
  have c2 : ContDiff ℝ 2
      (fun y : ℝ => -((Real.exp (y/2) - Real.exp (-y/2)) / (Real.exp (y/2) + Real.exp (-y/2)))) :=
    (ContDiff.div (by fun_prop) (by fun_prop) fun y => (pos y).ne').neg
  have f1 : ∀ y : ℝ, -((Real.exp (y/2) - Real.exp (-y/2)) / (Real.exp (y/2) + Real.exp (-y/2))) =
      1 - 2 * (Real.exp y / (Real.exp y + 1)) := fun y => by
    have e : Real.exp (-y/2) = (Real.exp (y/2))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    have e' : Real.exp y = Real.exp (y/2) ^ 2 := by rw [← Real.exp_natCast_mul]; ring_nf
    have := Real.exp_pos (y/2)
    rw [e, e']; field_simp; ring
  have f2 : ∀ y : ℝ, -((Real.exp (y/2) - Real.exp (-y/2)) / (Real.exp (y/2) + Real.exp (-y/2))) =
      2 / (Real.exp y + 1) - 1 := fun y => by
    have := Real.exp_pos y
    rw [f1]; field_simp; ring
  refine ⟨c2, ?_, ?_, fun ε hε => (step1 (by fun_prop) c2 hε).mpr ⟨1/2, fun y => ?_⟩⟩
  · simp only [f2]
    have := (((Real.tendsto_exp_atBot.add_const 1).inv₀ (by norm_num)).const_mul 2).sub_const 1
    simpa [div_eq_mul_inv, show (2:ℝ) - 1 = 1 by norm_num] using this
  · simp only [f2]
    have := (((tendsto_atTop_add_const_right _ 1 Real.tendsto_exp_atTop).inv_tendsto_atTop).const_mul
      2).sub_const 1
    simpa [div_eq_mul_inv] using this
  · have dp : HasDerivAt (fun y : ℝ => Real.exp (y/2)) (Real.exp (y/2) * (1/2)) y :=
      ((hasDerivAt_id y).div_const 2).exp
    have dm : HasDerivAt (fun y : ℝ => Real.exp (-y/2)) (Real.exp (-y/2) * (-1/2)) y :=
      ((hasDerivAt_neg y).div_const 2).exp
    refine ((dp.sub dm).div (dp.add dm) (pos y).ne').neg.deriv.trans ?_
    have := (pos y).ne'
    simp only [Pi.add_apply, Pi.sub_apply]
    field_simp
    ring

end
end Arche.Lessons.ConservationLaws.Profile
