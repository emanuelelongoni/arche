import Arche.Lessons.GeoBlowUps.Resolution

/-! Simple crossings with the exceptional curves. -/

open Filter Topology
namespace Arche.Lessons.GeoBlowUps.Crossings
open Shared Points Orders Similar Resolution
noncomputable section
variable {F G h : ℂ × ℂ → ℂ} {m : ℕ}

/-- Two curves of order `1` have different tangents at `0`. -/
def Trans (g h : ℂ × ℂ → ℂ) : Prop := ∀ z, form g 0 1 z = 0 → form h 0 1 z = 0 → z = 0

/-- Condition (b) at one point; `D` lists the equations of the exceptional curves through it. -/
structure Simple (D : List (ℂ × ℂ → ℂ)) : Prop where
  order : ∀ h ∈ D, HasOrder h 0 1
  two : D.length ≤ 2
  trans : D.Pairwise Trans

open scoped Classical in
/-- The exceptional curves through the point `e` after a blow-up: the new one, `x = 0`, and the strict
transforms of those old ones that pass through `e`. -/
def above (D : List (ℂ × ℂ → ℂ)) (e : Pt) : List (ℂ × ℂ → ℂ) :=
  Prod.fst :: (D.filter fun h => chart h 1 e (base e) = 0).map fun h => next h 1 e

/-- The conditions (a), (b), (c) at one point over `0`, where `F` is the equation of the strict transform. -/
def Clean (F : ℂ × ℂ → ℂ) (D : List (ℂ × ℂ → ℂ)) : Prop :=
  (∀ k, HasOrder F 0 k → k ≤ 1) ∧ Simple D ∧ (F 0 = 0 → ∃ h, D = [h] ∧ Trans F h)

/-- After finitely many blow-ups, with at most `n` of them one over the other, the conditions hold at
all points over the given one. In each step only finitely many points still have to be blown up. -/
def Process : ℕ → (ℂ × ℂ → ℂ) → List (ℂ × ℂ → ℂ) → Prop
  | 0, F, D => Clean F D
  | n + 1, F, D => Clean F D ∨ ∃ m, HasOrder F 0 m ∧ 1 ≤ m ∧
      {e | ¬ Clean (next F m e) (above D e)}.Finite ∧ ∀ e, Process n (next F m e) (above D e)

lemma Process.succ {n : ℕ} : ∀ {F D}, Process n F D → Process (n + 1) F D := by
  induction n with
  | zero => intro F D h; exact Or.inl h
  | succ n ih =>
    rintro F D (h | ⟨m, o, m1, f, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, o, m1, f, fun e => ih (h e)⟩

lemma Process.mono {n k : ℕ} {D} (h : Process n F D) (l : n ≤ k) : Process k F D := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- There is no arc through `0` on both curves: they have no common branch. -/
def NoArc (F h : ℂ × ℂ → ℂ) : Prop := ∀ δ : ℂ → ℂ × ℂ, AnalyticAt ℂ δ 0 → δ 0 = 0 →
  ¬ (∀ᶠ s in 𝓝 0, δ s = 0) → (∀ᶠ s in 𝓝 0, F (δ s) = 0) → ¬ ∀ᶠ s in 𝓝 0, h (δ s) = 0

lemma base_fst (e : Pt) (w : ℂ × ℂ) : (base e + w).1 = w.1 := by cases e <;> simp [base]

/-- The equation of the strict transform, at a point of the exceptional curve. -/
lemma next_par (o : HasOrder F 0 m) (e : Pt) (w : ℂ × ℂ) :
    F (par e (base e + w)).1 = w.1 ^ m * next F m e w := by
  rw [chart_par o, base_fst]; rfl

lemma linear (o : HasOrder h 0 1) (z : ℂ × ℂ) :
    form h 0 1 z = z.1 * form h 0 1 (1, 0) + z.2 * form h 0 1 (0, 1) := by
  simp only [form_one o.an]
  have : z = z.1 • ((1 : ℂ), (0 : ℂ)) + z.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma nonzero (o : HasOrder h 0 1) : form h 0 1 (1, 0) ≠ 0 ∨ form h 0 1 (0, 1) ≠ 0 := by
  by_contra! n
  obtain ⟨z, hz⟩ := o.top
  rw [linear o, n.1, n.2] at hz; simp at hz

/-- On the exceptional curve the strict transform of a smooth curve has a simple zero. -/
lemma axis (o : HasOrder h 0 1) {e : Pt} (z : chart h 1 e (base e) = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ t, next h 1 e (0, t) = c * t := by
  rw [chart_base, linear o] at z
  have nz := nonzero o
  cases e with
  | some d =>
    simp only [dir, one_mul] at z
    refine ⟨form h 0 1 (0, 1), fun h0 => ?_, fun t => ?_⟩
    · rw [h0, mul_zero, add_zero] at z; exact nz.elim (· z) (· h0)
    · simp only [next, chart, base, Prod.mk_add_mk, add_zero]
      rw [strict_zero, linear o]
      linear_combination z
  | none =>
    simp only [dir, one_mul, zero_mul, zero_add] at z
    refine ⟨form h 0 1 (1, 0), fun h0 => nz.elim (· h0) (· z), fun t => ?_⟩
    simp only [next, chart, base, Prod.mk_add_mk, add_zero, zero_add]
    rw [strict_zero, form_swap, linear o]
    simp only [Prod.swap_prod_mk]
    linear_combination z

/-- The strict transform of a smooth curve is smooth. -/
lemma next_smooth (o : HasOrder h 0 1) {e : Pt} (z : chart h 1 e (base e) = 0) :
    HasOrder (next h 1 e) 0 1 := by
  obtain ⟨-, a2, a3, -⟩ := partsAB o le_rfl
  obtain ⟨k, ok, -⟩ := a2 e
  have k1 : k ≤ 1 := by simpa using a3 {e} (fun _ => k) (by simpa using ok)
  have k0 : k ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := ok.top
    simp [form, z] at hw
  obtain rfl : k = 1 := by omega
  exact (next_order o e 1).mpr ok

lemma fst_form (z : ℂ × ℂ) : form Prod.fst 0 1 z = z.1 := by
  rw [form_one analyticAt_fst, fderiv_fst]; rfl

lemma fst_order : HasOrder Prod.fst 0 1 :=
  ⟨analyticAt_fst, low_one rfl, (1, 0), by rw [fst_form]; exact one_ne_zero⟩

/-- Step 1: (b) stays true. -/
lemma simple_over {D : List (ℂ × ℂ → ℂ)} (s : Simple D) (e : Pt) : Simple (above D e) := by
  classical
  have one : (D.filter fun h => chart h 1 e (base e) = 0).length ≤ 1 := by
    -- two old curves have different directions
    by_contra! l
    have p := s.trans.filter (fun h => decide (chart h 1 e (base e) = 0))
    have mem : ∀ h ∈ D.filter (fun h => chart h 1 e (base e) = 0), chart h 1 e (base e) = 0 := fun h hh => by
      simpa using (List.mem_filter.mp hh).2
    generalize D.filter (fun h => chart h 1 e (base e) = 0) = L at l p mem
    match L, l with
    | g :: h :: L, _ =>
      have t : Trans g h := (List.pairwise_cons.mp p).1 h (by simp)
      have h1 := mem g (by simp)
      have h2 := mem h (by simp)
      rw [chart_base] at h1 h2
      exact dir_ne e (t _ h1 h2)
  have old : ∀ g ∈ (D.filter fun h => chart h 1 e (base e) = 0).map fun h => next h 1 e,
      HasOrder g 0 1 ∧ Trans Prod.fst g := by
    intro g hg
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hD, hz⟩ := List.mem_filter.mp hh
    have hz : chart h 1 e (base e) = 0 := by simpa using hz
    have o := s.order h hD
    refine ⟨next_smooth o hz, fun z h1 h2 => ?_⟩
    rw [fst_form] at h1
    obtain ⟨c, c0, hc⟩ := axis o hz
    have : form (next h 1 e) 0 1 z = (Polynomial.C (c * z.2) * Polynomial.X).coeff 1 := by
      refine form_poly _ (fun lam => ?_) 1
      rw [show (0 : ℂ × ℂ) + lam • z = (0, lam * z.2) by ext <;> simp [h1], hc]
      simp; ring
    rw [this, Polynomial.coeff_C_mul_X] at h2
    simp only [ite_true] at h2
    exact Prod.ext h1 ((mul_eq_zero.mp h2).resolve_left c0)
  refine ⟨?_, by simp only [above, List.length_cons, List.length_map]; omega, ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact fst_order
    · exact (old g hg).1
  · refine List.pairwise_cons.mpr ⟨fun g hg => (old g hg).2, ?_⟩
    generalize D.filter (fun h => chart h 1 e (base e) = 0) = L at one
    match L, one with
    | [], _ => simp
    | [g], _ => simp

/-- No branch of the strict transform is an exceptional curve. -/
lemma noArc_over {D : List (ℂ × ℂ → ℂ)} (o : HasOrder F 0 m) (s : Simple D) (n : ∀ h ∈ D, NoArc F h) (e : Pt) :
    ∀ h ∈ above D e, NoArc (next F m e) h := by
  classical
  intro g hg δ aδ δ0 nz hF hh
  have a1 : AnalyticAt ℂ (fun s => (δ s).1) 0 := analyticAt_fst.comp aδ
  have a2 : AnalyticAt ℂ (fun s => (δ s).2) 0 := analyticAt_snd.comp aδ
  rcases List.mem_cons.mp hg with rfl | hg
  · -- the new exceptional curve: the lowest form is not `0`
    have n2 : ¬ ∀ᶠ s in 𝓝 0, (δ s).2 = 0 := fun h2 => nz (by
      filter_upwards [hh, h2] with s h1 h2 using Prod.ext h1 h2)
    let p : ℂ → ℂ := fun t => next F m e (0, t)
    have ap : AnalyticAt ℂ p 0 := (next_analytic o e).comp_of_eq (f := fun t : ℂ => ((0 : ℂ), t))
      (analyticAt_const.prod analyticAt_id) rfl
    have zero : ∀ᶠ t in 𝓝 0, p t = 0 := by
      refine ap.frequently_zero_iff_eventually_zero.mp ?_
      have t : Tendsto (fun s => (δ s).2) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have := a2.continuousAt.tendsto; rw [δ0] at this
          exact this.mono_left nhdsWithin_le_nhds
        · exact a2.eventually_eq_zero_or_eventually_ne_zero.resolve_left n2
      refine t.frequently (Eventually.frequently ?_)
      filter_upwards [(hF.and hh).filter_mono nhdsWithin_le_nhds] with s hs
      have h1 : (δ s).1 = 0 := hs.2
      have : δ s = (0, (δ s).2) := Prod.ext h1 rfl
      simp only [p]; rw [← this]; exact hs.1
    obtain ⟨Q, -, -, h1, k, h2, -⟩ := lowest o
    have shift (c : ℂ) : Tendsto (fun t : ℂ => t - c) (𝓝 c) (𝓝 0) := by
      have : Continuous fun t : ℂ => t - c := by fun_prop
      simpa using this.tendsto c
    cases e with
    | some c =>
      have : mult F m (some c) = ⊤ := analyticOrderAt_eq_top.mpr (by
        filter_upwards [(shift c).eventually zero] with t ht
        simpa [p, next, chart, base, strict_zero] using ht)
      rw [h1 c] at this; exact ENat.natCast_ne_top _ this
    | none =>
      have : mult F m none = ⊤ := analyticOrderAt_eq_top.mpr (by
        filter_upwards [zero] with t ht
        simpa [p, next, chart, base, strict_zero, form_swap] using ht)
      rw [h2] at this; exact ENat.natCast_ne_top _ this
  · obtain ⟨h, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hD, hz⟩ := List.mem_filter.mp hf
    have hz : chart h 1 e (base e) = 0 := by simpa using hz
    have oh := s.order h hD
    by_cases n1 : ∀ᶠ s in 𝓝 0, (δ s).1 = 0
    · obtain ⟨c, c0, hc⟩ := axis oh hz
      apply nz
      filter_upwards [n1, hh] with s h1 h2
      have : δ s = (0, (δ s).2) := Prod.ext h1 rfl
      rw [this, hc] at h2
      rw [this, (mul_eq_zero.mp h2).resolve_left c0]; rfl
    · have aε : AnalyticAt ℂ (fun s => (par e (base e + δ s)).1) 0 :=
        (par_an e _).comp (analyticAt_const.fun_add aδ)
      refine n h hD (fun s => (par e (base e + δ s)).1) aε ?_ (fun z => n1 ?_) ?_ ?_
      · simp only [δ0, add_zero, par_base]
      · filter_upwards [z] with s hs
        have := par_fst_zero.mp hs; rwa [base_fst] at this
      · filter_upwards [hF] with s hs; rw [next_par o, hs, mul_zero]
      · filter_upwards [hh] with s hs; rw [next_par oh, hs, mul_zero]

/-! ### Step 2: the contact -/

lemma one_le {n : ℕ∞} (h : n ≠ 0) : 1 ≤ n := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr h)

/-- A curve through `0` with the parametrisation `γ`. -/
structure Param (γ : ℂ → ℂ × ℂ) : Prop where
  an : AnalyticAt ℂ γ 0
  zero : γ 0 = 0
  speed : deriv γ 0 ≠ 0

lemma quotient_analytic {f : ℂ → ℂ} (a : AnalyticAt ℂ f 0) (f0 : f 0 = 0) :
    ∃ g, AnalyticAt ℂ g 0 ∧ g 0 = deriv f 0 ∧ ∀ s, f s = s * g s := by
  obtain ⟨p, hp⟩ := a
  refine ⟨dslope f 0, ⟨_, hp.dslope_fslope⟩, dslope_same _ _, fun s => ?_⟩
  have := sub_smul_dslope f 0 s
  simp only [sub_zero, smul_eq_mul, f0] at this
  exact this.symm

/-- The transform of a smooth curve: its point is the tangent direction, and it crosses `x = 0`. -/
lemma lift_param {γ : ℂ → ℂ × ℂ} (p : Param γ) : ∃ e γ', Param γ' ∧ deriv (fun s => (γ' s).1) 0 ≠ 0 ∧
    ∀ᶠ s in 𝓝 0, (par e (base e + γ' s)).1 = γ s := by
  have a1 : AnalyticAt ℂ (fun s => (γ s).1) 0 := analyticAt_fst.comp p.an
  have a2 : AnalyticAt ℂ (fun s => (γ s).2) 0 := analyticAt_snd.comp p.an
  obtain ⟨g1, b1, h1, e1⟩ := quotient_analytic a1 (by simp [p.zero])
  obtain ⟨g2, b2, h2, e2⟩ := quotient_analytic a2 (by simp [p.zero])
  have dγ : deriv γ 0 = (g1 0, g2 0) := by
    rw [h1, h2]
    exact (a1.differentiableAt.hasDerivAt.prodMk a2.differentiableAt.hasDerivAt).deriv
  have make (x q : ℂ → ℂ) (ax : AnalyticAt ℂ x 0) (aq : AnalyticAt ℂ q 0) (x0 : x 0 = 0) (q0 : q 0 = 0)
      (dx : deriv x 0 ≠ 0) : Param (fun s => (x s, q s)) := by
    refine ⟨ax.prod aq, Prod.ext x0 q0, fun h => dx ?_⟩
    rw [(ax.differentiableAt.hasDerivAt.prodMk aq.differentiableAt.hasDerivAt).deriv] at h
    exact congrArg Prod.fst h
  by_cases c : g1 0 = 0
  · have c' : g2 0 ≠ 0 := fun h => p.speed (by rw [dγ, c, h]; rfl)
    refine ⟨none, fun s => ((γ s).2, g1 s / g2 s), make _ _ a2 (b1.fun_div b2 c') (by simp [p.zero])
      (by simp [c]) (by rw [← h2]; exact c'), by rw [← h2]; exact c', ?_⟩
    filter_upwards [b2.continuousAt.eventually_ne c'] with s hs
    ext
    · simp only [par, base, Prod.mk_add_mk, zero_add]; rw [e2, e1]; field_simp
    · simp [par, base]
  · refine ⟨some (g2 0 / g1 0), fun s => ((γ s).1, g2 s / g1 s - g2 0 / g1 0),
      make _ _ a1 ((b2.fun_div b1 c).fun_sub analyticAt_const) (by simp [p.zero]) (by simp)
      (by rw [← h1]; exact c), by rw [← h1]; exact c, ?_⟩
    filter_upwards [b1.continuousAt.eventually_ne c] with s hs
    ext
    · simp [par, base]
    · simp only [par, base, Prod.mk_add_mk, zero_add, add_sub_cancel]; rw [e2, e1]; field_simp

lemma order_one {x : ℂ → ℂ} (ax : AnalyticAt ℂ x 0) (x0 : x 0 = 0) (dx : deriv x 0 ≠ 0) :
    analyticOrderAt x 0 = 1 := by
  obtain ⟨g, ag, g0, e⟩ := quotient_analytic ax x0
  exact (ax.analyticOrderAt_eq_natCast (n := 1)).mpr ⟨g, ag, by rwa [g0], by simp [e]⟩

/-- Step 2: after the blow-up the contact with the new exceptional curve is `1`, and the contact with an
old curve is smaller by `1`. -/
lemma contact {γ γ' : ℂ → ℂ × ℂ} {e : Pt} (p' : Param γ') (d : deriv (fun s => (γ' s).1) 0 ≠ 0)
    (l : ∀ᶠ s in 𝓝 0, (par e (base e + γ' s)).1 = γ s) :
    analyticOrderAt (fun s => (γ' s).1) 0 = 1 ∧ ∀ g : ℂ × ℂ → ℂ, HasOrder g 0 1 →
      analyticOrderAt (fun s => g (γ s)) 0 = 1 + analyticOrderAt (fun s => next g 1 e (γ' s)) 0 := by
  have a1 : AnalyticAt ℂ (fun s => (γ' s).1) 0 := analyticAt_fst.comp p'.an
  have o1 := order_one a1 (by simp [p'.zero]) d
  refine ⟨o1, fun g o => ?_⟩
  have an : AnalyticAt ℂ (fun s => next g 1 e (γ' s)) 0 := (next_analytic o e).comp_of_eq p'.an p'.zero
  have : (fun s => g (γ s)) =ᶠ[𝓝 0] (fun s => (γ' s).1) * fun s => next g 1 e (γ' s) := by
    filter_upwards [l] with s hs
    rw [← hs, next_par o]; simp
  rw [analyticOrderAt_congr this, analyticOrderAt_mul a1 an, o1]

lemma speed_form {γ : ℂ → ℂ × ℂ} (p : Param γ) (o : HasOrder h 0 1) :
    HasDerivAt (fun s => h (γ s)) (form h 0 1 (deriv γ 0)) 0 := by
  rw [form_one o.an]
  have := o.an.differentiableAt.hasFDerivAt
  rw [← p.zero] at this ⊢
  exact this.comp_hasDerivAt 0 p.an.differentiableAt.hasDerivAt

/-- The contact is `1` only if the tangents are different. -/
lemma trans_of_contact {γ : ℂ → ℂ × ℂ} (p : Param γ) (oF : HasOrder F 0 1) (oh : HasOrder h 0 1)
    (z : ∀ᶠ s in 𝓝 0, F (γ s) = 0) (c : analyticOrderAt (fun s => h (γ s)) 0 = 1) : Trans F h := by
  have an : AnalyticAt ℂ (fun s => h (γ s)) 0 := oh.an.comp_of_eq p.an p.zero
  have hv : form h 0 1 (deriv γ 0) ≠ 0 := by
    intro h0
    have h1 := (speed_form p oh).deriv
    rw [h0] at h1
    obtain ⟨g, ag, g0, e⟩ := quotient_analytic an (by
      have := oh.low 0 one_pos 0; simpa [form, p.zero] using this)
    have ap : AnalyticAt ℂ (fun s : ℂ => s) 0 := analyticAt_id
    have : (fun s => h (γ s)) = (fun s => s) * g := funext e
    have oi : analyticOrderAt (fun s : ℂ => s) 0 = 1 := order_one ap rfl (by simp)
    rw [this, analyticOrderAt_mul ap ag, oi] at c
    have g1 : analyticOrderAt g 0 ≠ 0 := by
      rw [Ne, ag.analyticOrderAt_eq_zero, g0]; simpa using h1
    have : (1 : ℕ∞) + 1 ≤ 1 := by
      calc (1 : ℕ∞) + 1 ≤ 1 + analyticOrderAt g 0 := by gcongr; exact one_le g1
        _ = 1 := c
    exact absurd this (by decide)
  have Fv : form F 0 1 (deriv γ 0) = 0 := by
    have h1 := (speed_form p oF).deriv
    rw [← h1, Filter.EventuallyEq.deriv_eq (show (fun s => F (γ s)) =ᶠ[𝓝 0] fun _ => 0 from z)]; simp
  intro w h1 h2
  set v := deriv γ 0
  rw [linear oF] at h1 Fv
  rw [linear oh] at h2 hv
  have cross : w.1 * v.2 = w.2 * v.1 := by
    rcases nonzero oF with n | n <;> apply mul_right_cancel₀ n
    · linear_combination v.2 * h1 - w.2 * Fv
    · linear_combination w.1 * Fv - v.1 * h1
  have w1 : w.1 = 0 := mul_right_cancel₀ hv (by linear_combination v.1 * h2 + form h 0 1 (0, 1) * cross)
  have w2 : w.2 = 0 := mul_right_cancel₀ hv (by linear_combination v.2 * h2 - form h 0 1 (1, 0) * cross)
  exact Prod.ext w1 w2

/-! ### Step 3: the end -/

/-- What stays true in every step. -/
structure Valid (F : ℂ × ℂ → ℂ) (D : List (ℂ × ℂ → ℂ)) : Prop where
  simple : Simple D
  noArc : ∀ h ∈ D, NoArc F h

lemma Valid.above {D} (v : Valid F D) (o : HasOrder F 0 m) (e : Pt) : Valid (next F m e) (above D e) :=
  ⟨simple_over v.simple e, noArc_over o v.simple v.noArc e⟩

lemma clean_off {D} (v : Valid F D) {e : Pt} (h : chart F m e (base e) ≠ 0) :
    Clean (next F m e) (above D e) := by
  have n0 : next F m e 0 ≠ 0 := by simpa [next] using h
  refine ⟨fun k ok => ?_, simple_over v.simple e, fun h => absurd h n0⟩
  by_contra hk
  have := ok.low 0 (by omega) 0
  exact n0 (by simpa [form] using this)

/-- It is enough to look at the finitely many points of the strict transform. -/
lemma process_all {D} (v : Valid F D) (o : HasOrder F 0 m) (m1 : 1 ≤ m)
    (h : ∀ e, chart F m e (base e) = 0 → ∃ n, Process n (next F m e) (above D e)) :
    ∃ n, Process n F D := by
  classical
  have h' (e : Pt) : ∃ n, Process n (next F m e) (above D e) ∧ (chart F m e (base e) ≠ 0 → n = 0) := by
    by_cases h0 : chart F m e (base e) = 0
    · obtain ⟨n, hn⟩ := h e h0; exact ⟨n, hn, fun h => absurd h0 h⟩
    · exact ⟨0, clean_off v h0, fun _ => rfl⟩
  choose N hN N0 using h'
  refine ⟨(points_finite o m1).toFinset.sup N + 1, Or.inr ⟨m, o, m1, (points_finite o m1).subset fun e he => ?_,
    fun e => (hN e).mono ?_⟩⟩
  · by_contra h0; exact he (clean_off v h0)
  · by_cases h0 : chart F m e (base e) = 0
    · exact Finset.le_sup (f := N) (by simpa using h0)
    · rw [N0 e h0]; exact Nat.zero_le _

/-- The strict transform is smooth: the largest contact becomes smaller until it is `1` with one curve. -/
lemma smooth_process (K : ℕ) : ∀ (F : ℂ × ℂ → ℂ) (D : List (ℂ × ℂ → ℂ)) (γ : ℂ → ℂ × ℂ), Valid F D →
    HasOrder F 0 1 → Param γ → (∀ᶠ s in 𝓝 0, F (γ s) = 0) →
    (∀ h ∈ D, analyticOrderAt (fun s => h (γ s)) 0 ≤ K) → ∃ n, Process n F D := by
  classical
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro F D γ v o p z b
    obtain ⟨e, γ', p', d, l⟩ := lift_param p
    obtain ⟨c1, c2⟩ := contact p' d l
    -- the transform of the curve
    have an : AnalyticAt ℂ (fun s => next F 1 e (γ' s)) 0 := (next_analytic o e).comp_of_eq p'.an p'.zero
    have z' : ∀ᶠ s in 𝓝 0, next F 1 e (γ' s) = 0 := by
      have t := c2 F o
      rw [analyticOrderAt_eq_top.mpr z] at t
      refine analyticOrderAt_eq_top.mp ?_
      by_contra h
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
      rw [← hn] at t
      exact ENat.natCast_ne_top (1 + n) (by exact_mod_cast t.symm)
    have on : chart F 1 e (base e) = 0 := by
      have := z'.self_of_nhds; simpa [p'.zero, next] using this
    have o' := next_smooth o on
    have only (e' : Pt) (h : chart F 1 e' (base e') = 0) : e' = e := by
      by_contra n
      obtain ⟨-, -, -, B⟩ := partsAB o le_rfl
      exact (B e ((next_order o e 1).mp o')).2 e' n h
    have v' := v.above o e
    have bound : ∀ h ∈ (D.filter fun h => chart h 1 e (base e) = 0),
        analyticOrderAt (fun s => h (γ s)) 0 = 1 + analyticOrderAt (fun s => next h 1 e (γ' s)) 0 ∧
        analyticOrderAt (fun s => next h 1 e (γ' s)) 0 ≠ 0 := by
      intro h hh
      obtain ⟨hD, hz⟩ := List.mem_filter.mp hh
      have hz : chart h 1 e (base e) = 0 := by simpa using hz
      have oh := v.simple.order h hD
      refine ⟨c2 h oh, ?_⟩
      have an : AnalyticAt ℂ (fun s => next h 1 e (γ' s)) 0 := (next_analytic oh e).comp_of_eq p'.an p'.zero
      rw [Ne, an.analyticOrderAt_eq_zero]
      simp [p'.zero, next, hz]
    refine process_all v o le_rfl fun e' he' => ?_
    obtain rfl := only e' he'
    by_cases emp : (D.filter fun h => chart h 1 e' (base e') = 0) = []
    · -- only the newest exceptional curve is left
      have ov : above D e' = [Prod.fst] := by simp only [above]; rw [emp]; rfl
      refine ⟨0, fun k ok => (ok.unique o').le, v'.simple, fun _ => ⟨Prod.fst, ov, ?_⟩⟩
      exact trans_of_contact p' o' fst_order z' c1
    · obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ emp
      have b1 := b h (List.mem_filter.mp hh).1
      obtain ⟨b2, b3⟩ := bound h hh
      obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := Nat.exists_eq_succ_of_ne_zero (by
        rintro rfl
        rw [b2] at b1
        simp at b1)
      refine ih K (Nat.lt_succ_self K) _ _ γ' v' o' p' z' fun g hg => ?_
      have K1 : (1 : ℕ∞) ≤ K := by
        rw [b2, Nat.cast_succ, add_comm] at b1
        exact (one_le b3).trans ((ENat.add_le_add_iff_right (by decide)).mp b1)
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [c1]; exact K1
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
        have b1 := b h (List.mem_filter.mp hh).1
        rw [(bound h hh).1, Nat.cast_succ, add_comm] at b1
        exact (ENat.add_le_add_iff_right (by decide)).mp b1

/-- First the strict transform becomes smooth, and then the contacts become smaller. -/
lemma ends_process (n : ℕ) : ∀ (F : ℂ × ℂ → ℂ) (D : List (ℂ × ℂ → ℂ)) (m : ℕ), Ends n F → HasOrder F 0 m →
    Valid F D → ∃ n, Process n F D := by
  have small (F : ℂ × ℂ → ℂ) (D : List (ℂ × ℂ → ℂ)) (m : ℕ) (m1 : m ≤ 1) (o : HasOrder F 0 m) (v : Valid F D) :
      ∃ n, Process n F D := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp m1 with rfl | rfl
    · refine ⟨0, fun k ok => by rw [ok.unique o]; exact Nat.zero_le _, v.simple, fun h => ?_⟩
      obtain ⟨z, hz⟩ := o.top
      simp [form, h] at hz
    · -- a parametrisation of the smooth curve
      obtain ⟨φ, ψ, c, e⟩ := smooth o
      let γ : ℂ → ℂ × ℂ := fun s => φ (s, 0)
      have ai : AnalyticAt ℂ (fun s : ℂ => (s, (0 : ℂ))) 0 := analyticAt_id.prod analyticAt_const
      have aγ : AnalyticAt ℂ γ 0 := c.an.comp_of_eq ai rfl
      have di : HasDerivAt (fun s : ℂ => (s, (0 : ℂ))) (1, 0) 0 := (hasDerivAt_id (0 : ℂ)).prodMk (hasDerivAt_const _ _)
      have dγ : HasDerivAt γ (fderiv ℂ φ 0 (1, 0)) 0 := by
        have : HasFDerivAt φ (fderiv ℂ φ 0) ((0 : ℂ), (0 : ℂ)) := c.an.differentiableAt.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℂ => (s, (0 : ℂ))) 0 this di
      have p : Param γ := ⟨aγ, c.zero, by rw [dγ.deriv]; exact c.deriv_ne (by simp)⟩
      have z : ∀ᶠ s in 𝓝 0, F (γ s) = 0 := by
        have t : Tendsto (fun s : ℂ => (s, (0 : ℂ))) (𝓝 0) (𝓝 0) := ai.continuousAt.tendsto
        filter_upwards [t.eventually e] with s hs using hs
      -- the contacts are finite, because no exceptional curve is a branch
      have fin (h) (hD : h ∈ D) : analyticOrderAt (fun s => h (γ s)) 0 ≠ ⊤ := fun t => by
        refine v.noArc h hD γ aγ c.zero (fun g0 => p.speed ?_) z (analyticOrderAt_eq_top.mp t)
        rw [Filter.EventuallyEq.deriv_eq (show γ =ᶠ[𝓝 0] fun _ => 0 from g0)]; simp
      obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ h ∈ D, analyticOrderAt (fun s => h (γ s)) 0 ≤ K := by
        have simple := v.simple
        clear v
        induction D with
        | nil => exact ⟨0, by simp⟩
        | cons h D ih =>
          obtain ⟨K, hK⟩ := ih (fun g hg => fin g (List.mem_cons_of_mem _ hg)) ⟨fun g hg => simple.order g
            (List.mem_cons_of_mem _ hg), by have := simple.two; simp at this; omega, (List.pairwise_cons.mp simple.trans).2⟩
          obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (fin h List.mem_cons_self)
          refine ⟨max k K, fun g hg => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · rw [← hk]; exact_mod_cast le_max_left k K
          · exact (hK g hg).trans (by exact_mod_cast le_max_right k K)
      exact smooth_process K F D γ v o p z hK
  induction n with
  | zero => intro F D m h o v; exact small F D m (h m o) o v
  | succ n ih =>
    intro F D m h o v
    by_cases m2 : 2 ≤ m
    · refine process_all v o (by omega) fun e _ => ?_
      obtain ⟨-, a2, -, -⟩ := partsAB o (by omega)
      obtain ⟨k, ok, -⟩ := a2 e
      exact ih _ _ k (h m o m2 e) ((next_order o e k).mpr ok) (v.above o e)
    · exact small F D m (by omega) o v

/-- geo.blow-ups.crossings.proof. Let `F` be reduced with a positive order at `0`. After finitely many
blow-ups of points over `0`, at each point over `0`: (a) the strict transform has an order `≤ 1`, so it
is smooth where it passes; (b) the exceptional curves are smooth, at most two of them pass through the
point, and two of them have different tangents; (c) if the strict transform passes through the point,
exactly one exceptional curve does, and the tangents are different. -/
theorem crossings (o : HasOrder F 0 m) (m1 : 1 ≤ m) (r : Reduced F) :
    ¬ Clean F [] ∧ ∃ n, Process n F [] := by
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨h, h1, -⟩ := c.2.2 (by have := o.low 0 (by omega) 0; simpa [form] using this)
    simp at h1
  · obtain ⟨n, hn⟩ := Resolution.all m F o r
    exact ends_process n F [] m hn o ⟨⟨by simp, by simp, by simp⟩, by simp⟩
end
end Arche.Lessons.GeoBlowUps.Crossings
