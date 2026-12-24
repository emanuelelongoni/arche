import Arche.Lessons.GeoBlowUps.Points

/-! Orders after a blow-up: other coordinates, part (c), and the whole statement. -/

open Filter Topology
namespace Arche.Lessons.GeoBlowUps.Orders
open Shared Points
noncomputable section

/-! ### The blow-up and its coordinate systems -/

/-- The point `(u : v)` of the projective line. -/
def toPt (z : ℂ × ℂ) : Pt := if z.1 = 0 then none else some (z.2 / z.1)

/-- The blow-up `x v = y u` in `ℂ² × ℙ¹`. -/
def B : Set ((ℂ × ℂ) × Pt) := {b | b.1.1 * (dir b.2).2 = b.1.2 * (dir b.2).1}

/-- The parametrisations of `B` by `x`, `t` and by `y`, `s`. -/
def par : Pt → ℂ × ℂ → (ℂ × ℂ) × Pt
  | some _, w => ((w.1, w.1 * w.2), some w.2)
  | none, w => ((w.1 * w.2, w.1), toPt (w.2, 1))

/-- A map of `B` is holomorphic at a point, in terms of the coordinate systems. -/
def HolAt (Φ : (ℂ × ℂ) × Pt → (ℂ × ℂ) × Pt) (b : (ℂ × ℂ) × Pt) : Prop :=
  ∀ i w, par i w = b → ∃ j g, AnalyticAt ℂ g w ∧ ∀ᶠ w' in 𝓝 w, Φ (par i w') = par j (g w')

lemma toPt_smul {c : ℂ} (h : c ≠ 0) (z : ℂ × ℂ) : toPt (c • z) = toPt z := by
  unfold toPt
  by_cases z0 : z.1 = 0
  · simp [z0]
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_eq_zero, h, z0, or_self, ite_false]
    congr 1; field_simp

lemma toPt_dir (e : Pt) : toPt (dir e) = e := by cases e <;> simp [toPt, dir]

lemma dir_toPt {z : ℂ × ℂ} (h : z ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ dir (toPt z) = c • z := by
  unfold toPt
  by_cases z0 : z.1 = 0
  · have z1 : z.2 ≠ 0 := fun h' => h (Prod.ext z0 h')
    refine ⟨z.2⁻¹, inv_ne_zero z1, ?_⟩
    ext <;> simp [z0, z1, dir]
  · refine ⟨z.1⁻¹, inv_ne_zero z0, ?_⟩
    simp only [z0, ite_false, dir]
    ext <;> simp [z0, div_eq_inv_mul]

lemma dir_ne (e : Pt) : dir e ≠ 0 := by cases e <;> simp [dir]

/-- Outside of `E` the point of the projective line is determined. -/
lemma toPt_of_mem {b : (ℂ × ℂ) × Pt} (h : b ∈ B) (h0 : b.1 ≠ 0) : toPt b.1 = b.2 := by
  obtain ⟨⟨x, y⟩, e⟩ := b
  cases e with
  | none =>
    have : x = 0 := by simpa [B, dir] using h
    simp [toPt, this]
  | some c =>
    have hy : x * c = y := by simpa [B, dir] using h
    have hx : x ≠ 0 := by rintro rfl; apply h0; simp [← hy]
    simp only [toPt, hx, ite_false, Option.some.injEq, ← hy]; field_simp

lemma par_mem (i : Pt) (w : ℂ × ℂ) : par i w ∈ B := by
  cases i with
  | some c => simp [par, B, dir]
  | none =>
    obtain ⟨c, -, hc⟩ := dir_toPt (z := (w.2, 1)) (by simp)
    simp only [par, B, Set.mem_ofPred_eq, hc]; simp; ring

/-- `(x b₁, x b₂)` with the direction `b` in the coordinate system around this direction. -/
def coord (b : ℂ × ℂ) (x : ℂ) : Pt → ℂ × ℂ
  | some _ => (x * b.1, b.2 / b.1)
  | none => (x * b.2, b.1 / b.2)

/-- The condition under which `coord b x j` is defined. -/
def Fits (b : ℂ × ℂ) : Pt → Prop
  | some _ => b.1 ≠ 0
  | none => b.2 ≠ 0

lemma par_coord {b : ℂ × ℂ} (x : ℂ) {j : Pt} (h : Fits b j) : par j (coord b x j) = (x • b, toPt b) := by
  cases j with
  | some c =>
    have h : b.1 ≠ 0 := h
    simp only [par, coord, toPt, h, ite_false]
    ext <;> simp; field_simp
  | none =>
    have h : b.2 ≠ 0 := h
    simp only [par, coord]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp; field_simp
    · simp
    · have : b = b.2 • (b.1 / b.2, (1 : ℂ)) := by ext <;> simp; field_simp
      conv_rhs => rw [this, toPt_smul h]

lemma fits_toPt {b : ℂ × ℂ} (h : b ≠ 0) : Fits b (toPt b) := by
  unfold toPt
  split_ifs with h0
  · exact fun h1 => h (Prod.ext h0 h1)
  · exact h0

lemma coord_zero {b : ℂ × ℂ} : coord b 0 (toPt b) = base (toPt b) := by
  unfold toPt
  split_ifs with h0 <;> simp [coord, base, h0]

lemma par_base (e : Pt) : par e (base e) = (0, e) := by
  cases e <;> simp [par, base, toPt]

/-! ### The map `Φ` -/

/-- The map of the blow-up that belongs to `φ`. On `E` it is given by the derivative. -/
def lift (φ : ℂ × ℂ → ℂ × ℂ) (b : (ℂ × ℂ) × Pt) : (ℂ × ℂ) × Pt :=
  (φ b.1, if b.1 = 0 then toPt (fderiv ℂ φ 0 (dir b.2)) else toPt (φ b.1))

/-- The exchange of coordinates that belongs to a coordinate system. -/
def flip : Pt → ℂ × ℂ → ℂ × ℂ
  | some _ => id
  | none => Prod.swap

/-- The quotient `b (x, t) = φ (x, x t) / x`, or `φ (t x, x) / x`, with its values on `E`. -/
def quot (φ : ℂ × ℂ → ℂ × ℂ) (i : Pt) (w : ℂ × ℂ) : ℂ × ℂ :=
  (strict (fun z => (φ (flip i z)).1) 1 w, strict (fun z => (φ (flip i z)).2) 1 w)

lemma par_fst (i : Pt) (w : ℂ × ℂ) : (par i w).1 = flip i (w.1, w.1 * w.2) := by
  cases i <;> simp [par, flip]

lemma par_snd (i : Pt) (w : ℂ × ℂ) : ∃ c : ℂ, c ≠ 0 ∧ dir (par i w).2 = c • flip i (1, w.2) := by
  cases i with
  | some c => exact ⟨1, one_ne_zero, by simp [par, flip, dir]⟩
  | none => obtain ⟨c, c0, hc⟩ := dir_toPt (z := (w.2, 1)) (by simp); exact ⟨c, c0, by simpa [par, flip] using hc⟩

lemma flip_analytic (i : Pt) (w : ℂ × ℂ) : AnalyticAt ℂ (flip i) w := by
  cases i with
  | some c => exact analyticAt_id
  | none => exact analyticAt_snd.prod analyticAt_fst

lemma flip_zero (i : Pt) : flip i 0 = 0 := by cases i <;> rfl
lemma flip_add (i : Pt) (z w : ℂ × ℂ) : flip i (z + w) = flip i z + flip i w := by cases i <;> rfl
lemma flip_smul (i : Pt) (c : ℂ) (w : ℂ × ℂ) : flip i (c • w) = c • flip i w := by cases i <;> rfl

lemma par_fst_zero {i : Pt} {w : ℂ × ℂ} : (par i w).1 = 0 ↔ w.1 = 0 := by
  cases i with
  | some c => simp only [par]; constructor
              · intro h; exact congrArg Prod.fst h
              · intro h; simp [h]
  | none => simp only [par]; constructor
            · intro h; exact congrArg Prod.snd h
            · intro h; simp [h]

lemma form_one {F : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (h : AnalyticAt ℂ F q) (z : ℂ × ℂ) :
    form F q 1 z = fderiv ℂ F q z := by
  have l : HasDerivAt (fun lam : ℂ => q + lam • z) z 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add q
  have := (h.differentiableAt.hasFDerivAt.congr_fderiv rfl)
  have c := HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) (f := fun lam : ℂ => q + lam • z) this l
    (by simp)
  rw [form, iteratedDeriv_one]
  simpa [Function.comp_def] using c.deriv

variable {φ ψ : ℂ × ℂ → ℂ × ℂ}

/-- The functions `φ₁`, `φ₂` have no constant term. -/
lemma low_one {F : ℂ × ℂ → ℂ} (h : F 0 = 0) : ∀ k < 1, ∀ z, form F 0 k z = 0 := by
  intro k hk z
  obtain rfl : k = 0 := by omega
  simp [form, h]

lemma quot_eq (h0 : φ 0 = 0) (i : Pt) (w : ℂ × ℂ) : φ (par i w).1 = w.1 • quot φ i w := by
  have a := strict_eq (F := fun z => (φ (flip i z)).1) (m := 1) (low_one (by simp [flip_zero, h0])) w.1 w.2
  have b := strict_eq (F := fun z => (φ (flip i z)).2) (m := 1) (low_one (by simp [flip_zero, h0])) w.1 w.2
  rw [pow_one] at a b
  rw [par_fst]
  exact Prod.ext a b

lemma quot_zero (an : AnalyticAt ℂ φ 0) (i : Pt) (t : ℂ) :
    quot φ i (0, t) = fderiv ℂ φ 0 (flip i (1, t)) := by
  have f0 : AnalyticAt ℂ (fun z => φ (flip i z)) 0 := an.comp_of_eq (flip_analytic i 0) (flip_zero i)
  have line (z : ℂ × ℂ) : fderiv ℂ (fun z => φ (flip i z)) 0 z = fderiv ℂ φ 0 (flip i z) := by
    cases i with
    | some c => rfl
    | none =>
      have : HasFDerivAt (Prod.swap : ℂ × ℂ → ℂ × ℂ)
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) 0 :=
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)).hasFDerivAt
      have c := HasFDerivAt.comp (0 : ℂ × ℂ)
        (show HasFDerivAt φ (fderiv ℂ φ 0) (Prod.swap 0) from an.differentiableAt.hasFDerivAt) this
      have := c.fderiv
      change fderiv ℂ (φ ∘ Prod.swap) 0 z = _
      rw [this]; rfl
  have a1 : AnalyticAt ℂ (fun z => (φ (flip i z)).1) 0 := analyticAt_fst.comp f0
  have a2 : AnalyticAt ℂ (fun z => (φ (flip i z)).2) 0 := analyticAt_snd.comp f0
  have d := f0.differentiableAt.hasFDerivAt
  refine Prod.ext ?_ ?_
  · simp only [quot]
    rw [strict_zero, form_one a1, d.fst.fderiv, ← line]; rfl
  · simp only [quot]
    rw [strict_zero, form_one a2, d.snd.fderiv, ← line]; rfl

/-- In the coordinates `Φ` is given by `quot`. -/
lemma lift_par (an : AnalyticAt ℂ φ 0) (h0 : φ 0 = 0) (i : Pt) (w : ℂ × ℂ) :
    lift φ (par i w) = (w.1 • quot φ i w, toPt (quot φ i w)) := by
  unfold lift
  rw [quot_eq h0]
  by_cases w0 : w.1 = 0
  · rw [ite_eq_left (par_fst_zero.mpr w0)]
    obtain ⟨c, c0, hc⟩ := par_snd i w
    rw [hc, map_smul, toPt_smul c0, ← quot_zero an, show ((0 : ℂ), w.2) = w from Prod.ext w0.symm rfl]
  · rw [ite_eq_right (mt par_fst_zero.mp w0), toPt_smul w0]

lemma quot_analytic (h0 : φ 0 = 0) (i : Pt) (w : ℂ × ℂ) (an : AnalyticAt ℂ φ (par i w).1) :
    AnalyticAt ℂ (quot φ i) w := by
  have comp (F : ℂ × ℂ → ℂ) (aF : AnalyticAt ℂ F (w.1, w.1 * w.2)) (F0 : F 0 = 0) :
      AnalyticAt ℂ (strict F 1) w := by
    obtain ⟨x, t⟩ := w
    by_cases x0 : x = 0
    · subst x0
      have : AnalyticAt ℂ F 0 := by simp only [zero_mul] at aF; exact aF
      exact strict_analytic this (low_one F0) t
    · have e : strict F 1 =ᶠ[𝓝 (x, t)] fun w => F (w.1, w.1 * w.2) / w.1 ^ 1 := by
        have : ∀ᶠ w : ℂ × ℂ in 𝓝 (x, t), w.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne x0
        filter_upwards [this] with w hw
        simp only [strict, hw, ite_false]
      refine AnalyticAt.congr ?_ e.symm
      have n : AnalyticAt ℂ (fun w : ℂ × ℂ => F (w.1, w.1 * w.2)) (x, t) :=
        aF.comp_of_eq (f := fun w : ℂ × ℂ => (w.1, w.1 * w.2))
          (analyticAt_fst.prod (analyticAt_fst.mul analyticAt_snd)) rfl
      have d : AnalyticAt ℂ (fun w : ℂ × ℂ => w.1 ^ 1) (x, t) := analyticAt_fst.fun_pow 1
      exact n.fun_div d (pow_ne_zero _ x0)
  rw [par_fst] at an
  have f := an.comp_of_eq (flip_analytic i _) rfl
  exact (comp _ (analyticAt_fst.comp f) (by simp [flip_zero, h0])).prod
    (comp _ (analyticAt_snd.comp f) (by simp [flip_zero, h0]))

lemma coord_analytic {b : ℂ × ℂ → ℂ × ℂ} {w : ℂ × ℂ} (hb : AnalyticAt ℂ b w) {j : Pt} (f : Fits (b w) j) :
    AnalyticAt ℂ (fun w' => coord (b w') w'.1 j) w := by
  have b1 : AnalyticAt ℂ (fun w => (b w).1) w := analyticAt_fst.comp hb
  have b2 : AnalyticAt ℂ (fun w => (b w).2) w := analyticAt_snd.comp hb
  cases j with
  | some c => exact (analyticAt_fst.mul b1).prod (b2.div b1 f)
  | none => exact (analyticAt_fst.mul b2).prod (b1.div b2 f)

lemma fits_near {b : ℂ × ℂ → ℂ × ℂ} {w : ℂ × ℂ} (hb : AnalyticAt ℂ b w) {j : Pt} (f : Fits (b w) j) :
    ∀ᶠ w' in 𝓝 w, Fits (b w') j := by
  cases j with
  | some c => exact (continuous_fst.continuousAt.comp hb.continuousAt).eventually_ne f
  | none => exact (continuous_snd.continuousAt.comp hb.continuousAt).eventually_ne f

lemma par_surj {b : (ℂ × ℂ) × Pt} (h : b ∈ B) : ∃ i w, par i w = b := by
  obtain ⟨⟨x, y⟩, e⟩ := b
  cases e with
  | some c =>
    have hy : x * c = y := by simpa [B, dir] using h
    exact ⟨some c, (x, c), by simp [par, hy]⟩
  | none =>
    have hx : x = 0 := by simpa [B, dir] using h
    exact ⟨none, (y, 0), by simp [par, toPt, hx]⟩

lemma par_inj (i : Pt) {w w' : ℂ × ℂ} (h : par i w = par i w') : w = w' := by
  cases i with
  | some c =>
    have a := congrArg (fun b => b.1.1) h
    have b := congrArg Prod.snd h
    simp only [par, Option.some.injEq] at a b
    exact Prod.ext a b
  | none =>
    have a := congrArg (fun b => b.1.2) h
    have b := congrArg Prod.snd h
    simp only [par] at a b
    refine Prod.ext a ?_
    by_cases h1 : w.2 = 0 <;> by_cases h2 : w'.2 = 0 <;> simp [toPt, h1, h2] at b ⊢
    exact b

lemma par_continuous (i : Pt) : Continuous fun w => (par i w).1 := by
  cases i <;> simp only [par] <;> fun_prop

/-- `φ` is a change of coordinates at `0`, and `ψ` is its inverse. -/
structure Change (φ ψ : ℂ × ℂ → ℂ × ℂ) : Prop where
  an : AnalyticAt ℂ φ 0
  an' : AnalyticAt ℂ ψ 0
  zero : φ 0 = 0
  left : ∀ᶠ z in 𝓝 0, ψ (φ z) = z
  right : ∀ᶠ z in 𝓝 0, φ (ψ z) = z

lemma Change.zero' (h : Change φ ψ) : ψ 0 = 0 := by
  have := h.left.self_of_nhds; rwa [h.zero] at this

lemma Change.symm (h : Change φ ψ) : Change ψ φ := ⟨h.an', h.an, h.zero', h.right, h.left⟩

lemma Change.deriv (h : Change φ ψ) (z : ℂ × ℂ) : fderiv ℂ ψ 0 (fderiv ℂ φ 0 z) = z := by
  have c := HasFDerivAt.comp (0 : ℂ × ℂ)
    (show HasFDerivAt ψ (fderiv ℂ ψ 0) (φ 0) by rw [h.zero]; exact h.an'.differentiableAt.hasFDerivAt)
    h.an.differentiableAt.hasFDerivAt
  have i : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 :=
    (hasFDerivAt_id (0 : ℂ × ℂ)).congr_of_eventuallyEq h.left
  have := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ × ℂ => L z) (c.unique i)
  simpa using this

lemma Change.deriv_ne (h : Change φ ψ) {z : ℂ × ℂ} (hz : z ≠ 0) : fderiv ℂ φ 0 z ≠ 0 := by
  intro e
  have := h.deriv z; rw [e, map_zero] at this; exact hz this.symm

/-- The map that belongs to `ψ` is the inverse. -/
lemma lift_lift (h : Change φ ψ) {b : (ℂ × ℂ) × Pt} (hb : b ∈ B) (e : ψ (φ b.1) = b.1) :
    lift ψ (lift φ b) = b := by
  obtain ⟨z, d⟩ := b
  by_cases z0 : z = 0
  · subst z0
    have L := h.deriv_ne (dir_ne d)
    obtain ⟨c, c0, hc⟩ := dir_toPt L
    simp only [lift, h.zero, h.zero', ite_true, hc, map_smul, h.deriv, toPt_smul c0, toPt_dir]
  · have n : φ z ≠ 0 := by
      intro n; rw [show ((z, d) : (ℂ × ℂ) × Pt).1 = z from rfl, n, h.zero'] at e; exact z0 e.symm
    simp only [lift, z0, n, ite_false]
    rw [show ψ (φ z) = z from e, toPt_of_mem hb z0]

lemma quot_ne (h : Change φ ψ) (i : Pt) (w : ℂ × ℂ) (e : ψ (φ (par i w).1) = (par i w).1) :
    quot φ i w ≠ 0 := by
  by_cases w0 : w.1 = 0
  · rw [show w = (0, w.2) from Prod.ext w0 rfl, quot_zero h.an]
    apply h.deriv_ne
    cases i <;> simp [flip]
  · intro q
    have := quot_eq h.zero i w
    rw [q, smul_zero] at this
    rw [this, h.zero'] at e
    exact w0 (par_fst_zero.mp e.symm)

/-- `Φ` in the coordinate system around the image of a point. -/
lemma lift_local (h : Change φ ψ) (i : Pt) (w : ℂ × ℂ) (an : AnalyticAt ℂ φ (par i w).1)
    (e : ψ (φ (par i w).1) = (par i w).1) :
    let j := toPt (quot φ i w)
    AnalyticAt ℂ (fun w' => coord (quot φ i w') w'.1 j) w ∧
    ∀ᶠ w' in 𝓝 w, Fits (quot φ i w') j ∧ lift φ (par i w') = par j (coord (quot φ i w') w'.1 j) := by
  intro j
  have q := quot_analytic h.zero i w an
  have f : Fits (quot φ i w) j := fits_toPt (quot_ne h i w e)
  refine ⟨coord_analytic q f, ?_⟩
  filter_upwards [fits_near q f] with w' hw'
  exact ⟨hw', by rw [lift_par h.an h.zero, par_coord _ hw']⟩

lemma lift_hol (h : Change φ ψ) {b : (ℂ × ℂ) × Pt} (an : AnalyticAt ℂ φ b.1) (e : ψ (φ b.1) = b.1) :
    HolAt (lift φ) b := by
  rintro i w rfl
  obtain ⟨a, l⟩ := lift_local h i w an e
  exact ⟨_, _, a, l.mono fun _ h => h.2⟩

lemma lift_mem (h : Change φ ψ) {b : (ℂ × ℂ) × Pt} (hb : b ∈ B) (e : ψ (φ b.1) = b.1) :
    lift φ b ∈ B := by
  obtain ⟨i, w, rfl⟩ := par_surj hb
  rw [lift_par h.an h.zero, ← par_coord w.1 (fits_toPt (quot_ne h i w e))]
  exact par_mem _ _

/-! ### Orders do not depend on coordinates -/

lemma low_comp {G : ℂ × ℂ → ℂ} {g : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ} (ag : AnalyticAt ℂ g p) {k : ℕ}
    (o : G =O[𝓝 (g p)] fun z => ‖z - g p‖ ^ k) : (fun w => G (g w)) =O[𝓝 p] fun w => ‖w - p‖ ^ k :=
  (o.comp_tendsto ag.continuousAt).trans
    ((ag.differentiableAt.hasFDerivAt.isBigO_sub.norm_norm).pow k)

/-- A unit and a change of coordinates do not change the order. -/
lemma order_transfer {A G u : ℂ × ℂ → ℂ} {g h : ℂ × ℂ → ℂ × ℂ} {p p' : ℂ × ℂ} (aA : AnalyticAt ℂ A p)
    (aG : AnalyticAt ℂ G p') (ag : AnalyticAt ℂ g p) (ah : AnalyticAt ℂ h p') (gp : g p = p')
    (hp : h p' = p) (gh : ∀ᶠ w in 𝓝 p', g (h w) = w) (au : AnalyticAt ℂ u p)
    (u0 : u p ≠ 0) (e : ∀ᶠ w in 𝓝 p, A w = u w * G (g w)) (k : ℕ) :
    HasOrder A p k ↔ HasOrder G p' k := by
  have key (k : ℕ) : A =O[𝓝 p] (fun z => ‖z - p‖ ^ k) ↔ G =O[𝓝 p'] fun z => ‖z - p'‖ ^ k := by
    constructor
    · intro o
      have o1 : (fun w => G (g w)) =O[𝓝 p] fun z => ‖z - p‖ ^ k := by
        have inv := (au.continuousAt.inv₀ u0).isBigO_one ℂ
        have : (fun w => G (g w)) =ᶠ[𝓝 p] fun w => A w * (u w)⁻¹ := by
          filter_upwards [e, au.continuousAt.eventually_ne u0] with w ew uw
          rw [ew]; field_simp
        refine this.trans_isBigO ?_
        simpa using o.mul inv.norm_right
      subst hp
      have o2 := low_comp (G := fun w => G (g w)) ah o1
      exact (show G =ᶠ[𝓝 p'] fun w => G (g (h w)) by
        filter_upwards [gh] with w hw; rw [hw]).trans_isBigO o2
    · intro o
      subst gp
      have o1 := low_comp ag o
      refine (show A =ᶠ[𝓝 p] fun w => u w * G (g w) from e).trans_isBigO ?_
      simpa using (au.continuousAt.isBigO_one ℂ).norm_right.mul o1
  rw [hasOrder_iff aA, hasOrder_iff aG, key, key]

/-- Two functions that are continuous near `p` and agree outside of `x = 0` agree near `p`. -/
lemma eq_off {A A' : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (a : AnalyticAt ℂ A p) (a' : AnalyticAt ℂ A' p)
    (e : ∀ᶠ w in 𝓝 p, w.1 ≠ 0 → A w = A' w) : ∀ᶠ w in 𝓝 p, A w = A' w := by
  filter_upwards [eventually_eventually_nhds.mpr e, a.eventually_continuousAt,
    a'.eventually_continuousAt] with w ew c c'
  by_cases w0 : w.1 = 0
  · let l : ℂ → ℂ × ℂ := fun x => (x, w.2)
    have lw : l 0 = w := Prod.ext w0.symm rfl
    have t : Tendsto l (𝓝[≠] 0) (𝓝 w) := by
      have : Continuous l := by fun_prop
      have := this.tendsto 0; rw [lw] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq (c.tendsto.comp t) (c'.tendsto.comp t) ?_
    filter_upwards [t.eventually ew, self_mem_nhdsWithin] with x hx x0
    exact hx x0
  · exact ew.self_of_nhds w0

/-- The factor of `x` in the first coordinate of `coord b x j`. -/
def fac (b : ℂ × ℂ) : Pt → ℂ
  | some _ => b.1
  | none => b.2

lemma chart_coord {F : ℂ × ℂ → ℂ} {m : ℕ} (o : HasOrder F 0 m) (b : ℂ × ℂ) (x : ℂ) {j : Pt}
    (f : Fits b j) : F (x • b) = (x * fac b j) ^ m * chart F m j (coord b x j) := by
  cases j with
  | some c =>
    have f : b.1 ≠ 0 := f
    have := strict_eq o.low (x * b.1) (b.2 / b.1)
    simp only [chart, coord, fac]
    rw [← this]
    congr 1; ext <;> simp; field_simp
  | none =>
    have f : b.2 ≠ 0 := f
    have := strict_eq (swapped o).low (x * b.2) (b.1 / b.2)
    simp only [chart, coord, fac]
    rw [← this]
    simp only [Function.comp_apply, Prod.swap_prod_mk]
    congr 1; ext <;> simp; field_simp

lemma chart_par {F : ℂ × ℂ → ℂ} {m : ℕ} (o : HasOrder F 0 m) (j : Pt) (w : ℂ × ℂ) :
    F (par j w).1 = w.1 ^ m * chart F m j w := by
  rw [par_fst]
  cases j with
  | some c => exact strict_eq o.low w.1 w.2
  | none => exact strict_eq (swapped o).low w.1 w.2

/-- The order of `F ∘ φ` is that of `F`. -/
lemma order_comp (h : Change φ ψ) {F : ℂ × ℂ → ℂ} {m : ℕ} (o : HasOrder F 0 m) :
    HasOrder (F ∘ φ) 0 m :=
  (order_transfer (u := fun _ => 1) (o.an.comp_of_eq h.an h.zero) o.an h.an h.an' h.zero h.zero'
    h.right analyticAt_const one_ne_zero (Eventually.of_forall fun w => by simp) m).mpr o

/-- Step 3: the strict transforms correspond to each other up to a unit, and the orders agree. -/
lemma strict_corresponds (h : Change φ ψ) {F : ℂ × ℂ → ℂ} {m : ℕ} (o : HasOrder F 0 m) (e : Pt) :
    ∃ e', lift φ (0, e) = (0, e') ∧
      (∃ (g : ℂ × ℂ → ℂ × ℂ) (u : ℂ × ℂ → ℂ), AnalyticAt ℂ g (base e) ∧ g (base e) = base e' ∧
        AnalyticAt ℂ u (base e) ∧ u (base e) ≠ 0 ∧ (∀ᶠ w in 𝓝 (base e),
          lift φ (par e w) = par e' (g w) ∧ chart (F ∘ φ) m e w = u w * chart F m e' (g w)) ∧
        ∃ k, AnalyticAt ℂ k (base e') ∧ k (base e') = base e ∧ (∀ᶠ w in 𝓝 (base e), k (g w) = w) ∧
          ∀ᶠ w in 𝓝 (base e'), g (k w) = w) ∧
      ∀ k, HasOrder (chart (F ∘ φ) m e) (base e) k ↔ HasOrder (chart F m e') (base e') k := by
  have p0 (e : Pt) : (par e (base e)).1 = 0 := by rw [par_base]
  have b0 (e : Pt) : (base e).1 = 0 := by cases e <;> rfl
  have loc (φ ψ : ℂ × ℂ → ℂ × ℂ) (h : Change φ ψ) (e : Pt) := lift_local h e (base e)
    (by rw [p0]; exact h.an) (by rw [p0, h.zero, h.zero'])
  have img (φ ψ : ℂ × ℂ → ℂ × ℂ) (h : Change φ ψ) (e : Pt) :
      lift φ (0, e) = (0, toPt (quot φ e (base e))) := by
    rw [← par_base e, lift_par h.an h.zero, b0, zero_smul]
  have gb (φ : ℂ × ℂ → ℂ × ℂ) (e : Pt) : coord (quot φ e (base e)) (base e).1
      (toPt (quot φ e (base e))) = base (toPt (quot φ e (base e))) := by rw [b0, coord_zero]
  obtain ⟨ag, lg⟩ := loc φ ψ h e
  have i1 := img φ ψ h e
  have g0 := gb φ e
  have aq := quot_analytic h.zero e (base e) (by rw [p0]; exact h.an)
  have fq : Fits (quot φ e (base e)) (toPt (quot φ e (base e))) := lg.self_of_nhds.1
  set e' := toPt (quot φ e (base e)) with he'
  -- the inverse map
  obtain ⟨ah, lh⟩ := loc ψ φ h.symm e'
  have i2 := img ψ φ h.symm e'
  have h0 := gb ψ e'
  have back : toPt (quot ψ e' (base e')) = e := by
    have := lift_lift h (b := (0, e)) (by simp [B]) (by simp only [h.zero, h.zero'])
    rw [i1, i2] at this
    exact congrArg Prod.snd this
  rw [back] at ah lh h0
  let g := fun w => coord (quot φ e w) w.1 e'
  let k := fun w => coord (quot ψ e' w) w.1 e
  have near (i : Pt) {P : ℂ × ℂ → Prop} (hP : ∀ᶠ z in 𝓝 0, P z) : ∀ᶠ w in 𝓝 (base i), P (par i w).1 := by
    have := (par_continuous i).tendsto (base i)
    rw [p0] at this
    exact this.eventually hP
  have gk : ∀ᶠ w in 𝓝 (base e'), g (k w) = w := by
    have t : Tendsto k (𝓝 (base e')) (𝓝 (base e)) := by
      have := ah.continuousAt.tendsto; rwa [h0] at this
    filter_upwards [lh, t.eventually lg, near e' h.right] with w hw hw' hr
    apply par_inj e'
    rw [← hw'.2, ← hw.2]
    exact lift_lift h.symm (par_mem _ _) hr
  have kg : ∀ᶠ w in 𝓝 (base e), k (g w) = w := by
    have t : Tendsto g (𝓝 (base e)) (𝓝 (base e')) := by
      have := ag.continuousAt.tendsto; rwa [g0] at this
    filter_upwards [lg, t.eventually lh, near e h.left] with w hw hw' hr
    apply par_inj e
    rw [← hw'.2, ← hw.2]
    exact lift_lift h (par_mem _ _) hr
  -- the unit
  let u := fun w => fac (quot φ e w) e' ^ m
  have au : AnalyticAt ℂ u (base e) := by
    have : AnalyticAt ℂ (fun w => fac (quot φ e w) e') (base e) := by
      rcases e' with _ | c
      · exact analyticAt_snd.comp aq
      · exact analyticAt_fst.comp aq
    exact this.fun_pow m
  have u0 : u (base e) ≠ 0 := pow_ne_zero _ (by
    rcases e' with _ | c
    · exact fq
    · exact fq)
  have o' := order_comp h o
  have aA := chart_analytic o' e
  have aG := chart_analytic o e'
  have rel : ∀ᶠ w in 𝓝 (base e), chart (F ∘ φ) m e w = u w * chart F m e' (g w) := by
    refine eq_off aA (au.fun_mul (aG.comp_of_eq ag g0)) ?_
    filter_upwards [lg] with w hw w0
    apply mul_left_cancel₀ (pow_ne_zero m w0)
    rw [← chart_par o' e w, Function.comp_apply, quot_eq h.zero, chart_coord o _ _ hw.1]
    simp only [u, g]; ring
  refine ⟨e', i1, ⟨g, u, ag, g0, au, u0, ?_, k, ah, h0, kg, gk⟩, fun n => ?_⟩
  · filter_upwards [lg, rel] with w h1 h2 using ⟨h1.2, h2⟩
  · exact order_transfer aA aG ag ah g0 h0 gk au u0 rel n

/-- Part (c): the map `Φ`. -/
lemma partC (h : Change φ ψ) : ∃ U V : Set (ℂ × ℂ), IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧
    Set.BijOn (lift φ) {b ∈ B | b.1 ∈ U} {b ∈ B | b.1 ∈ V} ∧
    (∀ b ∈ B, b.1 ∈ U → HolAt (lift φ) b ∧ lift ψ (lift φ b) = b) ∧
    (∀ b ∈ B, b.1 ∈ V → HolAt (lift ψ) b ∧ lift φ (lift ψ b) = b) := by
  obtain ⟨U₀, hU, oU, zU⟩ := eventually_nhds_iff.mp (h.an.eventually_analyticAt.and h.left)
  obtain ⟨V₀, hV, oV, zV⟩ := eventually_nhds_iff.mp (h.an'.eventually_analyticAt.and h.right)
  have cU : ContinuousOn φ U₀ := fun z hz => (hU z hz).1.continuousAt.continuousWithinAt
  have cV : ContinuousOn ψ V₀ := fun z hz => (hV z hz).1.continuousAt.continuousWithinAt
  have L (b) (hb : b ∈ B) (hu : b.1 ∈ U₀) := lift_lift h hb (hU _ hu).2
  have R (b) (hb : b ∈ B) (hu : b.1 ∈ V₀) := lift_lift h.symm hb (hV _ hu).2
  refine ⟨U₀ ∩ φ ⁻¹' V₀, V₀ ∩ ψ ⁻¹' U₀, cU.isOpen_inter_preimage oU oV,
    cV.isOpen_inter_preimage oV oU, ⟨zU, by simpa [h.zero] using zV⟩, ⟨zV, by simpa [h.zero'] using zU⟩,
    ⟨?_, ?_, ?_⟩, fun b hb hu => ⟨lift_hol h (hU _ hu.1).1 (hU _ hu.1).2, L b hb hu.1⟩,
    fun b hb hu => ⟨lift_hol h.symm (hV _ hu.1).1 (hV _ hu.1).2, R b hb hu.1⟩⟩
  · rintro b ⟨hb, hu⟩
    refine ⟨lift_mem h hb (hU _ hu.1).2, hu.2, ?_⟩
    change ψ (φ b.1) ∈ U₀
    rw [(hU _ hu.1).2]; exact hu.1
  · rintro b ⟨hb, hu⟩ b' ⟨hb', hu'⟩ e
    rw [← L b hb hu.1, ← L b' hb' hu'.1, e]
  · rintro b ⟨hb, hv⟩
    refine ⟨lift ψ b, ⟨lift_mem h.symm hb (hV _ hv.1).2, hv.2, ?_⟩, R b hb hv.1⟩
    change φ (ψ b.1) ∈ V₀
    rw [(hV _ hv.1).2]; exact hv.1

/-- geo.blow-ups.orders.proof. Let `F` have the order `m ≥ 1` at `0`. (a) The strict transform passes
through a point of `E` exactly if this is a zero of the lowest form; it has an order there, which is
at most the multiplicity of the zero; and the orders at different points have a sum of at most `m`.
(b) If the order at a point is `m`, the lowest form is the power of a linear form that vanishes in
this direction, and there is no other point. (c) A change of coordinates `φ` lifts to a bijection
between neighbourhoods of `E` that is holomorphic in both directions, sends the strict transform of
`F ∘ φ` to that of `F` and preserves the orders. -/
theorem orders {F : ℂ × ℂ → ℂ} {m : ℕ} (o : HasOrder F 0 m) (m1 : 1 ≤ m) :
    ((∀ e, chart F m e (base e) = 0 ↔ form F 0 m (dir e) = 0) ∧
      (∀ e, ∃ k, HasOrder (chart F m e) (base e) k ∧ (k : ℕ∞) ≤ mult F m e) ∧
      ∀ (S : Finset Pt) (κ : Pt → ℕ), (∀ e ∈ S, HasOrder (chart F m e) (base e) (κ e)) →
        ∑ e ∈ S, κ e ≤ m) ∧
    (∀ e, HasOrder (chart F m e) (base e) m →
      (∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ (∀ u v, form F 0 m (u, v) = (α * u + β * v) ^ m) ∧
        α * (dir e).1 + β * (dir e).2 = 0) ∧
      ∀ e', e' ≠ e → chart F m e' (base e') ≠ 0) ∧
    ∀ φ ψ, Change φ ψ → ∃ Φ Ψ : (ℂ × ℂ) × Pt → (ℂ × ℂ) × Pt, (∀ b, (Φ b).1 = φ b.1) ∧
      (∃ U V : Set (ℂ × ℂ), IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧
        Set.BijOn Φ {b ∈ B | b.1 ∈ U} {b ∈ B | b.1 ∈ V} ∧
        (∀ b ∈ B, b.1 ∈ U → HolAt Φ b ∧ Ψ (Φ b) = b) ∧
        ∀ b ∈ B, b.1 ∈ V → HolAt Ψ b ∧ Φ (Ψ b) = b) ∧
      HasOrder (F ∘ φ) 0 m ∧
      ∀ e, ∃ e', Φ (0, e) = (0, e') ∧
        (∃ (g : ℂ × ℂ → ℂ × ℂ) (u : ℂ × ℂ → ℂ), AnalyticAt ℂ g (base e) ∧ g (base e) = base e' ∧
          AnalyticAt ℂ u (base e) ∧ u (base e) ≠ 0 ∧ (∀ᶠ w in 𝓝 (base e),
            Φ (par e w) = par e' (g w) ∧ chart (F ∘ φ) m e w = u w * chart F m e' (g w)) ∧
          ∃ k, AnalyticAt ℂ k (base e') ∧ k (base e') = base e ∧ (∀ᶠ w in 𝓝 (base e), k (g w) = w) ∧
            ∀ᶠ w in 𝓝 (base e'), g (k w) = w) ∧
        ∀ k, HasOrder (chart (F ∘ φ) m e) (base e) k ↔ HasOrder (chart F m e') (base e') k := by
  obtain ⟨a1, a2, a3, b⟩ := partsAB o m1
  exact ⟨⟨a1, a2, a3⟩, b, fun φ ψ h => ⟨lift φ, lift ψ, fun _ => rfl, partC h, order_comp h o,
    strict_corresponds h o⟩⟩
end
end Arche.Lessons.GeoBlowUps.Orders
