import Arche.Lessons.Cells.Complex
import Mathlib.Topology.Homotopy.Equiv

/-! `top.cells.extension.proof`, steps 6 and 7: the space `Y ∪_φ e^n` and homotopic attaching maps. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Reattach
open Set Metric Topology ContinuousMap
open Arche.Lessons.Cells.Complex
open scoped unitInterval
universe u
variable {Y Y' Z : Type u} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] {n : ℕ}

/-- The identification of the border point `z` with `φ z`. -/
inductive Glue (φ : C(S n, Y)) : Y ⊕ D n → Y ⊕ D n → Prop
  | glue (z : S n) : Glue φ (.inr z.1) (.inl (φ z))

/-- `Y ∪_φ e^n`, a quotient of the disjoint union. -/
def Att (φ : C(S n, Y)) := Quot (Glue φ)
instance (φ : C(S n, Y)) : TopologicalSpace (Att φ) := inferInstanceAs (TopologicalSpace (Quot _))

variable {φ ψ : C(S n, Y)}
def base (φ : C(S n, Y)) : C(Y, Att φ) := ⟨fun y => Quot.mk _ (.inl y), continuous_quot_mk.comp continuous_inl⟩
def disc (φ : C(S n, Y)) : C(D n, Att φ) := ⟨fun z => Quot.mk _ (.inr z), continuous_quot_mk.comp continuous_inr⟩
lemma glued (z : S n) : disc φ z.1 = base φ (φ z) := Quot.sound (.glue z)

/-- A map out of the attachment, with a parameter in `I`. -/
theorem glue_param (P : Type) [TopologicalSpace P] [LocallyCompactSpace P] (h : C(P × Y, Z))
    (k : C(P × D n, Z)) (e : ∀ p z, k (p, z.1) = h (p, φ z)) :
    ∃ F : C(P × Att φ, Z), (∀ p y, F (p, base φ y) = h (p, y)) ∧ ∀ p z, F (p, disc φ z) = k (p, z) := by
  let F : P × Att φ → Z := fun s => Quot.lift
    (Sum.elim (fun y => h (s.1, y)) (fun z => k (s.1, z))) (by rintro _ _ ⟨z⟩; exact e _ z) s.2
  refine ⟨⟨F, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have : (fun p : P × (Y ⊕ D n) => F (p.1, Quot.mk _ p.2)) =
      Sum.elim (fun p : P × Y => h p) (fun p : P × D n => k p) ∘ Homeomorph.prodSumDistrib := by
    ext ⟨p, y | z⟩ <;> rfl
  rw [this]
  exact (Continuous.sumElim (by fun_prop) (by fun_prop)).comp (Homeomorph.continuous _)

theorem glue_map (h : C(Y, Z)) (k : C(D n, Z)) (e : ∀ z, k z.1 = h (φ z)) :
    ∃ F : C(Att φ, Z), (∀ y, F (base φ y) = h y) ∧ ∀ z, F (disc φ z) = k z := by
  obtain ⟨F, a, b⟩ := glue_param (φ := φ) Unit (h.comp ⟨Prod.snd, continuous_snd⟩)
    (k.comp ⟨Prod.snd, continuous_snd⟩) fun _ => e
  exact ⟨⟨fun x => F ((), x), by fun_prop⟩, a (), b ()⟩

omit [TopologicalSpace Z] in
lemma att_ext {f g : Att φ → Z} (h : ∀ y, f (base φ y) = g (base φ y))
    (k : ∀ z, f (disc φ z) = g (disc φ z)) : f = g := by
  funext x
  induction x using Quot.ind with
  | mk a => rcases a with y | z; exacts [h y, k z]

/-- The direction of a point of the ball that is not the centre. -/
noncomputable def dir (x : D n) (h : x.1 ≠ 0) : S n :=
  ⟨⟨‖x.1‖⁻¹ • x.1, by simp [norm_smul, h]⟩, by simp [norm_smul, h]⟩

lemma dir_sphere (z : S n) (h : z.1.1 ≠ 0) : dir z.1 h = z := by
  apply Subtype.ext; apply Subtype.ext
  simp [dir, z.2]

/-- The formula in steps 6 and 7. Inside `|x| ≤ 1/c` the ball is stretched by `c`; outside the map runs
on each ray through `Θ`, in the time `c|x| - 1`. -/
theorem ray (P : Type) [TopologicalSpace P] (c : C(P, ℝ)) (hc : ∀ p, 1 ≤ c p)
    (Θ : C(P × S n × ℝ, Y)) (h0 : ∀ p z, Θ (p, z, 0) = φ z) :
    ∃ M : C(P × D n, Att φ),
      (∀ p (x w : D n), w.1 = c p • x.1 → M (p, x) = disc φ w) ∧
      ∀ p (x : D n) (h : x.1 ≠ 0), 1 ≤ c p * ‖x.1‖ →
        M (p, x) = base φ (Θ (p, dir x h, c p * ‖x.1‖ - 1)) := by
  classical
  have pos : ∀ p, 0 < c p := fun p => zero_lt_one.trans_le (hc p)
  let f : P × D n → Att φ := fun q => if h : c q.1 * ‖q.2.1‖ ≤ 1 then
    disc φ ⟨c q.1 • q.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (pos _).le]; exact h⟩
    else if h' : q.2.1 ≠ 0 then base φ (Θ (q.1, dir q.2 h', c q.1 * ‖q.2.1‖ - 1)) else disc φ q.2
  have f1 : ∀ p (x w : D n), w.1 = c p • x.1 → f (p, x) = disc φ w := by
    intro p x w hw
    have : c p * ‖x.1‖ ≤ 1 := by
      rw [← Real.norm_of_nonneg (pos p).le, ← norm_smul, ← hw]; exact D_le w
    exact (dite_eq_left this).trans (congrArg _ (Subtype.ext hw.symm))
  have f2 : ∀ p (x : D n) (h : x.1 ≠ 0), 1 ≤ c p * ‖x.1‖ →
      f (p, x) = base φ (Θ (p, dir x h, c p * ‖x.1‖ - 1)) := by
    intro p x h h1
    rcases h1.lt_or_eq with h2 | h2
    · exact (dite_eq_right (not_le.mpr h2)).trans (dite_eq_left h)
    · have nz : c p • x.1 = (dir x h).1.1 := by
        change _ = ‖x.1‖⁻¹ • x.1
        congr 1
        exact eq_inv_of_mul_eq_one_left h2.symm
      rw [f1 p x (dir x h).1 nz.symm, glued, ← h2, sub_self, h0]
  refine ⟨⟨f, ?_⟩, f1, f2⟩
  have cl1 : IsClosed {q : P × D n | c q.1 * ‖q.2.1‖ ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have cl2 : IsClosed {q : P × D n | 1 ≤ c q.1 * ‖q.2.1‖} :=
    isClosed_le continuous_const (by fun_prop)
  have c1 : ContinuousOn f {q | c q.1 * ‖q.2.1‖ ≤ 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : ∀ q : {q : P × D n | c q.1 * ‖q.2.1‖ ≤ 1}, c q.1.1 • q.1.2.1 ∈ closedBall (0 : E n) 1 :=
      fun q => by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (pos _).le]; exact q.2
    have : Continuous fun q : {q : P × D n | c q.1 * ‖q.2.1‖ ≤ 1} =>
        disc φ ⟨c q.1.1 • q.1.2.1, hm q⟩ := by fun_prop
    exact this.congr fun q => (f1 _ _ _ rfl).symm
  have nz : ∀ q : {q : P × D n | 1 ≤ c q.1 * ‖q.2.1‖}, q.1.2.1 ≠ 0 := fun q h => by
    have := q.2
    simp only [mem_ofPred_eq, h, norm_zero, mul_zero] at this
    linarith
  have c2 : ContinuousOn f {q | 1 ≤ c q.1 * ‖q.2.1‖} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have cd : Continuous fun q : {q : P × D n | 1 ≤ c q.1 * ‖q.2.1‖} => dir q.1.2 (nz q) := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.smul
        (Continuous.inv₀ (by fun_prop) fun q => norm_ne_zero_iff.mpr (nz q)) (by fun_prop)) _) _
    have : Continuous fun q : {q : P × D n | 1 ≤ c q.1 * ‖q.2.1‖} =>
        base φ (Θ (q.1.1, dir q.1.2 (nz q), c q.1.1 * ‖q.1.2.1‖ - 1)) := by fun_prop
    exact this.congr fun q => (f2 _ _ (nz q) q.2).symm
  rw [← continuousOn_univ]
  convert c1.union_of_isClosed c2 cl1 cl2
  ext q; simpa using le_total _ _

/-- Clamp a real number to the unit interval. -/
noncomputable def cl : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
lemma cl_zero {t : ℝ} (h : t ≤ 0) : cl t = 0 := projIcc_of_le_left zero_le_one h
lemma cl_one {t : ℝ} (h : 1 ≤ t) : cl t = 1 := projIcc_of_right_le zero_le_one h
lemma cl_coe (t : I) : cl t.1 = t := projIcc_val zero_le_one t

/-- What the map `κ_η` of step 6 does: `2x` inside, and the homotopy `η` along the rays outside. -/
structure IsKappa (η : C(S n × I, Y)) (κ : C(Att ψ, Att φ)) : Prop where
  base : ∀ y, κ (base ψ y) = base φ y
  inner : ∀ x w : D n, w.1 = (2 : ℝ) • x.1 → κ (disc ψ x) = disc φ w
  outer : ∀ (x : D n) (h : x.1 ≠ 0), 1 ≤ 2 * ‖x.1‖ →
    κ (disc ψ x) = Reattach.base φ (η (dir x h, cl (2 * ‖x.1‖ - 1)))

theorem kappa (η : C(S n × I, Y)) (h0 : ∀ z, η (z, 0) = φ z) (h1 : ∀ z, η (z, 1) = ψ z) :
    ∃ κ : C(Att ψ, Att φ), IsKappa η κ := by
  obtain ⟨M, m1, m2⟩ := ray (φ := φ) Unit (.const _ 2) (fun _ => by simp)
    ⟨fun q => η (q.2.1, cl q.2.2), by fun_prop⟩ (fun _ z => by simp [cl_zero, h0])
  obtain ⟨κ, k1, k2⟩ := glue_map (φ := ψ) (base φ) (M.comp ⟨fun x => ((), x), by fun_prop⟩) (by
    intro z
    have nz : z.1.1 ≠ 0 := fun h => by have := z.2; simp [h] at this
    refine (m2 () z.1 nz (by simp [z.2])).trans ?_
    simp only [ContinuousMap.coe_mk, const_apply, z.2, dir_sphere]
    rw [cl_one (by norm_num), h1])
  exact ⟨κ, k1, fun x w h => (k2 x).trans (m1 () x w h),
    fun x h h' => (k2 x).trans (m2 () x h h')⟩

/-- A homotopy that is given on `Y` and on the cell. -/
theorem homotopic_of {f g : C(Att φ, Z)} (h : C(I × Y, Z)) (k : C(I × D n, Z))
    (e : ∀ p z, k (p, z.1) = h (p, φ z)) (h0 : ∀ y, h (0, y) = f (base φ y))
    (h1 : ∀ y, h (1, y) = g (base φ y)) (k0 : ∀ z, k (0, z) = f (disc φ z))
    (k1 : ∀ z, k (1, z) = g (disc φ z)) : f.Homotopic g := by
  obtain ⟨F, a, b⟩ := glue_param I h k e
  exact ⟨⟨F, fun x => congrFun (att_ext (f := fun x => F (0, x)) (g := f)
      (fun y => (a 0 y).trans (h0 y)) fun z => (b 0 z).trans (k0 z)) x,
    fun x => congrFun (att_ext (f := fun x => F (1, x)) (g := g)
      (fun y => (a 1 y).trans (h1 y)) fun z => (b 1 z).trans (k1 z)) x⟩⟩

lemma ne_of_le {c : ℝ} {x : D n} (h : 1 ≤ c * ‖x.1‖) : x.1 ≠ 0 := fun h' => by
  rw [h', norm_zero, mul_zero] at h; linarith

lemma small {c : ℝ} (hc : 0 ≤ c) {x : D n} (h : c * ‖x.1‖ ≤ 1) : c • x.1 ∈ closedBall (0 : E n) 1 := by
  rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc]

lemma dir_smul {c : ℝ} (hc : 0 < c) {x w : D n} (h : w.1 = c • x.1) (hx : x.1 ≠ 0) (hw : w.1 ≠ 0) :
    dir w hw = dir x hx := by
  apply Subtype.ext; apply Subtype.ext
  change ‖w.1‖⁻¹ • w.1 = ‖x.1‖⁻¹ • x.1
  rw [h, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

/-- Step 6: `κ_η κ_η̄` is homotopic to the identity. First run only to the time `s` and back, then shrink
the factor `4` to `1`. -/
theorem kappa_kappa {η η' : C(S n × I, Y)} {κ : C(Att ψ, Att φ)} {κ' : C(Att φ, Att ψ)}
    (h0 : ∀ z, η (z, 0) = φ z) (hκ : IsKappa η κ) (hκ' : IsKappa η' κ')
    (rev : ∀ z t, η' (z, t) = η (z, σ t)) : (κ.comp κ').Homotopic (.id _) := by
  -- run to the time `s` and back
  let τ : C(I × ℝ, I) := ⟨fun q => cl (min q.1.1 (min q.2 ((3 - q.2) / 2))), by fun_prop⟩
  obtain ⟨M, m1, m2⟩ := ray (φ := φ) I (.const _ 4) (fun _ => by simp)
    ⟨fun q => η (q.2.1, τ (q.1, q.2.2)), by fun_prop⟩ (fun p z => by
      change η (z, cl _) = _
      rw [cl_zero ((min_le_right _ _).trans (min_le_left _ _)), h0])
  obtain ⟨N, n1, n2⟩ := ray (φ := φ) I ⟨fun s => 1 + 3 * s.1, by fun_prop⟩
    (fun s => by have := s.2.1; simp [this]) ⟨fun q => φ q.2.1, by fun_prop⟩ (fun _ _ => rfl)
  obtain ⟨mid, b1, b2⟩ := glue_map (φ := φ) (base φ) (N.comp ⟨fun x => (1, x), by fun_prop⟩) (by
    intro z
    have h : 1 ≤ (1 + 3 * (1 : I).1) * ‖z.1.1‖ := by rw [z.2]; norm_num
    refine (n2 1 z.1 (ne_of_le h) h).trans ?_
    change base φ (φ _) = _
    rw [dir_sphere])
  have first : mid.Homotopic (κ.comp κ') := by
    refine homotopic_of (h := (base φ).comp ⟨Prod.snd, continuous_snd⟩) (k := M) ?_ ?_ ?_ ?_ ?_
    · intro p z
      have h : 1 ≤ (4 : ℝ) * ‖z.1.1‖ := by rw [z.2]; norm_num
      refine (m2 p z.1 (ne_of_le h) h).trans ?_
      change base φ (η (_, cl (min p.1 (min (4 * ‖z.1.1‖ - 1) ((3 - (4 * ‖z.1.1‖ - 1)) / 2))))) = _
      rw [z.2, cl_zero ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))), h0,
        dir_sphere]; rfl
    · exact fun y => (b1 y).symm
    · intro y
      change _ = κ (κ' _)
      rw [hκ'.base, hκ.base]; rfl
    · intro x
      rw [b2]
      change M (0, x) = N (1, x)
      have c4 : (1 : ℝ) + 3 * (1 : I).1 = 4 := by norm_num
      rcases le_total (4 * ‖x.1‖) 1 with h | h
      · rw [m1 0 x ⟨_, small (by norm_num) h⟩ rfl, n1 1 x ⟨_, small (by norm_num) h⟩ (by
          change (4 : ℝ) • x.1 = (1 + 3 * (1 : I).1) • x.1; rw [c4])]
      · rw [m2 0 x (ne_of_le h) h, n2 1 x (ne_of_le h) (by
          change 1 ≤ (1 + 3 * (1 : I).1) * ‖x.1‖; rwa [c4])]
        change base φ (η (_, cl (min (0 : I).1 _))) = base φ (φ _)
        rw [show cl (min ((0 : I) : ℝ) _) = 0 from cl_zero (min_le_left _ _), h0]
    · intro x
      change _ = κ (κ' _)
      rcases le_total (4 * ‖x.1‖) 1 with h | h
      · have h2 : 2 * ‖x.1‖ ≤ 1 := by linarith [norm_nonneg x.1]
        rw [m1 1 x ⟨_, small (by norm_num) h⟩ rfl, hκ'.inner x ⟨_, small (by norm_num) h2⟩ rfl,
          hκ.inner _ ⟨_, small (by norm_num) h⟩ (by rw [smul_smul]; norm_num)]
      · rw [m2 1 x (ne_of_le h) h]
        change base φ (η (_, cl (min (1 : ℝ) (min (4 * ‖x.1‖ - 1) ((3 - (4 * ‖x.1‖ - 1)) / 2))))) = _
        have hx := ne_of_le h
        rcases le_total (2 * ‖x.1‖) 1 with h2 | h2
        · have nw : ‖(2 : ℝ) • x.1‖ = 2 * ‖x.1‖ := by rw [norm_smul]; norm_num
          have hw : 1 ≤ 2 * ‖(2 : ℝ) • x.1‖ := by rw [nw]; linarith
          rw [hκ'.inner x ⟨_, small (by norm_num) h2⟩ rfl,
            hκ.outer ⟨_, small (by norm_num) h2⟩ (ne_of_le hw) hw, 
            dir_smul (x := x) (w := ⟨(2 : ℝ) • x.1, small (by norm_num) h2⟩) two_pos rfl hx]
          change _ = base φ (η (_, cl (2 * ‖(2 : ℝ) • x.1‖ - 1)))
          rw [nw, min_eq_left (show 4 * ‖x.1‖ - 1 ≤ _ by linarith), min_eq_right (by linarith)]
          ring_nf
        · rw [hκ'.outer x hx h2, hκ.base, rev]
          congr 3
          rw [min_eq_right (show (3 - (4 * ‖x.1‖ - 1)) / 2 ≤ _ by linarith),
            min_eq_right (by linarith)]
          have hm : 2 * ‖x.1‖ - 1 ∈ I := ⟨by linarith, by linarith [D_le x]⟩
          have hm' : (3 - (4 * ‖x.1‖ - 1)) / 2 ∈ I := ⟨by linarith [D_le x], by linarith⟩
          rw [show cl _ = _ from projIcc_of_mem zero_le_one hm', show cl _ = _ from projIcc_of_mem zero_le_one hm]
          apply Subtype.ext
          change (3 - (4 * ‖x.1‖ - 1)) / 2 = 1 - (2 * ‖x.1‖ - 1); ring
  have second : (ContinuousMap.id (Att φ)).Homotopic mid := by
    refine homotopic_of (h := (base φ).comp ⟨Prod.snd, continuous_snd⟩) (k := N) ?_ ?_ ?_ ?_ ?_
    · intro s z
      have h : 1 ≤ (1 + 3 * s.1) * ‖z.1.1‖ := by rw [z.2]; linarith [s.2.1]
      refine (n2 s z.1 (ne_of_le h) h).trans ?_
      change base φ (φ _) = _
      rw [dir_sphere]; rfl
    · exact fun _ => rfl
    · exact fun y => (b1 y).symm
    · exact fun x => n1 0 x x (by change _ = (1 + 3 * (0 : ℝ)) • x.1; simp)
    · exact fun x => (b2 x).symm
  exact (second.trans first).symm

/-- Step 6: homotopic attaching maps give homotopy equivalent spaces, with the identity on `Y`. -/
theorem kappa_equiv (η : C(S n × I, Y)) (h0 : ∀ z, η (z, 0) = φ z) (h1 : ∀ z, η (z, 1) = ψ z)
    {κ : C(Att ψ, Att φ)} (hκ : IsKappa η κ) :
    ∃ e : Att ψ ≃ₕ Att φ, e.toFun = κ ∧ ∀ y, e.invFun (base φ y) = base ψ y := by
  let η' : C(S n × I, Y) := ⟨fun q => η (q.1, σ q.2), by fun_prop⟩
  have a0 : ∀ z, η' (z, 0) = ψ z := fun z => by change η (z, σ 0) = _; simp [h1]
  have a1 : ∀ z, η' (z, 1) = φ z := fun z => by change η (z, σ 1) = _; simp [h0]
  obtain ⟨κ', hκ'⟩ := kappa η' a0 a1
  exact ⟨⟨κ, κ', kappa_kappa a0 hκ' hκ fun z t => by change _ = η (z, σ (σ t)); simp,
    kappa_kappa h0 hκ hκ' fun _ _ => rfl⟩, rfl, hκ'.base⟩

theorem homotopic_attaching (h : φ.Homotopic ψ) :
    ∃ e : Att φ ≃ₕ Att ψ, ∀ y, e (base φ y) = base ψ y := by
  obtain ⟨H⟩ := h
  let η : C(S n × I, Y) := ⟨fun q => H (q.2, q.1), by fun_prop⟩
  have h0 : ∀ z, η (z, 0) = φ z := H.map_zero_left
  have h1 : ∀ z, η (z, 1) = ψ z := H.map_one_left
  obtain ⟨κ, hκ⟩ := kappa η h0 h1
  obtain ⟨e, _, he⟩ := kappa_equiv η h0 h1 hκ
  exact ⟨e.symm, he⟩

/-- The extension of `u` by the identity of the cell. -/
def IsHat (u : C(Y, Y')) (φ : C(S n, Y)) (F : C(Att φ, Att (u.comp φ))) : Prop :=
  (∀ y, F (base φ y) = base _ (u y)) ∧ ∀ z, F (disc φ z) = disc _ z

theorem hat (u : C(Y, Y')) (φ : C(S n, Y)) : ∃ F, IsHat u φ F :=
  glue_map ((base _).comp u) (disc (u.comp φ)) fun z => glued z

/-- Step 7: `û'` has the right inverse `û κ` up to homotopy. -/
theorem hat_hat (u : C(Y, Y')) (u' : C(Y', Y)) (k : (ContinuousMap.id Y).Homotopy (u'.comp u))
    {F : C(Att φ, Att (u.comp φ))} (hF : IsHat u φ F)
    {G : C(Att (u.comp φ), Att (u'.comp (u.comp φ)))} (hG : IsHat u' _ G) :
    ∃ e : Att (u'.comp (u.comp φ)) ≃ₕ Att φ,
      ((e.toFun.comp G).comp F).Homotopic (.id _) := by
  let η : C(S n × I, Y) := ⟨fun q => k (q.2, φ q.1), by fun_prop⟩
  have h0 : ∀ z, η (z, 0) = φ z := fun z => k.map_zero_left _
  have h1 : ∀ z, η (z, 1) = u'.comp (u.comp φ) z := fun z => k.map_one_left _
  obtain ⟨κ, hκ⟩ := kappa η h0 h1
  obtain ⟨e, he, _⟩ := kappa_equiv η h0 h1 hκ
  refine ⟨e, ?_⟩
  rw [he]
  obtain ⟨M, m1, m2⟩ := ray (φ := φ) I ⟨fun s => 1 + s.1, by fun_prop⟩ (fun s => by simp [s.2.1])
    ⟨fun q => η (q.2.1, cl q.2.2), by fun_prop⟩ (fun p z => by
      change η (z, cl _) = _
      rw [cl_zero le_rfl, h0])
  refine ContinuousMap.Homotopic.symm (homotopic_of (h := (base φ).comp k.toContinuousMap) (k := M)
    ?_ ?_ ?_ ?_ ?_)
  · intro s z
    have h : 1 ≤ (1 + s.1) * ‖z.1.1‖ := by rw [z.2]; linarith [s.2.1]
    refine (m2 s z.1 (ne_of_le h) h).trans ?_
    change base φ (k (cl ((1 + s.1) * ‖z.1.1‖ - 1), φ _)) = base φ (k (s, φ z))
    rw [dir_sphere, z.2, show (1 + s.1) * 1 - 1 = s.1 by ring, cl_coe]
  · intro y
    change base φ (k (0, y)) = _
    rw [show k (0, y) = y from k.map_zero_left y]; rfl
  · intro y
    change base φ (k (1, y)) = κ (G (F _))
    rw [show k (1, y) = u' (u y) from k.map_one_left y, hF.1, hG.1, hκ.base]
  · exact fun x => m1 0 x x (by change _ = (1 + (0 : ℝ)) • x.1; simp)
  · intro x
    change M (1, x) = κ (G (F _))
    have c2 : (1 : ℝ) + (1 : I).1 = 2 := by norm_num
    rw [hF.2, hG.2]
    rcases le_total (2 * ‖x.1‖) 1 with h | h
    · rw [hκ.inner x ⟨_, small (by norm_num) h⟩ rfl, m1 1 x ⟨_, small (by norm_num) h⟩ (by
        change (2 : ℝ) • x.1 = (1 + (1 : I).1) • x.1; rw [c2])]
    · rw [hκ.outer x (ne_of_le h) h, m2 1 x (ne_of_le h) (by
        change 1 ≤ (1 + (1 : I).1) * ‖x.1‖; rwa [c2])]
      change base φ (η (_, cl ((1 + (1 : I).1) * ‖x.1‖ - 1))) = _
      rw [c2]

/-- A map with a left and a right inverse up to homotopy is a homotopy equivalence. -/
theorem two_sided {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    {l r : C(B, A)} (hl : (l.comp f).Homotopic (.id _)) (hr : (f.comp r).Homotopic (.id _)) :
    ∃ e : A ≃ₕ B, e.toFun = f := by
  have h : l.Homotopic r := by
    have a : (l.comp (f.comp r)).Homotopic (l.comp (.id _)) := (ContinuousMap.Homotopic.refl l).comp hr
    have b : ((l.comp f).comp r).Homotopic ((ContinuousMap.id _).comp r) := hl.comp (.refl r)
    exact a.symm.trans b
  exact ⟨⟨f, r, (h.symm.comp (.refl f)).trans hl, hr⟩, rfl⟩

/-- Step 7: a homotopy equivalence `u` extends to a homotopy equivalence of the attachments. -/
theorem equivalence_extends (u : Y ≃ₕ Y') (φ : C(S n, Y)) :
    ∃ e : Att φ ≃ₕ Att (u.toFun.comp φ), ∀ y, e (base φ y) = base _ (u y) := by
  obtain ⟨F, hF⟩ := hat u.toFun φ
  obtain ⟨G, hG⟩ := hat u.invFun (u.toFun.comp φ)
  obtain ⟨F', hF'⟩ := hat u.toFun (u.invFun.comp (u.toFun.comp φ))
  obtain ⟨e, he⟩ := hat_hat u.toFun u.invFun u.left_inv.symm.some hF hG
  obtain ⟨e', he'⟩ := hat_hat u.invFun u.toFun u.right_inv.symm.some hG hF'
  -- a right inverse of `G`
  have right : (G.comp (F.comp e.toFun)).Homotopic (.id _) := by
    have a : ((e.invFun.comp e.toFun).comp (G.comp (F.comp e.toFun))).Homotopic
        (G.comp (F.comp e.toFun)) := e.left_inv.comp (.refl _)
    have b : (e.invFun.comp (((e.toFun.comp G).comp F).comp e.toFun)).Homotopic
        (e.invFun.comp ((ContinuousMap.id _).comp e.toFun)) :=
      (ContinuousMap.Homotopic.refl _).comp (he.comp (.refl _))
    exact a.symm.trans (b.trans e.left_inv)
  obtain ⟨g, hg⟩ := two_sided G he' right
  -- `F` is one as well
  have left : ((e.toFun.comp G).comp F).Homotopic (.id _) := he
  have right' : (F.comp (e.toFun.comp G)).Homotopic (.id _) := by
    have a : ((g.invFun.comp g.toFun).comp (F.comp (e.toFun.comp G))).Homotopic
        (F.comp (e.toFun.comp G)) := g.left_inv.comp (.refl _)
    have b : (g.invFun.comp ((G.comp (F.comp e.toFun)).comp G)).Homotopic
        (g.invFun.comp ((ContinuousMap.id _).comp G)) :=
      (ContinuousMap.Homotopic.refl _).comp (right.comp (.refl _))
    rw [hg] at a
    refine a.symm.trans (b.trans ?_)
    rw [← hg]; exact g.left_inv
  exact ⟨⟨F, e.toFun.comp G, left, right'⟩, hF.1⟩
end Arche.Lessons.Cells.Reattach
