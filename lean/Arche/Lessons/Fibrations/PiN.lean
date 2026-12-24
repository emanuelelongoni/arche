import Arche.Lessons.Fibrations.Iota
import Arche.Lessons.Fibrations.StandardDegree
import Arche.Lessons.Fibrations.Consequences

/-! top.fibrations.pi-n.proof: `π_n(S^n) ≅ ℤ`, with the class of each map `ι` as in the statement
as a generator. -/

namespace Arche.Lessons.Fibrations.PiN
open Set Topology Metric Shared Boundary Normalise AffineApproximation Pieces LinearPieces
open SplitPieces SinglePiece StandardDegree Consequences Iota Sequence
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ} {e : Std (n + 1)} (J : Frame e)

/-- An element that generates a group and has infinite order. -/
def Free {G : Type*} [Group G] (g : G) : Prop :=
  (∀ x, x ∈ Subgroup.zpowers g) ∧ ∀ k : ℤ, g ^ k = 1 → k = 0

lemma Free.inv {G : Type*} [Group G] {g : G} (h : Free g) : Free g⁻¹ :=
  ⟨fun x => by rw [Subgroup.zpowers_inv]; exact h.1 x, fun k hk => by
    rw [inv_zpow', ← neg_eq_zero] at *
    exact h.2 _ hk⟩

lemma Free.map {G H : Type*} [Group G] [Group H] {g : G} (h : Free g) (φ : G ≃* H) :
    Free (φ g) := by
  constructor
  · intro x
    obtain ⟨k, hk⟩ := h.1 (φ.symm x)
    exact ⟨k, by
      change φ g ^ k = x
      rw [← map_zpow, show g ^ k = _ from hk, φ.apply_symm_apply]⟩
  · intro k hk
    exact h.2 k (φ.injective (by rw [map_zpow, hk, map_one]))

/-- Step 4. A group with such an element is infinite cyclic. -/
lemma Free.iso {G : Type*} [Group G] {g : G} (h : Free g) :
    ∃ φ : G ≃* Multiplicative ℤ, φ g = Multiplicative.ofAdd 1 := by
  let ψ : Multiplicative ℤ ≃* G := MulEquiv.ofBijective (zpowersHom G g) ⟨by
    refine (injective_iff_map_eq_one _).2 fun k hk => ?_
    exact Multiplicative.toAdd.injective (h.2 _ hk), fun x => by
      obtain ⟨k, hk⟩ := h.1 x
      exact ⟨Multiplicative.ofAdd k, hk⟩⟩
  refine ⟨ψ.symm, ψ.symm_apply_eq.2 ?_⟩
  exact (zpow_one g).symm

/-- A ball in the cube, enlarged to the sphere without `e` in the standard way. -/
def ballLoop {p : V (n + 1)} {r : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ ball p r, ∀ k, y k ∈ Icc (0 : ℝ) 1) : Ω^ (Fin (n + 1)) (Std (n + 1)) e :=
  loop J (ballOk (i := ()) (M := 1) (p := WithLp.ofLp p) (r := r) (fun x hx => by
    by_contra! h1
    have h2 : pos x ∈ ball p r := by
      rw [mem_ball_iff_norm]
      rw [act_apply, Matrix.one_mulVec] at h1
      exact h1
    obtain ⟨k, hk⟩ := hx
    have h3 : (x k : ℝ) ∈ Ioo (0 : ℝ) 1 := interior_ball h h2 k
    rcases hk with hk | hk <;> rw [hk] at h3
    · exact lt_irrefl _ h3.1
    · exact lt_irrefl _ h3.2) hr)

variable {p : V (n + 1)} {r : ℝ} (hr : 0 < r) (h : ∀ y ∈ ball p r, ∀ k, y k ∈ Icc (0 : ℝ) 1)

lemma ballLoop_apply (x) :
    ballLoop J hr h x = dir J (vec {()} fun _ => r⁻¹ • (pos x - p)) := by
  refine congrArg (dir J) (congrArg (vec {()}) (funext fun _ => ?_))
  change r⁻¹ • act 1 (real x - WithLp.ofLp p) = _
  rw [act_apply, Matrix.one_mulVec]
  rfl

include hr in
lemma in_ball (x : Fin (n + 1) → I) : ‖r⁻¹ • (pos x - p)‖ < 1 ↔ pos x ∈ ball p r := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← div_eq_inv_mul, div_lt_one hr,
    mem_ball_iff_norm]

lemma ballLoop_out {x} (hx : pos x ∉ ball p r) : ballLoop J hr h x = e := by
  rw [ballLoop_apply, vec_none fun _ _ => not_lt.1 fun h1 => hx ((in_ball hr x).1 h1),
    dir_up J one_pos]

lemma ballLoop_in {x} (hx : pos x ∈ ball p r) : ballLoop J hr h x ≠ e := by
  rw [ballLoop_apply]
  exact vec_not J ((in_ball hr x).2 hx)

lemma pos_injective : Function.Injective (pos : (Fin (n + 1) → I) → _) :=
  (WithLp.toLp_injective 2).comp real_injective

lemma ballLoop_inj {x y} (hx : pos x ∈ ball p r) (hy : pos y ∈ ball p r)
    (hxy : ballLoop J hr h x = ballLoop J hr h y) : x = y := by
  rw [ballLoop_apply, ballLoop_apply] at hxy
  have := vec_inj J ((in_ball hr x).2 hx) ((in_ball hr y).2 hy) hxy
  exact pos_injective (sub_left_injective (smul_right_injective _ (inv_ne_zero hr.ne') this))

/-- The class of the enlarged ball generates the group and has infinite order, since the ball can
be moved to the standard one. -/
lemma ballLoop_free : Free (cl (ballLoop J hr h)) := by
  have s : Free (cl (std J)) := ⟨generated J, std_infinite J⟩
  have := single J (i := ()) (B := r⁻¹ • act 1) (p := WithLp.ofLp p)
    (fun v w hvw => act_injective isUnit_one (smul_right_injective _ (inv_ne_zero hr.ne') hvw))
    (interior_ball h (mem_ball_self hr)) (by
      refine ⟨fun _ => piece_continuous _ _, fun _ _ _ _ _ _ _ => rfl, fun x hx _ _ => ?_⟩
      by_contra! h1
      have h2 := GenLoop.boundary (ballLoop J hr h) x hx
      refine ballLoop_in J hr h ((in_ball hr x).1 ?_) h2
      change ‖r⁻¹ • act 1 (real x - WithLp.ofLp p)‖ < 1 at h1
      rw [act_apply, Matrix.one_mulVec] at h1
      exact h1)
  rw [loop_std] at this
  rcases this with h1 | h1
  · exact (congrArg Free h1).mpr s
  · exact (congrArg Free h1).mpr s.inv

/-- The map is surjective: a cube that omits a point could be contracted. -/
lemma ballLoop_surj : Function.Surjective (ballLoop J hr h) := by
  intro q
  by_contra! h1
  have h2 := cl_eq.2 (LowSpheres.omit_point (ballLoop J hr h) q h1)
  exact one_ne_zero ((ballLoop_free J hr h).2 1 (by rw [zpow_one]; exact h2))

/-- Two maps that enlarge the same ball differ by a homeomorphism of the sphere that fixes `e`. -/
theorem change {f : C(Fin (n + 1) → I, Std (n + 1))} (inj : ∀ x y, pos x ∈ ball p r →
      pos y ∈ ball p r → f x = f y → x = y) (ne : ∀ x, pos x ∈ ball p r → f x ≠ e)
    (surj : Function.Surjective f) (out : ∀ x, pos x ∉ ball p r → f x = e) :
    ∃ θ : Std (n + 1) ≃ₜ Std (n + 1), θ e = e ∧ ∀ x, θ (ballLoop J hr h x) = f x := by
  let f₀ : C(Fin (n + 1) → I, Std (n + 1)) := (ballLoop J hr h).1
  have q₀ : IsQuotientMap f₀ := f₀.continuous.isClosedMap.isQuotientMap f₀.continuous
    (ballLoop_surj J hr h)
  have q : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous surj
  have a : Function.FactorsThrough f f₀ := fun x y (hxy : ballLoop J hr h x = ballLoop J hr h y) => by
    by_cases hx : pos x ∈ ball p r <;> by_cases hy : pos y ∈ ball p r
    · rw [ballLoop_inj J hr h hx hy hxy]
    · exact (ballLoop_in J hr h hx (hxy.trans (ballLoop_out J hr h hy))).elim
    · exact (ballLoop_in J hr h hy (hxy.symm.trans (ballLoop_out J hr h hx))).elim
    · rw [out x hx, out y hy]
  have b : Function.FactorsThrough f₀ f := fun x y hxy => by
    change ballLoop J hr h x = ballLoop J hr h y
    by_cases hx : pos x ∈ ball p r <;> by_cases hy : pos y ∈ ball p r
    · rw [inj x y hx hy hxy]
    · exact (ne x hx (hxy.trans (out y hy))).elim
    · exact (ne y hy (hxy.symm.trans (out x hx))).elim
    · rw [ballLoop_out J hr h hx, ballLoop_out J hr h hy]
  have ha (x) : q₀.lift f a (f₀ x) = f x :=
    DFunLike.congr_fun (q₀.lift_comp (g := f) (h := a)) x
  have hb (x) : q.lift f₀ b (f x) = f₀ x :=
    DFunLike.congr_fun (q.lift_comp (g := f₀) (h := b)) x
  refine ⟨⟨⟨q₀.lift f a, q.lift f₀ b, fun y => ?_, fun y => ?_⟩, (q₀.lift f a).continuous,
    (q.lift f₀ b).continuous⟩, ?_, ha⟩
  · obtain ⟨x, rfl⟩ := q₀.surjective y
    rw [ha, hb]
  · obtain ⟨x, rfl⟩ := q.surjective y
    rw [hb, ha]
  · have hx : pos (fun _ => 0 : Fin (n + 1) → I) ∉ ball p r := fun hx =>
      lt_irrefl _ (interior_ball h hx 0).1
    have := ha fun _ => 0
    rw [out _ hx, show f₀ _ = e from ballLoop_out J hr h hx] at this
    exact this

/-- The enlarged ball is one of the maps `ι`. -/
lemma ballLoop_isIota : IsIota e (ballLoop J hr h).1 := by
  let f := (ballLoop J hr h).1
  refine ⟨p, r, hr, h, ?_, fun x hx => ballLoop_out J hr h hx⟩
  have c : IsClosedMap (({e}ᶜ : Set (Std (n + 1))).restrictPreimage f) :=
    f.continuous.isClosedMap.restrictPreimage _
  have hU : {x | pos x ∈ ball p r} = f ⁻¹' {e}ᶜ := by
    ext x
    refine ⟨fun hx => ballLoop_in J hr h hx, fun hx => ?_⟩
    by_contra h1
    exact hx (ballLoop_out J hr h h1)
  have bij : Function.Bijective (({e}ᶜ : Set (Std (n + 1))).restrictPreimage f) := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      refine Subtype.ext (ballLoop_inj J hr h ?_ ?_ (congrArg Subtype.val hxy))
      · exact (Set.ext_iff.1 hU x).2 hx
      · exact (Set.ext_iff.1 hU y).2 hy
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := ballLoop_surj J hr h y
      exact ⟨⟨x, hy⟩, rfl⟩
  exact ⟨(Homeomorph.setCongr hU).trans ((Equiv.ofBijective _ bij).toHomeomorphOfContinuousClosed
    (f.continuous.restrictPreimage) c), fun x => rfl⟩

/-- top.fibrations.pi-n.proof, for the dimension `n + 1 ≥ 1` and every base point `e`. Maps `ι` as
in the statement exist. Each of them has the value `e` on the border of the cube, and there is an
isomorphism of `π_{n+1}(S^{n+1})` with `ℤ` that sends the class of `ι` to `1`. -/
theorem piN (n : ℕ) (e : Std (n + 1)) : (∃ f, IsIota e f) ∧ ∀ f, IsIota e f →
    ∃ hb : ∀ x ∈ Cube.boundary (Fin (n + 1)), f x = e,
      ∃ φ : π_ (n + 1) (Std (n + 1)) e ≃* Multiplicative ℤ,
        φ (cl ⟨f, hb⟩) = Multiplicative.ofAdd 1 := by
  obtain ⟨J⟩ := frame_exists e
  constructor
  · refine ⟨_, ballLoop_isIota J (p := WithLp.toLp 2 mid) (r := 1 / 2) (by norm_num)
      fun y hy k => ?_⟩
    rw [mem_ball_iff_norm] at hy
    have h1 := (PiLp.norm_apply_le (y - WithLp.toLp 2 mid) k).trans_lt hy
    have h2 := abs_lt.1 (show |y k - 1 / 2| < 1 / 2 from h1)
    constructor <;> linarith [h2.1, h2.2]
  · rintro f ⟨p, r, hr, h, ⟨u, hu⟩, out⟩
    have hb (x) (hx : x ∈ Cube.boundary (Fin (n + 1))) : f x = e := out x fun h1 => by
      obtain ⟨k, hk⟩ := hx
      have h3 : (x k : ℝ) ∈ Ioo (0 : ℝ) 1 := interior_ball h h1 k
      rcases hk with hk | hk <;> rw [hk] at h3
      · exact lt_irrefl _ h3.1
      · exact lt_irrefl _ h3.2
    obtain ⟨θ, hθ, hθf⟩ := change J hr h (f := f) (fun x y hx hy hxy =>
      congrArg Subtype.val (u.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
        (Subtype.ext (by rw [hu, hu]; exact hxy))))
      (fun x hx => by rw [← hu ⟨x, hx⟩]; exact (u ⟨x, hx⟩).2) (fun y => by
        by_cases hy : y = e
        · exact ⟨fun _ => 0, (hb _ ⟨0, .inl rfl⟩).trans hy.symm⟩
        · obtain ⟨x, hx⟩ := u.surjective ⟨y, hy⟩
          exact ⟨x, by rw [← hu, hx]⟩) out
    refine ⟨hb, ?_⟩
    have h1 := ((ballLoop_free J hr h).map (homeo θ n hθ)).iso
    have h2 : homeo θ n hθ (cl (ballLoop J hr h)) = cl ⟨f, hb⟩ :=
      congrArg cl (GenLoop.ext _ _ hθf)
    rwa [h2] at h1

end
end Arche.Lessons.Fibrations.PiN
