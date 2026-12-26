import Arche.Lessons.Next.N4Sheets.Polynomials
import Arche.Lessons.Next.N4Turns.CircleIntegers
import Arche.Lessons.Next.N4Turns.ZeroInside
import Arche.Lessons.Coverings.Criterion
import Arche.Lessons.Coverings.FibreAction
import Arche.Lessons.Coverings.UniqueLift
import Arche.Lessons.Coverings.HomotopyLifting

set_option autoImplicit false

/-! `top.sheets.roots-and-logarithms`: continuous roots and logarithms of a function without zeros.
`e t = exp (2πit)` and the degree of a loop in the circle are those of `top.loops.degree`. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.Roots
open Set Topology SharedA Arche.Lessons.Loops Lifting AlgebraWinding
open Arche.Lessons.Next.N4Turns.CircleIntegers (deg deg_eq lift e_lift)
open Arche.Lessons.Next.N4Turns.ZeroInside (normal_congr)
open scoped unitInterval Real

/-! ### Step 1 -/

/-- The plane without `0`. -/
abbrev P : Set ℂ := {0}ᶜ

/-- The map `z ↦ zⁿ` of the plane without `0`. -/
def pow (n : ℕ) (z : P) : P := ⟨z.1 ^ n, pow_ne_zero n z.2⟩

/-- The exponential map onto the plane without `0`. -/
def ex (z : ℂ) : P := ⟨Complex.exp z, Complex.exp_ne_zero z⟩

lemma ex_continuous : Continuous ex := Complex.continuous_exp.subtype_mk _

theorem pow_covering {n : ℕ} (hn : 1 ≤ n) : IsCoveringMap (pow n) := by
  rcases hn.eq_or_lt with rfl | hn
  · have : pow 1 = id := funext fun z => Subtype.ext (pow_one z.1)
    rw [this]
    exact fun x => evenly continuous_id IsOpenMap.id isOpen_univ (fun _ : Unit => univ)
      (fun _ => isOpen_univ) (fun _ => injOn_id _) (fun _ => image_id _)
      (fun i j h => absurd (Subsingleton.elim i j) h) (fun x _ => mem_iUnion.2 ⟨(), trivial⟩)
      (mem_univ x)
  · let f : Polynomial ℂ := Polynomial.X ^ n
    have hS : Polynomials.S f = {0} := by
      ext w
      simp only [Polynomials.S, f, Polynomial.derivative_X_pow, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨c, hc, rfl⟩
        have : c = 0 := by
          rcases mul_eq_zero.1 hc with h | h
          · simp at h; omega
          · exact (pow_eq_zero_iff (by omega)).1 h
        rw [this, zero_pow (by omega)]
      · rintro rfl
        exact ⟨0, by rw [zero_pow (by omega), mul_zero], zero_pow (by omega)⟩
    refine (Polynomials.covering (f := f) (by simp [f]; omega) (B := P) (E := P) (by rw [hS]) ?_
      (pow n) (fun z => by simp [f, pow])).1
    ext z
    simp [f, show n ≠ 0 by omega]

/-- The sheets are strips: over the plane without the ray through `-exp a` lie the strips of all `z`
with `|Im (z - a) - 2πk| < π`. -/
theorem exp_covering : IsCoveringMap ex := by
  intro c
  obtain ⟨a, ha⟩ : ∃ a, Complex.exp a = c.1 := ⟨Complex.log c.1, Complex.exp_log c.2⟩
  have hc : c.1 ≠ 0 := c.2
  let U : Set P := {w | w.1 / c.1 ∈ Complex.slitPlane}
  let V (k : ℤ) : Set ℂ := {z | |(z - a).im - 2 * π * k| < π}
  let sh (k : ℤ) (z : ℂ) : ℂ := z - a - k * (2 * π * Complex.I)
  have shi (k : ℤ) (z : ℂ) : (sh k z).im = (z - a).im - 2 * π * k := by
    simp [sh]; ring
  have she (k : ℤ) (z : ℂ) : Complex.exp (sh k z) = Complex.exp z / c.1 := by
    change Complex.exp (z - a - k * (2 * π * Complex.I)) = _
    rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.exp_sub, ha]
  have strip {k : ℤ} {z : ℂ} (hz : z ∈ V k) : -π < (sh k z).im ∧ (sh k z).im < π := by
    rw [shi]; exact abs_lt.1 hz
  refine evenly (U := U) (V := V) ex_continuous ?_ ?_ (fun k => ?_) (fun k => ?_) (fun k => ?_)
    ?_ ?_ ?_
  · intro A hA
    have := (Complex.isOpenMap_exp A hA).preimage (continuous_subtypeVal (p := (· ∈ P)))
    convert this using 1
    ext w
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, congrArg Subtype.val h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, Subtype.ext h⟩⟩
  · exact Complex.isOpen_slitPlane.preimage (continuous_subtypeVal.div_const _)
  · exact isOpen_lt (by fun_prop) continuous_const
  · intro z hz w hw h
    have h : Complex.exp z = Complex.exp w := congrArg Subtype.val h
    have := Complex.exp_inj_of_neg_pi_lt_of_le_pi (strip hz).1 (strip hz).2.le (strip hw).1
      (strip hw).2.le (by rw [she, she, h])
    simpa [sh] using this
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change Complex.exp z / c.1 ∈ Complex.slitPlane
      rw [← she k, Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, Complex.exp_ne_zero _⟩
      rw [← Complex.log_im, Complex.log_exp (strip hz).1 (strip hz).2.le]
      exact (strip hz).2.ne
    · intro hw
      have hw' := Complex.mem_slitPlane_iff_arg.1 hw
      let z := Complex.log (w.1 / c.1) + a + k * (2 * π * Complex.I)
      have hz : sh k z = Complex.log (w.1 / c.1) := by simp only [sh, z]; ring
      refine ⟨z, ?_, Subtype.ext ?_⟩
      · change |(z - a).im - 2 * π * k| < π
        rw [← shi, hz, Complex.log_im, abs_lt]
        exact ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne hw'.1⟩
      · have := she k z
        rw [hz, Complex.exp_log hw'.2] at this
        exact ((div_left_inj₀ hc).1 this).symm
  · intro j k hjk
    refine disjoint_left.2 fun z h1 h2 => hjk ?_
    have h1 : |(z - a).im - 2 * π * j| < π := h1
    have h2 : |(z - a).im - 2 * π * k| < π := h2
    rw [abs_lt] at h1 h2
    have lt {j k : ℤ} (h1 : -π < (z - a).im - 2 * π * j) (h2 : (z - a).im - 2 * π * k < π) :
        j < k + 1 := by
      have : (j : ℝ) < k + 1 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have := lt h1.1 h2.2
    have := lt h2.1 h1.2
    omega
  · intro z hz
    have hz : Complex.exp z / c.1 ∈ Complex.slitPlane := hz
    have hz' := Complex.mem_slitPlane_iff_arg.1 hz
    have h0 : Complex.exp (z - a) = Complex.exp (Complex.log (Complex.exp z / c.1)) := by
      rw [Complex.exp_log hz'.2, Complex.exp_sub, ha]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0
    refine mem_iUnion.2 ⟨k, ?_⟩
    change |(z - a).im - 2 * π * k| < π
    have : sh k z = Complex.log (Complex.exp z / c.1) := by simp only [sh]; rw [hk]; ring
    rw [← shi, this, Complex.log_im, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne hz'.1⟩
  · change c.1 / c.1 ∈ Complex.slitPlane
    rw [div_self hc]
    exact Complex.one_mem_slitPlane

/-! ### The number of turns -/

section
variable {Y : Type*} [TopologicalSpace Y]

/-- The loop `(f ∘ α)/|f ∘ α|` in the circle. -/
def circ (f : C(Y, ℂ)) (hf : ∀ y, f y ≠ 0) {y : Y} (α : Path y y) :
    Path (normal (f y) (hf y)) (normal (f y) (hf y)) where
  toFun s := normal (f (α s)) (hf _)
  continuous_toFun := cn (f.continuous.comp α.continuous) fun s => hf (α s)
  source' := by simp
  target' := by simp

/-- `W(f ∘ α)`, the degree of the loop `(f ∘ α)/|f ∘ α|`. -/
def W (f : C(Y, ℂ)) (hf : ∀ y, f y ≠ 0) {y : Y} (α : Path y y) : ℤ := deg (circ f hf α)

/-- `θ` is an angle along the path `γ` in the plane without `0`. -/
def Angle (γ : I → ℂ) (θ : I → ℝ) := Continuous θ ∧ ∀ s, γ s = ‖γ s‖ * (e (θ s) : ℂ)

lemma normal_iff {z : ℂ} (hz : z ≠ 0) (t : ℝ) : e t = normal z hz ↔ z = ‖z‖ * (e t : ℂ) := by
  have : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  rw [Circle.ext_iff]
  change (e t : ℂ) = z / ‖z‖ ↔ _
  constructor
  · intro h; rw [h, mul_div_cancel₀ _ this]
  · intro h; rw [eq_div_iff this, mul_comm]; exact h.symm

variable (f : C(Y, ℂ)) (hf : ∀ y, f y ≠ 0) {y : Y} (α : Path y y)

include hf in
lemma exists_angle : ∃ θ, Angle (f ∘ α) θ :=
  ⟨lift (circ f hf α), (lift _).continuous, fun s => (normal_iff (hf _) _).1 (e_lift _ s)⟩

/-- The number of turns is the difference of the angles at the end and at the beginning. -/
lemma turns {θ : I → ℝ} (h : Angle (f ∘ α) θ) : θ 1 - θ 0 = W f hf α :=
  deg_eq (circ f hf α) h.1 fun s => (normal_iff (hf _) _).2 (h.2 s)

end

/-! ### Step 2 -/

lemma e_coe (t : ℝ) : (e t : ℂ) = Complex.exp (2 * π * Complex.I * t) := by
  rw [e, Circle.coe_exp]; congr 1; push_cast; ring

/-- The lifts under `z ↦ zⁿ` are `s ↦ ζ |γ(s)|^{1/n} exp(2πiθ(s)/n)`. -/
theorem lift_pow {n : ℕ} (hn : 1 ≤ n) {γ : I → ℂ} (cγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0) {θ : I → ℝ}
    (h : Angle γ θ) {g : I → ℂ} (cg : Continuous g) (hg : ∀ s, g s ^ n = γ s) :
    ∃ ζ : ℂ, ζ ^ n = 1 ∧ ∀ s, g s = ζ * ((‖γ s‖ ^ (1 / n : ℝ) : ℝ) * (e (θ s / n) : ℂ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let L (s : I) : ℂ := (‖γ s‖ ^ (1 / n : ℝ) : ℝ) * (e (θ s / n) : ℂ)
  have Lp (s : I) : L s ^ n = γ s := by
    have h1 : (‖γ s‖ ^ (1 / n : ℝ)) ^ n = ‖γ s‖ := by
      rw [one_div]; exact Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)
    have h2 : (e (θ s / n) : ℂ) ^ n = e (θ s) := by
      rw [e_coe, e_coe, ← Complex.exp_natCast_mul]
      congr 1
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      push_cast; field_simp
    simp only [L]
    rw [mul_pow, ← Complex.ofReal_pow, h1, h2]
    exact (h.2 s).symm
  have cL : Continuous L := by
    refine (Complex.continuous_ofReal.comp (cγ.norm.rpow_const fun s => .inr (by positivity))).mul ?_
    exact continuous_subtypeVal.comp (ce.comp (h.1.div_const _))
  have L0 (s : I) : L s ≠ 0 := fun h => h0 s (by rw [← Lp, h, zero_pow (by omega)])
  have g0 (s : I) : g s ≠ 0 := fun h => h0 s (by rw [← hg, h, zero_pow (by omega)])
  let ζ := g 0 / L 0
  have hζ : ζ ^ n = 1 := by
    rw [div_pow, hg, Lp, div_self (h0 0)]
  have z0 : ζ ≠ 0 := div_ne_zero (g0 0) (L0 0)
  refine ⟨ζ, hζ, fun s => ?_⟩
  let u : I → P := fun s => ⟨g s, g0 s⟩
  let v : I → P := fun s => ⟨ζ * L s, mul_ne_zero z0 (L0 s)⟩
  have : u = v := Arche.Lessons.Coverings.UniqueLift.uniqueLift (pow_covering hn)
    (cg.subtype_mk _) ((continuous_const.mul cL).subtype_mk _)
    (funext fun s => Subtype.ext (by
      change g s ^ n = (ζ * L s) ^ n
      rw [mul_pow, hζ, one_mul, hg, Lp])) 0 (Subtype.ext (div_mul_cancel₀ _ (L0 0)).symm)
  exact congrArg Subtype.val (congrFun this s)

/-- The lifts under the exponential map are `s ↦ ln |γ(s)| + 2πi(θ(s) + k)`. -/
theorem lift_exp {γ : I → ℂ} (cγ : Continuous γ) (h0 : ∀ s, γ s ≠ 0) {θ : I → ℝ}
    (h : Angle γ θ) {g : I → ℂ} (cg : Continuous g) (hg : ∀ s, Complex.exp (g s) = γ s) :
    ∃ k : ℤ, ∀ s, g s = Real.log ‖γ s‖ + 2 * π * Complex.I * (θ s + k) := by
  let L (k : ℤ) (s : I) : ℂ := Real.log ‖γ s‖ + 2 * π * Complex.I * (θ s + k)
  have Lp (k : ℤ) (s : I) : Complex.exp (L k s) = γ s := by
    have : L k s = Real.log ‖γ s‖ + 2 * π * Complex.I * θ s + k * (2 * π * Complex.I) := by
      simp only [L]; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add, ← e_coe,
      ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 s))]
    exact (h.2 s).symm
  have cL (k : ℤ) : Continuous (L k) := by
    have c1 : Continuous fun s => Real.log ‖γ s‖ :=
      cγ.norm.log fun s => norm_ne_zero_iff.2 (h0 s)
    have := h.1
    fun_prop
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hg 0).trans (Lp 0 0).symm)
  refine ⟨k, fun s => ?_⟩
  exact congrFun (Arche.Lessons.Coverings.UniqueLift.uniqueLift exp_covering cg (cL k)
    (funext fun s => Subtype.ext ((hg s).trans (Lp k s).symm)) 0
    (hk.trans (by simp only [L]; push_cast; ring))) s

section
variable {Y : Type*} [TopologicalSpace Y] (f : C(Y, ℂ)) (hf : ∀ y, f y ≠ 0) {y : Y} (α : Path y y)

theorem closed_pow {n : ℕ} (hn : 1 ≤ n) {g : I → ℂ} (cg : Continuous g)
    (hg : ∀ s, g s ^ n = f (α s)) : g 1 = g 0 ↔ (n : ℤ) ∣ W f hf α := by
  obtain ⟨θ, hθ⟩ := exists_angle f hf α
  obtain ⟨ζ, hζ, h⟩ := lift_pow hn (f.continuous.comp α.continuous) (fun s => hf _) hθ cg hg
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have z0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  have r0 : ((‖f y‖ ^ (1 / n : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 (hf y)) _).ne'
  rw [h, h]
  simp only [Function.comp_apply, α.source, α.target]
  rw [mul_right_inj' z0, mul_right_inj' r0, ← Circle.ext_iff, ← div_eq_one, ← esub, integral,
    ← sub_div, turns f hf α hθ]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [div_eq_iff hn0] at hm
    have : ((W f hf α : ℤ) : ℝ) = ((n * m : ℤ) : ℝ) := by rw [hm]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm, div_eq_iff hn0]; push_cast; ring

theorem closed_exp {g : I → ℂ} (cg : Continuous g)
    (hg : ∀ s, Complex.exp (g s) = f (α s)) : g 1 = g 0 ↔ W f hf α = 0 := by
  obtain ⟨θ, hθ⟩ := exists_angle f hf α
  obtain ⟨k, h⟩ := lift_exp (f.continuous.comp α.continuous) (fun s => hf _) hθ cg hg
  rw [h, h]
  simp only [Function.comp_apply, α.source, α.target]
  have t : θ 1 - θ 0 = W f hf α := turns f hf α hθ
  rw [add_right_inj, mul_right_inj' Complex.two_pi_I_ne_zero, add_left_inj, Complex.ofReal_inj,
    ← sub_eq_zero, t]
  exact Int.cast_eq_zero

end

/-! ### Step 3 -/

section
open Arche.Lessons.Coverings
variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] {p : E → X}

lemma fixed (cov : IsCoveringMap p) {x : X} {d : E} (he : p d = x) (c : FundamentalGroup X x) :
    c ∈ (FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ he).range ↔
      FibreAction.follow cov ⟨d, he⟩ c = ⟨d, he⟩ := by
  subst he
  rw [FibreAction.fixed cov d c]
  have : FundamentalGroup.mapOfEq ⟨p, cov.continuous⟩ rfl =
      FundamentalGroup.map (FibreAction.proj cov) d :=
    MonoidHom.ext fun x => by
      obtain ⟨⟨γ⟩⟩ := x
      rw [FundamentalGroup.mapOfEq_apply]; rfl
  rw [this]

/-- The criterion, together with the action on the fibre: there is a lift of `f` through `d` exactly
if for each loop `α` at `y` the lift of `f ∘ α` from `d` is closed. -/
theorem lift_iff [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] (cov : IsCoveringMap p)
    (f : C(Y, X)) {y : Y} {d : E} (he : p d = f y) :
    (∃ F : C(Y, E), F y = d ∧ p ∘ F = f) ↔
      ∀ (α : Path y y) (g : C(I, E)), g 0 = d → (∀ s, p (g s) = f (α s)) → g 1 = g 0 := by
  rw [Criterion.existsLift cov he]
  constructor
  · intro h α g g0 hg
    have := (fixed cov he _).1 (h ⟨FundamentalGroup.fromPath (.mk α), rfl⟩)
    have := congrArg Subtype.val this
    have e := FibreAction.endpoint cov ⟨d, he⟩ (α.map f.continuous)
    have l : g = cov.liftPath (α.map f.continuous).toContinuousMap d
        ((α.map f.continuous).source.trans he.symm) :=
      (cov.eq_liftPath_iff' _).2 ⟨funext hg, g0⟩
    rw [g0, l]
    exact e.symm.trans this
  · rintro h _ ⟨⟨⟨α⟩⟩, rfl⟩
    refine (fixed cov he _).2 (Subtype.ext ?_)
    refine (FibreAction.endpoint cov ⟨d, he⟩ (α.map f.continuous)).trans ?_
    have l := cov.liftPath_lifts (α.map f.continuous).toContinuousMap d
      ((α.map f.continuous).source.trans he.symm)
    have l0 := cov.liftPath_zero (α.map f.continuous).toContinuousMap d
      ((α.map f.continuous).source.trans he.symm)
    exact (h α _ l0 fun s => congrFun l s).trans l0

variable [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] (f : C(Y, ℂ)) (hf : ∀ y, f y ≠ 0)

/-- `f` as a map to the plane without `0`. -/
def into : C(Y, P) := ⟨fun y => ⟨f y, hf y⟩, f.continuous.subtype_mk _⟩

theorem partA {n : ℕ} (hn : 1 ≤ n) :
    (∃ g : C(Y, ℂ), ∀ y, g y ^ n = f y) ↔ ∀ (y : Y) (α : Path y y), (n : ℤ) ∣ W f hf α := by
  have at' (y : Y) (d : P) (he : pow n d = into f hf y) :
      (∃ F : C(Y, P), F y = d ∧ pow n ∘ F = into f hf) ↔ ∀ α : Path y y, (n : ℤ) ∣ W f hf α := by
    rw [lift_iff (pow_covering hn) (into f hf) he]
    refine forall_congr' fun α => ⟨fun h => ?_, fun h g g0 hg => ?_⟩
    · obtain ⟨g, ⟨pg, g0⟩, -⟩ := HomotopyLifting.path (pow_covering hn)
        ((into f hf).comp α.toContinuousMap) d (he.trans (congrArg _ α.source.symm))
      have hg (s : I) : pow n (g s) = into f hf (α s) := congrFun pg s
      exact (closed_pow f hf α hn (g := fun s => (g s).1) (by fun_prop)
        fun s => congrArg Subtype.val (hg s)).1 (congrArg Subtype.val (h g g0 hg))
    · exact Subtype.ext ((closed_pow f hf α hn (g := fun s => (g s).1) (by fun_prop)
        fun s => congrArg Subtype.val (hg s)).2 h)
  constructor
  · rintro ⟨g, hg⟩ y
    have g0 (y : Y) : g y ≠ 0 := fun h => hf y (by rw [← hg, h, zero_pow (by omega)])
    exact (at' y ⟨g y, g0 y⟩ (Subtype.ext (hg y))).1
      ⟨⟨fun y => ⟨g y, g0 y⟩, g.continuous.subtype_mk _⟩, rfl, funext fun y => Subtype.ext (hg y)⟩
  · intro h
    obtain ⟨y⟩ : Nonempty Y := inferInstance
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (f y) (n := n) (by omega)
    have d0 : d ≠ 0 := fun h => hf y (by rw [← hd, h, zero_pow (by omega)])
    obtain ⟨F, -, hF⟩ := (at' y ⟨d, d0⟩ (Subtype.ext hd)).2 (h y)
    exact ⟨⟨fun y => (F y).1, by fun_prop⟩, fun y => congrArg Subtype.val (congrFun hF y)⟩

theorem partB :
    (∃ g : C(Y, ℂ), ∀ y, Complex.exp (g y) = f y) ↔ ∀ (y : Y) (α : Path y y), W f hf α = 0 := by
  have at' (y : Y) (d : ℂ) (he : ex d = into f hf y) :
      (∃ F : C(Y, ℂ), F y = d ∧ ex ∘ F = into f hf) ↔ ∀ α : Path y y, W f hf α = 0 := by
    rw [lift_iff exp_covering (into f hf) he]
    refine forall_congr' fun α => ⟨fun h => ?_, fun h g g0 hg => ?_⟩
    · obtain ⟨g, ⟨pg, g0⟩, -⟩ := HomotopyLifting.path exp_covering
        ((into f hf).comp α.toContinuousMap) d (he.trans (congrArg _ α.source.symm))
      have hg (s : I) : ex (g s) = into f hf (α s) := congrFun pg s
      exact (closed_exp f hf α g.continuous fun s => congrArg Subtype.val (hg s)).1 (h g g0 hg)
    · exact (closed_exp f hf α g.continuous fun s => congrArg Subtype.val (hg s)).2 h
  constructor
  · rintro ⟨g, hg⟩ y
    exact (at' y (g y) (Subtype.ext (hg y))).1 ⟨g, rfl, funext fun y => Subtype.ext (hg y)⟩
  · intro h
    obtain ⟨y⟩ : Nonempty Y := inferInstance
    obtain ⟨F, -, hF⟩ := (at' y (Complex.log (f y)) (Subtype.ext (Complex.exp_log (hf y)))).2 (h y)
    exact ⟨F, fun y => congrArg Subtype.val (congrFun hF y)⟩

omit [PathConnectedSpace Y] in
include hf in
/-- Part (c): over a simply connected space the criterion is always satisfied. -/
theorem partC [SimplyConnectedSpace Y] : (∃ g : C(Y, ℂ), ∀ y, Complex.exp (g y) = f y) ∧
    ∀ n : ℕ, 1 ≤ n → ∃ g : C(Y, ℂ), ∀ y, g y ^ n = f y := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  constructor
  · obtain ⟨F, ⟨-, hF⟩, -⟩ := Criterion.simple exp_covering (f := into f hf) (a₀ := y)
      (e₀ := Complex.log (f y)) (Subtype.ext (Complex.exp_log (hf y)))
    exact ⟨F, fun y => congrArg Subtype.val (congrFun hF y)⟩
  · intro n hn
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (f y) (n := n) (by omega)
    have d0 : d ≠ 0 := fun h => hf y (by rw [← hd, h, zero_pow (by omega)])
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Criterion.simple (pow_covering hn) (f := into f hf) (a₀ := y)
      (e₀ := ⟨d, d0⟩) (Subtype.ext hd)
    exact ⟨⟨fun y => (F y).1, by fun_prop⟩, fun y => congrArg Subtype.val (congrFun hF y)⟩

end

/-! ### Step 4 -/

/-- The plane without the interval from `-2` to `2`. -/
abbrev Cut : Set ℂ := (Complex.ofReal '' Icc (-2) 2)ᶜ

lemma mem_cut {z : ℂ} : z ∈ Cut ↔ z.im ≠ 0 ∨ 2 < z.re ∨ z.re < -2 := by
  constructor
  · intro h
    by_contra! H
    exact h ⟨z.re, ⟨H.2.2, H.2.1⟩, Complex.ext rfl H.1.symm⟩
  · rintro h ⟨t, ht, rfl⟩
    rcases h with h | h | h
    · exact h rfl
    · exact absurd ht.2 (not_le.2 h)
    · exact absurd ht.1 (not_le.2 h)

lemma cut_open : IsOpen Cut :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl

instance : LocallyPathConnectedSpace Cut := cut_open.locallyPathConnectedSpace

/-- The cut plane is the union of four half planes. -/
instance : PathConnectedSpace Cut := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  have up : IsPathConnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPathConnected ⟨Complex.I, by simp⟩
  have down : IsPathConnected {z : ℂ | z.im < 0} :=
    (convex_halfSpace_im_lt 0).isPathConnected ⟨-Complex.I, by simp⟩
  have right : IsPathConnected {z : ℂ | 2 < z.re} :=
    (convex_halfSpace_re_gt 2).isPathConnected ⟨3, by simp; norm_num⟩
  have left : IsPathConnected {z : ℂ | z.re < -2} :=
    (convex_halfSpace_re_lt (-2)).isPathConnected ⟨-3, by simp; norm_num⟩
  have h1 := up.union right ⟨⟨3, 1⟩, by simp, by simp; norm_num⟩
  have h2 := h1.union down ⟨⟨3, -1⟩, .inr (by simp; norm_num), by simp⟩
  have h3 := h2.union left ⟨⟨-3, 1⟩, .inl (.inl (by simp)), by simp; norm_num⟩
  convert h3 using 1
  ext z
  rw [mem_cut]
  simp only [mem_union, mem_ofPred_eq, ne_iff_lt_or_gt]
  tauto

/-- The function `z - c` on the cut plane. -/
def minus (c : ℝ) : C(Cut, ℂ) := ⟨fun z => z.1 - c, by fun_prop⟩

lemma minus_ne {c : ℝ} (hc : c ∈ Icc (-2 : ℝ) 2) (z : Cut) : minus c z ≠ 0 := fun h =>
  z.2 ⟨c, hc, (sub_eq_zero.1 h).symm⟩

/-- `W(α - c)` is the same number for all `c` on the cut: as maps of the circle the loops
`(α - c)/|α - c|` are homotopic, by moving `c` along the cut. -/
theorem constant_turns {c d : ℝ} (hc : c ∈ Icc (-2 : ℝ) 2) (hd : d ∈ Icc (-2 : ℝ) 2) {y : Cut}
    (α : Path y y) : W (minus c) (minus_ne hc) α = W (minus d) (minus_ne hd) α := by
  obtain ⟨A, hA⟩ := Degree.descend Degree.lap Degree.clap Degree.onto α α.continuous
    fun s t h => Degree.ends α (α.target.trans α.source.symm) s t h
  have mem (t : I) : c + t * (d - c) ∈ Icc (-2 : ℝ) 2 := by
    have := t.2.1; have := t.2.2
    constructor <;> nlinarith [hc.1, hc.2, hd.1, hd.2]
  let K (b : ℝ) (hb : b ∈ Icc (-2 : ℝ) 2) : C(Circle, Circle) :=
    ⟨fun z => normal (minus b (A z)) (minus_ne hb _), cn ((minus b).continuous.comp A.continuous) _⟩
  have eq (b : ℝ) (hb : b ∈ Icc (-2 : ℝ) 2) : Degree.degree (K b hb) = W (minus b) (minus_ne hb) α :=
    Arche.Lessons.Next.N4Turns.CircleIntegers.degree_eq (K b hb) (circ (minus b) (minus_ne hb) α)
      fun s => normal_congr (minus_ne hb _) (minus_ne hb _) (congrArg (minus b) (hA s).symm)
  rw [← eq c hc, ← eq d hd]
  refine (Degree.degreeHomotopy _ _).1.1 ⟨⟨⟨fun p => normal (minus (c + p.1 * (d - c)) (A p.2))
    (minus_ne (mem p.1) _), cn ?_ _⟩, fun z => ?_, fun z => ?_⟩⟩
  · change Continuous fun p : I × Circle => (A p.2).1 - ((c + p.1 * (d - c) : ℝ) : ℂ)
    fun_prop
  · exact normal_congr (minus_ne (mem 0) _) (minus_ne hc _) (by simp)
  · exact normal_congr (minus_ne (mem 1) _) (minus_ne hd _) (by simp)

/-- The turns of a product add up. -/
theorem turns_mul {Y : Type*} [TopologicalSpace Y] {f g h : C(Y, ℂ)} (hf : ∀ y, f y ≠ 0)
    (hg : ∀ y, g y ≠ 0) (hh : ∀ y, h y ≠ 0) (eq : ∀ y, h y = f y * g y) {y : Y} (α : Path y y) :
    W h hh α = W f hf α + W g hg α := by
  obtain ⟨θ, hθ⟩ := exists_angle f hf α
  obtain ⟨φ, hφ⟩ := exists_angle g hg α
  have : Angle (h ∘ α) (fun s => θ s + φ s) := by
    refine ⟨hθ.1.add hφ.1, fun s => ?_⟩
    have h1 := hθ.2 s
    have h2 := hφ.2 s
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [eq, norm_mul, eadd]
    push_cast
    calc f (α s) * g (α s) = (‖f (α s)‖ * (e (θ s) : ℂ)) * (‖g (α s)‖ * (e (φ s) : ℂ)) := by
          rw [← h1, ← h2]
      _ = _ := by ring
  have t := turns h hh α this
  have t1 := turns f hf α hθ
  have t2 := turns g hg α hφ
  have : (W h hh α : ℝ) = W f hf α + W g hg α := by rw [← t, ← t1, ← t2]; ring
  exact_mod_cast this

/-- The loop `s ↦ 3 exp(2πis)`. -/
lemma round_mem (t : ℝ) : (3 * (e t : ℂ)) ∈ Cut := by
  rintro ⟨r, hr, h⟩
  have := congrArg norm h
  rw [Complex.norm_real, norm_mul, Circle.norm_coe, Real.norm_eq_abs] at this
  have := abs_le.2 hr
  norm_num at *
  linarith

def round : Path (⟨3 * (e 0 : ℂ), round_mem 0⟩ : Cut) ⟨3 * (e 0 : ℂ), round_mem 0⟩ where
  toFun s := ⟨3 * (e s : ℂ), round_mem s⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_const.mul ?_) _
    exact continuous_subtypeVal.comp (ce.comp continuous_subtypeVal)
  source' := rfl
  target' := by simp

lemma zero_mem : (0 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num

lemma round_turns : W (minus 0) (minus_ne zero_mem) round = 1 := by
  have : Angle (minus 0 ∘ round) (fun s => (s : ℝ)) := by
    refine ⟨continuous_subtypeVal, fun s => ?_⟩
    have : (minus 0 ∘ round) s = 3 * (e s : ℂ) := by simp [minus, round]
    rw [this, norm_mul, Circle.norm_coe]
    norm_num
  have t := turns _ (minus_ne zero_mem) round this
  have t : (W (minus 0) (minus_ne zero_mem) round : ℝ) = 1 := by rw [← t]; simp
  exact_mod_cast t

theorem partD : (∃ g : C(Cut, ℂ), ∀ z, g z ^ 2 = z.1 ^ 2 - 4) ∧
    (¬ ∃ g : C(Cut, ℂ), ∀ z, g z ^ 2 = z.1 - 2) ∧ ¬ ∃ g : C(Cut, ℂ), ∀ z, g z ^ 2 = z.1 + 2 := by
  have p2 : (2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have m2 : (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have odd (c : ℝ) (hc : c ∈ Icc (-2 : ℝ) 2) : ¬ ∃ g : C(Cut, ℂ), ∀ z, g z ^ 2 = minus c z := by
    rw [partA (minus c) (minus_ne hc) one_le_two]
    intro h
    have := h _ round
    rw [constant_turns hc zero_mem, round_turns] at this
    norm_num at this
  refine ⟨?_, fun ⟨g, hg⟩ => odd 2 p2 ⟨g, fun z => (hg z).trans (by simp [minus])⟩,
    fun ⟨g, hg⟩ => odd (-2) m2 ⟨g, fun z => (hg z).trans (by simp [minus])⟩⟩
  let f : C(Cut, ℂ) := ⟨fun z => z.1 ^ 2 - 4, by fun_prop⟩
  have eq (z : Cut) : f z = minus 2 z * minus (-2) z := by
    change z.1 ^ 2 - 4 = (z.1 - (2 : ℝ)) * (z.1 - (-2 : ℝ))
    push_cast; ring
  have hf (z : Cut) : f z ≠ 0 := by rw [eq]; exact mul_ne_zero (minus_ne p2 z) (minus_ne m2 z)
  refine (partA f hf one_le_two).2 fun y α => ⟨W (minus 2) (minus_ne p2) α, ?_⟩
  rw [turns_mul (minus_ne p2) (minus_ne m2) hf eq, constant_turns m2 p2]
  push_cast; ring

/-- `top.sheets.roots-and-logarithms.proof`. -/
theorem rootsAndLogarithms :
    (∀ (Y : Type*) [TopologicalSpace Y] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
      (f : C(Y, ℂ)) (hf : ∀ y, f y ≠ 0),
      -- (a)
      (∀ n : ℕ, 1 ≤ n → ((∃ g : C(Y, ℂ), ∀ y, g y ^ n = f y) ↔
        ∀ (y : Y) (α : Path y y), (n : ℤ) ∣ W f hf α)) ∧
      -- (b)
      ((∃ g : C(Y, ℂ), ∀ y, Complex.exp (g y) = f y) ↔ ∀ (y : Y) (α : Path y y), W f hf α = 0) ∧
      -- (c)
      (SimplyConnectedSpace Y → (∃ g : C(Y, ℂ), ∀ y, Complex.exp (g y) = f y) ∧
        ∀ n : ℕ, 1 ≤ n → ∃ g : C(Y, ℂ), ∀ y, g y ^ n = f y)) ∧
    -- (d)
    (∃ g : C(Cut, ℂ), ∀ z, g z ^ 2 = z.1 ^ 2 - 4) ∧
    (¬ ∃ g : C(Cut, ℂ), ∀ z, g z ^ 2 = z.1 - 2) ∧ ¬ ∃ g : C(Cut, ℂ), ∀ z, g z ^ 2 = z.1 + 2 :=
  ⟨fun _ _ _ _ f hf => ⟨fun _ hn => partA f hf hn, partB f hf, fun _ => partC f hf⟩, partD⟩

end Arche.Lessons.Next.N4Sheets.Roots
