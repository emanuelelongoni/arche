import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Shared
import Mathlib.Analysis.Complex.SqrtDeriv

/-! The four choices in "Which come home?". For the nested square root the
two loops are given as squares of paths in the plane of the inner root. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Signs

open Set Metric Filter Topology
open scoped unitInterval
open Shared
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (comm)

variable {a : ℂ} {α β : Path a a}

lemma first {u : Fn} (hu : AnalyticAt ℂ u a) (sq : (fun z => u z ^ 2) =ᶠ[𝓝 a] (fun z => z ^ 2 - 16))
    (p : ∀ s, α s ^ 2 - 16 ≠ 0) (q : ∀ s, β s ^ 2 - 16 ≠ 0) :
    Carry (comm α β) u u := by
  have act (γ : Path a a) (nz : ∀ s, γ s ^ 2 - 16 ≠ 0) : Scale γ u :=
    (RegularReturn.fixed (α := γ) (f := fun z => z ^ 2 - 16)
      (fun _ => (analyticAt_id.pow 2).sub analyticAt_const) nz).root (by decide : 2 ≠ 0) hu sq
  exact (act α p).commutes (act β q)

lemma second {v w : Fn} (hv : AnalyticAt ℂ v a) (hw : AnalyticAt ℂ w a)
    (log : Complex.exp ∘ v =ᶠ[𝓝 a] (fun z => z - 4))
    (cube : (fun z => w z ^ 3) =ᶠ[𝓝 a] id)
    (p : ∀ s, α s - 4 ≠ 0 ∧ α s ≠ 0) (q : ∀ s, β s - 4 ≠ 0 ∧ β s ≠ 0) :
    Carry (comm α β) (fun z => v z + w z) (fun z => v z + w z) := by
  have act (γ : Path a a) (nz : ∀ s, γ s - 4 ≠ 0 ∧ γ s ≠ 0) : Shift γ v ∧ Scale γ w :=
    ⟨(RegularReturn.fixed (α := γ) (f := fun z => z - 4)
      (fun _ => analyticAt_id.sub analyticAt_const) (fun s => (nz s).1)).log hv log,
     (RegularReturn.fixed (α := γ) (f := id) (fun _ => analyticAt_id)
       (fun s => (nz s).2)).root (by decide : 3 ≠ 0) hw cube⟩
  exact ((act α p).1.commutes (act β q).1).add ((act α p).2.commutes (act β q).2)

lemma fourth {v : Fn} (pr : Primitive a (fun z => Complex.exp (z ^ 2) / (z - 4)) v)
    (p : ∀ s, α s - 4 ≠ 0) (q : ∀ s, β s - 4 ≠ 0) : Carry (comm α β) v v := by
  have act (γ : Path a a) (nz : ∀ s, γ s - 4 ≠ 0) : Shift γ v := by
    refine integral_shift (Carry.fixed (fun s => ?_)) pr
    exact (analyticAt_id.pow 2).cexp.div (analyticAt_id.sub analyticAt_const) (nz s)
  exact (act α p).commutes (act β q)

/-! ### A counterexample on the four sheets of (w² − 1)² = t -/

def Safe (z : ℂ) : Prop := z ≠ 0 ∧ z ≠ 1 ∧ z - 4 ≠ 0 ∧ z ^ 2 - 16 ≠ 0

def half (s : I) := Complex.exp (((Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I)
def left (s : I) := half s / 2
def right (s : I) := 1 - half s ^ 2 / 2

lemma half_cont : Continuous half := by unfold half; fun_prop
@[simp] lemma half_zero : half 0 = 1 := by simp [half]
@[simp] lemma half_one : half 1 = -1 := by simp [half, Complex.exp_pi_mul_I]
@[simp] lemma half_norm (s : I) : ‖half s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma left_norm (s : I) : ‖left s‖ = 1/2 := by norm_num [left, norm_div]
lemma right_near (s : I) : ‖1 - right s‖ = 1/2 := by
  norm_num [right, norm_div, norm_pow]

def aroundZero : Path (1/4 : ℂ) (1/4) where
  toFun s := left s ^ 2
  continuous_toFun := by unfold left half; fun_prop
  source' := by norm_num [left]
  target' := by norm_num [left]

def aroundOne : Path (1/4 : ℂ) (1/4) where
  toFun s := right s ^ 2
  continuous_toFun := by unfold right half; fun_prop
  source' := by norm_num [right]
  target' := by norm_num [right]

lemma safe_square {x : ℂ} (nz : x ≠ 0) (p : x ≠ 1) (m : x ≠ -1) (h : ‖x‖ ≤ 3/2) :
    Safe (x ^ 2) := by
  have small : ‖x ^ 2‖ < 4 := by rw [norm_pow]; nlinarith [norm_nonneg x]
  refine ⟨pow_ne_zero _ nz, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact (eq_or_eq_neg_of_sq_eq_sq x 1 (by simpa using e)).elim p m
  · rw [sub_eq_zero.mp e] at small
    norm_num at small
  · have E := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp e)
    rw [norm_pow] at E
    norm_num at E
    rw [norm_pow] at small
    nlinarith [sq_nonneg ‖x‖]

lemma safe_zero (s : I) : Safe (aroundZero s) := by
  have h := left_norm s
  apply safe_square (x := left s) <;> first | linarith | intro e; rw [e] at h; norm_num at h

lemma safe_one (s : I) : Safe (aroundOne s) := by
  have h := right_near s
  apply safe_square (x := right s)
  · intro e; rw [e] at h; norm_num at h
  · intro e; rw [e] at h; norm_num at h
  · intro e; rw [e] at h; norm_num at h
  · have le := norm_sub_le (1 : ℂ) (1 - right s)
    rw [sub_sub_cancel, h, norm_one] at le
    linarith

def Over (p : Path a a) (x y : ℂ) : Prop :=
  ∃ w : Path x y, ∀ t, ((w t) ^ 2 - 1) ^ 2 = p t

variable {x y z : ℂ}

lemma Over.trans (u : Over α x y) (v : Over β y z) : Over (α.trans β) x z := by
  obtain ⟨w, hw⟩ := u
  obtain ⟨w', hw'⟩ := v
  refine ⟨w.trans w', fun t => ?_⟩
  simp only [Path.trans_apply]
  split_ifs
  exacts [hw _, hw' _]

lemma Over.back (u : Over α x y) : Over α.symm y x := by
  obtain ⟨w, hw⟩ := u
  exact ⟨w.symm, fun t => hw _⟩

lemma Over.neg (u : Over α x y) : Over α (-x) (-y) := by
  obtain ⟨w, hw⟩ := u
  exact ⟨w.map (f := fun z => -z) continuous_neg, fun t => by simpa using hw t⟩

def A := Complex.sqrt (1 + 1/2)
def B := Complex.sqrt (1/2)

lemma sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  simp [Complex.sqrt]

lemma good_left (s : I) : 0 ≤ (1 + left s).re := by
  have h := (Complex.abs_re_le_norm (left s)).trans_eq (left_norm s)
  rw [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h).1]

lemma good_right (s : I) : 0 ≤ (1 + right s).re := by
  have h := (Complex.abs_re_le_norm (1 - right s)).trans_eq (right_near s)
  rw [Complex.add_re, Complex.one_re]
  rw [Complex.sub_re, Complex.one_re] at h
  linarith [(abs_le.mp h).2]

lemma swap_sheets : Over aroundZero A B := by
  let w : Path A B := {
    toFun := fun s => Complex.sqrt (1 + left s)
    continuous_toFun := continuous_iff_continuousAt.mpr fun s =>
      (Complex.continuousAt_sqrt (.inl (good_left s))).comp (f := fun t => 1 + left t)
        (by unfold left half; fun_prop)
    source' := by simp [A, left]
    target' := by norm_num [B, left] }
  refine ⟨w, fun t => ?_⟩
  change (Complex.sqrt (1 + left t) ^ 2 - 1) ^ 2 = left t ^ 2
  rw [sqrt_sq, add_sub_cancel_left]

lemma positive_sheet : Over aroundOne A A := by
  let w : Path A A := {
    toFun := fun s => Complex.sqrt (1 + right s)
    continuous_toFun := continuous_iff_continuousAt.mpr fun s =>
      (Complex.continuousAt_sqrt (.inl (good_right s))).comp (f := fun t => 1 + right t)
        (by unfold right half; fun_prop)
    source' := by norm_num [A, right]
    target' := by norm_num [A, right] }
  refine ⟨w, fun t => ?_⟩
  change (Complex.sqrt (1 + right t) ^ 2 - 1) ^ 2 = right t ^ 2
  rw [sqrt_sq, add_sub_cancel_left]

lemma negative_sheet : Over aroundOne B (-B) := by
  let w : Path B (-B) := {
    toFun := fun s => B * half s
    continuous_toFun := continuous_const.mul half_cont
    source' := by simp
    target' := by simp }
  refine ⟨w, fun t => ?_⟩
  change ((B * half t) ^ 2 - 1) ^ 2 = right t ^ 2
  rw [mul_pow, B, sqrt_sq]
  unfold right
  ring

lemma four : Over (comm aroundZero aroundOne) A (-A) :=
  ((swap_sheets.trans negative_sheet).trans swap_sheets.neg.back).trans positive_sheet.neg.back

def Nested (a : ℂ) (u v : Fn) : Prop :=
  AnalyticAt ℂ u a ∧ AnalyticAt ℂ v a ∧ (fun z => u z ^ 2) =ᶠ[𝓝 a] id ∧
  (fun z => v z ^ 2) =ᶠ[𝓝 a] (fun z => 1 + u z)

/-- The continuous lift gives actual analytic square-root germs at every stage.
The terminal outer germ is the negative of the initial one. -/
lemma changed (safety : ∀ s, Safe (α s)) (path : Over α x (-x)) :
    ∃ u v, Nested a u v ∧ v a = x ∧ Carry α u u ∧ Carry α v (fun z => -v z) ∧ ¬ Carry α v v := by
  obtain ⟨w, hw⟩ := path
  let r := fun t => w t ^ 2 - 1
  have nr (t) : r t ≠ 0 := by
    intro e
    have e' : r t ^ 2 = α t := hw t
    exact (safety t).1 (by rw [← e', e]; norm_num)
  have nw (t) : w t ≠ 0 := by
    intro e
    exact (safety t).2.1 (by rw [← hw t, e]; norm_num)
  have idPath : Along α (fun _ => id) := Along.fixed (fun _ => analyticAt_id)
  obtain ⟨U, hU, valU, sqU⟩ := idPath.lift (P := fun z => z ^ 2) (w := r) α.continuous
    (by unfold r; fun_prop) hw (fun _ => analyticAt_id.pow 2)
    (fun t => power_regular (by decide) (nr t))
  have rad : Along α (fun t z => 1 + U t z) :=
    (Along.fixed (f := fun _ => 1) (fun _ => analyticAt_const)).add hU
  obtain ⟨V, hV, valV, sqV⟩ := rad.lift (P := fun z => z ^ 2) (w := w) α.continuous
    w.continuous (fun t => by rw [valU, show r t = w t ^ 2 - 1 from rfl]; ring)
    (fun _ => analyticAt_id.pow 2) (fun t => power_regular (by decide) (nw t))
  have h₀ : AnalyticAt ℂ (U 0) a := by simpa using hU.hol 0
  have h₁ : AnalyticAt ℂ (U 1) a := by simpa using hU.hol 1
  have k₀ : AnalyticAt ℂ (V 0) a := by simpa using hV.hol 0
  have k₁ : AnalyticAt ℂ (V 1) a := by simpa using hV.hol 1
  have u₀ : (fun z => U 0 z ^ 2) =ᶠ[𝓝 a] id := by simpa [Function.comp_def] using sqU 0
  have u₁ : (fun z => U 1 z ^ 2) =ᶠ[𝓝 a] id := by simpa [Function.comp_def] using sqU 1
  have v₀ : (fun z => V 0 z ^ 2) =ᶠ[𝓝 a] (fun z => 1 + U 0 z) := by
    simpa [Function.comp_def] using sqV 0
  have v₁ : (fun z => V 1 z ^ 2) =ᶠ[𝓝 a] (fun z => 1 + U 1 z) := by
    simpa [Function.comp_def] using sqV 1
  have ex : V 0 a = x := by simpa using valV 0
  have ey : V 1 a = -x := by simpa using valV 1
  have nx : x ≠ 0 := by simpa using nw 0
  have ux : U 1 a = r 1 := by simpa using valU 1
  have uy : U 0 a = r 0 := by simpa using valU 0
  have same : U 1 =ᶠ[𝓝 a] U 0 := inverse_unique (P := fun z => z ^ 2)
    h₁.continuousAt h₀.continuousAt (analyticAt_id.pow 2)
    (power_regular (by decide) (by rw [ux]; exact nr _))
    (by simp [ux, uy, r]) (u₁.trans u₀.symm)
  refine ⟨U 0, V 0, ⟨h₀, k₀, u₀, v₀⟩, ex, ⟨U, hU, .refl _ _, same⟩,
    ⟨V, hV, .refl _ _, ?_⟩, fun back => ?_⟩
  · apply inverse_unique (P := fun z => z ^ 2) k₁.continuousAt k₀.continuousAt.neg
      (analyticAt_id.pow 2) (power_regular (by decide) (by rw [ey]; exact neg_ne_zero.mpr nx))
    · simp [ex, ey]
    · filter_upwards [v₀, v₁, same] with z h k e
      change V 1 z ^ 2 = (-V 0 z) ^ 2
      rw [neg_sq, h, k, e]
  · have eq : V 1 a = V 0 a := (Carry.unique (p := α) (f := V 0) (g := V 1)
      ⟨V, hV, .refl _ _, .refl _ _⟩ back).eq_of_nhds
    rw [ex, ey] at eq
    exact nx (self_eq_neg.mp eq.symm)

lemma safe_comm (p : ∀ s, Safe (α s)) (q : ∀ s, Safe (β s)) (s : I) :
    Safe (comm α β s) := by
  simp only [Arche.Lessons.MissingAlgebra.Parameters.NoFormula.comm, Path.trans_apply, Path.symm_apply]
  split_ifs <;> first | exact p _ | exact q _

/-- The first, second and fourth expressions always come home. The third
fails on two explicit loops which are safe even for the other expressions. -/
theorem whichComeHome :
    (∀ {a : ℂ} {α β : Path a a} {u : Fn}, AnalyticAt ℂ u a →
      (fun z => u z ^ 2) =ᶠ[𝓝 a] (fun z => z ^ 2 - 16) →
      (∀ s, α s ^ 2 - 16 ≠ 0) → (∀ s, β s ^ 2 - 16 ≠ 0) → Carry (comm α β) u u) ∧
    (∀ {a : ℂ} {α β : Path a a} {v w : Fn}, AnalyticAt ℂ v a → AnalyticAt ℂ w a →
      Complex.exp ∘ v =ᶠ[𝓝 a] (fun z => z - 4) → (fun z => w z ^ 3) =ᶠ[𝓝 a] id →
      (∀ s, α s - 4 ≠ 0 ∧ α s ≠ 0) → (∀ s, β s - 4 ≠ 0 ∧ β s ≠ 0) →
      Carry (comm α β) (fun z => v z + w z) (fun z => v z + w z)) ∧
    ((∀ s, Safe (aroundZero s)) ∧ (∀ s, Safe (aroundOne s)) ∧
      ∃ u v, Nested (1/4) u v ∧ v (1/4) = A ∧ Carry (comm aroundZero aroundOne) u u ∧
        Carry (comm aroundZero aroundOne) v (fun z => -v z) ∧ ¬ Carry (comm aroundZero aroundOne) v v) ∧
    (∀ {a : ℂ} {α β : Path a a} {v : Fn}, Primitive a (fun z => Complex.exp (z ^ 2) / (z - 4)) v →
      (∀ s, α s - 4 ≠ 0) → (∀ s, β s - 4 ≠ 0) → Carry (comm α β) v v) :=
  ⟨@first, @second, ⟨safe_zero, safe_one, changed (safe_comm safe_zero safe_one) four⟩, @fourth⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Signs
