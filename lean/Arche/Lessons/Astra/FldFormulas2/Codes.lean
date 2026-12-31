import Arche.Lessons.Astra.FldFormulas2.Local
import Arche.Lessons.Astra.FldFormulas2.ThinSets
import Mathlib.Tactic.DeriveCountable

/-! A countable stock of single-valued representatives for individual runs.
A representative need match a run only at the given point. It is analytic
near that point, and becomes a disc formula on each of our slices. In
particular, a chosen zero radical may be represented by the constant zero. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Codes

open Set Metric Filter Topology
open scoped unitInterval
open ThinSets Local Shared WithLp
open Arche.Lessons.MissingAlgebra.Parameters

variable {n : ℕ} {a : Space n} {f g : FunctionN n} {x y : ℂ}

def slice (a : Space n) (h z : ℂ) : Space n := toLp 2 (Slices.line a.ofLp h z)

lemma hit (a : Space n) {h : ℂ} (nz : h ≠ 0) : slice a h h⁻¹ = a := by
  simp [slice, Slices.line_hit nz]

structure Suitable (a : Space n) (f : FunctionN n) : Prop where
  hol : AnalyticAt ℂ f a
  form : ∀ h : ℂ, h ≠ 0 → Built h⁻¹ (f ∘ slice a h)

lemma Suitable.const (c : ℂ) : Suitable a (fun _ => c) :=
  ⟨analyticAt_const, fun _ _ => .const c⟩

lemma Suitable.letter (i : Fin n) : Suitable a (fun u => u i) :=
  ⟨(EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt _, fun h _ => .line a.ofLp h _ i⟩

lemma Suitable.add (hf : Suitable a f) (hg : Suitable a g) :
    Suitable a (fun u => f u + g u) :=
  ⟨hf.hol.fun_add hg.hol, fun h nz => (hf.form h nz).add (hg.form h nz)⟩

lemma Suitable.sub (hf : Suitable a f) (hg : Suitable a g) :
    Suitable a (fun u => f u - g u) :=
  ⟨hf.hol.fun_sub hg.hol, fun h nz => (hf.form h nz).sub (hg.form h nz)⟩

lemma Suitable.mul (hf : Suitable a f) (hg : Suitable a g) :
    Suitable a (fun u => f u * g u) :=
  ⟨hf.hol.fun_mul hg.hol, fun h nz => (hf.form h nz).mul (hg.form h nz)⟩

lemma Suitable.div (hf : Suitable a f) (hg : Suitable a g) (mg : g a ≠ 0) :
    Suitable a (fun u => f u / g u) :=
  ⟨hf.hol.fun_div hg.hol mg, fun h nz =>
    (hf.form h nz).div (hg.form h nz) (by simp [hit _ nz, mg])⟩

lemma Suitable.entire (hf : Suitable a f) {p : Fn} (hp : Differentiable ℂ p) :
    Suitable a (fun u => p (f u)) :=
  ⟨(hp.analyticAt _).comp hf.hol, fun h nz => (hf.form h nz).entire hp⟩

/-- Two slit planes and integer translates cover every logarithm. -/
def start (b : Bool) (x : ℂ) : ℂ :=
  if b then Complex.log x else Complex.log (-x) + Real.pi * Complex.I

def branch (b : Bool) (k : ℤ) (x : ℂ) : ℂ :=
  start b x + k * (2 * Real.pi * Complex.I)

lemma exp_start (nz : x ≠ 0) (b : Bool) : Complex.exp (start b x) = x := by
  cases b <;> simp [start, Complex.exp_add, Complex.exp_log nz,
    Complex.exp_log (neg_ne_zero.mpr nz), Complex.exp_pi_mul_I]

lemma exp_branch (nz : x ≠ 0) (b : Bool) (k : ℤ) : Complex.exp (branch b k x) = x :=
  (Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩).trans (exp_start nz b)

lemma choose_log (e : Complex.exp y = x) :
    ∃ b k, AnalyticAt ℂ (branch b k) x ∧ branch b k x = y := by
  have nz : x ≠ 0 := e ▸ Complex.exp_ne_zero y
  have first : ∃ b, AnalyticAt ℂ (start b) x := by
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane nz with h | h
    · exact ⟨true, analyticAt_clog h⟩
    · exact ⟨false, (analyticAt_id.neg.clog h).fun_add analyticAt_const⟩
  obtain ⟨b, hb⟩ := first
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (e.trans (exp_start nz b).symm)
  exact ⟨b, k, hb.fun_add analyticAt_const, hk.symm⟩

lemma Suitable.log (hf : Suitable a f) {b : Bool} {k : ℤ}
    (hb : AnalyticAt ℂ (branch b k) (f a)) (nz : f a ≠ 0) :
    Suitable a (fun u => branch b k (f u)) := by
  refine ⟨hb.comp hf.hol, fun h mh => ?_⟩
  have bf := hf.form h mh
  have m : (f ∘ slice a h) h⁻¹ = f a := by simp [hit _ mh]
  apply bf.log
  · exact (m.symm ▸ hb : AnalyticAt ℂ (branch b k) ((f ∘ slice a h) h⁻¹)).comp bf.hol
  · exact (bf.hol.continuousAt.eventually_ne (m ▸ nz)).mono fun _ hv => exp_branch hv b k

/-- The nonzero germ is the residual of substitution into the monic polynomial. -/
def solves (f : FunctionN n) :=
  {a : Space n | Suitable a f ∧ (gen a.ofLp).IsRoot (f a)}

lemma exceptional (hn : 5 ≤ n) (f : FunctionN n) : Thin (solves f) := by
  apply local_zero (fun u => (gen u.ofLp).eval (f u))
  · intro a ha
    simp only [gen_eval]
    exact (ha.1.hol.fun_pow n).fun_add (Finset.analyticAt_fun_sum Finset.univ
      fun i _ => ((EuclideanSpace.proj (𝕜 := ℂ) i).analyticAt _).fun_mul (ha.1.hol.fun_pow _))
  · exact fun a ha => ha.2
  · intro a ha zero
    obtain ⟨h, nz, ban⟩ := Built.exclude hn a.ofLp
    have c : Continuous (slice a h) := (PiLp.continuous_toLp _ _).comp (Slices.cont _ _)
    have t : Tendsto (slice a h) (𝓝 h⁻¹) (𝓝 a) := by
      simpa only [hit a nz] using c.tendsto h⁻¹
    exact ban _ (ha.1.form h nz) (t.eventually zero)

/-- These codes index witnesses, not the input formulas. They may also
use zero, positive integers and exponentiation to resolve radicals. -/
inductive Code (n : ℕ) (C P : Type)
  | const (x : C)
  | letter (i : Fin n)
  | nat (m : ℕ)
  | add (f g : Code n C P)
  | sub (f g : Code n C P)
  | mul (f g : Code n C P)
  | div (f g : Code n C P)
  | entire (p : P) (f : Code n C P)
  | exp (f : Code n C P)
  | log (b : Bool) (k : ℤ) (f : Code n C P)
  deriving Countable

variable {Q : Set ℂ} {Φ : Set Fn} {z : ℂ}

def denote : Code n Q Φ → FunctionN n
  | .const c => fun _ => c
  | .letter i => fun u => u i
  | .nat m => fun _ => m
  | .add c d => fun u => denote c u + denote d u
  | .sub c d => fun u => denote c u - denote d u
  | .mul c d => fun u => denote c u * denote d u
  | .div c d => fun u => denote c u / denote d u
  | .entire p c => fun u => p.val (denote c u)
  | .exp c => fun u => Complex.exp (denote c u)
  | .log b k c => fun u => branch b k (denote c u)

def Match (Q : Set ℂ) (Φ : Set Fn) (a : Space n) (x : ℂ) :=
  ∃ c : Code n Q Φ, Suitable a (denote c) ∧ denote c a = x

lemma Match.const (c : Q) : Match Q Φ a c :=
  ⟨.const c, Suitable.const _, rfl⟩

lemma Match.letter (i : Fin n) : Match Q Φ a (a i) :=
  ⟨.letter i, Suitable.letter _, rfl⟩

lemma Match.nat (m : ℕ) : Match Q Φ a m :=
  ⟨.nat m, Suitable.const _, rfl⟩

lemma Match.add (hx : Match Q Φ a x) (hy : Match Q Φ a y) :
    Match Q Φ a (x + y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨.add c d, hc.add hd, rfl⟩

lemma Match.sub (hx : Match Q Φ a x) (hy : Match Q Φ a y) :
    Match Q Φ a (x - y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨.sub c d, hc.sub hd, rfl⟩

lemma Match.mul (hx : Match Q Φ a x) (hy : Match Q Φ a y) :
    Match Q Φ a (x * y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨.mul c d, hc.mul hd, rfl⟩

lemma Match.div (hx : Match Q Φ a x) (hy : Match Q Φ a y) (nz : y ≠ 0) :
    Match Q Φ a (x / y) := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  exact ⟨.div c d, hc.div hd nz, rfl⟩

lemma Match.entire (hx : Match Q Φ a x) (p : Φ) (hp : Differentiable ℂ p.val) :
    Match Q Φ a (p.val x) := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨.entire p c, hc.entire hp, rfl⟩

lemma Match.exp (hx : Match Q Φ a x) : Match Q Φ a (Complex.exp x) := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨.exp c, hc.entire Complex.differentiable_exp, rfl⟩

lemma Match.log (hx : Match Q Φ a x) (e : Complex.exp y = x) : Match Q Φ a y := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨b, k, hk, eq⟩ := choose_log e
  exact ⟨.log b k c, hc.log hk (e ▸ Complex.exp_ne_zero y), eq⟩

lemma Match.root (hx : Match Q Φ a x) {m : ℕ} (hm : m ≠ 0) (e : y ^ m = x) :
    Match Q Φ a y := by
  by_cases zero : y = 0
  · simpa [zero] using (Match.nat (Q := Q) (Φ := Φ) (a := a) 0)
  have he : Complex.exp ((m : ℂ) * Complex.log y) = x := by
    rw [Complex.exp_natCast_mul, Complex.exp_log zero, e]
  have mn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simpa only [mul_div_cancel_left₀ _ mn, Complex.exp_log zero] using
    ((hx.log he).div (.nat m) mn).exp

end Arche.Lessons.Astra.FldFormulas2.Codes
