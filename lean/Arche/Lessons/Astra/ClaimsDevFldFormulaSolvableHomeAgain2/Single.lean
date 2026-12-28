import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Forbidden
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.DeriveCountable

/-! All the values at a *single* parameter. The value relation includes every
possible choice at a root or logarithm, even at a point where a radical has
no local analytic continuation. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Single

open Set Metric Filter Topology
open Shared Forbidden

/-- Finite calculation trees. A list of instructions can be unfolded by
repeating previously chosen subtrees. Conversely, evaluate a tree in
postorder to obtain a list, with separate calls for independent choices. -/
inductive Value (t : ℂ) : ℂ → Prop
  | rat (q : ℚ) : Value t q
  | var : Value t t
  | add {x y} : Value t x → Value t y → Value t (x + y)
  | sub {x y} : Value t x → Value t y → Value t (x - y)
  | mul {x y} : Value t x → Value t y → Value t (x * y)
  | div {x y} : Value t x → Value t y → y ≠ 0 → Value t (x / y)
  | root {x y} (m : ℕ) : m ≠ 0 → Value t x → y ^ m = x → Value t y
  | log {x y} : Value t x → Complex.exp y = x → Value t y
  | exp {x} : Value t x → Value t (Complex.exp x)

def S := {t : ℂ | ∃ x, Value t x ∧ quintic t x}

/-! Two determinations and their integral translates cover all logarithms
locally, including at a negative real argument. -/
def baseLog (b : Bool) (z : ℂ) : ℂ :=
  if b then Complex.log z else Complex.log (-z) + Real.pi * Complex.I

def branch (b : Bool) (k : ℤ) (z : ℂ) : ℂ :=
  baseLog b z + k * (2 * Real.pi * Complex.I)

lemma expBase {z : ℂ} (nz : z ≠ 0) (b : Bool) : Complex.exp (baseLog b z) = z := by
  cases b
  · simp [baseLog, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log (neg_ne_zero.mpr nz)]
  · exact Complex.exp_log nz

lemma expBranch {z : ℂ} (nz : z ≠ 0) (b : Bool) (k : ℤ) :
    Complex.exp (branch b k z) = z :=
  (Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩).trans (expBase nz b)

lemma chooseLog {t w : ℂ} {f : Fn} (h : Built univ t f) (hw : Complex.exp w = f t) :
    ∃ (b : Bool) (k : ℤ), Built univ t (branch b k ∘ f) ∧ branch b k (f t) = w := by
  have nz : f t ≠ 0 := hw ▸ Complex.exp_ne_zero w
  have ex : ∃ b, AnalyticAt ℂ (baseLog b) (f t) := by
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane nz with hb | hb
    · exact ⟨true, analyticAt_clog hb⟩
    · exact ⟨false, (analyticAt_id.neg.clog hb).add analyticAt_const⟩
  obtain ⟨b, hb⟩ := ex
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hw.trans (expBase nz b).symm)
  have an : AnalyticAt ℂ (branch b k) (f t) := hb.add analyticAt_const
  refine ⟨b, k, h.log (an.comp h.hol) ?_, hk.symm⟩
  exact (h.hol.continuousAt.eventually_ne nz).mono fun _ hz => expBranch hz b k

/-- Codes for a countable supply of functions. We only need each value
to be attained by some code which is a valid formula near that point. -/
inductive Code
  | rat (q : ℚ)
  | var
  | add (a b : Code)
  | sub (a b : Code)
  | mul (a b : Code)
  | div (a b : Code)
  | log (b : Bool) (k : ℤ) (a : Code)
  | exp (a : Code)
  deriving Countable

def run : Code → Fn
  | .rat q => fun _ => q
  | .var => id
  | .add a b => fun z => run a z + run b z
  | .sub a b => fun z => run a z - run b z
  | .mul a b => fun z => run a z * run b z
  | .div a b => fun z => run a z / run b z
  | .log b k a => branch b k ∘ run a
  | .exp a => Complex.exp ∘ run a

def Realised (t x : ℂ) := ∃ a : Code, Built univ t (run a) ∧ run a t = x

variable {t x y : ℂ}

lemma Realised.log (h : Realised t x) (eq : Complex.exp y = x) : Realised t y := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, k, hab, e⟩ := chooseLog ha eq
  exact ⟨.log b k a, hab, e⟩

lemma Realised.exp (h : Realised t x) : Realised t (Complex.exp x) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨.exp a, ha.comp (mem_univ _) Complex.differentiable_exp, rfl⟩

lemma Realised.rat (q : ℚ) : Realised t q := ⟨.rat q, Built.const _, rfl⟩

lemma Realised.div (h : Realised t x) (j : Realised t y) (nz : y ≠ 0) : Realised t (x / y) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := j
  exact ⟨.div a b, ha.div hb nz, rfl⟩

/-- At zero we may replace the whole radical by the constant zero to
match this value. Else choose precisely the logarithm m log y of x. -/
lemma Realised.root {m : ℕ} (hm : m ≠ 0) (h : Realised t x) (eq : y ^ m = x) :
    Realised t y := by
  by_cases hy : y = 0
  · simpa [hy] using (Realised.rat (t := t) 0)
  have he : Complex.exp (m * Complex.log y) = x := by
    rw [Complex.exp_natCast_mul, Complex.exp_log hy, eq]
  have r : Realised t (m : ℂ) := by simpa using (Realised.rat (t := t) (m : ℚ))
  have nz : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simpa only [mul_div_cancel_left₀ _ nz, Complex.exp_log hy] using ((h.log he).div r nz).exp

lemma realise (h : Value t x) : Realised t x := by
  induction h with
  | rat q => exact Realised.rat q
  | var => exact ⟨.var, Built.var, rfl⟩
  | add _ _ u v =>
    obtain ⟨a, ha, rfl⟩ := u
    obtain ⟨b, hb, rfl⟩ := v
    exact ⟨.add a b, ha.add hb, rfl⟩
  | sub _ _ u v =>
    obtain ⟨a, ha, rfl⟩ := u
    obtain ⟨b, hb, rfl⟩ := v
    exact ⟨.sub a b, ha.sub hb, rfl⟩
  | mul _ _ u v =>
    obtain ⟨a, ha, rfl⟩ := u
    obtain ⟨b, hb, rfl⟩ := v
    exact ⟨.mul a b, ha.mul hb, rfl⟩
  | div _ _ nz u v => exact u.div v nz
  | root _ hm _ eq u => exact u.root hm eq
  | log _ eq u => exact u.log eq
  | exp _ u => exact u.exp

def error (a : Code) (z : ℂ) := run a z ^ 5 - 5 * run a z + z

lemma countable : S.Countable := by
  refine (countable_iUnion (fun a : Code => Branches.isolated_countable (error a))).mono ?_
  rintro t ⟨x, hx, root⟩
  obtain ⟨a, h, rfl⟩ := realise hx
  have an : AnalyticAt ℂ (error a) t :=
    ((h.hol.pow 5).sub (analyticAt_const.mul h.hol)).add analyticAt_id
  refine mem_iUnion.mpr ⟨a, root, an.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_⟩
  exact fun e => noFormula (h.solves e)

theorem howManyAreSolved :
    S.Countable ∧ S.Nonempty ∧ 0 ∈ S ∧ 4 ∈ S ∧ ¬ (∀ t : ℝ, (t : ℂ) ∈ S) ∧
    ∀ (a : ℂ) (r : ℝ), 0 < r → ¬ ball a r ⊆ S := by
  have zero : (0 : ℂ) ∈ S := ⟨0, .var, by norm_num [quintic]⟩
  have four : (4 : ℂ) ∈ S := ⟨(1 : ℚ), .rat _, by norm_num [quintic]⟩
  refine ⟨countable, ⟨0, zero⟩, zero, four, fun h => ?_, fun a r hr sub => ?_⟩
  · exact Set.not_countable_univ (α := ℝ)
      ((countable.preimage Complex.ofReal_injective).mono (fun t _ => h t))
  · obtain ⟨z, hz, hz'⟩ := (countable.dense_compl ℝ).exists_mem_open
      (isOpen_ball (x := a) (ε := r)) ⟨a, mem_ball_self hr⟩
    exact hz (sub hz')

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Single
