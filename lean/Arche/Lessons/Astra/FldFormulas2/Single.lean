import Arche.Lessons.Astra.FldFormulas2.Runs

/-! Countable alphabets of constants and entire functions. Take the union
over finite lists, then restrict to the real locus for the last assertion. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Single

open Set Metric Filter Topology
open scoped unitInterval
open Shared ThinSets Codes Runs
open Arche.Lessons.MissingAlgebra.Parameters

variable {n : ℕ} {Q : Set ℂ} {Φ : Set Fn} {a : Space n} {x : ℂ}

/-- One fixed formula, with all possible runs. -/
def success (L : List (Instr n Q Φ)) :=
  {a : Space n | ∃ x us, Run a L (x :: us) ∧ (gen a.ofLp).IsRoot x}

lemma fixed_list (hn : 5 ≤ n) (cq : Q.Countable) (cp : Φ.Countable)
    (e : ∀ p ∈ Φ, Differentiable ℂ p) (L : List (Instr n Q Φ)) :
    Thin (success L) := by
  have := cq.to_subtype
  have := cp.to_subtype
  refine (ThinSets.union (s := fun c : Code n Q Φ => solves (denote c))
    (fun c => exceptional hn (denote c))).mono ?_
  rintro a ⟨x, us, run, root⟩
  obtain ⟨c, hc, rfl⟩ := run.matches e x List.mem_cons_self
  exact mem_iUnion.mpr ⟨c, hc, root⟩

def Impossible (Q : Set ℂ) (Φ : Set Fn) (a : Space n) :=
  ∀ x : ℂ, (gen a.ofLp).IsRoot x → ¬ Value Q Φ a x

/-- Count the lists, including those of arbitrary finite length. -/
theorem count_lists (n : ℕ) (cq : Q.Countable) (cp : Φ.Countable) :
    Countable (List (Instr n Q Φ)) := by
  have := cq.to_subtype
  have := cp.to_subtype
  infer_instance

lemma all_lists (hn : 5 ≤ n) (cq : Q.Countable) (cp : Φ.Countable)
    (e : ∀ p ∈ Φ, Differentiable ℂ p) :
    ∃ T : Set (Space n), Thin T ∧ ∀ a ∉ T, Impossible Q Φ a := by
  have := count_lists n cq cp
  refine ⟨⋃ L : List (Instr n Q Φ), success L, ThinSets.union (fixed_list hn cq cp e), ?_⟩
  rintro a h x root ⟨L, us, r⟩
  exact h (mem_iUnion.mpr ⟨L, x, us, r, root⟩)

def rationals : Set ℂ := range fun q : ℚ => (q : ℂ)
def exps : Set Fn := {Complex.exp}

abbrev Basic (a : Space n) := Value rationals exps a

lemma rat (q : ℚ) : Basic a q := .const ⟨q, mem_range_self q⟩

lemma exp (h : Basic a x) : Basic a (Complex.exp x) := h.entire ⟨_, rfl⟩

lemma one : Basic a 1 := by simpa using rat (a := a) 1
lemma neg_one : Basic a (-1) := by simpa using rat (a := a) (-1)
lemma two : Basic a 2 := by simpa using rat (a := a) 2

lemma imag : Basic a Complex.I :=
  neg_one.root (m := 2) (by decide) Complex.I_sq

lemma pi : Basic a Real.pi := by
  have t := (neg_one (a := a)).log Complex.exp_pi_mul_I
  simpa only [mul_div_cancel_right₀ _ Complex.I_ne_zero] using t.div imag Complex.I_ne_zero

lemma sin (h : Basic a x) : Basic a (Complex.sin x) := by
  have neg : Basic a (-x) := by simpa using neg_one.mul h
  exact (((exp (neg.mul imag)).sub (exp (h.mul imag))).mul imag).div two (by norm_num)

lemma cos (h : Basic a x) : Basic a (Complex.cos x) := by
  have neg : Basic a (-x) := by simpa using neg_one.mul h
  exact ((exp (h.mul imag)).add (exp (neg.mul imag))).div two (by norm_num)

/-- A single thin exceptional set for the whole alphabet. For rationals
and exp the real complement is dense, even with i, π, e, sin and cos. -/
theorem single (hn : 5 ≤ n) (cq : Q.Countable) (cp : Φ.Countable)
    (e : ∀ p ∈ Φ, Differentiable ℂ p) :
    (∃ T : Set (Space n), Thin T ∧ ∀ a ∉ T, Impossible Q Φ a) ∧
    Dense {x : RealVec n | Impossible rationals exps (embed x)} ∧
    ∀ a : Space n, Basic a Complex.I ∧ Basic a Real.pi ∧ Basic a (Complex.exp 1) ∧
      ∀ x, Basic a x → Basic a (Complex.sin x) ∧ Basic a (Complex.cos x) := by
  refine ⟨all_lists hn cq cp e, ?_, fun _ =>
    ⟨imag, pi, exp one, fun _ h => ⟨sin h, cos h⟩⟩⟩
  have cr : rationals.Countable := countable_range _
  have ce : exps.Countable := countable_singleton _
  obtain ⟨T, ht, out⟩ := all_lists hn cr ce (by
    rintro p (rfl : p = Complex.exp)
    exact Complex.differentiable_exp)
  exact ht.real_dense.mono (fun _ m => out _ m)

end Arche.Lessons.Astra.FldFormulas2.Single
