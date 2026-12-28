import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.LogScore

open Set Filter
open scoped Topology
noncomputable section

/-- Positive probability vectors, and honesty without a uniqueness assumption. -/
def Belief {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

def Honest (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ p q : Fin n → ℝ, Belief p → Belief q →
    ∑ i, p i * f (q i) ≤ ∑ i, p i * f (p i)

private def pair (m : ℕ) (u v r : ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons u (Fin.cons v (fun _ => r))

private lemma belief_pair {m : ℕ} {u v r : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) (hs : u + v + m * r = 1) :
    Belief (pair m u v r) := by
  constructor
  · intro i
    refine Fin.cases hu (fun j => ?_) i
    exact Fin.cases (motive := fun k => 0 < pair m u v r k.succ) hv (fun _ => hr) j
  · simp only [pair, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← add_assoc]
    exact hs

variable {n : ℕ} {f : ℝ → ℝ}

/-- Reserve the leftover probability equally for the remaining outcomes. -/
private lemma transfer (hn : 3 ≤ n) (h : Honest n f) {u v a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hs : u + v < 1)
    (ha : 0 < a) (hb : 0 < b) (he : a + b = u + v) :
    u * f a + v * f b ≤ u * f u + v * f v := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [Nat.add_comm] at hm
  subst n
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let r := (1 - (u + v)) / m
  have hr : 0 < r := div_pos (sub_pos.mpr hs) hm
  have total : u + v + (m : ℝ) * r = 1 := by
    unfold r
    rw [mul_div_cancel₀ _ hm.ne']
    ring
  have hi := h _ _ (belief_pair hu hv hr total) (belief_pair ha hb hr (he.symm ▸ total))
  simp only [pair, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc] at hi
  exact le_of_add_le_add_right hi

private lemma equal_slope (hn : 3 ≤ n) (h : Honest n f)
    (hf : DifferentiableOn ℝ f (Ioo 0 1)) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hs : u + v < 1) :
    u * deriv f u = v * deriv f v := by
  have du := (hf.differentiableAt (Ioo_mem_nhds hu (by linarith : u < 1))).hasDerivAt
  have dv := (hf.differentiableAt (Ioo_mem_nhds hv (by linarith : v < 1))).hasDerivAt
  let G (t : ℝ) := u * f (u + t) + v * f (v - t)
  have hm : IsLocalMax G 0 := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hu) hv] with t ht
    simpa [G] using transfer hn h hu hv hs
      (show 0 < u + t by linarith [ht.1]) (show 0 < v - t by linarith [ht.2]) (by ring)
  have dg : HasDerivAt G (u * deriv f u - v * deriv f v) 0 := by
    have hu' : HasDerivAt f (deriv f u) (u + 0) := by simpa using du
    have hv' : HasDerivAt f (deriv f v) (v - 0) := by simpa using dv
    simpa [G, Function.comp_def, sub_eq_add_neg] using
      ((hu'.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add u)).const_mul u).add
      ((hv'.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_sub v)).const_mul v)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero dg)
