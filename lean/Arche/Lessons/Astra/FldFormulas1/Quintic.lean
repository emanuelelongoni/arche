import Arche.Lessons.Astra.FldFormulas1.Discriminant
import Arche.Lessons.Astra.FldFormulas1.Expressions

/-! All numerical choices, for any formula in the n coefficient letters, n ≥ 5. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Quintic
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared

open Polynomial Runs Expressions Thin
open Arche.Lessons.SeveralComplex.Cauchy (analytic_iff)

variable {n i N : ℕ} {a b : Coeff n} {U : Set (Coeff n)} {D : Set ℂ}
    {s : Rules n} {u : ℕ → MapN n} {f : MapN n}

/-- Vary the constant coefficient alone. -/
def line (b : Coeff n) (t : ℂ) : Coeff n :=
  fun j => b j - if j.val = n-1 then t else 0

lemma start (b : Coeff n) : line b 0 = b := by ext; simp [line]

lemma coordinates (D : Set ℂ) (b : Coeff n) (j : Fin n) :
    Build False D (fun t => line b t j) := by
  by_cases h : j.val = n-1
  · simpa only [line, h, ↓reduceIte] using! (const False D (b j)).sub (param False D)
  · simpa only [line, h, ↓reduceIte, sub_zero] using const False D (b j)

lemma diff (b : Coeff n) : Differentiable ℂ (line b) :=
  fun _ => differentiableAt_pi.mpr fun j =>
    (coordinates univ b j).hol.differentiableAt univ_mem

lemma along (hn : 0 < n) (b : Coeff n) (t : ℂ) : equation (line b t) = equation b - C t := by
  let k : Fin n := ⟨n-1, by omega⟩
  have sum : ∑ j : Fin n, C (if j.val = n-1 then t else 0) * X^(n-1-j.val) = C t := by
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro j _ h
      have ne : j.val ≠ n-1 := fun e => h (Fin.ext e)
      simp [ne]
    · simp
  simp only [equation, line, map_sub, sub_mul, Finset.sum_sub_distrib, sum, add_sub_assoc]

lemma restrict_step (d : Rule n i) (ih : ∀ j < i, Build False D (u j ∘ line b))
    (df : DifferentiableOn ℂ (f ∘ line b) D)
    (e : ∀ t ∈ D, d.Holds (line b t) (atPoint u (line b t)) (f (line b t))) :
    Build False D (f ∘ line b) := by
  cases d with
  | const c => exact (const False D c).congr fun t ht => e t ht
  | letter j => exact (coordinates D b j).congr fun t ht => e t ht
  | add j k => exact ((ih j j.isLt).add (ih k k.isLt)).congr fun t ht => e t ht
  | sub j k => exact ((ih j j.isLt).sub (ih k k.isLt)).congr fun t ht => e t ht
  | mul j k => exact ((ih j j.isLt).mul (ih k k.isLt)).congr fun t ht => e t ht
  | div j k => exact ((ih j j.isLt).div (ih k k.isLt)
      (fun t ht => (e t ht).1)).congr fun t ht => (e t ht).2
  | entire φ hol j => exact ((ih j j.isLt).entire hol).congr fun t ht => e t ht
  | root m hm j => exact (ih j j.isLt).root df m hm e
  | log j => exact (ih j j.isLt).log df e

lemma restrict_chart (p : Chart s N) (sub : MapsTo (line b) D p.B.set) :
    ∀ j < N, Build False D (p.u j ∘ line b) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    refine restrict_step (s j) (fun k hk => ih k hk (hk.trans hj)) ?_
      (fun t ht => p.run _ (sub ht) j hj)
    exact (p.hol j hj).differentiableOn.comp (diff b).differentiableOn sub

def errorFn (f : MapN n) : MapN n := fun a => (equation a).eval (f a)

lemma analytic_error (df : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (errorFn f) U := by
  have eq : errorFn f = f^n + ∑ j : Fin n, (fun a : Coeff n => a j) * f^(n-1-j.val) := by
    funext a
    simp [errorFn, equation, eval_finsetSum, Finset.sum_apply]
  rw [eq]
  intro z hz
  exact ((df z hz).pow n).add (Finset.univ.analyticAt_sum fun j _ =>
    (proj j z).mul ((df z hz).pow _))

lemma nonzero (hn : 5 ≤ n) (p : Chart s (i+1)) :
    ¬ EqOn (errorFn (p.u i)) 0 p.B.set := by
  intro h
  obtain ⟨b, hb, num⟩ := Discriminant.inside (by omega) p.B
  have init : line b 0 ∈ p.B.set := by rwa [start]
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    ((diff b).continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds init))
  have maps : MapsTo (line b) (ball 0 r) p.B.set := sub
  obtain ⟨k, v, w, hw, _, e⟩ := (restrict_chart p maps i (Nat.lt_succ_self _)).output
  have deg := Discriminant.degree (by omega) b
  apply Critical.impossible (f := equation b) (by rwa [deg]) (by rwa [deg]) hr hw
  intro t ht
  have eq : (equation (line b t)).eval (p.u i (line b t)) = 0 := h (maps ht)
  rw [along (by omega), eval_sub, eval_C, sub_eq_zero] at eq
  rw [e]
  exact eq

def bad (i : ℕ) (s : Rules n) : Set (Coeff n) :=
  {a | ∃ w, Value i s a w ∧ (equation a).eval w = 0}

theorem thin (hn : 5 ≤ n) (i : ℕ) (s : Rules n) : IsThin (bad i s) := by
  obtain ⟨T, ht, P, ct, cov⟩ := charts s (i+1)
  let zero (p : Chart s (i+1)) : Patch n :=
    ⟨p.B.center, p.B.radius, p.B.pos, errorFn (p.u i),
      (analytic_iff isOpen_ball).mpr (analytic_error (p.hol i (Nat.lt_succ_self _))), nonzero hn p⟩
  have small : IsThin {z | ∃ p ∈ P, z ∈ (zero p).zeros} := by
    refine ⟨zero '' P, ct.image _, ?_⟩
    rintro z ⟨p, hp, hz⟩
    exact ⟨zero p, mem_image_of_mem _ hp, hz⟩
  apply (thin_union ht small).mono
  rintro a ⟨w, ⟨x, run, rfl⟩, eq⟩
  by_cases ha : a ∈ T
  · exact .inl ha
  obtain ⟨p, hp, hz, val⟩ := cov a ha x run
  refine .inr ⟨p, hp, hz, ?_⟩
  change (equation a).eval (p.u i a) = 0
  rwa [val i (Nat.lt_succ_self i)]

/-- The nonempty formula ends at index i. There is no assumption of uniform
branch choices on a neighbourhood, even on the real slice. -/
theorem certificate (n : ℕ) (hn : 5 ≤ n) (i : ℕ) (s : Rules n) :
    IsThin (bad i s) ∧ interior (bad i s) = ∅ ∧ interior (realMap ⁻¹' bad i s) = ∅ := by
  have h := thin hn i s
  exact ⟨h, h.interiors.1, h.interiors.2.1⟩

end Arche.Lessons.Astra.FldFormulas1.Quintic
