import Mathlib

/-!
# The field of classes of Cauchy sequences for the size at `p`

Supports the reading `dev.nt.places.approximation.who-pays`.

The size at `p` of a fraction is Mathlib's `padicNorm p : ℚ → ℚ`. `PadicSeq p` is the type of
sequences of fractions that are Cauchy for it, with termwise operations, and `ℚ_[p]` is by
definition its quotient by "the difference tends to `0`". The certificate states each of these
facts, so that the construction can be read off without opening Mathlib.
-/

open Filter Topology

namespace Arche.Lessons.Next.WhoPays.Field

variable {p : ℕ} [Fact p.Prime]

/-- `s` is a Cauchy sequence of fractions for the size at `p`. -/
def IsCauchyAt (p : ℕ) (s : ℕ → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, padicNorm p (s m - s n) < ε

/-- The sequence `s` of fractions tends to `0` for the size at `p`. -/
def IsNullAt (p : ℕ) (s : ℕ → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, padicNorm p (s n) < ε

/-- The class of a Cauchy sequence of fractions: the quotient map onto `ℚ_[p]`. -/
noncomputable def cls (f : PadicSeq p) : ℚ_[p] := Padic.mk f

/-- The terms of a Cauchy sequence of fractions tend to its class. -/
theorem tendsto_cls_sub (f : PadicSeq p) :
    Tendsto (fun n => ‖cls f - ((f n : ℚ) : ℚ_[p])‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  obtain ⟨N, hN⟩ := padicNormE.defn f (ε := q) (by exact_mod_cast hq0)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine lt_trans ?_ hqε
  have h := hN n hn
  rw [← Padic.padicNormE.is_norm]
  exact_mod_cast h

/-- The sizes of the terms tend to the size of the class. -/
theorem tendsto_size (f : PadicSeq p) :
    Tendsto (fun n => (padicNorm p (f n) : ℝ)) atTop (𝓝 ‖cls f‖) := by
  have h : Tendsto (fun n => ((f n : ℚ) : ℚ_[p])) atTop (𝓝 (cls f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using tendsto_cls_sub f
  simpa only [Padic.eq_padicNorm] using h.norm

/-- **The numbers at `p`** (reading `dev.nt.places.approximation.who-pays`). Let `p` be a prime.

The elements of `PadicSeq p` are exactly the sequences of fractions that are Cauchy for the size
at `p`, and they are added and multiplied term by term. The map `cls` onto `ℚ_[p]` identifies two
of them exactly when their difference tends to `0`.

(a) The classes form a field for the operations induced term by term; the fraction `q` is the
class of the constant sequence `q`.
(b) The sizes of the terms of `f` converge to a real number `‖cls f‖` that depends only on the
class. It is an absolute value, satisfies the strong triangle inequality, and gives a fraction
its old size.
(c) The terms of `f` tend to the class of `f`.
(d) Every Cauchy sequence of classes converges to a class. -/
theorem certificate (p : ℕ) [Fact p.Prime] :
    -- the elements: all Cauchy sequences of fractions, with termwise operations
    (∀ s : ℕ → ℚ, IsCauchyAt p s ↔ ∃ f : PadicSeq p, ∀ n, f n = s n) ∧
    (∀ (f g : PadicSeq p) (n : ℕ),
      (f + g) n = f n + g n ∧ (f * g) n = f n * g n) ∧
    -- the classes: two sequences in one class iff their difference tends to 0
    Function.Surjective (cls : PadicSeq p → ℚ_[p]) ∧
    (∀ f g : PadicSeq p, cls f = cls g ↔ IsNullAt p (fun n => f n - g n)) ∧
    -- (a) the operations on classes are the termwise ones, and give a field
    (∀ f g : PadicSeq p, cls f + cls g = cls (f + g) ∧ cls f * cls g = cls (f * g)) ∧
    (∀ (f : PadicSeq p) (q : ℚ), (∀ n, f n = q) → cls f = (q : ℚ_[p])) ∧
    IsField ℚ_[p] ∧
    -- (b) the size of a class
    (∀ f : PadicSeq p, Tendsto (fun n => (padicNorm p (f n) : ℝ)) atTop (𝓝 ‖cls f‖)) ∧
    (∀ x : ℚ_[p], 0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0)) ∧
    (∀ x y : ℚ_[p], ‖x * y‖ = ‖x‖ * ‖y‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ ∧ ‖x + y‖ ≤ max ‖x‖ ‖y‖) ∧
    (∀ q : ℚ, ‖(q : ℚ_[p])‖ = (padicNorm p q : ℝ)) ∧
    -- (c) the terms tend to the class
    (∀ f : PadicSeq p, Tendsto (fun n => ‖cls f - ((f n : ℚ) : ℚ_[p])‖) atTop (𝓝 0)) ∧
    -- (d) completeness
    (∀ u : ℕ → ℚ_[p],
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε) →
      ∃ y : ℚ_[p], Tendsto (fun n => ‖u n - y‖) atTop (𝓝 0)) := by
  refine ⟨fun s => ⟨fun h => ?_, ?_⟩, fun f g n => ⟨rfl, rfl⟩, Quotient.mk_surjective,
    fun f g => Padic.mk_eq p, fun f g => ⟨rfl, rfl⟩, ?_, Field.toIsField _, tendsto_size,
    fun x => ⟨norm_nonneg x, norm_eq_zero⟩,
    fun x y => ⟨norm_mul x y, norm_add_le x y, Padic.nonarchimedean x y⟩,
    Padic.eq_padicNorm, tendsto_cls_sub, fun u hu => ?_⟩
  · refine ⟨⟨s, fun ε hε => ?_⟩, fun n => rfl⟩
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun j hj => hN j hj N le_rfl⟩
  · rintro ⟨f, hf⟩ ε hε
    obtain ⟨N, hN⟩ := CauSeq.cauchy₂ f hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← hf m, ← hf n]
    exact hN m hm n hn
  · intro f q hf
    have : f = CauSeq.const (padicNorm p) q := CauSeq.ext hf
    subst this
    rfl
  · have hc : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; exact hN m hm n hn⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨y, tendsto_iff_norm_sub_tendsto_zero.mp hy⟩

end Arche.Lessons.Next.WhoPays.Field
