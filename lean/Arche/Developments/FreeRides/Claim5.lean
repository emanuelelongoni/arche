import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.operators.quotient.free-rides`, stated in the footnote on
rings of the section "An old friend", and for the sentence of the text that carries the footnote:
the quotient is the ring of the real numbers.
-/

open Filter Topology

/-- A sequence of fractions is a Cauchy sequence if and only if it converges to a real number. -/
theorem cauchySeq_iff (x : ℕ → ℚ) :
    CauchySeq x ↔ ∃ a : ℝ, Tendsto (fun n => (x n : ℝ)) atTop (𝓝 a) := by
  constructor
  · intro h
    exact cauchySeq_tendsto_of_complete (Rat.uniformContinuous_coe_real.comp_cauchySeq h)
  · rintro ⟨a, ha⟩
    have h := Metric.cauchySeq_iff.1 ha.cauchySeq
    simp only [Rat.dist_cast] at h
    exact Metric.cauchySeq_iff.2 h

theorem tendsto_cast {x : ℕ → ℚ} {a : ℚ} :
    Tendsto (fun n => (x n : ℝ)) atTop (𝓝 (a : ℝ)) ↔ Tendsto x atTop (𝓝 a) :=
  Rat.isEmbedding_coe_real.tendsto_nhds_iff.symm

/-- The Cauchy sequences of fractions, with the termwise operations of the ring of all sequences. -/
def C : Subring (ℕ → ℚ) where
  carrier := {x | CauchySeq x}
  zero_mem' := cauchySeq_const 0
  one_mem' := cauchySeq_const 1
  add_mem' {x y} hx hy := by
    obtain ⟨a, ha⟩ := (cauchySeq_iff x).1 hx
    obtain ⟨b, hb⟩ := (cauchySeq_iff y).1 hy
    exact (cauchySeq_iff _).2 ⟨a + b, by simpa using ha.add hb⟩
  neg_mem' {x} hx := by
    obtain ⟨a, ha⟩ := (cauchySeq_iff x).1 hx
    exact (cauchySeq_iff _).2 ⟨-a, by simpa using ha.neg⟩
  mul_mem' {x y} hx hy := by
    obtain ⟨a, ha⟩ := (cauchySeq_iff x).1 hx
    obtain ⟨b, hb⟩ := (cauchySeq_iff y).1 hy
    exact (cauchySeq_iff _).2 ⟨a * b, by simpa using ha.mul hb⟩

/-- A Cauchy sequence times a sequence that converges to 0 converges to 0. -/
theorem mul_null {x y : ℕ → ℚ} (hx : CauchySeq x) (hy : Tendsto y atTop (𝓝 0)) :
    Tendsto (x * y) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := (cauchySeq_iff x).1 hx
  have := ha.mul (tendsto_cast.2 hy)
  refine tendsto_cast.1 ?_
  simpa using this

/-- The sequences that converge to 0, as an ideal of `C`. -/
def I : Ideal C where
  carrier := {x | Tendsto x.1 atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {x y} hx hy := by
    change Tendsto (fun n => x.1 n + y.1 n) atTop (𝓝 0)
    simpa using Tendsto.add hx hy
  smul_mem' x _ hy := mul_null x.2 hy

/-- The limit in the real numbers. -/
noncomputable def lim : C →+* ℝ where
  toFun x := ((cauchySeq_iff x.1).1 x.2).choose
  map_zero' := tendsto_nhds_unique ((cauchySeq_iff _).1 (0 : C).2).choose_spec (by simp)
  map_one' := tendsto_nhds_unique ((cauchySeq_iff _).1 (1 : C).2).choose_spec (by simp)
  map_add' x y := tendsto_nhds_unique ((cauchySeq_iff _).1 (x + y).2).choose_spec (by
    simpa using ((cauchySeq_iff _).1 x.2).choose_spec.add ((cauchySeq_iff _).1 y.2).choose_spec)
  map_mul' x y := tendsto_nhds_unique ((cauchySeq_iff _).1 (x * y).2).choose_spec (by
    simpa using ((cauchySeq_iff _).1 x.2).choose_spec.mul ((cauchySeq_iff _).1 y.2).choose_spec)

theorem lim_spec (x : C) : Tendsto (fun n => (x.1 n : ℝ)) atTop (𝓝 (lim x)) :=
  ((cauchySeq_iff x.1).1 x.2).choose_spec

theorem lim_surjective : Function.Surjective lim := fun a => by
  obtain ⟨y, hy, ha⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) a)
  choose x hx using hy
  have h : Tendsto (fun n => (x n : ℝ)) atTop (𝓝 a) := ha.congr fun n => (hx n).symm
  exact ⟨⟨x, (cauchySeq_iff x).2 ⟨a, h⟩⟩, tendsto_nhds_unique (lim_spec _) h⟩

theorem ker_lim : RingHom.ker lim = I := by
  ext x
  rw [RingHom.mem_ker]
  constructor
  · intro h
    have := lim_spec x
    rw [h] at this
    exact tendsto_cast.1 (by simpa using this)
  · intro (h : Tendsto x.1 atTop (𝓝 0))
    exact tendsto_nhds_unique (lim_spec x) (by simpa using tendsto_cast.2 h)

/-- The claim `m5`. A `Subring` of the commutative ring of all sequences is closed under the
termwise sums, products and negatives, and contains the constant sequences 0 and 1. -/
theorem certificate :
    -- the Cauchy sequences of fractions form a commutative ring with the termwise operations
    (∃ C : Subring (ℕ → ℚ), (∀ x, x ∈ C ↔ CauchySeq x) ∧
      (∀ (x y : C) (n : ℕ), (x + y).1 n = x.1 n + y.1 n ∧ (x * y).1 n = x.1 n * y.1 n) ∧
      (∀ x y : C, x * y = y * x) ∧
      -- those that converge to 0 form an ideal in it
      ∃ I : Ideal C, (∀ x : C, x ∈ I ↔ Tendsto x.1 atTop (𝓝 0)) ∧
        -- and the quotient is the ring of the real numbers, by the limit
        ∃ e : C ⧸ I ≃+* ℝ, ∀ x : C,
          Tendsto (fun n => (x.1 n : ℝ)) atTop (𝓝 (e (Ideal.Quotient.mk I x)))) ∧
    -- the reason in the footnote
    (∀ x y : ℕ → ℚ, CauchySeq x → Tendsto y atTop (𝓝 0) →
      Tendsto (fun n => x n * y n) atTop (𝓝 0)) :=
  ⟨⟨C, fun _ => Iff.rfl, fun _ _ _ => ⟨rfl, rfl⟩, mul_comm, I, fun _ => Iff.rfl,
    (Ideal.quotEquivOfEq ker_lim.symm).trans (RingHom.quotientKerEquivOfSurjective lim_surjective),
    lim_spec⟩, fun _ _ => mul_null⟩

end Arche.Developments.FreeRides.Claim5
