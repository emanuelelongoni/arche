import Mathlib

namespace Arche.Lessons.CommutativeRings.WeakNullstellensatz

open MvPolynomial
variable {K σ : Type*} [Field K]

noncomputable def point (a : σ → K) :=
  Ideal.span (Set.range fun i => X i - C (a i) : Set (MvPolynomial σ K))

lemma kernel (a : σ → K) : point a = RingHom.ker (aeval a).toRingHom := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [RingHom.mem_ker]
  · let q := Ideal.Quotient.mkₐ K (point a)
    have h : q = (Algebra.ofId K _).comp (aeval a) := by
      ext i
      change Ideal.Quotient.mk (point a) (X i) = _
      rw [AlgHom.comp_apply, aeval_X]
      apply sub_eq_zero.mp
      change Ideal.Quotient.mk (point a) (X i) - Ideal.Quotient.mk (point a) (C (a i)) = 0
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_range_self i)
    intro p hp
    change aeval a p = 0 at hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [h, AlgHom.comp_apply, hp, map_zero]

lemma maximal (a : σ → K) : (point a).IsMaximal := by
  rw [kernel]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, by simp⟩)

variable [Finite σ] [IsAlgClosed K]

lemma classify (I : Ideal (MvPolynomial σ K)) :
    I.IsMaximal ↔ ∃ a : σ → K, I = point a := by
  constructor
  · intro h
    let Q := MvPolynomial σ K ⧸ I
    let : Field Q := Ideal.Quotient.field I
    have : Module.Finite K Q := finite_of_finite_type_of_isJacobsonRing K Q
    let φ : Q →ₐ[K] K := IsAlgClosed.lift
    let q := Ideal.Quotient.mkₐ K I
    let a := fun i => φ (q (X i))
    refine ⟨a, ((maximal a).eq_of_le h.ne_top (Ideal.span_le.mpr ?_)).symm⟩
    rintro _ ⟨i,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    apply φ.injective
    simp [a]
    exact sub_eq_zero.mpr (φ.commutes _).symm
  · rintro ⟨a,rfl⟩
    exact maximal a

/-- ring.comm.weak-nullstellensatz.proof, both parts. -/
theorem weak :
    (∀ I : Ideal (MvPolynomial σ K), I.IsMaximal ↔ ∃ a : σ → K, I = point a) ∧
    ∀ (m : ℕ) (f : Fin m → MvPolynomial σ K),
      (¬ ∃ a : σ → K, ∀ i, aeval a (f i) = 0) →
      ∃ g : Fin m → MvPolynomial σ K, ∑ i, f i * g i = 1 := by
  refine ⟨classify, ?_⟩
  intro m f h
  have ht : Ideal.span (Set.range f) = ⊤ := by
    by_contra hn
    obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨a,rfl⟩ := (classify I).mp hi
    rw [kernel] at hle
    exact h ⟨a, fun i => hle (Ideal.subset_span (Set.mem_range_self i))⟩
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (show (1 : MvPolynomial σ K) ∈ Ideal.span (Set.range f) by rw [ht]; trivial)
  exact ⟨g, by simpa [smul_eq_mul, mul_comm] using hg⟩

end Arche.Lessons.CommutativeRings.WeakNullstellensatz
