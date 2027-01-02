import Mathlib

namespace Arche.Lessons.CertFour.LinBasics.LinesFixed

open Module

/-- A linear map that sends every vector into its own line is multiplication by one scalar. -/
theorem scalar_of_lines {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (g : (Fin n → F) →ₗ[F] (Fin n → F)) (h : ∀ v ≠ 0, ∃ c : F, g v = c • v) :
    ∃ c : F, ∀ v, g v = c • v := by
  choose! l hl using h
  -- the eigenvalues of two non-zero vectors agree
  have same : ∀ u v : Fin n → F, u ≠ 0 → v ≠ 0 → l u = l v := by
    intro u v hu hv
    by_cases ind : LinearIndependent F ![u, v]
    · -- independent vectors: compare with the sum
      have pair := LinearIndependent.pair_iff.mp ind
      have sum : u + v ≠ 0 := by
        intro s
        exact one_ne_zero (pair 1 1 (by rw [one_smul, one_smul, s])).1
      have eq : l (u + v) • (u + v) = l u • u + l v • v := by
        rw [← hl _ sum, map_add, hl u hu, hl v hv]
      have rel : (l (u + v) - l u) • u + (l (u + v) - l v) • v = 0 := by
        rw [sub_smul, sub_smul, sub_add_sub_comm, ← smul_add, eq, sub_self]
      obtain ⟨a, b⟩ := pair _ _ rel
      exact (sub_eq_zero.mp a).symm.trans (sub_eq_zero.mp b)
    · -- dependent vectors: `v = c u`
      obtain ⟨c, rfl⟩ : ∃ c : F, c • u = v := by
        by_contra! none
        exact ind ((LinearIndependent.pair_iff' hu).mpr none)
      have : l (c • u) • c • u = l u • c • u := by
        rw [← hl _ hv, map_smul, hl u hu, smul_comm]
      exact (smul_left_injective F hv this).symm
  -- the common value, read on the standard basis
  let e : Fin n → Fin n → F := fun k => Pi.single k 1
  have he : ∀ k, e k ≠ 0 := fun k z => by
    have := congrFun z k
    simp [e] at this
  let k₀ : Fin n := ⟨0, hn⟩
  refine ⟨l (e k₀), fun v => ?_⟩
  have : g = l (e k₀) • LinearMap.id := by
    refine (Pi.basisFun F (Fin n)).ext fun k => ?_
    rw [Pi.basisFun_apply]
    exact (hl _ (he k)).trans (by rw [same _ _ (he k) (he k₀)]; rfl)
  rw [this]
  rfl

/-- grp.linear.line-fixing-matrices-are-scalars.proof-compare-eigenvalues-on-a-sum.

For `n ≥ 1`, an invertible linear map `g` of `F^n` maps each one-dimensional subspace onto itself
exactly when it is multiplication by some `a ∈ F^*`. -/
theorem lines {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (g : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (∀ L : Submodule F (Fin n → F), finrank F L = 1 → L.map g.toLinearMap = L) ↔
      ∃ a : Fˣ, ∀ v, g v = a.val • v := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := scalar_of_lines hn g.toLinearMap (by
      intro v hv
      have mem : g v ∈ (F ∙ v).map g.toLinearMap := ⟨v, Submodule.mem_span_singleton_self v, rfl⟩
      rw [h _ (finrank_span_singleton hv)] at mem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
      exact ⟨c, hc.symm⟩)
    -- the scalar is not 0, because `g` is injective
    have ne : c ≠ 0 := by
      rintro rfl
      let v : Fin n → F := fun _ => 1
      have : v = 0 := g.map_eq_zero_iff.mp ((hc v).trans (zero_smul F v))
      exact one_ne_zero (congrFun this ⟨0, hn⟩)
    exact ⟨Units.mk0 c ne, hc⟩
  · rintro ⟨a, ha⟩ L _
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (ha w).symm ▸ L.smul_mem _ hw
    · intro hv
      refine ⟨a⁻¹.val • v, L.smul_mem _ hv, (ha _).trans ?_⟩
      rw [smul_smul, Units.mul_inv, one_smul]

end Arche.Lessons.CertFour.LinBasics.LinesFixed
