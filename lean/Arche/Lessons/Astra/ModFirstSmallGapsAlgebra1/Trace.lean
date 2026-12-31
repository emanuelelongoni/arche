import Mathlib.LinearAlgebra.Dimension.Free
import Arche.Lessons.First.W6Modules.NoRank

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra1.Trace

open Module
open scoped Cardinal

universe u v w

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {A : Type w} [AddCommGroup A]

private theorem fixes_range (P : End K V) (hp : P * P = P) (y : LinearMap.range P) :
    P.rangeRestrict y = y := by
  apply Subtype.ext
  change P (y : V) = (y : V)
  obtain ⟨x, hx⟩ := y.property
  rw [← hx]
  exact LinearMap.congr_fun hp x

theorem equal_on_isomorphic_images (τ : End K V →+ A)
    (cyclic : ∀ f g : End K V, τ (f * g) = τ (g * f))
    {P Q : End K V} (hp : P * P = P) (hq : Q * Q = Q)
    (e : LinearMap.range P ≃ₗ[K] LinearMap.range Q) : τ P = τ Q := by
  let f : End K V := (LinearMap.range Q).subtype ∘ₗ e.toLinearMap ∘ₗ P.rangeRestrict
  let g : End K V := (LinearMap.range P).subtype ∘ₗ e.symm.toLinearMap ∘ₗ Q.rangeRestrict
  have gf : g * f = P := by
    ext x
    change (↑(e.symm (Q.rangeRestrict (e (P.rangeRestrict x)))) : V) = P x
    rw [fixes_range Q hq, e.symm_apply_apply]
    rfl
  have fg : f * g = Q := by
    ext x
    change (↑(e (P.rangeRestrict (e.symm (Q.rangeRestrict x)))) : V) = Q x
    rw [fixes_range P hp, e.apply_symm_apply]
    rfl
  simpa only [gf, fg] using cyclic g f

private theorem identity_zero (b : Basis ℕ K V) (τ : End K V →+ A)
    (cyclic : ∀ f g : End K V, τ (f * g) = τ (g * f)) : τ 1 = 0 := by
  obtain ⟨s, t, p, q, -, ⟨ps, qt, -, -, sum⟩, -⟩ :=
    Arche.Lessons.First.W6Modules.NoRank.noRank b
  have doubled : τ 1 = τ 1 + τ 1 := calc
    τ 1 = τ (s * p + t * q) := congrArg τ sum.symm
    _ = τ 1 + τ 1 := by rw [map_add, cyclic s p, cyclic t q, ps, qt]
  exact (add_left_cancel ((add_zero (τ 1)).trans doubled)).symm

private theorem infinite_projection_zero (b : Basis ℕ K V) (τ : End K V →+ A)
    (cyclic : ∀ f g : End K V, τ (f * g) = τ (g * f)) {P : End K V}
    (hp : P * P = P) (infinite_rank : ℵ₀ ≤ Module.rank K (LinearMap.range P)) :
    τ P = 0 := by
  have whole_rank : Module.rank K V = ℵ₀ := by simpa using b.mk_eq_rank.symm
  have image_rank : Module.rank K (LinearMap.range P) = Module.rank K V :=
    le_antisymm (Submodule.rank_le _) (whole_rank.symm ▸ infinite_rank)
  have one_rank : Module.rank K (LinearMap.range (1 : End K V)) = Module.rank K V :=
    rank_range_of_injective (1 : End K V) Function.injective_id
  let e : LinearMap.range P ≃ₗ[K] LinearMap.range (1 : End K V) :=
    LinearEquiv.ofRankEq _ _ (image_rank.trans one_rank.symm)
  exact (equal_on_isomorphic_images τ cyclic hp (by simp) e).trans (identity_zero b τ cyclic)

private theorem first_projection_zero (b : Basis ℕ K V) (τ : End K V →+ A)
    (cyclic : ∀ f g : End K V, τ (f * g) = τ (g * f)) {P : End K V}
    (hzero : P (b 0) = b 0) (htail : ∀ n : ℕ, 0 < n → P (b n) = 0) : τ P = 0 := by
  have hp : P * P = P := by
    apply b.ext
    intro n
    cases n with
    | zero => simp [hzero]
    | succ n => simp [htail _ (Nat.succ_pos n)]
  let Q : End K V := 1 - P
  have hq : Q * Q = Q := by
    dsimp [Q]
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hp]; abel
  let tail (n : ℕ) : LinearMap.range Q :=
    ⟨b (n + 1), b (n + 1), by
      change ((1 : End K V) - P) (b (n + 1)) = b (n + 1)
      simp [htail _ (Nat.succ_pos n)]⟩
  have tail_ind : LinearIndependent K tail := LinearIndependent.of_comp
    (LinearMap.range Q).subtype (b.linearIndependent.comp _ Nat.succ_injective)
  have qzero := infinite_projection_zero b τ cyclic hq tail_ind.aleph0_le_rank
  have sum : P + Q = 1 := by dsimp [Q]; abel
  have hsum : τ P + τ Q = τ 1 := by rw [← map_add, sum]
  simpa [qzero, identity_zero b τ cyclic] using hsum

theorem solution (b : Basis ℕ K V) (τ : End K V →+ A)
    (cyclic : ∀ f g : End K V, τ (f * g) = τ (g * f)) :
    τ 1 = 0 ∧
    (∀ P : End K V, P * P = P → ℵ₀ ≤ Module.rank K (LinearMap.range P) → τ P = 0) ∧
    (∀ P : End K V, P (b 0) = b 0 → (∀ n : ℕ, 0 < n → P (b n) = 0) → τ P = 0) :=
  ⟨identity_zero b τ cyclic, fun _ => infinite_projection_zero b τ cyclic,
    fun _ => first_projection_zero b τ cyclic⟩

theorem no_diagonal_extension (b : Basis ℕ K V) (P : End K V)
    (hzero : P (b 0) = b 0) (htail : ∀ n : ℕ, 0 < n → P (b n) = 0) :
    ¬ ∃ τ : End K V →+ K, (∀ f g : End K V, τ (f * g) = τ (g * f)) ∧ τ P = 1 := by
  rintro ⟨τ, cyclic, h⟩
  exact one_ne_zero (h.symm.trans (first_projection_zero b τ cyclic hzero htail))

end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra1.Trace
