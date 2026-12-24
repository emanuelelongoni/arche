import Arche.Lessons.HopfAlgebras.Integral
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Maschke's theorem for Hopf algebras: every submodule has a complement exactly if there is a left
integral with counit `1`. -/

namespace Arche.Lessons.HopfAlgebras.Semisimple

open TensorProduct Coalgebra HopfAlgebra
open Arche.Lessons.HopfAlgebras.Integral

universe u v w

noncomputable section

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

/-- Step 1: `∑ ht₁ ⊗ S(t₂) = ∑ t₁ ⊗ S(t₂)h` for a left integral `t`. -/
lemma move {t : H} (ht : t ∈ leftIntegrals k H) (h : H) :
    ∑ m ∈ (ℛ k t).index, (h * (ℛ k t).left m) ⊗ₜ[k] antipode k ((ℛ k t).right m) =
      ∑ m ∈ (ℛ k t).index, (ℛ k t).left m ⊗ₜ[k] (antipode k ((ℛ k t).right m) * h) := by
  -- `a ⊗ (b ⊗ c) ↦ ∑ a t₁ ⊗ S(t₂) S(b) c`
  let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H := ∑ m ∈ (ℛ k t).index,
    TensorProduct.map (LinearMap.mulRight k ((ℛ k t).left m))
      (LinearMap.mulLeft k (antipode k ((ℛ k t).right m)) ∘ₗ LinearMap.mul' k H ∘ₗ
        (antipode k).rTensor H)
  -- `x ⊗ y ↦ x ⊗ S(y) c`
  let F : H → H ⊗[k] H →ₗ[k] H ⊗[k] H := fun c ↦
    (LinearMap.mulRight k c ∘ₗ antipode k).lTensor H
  have h1 : ∀ (s : H ⊗[k] H) (c : H),
      G (TensorProduct.assoc k H H H (s ⊗ₜ c)) = F c (s * comul t) := by
    intro s c
    induction s with
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
    | tmul a b =>
      conv_rhs => rw [← (ℛ k t).eq]
      simp [G, F, Finset.mul_sum, antipode_mul_antidistrib, mul_assoc]
  calc _ = ∑ i ∈ (ℛ k h).index, G ((ℛ k h).left i ⊗ₜ comul ((ℛ k h).right i)) := by
        have h2 : ∀ a b : H, G (a ⊗ₜ comul b) = ∑ m ∈ (ℛ k t).index,
            ((counit (R := k) b • a) * (ℛ k t).left m) ⊗ₜ[k] antipode k ((ℛ k t).right m) := by
          intro a b
          simp [G, Algebra.algebraMap_eq_smul_one, smul_tmul']
        simp only [h2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← TensorProduct.sum_tmul, ← Finset.sum_mul, Shared.sum_smul_counit]
    _ = ∑ i ∈ (ℛ k h).index, G (TensorProduct.assoc k H H H
          (comul ((ℛ k h).left i) ⊗ₜ (ℛ k h).right i)) := HopfModule.regroup G (ℛ k h)
    _ = ∑ i ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).left i) • F ((ℛ k h).right i) (comul t) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h1, ← Bialgebra.comul_mul, ht, map_smul, map_smul]
    _ = ∑ m ∈ (ℛ k t).index, (ℛ k t).left m ⊗ₜ[k] (antipode k ((ℛ k t).right m) *
          ∑ i ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).left i) • (ℛ k h).right i) := by
        have h3 : ∀ c, F c (comul t) = ∑ m ∈ (ℛ k t).index,
            (ℛ k t).left m ⊗ₜ[k] (antipode k ((ℛ k t).right m) * c) := by
          intro c
          conv_lhs => rw [← (ℛ k t).eq]
          simp [F]
        simp only [h3, Finset.smul_sum, Finset.mul_sum, TensorProduct.tmul_sum]
        rw [Finset.sum_comm]
        simp
    _ = _ := by simp only [sum_counit_smul]

/-- Step 2: the average of a linear projection is a homomorphism of modules. -/
lemma complement {t : H} (ht : t ∈ leftIntegrals k H) (h1 : counit (R := k) t = 1)
    {M : Type*} [AddCommGroup M] [Module H M] (N : Submodule H M) :
    ∃ N' : Submodule H M, IsCompl N N' := by
  let _ : Module k M := Module.compHom M (algebraMap k H)
  have : IsScalarTower k H M := ⟨fun c h m ↦ by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (N.subtype.restrictScalars k)
    (LinearMap.ker_eq_bot.2 N.subtype_injective)
  have hpn : ∀ n : N, p n = n := fun n ↦ LinearMap.congr_fun hp n
  -- `a ⊗ b ↦ a p(bm)`
  let Θ : M → H ⊗[k] H →ₗ[k] N := fun m ↦ TensorProduct.lift
    (LinearMap.mk₂ k (fun a b ↦ a • p (b • m)) (fun a a' b ↦ add_smul _ _ _)
      (fun c a b ↦ smul_assoc _ _ _) (fun a b b' ↦ by rw [add_smul, map_add, smul_add])
      (fun c a b ↦ by rw [smul_assoc, map_smul, smul_comm]))
  have hΘ : ∀ m a b, Θ m (a ⊗ₜ b) = a • p (b • m) := fun _ _ _ ↦ rfl
  let r := ℛ k t
  let q : M →ₗ[H] N :=
    { toFun := fun m ↦ ∑ i ∈ r.index, r.left i • p (antipode k (r.right i) • m)
      map_add' := fun x y ↦ by simp only [smul_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun h m ↦ by
        have := congrArg (Θ m) (move ht h)
        simp only [map_sum, hΘ, mul_smul] at this
        rw [RingHom.id_apply, Finset.smul_sum]
        exact this.symm }
  have hq : ∀ n : N, q n = n := by
    intro n
    change ∑ i ∈ r.index, r.left i • p (antipode k (r.right i) • (n : M)) = n
    have : ∀ h : H, p (h • (n : M)) = h • n := fun h ↦ hpn (h • n)
    simp only [this, smul_smul]
    rw [← Finset.sum_smul, sum_mul_antipode_eq_smul, h1, one_smul, one_smul]
  exact ⟨LinearMap.ker q, LinearMap.isCompl_of_proj hq⟩

/-- Step 3: a complement of the kernel of `ε` contains a left integral with counit `1`. -/
lemma integral_of_complement
    (h : ∀ N : Submodule H (ULift.{w} H), ∃ N' : Submodule H (ULift.{w} H), IsCompl N N') :
    ∃ t ∈ leftIntegrals k H, counit (R := k) t = 1 := by
  let N : Submodule H (ULift.{w} H) :=
    { carrier := {x | counit (R := k) x.down = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change counit (R := k) (a.down + b.down) = 0
        rw [map_add, show counit (R := k) a.down = 0 from ha,
          show counit (R := k) b.down = 0 from hb, add_zero]
      smul_mem' := fun c x hx ↦ by
        change counit (R := k) (c * x.down) = 0
        rw [Bialgebra.counit_mul, show counit (R := k) x.down = 0 from hx, mul_zero] }
  obtain ⟨N', hN⟩ := h N
  obtain ⟨n, hn, t, ht, hnt⟩ := Submodule.mem_sup.1
    (hN.sup_eq_top ▸ Submodule.mem_top : (ULift.up (1 : H)) ∈ N ⊔ N')
  have h1 : counit (R := k) t.down = 1 := by
    have := congrArg (fun x : ULift.{w} H ↦ counit (R := k) x.down) hnt
    simpa [show counit (R := k) n.down = 0 from hn] using this
  refine ⟨t.down, fun a ↦ ?_, h1⟩
  have m1 : a • t - (algebraMap k H (counit a)) • t ∈ N' :=
    N'.sub_mem (N'.smul_mem _ ht) (N'.smul_mem _ ht)
  have m2 : a • t - (algebraMap k H (counit a)) • t ∈ N := by
    change counit (R := k) (a * t.down - algebraMap k H (counit a) * t.down) = 0
    rw [map_sub, Bialgebra.counit_mul, Bialgebra.counit_mul, Bialgebra.counit_algebraMap, sub_self]
  have := Submodule.disjoint_def.1 hN.disjoint _ m2 m1
  have := congrArg ULift.down (sub_eq_zero.1 this)
  rw [Algebra.smul_def]
  exact this

/-- `ring.hopf.maschke.proof`. For every Hopf algebra over a field, each submodule of each left
module has a complement if and only if there is a left integral `t` with `ε(t) = 1`. In finite
dimension there is a left integral `t ≠ 0`, unique up to a factor, and the condition is `ε(t) ≠ 0`. -/
theorem maschke (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] :
    ((∀ (M : Type (max v w)) [AddCommGroup M] [Module H M] (N : Submodule H M),
        ∃ N' : Submodule H M, IsCompl N N') ↔
      ∃ t ∈ leftIntegrals k H, counit (R := k) t = 1) ∧
    (FiniteDimensional k H →
      (∃ t ∈ leftIntegrals k H, t ≠ 0) ∧
      ∀ t ∈ leftIntegrals k H, t ≠ 0 →
        (∀ t' ∈ leftIntegrals k H, ∃ c : k, t' = c • t) ∧
        ((∀ (M : Type (max v w)) [AddCommGroup M] [Module H M] (N : Submodule H M),
            ∃ N' : Submodule H M, IsCompl N N') ↔ counit (R := k) t ≠ 0)) := by
  have main : (∀ (M : Type (max v w)) [AddCommGroup M] [Module H M] (N : Submodule H M),
      ∃ N' : Submodule H M, IsCompl N N') ↔ ∃ t ∈ leftIntegrals k H, counit (R := k) t = 1 :=
    ⟨fun h ↦ integral_of_complement.{u, v, w} (h (ULift.{w} H)),
      fun ⟨t, ht, h1⟩ M _ _ N ↦ complement ht h1 N⟩
  refine ⟨main, fun _ ↦ ?_⟩
  have hd := (larson_sweedler.{u, v, 0} k H).1.1
  refine ⟨?_, fun t ht h0 ↦ ?_⟩
  · obtain ⟨⟨t, ht⟩, h0, -⟩ := finrank_eq_one_iff'.1 hd
    exact ⟨t, ht, fun h ↦ h0 (Subtype.ext h)⟩
  have hu : ∀ t' ∈ leftIntegrals k H, ∃ c : k, t' = c • t := by
    intro t' ht'
    rw [eq_span hd ht h0] at ht'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ht'
    exact ⟨c, hc.symm⟩
  refine ⟨hu, main.trans ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨t', ht', h1⟩ h
    obtain ⟨c, rfl⟩ := hu t' ht'
    rw [map_smul, h, smul_zero] at h1
    exact zero_ne_one h1
  · exact ⟨(counit (R := k) t)⁻¹ • t, Submodule.smul_mem _ _ ht, by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h]⟩

end
end Arche.Lessons.HopfAlgebras.Semisimple
