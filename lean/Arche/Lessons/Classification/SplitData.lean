import Mathlib

namespace Arche.Lessons.Classification.SplitData

variable {G G' : Type*} [Group G] [Group G']

-- s1. The same uniqueness argument supplies coordinates on each side.
private theorem coordinates (N H : Subgroup G) (disj : N ⊓ H = ⊥)
    (cover : ∀ g : G, ∃ n : N, ∃ h : H, (n : G) * h = g) :
    Function.Bijective (fun p : N × H => (p.1 : G) * p.2) := by
  constructor
  · rintro ⟨n,h⟩ ⟨m,k⟩ (e : (n : G) * h = (m : G) * k)
    have d : (m : G)⁻¹ * n = (k : G) * (h : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    have b : (m : G)⁻¹ * n ∈ N ⊓ H :=
      ⟨N.mul_mem (N.inv_mem m.property) n.property,
        d.symm ▸ H.mul_mem k.property (H.inv_mem h.property)⟩
    rw [disj, Subgroup.mem_bot, inv_mul_eq_one] at b
    rw [b] at e
    exact Prod.ext (Subtype.ext b.symm) (Subtype.ext (mul_left_cancel e))
  · intro g
    obtain ⟨n,h,e⟩ := cover g
    exact ⟨(n,h), e⟩

-- grp.classification.split-data-determine-group.proof-forced-multiplication
theorem forcedMultiplication (N H : Subgroup G) (N' H' : Subgroup G')
    [N.Normal] [N'.Normal] (disj : N ⊓ H = ⊥) (disj' : N' ⊓ H' = ⊥)
    (cover : ∀ g : G, ∃ n : N, ∃ h : H, (n : G) * h = g)
    (cover' : ∀ g : G', ∃ n : N', ∃ h : H', (n : G') * h = g)
    (φ : N ≃* N') (ψ : H ≃* H') :
    let D := fun (n : N) (h : H) =>
      φ (MulAut.conjNormal (h : G) n) = MulAut.conjNormal (ψ h : G') (φ n)
    (∀ g : G, ∃! p : N × H, (p.1 : G) * p.2 = g) ∧
    ((∀ n h, D n h) → ∃ F : G ≃* G', ∀ (n : N) (h : H),
      F ((n : G) * h) = (φ n : G') * ψ h) ∧
    (∀ (S : Set N) (T : Set H), Subgroup.closure S = ⊤ → Subgroup.closure T = ⊤ →
      (∀ n ∈ S, ∀ h ∈ T, D n h) → ∀ n h, D n h) := by
  intro D
  have b := coordinates N H disj cover
  refine ⟨?_, ?_, ?_⟩
  · intro g
    obtain ⟨p,hp⟩ := b.surjective g
    exact ⟨p,hp,fun _ e => b.injective (e.trans hp.symm)⟩
  · -- s2. Transport the product bijection through the coordinates.
    intro compat
    let a := Equiv.ofBijective _ b
    let c := Equiv.ofBijective _ (coordinates N' H' disj' cover')
    let f := a.symm.trans ((φ.toEquiv.prodCongr ψ.toEquiv).trans c)
    have rule (n : N) (h : H) : f ((n : G) * h) = (φ n : G') * ψ h := by
      change c ((φ.toEquiv.prodCongr ψ.toEquiv) (a.symm (a (n,h)))) = _
      rw [a.symm_apply_apply]
      rfl
    -- s3. Move h past m, then transport its conjugation across φ.
    have mult (x y : G) : f (x * y) = f x * f y := by
      obtain ⟨n,h,rfl⟩ := cover x
      obtain ⟨m,k,rfl⟩ := cover y
      have prod : (n : G) * h * (m * (k : G)) =
          ((n * MulAut.conjNormal (h : G) m : N) : G) * ((h * k : H) : G) := by
        simp only [Subgroup.coe_mul, MulAut.conjNormal_apply]
        group
      rw [prod, rule, rule, rule, map_mul, map_mul, show
        φ (MulAut.conjNormal (h : G) m) = _ from compat m h]
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply]
      group
    exact ⟨{ f with map_mul' := mult }, rule⟩
  · -- s4. Agreement is closed under the subgroup operations in N.
    intro S T hS hT gen n h
    have fixed (t : H) (ht : t ∈ T) (m : N) : D m t := by
      apply Subgroup.closure_induction (k := S) (p := fun x _ => D x t)
        _ _ _ _ (show m ∈ Subgroup.closure S by rw [hS]; trivial)
      · exact fun x hx => gen x hx t ht
      · simp [D]
      · intro x y _ _ hx hy
        unfold D at *
        rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
      · intro x _ hx
        unfold D at *
        rw [map_inv, map_inv, hx, map_inv, map_inv]
    -- s5. Close H₀ under products and inverses, varying the input to D.
    suffices ∀ m, D m h from this n
    apply Subgroup.closure_induction (k := T) (p := fun t _ => ∀ m, D m t)
      fixed _ _ _ (show h ∈ Subgroup.closure T by rw [hT]; trivial)
    · simp [D]
    · intro x y _ _ hx hy m
      unfold D at hx hy ⊢
      simp only [Subgroup.coe_mul, map_mul, MulAut.mul_apply, hx, hy]
    · intro x _ hx m
      unfold D at hx ⊢
      have e := hx ((MulAut.conjNormal (x : G))⁻¹ m)
      simp only [Subgroup.coe_inv, map_inv]
      simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
        using congrArg (fun z : N' => (MulAut.conjNormal (ψ x : G'))⁻¹ z) e.symm

end Arche.Lessons.Classification.SplitData
#print axioms Arche.Lessons.Classification.SplitData.forcedMultiplication
