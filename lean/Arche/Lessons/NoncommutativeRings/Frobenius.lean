import Mathlib
namespace Arche.Lessons.NoncommutativeRings.Frobenius
open Complex
noncomputable section
variable {D : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]
local notation "R" => algebraMap ℝ D

lemma complexCopy (h : ¬ Function.Surjective R) : Nonempty (ℂ →ₐ[ℝ] D) := by
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  let S := Algebra.adjoin ℝ ({x} : Set D)
  have hfin : Module.Finite ℝ S := FiniteDimensional.of_injective S.val.toLinearMap Subtype.val_injective
  let _ : CommRing S := { S.toRing with mul_comm := fun a b => mul_comm' a b }
  let _ := (isField_of_isIntegral_of_isField' (S := S) (Semifield.toIsField ℝ)).toField
  rcases Real.nonempty_algEquiv_or S with hreal|hcomplex
  · obtain ⟨e⟩ := hreal
    let y : S := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
    exfalso
    apply hx (e y)
    exact congrArg Subtype.val (e.injective (e.commutes (e y)))
  · obtain ⟨e⟩ := hcomplex
    exact ⟨S.val.comp e.symm.toAlgHom⟩

variable (f : ℂ →ₐ[ℝ] D)
local notation "i" => f I

omit [FiniteDimensional ℝ D] in
lemma ii : i*i = -1 := by rw [← map_mul,I_mul_I,map_neg,map_one]

omit [FiniteDimensional ℝ D] in
lemma expand (z : ℂ) : f z = R z.re + R z.im * i := by
  have h := congrArg f (re_add_im z)
  rw [map_add,map_mul] at h
  exact h.symm.trans (by rw [← f.commutes,← f.commutes]; rfl)

omit [FiniteDimensional ℝ D] in
lemma split (x : D) : ∃ a b : D, x = a+b ∧ i*a = a*i ∧ i*b = -(b*i) := by
  have hi : i ≠ 0 := by intro h; exact I_ne_zero (f.toRingHom.injective (h.trans (map_zero f).symm))
  let t := i*x*(i)⁻¹
  have h : i*i = -1 := by rw [← map_mul,I_mul_I,map_neg,map_one]
  have ht : t*i = i*x := by simp [t,mul_assoc,hi]
  have ht' : i*t = x*i := by
    apply mul_right_cancel₀ hi
    rw [mul_assoc,ht,← mul_assoc,h,mul_assoc,h,neg_one_mul,mul_neg_one]
  refine ⟨(2:ℝ)⁻¹ • (x+t),(2:ℝ)⁻¹ • (x-t),?_,?_,?_⟩
  · rw [← smul_add,show x+t+(x-t) = (2:ℝ) • x by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  · rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,ht,ht',add_comm]
  · rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,ht,ht',← smul_neg,neg_sub]

attribute [-instance] Module.complexToReal in
lemma plus (x : D) (hx : i*x = x*i) : ∃ z, f z = x := by
  have comm (z : ℂ) : f z * x = x * f z := by
    rw [expand,add_mul,mul_add,mul_assoc,hx,← mul_assoc,
      Algebra.commutes,Algebra.commutes z.im x,mul_assoc]
  let S := Algebra.adjoin ℝ (insert x (Set.range f))
  have : IsMulCommutative S := by
    apply Algebra.isMulCommutative_adjoin
    rintro a (rfl|⟨z,rfl⟩) b (rfl|⟨w,rfl⟩) _
    · exact Commute.refl _
    · exact (comm w).symm
    · exact comm z
    · exact (Commute.all z w).map f
  have hfin : Module.Finite ℝ S := FiniteDimensional.of_injective S.val.toLinearMap Subtype.val_injective
  let _ : CommRing S := { S.toRing with mul_comm := fun a b => mul_comm' a b }
  let g := f.codRestrict S fun z => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨z,rfl⟩)
  let _ : Algebra ℂ S := g.toRingHom.toAlgebra
  have : IsScalarTower ℝ ℂ S := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  have : Module.Finite ℂ S := Module.Finite.of_restrictScalars_finite ℝ ℂ S (hM := hfin)
  obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
    (⟨x,Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : S)
  exact ⟨z,congrArg Subtype.val hz⟩

omit [FiniteDimensional ℝ D] in
lemma product {x y : D} (hx : i*x = -(x*i)) (hy : i*y = -(y*i)) :
    i*(x*y) = x*y*i := by
  rw [← mul_assoc,hx,neg_mul,mul_assoc,hy,mul_neg,neg_neg,mul_assoc]

omit [FiniteDimensional ℝ D] in
lemma disjoint (x : D) (hp : i*x = x*i) (hm : i*x = -(x*i)) : x = 0 := by
  have := charZero_of_injective_algebraMap (algebraMap ℝ D).injective
  have hi : i ≠ 0 := by intro h; have := ii f; simp [h] at this
  exact (mul_eq_zero.mp (CharZero.eq_neg_self_iff.mp (hp.symm.trans hm))).resolve_right hi

-- Right multiplication by j embeds the minus space in the plus space.
lemma minusLine (j : D) (hj : j ≠ 0) (ha : i*j = -(j*i)) :
    ∀ x : D, i*x = -(x*i) → ∃ z, f z*j = x := by
  have inj : Function.Injective (fun x : D => x*j) := fun _ _ h => mul_right_cancel₀ hj h
  have lin (z : ℂ) (x : D) : f z*x*j = f z*(x*j) := mul_assoc _ _ _
  obtain ⟨w,hw⟩ := plus f _ (product f ha ha)
  have hw0 : w ≠ 0 := by
    intro h
    rw [h,map_zero] at hw
    exact mul_ne_zero hj hj hw.symm
  intro x hx
  obtain ⟨z,hz⟩ := plus f _ (product f hx ha)
  refine ⟨z/w,inj ?_⟩
  change f (z/w)*j*j = x*j
  rw [lin,← hw,← map_mul,div_mul_cancel₀ _ hw0,hz]

lemma normalize (j : D) (hj : j ≠ 0) (ha : i*j = -(j*i)) :
    ∃ k : D, i*k = -(k*i) ∧ k*k = -1 := by
  have := charZero_of_injective_algebraMap (algebraMap ℝ D).injective
  obtain ⟨z,hz⟩ := plus f _ (product f ha ha)
  have hc : f z * j = j * f (star z) := by
    rw [expand,expand f (star z)]
    simp only [← starRingEnd_apply,conj_re,conj_im,map_neg]
    rw [add_mul,mul_add,mul_assoc,ha,mul_neg,← mul_assoc,Algebra.commutes,
      Algebra.commutes z.im j,mul_assoc,neg_mul,mul_neg]
  have he : z = star z := f.toRingHom.injective (mul_left_cancel₀ hj
    (show j * f z = j * f (star z) by rw [← hc,hz,mul_assoc]))
  have hz0 : z.im = 0 := by
    have := congrArg Complex.im he
    apply CharZero.eq_neg_self_iff.mp
    simpa [← starRingEnd_apply] using this
  have hsq : j*j = R z.re := by rw [← hz,expand,hz0,map_zero,zero_mul,add_zero]
  have neg : z.re < 0 := by
    by_contra! h
    let a := R (Real.sqrt z.re)
    have hprod : (j-a)*(j+a) = 0 := by
      rw [sub_mul,mul_add,mul_add,show a*j = j*a from Algebra.commutes (Real.sqrt z.re) j,hsq,
        show a*a = R z.re by unfold a; rw [← map_mul,Real.mul_self_sqrt h]]
      abel
    have hh : i*j = j*i := by
      rcases mul_eq_zero.mp hprod with h'|h'
      · rw [sub_eq_zero.mp h']; exact (Algebra.commutes (Real.sqrt z.re) (f I)).symm
      · rw [eq_neg_of_add_eq_zero_left h',mul_neg,neg_mul,Algebra.commutes]
    exact hj (disjoint f j hh ha)
  let r := Real.sqrt (-z.re)
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr neg)).ne'
  refine ⟨r⁻¹ • j,by rw [mul_smul_comm,smul_mul_assoc,ha,smul_neg],?_⟩
  rw [smul_mul_assoc,mul_smul_comm,hsq,smul_smul,Algebra.smul_def,← map_mul,
      ← mul_inv,show r*r = -z.re from Real.mul_self_sqrt (by linarith),
      inv_neg,neg_mul,inv_mul_cancel₀ neg.ne,map_neg,map_one]
/-- ring.noncomm.frobenius.proof -/
theorem classify (D : Type*) [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) := by
  by_cases h : Function.Surjective (algebraMap ℝ D)
  · exact Or.inl ⟨(AlgEquiv.ofBijective (Algebra.ofId ℝ D)
      ⟨(algebraMap ℝ D).injective,h⟩).symm⟩
  obtain ⟨f⟩ := complexCopy h
  right
  by_cases hn : ∃ j : D, j ≠ 0 ∧ f I*j = -(j*f I)
  · right
    obtain ⟨j,hj,ha⟩ := hn
    obtain ⟨k,hk,hkk⟩ := normalize f j hj ha
    let q : QuaternionAlgebra.Basis D (-1:ℝ) 0 (-1) :=
      ⟨f I,k,f I*k,by simp [ii],by simp [hkk],rfl,by simp [hk]⟩
    have sur : Function.Surjective q.liftHom := by
      intro x
      obtain ⟨a,b,rfl,h1,h2⟩ := split f x
      obtain ⟨z,rfl⟩ := plus f a h1
      have hk0 : k ≠ 0 := by intro h; simp [h] at hkk
      obtain ⟨w,hb⟩ := minusLine f k hk0 hk b h2
      refine ⟨⟨z.re,z.im,w.re,w.im⟩,?_⟩
      change algebraMap ℝ D z.re + z.im • f I + w.re • k + w.im • (f I*k) = f z + b
      rw [← hb,expand f z,expand f w,add_mul,mul_assoc,← add_assoc]
      simp only [Algebra.smul_def]
    exact ⟨(AlgEquiv.ofBijective q.liftHom ⟨q.liftHom.toRingHom.injective,sur⟩).symm⟩
  · left
    have sur : Function.Surjective f := by
      intro x
      obtain ⟨a,b,rfl,h1,h2⟩ := split f x
      rw [show b = 0 by by_contra hb; exact hn ⟨b,hb,h2⟩,add_zero]
      exact plus f a h1
    exact ⟨(AlgEquiv.ofBijective f ⟨f.toRingHom.injective,sur⟩).symm⟩
end
end Arche.Lessons.NoncommutativeRings.Frobenius
