import Mathlib

namespace Arche.Lessons.ExactSequences.CyclicHom

open Function
open scoped TensorProduct

noncomputable section

private def π (n : ℕ) : ℤ →ₗ[ℤ] ZMod n := (Int.castAddHom _).toIntLinearMap
private def times (m : ℕ) : ℤ →ₗ[ℤ] ℤ := LinearMap.lsmul ℤ ℤ (m : ℤ)

private lemma presentation (m : ℕ) : Exact (times m) (π m) := by
  intro x
  change (x : ZMod m) = 0 ↔ ∃ k : ℤ, (m:ℤ)*k = x
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [dvd_def, eq_comm]

private lemma cyclic {G : Type*} [AddCommGroup G] (d : ℕ)
    (q : ℤ →ₗ[ℤ] G) (s : Surjective q) (h : ∀ x, q x = 0 ↔ (d:ℤ) ∣ x) :
    Nonempty (G ≃ₗ[ℤ] ZMod d) := by
  have eq : q.ker = (π d).ker := by
    ext x
    exact (h x).trans (ZMod.intCast_zmod_eq_zero_iff_dvd x d).symm
  exact ⟨((q.quotKerEquivOfSurjective s).symm.trans
    (Submodule.quotEquivOfEq _ _ eq)).trans
    ((π d).quotKerEquivOfSurjective ZMod.intCast_surjective)⟩

private lemma tensorPart (m n : ℕ) :
    Nonempty ((ZMod m ⊗[ℤ] ZMod n) ≃ₗ[ℤ] ZMod (m.gcd n)) := by
  have ep : Surjective (π m) := ZMod.intCast_surjective
  have seq := rTensor_exact (ZMod n) (presentation m) ep
  let l := TensorProduct.lid ℤ (ZMod n)
  let q := ((π m).rTensor (ZMod n)).comp (l.symm.toLinearMap.comp (π n))
  have onto : Surjective q := (LinearMap.rTensor_surjective _ ep).comp
    (l.symm.surjective.comp (show Surjective (π n) from ZMod.intCast_surjective))
  have mult (y : ZMod n) :
      l ((times m).rTensor (ZMod n) (l.symm y)) = (m:ℤ) • y := by
    simp [l,times]
  apply cyclic _ q onto
  intro x
  have image : q x = 0 ↔ ∃ k : ℤ, (m:ℤ) • (k : ZMod n) = (x : ZMod n) := by
    change (π m).rTensor (ZMod n) (l.symm (x : ZMod n)) = 0 ↔ _
    rw [seq]
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨y,rfl⟩ := l.symm.surjective t
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective y
      exact ⟨k,by rw [← mult,ht,l.apply_symm_apply]⟩
    · rintro ⟨k,hk⟩
      exact ⟨l.symm (k : ZMod n),l.injective (by rw [mult,hk,l.apply_symm_apply])⟩
  refine image.trans ?_
  simp only [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨k,hk⟩
    have dm := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)
    have dn := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n)
    exact (dvd_sub_left (dvd_mul_of_dvd_left dm k)).mp (dn.trans hk)
  · rintro ⟨k,rfl⟩
    refine ⟨Nat.gcdA m n * k,Nat.gcdB m n * k,?_⟩
    rw [Nat.gcd_eq_gcd_ab]
    ring

private lemma homPart (m n : ℕ) (hn : 0 < n) :
    Nonempty ((ZMod m →ₗ[ℤ] ZMod n) ≃ₗ[ℤ] ZMod (m.gcd n)) := by
  let d := m.gcd n
  let t : ℤ := (n / d : ℕ)
  have td : t * (d:ℤ) = n := by
    unfold t d
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have nz : t ≠ 0 := by
    intro ht
    rw [ht,zero_mul] at td
    omega
  have dm : (d:ℤ) ∣ (m:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)
  have divides (x : ℤ) : (n:ℤ) ∣ (m:ℤ)*x ↔ t ∣ x := by
    constructor
    · intro h
      have h' : (n:ℤ) ∣ (d:ℤ)*x := by
        unfold d
        rw [Nat.gcd_eq_gcd_ab,add_mul,mul_right_comm (m:ℤ)]
        exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      apply Int.dvd_of_mul_dvd_mul_left (a := (d:ℤ))
      · intro hd
        rw [hd,mul_zero] at td
        omega
      rw [mul_comm (d:ℤ) t,td]
      exact h'
    · rintro ⟨k,rfl⟩
      obtain ⟨a,ha⟩ := dm
      exact ⟨a*k,by rw [ha,← td]; ring⟩
  -- Precomposition with π is injective. Evaluation at 1 identifies Hom(ℤ,N) with N.
  let ev : (ZMod m →ₗ[ℤ] ZMod n) →ₗ[ℤ] ZMod n := LinearMap.applyₗ (1 : ZMod m)
  have inj : Injective ev := by
    intro u v huv
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective y
    rw [show (x : ZMod m) = x • (1 : ZMod m) by simp [zsmul_eq_mul],map_smul,map_smul]
    exact congrArg (x • ·) huv
  have kernel (x : ℤ) : (x : ZMod n) ∈ ev.range ↔ (n:ℤ) ∣ (m:ℤ)*x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,← zsmul_eq_mul]
    constructor
    · rintro ⟨u,hu⟩
      change u 1 = _ at hu
      rw [← hu,← map_smul, zsmul_eq_mul,mul_one,Int.cast_natCast,ZMod.natCast_self,map_zero]
    · intro hx
      let v := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (x : ZMod n)
      have k : (π m).ker ≤ v.ker := by
        intro y hy
        obtain ⟨a,rfl⟩ := (presentation m y).mp hy
        change ((m:ℤ)*a) • (x : ZMod n) = 0
        rw [mul_comm,mul_smul,hx,smul_zero]
      have ep : Surjective (π m) := ZMod.intCast_surjective
      let u := LinearMap.liftOfSurjective ep ⟨v,k⟩
      refine ⟨u,?_⟩
      change u 1 = _
      rw [show (1 : ZMod m) = π m 1 from (Int.cast_one).symm]
      exact (LinearMap.equivOfSurjective_apply ep k).trans (one_smul ℤ _)
  let q := ((π n).comp (LinearMap.lsmul ℤ ℤ t)).codRestrict ev.range
    (fun a => (kernel (t*a)).mpr ((divides _).mpr (dvd_mul_right _ _)))
  have sur : Surjective q := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨k,rfl⟩ := (divides x).mp ((kernel x).mp hy)
    exact ⟨k,rfl⟩
  have period (a : ℤ) : q a = 0 ↔ (d:ℤ) ∣ a := by
    rw [← Subtype.val_injective.eq_iff]
    change ((t*a : ℤ) : ZMod n) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← td]
    exact ⟨Int.dvd_of_mul_dvd_mul_left nz,fun h => mul_dvd_mul_left _ h⟩
  obtain ⟨iso⟩ := cyclic d q sur period
  exact ⟨(LinearEquiv.ofInjective ev inj).trans iso⟩

/-- x.mod.exact.cyclic-hom.solution. Both groups via the integer presentation. -/
theorem compute (m n : ℕ) (_hm : 0 < m) (hn : 0 < n) :
    Nonempty ((ZMod m ⊗[ℤ] ZMod n) ≃ₗ[ℤ] ZMod (m.gcd n)) ∧
    Nonempty ((ZMod m →ₗ[ℤ] ZMod n) ≃ₗ[ℤ] ZMod (m.gcd n)) :=
  ⟨tensorPart m n,homPart m n hn⟩

end
end Arche.Lessons.ExactSequences.CyclicHom
