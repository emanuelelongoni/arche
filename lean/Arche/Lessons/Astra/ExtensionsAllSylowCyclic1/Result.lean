import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Structure
open Filter Topology
namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Result
open Arche.Lessons.Astra.FreeWordsAndRelations1.Shared
open Subgroup
variable {G : Type*} [Group G] [Finite G]
open Shared
variable {m n : ℕ} [NeZero m] [NeZero n] {r : ℤ} {a b : G}

omit [NeZero m] in
lemma odd (v : Valid m n r) : Odd m := by
  rw [Nat.odd_iff]
  by_contra e
  have dv : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  have t : (2:ℤ) ∣ m := by exact_mod_cast dv
  have h : ¬ (2:ℤ) ∣ r-1 := by
    intro h
    have h' := Int.dvd_coe_gcd t h
    rw [v.free] at h'
    norm_num at h'
  have even : (2:ℤ) ∣ r := by omega
  have H := t.trans (Int.modEq_iff_dvd.mp v.rel)
  have F := even.trans (dvd_pow_self r (NeZero.ne n))
  omega

omit [Finite G] in
lemma fixed (v : Valid m n r) (h : Fits m n r a b) (x : G) (hx : x ∈ zpowers a)
    (e : b*x*b⁻¹ = x) : x = 1 := by
  obtain ⟨i,rfl⟩ := hx
  rw [← conj_zpow,h.1.act,← zpow_mul,zpow_eq_zpow_iff_modEq,(model h).2.1] at e
  have E : (m : ℤ) ∣ (r-1)*i := by
    rw [sub_mul,one_mul]
    exact Int.modEq_iff_dvd.mp e.symm
  have c : IsCoprime (m : ℤ) (r-1) := Int.isCoprime_iff_gcd_eq_one.mpr v.free
  exact orderOf_dvd_iff_zpow_eq_one.mp (by rw [(model h).2.1];exact c.dvd_of_dvd_mul_left E)

omit [Finite G] in
lemma example54 (h : Fits 5 4 4 a b) : b^2 ∈ center G := by
  have ac : Commute (b^2) a := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [conjugate h.1]
    exact (zpow_eq_zpow_iff_modEq.mpr (by rw [(model h).2.1]; decide) :
      a ^ ((4 : ℤ)^2) = a ^ (1 : ℤ)).trans (zpow_one _)
  apply mem_center_iff.mpr
  intro g
  obtain ⟨z,rfl⟩ := ((iff_forms h.1).mp h).2 g
  exact ((ac.pow_right z.1.val).mul_right ((Commute.refl b).pow_pow 2 z.2.val)).symm.eq

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Result
