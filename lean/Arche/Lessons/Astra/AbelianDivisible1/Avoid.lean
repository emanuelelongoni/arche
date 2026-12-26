import Arche.Lessons.Astra.AbelianDivisible1.Extension

namespace Arche.Lessons.Astra.AbelianDivisible1.Avoid
open Shared AddSubgroup
variable {G : Type*} [AddCommGroup G]

private theorem maximal (D K : AddSubgroup G) (h : Disjoint K D) :
    ∃ M, K ≤ M ∧ Maximal (fun M => Disjoint M D) M := by
  refine zorn_le_nonempty₀ {M : AddSubgroup G | Disjoint M D} ?_ K h
  intro c hc chain H hH
  refine ⟨sSup c, AddSubgroup.disjoint_def.mpr ?_,fun _ hL => le_sSup hL⟩
  intro x hx hd
  obtain ⟨L,hL,hxL⟩ := (mem_sSup_of_directedOn ⟨H,hH⟩ chain.directedOn).mp hx
  exact AddSubgroup.disjoint_def.mp (hc hL) hxL hd

private theorem multiple {D M : AddSubgroup G} (hm : Maximal (fun M => Disjoint M D) M)
    (g : G) (hg : g ∉ M) : ∃ k : ℤ, k • g ∈ D ⊔ M ∧ k • g ∉ M := by
  by_contra! no
  apply hg
  refine hm.2 (show Disjoint (M ⊔ zmultiples g) D from ?_) le_sup_left
    ((le_sup_right : zmultiples g ≤ M ⊔ zmultiples g) (mem_zmultiples g))
  apply AddSubgroup.disjoint_def.mpr
  intro x hx hd
  obtain ⟨m,hmm,z,hz,rfl⟩ := mem_sup.mp hx
  obtain ⟨k,rfl⟩ := mem_zmultiples_iff.mp hz
  have mem : k • g ∈ D ⊔ M :=
    mem_sup.mpr ⟨_,hd,-m,M.neg_mem hmm,by abel⟩
  exact AddSubgroup.disjoint_def.mp hm.1 (M.add_mem hmm (no k mem)) hd

private theorem primeStep {D M : AddSubgroup G} (hm : Maximal (fun M => Disjoint M D) M)
    (g : G) (hg : g ∉ D ⊔ M) :
    ∃ (p : ℕ) (x : G), p.Prime ∧ x ∉ D ⊔ M ∧ p • x ∈ D ⊔ M := by
  let S := D ⊔ M
  let q := QuotientAddGroup.mk' S
  let n := addOrderOf (q g)
  obtain ⟨k,hk,hne⟩ := multiple hm g (fun h => hg ((le_sup_right : M ≤ D ⊔ M) h))
  have kn : k ≠ 0 := by rintro rfl; simp at hne
  have dvd : (n : ℤ) ∣ k := by
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
    rw [← map_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hk
  have pos : 0 < n := Nat.pos_of_ne_zero (fun he => kn (by simpa [he] using dvd))
  have ne : n ≠ 1 := fun he => hg ((QuotientAddGroup.eq_zero_iff _).mp
    (AddMonoid.addOrderOf_eq_one_iff.mp he))
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd ne
  refine ⟨p,(n/p) • g,hp,?_,?_⟩
  · intro hx
    have d : n ∣ n/p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
      rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr hx)
    exact (Nat.div_lt_self pos hp.one_lt).not_ge (Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd pos hpn) hp.pos) d)
  · rw [← mul_smul,Nat.mul_div_cancel' hpn]
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (n • g) = 0
    rw [map_nsmul]
    exact addOrderOf_nsmul_eq_zero _

private theorem fills (D : AddSubgroup G) (hd : Divisible D)
    (M : AddSubgroup G) (hm : Maximal (fun M => Disjoint M D) M) : D ⊔ M = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  by_contra hg
  obtain ⟨p,x,hp,hx,hpx⟩ := primeStep hm g hg
  obtain ⟨d,hdD,m,hmM,eq⟩ := mem_sup.mp hpx
  obtain ⟨z,hz⟩ := hd p hp.pos ⟨d,hdD⟩
  have ez : p • (z : G) = d := congrArg Subtype.val hz
  let y := x - (z : G)
  have hy : y ∉ D ⊔ M := fun he => hx (by
    simpa [y] using (D ⊔ M).add_mem he ((le_sup_left : D ≤ D ⊔ M) z.property))
  have py : (p : ℤ) • y ∈ M := by
    rw [natCast_zsmul, show y = x - z.val from rfl, smul_sub,ez,← eq,add_sub_cancel_left]
    exact hmM
  obtain ⟨k,hk,hne⟩ := multiple hm y (fun he => hy ((le_sup_right : M ≤ D ⊔ M) he))
  have nd : ¬ (p : ℤ) ∣ k := by
    rintro ⟨b,rfl⟩
    exact hne (by rw [mul_comm,mul_smul]; exact M.zsmul_mem py b)
  obtain ⟨a,b,hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr nd
  apply hy
  have sum := (D ⊔ M).add_mem ((D ⊔ M).zsmul_mem ((le_sup_right : M ≤ D ⊔ M) py) a)
    ((D ⊔ M).zsmul_mem hk b)
  rwa [← mul_smul,← mul_smul,← add_smul,hab,one_smul] at sum

theorem avoiding (D : AddSubgroup G) (hd : Divisible D) : Summand D := by
  have chooseC (K : AddSubgroup G) (hk : Disjoint K D) : ∃ M, K ≤ M ∧ IsCompl D M := by
    obtain ⟨M,le,hm⟩ := maximal D K hk
    exact ⟨M,le,hm.1.symm,codisjoint_iff.mpr (fills D hd M hm)⟩
  obtain ⟨M,_,h⟩ := chooseC ⊥ disjoint_bot_left
  exact ⟨⟨M,h⟩,chooseC,Extension.identify D⟩

end Arche.Lessons.Astra.AbelianDivisible1.Avoid
