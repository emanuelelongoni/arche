import Mathlib
import Arche.Lessons.CertFour.AbFinite.OrderPSquared
import Arche.Lessons.GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms

namespace Arche.Lessons.Astra.PgroupsNormalMeetsCentre1.Automorphisms
open Subgroup Arche.Lessons.CertFour.AbFinite.OrderPSquared
open Arche.Lessons.GroupProofs.Homomorphisms.NormalSubgroupsAndAutomorphisms
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommGroup A] [Finite A]

private def u (p : ℕ) : C p × C p := (.ofAdd 1,1)
private def v (p : ℕ) : C p × C p := (1,.ofAdd 1)

omit [Finite A] in
private lemma axis {x : A} (hx : orderOf x = p) :
    ∃ f : C p →* A, f (.ofAdd 1) = x := by
  let t : zpowers x := ⟨x,mem_zpowers _⟩
  have gen (y : zpowers x) : y ∈ zpowers t := by
    obtain ⟨m,hm⟩ := mem_zpowers_iff.mp y.2
    exact mem_zpowers_iff.mpr ⟨m,Subtype.ext hm⟩
  let e := zmodMulEquivOfGenerator gen ((Nat.card_zpowers x).trans hx)
  exact ⟨(zpowers x).subtype.comp e.toMonoidHom, congrArg Subtype.val
    (zmodMulEquivOfGenerator_apply_ofAdd_one gen ((Nat.card_zpowers x).trans hx))⟩

private lemma axes (x : C p × C p) : ∃ i j : ℤ, x = u p ^ i * v p ^ j := by
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective x.1.toAdd
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective x.2.toAdd
  refine ⟨i,j,Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)⟩
  · simp [u,v,zsmul_eq_mul,hi]
  · simp [u,v,zsmul_eq_mul,hj]

private lemma extendPair (hc : Nat.card A = p^2) (ord : ∀ x : A, x ≠ 1 → orderOf x = p)
    {x y : A} (hx : x ≠ 1) (hy : y ∉ zpowers x) :
    ∃ e : C p × C p ≃* A, e (u p) = x ∧ e (v p) = y := by
  obtain ⟨f,hf⟩ := axis (ord x hx)
  obtain ⟨g,hg⟩ := axis (ord y (fun h => hy (h ▸ one_mem _)))
  let F := f.coprod g
  have fu : F (u p) = x := by simp [F,u,hf]
  have fv : F (v p) = y := by simp [F,v,hg]
  have le : zpowers x ≤ F.range := zpowers_le.mpr ⟨_,fu⟩
  have ne : zpowers x ≠ F.range := fun h => hy (h.symm ▸ (show y ∈ F.range from ⟨_,fv⟩))
  have lt : p < Nat.card F.range := by
    by_contra! h
    exact ne (eq_of_le_of_card_ge le (by rw [Nat.card_zpowers,ord x hx]; exact h))
  have full : F.range = ⊤ := by
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp.out).mp (hc ▸ F.range.card_subgroup_dvd_card)
    apply eq_top_of_card_eq
    rw [hc]
    interval_cases i
    · rw [pow_zero] at he; have := hp.out.pos; omega
    · rw [pow_one] at he; omega
    · exact he
  have bij := (Nat.bijective_iff_surjective_and_card F).mpr
    ⟨MonoidHom.range_eq_top.mp full,by simp [C,hc,sq]⟩
  exact ⟨MulEquiv.ofBijective F bij,fu,fv⟩

private lemma rankTwo (hc : Nat.card A = p^2) (e : A ≃* C p × C p) :
    Nat.card (MulAut A) = (p^2-1)*(p^2-p) := by
  classical
  let _ := Fintype.ofFinite A
  have ord (x : A) (hx : x ≠ 1) : orderOf x = p :=
    orderOf_eq_prime (e.injective (by rw [map_pow,square_killed,map_one])) hx
  let P := Σ x : {x : A // x ≠ 1}, {y : A // y ∉ zpowers x.val}
  have valid (f : C p × C p ≃* A) : f (u p) ≠ 1 ∧ f (v p) ∉ zpowers (f (u p)) := by
    constructor
    · exact (map_ne_one_iff f f.injective).mpr (fun h =>
        one_ne_zero (congrArg (fun z : C p × C p => z.1.toAdd) h : (1:ZMod p) = 0))
    · intro h
      obtain ⟨i,hi⟩ := mem_zpowers_iff.mp h
      rw [← map_zpow] at hi
      have bad := congrArg (fun z : C p × C p => z.2.toAdd) (f.injective hi)
      simp [u,v] at bad
  let F : (C p × C p ≃* A) → P := fun f =>
    ⟨⟨_,(valid f).1⟩,⟨_,(valid f).2⟩⟩
  have inj : Function.Injective F := by
    intro f g h
    have a : f (u p) = g (u p) := congrArg (fun z : P => z.1.val) h
    have b : f (v p) = g (v p) := congrArg (fun z : P => z.2.val) h
    ext z
    obtain ⟨i,j,rfl⟩ := axes z
    rw [map_mul,map_zpow,map_zpow,a,b,map_mul,map_zpow,map_zpow]
  have sur : Function.Surjective F := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    obtain ⟨f,rfl,rfl⟩ := extendPair hc ord hx hy
    exact ⟨f,rfl⟩
  let t : MulAut A ≃ (C p × C p ≃* A) :=
    { toFun := fun f => e.symm.trans f
      invFun := fun f => e.trans f
      left_inv := fun f => by ext; simp
      right_inv := fun f => by ext; simp }
  rw [Nat.card_congr t,Nat.card_eq_of_bijective F ⟨inj,sur⟩]
  unfold P
  rw [Nat.card_sigma]
  have hA : Fintype.card A = p^2 := by rwa [← Nat.card_eq_fintype_card]
  have count (x : {x : A // x ≠ 1}) : Nat.card {y : A // y ∉ zpowers x.val} = p^2-p := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (· ∈ zpowers x.val), hA,
      ← Nat.card_eq_fintype_card]
    exact congrArg (p^2 - ·) ((Nat.card_zpowers x.val).trans (ord _ x.2))
  simp only [count]
  simp [Fintype.card_subtype_compl,hA]

private lemma pPart (hc : Nat.card A = p^2) : ∃ m : ℕ, Nat.card (MulAut A) = p*m ∧ ¬ p ∣ m := by
  have h := hp.out
  have h1 : ¬ p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by have := h.two_le; omega)
    (by have := h.two_le; omega)
  rcases (by_two_subgroups A p h hc).1 with cyc | he
  · exact ⟨p-1,by rw [IsCyclic.card_mulAut,hc,Nat.totient_prime_pow h (by decide)]; simp,h1⟩
  · obtain ⟨e⟩ := he
    have h2 : ¬ p ∣ p^2-1 := by
      intro d
      have hh : p ∣ p^2 := dvd_pow_self _ (by decide : 2 ≠ 0)
      have hpos : 1 ≤ p^2 := pow_pos h.pos 2
      have hd : p ∣ 1 := by
        have := Nat.dvd_sub hh d
        rwa [Nat.sub_sub_self hpos] at this
      exact h.not_dvd_one hd
    refine ⟨(p^2-1)*(p-1),?_,h.not_dvd_mul h2 h1⟩
    rw [rankTwo hc e,show p^2-p = p*(p-1) by rw [Nat.mul_sub,mul_one,sq]]
    ring

theorem automorphisms (G : Type*) [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime]
    (h : IsPGroup p G) (N : Subgroup G) [hn : N.Normal] (hc : Nat.card N = p^2) :
    IsMulCommutative N ∧ ((centralizer (N : Set G)).index = 1 ∨
    (centralizer (N : Set G)).index = p) ∧ ((centralizer (N : Set G)).index = 1 ↔ N ≤ center G) := by
  refine ⟨IsPGroup.isMulCommutative_of_card_eq_prime_sq hc,?_,
    index_eq_one.trans centralizer_eq_top_iff_subset⟩
  let := IsPGroup.commGroupOfCardEqPrimeSq hc
  obtain ⟨m,hm,hne⟩ := pPart hc
  obtain ⟨_,_,S,⟨e⟩⟩ := (n_over_c N).2.2.1 hn
  have d : (centralizer (N : Set G)).index ∣ p*m := by
    rw [← hm,Subgroup.index,Nat.card_congr e.toEquiv]
    exact S.card_subgroup_dvd_card
  obtain ⟨k,hk⟩ := h.exists_card_eq
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp.out).mp
    (hk ▸ (centralizer (N : Set G)).index_dvd_card)
  rw [hi] at d ⊢
  exact (Nat.dvd_prime hp.out).mp
    (((hp.out.coprime_iff_not_dvd.mpr hne).pow_left i).dvd_of_dvd_mul_right d)

end Arche.Lessons.Astra.PgroupsNormalMeetsCentre1.Automorphisms
