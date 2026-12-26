import Mathlib

namespace Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign

open Subgroup Equiv.Perm

universe u

variable {G : Type u} [Group G]

/-- Every cycle of left multiplication has length equal to the order:
a return anywhere forces the corresponding power to be the identity. -/
lemma cycles [Fintype G] [DecidableEq G] (x : G) :
    let σ := MulAction.toPermHom G G x
    σ.cycleType = Multiset.replicate σ.cycleType.card (orderOf x) := by
  let L := MulAction.toPermHom G G
  have inj : Function.Injective L := by
    intro g h e
    simpa [L] using DFunLike.congr_fun e (1 : G)
  refine Multiset.eq_replicate.mpr ⟨rfl,?_⟩
  intro n hn
  refine Nat.dvd_antisymm ((dvd_of_mem_cycleType hn).trans
    (orderOf_injective L inj x).dvd) ?_
  obtain ⟨c,d,h,dis,cyc,rfl⟩ := mem_cycleType_iff.mp hn
  obtain ⟨z,hz⟩ : ∃ z, c z ≠ z := by
    by_contra! hfix
    exact cyc.ne_one (Equiv.Perm.ext hfix)
  have ret : (L x ^ orderOf c) z = z := by
    rw [show L x = c*d from h,dis.commute.mul_pow,pow_orderOf_eq_one,one_mul]
    exact pow_apply_eq_self_of_apply_eq_self ((dis z).resolve_left hz) _
  rw [← map_pow] at ret
  rw [← cyc.orderOf]
  apply orderOf_dvd_of_pow_eq_one
  exact mul_right_cancel (show x ^ orderOf c * z = 1 * z from ret.trans (one_mul z).symm)

lemma negative [Fintype G] [DecidableEq G] (x : G) (he : Even (orderOf x))
    (ho : Odd (Nat.card G / orderOf x)) : sign (MulAction.toPermHom G G x) = -1 := by
  let σ := MulAction.toPermHom G G x
  have emp : IsEmpty (Function.fixedPoints σ) := by
    refine ⟨fun z => ?_⟩
    have e : x = 1 := mul_right_cancel (show x*z.val = 1*z.val from
      (show x*z.val = z.val from z.property).trans (one_mul _).symm)
    simp [e] at he
  rw [sign_of_cycleType_eq_replicate (orderOf_pos x) (cycles x),
    ite_eq_right (Nat.not_odd_iff_even.mpr he),Fintype.card_eq_zero_iff.mpr emp,Nat.sub_zero,
    ← Nat.card_eq_fintype_card,ho.neg_one_pow]

lemma halve [Finite G] (x : G) (he : Even (orderOf x))
    (ho : Odd (Nat.card G / orderOf x)) :
    ∃ H : Subgroup G, H.Normal ∧ H.index = 2 := by
  classical
  let := Fintype.ofFinite G
  let ε : G →* ℤˣ := sign.comp (MulAction.toPermHom G G)
  have onto : Function.Surjective ε := by
    intro v
    rcases Int.units_eq_one_or v with rfl|rfl
    · exact ⟨1,map_one ε⟩
    · exact ⟨x,negative x he ho⟩
  refine ⟨ε.ker,inferInstance,?_⟩
  rw [Subgroup.index,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ε onto).toEquiv,
    Nat.card_eq_fintype_card,Fintype.card_units_int]

lemma normal_odd (K : Subgroup G) (h : ∀ g, g ∈ K ↔ Odd (orderOf g)) : K.Normal := by
  constructor
  intro x hx g
  apply (h _).mpr
  change Odd (orderOf ((MulAut.conj g).toMonoidHom x))
  rw [orderOf_injective _ (MulAut.conj g).injective]
  exact (h x).mp hx

lemma odd_mem (H : Subgroup G) [H.Normal] (i : H.index = 2)
    {g : G} (h : Odd (orderOf g)) : g ∈ H := by
  have dvd := orderOf_dvd_of_pow_eq_one
    (show (g : G ⧸ H) ^ H.index = 1 by
      rw [← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]; exact H.pow_index_mem g)
  rw [i] at dvd
  exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes h.coprime_two_left dvd
      (orderOf_map_dvd (QuotientGroup.mk' H) g)))

/-- The generator squared generates the cyclic Sylow subgroup inside
the sign kernel, as its order accounts for the entire 2-part there. -/
lemma odd_subgroup (a m : ℕ) (hm : Odd m) :
    ∀ (T : Type u) [Group T] [Finite T], Nat.card T = 2^a*m →
      ∀ x : T, orderOf x = 2^a →
        ∃ K : Subgroup T, K.index = 2^a ∧ ∀ g, g ∈ K ↔ Odd (orderOf g) := by
  induction a with
  | zero =>
    intro T _ _ h x hx
    rw [pow_zero,one_mul] at h
    refine ⟨⊤,by simp,fun g => iff_of_true (mem_top _) ?_⟩
    exact (Nat.Coprime.coprime_dvd_left ((orderOf_dvd_natCard g).trans h.dvd)
      hm.coprime_two_right).odd_of_right
  | succ a ih =>
    intro T _ _ h x hx
    have ev : Even (orderOf x) := hx.symm ▸ (Nat.even_pow.mpr ⟨even_two,by omega⟩)
    have od : Odd (Nat.card T / orderOf x) := by
      rwa [hx,h,Nat.mul_div_cancel_left _ (by positivity)]
    obtain ⟨H,hn,hi⟩ := halve x ev od
    have sz : Nat.card H = 2^a*m := by
      apply Nat.mul_right_cancel (by decide : 0 < 2)
      rw [← hi,H.card_mul_index,h,hi,pow_succ,mul_right_comm]
    let y : H := ⟨x^2,by rw [← hi]; exact H.pow_index_mem x⟩
    have oy : orderOf y = 2^a := by
      rw [← orderOf_injective H.subtype Subtype.coe_injective]
      change orderOf (x^2) = _
      rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) (even_iff_two_dvd.mp ev),
        hx,pow_succ,Nat.mul_div_cancel _ (by decide)]
    obtain ⟨K,ki,mem⟩ := ih H sz y oy
    refine ⟨K.map H.subtype,by rw [index_map_subtype,ki,hi,pow_succ],fun g => ?_⟩
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [orderOf_injective H.subtype Subtype.coe_injective]
      exact (mem z).mp hz
    · intro hg
      let z : H := ⟨g,odd_mem H hi hg⟩
      refine ⟨z,(mem z).mpr ?_,rfl⟩
      rw [← orderOf_injective H.subtype Subtype.coe_injective]
      exact hg

lemma central (P : Sylow 2 G) (cy : IsCyclic P) (K : Subgroup G) [K.Normal]
    (comp : K.IsComplement' P) : normalizer P = centralizer (P : Set G) := by
  refine le_antisymm ?_ (centralizer_le_normalizer _)
  intro u hu x hx
  have inp : u*x*u⁻¹*x⁻¹ ∈ P :=
    P.mul_mem ((mem_normalizer_iff.mp hu x).mp hx) (P.inv_mem hx)
  let π := (comp.symm.QuotientMulEquiv).toMonoidHom.comp (QuotientGroup.mk' K)
  have eq : π (u*x*u⁻¹*x⁻¹) = 1 := by
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,(IsCyclic.commGroup (α := ↥P)).mul_comm (π u),
      mul_inv_cancel_right,mul_inv_cancel]
  have ink : u*x*u⁻¹*x⁻¹ ∈ K :=
    (QuotientGroup.eq_one_iff _).mp (comp.symm.QuotientMulEquiv.injective
      (eq.trans (map_one comp.symm.QuotientMulEquiv).symm))
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp
    (Subgroup.disjoint_def.mp comp.disjoint ink inp))).symm

theorem certificate [Finite G] (P : Sylow 2 G) (cy : IsCyclic P) :
    normalizer P = centralizer (P : Set G) ∧
    ∃ K : Subgroup G, K.Normal ∧ K.IsComplement' P ∧ Odd (Nat.card K) ∧
      K.index = Nat.card P ∧ (∀ g, g ∈ K ↔ Odd (orderOf g)) ∧ (Odd (Nat.card G) → K = ⊤) := by
  obtain ⟨a,ha⟩ := P.isPGroup.exists_card_eq
  have hm : Odd P.index :=
    Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index)
  have size : Nat.card G = 2^a * P.index := by rw [← ha,P.card_mul_index]
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := ↥P)
  have ox : orderOf (x : G) = 2^a :=
    (orderOf_injective (P : Subgroup G).subtype Subtype.coe_injective x).trans
      ((orderOf_eq_card_of_forall_mem_zpowers hx).trans ha)
  obtain ⟨K,hi,hk⟩ := odd_subgroup a P.index hm G size x.val ox
  have kn := normal_odd K hk
  have kc : Nat.card K = P.index := by
    apply Nat.mul_right_cancel (by positivity : 0 < 2^a)
    rw [← hi,K.card_mul_index,size,hi,mul_comm]
  have comp : K.IsComplement' P := by
    apply isComplement'_of_coprime
    · rw [kc,mul_comm,P.card_mul_index]
    · rw [kc,ha]
      exact hm.coprime_two_right.pow_right _
  refine ⟨central P cy K comp,K,kn,comp,kc.symm ▸ hm,hi.trans ha.symm,hk,?_⟩
  intro ho
  exact (eq_top_iff' _).mpr fun g => (hk g).mpr
    (Nat.Coprime.coprime_dvd_left (orderOf_dvd_natCard g) ho.coprime_two_right).odd_of_right


end Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign
