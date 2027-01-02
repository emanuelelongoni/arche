import Arche.Drills.Items.TwoRunsPSquaredQ
import Arche.Lessons.Catalogue.Sylow.SharedS03
import Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Criterion
import Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Prime

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Scheme

open Arche.Drills.Items.TwoRunsPSquaredQ Arche.Lessons.Catalogue.Sylow.SharedS03
open Arche.Lessons.Products.SemidirectIsomorphismCriterion Arche.Lessons.Products.SemidirectProducts
open Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1
open SemidirectProduct
open scoped SemidirectProduct

variable {p q : ℕ} {G N H A B : Type*} [Group G] [Group N] [Group H] [Group A] [Group B]

theorem same {i j : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (cn : Nat.card N = p^i) (ch : Nat.card H = q^j) (φ ψ : H →* MulAut N) :
    Nonempty ((N ⋊[φ] H) ≃* (N ⋊[ψ] H)) ↔
      ∃ (a : MulAut N) (b : MulAut H), ∀ h, ψ (b h) = a * φ h * a⁻¹ := by
  have := Fact.mk hq
  have := Nat.finite_of_card_ne_zero (cn.trans_ne (pow_ne_zero i hp.ne_zero))
  have := Nat.finite_of_card_ne_zero (ch.trans_ne (pow_ne_zero j hq.ne_zero))
  have co : (Nat.card N).Coprime (Nat.card H) := by
    rw [cn,ch]
    exact (((Nat.coprime_primes hp hq).mpr ne).pow_left i).pow_right j
  have := Fact.mk hp
  have : Finite (N ⋊[ψ] H) := Finite.of_equiv (N × H) equivProd.symm
  let L := (inl : N →* N ⋊[φ] H).range
  let R := (inl : N →* N ⋊[ψ] H).range
  have syl (S : Subgroup (N ⋊[ψ] H)) (c : Nat.card S = Nat.card N) :
      ∃ P : Sylow p (N ⋊[ψ] H), P.toSubgroup = S := by
    have isp : IsPGroup p S := IsPGroup.iff_card.mpr ⟨i,c.trans cn⟩
    have idx : S.index = Nat.card H := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card S from Nat.card_pos)
      rw [S.card_mul_index,SemidirectProduct.card,c]
    exact ⟨isp.toSylow (by rw [idx,ch];exact fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))),rfl⟩
  constructor
  · rintro ⟨f⟩
    have cL : Nat.card L = Nat.card N :=
      (Nat.card_congr (MonoidHom.ofInjective (inl_injective (φ := φ))).toEquiv).symm
    obtain ⟨P,hP⟩ := syl (L.map f.toMonoidHom)
      ((Nat.card_congr (f.subgroupMap L).toEquiv).symm.trans cL)
    obtain ⟨Q,hQ⟩ := syl R
      (Nat.card_congr (MonoidHom.ofInjective (inl_injective (φ := ψ))).toEquiv).symm
    have normal : Q.toSubgroup.Normal := hQ.symm ▸ (show R.Normal from semidirectBaseNormal ψ)
    have := Sylow.unique_of_normal Q normal
    have base := hP.symm.trans ((congrArg Sylow.toSubgroup (Subsingleton.elim P Q)).trans hQ)
    have pair := criterionImageComplement φ ψ f base
    obtain ⟨g,hg⟩ := criterionPrimePowerComplementsConjugate ψ q j ch co _ pair.1 pair.2
    obtain ⟨a,b,h⟩ := criterionConverseMoveComplement φ ψ f base g hg
    exact ⟨a,b,(Criterion.compat φ ψ a b).mpr h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨criterionIsoByFormula φ ψ a b ((Criterion.compat φ ψ a b).mp h)⟩

theorem split [Finite G] (N H : Subgroup G) [N.Normal]
    (card : Nat.card N * Nat.card H = Nat.card G) (co : (Nat.card N).Coprime (Nat.card H)) :
    N ⊓ H = ⊥ ∧ N.IsComplement' H ∧
    ∃ φ : H →* MulAut N, (∀ h x, (φ h x).val = h.val * x.val * h.val⁻¹) ∧
      Nonempty (G ≃* N ⋊[φ] H) := by
  have c := Subgroup.isComplement'_of_coprime (H := N) (K := H) card co
  exact ⟨c.disjoint.eq_bot,c,_,fun _ _ => rfl,⟨(mulEquivSubgroup c).symm⟩⟩

def Run (A B G : Type*) [Group A] [Group B] [Group G] : Prop :=
  ∃ φ : B →* MulAut A, Nonempty (G ≃* A ⋊[φ] B)

lemma transport [Finite G] {N H : Subgroup G} [N.Normal]
    (card : Nat.card N * Nat.card H = Nat.card G) (co : (Nat.card N).Coprime (Nat.card H))
    (f : N ≃* A) (g : H ≃* B) : Run A B G := by
  obtain ⟨_,_,φ,_,⟨e⟩⟩ := split N H card co
  exact ⟨_,⟨e.trans (SemidirectProduct.congr' (φ₁ := φ) f g)⟩⟩

theorem every (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (cg : Nat.card G = p^2*q) :
    ((∃ N : Subgroup G, N.Normal ∧ Nat.card N = p^2) ∨
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = q) ∧
    (Run (C (p^2)) (C q) G ∨ Run (C p × C p) (C q) G ∨
      Run (C q) (C (p^2)) G ∨ Run (C q) (C p × C p) G) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have := Nat.finite_of_card_ne_zero (cg.trans_ne (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero))
  have co := ((Nat.coprime_primes hp hq).mpr ne).pow_left 2
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  have cp := (sylow_data cg (fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)) P).1
  have cq : Nat.card Q = q := by
    have c : Nat.card G = q^1*p^2 := by rw [pow_one,mul_comm,cg]
    simpa using (sylow_data c (fun h => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow h)).symm) Q).1
  obtain ⟨b⟩ := equiv_C hq cq
  have e : Nat.card P * Nat.card Q = Nat.card G := by rw [cp,cq,cg]
  have c : (Nat.card P).Coprime (Nat.card Q) := by rwa [cp,cq]
  rcases order_p2q hp hq ne cg with l|l
  · have := normal_of_count l P
    refine ⟨.inl ⟨P,by assumption,cp⟩,?_⟩
    rcases order_sq hp cp with ⟨⟨a⟩⟩|⟨⟨a⟩⟩
    · exact .inl (transport e c a b)
    exact .inr (.inl (transport e c a b))
  · have := normal_of_count l Q
    refine ⟨.inr ⟨Q,by assumption,cq⟩,.inr (.inr ?_)⟩
    rw [mul_comm] at e
    rcases order_sq hp cp with ⟨⟨a⟩⟩|⟨⟨a⟩⟩
    · exact .inl (transport e c.symm b a)
    exact .inr (transport e c.symm b a)

lemma holder (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (cg : Nat.card G = p^2*q) (ca : Nat.card A = p^2) (f : A →* G)
    (hf : Function.Injective f) : ∃ P : Sylow p G, Nonempty (A ≃* P) := by
  have := Fact.mk hp
  have := Nat.finite_of_card_ne_zero (cg.trans_ne (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero))
  let a := MonoidHom.ofInjective (f := f) hf
  have c := (Nat.card_congr a.toEquiv).symm.trans ca
  have isp : IsPGroup p f.range := IsPGroup.iff_card.mpr ⟨2,c⟩
  have idx : f.range.index = q := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [←cg,←c,f.range.card_mul_index]
  exact ⟨isp.toSylow (by rw [idx];exact fun h => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)),⟨a⟩⟩

theorem different (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (cg : Nat.card G = p^2*q)
    (a : C (p^2) →* G) (b : C p × C p →* G) (ha : Function.Injective a)
    (hb : Function.Injective b) : False := by
  have := Fact.mk hp
  have := Nat.finite_of_card_ne_zero (cg.trans_ne (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero))
  obtain ⟨P,⟨f⟩⟩ := holder hp hq ne cg (card_C _) a ha
  obtain ⟨Q,⟨g⟩⟩ := holder hp hq ne cg (by rw [Nat.card_prod,card_C,sq]) b hb
  let e := (f.trans (Sylow.equiv P Q)).trans g.symm
  let x : C (p^2) := Multiplicative.ofAdd 1
  have pow : (e x)^p = 1 := Prod.ext (pow_C p _) (pow_C p _)
  have dvd := orderOf_dvd_of_pow_eq_one pow
  simp only [MulEquiv.orderOf_eq,x,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one] at dvd
  exact (not_le_of_gt (show p < p^2 by nlinarith [hp.one_lt])) (Nat.le_of_dvd hp.pos dvd)

theorem cross (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ca : Nat.card A = p^2) (cb : Nat.card B = p^2)
    (φ : C q →* MulAut A) (ψ : B →* MulAut (C q)) :
    Nonempty ((A ⋊[φ] C q) ≃* (C q ⋊[ψ] B)) ↔
      φ = 1 ∧ ψ = 1 ∧ Nonempty (A ≃* B) := by
  have c : Nat.card (A ⋊[φ] C q) = p^2*q := by rw [SemidirectProduct.card,ca,card_C]
  have c' : Nat.card (C q ⋊[ψ] B) = p^2*q := by rw [SemidirectProduct.card,cb,card_C,mul_comm]
  constructor
  · rintro ⟨f⟩
    have na : ∃ N : Subgroup (A ⋊[φ] C q), N.Normal ∧ Nat.card N = p^2 :=
      ⟨_,semidirectBaseNormal φ,(Nat.card_congr (MonoidHom.ofInjective
        (inl_injective (φ := φ))).toEquiv).symm.trans ca⟩
    have nb : ∃ N : Subgroup (C q ⋊[ψ] B), N.Normal ∧ Nat.card N = q :=
      ⟨_,semidirectBaseNormal ψ,(Nat.card_congr (MonoidHom.ofInjective
        (inl_injective (φ := ψ))).toEquiv).symm.trans (card_C _)⟩
    have := Fact.mk hp
    have := Nat.finite_of_card_ne_zero (c.trans_ne (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero))
    obtain ⟨P,⟨a⟩⟩ := holder hp hq ne c ca inl inl_injective
    obtain ⟨Q,⟨b⟩⟩ := holder hp hq ne c cb (f.symm.toMonoidHom.comp inr)
      (f.symm.injective.comp inr_injective)
    exact ⟨Classical.byContradiction fun h => semidirect_not_comm h ((both_iff_comm hp hq ne c).mp
      ⟨na,normal_transport f.symm nb⟩),
      Classical.byContradiction fun h => semidirect_not_comm h ((both_iff_comm hp hq ne c').mp
      ⟨normal_transport f na,nb⟩),⟨(a.trans (Sylow.equiv P Q)).trans b.symm⟩⟩
  · rintro ⟨rfl,rfl,⟨e⟩⟩
    exact ⟨((mulEquivProd.trans (e.prodCongr (MulEquiv.refl _))).trans
      (MulEquiv.prodComm)).trans mulEquivProd.symm⟩

theorem second (φ ψ : H →* MulAut (C q)) :
    equivalentActions φ ψ ↔ ∃ b : MulAut H, ∀ h, ψ (b h) = φ h := by
  constructor
  · rintro ⟨a,b,e⟩
    refine ⟨b,fun h => ?_⟩
    rw [(Criterion.compat φ ψ a b).mpr e h]
    apply (IsCyclic.mulAutMulEquiv (C q)).injective
    rw [map_mul,map_mul,map_inv,mul_comm _ (IsCyclic.mulAutMulEquiv _ (φ h)),
      mul_assoc,mul_inv_cancel,mul_one]
  · rintro ⟨b,e⟩
    exact ⟨1,b,fun h n => by rw [e]; rfl⟩


theorem apart (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (φ : C q →* MulAut (C (p^2))) (ψ : C q →* MulAut (C p × C p))
    (σ : C (p^2) →* MulAut (C q)) (τ : C p × C p →* MulAut (C q)) :
    ¬ Nonempty ((C (p^2) ⋊[φ] C q) ≃* ((C p × C p) ⋊[ψ] C q)) ∧
    ¬ Nonempty ((C q ⋊[σ] C (p^2)) ≃* (C q ⋊[τ] (C p × C p))) := by
  constructor
  · rintro ⟨f⟩
    exact different hp hq ne (G := (C p × C p) ⋊[ψ] C q)
      (by rw [SemidirectProduct.card,Nat.card_prod,card_C,card_C,sq])
      (f.toMonoidHom.comp inl) inl (f.injective.comp inl_injective) inl_injective
  · rintro ⟨f⟩
    exact different hp hq ne (G := C q ⋊[τ] (C p × C p))
      (by rw [SemidirectProduct.card,Nat.card_prod,card_C,card_C,sq,mul_comm q])
      (f.toMonoidHom.comp inr) inr (f.injective.comp inr_injective) inr_injective

theorem trivialRuns (A : Type*) [CommGroup A] (q : ℕ) :
    Nonempty ((A ⋊[1] C q) ≃* A × C q) ∧ Nonempty ((C q ⋊[1] A) ≃* A × C q) :=
  ⟨⟨mulEquivProd⟩,⟨mulEquivProd.trans MulEquiv.prodComm⟩⟩

theorem sizes (ca : Nat.card A = p^2) (φ : C q →* MulAut A) (ψ : A →* MulAut (C q)) :
    Nat.card (A ⋊[φ] C q) = p^2*q ∧ Nat.card (C q ⋊[ψ] A) = p^2*q := by
  rw [SemidirectProduct.card,SemidirectProduct.card,ca,card_C,mul_comm q]
  exact ⟨rfl,rfl⟩

theorem certificate :
    (type_of% (@split)) ∧ (type_of% (@same)) ∧ (type_of% (@every)) ∧
    (type_of% (@different)) ∧ (type_of% (@cross)) ∧ (type_of% (@Prime.certificate)) ∧
    (type_of% (@second)) ∧ (type_of% (@Criterion.direct)) ∧ (type_of% (@two_lists)) ∧
    (type_of% (@apart)) ∧ (type_of% (@trivialRuns)) ∧ (type_of% (@sizes)) :=
  ⟨@split,@same,@every,@different,@cross,@Prime.certificate,@second,@Criterion.direct,@two_lists,
    @apart,@trivialRuns,@sizes⟩

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Scheme
