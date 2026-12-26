import Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Change
import Arche.Lessons.Products.OrderPQ

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Faithful

open Arche.Lessons.Products.OrderPQ
open Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1
open Subgroup SemidirectProduct
open scoped SemidirectProduct

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {G H : Type*} [Group G] [Group H]
variable {a b : G} {x y : H} {t u : ℤ}

abbrev C (m : ℕ) := Multiplicative (ZMod m)
abbrev F (i : (ZMod p)ˣ) (hi : orderOf i = 4) :=
  C p ⋊[multiplierAction i hi.dvd] C 4

structure Pair (p : ℕ) (a b : G) (t : ℤ) : Prop where
  size : Nat.card G = 4*p
  oa : orderOf a = p
  ob : orderOf b = 4
  action : b*a*b⁻¹ = a^t

private lemma dis (odd : p ≠ 2) (d : Pair p a b t) :
    Disjoint (zpowers a) (zpowers b) := by
  apply disjoint_of_coprime_natCard
  rw [Nat.card_zpowers,Nat.card_zpowers,d.oa,d.ob]
  exact ((Nat.coprime_primes hp.out Nat.prime_two).mpr odd).pow_right 2

private lemma same (odd : p ≠ 2) (d : Pair p a b t) (e : Pair p x y u)
    (eq : (t : ZMod p) = u) : Nonempty (G ≃* H) := by
  obtain ⟨f,_⟩ := Normal.iso hp.out.pos (by decide : 0 < 4) (d.size.trans (mul_comm _ _))
    d.oa d.ob (dis odd d) d.action (e.size.trans (mul_comm _ _)) e.oa e.ob (dis odd e) e.action
    ((ZMod.intCast_eq_intCast_iff _ _ _).mp eq.symm)
  exact ⟨f⟩

private lemma square (i : (ZMod p)ˣ) (hi : orderOf i = 4) : (i.val)^2 = -1 := by
  have fourth : i^4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hi.dvd
  have eq : (i.val^2)^2 = 1 := by
    rw [← pow_mul,← Units.val_pow_eq_pow_val,fourth]
    rfl
  rcases sq_eq_one_iff.mp eq with a | a
  · have d := orderOf_dvd_of_pow_eq_one (show i^2 = 1 from Units.ext a)
    rw [hi] at d
    omega
  · exact a

private lemma model (i : (ZMod p)ˣ) (hi : orderOf i = 4) (ht : (t : ZMod p) = i.val) :
    ∃ a b : F i hi, Pair p a b t := by
  let c := Multiplicative.ofAdd (1 : ZMod p)
  let d := Multiplicative.ofAdd (1 : ZMod 4)
  refine ⟨inl c,inr d,?_,?_,?_,?_⟩
  · rw [Nat.card_congr (equivProd (φ := multiplierAction i hi.dvd)),Nat.card_prod]
    exact (congrArg₂ Nat.mul (Nat.card_zmod p) (Nat.card_zmod 4)).trans (Nat.mul_comm p 4)
  · rw [orderOf_injective _ inl_injective]
    exact ZMod.addOrderOf_one _
  · rw [orderOf_injective _ inr_injective]
    exact ZMod.addOrderOf_one _
  · rw [← map_inv,← inl_aut,← map_zpow]
    congr 1
    unfold d
    rw [multiplierAction_generator]
    change Multiplicative.ofAdd (i.val * 1) = Multiplicative.ofAdd (t • (1 : ZMod p))
    rw [zsmul_one,mul_one,ht]

def Unique : Prop :=
  ∀ (i j : (ZMod p)ˣ) (hi : orderOf i = 4) (_ : orderOf j = 4),
    p % 4 = 1 → j.val = -i.val →
    ∀ (a b : G) (x y : H) (t u : ℤ),
      Pair p a b t → Pair p x y u → (t : ZMod p) = i.val → (u : ZMod p) = j.val →
      Nonempty (G ≃* H) ∧ Nonempty (G ≃* F i hi) ∧ Nonempty (H ≃* F i hi)

theorem cube : Unique (p := p) (G := G) (H := H) := by
  intro i j hi hj mod neg a b x y t u d e ht hu
  have odd : p ≠ 2 := by omega
  have cong : u ≡ t ^ 3 [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_pow,ht,hu,neg,pow_succ,square i hi,neg_one_mul]
  have change := Change.replacePower hp.out.pos (by decide : 0 < 4)
    (d.size.trans (mul_comm _ _)) d.oa d.ob (dis odd d) d.action
    (by decide : 0 < 3) (by decide)
  obtain ⟨f⟩ := change.2.2.2.2 H x y u (e.size.trans (mul_comm _ _)) e.oa e.ob
    (dis odd e) e.action cong
  obtain ⟨_,_,m⟩ := model i hi ht
  obtain ⟨g⟩ := same odd d m rfl
  exact ⟨⟨f⟩,⟨g⟩,⟨f.symm.trans g⟩⟩

private lemma inversion (i j : (ZMod p)ˣ) (hi : orderOf i = 4) (hj : orderOf j = 4)
    (neg : j.val = -i.val) : Nonempty (F i hi ≃* F j hj) := by
  have inv : i = j⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    apply Units.ext
    rw [Units.val_mul,neg,mul_neg,← sq,square i hi,neg_neg]
    rfl
  let c := Multiplicative.ofAdd (1 : ZMod 4)
  have gen (z : C 4) : z ∈ zpowers c := by
    refine ⟨(z.toAdd.val : ℤ),?_⟩
    change Multiplicative.ofAdd ((z.toAdd.val : ℤ) • (1 : ZMod 4)) = z
    rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  refine ⟨changeActingGroup (MulEquiv.inv (C 4))
    ((MonoidHom.eq_iff_eq_on_generator gen _ _).mpr ?_)⟩
  change multiplierAction i hi.dvd c = multiplierAction j hj.dvd c⁻¹
  unfold c
  rw [map_inv,multiplierAction_generator,multiplierAction_generator,inv,map_inv]

theorem criterion : Unique (p := p) (G := G) (H := H) := by
  intro i j hi hj mod neg a b x y t u d e ht hu
  have odd : p ≠ 2 := by omega
  obtain ⟨_,_,mi⟩ := model i hi ht
  obtain ⟨_,_,mj⟩ := model j hj hu
  obtain ⟨f⟩ := same odd d mi rfl
  obtain ⟨g⟩ := same odd e mj rfl
  obtain ⟨k⟩ := inversion i j hi hj neg
  exact ⟨⟨(f.trans k).trans g.symm⟩,⟨f⟩,⟨g.trans k.symm⟩⟩

private lemma cyclicPair (p : ℕ) [NeZero p] : ∃ a b : C (4*p), Pair p a b 1 := by
  let g := Multiplicative.ofAdd (1 : ZMod (4*p))
  have og : orderOf g = 4*p := ZMod.addOrderOf_one _
  refine ⟨g^4,g^p,Nat.card_zmod _,?_,?_,?_⟩
  · rw [orderOf_pow_of_dvd (by decide : 4 ≠ 0) (by rw [og]; exact dvd_mul_right _ _),og,
      Nat.mul_div_cancel_left _ (by decide)]
  · rw [orderOf_pow_of_dvd (NeZero.ne p) (by rw [og]; exact dvd_mul_left _ _),og,
      Nat.mul_div_cancel _ (NeZero.pos p)]
  · rw [zpow_one,mul_comm (g^p) (g^4), mul_inv_cancel_right]

private lemma dicPair (p : ℕ) [NeZero p] : ∃ a b : QuaternionGroup p, Pair p a b (-1) := by
  let x := QuaternionGroup.a (1 : ZMod (2*p)) (n := p)
  let y := QuaternionGroup.xa (0 : ZMod (2*p)) (n := p)
  have ox : orderOf x = 2*p := QuaternionGroup.orderOf_a_one
  have inv : y * x * y⁻¹ = x⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
    simp [x,y]
  refine ⟨x^2,y,?_,?_,QuaternionGroup.orderOf_xa _,?_⟩
  · rw [Nat.card_eq_fintype_card,QuaternionGroup.card]
  · rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) (by rw [ox]; exact dvd_mul_right _ _),ox,
      Nat.mul_div_cancel_left _ (by decide)]
  · rw [← conj_pow, inv, inv_pow, zpow_neg_one]

theorem exhibit (odd : p ≠ 2) (d : Pair p a b t) :
    ((t : ZMod p) = 1 → Nonempty (G ≃* C (4*p))) ∧
    ((t : ZMod p) = -1 → Nonempty (G ≃* QuaternionGroup p)) ∧
    (p % 4 = 1 → orderOf (t : ZMod p) = 4 →
      ∀ (i : (ZMod p)ˣ) (hi : orderOf i = 4), Nonempty (G ≃* F i hi)) := by
  refine ⟨?_,?_,?_⟩
  · intro ht
    obtain ⟨_,_,m⟩ := cyclicPair p
    exact same odd d m (by simpa using ht)
  · intro ht
    obtain ⟨_,_,m⟩ := dicPair p
    exact same odd d m (by simpa using ht)
  · intro mod ht i hi
    have nz : (t : ZMod p) ≠ 0 := by
      intro h
      have pow := orderOf_dvd_iff_pow_eq_one.mp ht.dvd
      rw [h,zero_pow (by decide : 4 ≠ 0)] at pow
      exact zero_ne_one pow
    let j := Units.mk0 _ nz
    have hj : orderOf j = 4 := orderOf_units.symm.trans ht
    have sq : (j.val)^2 = i.val^2 := (square j hj).trans (square i hi).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq | eq
    · obtain ⟨_,_,m⟩ := model i hi (show (t : ZMod p) = i.val from eq)
      exact same odd d m rfl
    · obtain ⟨u,hu⟩ := ZMod.intCast_surjective i.val
      obtain ⟨x,y,m⟩ := model i hi hu
      exact (cube i j hi hj mod eq x y a b u t m d hu rfl).2.2


end
end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Faithful
