import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Count
import Arche.Lessons.Classification.SplitData
namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Klein
open Subgroup Equiv Arche.Lessons.Classification.SplitData
variable {G : Type*} [Group G]

private lemma klein (hG : Nat.card G = 4) (κ : MulAut G) (hk : orderOf κ = 3) :
    IsKleinFour G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have nc : ¬ IsCyclic G := by
    intro _
    have hd := orderOf_dvd_natCard κ
    rw [hk,IsCyclic.card_mulAut,hG] at hd
    exact (by decide : ¬ 3 ∣ Nat.totient 4) hd
  refine ⟨hG,(Monoid.exponent_eq_prime_iff Nat.prime_two).mpr ?_⟩
  intro x hx
  have d := orderOf_dvd_natCard x
  rw [hG] at d
  have ne : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  have small : orderOf x ≠ 4 := by
    intro eq
    apply nc
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,Subgroup.eq_top_of_card_eq _
      (by rw [Nat.card_zpowers,eq,hG])⟩
  have le := Nat.le_of_dvd (by decide) d
  interval_cases orderOf x <;> omega

private def rotate : Fin 4 → Fin 4 := ![0,2,3,1]

private lemma cycle (hG : Nat.card G = 4) (κ : MulAut G) (x : G)
    (hm : κ x ≠ x) (hc : κ (κ (κ x)) = x) :
    ∃ e : Fin 4 ≃ G, e 0 = 1 ∧ e 1 = x ∧ ∀ i, κ (e i) = e (rotate i) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hx : x ≠ 1 := by rintro rfl; exact hm (map_one _)
  have hy := (κ.map_ne_one_iff).mpr hx
  have hz := (κ.map_ne_one_iff).mpr hy
  have hzy := κ.injective.ne hm
  have hzx : κ (κ x) ≠ x := by
    intro h
    exact hm ((congrArg κ h).symm.trans hc)
  let e : Fin 4 → G := ![1,x,κ x,κ (κ x)]
  have hi : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e,hx,hx.symm,hy,hy.symm,hz,hz.symm,hzy,hzy.symm,hzx,hzx.symm,hm,hm.symm]
  have b := (Nat.bijective_iff_injective_and_card e).mpr ⟨hi,(Nat.card_fin _).trans hG.symm⟩
  refine ⟨Equiv.ofBijective _ b,rfl,rfl,fun i => ?_⟩
  change κ (e i) = e (rotate i)
  fin_cases i <;> simp [e,rotate,hc]

private lemma matchActions {K : Type*} [Group K] [IsKleinFour G] [IsKleinFour K]
    (κ : MulAut G) (κ' : MulAut K) (x : G) (y : K)
    (hm : κ x ≠ x) (hc : κ (κ (κ x)) = x) (hm' : κ' y ≠ y) (hc' : κ' (κ' (κ' y)) = y) :
    ∃ φ : G ≃* K, φ x = y ∧ ∀ v, φ (κ v) = κ' (φ v) := by
  obtain ⟨e,h0,h1,h⟩ := cycle IsKleinFour.card_four κ x hm hc
  obtain ⟨d,d0,d1,hd⟩ := cycle IsKleinFour.card_four κ' y hm' hc'
  let φ := IsKleinFour.mulEquiv (e.symm.trans d) (by simp [← h0,d0])
  have he (i) : φ (e i) = d i := congrArg d (e.symm_apply_apply i)
  refine ⟨φ,by rw [← h1,he,d1],fun v => ?_⟩
  obtain ⟨i,rfl⟩ := e.surjective v
  rw [h,he,he,hd]

private lemma cover {N H : Subgroup G} (hs : N.IsComplement' H) (g : G) :
    ∃ n : N, ∃ h : H, (n : G) * h = g := by
  obtain ⟨⟨n,h⟩,e⟩ := hs.2 g
  exact ⟨n,h,e⟩

private lemma nontrivialAction (N : Subgroup G) [N.Normal] (a : G)
    (hs : N.IsComplement' (zpowers a)) (hn : ¬ (zpowers a).Normal) :
    ∃ x : N, MulAut.conjNormal a x ≠ x := by
  by_contra! h
  apply hn
  constructor
  intro n hmem g
  obtain ⟨v,k,rfl⟩ := cover hs g
  have hv : Commute a (v : G) := by
    have he : a * (v : G) * a⁻¹ = v := congrArg Subtype.val (h v)
    exact (mul_inv_eq_iff_eq_mul.mp he)
  have hkn : (k : G) * n * (k : G)⁻¹ ∈ zpowers a :=
    (zpowers a).mul_mem ((zpowers a).mul_mem k.property hmem) ((zpowers a).inv_mem k.property)
  obtain ⟨z,hz⟩ := mem_zpowers_iff.mp hkn
  rw [show (v : G) * k * n * ((v : G) * k)⁻¹ =
    (v : G) * ((k : G) * n * (k : G)⁻¹) * (v : G)⁻¹ by group,
    ← hz, (hv.symm.zpow_right z).mul_inv_cancel]
  exact ⟨z,rfl⟩

local notation "A" => alternatingGroup (Fin 4)
local notation "K" => alternatingGroup.kleinFour (Fin 4)
private def c : A := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩
private def p : A := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
private def q : A := ⟨swap 1 2 * swap 0 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
private def r : A := ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.mpr (by decide)⟩

private def gen (a : G) : zpowers a := ⟨a,mem_zpowers _⟩
private lemma generates (a : G) (x : zpowers a) : x ∈ zpowers (gen a) := by
  obtain ⟨z,hz⟩ := x.property
  exact ⟨z,Subtype.ext (by simpa [gen] using hz)⟩

set_option maxHeartbeats 600000 in
private lemma identify (N : Subgroup G) [N.Normal] [IsKleinFour N] (a : G) (ha : orderOf a = 3)
    (hs : N.IsComplement' (zpowers a)) (x : N) (hm : MulAut.conjNormal a x ≠ x) :
    Nonempty (G ≃* A) := by
  have four : Nat.card (Fin 4) = 4 := Nat.card_fin _
  have hk : IsKleinFour K := alternatingGroup.kleinFour_isKleinFour four
  have hn : (K).Normal := alternatingGroup.normal_kleinFour four
  have hc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
  have hs' : (K).IsComplement' (zpowers c) := by
    apply isComplement'_of_coprime
    · rw [hk.card_four,Nat.card_zpowers,hc,nat_card_alternatingGroup,four]; decide
    · rw [hk.card_four,Nat.card_zpowers,hc]; decide
  have hp : p ∈ K := by
    apply Subgroup.subset_closure
    exact (alternatingGroup.mem_kleinFour_of_order_two_pow four
      p.property (n := 1) (orderOf_dvd_of_pow_eq_one (by decide))).resolve_left
        (fun h => (by decide : p.val ≠ 1) (Perm.cycleType_eq_zero.mp h))
  let y : K := ⟨p,hp⟩
  let κ : MulAut N := MulAut.conjNormal a
  let κ' : MulAut K := MulAut.conjNormal c
  have h3 : κ ^ 3 = 1 := by
    unfold κ
    rw [← map_pow,← ha,pow_orderOf_eq_one,map_one]
  have hx : κ (κ (κ x)) = x := by
    change (κ * κ * κ) x = x
    rw [← sq,← pow_succ,h3]; rfl
  have hy : κ' y ≠ y := by
    have hq : c * p * c⁻¹ = q := by decide
    exact fun he => (by decide : q ≠ p) (hq.symm.trans (congrArg Subtype.val he))
  have hy3 : κ' (κ' (κ' y)) = y := by
    apply Subtype.ext
    change c * (c * (c * p * c⁻¹) * c⁻¹) * c⁻¹ = p
    rw [show c * p * c⁻¹ = q by decide,show c * q * c⁻¹ = r by decide]
    decide
  obtain ⟨φ,_,hφ⟩ := matchActions κ κ' x y hm hx hy hy3
  have he : orderOf (gen a) = orderOf (gen c) := by
    rw [← Subgroup.orderOf_coe,← Subgroup.orderOf_coe (gen c)]
    exact ha.trans hc.symm
  let ψ := mulEquivOfOrderOfEq (generates a) (generates c) he
  have hψ : ψ (gen a) = gen c := mulEquivOfOrderOfEq_apply_gen _ _ _
  obtain ⟨_,make,test⟩ := forcedMultiplication N (zpowers a) K (zpowers c)
    hs.disjoint.eq_bot hs'.disjoint.eq_bot (cover hs) (cover hs') φ ψ
  suffices ∃ F : G ≃* A, ∀ (n : N) (h : zpowers a),
      F ((n : G) * h) = (φ n : A) * ψ h from ⟨this.choose⟩
  apply make
  apply test Set.univ {gen a} (by simp)
  · rw [← zpowers_eq_closure]
    exact top_unique fun v _ => generates a v
  · intro v _ t ht
    obtain rfl := Set.mem_singleton_iff.mp ht
    rw [hψ]
    exact hφ v

private lemma build (hG : Nat.card G = 12) (h4 : Nat.card (Sylow 3 G) = 4)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 4) :
    IsKleinFour N ∧ Nonempty (G ≃* A) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; decide)
  have ht : Nat.card (zpowers a) = 3 := (Nat.card_zpowers a).trans ha
  have hs : N.IsComplement' (zpowers a) := by
    apply isComplement'_of_coprime
    · rw [hN,ht,hG]
    · rw [hN,ht]; decide
  have notNormal : ¬ (zpowers a).Normal := by
    intro h
    obtain ⟨P,hP⟩ := Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared.memSome
      (p := 3) (k := 1) (g := a) (by simpa using ha)
    have he : zpowers a = P.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hP) ((Count.card3 hG P).trans ht.symm).le
    rw [he] at h
    let _ := P.unique_of_normal h
    have h1 : Nat.card (Sylow 3 G) = 1 := Nat.card_unique
    omega
  obtain ⟨x,hx⟩ := nontrivialAction N a hs notNormal
  have ho : orderOf (MulAut.conjNormal a : MulAut N) = 3 := by
    apply orderOf_eq_prime
    · rw [← map_pow,← ha,pow_orderOf_eq_one,map_one]
    · intro e; exact hx (DFunLike.congr_fun e x)
  have hk := klein hN _ ho
  exact ⟨hk,identify N a ha hs x hx⟩

theorem v4_by_c3 (hG : Nat.card G = 12) :
    (Nat.card (Sylow 3 G) = 1 ∧ ∀ P : Sylow 3 G, P.toSubgroup.Normal) ∨
    (Nat.card (Sylow 3 G) = 4 ∧ Nat.card {x : G // orderOf x = 3} = 8 ∧
      Nat.card (Sylow 2 G) = 1 ∧ (∀ V : Sylow 2 G, V.toSubgroup.Normal ∧
        Nat.card V = 4 ∧ (∀ x : G, x ∈ V ↔ orderOf x ≠ 3) ∧ IsKleinFour V) ∧
      Nonempty (G ≃* A)) := by
  rcases Count.count hG with h|⟨hf,he,h2,hV⟩
  · exact Or.inl h
  have key (V : Sylow 2 G) : IsKleinFour V ∧ Nonempty (G ≃* A) := by
    have hn := (hV V).1
    exact build hG hf V.toSubgroup (hV V).2.1
  obtain ⟨W⟩ := Sylow.nonempty (p := 2) (G := G)
  exact Or.inr ⟨hf,he,h2,fun V =>
    ⟨(hV V).1,(hV V).2.1,(hV V).2.2,(key V).1⟩,(key W).2⟩

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Klein
