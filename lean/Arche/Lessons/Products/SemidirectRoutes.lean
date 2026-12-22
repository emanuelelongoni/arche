import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.QuotientGroup.Basic

open scoped Pointwise
namespace Arche.Lessons.Products.SemidirectRoutes

variable {G : Type*} [Group G] (N H : Subgroup G)

-- Local fibre calculation adapted from Cosets.SubgroupProducts.
private theorem productEqualityThroughOverlap {H K : Subgroup G} (h h' : H) (k k' : K) :
    (h : G) * k = (h' : G) * k' ↔
      ∃ x : ↥(H ⊓ K), (h' : G) = h * x ∧ (k' : G) = (x : G)⁻¹ * k := by
  constructor
  · intro eq
    let x := (h : G)⁻¹ * h'
    have hmem : x ∈ H := H.mul_mem (H.inv_mem h.property) h'.property
    have e : (k : G) * (k' : G)⁻¹ = x := calc
      (k : G) * (k' : G)⁻¹ = (h : G)⁻¹ * (h * k) * (k' : G)⁻¹ := by simp
      _ = x := by rw [eq]; simp [x, mul_assoc]
    have kmem : x ∈ K := e ▸ K.mul_mem k.property (K.inv_mem k'.property)
    refine ⟨⟨x, hmem, kmem⟩, ?_, ?_⟩
    · change (h' : G) = h * ((h : G)⁻¹ * h')
      rw [mul_inv_cancel_left]
    · change (k' : G) = x⁻¹ * k
      rw [← e, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨x, hx, hk⟩
    rw [hx, hk, mul_assoc (h : G), mul_inv_cancel_left]

private def pairProduct (H K : Subgroup G) (hk : H × K) :
    ((H : Set G) * (K : Set G) : Set G) :=
  ⟨(hk.1 : G) * hk.2, Set.mul_mem_mul hk.1.property hk.2.property⟩

private noncomputable def productFibreByOverlap (H K : Subgroup G) (h : H) (k : K) :
    (H ⊓ K : Subgroup G) ≃ {hk : H × K // pairProduct H K hk = pairProduct H K (h, k)} := by
  let transform (x : ↥(H ⊓ K)) : {hk : H × K // pairProduct H K hk = pairProduct H K (h, k)} :=
    ⟨(⟨(h : G) * x, H.mul_mem h.property x.property.1⟩,
      ⟨(x : G)⁻¹ * k, K.mul_mem (K.inv_mem x.property.2) k.property⟩),
      Subtype.ext (by simp [pairProduct, mul_assoc])⟩
  apply Equiv.ofBijective transform
  constructor
  · intro x y heq
    have one : (h : G) * x = (h : G) * y :=
      congrArg (fun q : {hk : H × K // pairProduct H K hk = pairProduct H K (h, k)} =>
        (q.val.1 : G)) heq
    exact Subtype.ext (mul_left_cancel one)
  · intro y
    have eq : (h : G) * k = (y.val.1 : G) * y.val.2 :=
      (congrArg (fun z : ((H : Set G) * (K : Set G) : Set G) => z.val) y.property).symm
    obtain ⟨x, hx, hk⟩ := (productEqualityThroughOverlap h y.val.1 k y.val.2).mp eq
    exact ⟨x, Subtype.ext (Prod.ext (Subtype.ext hx.symm) (Subtype.ext hk.symm))⟩

private theorem productCountByMultiplicationFibres (H K : Subgroup G) [Finite H] [Finite K] :
    Nat.card H * Nat.card K = ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) := by
  classical
  let S := (H : Set G) * (K : Set G)
  have onto : Function.Surjective (pairProduct H K) := by
    intro x
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp x.property
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), Subtype.ext eq⟩
  let : Finite S := Finite.of_surjective (pairProduct H K) onto
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (H × K) := Fintype.ofFinite _
  have fibre (x : S) : Nat.card {p : H × K // pairProduct H K p = x} =
      Nat.card (H ⊓ K : Subgroup G) := by
    obtain ⟨⟨h, k⟩, rfl⟩ := onto x
    exact Nat.card_congr (productFibreByOverlap H K h k).symm
  have count : Nat.card H * Nat.card K = S.ncard * Nat.card (H ⊓ K : Subgroup G) := by
    change Nat.card H * Nat.card K = Nat.card S * Nat.card (H ⊓ K : Subgroup G)
    rw [← Nat.card_prod, Nat.card_congr (Equiv.sigmaFiberEquiv (pairProduct H K)).symm]
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, fibre, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl
  exact count

def internalFactorises : Prop := ∀ g : G, ∃ n : N, ∃ h : H, (n : G) * (h : G) = g

def internalPairProduct (p : N × H) : G := p.1.val * p.2.val

private theorem uniquePair : Function.Injective (internalPairProduct N H) ↔ N ⊓ H = ⊥ := by
  refine ⟨?_, fun d => Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr d)⟩
  intro inj
  apply bot_unique
  intro x hx
  have eq := inj (a₁ := (⟨x,hx.1⟩,1)) (a₂ := (1,⟨x,hx.2⟩))
    (show x * 1 = 1 * x by simp)
  exact Subgroup.mem_bot.mpr (congrArg (fun p : N × H => p.1.val) eq)

theorem internalFactorisesIffFullProduct :
    internalFactorises N H ↔ (N : Set G) * (H : Set G) = Set.univ := by
  constructor
  · intro full
    ext g
    simp only [Set.mem_univ, iff_true]
    obtain ⟨n,h,eq⟩ := full g
    exact Set.mem_mul.mpr ⟨n,n.property,h,h.property,eq⟩
  · intro full g
    have mem : g ∈ (N : Set G) * (H : Set G) := full ▸ Set.mem_univ g
    obtain ⟨n,hn,h,hh,eq⟩ := Set.mem_mul.mp mem
    exact ⟨⟨n,hn⟩,⟨h,hh⟩,eq⟩

theorem internalPairProductSurjective :
    Function.Surjective (internalPairProduct N H) ↔ internalFactorises N H := by
  exact ⟨fun onto g => by obtain ⟨⟨n,h⟩,eq⟩ := onto g; exact ⟨n,h,eq⟩,
    fun full g => by obtain ⟨n,h,eq⟩ := full g; exact ⟨(n,h),eq⟩⟩

def internalFiniteCriterion : Prop :=
  (N ⊓ H = ⊥ → Nat.card N * Nat.card H = Nat.card G → internalFactorises N H) ∧
  (internalFactorises N H → Nat.card N * Nat.card H = Nat.card G → N ⊓ H = ⊥) ∧
  (N ⊓ H = ⊥ → internalFactorises N H → Nat.card N * Nat.card H = Nat.card G)

theorem internalFiniteCriterionByCounting [Finite G] : internalFiniteCriterion N H := by
  -- s1 product formula, then s2, s3, s4 in order
  have count := productCountByMultiplicationFibres N H
  refine ⟨?_,?_,?_⟩
  · intro meet size
    rw [size, meet, Subgroup.card_bot, mul_one] at count
    apply (internalFactorisesIffFullProduct N H).mpr
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, ← count]
  · intro full size
    have whole := (internalFactorisesIffFullProduct N H).mp full
    rw [size, whole, Set.ncard_univ, ← mul_one (Nat.card G)] at count
    have positive : 0 < Nat.card G := Nat.card_pos
    apply (Subgroup.eq_bot_iff_card _).mpr
    exact (Nat.eq_of_mul_eq_mul_left positive (by simpa only [mul_one] using count.symm))
  · intro meet full
    rw [(internalFactorisesIffFullProduct N H).mp full, Set.ncard_univ, meet, Subgroup.card_bot,
      mul_one] at count
    exact count

theorem internalFiniteCriterionByMap [Finite G] : internalFiniteCriterion N H := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (N × H) := Fintype.ofFinite _
  -- s1 translate each condition, then s2, s3, s4 in order
  let f := internalPairProduct N H
  have equalSize : Nat.card N * Nat.card H = Nat.card G ↔
      Fintype.card (N × H) = Fintype.card G := by
    rw [← Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine ⟨?_,?_,?_⟩
  · intro meet size
    apply (internalPairProductSurjective N H).mp
    exact ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨(uniquePair N H).mpr meet,equalSize.mp size⟩).2
  · intro full size
    apply (uniquePair N H).mp
    exact ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨(internalPairProductSurjective N H).mpr full,equalSize.mp size⟩).1
  · intro meet full
    apply equalSize.mpr
    exact Fintype.card_congr (Equiv.ofBijective f
      ⟨(uniquePair N H).mpr meet,(internalPairProductSurjective N H).mpr full⟩)

theorem internalTrivialMeetOfCoprime [Finite G] (cop : (Nat.card N).Coprime (Nat.card H)) :
    N ⊓ H = ⊥ := by
  have divides := Nat.dvd_gcd (Subgroup.card_dvd_of_le (inf_le_left : N ⊓ H ≤ N))
    (Subgroup.card_dvd_of_le (inf_le_right : N ⊓ H ≤ H))
  rw [cop.gcd_eq_one] at divides
  exact (Subgroup.eq_bot_iff_card _).mpr (Nat.dvd_one.mp divides)


def two : Prop :=
  (N ⊓ H = ⊥ ∧ internalFactorises N H) ∨
  (N ⊓ H = ⊥ ∧ Nat.card N * Nat.card H = Nat.card G) ∨
  (internalFactorises N H ∧ Nat.card N * Nat.card H = Nat.card G)

def decomposition : Prop := N.Normal ∧ N ⊓ H = ⊥ ∧ internalFactorises N H

-- s5 in both routes
private theorem assemble (r : internalFiniteCriterion N H) (normal : N.Normal)
    (t : two N H) : decomposition N H := by
  rcases t with ab | ⟨a,c⟩ | ⟨b,c⟩
  · exact ⟨normal,ab⟩
  · exact ⟨normal,a,r.1 a c⟩
  · exact ⟨normal,r.2.1 b c,b⟩

theorem byMap [Finite G] : internalFiniteCriterion N H ∧
    (N.Normal → two N H → decomposition N H) :=
  ⟨internalFiniteCriterionByMap N H, assemble N H (internalFiniteCriterionByMap N H)⟩

-- Normality is assumed only where the decomposition is concluded.
theorem byCounting [Finite G] : internalFiniteCriterion N H ∧
    (N.Normal → two N H → decomposition N H) ∧
    ((Nat.card N).Coprime (Nat.card H) → N ⊓ H = ⊥ ∧
      (N.Normal → Nat.card N * Nat.card H = Nat.card G → decomposition N H)) := by
  have r := internalFiniteCriterionByCounting N H
  have s5 := assemble N H r
  refine ⟨r,s5,fun cop => ?_⟩
  have s6 := internalTrivialMeetOfCoprime N H cop
  exact ⟨s6,fun normal c => s5 normal (.inr (.inl ⟨s6,c⟩))⟩

variable [N.Normal]

def projection : Prop := ∃ p : G →* H,
    (∀ n : N, ∀ h : H, p (n.val * h.val) = h) ∧ Function.Surjective p ∧
    (∀ h : H, p h.val = h) ∧ p.ker = N

def copy : Prop := ∃ e : H ≃* G ⧸ N, ∀ h : H, e h = QuotientGroup.mk' N h.val

theorem byProjection (full : internalFactorises N H) (meet : N ⊓ H = ⊥) :
    projection N H ∧ copy N H := by
  -- s1
  let e := Equiv.ofBijective (internalPairProduct N H)
    ⟨(uniquePair N H).mpr meet,(internalPairProductSurjective N H).mpr full⟩
  let f (g : G) := (e.symm g).2
  have rule (n : N) (h : H) : f (n.val * h.val) = h :=
    congrArg Prod.snd (e.symm_apply_apply (n,h))
  -- s2
  let p : G →* H := {
    toFun := f
    map_one' := by simpa using rule 1 1
    map_mul' := by
      intro x y
      obtain ⟨n,h,rfl⟩ := full x
      obtain ⟨m,k,rfl⟩ := full y
      let l : N := n * ⟨h.val * m.val * h.val⁻¹, ‹N.Normal›.conj_mem _ m.property _⟩
      have twist : n.val * h.val * (m.val * k.val) = l.val * (h*k).val := by
        simp [l,mul_assoc]
      rw [twist,rule,rule,rule] }
  -- s3
  have fixes (h : H) : p h.val = h := by simpa [p] using rule 1 h
  have onto : Function.Surjective p := fun h => ⟨_,fixes h⟩
  have ker : p.ker = N := by
    ext x
    constructor
    · obtain ⟨n,h,rfl⟩ := full x
      change f (n.val * h.val) = 1 → _
      rw [rule]
      rintro rfl
      simp
    · intro hx
      change f x = 1
      simpa using rule ⟨x,hx⟩ 1
  -- s4
  let iso := (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p onto)
  exact ⟨⟨p,rule,onto,fixes,ker⟩,iso.symm,fun h => iso.symm_apply_eq.mpr (fixes h).symm⟩

-- s2 of the second-isomorphism route, also used for s5
private theorem diamond (full : internalFactorises N H) (meet : N ⊓ H = ⊥) : copy N H := by
  have trivial : N.subgroupOf H = ⊥ := by
    apply bot_unique
    intro h hm
    have both : h.val ∈ N ⊓ H := ⟨hm,h.property⟩
    rw [meet, Subgroup.mem_bot] at both
    exact Subgroup.mem_bot.mpr (Subtype.ext both)
  let L := H ⊔ N
  let q := (QuotientGroup.mk' N).comp L.subtype
  have onto : Function.Surjective q := by
    intro z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨n,h,rfl⟩ := full g
    exact ⟨⟨_,L.mul_mem (Subgroup.mem_sup_right n.property)
      (Subgroup.mem_sup_left h.property)⟩,rfl⟩
  have ker : q.ker = N.subgroupOf L := by
    ext x
    exact QuotientGroup.eq_one_iff x.val
  let ambient := (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q onto)
  let iso := QuotientGroup.quotientBot.symm.trans
    ((QuotientGroup.quotientMulEquivOfEq trivial.symm).trans
      ((QuotientGroup.quotientInfEquivProdNormalQuotient H N).trans ambient))
  exact ⟨iso,fun _ => rfl⟩

theorem bySecondIso (full : internalFactorises N H) (meet : N ⊓ H = ⊥) :
    (∀ g : G, ∃! p : N × H, internalPairProduct N H p = g) ∧
    (∀ g : G, ∃! p : H × N, internalPairProduct H N p = g) ∧
    (∀ n : N, ∀ h : H, ∀ k : H, ∀ m : N, n.val * h.val = k.val * m.val →
      k = h ∧ m.val = h.val⁻¹ * n.val * h.val) ∧
    copy N H ∧ (∀ z : G ⧸ N, ∃! h : H, QuotientGroup.mk' N h.val = z) ∧
    projection N H ∧
    (∀ K : Subgroup G, internalFactorises N K → N ⊓ K = ⊥ →
      copy N K ∧ Nonempty (K ≃* H)) := by
  -- s1
  have forward : Function.Bijective (internalPairProduct N H) :=
    ⟨(uniquePair N H).mpr meet,(internalPairProductSurjective N H).mpr full⟩
  let moved (n : N) (h : H) : N := ⟨h.val⁻¹ * n.val * h.val, by
    simpa only [inv_inv] using ‹N.Normal›.conj_mem _ n.property h.val⁻¹⟩
  have swap (n : N) (h : H) : internalPairProduct H N (h,moved n h) = n.val * h.val := by
    simp [internalPairProduct,moved,← mul_assoc]
  have backward : Function.Bijective (internalPairProduct H N) := by
    refine ⟨(uniquePair H N).mpr ((inf_comm H N).trans meet),?_⟩
    intro g
    obtain ⟨n,h,rfl⟩ := full g
    exact ⟨_,swap n h⟩
  refine ⟨forward.existsUnique,backward.existsUnique,?_,?_⟩
  · intro n h k m eq
    have same : (k,m) = (h,moved n h) := backward.1 (eq.symm.trans (swap n h).symm)
    exact ⟨congrArg Prod.fst same,congrArg (fun p : H × N => p.2.val) same⟩
  -- s2
  obtain ⟨e,rep⟩ := diamond N H full meet
  refine ⟨⟨e,rep⟩,?_,?_,?_⟩
  · -- s3
    intro z
    simpa only [rep] using e.bijective.existsUnique z
  · -- s4
    let q := QuotientGroup.mk' N
    let p := e.symm.toMonoidHom.comp q
    have fixes (h : H) : p h.val = h := by
      change e.symm (QuotientGroup.mk' N h.val) = h
      rw [← rep,e.symm_apply_apply]
    refine ⟨p,?_,fun h => ⟨_,fixes h⟩,fixes,?_⟩
    · intro n h
      have zero : q n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      change e.symm (q (n.val * h.val)) = h
      rw [map_mul,zero,one_mul]
      exact fixes h
    · ext g
      change e.symm (q g) = 1 ↔ g ∈ N
      rw [e.symm_apply_eq,map_one]
      exact QuotientGroup.eq_one_iff g
  · -- s5
    intro K fac dis
    obtain ⟨d,r⟩ := diamond N K fac dis
    exact ⟨⟨d,r⟩,⟨d.trans e.symm⟩⟩

#print axioms byCounting
#print axioms byMap
#print axioms byProjection
#print axioms bySecondIso

end Arche.Lessons.Products.SemidirectRoutes
