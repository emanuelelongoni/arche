import Mathlib
import Arche.Lessons.Astra.SolvableSchurZassenhaus1.Average

namespace Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Central

open Subgroup
noncomputable section

variable {A G Q : Type*} [Group A] [Group G] [Group Q] (E : GroupExtension A G Q)

/-- An isomorphism of extensions fixes the injected kernel and induces the given
projection on the quotient. Internal multiplication is bijective by IsComplement'. -/
def Claim : Prop :=
  ∃ K : Subgroup G, E.inl.range.IsComplement' K ∧
    (∀ L : Subgroup G, E.inl.range.IsComplement' L → L = K) ∧
    K.Normal ∧ E.inl.range.Normal ∧
    (∀ x ∈ E.inl.range, ∀ y ∈ K, Commute x y) ∧
    (∃ e : G ≃* A × Q, (∀ a, e (E.inl a) = (a,1)) ∧ (∀ g, (e g).2 = E.rightHom g)) ∧
    ∀ g : G, g ∈ K ↔ g ^ Nat.card Q = 1

lemma index : E.inl.range.index = Nat.card Q :=
  Nat.card_congr E.quotientRangeInlEquivRight.toEquiv

lemma card : Nat.card E.inl.range = Nat.card A :=
  (Nat.card_congr (MonoidHom.ofInjective E.inl_injective).toEquiv).symm

lemma compCard {K : Subgroup G} (h : E.inl.range.IsComplement' K) :
    Nat.card K = Nat.card Q := h.symm.index_eq_card.symm.trans (index E)

lemma direct (r : G →* A) (hr : ∀ a, r (E.inl a) = a) :
    ∃ e : G ≃* A × Q, (∀ a, e (E.inl a) = (a,1)) ∧ (∀ g, (e g).2 = E.rightHom g) := by
  let f := r.prod E.rightHom
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one f).mpr
      intro g hg
      have h : g ∈ E.inl.range := by
        rw [E.range_inl_eq_ker_rightHom,MonoidHom.mem_ker]
        exact congrArg Prod.snd hg
      obtain ⟨a,rfl⟩ := h
      have eq : r (E.inl a) = 1 := congrArg Prod.fst hg
      rw [hr] at eq
      rw [eq,map_one]
    · rintro ⟨a,q⟩
      obtain ⟨g,rfl⟩ := E.rightHom_surjective q
      refine ⟨E.inl (a*(r g)⁻¹)*g,Prod.ext ?_ ?_⟩
      · change r _ = a
        rw [map_mul,hr,inv_mul_cancel_right]
      · change E.rightHom _ = E.rightHom g
        rw [map_mul,E.rightHom_inl,one_mul]
  exact ⟨MulEquiv.ofBijective f bij,fun a => Prod.ext (hr a) (E.rightHom_inl a),fun g => rfl⟩

lemma proj {K : Subgroup G} [K.Normal] (h : E.inl.range.IsComplement' K) :
    ∃ r : G →* A, (∀ a, r (E.inl a) = a) ∧ r.ker = K := by
  let j := MonoidHom.ofInjective E.inl_injective
  let e := h.QuotientMulEquiv.trans j.symm
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' K),?_,?_⟩
  · intro a
    exact e.apply_symm_apply a
  · ext g
    change e (QuotientGroup.mk' K g) = 1 ↔ g ∈ K
    rw [map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff g

variable [Finite A] [Finite Q]

include E in
lemma finiteG : Finite G := by
  apply Nat.finite_of_card_ne_zero
  rw [← E.inl.range.card_mul_index,card E,index E]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

omit [Finite A] [Finite Q] in
lemma killed {K : Subgroup G} (h : E.inl.range.IsComplement' K) (g : G) (hg : g ∈ K) :
    g ^ Nat.card Q = 1 := by
  rw [← compCard E h]
  exact congrArg K.subtype (show (⟨g,hg⟩ : K) ^ Nat.card K = 1 from pow_card_eq_one')


variable (z : E.inl.range ≤ center G) (cop : (Nat.card A).Coprime (Nat.card Q))

omit [Finite A] [Finite Q] in
lemma factor {K : Subgroup G} (h : E.inl.range.IsComplement' K) (g : G) :
    ∃ a : A, ∃ k ∈ K, E.inl a * k = g := by
  obtain ⟨⟨⟨_,a,ha⟩,k⟩,eq⟩ := (isComplement_iff_bijective E.inl.range K).mp h |>.2 g
  exact ⟨a,k,k.property,by rw [ha]; exact eq⟩

include z in
omit [Finite A] [Finite Q] in
lemma commute {x : G} (hx : x ∈ E.inl.range) (g : G) : Commute x g :=
  (mem_center_iff.mp (z hx) g).symm

include z in
omit [Finite A] [Finite Q] in
lemma normal {K : Subgroup G} (h : E.inl.range.IsComplement' K) : K.Normal := by
  constructor
  intro k hk g
  obtain ⟨a,l,hl,rfl⟩ := factor E h g
  have c := commute E z (show E.inl a ∈ E.inl.range from ⟨a,rfl⟩) (l*k*l⁻¹)
  rw [mul_inv_rev,show E.inl a*l*k*(l⁻¹*(E.inl a)⁻¹) =
    E.inl a*(l*k*l⁻¹)*(E.inl a)⁻¹ by group,c.eq,mul_inv_cancel_right]
  exact K.mul_mem (K.mul_mem hl hk) (K.inv_mem hl)

/- For the trivial action the derivation law is precisely the homomorphism law. -/
include cop in
omit [Finite A] [Finite Q] in
lemma zeroDerivation (f : Q →* A) (q : Q) : f q = 1 := by
  have eq : f q ^ Nat.card Q = 1 := by rw [← map_pow,pow_card_eq_one',map_one]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_natCard _) (orderOf_dvd_of_pow_eq_one eq))

/- In the splitting coordinates determined by K, a second complement L is the
graph of its first coordinate over Q. This is the derivation for the trivial action. -/
include cop in
lemma graph {K : Subgroup G} (h : E.inl.range.IsComplement' K) (r : G →* A)
    (hr : r.ker = K) (L : Subgroup G) (hL : E.inl.range.IsComplement' L) : L = K := by
  have := finiteG E
  let s := E.quotientRangeInlEquivRight.symm.trans hL.symm.QuotientMulEquiv
  let d := r.comp (L.subtype.comp s.toMonoidHom)
  apply Subgroup.eq_of_le_of_card_ge _ (by rw [compCard E h,compCard E hL])
  intro l hl
  obtain ⟨q,hq⟩ := s.surjective ⟨l,hl⟩
  rw [← hr,MonoidHom.mem_ker]
  have e : r (s q) = 1 := zeroDerivation cop d q
  rw [hq] at e
  exact e

include z cop in
theorem split : Claim E := by
  have := finiteG E
  have : IsMulCommutative E.inl.range :=
    le_centralizer_iff_isMulCommutative.mp fun g hg => mem_centralizer_iff.mpr
      fun k _ => (commute E z hg k).eq.symm
  obtain ⟨K,h⟩ := (Arche.Lessons.Astra.SolvableSchurZassenhaus1.Average.certificate
    E.inl.range (by rw [card E,index E]; exact cop)).1
  have hn := normal E z h
  obtain ⟨r,hr,ker⟩ := proj E h
  refine ⟨K,h,graph E cop h r ker,hn,E.normal_inl_range,
    fun _ hx y _ => commute E z hx y,direct E r hr,fun g => ⟨killed E h g,?_⟩⟩
  intro hg
  obtain ⟨a,k,hk,rfl⟩ := factor E h g
  rw [(commute E z (show E.inl a ∈ E.inl.range from ⟨a,rfl⟩) k).mul_pow,killed E h k hk,mul_one,
    ← map_pow,← map_one E.inl,E.inl_injective.eq_iff] at hg
  have eq : a = 1 := cop.pow_left_bijective.1 (hg.trans (one_pow _).symm)
  rwa [eq,map_one,one_mul]


include z in
lemma powerTransfer : ∃ V : G →* E.inl.range, ∀ g, (V g : G) = g ^ Nat.card Q := by
  have := finiteG E
  let inst : CommGroup E.inl.range := { (inferInstance : Group E.inl.range) with mul_comm := fun a b => Subtype.ext (commute E z a.property b).eq }
  refine ⟨MonoidHom.transfer (H := E.inl.range) (A := ↥E.inl.range) (MonoidHom.id E.inl.range),fun g => ?_⟩
  have key : ∀ (k : ℕ) (y : G), y⁻¹ * g^k * y ∈ E.inl.range →
      y⁻¹ * g^k * y = g^k := by
    intro k y hy
    have e := (commute E z hy y).eq
    exact mul_right_cancel (e.trans (by group))
  rw [MonoidHom.transfer_eq_pow _ _ key,← index E]
  rfl

omit [Finite A] [Finite Q] in
lemma kerComp (r : G →* A) (hr : ∀ a, r (E.inl a) = a) :
    E.inl.range.IsComplement' r.ker := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨a,rfl⟩ h
    rw [MonoidHom.mem_ker,hr] at h
    rw [h,map_one]
  · apply Set.eq_univ_of_forall
    intro g
    refine ⟨E.inl (r g),⟨_,rfl⟩,(E.inl (r g))⁻¹*g,?_,mul_inv_cancel_left _ _⟩
    change r _ = 1
    rw [map_mul,map_inv,hr,inv_mul_cancel]

include z cop in
theorem transfer : Claim E := by
  have := finiteG E
  obtain ⟨V,hV⟩ := powerTransfer E z
  let j := MonoidHom.ofInjective E.inl_injective
  let u : A →* A := (j.symm.toMonoidHom.comp V).comp E.inl
  have hu (a : A) : u a = a ^ Nat.card Q := by
    change j.symm (V (E.inl a)) = _
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext ((hV _).trans (map_pow E.inl a _).symm)
  let v := (MulEquiv.ofBijective u (by
    rw [show ⇑u = (fun a => a ^ Nat.card Q) from funext hu]
    exact cop.pow_left_bijective)).symm
  let r := v.toMonoidHom.comp (j.symm.toMonoidHom.comp V)
  have hr (a : A) : r (E.inl a) = a := v.apply_symm_apply a
  have hk := kerComp E r hr
  have mem (g : G) : g ∈ r.ker ↔ g ^ Nat.card Q = 1 := by
    change v (j.symm (V g)) = 1 ↔ _
    rw [map_eq_one_iff v v.injective,map_eq_one_iff j.symm j.symm.injective,
      Subtype.ext_iff,hV]
    rfl
  refine ⟨r.ker,hk,?_,r.normal_ker,E.normal_inl_range,
    fun _ hx y _ => commute E z hx y,direct E r hr,mem⟩
  intro L hL
  apply Subgroup.eq_of_le_of_card_ge _ (by rw [compCard E hk,compCard E hL])
  exact fun g hg => (mem g).mpr (killed E hL g hg)

end
end Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Central
