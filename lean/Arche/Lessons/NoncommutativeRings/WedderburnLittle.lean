import Mathlib
namespace Arche.Lessons.NoncommutativeRings.WedderburnLittle
namespace TensorLemma
open TensorProduct
noncomputable section
variable {K A B ι : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
  [DecidableEq ι] (e : Module.Basis ι K B)
local notation "T" => A ⊗[K] B
local notation "E" => (equivFinsuppOfBasisRight (M := A) e)

lemma left (a : A) (z : T) (i : ι) :
    E ((a ⊗ₜ[K] (1:B))*z) i = a * E z i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [mul_add,hx,hy]

lemma right (a : A) (z : T) (i : ι) :
    E (z*(a ⊗ₜ[K] (1:B))) i = E z i * a := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [add_mul,hx,hy]

variable [Algebra.IsCentral K A]
include e in
lemma collapse (z : T) (h : ∀ a : A, (a ⊗ₜ[K] (1:B))*z = z*(a ⊗ₜ[K] (1:B))) :
    ∃ b : B, z = (1:A) ⊗ₜ[K] b := by
  have hc : ∀ i, ∃ k : K, algebraMap K A k = E z i := by
    intro i
    apply Algebra.mem_bot.mp
    apply Algebra.IsCentral.out (K := K)
    rw [Subalgebra.mem_center_iff]
    intro a
    rw [← left, h, right]
  choose k hk using hc
  refine ⟨∑ i ∈ (E z).support, k i • e i, ?_⟩
  conv_lhs => rw [← (E).symm_apply_apply z, equivFinsuppOfBasisRight_symm_apply]
  rw [tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hk, ← smul_tmul, Algebra.smul_def, mul_one]

variable [IsSimpleRing A] [IsSimpleRing B]
-- The possible leading coefficients form the ideal closed under all sandwiches.
omit [Algebra.IsCentral K A] [IsSimpleRing B] in
lemma normalize (I : TwoSidedIdeal T) (z : T) (hz : z ∈ I) (i : ι) (hi : E z i ≠ 0) :
    ∃ u ∈ I, E u i = 1 ∧ ∀ j, E z j = 0 → E u j = 0 := by
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
    {a | ∃ u ∈ I, E u i = a ∧ ∀ j, E z j = 0 → E u j = 0}
    ⟨0,I.zero_mem,by simp,by simp⟩
    (by
      rintro _ _ ⟨u,hu,rfl,h⟩ ⟨v,hv,rfl,g⟩
      exact ⟨u+v,I.add_mem hu hv,by simp,fun j hj => by simp [h j hj,g j hj]⟩)
    (by
      rintro _ ⟨u,hu,rfl,h⟩
      exact ⟨-u,I.neg_mem hu,by simp,fun j hj => by simp [h j hj]⟩)
    (by
      rintro a _ ⟨u,hu,rfl,h⟩
      exact ⟨_,I.mul_mem_left (a ⊗ₜ[K] (1:B)) u hu,left e a u i,
        fun j hj => by rw [left,h j hj,mul_zero]⟩)
    (by
      rintro _ a ⟨u,hu,rfl,h⟩
      exact ⟨_,I.mul_mem_right u (a ⊗ₜ[K] (1:B)) hu,right e a u i,
        fun j hj => by rw [right,h j hj,zero_mul]⟩)
  have hj : E z i ∈ J := by
    unfold J
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨z,hz,rfl,fun _ h => h⟩
  have one := IsSimpleRing.one_mem_of_ne_zero_mem J hi hj
  simpa only [J,TwoSidedIdeal.mem_mk',Set.mem_ofPred_eq] using one

include e in
omit [IsSimpleRing B] in
lemma shortest (I : TwoSidedIdeal T) (hI : I ≠ ⊥) :
    ∃ b : B, b ≠ 0 ∧ (1:A) ⊗ₜ[K] b ∈ I := by
  classical
  obtain ⟨x,hx,h0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have ex : ∃ n : ℕ, ∃ z ∈ I, z ≠ 0 ∧ (E z).support.card = n :=
    ⟨_,x,hx,fun h => h0 (h.symm ▸ TwoSidedIdeal.zero_mem _),rfl⟩
  obtain ⟨z,hz,hn,hm⟩ := Nat.find_spec ex
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ((E).injective.ne hn |>.trans_eq (map_zero (E)))
  obtain ⟨u,hu,h1,hs⟩ := normalize e I z hz i (Finsupp.mem_support_iff.mp hi)
  have comm : ∀ a : A, (a ⊗ₜ[K] (1:B))*u = u*(a ⊗ₜ[K] (1:B)) := by
    intro a
    let t := a ⊗ₜ[K] (1:B)
    let v := t*u-u*t
    have hv : v ∈ I := I.sub_mem (I.mul_mem_left t u hu) (I.mul_mem_right u t hu)
    have sub : (E v).support ⊂ (E z).support := by
      constructor
      · intro j hj
        contrapose hj
        simp only [Finsupp.mem_support_iff, ne_eq, not_not] at *
        simp [v,t,left,right,hs j hj]
      · intro hh
        have := hh hi
        simp [v,t,left,right,h1] at this
    apply sub_eq_zero.mp
    by_contra h
    exact (Nat.find_min' ex ⟨v,hv,h,rfl⟩).not_gt
      (hm ▸ Finset.card_lt_card sub)
  obtain ⟨b,hb⟩ := collapse e u comm
  refine ⟨b,?_,hb ▸ hu⟩
  rintro rfl
  simp [hb] at h1

-- Standalone proof of the cited tensor simplicity lemma.
theorem simple : IsSimpleRing T := by
  classical
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  obtain ⟨b,hb,hm⟩ := shortest (Module.Free.chooseBasis K B) I hI
  let f : B →ₐ[K] T := Algebra.TensorProduct.includeRight
  have h : (1:B) ∈ I.comap f.toRingHom :=
    IsSimpleRing.one_mem_of_ne_zero_mem _ hb (by rw [TwoSidedIdeal.mem_comap]; exact hm)
  rw [TwoSidedIdeal.mem_comap] at h
  change f 1 ∈ I at h
  rw [map_one] at h
  exact Or.inr (I.eq_top h)

end
end TensorLemma
open TensorProduct
noncomputable section

open Module
variable {K D L : Type*} [Field K] [DivisionRing D] [Field L] [Algebra K D]
  [Algebra K L] [FiniteDimensional K D] (f : L →ₐ[K] D)

def MaxField : Prop := ∀ S : Subalgebra K D, IsField S → f.range ≤ S → S ≤ f.range

include f in
lemma maximal (hm : MaxField f) (d : D) (hd : ∀ l, f l * d = d * f l) :
    ∃ l, f l = d := by
  let S := Algebra.adjoin K (insert d (f.range : Set D))
  have hc : IsMulCommutative S := by
    apply Algebra.isMulCommutative_adjoin
    rintro a (rfl|⟨x,rfl⟩) b (rfl|⟨y,rfl⟩) _
    · exact Commute.refl _
    · exact (hd y).symm
    · exact hd x
    · exact (Commute.all x y).map f
  let _ : CommRing S := { S.toRing with mul_comm := fun a b => mul_comm' a b }
  have hf : IsField S := isField_of_isIntegral_of_isField' (Semifield.toIsField K)
  exact hm S hf (fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
    (Algebra.subset_adjoin (Set.mem_insert _ _))

local notation "C" => D ⊗[K] L
def act : C →ₐ[K] Module.End K D :=
  (AlgHom.mulLeftRight K D).comp (Algebra.TensorProduct.map (AlgHom.id K D)
    (f.toOpposite fun x y => (Commute.all x y).map f))

omit [FiniteDimensional K D] in
lemma pure (a : D) (l : L) (x : D) : act f (a ⊗ₜ[K] l) x = a*x*f l := by
  simp only [act,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.mulLeftRight_apply]
  rfl

variable [Algebra.IsCentral K D]
set_option maxHeartbeats 800000 in
-- Dimension lemma.
theorem squareDim (hm : MaxField f) : finrank K D = finrank K L ^ 2 := by
  classical
  have := FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective
  let _ : Module C D := Module.compHom D (act f).toRingHom
  have pure' (a : D) (l : L) (x : D) : (a ⊗ₜ[K] l) • x = a*x*f l := pure f a l x
  have : IsSimpleModule C D := by
    apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
    refine ⟨inferInstance,fun x hx y => ⟨(y*x⁻¹) ⊗ₜ[K] (1:L),?_⟩⟩
    change ((y*x⁻¹) ⊗ₜ[K] (1:L)) • x = y
    rw [pure',map_one,mul_one,mul_assoc,inv_mul_cancel₀ hx,mul_one]
  have ends (g : Module.End C D) : ∃ l, ∀ x, g x = x*f l := by
    have hg (a : D) : g a = a*g 1 := by
      simpa only [pure',map_one,mul_one] using g.map_smul (a ⊗ₜ[K] (1:L)) (1:D)
    have hc (l : L) : f l * g 1 = g 1 * f l := by
      rw [← hg]
      simpa only [pure',one_mul] using g.map_smul ((1:D) ⊗ₜ[K] l) (1:D)
    obtain ⟨l,hl⟩ := maximal f hm _ hc
    exact ⟨l,by rw [hl]; exact hg⟩
  let r : L →ₐ[K] Module.End K D := (act f).comp Algebra.TensorProduct.includeRight
  let _ : Module L D := Module.compHom D r.toRingHom
  have sm (l : L) (x : D) : l • x = x*f l := by
    change act f ((1:D) ⊗ₜ[K] l) x = _
    rw [pure,one_mul]
  have : IsScalarTower K L D := IsScalarTower.of_algebraMap_smul fun k x => by
    rw [sm,f.commutes,← Algebra.commutes,← Algebra.smul_def]
  have := Module.Finite.of_restrictScalars_finite K L D
  have comm (c : C) (l : L) (x : D) : c • (l • x) = l • (c • x) := by
    induction c using TensorProduct.inductionOn with
    | tmul a b =>
      rw [sm,pure',sm,pure',← mul_assoc,mul_assoc (a*x),mul_assoc (a*x),
        ((Commute.all l b).map f).eq]
    | add a b ha hb => rw [add_smul,ha,hb,add_smul,smul_add]
  have : IsScalarTower K C D := IsScalarTower.of_algebraMap_smul fun k x => by
    change act f (algebraMap K C k) x = _
    rw [AlgHom.commutes]; rfl
  have : SMulCommClass C L D := ⟨comm⟩
  let F : C →ₐ[K] Module.End L D := Algebra.lsmul K L D
  have sur : Function.Surjective F := by
    intro g
    let G : Module.End (Module.End C D) D := {
      toFun := g
      map_add' := g.map_add
      map_smul' := by
        intro h x
        obtain ⟨l,hl⟩ := ends h
        change g (h x) = h (g x)
        rw [hl,hl,← sm,← sm,map_smul] }
    let b := Module.finBasis K D
    obtain ⟨c,hc⟩ := jacobson_density G (Finset.univ.image b)
    refine ⟨c,LinearMap.restrictScalars_injective K (b.ext fun i => ?_)⟩
    exact (hc (b i) (Finset.mem_image_of_mem b (Finset.mem_univ _))).symm
  have : IsSimpleRing C := TensorLemma.simple
  have hd := (LinearEquiv.ofBijective F.toLinearMap ⟨F.toRingHom.injective,sur⟩).finrank_eq
  rw [finrank_tensorProduct,← finrank_mul_finrank K L (Module.End L D)] at hd
  change finrank K D * finrank K L = finrank K L * finrank L (D →ₗ[L] D) at hd
  rw [finrank_linearMap,mul_comm (finrank K L)] at hd
  have h := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := K) (M := L)) hd
  have he := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := L) (M := D))
    ((finrank_mul_finrank K L D).trans h)
  rw [h,← he,sq]
end
namespace Conjugacy
noncomputable section
variable {K A B C : Type*} [Field K] [Ring A] [Ring B] [Ring C]
  [Algebra K A] [Algebra K B] [Algebra K C] [FiniteDimensional K A]

lemma decompose [IsSimpleRing C] [IsArtinianRing C] (S : Ideal C) [IsSimpleModule C S]
    (ρ : C →ₐ[K] Module.End K A) :
    ∃ n : ℕ, ∃ e : A ≃ₗ[K] (Fin n → S), ∀ c x, e (ρ c x) = c • e x := by
  let _ : Module C A := Module.compHom A ρ.toRingHom
  have : IsScalarTower K C A := by
    constructor
    intro k c x
    change ρ (k • c) x = k • ρ c x
    rw [map_smul]; rfl
  have := Module.Finite.of_restrictScalars_finite K C A
  obtain ⟨n,⟨e⟩⟩ := ((IsSimpleRing.isIsotypic C C).isIsotypicOfType A S).linearEquiv_fun
  exact ⟨n,e.restrictScalars K,fun c x => e.map_smul c x⟩

lemma sameDimension [IsSimpleRing C] [FiniteDimensional K C]
    (ρ σ : C →ₐ[K] Module.End K A) :
    ∃ e : A ≃ₗ[K] A, ∀ c x, e (ρ c x) = σ c (e x) := by
  have := IsArtinianRing.of_finite K C
  obtain ⟨_,_,S,hS,_⟩ := (IsSimpleRing.isIsotypic C C).linearEquiv_fun
  obtain ⟨n,e,he⟩ := decompose S ρ
  obtain ⟨m,d,hd⟩ := decompose S σ
  have h := e.finrank_eq.symm.trans d.finrank_eq
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have := IsSimpleModule.nontrivial C S
  have hnm : n = m := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := S)) h
  subst m
  refine ⟨e.trans d.symm,fun c x => d.injective ?_⟩
  simp [hd,he]

variable [Algebra.IsCentral K A] [IsSimpleRing A] [IsSimpleRing B]
def act (f : B →ₐ[K] A) : A ⊗[K] Bᵐᵒᵖ →ₐ[K] Module.End K A :=
  (AlgHom.mulLeftRight K A).comp (Algebra.TensorProduct.map (AlgHom.id K A) (AlgHom.op f))

lemma intertwine (f g : B →ₐ[K] A) :
    ∃ e : A ≃ₗ[K] A, ∀ a x b, e (a*x*f b) = a*e x*g b := by
  have := FiniteDimensional.of_injective f.toLinearMap f.toRingHom.injective
  have : IsSimpleRing (A ⊗[K] Bᵐᵒᵖ) := TensorLemma.simple
  obtain ⟨e,he⟩ := sameDimension (act f) (act g)
  refine ⟨e,fun a x b => ?_⟩
  specialize he (a ⊗ₜ[K] MulOpposite.op b) x
  simp only [act,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul,AlgHom.mulLeftRight_apply] at he
  exact he

-- Conjugacy lemma.
theorem conjugate (f g : B →ₐ[K] A) :
    ∃ u : Aˣ, ∀ b, g b = ↑u * f b * ↑u⁻¹ := by
  obtain ⟨e,he⟩ := intertwine f g
  let w := e 1
  have hw (a : A) : e a = a*w := by simpa [w] using he a 1 1
  obtain ⟨a,ha⟩ := e.surjective 1
  rw [hw] at ha
  have hwa : w*a = 1 := by
    apply e.injective
    rw [hw,hw,mul_assoc,ha,mul_one,one_mul]
  let u : Aˣ := ⟨a,w,ha,hwa⟩
  refine ⟨u,fun b => ?_⟩
  have hb : f b * w = w * g b := by
    rw [← hw]
    simpa [w] using he 1 1 b
  change g b = a * f b * w
  rw [mul_assoc,hb,← mul_assoc,ha,one_mul]

end
end Conjugacy
open Polynomial IntermediateField MulAction
lemma iso {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    [Fintype L] [Fintype M] (h : Fintype.card L = Fintype.card M) :
    Nonempty (L ≃ₐ[K] M) := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α := Lˣ)
  have gen : K⟮(a:L)⟯ = ⊤ := by
    apply top_unique
    intro x _
    by_cases h0 : x = 0
    · rw [h0]; exact zero_mem _
    obtain ⟨n,hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (ha (Units.mk0 x h0))
    have hx : (a:L)^n = x := by simpa using congrArg Units.val hn
    rw [← hx]
    exact pow_mem (mem_adjoin_simple_self K _) _
  have : Module.Finite K L := Module.Finite.of_finite
  have hi := Algebra.IsIntegral.isIntegral (R := K) (a:L)
  let e := ((adjoinRootEquivAdjoin K hi).trans (equivOfEq gen)).trans topEquiv
  have hd : minpoly K (a:L) ∣ X ^ Fintype.card M - X := by
    apply minpoly.dvd
    simp [← h,FiniteField.pow_card]
  have hs := (FiniteField.isSplittingField_sub M K).splits
  have hne : Polynomial.map (algebraMap K M) (X ^ Fintype.card M - X) ≠ 0 := by
    simpa using (X_pow_sub_X_ne_zero Fintype.one_lt_card :
      (X ^ Fintype.card M - X : M[X]) ≠ 0)
  have hp := hs.of_dvd hne (Polynomial.map_dvd (algebraMap K M) hd)
  obtain ⟨y,hy⟩ := hp.exists_eval_eq_zero (by rw [degree_map]; exact (minpoly.degree_pos hi).ne')
  rw [eval_map] at hy
  let g := (AdjoinRoot.liftAlgHom _ (Algebra.ofId K M) y hy).comp e.symm.toAlgHom
  exact ⟨AlgEquiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨g.toRingHom.injective,h⟩)⟩

lemma cover {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h : ∀ g : G, ∃ u : G, u⁻¹*g*u ∈ H) : ∀ g : G, g ∈ H := by
  classical
  let _ := Fintype.ofFinite G
  let X := G ⧸ H
  let _ := Fintype.ofFinite X
  have : Subsingleton (orbitRel.Quotient G X) :=
    (pretransitive_iff_subsingleton_quotient G X).mp inferInstance
  have hs := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [Fintype.card_eq_one_iff.mpr ⟨⟦(↑(1:G) : G ⧸ H)⟧,fun _ => Subsingleton.elim _ _⟩,
    one_mul] at hs
  have pos (g : G) : 1 ≤ Fintype.card (fixedBy X g) := by
    obtain ⟨u,hu⟩ := h g
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨(↑u : G ⧸ H),mem_fixedBy.mpr ?_⟩⟩
    change (↑(g*u) : G ⧸ H) = ↑u
    exact (QuotientGroup.eq.mpr (by rw [← mul_assoc]; exact hu)).symm
  intro g
  by_contra hg
  have lt : 1 < Fintype.card (fixedBy X (1:G)) := by
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    refine ⟨⟨⟨(↑(1:G) : G ⧸ H),mem_fixedBy.mpr (one_smul _ _)⟩,
      ⟨(↑g : G ⧸ H),mem_fixedBy.mpr (one_smul _ _)⟩,fun he => hg ?_⟩⟩
    simpa using QuotientGroup.eq.mp (congrArg Subtype.val he)
  have bad := Finset.sum_lt_sum (s := Finset.univ) (fun g _ => pos g)
    ⟨1,Finset.mem_univ _,lt⟩
  rw [hs] at bad
  simp at bad

variable {D : Type*} [DivisionRing D] [Finite D]
local notation "Z" => Subring.center D

lemma extend (x : D) : ∃ S : Subalgebra Z D, x ∈ S ∧ IsField S ∧
    ∀ T : Subalgebra Z D, IsField T → S ≤ T → T ≤ S := by
  classical
  let U := Algebra.adjoin Z ({x} : Set D)
  let _ : CommRing U := { U.toRing with mul_comm := fun a b => mul_comm' a b }
  let s := {S : Subalgebra Z D | x ∈ S ∧ IsField S}
  have fin : s.Finite := Set.finite_univ.subset (Set.subset_univ _)
  obtain ⟨S,⟨hx,hS⟩,hm⟩ := fin.exists_maximal
    ⟨U,Algebra.subset_adjoin (Set.mem_singleton x),Finite.isField_of_domain U⟩
  exact ⟨S,hx,hS,fun T ht le => hm ⟨le hx,ht⟩ le⟩

set_option maxHeartbeats 800000 in
/-- ring.witt.wedderburn.proof-by-conjugates -/
theorem commutative (D : Type*) [DivisionRing D] [Finite D] : ∀ x y : D, x*y = y*x := by
  classical
  have : Algebra.IsCentral (Subring.center D) D := by
    constructor
    intro x hx
    exact Algebra.mem_bot.mpr ⟨⟨x,Subring.mem_center_iff.mpr
      (Subalgebra.mem_center_iff.mp hx)⟩,rfl⟩
  have : Module.Finite (Subring.center D) D := Module.Finite.of_finite
  obtain ⟨L,_,hl,hmax⟩ := extend (0:D)
  let _ := hl.toField
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite (Subring.center D)
  have hL := squareDim L.val (by unfold MaxField; rw [L.range_val]; exact hmax)
  let F : Lˣ →* Dˣ := Units.map L.val.toMonoidHom
  have all : ∀ g : Dˣ, g ∈ F.range := by
    apply cover
    intro g
    obtain ⟨M,hg,hm,hmax'⟩ := extend (g:D)
    let _ := hm.toField
    let _ := Fintype.ofFinite M
    have hM := squareDim M.val (by unfold MaxField; rw [M.range_val]; exact hmax')
    have dim : Module.finrank (Subring.center D) L = Module.finrank (Subring.center D) M := by
      nlinarith
    have card : Fintype.card L = Fintype.card M := by
      rw [Module.card_eq_pow_finrank (K := Subring.center D),
        Module.card_eq_pow_finrank (K := Subring.center D) (V := M),dim]
    obtain ⟨e⟩ := iso (K := Subring.center D) card
    obtain ⟨u,hu⟩ := Conjugacy.conjugate L.val (M.val.comp e.toAlgHom)
    obtain ⟨l,he⟩ := e.surjective (⟨g,hg⟩ : M)
    have hgl : (g:D) = ↑u * (l:D) * ↑u⁻¹ := by
      simpa [he] using hu l
    have hl0 : l ≠ 0 := by
      intro h
      rw [h] at hgl
      simp at hgl
    refine ⟨u,Units.mk0 l hl0,Units.ext ?_⟩
    change (l:D) = ↑u⁻¹ * (g:D) * ↑u
    rw [hgl]
    simp [mul_assoc]
  have mem (x : D) : x ∈ L := by
    by_cases h : x = 0
    · rw [h]; exact zero_mem _
    obtain ⟨a,ha⟩ := all (Units.mk0 x h)
    exact (show (↑(a:L) : D) = x from congrArg Units.val ha) ▸ (a:L).property
  intro x y
  exact congrArg Subtype.val (hl.mul_comm (⟨x,mem x⟩ : L) ⟨y,mem y⟩)
end Arche.Lessons.NoncommutativeRings.WedderburnLittle
