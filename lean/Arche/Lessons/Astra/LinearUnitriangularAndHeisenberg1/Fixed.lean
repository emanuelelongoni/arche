import Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
import Mathlib
import Arche.Lessons.Catalogue.Sylow.GeneralLinearByOrder
import Arche.Lessons.Catalogue.Sylow.ExistenceByMatrices

namespace Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Fixed
open Matrix Module Arche.Lessons.Catalogue.Sylow
open SharedS08Flags
variable {p n : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F]

def Tri (P : Subgroup (GL (Fin n) F)) : Prop :=
  ∃ h : GL (Fin n) F, ∀ g ∈ P, h⁻¹ * g * h ∈ U F n

def Lowers (P : Subgroup (GL (Fin n) F)) (W : CompleteFlag F (Fin n → F) n) : Prop :=
  ∀ g ∈ P, ∀ j : Fin n, ∀ v ∈ W.space j.succ, g.val *ᵥ v - v ∈ W.space j.castSucc

lemma lower_std (g : GL (Fin n) F) : g ∈ U F n ↔
    ∀ j : Fin n, ∀ v ∈ stdSpace F n (j.val+1), g.val *ᵥ v - v ∈ stdSpace F n j.val := by
  constructor
  · intro hg j v hv
    apply mem_stdSpace.mpr
    intro i hi
    change (g.val *ᵥ v) i - v i = 0
    rw [sub_eq_zero, mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hg.2 i]
    · intro l _ hl
      by_cases h : l < i
      · exact mul_eq_zero_of_left (hg.1 i l h) _
      · exact mul_eq_zero_of_right _ (mem_stdSpace.mp hv l (by omega))
    · simp
  · intro h
    constructor
    · intro i j hj
      have e := mem_stdSpace.mp (h j _ (single_mem_stdSpace (i := j) (by omega))) i (by omega)
      simpa [mulVec_single_one, Pi.single_eq_of_ne (ne_of_gt hj)] using e
    · intro i
      have e := mem_stdSpace.mp (h i _ (single_mem_stdSpace (i := i) (by omega))) i le_rfl
      simpa [mulVec_single_one, sub_eq_zero] using e

lemma translate (P : Subgroup (GL (Fin n) F)) (h : GL (Fin n) F) :
    Lowers P (h • std F n) ↔ ∀ g ∈ P, h⁻¹ * g * h ∈ U F n := by
  have eq (g : GL (Fin n) F) (v : Fin n → F) :
      mulVecLin h.val ((h⁻¹ * g * h).val *ᵥ v - v) = g.val *ᵥ (h.val *ᵥ v) - h.val *ᵥ v := by
    rw [map_sub,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,← Units.val_mul]
    simp [← mul_assoc]
  constructor
  · intro hl g hg
    apply (lower_std _).mpr
    intro j v hv
    obtain ⟨w,hw,e⟩ := hl g hg j _ ⟨v,hv,rfl⟩
    have ew := mulVecLin_injective h (e.trans (eq g v).symm)
    rwa [← ew]
  · rintro htri g hg j _ ⟨v,hv,rfl⟩
    exact ⟨_,(lower_std _).mp (htri g hg) j v hv,eq g v⟩

lemma flag (P : Subgroup (GL (Fin n) F)) : Tri P ↔ ∃ W, Lowers P W := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨_,(translate P h).mpr hh⟩
  · rintro ⟨W,hW⟩
    obtain ⟨h,rfl⟩ := exists_smul_std W
    exact ⟨h,(translate P h).mp hW⟩


def NonzeroFixed (P : Subgroup (GL (Fin n) F)) : Prop :=
  ∃ v : Fin n → F, v ≠ 0 ∧ ∀ g ∈ P, g.val *ᵥ v = v

lemma fixed_column (hn : 0 < n) (P : Subgroup (GL (Fin n) F)) (hP : Tri P) : NonzeroFixed P := by
  obtain ⟨h,hh⟩ := hP
  let j : Fin n := ⟨0,hn⟩
  let v : Fin n → F := Pi.single j 1
  refine ⟨h.val *ᵥ v,fun e => ?_,fun g hg => ?_⟩
  · have e' : v = 0 := mulVecLin_injective h (by simpa using e)
    exact one_ne_zero (by simpa [v] using congrFun e' j : (1 : F) = 0)
  · have e : (h⁻¹ * g * h).val *ᵥ v = v := by
      rw [show v = Pi.single j 1 by rfl,mulVec_single_one]
      funext i
      by_cases hij : i = j
      · subst i; simpa using (hh g hg).2 j
      · rw [Pi.single_eq_of_ne hij]
        exact (hh g hg).1 i j (by have : j.val = 0 := rfl; omega)
    have h' := congrArg (h.val *ᵥ ·) e
    rw [mulVec_mulVec,← Units.val_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      Units.val_mul,← mulVec_mulVec] at h'
    exact h'

lemma sylow [Finite F] [CharP F p] (P : Subgroup (GL (Fin n) F)) (hP : IsPGroup p P) :
    Tri P := by
  obtain ⟨T,hT⟩ := exists_sylow_U (F := F) (n := n) (p := p) GeneralLinearByOrder.card_GL
  obtain ⟨S,hS⟩ := hP.exists_le_sylow
  obtain ⟨h,hh⟩ := MulAction.exists_smul_eq (GL (Fin n) F) S T
  refine ⟨h⁻¹,fun g hg => ?_⟩
  rw [inv_inv,← hT,← hh]
  exact ⟨g,hS hg,rfl⟩

def Embeds (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ S : Subgroup (U (ZMod p) (p ^ k)), Nonempty (G ≃* S)

lemma cayley (G : Type*) [Group G] [Finite G] {k : ℕ} (hG : Nat.card G = p ^ k)
    (tri : ∀ P : Subgroup (GL (Fin (p ^ k)) (ZMod p)), IsPGroup p P → Tri P) :
    Embeds p G k := by
  obtain ⟨ρ,hρ⟩ : ∃ f : G →* GL (Fin (p ^ k)) (ZMod p), Function.Injective f := by
    rw [← hG]
    exact ExistenceByMatrices.embed G hp.out
  have hcard : Nat.card ρ.range = p ^ k :=
    (Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv).symm.trans hG
  obtain ⟨h,hh⟩ := tri ρ.range (IsPGroup.of_card hcard)
  let σ := (MulAut.conj h⁻¹).toMonoidHom.comp ρ
  have hσ (x : G) : σ x ∈ U (ZMod p) (p ^ k) := by
    change h⁻¹ * ρ x * h⁻¹⁻¹ ∈ _
    rw [inv_inv]
    exact hh _ ⟨x,rfl⟩
  let f := σ.codRestrict _ hσ
  have hf : Function.Injective f := fun _ _ e =>
    hρ ((MulAut.conj h⁻¹).injective (congrArg Subtype.val e))
  exact ⟨f.range,⟨MonoidHom.ofInjective hf⟩⟩

theorem finite_field (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F] [CharP F p] :
    (∀ n : ℕ, 0 < n → ∀ P : Subgroup (GL (Fin n) F), IsPGroup p P →
      Tri P ∧ NonzeroFixed P ∧ (Tri P ↔ ∃ W, Lowers P W) ∧ ∃ W, Lowers P W) ∧
    (∀ (G : Type*) [Group G] [Finite G] (k : ℕ), Nat.card G = p ^ k → Embeds p G k) := by
  refine ⟨fun n hn P hP => ?_,fun G _ _ k hG => cayley G hG sylow⟩
  have ht := sylow P hP
  exact ⟨ht,fixed_column hn P ht,flag P,(flag P).mp ht⟩


section Abstract
universe u
variable {V : Type u} [AddCommGroup V] [Module F V]
  {G : Type*} [Group G] [Finite G] [CharP F p]

omit [CharP F p] in
lemma span_fixed [Module (ZMod p) V] (ρ : G →* Module.End F V) (hG : IsPGroup p G) (u : V) (hu : u ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let Y := Set.range (fun g => ρ g u)
  let W := Submodule.span (ZMod p) Y
  have hfin := Module.Finite.span_of_finite (ZMod p) (Set.finite_range (fun g => ρ g u))
  have finiteW : Finite W := Module.finite_of_finite (ZMod p)
  have hw : u ∈ W := Submodule.subset_span (show u ∈ Y from ⟨1,by simp⟩)
  have : Nontrivial W := ⟨⟨⟨u,hw⟩,0,fun h => hu (congrArg Subtype.val h)⟩⟩
  have hc : p ∣ Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
    exact dvd_pow_self p Module.finrank_pos.ne'
  have stable (g : G) (x : V) (hx : x ∈ W) : ρ g x ∈ W := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a,rfl⟩ := h
      exact Submodule.subset_span (show ρ g (ρ a u) ∈ Y from ⟨g*a,by dsimp only; rw [map_mul]; rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx =>
      rw [← ZMod.natCast_zmod_val c,Nat.cast_smul_eq_nsmul,map_nsmul]
      exact W.toAddSubmonoid.nsmul_mem hx _
  let : MulAction G W := {
    smul := fun g x => ⟨ρ g x.val,stable g _ x.property⟩
    one_smul := fun x => Subtype.ext (show ρ 1 x.val = x.val by simp)
    mul_smul := fun g h x => Subtype.ext (show ρ (g*h) x.val = ρ g (ρ h x.val) by rw [map_mul]; rfl) }
  have hz : (0 : W) ∈ MulAction.fixedPoints G W :=
    fun g => Subtype.ext (map_zero (ρ g))
  obtain ⟨v,hv,hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hc hz
  exact ⟨v.val,fun e => hne (Subtype.ext e.symm),fun g => congrArg Subtype.val (hv g)⟩

variable [FiniteDimensional F V]
omit [FiniteDimensional F V] in
lemma fixed (ρ : G →* Module.End F V) (hG : IsPGroup p G) (u : V) (hu : u ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let modV : Module (ZMod p) V := AddCommGroup.zmodModule (fun x => by
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p,zero_smul])
  exact span_fixed ρ hG u hu


lemma dim (L : Submodule F V) (T : Submodule F (V ⧸ L)) :
    finrank F (T.comap L.mkQ) = finrank F T + finrank F L := by
  have le : L ≤ T.comap L.mkQ := fun x hx => by
    rw [Submodule.mem_comap,show L.mkQ x = 0 from LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hx)]
    exact T.zero_mem
  have e := (L.mkQ.domRestrict (T.comap L.mkQ)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective L.mkQ_surjective,
    LinearMap.ker_domRestrict,Submodule.ker_mkQ, (Submodule.comapSubtypeEquivOfLe le).finrank_eq] at e
  exact e.symm


lemma liftFlag (L : Submodule F V) (hL : finrank F L = 1)
    (W : CompleteFlag F (V ⧸ L) n) :
    ∃ T : CompleteFlag F V (n+1), T.space 0 = ⊥ ∧
      ∀ j : Fin (n+1), T.space j.succ = (W.space j).comap L.mkQ := by
  let T : Fin (n+1+1) → Submodule F V := Fin.cases ⊥ fun j => (W.space j).comap L.mkQ
  have mono : Monotone T := by
    intro i j
    induction i using Fin.cases with
    | zero => simp [T]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        intro hij
        simp only [T,Fin.cases_succ]
        exact Submodule.comap_mono (W.mono (Fin.succ_le_succ_iff.mp hij))
  have hr : ∀ j, finrank F (T j) = j.val := by
    intro j
    induction j using Fin.cases with
    | zero => exact Submodule.finrank_eq_zero.mpr (by simp [T])
    | succ i => exact (dim L (W.space i)).trans (by rw [hL,W.finrank_space]; rfl)
  exact ⟨⟨T,mono,hr⟩,by simp [T],fun j => by simp [T]⟩

lemma inductionFlag (n : ℕ) (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (G : Type u) [Group G] [Finite G] (ρ : G →* Module.End F V) (hG : IsPGroup p G)
    (hn : finrank F V = n) :
    ∃ W : CompleteFlag F V n, ∀ g : G, ∀ j : Fin n, ∀ v ∈ W.space j.succ,
      ρ g v - v ∈ W.space j.castSucc := by
  induction n generalizing V G with
  | zero => exact ⟨⟨fun _ => ⊥,monotone_const,fun j => by simp⟩,fun _ i => i.elim0⟩
  | succ n ih =>
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hn]; omega : 0 < finrank F V)
    obtain ⟨u,hu⟩ := exists_ne (0 : V)
    obtain ⟨v,hv,hfix⟩ := fixed ρ hG u hu
    let L := Submodule.span F ({v} : Set V)
    have hL : finrank F L = 1 := finrank_span_singleton hv
    have fixL (g : G) (x : V) (hx : x ∈ L) : ρ g x = x := by
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul,hfix]
    have stable (g : G) : L ≤ L.comap (ρ g) := fun x hx => by
      rw [Submodule.mem_comap,fixL g x hx]; exact hx
    let σ : G →* Module.End F (V ⧸ L) := {
      toFun := fun g => L.mapQ L (ρ g) (stable g)
      map_one' := by
        ext x
        simp [Submodule.mkQ_apply,Submodule.mapQ_apply]
      map_mul' := by
        intro g h
        ext x
        simp [Submodule.mkQ_apply,Submodule.mapQ_apply] }
    have dq : finrank F (V ⧸ L) = n := by
      have := L.finrank_quotient_add_finrank
      omega
    let A := σ.toHomUnits.range
    have : Finite A := Finite.of_surjective _ σ.toHomUnits.rangeRestrict_surjective
    have hA : IsPGroup p A := by
      obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hG
      have dvd : Nat.card A ∣ p ^ k := by
        rw [← hk,← Nat.card_congr (QuotientGroup.quotientKerEquivRange σ.toHomUnits).toEquiv]
        exact σ.toHomUnits.ker.index_dvd_card
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp.out).mp dvd
      exact IsPGroup.of_card hj
    obtain ⟨W,hW⟩ := ih (V ⧸ L) A ((Units.coeHom _).comp A.subtype) hA dq
    obtain ⟨T,h0,hT⟩ := liftFlag L hL W
    refine ⟨T,fun g j => ?_⟩
    induction j using Fin.cases with
    | zero =>
      intro x hx
      rw [hT,show W.space 0 = ⊥ from Submodule.finrank_eq_zero.mp (W.finrank_space 0),
        Submodule.comap_bot,Submodule.ker_mkQ] at hx
      rw [fixL g x hx,sub_self]
      exact Submodule.zero_mem _
    | succ j =>
      intro x hx
      rw [hT,Submodule.mem_comap] at hx
      rw [Fin.castSucc_succ,hT,Submodule.mem_comap,map_sub]
      exact hW (σ.toHomUnits.rangeRestrict g) j _ hx
end Abstract


def action (P : Subgroup (GL (Fin n) F)) : P →* Module.End F (Fin n → F) where
  toFun := fun g => mulVecLin g.val.val
  map_one' := mulVecLin_one
  map_mul' := fun _ _ => mulVecLin_mul _ _

lemma by_induction [CharP F p] (P : Subgroup (GL (Fin n) F)) [Finite P] (hP : IsPGroup p P) :
    ∃ W, Lowers P W := by
  obtain ⟨W,hW⟩ := inductionFlag n (Fin n → F) P (action P) hP (by simp)
  exact ⟨W,fun g hg => hW ⟨g,hg⟩⟩

theorem invariant_span (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    (∀ n : ℕ, 0 < n → ∀ P : Subgroup (GL (Fin n) F), ∀ [Finite P], IsPGroup p P →
      NonzeroFixed P ∧ Tri P ∧ (Tri P ↔ ∃ W, Lowers P W) ∧ ∃ W, Lowers P W) ∧
    (∀ (G : Type*) [Group G] [Finite G] (k : ℕ), Nat.card G = p ^ k → Embeds p G k) := by
  constructor
  · intro n hn P hfin hP
    let u : Fin n → F := Pi.single ⟨0,hn⟩ 1
    have hu : u ≠ 0 := fun h => one_ne_zero (by simpa [u] using congrFun h ⟨0,hn⟩ : (1 : F) = 0)
    obtain ⟨v,hv,hf⟩ := fixed (action P) hP u hu
    have wf := by_induction P hP
    exact ⟨⟨v,hv,fun g hg => hf ⟨g,hg⟩⟩,(flag P).mpr wf,flag P,wf⟩
  · intro G _ _ k hG
    exact cayley G hG fun P hP => (flag P).mpr (by_induction P hP)

open Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2

lemma binary :
    (∃ g : GL (Fin 2) (ZMod 2), g.val = !![0,1;1,1] ∧
      Nat.card (Subgroup.zpowers g) = 3 ∧ ¬ NonzeroFixed (Subgroup.zpowers g)) ∧
    Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    ¬ NonzeroFixed (⊤ : Subgroup (GL (Fin 2) (ZMod 2))) := by
  let g : GL (Fin 2) (ZMod 2) := ⟨!![0,1;1,1],!![1,1;1,0],by decide,by decide⟩
  have e : orderOf g = 3 := by
    apply (orderOf_eq_prime_iff (p := 3)).mpr
    exact ⟨Units.ext (by change (!![0,1;1,1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ^ 3 = 1; decide),
      fun h => (by decide : (!![0,1;1,1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 1) (congrArg Units.val h)⟩
  have no : ∀ v : Fin 2 → ZMod 2, g.val *ᵥ v = v → v = 0 := by unfold g; decide
  refine ⟨⟨g,rfl,by rw [Nat.card_zpowers,e],?_⟩,?_,?_⟩
  · rintro ⟨v,hv,h⟩
    exact hv (no v (h g (Subgroup.mem_zpowers g)))
  · rw [GeneralLinearByOrder.card_GL,Nat.card_zmod]; decide
  · rintro ⟨v,hv,h⟩
    exact hv (no v (h g trivial))


open Complex in
lemma quat :
    ∃ H : Subgroup (GL (Fin 2) ℂ), Nat.card H = 8 ∧
      Nonempty (H ≃* QuaternionGroup 2) ∧
      (∃ x ∈ H, x.val = !![I,0;0,-I]) ∧ (∃ y ∈ H, y.val = !![0,1;-1,0]) ∧ ¬ NonzeroFixed H := by
  let w : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨!![I,0;0,-I],by simp [Matrix.det_fin_two]⟩
  let b : Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨!![0,1;-1,0],by simp [Matrix.det_fin_two]⟩
  have hw : w*w = -1 := by
    apply Subtype.ext
    change (!![I,0;0,-I] : Matrix (Fin 2) (Fin 2) ℂ) * !![I,0;0,-I] = -1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hb : b*b = -1 := by
    apply Subtype.ext
    change (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0,1;-1,0] = -1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have t : b*w = -(w*b) := by
    apply Subtype.ext
    change (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ) * !![I,0;0,-I] =
      -(!![I,0;0,-I] * !![0,1;-1,0])
    simp
  obtain ⟨cc,_,_,_,_,_,_,cl⟩ := table w b hw hb t
  obtain ⟨H,hH⟩ := subgroup w b cl
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have card := (eightElements h2 w b hw hb t cc H hH).1
  obtain ⟨_,_,_,_,e,_,_⟩ := quaternion h2 w b hw hb t H hH card
  let f := H.equivMapOfInjective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
  have hm (g) (hg : g ∈ signed w b) : SpecialLinearGroup.toGL g ∈ H.map SpecialLinearGroup.toGL :=
    ⟨g,show g ∈ (H : Set _) by rwa [hH],rfl⟩
  refine ⟨H.map SpecialLinearGroup.toGL,(Nat.card_congr f.toEquiv).symm.trans card,⟨f.symm.trans e⟩,
    ⟨_,hm w (by simp [signed]),rfl⟩,⟨_,hm b (by simp [signed]),rfl⟩,?_⟩
  rintro ⟨v,hv,hf⟩
  have hv' := hf _ (hm (-1) (by simp [signed]))
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = v at hv'
  rw [neg_mulVec,one_mulVec,neg_eq_iff_add_eq_zero,← two_smul ℂ] at hv'
  exact hv ((smul_eq_zero.mp hv').resolve_left h2)


open Complex in
theorem fixed_point_congruence (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    (∀ n : ℕ, 0 < n → ∀ P : Subgroup (GL (Fin n) F), ∀ [Finite P], (∃ k, Nat.card P = p ^ k) →
      NonzeroFixed P ∧ Tri P ∧ (Tri P ↔ ∃ W, Lowers P W) ∧ ∃ W, Lowers P W) ∧
    (∀ (G : Type*) [Group G] [Finite G] (k : ℕ), Nat.card G = p ^ k → Embeds p G k) ∧
    ((∃ g : GL (Fin 2) (ZMod 2), g.val = !![0,1;1,1] ∧
      Nat.card (Subgroup.zpowers g) = 3 ∧ ¬ NonzeroFixed (Subgroup.zpowers g)) ∧
    Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
    ¬ NonzeroFixed (⊤ : Subgroup (GL (Fin 2) (ZMod 2)))) ∧
    (∃ H : Subgroup (GL (Fin 2) ℂ), Nat.card H = 8 ∧
      Nonempty (H ≃* QuaternionGroup 2) ∧
      (∃ x ∈ H, x.val = !![I,0;0,-I]) ∧ (∃ y ∈ H, y.val = !![0,1;-1,0]) ∧ ¬ NonzeroFixed H) :=
  ⟨fun n hn P _ hP => (invariant_span.{_,0} p F).1 n hn P (IsPGroup.iff_card.mpr hP),
    (invariant_span p F).2,binary,quat⟩

end Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Fixed

