import Arche.Lessons.Astra.LinearProjectiveSpace1.Hyperplanes
import Arche.Lessons.CertFour.LinBasics.KernelOnLines
import Arche.Lessons.CertFour.LinBasics.CountSubspaces
open Arche.Lessons.Astra.LinearProjectiveSpace1.Hyperplanes Arche.Lessons.CertFour.LinBasics
namespace Arche.Lessons.Astra.LinearProjectiveSpace1.Space
open Module Matrix Projectivization Arche.Lessons.Astra.LinearProjectiveSpace1.Duality
open scoped MatrixGroups LinearAlgebra.Projectivization
noncomputable section
variable {n : ℕ} {F : Type*} [Field F]
abbrev W (n : ℕ) (F : Type*) [Field F] := Submodule F (Vec n F)
abbrev Line (n : ℕ) (F : Type*) [Field F] := {L : W n F // finrank F L = 2}
abbrev On (U : W n F) := {p : Point n F // p.submodule ≤ U}
abbrev Through (p : Point n F) := {L : Line n F // p.submodule ≤ L.val}


private lemma grow {U V : W n F} (hne : U ≠ V) (h : finrank F U = finrank F V) :
    finrank F U < finrank F ↥(U ⊔ V) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left ?_)
  intro he
  have hl : V ≤ U := le_sup_right.trans he.ge
  exact hne (Submodule.eq_of_le_of_finrank_eq hl h.symm).symm

lemma line (p q : Point n F) (h : p ≠ q) :
    finrank F ↥(p.submodule ⊔ q.submodule) = 2 ∧
    ∀ L : Line n F, p.submodule ≤ L.val → q.submodule ≤ L.val →
      L.val = p.submodule ⊔ q.submodule := by
  have h1 := grow (submodule_injective.ne h) (p.finrank_submodule.trans q.finrank_submodule.symm)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq p.submodule q.submodule
  rw [finrank_submodule] at h1
  rw [finrank_submodule,finrank_submodule] at h2
  have r : finrank F ↥(p.submodule ⊔ q.submodule) = 2 := by omega
  exact ⟨r,fun L hp hq => (Submodule.eq_of_le_of_finrank_eq (sup_le hp hq)
    (r.trans L.property.symm)).symm⟩

lemma meet (U V : Line 3 F) (hne : U ≠ V) :
    ∃! p : Point 3 F, p.submodule ≤ U.val ∧ p.submodule ≤ V.val := by
  have h := grow (show U.val ≠ V.val from fun he => hne (Subtype.ext he))
    (U.property.trans V.property.symm)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U.val V.val
  rw [U.property] at h
  rw [U.property,V.property] at h1
  have h2 := (U.val ⊔ V.val).finrank_le
  rw [show finrank F (Vec 3 F) = 3 by simp [Vec]] at h2
  have d : finrank F ↥(U.val ⊓ V.val) = 1 := by omega
  refine ⟨mk'' _ d,by dsimp only; rw [submodule_mk'']; exact ⟨inf_le_left,inf_le_right⟩,?_⟩
  intro p hp
  apply submodule_injective
  rw [submodule_mk'']
  exact Submodule.eq_of_le_of_finrank_eq (le_inf hp.1 hp.2) (p.finrank_submodule.trans d.symm)

abbrev image (g : GL (Fin n) F) (U : W n F) := U.map (act g).toLinearMap

lemma img (g : GL (Fin n) F) (p : Point n F) : (g • p).submodule = image g p.submodule := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [smul_mk,submodule_mk,submodule_mk,image,Submodule.map_span,Set.image_singleton]
    rfl

lemma incidence (g : GL (Fin n) F) (p : Point n F) (U : W n F) :
    p.submodule ≤ U ↔ (g • p).submodule ≤ image g U := by
  rw [img]
  exact (Submodule.map_le_map_iff_of_injective (f := (act g).toLinearMap)
    (act g).injective _ _).symm

def collinear (s : Set (Point n F)) := ∃ L : Line n F, ∀ p ∈ s, p.submodule ≤ L.val
lemma col (g : GL (Fin n) F) (s : Set (Point n F)) :
    collinear s ↔ collinear ((g • ·) '' s) := by
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨⟨image g L.val,by rw [image,LinearEquiv.finrank_map_eq,L.property]⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (incidence _ _ _).mp (hL p hp)
  · rintro ⟨L,hL⟩
    refine ⟨⟨image g⁻¹ L.val,by rw [image,LinearEquiv.finrank_map_eq,L.property]⟩,?_⟩
    intro p hp
    simpa using (incidence g⁻¹ (g • p) L.val).mp (hL _ ⟨p,hp,rfl⟩)

def points (U : W n F) : ℙ F U ≃ On U := by
  let f := Projectivization.map U.subtype U.subtype_injective
  have mem (x : ℙ F U) : (f x).submodule ≤ U := by
    induction x using Projectivization.ind with
    | h v hv =>
      unfold f; rw [map_mk,submodule_mk]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr v.property
  refine Equiv.ofBijective (fun x => (⟨f x,mem x⟩ : On U))
    ⟨fun _ _ h => Projectivization.map_injective U.subtype U.subtype_injective
      (congrArg Subtype.val h),?_⟩
  rintro ⟨p,hp⟩
  induction p using Projectivization.ind with
  | h v hv =>
    rw [submodule_mk,Submodule.span_singleton_le_iff_mem] at hp
    exact ⟨Projectivization.mk F (⟨v,hp⟩ : U) (fun e => hv (congrArg Subtype.val e)),rfl⟩


lemma count [Finite F] (V : Type*) [AddCommGroup V] [Module F V] [Finite V] :
    Nat.card (ℙ F V) = (Nat.card F ^ finrank F V - 1) / (Nat.card F - 1) := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite V
  rw [Projectivization.card'',Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F)]

lemma count_on [Finite F] (U : W n F) :
    Nat.card (On U) = (Nat.card F ^ finrank F U - 1) / (Nat.card F - 1) := by
  rw [← Nat.card_congr (points U),count]

lemma count_l [Finite F] (L : Line n F) : Nat.card (On L.val) = Nat.card F + 1 :=
  (Nat.card_congr (points L.val)).symm.trans (Projectivization.card_of_finrank_two F _ L.property)

lemma scalar (hn : 2 ≤ n) (g : GL (Fin n) F) :
    (∀ p : Point n F, g • p = p) ↔ ∃ a : Fˣ, g.val = a.val • 1 := by
  rw [← KernelOnLines.fixes_iff (by omega : 1 ≤ n)]
  constructor
  · rintro h ⟨L,d⟩
    have e := congrArg Projectivization.submodule (h (mk'' L d))
    rw [img,submodule_mk''] at e
    exact Subtype.ext e
  · intro h p
    apply submodule_injective
    rw [img]
    exact congrArg Subtype.val (h ⟨p.submodule,p.finrank_submodule⟩)

lemma special (hn : 2 ≤ n) (g : SL(n,F)) :
    ((∀ p : Point n F, g • p = p) ↔ g ∈ Subgroup.center SL(n,F)) ∧
    (g ∈ Subgroup.center SL(n,F) ↔ ∃ a : F, a ^ n = 1 ∧ g.val = a • 1) := by
  have hc := Centre.byTransvections F n (by omega)
  constructor
  · rw [hc.2.1.2,hc.1.1,← scalar hn]
    rfl
  · rw [← hc.2.1.1]
    exact ⟨fun h => ⟨g,h,rfl⟩,by rintro ⟨b,h,e⟩; exact (show b = g from Subtype.ext e) ▸ h⟩

lemma fixes (g : GL (Fin n) F) (x : Point n F) :
    g • x = x ↔ ∃! a : Fˣ, x.submodule ≤ E g a := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [smul_mk,mk_eq_mk_iff,submodule_mk]
    simp only [Submodule.span_singleton_le_iff_mem,memE]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,ha.symm,fun b hb => Units.ext (smul_left_injective F hv
        (hb.symm.trans ha.symm))⟩
    · rintro ⟨a,ha,_⟩
      exact ⟨a,ha.symm⟩

abbrev Others (p : Point n F) (L : Through p) :=
  {q : On L.val.val // q ≠ ⟨p,L.property⟩}

private def others (p : Point n F) :
    (Σ L : Through p, Others p L) ≃ {q : Point n F // q ≠ p} := by
  let f : (Σ L : Through p, Others p L) → {q : Point n F // q ≠ p} :=
    fun x => ⟨x.2.val.val,fun h => x.2.property (Subtype.ext h)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨L,x⟩ ⟨M,y⟩ he
    have e : x.val.val = y.val.val := congrArg Subtype.val he
    have h : p ≠ x.val.val := fun h => x.property (Subtype.ext h.symm)
    have t := (line _ _ h).2
    have hm : x.val.val.submodule ≤ M.val.val := by rw [e]; exact y.val.property
    have lm : L = M := Subtype.ext (Subtype.ext
      ((t L.val L.property x.val.property).trans (t M.val M.property hm).symm))
    subst M
    have xy : x = y := Subtype.ext (Subtype.ext e)
    rw [xy]
  · rintro ⟨q,hq⟩
    let L : Through p := ⟨⟨p.submodule ⊔ q.submodule,(line p q hq.symm).1⟩,le_sup_left⟩
    exact ⟨⟨L,⟨⟨q,le_sup_right⟩,fun h => hq (congrArg Subtype.val h)⟩⟩,rfl⟩

lemma card_ne {X : Type*} [Finite X] (x : X) :
    Nat.card {y // y ≠ x} = Nat.card X - 1 := by
  classical
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,
    Nat.card_eq_fintype_card]

lemma through [Finite F] (hn : 2 ≤ n) (p : Point n F) :
    Nat.card (Through p) = (Nat.card F ^ (n-1) - 1) / (Nat.card F - 1) := by
  classical
  have : Finite (Point n F) := finite_point
  let := Fintype.ofFinite (Through p)
  have eq := Nat.card_congr (others p)
  have he (L : Through p) : Nat.card (Others p L) = Nat.card F := by
    rw [Others,card_ne,count_l,Nat.add_sub_cancel]
  rw [Nat.card_sigma,Finset.sum_congr rfl (fun i _ => he i),Finset.sum_const,Finset.card_univ,
    smul_eq_mul,← Nat.card_eq_fintype_card,card_ne] at eq
  have hw := Projectivization.card' F (Vec n F)
  rw [Nat.card_fun,Nat.card_fin] at hw
  let q := Nat.card F
  let N := Nat.card (Point n F)
  let T := Nat.card (Through p)
  change q ^ n = N * (q - 1) + 1 at hw
  change T * q = N - 1 at eq
  have hq : 1 < q := Finite.one_lt_card
  have hN : 0 < N := by
    have : Nonempty (Point n F) := ⟨p⟩
    exact Nat.card_pos
  have hN' : N = T*q+1 := by omega
  have e : q^(n-1) = T*(q-1)+1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    rw [← pow_succ',Nat.sub_add_cancel (by omega),hw,hN']
    have hq' : q - 1 + 1 = q := by omega
    calc
      _ = T * q * (q-1) + (q-1+1) := by ring
      _ = _ := by rw [hq']; ring
  change T = (q^(n-1)-1)/(q-1)
  rw [e,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

lemma lines [Finite F] (hn : 2 ≤ n) :
    (Nat.card (Line n F) : ℚ) =
      (((Nat.card F : ℚ)^n-1)*((Nat.card F : ℚ)^(n-1)-1)) /
        (((Nat.card F : ℚ)^2-1)*((Nat.card F : ℚ)-1)) := by
  have e := (CountSubspaces.byOrbit F n 2 hn).1
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Nat.sub_zero,one_mul,
    zero_add,pow_one] at e
  rw [mul_comm ((_ : ℚ)^2-1),mul_div_mul_comm]
  exact e

lemma faithful (hn : 2 ≤ n) :
    FaithfulSMul PGL(Fin n,F) (Point n F) ∧ FaithfulSMul PSL(n,F) (Point n F) := by
  have hp : FaithfulSMul PGL(Fin n,F) (Point n F) := by
    rw [faithfulSMul_iff]
    intro a h
    obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective a
    rw [ProjGenLinGroup.mk_eq_one,(Centre.byTransvections F n (by omega)).1.1,← scalar hn]
    exact h
  refine ⟨hp,faithfulSMul_iff.mpr ?_⟩
  intro a h
  apply ProjectiveSpecialLinearGroup.toPGL_injective
  rw [map_one]
  apply faithfulSMul_iff.mp hp
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
  exact h

lemma disjoint (g : GL (Fin n) F) (a b : Fˣ) (h : a ≠ b) :
    Disjoint {p : Point n F | p.submodule ≤ E g a} {p : Point n F | p.submodule ≤ E g b} := by
  rw [Set.disjoint_left]
  intro p ha hb
  have ha' : p.submodule ≤ E g a := ha
  have hb' : p.submodule ≤ E g b := hb
  have hm : p.rep ∈ p.submodule := by
    have e := submodule_mk (K := F) p.rep p.rep_ne_zero
    rw [mk_rep] at e
    rw [e]
    exact Submodule.mem_span_singleton_self _
  exact h (Units.ext (smul_left_injective F p.rep_ne_zero
    (((memE g a _).mp (ha' hm)).symm.trans ((memE g b _).mp (hb' hm)))))

def Counts (n : ℕ) (F : Type*) [Field F] [Finite F] :=
  let _ := Fintype.ofFinite Fˣ
  let q := Nat.card F
  (∀ U : W n F, Nat.card (On U) = (q ^ finrank F U - 1) / (q - 1)) ∧
  Nat.card (Point n F) = (q^n - 1) / (q - 1) ∧
  Nat.card (Point n F) = ∑ i ∈ Finset.range n, q^i ∧
  Nat.card (Hyper n F) = Nat.card (Point n F) ∧
  (∀ L : Line n F, Nat.card (On L.val) = q+1) ∧
  (Nat.card (Line n F) : ℚ) = (((q : ℚ)^n-1)*((q : ℚ)^(n-1)-1)) /
        (((q : ℚ)^2-1)*((q : ℚ)-1)) ∧
  (∀ p : Point n F, Nat.card (Through p) = (q^(n-1) - 1) / (q - 1)) ∧
  ∀ g : GL (Fin n) F, Nat.card (Fixed g) =
    ∑ a : Fˣ, (q ^ finrank F (E g a) - 1) / (q - 1)

lemma counts (hn : 2 ≤ n) [Finite F] : Counts n F := by
  have r : finrank F (Vec n F) = n := by simp [Vec]
  refine ⟨count_on,?_,Projectivization.card_of_finrank F _ r,Nat.card_congr delta,
    count_l,lines hn,through hn,?_⟩
  · rw [count,r]
  · intro g
    let _ := Fintype.ofFinite Fˣ
    rw [← Nat.card_congr (pieces g),allE,Nat.card_sigma]
    exact Finset.sum_congr rfl fun a _ => count _

theorem space (n : ℕ) (F : Type*) [Field F] (hn : 2 ≤ n) :
    (∀ p q : Point n F, p ≠ q →
      finrank F ↥(p.submodule ⊔ q.submodule) = 2 ∧
      ∀ L : Line n F, p.submodule ≤ L.val → q.submodule ≤ L.val →
        L.val = p.submodule ⊔ q.submodule) ∧
    (∀ U V : Line 3 F, U ≠ V →
      ∃! p : Point 3 F, p.submodule ≤ U.val ∧ p.submodule ≤ V.val) ∧
    (∀ (g : GL (Fin n) F) (U : W n F), finrank F (image g U) = finrank F U ∧
      ∀ p : Point n F, p.submodule ≤ U ↔ (g • p).submodule ≤ image g U) ∧
    (∀ (g : GL (Fin n) F) (s : Set (Point n F)), collinear s ↔ collinear ((g • ·) '' s)) ∧
    (∀ g : GL (Fin n) F, (∀ p : Point n F, g • p = p) ↔ ∃ a : Fˣ, g.val = a.val • 1) ∧
    (FaithfulSMul PGL(Fin n,F) (Point n F) ∧ FaithfulSMul PSL(n,F) (Point n F)) ∧
    (∀ g : SL(n,F), ((∀ p : Point n F, g • p = p) ↔ g ∈ Subgroup.center SL(n,F)) ∧
      (g ∈ Subgroup.center SL(n,F) ↔ ∃ a : F, a ^ n = 1 ∧ g.val = a • 1)) ∧
    (∀ (g : GL (Fin n) F) (x : Point n F), g • x = x ↔ ∃! a : Fˣ, x.submodule ≤ E g a) ∧
    (∀ (g : GL (Fin n) F) (a b : Fˣ), a ≠ b →
      Disjoint {p : Point n F | p.submodule ≤ E g a} {p : Point n F | p.submodule ≤ E g b}) ∧
    (∀ (_ : Finite F), Counts n F) :=
  ⟨line,meet,fun g U => ⟨(act g).finrank_map_eq U,fun p => incidence g p U⟩,col,
    scalar hn,faithful hn,special hn,fixes,disjoint,fun _ => counts hn⟩

end
end Arche.Lessons.Astra.LinearProjectiveSpace1.Space
