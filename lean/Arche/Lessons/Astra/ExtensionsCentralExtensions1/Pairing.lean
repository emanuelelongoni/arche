import Arche.Lessons.LowDegree.BaerSum
import Mathlib.GroupTheory.Commutator.Basic

namespace Arche.Lessons.Astra.ExtensionsCentralExtensions1.Pairing
open Arche.Sections Arche.Lessons.LowDegree.BaerSum
open scoped commutatorElement
noncomputable section

variable {Q A G G' : Type*} [CommGroup Q] [AddCommGroup A] [Group G] [Group G']

-- Throughout the coefficient group is a trivial Q-module: Acts is exactly
-- the requirement that the kernel be central.
local instance trivial : DistribMulAction Q A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  smul_zero _ := rfl

variable (Q A) in
def Alt : AddSubgroup (Q → Q → A) where
  carrier := {c | (∀ x y z, c (x*y) z = c x z + c y z) ∧
    (∀ x y z, c x (y*z) = c x y + c x z) ∧ (∀ x, c x x = 0) ∧ ∀ x y, c y x = -c x y}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨a1,a2,a3,a4⟩ ⟨b1,b2,b3,b4⟩
    refine ⟨fun x y z => ?_,fun x y z => ?_,fun x => ?_,fun x y => ?_⟩
    · simp only [Pi.add_apply,a1,b1]; abel
    · simp only [Pi.add_apply,a2,b2]; abel
    · simp [a3,b3]
    · simp only [Pi.add_apply,a4 x y,b4 x y]; abel
  neg_mem' := by
    rintro a ⟨a1,a2,a3,a4⟩
    refine ⟨fun x y z => ?_,fun x y z => ?_,fun x => ?_,fun x y => ?_⟩
    · simp only [Pi.neg_apply,a1]; abel
    · simp only [Pi.neg_apply,a2]; abel
    · simp [a3]
    · simp only [Pi.neg_apply,a4 x y]

def skew (f : Q → Q → A) (x y : Q) := f x y - f y x

def Descent (Φ : H2 Q A →+ Alt Q A) : Prop :=
  ∀ f : Z2 Q A, (Φ (QuotientAddGroup.mk f)).val = skew f.val

lemma descend (ha : ∀ f : Z2 Q A, skew f.val ∈ Alt Q A) :
    ∃ Φ : H2 Q A →+ Alt Q A, Descent Φ := by
  let ψ : Z2 Q A →+ Alt Q A := {
    toFun f := ⟨_,ha f⟩
    map_zero' := by ext x y; change (0:A)-0 = 0; simp
    map_add' := by
      intro f g
      apply Subtype.ext; funext x y
      change f.val x y + g.val x y - (f.val y x + g.val y x) =
        (f.val x y - f.val y x) + (g.val x y - g.val y x)
      abel }
  have hb : B2 Q A ≤ ψ.ker := by
    rintro f ⟨b,_,h⟩
    apply AddMonoidHom.mem_ker.mpr
    apply Subtype.ext; funext x y
    change f.val x y - f.val y x = 0
    rw [h,h,mul_comm x y]
    change b x + b y - b (y*x) - (b y + b x - b (y*x)) = 0
    abel
  exact ⟨QuotientAddGroup.lift _ ψ hb,fun _ => rfl⟩

variable {S : GroupExtension (Multiplicative A) G Q}
  {T : GroupExtension (Multiplicative A) G' Q}

lemma section_comm (s : S.Section) (x y : Q) :
    inc S (skew (factor s) x y) = ⁅s x,s y⁆ := by
  rw [skew,sub_eq_add_neg,inc_add,inc_neg,entry,entry,mul_comm y x,commutatorElement_def]
  group

variable [Acts S]

lemma central (g : G) (a : A) : g * inc S a * g⁻¹ = inc S a :=
  Acts.conj (S:=S) g a

omit [Acts S] in
lemma shift {g h : G} (e : S.rightHom g = S.rightHom h) : ∃ a : A, g = h * inc S a := by
  obtain ⟨a,ha⟩ := kernel S (e:=h⁻¹*g) (by rw [map_mul,map_inv,e,inv_mul_cancel])
  exact ⟨a,by rw [ha,mul_inv_cancel_left]⟩

lemma lift_comm (s : S.Section) (g h : G) :
    inc S (skew (factor s) (S.rightHom g) (S.rightHom h)) = ⁅g,h⁆ := by
  obtain ⟨a,ha⟩ := shift (s.rightHom_section (S.rightHom g))
  obtain ⟨b,hb⟩ := shift (s.rightHom_section (S.rightHom h))
  have vanish (x : G) (u : A) : ⁅x,inc S u⁆ = 1 := by
    rw [commutatorElement_def,central,mul_inv_cancel]
  rw [section_comm,ha,hb,commutatorElement_mul_left_eq_conj_mul,
    ← commutatorElement_inv,vanish,commutatorElement_mul_right_eq_mul_conj,vanish]
  simp

lemma comm_alt (s : S.Section) : skew (factor s) ∈ Alt Q A := by
  let c := skew (factor s)
  have he (x y) : inc S (c x y) = ⁅s x,s y⁆ := section_comm s x y
  have hc (g : G) (x y : Q) : g * ⁅s x,s y⁆ * g⁻¹ = ⁅s x,s y⁆ := by
    rw [← he,central]
  refine ⟨fun x y z => ?_,fun x y z => ?_,fun x => ?_,fun x y => ?_⟩
  · have h := lift_comm s (s x * s y) (s z)
    rw [map_mul,s.rightHom_section,s.rightHom_section,s.rightHom_section,
      commutatorElement_mul_left_eq_conj_mul,hc] at h
    apply inj (S:=S)
    change inc S (c (x*y) z) = inc S (c x z + c y z)
    rw [add_comm,inc_add,he y z,he x z]; exact h
  · have h := lift_comm s (s x) (s y * s z)
    rw [map_mul,s.rightHom_section,s.rightHom_section,s.rightHom_section,
      commutatorElement_mul_right_eq_mul_conj,mul_assoc,mul_assoc,
      ← mul_assoc (s y) _ (s y)⁻¹,hc] at h
    apply inj (S:=S)
    change inc S (c x (y*z)) = inc S (c x y + c x z)
    rw [inc_add,he x y,he x z]; exact h
  · apply inj (S:=S)
    rw [section_comm,inc_zero,commutatorElement_self]
  · apply inj (S:=S)
    rw [inc_neg,section_comm,section_comm,commutatorElement_inv]

lemma twist_alt (f : Z2 Q A) : skew f.val ∈ Alt Q A := by
  have h : factor (Twist.sect f) = f.val := funext fun x => funext (Twist.factor_eq f x)
  exact h ▸ comm_alt (Twist.sect f)

variable (S) in
def Symmetric (s : S.Section) : Prop := ∀ x y, factor s x y = factor s y x

variable (S) in
def Valid (Φ : H2 Q A →+ Alt Q A) : Prop :=
  let c := Φ (cls S)
  (∀ g h : G, inc S (c.val (S.rightHom g) (S.rightHom h)) = ⁅g,h⁆) ∧
  (∀ s : S.Section, s 1 = 1 → c.val = skew (factor s)) ∧
  (IsMulCommutative G ↔ c = 0) ∧
  (c = 0 ↔ ∃ s : S.Section, s 1 = 1 ∧ Symmetric S s) ∧
  (c = 0 ↔ ∀ s : S.Section, s 1 = 1 → Symmetric S s)

lemma formula {Φ : H2 Q A →+ Alt Q A} (h : Descent Φ) (s : S.Section) (hs : s 1 = 1) :
    (Φ (cls S)).val = skew (factor s) := by
  rw [anySection s hs]
  exact h (cocyc s hs)

lemma valid {Φ : H2 Q A →+ Alt Q A} (h : Descent Φ)
    (l : ∀ g k : G, inc S ((Φ (cls S)).val (S.rightHom g) (S.rightHom k)) = ⁅g,k⁆) :
    Valid S Φ := by
  have sym (s : S.Section) (hs : s 1 = 1) : Φ (cls S) = 0 ↔ Symmetric S s := by
    rw [Subtype.ext_iff,formula h s hs]
    change skew (factor s) = 0 ↔ _
    simp only [funext_iff,Pi.zero_apply,skew,sub_eq_zero,Symmetric]
  obtain ⟨s,hs⟩ := normalised S
  refine ⟨l,formula h,⟨?_,?_⟩,⟨fun he => ⟨s,hs,(sym s hs).mp he⟩,?_⟩,
    ⟨fun e u hu => (sym u hu).mp e,fun e => (sym s hs).mpr (e s hs)⟩⟩
  · intro hc
    apply Subtype.ext; funext x y
    obtain ⟨g,rfl⟩ := S.rightHom_surjective x
    obtain ⟨k,rfl⟩ := S.rightHom_surjective y
    apply inj (S:=S)
    change inc S ((Φ (cls S)).val _ _) = inc S 0
    rw [l,inc_zero,commutatorElement_eq_one_iff_mul_comm]
    exact hc.is_comm.comm _ _
  · intro hz
    refine ⟨⟨fun g k => commutatorElement_eq_one_iff_mul_comm.mp ?_⟩⟩
    rw [← l,hz]
    exact inc_zero
  · rintro ⟨u,hu,hsym⟩
    exact (sym u hu).mpr hsym

variable [Acts T]

lemma natural {Φ : H2 Q A →+ Alt Q A} (h : Valid S Φ) (k : Valid T Φ) (e : S.Equiv T) :
    Φ (cls S) = Φ (cls T) := by
  apply Subtype.ext; funext x y
  obtain ⟨g,rfl⟩ := S.rightHom_surjective x
  obtain ⟨u,rfl⟩ := S.rightHom_surjective y
  apply inj (S:=T)
  have f := k.1 (e g) (e u)
  rw [e.rightHom_map,e.rightHom_map] at f
  rw [f,← map_commutatorElement,← h.1]
  exact (e.map_inl _).symm

variable (Q A) in
def Claim : Prop := ∃ Φ : H2 Q A →+ Alt Q A, Descent Φ ∧
    (∀ {E : Type*} [Group E] (U : GroupExtension (Multiplicative A) E Q) [Acts U], Valid U Φ) ∧
    ∀ {E E' : Type*} [Group E] [Group E'] (U : GroupExtension (Multiplicative A) E Q)
      (V : GroupExtension (Multiplicative A) E' Q) [Acts U] [Acts V],
      U.Equiv V → Φ (cls U) = Φ (cls V)

lemma lifted {Φ : H2 Q A →+ Alt Q A} (h : Descent Φ) : Valid S Φ := by
  obtain ⟨s,hs⟩ := normalised S
  apply valid h
  intro g k
  rw [formula h s hs]
  exact lift_comm s g k

theorem by_lifts (Q A : Type*) [CommGroup Q] [AddCommGroup A] : Claim Q A := by
  obtain ⟨Φ,h⟩ := descend (Q:=Q) (A:=A) twist_alt
  refine ⟨Φ,h,?_,?_⟩
  · intro E _ U _
    exact lifted h
  · intro E E' _ _ U V _ _
    exact natural (lifted h) (lifted h)

-- The independent proof starts with the cocycle identity, using the triples
-- (x,y,z), (z,x,y) and (x,z,y).
lemma algebra (f : Z2 Q A) : skew f.val ∈ Alt Q A := by
  have eq (x y z) : f.val y z + f.val x (y*z) = f.val x y + f.val (x*y) z :=
    f.property.2 x y z
  have first (x y z) : f.val (x*y) z = f.val y z + f.val x (y*z) - f.val x y := by
    rw [eq]; abel
  have second (x y z) : f.val z (x*y) = f.val z x + f.val (z*x) y - f.val x y := by
    rw [← eq]; abel
  have left (x y z) : skew f.val (x*y) z = skew f.val x z + skew f.val y z := by
    unfold skew
    rw [first x y z,second x y z,mul_comm z x,first x z y,mul_comm z y]
    abel
  have flip (x y) : skew f.val y x = -skew f.val x y := by unfold skew; abel
  refine ⟨left,?_,fun x => sub_self _,flip⟩
  intro x y z
  rw [flip (y*z) x,left,flip x y,flip x z]
  abel

-- In distinct nonidentity fibres a normalized section may choose the two
-- prescribed representatives simultaneously.
omit [Acts S] in
lemma through (s : S.Section) (hs : s 1 = 1) (g h : G)
    (hg : S.rightHom g ≠ 1) (hh : S.rightHom h ≠ 1)
    (ne : S.rightHom g ≠ S.rightHom h) :
    ∃ r : S.Section, r 1 = 1 ∧ r (S.rightHom g) = g ∧ r (S.rightHom h) = h := by
  classical
  let r : S.Section := ⟨fun x => if x = S.rightHom g then g else
    if x = S.rightHom h then h else s x,fun x => by
      dsimp only
      split_ifs with h1 h2
      · exact h1.symm
      · exact h2.symm
      · exact s.rightHom_section x⟩
  exact ⟨r,by simp [r,hg.symm,hh.symm,hs],by simp [r],by simp [r,ne.symm]⟩

lemma factored {Φ : H2 Q A →+ Alt Q A} (h : Descent Φ) : Valid S Φ := by
  obtain ⟨s,hs⟩ := normalised S
  apply valid h
  intro g k
  by_cases hg : S.rightHom g = 1
  · obtain ⟨a,ha⟩ := kernel S hg
    rw [formula h s hs,hg,skew,(margins s hs 1 _).1,(margins s hs _ 1).2,sub_self,inc_zero,← ha]
    exact (commutatorElement_eq_one_iff_mul_comm.mpr (mul_inv_eq_iff_eq_mul.mp
      (central (S:=S) k a)).symm).symm
  by_cases hk : S.rightHom k = 1
  · obtain ⟨a,ha⟩ := kernel S hk
    rw [formula h s hs,hk,skew,(margins s hs 1 _).1,(margins s hs _ 1).2,sub_self,inc_zero,← ha]
    exact (commutatorElement_eq_one_iff_mul_comm.mpr (mul_inv_eq_iff_eq_mul.mp
      (central (S:=S) g a))).symm
  by_cases eq : S.rightHom g = S.rightHom k
  · obtain ⟨a,ha⟩ := shift eq.symm
    rw [formula h s hs,eq,skew,sub_self,inc_zero,ha,eq_comm,commutatorElement_eq_one_iff_mul_comm]
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp (central (S:=S) g a),← mul_assoc]
  obtain ⟨r,hr,rg,rk⟩ := through s hs g k hg hk eq
  rw [formula h r hr,section_comm,rg,rk]

theorem by_factor (Q A : Type*) [CommGroup Q] [AddCommGroup A] : Claim Q A := by
  obtain ⟨Φ,h⟩ := descend (Q:=Q) (A:=A) algebra
  refine ⟨Φ,h,?_,?_⟩
  · intro E _ U _
    exact factored h
  · intro E E' _ _ U V _ _ e
    exact congrArg Φ (invariant e)

end
end Arche.Lessons.Astra.ExtensionsCentralExtensions1.Pairing
