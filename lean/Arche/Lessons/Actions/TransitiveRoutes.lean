import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Actions.TransitiveRoutes
open MulAction MulOpposite
open scoped Pointwise
variable {G X Y W : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G W]

def L (H : Subgroup G) (a : G) := a • (H : Set G)
def R (H : Subgroup G) (a : G) := op a • (H : Set G)

-- Statements on representatives include descent and the full action laws.
def LeftFacts (H : Subgroup G) :=
  (∀ a x y, L H x = L H y → L H (a*x) = L H (a*y)) ∧
  (∀ a x, L H (a⁻¹*(a*x)) = L H x ∧ L H (a*(a⁻¹*x)) = L H x) ∧
  (∀ x, L H (1*x) = L H x) ∧ (∀ a b x, L H ((a*b)*x) = L H (a*(b*x))) ∧
  (∀ a, L H (a*1) = L H a) ∧ (∀ g a, L H (g*a) = L H a ↔ a⁻¹*g*a ∈ H) ∧
  (∀ g, L H (g*1) = L H 1 ↔ g ∈ H)

theorem translation (H : Subgroup G) :
    orbit G (H : Set G) = Set.range (L H) ∧ IsPretransitive G (orbit G (H : Set G)) ∧
      LeftFacts H := by
  -- s1–s3: restrict translation to the orbit, without choosing representatives.
  have s2 (a x : G) : L H (a*x) = a • L H x := mul_smul a x _
  have s3 (a x y : G) (e : L H x = L H y) : L H (a*x) = L H (a*y) := by
    rw [s2,e,s2]
  have base (a : G) : L H (a*1) = L H a := by rw [mul_one]
  have s4 (a x : G) : L H (a⁻¹*(a*x)) = L H x ∧ L H (a*(a⁻¹*x)) = L H x := by
    simp only [s2, inv_smul_smul, smul_inv_smul, and_self]
  have s5 (y : G) : L H y = (H : Set G) ↔ y ∈ H :=
    ⟨mem_leftCoset_leftCoset H.toSubmonoid, leftCoset_mem_leftCoset H⟩
  have s6 (g a : G) : L H (g*a) = L H a ↔ a⁻¹*g*a ∈ H := by
    rw [← s5,mul_assoc,s2 a⁻¹,show (H : Set G) = a⁻¹ • L H a by simp [L]]
    exact (MulAction.injective a⁻¹).eq_iff.symm
  exact ⟨rfl,inferInstance,s3,s4,fun x => by rw [s2,one_smul],fun a b x => by
    rw [s2,s2 a,s2 b,mul_smul],base,s6,fun g => by simpa using s6 g 1⟩

def kernel (H : Subgroup G) := (toPermHom G (G ⧸ H)).ker

theorem direct (H : Subgroup G) :
    LeftFacts H ∧ (∀ a x : G, toPermHom G (G ⧸ H) a ↑x = ↑(a*x)) ∧ kernel H = H.normalCore ∧ (kernel H).Normal ∧ kernel H ≤ H ∧
    (∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ kernel H) ∧
    (kernel H = ⊥ ↔ ∀ N : Subgroup G, N.Normal → N ≤ H → N = ⊥) ∧
    (H.Normal → kernel H = H) ∧
    (∀ [H.FiniteIndex], Nonempty (Equiv.Perm (G ⧸ H) ≃* Equiv.Perm (Fin H.index))) := by
  have s1 (a x y : G) : L H x = L H y → L H (a*x) = L H (a*y) := by
    unfold L
    rw [leftCoset_eq_iff,leftCoset_eq_iff]
    simp
  have s2 (a x : G) : L H (a⁻¹*(a*x)) = L H x ∧ L H (a*(a⁻¹*x)) = L H x := by simp
  have s3 (a b x : G) : L H ((a*b)*x) = L H (a*(b*x)) := by rw [mul_assoc]
  have s4 (a : G) : L H (a*1) = L H a := by simp
  have s5 (g a : G) : L H (g*a) = L H a ↔ a⁻¹*g*a ∈ H := by
    unfold L
    rw [eq_comm,leftCoset_eq_iff,mul_assoc]
  have s6 : kernel H = H.normalCore := by
    ext g
    unfold kernel
    rw [MonoidHom.mem_ker,Equiv.Perm.ext_iff,QuotientGroup.forall_mk]
    change (∀ a : G, (↑(g*a) : G ⧸ H) = ↑a) ↔ _
    have eq (a : G) : (↑(g*a) : G ⧸ H) = ↑a ↔ L H (g*a) = L H a := by
      rw [s5,eq_comm,QuotientGroup.eq,mul_assoc]
    simp_rw [eq,s5]
    exact ⟨fun h a => by simpa using h a⁻¹,fun h a => by simpa using h a⁻¹⟩
  refine ⟨⟨s1,s2,by simp,s3,s4,s5,fun g => by simpa using s5 g 1⟩,fun _ _ => rfl,s6,?_⟩
  rw [s6]
  have largest (N : Subgroup G) (hn : N.Normal) (le : N ≤ H) : N ≤ H.normalCore :=
    Subgroup.normal_le_normalCore.mpr le
  -- s7
  refine ⟨H.normalCore_normal,H.normalCore_le,largest,⟨fun h N hn le =>
    bot_unique (h ▸ largest N hn le),fun h => h _ H.normalCore_normal H.normalCore_le⟩,?_,?_⟩
  · intro hn
    exact le_antisymm H.normalCore_le (fun g hg a => hn.conj_mem g hg a)
  · -- The finite-index observation following the five conclusions.
    intro _
    classical
    let _ := Fintype.ofFinite (G ⧸ H)
    let e := Fintype.equivFinOfCardEq (α := G ⧸ H) (n := H.index)
      (by rw [← Nat.card_eq_fintype_card]; rfl)
    exact ⟨{ e.permCongr with map_mul' := by intros; ext; simp }⟩

def RightFacts (H : Subgroup G) :=
  (∀ g a b, R H a = R H b → R H (a*g⁻¹) = R H (b*g⁻¹)) ∧
  (∀ a, R H (a*1⁻¹) = R H a) ∧
  (∀ g k a, R H (a*k⁻¹*g⁻¹) = R H (a*(g*k)⁻¹)) ∧
  (∀ a, R H (1*(a⁻¹)⁻¹) = R H a) ∧
  (∀ g a, R H (a*g⁻¹) = R H a ↔ a*g*a⁻¹ ∈ H) ∧
  (∀ g, (∀ a, R H (a*g⁻¹) = R H a) ↔ g ∈ H.normalCore) ∧
  (∀ a b, L H a = L H b ↔ R H a⁻¹ = R H b⁻¹) ∧
  (∀ a, R H (a⁻¹)⁻¹ = R H a) ∧
  (∀ g a, R H (g*a)⁻¹ = R H (a⁻¹*g⁻¹))

theorem rightDirect (H : Subgroup G) : RightFacts H ∧
    ((∀ g a b, R H a = R H b → R H (g*a) = R H (g*b)) ↔ H.Normal) ∧
    (H.Normal → ∀ g a, R H a = L H a ∧ R H (g*a) = L H (g*a)) := by
  have test (a b : G) : R H a = R H b ↔ a*b⁻¹ ∈ H := by
    unfold R
    rw [eq_comm,rightCoset_eq_iff]
  have s1 (g a b : G) : R H a = R H b → R H (a*g⁻¹) = R H (b*g⁻¹) := by
    rw [test,test]
    simp [← mul_assoc]
  have s4 (g a : G) : R H (a*g⁻¹) = R H a ↔ a*g*a⁻¹ ∈ H := by
    rw [test,← H.inv_mem_iff (x := a*g⁻¹*a⁻¹)]
    simp [mul_assoc]
  have s5 (g : G) : (∀ a, R H (a*g⁻¹) = R H a) ↔ g ∈ H.normalCore := by
    simp_rw [s4]
    rfl
  have s6 (a b : G) : L H a = L H b ↔ R H a⁻¹ = R H b⁻¹ := by
    unfold L
    rw [leftCoset_eq_iff,test,inv_inv]
  -- s2, s3, s7 and s8 are the product and double inverse laws.
  refine ⟨⟨s1,by simp,by simp [mul_assoc],by simp,s4,s5,s6,by simp,by simp⟩,⟨?_,?_⟩,?_⟩
  · -- s10
    intro h
    exact ⟨fun a ha g => by simpa using (test _ _).mp (h g a 1 ((test _ _).mpr (by simpa)))⟩
  · -- s9
    intro hn g a b e
    apply (test _ _).mpr
    simpa [mul_assoc] using hn.conj_mem _ ((test _ _).mp e) g
  · -- s11
    intro hn g a
    exact ⟨((normal_iff_eq_cosets H).mp hn a).symm,((normal_iff_eq_cosets H).mp hn _).symm⟩

def T (g : G) (S : Set G) := (g • S⁻¹)⁻¹

lemma carry {A B : Type*} [MulAction G A] (β : A ≃ B) :
    let act := fun (g : G) (y : B) => β (g • β.symm y)
    (∀ y, act 1 y = y) ∧ (∀ g k y, act g (act k y) = act (g*k) y) ∧
    (∀ g x, act g (β x) = β (g • x)) := by
  simp [mul_smul]

theorem transport (H : Subgroup G) :
    (∀ a, (L H a)⁻¹ = R H a⁻¹) ∧ (∀ a, (R H a)⁻¹ = L H a⁻¹) ∧
    (∀ g a, T g (R H a) = R H (a*g⁻¹)) ∧ RightFacts H := by
  have s1 (a : G) : (L H a)⁻¹ = R H a⁻¹ := by
    ext x
    unfold L R
    rw [Set.mem_inv,mem_leftCoset_iff,mem_rightCoset_iff,inv_inv]
    simp only [SetLike.mem_coe,← mul_inv_rev,H.inv_mem_iff]
  have s2 (a : G) : (R H a)⁻¹ = L H a⁻¹ := by
    simpa using congrArg Inv.inv (s1 a⁻¹).symm
  -- s3: conjugate translation by the involution of the powerset.
  let β : Set G ≃ Set G := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
  have unit : ∀ S : Set G, T 1 S = S := (carry (G := G) β).1
  have comp : ∀ g k : G, ∀ S : Set G, T g (T k S) = T (g*k) S := (carry (G := G) β).2.1
  have equiv : ∀ g : G, ∀ S : Set G, T g S⁻¹ = (g • S)⁻¹ := (carry (G := G) β).2.2
  have s4 (g a : G) : T g (R H a) = R H (a*g⁻¹) := by
    unfold T
    rw [s2,show g • L H a⁻¹ = L H (g*a⁻¹) from (mul_smul ..).symm,s1]
    simp
  -- s5: transfer the orbit, stabilisers and their intersection.
  obtain ⟨_,_,_,_,_,_,reach,fix,_⟩ := translation H
  have trans (a : G) : R H (1*(a⁻¹)⁻¹) = R H a := by
    simpa only [s1,mul_inv_rev,inv_one,inv_inv] using congrArg Inv.inv (reach a⁻¹)
  have stab (g a : G) : R H (a*g⁻¹) = R H a ↔ a*g*a⁻¹ ∈ H := by
    rw [← s4,← inv_inj]
    unfold T
    rw [inv_inv,s2,show g • L H a⁻¹ = L H (g*a⁻¹) from (mul_smul ..).symm,fix,inv_inv]
  have ker (g : G) : (∀ a, R H (a*g⁻¹) = R H a) ↔ g ∈ H.normalCore := by
    rw [← (direct H).2.2.1]
    unfold kernel
    rw [MonoidHom.mem_ker,Equiv.Perm.ext_iff,QuotientGroup.forall_mk]
    change _ ↔ ∀ b : G, (↑(g*b) : G ⧸ H) = ↑b
    have transfer (b : G) : R H (b⁻¹*g⁻¹) = R H b⁻¹ ↔ (↑(g*b) : G ⧸ H) = ↑b := by
      rw [stab,eq_comm (a := (↑(g*b) : G ⧸ H)),QuotientGroup.eq,inv_inv,mul_assoc]
    exact ⟨fun h b => (transfer b).mp (h _), fun h a => by
      simpa using (transfer a⁻¹).mpr (h a⁻¹)⟩
  refine ⟨s1,s2,s4,fun g a b e => by rw [← s4,← s4,e],
    fun a => by rw [← s4,unit],fun g k a => by rw [← s4,← s4,comp,s4],
    trans,stab,ker,fun a b => by rw [← s1,← s1,inv_inj],by simp,?_⟩
  intro g a
  rw [← s4,← s1,← s1,equiv]
  exact congrArg Inv.inv (mul_smul ..)

theorem conjugate (x : X) (g : G) :
    (∀ h : G, h ∈ stabilizer G (g • x) ↔ g⁻¹*h*g ∈ stabilizer G x) ∧
    Nonempty (stabilizer G x ≃ stabilizer G (g • x)) ∧
    ((stabilizer G x).Normal → stabilizer G (g • x) = stabilizer G x) := by
  have s1 (h : G) : h ∈ stabilizer G (g • x) ↔ g⁻¹*h*g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff,mem_stabilizer_iff,mul_smul,mul_smul,inv_smul_eq_iff]
  refine ⟨s1,⟨{
    toFun := fun k => ⟨g*k.val*g⁻¹,(s1 _).mpr (by simp [mul_assoc,k.property])⟩
    invFun := fun m => ⟨g⁻¹*m.val*g,(s1 _).mp m.property⟩
    left_inv := fun k => Subtype.ext (by simp [mul_assoc])
    right_inv := fun m => Subtype.ext (by simp [mul_assoc]) }⟩,?_⟩
  -- s3
  intro hn
  ext h
  rw [s1]
  exact ⟨fun e => by simpa [mul_assoc] using hn.conj_mem _ e g,
    fun e => by simpa using hn.conj_mem _ e g⁻¹⟩

theorem orbitMap (x : X) (H : Subgroup G) :
    (∃ f : G ⧸ stabilizer G x → X, (∀ g : G, f ↑g = g • x) ∧ Function.Injective f ∧
      Set.range f = orbit G x ∧ (∀ k : G, ∀ q, f (k • q) = k • f q) ∧
      (orbit G x = Set.univ → Function.Bijective f)) ∧
    (∀ a : G, a • ((1 : G) : G ⧸ H) = ↑a) ∧ stabilizer G ((1 : G) : G ⧸ H) = H := by
  have fibre (a b : G) : a • x = b • x ↔ a ∈ L (stabilizer G x) b := by
    unfold L
    rw [mem_leftCoset_iff,SetLike.mem_coe,mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
  have s1 (a b : G) : a • x = b • x ↔ (a : G ⧸ stabilizer G x) = ↑b := by
    rw [fibre,eq_comm (a := (a : G ⧸ stabilizer G x)),QuotientGroup.eq]
    exact mem_leftCoset_iff b
  let f : G ⧸ stabilizer G x → X := Quotient.lift (fun g : G => g • x)
    (fun a b e => (s1 a b).mpr (Quotient.sound e))
  have s2 : Function.Injective f := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ a =>
      induction q using Quotient.inductionOn with
      | _ b => exact (s1 a b).mp
  have s3 : Set.range f = orbit G x := by
    ext y
    exact ⟨by rintro ⟨q,rfl⟩; induction q using Quotient.inductionOn with
              | _ a => exact ⟨a,rfl⟩,
      by rintro ⟨g,rfl⟩; exact ⟨↑g,rfl⟩⟩
  have s4 (k : G) (q : G ⧸ stabilizer G x) : f (k • q) = k • f q := by
    induction q using Quotient.inductionOn with
    | _ a => exact mul_smul k a x
  -- s5–s6: injective with the indicated range, surjective in the transitive case.
  refine ⟨⟨f,fun _ => rfl,s2,s3,s4,fun h => ⟨s2,Set.range_eq_univ.mp (s3.trans h)⟩⟩,?_,?_⟩
  -- s7
  · intro a
    change (↑(a*1) : G ⧸ H) = ↑a
    rw [mul_one]
  · ext g
    change (↑(g*1) : G ⧸ H) = ↑(1:G) ↔ _
    rw [eq_comm,QuotientGroup.eq]
    simp

theorem oneOrbit (x : X) (tr : ∀ a b : X, ∃ g : G, g • a = b) :
    (∀ y : X, orbit G y = Set.univ) ∧ Nonempty (X ≃ G ⧸ stabilizer G x) ∧
    (Finite G → Finite X ∧ Nat.card X * Nat.card (stabilizer G x) = Nat.card G ∧
      Nat.card X ∣ Nat.card G) ∧
    (∀ y : X, ∃ g : G, ∀ h : G, h ∈ stabilizer G y ↔ g⁻¹*h*g ∈ stabilizer G x) ∧
    (∀ g : G, ∀ h : G, h ∈ stabilizer G (g • x) ↔ g⁻¹*h*g ∈ stabilizer G x) ∧
    (∀ y : X, Nonempty (stabilizer G x ≃ stabilizer G y)) ∧
    (Finite X → Nat.card X = ∑ y ∈ ({x} : Finset X), (stabilizer G y).index) ∧
    (∀ y : X, (∀ g : G, g • y = y) → ∀ z, z = y) := by
  have s1 (y : X) : orbit G y = Set.univ := Set.eq_univ_of_forall (tr y)
  let e : X ≃ G ⧸ stabilizer G x :=
    (Equiv.Set.univ X).symm.trans ((Set.equivOfEq (s1 x).symm).trans
      (orbitEquivQuotientStabilizer G x))
  have count : Nat.card X = (stabilizer G x).index := Nat.card_congr e
  refine ⟨s1,⟨e⟩,?_,?_,fun g => (conjugate x g).1,?_,?_,?_⟩
  · -- s2
    intro h
    have product : Nat.card X * Nat.card (stabilizer G x) = Nat.card G := by
      rw [count,Subgroup.index_mul_card]
    exact ⟨Finite.of_surjective (fun g : G => g • x) (tr x),product,⟨_,product.symm⟩⟩
  · -- s3, s4
    intro y
    obtain ⟨g,rfl⟩ := tr x y
    exact ⟨g,(conjugate x g).1⟩
  · -- s5
    intro y
    obtain ⟨g,rfl⟩ := tr x y
    exact (conjugate x g).2.1
  · -- s6
    intro _
    simpa using count
  · -- s7
    intro y h z
    obtain ⟨g,rfl⟩ := tr y z
    exact h g

def respects (G : Type*) [Group G] {A B : Type*} [MulAction G A] [MulAction G B]
    (f : A → B) := ∀ (g : G) a, f (g • a) = g • f a

lemma compose {f : X → Y} {k : Y → W} (h : respects G f) (j : respects G k) :
    respects G (k ∘ f) := by
  intro g x
  simp only [Function.comp_apply,h g,j g]

lemma inverse (e : X ≃ Y) (h : respects G e) : respects G e.symm := by
  intro g y
  apply e.injective
  rw [h,e.apply_symm_apply,e.apply_symm_apply]

lemma enlarge {f : X → Y} (h : respects G f) (x : X) :
    stabilizer G x ≤ stabilizer G (f x) := by
  intro g hg
  rw [mem_stabilizer_iff,← h,mem_stabilizer_iff.mp hg]

lemma imageOrbit {f : X → Y} (h : respects G f) (x : X) :
    f '' orbit G x = orbit G (f x) := by
  ext y
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,(h g x).symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,mem_orbit x g,h g x⟩

def fixed (A : Type*) [MulAction G A] (D : Subgroup G) : Set A :=
  {a | D ≤ stabilizer G a}

lemma sendsFixed {f : X → Y} (h : respects G f) (D : Subgroup G) :
    Set.MapsTo f (fixed X D) (fixed Y D) := fun x hx => le_trans hx (enlarge h x)

theorem maps (f : X → Y) (h : respects G f) :
    (∀ k : Y → W, respects G k → respects G (k ∘ f)) ∧
    (∀ e : X ≃ Y, respects G e → respects G e.symm) ∧
    respects G (id : X → X) ∧
    (∀ (e : X ≃ Y) (j : Y ≃ W), respects G e → respects G j → respects G (e.trans j)) ∧
    (∃ A : Subgroup (Equiv.Perm X), ∀ e, e ∈ A ↔ respects G e) ∧
    (∀ x, stabilizer G x ≤ stabilizer G (f x) ∧
      (Function.Injective f → stabilizer G x = stabilizer G (f x))) ∧
    (∀ x, f '' orbit G x = orbit G (f x)) ∧
    (∀ D : Subgroup G, Set.MapsTo f (fixed X D) (fixed Y D)) ∧
    (∀ x, Finite (orbit G x) → Finite (orbit G (f x)) ∧
      Nat.card (orbit G (f x)) ∣ Nat.card (orbit G x)) ∧
    (Function.Bijective f →
      (∀ x, stabilizer G (f x) = stabilizer G x) ∧
      (∀ x, Nonempty (orbit G x ≃ orbit G (f x))) ∧
      (toPermHom G X).ker = (toPermHom G Y).ker ∧
      (∀ D : Subgroup G, Nonempty (fixed X D ≃ fixed Y D)) ∧
      (∀ g : G, Nonempty ({x : X // g • x = x} ≃ {y : Y // g • y = y}))) := by
  -- s1–s3: identity, symmetry and composition for action isomorphisms.
  refine ⟨fun _ => compose h,inverse,fun _ _ => rfl,fun i j a b => compose (f := ⇑i) (k := ⇑j) a b,
    ⟨{ carrier := {e | respects G e}
       one_mem' := fun _ _ => rfl
       mul_mem' := fun ha hb => compose hb ha
       inv_mem' := fun ha => inverse _ ha },fun _ => Iff.rfl⟩,?_,
    imageOrbit h,sendsFixed h,?_,?_⟩
  · -- s4 (s5 and s6 are imageOrbit and sendsFixed)
    intro x
    refine ⟨enlarge h x,fun inj => le_antisymm (enlarge h x) ?_⟩
    intro g hg
    apply mem_stabilizer_iff.mpr
    apply inj
    rw [h,mem_stabilizer_iff.mp hg]
  · -- s7
    intro x fin
    have idx := Subgroup.relIndex_mul_index (enlarge h x)
    have dvd : Nat.card (orbit G (f x)) ∣ Nat.card (orbit G x) := by
      rw [Nat.card_congr (orbitEquivQuotientStabilizer G x),
          Nat.card_congr (orbitEquivQuotientStabilizer G (f x))]
      exact ⟨_,idx.symm.trans (Nat.mul_comm ..)⟩
    have : Nonempty (orbit G x) := ⟨⟨x,mem_orbit_self x⟩⟩
    exact ⟨Nat.finite_of_card_ne_zero (ne_of_gt (Nat.pos_of_dvd_of_pos dvd Nat.card_pos)),dvd⟩
  intro bij
  let e := Equiv.ofBijective f bij
  have he : respects G e := h
  have back := inverse e he
  have s8 (x : X) : stabilizer G (f x) = stabilizer G x := by
    exact le_antisymm (by change stabilizer G (e x) ≤ _; simpa using enlarge back (e x)) (enlarge h x)
  refine ⟨s8,?_,?_,?_,?_⟩
  · -- s9
    intro x
    refine ⟨e.subtypeEquiv (fun a => ?_)⟩
    change a ∈ orbit G x ↔ e a ∈ orbit G (e x)
    constructor
    · intro ha
      rw [← imageOrbit he x]
      exact ⟨a,ha,rfl⟩
    · intro ha
      have m : e.symm (e a) ∈ e.symm '' orbit G (e x) := ⟨_,ha,rfl⟩
      rw [imageOrbit back,e.symm_apply_apply,e.symm_apply_apply] at m
      exact m
  · -- s10
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Equiv.Perm.ext_iff,Equiv.Perm.ext_iff]
    change (∀ x : X, g ∈ stabilizer G x) ↔ ∀ y : Y, g ∈ stabilizer G y
    constructor
    · intro hg y
      obtain ⟨x,rfl⟩ := bij.2 y
      rw [s8]
      exact hg x
    · intro hg x
      rw [← s8]
      exact hg _
  · -- s11
    intro D
    refine ⟨e.subtypeEquiv (fun a => ⟨fun ha => sendsFixed he D ha,fun hb => ?_⟩)⟩
    simpa using sendsFixed back D (show e a ∈ fixed Y D from hb)
  · intro g
    refine ⟨e.subtypeEquiv (fun a => ?_)⟩
    change g ∈ stabilizer G a ↔ g ∈ stabilizer G (f a)
    rw [← Subgroup.zpowers_le,← Subgroup.zpowers_le,s8]

#print axioms translation
#print axioms direct
#print axioms rightDirect
#print axioms transport
#print axioms conjugate
#print axioms orbitMap
#print axioms oneOrbit
#print axioms maps
end Arche.Lessons.Actions.TransitiveRoutes
