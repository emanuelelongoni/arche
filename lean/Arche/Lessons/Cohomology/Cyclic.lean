import Mathlib
noncomputable section
namespace Arche.Lessons.Cohomology.Cyclic
open Fin
variable {X Y G A W : Type*} [AddCommGroup A] [AddCommGroup W] {n : ℕ}

abbrev T (X : Type*) (n : ℕ) := Fin n → X
abbrev C (X A : Type*) (n : ℕ) := T X n → A
abbrev pre (x : X) (F : C X A (n+1)) : C X A n := fun v => F (cons x v)

-- Split off deletion zero. All subsequent signs reverse.
def d : {n : ℕ} → C X A n → C X A (n+1)
  | 0, F => fun v => F (tail v)
  | _n+1, F => fun v => F (tail v) - d (pre (v 0) F) (tail v)

@[simp] lemma dz (F : C X A 0) (x : X) (v : T X 0) :
    d F (cons x v) = F v := by simp [d]
@[simp] lemma ds (F : C X A (n+1)) (x : X) (v : T X (n+1)) :
    d F (cons x v) = F v - d (pre x F) v := by rw [d]; simp

lemma natural (u : Y → X) (p : A →+ W) (F : C X A n) (v : T Y (n+1)) :
    d (fun w => p (F (u ∘ w))) v = p (d F (u ∘ v)) := by
  obtain ⟨⟨x,w⟩, rfl⟩ := (consEquiv (fun _ : Fin (n+1) => Y)).surjective v
  change d _ (cons x w) = p (d F (u ∘ cons x w))
  induction n generalizing x with
  | zero => simp [comp_cons]
  | succ n ih =>
    rw [comp_cons, ds, ds, map_sub]
    have h := ih (pre (u x) F) (w 0) (tail w)
    simp only [cons_self_tail] at h
    rw [← h]; congr 2; funext z; simp [pre, comp_cons]

lemma dsub (F J : C X A n) : d (F-J) = d F - d J := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    simp only [Pi.sub_apply, d]
    change _ - d (pre (v 0) F - pre (v 0) J) _ = _ - (_ : A)
    rw [ih]
    simp only [Pi.sub_apply]
    abel

lemma d0 : d (0 : C X A n) = 0 := by
  simpa using dsub (0 : C X A n) 0

lemma dd (F : C X A n) : d (d F) = 0 := by
  induction n with
  | zero =>
    funext v; rw [← cons_self_tail v, ds]
    have h : pre (v 0) (d F) = F := by ext; simp [pre]
    rw [h, sub_self]; rfl
  | succ n ih =>
    funext v; rw [← cons_self_tail v, ds]
    have h : pre (v 0) (d F) = F - d (pre (v 0) F) := by ext; simp [pre]
    rw [h, dsub, ih (pre (v 0) F), sub_zero, sub_self]; rfl

-- Homogeneous cochains into M, evaluated at 1, are unrestricted functions.
-- The equivariant extension is F(v)(x) = f(xv); D and jS become T(t)-1 and N.
variable [Group G] [DistribMulAction G A] (t : G)

def Tact (g : G) : C G A n →+ C G A n :=
  AddMonoidHom.mk' (fun f v => g • f ((g⁻¹ * ·) ∘ v))
    (by intros; funext; simp [smul_add])

lemma actmul (g h : G) (f : C G A n) : Tact (g*h) f = Tact g (Tact h f) := by
  funext v
  simp [Tact, mul_smul, Function.comp_def, mul_assoc]

@[simp] lemma actone (f : C G A n) : Tact (1:G) f = f := by
  funext v
  simp [Tact, Function.comp_def]

variable [Fintype G]
def op (p : Bool) : C G A n →+ C G A n :=
  if p then ∑ g : G, Tact g else Tact t - AddMonoidHom.id _

lemma norm (f : C G A n) : op t true f = ∑ g : G, Tact g f := by
  simp [op]

lemma dif (f : C G A n) : op t false f = Tact t f - f := rfl

lemma cancel (p : Bool) (f : C G A n) : op t (!p) (op t p f) = 0 := by
  cases p
  · simp only [Bool.not_false, dif, norm, map_sub, ← actmul]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulRight t) (fun g => Tact g f))
  · simp only [Bool.not_true, norm, dif, map_sum, ← actmul]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulLeft t) (fun g => Tact g f))

variable (gen : ∀ g, g ∈ Subgroup.zpowers t)
include gen in
lemma telescoping (g : G) (f : C G A n) :
    Tact g f - f ∈ (op t false).range := by
  obtain ⟨k,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (gen g)
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', actmul, ← sub_add_sub_cancel _ (Tact (t^k) f)]
    exact AddSubgroup.add_mem _ ⟨_, dif t _⟩ ih

include gen in
lemma fixed (f : C G A n) :
    op t false f = 0 ↔ ∀ g : G, Tact g f = f := by
  rw [dif, sub_eq_zero]
  refine ⟨fun h g => ?_, fun h => h t⟩
  obtain ⟨k,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (gen g)
  dsimp only
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', actmul, ih, h]

open scoped Classical in
def cut : C G A (n+1) →+ C G A (n+1) :=
  AddMonoidHom.mk' (fun f v => if v 0 = 1 then f v else 0)
    (by intros; funext; split <;> simp_all)

lemma splitOrbit (f : C G A (n+1)) :
    (∑ g : G, Tact g (cut (Tact g⁻¹ f))) = f := by
  classical
  funext v
  rw [Finset.sum_apply, Finset.sum_eq_single (v 0)]
  · simp [Tact,cut,Function.comp_def, smul_inv_smul]
  · intro g _ h
    simp [Tact,cut,inv_mul_eq_one, h]
  · simp

include gen in
lemma horizontal (p : Bool) (f : C G A (n+1)) (h : op t p f = 0) :
    ∃ b, op t (!p) b = f := by
  cases p
  · have e := splitOrbit f
    simp only [(fixed t gen f).mp h] at e
    exact ⟨cut f, (norm t _).trans e⟩
  · have e : (∑ g : G, cut (Tact g⁻¹ f)) = 0 := by
      rw [← map_sum, show (∑ g : G, Tact g⁻¹ f) = ∑ g : G, Tact g f from Equiv.sum_comp (Equiv.inv G) (fun g => Tact g f), ← norm t,h,map_zero]
    have a := (op (A := A) (n := n+1) t false).range.sum_mem
      (t := Finset.univ) (f := fun g => Tact g (cut (Tact g⁻¹ f)) - cut (Tact g⁻¹ f)) (fun g _ => telescoping t gen g (cut (Tact g⁻¹ f)))
    rw [Finset.sum_sub_distrib,splitOrbit,e,sub_zero] at a
    exact a


def δ : C G A n →+ C G A (n+1) :=
  AddMonoidHom.mk' d (by
    intro f g
    have e := dsub (f+g) g
    rw [add_sub_cancel_right] at e
    exact (sub_eq_iff_eq_add.mp e.symm))

omit [Group G] [DistribMulAction G A] [Fintype G] in
lemma square (f : C G A n) : δ (δ f) = 0 := dd f

omit [DistribMulAction G A] [Fintype G] in
lemma contract (f : C G A (n+1)) (h : δ f = 0) : δ (pre 1 f) = f := by
  funext v
  have e : d f (Fin.cons 1 v) = 0 := congrFun h _
  rw [ds] at e
  exact (sub_eq_zero.mp e).symm

lemma commute (p : Bool) (f : C G A n) : δ (op t p f) = op t p (δ f) := by
  have e (g : G) : δ (Tact g f) = Tact g (δ f) := by
    funext v
    exact natural (g⁻¹ * ·) (show A →+ A from ⟨⟨(g • ·), smul_zero _⟩, smul_add _⟩) f v
  cases p
  · rw [dif, dif, map_sub, e]
  · rw [norm, norm, map_sum]
    exact Finset.sum_congr rfl fun g _ => e g

def Z (p : Bool) (A : Type*) [AddCommGroup A] [DistribMulAction G A] (n : ℕ) :
    AddSubgroup (C G A (n+1)) := δ.ker ⊓ (op t p).ker

-- In positive degrees horizontal exactness makes these the usual boundaries.
-- At degree zero they implement the norm or difference quotient.
def B (p : Bool) (A : Type*) [AddCommGroup A] [DistribMulAction G A] (n : ℕ) :
    AddSubgroup (Z t p A n) :=
  ((δ.comp (op t (!p))).range).comap (Z t p A n).subtype

abbrev H (p : Bool) (A : Type*) [AddCommGroup A] [DistribMulAction G A] (n : ℕ) :=
  Z t p A n ⧸ B t p A n

variable (p : Bool)
lemma flip (f : C G A n) : op t p (op t (!p) f) = 0 := by
  simpa using cancel t (!p) f

def down : Z t p A (n+1) →+ Z t (!p) A n where
  toFun f := ⟨op t p (pre 1 f.val), by
    constructor
    · change δ _ = 0
      rw [commute, contract _ f.property.1]
      exact f.property.2
    · exact cancel t p _⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (op t p)
  map_add' f g := Subtype.ext (map_add (op t p) (pre 1 f.val) (pre 1 g.val))

lemma down_formula (f : Z t p A (n+1)) (b : C G A (n+1)) (h : δ b = f.val) :
    QuotientAddGroup.mk' (B t (!p) A n) (down t p f) =
      QuotientAddGroup.mk' (B t (!p) A n) (⟨op t p b, by
        constructor
        · change δ _ = 0
          rw [commute,h]
          exact f.property.2
        · exact cancel t p _⟩) := by
  rw [← sub_eq_zero, ← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  have e : δ (pre 1 f.val - b) = 0 := by rw [map_sub,contract _ f.property.1,h,sub_self]
  refine ⟨pre 1 (pre 1 f.val - b), ?_⟩
  change δ (op t (!(!p)) _) = op t p (pre 1 f.val) - op t p b
  rw [Bool.not_not,commute,contract _ e,map_sub]

include gen in
lemma shift : Nonempty (H t p A (n+1) ≃+ H t (!p) A n) := by
  let L := (QuotientAddGroup.mk' (B t (!p) A n)).comp (down (A := A) t (n := n) p)
  have sur : Function.Surjective L := by
    intro x
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨b,hb⟩ := horizontal t gen (!p) f.val f.property.2
    rw [Bool.not_not] at hb
    let a : Z t p A (n+1) := ⟨δ b,square b,by
      change op t p _ = 0
      rw [← commute,hb]
      exact f.property.1⟩
    refine ⟨a,(down_formula t p a b rfl).trans ?_⟩
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext hb)
  have ker : B t p A (n+1) = L.ker := by
    ext f
    constructor
    · rintro ⟨b,hb⟩
      change δ (op t (!p) b) = f.val at hb
      change QuotientAddGroup.mk' _ (down t p f) = 0
      rw [down_formula t p f _ hb]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨0, ?_⟩
      change δ (op t (!(!p)) 0) = op t p (op t (!p) b)
      rw [map_zero,map_zero,flip]
    · intro h
      obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff (N := B t (!p) A n) (down t p f)).mp h
      change δ (op t (!(!p)) b) = op t p (pre 1 f.val) at hb
      rw [Bool.not_not,commute] at hb
      obtain ⟨c,hc⟩ := horizontal t gen p (pre 1 f.val - δ b)
        (by rw [map_sub,hb,sub_self])
      refine ⟨c,?_⟩
      change δ (op t (!p) c) = f.val
      rw [hc,map_sub,contract _ f.property.1,square,sub_zero]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective L sur)⟩

def coeff : A →+ A :=
  if p then AddMonoidHom.mk' (fun a => ∑ g : G, g • a)
    (by intros; simp [smul_add,Finset.sum_add_distrib])
  else AddMonoidHom.mk' (fun a => t • a - a) (by intros; rw [smul_add]; abel)

lemma constant (a : A) : op t p (fun _ : T G n => a) = fun _ => coeff t p a := by
  cases p
  · rfl
  · rw [norm]
    funext v
    rw [Finset.sum_apply]
    rfl

abbrev R (A : Type*) [AddCommGroup A] [DistribMulAction G A] :=
  (coeff (A := A) t p).ker ⧸
    ((coeff t (!p)).range.comap (coeff (A := A) t p).ker.subtype)

def embed : (coeff (A := A) t p).ker →+ Z t p A 0 where
  toFun a := ⟨fun _ => a.val, by
    constructor
    · exact square (fun _ : T G 0 => a.val)
    · change op t p (fun _ : T G 1 => a.val) = 0
      rw [constant,show coeff t p a.val = 0 from a.property]
      rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma base : Nonempty (H t p A 0 ≃+ R t p A) := by
  let L := (QuotientAddGroup.mk' (B t p A 0)).comp (embed t p)
  have sur : Function.Surjective L := by
    intro x
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    let a := pre 1 f.val (Fin.elim0 : T G 0)
    have e : (fun _ : T G 1 => a) = f.val := by
      have u := contract _ f.property.1
      refine Eq.trans ?_ u
      funext v
      exact congrArg (pre 1 f.val) (Subsingleton.elim (Fin.elim0 : T G 0) (Fin.tail v))
    have h : coeff t p a = 0 := by
      have r : op t p f.val = 0 := f.property.2
      rw [← e,constant] at r
      exact congrFun r (fun _ => 1)
    exact ⟨⟨a,h⟩,congrArg (QuotientAddGroup.mk' _) (Subtype.ext e)⟩
  have k : ((coeff t (!p)).range.comap (coeff (A := A) t p).ker.subtype) = L.ker := by
    ext a
    change _ ↔ QuotientAddGroup.mk' (B t p A 0) (embed t p a) = 0
    rw [show QuotientAddGroup.mk' (B t p A 0) (embed t p a) = 0 ↔
      embed t p a ∈ B t p A 0 from QuotientAddGroup.eq_zero_iff _]
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨fun _ => b, ?_⟩
      change δ (op t (!p) (fun _ : T G 0 => b)) = fun _ => a.val
      rw [constant,show coeff t (!p) b = a.val from hb]
      rfl
    · rintro ⟨b,hb⟩
      let x : T G 0 := Fin.elim0
      change δ (op t (!p) b) = fun _ => a.val at hb
      have e : b = fun _ => b x := funext fun _ => congrArg b (Subsingleton.elim _ _)
      rw [e,constant] at hb
      exact ⟨b x,congrFun hb (fun _ => 1)⟩
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq k).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective L sur)).symm⟩

include gen in
lemma periodic (n : ℕ) : Nonempty (H t false A (n+2) ≃+ H t false A n) := by
  obtain ⟨u⟩ := shift (A := A) (n := n+1) t gen false
  obtain ⟨v⟩ := shift (A := A) (n := n) t gen true
  exact ⟨u.trans v⟩

include gen in
/-- grp.cohomology.cyclic.proof. Positive homogeneous cohomology in odd
and even degrees, respectively. True selects the norm, false the difference. -/
theorem cyclic (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (H t false A (2*k-1) ≃+ R t true A) ∧
    Nonempty (H t false A (2*k) ≃+ R t false A) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨u⟩ := shift (A := A) (n := 0) t gen false
    obtain ⟨v⟩ := periodic (A := A) t gen 0
    exact ⟨⟨u.trans (base t true).some⟩, ⟨v.trans (base t false).some⟩⟩
  | succ k hk ih =>
    rw [show 2*(k+1)-1 = 2*k-1+2 by omega, Nat.mul_succ]
    exact ⟨⟨(periodic t gen _).some.trans ih.1.some⟩,
      ⟨(periodic t gen _).some.trans ih.2.some⟩⟩

include gen in
/-- grp.cohomology.cyclic.proof. Identification of positive-degree
boundaries with differentials of equivariant functions. -/
theorem boundaries (f : Z t false A (n+1)) :
    f ∈ B t false A (n+1) ↔ ∃ b : C G A (n+1),
      (∀ g : G, Tact g b = b) ∧ δ b = f.val := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨op t true b,(fixed t gen _).mp (cancel t true b),hb⟩
  · rintro ⟨b,hb,e⟩
    obtain ⟨c,hc⟩ := horizontal t gen false b ((fixed t gen _).mpr hb)
    exact ⟨c,(congrArg δ hc).trans e⟩

-- The module sequence in degree zero. A one-entry tuple represents its sole entry.
def j : A →+ C G A 1 := AddMonoidHom.mk' (fun a v => v 0 • a)
  (by intros; funext; simp [smul_add])
def S : C G A 1 →+ A := AddMonoidHom.mk' (fun f => ∑ g : G, g⁻¹ • f (fun _ => g))
  (by intros; simp [smul_add,Finset.sum_add_distrib])
def right (x : G) (f : C G A 1) : C G A 1 := fun v => f (fun i => v i * x)

omit [Fintype G] in
lemma inj : Function.Injective (j (G := G) (A := A)) := by
  intro a b h
  simpa [j] using congrFun h (fun _ => 1)

lemma jS (f : C G A 1) : op t true f = j (S f) := by
  rw [norm]
  funext v
  rw [Finset.sum_apply]
  change _ = v 0 • ∑ g : G, g⁻¹ • f (fun _ => g)
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight (v 0)))
  intro g
  simp [Tact,mul_smul]
  congr 2
  funext i
  rw [Subsingleton.elim i 0]

include gen in
/-- grp.cohomology.cyclic.proof, step 1. Exact sequence and equivariance. -/
theorem sequence (x : G) (a : A) (f : C G A 1) :
    Function.Injective (j (G := G) (A := A)) ∧
    right x (j a) = j (x • a) ∧ op t false (right x f) = right x (op t false f) ∧
    S (right x f) = x • S f ∧ (op t false f = 0 ↔ f ∈ j.range) ∧
    (S f = 0 ↔ f ∈ (op t false).range) ∧ Function.Surjective (S (G := G) (A := A)) := by
  have js (b : A) : op t false (j b) = 0 := by
    rw [dif,sub_eq_zero]
    funext v
    simp [Tact,j,smul_smul]
  refine ⟨inj,?_,?_,?_,?_,?_,?_⟩
  · funext v; simp [right,j,mul_smul]
  · funext v; simp [dif,right,Tact,Function.comp_def,mul_assoc]
  · change (∑ g : G, g⁻¹ • f (fun _ => g*x)) = x • ∑ g : G, g⁻¹ • f (fun _ => g)
    rw [Finset.smul_sum]
    apply Fintype.sum_equiv (Equiv.mulRight x)
    intro g
    simp [mul_smul]
  · constructor
    · intro h
      obtain ⟨b,hb⟩ := horizontal t gen false f h
      exact ⟨S b,(jS t b).symm.trans hb⟩
    · rintro ⟨b,rfl⟩
      exact js b
  · rw [← (map_eq_zero_iff (j (G := G)) inj), ← jS t]
    constructor
    · exact horizontal t gen true f
    · rintro ⟨b,rfl⟩
      exact cancel t false b
  · intro b
    obtain ⟨c,hc⟩ := horizontal t gen false (j b) (js b)
    exact ⟨c,inj ((jS t c).symm.trans hc)⟩

/-- grp.cohomology.cyclic.proof, step 3. Fixed functions and the norm. -/
theorem constants (f : C G A 1) (a : A) :
    ((∀ x, right x f = f) ↔ ∃ b, f = fun _ => b) ∧
    S (fun _ : T G 1 => a) = coeff t true a := by
  constructor
  · constructor
    · intro h
      refine ⟨f (fun _ => 1), ?_⟩
      funext v
      have e := congrFun (h (v 0)) (fun _ => 1)
      have r : (fun _ : Fin 1 => v 0) = v := funext fun i =>
        congrArg v (Subsingleton.elim 0 i)
      simpa [right,r] using e
    · rintro ⟨b,rfl⟩ x
      rfl
  · exact Equiv.sum_comp (Equiv.inv G) (fun g => g • a)
