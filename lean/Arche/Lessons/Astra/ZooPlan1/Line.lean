import Mathlib
namespace Arche.Lessons.Astra.ZooPlan1.Line
open PresentedGroup
noncomputable section

def relations : Set (FreeGroup Bool) :=
  {FreeGroup.of true * FreeGroup.of true,
    FreeGroup.of true * FreeGroup.of false * FreeGroup.of true * FreeGroup.of false}

abbrev P := PresentedGroup relations
def r : P := PresentedGroup.of false
def s : P := PresentedGroup.of true

lemma ss : s*s = 1 :=
  (map_mul (mk relations) _ _).symm.trans (one_of_mem (by simp [relations]))
lemma si : s⁻¹ = s := (inv_eq_iff_mul_eq_one).mpr ss

lemma sr : s*r*s = r⁻¹ := by
  have h := one_of_mem (rels := relations) (x :=
    FreeGroup.of true * FreeGroup.of false * FreeGroup.of true * FreeGroup.of false)
    (by simp [relations])
  simp only [map_mul] at h
  exact mul_eq_one_iff_eq_inv.mp h

lemma jump (i : ℤ) : s*r^i = r^(-i)*s := by
  rw [←mul_inv_eq_iff_eq_mul,←conj_zpow,si,sr,inv_zpow,zpow_neg]

lemma forms (p : P) : ∃ k : ℤ, p = r^k ∨ p = r^k*s := by
  induction p using PresentedGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | one => exact ⟨0,Or.inl (by simp)⟩
    | of x =>
      cases x
      · exact ⟨1,Or.inl (by rw [zpow_one]; rfl)⟩
      · exact ⟨0,Or.inr (by rw [zpow_zero,one_mul]; rfl)⟩
    | inv_of x _ =>
      rw [map_inv]
      cases x
      · exact ⟨-1,Or.inl (by rw [zpow_neg_one]; rfl)⟩
      · exact ⟨0,Or.inr (by rw [zpow_zero,one_mul]; exact si)⟩
    | mul x y hx hy =>
      rw [map_mul]
      obtain ⟨i,hi|hi⟩ := hx <;> obtain ⟨j,hj|hj⟩ := hy <;> rw [hi,hj]
      · exact ⟨i+j,Or.inl (zpow_add _ _ _).symm⟩
      · exact ⟨i+j,Or.inr (by rw [zpow_add,mul_assoc])⟩
      · exact ⟨i+ -j,Or.inr (by rw [mul_assoc,jump,zpow_add,mul_assoc])⟩
      · exact ⟨i+ -j,Or.inl (by rw [mul_assoc,←mul_assoc s,jump,
          mul_assoc _ s s,ss,mul_one,zpow_add])⟩

lemma rs : r*s*(r*s) = 1 := by rw [mul_assoc,←mul_assoc s,sr,mul_inv_cancel]

/-- From involutions x,y substitute s=x, r=yx. -/
def build {H : Type*} [Group H] (x y : H) (hx : x*x = 1) (hy : y*y = 1) : P →* H :=
  toGroup (f := fun b => cond b x (y*x)) (by
    simp only [relations,Set.mem_insert_iff,Set.mem_singleton_iff,forall_eq_or_imp,forall_eq,
      map_mul,FreeGroup.lift_apply_of,Bool.cond_true,Bool.cond_false]
    exact ⟨hx,by rw [mul_assoc x (y*x) x, mul_assoc y x x,hx,
      mul_one,mul_assoc x y,←mul_assoc y,hy,one_mul,hx]⟩)

lemma build_r {H : Type*} [Group H] (x y : H) (hx : x*x = 1) (hy : y*y = 1) :
    build x y hx hy r = y*x := toGroup.of _
lemma build_s {H : Type*} [Group H] (x y : H) (hx : x*x = 1) (hy : y*y = 1) :
    build x y hx hy s = x := toGroup.of _

abbrev I := ℤ ≃ᵢ ℤ
def flip (k : ℤ) : I := IsometryEquiv.subLeft k
lemma invol (k : ℤ) : flip k * flip k = 1 := by
  ext x
  change k - (k-x) = x
  omega

def integer : P →* I := build _ _ (invol 0) (invol 1)
lemma int_s (x : ℤ) : integer s x = -x := by
  rw [integer,build_s]
  exact zero_sub _
lemma int_r (x : ℤ) : integer r x = x+1 := by
  rw [integer,build_r]
  change 1-(0-x) = x+1
  omega

lemma int_power (k x : ℤ) : integer (r^k) x = x+k := by
  induction k using Int.induction_on generalizing x with
  | zero => rw [zpow_zero,map_one,add_zero]; rfl
  | succ k ih =>
    rw [zpow_add,zpow_one,map_mul,IsometryEquiv.mul_apply,int_r,ih]
    omega
  | pred k ih =>
    rw [zpow_sub,zpow_one,map_mul,map_inv,IsometryEquiv.mul_apply,ih]
    have h := int_r ((integer r)⁻¹ x)
    rw [←IsometryEquiv.mul_apply,mul_inv_cancel] at h
    change x = _ at h
    omega

lemma faithful : Function.Injective integer := by
  apply (injective_iff_map_eq_one _).mpr
  intro p h
  obtain ⟨k,rfl|rfl⟩ := forms p
  · have e := int_power k 0
    rw [h] at e
    change 0 = 0+k at e
    rw [show k = 0 by omega,zpow_zero]
  · have e (x : ℤ) := congrArg (fun f : I => f x) h
    simp only [map_mul,IsometryEquiv.mul_apply,int_power,int_s] at e
    have e₀ : -(0:ℤ)+k = 0 := e 0
    have e₁ : -(1:ℤ)+k = 1 := e 1
    omega

lemma delta (f : I) (x y : ℤ) : f x - f y = x-y ∨ f x - f y = -(x-y) := by
  have h := f.dist_eq x y
  rw [Int.dist_eq,Int.dist_eq,abs_eq_abs] at h
  exact_mod_cast h

lemma allIntegers : Function.Surjective integer := by
  intro f
  rcases delta f 1 0 with h|h
  · refine ⟨r^(f 0),IsometryEquiv.ext fun x => ?_⟩
    rw [int_power]
    have := delta f x 0
    have := delta f x 1
    omega
  · refine ⟨r^(f 0)*s,IsometryEquiv.ext fun x => ?_⟩
    rw [map_mul,IsometryEquiv.mul_apply,int_s,int_power]
    have := delta f x 0
    have := delta f x 1
    omega

def integerEquiv : P ≃* I := MulEquiv.ofBijective integer ⟨faithful,allIntegers⟩

abbrev R := ℝ ≃ᵢ ℝ
def reflection (a : ℝ) : R := IsometryEquiv.subLeft (2*a)
def generated (a b : ℝ) : Subgroup R := Subgroup.closure {reflection a,reflection b}

lemma square (a : ℝ) : reflection a * reflection a = 1 := by
  ext x
  change 2*a-(2*a-x) = x
  ring

def realLine (a b : ℝ) : P →* R := build _ _ (square a) (square b)
def coord (a b x : ℝ) := a + 2*(b-a)*x

lemma changeOfCoordinates (a b : ℝ) (hab : a ≠ b) :
    Function.Bijective (coord a b) ∧ coord a b 0 = a ∧ coord a b (1/2) = b := by
  have hn := mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (sub_ne_zero.mpr hab.symm)
  refine ⟨⟨fun _ _ h => mul_left_cancel₀ hn (add_left_cancel h),fun y => ?_⟩,
    by unfold coord; ring,by unfold coord; ring⟩
  exact ⟨(y-a)/(2*(b-a)),by rw [coord,mul_div_cancel₀ _ hn]; ring⟩

lemma coord_s (a b x : ℝ) : realLine a b s (coord a b x) = coord a b (-x) := by
  rw [realLine,build_s]
  change 2*a-coord a b x = _
  unfold coord
  ring

lemma coord_r (a b x : ℝ) : realLine a b r (coord a b x) = coord a b (x+1) := by
  rw [realLine,build_r]
  change 2*b-(2*a-coord a b x) = _
  unfold coord
  ring

lemma coord_power (a b : ℝ) (k : ℤ) (x : ℝ) :
    realLine a b (r^k) (coord a b x) = coord a b (x+k) := by
  induction k using Int.induction_on generalizing x with
  | zero => rw [zpow_zero,map_one,Int.cast_zero,add_zero]; rfl
  | succ k ih =>
    rw [zpow_add,zpow_one,map_mul,IsometryEquiv.mul_apply,coord_r,ih]
    push_cast
    ring_nf
  | pred k ih =>
    have inv : (realLine a b r)⁻¹ (coord a b x) = coord a b (x-1) := by
      apply (realLine a b r).injective
      rw [←IsometryEquiv.mul_apply,mul_inv_cancel,coord_r,sub_add_cancel]
      rfl
    rw [zpow_sub,zpow_one,map_mul,map_inv,IsometryEquiv.mul_apply,inv,ih]
    push_cast
    ring_nf

lemma restrict (a b : ℝ) (p : P) (x : ℤ) :
    realLine a b p (coord a b x) = coord a b (integer p x) := by
  obtain ⟨k,rfl|rfl⟩ := forms p
  · rw [coord_power,int_power,Int.cast_add]
  · rw [map_mul,map_mul integer,IsometryEquiv.mul_apply,IsometryEquiv.mul_apply,
      coord_s,coord_power,int_s,int_power,Int.cast_add,Int.cast_neg]

lemma realInjective {a b : ℝ} (hab : a ≠ b) : Function.Injective (realLine a b) := by
  intro p q eq
  apply faithful
  exact IsometryEquiv.ext (fun x => by
    have h : coord a b (integer p x) = coord a b (integer q x) := by rw [←restrict,eq,restrict]
    apply (Int.cast_inj (α := ℝ)).mp
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm))
      (add_left_cancel h))

lemma fullRange (a b : ℝ) : (realLine a b).range = generated a b := by
  have ha : realLine a b s = reflection a := build_s _ _ _ _
  have hb : realLine a b r = reflection b * reflection a := build_r _ _ _ _
  apply le_antisymm
  · have x : reflection a ∈ generated a b := Subgroup.subset_closure (by simp)
    have y : reflection b ∈ generated a b := Subgroup.subset_closure (by simp)
    have z : realLine a b r ∈ generated a b := hb.symm ▸ (generated a b).mul_mem y x
    rintro _ ⟨p,rfl⟩
    obtain ⟨k,rfl|rfl⟩ := forms p
    · rw [map_zpow]
      exact (generated a b).zpow_mem z k
    · rw [map_mul,map_zpow,ha]
      exact (generated a b).mul_mem ((generated a b).zpow_mem z k) x
  · apply (Subgroup.closure_le _).mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨⟨s,ha⟩,⟨r*s,by rw [map_mul,hb,ha,mul_assoc,square,mul_one]⟩⟩

def realEquiv (a b : ℝ) (hab : a ≠ b) : P ≃* generated a b := by
  let f := (realLine a b).codRestrict (generated a b) (fun p => by
    rw [←fullRange]; exact ⟨p,rfl⟩)
  apply MulEquiv.ofBijective f
  refine ⟨fun p q h => realInjective hab (congrArg Subtype.val h),fun x => ?_⟩
  have mem := (fullRange a b).ge x.property
  obtain ⟨p,hp⟩ := mem
  exact ⟨p,Subtype.ext hp⟩

abbrev Two := Multiplicative (ZMod 2)
abbrev F := Monoid.Coprod Two Two
def u : Two := Multiplicative.ofAdd 1

open Monoid.Coprod
def S : F := inl u
def T : F := inr u

lemma u_gen (x : Two) : x ∈ Subgroup.zpowers u := by
  rcases (show ∀ x : Two, x = 1 ∨ x = u by decide) x with rfl|rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

def send (p : P) (h : p*p = 1) : Two →* P :=
  monoidHomOfForallMemZpowers u_gen (g' := p) (by
    rw [show orderOf u = 2 from ZMod.addOrderOf_one 2,orderOf_dvd_iff_pow_eq_one,sq]
    exact h)

lemma send_u (p : P) (h : p*p = 1) : send p h u = p := by
  rw [send,monoidHomOfForallMemZpowers_apply_gen]

lemma SS : S*S = 1 := by rw [S,←map_mul,show u*u=1 by decide,map_one]
lemma TT : T*T = 1 := by rw [T,←map_mul,show u*u=1 by decide,map_one]

def forward : F →* P := Monoid.Coprod.lift (send s ss) (send (r*s) rs)
def back : P →* F := build S T SS TT

lemma fS : forward S = s := by rw [forward,S,lift_apply_inl,send_u]
lemma fT : forward T = r*s := by rw [forward,T,lift_apply_inr,send_u]
lemma bR : back r = T*S := build_r _ _ _ _
lemma bS : back s = S := build_s _ _ _ _

lemma toPresentation : forward.comp back = MonoidHom.id P := by
  apply PresentedGroup.ext
  intro x
  cases x
  · change forward (back r) = r
    rw [bR,map_mul,fT,fS,mul_assoc,ss,mul_one]
  · change forward (back s) = s
    rw [bS,fS]

lemma fromPresentation : back.comp forward = MonoidHom.id F := by
  have test (f g : Two →* F) (e : f u = g u) : f = g := by
    apply MonoidHom.ext
    intro x
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (u_gen x)
    rw [map_zpow,map_zpow,e]
  apply Monoid.Coprod.hom_ext <;> apply test
  · change back (forward S) = S
    rw [fS,bS]
  · change back (forward T) = T
    rw [fT,map_mul,bR,bS,mul_assoc,SS,mul_one]

def freeEquiv : F ≃* P := {
  forward with
  invFun := back
  left_inv := fun x => DFunLike.congr_fun fromPresentation x
  right_inv := fun x => DFunLike.congr_fun toPresentation x }

theorem certificate (a b : ℝ) (hab : a ≠ b) :
    (Function.Bijective (coord a b) ∧ coord a b 0 = a ∧ coord a b (1/2) = b) ∧
    ∃ (i : P ≃* I) (j : P ≃* generated a b) (f : F ≃* P),
      (∀ x, i r x = x+1) ∧ (∀ x, i s x = -x) ∧
      (∀ p (x : ℤ), (j p).val (coord a b x) = coord a b (i p x)) ∧
      (j s).val = reflection a ∧ (j (r*s)).val = reflection b ∧
      f S = s ∧ f T = r*s ∧ f.symm r = T*S := by
  refine ⟨changeOfCoordinates a b hab,integerEquiv,realEquiv a b hab,freeEquiv,int_r,int_s,restrict a b,
    build_s _ _ _ _,?_,fS,fT,bR⟩
  change realLine a b (r*s) = reflection b
  rw [map_mul,realLine,build_r,build_s,mul_assoc,square,mul_one]

end
end Arche.Lessons.Astra.ZooPlan1.Line
