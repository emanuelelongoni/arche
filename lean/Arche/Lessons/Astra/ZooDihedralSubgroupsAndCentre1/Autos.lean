import Arche.Lessons.Astra.ZooDihedralGroups1.Presentation
namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Autos
open Arche.Lessons.Astra.ZooDihedralGroups1.Presentation DihedralGroup Subgroup
noncomputable section
variable {n : ℕ}
local notation "D" => DihedralGroup n
local notation "Z" => ZMod n

lemma rotation (f : MulAut D) {a : Z} (hr : f (r 1) = r a) (i : Z) :
    f (r i) = r (a*i) := by
  obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
  rw [← r_one_zpow,map_zpow,hr,r_zpow]

lemma reflection (f : MulAut D) {a b : Z} (hr : f (r 1) = r a)
    (hs : f (sr 0) = sr b) (i : Z) : f (sr i) = sr (b+a*i) := by
  rw [show sr i = sr 0 * r i by simp,map_mul,rotation f hr,hs,sr_mul_r]

lemma candidates (hn : 3 ≤ n) (f : MulAut D) :
    ∃ a : Zˣ, ∃ b : Z, f (r 1) = r a ∧ f (sr 0) = sr b := by
  have : NeZero n := ⟨by omega⟩
  have ho : orderOf (f (r 1)) = n :=
    (orderOf_injective f.toMonoidHom f.injective _).trans orderOf_r_one
  cases hr : f (r 1) with
  | sr i => rw [hr,orderOf_sr] at ho; omega
  | r i =>
    rw [hr,orderOf_r] at ho
    have gcd := Nat.div_mul_cancel (Nat.gcd_dvd_left n i.val)
    rw [ho] at gcd
    have unit : IsUnit i := by
      rw [← ZMod.natCast_zmod_val i,ZMod.isUnit_iff_coprime,Nat.coprime_comm]
      exact mul_left_cancel₀ (show n ≠ 0 by omega) (gcd.trans (mul_one n).symm)
    obtain ⟨a,rfl⟩ := unit
    cases hs : f (sr 0) with
    | sr b => exact ⟨a,b,rfl,rfl⟩
    | r j =>
      have h := rotation f hr ((↑a⁻¹ : Z)*j)
      rw [← mul_assoc,Units.mul_inv,one_mul,← hs] at h
      cases f.injective h

lemma relations (a : Zˣ) (b : Z) : Laws n (r a) (sr b) ∧ Gen (r a) (sr b) := by
  refine ⟨⟨by rw [r_pow,ZMod.natCast_self,mul_zero,r_zero],
    by rw [sq,sr_mul_self],by rw [sr_mul_r,sr_mul_sr,inv_r]; congr 1; abel⟩,?_⟩
  have rot (i : Z) : r i ∈ closure {r a,sr b} := by
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective ((↑a⁻¹ : Z)*i)
    have hr : r a ∈ closure {r a,sr b} := subset_closure (Set.mem_insert _ _)
    have h := zpow_mem hr k
    rw [r_zpow,hk,← mul_assoc,Units.mul_inv,one_mul] at h
    exact h
  unfold Gen
  apply top_unique
  rw [← (polygon n).1,closure_le]
  rintro _ (rfl|rfl)
  · exact rot 1
  · have hs : sr b ∈ closure {r a,sr b} := subset_closure (Set.mem_insert_of_mem _ rfl)
    simpa using mul_mem hs (rot (-b))

lemma realise [NeZero n] (a : Zˣ) (b : Z) :
    ∃! f : MulAut D, f (r 1) = r a ∧ f (sr 0) = sr b := by
  obtain ⟨laws,gen⟩ := relations a b
  obtain ⟨_,_,_,_,_,⟨f,hf,uniq,_,_,_,size,_⟩,_⟩ := direct_result gen laws
  refine ⟨MulEquiv.ofBijective f (size.mp DihedralGroup.nat_card),hf,fun g hg => ?_⟩
  exact MulEquiv.ext fun x => DFunLike.congr_fun (uniq g.toMonoidHom hg) x

def alpha [NeZero n] (a : Zˣ) (b : Z) : MulAut D := (realise a b).exists.choose

@[simp] lemma atR [NeZero n] (a : Zˣ) (b : Z) : alpha a b (r 1) = r a :=
  (realise a b).exists.choose_spec.1

@[simp] lemma atS [NeZero n] (a : Zˣ) (b : Z) : alpha a b (sr 0) = sr b :=
  (realise a b).exists.choose_spec.2

lemma compose [NeZero n] (a c : Zˣ) (b d : Z) :
    alpha a b * alpha c d = alpha (a*c) (b+a.val*d) := by
  apply (realise (a*c) (b+a.val*d)).unique _ (realise _ _).exists.choose_spec
  rw [MulAut.mul_apply,MulAut.mul_apply,atR,atS]
  exact ⟨rotation _ (atR a b) _,reflection _ (atR a b) (atS a b) _⟩


lemma bij [NeZero n] (hn : 3 ≤ n) :
    Function.Bijective (fun p : Zˣ × Z => alpha p.1 p.2) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ (h : alpha a b = alpha c d)
    have hr := congrArg (fun f : MulAut D => f (r 1)) h
    have hs := congrArg (fun f : MulAut D => f (sr 0)) h
    simp only [atR,atS,r.injEq,sr.injEq] at hr hs
    exact Prod.ext (Units.ext hr) hs
  · intro f
    obtain ⟨a,b,hr,hs⟩ := candidates hn f
    exact ⟨(a,b),(realise a b).unique (realise a b).exists.choose_spec ⟨hr,hs⟩⟩

lemma count (hn : 3 ≤ n) : Nat.card (MulAut D) = n * n.totient := by
  have : NeZero n := ⟨by omega⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ (bij hn)),Nat.card_prod,Nat.card_zmod,
    Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,mul_comm]

local notation "C" => Multiplicative Z
abbrev Hol (k : ℕ) := Multiplicative (ZMod k) ⋊[MonoidHom.id _] MulAut (Multiplicative (ZMod k))
open Multiplicative

def additive (f : MulAut C) : AddAut Z := f.toAdditive
def slope : MulAut C ≃* Zˣ where
  toFun f := ((ZMod.AddAutEquivUnits n) (additive f)).toMul
  invFun a := ((ZMod.AddAutEquivUnits n).symm (Additive.ofMul a)).toMultiplicative
  left_inv f := congrArg (fun z : AddAut Z => z.toMultiplicative) ((ZMod.AddAutEquivUnits n).symm_apply_apply (additive f))
  right_inv a := congrArg Additive.toMul ((ZMod.AddAutEquivUnits n).apply_symm_apply (Additive.ofMul a))
  map_mul' f g := by
    exact congrArg Additive.toMul (map_add (ZMod.AddAutEquivUnits n) (additive f) (additive g))

lemma slope_eval (f : MulAut C) (i : Z) :
    (f (ofAdd i)).toAdd = (slope f).val * i := by
  change (additive f) i = (additive f) (1 : Z) * i
  rw [mul_comm,← i.intCast_zmod_cast,← zsmul_eq_mul,← map_zsmul,zsmul_one]

def fromHol [NeZero n] : Hol n →* MulAut D :=
  MonoidHom.mk' (fun p => alpha (slope p.right) p.left.toAdd) (by
    intro p q
    rw [compose,SemidirectProduct.mul_left,SemidirectProduct.mul_right,map_mul]
    change alpha _ (p.left.toAdd + (p.right (ofAdd q.left.toAdd)).toAdd) = _
    rw [slope_eval])

def iso [NeZero n] (hn : 3 ≤ n) : Hol n ≃* MulAut D := by
  apply MulEquiv.ofBijective fromHol
  constructor
  · intro p q h
    have he := (bij hn).injective (a₁ := (slope p.right,p.left.toAdd))
      (a₂ := (slope q.right,q.left.toAdd)) h
    exact SemidirectProduct.ext (toAdd.injective (congrArg Prod.snd he))
      (slope.injective (congrArg Prod.fst he))
  · intro f
    obtain ⟨⟨a,b⟩,h⟩ := (bij hn).surjective f
    refine ⟨⟨ofAdd b,slope.symm a⟩,?_⟩
    change alpha (slope (slope.symm a)) b = f
    rw [MulEquiv.apply_symm_apply]; exact h

def affine : Hol n →* Equiv.Perm Z :=
  MonoidHom.mk' (fun p =>
    (ofAdd.trans p.right.toEquiv).trans (toAdd.trans (Equiv.addLeft p.left.toAdd))) (by
      intro p q
      ext i
      change (p * q).left.toAdd + ((p*q).right (ofAdd i)).toAdd =
        p.left.toAdd + (p.right (ofAdd (q.left.toAdd + (q.right (ofAdd i)).toAdd))).toAdd
      rw [SemidirectProduct.mul_left,SemidirectProduct.mul_right,ofAdd_add,map_mul p.right]
      simp [add_assoc])

lemma aff_eval (p : Hol n) (x : Z) :
    affine p x = (slope p.right).val*x+p.left.toAdd := by
  change p.left.toAdd + (p.right (ofAdd x)).toAdd = _
  rw [slope_eval,add_comm]

lemma aff_inj : Function.Injective (affine : Hol n →* Equiv.Perm Z) := by
  intro p q h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [aff_eval,mul_zero,zero_add,mul_one] at h0 h1
  rw [h0] at h1
  exact SemidirectProduct.ext (toAdd.injective h0)
    (slope.injective (Units.ext (add_right_cancel h1)))

lemma two : Nat.card (MulAut (DihedralGroup 2)) = 6 := by
  let A := DihedralGroup 2
  let e : A × MulAut A ≃ Equiv.Perm A := {
    toFun p := p.2.toEquiv.trans (Equiv.mulLeft p.1)
    invFun f := (f 1,IsKleinFour.mulEquiv (f.trans (Equiv.mulLeft (f 1)⁻¹)) (by simp))
    left_inv := by
      rintro ⟨x,f⟩
      refine Prod.ext (by simp) (MulEquiv.ext fun y => ?_)
      change (x * f 1)⁻¹ * (x*f y) = f y
      simp
    right_inv := by
      intro f
      ext y
      change f 1 * ((f 1)⁻¹ * f y) = f y
      simp }
  have h := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_perm,show Nat.card A = 4 from DihedralGroup.nat_card] at h
  change 4 * Nat.card (MulAut (DihedralGroup 2)) = 24 at h
  omega


lemma affine_range (p : Equiv.Perm Z) :
    p ∈ affine.range ↔ ∃ a : Zˣ, ∃ b : Z, ∀ x, p x = a.val*x+b := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,_,aff_eval g⟩
  · rintro ⟨a,b,h⟩
    refine ⟨⟨ofAdd b,slope.symm a⟩,Equiv.ext fun i => ?_⟩
    rw [aff_eval,h]
    change (slope (slope.symm a)).val*i+b = _
    rw [MulEquiv.apply_symm_apply]

lemma klein (x y : DihedralGroup 2) (hx : x ≠ 1) (hy : y ≠ 1) :
    orderOf x = 2 ∧ ∃ g : MulAut (DihedralGroup 2), g x = y := by
  refine ⟨?_,IsKleinFour.mulEquiv (Equiv.swap x y) (Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm),
    Equiv.swap_apply_left _ _⟩
  exact (show ∀ t : DihedralGroup 2, t ≠ 1 → orderOf t = 2 by
    intro t ht
    cases t with
    | sr i => exact orderOf_sr _
    | r i =>
      by_cases h : i = 0
      · simp [h] at ht
      · have : i = 1 := (show ∀ j : ZMod 2, j ≠ 0 → j = 1 by decide) i h
        rw [this,orderOf_r_one]) x hx

theorem certificate (hn : 3 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    (∀ a : Zˣ, ∀ b : Z, ∃! f : MulAut D, f (r 1) = r a ∧ f (sr 0) = sr b) ∧
    (∀ a : Zˣ, ∀ b k : Z, alpha a b (r k) = r (a.val*k) ∧
      alpha a b (sr k) = sr (b+a.val*k)) ∧
    Function.Bijective (fun p : Zˣ × Z => alpha p.1 p.2) ∧
    Nat.card (MulAut D) = n * n.totient ∧
    (∀ (a c : Zˣ) (b d : Z), alpha a b * alpha c d = alpha (a*c) (b+a.val*d)) ∧
    (∃ h : MulAut D ≃* Hol n, ∀ (a : Zˣ) (b i : Z),
      affine (h (alpha a b)) i = a.val*i+b) ∧
    (∀ p : Equiv.Perm Z, p ∈ affine.range ↔ ∃ a : Zˣ, ∃ b : Z, ∀ i, p i = a.val*i+b) ∧
    (∃ e : MulAut D ≃* (affine (n := n)).range, ∀ (a : Zˣ) (b i : Z),
      (e (alpha a b)).val i = a.val*i+b) ∧
    Nat.card (MulAut (DihedralGroup 2)) = 6 ∧
    (∀ x y : DihedralGroup 2, x ≠ 1 → y ≠ 1 → orderOf x = 2 ∧
      ∃ g : MulAut (DihedralGroup 2), g x = y) := by
  let : NeZero n := ⟨by omega⟩
  have he (a : Zˣ) (b i : Z) : affine ((iso hn).symm (alpha a b)) i = a.val*i+b := by
    have h : (iso hn).symm (alpha a b) = ⟨ofAdd b,slope.symm a⟩ := by
      apply (iso hn).injective
      rw [MulEquiv.apply_symm_apply]
      change alpha a b = alpha (slope (slope.symm a)) b
      rw [MulEquiv.apply_symm_apply]
    rw [h,aff_eval]
    change (slope (slope.symm a)).val*i+b = _
    rw [MulEquiv.apply_symm_apply]
  exact ⟨realise,fun a b k => ⟨rotation _ (atR a b) k,reflection _ (atR a b) (atS a b) k⟩,
    bij hn,count hn,compose,⟨(iso hn).symm,he⟩,affine_range,
    ⟨(iso hn).symm.trans (MonoidHom.ofInjective aff_inj),he⟩,two,klein⟩
end
end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Autos

