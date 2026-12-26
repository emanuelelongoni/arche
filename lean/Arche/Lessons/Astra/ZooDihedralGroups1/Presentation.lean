import Mathlib
import Arche.Lessons.Next.N11Portraits.Shared

namespace Arche.Lessons.Astra.ZooDihedralGroups1.Presentation
open Subgroup DihedralGroup
variable {n : ℕ} {G : Type*} [Group G] {u v : G}

def Laws (n : ℕ) (u v : G) : Prop :=
  u^n = 1 ∧ v^2 = 1 ∧ v*u*v = u⁻¹

def Gen (u v : G) := closure {u,v} = ⊤

lemma slide (h : Laws n u v) (k : ℤ) : u^k*v = v*u^(-k) := by
  have iv : v⁻¹ = v := inv_eq_of_mul_eq_one_left (by rw [← sq,h.2.1])
  have e : v*u^(-k)*v⁻¹ = u^k := by
    rw [← conj_zpow,iv,h.2.2,inv_zpow,zpow_neg,inv_inv]
  rw [← e,inv_mul_cancel_right]

lemma multiply (h : Laws n u v) (a b k l : ℤ) :
    (v^a*u^k)*(v^b*u^l) = v^(a+b)*u^((↑((-1:ℤˣ)^b):ℤ)*k+l) := by
  rw [zpow_add v]
  rcases Int.even_or_odd' b with ⟨m,rfl|rfl⟩
  · rw [zpow_mul,zpow_ofNat,h.2.1,one_zpow,zpow_mul,zpow_ofNat]
    simp [zpow_add,mul_assoc]
  · rw [zpow_add v,zpow_mul,zpow_ofNat,h.2.1,one_zpow,zpow_add (-1:ℤˣ),
      zpow_mul,zpow_ofNat]
    simp [zpow_add,mul_assoc]
    rw [← mul_assoc (u^k),slide h,mul_assoc,zpow_neg]

noncomputable def power (hu : u^n = 1) (i : ZMod n) : G :=
  (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul u), by
    simp [← ofMul_pow,hu]⟩ i).toMul

lemma power_int (hu : u^n = 1) (k : ℤ) : power hu (k : ZMod n) = u^k := by
  simp [power]

noncomputable def direct (h : Laws n u v) : DihedralGroup n →* G :=
  MonoidHom.mk' (fun g => match g with
    | .r i => power h.1 i
    | .sr i => v * power h.1 i) (by
    rintro (i|i) (j|j) <;> obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i <;>
      obtain ⟨l,rfl⟩ := ZMod.intCast_surjective j
    · simp only [r_mul_r,← Int.cast_add,power_int,zpow_add]
    · simp only [r_mul_sr,← Int.cast_sub,power_int]
      rw [← mul_assoc,slide h,mul_assoc,← zpow_add,neg_add_eq_sub]
    · simp only [sr_mul_r,← Int.cast_add,power_int,zpow_add,mul_assoc]
    · simp only [sr_mul_sr,← Int.cast_sub,power_int]
      rw [mul_assoc,← mul_assoc (u^k),slide h,mul_assoc,← mul_assoc,← sq,h.2.1,
        one_mul,← zpow_add,neg_add_eq_sub])

def values (u v : G) (f : DihedralGroup n →* G) := f (.r 1) = u ∧ f (.sr 0) = v

lemma direct_values (h : Laws n u v) : values u v (direct h) := by
  have a := power_int h.1 1
  have b := power_int h.1 0
  rw [Int.cast_one,zpow_one] at a
  rw [Int.cast_zero,zpow_zero] at b
  exact ⟨a,(congrArg (v * ·) b).trans (mul_one _)⟩

lemma onto {D : Type*} [Group D] {x y : D} {f : D →* G}
    (gen : Gen u v) (hx : f x = u) (hy : f y = v) : Function.Surjective f := by
  unfold Gen at gen
  rw [← MonoidHom.range_eq_top,eq_top_iff,← gen,closure_le]
  rintro _ (rfl|rfl)
  · exact ⟨_,hx⟩
  · exact ⟨_,hy⟩

lemma determined {f g : DihedralGroup n →* G} (hf : values u v f) (hg : values u v g) :
    f = g := by
  ext x
  rcases x with i|i <;> obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
  · rw [← r_one_zpow,map_zpow,map_zpow,hf.1,hg.1]
  · rw [← zero_add (k:ZMod n),← sr_mul_r,← r_one_zpow,map_mul,map_mul,
      map_zpow,map_zpow,hf.1,hg.1,hf.2,hg.2]

lemma relations [NeZero n] (hu : u^n = 1) (hv : v^2 = 1) :
    (v*u*v = u⁻¹ ↔ u*v = v*u⁻¹) ∧ (v*u*v = u⁻¹ ↔ v*u = u⁻¹*v) ∧
    (v*u*v = u⁻¹ ↔ u*v = v*u^(n-1)) ∧ (v*u*v = u⁻¹ ↔ v*u = u^(n-1)*v) ∧
    (v*u*v = u⁻¹ ↔ (v*u)^2 = 1) := by
  have iv : v⁻¹ = v := inv_eq_of_mul_eq_one_left (by rw [← sq,hv])
  have iu : u^(n-1) = u⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ,Nat.sub_add_cancel (NeZero.pos n),hu])
  have l : v*u*v = u⁻¹ ↔ u*v = v*u⁻¹ := by rw [mul_assoc,← inv_mul_eq_iff_eq_mul,iv]
  have r : v*u*v = u⁻¹ ↔ v*u = u⁻¹*v := by rw [← eq_mul_inv_iff_mul_eq,iv]
  rw [iu]
  refine ⟨l,r,l,r,?_⟩
  rw [sq,← mul_assoc,← eq_inv_iff_mul_eq_one]

lemma member_forces_sq (h : Laws n u v) (hv : v ∈ zpowers u) : u^2 = 1 := by
  obtain ⟨k,hk⟩ := hv
  have comm : v*u = u*v := by rw [← hk]; exact ((Commute.refl u).zpow_left k).eq
  have e : u = u⁻¹ := by rw [← h.2.2,comm,mul_assoc,← sq,h.2.1,mul_one]
  rw [sq,← eq_inv_iff_mul_eq_one]
  exact e

def conclusions (n : ℕ) (u v : G) : Prop :=
  (∀ g : G, ∃ k : ℕ, k < n ∧ (g = u^k ∨ g = v*u^k)) ∧
  (∀ a b k l : ℤ, (v^a*u^k)*(v^b*u^l) = v^(a+b)*u^((↑((-1:ℤˣ)^b):ℤ)*k+l)) ∧
  Finite G ∧ Nat.card G ≤ 2*n ∧ Nat.card G ∣ 2*n ∧
  (∃ f : DihedralGroup n →* G, values u v f ∧ (∀ g, values u v g → g = f) ∧
    Function.Surjective f ∧ Nonempty (G ≃* DihedralGroup n ⧸ f.ker) ∧
    Nat.card G * Nat.card f.ker = 2*n ∧
    (Nat.card G = 2*n ↔ Function.Bijective f) ∧
    (Function.Bijective f ↔ orderOf u = n ∧ v ∉ zpowers u)) ∧
  (3 ≤ n → orderOf u = n → v ∉ zpowers u ∧ v ≠ 1)

lemma forms [NeZero n] (gen : Gen u v) (h : Laws n u v) :
    (∀ g : G, ∃ k : ℕ, k < n ∧ (g = u^k ∨ g = v*u^k)) ∧ Finite G ∧ Nat.card G ≤ 2*n := by
  let N : Subgroup G := {
    carrier := {g | ∃ a k : ℤ, g = v^a * u^k}
    one_mem' := ⟨0,0,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨a,k,rfl⟩ ⟨b,l,rfl⟩
      exact ⟨_,_,multiply h a b k l⟩
    inv_mem' := by
      rintro _ ⟨a,k,rfl⟩
      have e := multiply h 0 (-a) (-k) 0
      refine ⟨_,_,Eq.trans ?_ e⟩
      simp [mul_inv_rev] }
  have full : N = ⊤ := by
    apply top_unique
    unfold Gen at gen
    rw [← gen,closure_le]
    rintro _ (rfl|rfl)
    · exact ⟨0,1,by simp⟩
    · exact ⟨1,0,by simp⟩
  have rep (g : G) : ∃ k : ℕ, k < n ∧ (g = u^k ∨ g = v*u^k) := by
    obtain ⟨a,k,rfl⟩ := (show g ∈ N by rw [full]; exact mem_top _)
    let i := (k:ZMod n)
    have red : u ^ k = u ^ i.val := by
      rw [← power_int h.1 k]
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,zpow_natCast] using power_int h.1 (i.val:ℤ)
    refine ⟨i.val,i.val_lt,?_⟩
    rw [red]
    rcases Int.even_or_odd' a with ⟨m,rfl|rfl⟩
    · left; rw [zpow_mul,zpow_ofNat,h.2.1,one_zpow,one_mul]
    · right; rw [zpow_add,zpow_mul,zpow_ofNat,h.2.1,one_zpow,one_mul,zpow_one]
  let read : Bool × Fin n → G := fun z => if z.1 then v*u^z.2.val else u^z.2.val
  have sur : Function.Surjective read := by
    intro g
    obtain ⟨k,hk,rfl|rfl⟩ := rep g
    · exact ⟨(false,⟨k,hk⟩),rfl⟩
    · exact ⟨(true,⟨k,hk⟩),rfl⟩
  refine ⟨rep,Finite.of_surjective read sur,?_⟩
  simpa [Nat.card_prod] using Nat.card_le_card_of_surjective read sur

lemma finish [NeZero n] (gen : Gen u v) (h : Laws n u v) (f : DihedralGroup n →* G)
    (hf : values u v f) : conclusions n u v := by
  obtain ⟨rep,fin,bound⟩ := forms gen h
  have sur : Function.Surjective f := by
    intro g
    obtain ⟨k,_,rfl|rfl⟩ := rep g
    · exact ⟨(r 1)^k,by rw [map_pow,hf.1]⟩
    · exact ⟨sr 0 * (r 1)^k,by rw [map_mul,map_pow,hf.1,hf.2]⟩
  have size := f.ker.index_mul_card
  rw [index_ker,f.range_eq_top_of_surjective sur,card_top,DihedralGroup.nat_card] at size
  have bij : Nat.card G = 2*n ↔ Function.Bijective f := by
    rw [Nat.bijective_iff_surjective_and_card,DihedralGroup.nat_card,and_iff_right sur,eq_comm]
  refine ⟨rep,multiply h,fin,bound,⟨_,size.symm⟩,
    ⟨f,hf,fun g hg => determined hg hf,sur,
      ⟨(QuotientGroup.quotientKerEquivOfSurjective f sur).symm⟩,size,bij,?_⟩,?_⟩
  · constructor
    · intro b
      refine ⟨?_,?_⟩
      · rw [← hf.1]
        exact ((MulEquiv.ofBijective f b).orderOf_eq (.r 1)).trans orderOf_r_one
      · rintro ⟨k,hk⟩
        change u^k = v at hk
        rw [← hf.1,← hf.2,← map_zpow,r_one_zpow] at hk
        have := b.1 hk
        contradiction
    · rintro ⟨ord,out⟩
      apply bij.mp
      have ne : (zpowers u).index ≠ 1 := fun e => out (by rw [index_eq_one.mp e]; exact mem_top _)
      have pos := index_pos (H := zpowers u)
      have count := (zpowers u).index_mul_card
      rw [Nat.card_zpowers,ord] at count
      exact le_antisymm bound (count ▸ Nat.mul_le_mul_right n (by omega : 2 ≤ (zpowers u).index))
  · intro hn ord
    have out : v ∉ zpowers u := by
      intro hv
      have := Nat.le_of_dvd (by decide : 0 < 2)
        (orderOf_dvd_iff_pow_eq_one.mpr (member_forces_sq h hv))
      omega
    exact ⟨out,fun e => out (e ▸ one_mem _)⟩

theorem direct_result [NeZero n] (gen : Gen u v) (h : Laws n u v) :
    conclusions n u v := finish gen h (direct h) (direct_values h)

def rels (n : ℕ) : Set (FreeGroup Bool) :=
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  {a^n,b^2,b*a*b*a}
abbrev P (n : ℕ) := PresentedGroup (rels n)
def A (n : ℕ) : P n := PresentedGroup.of false
def B (n : ℕ) : P n := PresentedGroup.of true

lemma presented (n : ℕ) : Gen (A n) (B n) ∧ Laws n (A n) (B n) := by
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  let f := PresentedGroup.mk (rels n)
  have gen : Set.range (PresentedGroup.of : Bool → P n) = {A n,B n} := by
    ext x; simp [A,B]
  refine ⟨by unfold Gen; rw [← gen,PresentedGroup.closure_range_of],?_,?_,?_⟩
  · change (f a)^n = 1
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (by simp [rels,a])
  · change (f b)^2 = 1
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (by simp [rels,b])
  · change f b * f a * f b = (f a)⁻¹
    rw [eq_inv_iff_mul_eq_one,← map_mul,← map_mul,← map_mul]
    exact PresentedGroup.one_of_mem (by simp [rels,a,b])

lemma vonDyck (gen : Gen u v) (h : Laws n u v) :
    ∃ f : P n →* G, f (A n) = u ∧ f (B n) = v ∧ Function.Surjective f := by
  let g : Bool → G := fun b => if b then v else u
  have good : ∀ r ∈ rels n, FreeGroup.lift g r = 1 := by
    rintro r (rfl|rfl|rfl) <;> simp [g,h.1,h.2.1,h.2.2]
  let f := PresentedGroup.toGroup good
  have a : f (A n) = u := PresentedGroup.toGroup.of good
  have b : f (B n) = v := PresentedGroup.toGroup.of good
  exact ⟨f,a,b,onto gen a b⟩

lemma polygon (n : ℕ) :
    Gen (r (1:ZMod n)) (sr 0) ∧ Laws n (r (1:ZMod n)) (sr 0) := by
  refine ⟨?_,r_one_pow_n,by rw [sq,sr_mul_self],by simp [sr_mul_r,sr_mul_sr,inv_r]⟩
  let H := closure {r (1:ZMod n),sr 0}
  have first : r (1:ZMod n) ∈ H := subset_closure (by simp)
  have second : sr (0:ZMod n) ∈ H := subset_closure (by simp)
  have rot (i : ZMod n) : r i ∈ H := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective i
    rw [← r_one_zpow]
    exact H.zpow_mem first k
  apply top_unique
  rintro (i|i) _
  · exact rot i
  · simpa [sr_mul_r] using H.mul_mem second (rot i)

theorem polygon_map [NeZero n] (gen : Gen u v) (h : Laws n u v) :
    (Nat.card (P n) = 2*n ∧ ∃ e : P n ≃* DihedralGroup n,
      e (A n) = .r 1 ∧ e (B n) = .sr 0) ∧ conclusions n u v := by
  obtain ⟨gp,hp⟩ := presented n
  obtain ⟨_,fin,bound⟩ := forms gp hp
  obtain ⟨gd,hd⟩ := polygon n
  obtain ⟨ψ,ha,hb,sur⟩ := vonDyck gd hd
  have le := Nat.card_le_card_of_surjective ψ sur
  rw [DihedralGroup.nat_card] at le
  have size := bound.antisymm le
  let e := MulEquiv.ofBijective ψ ((Nat.bijective_iff_surjective_and_card ψ).mpr
    ⟨sur,by rw [DihedralGroup.nat_card,size]⟩)
  refine ⟨⟨size,e,ha,hb⟩,?_⟩
  obtain ⟨χ,a,b,_⟩ := vonDyck gen h
  apply finish gen h (χ.comp e.symm.toMonoidHom)
  have ea : e (A n) = .r 1 := ha
  have eb : e (B n) = .sr 0 := hb
  simp [values,← ea,← eb,a,b]
def exception (n : ℕ) (H : Type) [Group H] : Prop :=
  ∃ x : H, Gen x x ∧ Laws n x x ∧ orderOf x = n ∧ x ∈ zpowers x ∧ Nat.card H ≠ 2*n

lemma small : exception 1 PUnit ∧ exception 2 (DihedralGroup 1) := by
  constructor
  · refine ⟨1,?_,by simp [Laws],orderOf_one,mem_zpowers _,?_⟩
    · exact top_unique fun x _ => by rw [Subsingleton.elim x 1]; exact one_mem _
    · simp
  · let t : DihedralGroup 1 := sr 0
    have e : orderOf t = 2 := orderOf_sr _
    have tt : t^2 = 1 := by rw [← e,pow_orderOf_eq_one]
    have iv : t⁻¹ = t := inv_eq_of_mul_eq_one_left (by rw [← sq,tt])
    have gen : zpowers t = ⊤ := eq_top_of_card_eq _ (by rw [Nat.card_zpowers,e,DihedralGroup.nat_card])
    exact ⟨t,top_unique (gen ▸ zpowers_le.mpr (subset_closure (by simp))),
      ⟨tt,tt,by rw [← sq,tt,one_mul,iv]⟩,e,mem_zpowers _,by rw [DihedralGroup.nat_card]; decide⟩

theorem normal_form [NeZero n] (gen : Gen u v) (h : Laws n u v) :
    conclusions n u v ∧
    ((v*u*v = u⁻¹ ↔ u*v = v*u⁻¹) ∧ (v*u*v = u⁻¹ ↔ v*u = u⁻¹*v) ∧
     (v*u*v = u⁻¹ ↔ u*v = v*u^(n-1)) ∧ (v*u*v = u⁻¹ ↔ v*u = u^(n-1)*v) ∧
     (v*u*v = u⁻¹ ↔ (v*u)^2 = 1)) ∧
    exception 1 PUnit ∧ exception 2 (DihedralGroup 1) :=
  ⟨direct_result gen h,relations h.1 h.2.1,small⟩

lemma converse (n : ℕ) :
    Gen (sr (0:ZMod n)) (sr 1) ∧ orderOf (sr (0:ZMod n)) = 2 ∧
    orderOf (sr (1:ZMod n)) = 2 ∧ sr (0:ZMod n) * sr 1 = r 1 ∧ orderOf (r (1:ZMod n)) = n := by
  have turn : sr (0:ZMod n) * sr 1 = r 1 := by simp
  refine ⟨?_,orderOf_sr _,orderOf_sr _,turn,orderOf_r_one⟩
  have g := (polygon n).1
  unfold Gen at *
  apply top_unique
  rw [← g,closure_le]
  rintro _ (rfl|rfl)
  · rw [← turn]
    exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))
  · exact subset_closure (by simp)

theorem two_involutions {x y : G} [NeZero n] (hx : orderOf x = 2) (hy : orderOf y = 2)
    (prod : orderOf (x*y) = n) (gen : Gen x y) :
    Nat.card G = 2*n ∧
    (∃ e : DihedralGroup n ≃* G, e (.sr 0) = x ∧ e (.sr 1) = y ∧ e (.r 1) = x*y ∧
      ∀ f : DihedralGroup n →* G, f (.sr 0) = x → f (.sr 1) = y → f = e.toMonoidHom) ∧
    (x=y ↔ n=1) ∧
    Gen (sr (0:ZMod n)) (sr 1) ∧ orderOf (sr (0:ZMod n)) = 2 ∧
    orderOf (sr (1:ZMod n)) = 2 ∧ sr (0:ZMod n) * sr 1 = r 1 ∧ orderOf (r (1:ZMod n)) = n := by
  have xx : x*x = 1 := by rw [← sq,← hx,pow_orderOf_eq_one]
  have yy : y*y = 1 := by rw [← sq,← hy,pow_orderOf_eq_one]
  have cy : x*(x*y) = y := by rw [← mul_assoc,xx,one_mul]
  have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_left xx
  have h : Laws n (x*y) x :=
    ⟨by rw [← prod,pow_orderOf_eq_one],by rw [sq,xx],
      by rw [cy,mul_inv_rev,xi,inv_eq_of_mul_eq_one_left yy]⟩
  have g : Gen (x*y) x := by
    unfold Gen at *
    apply top_unique
    rw [← gen,closure_le]
    rintro _ (rfl|rfl)
    · exact subset_closure (by simp)
    · rename_i z
      have mem : x * (x * z) ∈ closure {x*z,x} := mul_mem (subset_closure (by simp)) (subset_closure (by simp))
      rw [cy] at mem
      exact mem
  have out : x ∉ zpowers (x*y) := by
    intro mem
    have sqr := member_forces_sq h mem
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp mem
    rcases Int.even_or_odd' k with ⟨m,rfl|rfl⟩
    · rw [zpow_mul,zpow_ofNat,sqr,one_zpow] at hk
      simp [← hk] at hx
    · rw [zpow_add,zpow_mul,zpow_ofNat,sqr,one_zpow,zpow_one,one_mul] at hk
      have ye : y = 1 := mul_left_cancel (hk.trans (mul_one x).symm)
      simp [ye] at hy
  obtain ⟨_,_,_,_,_,⟨f,hf,uniq,_,_,_,size,bij⟩,_⟩ := direct_result g h
  have good := bij.mpr ⟨prod,out⟩
  have ey : f (.sr 1) = y := by
    rw [show (sr (1:ZMod n)) = sr 0 * r 1 by simp,map_mul,hf.2,hf.1,cy]
  refine ⟨size.mpr good,⟨MulEquiv.ofBijective f good,hf.2,ey,hf.1,?_⟩,?_,converse n⟩
  · intro j a b
    apply uniq
    exact ⟨by rw [← (converse n).2.2.2.1,map_mul,a,b],a⟩
  · rw [← prod,orderOf_eq_one_iff]
    exact ⟨fun e => by rw [← e,xx],fun e => xi.symm.trans (inv_eq_of_mul_eq_one_right e)⟩

theorem infinite_case {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2)
    (prod : orderOf (x*y) = 0) (gen : Gen x y) :
    ∃ e : DihedralGroup 0 ≃* G, e (.r 1) = x*y ∧ e (.sr 0) = x ∧ e (.sr 1) = y := by
  suffices ∀ m : ℕ, orderOf (x*y) = m →
      ∃ e : DihedralGroup m ≃* G, e (.r 1) = x*y ∧ e (.sr 0) = x ∧ e (.sr 1) = y from this 0 prod
  rintro _ rfl
  exact Next.N11Portraits.Shared.two_involutions rfl hx hy gen

end Arche.Lessons.Astra.ZooDihedralGroups1.Presentation
