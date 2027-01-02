import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic

namespace Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Shared
open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open Arche.Lessons.GroupProofs.FreePresentations1.Shared
open Arche.Lessons.GroupProofs.FreePresentations1.Dicyclic
open Function
noncomputable section
set_option maxHeartbeats 800000

/-- In the first presentation a⁻¹ = a⁵ by a⁶ = 1. -/
abbrev G₁ := Pres (dic 3)
abbrev a : G₁ := gen (dic 3) 0
abbrev b : G₁ := gen (dic 3) 1

def R : Set (Word (Fin 2)) :=
  {pow 0 3, pow 1 4, [(1,true),(0,true),(1,false)] ++ pow 0 (-2)}
abbrev G₂ := Pres R
abbrev x : G₂ := gen R 0
abbrev y : G₂ := gen R 1

variable {G : Type*} [Group G]
def first (u v : G) := u^6 = 1 ∧ v^2 = u^3 ∧ v*u*v⁻¹ = u⁻¹
def second (u v : G) := u^3 = 1 ∧ v^4 = 1 ∧ v*u*v⁻¹ = u^2

lemma rel (f : Fin 2 → G) : (∀ r ∈ R, val f r = 1) ↔ second (f 0) (f 1) := by
  simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    val_append, val_pow, second, zpow_neg, mul_inv_eq_one]
  simp [val, mul_assoc]

lemma ab : first a b := relations 3
lemma xy : second x y := (rel _).mp fun _ => bar_relator

lemma lift₁ {u v : G} (h : first u v) : ∃ f : G₁ →* G, f a = u ∧ f b = v :=
  ⟨dyck ![u,v] ((relators_dic _).mpr h),dyck_gen _ _ 0,dyck_gen _ _ 1⟩
lemma lift₂ {u v : G} (h : second u v) : ∃ f : G₂ →* G, f x = u ∧ f y = v :=
  ⟨dyck ![u,v] ((rel _).mpr h),dyck_gen _ _ 0,dyck_gen _ _ 1⟩

lemma inv5 {u : G} (h : u^6 = 1) : u⁻¹ = u^5 := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', h]

lemma commuteSq {u v : G} (h : second u v) : Commute (v^2) u := by
  rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, pow_two v, mul_inv_rev]
  calc
    _ = v * (v*u*v⁻¹) * v⁻¹ := by group
    _ = u := by rw [h.2.2, ← conj_pow, h.2.2, ← pow_mul, show 2*2 = 3+1 by decide,
      pow_succ, h.1, one_mul]

lemma return₁ {u v : G} (h : first u v) : (u^2)^2 * v^2 = u := by
  rw [← pow_mul,h.2.1,← pow_add,show 2*2+3=6+1 by decide,pow_succ,h.1,one_mul]

lemma return₂ {u v : G} (h : second u v) : (u^2*v^2)^2 = u := by
  rw [((commuteSq h).symm.pow_left 2).mul_pow, ← pow_mul, ← pow_mul, h.2.1, mul_one,
    show 2*2=3+1 by decide, pow_succ,h.1,one_mul]

def Substitution (e : G₂ ≃* G₁) :=
  e x = a^2 ∧ e y = b ∧ e.symm a = x^2*y^2 ∧ e.symm b = y

lemma identify (h₁ : second (a^2) b) (h₂ : first (x^2*y^2) y) :
    ∃ e : G₂ ≃* G₁, Substitution e := by
  obtain ⟨f,hx,hy⟩ := lift₂ h₁
  obtain ⟨g,ha,hb⟩ := lift₁ h₂
  have gf : g.comp f = MonoidHom.id _ := by
    apply hom_ext
    exact Fin.forall_fin_two.mpr ⟨show g (f x) = x by rw [hx,map_pow,ha,return₂ xy],
      show g (f y) = y by rw [hy,hb]⟩
  have fg : f.comp g = MonoidHom.id _ := by
    apply hom_ext
    exact Fin.forall_fin_two.mpr ⟨show f (g a) = a by rw [ha,map_mul,map_pow,map_pow,hx,hy,return₁ ab],
      show f (g b) = b by rw [hb,hy]⟩
  exact ⟨MonoidHom.toMulEquiv f g gf fg,hx,hy,ha,hb⟩

abbrev I := Fin 3 × Fin 4
def normal (p : I) : G₂ := x^p.1.val * y^p.2.val
def Features (u : G) :=
  (∃ s t : G, s*t ≠ t*s) ∧ (∀ g : G, orderOf g = 2 ↔ g = u) ∧
    ∀ g : G, g ∈ Subgroup.center G ↔ g = 1 ∨ g = u

def Claim : Prop :=
  (∃ e : G₂ ≃* G₁, Substitution e) ∧
  Nat.card G₁ = 12 ∧ Bijective (form 3) ∧ orderOf a = 6 ∧ orderOf b = 4 ∧
  Nat.card G₂ = 12 ∧ Bijective normal ∧ orderOf x = 3 ∧ orderOf y = 4 ∧
  b^2 = a^3 ∧ b*a*b⁻¹ = a^5 ∧ Features (a^3)

lemma tabulate {T : Type} (w : T → G) (hw : Bijective w) (law : T → T → T)
    (mul : ∀ i j, w i * w j = w (law i j))
    (o z : T) (ho : w o = 1)
    (noncomm : ∃ i j, law i j ≠ law j i)
    (invol : ∀ i, law i i = o ∧ i ≠ o ↔ i = z)
    (central : ∀ i, (∀ j, law j i = law i j) ↔ i = o ∨ i = z) :
    Features (w z) := by
  obtain ⟨i,j,hij⟩ := noncomm
  refine ⟨⟨w i,w j,by rw [mul,mul,Ne,hw.1.eq_iff]; exact hij⟩,?_,?_⟩
  · intro g
    obtain ⟨k,rfl⟩ := hw.2 g
    have ord : orderOf (w k) = 2 ↔ w k * w k = 1 ∧ w k ≠ 1 := by
      rw [← pow_two]
      exact ⟨fun h => ⟨h ▸ pow_orderOf_eq_one _, fun he => by simp [he] at h⟩,
        fun h => orderOf_eq_prime h.1 h.2⟩
    rw [ord,mul,← ho,Ne,hw.1.eq_iff,hw.1.eq_iff,hw.1.eq_iff,invol]
  · intro g
    obtain ⟨k,rfl⟩ := hw.2 g
    rw [Subgroup.mem_center_iff,← ho,hw.1.eq_iff,hw.1.eq_iff,← central]
    constructor
    · intro h l
      apply hw.1
      rw [← mul,← mul,h]
    · intro h r
      obtain ⟨l,rfl⟩ := hw.2 r
      rw [mul,mul,h]

lemma reduce {u : G} {m : ℕ} (h : u^m = 1) (n : ℕ) : u^n = u^(n%m) := by
  calc
    _ = u^(n%m + m*(n/m)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

lemma conclude {e : G₂ ≃* G₁} (he : Substitution e) (hf : Bijective (form 3))
    (hn : Bijective normal) (hc : Features (a^3)) : Claim := by
  have d := of_injective (n := 3) (by decide) hf.1
  have nx : x ≠ 1 := by
    intro h
    have k : (1,0) = ((0,0) : I) := hn.1 (by simp [normal,h])
    contradiction
  have ny : y^2 ≠ 1 := by
    intro h
    have k : (0,2) = ((0,0) : I) := hn.1 (by norm_num [normal,h])
    contradiction
  exact ⟨⟨e,he⟩,d.card,hf,d.order_a,d.order_b,(Nat.card_congr e.toEquiv).trans d.card,hn,
    orderOf_eq_prime xy.1 nx,orderOf_eq_prime_pow (p := 2) (n := 1) ny xy.2.1,
    ab.2.1,ab.2.2.trans (inv5 ab.1),hc⟩
end

end Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Shared
