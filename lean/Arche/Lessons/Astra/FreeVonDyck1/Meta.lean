import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations1.Shared
namespace Arche.Lessons.Astra.FreeVonDyck1.Meta
open Arche.Lessons.GroupProofs.FreePresentations1.Shared
open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open SemidirectProduct
noncomputable section

variable {m n d : ℕ} {t : ℤ}

def R (m n : ℕ) (t : ℤ) : Set (Word (Fin 2)) :=
  {pow 0 m, pow 1 n, [(1,true),(0,true),(1,false)] ++ pow 0 (-t)}

def D (m n : ℕ) (t : ℤ) := Int.gcd m (t^n-1)

lemma divides (m n : ℕ) (t : ℤ) : D m n t ∣ m :=
  Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)

section
variable {G : Type*} [Group G] {a b : G}

lemma relations (φ : Fin 2 → G) : (∀ r ∈ R m n t, val φ r = 1) ↔
    φ 0 ^ m = 1 ∧ φ 1 ^ n = 1 ∧ φ 1 * φ 0 * (φ 1)⁻¹ = φ 0 ^ t := by
  simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    val_append, val_pow, zpow_natCast,zpow_neg,mul_inv_eq_one]
  simp [val,mul_assoc]

lemma jump (hab : b*a*b⁻¹ = a^t) (j : ℕ) (i : ℤ) :
    b^j * a^i = a^(t^j*i) * b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' b,mul_assoc,ih,←mul_assoc]
    have h : b * a^(t^j*i) = a^(t*(t^j*i))*b := by
      rw [← mul_inv_eq_iff_eq_mul,←conj_zpow,hab,zpow_mul a t]
    rw [h,pow_succ' t,mul_assoc t,mul_assoc]

/-- Iterated conjugation supplies the second exponent in Bézout's identity. -/
theorem collapse (hb : b^n = 1) (hab : b*a*b⁻¹ = a^t) :
    a^m = 1 ↔ a^(D m n t) = 1 := by
  constructor
  · intro ha
    have e := jump hab n 1
    rw [hb,one_mul,zpow_one,mul_one,mul_one] at e
    have ht : a^(t^n-1) = 1 := by rw [zpow_sub,zpow_one,← e,mul_inv_cancel]
    rw [←zpow_natCast,D,Int.gcd_eq_gcd_ab,zpow_add,zpow_mul,zpow_mul,zpow_natCast,
      ha,ht,one_zpow,one_zpow,mul_one]
  · exact fun h => orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_iff_pow_eq_one.mpr h).trans (divides _ _ _))

/-- Each signed letter is reduced to a nonnegative power before collection. -/
lemma collect (hd : 0 < d) (hn : 0 < n) (φ : Fin 2 → G)
    (ha : φ 0 ^ d = 1) (hb : φ 1 ^ n = 1) (hab : φ 1 * φ 0 * (φ 1)⁻¹ = φ 0 ^ t)
    (w : Word (Fin 2)) :
    ∃ p : Fin d × Fin n, val φ w = φ 0 ^ (p.1:ℕ) * φ 1 ^ (p.2:ℕ) := by
  have raw : ∃ i : ℤ, ∃ j : ℕ, val φ w = φ 0 ^ i * φ 1 ^ j := by
    induction w with
    | nil => exact ⟨0,0,by simp⟩
    | cons l w ih =>
      obtain ⟨i,j,e⟩ := ih
      obtain ⟨x,s⟩ := l
      rw [val_cons,e]
      let k : ℤ := if s then 1 else -1
      have es : (cond s (φ x) (φ x)⁻¹) = φ x ^ k := by cases s <;> simp [k]
      rw [es]
      clear es
      revert x
      refine Fin.forall_fin_two.2 ⟨⟨k+i,j,by rw [zpow_add,mul_assoc]⟩,?_⟩
      obtain ⟨l,_,hl⟩ := reduce_exponent hn hb k
      exact ⟨t^l*i,l+j,by rw [hl,←mul_assoc,jump hab,mul_assoc,pow_add]⟩
  obtain ⟨i,j,e⟩ := raw
  obtain ⟨u,hu,eu⟩ := reduce_exponent hd ha i
  obtain ⟨v,hv,ev⟩ := reduce_exponent hn hb j
  rw [zpow_natCast] at ev
  exact ⟨(⟨u,hu⟩,⟨v,hv⟩),by rw [e,eu,ev]⟩
end

abbrev C (k : ℕ) := Multiplicative (ZMod k)
def c (k : ℕ) : C k := Multiplicative.ofAdd 1

lemma ord (k : ℕ) : orderOf (c k) = k := ZMod.addOrderOf_one k

lemma ccard (k : ℕ) [NeZero k] : Nat.card (C k) = k := by
  change Nat.card (ZMod k) = k
  rw [Nat.card_eq_fintype_card,ZMod.card]

lemma generated (k : ℕ) [NeZero k] (x : C k) : x ∈ Subgroup.zpowers (c k) := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨(x.toAdd.val:ℤ),?_⟩
  rw [zpow_natCast]
  apply Multiplicative.toAdd.injective
  change x.toAdd.val • (1:ZMod k) = x.toAdd
  rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

lemma action_exists [NeZero d] [NeZero n] (hn : 0 < n) (h : (d:ℤ) ∣ t^n-1) :
    Int.gcd t d = 1 ∧ ∃ α : C n →* MulAut (C d), ∀ x, α (c n) x = x^t := by
  constructor
  · have u := Int.gcd_dvd_left t d
    have v := (Int.gcd_dvd_right t d).trans h
    have w : (Int.gcd t d:ℤ) ∣ t^n := u.trans (dvd_pow_self _ hn.ne')
    have f := dvd_sub w v
    rw [sub_sub_cancel] at f
    exact_mod_cast Int.eq_one_of_dvd_one (by positivity) f
  have period (x : C d) : x^(t^n) = x := by
    have p : x^d = 1 := by simpa only [ccard] using (pow_card_eq_one' (x := x))
    have r := orderOf_dvd_iff_zpow_eq_one.mp
      ((Int.natCast_dvd_natCast.mpr (orderOf_dvd_iff_pow_eq_one.mpr p)).trans h)
    rwa [zpow_sub,zpow_one,mul_inv_eq_one] at r
  let f : MulAut (C d) := {
    toFun := fun x => x^t
    invFun := fun x => x^(t^(n-1))
    left_inv := fun x => by
      dsimp only
      rw [←zpow_mul,←pow_succ',Nat.sub_add_cancel hn,period]
    right_inv := fun x => by
      dsimp only
      rw [←zpow_mul,←pow_succ,Nat.sub_add_cancel hn,period]
    map_mul' := fun x y => mul_zpow x y t }
  have iter (k : ℕ) (x : C d) : (f^k) x = x^(t^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' f,MulAut.mul_apply,ih,pow_succ t,zpow_mul]
      rfl
  have p : orderOf f ∣ orderOf (c n) := by
    rw [ord,orderOf_dvd_iff_pow_eq_one]
    ext x
    exact (iter n x).trans (period x)
  refine ⟨monoidHomOfForallMemZpowers (generated n) p,fun x => ?_⟩
  rw [monoidHomOfForallMemZpowers_apply_gen]
  rfl

def form (m n : ℕ) (t : ℤ) (p : Fin (D m n t) × Fin n) : Pres (R m n t) :=
  gen (R m n t) 0 ^ (p.1:ℕ) * gen (R m n t) 1 ^ (p.2:ℕ)

theorem upper (hm : 0 < m) (hn : 0 < n) (t : ℤ) :
    Function.Surjective (form m n t) ∧ Nat.card (Pres (R m n t)) ≤ D m n t*n := by
  have hd : 0 < D m n t := Nat.pos_of_dvd_of_pos (divides _ _ _) hm
  obtain ⟨ha,hb,hab⟩ := (relations (m := m) (n := n) (t := t) (gen (R m n t))).mp
    (fun _ => bar_relator)
  have sur : Function.Surjective (form m n t) := by
    intro g
    obtain ⟨w,rfl⟩ := bar_surjective _ g
    obtain ⟨p,hp⟩ := collect hd hn _ ((collapse hb hab).mp ha) hb hab w
    exact ⟨p,hp.symm⟩
  exact ⟨sur,by simpa using Nat.card_le_card_of_surjective _ sur⟩

lemma model [NeZero d] [NeZero n] (hd : d ∣ m) (α : C n →* MulAut (C d))
    (act : ∀ x, α (c n) x = x^t) :
    ∃ F : Pres (R m n t) →* (C d ⋊[α] C n), Function.Surjective F ∧
      F (gen (R m n t) 0) = inl (c d) ∧ F (gen (R m n t) 1) = inr (c n) := by
  let φ : Fin 2 → (C d ⋊[α] C n) := ![inl (c d),inr (c n)]
  have ok : ∀ r ∈ R m n t, val φ r = 1 := by
    rw [relations]
    change (inl (c d) : C d ⋊[α] C n)^m = 1 ∧ (inr (c n) : C d ⋊[α] C n)^n = 1 ∧
      (inr (c n) : C d ⋊[α] C n) * inl (c d) * (inr (c n))⁻¹ = (inl (c d))^t
    refine ⟨?_,?_,?_⟩
    · rw [←map_pow,orderOf_dvd_iff_pow_eq_one.mp (by rw [ord]; exact hd : orderOf (c d) ∣ m),
        map_one]
    · rw [←map_pow,orderOf_dvd_iff_pow_eq_one.mp (by rw [ord] : orderOf (c n) ∣ n),map_one]
    · rw [←map_inv,←inl_aut,act,map_zpow]
  let F := dyck φ ok
  have a : F (gen (R m n t) 0) = inl (c d) := dyck_gen φ ok 0
  have b : F (gen (R m n t) 1) = inr (c n) := dyck_gen φ ok 1
  refine ⟨F,?_,a,b⟩
  intro x
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (generated d x.left)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (generated n x.right)
  refine ⟨gen (R m n t) 0 ^ i * gen (R m n t) 1 ^ j,?_⟩
  rw [map_mul,map_zpow,map_zpow,a,b,←map_zpow,←map_zpow,hi,hj,inl_left_mul_inr_right]

structure Result (m n : ℕ) (t : ℤ) : Prop where
  card : Nat.card (Pres (R m n t)) = n*D m n t
  order_a : orderOf (gen (R m n t) 0) = D m n t
  order_b : orderOf (gen (R m n t) 1) = n
  forms : ∀ g, ∃! p, form m n t p = g
  coprime : Int.gcd t (D m n t) = 1
  product : ∃ α : C n →* MulAut (C (D m n t)), (∀ x, α (c n) x = x^t) ∧
    ∃ e : Pres (R m n t) ≃* (C (D m n t) ⋊[α] C n),
      e (gen (R m n t) 0) = inl (c (D m n t)) ∧ e (gen (R m n t) 1) = inr (c n)
  full : Nat.card (Pres (R m n t)) = m*n ↔ t^n ≡ 1 [ZMOD (m:ℤ)]
  smaller : ¬ t^n ≡ 1 [ZMOD (m:ℤ)] → orderOf (gen (R m n t) 0) < m
  trivialFactor : D m n t = 1 → gen (R m n t) 0 = 1 ∧ Nonempty (Pres (R m n t) ≃* C n)

/-- A full-size semidirect quotient makes the upper bound sharp. -/
theorem certificate (m n : ℕ) (t : ℤ) (hm : 0 < m) (hn : 0 < n) :
    Result m n t := by
  let d := D m n t
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (divides _ _ _) hm
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have dv : (d:ℤ) ∣ t^n-1 := Int.gcd_dvd_right _ _
  obtain ⟨cp,α,act⟩ := action_exists hn dv
  obtain ⟨F,surF,hA,hB⟩ := model (divides m n t) α act
  obtain ⟨sur,le⟩ := upper hm hn t
  have := Finite.of_surjective _ sur
  have cm : Nat.card (C d ⋊[α] C n) = d*n := by rw [SemidirectProduct.card,ccard,ccard]
  have cg : Nat.card (Pres (R m n t)) = d*n := le.antisymm
    (cm.symm.trans_le (Nat.card_le_card_of_surjective F surF))
  let e := MulEquiv.ofBijective F
    ((Nat.bijective_iff_surjective_and_card _).mpr ⟨surF,cg.trans cm.symm⟩)
  have a : orderOf (gen (R m n t) 0) = d := by
    rw [←e.orderOf_eq,show e (gen (R m n t) 0) = inl (c d) from hA,
      orderOf_injective _ inl_injective,ord]
  have b : orderOf (gen (R m n t) 1) = n := by
    rw [←e.orderOf_eq,show e (gen (R m n t) 1) = inr (c n) from hB,
      orderOf_injective _ inr_injective,ord]
  have inj := ((Nat.bijective_iff_surjective_and_card (form m n t)).mpr
    ⟨sur,by rw [cg]; simp [d]⟩).1
  have eq : d = m ↔ t^n ≡ 1 [ZMOD (m:ℤ)] := by
    rw [Int.modEq_comm,Int.modEq_iff_dvd]
    constructor
    · intro h
      rwa [← h]
    · intro h
      exact_mod_cast Int.gcd_eq_left (by positivity) h
  refine ⟨cg.trans (Nat.mul_comm _ _),a,b,?_,cp,⟨α,act,e,hA,hB⟩,?_,?_,?_⟩
  · intro g
    obtain ⟨p,hp⟩ := sur g
    exact ⟨p,hp,fun q hq => inj (hq.trans hp.symm)⟩
  · rw [cg,←eq]
    exact ⟨Nat.mul_right_cancel hn,fun h => congrArg (· * n) h⟩
  · intro h
    rw [a]
    exact lt_of_le_of_ne (Nat.le_of_dvd hm (divides m n t)) (mt eq.mp h)
  · intro h
    have cd : Nat.card (Pres (R m n t)) = n := by rw [cg,show d = 1 from h,one_mul]
    let f := (rightHom (φ := α)).comp e.toMonoidHom
    have sf : Function.Surjective f := rightHom_surjective.comp e.surjective
    exact ⟨orderOf_eq_one_iff.mp (a.trans h),
      ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr
        ⟨sf,cd.trans (ccard n).symm⟩)⟩⟩

end
end Arche.Lessons.Astra.FreeVonDyck1.Meta
