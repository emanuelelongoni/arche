import Mathlib
import Arche.Lessons.Next.N2Obey.TriangleCounts

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral

open Arche.Lessons.Next.N2Obey ThreeOrders TriangleCounts
open Subgroup Equiv

abbrev P (n : ℕ) := T 2 3 n
abbrev A (n : ℕ) := a 2 3 n
abbrev B (n : ℕ) := b 2 3 n
abbrev Rows (n : ℕ) := P n ⧸ zpowers (B n)

lemma fixB (n : ℕ) : B n • (QuotientGroup.mk 1 : Rows n) = QuotientGroup.mk 1 := by
  apply QuotientGroup.eq.mpr
  change (B n * 1)⁻¹ * 1 ∈ _
  rw [mul_one,mul_one]
  exact inv_mem (mem_zpowers _)

/-- Closing a table under the two generators exhausts the cosets. -/
lemma table {n k : ℕ} (p : Fin k → Rows n) (i : Fin k) (p0 : p i = QuotientGroup.mk 1)
    (alpha beta : Fin k → Fin k) (ha : ∀ j, A n • p j = p (alpha j))
    (hb : ∀ j, B n • p j = p (beta j)) :
    Finite (P n) ∧ Nat.card (P n) ≤ k * 3 := by
  let S : Subgroup (P n) :=
    { carrier := {g | ∀ j, (∃ l, g • p j = p l) ∧ ∃ l, g⁻¹ • p j = p l}
      one_mem' := fun j => ⟨⟨j,by simp⟩,⟨j,by simp⟩⟩
      inv_mem' := fun {g} h j => ⟨(h j).2,by rw [inv_inv]; exact (h j).1⟩
      mul_mem' := by
        intro g h hg hh j
        obtain ⟨l,e⟩ := (hh j).1
        obtain ⟨r,f⟩ := (hg j).2
        rw [mul_smul,e,mul_inv_rev,mul_smul,f]
        exact ⟨(hg l).1,(hh r).2⟩ }
  have aS : A n ∈ S := by
    intro j
    refine ⟨⟨_,ha j⟩,⟨alpha j,?_⟩⟩
    rw [inv_smul_eq_iff,← ha,← mul_smul,← sq,a_pow,one_smul]
  have bS : B n ∈ S := by
    intro j
    refine ⟨⟨_,hb j⟩,⟨beta (beta j),?_⟩⟩
    rw [inv_smul_eq_iff,← hb,← hb,← mul_smul,← mul_smul,← sq,← pow_succ,b_pow,one_smul]
  have onto : Function.Surjective p := by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨j,e⟩ := (generated S aS bS g i).1
    rw [p0] at e
    exact ⟨j,e.symm.trans (congrArg QuotientGroup.mk (mul_one g))⟩
  have : Finite (Rows n) := Finite.of_surjective _ onto
  have le := Nat.card_le_card_of_surjective p onto
  rw [Nat.card_fin] at le
  have d := orderOf_dvd_of_pow_eq_one (b_pow 2 3 n)
  have size := (zpowers (B n)).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_zpowers] at size
  exact ⟨Nat.finite_of_card_ne_zero (size.trans_ne (mul_ne_zero Nat.card_pos.ne'
    (Nat.pos_of_dvd_of_pos d (by decide)).ne')),size.trans_le (Nat.mul_le_mul le
      (Nat.le_of_dvd (by decide) d))⟩

lemma size3 : Finite (P 3) ∧ Nat.card (P 3) ≤ 12 := by
  let o : Rows 3 := QuotientGroup.mk 1
  let p : Fin 4 → Rows 3 := ![o,
    A 3 • o,
    B 3 • A 3 • o,
    A 3 • B 3 • A 3 • o]
  have aa (q : Rows 3) : A 3 • A 3 • q = q := by rw [← mul_smul,← sq,a_pow,one_smul]
  have bb (q : Rows 3) : B 3 • B 3 • B 3 • q = q := by
    rw [← mul_smul,← mul_smul,← sq,← pow_succ,b_pow,one_smul]
  have rel (q : Rows 3) : B 3 • A 3 •  B 3 • A 3 • B 3 • A 3 • q = q := by
    have e : (B 3 * A 3) ^ 3 • q = q := by rw [ba_pow,one_smul]
    simpa only [pow_succ,pow_zero,one_mul,mul_smul] using e
  have a0 : A 3 • p 0 = p 1 := rfl
  have a1 : A 3 • p 1 = p 0 := aa o
  have b0 : B 3 • p 0 = p 0 := fixB 3
  have b1 : B 3 • p 1 = p 2 := rfl
  have a2 : A 3 • p 2 = p 3 := rfl
  have a3 : A 3 • p 3 = p 2 := aa (p 2)
  have b3 : B 3 • p 3 = p 1 := by
    have e := rel (p 0)
    rw [a0,b1,a2] at e
    apply MulAction.injective (A 3)
    apply MulAction.injective (B 3)
    dsimp only
    rwa [a1,b0]
  have b2 : B 3 • p 2 = p 3 := by
    apply MulAction.injective (B 3)
    have e := bb (p 1)
    rw [b1] at e
    dsimp only
    rwa [b3]
  apply table p 0 rfl ![1,0,3,2] ![0,2,3,1] <;> intro i <;> fin_cases i <;> assumption

lemma size4 : Finite (P 4) ∧ Nat.card (P 4) ≤ 24 := by
  let o : Rows 4 := QuotientGroup.mk 1
  let p : Fin 8 → Rows 4 := ![o,
    A 4 • o,
    B 4 • A 4 • o,
    A 4 • B 4 • A 4 • o,
    B 4 • B 4 • A 4 • o,
    B 4 • A 4 • B 4 • A 4 • o,
    B 4 • B 4 • A 4 • B 4 • A 4 • o,
    A 4 • B 4 • B 4 • A 4 • B 4 • A 4 • o]
  have aa (q : Rows 4) : A 4 • A 4 • q = q := by rw [← mul_smul,← sq,a_pow,one_smul]
  have bb (q : Rows 4) : B 4 • B 4 • B 4 • q = q := by
    rw [← mul_smul,← mul_smul,← sq,← pow_succ,b_pow,one_smul]
  have rel (q : Rows 4) : B 4 • A 4 •  B 4 • A 4 • B 4 • A 4 • B 4 • A 4 • q = q := by
    have e : (B 4 * A 4) ^ 4 • q = q := by rw [ba_pow,one_smul]
    simpa only [pow_succ,pow_zero,one_mul,mul_smul] using e
  have a0 : A 4 • p 0 = p 1 := rfl
  have a1 : A 4 • p 1 = p 0 := aa o
  have b0 : B 4 • p 0 = p 0 := fixB 4
  have b1 : B 4 • p 1 = p 2 := rfl
  have a2 : A 4 • p 2 = p 3 := rfl
  have a3 : A 4 • p 3 = p 2 := aa (p 2)
  have b2 : B 4 • p 2 = p 4 := rfl
  have b3 : B 4 • p 3 = p 5 := rfl
  have b5 : B 4 • p 5 = p 6 := rfl
  have a6 : A 4 • p 6 = p 7 := rfl
  have a7 : A 4 • p 7 = p 6 := aa (p 6)
  have b4 : B 4 • p 4 = p 1 := bb (p 1)
  have a5 : A 4 • p 5 = p 4 := by
    have e := rel (p 0)
    rw [a0,b1,a2,b3] at e
    apply MulAction.injective (B 4)
    apply MulAction.injective (A 4)
    apply MulAction.injective (B 4)
    dsimp only
    rwa [b4,a1,b0]
  have a4 : A 4 • p 4 = p 5 := by rw [← a5,aa]
  have b6 : B 4 • p 6 = p 3 := bb (p 3)
  have b7 : B 4 • p 7 = p 7 := by
    have e := rel (p 6)
    rw [a6] at e
    apply MulAction.injective (A 4)
    apply MulAction.injective (B 4)
    apply MulAction.injective (A 4)
    apply MulAction.injective (B 4)
    apply MulAction.injective (A 4)
    apply MulAction.injective (B 4)
    dsimp only
    rwa [a7,b6,a3,b2,a4,b5]
  apply table p 0 rfl ![1,0,3,2,5,4,7,6] ![0,2,4,5,1,6,3,7] <;> intro i <;> fin_cases i <;> assumption

def Model {H : Type*} [Group H] (n k : ℕ) (s t : H) :=
  Nat.card (P n) = k ∧ ∃ e : P n ≃* H, e (A n) = s ∧ e (B n) = t

lemma recognize {H : Type*} [Group H] {n k : ℕ} (size : Finite (P n) ∧ Nat.card (P n) ≤ k)
    {s t : H} (card : Nat.card H = k) (s2 : s^2=1) (t3 : t^3=1) (st : (s*t)^n=1)
    (gen : ∀ L : Subgroup H, s ∈ L → t ∈ L → L = ⊤) : Model n k s t := by
  let f : P n →* H := toGroup s t s2 t3 st
  have fa : f (A n) = s := toGroup_a _ _ _ _ _
  have fb : f (B n) = t := toGroup_b _ _ _ _ _
  have := size.1
  have onto := MonoidHom.range_eq_top.mp (gen f.range ⟨_,fa⟩ ⟨_,fb⟩)
  have bij := onto.bijective_of_nat_card_le (size.2.trans_eq card.symm)
  exact ⟨(Nat.card_congr (Equiv.ofBijective f bij)).trans card, MulEquiv.ofBijective f bij,fa,fb⟩

lemma altGen {d k : ℕ} (L : Subgroup (alternatingGroup (Fin d)))
    (card : Nat.card (alternatingGroup (Fin d)) = 2*k) (hk : k ∣ Nat.card L) : L = ⊤ := by
  have bound : L.index ≤ 2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := L))
    rw [card_mul_index,card,mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos hk)
  by_cases e : L.index = 2
  · apply top_unique
    rw [← alternatingGroup.closure_isThreeCycles_eq_top,Subgroup.closure_le]
    intro g hg
    have h : orderOf g = 3 :=
      (orderOf_injective _ (alternatingGroup (Fin d)).subtype_injective g).symm.trans
        (Equiv.Perm.IsThreeCycle.orderOf hg)
    have h3 : g^3 = 1 := by rw [← h,pow_orderOf_eq_one]
    apply (L.mul_mem_cancel_left (sq_mem_of_index_two e g)).mp
    rw [← pow_succ,h3]
    exact L.one_mem
  · have := L.index_pos
    exact index_eq_one.mp (by omega)

def x2 : Perm (Fin 3) := Equiv.swap 0 1
def y2 : Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
def x3 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3,by simp [Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_swap']⟩
def y3 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2,by simp [Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_swap']⟩
def x4 : Perm (Fin 4) := Equiv.swap 0 1
def y4 : Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
def x5 : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3,by simp [Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_swap']⟩
def y5 : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 2 4,by simp [Equiv.Perm.mem_alternatingGroup,Equiv.Perm.sign_swap']⟩

lemma two : Model 2 6 x2 y2 := by
  have eq : Nat.card (P 2) = 6 :=
    (Nat.card_congr (rotate 2 2 3).symm.toEquiv).trans (count22 (by decide))
  apply recognize ⟨Nat.finite_of_card_ne_zero (by omega),eq.le⟩ (by rw [Nat.card_perm,Nat.card_fin]; decide)
    (by decide) (by decide) (by decide)
  intro L x y
  have d2 := L.orderOf_dvd_natCard x
  have d3 := L.orderOf_dvd_natCard y
  rw [show orderOf x2 = 2 from orderOf_eq_prime (by decide) (by decide)] at d2
  rw [show orderOf y2 = 3 from orderOf_eq_prime (by decide) (by decide)] at d3
  apply L.eq_top_of_le_card
  rw [Nat.card_perm,Nat.card_fin]
  exact Nat.le_of_dvd Nat.card_pos (Nat.lcm_dvd d2 d3)

lemma three : Model 3 12 x3 y3 := by
  apply recognize size3 (by rw [nat_card_alternatingGroup,Nat.card_fin]; decide)
    (by decide) (by decide) (by decide)
  intro L x y
  apply altGen (k := 6) L (by rw [nat_card_alternatingGroup,Nat.card_fin]; decide)
  have d2 := L.orderOf_dvd_natCard x
  have d3 := L.orderOf_dvd_natCard y
  rw [show orderOf x3 = 2 from orderOf_eq_prime (by decide) (by decide)] at d2
  rw [show orderOf y3 = 3 from orderOf_eq_prime (by decide) (by decide)] at d3
  exact Nat.lcm_dvd d2 d3

lemma four : Model 4 24 x4 y4 := by
  apply recognize size4 (by rw [Nat.card_perm,Nat.card_fin]; decide)
    (by decide) (by decide) (by decide)
  intro L x y
  have h : Equiv.swap (1 : Fin 4) 2 ∈ L := by
    rw [show Equiv.swap (1 : Fin 4) 2 = x4 * (y4*x4*y4⁻¹) * x4 by decide]
    exact mul_mem (mul_mem x (mul_mem (mul_mem y x) (inv_mem y))) x
  have h' : Equiv.swap (2 : Fin 4) 3 ∈ L := by
    rw [show Equiv.swap (2 : Fin 4) 3 = Equiv.swap 1 2 * y4 by decide]
    exact mul_mem h y
  apply (eq_top_iff' _).mpr
  intro g
  have sub : Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ)
      ≤ L.toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact x
    · exact h
    · exact h'
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at sub
  exact sub (Submonoid.mem_top g)

lemma five : Model 5 60 x5 y5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have eq := count235
  apply recognize ⟨Nat.finite_of_card_ne_zero (eq.trans_ne (by decide)),eq.le⟩
    (by rw [nat_card_alternatingGroup,Nat.card_fin]; decide) (by decide) (by decide) (by decide)
  intro L x y
  apply altGen (k := 30) L (by rw [nat_card_alternatingGroup,Nat.card_fin]; decide)
  have d2 := L.orderOf_dvd_natCard x
  have d3 := L.orderOf_dvd_natCard y
  have d5 := L.orderOf_dvd_natCard (mul_mem x y)
  rw [show orderOf x5 = 2 from orderOf_eq_prime (by decide) (by decide)] at d2
  rw [show orderOf y5 = 3 from orderOf_eq_prime (by decide) (by decide)] at d3
  rw [show orderOf (x5*y5) = 5 from orderOf_eq_prime (by decide) (by decide)] at d5
  exact Nat.lcm_dvd (Nat.lcm_dvd d2 d3) d5

lemma six : Infinite (P 6) := by
  let w := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hw : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have w3 := hw.pow_eq_one
  have sum : 1 + w + w^2 = 0 := by
    simpa [Finset.sum_range_succ] using hw.geom_sum_eq_zero (by decide)
  let x : Perm ℂ := ⟨fun z => -z,fun z => -z,neg_neg,neg_neg⟩
  let y : Perm ℂ :=
    { toFun := fun z => w*z+1
      invFun := fun z => w^2*(z-1)
      left_inv := by intro z; dsimp; linear_combination z * w3
      right_inv := by intro z; dsimp; linear_combination (z-1) * w3 }
  have x2 : x^2 = 1 := by ext z; change - -z = z; exact neg_neg _
  have y3 : y^3 = 1 := by
    apply Equiv.ext
    intro z
    change w*(w*(w*z+1)+1)+1 = z
    linear_combination z * w3 + sum
  have z3 (z : ℂ) : ((x*y)^3) z = -z - w^2 + w - 1 := by
    change -(w * (-(w * (-(w*z+1))+1))+1) = _
    linear_combination -z * w3
  have z6 : (x*y)^6 = 1 := by
    apply Equiv.ext
    intro z
    rw [show (6 : ℕ) = 3+3 by decide,pow_add,Perm.mul_apply,z3,z3,Perm.one_apply]
    ring
  let f : P 6 →* Perm ℂ := toGroup x y x2 y3 z6
  let u := B 6 * A 6 * (B 6)⁻¹ * A 6
  have tr (z : ℂ) : f u z = z + 2 := by
    simp only [u,map_mul,map_inv,show f (A 6) = x from toGroup_a _ _ _ _ _,
      show f (B 6) = y from toGroup_b _ _ _ _ _]
    change w * (-(w^2 * (-z-1))) + 1 = _
    linear_combination (z+1) * w3
  have it (m : ℕ) : f (u^m) 0 = (m : ℂ) * 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',map_mul,Perm.mul_apply,tr,ih,Nat.cast_succ]; ring
  apply Infinite.of_injective (fun m : ℕ => u ^ m)
  intro i j e
  have eq := congrArg (fun g => f g 0) e
  change f (u^i) 0 = f (u^j) 0 at eq
  rw [it,it] at eq
  exact_mod_cast mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) eq

theorem certificate :
    Model 2 6 x2 y2 ∧ Model 3 12 x3 y3 ∧ Model 4 24 x4 y4 ∧ Model 5 60 x5 y5 ∧ Infinite (P 6) :=
  ⟨two,three,four,five,six⟩

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Polyhedral
