import Mathlib
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Det
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines
import Arche.Lessons.CertFour.LinIwasawa.SmallFields
import Arche.Lessons.CertFour.LinIwasawa.OrderTwo
import Arche.Lessons.Astra.LinearPslSimple1.Shared
import Arche.Lessons.Astra.LinearTransvections1.Perfect
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa

/-!
Solutions of exercises on centres of linear groups, projective groups and exceptional
isomorphisms.
-/

namespace Arche.Lessons.Sol.L4.B19

open Matrix OnePoint Subgroup
open scoped MatrixGroups commutatorElement
open Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1
open Arche.Lessons.Astra.LinearPslSimple1
open Arche.Lessons.CertFour.LinIwasawa
open Arche.Lessons.CertFour.LinIwasawa.Line (mat)

/-! ### Shared facts -/

section General
variable (F : Type*) [Field F] (n : ℕ)

lemma centre_bot_iff (hn : 1 ≤ n) :
    center (Matrix.SpecialLinearGroup (Fin n) F) = ⊥ ↔ ∀ a : F, a ^ n = 1 → a = 1 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h a ha
    have hd : (Matrix.scalar (Fin n) a).det = 1 := by
      simp [Matrix.scalar_apply, ha]
    let A : Matrix.SpecialLinearGroup (Fin n) F := ⟨_, hd⟩
    have hm : A ∈ center (Matrix.SpecialLinearGroup (Fin n) F) :=
      Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨a, by simpa using ha, rfl⟩
    rw [h, mem_bot] at hm
    have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin n) F => A.val 0 0) hm
    simpa [A, Matrix.scalar_apply] using this
  · intro h
    refine (eq_bot_iff_forall _).2 fun A hA => ?_
    obtain ⟨r, hr, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
    rw [Fintype.card_fin] at hr
    apply Subtype.ext
    rw [← e, h r hr, map_one]
    rfl

lemma card_centre [Finite F] (hn : 1 ≤ n) :
    Nat.card (center (Matrix.SpecialLinearGroup (Fin n) F)) = n.gcd (Nat.card F - 1) := by
  have h := Nat.card_congr
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin n) (R := F)).toEquiv
  rw [Fintype.card_fin, max_eq_left hn] at h
  have e : rootsOfUnity n F = (powMonoidHom n : Fˣ →* Fˣ).ker := by
    ext x
    rw [mem_rootsOfUnity, MonoidHom.mem_ker, powMonoidHom_apply]
  rw [h, e, IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm]

lemma card_SL [Finite F] (hn : 1 ≤ n) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) =
      n.gcd (Nat.card F - 1) * Nat.card (Det.PSL F n) := by
  rw [card_eq_card_quotient_mul_card_subgroup (center (Matrix.SpecialLinearGroup (Fin n) F)),
    card_centre F n hn, mul_comm]

lemma card_PGL [Finite F] (hn : 1 ≤ n) :
    Nat.card (Det.PGL F n) = n.gcd (Nat.card F - 1) * Nat.card (Det.PSL F n) := by
  rw [← (Det.img F n).index_mul_card, Det.finiteIndex F n hn,
    Nat.card_congr (Det.identify F n hn).toEquiv]

lemma img_top_iff (hn : 1 ≤ n) : Det.img F n = ⊤ ↔ ∀ a : Fˣ, ∃ c : Fˣ, c ^ n = a :=
  (Det.certificate F n hn).2.2.2.2.2.2.2.2.1

lemma finite_iff [Finite F] (hn : 1 ≤ n) :
    (center (Matrix.SpecialLinearGroup (Fin n) F) = ⊥ ↔ Det.img F n = ⊤) ∧
    (center (Matrix.SpecialLinearGroup (Fin n) F) = ⊥ ↔ n.gcd (Nat.card F - 1) = 1) := by
  have h1 : center (Matrix.SpecialLinearGroup (Fin n) F) = ⊥ ↔ n.gcd (Nat.card F - 1) = 1 := by
    rw [← card_eq_one, card_centre F n hn]
  refine ⟨?_, h1⟩
  rw [h1, ← index_eq_one, Det.finiteIndex F n hn]

end General

/-! ### Exercise 13 -/

/-- `x.grp.linear.centres-and-projective-groups.13.solution` -/
theorem exercise13 :
    (∀ (F : Type*) [Field F] (n : ℕ), 1 ≤ n →
      Nonempty (center (Matrix.SpecialLinearGroup (Fin n) F) ≃* (powMonoidHom n : Fˣ →* Fˣ).ker) ∧
      (center (Matrix.SpecialLinearGroup (Fin n) F) = ⊥ ↔ ∀ a : F, a ^ n = 1 → a = 1) ∧
      (Det.img F n = ⊤ ↔ ∀ a : Fˣ, ∃ c : Fˣ, c ^ n = a)) ∧
    (center (Matrix.SpecialLinearGroup (Fin 3) ℚ) = ⊥ ∧ Det.img ℚ 3 ≠ ⊤ ∧
      ∀ g : GL (Fin 3) ℚ, g.val = diagonal ![2, 1, 1] → Det.piG ℚ 3 g ∉ Det.img ℚ 3) ∧
    (center (Matrix.SpecialLinearGroup (Fin 2) (RatFunc (ZMod 2))) = ⊥ ∧
      Det.img (RatFunc (ZMod 2)) 2 ≠ ⊤) ∧
    ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) ∈ center (Matrix.SpecialLinearGroup (Fin 2) ℂ) ∧
      center (Matrix.SpecialLinearGroup (Fin 2) ℂ) ≠ ⊥ ∧ Det.img ℂ 2 = ⊤) ∧
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 2 ≤ n →
      (center (Matrix.SpecialLinearGroup (Fin n) F) = ⊥ ↔ Det.img F n = ⊤) ∧
      (center (Matrix.SpecialLinearGroup (Fin n) F) = ⊥ ↔ n.gcd (Nat.card F - 1) = 1)) := by
  have cube : ∀ r : ℚ, r ^ 3 ≠ 2 := by
    intro r hr
    have h : Irrational (r : ℝ) := by
      refine irrational_nrt_of_notint_nrt 3 2 (by exact_mod_cast hr) ?_ (by norm_num)
      rintro ⟨y, hy⟩
      have h2 : (y : ℝ) ^ 3 = 2 := by
        rw [← hy]; exact_mod_cast hr
      have h3 : y ^ 3 = 2 := by exact_mod_cast h2
      have l : y < 2 := by
        by_contra c
        have := pow_le_pow_left₀ (by norm_num) (not_lt.1 c) 3
        omega
      have l' : -1 < y := by
        by_contra c
        have := (Odd.strictMono_pow (R := ℤ) (n := 3) (by decide)).monotone (not_lt.1 c)
        norm_num at this
        omega
      interval_cases y <;> norm_num at h3
    exact h ⟨r, rfl⟩
  refine ⟨fun F _ n hn => ⟨?_, centre_bot_iff F n hn, img_top_iff F n hn⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun F _ _ n hn => finite_iff F n (by omega)⟩
  · have e : rootsOfUnity n F = (powMonoidHom n : Fˣ →* Fˣ).ker := by
      ext x
      rw [mem_rootsOfUnity, MonoidHom.mem_ker, powMonoidHom_apply]
    have i := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin n) (R := F)
    rw [Fintype.card_fin, max_eq_left hn, e] at i
    exact ⟨i⟩
  · rw [centre_bot_iff ℚ 3 (by norm_num)]
    intro a ha
    exact (Odd.strictMono_pow (R := ℚ) (n := 3) (by decide)).injective (by simpa using ha)
  · rw [Ne, img_top_iff ℚ 3 (by norm_num)]
    intro h
    obtain ⟨c, hc⟩ := h (Units.mk0 2 two_ne_zero)
    exact cube c (by simpa using congrArg Units.val hc)
  · intro g hg h
    obtain ⟨s, z, hz, e⟩ := (Det.image_criterion ℚ 3 g).1 h
    rw [Det.Z, GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a, rfl⟩ := hz
    have := congrArg (fun x => (GeneralLinearGroup.det x : ℚ)) e
    have hg' : (GeneralLinearGroup.det g : ℚ) = 2 := by
      change g.val.det = 2
      rw [hg, det_diagonal, Fin.prod_univ_three]
      simp
    simp only [map_mul, Det.scalar_det, Matrix.SpecialLinearGroup.coeToGL_det, one_mul,
      Units.val_pow_eq_pow_val, hg'] at this
    exact cube _ this
  · rw [centre_bot_iff _ 2 (by norm_num)]
    intro a ha
    have h2 : (2 : RatFunc (ZMod 2)) = 0 := by
      have := CharP.cast_eq_zero (RatFunc (ZMod 2)) 2
      exact_mod_cast this
    have : (a - 1) ^ 2 = 0 := by linear_combination ha + (1 - a) * h2
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · rw [Ne, img_top_iff _ 2 (by norm_num)]
    intro h
    obtain ⟨c, hc⟩ := h (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
    have e : (c : RatFunc (ZMod 2)) ^ 2 = RatFunc.X := by
      simpa using congrArg Units.val hc
    have := congrArg RatFunc.intDegree e
    rw [sq, RatFunc.intDegree_mul c.ne_zero c.ne_zero, RatFunc.intDegree_X] at this
    omega
  · rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨-1, by simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  · rw [Ne, centre_bot_iff ℂ 2 (by norm_num)]
    intro h
    have := h (-1) (by norm_num)
    norm_num at this
  · rw [img_top_iff ℂ 2 (by norm_num)]
    intro a
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (n := 2) two_pos
    have h0 : c ≠ 0 := by
      rintro rfl
      exact a.ne_zero (by rw [← hc]; norm_num)
    exact ⟨Units.mk0 c h0, Units.ext (by simpa using hc)⟩

/-! ### Exercise 14 -/

/-- `x.grp.linear.centres-and-projective-groups.14.solution` -/
theorem exercise14 :
    Nonempty (PGL(2, ZMod 3) ≃* Equiv.Perm (Fin 4)) ∧
    Nonempty (PSL(2, ZMod 3) ≃* alternatingGroup (Fin 4)) := by
  have h := SmallFields.three (F := ZMod 3) (by simp)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ### Exercise 15 -/

section Fifteen
variable (F : Type*) [Field F]

lemma one_involution [Finite F] (h : Odd (Nat.card F)) (A : Matrix.SpecialLinearGroup (Fin 2) F) :
    orderOf A = 2 ↔ A = -1 := by
  classical
  have h1 := Line.one_ne_neg h
  have hne : (-1 : Matrix.SpecialLinearGroup (Fin 2) F) ≠ 1 := by
    intro e
    exact h1 (by simpa using (congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F => M.val 0 0) e).symm)
  constructor
  · intro hA
    have h2 : A * A = 1 := by
      have := pow_orderOf_eq_one A
      rwa [hA, sq] at this
    refine (OrderTwo.squareOne h1 A h2).resolve_left fun e => ?_
    rw [e, orderOf_one] at hA
    omega
  · rintro rfl
    exact orderOf_eq_prime (by rw [neg_one_sq]) hne

lemma psl_involution : ∃ y : PSL(2, F), y ^ 2 = 1 ∧ y ≠ 1 := by
  refine ⟨Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.proj F (Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.flip F),
    ?_, ?_⟩
  · rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨-1, by simp, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_pow]
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.flip, sq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.scalar_apply]
  · intro e
    obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
      ((QuotientGroup.eq_one_iff (Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.flip F)).mp e)
    simpa [Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.flip, Matrix.scalar_apply] using
      congrArg (fun M => M 1 0) hr

lemma three_involutions [Finite F] :
    ∃ x y z : PSL(2, F) × Multiplicative (ZMod 2), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      orderOf x = 2 ∧ orderOf y = 2 ∧ orderOf z = 2 := by
  obtain ⟨y, hy, hy1⟩ := psl_involution F
  have c2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
  have c1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  refine ⟨(y, 1), (1, Multiplicative.ofAdd 1), (y, Multiplicative.ofAdd 1), ?_, ?_, ?_,
    orderOf_eq_prime ?_ ?_, orderOf_eq_prime ?_ ?_, orderOf_eq_prime ?_ ?_⟩
  · exact fun e => hy1 (congrArg Prod.fst e)
  · exact fun e => hy1 (congrArg Prod.fst e).symm
  · exact fun e => c1 (congrArg Prod.snd e).symm
  · exact Prod.ext (by simpa using hy) (by simp)
  · exact fun e => hy1 (congrArg Prod.fst e)
  · exact Prod.ext (by simp) (by simpa using c2)
  · exact fun e => c1 (congrArg Prod.snd e)
  · exact Prod.ext (by simpa using hy) (by simpa using c2)
  · exact fun e => hy1 (congrArg Prod.fst e)

lemma not_iso_two [Finite F] (h : Odd (Nat.card F)) :
    IsEmpty (Matrix.SpecialLinearGroup (Fin 2) F ≃* PSL(2, F) × Multiplicative (ZMod 2)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, y, _, hxy, _, _, hx, hy, _⟩ := three_involutions F
  have key : ∀ u : PSL(2, F) × Multiplicative (ZMod 2), orderOf u = 2 → u = e (-1) := by
    intro u hu
    have : e.symm u = -1 :=
      (one_involution F h _).1 ((orderOf_injective e.symm.toMonoidHom e.symm.injective u).trans hu)
    rw [← this, e.apply_symm_apply]
  exact hxy ((key x hx).trans (key y hy).symm)

lemma nontrivial_centre_of_prod {A C : Type*} [Group A] [CommGroup C] [Nontrivial C] :
    center (A × C) ≠ ⊥ := by
  obtain ⟨c, hc⟩ := exists_ne (1 : C)
  intro h
  have : ((1, c) : A × C) ∈ center (A × C) := by
    refine mem_center_iff.2 fun g => Prod.ext (by simp) (mul_comm _ _)
  rw [h, mem_bot] at this
  exact hc (congrArg Prod.snd this)

lemma centre_iso {A B : Type*} [Group A] [Group B] (e : A ≃* B) (h : center B = ⊥) :
    center A = ⊥ := by
  refine (eq_bot_iff_forall _).2 fun a ha => ?_
  have : e a ∈ center B := by
    refine mem_center_iff.2 fun b => ?_
    have := congrArg e (mem_center_iff.1 ha (e.symm b))
    simpa using this
  rw [h, mem_bot] at this
  exact e.injective (by rw [this, map_one])

lemma different [Finite F] (n : ℕ) (hn : 2 ≤ n) (hd : n.gcd (Nat.card F - 1) ≠ 1) :
    IsEmpty (Det.PGL F n ≃* Matrix.SpecialLinearGroup (Fin n) F) ∧
    IsEmpty (Det.PGL F n ≃*
      Det.PSL F n × Multiplicative (ZMod (n.gcd (Nat.card F - 1)))) ∧
    IsEmpty (Matrix.SpecialLinearGroup (Fin n) F ≃*
      Det.PSL F n × Multiplicative (ZMod (n.gcd (Nat.card F - 1)))) := by
  have : Fact (1 < n.gcd (Nat.card F - 1)) := ⟨by
    have := Nat.gcd_pos_of_pos_left (Nat.card F - 1) (show 0 < n by omega)
    omega⟩
  have hP : center (Det.PGL F n) = ⊥ := (Lines.certificate F n (by omega)).2.1
  have hS : center (Matrix.SpecialLinearGroup (Fin n) F) ≠ ⊥ := by
    rw [Ne, (finite_iff F n (by omega)).2]
    exact hd
  refine ⟨⟨fun e => hS (centre_iso e.symm hP)⟩,
    ⟨fun e => nontrivial_centre_of_prod (centre_iso e.symm hP)⟩, ?_⟩
  by_cases hg : Shared.Good n F
  · refine ⟨fun e => ?_⟩
    have p := Shared.perfect (F := F) hn hg
    let f : Matrix.SpecialLinearGroup (Fin n) F →*
        Multiplicative (ZMod (n.gcd (Nat.card F - 1))) := (MonoidHom.snd _ _).comp e.toMonoidHom
    have hf : Function.Surjective f := fun c => ⟨e.symm (1, c), by simp [f]⟩
    have hk : commutator (Matrix.SpecialLinearGroup (Fin n) F) ≤ f.ker :=
      Group.Abelianization.commutator_le_ker f
    rw [p] at hk
    obtain ⟨c, hc⟩ := exists_ne (1 : Multiplicative (ZMod (n.gcd (Nat.card F - 1))))
    obtain ⟨x, hx⟩ := hf c
    exact hc (hx ▸ hk (mem_top x))
  · unfold Shared.Good at hg
    obtain ⟨rfl, hg⟩ := Classical.not_imp.1 hg
    have h3 : Nat.card F = 3 := by
      by_contra c
      refine hg (fun _ => ⟨fun h2 => hd (by rw [h2]; decide), c⟩)
    have e2 : Nat.gcd 2 (Nat.card F - 1) = 2 := by rw [h3]; decide
    rw [e2]
    exact not_iso_two F (by rw [h3]; decide)

end Fifteen

lemma sl23 :
    (∃ x : SL(2, ZMod 3), orderOf x = 4) ∧ (∃ x : SL(2, ZMod 3), orderOf x = 6) ∧
    (∀ x : SL(2, ZMod 3), orderOf x ≠ 12) ∧
    (∀ K : Subgroup SL(2, ZMod 3), Nat.card K = 2 ↔ K = center SL(2, ZMod 3)) := by
  have odd3 : Odd (Nat.card (ZMod 3)) := by rw [Nat.card_zmod]; decide
  have hc : center SL(2, ZMod 3) = zpowers (-1) := by
    ext x
    have : ∀ x : SL(2, ZMod 3), (∀ y, y * x = x * y) ↔ x = 1 ∨ x = -1 := by decide
    rw [mem_center_iff, this]
    constructor
    · rintro (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
    · rintro ⟨k, rfl⟩
      have h2 : orderOf (-1 : SL(2, ZMod 3)) = 2 := (one_involution _ odd3 _).2 rfl
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        change (-1 : SL(2, ZMod 3)) ^ (m + m) = 1
        rw [← two_mul, _root_.zpow_mul]
        have : (-1 : SL(2, ZMod 3)) ^ (2 : ℤ) = 1 := by decide
        rw [this, _root_.one_zpow]
      · right
        change (-1 : SL(2, ZMod 3)) ^ (2 * m + 1) = -1
        rw [_root_.zpow_add, _root_.zpow_mul]
        have : (-1 : SL(2, ZMod 3)) ^ (2 : ℤ) = 1 := by decide
        rw [this, _root_.one_zpow, one_mul, zpow_one]
  have hz : Nat.card (center SL(2, ZMod 3)) = 2 := by
    rw [hc, Nat.card_zpowers]
    exact (one_involution _ odd3 _).2 rfl
  refine ⟨?_, ?_, ?_, fun K => ⟨fun hK => ?_, fun h => h ▸ hz⟩⟩
  · have : ∃ x : SL(2, ZMod 3), x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by decide
    obtain ⟨x, h4, h2⟩ := this
    exact ⟨x, orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)⟩
  · have : ∃ x : SL(2, ZMod 3), x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1 := by decide
    obtain ⟨x, h6, h2, h3⟩ := this
    refine ⟨x, (orderOf_eq_iff (by norm_num)).2 ⟨h6, fun m hm hm0 => ?_⟩⟩
    have h1 : x ≠ 1 := fun e => h2 (by rw [e, one_pow])
    have h4 : x ^ 4 ≠ 1 := fun e => h2 (by
      calc x ^ 2 = x ^ 6 * x ^ 2 := by rw [h6, one_mul]
        _ = x ^ 4 * x ^ 4 := by rw [← pow_add, ← pow_add]
        _ = 1 := by rw [e, one_mul])
    have h5 : x ^ 5 ≠ 1 := fun e => h1 (by
      rw [pow_succ, e, one_mul] at h6; exact h6)
    interval_cases m
    exacts [by simpa using h1, h2, h3, h4, h5]
  · intro x hx
    have : ∀ x : SL(2, ZMod 3), x ^ 4 = 1 ∨ x ^ 6 = 1 := by decide
    rcases this x with h | h <;>
    · have := orderOf_dvd_of_pow_eq_one h
      rw [hx] at this
      omega
  · have : Finite K := inferInstance
    obtain ⟨g, hg⟩ : ∃ g : K, g ≠ 1 := by
      have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      exact exists_ne 1
    have h2 : orderOf g = 2 := by
      have := orderOf_dvd_natCard g
      rw [hK] at this
      rcases (Nat.dvd_prime Nat.prime_two).1 this with h | h
      · exact absurd (orderOf_eq_one_iff.1 h) hg
      · exact h
    have : (g : SL(2, ZMod 3)) = -1 := (one_involution _ odd3 _).1 (by rw [orderOf_coe, h2])
    symm
    refine eq_of_le_of_card_ge ?_ (by rw [hK, hz])
    rw [hc, zpowers_le, ← this]
    exact g.2

/-- `x.grp.linear.centres-and-projective-groups.15.solution` -/
theorem exercise15 :
    (∀ n q : ℕ, 2 ≤ n → IsPrimePow q → n * q ≤ 12 →
      (n, q) ∈ [(2,2), (2,3), (2,4), (2,5), (3,2), (3,3), (3,4), (4,2), (4,3), (5,2), (6,2)]) ∧
    (∀ p ∈ [(2,2), (2,3), (2,4), (2,5), (3,2), (3,3), (3,4), (4,2), (4,3), (5,2), (6,2)],
      2 ≤ p.1 ∧ IsPrimePow p.2 ∧ p.1 * p.2 ≤ 12) ∧
    ([(2,2), (2,3), (2,4), (2,5), (3,2), (3,3), (3,4), (4,2), (4,3), (5,2), (6,2)].map
      (fun p : ℕ × ℕ => p.1.gcd (p.2 - 1)) = [1, 2, 1, 2, 1, 1, 3, 1, 2, 1, 1]) ∧
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 2 ≤ n →
      Nat.card (Matrix.SpecialLinearGroup (Fin n) F) = Nat.card (Det.PGL F n) ∧
      Nat.card (Det.PGL F n) =
        Nat.card (Det.PSL F n × Multiplicative (ZMod (n.gcd (Nat.card F - 1))))) ∧
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 2 ≤ n → n.gcd (Nat.card F - 1) = 1 →
      Nonempty (Matrix.SpecialLinearGroup (Fin n) F ≃* Det.PGL F n) ∧
      Nonempty (Det.PSL F n ≃* Matrix.SpecialLinearGroup (Fin n) F) ∧
      Nonempty (Det.PSL F n × Multiplicative (ZMod (n.gcd (Nat.card F - 1))) ≃*
        Matrix.SpecialLinearGroup (Fin n) F)) ∧
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 2 ≤ n → n.gcd (Nat.card F - 1) ≠ 1 →
      IsEmpty (Det.PGL F n ≃* Matrix.SpecialLinearGroup (Fin n) F) ∧
      IsEmpty (Det.PGL F n ≃*
        Det.PSL F n × Multiplicative (ZMod (n.gcd (Nat.card F - 1)))) ∧
      IsEmpty (Matrix.SpecialLinearGroup (Fin n) F ≃*
        Det.PSL F n × Multiplicative (ZMod (n.gcd (Nat.card F - 1))))) ∧
    (∀ (F : Type*) [Field F] [Finite F], Odd (Nat.card F) →
      (∀ A : Matrix.SpecialLinearGroup (Fin 2) F, orderOf A = 2 ↔ A = -1) ∧
      (∃ x y z : PSL(2, F) × Multiplicative (ZMod 2), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        orderOf x = 2 ∧ orderOf y = 2 ∧ orderOf z = 2) ∧
      IsEmpty (Matrix.SpecialLinearGroup (Fin 2) F ≃* PSL(2, F) × Multiplicative (ZMod 2))) ∧
    ((∃ x : SL(2, ZMod 3), orderOf x = 4) ∧ (∃ x : SL(2, ZMod 3), orderOf x = 6) ∧
      (∀ x : SL(2, ZMod 3), orderOf x ≠ 12) ∧
      (∀ K : Subgroup SL(2, ZMod 3), Nat.card K = 2 ↔ K = center SL(2, ZMod 3))) := by
  refine ⟨?_, ?_, by decide, ?_, ?_, fun F _ _ n hn hd => different F n hn hd,
    fun F _ _ h => ⟨one_involution F h, three_involutions F, not_iso_two F h⟩, sl23⟩
  · intro n q hn hq h
    have h2 := hq.two_le
    have hq6 : q ≤ 6 := by nlinarith
    have hn6 : n ≤ 6 := by nlinarith
    have h6 : ¬ IsPrimePow 6 := by
      rw [isPrimePow_nat_iff]
      rintro ⟨p, k, hp, _, e⟩
      have a : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (e ▸ (by norm_num : 2 ∣ 6))
      have b : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (e ▸ (by norm_num : 3 ∣ 6))
      rcases hp.eq_one_or_self_of_dvd _ a with x | x
      · omega
      · rw [← x] at b; omega
    interval_cases q <;> interval_cases n <;> first | omega | exact absurd hq h6 | simp
  · have a : IsPrimePow 2 := Nat.prime_two.isPrimePow
    have b : IsPrimePow 3 := Nat.prime_three.isPrimePow
    have c : IsPrimePow 4 := a.pow two_ne_zero
    have d : IsPrimePow 5 := Nat.prime_five.isPrimePow
    intro p hp
    fin_cases hp <;> exact ⟨by norm_num, by assumption, by norm_num⟩
  · intro F _ _ n hn
    have : NeZero (n.gcd (Nat.card F - 1)) :=
      ⟨(Nat.gcd_pos_of_pos_left _ (show 0 < n by omega)).ne'⟩
    refine ⟨by rw [card_SL F n (by omega), card_PGL F n (by omega)], ?_⟩
    rw [card_PGL F n (by omega), Nat.card_prod,
      Nat.card_congr (Multiplicative.toAdd (α := ZMod _)), Nat.card_zmod, mul_comm]
  · intro F _ _ n hn hd
    have hbot : center (Matrix.SpecialLinearGroup (Fin n) F) = ⊥ :=
      (finite_iff F n (by omega)).2.2 hd
    have htop : Det.img F n = ⊤ := (finite_iff F n (by omega)).1.1 hbot
    have inj : Function.Injective (Det.res F n) := by
      rw [← MonoidHom.ker_eq_bot_iff, Det.kernel F n (by omega), hbot]
    have e1 : Matrix.SpecialLinearGroup (Fin n) F ≃* Det.PGL F n :=
      MulEquiv.ofBijective _ ⟨inj, MonoidHom.range_eq_top.1 htop⟩
    have e2 : Det.PSL F n ≃* Matrix.SpecialLinearGroup (Fin n) F :=
      (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
    have : Subsingleton (Multiplicative (ZMod (n.gcd (Nat.card F - 1)))) := by
      rw [hd]; infer_instance
    have : Unique (Multiplicative (ZMod (n.gcd (Nat.card F - 1)))) := uniqueOfSubsingleton 1
    exact ⟨⟨e1⟩, ⟨e2⟩, ⟨MulEquiv.prodUnique.trans e2⟩⟩

/-! ### Exercise 16 -/

lemma img_le_commutator (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n)
    (h : ¬ (n = 2 ∧ Nat.card F = 2)) : Det.img F n ≤ commutator (Det.PGL F n) := by
  by_cases hg : Shared.Good n F
  · have p := Shared.perfect (F := F) hn hg
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ commutator (Matrix.SpecialLinearGroup (Fin n) F) := p ▸ mem_top s
    have := mem_map_of_mem (Det.res F n) hs
    rw [_root_.commutator_def, map_commutator] at this
    exact commutator_mono le_top le_top this
  · unfold Shared.Good at hg
    obtain ⟨rfl, hg⟩ := Classical.not_imp.1 hg
    have h3 : Nat.card F = 3 := by
      by_contra c
      exact hg (fun _ => ⟨fun h2 => h ⟨rfl, h2⟩, c⟩)
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite F
    classical
    obtain ⟨hb, hA, _, _⟩ := SmallFields.three (F := F) h3
    obtain ⟨e⟩ := SmallFields.line_equiv (F := F) (n := 4) (by rw [h3])
    have all : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
        ∃ a b : Equiv.Perm (Fin 4), a * b * a⁻¹ * b⁻¹ = σ := by
      decide +kernel
    rintro _ ⟨s, rfl⟩
    have hmem : SmallFields.moeb F (Det.res F 2 s) ∈ alternatingGroup (OnePoint F) := by
      rw [← hA]
      exact mem_map_of_mem _ ⟨s, rfl⟩
    obtain ⟨a, b, hab⟩ := all (e.permCongrHom (SmallFields.moeb F (Det.res F 2 s))) (by
      change Equiv.Perm.sign (e.permCongr _) = 1
      rw [Equiv.Perm.sign_permCongr]
      exact Equiv.Perm.mem_alternatingGroup.1 hmem)
    let ψ : Det.PGL F 2 ≃* Equiv.Perm (Fin 4) :=
      (MulEquiv.ofBijective _ hb).trans e.permCongrHom
    have : Det.res F 2 s = ⁅ψ.symm a, ψ.symm b⁆ := by
      apply ψ.injective
      rw [map_commutatorElement, ψ.apply_symm_apply, ψ.apply_symm_apply, commutatorElement_def, hab]
      rfl
    rw [this, _root_.commutator_def]
    exact commutator_mem_commutator (mem_top _) (mem_top _)

lemma trivial_on_img (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n)
    (h : ¬ (n = 2 ∧ Nat.card F = 2)) {A : Type*} [CommGroup A] (φ : Det.PGL F n →* A) :
    Det.img F n ≤ φ.ker :=
  (img_le_commutator F n hn h).trans (Group.Abelianization.commutator_le_ker φ)

lemma count_cyclic {Q C : Type*} [Group Q] [IsCyclic Q] [Finite Q]
    [CommGroup C] [IsCyclic C] [Finite C] :
    Nat.card (Q →* C) = (Nat.card Q).gcd (Nat.card C) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  have ho : orderOf g = Nat.card Q := orderOf_eq_card_of_forall_mem_zpowers hg
  have e : (Q →* C) ≃ (powMonoidHom (Nat.card Q) : C →* C).ker :=
    { toFun := fun f => ⟨f g, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, ← ho, pow_orderOf_eq_one, map_one]⟩
      invFun := fun x => monoidHomOfForallMemZpowers hg (g' := (x : C)) (by
        rw [ho]
        exact orderOf_dvd_of_pow_eq_one x.2)
      left_inv := fun f => by
        refine (MonoidHom.eq_iff_eq_on_generator hg _ _).2 ?_
        rw [monoidHomOfForallMemZpowers_apply_gen]
      right_inv := fun x => Subtype.ext (monoidHomOfForallMemZpowers_apply_gen _ _) }
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm]

lemma count_homs (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 2 ≤ n)
    (h : ¬ (n = 2 ∧ Nat.card F = 2)) (C : Type*) [CommGroup C] [IsCyclic C] [Finite C] :
    Nat.card (Det.PGL F n →* C) = (n.gcd (Nat.card F - 1)).gcd (Nat.card C) := by
  have : (Det.img F n).Normal := Det.normal F n
  have e : (Det.PGL F n →* C) ≃ (Det.PGL F n ⧸ Det.img F n →* C) :=
    { toFun := fun φ => QuotientGroup.lift _ φ (trivial_on_img F n hn h φ)
      invFun := fun ψ => ψ.comp (QuotientGroup.mk' _)
      left_inv := fun φ => MonoidHom.ext fun x => rfl
      right_inv := fun ψ => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => rfl) }
  have q := (Det.quotientIso F n (by omega))
  have : IsCyclic (Fˣ ⧸ Det.nth F n) :=
    isCyclic_of_surjective (QuotientGroup.mk' (Det.nth F n)) (QuotientGroup.mk'_surjective _)
  have : IsCyclic (Det.PGL F n ⧸ Det.img F n) :=
    isCyclic_of_surjective q.symm q.symm.surjective
  rw [Nat.card_congr e, count_cyclic, ← index_eq_card, Det.finiteIndex F n (by omega)]

lemma notperfect (F : Type*) [Field F] (h : Nat.card F = 2 ∨ Nat.card F = 3) :
    commutator (Matrix.SpecialLinearGroup (Fin 2) F) ≠ ⊤ := by
  intro e
  have c := Arche.Lessons.Astra.LinearTransvections1.Perfect.certificate 1 F
  rcases h with h | h
  · have := (c.2.2.1 h).1
    change (commutator (Matrix.SpecialLinearGroup (Fin 2) F)).index = 2 at this
    rw [e, index_top] at this
    omega
  · have := c.2.2.2 h
    change (commutator (Matrix.SpecialLinearGroup (Fin 2) F)).index = 3 at this
    rw [e, index_top] at this
    omega

/-- `x.grp.linear.centres-and-projective-groups.16.solution` -/
theorem exercise16 :
    (∀ (F : Type*) [Field F] [Finite F] (n : ℕ), 2 ≤ n → ¬ (n = 2 ∧ Nat.card F = 2) →
      (∀ (A : Type*) [CommGroup A] (φ : Det.PGL F n →* A), ∀ x ∈ Det.img F n, φ x = 1) ∧
      (∀ (C : Type*) [CommGroup C] [IsCyclic C] [Finite C],
        Nat.card (Det.PGL F n →* C) = (n.gcd (Nat.card F - 1)).gcd (Nat.card C))) ∧
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 2 →
      Nonempty (PGL(2, F) ≃* GL (Fin 2) F) ∧ Nonempty (PGL(2, F) ≃* Equiv.Perm (Fin 3)) ∧
      (∃ φ : PGL(2, F) →* ℤˣ, Function.Surjective φ) ∧
      (∀ (C : Type) [CommGroup C], Nat.card C = 2 →
        2 ≤ Nat.card (PGL(2, F) →* C) ∧
        Nat.card (PGL(2, F) →* C) ≠ (Nat.gcd 2 (Nat.card F - 1)).gcd 2) ∧
      commutator (Matrix.SpecialLinearGroup (Fin 2) F) ≠ ⊤) ∧
    (∀ (F : Type*) [Field F], Nat.card F = 3 →
      commutator (Matrix.SpecialLinearGroup (Fin 2) F) ≠ ⊤) := by
  refine ⟨fun F _ _ n hn h => ⟨fun A _ φ x hx => trivial_on_img F n hn h φ hx,
    fun C _ _ _ => count_homs F n hn h C⟩, fun F _ _ h => ?_,
    fun F _ h => notperfect F (Or.inr h)⟩
  have := Fintype.ofFinite F
  classical
  obtain ⟨_, ⟨s3⟩, hmk, _, _⟩ := SmallFields.two (F := F) h
  let φ : PGL(2, F) →* ℤˣ := Equiv.Perm.sign.comp s3.toMonoidHom
  have hφ : Function.Surjective φ := by
    intro u
    obtain ⟨σ, hσ⟩ := Equiv.Perm.sign_surjective (Fin 3) u
    exact ⟨s3.symm σ, by simpa [φ] using hσ⟩
  refine ⟨⟨(MulEquiv.ofBijective _ hmk).symm⟩, ⟨s3⟩, ⟨φ, hφ⟩, fun C _ hC => ?_,
    notperfect F (Or.inl h)⟩
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have i : ℤˣ ≃* C := mulEquivOfPrimeCardEq (p := 2) (by simp) hC
  let ψ : PGL(2, F) →* C := i.toMonoidHom.comp φ
  have hψ : ψ ≠ 1 := by
    intro e
    obtain ⟨x, hx⟩ := hφ (-1)
    have : i (-1) = 1 := by
      have := DFunLike.congr_fun e x
      simp [ψ, hx] at this
    exact absurd (i.injective (this.trans (map_one i).symm)) (by decide)
  have : Finite (PGL(2, F) →* C) := Finite.of_injective _ DFunLike.coe_injective
  have two : 2 ≤ Nat.card (PGL(2, F) →* C) := by
    have : Nontrivial (PGL(2, F) →* C) := ⟨⟨ψ, 1, hψ⟩⟩
    exact Finite.one_lt_card
  refine ⟨two, ?_⟩
  have : (Nat.gcd 2 (Nat.card F - 1)).gcd 2 = 1 := by rw [h]; decide
  omega

/-! ### Exceptional isomorphisms 01 -/

/-- `x.grp.linear.exceptional-isomorphisms.01.solution` -/
theorem iso01 :
    (∀ a b c : GL (Fin 2) (ZMod 2), a.val = transvection 0 1 1 → b.val = transvection 1 0 1 →
      c = a * b →
      (a • (∞ : OnePoint (ZMod 2)) = ∞ ∧ a • ((0 : ZMod 2) : OnePoint (ZMod 2)) = (1 : ZMod 2) ∧
        a • ((1 : ZMod 2) : OnePoint (ZMod 2)) = (0 : ZMod 2)) ∧
      (b • (∞ : OnePoint (ZMod 2)) = (1 : ZMod 2) ∧
        b • ((0 : ZMod 2) : OnePoint (ZMod 2)) = (0 : ZMod 2) ∧
        b • ((1 : ZMod 2) : OnePoint (ZMod 2)) = ∞) ∧
      (c • (∞ : OnePoint (ZMod 2)) = (0 : ZMod 2) ∧
        c • ((0 : ZMod 2) : OnePoint (ZMod 2)) = (1 : ZMod 2) ∧
        c • ((1 : ZMod 2) : OnePoint (ZMod 2)) = ∞) ∧
      c.val = !![0, 1; 1, 1]) ∧
    (∃ t f : GL (Fin 2) (ZMod 3), t.val = !![-1, 1; 0, 1] ∧ f.val = !![0, 1; 1, 1] ∧
      (t • (∞ : OnePoint (ZMod 3)) = ∞ ∧ t • ((0 : ZMod 3) : OnePoint (ZMod 3)) = (1 : ZMod 3) ∧
        t • ((1 : ZMod 3) : OnePoint (ZMod 3)) = (0 : ZMod 3) ∧
        t • ((2 : ZMod 3) : OnePoint (ZMod 3)) = (2 : ZMod 3)) ∧
      (f • (∞ : OnePoint (ZMod 3)) = (0 : ZMod 3) ∧
        f • ((0 : ZMod 3) : OnePoint (ZMod 3)) = (1 : ZMod 3) ∧
        f • ((1 : ZMod 3) : OnePoint (ZMod 3)) = (2 : ZMod 3) ∧
        f • ((2 : ZMod 3) : OnePoint (ZMod 3)) = ∞) ∧
      (∀ g : PGL(2, ZMod 3), g • (∞ : OnePoint (ZMod 3)) = ∞ →
        g • ((0 : ZMod 3) : OnePoint (ZMod 3)) = (1 : ZMod 3) →
        g • ((1 : ZMod 3) : OnePoint (ZMod 3)) = (0 : ZMod 3) →
        g = Matrix.ProjGenLinGroup.mk t) ∧
      (∀ g : PGL(2, ZMod 3), g • (∞ : OnePoint (ZMod 3)) = (0 : ZMod 3) →
        g • ((0 : ZMod 3) : OnePoint (ZMod 3)) = (1 : ZMod 3) →
        g • ((1 : ZMod 3) : OnePoint (ZMod 3)) = (2 : ZMod 3) →
        g = Matrix.ProjGenLinGroup.mk f) ∧
      f.val.det = -1 ∧ (¬ IsSquare f.val.det) ∧
      Equiv.Perm.sign (SmallFields.moeb (ZMod 3) (Matrix.ProjGenLinGroup.mk f)) = -1) := by
  constructor
  · rintro a b c ha hb rfl
    have ea : a.val = !![1, 1; 0, 1] := by rw [ha]; decide
    have eb : b.val = !![1, 0; 1, 1] := by rw [hb]; decide
    have ec : (a * b).val = !![0, 1; 1, 1] := by
      rw [Units.val_mul, ea, eb]; decide
    refine ⟨?_, ?_, ?_, ec⟩ <;>
    · simp only [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, ea, eb, ec]
      decide +kernel
  · have ht : (-1 : ZMod 3) * 1 - 1 * 0 ≠ 0 := by decide
    have hf : (0 : ZMod 3) * 1 - 1 * 1 ≠ 0 := by decide
    have et : (mat (-1 : ZMod 3) 1 0 1 ht).val = !![-1, 1; 0, 1] := rfl
    have ef : (mat (0 : ZMod 3) 1 1 1 hf).val = !![0, 1; 1, 1] := rfl
    have vt : ∀ x : OnePoint (ZMod 3), x = ∞ ∨ x = ((0 : ZMod 3) : OnePoint (ZMod 3)) ∨
        x = ((1 : ZMod 3) : OnePoint (ZMod 3)) ∨ x = ((2 : ZMod 3) : OnePoint (ZMod 3)) := by
      intro x
      induction x using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe z =>
        have : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
        rcases this z with rfl | rfl | rfl <;> simp
    have t4 : (mat (-1 : ZMod 3) 1 0 1 ht) • (∞ : OnePoint (ZMod 3)) = ∞ ∧
        (mat (-1 : ZMod 3) 1 0 1 ht) • ((0 : ZMod 3) : OnePoint (ZMod 3)) = (1 : ZMod 3) ∧
        (mat (-1 : ZMod 3) 1 0 1 ht) • ((1 : ZMod 3) : OnePoint (ZMod 3)) = (0 : ZMod 3) ∧
        (mat (-1 : ZMod 3) 1 0 1 ht) • ((2 : ZMod 3) : OnePoint (ZMod 3)) = (2 : ZMod 3) := by
      simp only [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, et]
      decide +kernel
    have f4 : (mat (0 : ZMod 3) 1 1 1 hf) • (∞ : OnePoint (ZMod 3)) = (0 : ZMod 3) ∧
        (mat (0 : ZMod 3) 1 1 1 hf) • ((0 : ZMod 3) : OnePoint (ZMod 3)) = (1 : ZMod 3) ∧
        (mat (0 : ZMod 3) 1 1 1 hf) • ((1 : ZMod 3) : OnePoint (ZMod 3)) = (2 : ZMod 3) ∧
        (mat (0 : ZMod 3) 1 1 1 hf) • ((2 : ZMod 3) : OnePoint (ZMod 3)) = ∞ := by
      simp only [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, ef]
      decide +kernel
    refine ⟨mat _ _ _ _ ht, mat _ _ _ _ hf, et, ef, t4, f4, ?_, ?_, ?_, ?_, ?_⟩
    · intro g h1 h2 h3
      have k := Line.eq_one_of_fix (F := ZMod 3)
        (g := (Matrix.ProjGenLinGroup.mk (mat (-1 : ZMod 3) 1 0 1 ht))⁻¹ * g)
      refine (inv_mul_eq_one.1 (k ?_ ?_ ?_)).symm
      · rw [mul_smul, h1, inv_smul_eq_iff, Line.mk_smul, t4.1]
      · rw [mul_smul, h2, inv_smul_eq_iff, Line.mk_smul, t4.2.1]
      · rw [mul_smul, h3, inv_smul_eq_iff, Line.mk_smul, t4.2.2.1]
    · intro g h1 h2 h3
      have inj : Function.Injective (fun x : OnePoint (ZMod 3) =>
          (Matrix.ProjGenLinGroup.mk (mat (0 : ZMod 3) 1 1 1 hf) : PGL(2, ZMod 3))⁻¹ • x) :=
        MulAction.injective _
      have key : ∀ x y : OnePoint (ZMod 3), g • x = y → mat (0 : ZMod 3) 1 1 1 hf • x = y →
          ((Matrix.ProjGenLinGroup.mk (mat (0 : ZMod 3) 1 1 1 hf))⁻¹ * g : PGL(2, ZMod 3)) • x
            = x := by
        intro x y a b
        rw [mul_smul, a, inv_smul_eq_iff, Line.mk_smul, b]
      refine (inv_mul_eq_one.1 (Line.eq_one_of_fix (key _ _ h1 f4.1) (key _ _ h2 f4.2.1)
        (key _ _ h3 f4.2.2.1))).symm
    · rw [ef, det_fin_two_of]; decide
    · rw [ef, det_fin_two_of]; unfold IsSquare; decide
    · have e : SmallFields.moeb (ZMod 3) (Matrix.ProjGenLinGroup.mk (mat (0 : ZMod 3) 1 1 1 hf)) =
          Equiv.swap ∞ ((0 : ZMod 3) : OnePoint (ZMod 3)) *
          Equiv.swap ((0 : ZMod 3) : OnePoint (ZMod 3)) ((1 : ZMod 3) : OnePoint (ZMod 3)) *
          Equiv.swap ((1 : ZMod 3) : OnePoint (ZMod 3)) ((2 : ZMod 3) : OnePoint (ZMod 3)) := by
        refine Equiv.ext fun x => ?_
        rw [SmallFields.moeb_apply, Line.mk_smul]
        rcases vt x with rfl | rfl | rfl | rfl
        · rw [f4.1]; decide
        · rw [f4.2.1]; decide
        · rw [f4.2.2.1]; decide
        · rw [f4.2.2.2]; decide
      rw [e, map_mul, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
        Equiv.Perm.sign_swap (by decide)]
      decide

/-! ### Exceptional isomorphisms 02 -/

abbrev M3 := Matrix (Fin 3) (Fin 3) (ZMod 2)
abbrev G3 := GL (Fin 3) (ZMod 2)

lemma card_units_sub {M : Type*} [Monoid M] (p : Mˣ → Prop) (q : M → Prop)
    (h : ∀ u : Mˣ, p u ↔ q u) (hu : ∀ x, q x → IsUnit x) :
    Nat.card {u : Mˣ // p u} = Nat.card {x : M // q x} := by
  refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨(u.1 : M), (h _).1 u.2⟩) ⟨?_, ?_⟩)
  · intro a b e
    exact Subtype.ext (Units.ext (Subtype.mk.inj e))
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := hu x hx
    exact ⟨⟨u, (h _).2 hx⟩, rfl⟩

lemma order_prime (p : ℕ) [Fact p.Prime] :
    Nat.card {g : G3 // orderOf g = p} = Nat.card {x : M3 // x ^ p = 1 ∧ x ≠ 1} := by
  have hp : p.Prime := Fact.out
  refine card_units_sub _ (fun x : M3 => x ^ p = 1 ∧ x ≠ 1) (fun u => ?_)
    (fun x h => IsUnit.of_pow_eq_one h.1 hp.ne_zero)
  rw [orderOf_eq_prime_iff]
  simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, ne_eq]

lemma order_four_iff {G : Type*} [Monoid G] (g : G) : orderOf g = 4 ↔ g ^ 4 = 1 ∧ g ^ 2 ≠ 1 := by
  constructor
  · intro h
    exact ⟨h ▸ pow_orderOf_eq_one g, pow_ne_one_of_lt_orderOf two_ne_zero (by omega)⟩
  · rintro ⟨h4, h2⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)

lemma n2 : Nat.card {x : M3 // x ^ 2 = 1 ∧ x ≠ 1} = 21 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma n3 : Nat.card {x : M3 // x ^ 3 = 1 ∧ x ≠ 1} = 56 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma n4 : Nat.card {x : M3 // x ^ 4 = 1 ∧ x ^ 2 ≠ 1} = 42 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
lemma n7 : Nat.card {x : M3 // x ^ 7 = 1 ∧ x ≠ 1} = 48 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma card_G3 : Nat.card G3 = 168 := by
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_three]

lemma count_prime_order {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hp : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card {g : G // orderOf g = p} = Nat.card (Sylow p G) * (p - 1) := by
  have pp : p.Prime := Fact.out
  have := Fintype.ofFinite (Sylow p G)
  have mem : ∀ (P : Sylow p G) (x : (P : Subgroup G)), x ≠ 1 → orderOf (x : G) = p := by
    intro P x hx
    have h := orderOf_dvd_natCard x
    rw [hp P] at h
    rw [orderOf_coe]
    rcases (Nat.dvd_prime pp).1 h with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hx
    · exact h
  have gen : ∀ (P : Sylow p G) (x : G), x ∈ (P : Subgroup G) → orderOf x = p →
      (P : Subgroup G) = zpowers x := by
    intro P x hx ho
    exact (eq_of_le_of_card_ge (zpowers_le.2 hx)
      (by rw [hp P, Nat.card_zpowers, ho])).symm
  have e : (Σ P : Sylow p G, {x : (P : Subgroup G) // x ≠ 1}) ≃ {g : G // orderOf g = p} := by
    refine Equiv.ofBijective (fun s => ⟨(s.2.1 : G), mem s.1 s.2.1 s.2.2⟩) ⟨?_, ?_⟩
    · rintro ⟨P, x, hx⟩ ⟨Q, y, hy⟩ h
      have h' : (x : G) = (y : G) := Subtype.mk.inj h
      have : P = Q := Sylow.ext (by
        rw [gen P x x.2 (mem P x hx), gen Q y y.2 (mem Q y hy), h'])
      subst this
      have : x = y := Subtype.ext h'
      subst this
      rfl
    · rintro ⟨g, hg⟩
      have : IsPGroup p (zpowers g) := IsPGroup.of_card (n := 1) (by
        rw [Nat.card_zpowers, hg, pow_one])
      obtain ⟨P, hP⟩ := this.exists_le_sylow
      refine ⟨⟨P, ⟨g, hP (mem_zpowers g)⟩, fun h => ?_⟩, rfl⟩
      have : g = 1 := congrArg Subtype.val h
      rw [this, orderOf_one] at hg
      exact pp.one_lt.ne hg
  have one : ∀ P : Sylow p G, Nat.card {x : (P : Subgroup G) // x ≠ 1} = p - 1 := by
    intro P
    have := Fintype.ofFinite (P : Subgroup G)
    classical
    have h : Fintype.card (P : Subgroup G) = p := by
      rw [← Nat.card_eq_fintype_card]; exact hp P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, h]
  rw [← Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun P _ => one P),
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

def Uni (M : M3) : Prop :=
  M 0 0 = 1 ∧ M 1 1 = 1 ∧ M 2 2 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0

instance : DecidablePred Uni := fun M => by unfold Uni; infer_instance

lemma uni_facts : (∀ a b : M3, Uni a → Uni b → Uni (a * b)) ∧ (∀ a : M3, Uni a → a ^ 4 = 1) := by
  constructor
  · rintro a b ⟨a00, a11, a22, a10, a20, a21⟩ ⟨b00, b11, b22, b10, b20, b21⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]
  · unfold Uni
    decide +kernel

def U : Subgroup G3 where
  carrier := {g | Uni g.val}
  one_mem' := by change Uni 1; decide
  mul_mem' := fun a b => uni_facts.1 _ _ a b
  inv_mem' := fun {g} hg => by
    have h4 : g ^ 4 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val]; exact uni_facts.2 _ hg)
    have : g⁻¹ = g * g * g := inv_eq_of_mul_eq_one_right (by rw [← h4]; simp [pow_succ, mul_assoc])
    rw [this]
    exact uni_facts.1 _ _ (uni_facts.1 _ _ hg hg) hg

lemma card_U : Nat.card U = 8 := by
  have h : Nat.card U = Nat.card {x : M3 // Uni x} :=
    card_units_sub (fun g => g ∈ U) Uni (fun _ => Iff.rfl)
      (fun x h => IsUnit.of_pow_eq_one (uni_facts.2 x h) (by norm_num))
  rw [h, Nat.card_eq_fintype_card]
  decide +kernel

lemma four_U : Nat.card {g : U // orderOf g = 4} = 2 := by
  have e : {g : U // orderOf g = 4} ≃ {g : G3 // Uni g.val ∧ orderOf g = 4} :=
    (Equiv.subtypeEquivRight (fun g : U => by rw [orderOf_coe])).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun g : G3 => g ∈ U) (fun g => orderOf g = 4))
  have h : Nat.card {g : G3 // Uni g.val ∧ orderOf g = 4} =
      Nat.card {x : M3 // Uni x ∧ x ^ 4 = 1 ∧ x ^ 2 ≠ 1} := by
    refine card_units_sub _ (fun x : M3 => Uni x ∧ x ^ 4 = 1 ∧ x ^ 2 ≠ 1) (fun u => ?_)
      (fun x h => IsUnit.of_pow_eq_one h.2.1 (by norm_num))
    rw [order_four_iff]
    simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, ne_eq]
  rw [Nat.card_congr e, h, Nat.card_eq_fintype_card]
  decide +kernel

/-- `x.grp.linear.exceptional-isomorphisms.02.solution` -/
theorem iso02 :
    (Nat.card {g : G3 // orderOf g = 2} = 21 ∧ Nat.card {g : G3 // orderOf g = 3} = 56 ∧
      Nat.card {g : G3 // orderOf g = 4} = 42 ∧ Nat.card {g : G3 // orderOf g = 7} = 48) ∧
    Nat.card (Sylow 7 G3) = 8 ∧ Nat.card (Sylow 3 G3) = 28 ∧ Nat.card (Sylow 2 G3) = 21 ∧
    (∀ g : G3, orderOf g = 4 → ∃! P : Sylow 2 G3, g ∈ (P : Subgroup G3)) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have c2 : Nat.card {g : G3 // orderOf g = 2} = 21 := (order_prime 2).trans n2
  have c3 : Nat.card {g : G3 // orderOf g = 3} = 56 := (order_prime 3).trans n3
  have c7 : Nat.card {g : G3 // orderOf g = 7} = 48 := (order_prime 7).trans n7
  have c4 : Nat.card {g : G3 // orderOf g = 4} = 42 := by
    refine (card_units_sub _ (fun x : M3 => x ^ 4 = 1 ∧ x ^ 2 ≠ 1) (fun u => ?_)
      (fun x h => IsUnit.of_pow_eq_one h.1 (by norm_num))).trans n4
    rw [order_four_iff]
    simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, ne_eq]
  have syl : ∀ (p k m : ℕ) [Fact p.Prime], 168 = p ^ k * m → ¬ p ∣ m →
      ∀ P : Sylow p G3, Nat.card P = p ^ k := by
    intro p k m hp h hm P
    have pp : p.Prime := Fact.out
    have m0 : m ≠ 0 := by rintro rfl; omega
    rw [P.card_eq_multiplicity, card_G3, h,
      Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) m0, add_apply,
      pp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  have s7 := count_prime_order (G := G3) 7 (fun P => by
    simpa using syl 7 1 24 (by norm_num) (by norm_num) P)
  have s3 := count_prime_order (G := G3) 3 (fun P => by
    simpa using syl 3 1 56 (by norm_num) (by norm_num) P)
  rw [c7] at s7
  rw [c3] at s3
  have s2 : ∀ P : Sylow 2 G3, Nat.card P = 8 := fun P =>
    syl 2 3 21 (by norm_num) (by norm_num) P
  have dvd : Nat.card (Sylow 2 G3) ∣ 21 := by
    obtain ⟨P⟩ : Nonempty (Sylow 2 G3) := inferInstance
    have h := P.card_dvd_index
    have i := (P : Subgroup G3).card_mul_index
    rw [s2 P, card_G3] at i
    have : (P : Subgroup G3).index = 21 := by omega
    rwa [this] at h
  -- every Sylow 2-subgroup has two elements of order four
  have pU : IsPGroup 2 U := IsPGroup.of_card (n := 3) card_U
  obtain ⟨Q, hQ⟩ := pU.exists_le_sylow
  have QU : U = (Q : Subgroup G3) := eq_of_le_of_card_ge hQ (by rw [s2 Q, card_U])
  have two : ∀ P : Sylow 2 G3, Nat.card {x : (P : Subgroup G3) // orderOf x = 4} = 2 := by
    intro P
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G3 Q P
    have e : U ≃* (P : Subgroup G3) :=
      ((MulEquiv.subgroupCongr QU).trans ((Q : Subgroup G3).equivMapOfInjective
        (MulAut.conj g).toMonoidHom (MulAut.conj g).injective)).trans
        (MulEquiv.subgroupCongr (by rw [← hg]; rfl))
    refine Eq.trans ?_ four_U
    exact (Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => by
      change orderOf x = 4 ↔ orderOf (e x) = 4
      rw [e.orderOf_eq]))).symm
  have := Fintype.ofFinite (Sylow 2 G3)
  have total : Nat.card (Σ P : Sylow 2 G3, {x : (P : Subgroup G3) // orderOf x = 4}) =
      Nat.card (Sylow 2 G3) * 2 := by
    rw [Nat.card_sigma, Finset.sum_congr rfl (fun P _ => two P), Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  let f : (Σ P : Sylow 2 G3, {x : (P : Subgroup G3) // orderOf x = 4}) →
      {g : G3 // orderOf g = 4} := fun s => ⟨(s.2.1 : G3), by rw [orderOf_coe]; exact s.2.2⟩
  have surj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    have : IsPGroup 2 (zpowers g) := IsPGroup.of_card (n := 2) (by
      rw [Nat.card_zpowers, hg]; rfl)
    obtain ⟨P, hP⟩ := this.exists_le_sylow
    exact ⟨⟨P, ⟨g, hP (mem_zpowers g)⟩, by rw [orderOf_mk, hg]⟩, rfl⟩
  have le := Nat.card_le_card_of_surjective f surj
  rw [c4, total] at le
  have n21 : Nat.card (Sylow 2 G3) = 21 := by
    have := Nat.le_of_dvd (by norm_num) dvd
    omega
  refine ⟨⟨c2, c3, c4, c7⟩, by omega, by omega, n21, fun g hg => ?_⟩
  have bij : Function.Bijective f :=
    (Nat.bijective_iff_surjective_and_card f).2 ⟨surj, by rw [total, n21, c4]⟩
  have : IsPGroup 2 (zpowers g) := IsPGroup.of_card (n := 2) (by
    rw [Nat.card_zpowers, hg]; rfl)
  obtain ⟨P, hP⟩ := this.exists_le_sylow
  refine ⟨P, hP (mem_zpowers g), fun R hR => ?_⟩
  have := bij.1 (a₁ := ⟨R, ⟨g, hR⟩, by rw [orderOf_mk, hg]⟩)
    (a₂ := ⟨P, ⟨g, hP (mem_zpowers g)⟩, by rw [orderOf_mk, hg]⟩) rfl
  exact congrArg Sigma.fst this

/-! ### Exceptional isomorphisms 03 -/

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- `x.grp.linear.exceptional-isomorphisms.03.solution` -/
theorem iso03 :
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 4 →
      Nonempty (Matrix.SpecialLinearGroup (Fin 2) F ≃* alternatingGroup (Fin 5))) ∧
    (∀ (F : Type*) [Field F] [Finite F], Nat.card F = 8 →
      ∃ f : PSL(2, F) →* alternatingGroup (Fin 9), Function.Injective f) ∧
    (∃ a b : SL(2, ZMod 11), a.val = !![0, -1; 1, 0] ∧ b.val = !![0, 2; 5, 1] ∧
      let x : PSL(2, ZMod 11) := QuotientGroup.mk a
      let y : PSL(2, ZMod 11) := QuotientGroup.mk b
      x ^ 2 = 1 ∧ y ^ 3 = 1 ∧ (x * y) ^ 5 = 1 ∧ x ≠ 1 ∧ y ≠ 1 ∧ x * y ≠ 1 ∧
      Nat.card (Subgroup.closure ({x, y} : Set PSL(2, ZMod 11))) = 60 ∧
      (Subgroup.closure ({x, y} : Set PSL(2, ZMod 11))).index = 11) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ h
    have := Fintype.ofFinite F
    classical
    obtain ⟨_, _, ⟨e⟩, _, hb⟩ := SmallFields.four (F := F) h
    exact ⟨(MulEquiv.ofBijective _ hb).trans e⟩
  · intro F _ _ h
    have := Fintype.ofFinite F
    classical
    obtain ⟨e⟩ := SmallFields.line_equiv (F := F) (n := 9) (by rw [h])
    let ψ : PSL(2, F) →* Equiv.Perm (Fin 9) := e.permCongrHom.toMonoidHom.comp
      ((SmallFields.moeb F).comp ProjectiveSpecialLinearGroup.toPGL)
    have hψ : Function.Injective ψ :=
      e.permCongrHom.injective.comp
        (SmallFields.moeb_injective.comp ProjectiveSpecialLinearGroup.toPGL_injective)
    have simple : IsSimpleGroup PSL(2, F) :=
      Shared.simple (by norm_num) (fun _ => ⟨by omega, by omega⟩)
    have big : Function.Injective (fun t : F => Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.proj F
        (Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.trans t)) := by
      intro s t hst
      have m := QuotientGroup.eq.1 hst
      obtain ⟨r, _, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 m
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) hr
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv] at h01
      simp [Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.trans, Matrix.adjugate_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] at h01
      linear_combination h01
    have even : (Equiv.Perm.sign.comp ψ).ker = ⊤ := by
      refine (simple.eq_bot_or_eq_top_of_normal _).resolve_left fun bot => ?_
      have inj := (MonoidHom.ker_eq_bot_iff _).1 bot
      have := Nat.card_le_card_of_injective _ (inj.comp big)
      rw [h] at this
      simp at this
    refine ⟨ψ.codRestrict _ (fun x => ?_), fun a b hab => hψ (congrArg Subtype.val hab)⟩
    have : x ∈ (Equiv.Perm.sign.comp ψ).ker := even ▸ mem_top x
    exact Equiv.Perm.mem_alternatingGroup.2 this
  · let A : SL(2, ZMod 11) := ⟨!![0,-1;1,0], by rw [det_fin_two_of]; decide⟩
    let B : SL(2, ZMod 11) := ⟨!![0,2;5,1], by rw [det_fin_two_of]; decide⟩
    let π := Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.proj (ZMod 11)
    have central : ∀ X : SL(2, ZMod 11), X = 1 ∨ X = -1 → π X = 1 := by
      intro X hX
      apply (QuotientGroup.eq_one_iff _).mpr
      apply mem_center_iff.2
      intro Y
      rcases hX with rfl | rfl <;> simp
    have noncentral : ∀ X Y : SL(2, ZMod 11), Y * X ≠ X * Y → π X ≠ 1 := by
      intro X Y h e
      exact h (mem_center_iff.1 ((QuotientGroup.eq_one_iff X).1 e) Y)
    have a2 : (π A) ^ 2 = 1 := by
      rw [← map_pow]; exact central _ (Or.inr (by decide))
    have b3 : (π B) ^ 3 = 1 := by
      rw [← map_pow]; exact central _ (Or.inr (by decide))
    have ab5 : (π A * π B) ^ 5 = 1 := by
      rw [← map_mul, ← map_pow]
      exact central _ (by decide)
    have a1 : π A ≠ 1 := noncentral A B (by decide)
    have b1 : π B ≠ 1 := noncentral B A (by decide)
    have ab1 : π A * π B ≠ 1 := by
      rw [← map_mul]; exact noncentral _ A (by decide)
    obtain ⟨H, rfl, _, hH⟩ :=
      Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Icosa.icosahedral _ _ a2 b3 ab5 a1
    refine ⟨A, B, rfl, rfl, a2, b3, ab5, a1, b1, ab1, hH, ?_⟩
    have p := card_PGL (ZMod 11) 2 (by norm_num)
    have q : Nat.card (Det.PGL (ZMod 11) 2) = 12 * 11 * 10 := by
      have := Line.card_pgl (F := ZMod 11)
      rw [Nat.card_zmod] at this
      exact this
    have g : Nat.gcd 2 (Nat.card (ZMod 11) - 1) = 2 := by rw [Nat.card_zmod]; decide
    rw [g, q] at p
    change 1320 = 2 * Nat.card PSL(2, ZMod 11) at p
    have i := (Subgroup.closure ({π A, π B} : Set PSL(2, ZMod 11))).card_mul_index
    rw [hH] at i
    change (Subgroup.closure ({π A, π B} : Set PSL(2, ZMod 11))).index = 11
    omega

/-! ### Exceptional isomorphisms 04 -/

/-- `x.grp.linear.exceptional-isomorphisms.04.solution` -/
theorem iso04 (K : Subgroup (Equiv.Perm (Fin 5))) (hK : K.index = 2) :
    K.Normal ∧ (∀ g : Equiv.Perm (Fin 5), g ^ 2 ∈ K) ∧
    ∀ c : Equiv.Perm (Fin 5), c.IsThreeCycle → c = (c ^ 2) ^ 2 ∧ c ∈ K := by
  refine ⟨normal_of_index_eq_two hK, sq_mem_of_index_two hK, fun c hc => ?_⟩
  have h : c = (c ^ 2) ^ 2 := by
    have h3 : c ^ 3 = 1 := hc.orderOf ▸ pow_orderOf_eq_one c
    rw [← pow_mul, pow_succ, h3, one_mul]
  exact ⟨h, h ▸ sq_mem_of_index_two hK _⟩

end Arche.Lessons.Sol.L4.B19
