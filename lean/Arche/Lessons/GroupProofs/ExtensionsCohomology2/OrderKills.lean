import Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-! The order of a finite group kills its cohomology: sum the cocycle over one variable. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.OrderKills

open Arche.Lessons.LowDegree.BaerSum Shared

noncomputable section

section General
variable {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A] [Fintype Q]

/-- Item 1: sum `d(xy) = d(x) + x • d(y)` over `y`. -/
theorem kill_derivation (d : Z1 Q A) :
    Fintype.card Q • d = principal Q A (∑ y, d.1 y) := by
  refine Subtype.ext (funext fun x => ?_)
  change Fintype.card Q • d.1 x = ∑ y, d.1 y - x • ∑ y, d.1 y
  have left : ∑ y, d.1 (x * y) = ∑ y, d.1 y := Equiv.sum_comp (Equiv.mulLeft x) d.1
  have h : ∑ y, d.1 (x * y) = Fintype.card Q • d.1 x + x • ∑ y, d.1 y := by
    rw [Finset.sum_congr rfl fun y _ => d.2 x y, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Finset.smul_sum]
  rw [left] at h
  exact eq_sub_of_add_eq h.symm

/-- Item 2: sum the cocycle identity over `z`. -/
theorem kill_cocycle (f : Z2 Q A) (x y : Q) :
    Fintype.card Q • f.1 x y =
      ∑ z, f.1 x z + x • ∑ z, f.1 y z - ∑ z, f.1 (x * y) z := by
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset Q) = _) fun z _ => f.2.2 x y z
  have shift : ∑ z, f.1 x (y * z) = ∑ z, f.1 x z := Equiv.sum_comp (Equiv.mulLeft y) (f.1 x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, shift, ← Finset.smul_sum, Finset.sum_const,
    Finset.card_univ] at h
  rw [add_comm (∑ z, f.1 x z), h, add_sub_cancel_right]

/-- Item 3 for `H¹`: divide `∑ d(y)` by `n`, then cancel `n`. -/
theorem divide_derivation (inj : Function.Injective fun a : A => Fintype.card Q • a)
    (d : Z1 Q A) (a : A) (ha : Fintype.card Q • a = ∑ y, d.1 y) : d = principal Q A a := by
  have h : Fintype.card Q • d = Fintype.card Q • principal Q A a := by
    rw [kill_derivation, ← ha, map_nsmul]
  exact Subtype.ext (funext fun x => inj (congrFun (congrArg Subtype.val h) x))

/-- Item 3 for `H²`. -/
theorem divide_cocycle (inj : Function.Injective fun a : A => Fintype.card Q • a)
    (f : Z2 Q A) (c : Q → A) (hc : ∀ x, Fintype.card Q • c x = ∑ z, f.1 x z) :
    c 1 = 0 ∧ ∀ x y, f.1 x y = c x + x • c y - c (x * y) := by
  constructor
  · apply inj
    dsimp only
    rw [hc, smul_zero]
    exact Finset.sum_eq_zero fun z _ => (f.2.1 z).1
  · intro x y
    apply inj
    dsimp only
    rw [kill_cocycle, ← hc, ← hc, ← hc, smul_sub, smul_add, smul_comm x]

omit [Group Q] [DistribMulAction Q A] in
/-- Item 4, with Bézout coefficients: the inverse of `a ↦ na` is `a ↦ va`. -/
theorem bijective_of_coprime [Finite A] (h : (Nat.card A).Coprime (Fintype.card Q)) :
    Function.Bijective fun a : A => Fintype.card Q • a := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
  have key (a : A) : v • (Fintype.card Q • a) = a := by
    have hm : (Nat.card A : ℤ) • a = 0 := by rw [natCast_zsmul]; exact card_nsmul_eq_zero'
    calc v • (Fintype.card Q • a) = (u * Nat.card A + v * Fintype.card Q : ℤ) • a := by
          rw [add_smul, mul_smul, mul_smul, hm, smul_zero, zero_add, natCast_zsmul]
      _ = a := by rw [huv, one_smul]
  refine ⟨fun a b hab => ?_, fun a => ⟨v • a, ?_⟩⟩
  · rw [← key a, ← key b]
    exact congrArg (v • ·) hab
  · dsimp only
    rw [smul_comm]
    exact key a

end General

section Remarks

/-- The group of order two. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- `ℚ/ℤ`. -/
abbrev QmodZ := ℚ ⧸ (Int.castAddHom ℚ).range

variable (A : Type*) [AddCommGroup A]

/-- The trivial action. -/
abbrev trivialAction : DistribMulAction C2 A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- The action by sign. -/
abbrev signAction : DistribMulAction C2 A where
  smul x a := if x = 1 then a else -a
  one_smul _ := ite_eq_left rfl
  mul_smul x y a := by
    have h : ∀ x y : C2, x * y = 1 ↔ (x = 1 ↔ y = 1) := by decide
    change (if x * y = 1 then a else -a) =
      if x = 1 then (if y = 1 then a else -a) else -(if y = 1 then a else -a)
    by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [h, hx, hy]
  smul_zero x := by change (if x = 1 then (0 : A) else -0) = 0; simp
  smul_add x a b := by
    change (if x = 1 then a + b else -(a + b)) =
      (if x = 1 then a else -a) + if x = 1 then b else -b
    split_ifs
    · rfl
    · exact neg_add a b

variable {A}

/-- The non-trivial element. -/
abbrev flip : C2 := Multiplicative.ofAdd 1

/-- The function with value `a` at `t` and `0` at `e`. -/
def one (a : A) (x : C2) : A := if x = 1 then 0 else a

/-- The function with value `a` at `(t, t)` and `0` elsewhere. -/
def two (a : A) (x y : C2) : A := if x = 1 ∨ y = 1 then 0 else a

theorem c2_cases (x : C2) : x = 1 ∨ x = flip := (by decide : ∀ x : C2, x = 1 ∨ x = flip) x

theorem h1_ne_zero [DistribMulAction C2 A] (a : A) (h : a + flip • a = 0)
    (hb : ∀ b : A, b - flip • b ≠ a) : ∃ h : H1 C2 A, h ≠ 0 := by
  have ff : flip * flip = 1 := by decide
  have f1 : flip ≠ 1 := by decide
  let d : Z1 C2 A := ⟨one a, fun x y => by
    rcases c2_cases x with rfl | rfl <;> rcases c2_cases y with rfl | rfl <;>
      simp [one, ff, f1, h]⟩
  refine ⟨(d : H1 C2 A), fun h0 => ?_⟩
  obtain ⟨b, e⟩ := (QuotientAddGroup.eq_zero_iff d).1 h0
  have h1 : b - flip • b = one a flip := congrFun (congrArg Subtype.val e) flip
  exact hb b (h1.trans (ite_eq_right f1))

theorem h2_ne_zero [DistribMulAction C2 A] (a : A) (h : flip • a = a)
    (hb : ∀ b : A, b + flip • b ≠ a) : ∃ h : H2 C2 A, h ≠ 0 := by
  have ff : flip * flip = 1 := by decide
  have f1 : flip ≠ 1 := by decide
  let f : Z2 C2 A := ⟨two a, fun x => by simp [two], fun x y z => by
    rcases c2_cases x with rfl | rfl <;> rcases c2_cases y with rfl | rfl <;>
      rcases c2_cases z with rfl | rfl <;> simp [two, ff, f1, h]⟩
  refine ⟨(f : H2 C2 A), fun h0 => ?_⟩
  obtain ⟨c, c1, hc⟩ := (QuotientAddGroup.eq_zero_iff f).1 h0
  have e : two a flip flip = _ := hc flip flip
  rw [ff, c1, sub_zero] at e
  exact hb (c flip) (e.symm.trans (by simp [two, f1]))

theorem half : ∃ a : QmodZ, a ≠ 0 ∧ a + a = 0 := by
  refine ⟨((1 / 2 : ℚ) : QmodZ), fun h => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    have hk' : (k : ℚ) = 1 / 2 := hk
    have : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [hk']; norm_num
    have := Int.cast_injective this
    omega
  · rw [← QuotientAddGroup.mk_add]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1, by norm_num⟩

theorem onto_QmodZ : Function.Surjective fun a : QmodZ => Fintype.card C2 • a := by
  intro x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨((q / 2 : ℚ) : QmodZ), ?_⟩
  change 2 • ((q / 2 : ℚ) : QmodZ) = _
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [two_nsmul, add_halves]

theorem inj_int : Function.Injective fun a : ℤ => Fintype.card C2 • a := by
  intro a b h
  have : 2 • a = 2 • b := h
  rw [two_nsmul, two_nsmul] at this
  omega

/-- The four examples after the theorem: both halves of item 3 fail when multiplication by `n` is
only onto, and when it is only one to one. -/
theorem both_needed :
    (Function.Surjective (fun a : QmodZ => Fintype.card C2 • a) ∧
      Function.Injective fun a : ℤ => Fintype.card C2 • a) ∧
    (letI := trivialAction QmodZ; ∃ h : H1 C2 QmodZ, h ≠ 0) ∧
    (letI := signAction QmodZ; ∃ h : H2 C2 QmodZ, h ≠ 0) ∧
    (letI := signAction ℤ; ∃ h : H1 C2 ℤ, h ≠ 0) ∧
    (letI := trivialAction ℤ; ∃ h : H2 C2 ℤ, h ≠ 0) := by
  obtain ⟨a, a0, aa⟩ := half
  refine ⟨⟨onto_QmodZ, inj_int⟩, ?_, ?_, ?_, ?_⟩
  · let _ := trivialAction QmodZ
    refine h1_ne_zero a aa fun b h => a0 (h.symm.trans (sub_self b))
  · let _ := signAction QmodZ
    exact h2_ne_zero a (neg_eq_of_add_eq_zero_left aa) fun b h =>
      a0 (h.symm.trans (add_neg_cancel b))
  · let _ := signAction ℤ
    refine h1_ne_zero (1 : ℤ) (add_neg_cancel 1) fun b h => ?_
    have : b - -b = 1 := h
    omega
  · let _ := trivialAction ℤ
    refine h2_ne_zero (1 : ℤ) rfl fun b h => ?_
    have : b + b = 1 := h
    omega

end Remarks

/-- grp.extensions.order-kills-cohomology.proof-sum-the-cocycle-over-one-variable. Here
`principal Q A a` is `d_a`, and `n = |Q|`. The first four clauses are the four items; the last one
is the remark that item 3 needs multiplication by `n` to be onto and one to one. -/
theorem order_kills_cohomology {Q A : Type*} [Group Q] [AddCommGroup A] [DistribMulAction Q A]
    [Fintype Q] :
    ((∀ d : Z1 Q A, Fintype.card Q • d = principal Q A (∑ y, d.1 y)) ∧
      ∀ h : H1 Q A, Fintype.card Q • h = 0) ∧
    ((∀ f : Z2 Q A, ∑ z, f.1 1 z = 0 ∧ ∀ x y, Fintype.card Q • f.1 x y =
        ∑ z, f.1 x z + x • ∑ z, f.1 y z - ∑ z, f.1 (x * y) z) ∧
      ∀ h : H2 Q A, Fintype.card Q • h = 0) ∧
    ((Function.Bijective fun a : A => Fintype.card Q • a) →
      (∀ h : H1 Q A, h = 0) ∧ (∀ h : H2 Q A, h = 0) ∧
      (∀ (d : Z1 Q A) (a : A), Fintype.card Q • a = ∑ y, d.1 y → d = principal Q A a) ∧
      ∀ (f : Z2 Q A) (c : Q → A), (∀ x, Fintype.card Q • c x = ∑ z, f.1 x z) →
        c 1 = 0 ∧ ∀ x y, f.1 x y = c x + x • c y - c (x * y)) ∧
    (Finite A → (Nat.card A).Coprime (Fintype.card Q) →
      Function.Bijective fun a : A => Fintype.card Q • a) ∧
    ((Function.Surjective (fun a : QmodZ => Fintype.card C2 • a) ∧
        Function.Injective fun a : ℤ => Fintype.card C2 • a) ∧
      (letI := trivialAction QmodZ; ∃ h : H1 C2 QmodZ, h ≠ 0) ∧
      (letI := signAction QmodZ; ∃ h : H2 C2 QmodZ, h ≠ 0) ∧
      (letI := signAction ℤ; ∃ h : H1 C2 ℤ, h ≠ 0) ∧
      (letI := trivialAction ℤ; ∃ h : H2 C2 ℤ, h ≠ 0)) := by
  have norm0 (f : Z2 Q A) : ∑ z, f.1 1 z = 0 := Finset.sum_eq_zero fun z _ => (f.2.1 z).1
  refine ⟨⟨kill_derivation, fun h => ?_⟩, ⟨fun f => ⟨norm0 f, kill_cocycle f⟩, fun h => ?_⟩,
    fun bij => ⟨fun h => ?_, fun h => ?_, divide_derivation bij.1, divide_cocycle bij.1⟩,
    fun _ h => bijective_of_coprime h, both_needed⟩
  · obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective h
    rw [← QuotientAddGroup.mk_nsmul, kill_derivation]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective h
    rw [← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨fun x => ∑ z, f.1 x z, norm0 f, kill_cocycle f⟩
  · obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective h
    obtain ⟨a, ha⟩ := bij.2 (∑ y, d.1 y)
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨a, (divide_derivation bij.1 d a ha).symm⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective h
    choose c hc using fun x => bij.2 (∑ z, f.1 x z)
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨c, divide_cocycle bij.1 f c hc⟩

end

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.OrderKills
