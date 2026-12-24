import Mathlib
noncomputable section
namespace Arche.Lessons.Cohomology.FalseZero

abbrev C := ZMod 2
def Z : AddSubgroup (C → C → ℤ) where
  carrier := {f | ∀ x y z, f x y + f (x+y) z = f y z + f x (y+z)}
  zero_mem' := by simp
  add_mem' := by
    intro f g h k x y z
    simp only [Pi.add_apply]
    linarith [h x y z, k x y z]
  neg_mem' := by
    intro f h x y z
    simp only [Pi.neg_apply]
    linarith [h x y z]

def d : (C → ℤ) →+ Z where
  toFun b := ⟨fun x y => b x + b y - b (x+y), by
    intro x y z
    simp only [add_assoc x y z]
    abel⟩
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; abel

abbrev H₂ := Z ⧸ d.range
def fixed : AddSubgroup ℤ where
  carrier := {a : ℤ | ∀ _ : C, a = a}
  zero_mem' := fun _ => rfl
  add_mem' := fun _ _ _ => rfl
  neg_mem' := fun _ _ => rfl
abbrev H₀ := ↥fixed

def norm : ℤ →+ ℤ := nsmulAddMonoidHom 2

lemma norm_sum (a : ℤ) : (∑ _ : C, a) = norm a := by
  simp [C, norm]

def period : Z →+ ℤ := AddMonoidHom.mk' (fun f => f.val 1 1 + f.val 0 0)
  (by intro f g; simp; abel)

lemma two : (1:C) + 1 = 0 := by decide

lemma casesC : ∀ x : C, x = 0 ∨ x = 1 := by decide
lemma ker (f : Z) : period f ∈ norm.range ↔ f ∈ d.range := by
  constructor
  · rintro ⟨n,hn⟩
    change (2:ℕ) • n = f.val 1 1 + f.val 0 0 at hn
    rw [two_nsmul] at hn
    have a := f.property 0 0 1
    have b := f.property 1 0 0
    simp only [zero_add, add_zero] at a b
    refine ⟨fun x => if x = 0 then f.val 0 0 else n, ?_⟩
    ext x y
    rcases casesC x with rfl|rfl <;> rcases casesC y with rfl|rfl <;> simp [d,two] <;> omega
  · rintro ⟨b,rfl⟩
    refine ⟨b 1, ?_⟩
    change (2:ℕ) • b 1 = b 1 + b 1 - b (1+1) + (b 0 + b 0 - b (0+0))
    rw [two, zero_add, two_nsmul]
    abel

lemma onto : Function.Surjective period := by
  intro n
  refine ⟨⟨fun x y => if x = 1 ∧ y = 1 then n else 0, ?_⟩, ?_⟩
  · intro x y z
    rcases casesC x with rfl|rfl <;> rcases casesC y with rfl|rfl <;>
      rcases casesC z with rfl|rfl <;> simp [two]
  · simp [period]

def cyclic : H₂ ≃+ (ℤ ⧸ norm.range) := by
  let L : H₂ →+ (ℤ ⧸ norm.range) := QuotientAddGroup.lift d.range
    ((QuotientAddGroup.mk' norm.range).comp period)
    (fun f h => (QuotientAddGroup.eq_zero_iff _).mpr ((ker f).mpr h))
  apply AddEquiv.ofBijective L
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact fun h => (QuotientAddGroup.eq_zero_iff _).mpr
      ((ker f).mp ((QuotientAddGroup.eq_zero_iff _).mp h))
  · intro x
    obtain ⟨n,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨f,rfl⟩ := onto n
    exact ⟨QuotientAddGroup.mk' d.range f,rfl⟩

/-- grp.cohomology.false-zero.witness -/
theorem witness : Nonempty (H₀ ≃+ ℤ) ∧ (2:ℕ) • (1:ℤ) ≠ 0 ∧
    Nonempty (H₂ ≃+ C) ∧ IsEmpty (ℤ ≃+ H₂) := by
  have e : norm.range = AddSubgroup.zmultiples (2:ℤ) := by
    ext x
    rw [AddSubgroup.mem_zmultiples_iff]
    change (∃ n : ℤ, (2:ℕ) • n = x) ↔ _
    simp [two_mul, mul_two]
  let i : H₂ ≃+ C := cyclic.trans ((QuotientAddGroup.quotientAddEquivOfEq e).trans
    (Int.quotientZMultiplesEquivZMod 2))
  refine ⟨⟨AddEquiv.ofBijective fixed.subtype ⟨Subtype.val_injective, fun n => ⟨⟨n,fun _ => rfl⟩,rfl⟩⟩⟩,
    by norm_num, ⟨i⟩, ⟨fun j => ?_⟩⟩
  have : Finite ℤ := Finite.of_injective _ (j.trans i).injective
  exact not_finite ℤ

/-- grp.cohomology.false-zero.witness. The norm quotient is killed by
the order, since every fixed element has constant orbit. -/
theorem repair {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]
    [DistribMulAction G A] (a : A) (h : ∀ g : G, g • a = a) :
    ∃ b : A, (∑ g : G, g • b) = Fintype.card G • a := by
  exact ⟨a, by simp [h]⟩
