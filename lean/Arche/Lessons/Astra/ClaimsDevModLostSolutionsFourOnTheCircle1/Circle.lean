import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Circle
noncomputable section
abbrev T := AddCircle (1:ℚ)

variable {n : ℕ} [NeZero n]

def root : ZMod n →+ T :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun j ↦ ↑(j / n : ℚ)) (by simp [add_div]),
    by simp⟩

lemma root_int (j : ℤ) :
    root (j : ZMod n) = ↑(j / n : ℚ) := by
  simp [root]

lemma root_nat (j : ℕ) :
    root (j : ZMod n) = ↑(j / n : ℚ) := by
  simpa using root_int (n := n) j

lemma value (j : ZMod n) :
    root j = ↑(j.val / n : ℚ) := by
  rw [← root_nat, ZMod.natCast_zmod_val]

lemma inj : Function.Injective (root : ZMod n → T) := by
  intro x y hxy
  have : (0 : ℚ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  rwa [value, value, AddCircle.coe_eq_coe_iff_of_mem_Ico,
    div_left_inj₀ this.ne', Nat.cast_inj, (ZMod.val_injective n).eq_iff] at hxy <;>
    exact ⟨by positivity, by simpa only [zero_add, div_lt_one this, Nat.cast_lt] using ZMod.val_lt _⟩

lemma torsion (x : T) : n • x = 0 ↔ ∃ j : ZMod n, root j = x := by
  constructor
  · induction x using QuotientAddGroup.induction_on with
    | _ y =>
      change n • (y : T) = 0 → _
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [root_int]
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hj
      rw [hj, mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n : (n:ℚ) ≠ 0)]
  · rintro ⟨j,rfl⟩
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

theorem certificate (n : ℕ) [NeZero n] :
    Nat.card {x : T // n • x = 0} = n ∧
    (∀ x : T, n • x = 0 ↔ ∃ j : ℕ, j < n ∧ (↑((j:ℚ) / n) : T) = x) ∧
    (∀ j : ℕ, j < n → ∀ y : ℚ,
      ((y : T) = ↑((j:ℚ)/n) ↔ ∃ k : ℤ, y = (j:ℚ)/n + k) ∧
      (∀ k : ℤ, (n:ℚ)*((j:ℚ)/n + k) = j + (n:ℚ)*k) ∧
      (0 < j → (y : T) = ↑((j:ℚ)/n) → (n:ℚ)*y ≠ 0)) := by
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let g : ZMod n → {x : T // n • x = 0} := fun j => ⟨root j, (torsion _).mpr ⟨j,rfl⟩⟩
  have gb : Function.Bijective g := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨j,hj⟩ := (torsion _).mp x.property
    exact ⟨j, Subtype.ext hj⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective g gb).symm).trans (Nat.card_zmod n), ?_, ?_⟩
  · intro x
    rw [torsion]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.val, ZMod.val_lt j, (value j).symm⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨j,root_nat j⟩
  · intro j hj y
    refine ⟨?_, ?_, ?_⟩
    · rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      simp only [zsmul_eq_mul, mul_one]
      exact exists_congr fun k => by constructor <;> intro he <;> linarith
    · intro k
      rw [mul_add, mul_div_cancel₀ _ hn]
    · intro hj' hy h
      have hy₀ := (mul_eq_zero.mp h).resolve_left hn
      rw [hy₀, AddCircle.coe_zero, ← root_nat, ← map_zero (root (n := n))] at hy
      have e := congrArg ZMod.val (inj hy)
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hj] at e
      omega

lemma extOne {A : Type} [AddCommGroup A] {f g : ZMod n →+ A} (h : f 1 = g 1) : f = g := by
  apply AddMonoidHom.ext
  intro j
  have hj : j.val • (1 : ZMod n) = j := by simp [nsmul_eq_mul]
  rw [← hj, map_nsmul, map_nsmul, h]

def family : ZMod n →+ (ZMod n →+ T) where
  toFun j := root.comp (AddMonoidHom.mulLeft j)
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp [add_mul]

lemma atOne (j : ZMod n) : family j 1 = root j := by simp [family]

omit [NeZero n] in
lemma hom_torsion {A : Type} [AddCommGroup A] (f : ZMod n →+ A) : n • f 1 = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

theorem homs :
    (∀ f : ZMod 4 →+ ℤ, f = 0) ∧ (∀ f : ZMod 4 →+ ℚ, f = 0) ∧
    Nonempty ((ZMod 4 →+ T) ≃+ ZMod 4) := by
  refine ⟨?_, ?_, ⟨(AddEquiv.ofBijective (family (n := 4)) ?_).symm⟩⟩
  · intro f
    apply extOne
    have h := hom_torsion f
    simpa [nsmul_eq_mul] using h
  · intro f
    apply extOne
    have h := hom_torsion f
    simpa [nsmul_eq_mul] using h
  · constructor
    · intro x y h
      apply inj
      rw [← atOne, ← atOne, h]
    · intro f
      obtain ⟨j,hj⟩ := (torsion _).mp (hom_torsion f)
      exact ⟨j, extOne ((atOne j).trans hj)⟩

end
end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Circle
