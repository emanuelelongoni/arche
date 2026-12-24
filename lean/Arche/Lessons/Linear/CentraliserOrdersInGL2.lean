import Mathlib
import Arche.Lessons.Linear.NonsplitTorus
import Arche.Lessons.Cosets.ClassSize

namespace Arche.Lessons.Linear.CentraliserOrdersInGL2
open Matrix Subgroup NonsplitTorus
noncomputable section

variable {F : Type*} [Field F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ
local notation "q" => Nat.card F

def N (g : G) (p : F × F) := p.1^2 + g.val.trace*p.1*p.2 + g.val.det*p.2^2
def chi (g : G) (t : F) := t^2 - g.val.trace*t + g.val.det
abbrev Roots (g : G) := {t // chi g t = 0}
abbrev r (g : G) := Nat.card (Roots g)
abbrev Z (g : G) := {p // N g p = 0}
abbrev Good (g : G) := {p // N g p ≠ 0}
abbrev Cl (g : G) := Set.range fun x : G => x * g * x⁻¹

-- commuting-matrices: normalForm, pairInjective and detPair are parts 2 and 3
-- of grp.zoo.two-by-two-normal-form. Use the adjugate criterion for GL.
theorem detN (g : G) (p : F × F) : (pair g.val p).det = N g p :=
  detPair _ p.1 p.2

theorem commutingMatrices (g : G) (ns : ∀ a : F, g.val ≠ a • (1 : M)) :
    (∃ e : Good g ≃ centralizer {g}, ∀ p, (e p).val.val = pair g.val p.val) ∧
    ∀ x y : centralizer {g}, x*y = y*x := by
  have mem (x : G) : x ∈ centralizer {g} ↔ ∃ p, pair g.val p = x.val := by
    rw [mem_centralizer_singleton_iff]
    change x*g = g*x ↔ _
    rw [Units.ext_iff, Units.val_mul, Units.val_mul, normalForm _ _ ns]
  have unit (p : Good g) : IsUnit (pair g.val p.val) := by
    rw [(GeneralLinearOverRing.invertWithAdjugate _).1, isUnit_iff_ne_zero, detN]
    exact p.property
  let f : Good g → centralizer {g} := fun p =>
    ⟨(unit p).unit, (mem _).mpr ⟨p.val,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro p t h
      exact Subtype.ext (pairInjective _ ns (congrArg (fun z : centralizer {g} => z.val.val) h))
    · intro x
      obtain ⟨p,hp⟩ := (mem _).mp x.property
      have h : N g p ≠ 0 := by
        rw [← detN,hp,← isUnit_iff_ne_zero,← (GeneralLinearOverRing.invertWithAdjugate _).1]
        exact x.val.isUnit
      exact ⟨⟨p,h⟩,Subtype.ext (Units.ext hp)⟩
  refine ⟨⟨Equiv.ofBijective f bij,fun _ => rfl⟩,?_⟩
  intro x y
  obtain ⟨⟨a,b⟩,hx⟩ := (mem _).mp x.property
  obtain ⟨⟨c,d⟩,hy⟩ := (mem _).mp y.property
  apply Subtype.ext
  apply Units.ext
  change x.val.val * y.val.val = y.val.val * x.val.val
  rw [← hx,← hy]
  simp only [pair, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul]
  module

-- zeros-beta-zero
theorem zerosBetaZero (g : G) : Nat.card {p : Z g // p.val.2 = 0} = 1 := by
  let o : {p : Z g // p.val.2 = 0} := ⟨⟨(0,0),by simp [N]⟩,rfl⟩
  have only (p : {p : Z g // p.val.2 = 0}) : p = o := by
    obtain ⟨⟨⟨a,b⟩,h⟩,hb⟩ := p
    change b = 0 at hb
    subst b
    simp [N] at h
    subst a
    rfl
  let _ : Unique {p : Z g // p.val.2 = 0} := ⟨⟨o⟩,only⟩
  exact Nat.card_unique

-- zeros-beta-nonzero
theorem factor (g : G) (a b : F) (hb : b ≠ 0) :
    N g (a,b) = b^2 * chi g (-a/b) := by
  unfold N chi
  dsimp
  field_simp
  ring

def lines (g : G) : Roots g × Fˣ ≃ {p : Z g // p.val.2 ≠ 0} where
  toFun
    | (⟨t,ht⟩,b) => ⟨⟨(-t*b.val,b.val),by
        rw [factor _ _ _ b.ne_zero, neg_mul, neg_neg, mul_div_cancel_right₀ _ b.ne_zero,
          ht, mul_zero]⟩,b.ne_zero⟩
  invFun
    | ⟨⟨(a,b),h⟩,hb⟩ => (⟨-a/b,by
        rw [factor _ _ _ hb] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hb)⟩,Units.mk0 b hb)
  left_inv := by
    rintro ⟨⟨t,ht⟩,b⟩
    apply Prod.ext
    · apply Subtype.ext
      change -(-t*b.val)/b.val = t
      rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ b.ne_zero]
    · exact Units.ext rfl
  right_inv := by
    rintro ⟨⟨⟨a,b⟩,h⟩,hb⟩
    apply Subtype.ext
    apply Subtype.ext
    change (-(-a/b)*b,b) = (a,b)
    rw [neg_mul, div_mul_cancel₀ _ hb, neg_neg]


theorem zerosBetaNonzero (g : G) : Nat.card {p : Z g // p.val.2 ≠ 0} = r g * (q-1) := by
  rw [← Nat.card_congr (lines g), Nat.card_prod, Nat.card_units]

-- order
theorem count [Fintype F] (g : G) (e : Good g ≃ centralizer {g}) :
    Nat.card (centralizer {g}) = q^2 - 1 - r g * (q-1) := by
  classical
  have hz := Nat.card_congr (Equiv.sumCompl (fun p : Z g => p.val.2 = 0))
  rw [Nat.card_sum, zerosBetaZero, zerosBetaNonzero] at hz
  have ht := Nat.card_congr (Equiv.sumCompl (fun p => N g p = 0))
  rw [Nat.card_sum, Nat.card_prod, ← pow_two] at ht
  change Nat.card (Z g) + Nat.card (Good g) = q^2 at ht
  rw [← Nat.card_congr e]
  omega

theorem rootBound (g : G) : r g ≤ 2 := by
  classical
  by_cases h : Nonempty (Roots g)
  · obtain ⟨a⟩ := h
    have other (x : Roots g) (hx : x ≠ a) : x.val + a.val = g.val.trace := by
      have h₁ := x.property
      have h₂ := a.property
      unfold chi at h₁ h₂
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (x.val - a.val)*(x.val + a.val - g.val.trace) = 0 by
        linear_combination h₁ - h₂)).resolve_left
      exact sub_ne_zero.mpr (fun e => hx (Subtype.ext e))
    suffices Function.Injective (fun x : Roots g => decide (x = a)) by
      simpa [r] using Nat.card_le_card_of_injective _ this
    intro x y he
    by_cases hx : x = a
    · simpa [hx,eq_comm] using he
    have hy : y ≠ a := by rintro rfl; simp [hx] at he
    exact Subtype.ext (add_right_cancel ((other x hx).trans (other y hy).symm))
  · have : IsEmpty (Roots g) := not_nonempty_iff.mp h
    simp [r]

variable [Fintype F]

theorem factors : q^2 - 1 = (q-1)*(q+1) ∧ q^2 - q = q*(q-1) := by
  have h : 1 < q := Finite.one_lt_card
  have e : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
  constructor <;> apply Nat.sub_eq_of_eq_add <;> nlinarith

theorem orders (g : G) (h : Nat.card (centralizer {g}) = q^2 - 1 - r g * (q-1)) :
    (r g = 0 → Nat.card (centralizer {g}) = q^2-1) ∧
    (r g = 1 → Nat.card (centralizer {g}) = q*(q-1)) ∧
    (r g = 2 → Nat.card (centralizer {g}) = (q-1)^2) := by
  have hf := (factors (F := F)).1
  have hq : 1 < q := Finite.one_lt_card
  have e : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
  rw [h]
  refine ⟨fun hr => by simp [hr],?_,?_⟩ <;> intro hr <;> rw [hr,hf] <;>
    apply Nat.sub_eq_of_eq_add <;> nlinarith

-- class-size: grp.linear.order-of-gl via Matrix.card_GL_field,
-- grp.actions.class-size-finite-order via finiteClassSizeByLagrange.
theorem groupOrder : Nat.card G = q*(q-1)*(q^2-1) := by
  have h : Nat.card G = (q^2-1)*(q^2-q) := by
    simpa [Fin.prod_univ_two, Nat.card_eq_fintype_card] using (card_GL_field (𝔽 := F) 2)
  rw [h, (factors (F := F)).2, mul_comm]

theorem classSize (g : G) (h : Nat.card (centralizer {g}) = q^2 - 1 - r g * (q-1)) :
    Nat.card (Cl g) = Nat.card G / Nat.card (centralizer {g}) ∧
    (r g = 0 → Nat.card (Cl g) = q*(q-1)) ∧
    (r g = 1 → Nat.card (Cl g) = q^2-1) ∧
    (r g = 2 → Nat.card (Cl g) = q*(q+1)) := by
  have d : Nat.card (Cl g) = Nat.card G / Nat.card (centralizer {g}) :=
    (Cosets.ClassSize.finiteClassSizeByLagrange g).2.2.1
  obtain ⟨h₀,h₁,h₂⟩ := orders g h
  refine ⟨d,?_,?_,?_⟩ <;> intro hr <;> rw [d,groupOrder] <;>
    apply Nat.div_eq_of_eq_mul_left Nat.card_pos
  · rw [h₀ hr]
  · rw [h₁ hr,mul_comm]
  · rw [h₂ hr,(factors (F := F)).1]; ring

-- scalar
theorem scalar (a : F) (ha : a ≠ 0) :
    ∃ z : G, z.val = a • (1 : M) ∧ centralizer {z} = ⊤ ∧
    Nat.card (centralizer {z}) = q*(q-1)*(q^2-1) ∧ Cl z = {z} := by
  have hu : IsUnit (a • (1 : M)) := by
    rw [(GeneralLinearOverRing.invertWithAdjugate _).1, isUnit_iff_ne_zero]
    simp [ha]
  let z := hu.unit
  have hz (x : G) : x*z = z*x := by
    apply Units.ext
    change x.val * (a • (1 : M)) = (a • (1 : M)) * x.val
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have hc : centralizer {z} = ⊤ := by
    ext x
    exact iff_of_true (mem_centralizer_singleton_iff.mpr (hz x)) (mem_top _)
  refine ⟨z,rfl,hc,by rw [hc,card_top,groupOrder],?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change y*z*y⁻¹ = z
    rw [hz,mul_inv_cancel_right]
  · rintro (rfl : x = z)
    exact ⟨1,by simp⟩

theorem centraliserOrders (g : G) (ns : ∀ a : F, g.val ≠ a • (1 : M)) :
    (∃ e : Good g ≃ centralizer {g}, ∀ p, (e p).val.val = pair g.val p.val) ∧
    (∀ x y : centralizer {g}, x*y = y*x) ∧ r g ≤ 2 ∧
    Nat.card (centralizer {g}) = q^2 - 1 - r g * (q-1) ∧
    (r g = 0 → Nat.card (centralizer {g}) = q^2-1) ∧
    (r g = 1 → Nat.card (centralizer {g}) = q*(q-1)) ∧
    (r g = 2 → Nat.card (centralizer {g}) = (q-1)^2) ∧
    Nat.card (Cl g) = Nat.card G / Nat.card (centralizer {g}) ∧
    (r g = 0 → Nat.card (Cl g) = q*(q-1)) ∧
    (r g = 1 → Nat.card (Cl g) = q^2-1) ∧
    (r g = 2 → Nat.card (Cl g) = q*(q+1)) ∧
    ∀ a : F, a ≠ 0 → ∃ z : G, z.val = a • (1 : M) ∧ centralizer {z} = ⊤ ∧
      Nat.card (centralizer {z}) = q*(q-1)*(q^2-1) ∧ Cl z = {z} := by
  obtain ⟨⟨e,he⟩,hc⟩ := commutingMatrices g ns
  have h := count g e
  obtain ⟨a,b,c⟩ := orders g h
  obtain ⟨d,i,j,k⟩ := classSize g h
  exact ⟨⟨e,he⟩,hc,rootBound g,h,a,b,c,d,i,j,k,scalar⟩

end
end Arche.Lessons.Linear.CentraliserOrdersInGL2
