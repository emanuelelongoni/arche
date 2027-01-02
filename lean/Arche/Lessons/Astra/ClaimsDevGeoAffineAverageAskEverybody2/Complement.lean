import Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeProjection
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Complement

noncomputable section
open Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeProjection

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]

def Stable (ρ : Representation F G V) (W : Submodule F V) :=
  ∀ g, ∀ w ∈ W, ρ g w ∈ W

def Splits (ρ : Representation F G V) (W : Submodule F V) :=
  ∃ U : Submodule F V, Stable ρ U ∧ IsCompl W U

/-- The two positive answers by averaging a projection, even without the
finite dimension assumption. -/
theorem positive (G : Type*) [Group G] :
    ((Nat.card G = 2) → ∀ (V : Type*) [AddCommGroup V] [Module ℚ V]
      (ρ : Representation ℚ G V) (W : Submodule ℚ V), Stable ρ W → Splits ρ W) ∧
    ((Nat.card G = 3) → ∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
      (ρ : Representation (ZMod 2) G V) (W : Submodule (ZMod 2) V), Stable ρ W → Splits ρ W) := by
  constructor
  · intro h V _ _ ρ W
    let : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact maschke (by rw [h]; norm_num) ρ W
  · intro h V _ _ ρ W
    let : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact maschke (by rw [h]; decide) ρ W

/-- In both examples T - I takes values in the fixed line and has precisely
that line as kernel. This obstructs a complement and rules out any other
invariant line. -/
private theorem obstruction (ρ : Representation F G V) (W : Submodule F V)
    (fixed : ∀ g, ∀ w ∈ W, ρ g w = w)
    (g : G) (diff : ∀ v, ρ g v - v ∈ W) (ker : ∀ v, ρ g v = v → v ∈ W)
    (proper : ∃ v, v ∉ W) :
    Stable ρ W ∧ ¬ Splits ρ W ∧
    ∀ v, Stable ρ (Submodule.span F {v}) ↔ v ∈ W := by
  refine ⟨fun h w hw => (fixed h w hw).symm ▸ hw, ?_, ?_⟩
  · rintro ⟨U, hu, hc⟩
    obtain ⟨v, hv⟩ := proper
    have top : v ∈ W ⊔ U := by rw [hc.sup_eq_top]; trivial
    obtain ⟨w, hw, u, h, rfl⟩ := Submodule.mem_sup.mp top
    have zero := Submodule.disjoint_def.mp hc.disjoint _ (diff u) (U.sub_mem (hu g u h) h)
    exact hv (W.add_mem hw (ker u (sub_eq_zero.mp zero)))
  · intro v
    constructor
    · intro h
      have m := Submodule.mem_span_singleton_self (R := F) v
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
        ((Submodule.span F {v}).sub_mem (h g v m) m)
      by_cases e : r = 0
      · rw [e, zero_smul] at hr
        exact ker v (sub_eq_zero.mp hr.symm)
      · have d := diff v
        rw [← hr] at d
        simpa [e] using W.smul_mem r⁻¹ d
    · intro hv h w hw
      have mw : w ∈ W := by
        obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact W.smul_mem r hv
      rwa [fixed h w mw]

abbrev B := ZMod 2
abbrev C := Multiplicative B

def exchange : Representation B C (B × B) where
  toFun g := if g = 1 then LinearMap.id else (LinearEquiv.prodComm B B B).toLinearMap
  map_one' := by simp; rfl
  map_mul' := by
    intro g h
    fin_cases g <;> fin_cases h <;> apply LinearMap.ext <;> intro v <;> rfl

def diagonal : Submodule B (B × B) := LinearMap.ker
  (LinearMap.fst B B B - LinearMap.snd B B B)

def shear : Representation ℚ (Multiplicative ℤ) (ℚ × ℚ) where
  toFun g := {
    toFun := fun v => (v.1 + (g.toAdd : ℚ) * v.2, v.2)
    map_add' := by intros; ext <;> simp; ring
    map_smul' := by intros; ext <;> simp; ring }
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp; ring

def axis : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)

theorem modTwo :
    Nat.card C = 2 ∧
    (∀ v, exchange (Multiplicative.ofAdd 1) v = (v.2, v.1)) ∧
    Stable exchange diagonal ∧ ¬ Splits exchange diagonal ∧
    (∀ v, Stable exchange (Submodule.span B {v}) ↔ v.1 = v.2) ∧
    (∀ v : B × B, v ≠ 0 → v = (1,1) ∨ v = (1,0) ∨ v = (0,1)) := by
  have eq (v : B × B) : v ∈ diagonal ↔ v.1 = v.2 := by simp [diagonal, sub_eq_zero]
  have fx : ∀ g, ∀ w ∈ diagonal, exchange g w = w := by
    intro g w hw
    obtain ⟨a,b⟩ := w
    have e : a = b := (eq _).mp hw
    subst b
    fin_cases g <;> rfl
  have ex (v : B × B) : exchange (Multiplicative.ofAdd 1) v = (v.2, v.1) := by rfl
  have diff (v : B × B) : exchange (Multiplicative.ofAdd 1) v - v ∈ diagonal := by
    rw [eq, ex]
    exact (by decide : ∀ x y : B, y - x = x - y) v.1 v.2
  obtain ⟨stab,ns,lines⟩ := obstruction exchange diagonal fx _ diff
    (fun v h => (eq _).mpr (congrArg Prod.snd ((ex v).symm.trans h)))
    ⟨(1,0), fun h => one_ne_zero ((eq _).mp h)⟩
  exact ⟨by rw [Nat.card_eq_fintype_card]; decide, ex, stab, ns,
    fun v => (lines v).trans (eq v), by decide⟩

theorem rational :
    Infinite (Multiplicative ℤ) ∧
    (∀ n : ℤ, ∀ v, shear (Multiplicative.ofAdd n) v = (v.1 + (n : ℚ) * v.2, v.2)) ∧
    Function.Injective shear ∧ Stable shear axis ∧ ¬ Splits shear axis ∧
    (∀ v, Stable shear (Submodule.span ℚ {v}) ↔ v.2 = 0) := by
  have eq (v : ℚ × ℚ) : v ∈ axis ↔ v.2 = 0 := by rfl
  have sh (g : Multiplicative ℤ) (v : ℚ × ℚ) :
      shear g v = (v.1 + (g.toAdd : ℚ) * v.2, v.2) := rfl
  have inj : Function.Injective shear := by
    intro g h e
    have he := congrArg Prod.fst (LinearMap.congr_fun e (0,1))
    simp [sh] at he
    exact he
  have fx : ∀ g, ∀ w ∈ axis, shear g w = w := by
    intro g w hw
    rw [sh, show (g.toAdd : ℚ) * w.2 = 0 by rw [(eq _).mp hw, mul_zero], add_zero]
  have diff (v : ℚ × ℚ) : shear (Multiplicative.ofAdd 1) v - v ∈ axis := by
    simp [eq, sh]
  obtain ⟨stab, ns, lines⟩ := obstruction shear axis fx _ diff
    (fun v h => by simpa [eq, sh] using congrArg Prod.fst h)
    ⟨(0,1), fun h => one_ne_zero ((eq _).mp h)⟩
  exact ⟨inferInstance, fun _ _ => rfl, inj, stab, ns, lines⟩

/-- All four alternatives of complement-for-certain, with the two
counterexamples and a classification of their stable lines. -/
theorem complement_for_certain (G : Type*) [Group G] :
    (((Nat.card G = 2) → ∀ (V : Type*) [AddCommGroup V] [Module ℚ V]
      (ρ : Representation ℚ G V) (W : Submodule ℚ V), Stable ρ W → Splits ρ W) ∧
    ((Nat.card G = 3) → ∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
      (ρ : Representation (ZMod 2) G V) (W : Submodule (ZMod 2) V), Stable ρ W → Splits ρ W)) ∧
    (Nat.card C = 2 ∧
    (∀ v, exchange (Multiplicative.ofAdd 1) v = (v.2, v.1)) ∧
    Stable exchange diagonal ∧ ¬ Splits exchange diagonal ∧
    (∀ v, Stable exchange (Submodule.span B {v}) ↔ v.1 = v.2) ∧
    (∀ v : B × B, v ≠ 0 → v = (1,1) ∨ v = (1,0) ∨ v = (0,1))) ∧
    (Infinite (Multiplicative ℤ) ∧
    (∀ n : ℤ, ∀ v, shear (Multiplicative.ofAdd n) v = (v.1 + (n : ℚ) * v.2, v.2)) ∧
    Function.Injective shear ∧ Stable shear axis ∧ ¬ Splits shear axis ∧
    (∀ v, Stable shear (Submodule.span ℚ {v}) ↔ v.2 = 0)) :=
  ⟨positive G, modTwo, rational⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Complement
