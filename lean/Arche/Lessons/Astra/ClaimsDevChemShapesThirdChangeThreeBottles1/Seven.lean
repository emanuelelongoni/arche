import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles1.Seven
local notation "R" => ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev Motion := Bool × R

def act (g : Motion) (x : R) : R := if g.1 then g.2 - x else g.2 + x

def sends (g : Motion) (a b x y : R) : Prop :=
  (act g a = x ∧ act g b = y) ∨ (act g a = y ∧ act g b = x)

def distance (i : Fin 3) : R := ![1,2,3] i

def other (i : Fin 3) : R := ![2,3,4] i

private lemma pair (a b x y : R) :
    (∃ g, sends g a b x y) ↔ b - a = y - x ∨ b - a = -(y - x) := by
  constructor
  · rintro ⟨⟨t,k⟩,h⟩
    cases t <;> simp [sends,act] at h
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · left; abel
      · right; abel
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · right; abel
      · left; abel
  · rintro (h|h)
    · refine ⟨(false,x-a),Or.inl ⟨sub_add_cancel _ _,?_⟩⟩
      change x-a+b = y
      linear_combination h
    · refine ⟨(true,x+a),Or.inl ⟨add_sub_cancel_right _ _,?_⟩⟩
      change x+a-b = y
      linear_combination -h

private lemma stabilizer {a b : R} (h : a ≠ b) (g : Motion) :
    sends g a b a b ↔ g = (false,0) ∨ g = (true,a+b) := by
  obtain ⟨t,k⟩ := g
  cases t <;> simp [sends,act]
  · intro hk hl
    have : 2 * (a - b) = 0 := by linear_combination hk - hl
    exact (h (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by decide)))).elim
  · constructor
    · rintro (hk|hk)
      · have : 2 * (a - b) = 0 := by linear_combination hk.2 - hk.1
        exact (h (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by decide)))).elim
      · linear_combination hk.1
    · rintro rfl
      right; constructor <;> abel

private lemma first : ∀ z : R, z ≠ 0 →
    ∃! i : Fin 3, z = distance i ∨ z = -distance i := by
  unfold ExistsUnique
  decide

private lemma second : ∀ z : R, z ≠ 0 → z ≠ 1 →
    ∃! i : Fin 3, z = other i ∨ z = 1 - other i := by
  unfold ExistsUnique
  decide

/-- In coordinates taking a and b to 0 and 1, the nontrivial
stabilizer element takes z to 1-z. -/
def rep (a b : R) (i : Fin 3) := a + other i * (b - a)

private lemma orbit {a b : R} (h : a ≠ b) (x : R) (i : Fin 3) :
    (∃ g, sends g a b a b ∧ act g (rep a b i) = x) ↔
    (x-a)/(b-a) = other i ∨ (x-a)/(b-a) = 1 - other i := by
  have hn := sub_ne_zero.mpr h.symm
  simp only [stabilizer h, div_eq_iff hn]
  constructor
  · rintro ⟨g,rfl|rfl,hx⟩ <;> simp [act,rep] at hx
    · left; linear_combination -hx
    · right; linear_combination -hx
  · rintro (hx|hx)
    · refine ⟨(false,0),Or.inl rfl,?_⟩
      simp [act,rep]
      linear_combination -hx
    · refine ⟨(true,a+b),Or.inr rfl,?_⟩
      simp [act,rep]
      linear_combination -hx

theorem certificate :
    Nat.card Motion = 14 ∧ Function.Injective act ∧
    (∀ g, Function.Bijective (act g)) ∧
    (∀ i, distance i ≠ 0) ∧
    ∀ a b : R, a ≠ b →
      (∃! i : Fin 3, ∃ g, sends g a b 0 (distance i)) ∧
      (∀ g, sends g a b a b ↔ g = (false,0) ∨ g = (true,a+b)) ∧
      Nat.card {g // sends g a b a b} = 2 ∧
      Nat.card {x : R // x ≠ a ∧ x ≠ b} = 5 ∧
      (∀ i, rep a b i ≠ a ∧ rep a b i ≠ b) ∧
      (∀ x : R, x ≠ a → x ≠ b →
        ∃! i : Fin 3, ∃ g, sends g a b a b ∧ act g (rep a b i) = x) := by
  refine ⟨by simp [ZMod.card],?_,?_,by decide,?_⟩
  · intro g k e
    have test : ∀ g k : Motion, act g 0 = act k 0 → act g 1 = act k 1 → g = k := by decide
    exact test g k (congrFun e 0) (congrFun e 1)
  · rintro ⟨t,k⟩
    apply Finite.injective_iff_bijective.mp
    cases t <;> simp [Function.Injective,act]
  intro a b h
  have hn := sub_ne_zero.mpr h.symm
  refine ⟨?_,stabilizer h,?_,?_,?_,?_⟩
  · simp only [pair, sub_zero]
    exact first _ hn
  · let s : Finset Motion := {(false,0),(true,a+b)}
    have eq : {g | sends g a b a b} = (s : Set Motion) := by
      ext g
      simp [stabilizer h,s]
    change Nat.card ↥{g | sends g a b a b} = 2
    rw [eq,Nat.card_coe_set_eq]
    simp [s]
  · let s : Finset R := Finset.univ \ {a,b}
    have eq : {x : R | x ≠ a ∧ x ≠ b} = (s : Set R) := by
      ext x
      simp [s]
    change Nat.card ↥{x : R | x ≠ a ∧ x ≠ b} = 5
    rw [eq,Nat.card_coe_set_eq]
    simp [s,h,ZMod.card]
  · intro i
    obtain ⟨u,w⟩ := (show ∀ j, other j ≠ 0 ∧ other j ≠ 1 by decide) i
    constructor
    · simpa [rep] using mul_ne_zero u hn
    · intro eq
      unfold rep at eq
      apply w
      apply mul_right_cancel₀ hn
      linear_combination eq
  · intro x ha hb
    simp only [orbit h]
    exact second _ (div_ne_zero (sub_ne_zero.mpr ha) hn)
      (fun e => hb (sub_left_inj.mp ((div_eq_one_iff_eq hn).mp e)))

end Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles1.Seven
