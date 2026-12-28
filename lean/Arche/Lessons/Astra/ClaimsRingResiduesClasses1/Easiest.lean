import Mathlib


namespace Arche.Lessons.Astra.ClaimsRingResiduesClasses1.Easiest

/-- A canonical representative, with uniqueness among the allowed answers. -/
def Display (n a r : ℤ) := 0 ≤ r ∧ r < n ∧ a ≡ r [ZMOD n] ∧
  ∀ s : ℤ, 0 ≤ s → s < n → (a ≡ s [ZMOD n] ↔ s = r)

lemma display {n a r : ℤ} (lo : 0 ≤ r) (hi : r < n) (eq : a % n = r) :
    Display n a r := by
  refine ⟨lo,hi,eq.trans (Int.emod_eq_of_lt lo hi).symm,?_⟩
  intro s l h
  change a % n = s % n ↔ _
  rw [eq,Int.emod_eq_of_lt l h,eq_comm]

theorem three_displays :
    Display 1000 (997*998*999) 994 ∧ Display 1000 (-7150) 850 ∧ Display 1000 (999^7) 999 ∧
    (997*998*999 : ℤ) ≡ (-3)*(-2)*(-1) [ZMOD 1000] ∧
    (-7150 : ℤ) + 8000 = 850 ∧ (999:ℤ)^7 ≡ (-1)^7 [ZMOD 1000] :=
  ⟨display (by decide) (by decide) (by decide),display (by decide) (by decide) (by decide),
   display (by decide) (by decide) (by decide),by decide,by decide,by decide⟩

def Ahead (a r : ℕ) := r < 7 ∧ ∀ today : ZMod 7, ∀ s : ℕ, s < 7 →
  (today + (s : ZMod 7) = today + (a : ZMod 7) ↔ s = r)

lemma ahead {a r : ℕ} (hi : r < 7) (h : a % 7 = r) : Ahead a r := by
  refine ⟨hi,fun today s hs => ?_⟩
  rw [add_right_inj,ZMod.natCast_eq_natCast_iff]
  change s % 7 = a % 7 ↔ _
  rw [h,Nat.mod_eq_of_lt hs]

theorem weekday_ahead :
    Ahead 100 2 ∧ Ahead (10^6) 1 ∧ Ahead (2^100) 2 ∧
    100 = 14 * 7 + 2 ∧ 10^6 ≡ 3^6 [MOD 7] ∧ 3^6 = 9^3 ∧ 9^3 ≡ 2^3 [MOD 7] ∧
    2^3 ≡ 1 [MOD 7] ∧ 2^99 ≡ 1 [MOD 7] :=
  ⟨ahead (by decide) (by decide),ahead (by decide) (by decide),ahead (by decide) (by decide),
    by decide,by decide,by decide,by decide,by decide,by decide⟩

-- Monday is the reference day. A different origin translates all labels.
abbrev Day := ZMod 7
def label (origin day : Day) := day - origin
def sum (origin a b : Day) := origin + (label origin a + label origin b)

theorem adding_weekdays :
    label 0 1 = 1 ∧ label 0 2 = 2 ∧ label 6 1 = 2 ∧ label 6 2 = 3 ∧
    label 0 (sum 0 1 2) = 3 ∧ label 6 (sum 6 1 2) = 5 ∧
    sum 0 1 2 = 3 ∧ sum 6 1 2 = 4 ∧ sum 0 1 2 ≠ sum 6 1 2 ∧
    ∀ o a b : Day, label o b - label o a = b - a ∧ sum o a b = a + b - o := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,?_⟩
  intro o a b
  unfold sum label
  constructor <;> abel

end Arche.Lessons.Astra.ClaimsRingResiduesClasses1.Easiest
