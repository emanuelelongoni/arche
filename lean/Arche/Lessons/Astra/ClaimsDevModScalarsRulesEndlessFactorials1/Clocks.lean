import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Clocks
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem certificate (r : ℕ → ℤ)
    (h : ∀ n m : ℕ, 0 < n → 0 < m → n ∣ m → r m ≡ r n [ZMOD (n:ℤ)])
    (k : ℕ) (a : Fin k → ℕ) (ha : ∀ j, 0 < a j) :
    ∃ x : ℤ, ∀ j, x ≡ r (a j) [ZMOD (a j : ℤ)] := by
  let m := ∏ j, a j
  have hm : 0 < m := Finset.prod_pos (fun j _ => ha j)
  exact ⟨r m,fun j => h _ m (ha j) hm (Finset.dvd_prod_of_mem a (Finset.mem_univ j))⟩

def fits (r : ℕ → ℤ) (x : ℤ) :=
  x % 2 = r 2 % 2 ∧ x % 3 = r 3 % 3 ∧ x % 4 = r 4 % 4 ∧
  x % 6 = r 6 % 6 ∧ x % 8 = r 8 % 8 ∧ x % 12 = r 12 % 12

theorem six (r : ℕ → ℤ) (h : ∀ n ∈ ([2,3,4,6,8,12] : List ℕ),
    ∀ m ∈ ([2,3,4,6,8,12] : List ℕ), n ∣ m → r m % (n:ℤ) = r n % (n:ℤ)) :
    ∃! t : ℤ, 0 ≤ t ∧ t < 24 ∧ ∀ x : ℤ, fits r x ↔ x % 24 = t := by
  have a := h 2 (by decide) 12 (by decide) (by decide)
  have b := h 3 (by decide) 12 (by decide) (by decide)
  have c := h 4 (by decide) 12 (by decide) (by decide)
  have d := h 6 (by decide) 12 (by decide) (by decide)
  have e := h 4 (by decide) 8 (by decide) (by decide)
  norm_num at a b c d e
  let t := (9*r 8 + 16*r 12) % 24
  have H (x : ℤ) : fits r x ↔ x % 24 = t := by
    unfold fits t
    omega
  refine ⟨t,⟨by unfold t;omega,by unfold t;omega,H⟩,?_⟩
  rintro y ⟨hy,yl,hh⟩
  have p := (H y).mp ((hh y).mpr (by omega))
  omega

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Clocks
