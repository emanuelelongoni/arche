import Mathlib
namespace Arche.Lessons.Characters.EightElements
open Finset DihedralGroup QuaternionGroup
abbrev D := DihedralGroup 4
abbrev Q := QuaternionGroup 2
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def roots (g : G) := (univ.filter fun x => x^2 = g).card

lemma squaresD : roots (1:D) = 6 ∧ roots (r 2 : D) = 2 ∧
    ∀ x : D, x^2 = r 2 ↔ x = r 1 ∨ x = r 3 := by decide

lemma squaresQ : roots (1:Q) = 2 ∧ roots (a 2 : Q) = 6 ∧
    ∀ x : Q, x^2 = 1 ↔ x = 1 ∨ x = a 2 := by decide

noncomputable section
def chi (z x : G) : ℂ := if x = 1 then 2 else if x = z then -2 else 0
def nu (f : G → ℂ) := (∑ x, f (x^2)) / (Fintype.card G : ℂ)

omit [DecidableEq G] in
lemma sign (f : G →* ℂ) (h : ∀ x, f x = 1 ∨ f x = -1) : nu f = 1 := by
  have e (x : G) : f (x^2) = 1 := by
    rw [map_pow]; rcases h x with h|h <;> rw [h] <;> norm_num
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [nu,e,hn]

lemma indicator (z : G) (hz : z ≠ 1) :
    nu (chi z) = ((roots (1:G) : ℂ)*2 - roots z * 2) / Fintype.card G := by
  have e (x : G) : chi z x = (if x = 1 then (2:ℂ) else 0) -
      (if x = z then (2:ℂ) else 0) := by
    unfold chi
    split_ifs with h k <;> simp_all
  unfold nu
  simp_rw [e]
  rw [sum_sub_distrib,← sum_filter,← sum_filter]
  simp [roots]

def prediction (z : G) (linear : Fin 4 → G →* ℂ) :=
  (∑ i, nu (linear i) * linear i 1) + nu (chi z) * chi z 1

lemma value (z : G) (linear : Fin 4 → G →* ℂ)
    (h : ∀ i x, linear i x = 1 ∨ linear i x = -1) :
    prediction z linear = 4 + nu (chi z) * 2 := by
  have e (i : Fin 4) := sign (linear i) (h i)
  unfold prediction
  simp_rw [e,map_one]
  norm_num [chi]

/-- grp.chars.eg-square-roots. The common table with the two different square maps. -/
theorem eightElements (l : Fin 4 → D →* ℂ) (m : Fin 4 → Q →* ℂ)
    (hl : ∀ i x, l i x = 1 ∨ l i x = -1) (hm : ∀ i x, m i x = 1 ∨ m i x = -1) :
    nu (chi (r 2 : D)) = 1 ∧ nu (chi (a 2 : Q)) = -1 ∧
    prediction (r 2) l = (roots (1:D) : ℂ) ∧ prediction (a 2) m = (roots (1:Q) : ℂ) ∧
    roots (1:D) = 6 ∧ roots (1:Q) = 2 := by
  have d : nu (chi (r 2 : D)) = 1 := by
    rw [indicator _ (by decide),squaresD.1,squaresD.2.1,show Fintype.card D = 8 by decide]
    norm_num
  have q : nu (chi (a 2 : Q)) = -1 := by
    rw [indicator _ (by decide),squaresQ.1,squaresQ.2.1,show Fintype.card Q = 8 by decide]
    norm_num
  refine ⟨d,q,?_,?_,squaresD.1,squaresQ.1⟩
  · rw [value _ _ hl,d,squaresD.1]; norm_num
  · rw [value _ _ hm,q,squaresQ.1]; norm_num
