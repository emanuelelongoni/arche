import Mathlib

namespace Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Codes

open Function Set Real
open scoped Classical

def letter (a : Fin 26) : ℕ := a.val + 1

/-- Words are read most significant letter first. -/
def word (w : List (Fin 26)) : ℕ :=
  if w = [] then 27 else Nat.ofDigits 27 (w.reverse.map letter)

lemma digits (w : List (Fin 26)) (hw : w ≠ []) :
    Nat.digits 27 (word w) = w.reverse.map letter := by
  rw [word, ite_eq_right hw]
  refine Nat.digits_ofDigits 27 (by decide) _ ?_ ?_
  · intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    unfold letter
    omega
  · intro h
    obtain ⟨a, _, ha⟩ := List.mem_map.mp (List.getLast_mem h)
    rw [← ha]
    exact Nat.succ_ne_zero _

lemma empty (w : List (Fin 26)) (hw : w ≠ []) : word w ≠ word [] := by
  intro h
  have e := digits w hw
  rw [h, show Nat.digits 27 (word []) = [0,1] by decide] at e
  have hz : 0 ∈ w.reverse.map letter := e ▸ (by simp : 0 ∈ ([0,1] : List ℕ))
  simp [letter] at hz

def fraction (q : {r : ℚ // 0 < r}) : ℕ := 2 ^ q.val.num.toNat * 3 ^ q.val.den

theorem table : Injective word ∧ Injective fraction := by
  constructor
  · intro v w h
    by_cases hv : v = []
    · subst v
      exact (of_not_not fun hw => empty w hw h.symm).symm
    by_cases hw : w = []
    · subst w
      exact (empty v hv h).elim
    have inj : Injective letter := fun _ _ e => Fin.ext (Nat.add_right_cancel e)
    have e := digits v hv
    rw [h, digits w hw] at e
    exact List.reverse_injective (inj.list_map e.symm)
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have a := congrArg (fun n : ℕ => n.factorization 2) h
    have b := congrArg (fun n : ℕ => n.factorization 3) h
    simp [fraction, Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
      Nat.prime_three.factorization] at a b
    have hn : x.num = y.num := by
      have := Rat.num_pos.mpr hx
      have := Rat.num_pos.mpr hy
      omega
    apply Subtype.ext
    exact (Rat.num_div_den x).symm.trans (by rw [hn, b, Rat.num_div_den])

noncomputable def code (S : Set ℕ) (n : ℕ) : Fin 3 := if n ∈ S then 2 else 0

lemma skip (S : Set ℕ) (n : ℕ) : code S n ≠ 1 := by
  unfold code
  split <;> decide

lemma scaled (S : Set ℕ) :
    ofDigits (code S) = (2/3 : ℝ) * ∑' n : S, 1 / (3:ℝ)^n.val := by
  rw [tsum_subtype S (fun n : ℕ => 1 / (3:ℝ)^n), ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases h : n ∈ S
  · norm_num [ofDigitsTerm, code, h, pow_succ]
    ring
  · simp [ofDigitsTerm, code, h]

theorem numbers_sets :
    Injective (fun S : Set ℕ => ∑' n : S, 1 / (3:ℝ)^n.val) ∧
    ∀ q : ℕ → ℚ, Surjective q → Injective (fun x : ℝ => {n | (q n : ℝ) < x}) := by
  constructor
  · intro S T h
    have e := ofDigits_zero_two_sequence_unique (skip S) (skip T)
      ((scaled S).trans ((congrArg ((2/3 : ℝ) * ·) h).trans (scaled T).symm))
    ext n
    have hn := congrFun e n
    by_cases hs : n ∈ S <;> by_cases ht : n ∈ T <;> simp_all [code]
  · intro q hq
    apply StrictMono.injective
    intro x y hxy
    obtain ⟨r, hx, hy⟩ := exists_rat_btwn hxy
    obtain ⟨n, rfl⟩ := hq r
    exact ⟨fun i hi => lt_trans (show (q i : ℝ) < x from hi) hxy,
      fun back => hx.not_gt (back (show n ∈ {i | (q i : ℝ) < y} from hy))⟩

end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Codes
