import Mathlib

/-! The Hilbert symbol of `nt.quadratic.symbol` over any field, the places of `ℚ`, and the facts about
the symbol that hold over every field. TauCeti's `hilbertSymbol` is defined by a norm equation; here the
symbol is defined by the conic `z² = ax² + by²`, as in the atom. -/

namespace Arche.Lessons.QuadraticForms.Shared

section Field
variable {K : Type*} [Field K] {a b c d : K}

/-- The equation `z² = ax² + by²` has a solution other than `(0,0,0)`. -/
def Solvable (a b : K) : Prop :=
  ∃ x y z : K, (x, y, z) ≠ (0, 0, 0) ∧ z^2 = a*x^2 + b*y^2

open Classical in
/-- nt.quadratic.symbol, over any field. The values are units of `ℤ`, so that they have integer powers. -/
noncomputable def hilb (a b : K) : ℤˣ := if Solvable a b then 1 else -1

lemma hilb_one : hilb a b = 1 ↔ Solvable a b := by
  unfold hilb; split <;> simp_all

lemma hilb_neg : hilb a b = -1 ↔ ¬ Solvable a b := by
  unfold hilb; split <;> simp_all

lemma hilbCongr (h : Solvable a b ↔ Solvable c d) : hilb a b = hilb c d := by
  classical exact if_congr h rfl rfl

lemma congrOne (h : hilb a b = 1 ↔ hilb c d = 1) : hilb a b = hilb c d :=
  hilbCongr (hilb_one.symm.trans (h.trans hilb_one))

/-- The symbol is symmetric. -/
lemma swap (a b : K) : hilb a b = hilb b a := by
  have h (a b : K) : Solvable a b → Solvable b a := by
    rintro ⟨x,y,z,ne,e⟩
    exact ⟨y,x,z,by simp only [ne_eq,Prod.mk.injEq] at ne ⊢; tauto,by rw [e]; ring⟩
  exact hilbCongr ⟨h a b,h b a⟩

/-- A nonzero square factor does not change the symbol. -/
lemma sqLeft (a b : K) (hc : c ≠ 0) : hilb (a*c^2) b = hilb a b := by
  apply hilbCongr
  constructor
  · rintro ⟨x,y,z,ne,e⟩
    refine ⟨c*x,y,z,?_,by rw [e]; ring⟩
    simpa [hc] using ne
  · rintro ⟨x,y,z,ne,e⟩
    refine ⟨x/c,y,z,?_,by rw [e]; field_simp⟩
    simpa [hc] using ne

lemma sqRight (a b : K) (hc : c ≠ 0) : hilb a (b*c^2) = hilb a b := by
  rw [swap,sqLeft _ _ hc,swap]

/-- `(a,-a) = 1`. -/
lemma negSelf (a : K) : hilb a (-a) = 1 := hilb_one.mpr ⟨1,1,0,by simp,by ring⟩

/-- Step 1: if the second argument is a square, the symbol is one. -/
lemma ofSquare (a : K) (h : IsSquare b) : hilb a b = 1 := by
  obtain ⟨c,rfl⟩ := h
  exact hilb_one.mpr ⟨0,1,c,by simp,by ring⟩

lemma ofSquareLeft (b : K) (h : IsSquare a) : hilb a b = 1 := by rw [swap,ofSquare _ h]

/-- The idea: if `b` is not a square, the symbol is one exactly for the norms `z² - by²`. -/
lemma isNorm (hb : ¬ IsSquare b) : Solvable a b ↔ ∃ z y : K, a = z^2 - b*y^2 := by
  constructor
  · rintro ⟨x,y,z,ne,e⟩
    have hx : x ≠ 0 := by
      rintro rfl
      by_cases hy : y = 0
      · subst y; simp at e; simp [e] at ne
      · exact hb ⟨z/y,by field_simp; linear_combination -e⟩
    exact ⟨z/x,y/x,by field_simp; linear_combination -e⟩
  · rintro ⟨z,y,e⟩
    exact ⟨1,y,z,by simp,by rw [e]; ring⟩

/-- The norms form a group: products. -/
lemma normMul (z y t s : K) :
    (z^2-b*y^2)*(t^2-b*s^2) = (z*t+b*y*s)^2 - b*(z*s+y*t)^2 := by ring

/-- nt.quadratic.formulas.proof, step 1. If `(a',b) = 1`, then `(aa',b) = (a,b)`. -/
lemma mulLeft (a : K) (hd : d ≠ 0) (h : hilb d b = 1) : hilb (a*d) b = hilb a b := by
  by_cases hb : IsSquare b
  · rw [ofSquare _ hb,ofSquare _ hb]
  obtain ⟨t,s,ht⟩ := (isNorm hb).mp (hilb_one.mp h)
  apply hilbCongr
  rw [isNorm hb,isNorm hb]
  constructor
  · rintro ⟨z,y,e⟩
    refine ⟨(z*t+b*y*s)/d,(z*s+y*t)/d,?_⟩
    have p := normMul (b := b) z y t s
    rw [← e,← ht] at p
    field_simp
    linear_combination p
  · rintro ⟨z,y,e⟩
    exact ⟨_,_,by rw [e,ht]; exact normMul z y t s⟩

lemma mulRight (b : K) (hd : d ≠ 0) (h : hilb a d = 1) : hilb a (b*d) = hilb a b := by
  rw [swap,mulLeft b hd (by rw [swap,h]),swap]

/-- nt.quadratic.formulas.proof, step 1. `(a,b) = (a,-ab)`. -/
lemma twist (ha : a ≠ 0) (b : K) : hilb a b = hilb a (-(a*b)) := by
  rw [show -(a*b) = b * -a by ring]
  exact (mulRight b (neg_ne_zero.mpr ha) (negSelf a)).symm

/-- `a ∼ b`: the quotient is a square. -/
def Sim (a b : K) : Prop := IsSquare (a/b)

lemma Sim.exists (h : Sim a b) (ha : a ≠ 0) (hb : b ≠ 0) : ∃ c : K, c ≠ 0 ∧ a = b*c^2 := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_,by field_simp at hc; linear_combination hc⟩
  rintro rfl
  simp [ha,hb] at hc

lemma sim_iff_mul (hb : b ≠ 0) : Sim a b ↔ IsSquare (a*b) := by
  constructor
  · rintro ⟨c,hc⟩; exact ⟨c*b,by field_simp at hc; linear_combination b*hc⟩
  · rintro ⟨c,hc⟩; exact ⟨c/b,by field_simp; linear_combination hc⟩

lemma simLeft (h : Sim a b) (ha : a ≠ 0) (hb : b ≠ 0) (c : K) : hilb a c = hilb b c := by
  obtain ⟨d,hd,rfl⟩ := h.exists ha hb
  exact sqLeft _ _ hd

lemma simRight (h : Sim a b) (ha : a ≠ 0) (hb : b ≠ 0) (c : K) : hilb c a = hilb c b := by
  rw [swap,simLeft h ha hb,swap]

end Field

/-- For the real numbers the symbol is `-1` exactly if both arguments are negative. -/
lemma real (a b : ℝ) : hilb a b = -1 ↔ a < 0 ∧ b < 0 := by
  constructor
  · intro h
    constructor
    · by_contra n
      have s : IsSquare a := Real.isSquare_iff.mpr (not_lt.mp n)
      rw [ofSquareLeft _ s] at h; exact absurd h (by decide)
    · by_contra n
      have s : IsSquare b := Real.isSquare_iff.mpr (not_lt.mp n)
      rw [ofSquare _ s] at h; exact absurd h (by decide)
  · rintro ⟨ha',hb'⟩
    rw [hilb_neg]
    rintro ⟨x,y,z,ne,e⟩
    apply ne
    have hx : x = 0 := by
      by_contra n
      have := mul_neg_of_neg_of_pos ha' (pow_pos (abs_pos.mpr n) 2)
      rw [sq_abs] at this
      nlinarith [sq_nonneg z,mul_nonneg (neg_nonneg.mpr hb'.le) (sq_nonneg y)]
    have hy : y = 0 := by
      by_contra n
      have := mul_neg_of_neg_of_pos hb' (pow_pos (abs_pos.mpr n) 2)
      rw [sq_abs] at this
      nlinarith [sq_nonneg z,mul_nonneg (neg_nonneg.mpr ha'.le) (sq_nonneg x)]
    subst hx; subst hy
    have : z = 0 := by simpa using e
    rw [this]

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

/-- A solution over `ℚ_p` can be multiplied such that it lies in `ℤ_p` and has a unit among its coordinates. -/
lemma primitive {a b : ℚ_[p]} (h : Solvable a b) :
    ∃ x y z : ℤ_[p], (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      (z : ℚ_[p])^2 = a*(x : ℚ_[p])^2 + b*(y : ℚ_[p])^2 := by
  obtain ⟨x,y,z,ne,e⟩ := h
  let v : Fin 3 → ℚ_[p] := ![x,y,z]
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => ‖v i‖)
  have nz : v i ≠ 0 := by
    intro zero
    rw [zero,norm_zero] at hi
    have all (j) : v j = 0 := norm_le_zero_iff.mp (hi j)
    exact ne (by rw [show x = 0 from all 0,show y = 0 from all 1,show z = 0 from all 2])
  have int (j) : ‖v j/v i‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ (hi j) (norm_nonneg _)
  let w (j : Fin 3) : ℤ_[p] := ⟨v j/v i,int j⟩
  have one : IsUnit (w i) := by
    rw [show w i = 1 from Subtype.ext (div_self nz)]; exact isUnit_one
  refine ⟨w 0,w 1,w 2,?_,?_⟩
  · fin_cases i
    · exact .inl one
    · exact .inr (.inl one)
    · exact .inr (.inr one)
  · change (z/v i)^2 = a*(x/v i)^2 + b*(y/v i)^2
    field_simp; exact e

end Padic

/-- A place is a prime number or the symbol `∞`. -/
inductive Place
  | prime (p : Nat.Primes)
  | infinite

instance (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

/-- `ℚ_v`, with `ℚ_∞ = ℝ`. -/
def Place.Completion : Place → Type
  | .prime p => ℚ_[p]
  | .infinite => ℝ

noncomputable instance (v : Place) : Field v.Completion :=
  match v with
  | .prime p => inferInstanceAs (Field ℚ_[p])
  | .infinite => inferInstanceAs (Field ℝ)

instance (v : Place) : CharZero v.Completion :=
  match v with
  | .prime p => inferInstanceAs (CharZero ℚ_[p])
  | .infinite => inferInstanceAs (CharZero ℝ)

/-- The symbol `(a,b)_v` of two rational numbers at the place `v`. -/
noncomputable def symbol (v : Place) (a b : ℚ) : ℤˣ := hilb (a : v.Completion) (b : v.Completion)

lemma symbol_prime (p : Nat.Primes) (a b : ℚ) : symbol (.prime p) a b = hilb (a : ℚ_[p]) (b : ℚ_[p]) := rfl
lemma symbol_infinite (a b : ℚ) : symbol .infinite a b = hilb (a : ℝ) (b : ℝ) := rfl

end Arche.Lessons.QuadraticForms.Shared
