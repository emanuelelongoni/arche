import Arche.Lessons.Next.N2Sums.Coins
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Four friends with coins, of whom two are not neighbours. The friends `1, 2, 3, 4` are written
`0, 1, 2, 3`, so `0` and `1` are the two who do not know each other. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Sums.MissingEdge

open Matrix Coins

/-- All are neighbours, except that the first two are not. -/
def G : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ (i.val < 2 ∧ j.val < 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 k.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ (i.val < 2 ∧ j.val < 2)))

/-! ### Step 1: the matrix and its diagonal form -/

/-- The matrix of the four moves. -/
def M : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 0, -1, -1; 0, 2, -1, -1; -1, -1, 3, -1; -1, -1, -1, 3]

/-- The row `x` is the move in which the friend `x` takes one coin from each neighbour. -/
lemma take_eq_M : take G = M := by
  change (take G : Fin 4 → Fin 4 → ℤ) = fun i j => M i j
  decide

/-- The group `ℤ⁴` divided by the rows. -/
abbrev H : Type := (Fin 4 → ℤ) ⧸ moves G

/-- Add the first three rows to the last one. -/
def P₁ : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 1, 1, 1, 1]
/-- Add the first three columns to the last one. -/
def Q₁ : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 1; 0, 1, 0, 1; 0, 0, 1, 1; 0, 0, 0, 1]

/-- The last row and the last column become zero. -/
lemma step₁ : P₁ * M * Q₁ = !![2, 0, -1, 0; 0, 2, -1, 0; -1, -1, 3, 0; 0, 0, 0, 0] := by decide

/-- Subtract the first row from the second, and add three times the first row to the third. -/
def P₂ : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; -1, 1, 0, 0; 3, 0, 1, 0; 0, 0, 0, 1]

lemma step₂ : P₂ * (P₁ * M * Q₁) = !![2, 0, -1, 0; -2, 2, 0, 0; 5, -1, 0, 0; 0, 0, 0, 0] := by
  rw [step₁]; decide

/-- Add twice the third column to the first one. -/
def Q₂ : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, 0; 2, 0, 1, 0; 0, 0, 0, 1]

/-- The entry `-1` clears the first row. -/
lemma step₃ : P₂ * (P₁ * M * Q₁) * Q₂ =
    !![0, 0, -1, 0; -2, 2, 0, 0; 5, -1, 0, 0; 0, 0, 0, 0] := by rw [step₂]; decide

/-- Add twice the row `(5, -1)` to the row `(-2, 2)`. -/
def P₃ : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 2, 0; 0, 0, 1, 0; 0, 0, 0, 1]

lemma step₄ : P₃ * (P₂ * (P₁ * M * Q₁) * Q₂) =
    !![0, 0, -1, 0; 8, 0, 0, 0; 5, -1, 0, 0; 0, 0, 0, 0] := by rw [step₃]; decide

/-- Add five times the second column to the first one. -/
def Q₃ : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 5, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The entry `-1` clears the row `(5, -1)`. -/
lemma step₅ : P₃ * (P₂ * (P₁ * M * Q₁) * Q₂) * Q₃ =
    !![0, 0, -1, 0; 8, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 0] := by rw [step₄]; decide

/-- The signs and the order of the rows. -/
def P₄ : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
/-- The order of the columns. -/
def Q₄ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1]

/-- The diagonal form is `1, 1, 8, 0`. -/
lemma diagonal_form : P₄ * (P₃ * (P₂ * (P₁ * M * Q₁) * Q₂) * Q₃) * Q₄ =
    diagonal fun i => ((![1, 1, 8, 0] i : ℕ) : ℤ) := by rw [step₅]; decide

lemma unit_P : IsUnit (P₄ * P₃ * P₂ * P₁).det := by
  have : (P₄ * P₃ * P₂ * P₁).det = -1 := by decide
  rw [this]; exact isUnit_one.neg

lemma unit_Q : IsUnit (Q₁ * Q₂ * Q₃ * Q₄).det := by
  have : (Q₁ * Q₂ * Q₃ * Q₄).det = -1 := by decide
  rw [this]; exact isUnit_one.neg

/-- The factors `ℤ/1` may be left out, and `ℤ/0` is `ℤ`. -/
def dropOnes : ((i : Fin 4) → ZMod (![1, 1, 8, 0] i)) ≃+ ZMod 8 × ℤ where
  toFun z := (z 2, z 3)
  invFun w := Fin.cons (0 : ZMod 1) (Fin.cons (0 : ZMod 1) (Fin.cons (w.1 : ZMod 8)
    (Fin.cons (w.2 : ZMod 0) finZeroElim)))
  left_inv z := by
    funext i
    fin_cases i
    · exact Subsingleton.elim (α := ZMod 1) _ _
    · exact Subsingleton.elim (α := ZMod 1) _ _
    · rfl
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Part (a): the group is isomorphic to `ℤ/8 × ℤ`. -/
theorem group : Nonempty (H ≃+ ZMod 8 × ℤ) := by
  have h : P₄ * P₃ * P₂ * P₁ * M * (Q₁ * Q₂ * Q₃ * Q₄) =
      diagonal fun i => ((![1, 1, 8, 0] i : ℕ) : ℤ) := by
    rw [← diagonal_form]; simp only [mul_assoc]
  obtain ⟨e⟩ := from_diagonal M _ _ unit_P unit_Q _ h
  have : moves G = rows M := by rw [moves, take_eq_M]; rfl
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq this).trans (e.trans dropOnes)⟩

/-! ### Step 2: what no move changes -/

/-- `f(c₁, c₂, c₃, c₄) = c₁ + 5 c₂ + 2 c₃` modulo `8`. -/
def f : (Fin 4 → ℤ) →+ ZMod 8 where
  toFun c := ((c 0 + 5 * c 1 + 2 * c 2 : ℤ) : ZMod 8)
  map_zero' := by simp
  map_add' c d := by simp only [Pi.add_apply]; push_cast; ring

lemma f_apply (c : Fin 4 → ℤ) : f c = ((c 0 + 5 * c 1 + 2 * c 2 : ℤ) : ZMod 8) := rfl

/-- The integers `c₁ + 5 c₂ + 2 c₃` on the four rows are `0, 8, 0, -8`. -/
lemma values : (fun x => M x 0 + 5 * M x 1 + 2 * M x 2) = ![0, 8, 0, -8] := by decide

lemma f_take (x : Fin 4) : f (take G x) = 0 := by
  rw [f_apply, take_eq_M, show M x 0 + 5 * M x 1 + 2 * M x 2 = _ from congrFun values x]
  revert x; decide

/-- `f` and the total together. -/
def both : (Fin 4 → ℤ) →+ ZMod 8 × ℤ := f.prod (total (m := 3))

lemma moves_le_ker : moves G ≤ both.ker := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨x, rfl⟩
  exact Prod.ext (f_take x) (total_take G x)

/-- The homomorphism that `f` and the total induce on the group of Step 1. -/
def induced : H →+ ZMod 8 × ℤ := QuotientAddGroup.lift _ both moves_le_ker

lemma both_first : both ![1, 0, 0, -1] = (1, 0) := by decide
lemma both_second : both ![0, 0, 0, 1] = (0, 1) := by decide

lemma both_surjective : Function.Surjective both := by
  rintro ⟨a, b⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  refine ⟨k • ![1, 0, 0, -1] + b • ![0, 0, 0, 1], ?_⟩
  rw [map_add, map_zsmul, map_zsmul, both_first, both_second]
  simp

/-- The total, as a homomorphism on the group. -/
def tot : H →+ ℤ := (AddMonoidHom.snd _ _).comp induced

/-- In `ℤ/8 × ℤ` the elements of finite order are the pairs `(a, 0)`. -/
lemma finite_order (w : ZMod 8 × ℤ) : IsOfFinAddOrder w ↔ w.2 = 0 := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨n, hn, h⟩
    have : n • w.2 = 0 := congrArg Prod.snd h
    simpa [hn.ne'] using this
  · intro h
    refine ⟨8, by norm_num, Prod.ext ?_ ?_⟩
    · change 8 • w.1 = 0
      generalize w.1 = a
      revert a; decide
    · change 8 • w.2 = 0
      rw [h]; rfl

/-- The classes with the total `0` are exactly those of finite order. -/
lemma tot_eq_zero (x : H) : tot x = 0 ↔ IsOfFinAddOrder x := by
  obtain ⟨e⟩ := group
  -- the total, read on `ℤ/8 × ℤ`, is a multiple of the second coordinate
  let t : ZMod 8 × ℤ →+ ℤ := tot.comp e.symm.toAddMonoidHom
  have torsion (a : ZMod 8) : t (a, 0) = 0 := by
    have h : t (8 • ((a, 0) : ZMod 8 × ℤ)) = 0 := by
      have : 8 • ((a, 0) : ZMod 8 × ℤ) = 0 := by revert a; decide
      rw [this, map_zero]
    rw [map_nsmul] at h
    simpa using h
  have formula (w : ZMod 8 × ℤ) : t w = w.2 * t (0, 1) := by
    have : w = (w.1, 0) + w.2 • ((0, 1) : ZMod 8 × ℤ) := by ext <;> simp
    conv_lhs => rw [this, map_add, torsion, zero_add, map_zsmul, smul_eq_mul]
  -- it is not zero on every element
  have ne : t (0, 1) ≠ 0 := by
    intro h
    have h1 : tot (QuotientAddGroup.mk ![0, 0, 0, 1] : H) = 1 := congrArg Prod.snd both_second
    have h2 : tot (QuotientAddGroup.mk ![0, 0, 0, 1] : H) = t (e (QuotientAddGroup.mk ![0, 0, 0, 1])) := by
      simp [t]
    rw [h2, formula, h, mul_zero] at h1
    exact zero_ne_one h1
  have h : tot x = (e x).2 * t (0, 1) := by rw [← formula]; simp [t]
  rw [h, mul_eq_zero, or_iff_left ne, ← finite_order]
  exact Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective

/-- The kernel is trivial. -/
theorem induced_injective : Function.Injective induced := by
  obtain ⟨e⟩ := group
  -- on the eight elements of finite order
  let h : ZMod 8 →+ ZMod 8 := (AddMonoidHom.fst _ _).comp (induced.comp
    (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)))
  have second (x : H) (hx : tot x = 0) : e x = ((e x).1, 0) := by
    have := (finite_order (e x)).mp (e.toAddMonoidHom.isOfFinAddOrder ((tot_eq_zero x).mp hx))
    exact Prod.ext rfl this
  have value (x : H) (hx : tot x = 0) : h (e x).1 = (induced x).1 := by
    change (induced (e.symm ((e x).1, 0))).1 = _
    rw [← second x hx, e.symm_apply_apply]
  -- the class of `(1, 0, 0, -1)` has the total `0` and goes to `(1, 0)`
  let g : H := QuotientAddGroup.mk ![1, 0, 0, -1]
  have hg : induced g = (1, 0) := both_first
  have h1 : h (e g).1 = 1 := by rw [value g (congrArg Prod.snd hg), hg]
  have onto : Function.Surjective h := by
    intro a
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨k • (e g).1, by rw [map_zsmul, h1]; simp⟩
  have inj : Function.Injective h := Finite.injective_iff_surjective.mpr onto
  -- an element of the kernel has the total `0`
  rw [injective_iff_map_eq_zero]
  intro x hx
  have tx : tot x = 0 := congrArg Prod.snd hx
  have : (e x).1 = 0 := inj (by rw [value x tx, hx, map_zero]; rfl)
  apply e.injective
  rw [second x tx, this, map_zero]; rfl

/-- Two positions can be changed into each other exactly if they have the same total and the same
`f`. -/
theorem leads_iff_same (p q : Fin 4 → ℤ) :
    Leads G p q ↔ ∑ x, p x = ∑ x, q x ∧ f p = f q := by
  have h : q - p ∈ moves G ↔ both (q - p) = 0 := by
    rw [← QuotientAddGroup.eq_zero_iff, ← map_eq_zero_iff induced induced_injective]; rfl
  rw [leads_iff, h, map_sub, sub_eq_zero, eq_comm, Prod.ext_iff, and_comm]; rfl

/-! ### Step 3: the pairs -/

/-- The values at one coin. -/
def v : Fin 4 → ℤ := ![1, 5, 2, 0]

/-- The friend `i` has `c` coins and the others have none. -/
abbrev has (i : Fin 4) (c : ℤ) : Fin 4 → ℤ := Pi.single i c

lemma f_has (i : Fin 4) (c : ℤ) : f (has i c) = ((c * v i : ℤ) : ZMod 8) := by
  rw [f_apply]
  congr 1
  fin_cases i <;> simp [v, mul_comm]

/-- `c` coins can be handed over exactly if `c` times the difference of the values is divisible by
`8`. -/
lemma hand (i j : Fin 4) (c : ℤ) : Leads G (has i c) (has j c) ↔ (8 : ℤ) ∣ c * (v j - v i) := by
  rw [leads_iff_same, f_has, f_has, ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub]
  simp

/-- `x.grp.sums.missing-edge.solution`. The friends `1, 2, 3, 4` are written `0, 1, 2, 3`. -/
theorem missingEdge :
    -- (a) the matrix of the moves, its diagonal form, and the group
    take G = !![2, 0, -1, -1; 0, 2, -1, -1; -1, -1, 3, -1; -1, -1, -1, 3] ∧
    (∃ P Q : Matrix (Fin 4) (Fin 4) ℤ, IsUnit P.det ∧ IsUnit Q.det ∧
      P * of (take G) * Q = diagonal ![1, 1, 8, 0]) ∧
    Nonempty (((Fin 4 → ℤ) ⧸ AddSubgroup.closure (Set.range (take G))) ≃+ ZMod 8 × ℤ) ∧
    -- the classes of the positions
    (∀ p q : Fin 4 → ℤ, Leads G p q ↔ ∑ x, p x = ∑ x, q x ∧
      p 0 + 5 * p 1 + 2 * p 2 ≡ q 0 + 5 * q 1 + 2 * q 2 [ZMOD 8]) ∧
    -- (b) the pairs
    ∀ c : ℤ, 1 ≤ c →
      (∀ i j : Fin 4, i ≠ j → i < 2 → j < 2 → (Leads G (has i c) (has j c) ↔ 2 ∣ c)) ∧
      (∀ i j : Fin 4, i ≠ j → 2 ≤ i → 2 ≤ j → (Leads G (has i c) (has j c) ↔ 4 ∣ c)) ∧
      ∀ i j : Fin 4, (i < 2 ∧ 2 ≤ j ∨ 2 ≤ i ∧ j < 2) → (Leads G (has i c) (has j c) ↔ 8 ∣ c) := by
  refine ⟨take_eq_M, ⟨P₄ * P₃ * P₂ * P₁, Q₁ * Q₂ * Q₃ * Q₄, unit_P, unit_Q, ?_⟩, group,
    fun p q => ?_, fun c _ => ⟨?_, ?_, ?_⟩⟩
  · rw [take_eq_M]
    have h := diagonal_form
    simp only [mul_assoc] at h ⊢
    refine h.trans ?_
    decide
  · rw [leads_iff_same, f_apply, f_apply, ZMod.intCast_eq_intCast_iff]; rfl
  all_goals
    intro i j
    rw [hand]
    fin_cases i <;> fin_cases j <;> simp [v] <;> omega

end Arche.Lessons.Next.N2Sums.MissingEdge
