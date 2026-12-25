import Mathlib
import Arche.Lessons.Places.Approximation
import Arche.Lessons.QuadraticForms.Quaternary

/-! nt.places.even-sets.proof: the sets of places where some conic `z² = ax² + by²` fails are the finite sets
with an even number of elements. -/

namespace Arche.Lessons.Places.EvenSets
open QuadraticForms QuadraticForms.Shared Approximation Arche.Lessons.Padic

/-- `S(a,b)`: the places where `z² = ax² + by²` has only the solution `(0,0,0)`. -/
def failing (a b : ℚ) : Set Place := {v | ¬ Solvable (a : v.Completion) b}

lemma mem_failing {a b : ℚ} {v : Place} : v ∈ failing a b ↔ symbol v a b = -1 := hilb_neg.symm

/-- Step 1. `S(a,b)` is finite and has an even number of elements. -/
theorem even {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : (failing a b).Finite ∧ Even (failing a b).ncard := by
  obtain ⟨fin,prod⟩ := Product.product.1 a b ha hb
  have eq : failing a b = {v | symbol v a b ≠ 1} := by
    ext v; rw [mem_failing]; exact Int.units_ne_iff_eq_neg.symm
  have fin' : (failing a b).Finite := eq ▸ fin
  refine ⟨fin',?_⟩
  -- the product of all signs is `(-1)` to the number of elements
  rw [finprod_eq_prod_of_mulSupport_subset (s := fin'.toFinset) _ (by
      rw [fin'.coe_toFinset,eq]; exact fun v hv => hv),
    Finset.prod_congr rfl fun v hv => mem_failing.mp (fin'.mem_toFinset.mp hv),Finset.prod_const,
    ← Set.ncard_eq_toFinset_card _ fin'] at prod
  rcases Nat.even_or_odd (failing a b).ncard with h | h
  · exact h
  · rw [h.neg_one_pow] at prod; exact absurd prod (by decide)

/-- Near to a number that is not a square there are only such numbers: `-1` in `ℝ` and `p` in `ℚ_p`. -/
lemma nonsquareNear (v : Place) : ∃ (x : v.Completion) (ε : ℝ), 0 < ε ∧
    ∀ r : ℚ, abv v ((r : v.Completion)-x) < ε → ¬ IsSquare (r : v.Completion) := by
  cases v with
  | infinite =>
    refine ⟨(-1 : ℝ),1,one_pos,fun r h s => ?_⟩
    have h' : |(r : ℝ)-(-1)| < 1 := h
    have : (0 : ℝ) ≤ r := Real.isSquare_iff.mp s
    linarith [(abs_lt.mp h').2]
  | prime p =>
    have pp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
    refine ⟨((p : ℕ) : ℚ_[p]),‖((p : ℕ) : ℚ_[p])‖,norm_pos_iff.mpr (by exact_mod_cast p.2.ne_zero),fun r h s => ?_⟩
    have h' : ‖(r : ℚ_[p])-((p : ℕ) : ℚ_[p])‖ < ‖((p : ℕ) : ℚ_[p])‖ := h
    -- `|a|_p = 1/p`
    have size : ‖(r : ℚ_[p])‖ = ((p : ℕ) : ℝ)^(-1 : ℤ) := by
      have := Padic.add_eq_max_of_ne h'.ne
      rw [sub_add_cancel,max_eq_right h'.le,Padic.norm_p] at this
      rw [this,zpow_neg_one]
    obtain ⟨c,hc⟩ : IsSquare (r : ℚ_[p]) := s
    have c0 : c ≠ 0 := by
      rintro rfl
      rw [hc,mul_zero,norm_zero] at size
      exact (zpow_pos (by linarith) _).ne size
    rw [hc,norm_mul,Padic.norm_eq_zpow_neg_valuation c0,← zpow_add₀ (by linarith)] at size
    have := zpow_right_injective₀ (by linarith) pp.ne' size
    omega

/-- Step 2. A rational number `a ≠ 0` that is not a square at the places of a finite set. -/
theorem chooseA {S : Set Place} (fin : S.Finite) : ∃ a : ℚ, a ≠ 0 ∧ ∀ v ∈ S, ¬ IsSquare (a : v.Completion) := by
  choose x ε pos near using nonsquareNear
  rcases S.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
  · exact ⟨1,one_ne_zero,fun v hv => absurd hv (Set.notMem_empty v)⟩
  obtain ⟨m,-,hm⟩ := fin.toFinset.exists_min_image ε ⟨w,fin.mem_toFinset.mpr hw⟩
  obtain ⟨a,ha⟩ := approximation fin.toFinset x (pos m)
  have non (v) (hv : v ∈ S) : ¬ IsSquare (a : v.Completion) :=
    near v a ((ha v (fin.mem_toFinset.mpr hv)).trans_le (hm v (fin.mem_toFinset.mpr hv)))
  refine ⟨a,?_,non⟩
  rintro rfl
  exact non w hw (by rw [Rat.cast_zero]; exact IsSquare.zero)

/-- Step 3. Prescribed signs `(a,b_v)_v`. -/
lemma chooseLocal {S : Set Place} {a : ℚ} (ha : a ≠ 0) (non : ∀ v ∈ S, ¬ IsSquare (a : v.Completion)) (v : Place) :
    ∃ b : v.Completion, b ≠ 0 ∧ (hilb (a : v.Completion) b = -1 ↔ v ∈ S) := by
  by_cases hv : v ∈ S
  · obtain ⟨b,hb,e⟩ := (Formulas.formulas.2.2 v).2 a (Rat.cast_ne_zero.mpr ha) (non v hv)
    exact ⟨b,hb,by simp [e,hv]⟩
  · refine ⟨1,one_ne_zero,?_⟩
    rw [ofSquare _ IsSquare.one]
    exact ⟨fun h => absurd h (by decide),fun h => absurd h hv⟩

/-- Steps 3 to 5. A finite set with an even number of elements is some `S(a,b)`. -/
theorem realise {S : Set Place} (fin : S.Finite) (ev : Even S.ncard) :
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ S = failing a b := by
  classical
  obtain ⟨a,ha,non⟩ := chooseA fin
  -- the primes of `Σ`: those of `S`, the prime two and those with `|a|_p ≠ 1`
  obtain ⟨T,two,unit⟩ := Quaternary.badPrimes ![a] (by simpa using ha)
  have finP : {p : Nat.Primes | Place.prime p ∈ S}.Finite :=
    fin.preimage fun _ _ _ _ h => Place.prime.inj h
  let P := T ∪ finP.toFinset
  choose b hb sgn using chooseLocal ha non
  -- step 4: the number `b = ℓm`
  obtain ⟨l,m,m0,off,sim,simR⟩ := Quaternary.chooseValue P (fun p => b (.prime p)) (fun p => hb _) (s := b .infinite) (hb _)
  let B : ℚ := (l : ℕ)*m
  have B0 : B ≠ 0 := mul_ne_zero (by exact_mod_cast l.2.ne_zero) m0
  -- step 5: at the places of `Σ` the symbol is the prescribed one
  have atInf : symbol .infinite a B = -1 ↔ Place.infinite ∈ S := by
    rw [← sgn .infinite]
    have := simRight simR (Rat.cast_ne_zero.mpr B0) (hb .infinite) (a : ℝ)
    exact Eq.congr_left this
  have atP (p) (hp : p ∈ P) : symbol (.prime p) a B = -1 ↔ Place.prime p ∈ S := by
    rw [← sgn (.prime p)]
    have := simRight (sim p hp) (Rat.cast_ne_zero.mpr B0) (hb (.prime p)) (a : ℚ_[p])
    exact Eq.congr_left this
  -- at the other primes except `ℓ` both numbers are units
  have other (p) (hp : p ∉ P) (hl : p ≠ l) : symbol (.prime p) a B = 1 := by
    have pT : p ∉ T := fun h => hp (Finset.mem_union_left _ h)
    refine Product.unitPlace p (fun e => pT ?_) (by simpa using unit p pT 0) ?_
    · rw [show p = Product.two from Subtype.ext e]; exact two
    · rw [Rat.cast_mul,norm_mul,off p hp,Product.normOne p l hl,one_mul]
  have outside (p) (hp : p ∉ P) : Place.prime p ∉ S := fun h =>
    hp (Finset.mem_union_right _ (finP.mem_toFinset.mpr h))
  have agree (v) (hv : v ≠ .prime l) : v ∈ S ↔ v ∈ failing a B := by
    rw [mem_failing]
    cases v with
    | infinite => exact atInf.symm
    | prime p =>
      by_cases hp : p ∈ P
      · exact (atP p hp).symm
      · rw [other p hp fun e => hv (by rw [e])]
        exact ⟨fun h => absurd h (outside p hp),fun h => absurd h (by decide)⟩
  refine ⟨a,B,ha,B0,?_⟩
  -- only `ℓ` is left, and the product formula settles its sign
  by_cases hl : l ∈ P
  · ext v
    by_cases hv : v = .prime l
    · rw [hv,mem_failing]; exact (atP l hl).symm
    · exact agree v hv
  have lS := outside l hl
  have lF : Place.prime l ∉ failing a B := by
    intro h
    have e : failing a B = insert (.prime l) S := by
      ext v
      by_cases hv : v = .prime l
      · rw [hv]; exact ⟨fun _ => Set.mem_insert _ _,fun _ => h⟩
      · rw [Set.mem_insert_iff,agree v hv]; tauto
    have odd := (even ha B0).2
    rw [e,Set.ncard_insert_of_notMem lS fin] at odd
    exact (Nat.not_even_iff_odd.mpr ev.add_one) odd
  ext v
  by_cases hv : v = .prime l
  · rw [hv]; exact ⟨fun h => absurd h lS,fun h => absurd h lF⟩
  · exact agree v hv

/-- nt.places.even-sets.proof: a set of places is the set where some conic fails exactly if it is finite and has an
even number of elements. -/
theorem evenSets (S : Set Place) :
    (∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ S = {v : Place | ¬ ∃ x y z : v.Completion, (x,y,z) ≠ (0,0,0) ∧ z^2 = a*x^2+b*y^2}) ↔
      S.Finite ∧ Even S.ncard := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩; exact even ha hb
  · rintro ⟨fin,ev⟩; exact realise fin ev

end Arche.Lessons.Places.EvenSets
