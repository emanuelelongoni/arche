import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The set `T` of logic.real.positivstellensatz -/

namespace Arche.Lessons.RealClosed.ProductSums

variable {A : Type*} [CommRing A] {m : ℕ}

/-- The set `T` of all sums `∑ s_e g₁^{e₁} ⋯ g_m^{e_m}` over `e ∈ {0,1}^m`, where each `s_e` is a sum of
squares. -/
def T (g : Fin m → A) : Set A := {t | ∃ s : (Fin m → Fin 2) → A, (∀ e, IsSumSq (s e)) ∧
  t = ∑ e, s e * ∏ i, g i ^ (e i : ℕ)}

variable (g : Fin m → A)

lemma T_add {a b : A} (ha : a ∈ T g) (hb : b ∈ T g) : a + b ∈ T g := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  exact ⟨fun e => s e + t e, fun e => (hs e).add (ht e), by
    simp only [add_mul, Finset.sum_add_distrib]⟩

lemma T_sum {ι : Type*} (J : Finset ι) (a : ι → A) (h : ∀ i ∈ J, a i ∈ T g) : ∑ i ∈ J, a i ∈ T g := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => .zero, by simp⟩
  | insert i J hi ih =>
    rw [Finset.sum_insert hi]
    exact T_add g (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

lemma T_term {s : A} (hs : IsSumSq s) (e : Fin m → Fin 2) : s * ∏ i, g i ^ (e i : ℕ) ∈ T g := by
  classical
  refine ⟨fun e' => if e' = e then s else 0, fun e' => ?_, by simp⟩
  dsimp only
  split_ifs
  exacts [hs, .zero]

/-- `g^e g^{e'}` is `g^{e + e'}`, with the exponents modulo `2`, times a square. -/
lemma T_mul {a b : A} (ha : a ∈ T g) (hb : b ∈ T g) : a * b ∈ T g := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  rw [Finset.sum_mul_sum]
  refine T_sum g _ _ fun e _ => T_sum g _ _ fun e' _ => ?_
  have key : (∏ i, g i ^ (e i : ℕ)) * ∏ i, g i ^ (e' i : ℕ) =
      (∏ i, g i ^ (((e i : ℕ) + e' i) / 2)) * (∏ i, g i ^ (((e i : ℕ) + e' i) / 2)) *
        ∏ i, g i ^ ((e + e') i : ℕ) := by
    simp only [← Finset.prod_mul_distrib, ← pow_add]
    refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
    rw [Pi.add_apply, Fin.val_add]
    omega
  have : s e * (∏ i, g i ^ (e i : ℕ)) * (t e' * ∏ i, g i ^ (e' i : ℕ)) =
      s e * t e' * ((∏ i, g i ^ (((e i : ℕ) + e' i) / 2)) * ∏ i, g i ^ (((e i : ℕ) + e' i) / 2)) *
        ∏ i, g i ^ ((e + e') i : ℕ) := by
    linear_combination s e * t e' * key
  rw [this]
  exact T_term g (((hs e).mul (ht e')).mul (.mul_self _)) _

lemma T_of_isSumSq {s : A} (hs : IsSumSq s) : s ∈ T g := by
  simpa using T_term g hs 0

lemma T_sq (a : A) : a ^ 2 ∈ T g := T_of_isSumSq g (by rw [sq]; exact .mul_self a)

lemma T_mem (i : Fin m) : g i ∈ T g := by
  classical
  have := T_term g (.mul_self 1) (Pi.single i 1)
  rwa [Finset.prod_eq_single i (by
    intro j _ hj; rw [Pi.single_eq_of_ne hj]; simp) (by simp), Pi.single_eq_same, mul_one, one_mul,
    Fin.val_one, pow_one] at this

/-- `T` lies in each set that is closed under both operations and contains the squares and the `gᵢ`. -/
lemma T_subset {Q : Set A} (hadd : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q) (hmul : ∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q)
    (hsq : ∀ a, a * a ∈ Q) (hg : ∀ i, g i ∈ Q) : T g ⊆ Q := by
  classical
  have h0 : (0 : A) ∈ Q := by simpa using hsq 0
  have h1 : (1 : A) ∈ Q := by simpa using hsq 1
  have hsum : ∀ s, IsSumSq s → s ∈ Q := fun s hs => by
    induction hs with
    | zero => exact h0
    | sq_add a _ ih => exact hadd _ (hsq a) _ ih
  rintro _ ⟨s, hs, rfl⟩
  refine Finset.sum_induction _ (· ∈ Q) (fun a b ha hb => hadd a ha b hb) h0 fun e _ =>
    hmul _ (hsum _ (hs e)) _ ?_
  refine Finset.prod_induction _ (· ∈ Q) (fun a b ha hb => hmul a ha b hb) h1 fun i _ => ?_
  generalize e i = k
  fin_cases k
  · simpa using h1
  · simpa using hg i

/-- With one more `h` the elements have the form `q + p h`. -/
lemma T_cons {h t : A} (ht : t ∈ T (Fin.cons h g : Fin (m + 1) → A)) :
    ∃ q ∈ T g, ∃ p ∈ T g, t = q + p * h := by
  refine T_subset (Q := {t | ∃ q ∈ T g, ∃ p ∈ T g, t = q + p * h}) _ ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨q, hq, p, hp, rfl⟩ _ ⟨q', hq', p', hp', rfl⟩
    exact ⟨q + q', T_add g hq hq', p + p', T_add g hp hp', by ring⟩
  · rintro _ ⟨q, hq, p, hp, rfl⟩ _ ⟨q', hq', p', hp', rfl⟩
    exact ⟨q * q' + h ^ 2 * (p * p'), T_add g (T_mul g hq hq') (T_mul g (T_sq g h) (T_mul g hp hp')),
      q * p' + q' * p, T_add g (T_mul g hq hp') (T_mul g hq' hp), by ring⟩
  · exact fun a => ⟨a * a, T_of_isSumSq g (.mul_self a), 0, T_of_isSumSq g .zero, by ring⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨0, T_of_isSumSq g .zero, 1, by simpa using T_sq g 1, by simp⟩
    · exact ⟨g i, T_mem g i, 0, T_of_isSumSq g .zero, by simp⟩

end Arche.Lessons.RealClosed.ProductSums
