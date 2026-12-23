import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.BeckFiala

variable {V : Type*} [Fintype V] {m : ℕ} (S : Fin m → Finset V)

/-- The elements whose colours are strictly between `-1` and `1`. -/
def free (c : V → ℝ) : Finset V := univ.filter fun v => |c v| < 1

/-- A set is active if more than `t` of its colours can still change. -/
def Active (t : ℕ) (c : V → ℝ) (i : Fin m) : Prop := t < (S i ∩ free c).card

/-- There are fewer active sets than free elements, by counting the pairs. -/
lemma fewActive (t : ℕ) (hS : ∀ v, (univ.filter fun i => v ∈ S i).card ≤ t) (c : V → ℝ)
    (hF : (free c).Nonempty) : (univ.filter (Active S t c)).card < (free c).card := by
  set I := univ.filter (Active S t c)
  rcases I.eq_empty_or_nonempty with h | h
  · rw [h, card_empty]; exact card_pos.mpr hF
  have pairs : ∑ i ∈ I, (S i ∩ free c).card = ∑ v ∈ free c, (I.filter fun i => v ∈ S i).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter]
    refine sum_congr (by ext; simp [and_comm]) fun _ _ => rfl
  have upper : ∑ v ∈ free c, (I.filter fun i => v ∈ S i).card ≤ (free c).card * t := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v _ =>
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hS v)
  have lower : I.card * t < ∑ i ∈ I, (S i ∩ free c).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty h fun i hi => (mem_filter.mp hi).2
  exact lt_of_mul_lt_mul_right (lower.trans_le (pairs.trans_le upper)) (Nat.zero_le t)

/-- A nonzero direction on the free elements that keeps the sums of the active sets. -/
lemma direction (t : ℕ) (hS : ∀ v, (univ.filter fun i => v ∈ S i).card ≤ t) (c : V → ℝ)
    (hF : (free c).Nonempty) :
    ∃ u : V → ℝ, (∃ v, u v ≠ 0) ∧ (∀ v ∉ free c, u v = 0) ∧
      ∀ i, Active S t c i → ∑ v ∈ S i, u v = 0 := by
  let I := univ.filter (Active S t c)
  let extend (w : free c → ℝ) (v : V) : ℝ := if h : v ∈ free c then w ⟨v, h⟩ else 0
  let f : (free c → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun w i => ∑ v ∈ S i.1, extend w v
      map_add' := fun w w' => by
        funext i
        simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun v _ => by simp only [extend]; split_ifs <;> simp
      map_smul' := fun a w => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
        exact sum_congr rfl fun v _ => by simp only [extend]; split_ifs <;> simp }
  have : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa using fewActive S t hS c hF)
  obtain ⟨w, hw, h0⟩ := (Submodule.ne_bot_iff _).mp this
  obtain ⟨v, hv⟩ := Function.ne_iff.mp h0
  refine ⟨extend w, ⟨v.1, by simpa [extend] using hv⟩, fun v hv => by simp [extend, hv], ?_⟩
  intro i hi
  exact congrFun (LinearMap.mem_ker.mp hw) ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

/-- Step 1. One move along the direction, up to the largest `λ` for which all values stay in
`[-1, 1]`. -/
lemma step1 (t : ℕ) (hS : ∀ v, (univ.filter fun i => v ∈ S i).card ≤ t) (c : V → ℝ)
    (hc : ∀ v, |c v| ≤ 1) (hF : (free c).Nonempty)
    (h0 : ∀ i, Active S t c i → ∑ v ∈ S i, c v = 0) :
    ∃ c' : V → ℝ, (∀ v, |c' v| ≤ 1) ∧ (∀ v ∉ free c, c' v = c v) ∧ free c' ⊂ free c ∧
      ∀ i, Active S t c i → ∑ v ∈ S i, c' v = 0 := by
  obtain ⟨u, ⟨v₀, hv₀⟩, hu, hsum⟩ := direction S t hS c hF
  -- the value of `λ` at which the colour of `v` becomes extreme
  let stop (v : V) : ℝ := (1 - c v * (u v / |u v|)) / |u v|
  obtain ⟨v₁, h₁, hmin⟩ := exists_min_image (univ.filter fun v => u v ≠ 0) stop
    ⟨v₀, by simp [hv₀]⟩
  have hu₁ : u v₁ ≠ 0 := (mem_filter.mp h₁).2
  have F₁ : v₁ ∈ free c := by by_contra h; exact hu₁ (hu v₁ h)
  set l := stop v₁ with hl
  have side (v : V) (hv : u v ≠ 0) : u v / |u v| = 1 ∧ 0 < u v ∨ u v / |u v| = -1 ∧ u v < 0 := by
    rcases lt_or_gt_of_ne hv with h | h
    · right; rw [abs_of_neg h, div_neg, div_self hv]; exact ⟨rfl, h⟩
    · left; rw [abs_of_pos h, div_self hv]; exact ⟨rfl, h⟩
  have l0 : 0 < l := by
    have := abs_lt.mp (mem_filter.mp F₁).2
    refine div_pos ?_ (abs_pos.mpr hu₁)
    rcases side v₁ hu₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [this.1, this.2]
  have bound (v : V) : |c v + l * u v| ≤ 1 := by
    by_cases hv : u v = 0
    · rw [hv, mul_zero, add_zero]; exact hc v
    have h := hmin v (by simp [hv])
    have b := abs_le.mp (hc v)
    simp only [stop] at h
    rw [le_div_iff₀ (abs_pos.mpr hv)] at h
    rw [abs_le]
    rcases side v hv with ⟨e, p⟩ | ⟨e, p⟩
    · rw [e, abs_of_pos p] at h
      have := mul_pos l0 p
      constructor <;> linarith [b.1, b.2]
    · rw [e, abs_of_neg p] at h
      have := mul_neg_of_pos_of_neg l0 p
      constructor <;> linarith [b.1, b.2]
  have extreme : |c v₁ + l * u v₁| = 1 := by
    have h : l * |u v₁| = 1 - c v₁ * (u v₁ / |u v₁|) := by
      rw [hl]; exact div_mul_cancel₀ _ (abs_pos.mpr hu₁).ne'
    rcases side v₁ hu₁ with ⟨e, p⟩ | ⟨e, p⟩
    · rw [e, abs_of_pos p] at h
      rw [show c v₁ + l * u v₁ = 1 by linarith, abs_one]
    · rw [e, abs_of_neg p] at h
      rw [show c v₁ + l * u v₁ = -1 by linarith, abs_neg, abs_one]
  have same v (hv : v ∉ free c) : c v + l * u v = c v := by rw [hu v hv, mul_zero, add_zero]
  refine ⟨fun v => c v + l * u v, bound, same, ?_, fun i hi => ?_⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun e => ?_⟩
    · by_contra h
      have := (mem_filter.mp hv).2
      beta_reduce at this
      rw [same v h] at this
      exact h (mem_filter.mpr ⟨mem_univ _, this⟩)
    · have := (mem_filter.mp (e ▸ F₁)).2
      beta_reduce at this
      rw [extreme] at this
      exact lt_irrefl _ this
  · rw [sum_add_distrib, ← mul_sum, h0 i hi, hsum i hi, mul_zero, add_zero]

/-- What is kept in the process: the sum of an active set is `0`, and for each other set there is
a moment `d` at which its sum was `0`, at most `t` of its colours were free, and after which only
these have changed. -/
def Kept (t : ℕ) (c : V → ℝ) (i : Fin m) : Prop :=
  (Active S t c i ∧ ∑ v ∈ S i, c v = 0) ∨
  ∃ d : V → ℝ, ∑ v ∈ S i, d v = 0 ∧ (S i ∩ free d).card ≤ t ∧ ∀ v ∉ free d, c v = d v ∧ |d v| = 1

/-- Step 2, the repetition until no colour is free. -/
lemma process (t : ℕ) (hS : ∀ v, (univ.filter fun i => v ∈ S i).card ≤ t) (n : ℕ) :
    ∀ c : V → ℝ, (free c).card = n → (∀ v, |c v| ≤ 1) → (∀ i, Kept S t c i) →
      ∃ c' : V → ℝ, free c' = ∅ ∧ (∀ v, |c' v| ≤ 1) ∧ ∀ i, Kept S t c' i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hn hc hk
  rcases (free c).eq_empty_or_nonempty with h | h
  · exact ⟨c, h, hc, hk⟩
  have h0 i (hi : Active S t c i) : ∑ v ∈ S i, c v = 0 := by
    rcases hk i with h | ⟨d, _, hd, he⟩
    · exact h.2
    · exfalso
      refine absurd (lt_of_lt_of_le hi (card_le_card (inter_subset_inter_left ?_))) (not_lt.mpr hd)
      intro v hv
      by_contra h
      have := (mem_filter.mp hv).2
      rw [(he v h).1, (he v h).2] at this
      exact lt_irrefl _ this
  obtain ⟨c', b, same, less, hs⟩ := step1 S t hS c hc h h0
  refine ih _ (hn ▸ card_lt_card less) c' rfl b fun i => ?_
  rcases hk i with h | ⟨d, h1, h2, h3⟩
  · by_cases a : Active S t c' i
    · exact Or.inl ⟨a, hs i h.1⟩
    · refine Or.inr ⟨c', hs i h.1, not_lt.mp a, fun v hv => ⟨rfl, ?_⟩⟩
      exact le_antisymm (b v) (not_lt.mp fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩))
  · refine Or.inr ⟨d, h1, h2, fun v hv => ⟨?_, (h3 v hv).2⟩⟩
    rw [same v, (h3 v hv).1]
    intro h
    have := (mem_filter.mp h).2
    rw [(h3 v hv).1, (h3 v hv).2] at this
    exact lt_irrefl _ this

/-- comb.probabilistic.beck-fiala.proof. -/
theorem beckFiala (t : ℕ) (ht : 1 ≤ t) (hS : ∀ v, (univ.filter fun i => v ∈ S i).card ≤ t) :
    ∃ c : V → ℤ, (∀ v, c v = 1 ∨ c v = -1) ∧ ∀ i, |∑ v ∈ S i, c v| ≤ 2 * t - 1 := by
  obtain ⟨c, hF, hc, hk⟩ := process S t hS _ (fun _ => 0) rfl (by simp) (by
    intro i
    by_cases a : Active S t (fun _ => 0) i
    · exact Or.inl ⟨a, by simp⟩
    · exact Or.inr ⟨fun _ => 0, by simp, not_lt.mp a, fun v hv => absurd (by simp [free]) hv⟩)
  have one v : |c v| = 1 := by
    refine le_antisymm (hc v) (not_lt.mp fun h => ?_)
    have : v ∈ free c := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [hF] at this
  let z (v : V) : ℤ := if c v = 1 then 1 else -1
  have hz v : (z v : ℝ) = c v := by
    simp only [z]
    split_ifs with h
    · simp [h]
    · have := (abs_eq (zero_le_one' ℝ)).mp (one v)
      simp [this.resolve_left h]
  refine ⟨z, fun v => by simp only [z]; split_ifs <;> simp, fun i => ?_⟩
  have key : |∑ v ∈ S i, c v| < 2 * t := by
    have t0 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    rcases hk i with ⟨a, _⟩ | ⟨d, h1, h2, h3⟩
    · simp [Active, hF] at a
    have diff : ∑ v ∈ S i, c v = ∑ v ∈ S i ∩ free d, (c v - d v) := by
      have : ∑ v ∈ S i, c v = ∑ v ∈ S i, (c v - d v) := by rw [sum_sub_distrib, h1, sub_zero]
      rw [this]
      refine (sum_subset inter_subset_left fun v hv hn => ?_).symm
      have : v ∉ free d := fun h => hn (mem_inter.mpr ⟨hv, h⟩)
      rw [(h3 v this).1, sub_self]
    rw [diff]
    rcases (S i ∩ free d).eq_empty_or_nonempty with h | h
    · rw [h, sum_empty, abs_zero]; linarith
    · calc |∑ v ∈ S i ∩ free d, (c v - d v)| ≤ ∑ v ∈ S i ∩ free d, |c v - d v| :=
            abs_sum_le_sum_abs _ _
        _ < ∑ _v ∈ S i ∩ free d, (2 : ℝ) := by
            refine sum_lt_sum_of_nonempty h fun v hv => ?_
            have a := abs_lt.mp (mem_filter.mp (mem_inter.mp hv).2).2
            have b := abs_le.mp (hc v)
            rw [abs_lt]
            constructor <;> linarith [a.1, a.2, b.1, b.2]
        _ = (S i ∩ free d).card * 2 := by simp
        _ ≤ 2 * t := by
            have : ((S i ∩ free d).card : ℝ) ≤ t := by exact_mod_cast h2
            linarith
  have : |∑ v ∈ S i, z v| < 2 * t := by
    have e : ((|∑ v ∈ S i, z v| : ℤ) : ℝ) = |∑ v ∈ S i, c v| := by
      push_cast; simp_rw [hz]
    rw [← e] at key
    exact_mod_cast key
  omega

end Arche.Lessons.Probabilistic.BeckFiala
