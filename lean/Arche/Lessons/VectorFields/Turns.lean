import Arche.Lessons.VectorFields.SelfIntersection
import Arche.Lessons.VectorFields.WhitneyGraustein

/-! Rotation index and number of double points (`x.top.intersections.turns.solution`). -/

open Set Complex
open scoped Real
noncomputable section
namespace Arche.Lessons.VectorFields.Turns
open Rotation SelfIntersection WhitneyGraustein

/-- The pairs of different parameters in `[0,1)` with the same image, with an order. -/
def ordered (γ : ℝ → ℂ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ico (0:ℝ) 1 ∧ p.2 ∈ Ico (0:ℝ) 1 ∧ p.1 ≠ p.2 ∧ γ p.1 = γ p.2}

lemma ordered_eq (γ : ℝ → ℂ) :
    ordered γ = doublePoints γ 1 ∪ Prod.swap '' doublePoints γ 1 := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_gt_of_ne h3 with l | l
    · exact .inl ⟨h1.1, l, h2.2, h4⟩
    · exact .inr ⟨(t, s), ⟨h2.1, l, h1.2, h4.symm⟩, rfl⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨⟨a, b⟩, ⟨h1, h2, h3, h4⟩, e⟩)
    · dsimp only at h1 h2 h3 h4
      exact ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2.le, h3⟩, h2.ne, h4⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      dsimp only at h1 h2 h3 h4
      exact ⟨⟨h1.trans h2.le, h3⟩, ⟨h1, h2.trans h3⟩, h2.ne', h4.symm⟩

/-- Each pair without an order is counted twice. -/
lemma ordered_card {γ : ℝ → ℂ} (h : (doublePoints γ 1).Finite) :
    (ordered γ).ncard = 2 * (doublePoints γ 1).ncard := by
  rw [ordered_eq, Set.ncard_union_eq _ h (h.image _),
    Set.ncard_image_of_injective _ Prod.swap_injective, two_mul]
  rw [Set.disjoint_left]
  rintro ⟨s, t⟩ ⟨_, h2, _⟩ ⟨⟨a, b⟩, ⟨_, k2, _⟩, e⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact lt_asymm h2 k2

lemma at_fract {γ : ℝ → ℂ} (per : Function.Periodic γ 1) (x : ℝ) : γ (Int.fract x) = γ x := by
  have := per.sub_int_mul_eq (x := x) ⌊x⌋
  rwa [mul_one] at this

lemma fract_shift {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : Int.fract (Int.fract (x - y) + y) = x := by
  have : Int.fract (x - y) + y = x - ⌊x - y⌋ := by rw [Int.fract]; ring
  rw [this, Int.fract_sub_intCast, Int.fract_eq_self.mpr hx]

/-- *Step 1.* The set of the pairs does not depend on the starting point, up to a bijection. -/
lemma shift_bij {γ : ℝ → ℂ} (per : Function.Periodic γ 1) (t₀ : ℝ) :
    BijOn (fun p : ℝ × ℝ => (Int.fract (p.1 + t₀), Int.fract (p.2 + t₀)))
      (ordered fun t => γ (t + t₀)) (ordered γ) := by
  have mem (x : ℝ) : Int.fract x ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have inj {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
      (e : Int.fract (x + t₀) = Int.fract (y + t₀)) : x = y := by
    have h (z : ℝ) (hz : z ∈ Ico (0:ℝ) 1) : Int.fract (Int.fract (z + t₀) - t₀) = z := by
      have := fract_shift (y := -t₀) hz
      rwa [sub_neg_eq_add, ← sub_eq_add_neg] at this
    rw [← h x hx, e, h y hy]
  refine ⟨fun p hp => ⟨mem _, mem _, fun e => hp.2.2.1 (inj hp.1 hp.2.1 e), ?_⟩, ?_, ?_⟩
  · simp only [at_fract per]; exact hp.2.2.2
  · intro p hp q hq e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (inj hp.1 hq.1 e1) (inj hp.2.1 hq.2.1 e2)
  · rintro ⟨x, y⟩ ⟨hx, hy, ne, e⟩
    refine ⟨(Int.fract (x - t₀), Int.fract (y - t₀)), ⟨mem _, mem _, fun h => ne ?_, ?_⟩,
      Prod.ext (fract_shift hx) (fract_shift hy)⟩
    · rw [← fract_shift (y := t₀) hx, ← fract_shift (y := t₀) hy]
      exact congrArg (fun z => Int.fract (z + t₀)) h
    · have h (z : ℝ) (hz : z ∈ Ico (0:ℝ) 1) : γ (Int.fract (z - t₀) + t₀) = γ z := by
        rw [← at_fract per, fract_shift hz]
      exact (h x hx).trans (e.trans (h y hy).symm)

/-- x.top.intersections.turns.solution. (a) `k ≥ |m| - 1`, and `k ≥ 1` if `m = 0`, where the number
`k` of the pairs is finite. (b) There is no regular homotopy between the circle and the circle in
the opposite direction. -/
theorem turns :
    (∀ γ : ℝ → ℂ, ContDiff ℝ 1 γ → Function.Periodic γ 1 → (∀ t, deriv γ t ≠ 0) →
      (∀ s t, γ s = γ t → (¬ ∃ n : ℤ, s - t = n) → LinearIndependent ℝ ![deriv γ s, deriv γ t]) →
      ∃ m : ℤ, rot (deriv γ) 0 1 = m ∧ (doublePoints γ 1).Finite ∧
        |m| - 1 ≤ (doublePoints γ 1).ncard ∧ (m = 0 → 1 ≤ (doublePoints γ 1).ncard)) ∧
    ¬ RegularHomotopy (fun t => exp (2 * π * I * t)) (fun t => exp (-(2 * π * I * t))) := by
  constructor
  · intro γ cγ per nz trans
    obtain ⟨m, hm⟩ := (selfIntersection one_pos cγ per nz).1
    obtain ⟨t₀, _, low⟩ := (selfIntersection one_pos cγ per nz).2.2.1
    have pos := (selfIntersection one_pos cγ per nz).2.2.2 t₀ low
    -- the curve with the new starting point
    let δ (t : ℝ) := γ (t + t₀)
    have dδ : deriv δ = fun t => deriv γ (t + t₀) := funext fun t => deriv_comp_add_const _ _ _
    have cδ : ContDiff ℝ 1 δ := cγ.comp (contDiff_id.add contDiff_const)
    have pδ : Function.Periodic δ 1 := fun t => by
      simp only [δ, add_right_comm t 1, per (t + t₀)]
    have H := (selfIntersection one_pos cδ pδ (fun t => by rw [dδ]; exact nz _)).2.1
      (fun s t h1 h2 h3 h4 => by
        rw [dδ]
        refine trans _ _ h4 ?_
        rintro ⟨n, hn⟩
        have a : (-1:ℝ) < n := by linarith
        have b : (n:ℝ) < 0 := by linarith
        have : -1 < n := by exact_mod_cast a
        have : n < 0 := by exact_mod_cast b
        omega)
    have reg : ClosedRegular γ := ⟨cγ, per, nz⟩
    -- the rotation index is the same
    have same : rot (deriv δ) 0 1 = m := by
      have h := homotopy_mk (Γ := fun u t => γ (t + u * t₀)) (Γ' := fun u t => deriv γ (t + u * t₀))
        (fun u _ t => HasDerivAt.comp_add_const t _ (reg.hasDeriv _))
        (fun u _ t => by simp only [add_right_comm t 1, per (t + u * t₀)]) (fun _ _ _ => nz _)
        (cγ.continuous.comp (by fun_prop)) (reg.cont.comp (by fun_prop))
      simp only [zero_mul, add_zero, one_mul] at h
      exact (same_index h).symm.trans hm
    -- the number of the pairs is the same
    have count (f : (doublePoints δ 1).Finite) : (doublePoints γ 1).Finite ∧
        (doublePoints γ 1).ncard = (doublePoints δ 1).ncard := by
      have bij := shift_bij per t₀
      have f' : (ordered δ).Finite := by rw [ordered_eq]; exact f.union (f.image _)
      have g : (doublePoints γ 1).Finite := (bij.image_eq ▸ f'.image _ : (ordered γ).Finite).subset
        (by rw [ordered_eq]; exact subset_union_left)
      refine ⟨g, ?_⟩
      have e : (ordered γ).ncard = (ordered δ).ncard := by
        rw [← bij.image_eq]; exact bij.injOn.ncard_image
      rw [ordered_card g, ordered_card f] at e
      omega
    -- *Step 2.* the sum of `k` signs
    have bound (f : (doublePoints δ 1).Finite) : |∑ p ∈ f.toFinset,
        (SignType.sign (cross (deriv δ p.2) (deriv δ p.1)) : ℤ)| ≤ (doublePoints δ 1).ncard := by
      rw [Set.ncard_eq_toFinset_card _ f]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans
        (by simp : ∑ _p ∈ f.toFinset, (1:ℤ) ≤ _))
      rcases lt_trichotomy (cross (deriv δ p.2) (deriv δ p.1)) 0 with h | h | h <;> simp [h]
    refine ⟨m, hm, ?_⟩
    have d0 : deriv δ 0 = deriv γ t₀ := by rw [dδ]; simp
    have v0 : δ 0 = γ t₀ := by simp [δ]
    rcases pos with side | side
    · obtain ⟨f, e⟩ := H.1 (fun t => by rw [d0, v0]; exact side _)
      obtain ⟨g, k⟩ := count f
      have b := bound f
      rw [same] at e
      have e : m = 1 + ∑ p ∈ f.toFinset,
        (SignType.sign (cross (deriv δ p.2) (deriv δ p.1)) : ℤ) := by exact_mod_cast e
      rw [k]
      generalize (∑ p ∈ f.toFinset, (SignType.sign (cross (deriv δ p.2) (deriv δ p.1)) : ℤ)) = S at *
      refine ⟨g, ?_, fun h => ?_⟩ <;> rw [abs_le] at b
      · rw [sub_le_iff_le_add, abs_le]; omega
      · omega
    · obtain ⟨f, e⟩ := H.2 (fun t => by rw [d0, v0]; exact side _)
      obtain ⟨g, k⟩ := count f
      have b := bound f
      rw [same] at e
      have e : m = -1 + ∑ p ∈ f.toFinset,
        (SignType.sign (cross (deriv δ p.2) (deriv δ p.1)) : ℤ) := by exact_mod_cast e
      rw [k]
      generalize (∑ p ∈ f.toFinset, (SignType.sign (cross (deriv δ p.2) (deriv δ p.1)) : ℤ)) = S at *
      refine ⟨g, ?_, fun h => ?_⟩ <;> rw [abs_le] at b
      · rw [sub_le_iff_le_add, abs_le]; omega
      · omega
  · intro H
    have a := circle_index (m := 1) (by norm_num)
    have b := circle_index (m := -1) (by norm_num)
    have ea : (fun t : ℝ => exp (2 * π * I * (1 : ℤ) * t)) = fun t : ℝ => exp (2 * π * I * t) := by
      simp
    have eb : (fun t : ℝ => exp (2 * π * I * (-1 : ℤ) * t)) = fun t : ℝ => exp (-(2 * π * I * t)) := by
      funext t; congr 1; push_cast; ring
    rw [ea] at a
    rw [eb] at b
    have := (whitneyGraustein.1 _ _ a.1 b.1).mp H
    rw [a.2, b.2] at this
    norm_num at this

end Arche.Lessons.VectorFields.Turns
