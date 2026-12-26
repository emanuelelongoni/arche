import Arche.Lessons.CircleMaps.Continuity

namespace Arche.Lessons.Astra.TopCircle3.Five
open Arche.Lessons.CircleMaps.Shared Arche.Lessons.CircleMaps.Continuity
noncomputable section

/-- Linear interpolation as a small positive slope plus seven clipped ramps. -/
private def arc (x : ℝ) : ℝ :=
  41/100 + x/100 +
    (899 / 100) * min (1 / 100) (max 0 (x - 0 / 100)) +
    (1183 / 1700) * min (17 / 100) (max 0 (x - 1 / 100)) +
    (1477 / 2300) * min (23 / 100) (max 0 (x - 18 / 100)) +
    (2391 / 900) * min (9 / 100) (max 0 (x - 41 / 100)) +
    (88 / 1200) * min (12 / 100) (max 0 (x - 50 / 100)) +
    (1585 / 1500) * min (15 / 100) (max 0 (x - 62 / 100)) +
    (2277 / 2300) * min (23 / 100) (max 0 (x - 77 / 100))

private lemma increasing : StrictMono arc := by
  intro x y h
  unfold arc
  iterate 7
    refine add_lt_add_of_lt_of_le ?_ ?_
    swap
    · gcongr
  gcongr

private lemma ends : arc 1 = arc 0 + 1 := by norm_num [arc, min_def, max_def]

private def exampleLift : Lift :=
  Lift.of (fun x => x + (arc (Int.fract x) - Int.fract x))
    (by
      have c : ContinuousOn (fun x => arc x - x) (Set.Icc (0:ℝ) 1) := by
        unfold arc
        fun_prop
      exact continuous_id.add (c.comp_fract'' (by simp [ends])))
    (by
      intro x y h
      have f := Int.floor_mono h.le
      rcases f.eq_or_lt with he|hl
      · have d : Int.fract x < Int.fract y := by unfold Int.fract; rw [he]; linarith
        have b := increasing d
        dsimp
        unfold Int.fract at *
        rw [he] at *
        linarith
      · have ht : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hl
        have u := increasing (Int.fract_lt_one x)
        have v := increasing.monotone (Int.fract_nonneg y)
        dsimp
        linarith [ends, Int.fract_add_floor x, Int.fract_add_floor y])
    (fun x => by rw [Int.fract_add_one]; ring)

private lemma at_arc {x : ℝ} (l : 0 ≤ x) (r : x < 1) : exampleLift x = arc x := by
  change x + (arc (Int.fract x) - Int.fract x) = arc x
  rw [Int.fract_eq_self.mpr ⟨l,r⟩]; ring

def Measures (F : Lift) : Prop :=
  F 0 = 0.41 ∧ F^[2] 0 = 0.77 ∧ F^[3] 0 = 1.18 ∧ F^[4] 0 = 1.62 ∧ F^[5] 0 = 2.02

private lemma bounds (F : Lift) (x : ℝ) (q : ℕ) (hq : 1 ≤ q) (p : ℤ) :
    (x + p ≤ F^[q] x → p / (q:ℝ) ≤ F.rho) ∧
    (F^[q] x ≤ x + p → F.rho ≤ p / (q:ℝ)) := by
  have b := fractions F q p hq
  exact ⟨fun h => le_of_not_gt fun e => h.not_gt (b.2.mp e x),
    fun h => le_of_not_gt fun e => h.not_gt (b.1.mp e x)⟩

private lemma witness : Measures exampleLift ∧ exampleLift.rho = 1/2 := by
  have e0 : exampleLift 0.00 = 0.41 := by
    rw [at_arc (by norm_num) (by norm_num)]
    norm_num [arc, min_def, max_def]
  have e1 : exampleLift 0.01 = 0.50 := by
    rw [at_arc (by norm_num) (by norm_num)]
    norm_num [arc, min_def, max_def]
  have e2 : exampleLift 0.18 = 0.62 := by
    rw [at_arc (by norm_num) (by norm_num)]
    norm_num [arc, min_def, max_def]
  have e3 : exampleLift 0.41 = 0.77 := by
    rw [at_arc (by norm_num) (by norm_num)]
    norm_num [arc, min_def, max_def]
  have e4 : exampleLift 0.50 = 1.01 := by
    rw [at_arc (by norm_num) (by norm_num)]
    norm_num [arc, min_def, max_def]
  have e5 : exampleLift 0.62 = 1.02 := by
    rw [at_arc (by norm_num) (by norm_num)]
    norm_num [arc, min_def, max_def]
  have e6 : exampleLift 0.77 = 1.18 := by
    rw [at_arc (by norm_num) (by norm_num)]
    norm_num [arc, min_def, max_def]
  have a : exampleLift 1.18 = 1.62 := by
    rw [show (1.18:ℝ) = 0.18 + 1 by norm_num, Lift.map_add_one, e2]; norm_num
  have b : exampleLift 1.62 = 2.02 := by
    rw [show (1.62:ℝ) = 0.62 + 1 by norm_num, Lift.map_add_one, e5]; norm_num
  constructor
  · rw [show (0.00:ℝ) = 0 by norm_num] at e0
    simp [Measures, Function.iterate_succ_apply', e0, e3, e6, a, b]
  · have c := bounds exampleLift 0.01 2 (by decide) 1
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e1, e4] at c
    norm_num at c
    exact le_antisymm c.2 c.1

theorem five_steps :
    (∀ F : Lift, Measures F → 2/5 ≤ F.rho ∧ F.rho ≤ 1/2) ∧
    (∃ F : Lift, Measures F ∧ F.rho = 1/2) ∧
    (∀ (F : Lift) (n : ℕ), 1 ≤ n → ∀ p : ℤ, (p:ℝ) ≤ F^[n] 0 → F^[n] 0 < (p:ℝ)+1 →
      (p:ℝ)/n ≤ F.rho ∧ F.rho ≤ ((p:ℝ)+1)/n ∧ ((p:ℝ)+1)/n - (p:ℝ)/n = 1/n) ∧
    (∀ F : Lift, |F.rho - (⌊F^[1000] 0⌋ : ℝ)/1000| ≤ 1/1000) := by
  have enclosure (F : Lift) (n : ℕ) (hn : 1 ≤ n) (p : ℤ)
      (l : (p:ℝ) ≤ F^[n] 0) (u : F^[n] 0 < (p:ℝ)+1) :
      (p:ℝ)/n ≤ F.rho ∧ F.rho ≤ ((p:ℝ)+1)/n ∧ ((p:ℝ)+1)/n - (p:ℝ)/n = 1/n := by
    refine ⟨(bounds F 0 n hn p).1 (by simpa using l), ?_, by ring⟩
    simpa using (bounds F 0 n hn (p+1)).2 (by push_cast; linarith)
  refine ⟨?_, ⟨exampleLift,witness⟩, enclosure, ?_⟩
  · rintro F ⟨_,h₂,_,_,h₅⟩
    have l := (bounds F 0 5 (by decide) 2).1 (by rw [h₅]; norm_num)
    have u := (bounds F 0 2 (by decide) 1).2 (by rw [h₂]; norm_num)
    exact ⟨by simpa using l, by simpa using u⟩
  · intro F
    have general (n : ℕ) (hn : 1 ≤ n) : |F.rho - (⌊F^[n] 0⌋ : ℝ)/n| ≤ 1/n := by
      have c := enclosure F n hn ⌊F^[n] 0⌋ (Int.floor_le (F^[n] 0)) (Int.lt_floor_add_one (F^[n] 0))
      rw [abs_le]
      constructor <;> linarith
    exact general 1000 (by decide)

end
end Arche.Lessons.Astra.TopCircle3.Five
