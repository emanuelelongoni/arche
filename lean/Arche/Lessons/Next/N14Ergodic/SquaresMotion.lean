import Arche.Lessons.Next.N14Ergodic.LeadingDigits
import Arche.Lessons.Next.N14Ergodic.Tower

open Filter Topology Finset MeasureTheory
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.SquaresMotion
open ArcsUniformly LeadingDigits Tower Arche.Lessons.Ergodic.InvariantMean

/-- `R(x,y) = (x+α, y+2x+α)`: the tower with `k = 2`, `q₂ = 2` and `β₂ = α`. -/
def motion (α : ℝ) : C(X 1, X 1) := tower α (fun _ => 2) (fun _ => α)

lemma motion_apply (α : ℝ) (x : X 1) :
    motion α x = ![x 0 + (α:S), x 1 + 2 • x 0 + (α:S)] := by
  funext i
  fin_cases i
  · rfl
  · change x 1 + (2:ℤ) • x 0 + (α:S) = x 1 + 2 • x 0 + (α:S)
    norm_cast

/-- The point `(nα, n²α)`. -/
def place (α : ℝ) (n : ℕ) : X 1 := ![((n*α : ℝ) : S), ((n^2*α : ℝ) : S)]

lemma motion_place (α : ℝ) (n : ℕ) : motion α (place α n) = place α (n+1) := by
  rw [motion_apply]
  funext i
  fin_cases i
  · change ((n*α : ℝ) : S) + (α:S) = (((n+1:ℕ)*α : ℝ) : S)
    rw [← AddCircle.coe_add]; congr 1; push_cast; ring
  · change ((n^2*α : ℝ) : S) + 2 • ((n*α : ℝ) : S) + (α:S) = (((n+1:ℕ)^2*α : ℝ) : S)
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add, ← AddCircle.coe_add]
    congr 1; push_cast; simp; ring

lemma motion_iterate (α : ℝ) (n j : ℕ) : (motion α)^[j] (place α n) = place α (j+n) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, motion_place]; congr 1; omega

lemma place_zero (α : ℝ) : place α 0 = 0 := by
  funext i; fin_cases i <;> simp [place]

lemma motion_unique {α : ℝ} (hα : Irrational α) :
    Mean (motion α) (lam 1) ∧ ∀ I, Mean (motion α) I → I = lam 1 :=
  unique hα _ _ fun _ => two_ne_zero

/-- The points `n²α` with `n = m, m+1, …` are evenly spread over the circle, for each `m`. -/
lemma squares_spread {α : ℝ} (hα : Irrational α) {J : Set S} {ℓ : ℝ} (hJ : IsArc J ℓ) (m : ℕ) :
    Tendsto (share (fun k => (((k+m:ℕ)^2*α : ℝ) : S)) J) atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨hl,hu⟩ := motion_unique hα
  obtain ⟨g₁,g₂,_,h₁,h₂,_,i₁,i₂⟩ := between hJ (half_pos (half_pos hε))
  let ev : C(X 1, S) := ⟨fun x => x 1, by fun_prop⟩
  obtain ⟨N₀,_,h⟩ := squeeze _ hl hu (B := ev ⁻¹' J) (half_pos hε) (f₁ := g₁.comp ev)
    (f₂ := g₂.comp ev) (fun x => h₁ (ev x)) (fun x => h₂ (ev x))
    (by rw [lam_coord]; exact i₁) (by rw [lam_coord]; exact i₂)
  refine ⟨N₀,fun N hN => ?_⟩
  have := h N hN (place α m)
  simp_rw [motion_iterate] at this
  rw [Real.dist_eq]
  exact lt_of_le_of_lt this (half_lt_self hε)

lemma lead_square : ∀ n ∈ Icc 1 1000, 1 ≤ lead (n^2) ∧ lead (n^2) ≤ 9 := by decide +kernel

lemma log_two : 0.30102 ≤ Real.logb 10 2 ∧ Real.logb 10 2 < 0.30103 := by
  have a := log_lower (a := 2) (b := 1) (r := 30102) (K := 100000) (by simp) (by simp) (by simp)
    (by decide +kernel)
  have b := log_upper (a := 2) (b := 1) (r := 30103) (K := 100000) (by simp) (by simp) (by simp)
    (by decide +kernel)
  norm_num at a b ⊢
  exact ⟨a,b⟩

lemma halfArc : IsArc ((fun t : ℝ => (t:S)) '' Set.Ico 0 (1/2)) (1/2) :=
  ⟨by norm_num, by norm_num, 0, Set.image_mono (by rw [zero_add]; exact Set.Ioo_subset_Ico_self),
    Set.image_mono (by rw [zero_add]; exact Set.Ico_subset_Icc_self)⟩

open Classical in
/-- ana.orbit-means.eg-squares-motion. -/
theorem squaresMotion :
    (∀ α : ℝ, Irrational α →
      -- the motion and its orbit
      (∀ x : X 1, motion α x = ![x 0 + (α:S), x 1 + 2 • x 0 + (α:S)]) ∧
      (∀ n : ℕ, motion α ![((n*α : ℝ) : S), ((n^2*α : ℝ) : S)] =
        ![(((n+1:ℕ)*α : ℝ) : S), (((n+1:ℕ)^2*α : ℝ) : S)]) ∧
      (∀ n : ℕ, (motion α)^[n] 0 = ![((n*α : ℝ) : S), ((n^2*α : ℝ) : S)]) ∧
      (∃! I, Mean (motion α) I) ∧
      -- the orbit is evenly spread over the torus, and n²α over the circle
      (∀ f : C(X 1, ℝ), Tendsto (fun N : ℕ =>
          (∑ n ∈ range N, f ![((n*α : ℝ) : S), ((n^2*α : ℝ) : S)]) / N) atTop
        (𝓝 (∫ y in {y : Fin 2 → ℝ | ∀ i, y i ∈ Set.Ioc (0:ℝ) 1}, f (fun i => (y i : S))))) ∧
      (∀ (J : Set S) (ℓ : ℝ), IsArc J ℓ →
        Tendsto (share (fun n => ((n^2*α : ℝ) : S)) J) atTop (𝓝 ℓ)) ∧
      -- a subsequence that never enters the other half
      {n : ℕ | ((n*α : ℝ) : S) ∈ (fun t : ℝ => (t:S)) '' Set.Ico 0 (1/2)}.Infinite ∧
      ∀ n ∈ {n : ℕ | ((n*α : ℝ) : S) ∈ (fun t : ℝ => (t:S)) '' Set.Ico 0 (1/2)},
        ((n*α : ℝ) : S) ∉ (fun t : ℝ => (t:S)) '' Set.Ico (1/2) 1) ∧
    -- the first digits of 2^(n²), n = 1, 2, …
    (∀ d : ℕ, 1 ≤ d → d ≤ 9 → (∀ n : ℕ, First d ((2:ℝ)^(n^2)) ↔
        ((n^2 * Real.logb 10 2 : ℝ) : S) ∈ arc d) ∧
      Tendsto (share (fun k => k+1) {n : ℕ | First d ((2:ℝ)^(n^2))}) atTop
        (𝓝 (Real.logb 10 (1+1/d)))) ∧
    (List.map (fun n => 2^(n^2)) [1,2,3,4,5] = [2,16,512,65536,33554432]) ∧
    ((Icc 1 1000).filter fun n => First 1 ((2:ℝ)^(n^2))).card = 303 ∧
    0.30102 ≤ Real.logb 10 (1+1/(1:ℕ)) ∧ Real.logb 10 (1+1/(1:ℕ)) < 0.30103 := by
  refine ⟨fun α hα => ⟨motion_apply α, motion_place α, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    by decide +kernel, ?_, ?_⟩
  · intro n
    rw [← place_zero α, motion_iterate]; rfl
  · obtain ⟨a,b⟩ := motion_unique hα
    exact ⟨_,a,b⟩
  · intro f
    obtain ⟨a,b⟩ := motion_unique hα
    have t := (uniform _ a b f).tendsto_at (place α 0)
    simp_rw [A_apply, motion_iterate] at t
    rw [show lam 1 f = _ from cube f] at t
    exact t
  · intro J ℓ hJ
    exact squares_spread hα hJ 0
  · intro fin
    -- a finite set has the share 0 in the limit, but the share is 1/2
    obtain ⟨N₀,hp,h⟩ := arcsUniformly hα halfArc (ε := 1/4) (by norm_num)
    obtain ⟨N,hN⟩ := exists_nat_gt (4*(fin.toFinset.card : ℝ))
    have b := (abs_le.mp (h (max N₀ (N+1)) (le_max_left _ _) 0)).1
    have pos : (0:ℝ) < (max N₀ (N+1) : ℕ) := by exact_mod_cast hp.trans_le (le_max_left _ _)
    have le : (N:ℝ) ≤ (max N₀ (N+1) : ℕ) := by
      exact_mod_cast (Nat.le_succ N).trans (le_max_right _ _)
    have c : share (fun k => (0:S) + ((k*α : ℝ) : S)) ((fun t : ℝ => (t:S)) '' Set.Ico 0 (1/2))
        (max N₀ (N+1)) ≤ fin.toFinset.card / (max N₀ (N+1) : ℕ) := by
      unfold share
      gcongr
      intro k hk
      rw [Set.Finite.mem_toFinset]
      have := (mem_filter.mp hk).2
      simp only [zero_add] at this
      exact this
    have d : (fin.toFinset.card : ℝ) / (max N₀ (N+1) : ℕ) < 1/4 := by
      rw [div_lt_iff₀ pos]; linarith
    linarith
  · rintro n ⟨s,hs,e⟩ ⟨t,ht,e'⟩
    have := coe_inj ⟨hs.1, hs.2.trans (by norm_num)⟩
      ⟨le_trans (by norm_num) ht.1, ht.2⟩ (e.trans e'.symm)
    linarith [hs.2, ht.1]
  · intro d h1 h9
    have pt (n : ℕ) : First d ((2:ℝ)^(n^2)) ↔ ((n^2 * Real.logb 10 2 : ℝ) : S) ∈ arc d := by
      rw [first_arc h1 h9 (by positivity), Real.logb_pow]; push_cast; rfl
    refine ⟨pt, (squares_spread irrational_log (isArc h1) 1).congr fun N => ?_⟩
    exact share_congr (fun k => (pt (k+1)).symm) N
  · have : (Icc 1 1000).filter (fun n => First 1 ((2:ℝ)^(n^2))) =
        (Icc 1 1000).filter (fun n => lead (n^2) = 1) :=
      filter_congr fun n hn => lead_iff (lead_square n hn) 1
    rw [this]
    decide +kernel
  · have := log_two
    norm_num at this ⊢
    exact this

end Arche.Lessons.Next.N14Ergodic.SquaresMotion
