import Mathlib
namespace Arche.Lessons.Packing.Six
open Real Finset
open scoped InnerProductSpace
noncomputable section

def distSq (a b : ℝ) :=
  (2*cos a - 2*cos b)^2 + (2*sin a - 2*sin b)^2

lemma chord (a b : ℝ) : 4 ≤ distSq a b ↔ cos (a-b) ≤ 1/2 := by
  rw [distSq,cos_sub]
  constructor <;> intro h <;> nlinarith [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]

lemma gap {a : ℝ} (ha : 0 ≤ a) (hc : cos a ≤ 1/2) : π/3 ≤ a := by
  by_contra! h
  have := cos_lt_cos_of_nonneg_of_le_pi ha (by linarith [pi_pos]) h
  linarith [cos_pi_div_three]

/-- x.geo.packing.six.solution, step 1 in polar coordinates at radius two. -/
theorem six (s : Finset ℝ) (angles : ∀ a ∈ s, 0 ≤ a ∧ a < 2*π)
    (sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 4 ≤ distSq a b) : s.card ≤ 6 := by
  by_contra! h
  let f := s.orderEmbOfFin (show s.card = s.card from rfl)
  have mem (i) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  have step (i j : Fin s.card) (lt : i < j) : π/3 ≤ f j - f i :=
    gap (sub_nonneg.mpr (f.strictMono lt).le)
      ((chord _ _).mp (sep _ (mem j) _ (mem i) (f.strictMono lt).ne'))
  let a : Fin s.card := ⟨0,by omega⟩
  let b : Fin s.card := ⟨6,by omega⟩
  have arc (i : Fin s.card) : i.val * (π/3) ≤ f i - f a := by
    obtain ⟨n,hn⟩ := i
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have u := ih (by omega)
      have v := step ⟨n,by omega⟩ ⟨n+1,hn⟩ (by simp)
      simp only [Nat.cast_succ] at *
      linarith
  have wrap : π/3 ≤ 2*π - (f b - f a) := by
    apply gap
    · linarith [(angles _ (mem a)).1,(angles _ (mem b)).2]
    · rw [cos_two_pi_sub]
      exact (chord _ _).mp (sep _ (mem b) _ (mem a) (f.injective.ne (by simp [a,b])))
  have u := arc b
  norm_num [b] at u wrap
  linarith [pi_pos]

lemma multiples (k : ℕ) (h : 1 ≤ k) (l : k ≤ 5) : cos (k*(π/3)) ≤ 1/2 := by
  have c := cos_pi_div_three
  have d : cos (2*(π/3)) = -(1/2) := by
    rw [show 2*(π/3) = π-π/3 by ring,cos_pi_sub,c]
  interval_cases k
  · simp
  · norm_num; linarith
  · norm_num [show (3:ℝ)*(π/3) = π by ring]
  · push_cast
    rw [show 4*(π/3) = 2*π-2*(π/3) by ring,cos_two_pi_sub,d]
    norm_num
  · push_cast
    rw [show 5*(π/3) = 2*π-π/3 by ring,cos_two_pi_sub,c]

/-- x.geo.packing.six.solution, the regular hexagon. -/
theorem hexagon (i j : Fin 6) (ne : i ≠ j) :
    4 ≤ distSq (i.val*(π/3)) (j.val*(π/3)) := by
  rw [chord]
  rcases lt_or_gt_of_ne ne with a|a
  · rw [← cos_neg,neg_sub,← sub_mul,← Nat.cast_sub (show i.val ≤ j.val by omega)]
    exact multiples _ (by omega) (by omega)
  · rw [← sub_mul,← Nat.cast_sub (show j.val ≤ i.val by omega)]
    exact multiples _ (by omega) (by omega)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- x.geo.packing.six.solution, disjoint open caps in unit directions. -/
theorem caps (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (sep : 1 ≤ ‖x-y‖) (a : cos (π/6) < ⟪x,z⟫_ℝ) (b : cos (π/6) < ⟪y,z⟫_ℝ) :
    False := by
  have p := parallelogram_law_with_norm ℝ x y
  have q := real_inner_le_norm (x+y) z
  rw [inner_add_left,hz] at q
  rw [hx,hy] at p
  rw [cos_pi_div_six] at a b
  have t : √3 < ‖x+y‖ := by linarith
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg (3:ℝ)]

def share := (∫ t in (0:ℝ)..π/6, sin t) / (∫ t in (0:ℝ)..π, sin t)

/-- x.geo.packing.six.solution, the cap area test allows exactly up to 14. -/
theorem areaTest (n : ℕ) : (n:ℝ)*share ≤ 1 ↔ n ≤ 14 := by
  rw [share,integral_sin,integral_sin,cos_zero,cos_pi,cos_pi_div_six]
  have s := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have lo : (17:ℝ)/10 < √3 := by nlinarith [sqrt_nonneg (3:ℝ)]
  have hi : √3 < (26:ℝ)/15 := by nlinarith
  constructor
  · intro h
    by_contra! hn
    have l : (15:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · intro h
    have l : (n:ℝ) ≤ 14 := by exact_mod_cast h
    have lo' : (12:ℝ)/7 < √3 := by nlinarith
    nlinarith

def dozen : Fin 12 → Fin 3 → ℤ :=
  ![![1,1,0],![1,-1,0],![-1,1,0],![-1,-1,0],
    ![1,0,1],![1,0,-1],![-1,0,1],![-1,0,-1],
    ![0,1,1],![0,1,-1],![0,-1,1],![0,-1,-1]]

/-- x.geo.packing.six.solution, unnormalized directions of squared norm two. -/
theorem twelve : (∀ i, ∑ k, dozen i k ^ 2 = 2) ∧
    ∀ i j, i ≠ j → ∑ k, (dozen i k - dozen j k)^2 ≥ 2 := by decide +kernel

/-- x.geo.packing.six.solution. Count in angular coordinates and compare
the cap-area test with the twelve explicit spatial directions. -/
theorem certificate :
    (∀ s : Finset ℝ, (∀ a ∈ s, 0 ≤ a ∧ a < 2*π) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → 4 ≤ distSq a b) → s.card ≤ 6) ∧
    (∀ i j : Fin 6, i ≠ j → 4 ≤ distSq (i.val*(π/3)) (j.val*(π/3))) ∧
    (∀ x y z : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      1 ≤ ‖x-y‖ → cos (π/6) < ⟪x,z⟫_ℝ → cos (π/6) < ⟪y,z⟫_ℝ → False) ∧
    (∀ n : ℕ, (n:ℝ)*share ≤ 1 ↔ n ≤ 14) ∧
    (∀ i, ∑ k, dozen i k ^ 2 = 2) ∧
    ∀ i j, i ≠ j → ∑ k, (dozen i k - dozen j k)^2 ≥ 2 :=
  ⟨six,hexagon,caps,areaTest,twelve⟩
end
end Arche.Lessons.Packing.Six
