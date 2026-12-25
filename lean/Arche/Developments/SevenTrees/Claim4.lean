import Arche.Lessons.First.G1Motions.Congruence

set_option autoImplicit false

namespace Arche.Developments.SevenTrees.Claim4

/-!
Certificate for the claim `m4` of `dev.geo.motions.isometry.seven-trees`, stated in the exercise
"One after the other".

Euclidean spaces are given as in the certificate of `geo.motions.bisector`, in any dimension. A
reflection is a map `reflect n M`, that is `P ↦ P - 2 (n · (P - M)) / (n · n) n`, with a vector
`n ≠ 0` and a point `M`. `comp l` is the composite of the maps in the list `l`.
-/

open Arche.Lessons.First.G1Motions.Bisector Arche.Lessons.First.G1Motions.Congruence

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- A reflection that sends `A` to a different point `B` is the reflection in the mirror between `A`
and `B`. -/
theorem eq_reflect {s : X → X} (hs : IsReflection s) {A B : X} (hAB : A ≠ B) (h : s A = B) :
    s = reflect (B -ᵥ A) (midpoint ℝ A B) := by
  obtain ⟨n, M, hn, rfl⟩ := hs
  have h0 := inner_self_ne hn
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -(2 * (⟪n, A -ᵥ M⟫ / ⟪n, n⟫)) := ⟨_, rfl⟩
  have hB : B -ᵥ A = c • n := by rw [← h, reflect, vadd_vsub, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, vsub_eq_zero_iff_eq] at hB
    exact hAB hB.symm
  -- the midpoint is on the mirror of `s`
  have hM : ⟪n, midpoint ℝ A B -ᵥ M⟫ = 0 := by
    have h1 : midpoint ℝ A B -ᵥ M = (1 / 2 * c) • n + (A -ᵥ M) := by
      rw [← vsub_add_vsub_cancel (midpoint ℝ A B) A M, midpoint_vsub_left, hB, smul_smul]
      norm_num
    rw [h1, inner_add_right, inner_smul_right, hc]
    field_simp
    ring
  funext R
  have h2 : ⟪n, R -ᵥ M⟫ = ⟪n, R -ᵥ midpoint ℝ A B⟫ := by
    rw [← vsub_add_vsub_cancel R (midpoint ℝ A B) M, inner_add_right, hM, add_zero]
  rw [reflect, reflect, h2, hB, smul_smul, real_inner_smul_left, real_inner_smul_left,
    inner_smul_right]
  congr 2
  field_simp

/-- For `A ≠ B` there is exactly one reflection that sends `A` to `B`. It also sends `B` to `A`, and
it fixes exactly the points that are as far from `A` as from `B`. -/
theorem mirror_between {A B : X} (hAB : A ≠ B) :
    ∃ s : X → X, (IsReflection s ∧ s A = B ∧ s B = A) ∧
      (∀ s' : X → X, IsReflection s' → s' A = B → s' = s) ∧
      Isometry s ∧ ∀ P, s P = P ↔ dist P A = dist P B := by
  obtain ⟨-, -, -, hiso, hinv, hfix, hs⟩ := bisector.1 A B hAB
  refine ⟨_, ⟨⟨_, _, vsub_ne_zero.2 hAB.symm, rfl⟩, hs, ?_⟩, fun s' h1 h2 => eq_reflect h1 hAB h2,
    hiso, fun P => (hfix P).trans (dist_eq_iff A B P).symm⟩
  have h := congrFun hinv A
  rwa [Function.comp_apply, hs] at h

/-- The claim `m4`. -/
theorem certificate (m : ℕ) (P Q : Fin m → X)
    (h : ∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) :
    -- the step: let `g` be an isometry with `g(P_i) = Q_i` for `i < k`, and let `g(P_k) ≠ Q_k`
    (∀ (g : X → X) (k : Fin m), Isometry g → (∀ i < k, g (P i) = Q i) → g (P k) ≠ Q k →
      -- there is exactly one reflection that exchanges `g(P_k)` and `Q_k`
      (∃! s : X → X, IsReflection s ∧ s (g (P k)) = Q k ∧ s (Q k) = g (P k)) ∧
      ∀ s : X → X, IsReflection s → s (g (P k)) = Q k → s (Q k) = g (P k) →
        -- each `Q_i` with `i < k` is as far from `g(P_k)` as from `Q_k`, and `s` fixes it
        (∀ i < k, dist (Q i) (g (P k)) = dist (Q i) (Q k) ∧ s (Q i) = Q i) ∧
        -- the isometry `s ∘ g` puts one point more in place
        Isometry (s ∘ g) ∧ ∀ i ≤ k, (s ∘ g) (P i) = Q i) ∧
    -- the conclusion: a composite of at most `m` reflections, which is an isometry, sends each
    -- `P_i` to `Q_i`
    ∃ l : List (X → X), l.length ≤ m ∧ (∀ s ∈ l, IsReflection s) ∧ Isometry (comp l) ∧
      ∀ i, comp l (P i) = Q i := by
  refine ⟨fun g k hg hk hne => ?_, ?_⟩
  · obtain ⟨s, hs, huniq, hiso, hfix⟩ := mirror_between hne
    refine ⟨⟨s, hs, fun s' h' => huniq s' h'.1 h'.2.1⟩, fun s' h1 h2 _ => ?_⟩
    obtain rfl := huniq s' h1 h2
    have hd : ∀ i < k, dist (Q i) (g (P k)) = dist (Q i) (Q k) := fun i hi => by
      rw [← h i k, ← hg.dist_eq (P i) (P k), hk i hi]
    refine ⟨fun i hi => ⟨hd i hi, (hfix _).2 (hd i hi)⟩, hiso.comp hg, fun i hi => ?_⟩
    rcases hi.lt_or_eq with hi | rfl
    · rw [Function.comp_apply, hk i hi]
      exact (hfix _).2 (hd i hi)
    · exact h2
  · obtain ⟨f, hf, hfP⟩ := exists_product h
    have hiso := hf.isometry
    obtain ⟨l, hl, hr, rfl⟩ := hf
    exact ⟨l, hl, hr, hiso, hfP⟩

end Arche.Developments.SevenTrees.Claim4
