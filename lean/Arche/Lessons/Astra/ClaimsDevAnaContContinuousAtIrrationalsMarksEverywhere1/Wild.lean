import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Wild

/-- Rational combinations of two independent graph vectors are dense. -/
private theorem graph (f : ℝ → ℝ) (hf : ∀ x y, f (x+y) = f x + f y)
    (a : ℝ) (ha : f a ≠ a * f 1) : Dense (Set.range fun x => (x, f x)) := by
  let F : ℝ →+ ℝ := ⟨⟨f, by simpa using (hf 0 0).symm⟩, hf⟩
  let L : ℝ × ℝ → ℝ × ℝ := fun (r,s) => (r+s*a, r*f 1+s*f a)
  have onto : Function.Surjective L := by
    rintro ⟨x,y⟩
    let s := (y-x*f 1)/(f a-a*f 1)
    have h : s*(f a-a*f 1) = y-x*f 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr ha)
    refine ⟨(x-s*a,s), Prod.ext ?_ ?_⟩
    · simp [L]
    · change (x-s*a)*f 1+s*f a = y
      linear_combination h
  have rat : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have dense := onto.denseRange.comp (rat.prodMap rat) (by unfold L; fun_prop)
  apply dense.mono
  rintro _ ⟨⟨r,s⟩,rfl⟩
  refine ⟨(r : ℝ)+s*a, Prod.ext rfl ?_⟩
  have eq := F.map_add (r • (1 : ℝ)) (s • a)
  rw [map_rat_smul, map_rat_smul] at eq
  change F ((r : ℝ) + s*a) = r*F 1 + s*F a
  simpa only [Rat.smul_def, mul_one] using eq

/-- An injective parametrization of the rational span of 1 and √2. -/
private noncomputable def plane : ℚ × ℚ →ₗ[ℚ] ℝ where
  toFun z := (z.1 : ℝ) + z.2 * Real.sqrt 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp [Rat.smul_def]; ring

private theorem independent : LinearMap.ker plane = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨r,s⟩ h
  change (r : ℝ) + s * Real.sqrt 2 = 0 at h
  by_cases hs : s = 0
  · subst s
    simp at h
    simp [h]
  · exfalso
    refine irrational_sqrt_two ⟨-r/s, ?_⟩
    push_cast
    rw [div_eq_iff (by exact_mod_cast hs : (s : ℝ) ≠ 0)]
    linarith

theorem m5 :
    (∀ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) → (∃ a, f a ≠ a * f 1) →
      Dense (Set.range fun x => (x, f x))) ∧
    (∃ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) ∧ f 1 = 1 ∧ f (Real.sqrt 2) = 0 ∧
      (∀ r s : ℚ, f (r + s * Real.sqrt 2) = r) ∧ Dense (Set.range fun x => (x, f x))) := by
  refine ⟨fun f hf ⟨a,ha⟩ => graph f hf a ha, ?_⟩
  -- Mathlib extends a basis of the image of plane to a basis of ℝ over ℚ.
  obtain ⟨g,hg⟩ := plane.exists_leftInverse_of_injective independent
  let f : ℝ → ℝ := fun x => (g x).1
  have law (x y : ℝ) : f (x+y) = f x + f y := by simp [f]
  have val (r s : ℚ) : f (r + s * Real.sqrt 2) = r := by
    have e : g (plane (r,s)) = (r,s) := DFunLike.congr_fun hg (r,s)
    change ((g (plane (r,s))).1 : ℝ) = r
    rw [e]
  have h1 : f 1 = 1 := by simpa using val 1 0
  have h2 : f (Real.sqrt 2) = 0 := by simpa using val 0 1
  refine ⟨f, law, h1, h2, val, graph f law (Real.sqrt 2) ?_⟩
  rw [h2,h1,mul_one]
  exact (by positivity : 0 < Real.sqrt 2).ne

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Wild
