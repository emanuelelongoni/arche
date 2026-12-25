import Arche.Lessons.First.W5Linearise.Symmetric

set_option autoImplicit false

/-!
Certificate for the claim `m7` of `dev.ana.linearise.symmetric.four-corners`, stated in the problem
"The diagonal knows everything".
-/

namespace Arche.Developments.FourCorners.Claim7

open Filter Topology Arche.Lessons.First.W5Linearise

/-- For any bilinear map the right side is the mean of `B(h, k)` and `B(k, h)`. -/
theorem mean {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (h k : V) :
    (1 / 2 : ℝ) • (B (h + k) (h + k) - B h h - B k k) = (1 / 2 : ℝ) • (B h k + B k h) := by
  congr 1
  simp only [map_add, LinearMap.add_apply]
  abel

theorem polar {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (s : ∀ h k, B h k = B k h) (h k : V) :
    B h k = (1 / 2 : ℝ) • (B (h + k) (h + k) - B h h - B k k) := by
  rw [mean, s k h, ← two_smul ℝ, smul_smul]
  norm_num

section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set V} {f : V → W} {Df : V → V →L[ℝ] W} {a : V} {B : V →L[ℝ] V →L[ℝ] W}

/-- The first derivative along a line, near `t = 0`. -/
theorem first (hU : IsOpen U) (ha : a ∈ U) (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x) (v : V) :
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => f (a + t • v)) (Df (a + t • v) v) t := by
  have c : ContinuousAt (fun t : ℝ => a + t • v) 0 := by fun_prop
  filter_upwards [c.eventually_mem (hU.mem_nhds (by simpa using ha))] with t ht
  refine (hf _ ht).comp_hasDerivAt t ?_
  simpa using ((hasDerivAt_id t).smul_const v).const_add a

/-- The second derivative along a line at `t = 0`. -/
theorem second (hU : IsOpen U) (ha : a ∈ U) (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x)
    (hB : HasFDerivAt Df B a) (v : V) :
    HasDerivAt (deriv fun t : ℝ => f (a + t • v)) (B v v) 0 := by
  have l : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hB' : HasFDerivAt Df B (a + (0 : ℝ) • v) := by simpa using hB
  have h := (ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hB'.comp_hasDerivAt (0 : ℝ) l)
  refine HasDerivAt.congr_of_eventuallyEq h ?_
  filter_upwards [first hU ha hf v] with t ht using ht.deriv

end

/-- The claim `m7`. -/
theorem certificate :
    (∀ (V W : Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
      (B : V →ₗ[ℝ] V →ₗ[ℝ] W),
      -- part 1: a symmetric bilinear map is known from its diagonal
      ((∀ h k, B h k = B k h) →
        ∀ h k, B h k = (1 / 2 : ℝ) • (B (h + k) (h + k) - B h h - B k k)) ∧
      -- part 3: for any bilinear map the right side is the mean of `B(h, k)` and `B(k, h)`
      ∀ h k, (1 / 2 : ℝ) • (B (h + k) (h + k) - B h h - B k k) =
        (1 / 2 : ℝ) • (B h k + B k h)) ∧
    -- part 3: a bilinear map on the plane that is 0 on the diagonal and is not 0, and for which the
    -- formula of part 1 fails
    (∃ B : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →ₗ[ℝ] ℝ, (∀ h k, B h k = h.1 * k.2 - h.2 * k.1) ∧
      (∀ v, B v v = 0) ∧ B ≠ 0 ∧
      ∃ h k, B h k ≠ (1 / 2 : ℝ) • (B (h + k) (h + k) - B h h - B k k)) ∧
    -- part 2: under the assumptions of the theorem
    (∀ (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] (U : Set V) (f : V → W) (Df : V → V →L[ℝ] W) (a : V)
      (B : V →L[ℝ] V →L[ℝ] W),
      IsOpen U → a ∈ U → (∀ x ∈ U, HasFDerivAt f (Df x) x) → HasFDerivAt Df B a →
      -- `u(t) = f(a + tv)` has the derivative `Df(a + tv) v` for all small `t`, and `u''(0) = B(v, v)`
      (∀ v, (∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => f (a + t • v)) (Df (a + t • v) v) t) ∧
        HasDerivAt (deriv fun t : ℝ => f (a + t • v)) (B v v) 0) ∧
      -- so three lines through `a` give `B(h, k)`
      ∀ h k, B h k = (1 / 2 : ℝ) • (deriv (deriv fun t : ℝ => f (a + t • (h + k))) 0 -
        deriv (deriv fun t : ℝ => f (a + t • h)) 0 - deriv (deriv fun t : ℝ => f (a + t • k)) 0)) := by
  refine ⟨fun V W _ _ _ _ B => ⟨polar B, mean B⟩, ?_, ?_⟩
  · refine ⟨LinearMap.mk₂ ℝ (fun h k : ℝ × ℝ => h.1 * k.2 - h.2 * k.1) ?_ ?_ ?_ ?_,
      fun h k => rfl, fun v => ?_, fun h => ?_, (1, 0), (0, 1), ?_⟩
    · intro a b c; simp only [Prod.fst_add, Prod.snd_add]; ring
    · intro c a b; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    · intro a b c; simp only [Prod.fst_add, Prod.snd_add]; ring
    · intro c a b; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    · simp only [LinearMap.mk₂_apply]; ring
    · have := LinearMap.congr_fun₂ h (1, 0) (0, 1)
      norm_num [LinearMap.mk₂_apply] at this
    · norm_num [LinearMap.mk₂_apply]
  · intro V W _ _ _ _ U f Df a B hU ha hf hB
    refine ⟨fun v => ⟨first hU ha hf v, second hU ha hf hB v⟩, fun h k => ?_⟩
    rw [(second hU ha hf hB _).deriv, (second hU ha hf hB _).deriv, (second hU ha hf hB _).deriv]
    have sym := (Symmetric.symmetric hU ha hf hB).1
    have m : B (h + k) (h + k) - B h h - B k k = (2 : ℝ) • B h k := by
      simp only [map_add, add_apply]
      rw [sym k h, two_smul]
      abel
    rw [m, smul_smul]
    norm_num

end Arche.Developments.FourCorners.Claim7
