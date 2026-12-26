import Arche.Lessons.Next.N4Mapping.NeverOpposite

/-!
Three uses of the shorter arc: maps that miss a point, maps without a fixed point, and maps from a
finite set.
-/

namespace Arche.Lessons.Next.N4Mapping.MissedPoint
open Set unitInterval
open NeverOpposite (Sphere Kind homotopic_of_never_opposite)

variable {n : ℕ}

/-- Step 1: a map that misses the point `q` is never opposite to the constant map `-q`. -/
theorem missed {X : Type*} [TopologicalSpace X] (f : C(X, Sphere n))
    (hf : ¬ Function.Surjective f) : ∃ c : Sphere n, f.Homotopic (.const X c) := by
  simp only [Function.Surjective, not_forall, not_exists] at hf
  obtain ⟨q, hq⟩ := hf
  exact ⟨-q, homotopic_of_never_opposite _ _ fun x => by simpa using hq x⟩

/-- The map `x ↦ -x` of the sphere. -/
noncomputable def antipode (n : ℕ) : C(Sphere n, Sphere n) := ⟨fun x => -x, continuous_neg⟩

/-- Step 2: a map without a fixed point is never opposite to `x ↦ -x`. -/
theorem no_fixed (f : C(Sphere n, Sphere n)) (hf : ∀ x, f x ≠ x) : f.Homotopic (antipode n) :=
  homotopic_of_never_opposite _ _ fun x => by simpa [antipode] using hf x

section
variable {K Y : Type*} [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace Y]

/-- Step 3: on a discrete space a homotopy is a choice of a path for each point. -/
theorem homotopic_iff (f g : C(K, Y)) : f.Homotopic g ↔ ∀ x, Joined (f x) (g x) := by
  constructor
  · rintro ⟨H⟩ x
    exact ⟨{ toFun := fun t => H (t, x), continuous_toFun := by fun_prop,
             source' := H.map_zero_left x, target' := H.map_one_left x }⟩
  · intro h
    let γ (x : K) : Path (f x) (g x) := (h x).somePath
    exact ⟨{ toFun := fun z => γ z.2 z.1
             continuous_toFun := continuous_prod_of_discrete_right.mpr fun x => (γ x).continuous
             map_zero_left := fun x => (γ x).source
             map_one_left := fun x => (γ x).target }⟩
end

/-- A basis vector as a point of the sphere. -/
noncomputable def basis (i : Fin (n + 1)) : Sphere n :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- The sphere for `n = 0` consists of the points `1` and `-1`. -/
theorem sphere_zero (p : Sphere 0) : p = basis 0 ∨ p = -basis 0 := by
  have h := NeverOpposite.norm_one p
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Real.norm_eq_abs, sq_abs] at h
  rcases sq_eq_one_iff.mp h with h | h
  · left; ext i; fin_cases i; simpa [basis] using h
  · right; ext i; fin_cases i; simpa [basis] using h

theorem basis_ne_neg (i j : Fin (n + 1)) : (basis i : Sphere n) ≠ -basis j := by
  intro h
  have := congrArg (fun p : Sphere n => (p : EuclideanSpace ℝ (Fin (n + 1))) i) h
  by_cases e : i = j
  · subst e
    have one : ((basis i : Sphere n) : EuclideanSpace ℝ (Fin (n + 1))) i = 1 := by simp [basis]
    rw [coe_neg_sphere, PiLp.neg_apply, one] at this
    norm_num at this
  · simp [basis, e] at this

theorem card_sphere_zero : Nat.card (Sphere 0) = 2 :=
  Nat.card_eq_two_iff.mpr ⟨basis 0, -basis 0, basis_ne_neg 0 0,
    eq_univ_of_forall fun p => sphere_zero p⟩

/-- For `n = 0` the topology is discrete. -/
theorem discrete_sphere_zero : DiscreteTopology (Sphere 0) := by
  have : Finite (Sphere 0) := Nat.finite_of_card_ne_zero (by rw [card_sphere_zero]; norm_num)
  infer_instance

/-- For `n = 0` paths are constant. -/
theorem joined_zero (p q : Sphere 0) : Joined p q ↔ p = q := by
  have := discrete_sphere_zero
  refine ⟨fun ⟨γ⟩ => ?_, fun e => e ▸ .refl p⟩
  simpa using γ.continuous.isConst_of_preconnectedSpace 0 1

/-- Two points that are not opposite are joined: part (a) for constant maps. -/
theorem joined_of_ne_neg {p q : Sphere n} (h : p ≠ -q) : Joined p q :=
  (homotopic_iff (.const Unit p) (.const Unit q)).mp
    (homotopic_of_never_opposite _ _ fun _ => h) ()

/-- For `n ≥ 1` any two points are joined, if necessary by a third point. -/
theorem joined (hn : 1 ≤ n) (p q : Sphere n) : Joined p q := by
  by_cases h : p = -q
  · obtain ⟨r, h1, h2⟩ : ∃ r : Sphere n, r ≠ p ∧ r ≠ -p := by
      -- one of two basis vectors is neither `p` nor `-p`
      obtain ⟨i, j, hij⟩ : ∃ i j : Fin (n + 1), i ≠ j :=
        ⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
      have ne : (basis i : Sphere n) ≠ basis j := fun e => by
        have := congrArg (fun p : Sphere n => (p : EuclideanSpace ℝ (Fin (n + 1))) i) e
        simp [basis, hij] at this
      by_cases c : basis i ≠ p ∧ basis i ≠ -p
      · exact ⟨_, c⟩
      · refine ⟨basis j, fun e => ?_, fun e => ?_⟩
        · subst e; exact c ⟨ne, basis_ne_neg i j⟩
        · obtain rfl : p = -basis j := by rw [e, neg_neg]
          exact c ⟨basis_ne_neg i j, by rwa [neg_neg]⟩
    refine (joined_of_ne_neg (p := p) (q := r) fun e => h2 (by rw [e, neg_neg])).trans
      (joined_of_ne_neg fun e => h1 (by rw [e, h]))
  · exact joined_of_ne_neg h

/-- Certifies `x.top.mapping.missed-point.solution`. -/
theorem solution :
    (∀ (n : ℕ) (X : Type*) [TopologicalSpace X] (f : C(X, Sphere n)),
      ¬ Function.Surjective f → ∃ c : Sphere n, f.Homotopic (.const X c)) ∧
    (∀ (n : ℕ) (f : C(Sphere n, Sphere n)), (∀ x, f x ≠ x) → f.Homotopic (antipode n)) ∧
    ∀ (K : Type*) [TopologicalSpace K] [DiscreteTopology K] [Finite K] [Nonempty K],
      Nat.card (Kind K (Sphere 0)) = 2 ^ Nat.card K ∧
      ∀ n, 1 ≤ n → Nat.card (Kind K (Sphere n)) = 1 := by
  refine ⟨fun _ _ _ => missed, fun _ => no_fixed, fun K _ _ _ _ => ⟨?_, fun n hn => ?_⟩⟩
  · -- all `2 ^ m` maps are in different classes
    have inj : Function.Bijective (Quotient.mk (NeverOpposite.homotopySetoid K (Sphere 0))) :=
      ⟨fun f g e => by
        have h : f.Homotopic g := Quotient.exact e
        ext1 x
        exact (joined_zero _ _).mp ((homotopic_iff f g).mp h x), Quotient.mk_surjective⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ inj),
      Nat.card_congr (ContinuousMap.equivFnOfDiscrete (α := K) (β := Sphere 0)), Nat.card_fun,
      card_sphere_zero]
  · refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk _ (.const K (basis 0))⟩⟩
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound ((homotopic_iff f g).mpr fun x => joined hn _ _)

end Arche.Lessons.Next.N4Mapping.MissedPoint
