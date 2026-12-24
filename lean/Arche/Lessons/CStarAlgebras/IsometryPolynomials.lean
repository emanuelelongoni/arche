import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

/-!
The sums `∑ c_{mn} v^m v*^n` for an element `v` with `v* v = 1` of a C*-algebra, and homomorphisms
between the algebras `C*(v)`. These are the steps 1 and 4 of the proof of Coburn's theorem.
-/

namespace Arche.Lessons.CStarAlgebras.IsometryPolynomials

open StarAlgebra Filter Topology

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- `C*(v)`. -/
noncomputable abbrev Generated (v : A) : StarSubalgebra ℂ A := elemental ℂ v

/-- `C*(v)` is the smallest closed set that contains `1`, `v`, `v*` and is closed under sums,
products and multiples. -/
theorem generated_eq (v : A) : (Generated v : Set A) =
    ⋂₀ {C | IsClosed C ∧ 1 ∈ C ∧ v ∈ C ∧ star v ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) ∧
      (∀ x ∈ C, ∀ y ∈ C, x * y ∈ C) ∧ ∀ (c : ℂ), ∀ x ∈ C, c • x ∈ C} := by
  refine Set.Subset.antisymm (Set.subset_sInter ?_) (Set.sInter_subset_of_mem ?_)
  · rintro C ⟨hc, h1, hv, hs, ha, hm, hl⟩
    let R : Subalgebra ℂ A :=
      { carrier := C
        mul_mem' := fun {x y} hx hy => hm x hx y hy
        add_mem' := fun {x y} hx hy => ha x hx y hy
        algebraMap_mem' := fun c => by rw [Algebra.algebraMap_eq_smul_one]; exact hl c 1 h1 }
    refine closure_minimal ?_ hc
    intro x hx
    have hx' : x ∈ (adjoin ℂ {v}).toSubalgebra := hx
    rw [adjoin_toSubalgebra] at hx'
    refine (Algebra.adjoin_le (S := R) ?_) hx'
    rintro y (rfl | hy)
    · exact hv
    · rw [Set.star_singleton] at hy
      exact (Set.mem_singleton_iff.mp hy) ▸ hs
  · exact ⟨elemental.isClosed ℂ v, one_mem _, elemental.self_mem ℂ v, elemental.star_self_mem ℂ v,
      fun _ hx _ hy => add_mem hx hy, fun _ hx _ hy => mul_mem hx hy,
      fun c _ hx => SMulMemClass.smul_mem c hx⟩

/-- `v^m v*^n`. -/
def mono (v : A) (k : ℕ × ℕ) : A := v ^ k.1 * star v ^ k.2

/-- `p(v) = ∑ c_{mn} v^m v*^n`. -/
noncomputable def poly (v : A) : (ℕ × ℕ →₀ ℂ) →ₗ[ℂ] A := Finsupp.linearCombination ℂ (mono v)

theorem poly_apply (v : A) (c : ℕ × ℕ →₀ ℂ) :
    poly v c = ∑ k ∈ c.support, c k • (v ^ k.1 * star v ^ k.2) :=
  Finsupp.linearCombination_apply ℂ c

theorem poly_single (v : A) (k : ℕ × ℕ) (a : ℂ) : poly v (Finsupp.single k a) = a • mono v k :=
  Finsupp.linearCombination_single ℂ a k

/-- Step 1. The rule for products; one of the two differences is zero. -/
theorem mono_mul {v : A} (hv : star v * v = 1) (k l : ℕ × ℕ) :
    mono v k * mono v l = mono v (k.1 + (l.1 - k.2), l.2 + (k.2 - l.1)) := by
  obtain ⟨m, n⟩ := k
  obtain ⟨k, l⟩ := l
  have one (n : ℕ) : star v ^ n * v ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (star v) v, hv, one_mul, ih]
  simp only [mono]
  rcases le_total n k with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : star v ^ n * v ^ (n + d) = v ^ d := by rw [pow_add, ← mul_assoc, one, one_mul]
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le h, add_zero, pow_add v m, mul_assoc,
      mul_assoc, ← mul_assoc (star v ^ n), this]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have : star v ^ (k + d) * v ^ k = star v ^ d := by
      rw [add_comm k d, pow_add, mul_assoc, one, mul_one]
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le h, add_zero, add_comm l d, pow_add _ d,
      mul_assoc, ← mul_assoc (star v ^ (k + d)), this]

theorem mono_star (v : A) (k : ℕ × ℕ) : star (mono v k) = mono v (k.2, k.1) := by
  simp [mono]

/-- The coefficients of a product, the same rule for all isometries. -/
noncomputable def mulCoeff (c d : ℕ × ℕ →₀ ℂ) : ℕ × ℕ →₀ ℂ :=
  c.sum fun k a => d.sum fun l b => Finsupp.single (k.1 + (l.1 - k.2), l.2 + (k.2 - l.1)) (a * b)

/-- The coefficients of the adjoint. -/
noncomputable def starCoeff (c : ℕ × ℕ →₀ ℂ) : ℕ × ℕ →₀ ℂ :=
  c.sum fun k a => Finsupp.single (k.2, k.1) (star a)

/-- Step 1. The finite sums are closed under products. -/
theorem poly_mul {v : A} (hv : star v * v = 1) (c d : ℕ × ℕ →₀ ℂ) :
    poly v c * poly v d = poly v (mulCoeff c d) := by
  rw [mulCoeff, map_finsuppSum]
  simp_rw [map_finsuppSum, poly_single, ← mono_mul hv, ← smul_mul_smul_comm]
  rw [poly, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mul]
  simp_rw [Finsupp.mul_sum]

theorem poly_star (v : A) (c : ℕ × ℕ →₀ ℂ) : star (poly v c) = poly v (starCoeff c) := by
  rw [starCoeff, map_finsuppSum]
  simp_rw [poly_single, ← mono_star, ← star_smul]
  rw [poly, Finsupp.linearCombination_apply, Finsupp.sum, star_sum]
  rfl

theorem poly_one (v : A) : poly v (Finsupp.single (0, 0) 1) = 1 := by simp [poly_single, mono]

theorem poly_gen (v : A) : poly v (Finsupp.single (1, 0) 1) = v := by simp [poly_single, mono]

theorem poly_mem (v : A) (c : ℕ × ℕ →₀ ℂ) : poly v c ∈ Generated v := by
  rw [poly_apply]
  exact sum_mem fun k _ => SMulMemClass.smul_mem _ (mul_mem (pow_mem (elemental.self_mem ℂ v) _)
    (pow_mem (elemental.star_self_mem ℂ v) _))

/-- Step 1. The finite sums are dense in `C*(v)`. -/
theorem poly_dense {v : A} (hv : star v * v = 1) :
    closure (Set.range (poly v)) = (Generated v : Set A) := by
  refine Set.Subset.antisymm (closure_minimal ?_ (elemental.isClosed ℂ v)) ?_
  · rintro _ ⟨c, rfl⟩; exact poly_mem v c
  · let R : StarSubalgebra ℂ A :=
      { carrier := Set.range (poly v)
        mul_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨_, (poly_mul hv c d).symm⟩
        add_mem' := by rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩; exact ⟨_, map_add _ c d⟩
        algebraMap_mem' := fun a => ⟨Finsupp.single (0, 0) a, by
          simp [poly_single, mono, Algebra.algebraMap_eq_smul_one]⟩
        star_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨_, (poly_star v c).symm⟩ }
    exact elemental.le_of_mem (S := R.topologicalClosure) R.isClosed_topologicalClosure
      (R.le_topologicalClosure ⟨_, poly_gen v⟩)

/-- A sum `p(v)` as an element of `C*(v)`. -/
noncomputable def polyIn (v : A) (c : ℕ × ℕ →₀ ℂ) : Generated v := ⟨poly v c, poly_mem v c⟩

theorem polyIn_dense {v : A} (hv : star v * v = 1) : DenseRange (polyIn v) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have : Subtype.val '' Set.range (polyIn v) = Set.range (poly v) := by
    rw [← Set.range_comp]; rfl
  have h : x.1 ∈ closure (Set.range (poly v)) := by rw [poly_dense hv]; exact x.2
  rw [← this] at h
  exact h

/-- Step 4. If the norms of the sums in `w` are at most those of the sums in `v`, then
`p(v) ↦ p(w)` is well defined and extends to a homomorphism. -/
theorem exists_hom {v : A} {w : B} (hv : star v * v = 1) (hw : star w * w = 1)
    (bound : ∀ c, ‖poly w c‖ ≤ ‖poly v c‖) :
    ∃ Φ : Generated v →⋆ₐ[ℂ] Generated w, ∀ c, Φ (polyIn v c) = polyIn w c := by
  let P := LinearMap.range (poly v)
  have ker : LinearMap.ker (poly v) ≤ LinearMap.ker (poly w) := fun c hc => by
    have hc' : poly v c = 0 := hc
    have := bound c
    rw [hc', norm_zero] at this
    exact norm_le_zero_iff.mp this
  -- the map on the finite sums
  let f₀ : P →ₗ[ℂ] B :=
    (LinearMap.ker (poly v)).liftQ (poly w) ker ∘ₗ (poly v).quotKerEquivRange.symm.toLinearMap
  have f₀_apply (c) : f₀ ⟨poly v c, c, rfl⟩ = poly w c := by
    exact congrArg ((LinearMap.ker (poly v)).liftQ (poly w) ker)
      ((poly v).quotKerEquivRange_symm_apply_image c ⟨c, rfl⟩)
  let f : P →L[ℂ] B := f₀.mkContinuous 1 (by
    rintro ⟨_, c, rfl⟩
    rw [f₀_apply, one_mul]
    exact bound c)
  -- its extension to the closure
  have mem : ∀ x : P, (x : A) ∈ Generated v := by
    rintro ⟨_, c, rfl⟩; exact poly_mem v c
  let e : P →L[ℂ] Generated v :=
    { toFun := fun x => ⟨x, mem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_subtypeVal.subtype_mk mem }
  have he : IsUniformInducing e := by
    refine AddMonoidHomClass.isometry_of_norm e (fun x => rfl) |>.isUniformInducing
  have hd : DenseRange e := by
    refine (polyIn_dense hv).mono ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨poly v c, c, rfl⟩, rfl⟩
  let g : Generated v →L[ℂ] B := f.extend e
  have g_apply (c) : g (polyIn v c) = poly w c :=
    (f.extend_eq hd he ⟨poly v c, c, rfl⟩).trans (f₀_apply c)
  have D := polyIn_dense hv
  have g_mul : ∀ x y, g (x * y) = g x * g y := by
    refine fun x y => D.induction_on₂ (p := fun x y => g (x * y) = g x * g y) ?_ ?_ x y
    · exact isClosed_eq (g.continuous.comp continuous_mul)
        ((g.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd))
    · intro c d
      have : polyIn v c * polyIn v d = polyIn v (mulCoeff c d) := Subtype.ext (poly_mul hv c d)
      rw [this, g_apply, g_apply, g_apply, poly_mul hw]
  have g_star : ∀ x, g (star x) = star (g x) := by
    refine fun x => D.induction_on (p := fun x => g (star x) = star (g x)) x ?_ ?_
    · exact isClosed_eq (g.continuous.comp continuous_star) (continuous_star.comp g.continuous)
    · intro c
      have : star (polyIn v c) = polyIn v (starCoeff c) := Subtype.ext (poly_star v c)
      rw [this, g_apply, g_apply, poly_star]
  have g_one : g 1 = 1 := by
    have : (1 : Generated v) = polyIn v (Finsupp.single (0, 0) 1) := Subtype.ext (poly_one v).symm
    rw [this, g_apply, poly_one]
  have g_mem : ∀ x, g x ∈ Generated w := by
    refine fun x => D.induction_on (p := fun x => g x ∈ Generated w) x ?_ ?_
    · exact (elemental.isClosed ℂ w).preimage g.continuous
    · intro c; rw [g_apply]; exact poly_mem w c
  let G : Generated v →⋆ₐ[ℂ] B :=
    { toFun := g
      map_one' := g_one
      map_mul' := g_mul
      map_zero' := map_zero g
      map_add' := map_add g
      commutes' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, g_one, Algebra.algebraMap_eq_smul_one]
      map_star' := g_star }
  exact ⟨G.codRestrict _ g_mem, fun c => Subtype.ext (g_apply c)⟩

/-- Step 4. If the norms are equal, the homomorphism is an isomorphism that preserves the norm. -/
theorem hom_iso {v : A} {w : B} (hv : star v * v = 1) (hw : star w * w = 1)
    (same : ∀ c, ‖poly w c‖ = ‖poly v c‖) (Φ : Generated v →⋆ₐ[ℂ] Generated w)
    (hc : Continuous Φ) (hΦ : ∀ c, Φ (polyIn v c) = polyIn w c) :
    Function.Bijective Φ ∧ ∀ x, ‖Φ x‖ = ‖x‖ := by
  have norm : ∀ x, ‖Φ x‖ = ‖x‖ := by
    refine fun x => (polyIn_dense hv).induction_on (p := fun x => ‖Φ x‖ = ‖x‖) x ?_ ?_
    · exact isClosed_eq (continuous_norm.comp hc) continuous_norm
    · intro c; rw [hΦ]; exact same c
  have iso : Isometry Φ := AddMonoidHomClass.isometry_of_norm Φ norm
  refine ⟨⟨iso.injective, fun y => ?_⟩, norm⟩
  have : CompleteSpace (Generated v) := (elemental.isClosed ℂ v).completeSpace_coe
  -- the image is closed and contains all `p(w)`
  have cl : IsClosed (Set.range Φ) := iso.isClosedEmbedding.isClosed_range
  have : closure (Set.range (polyIn w)) ⊆ Set.range Φ := by
    refine closure_minimal ?_ cl
    rintro _ ⟨c, rfl⟩
    exact ⟨_, hΦ c⟩
  exact this (polyIn_dense hw y)

/-- `v` as an element of `C*(v)`. -/
noncomputable def gen (v : A) : Generated v := ⟨v, elemental.self_mem ℂ v⟩

/-- A homomorphism with `v ↦ w` sends `p(v)` to `p(w)`. -/
theorem hom_poly_apply {v : A} {w : B} (Φ : Generated v →⋆ₐ[ℂ] B) (h : Φ (gen v) = w) (c) :
    Φ (polyIn v c) = poly w c := by
  have a : polyIn v c = ∑ k ∈ c.support, c k • (gen v ^ k.1 * star (gen v) ^ k.2) := by
    refine Subtype.ext ((poly_apply v c).trans ?_)
    simp [gen]
  rw [a, map_sum, poly_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_mul, map_pow, map_pow, map_star, h]

theorem hom_poly {v : A} {w : B} (Φ : Generated v →⋆ₐ[ℂ] Generated w)
    (h : Φ (gen v) = gen w) (c) : Φ (polyIn v c) = polyIn w c :=
  Subtype.ext (hom_poly_apply ((Generated w).subtype.comp Φ) (congrArg Subtype.val h) c)

/-- Homomorphisms do not increase the norm (ana.cstar.identity). -/
theorem hom_norm_le {v : A} (Φ : Generated v →⋆ₐ[ℂ] B) (x) : ‖Φ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le Φ x

theorem hom_continuous {v : A} (Φ : Generated v →⋆ₐ[ℂ] B) : Continuous Φ :=
  AddMonoidHomClass.continuous_of_bound Φ 1 fun x => by rw [one_mul]; exact hom_norm_le Φ x

end Arche.Lessons.CStarAlgebras.IsometryPolynomials
