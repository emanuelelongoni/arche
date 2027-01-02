import Arche.Lessons.Next.N4Functions.RingKnowsSpace

/-!
Every homomorphism between the rings of continuous real functions on compact Hausdorff spaces comes from
a continuous map.
-/

namespace Arche.Lessons.Next.N4Functions.MapsFromRings

open RingKnowsSpace

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Step 1 -/

/-- A homomorphism from the ring of the real numbers to itself fixes every number: it fixes the
fractions and preserves the order, because it sends squares to squares. -/
theorem real_fixed (ψ : ℝ →+* ℝ) (c : ℝ) : ψ c = c := by
  have hq : ∀ q : ℚ, ψ q = q := fun q => map_ratCast ψ q
  have hnonneg : ∀ c, 0 ≤ c → 0 ≤ ψ c := fun c hc => by
    rw [← Real.mul_self_sqrt hc, map_mul]
    exact mul_self_nonneg _
  have hmono : ∀ c c', c ≤ c' → ψ c ≤ ψ c' := fun c c' h => by
    have := hnonneg (c' - c) (sub_nonneg.2 h)
    rw [map_sub] at this
    exact sub_nonneg.1 this
  apply le_antisymm
  · by_contra h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 h)
    have := hmono c q h1.le
    rw [hq] at this
    exact absurd h2 (not_lt.2 this)
  · by_contra h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 h)
    have := hmono q c h2.le
    rw [hq] at this
    exact absurd h1 (not_lt.2 this)

/-- The real numbers as constant functions. -/
def constants : ℝ →+* C(Y, ℝ) where
  toFun c := ContinuousMap.const Y c
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Part (a). -/
theorem const_fixed (φ : C(Y, ℝ) →+* ℝ) (c : ℝ) : φ (ContinuousMap.const Y c) = c :=
  real_fixed (φ.comp constants) c

/-! ### Step 2 -/

/-- Part (b). The kernel is a maximal ideal, so it belongs to one point. -/
theorem exists_unique_point [CompactSpace Y] [T2Space Y] (φ : C(Y, ℝ) →+* ℝ) :
    ∃! y : Y, ∀ f, φ f = f y := by
  have honto : Function.Surjective φ := fun c => ⟨ContinuousMap.const Y c, const_fixed φ c⟩
  have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ honto
  obtain ⟨y, hy⟩ := exists_eq_M _ hmax
  refine ⟨y, fun f => ?_, fun z hz => ?_⟩
  · have hker : f - ContinuousMap.const Y (φ f) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, const_fixed, sub_self]
    rw [← hy, mem_M] at hker
    exact (sub_eq_zero.1 hker).symm
  · -- the kernel is `M_z` too
    apply M_injective
    rw [hy]
    ext f
    rw [mem_M, RingHom.mem_ker, hz f]

/-! ### Step 3 -/

/-- The list of the values of all continuous functions `Y → [0,1]` is an embedding of `Y` in a cube: the
functions tell the points apart, and `Y` is compact. So the topology of `Y` comes from these functions. -/
theorem isInducing_coordinates [CompactSpace Y] [T2Space Y] :
    Topology.IsInducing fun (y : Y) (f : C(Y, Set.Icc (0 : ℝ) 1)) => f y := by
  have hcont : Continuous fun (y : Y) (f : C(Y, Set.Icc (0 : ℝ) 1)) => f y :=
    continuous_pi fun f => f.continuous
  refine (hcont.isClosedEmbedding fun y z h => ?_).isInducing
  by_contra hne
  obtain ⟨f, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := y))
    (isClosed_singleton (x := z)) (Set.disjoint_singleton.2 hne)
  have := congrArg Subtype.val
    (congrFun h (⟨fun x => ⟨f x, h01 x⟩, f.continuous.subtype_mk _⟩ : C(Y, Set.Icc (0 : ℝ) 1)))
  have h2 : f y = f z := this
  rw [h0 rfl, h1 rfl] at h2
  exact zero_ne_one h2

/-- A map `h` with `Φ(f) = f ∘ h` for all `f` is continuous. -/
theorem continuous_of_comp [CompactSpace Y] [T2Space Y] (Φ : C(Y, ℝ) →+* C(X, ℝ)) (h : X → Y)
    (hh : ∀ x f, Φ f x = f (h x)) : Continuous h := by
  refine isInducing_coordinates.continuous_iff.2 (continuous_pi fun f => ?_)
  let g : C(Y, ℝ) := ⟨fun y => f y, continuous_subtypeVal.comp f.continuous⟩
  have hg : Continuous fun x => ((f (h x) : Set.Icc (0 : ℝ) 1) : ℝ) :=
    (Φ g).continuous.congr fun x => hh x g
  exact continuous_induced_rng.2 hg

/-- Part (c). -/
theorem exists_unique_map [CompactSpace Y] [T2Space Y] (Φ : C(Y, ℝ) →+* C(X, ℝ)) :
    ∃! h : C(X, Y), ∀ f, Φ f = f.comp h := by
  choose h hh huniq using fun x => exists_unique_point ((value x).comp Φ)
  have hh' : ∀ x f, Φ f x = f (h x) := hh
  refine ⟨⟨h, continuous_of_comp Φ h hh'⟩, fun f => ContinuousMap.ext fun x => hh' x f,
    fun k hk => ContinuousMap.ext fun x => huniq x (k x) fun f => ?_⟩
  exact congrArg (fun g : C(X, ℝ) => g x) (hk f)

/-- A continuous map `h : X → Y` gives the homomorphism `f ↦ f ∘ h` from `C(Y)` to `C(X)`. -/
def pullback (h : C(X, Y)) : C(Y, ℝ) →+* C(X, ℝ) where
  toFun f := f.comp h
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- `x.top.functions.maps-from-rings.solution`: for compact Hausdorff spaces (a) a homomorphism of rings
`C(Y) → ℝ` sends each constant function to its value; (b) it is the value at exactly one point; (c) each
homomorphism of rings `C(Y) → C(X)` is `f ↦ f ∘ h` for exactly one continuous map `h : X → Y`. The last
part is the sentence of the answer: continuous maps and homomorphisms correspond to each other. -/
theorem maps_from_rings [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] :
    (∀ (φ : C(Y, ℝ) →+* ℝ) (c : ℝ), φ (ContinuousMap.const Y c) = c) ∧
    (∀ φ : C(Y, ℝ) →+* ℝ, ∃! y : Y, ∀ f, φ f = f y) ∧
    (∀ Φ : C(Y, ℝ) →+* C(X, ℝ), ∃! h : C(X, Y), ∀ f, Φ f = f.comp h) ∧
    Function.Bijective (pullback : C(X, Y) → (C(Y, ℝ) →+* C(X, ℝ))) := by
  refine ⟨const_fixed, exists_unique_point, exists_unique_map, fun h k hhk => ?_, fun Φ => ?_⟩
  · exact (exists_unique_map (pullback h)).unique (fun _ => rfl) fun f => by rw [hhk]; rfl
  · obtain ⟨h, hh, -⟩ := exists_unique_map Φ
    exact ⟨h, RingHom.ext fun f => (hh f).symm⟩

end Arche.Lessons.Next.N4Functions.MapsFromRings
