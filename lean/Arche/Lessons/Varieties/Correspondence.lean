import Arche.Lessons.Varieties.SharedA
import Mathlib.RingTheory.Polynomial.Basic

/-! Closed sets of affine space, their coordinate rings and polynomial maps. -/

namespace Arche.Lessons.Varieties.Correspondence

open MvPolynomial Arche.Lessons.Varieties.Shared Arche.Lessons.Varieties.SharedA

variable {K σ τ : Type*} [Field K]

/-- The coordinate ring `K[X]`: polynomials modulo those that are zero on `X`. -/
abbrev Coord (X : Set (σ → K)) : Type _ := MvPolynomial σ K ⧸ vanishingIdeal K X

/-- The value of an element of `K[X]` at a point of `X`. -/
noncomputable def ev {X : Set (σ → K)} (x : X) : Coord X →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x.1) fun _ hf => hf x.1 x.2

theorem ev_mk {X : Set (σ → K)} (x : X) (f : MvPolynomial σ K) :
    ev x (Ideal.Quotient.mk _ f) = eval x.1 f := by
  rw [← aeval_eq_eval]; rfl

/-- The elements of `K[X]` are functions on `X`. -/
theorem coord_ext {X : Set (σ → K)} {f g : Coord X} (h : ∀ x, ev x f = ev x g) : f = g := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  refine Ideal.Quotient.eq.2 fun x hx => ?_
  have := h ⟨x, hx⟩
  rw [ev_mk, ev_mk] at this
  rw [aeval_eq_eval]
  exact (map_sub (eval x) f g).trans (sub_eq_zero.2 this)

/-- A nonempty set that is not the union of two closed proper subsets. -/
def Irr (Z : Set (σ → K)) : Prop :=
  Z.Nonempty ∧ ¬ ∃ Z₁ Z₂, Closed Z₁ ∧ Closed Z₂ ∧ Z₁ ⊂ Z ∧ Z₂ ⊂ Z ∧ Z = Z₁ ∪ Z₂

/-! ### Step 1: ideals -/

/-- The functions in `K[X]` that are zero on `Z`. -/
noncomputable def idl (X Z : Set (σ → K)) : Ideal (Coord X) where
  carrier := {f | ∀ x : X, x.1 ∈ Z → ev x f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg x hx := by rw [map_add, hf x hx, hg x hx, add_zero]
  smul_mem' c f hf x hx := by rw [smul_eq_mul, map_mul, hf x hx, mul_zero]

theorem comap_idl {X Z : Set (σ → K)} (h : Z ⊆ X) :
    (idl X Z).comap (Ideal.Quotient.mk _) = vanishingIdeal K Z := by
  ext f
  refine ⟨fun hf x hx => ?_, fun hf x hx => ?_⟩
  · have := hf ⟨x, h hx⟩ hx
    rwa [ev_mk, ← aeval_eq_eval] at this
  · rw [ev_mk, ← aeval_eq_eval]
    exact hf x.1 hx

theorem comap_injective {X : Set (σ → K)} {J L : Ideal (Coord X)}
    (h : J.comap (Ideal.Quotient.mk _) = L.comap (Ideal.Quotient.mk _)) : J = L :=
  Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h

/-- Small sets have large ideals. -/
theorem idl_le_iff {X Z Z' : Set (σ → K)} (hZ : Closed Z) (hZX : Z ⊆ X)
    (hZX' : Z' ⊆ X) : idl X Z ≤ idl X Z' ↔ Z' ⊆ Z := by
  refine ⟨fun h => ?_, fun h f hf x hx => hf x (h hx)⟩
  have h1 : vanishingIdeal K Z ≤ vanishingIdeal K Z' := by
    rw [← comap_idl hZX, ← comap_idl hZX']
    exact Ideal.comap_mono h
  rw [← zeroLocus_vanishingIdeal hZ]
  exact (zeroLocus_vanishingIdeal_le Z').trans (zeroLocus_anti_mono h1)

theorem radical_idl (X Z : Set (σ → K)) : (idl X Z).radical = idl X Z := by
  refine le_antisymm (fun f hf x hx => ?_) Ideal.le_radical
  obtain ⟨n, hn⟩ := hf
  have := hn x hx
  rw [map_pow] at this
  exact eq_zero_of_pow_eq_zero this

/-- An ideal of `K[X]` is an ideal of polynomials that contains `I(X)`, so its zeros are in `X`. -/
theorem zeros_subset {X : Set (σ → K)} (hX : Closed X) (J : Ideal (Coord X)) :
    zeroLocus K (J.comap (Ideal.Quotient.mk _)) ⊆ X := by
  conv_rhs => rw [← zeroLocus_vanishingIdeal hX]
  refine zeroLocus_anti_mono fun f hf => ?_
  rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hf]
  exact J.zero_mem

theorem bij_ideals [IsAlgClosed K] [Finite σ] {X : Set (σ → K)} (hX : Closed X) :
    Set.BijOn (idl X) {Z | Closed Z ∧ Z ⊆ X} {J | J.radical = J} := by
  refine ⟨fun Z _ => radical_idl X Z, ?_, ?_⟩
  · rintro Z ⟨hZ, hZX⟩ Z' ⟨hZ', hZX'⟩ h
    exact Set.Subset.antisymm ((idl_le_iff hZ' hZX' hZX).1 h.ge) ((idl_le_iff hZ hZX hZX').1 h.le)
  · intro J hJ
    refine ⟨_, ⟨closed_zeroLocus (J.comap (Ideal.Quotient.mk _)), zeros_subset hX J⟩, ?_⟩
    apply comap_injective
    rw [comap_idl (zeros_subset hX J), vanishingIdeal_zeroLocus_eq_radical, ← Ideal.comap_radical,
      show J.radical = J from hJ]

theorem bij_points [IsAlgClosed K] [Finite σ] {X : Set (σ → K)} (hX : Closed X) :
    Set.BijOn (fun x => idl X {x}) X {J | J.IsMaximal} := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h1 : idl X {x} = RingHom.ker (ev (⟨x, hx⟩ : X)).toRingHom := by
      ext f
      exact ⟨fun h => h ⟨x, hx⟩ rfl, fun h y hy => by
        rw [show y = ⟨x, hx⟩ from Subtype.ext hy]; exact h⟩
    change (idl X {x}).IsMaximal
    rw [h1]
    exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap K _ c, by simp⟩
  · intro x hx y hy h
    funext i
    have h1 : Ideal.Quotient.mk _ (MvPolynomial.X i - C (x i)) ∈ idl X {x} := fun z hz => by
      rw [ev_mk, Set.mem_singleton_iff.1 hz]; simp
    have h2 := (show idl X {x} = idl X {y} from h) ▸ h1
    have h3 := h2 ⟨y, hy⟩ rfl
    rw [ev_mk] at h3
    simpa [sub_eq_zero, eq_comm] using h3
  · intro J hJ
    have hJ : J.IsMaximal := hJ
    have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk (vanishingIdeal K X))
      Ideal.Quotient.mk_surjective (K := J)
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K this
    have hxX : x ∈ X := zeros_subset hX J (by
      rw [hx]; exact zeroLocus_vanishingIdeal_le _ rfl)
    exact ⟨x, hxX, comap_injective (by
      rw [comap_idl (Set.singleton_subset_iff.2 hxX), hx])⟩

/-- A closed subset is irreducible exactly if the product of two functions that are not zero on it
is not zero on it. -/
theorem irr_iff_prime {X Z : Set (σ → K)} (hZ : Closed Z) (hZX : Z ⊆ X) :
    Irr Z ↔ (idl X Z).IsPrime := by
  constructor
  · rintro ⟨⟨x, hx⟩, hirr⟩
    refine Ideal.isPrime_iff.2 ⟨fun h => ?_, fun {f₁ f₂} h => ?_⟩
    · have h1 : (1 : Coord X) ∈ idl X Z := h ▸ Submodule.mem_top
      have := h1 ⟨x, hZX hx⟩ hx
      rw [map_one] at this
      exact one_ne_zero this
    · by_contra hcon
      rw [not_or] at hcon
      obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective f₁
      obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective f₂
      -- `Z` is the union of the parts where `f₁` and `f₂` are zero
      have proper : ∀ g : MvPolynomial σ K, Ideal.Quotient.mk _ g ∉ idl X Z →
          Z ∩ zeros {g} ⊂ Z := fun g hg =>
        ⟨Set.inter_subset_left, fun hsub => hg fun y hy => by
          rw [ev_mk]; exact (hsub hy).2 g rfl⟩
      refine hirr ⟨Z ∩ zeros {g₁}, Z ∩ zeros {g₂}, closed_inter hZ ⟨_, rfl⟩,
        closed_inter hZ ⟨_, rfl⟩, proper _ hcon.1, proper _ hcon.2, ?_⟩
      rw [← Set.inter_union_distrib_left, eq_comm, Set.inter_eq_left]
      intro y hy
      have := h ⟨y, hZX hy⟩ hy
      rw [map_mul, ev_mk, ev_mk, mul_eq_zero] at this
      exact this.imp (fun h f hf => hf ▸ h) (fun h f hf => hf ▸ h)
  · intro hp
    refine ⟨Set.ne_empty_iff_nonempty.1 fun h => hp.ne_top ?_, ?_⟩
    · rw [h, Ideal.eq_top_iff_one]
      exact fun x hx => absurd hx (Set.notMem_empty _)
    · rintro ⟨Z₁, Z₂, h₁, h₂, hs₁, hs₂, hU⟩
      -- a function that is zero on `Zᵢ` but not on `Z`
      have pick : ∀ W, Closed W → W ⊂ Z → ∃ f ∈ idl X W, f ∉ idl X Z := fun W hW hWZ => by
        by_contra hcon
        push Not at hcon
        exact hWZ.2 ((idl_le_iff hW (hWZ.1.trans hZX) hZX).1 hcon)
      obtain ⟨f₁, hf₁, hn₁⟩ := pick Z₁ h₁ hs₁
      obtain ⟨f₂, hf₂, hn₂⟩ := pick Z₂ h₂ hs₂
      have : f₁ * f₂ ∈ idl X Z := fun x hx => by
        rw [map_mul]
        rcases hU ▸ hx with hx | hx
        · rw [hf₁ x hx, zero_mul]
        · rw [hf₂ x hx, mul_zero]
      exact (hp.mem_or_mem this).elim hn₁ hn₂

/-! ### Step 2: maps -/

/-- A polynomial map `X → Y`: its coordinates are elements of `K[X]`. -/
def PolyMap (X : Set (σ → K)) (Y : Set (τ → K)) : Type _ :=
  {φ : X → Y // ∃ p : τ → Coord X, ∀ x j, (φ x).1 j = ev x (p j)}

theorem ev_aeval {X : Set (σ → K)} (p : τ → Coord X) (x : X) (g : MvPolynomial τ K) :
    ev x (aeval p g) = eval (fun j => ev x (p j)) g := by
  rw [← aeval_eq_eval]
  exact congrArg (fun h : MvPolynomial τ K →ₐ[K] K => h g) (comp_aeval p (ev x))

/-- The homomorphism `φ^* : K[Y] → K[X]`, `g ↦ g ∘ φ`. -/
noncomputable def PolyMap.pull {X : Set (σ → K)} {Y : Set (τ → K)} (φ : PolyMap X Y) :
    Coord Y →ₐ[K] Coord X :=
  Ideal.Quotient.liftₐ _ (aeval φ.2.choose) fun g hg => coord_ext fun x => by
    rw [ev_aeval, map_zero, ← funext (φ.2.choose_spec x), ← aeval_eq_eval]
    exact hg _ (φ.1 x).2

/-- `φ^* g = g ∘ φ`. -/
theorem ev_pull {X : Set (σ → K)} {Y : Set (τ → K)} (φ : PolyMap X Y) (g : Coord Y) (x : X) :
    ev x (φ.pull g) = ev (φ.1 x) g := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [ev_mk, funext (φ.2.choose_spec x), ← ev_aeval]
  rfl

/-- The coordinate functions on `Y`. -/
noncomputable def coordinate (Y : Set (τ → K)) (j : τ) : Coord Y := Ideal.Quotient.mk _ (MvPolynomial.X j)

theorem ev_coordinate {Y : Set (τ → K)} (y : Y) (j : τ) : ev y (coordinate Y j) = y.1 j := by
  rw [coordinate, ev_mk, eval_X]

theorem hom_ext {Y : Set (τ → K)} {A : Type*} [CommRing A] [Algebra K A]
    {α β : Coord Y →ₐ[K] A} (h : ∀ j, α (coordinate Y j) = β (coordinate Y j)) : α = β :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

/-- Every homomorphism is `φ^*` for exactly one `φ`, with the coordinates `α(y_j)`. -/
theorem exists_unique_map {X : Set (σ → K)} {Y : Set (τ → K)} (hY : Closed Y)
    (α : Coord Y →ₐ[K] Coord X) : ∃! φ : PolyMap X Y, φ.pull = α := by
  have hα : ∀ g : MvPolynomial τ K,
      α (Ideal.Quotient.mk _ g) = aeval (fun j => α (coordinate Y j)) g := fun g =>
    congrArg (fun h : MvPolynomial τ K →ₐ[K] Coord X => h g)
      (MvPolynomial.algHom_ext (f := α.comp (Ideal.Quotient.mkₐ K (vanishingIdeal K Y)))
        (g := aeval fun j => α (coordinate Y j)) fun j => by rw [aeval_X]; rfl)
  have hmem : ∀ x : X, (fun j => ev x (α (coordinate Y j))) ∈ Y := fun x => by
    refine (zeroLocus_vanishingIdeal hY).subset ?_
    intro g hg
    rw [aeval_eq_eval]
    refine (ev_aeval _ x g).symm.trans ?_
    rw [← hα, Ideal.Quotient.eq_zero_iff_mem.2 hg, map_zero, map_zero]
  refine ⟨⟨fun x => ⟨_, hmem x⟩, fun j => α (coordinate Y j), fun _ _ => rfl⟩, ?_, ?_⟩
  · refine hom_ext fun j => coord_ext fun x => ?_
    exact (ev_pull _ _ x).trans (ev_coordinate _ j)
  · intro φ hφ
    refine Subtype.ext (funext fun x => Subtype.ext (funext fun j => ?_))
    change (φ.1 x).1 j = ev x (α (coordinate Y j))
    rw [← hφ, ev_pull, ev_coordinate]

/-- `X` and `Y` are isomorphic: there are polynomial maps that are inverse to each other. -/
def Isom (X : Set (σ → K)) (Y : Set (τ → K)) : Prop :=
  ∃ (φ : PolyMap X Y) (ψ : PolyMap Y X), (∀ x, ψ.1 (φ.1 x) = x) ∧ ∀ y, φ.1 (ψ.1 y) = y

theorem isom_iff {X : Set (σ → K)} {Y : Set (τ → K)} (hX : Closed X) (hY : Closed Y) :
    Isom X Y ↔ Nonempty (Coord X ≃ₐ[K] Coord Y) := by
  constructor
  · rintro ⟨φ, ψ, h₁, h₂⟩
    exact ⟨AlgEquiv.ofAlgHom ψ.pull φ.pull
      (AlgHom.ext fun g => coord_ext fun y => by
        rw [AlgHom.comp_apply, ev_pull, ev_pull, h₂]; rfl)
      (AlgHom.ext fun g => coord_ext fun x => by
        rw [AlgHom.comp_apply, ev_pull, ev_pull, h₁]; rfl)⟩
  · rintro ⟨e⟩
    obtain ⟨φ, hφ, -⟩ := exists_unique_map hY (e.symm : Coord Y →ₐ[K] Coord X)
    obtain ⟨ψ, hψ, -⟩ := exists_unique_map hX (e : Coord X →ₐ[K] Coord Y)
    refine ⟨φ, ψ, fun x => Subtype.ext (funext fun j => ?_),
      fun y => Subtype.ext (funext fun j => ?_)⟩
    · rw [← ev_coordinate, ← ev_pull, ← ev_pull, hφ, hψ, ← ev_coordinate]; simp
    · rw [← ev_coordinate, ← ev_pull, ← ev_pull, hφ, hψ, ← ev_coordinate]; simp

/-! ### Step 3: components -/

/-- A nonempty family of closed sets has a minimal member, as ascending chains of ideals become
constant. -/
theorem exists_minimal [Finite σ] (F : Set (Set (σ → K))) (hF : ∀ Z ∈ F, Closed Z)
    (hne : F.Nonempty) : ∃ Z ∈ F, ∀ W ∈ F, ¬ W ⊂ Z := by
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
    (inferInstance : IsNoetherian (MvPolynomial σ K) (MvPolynomial σ K))
    ((vanishingIdeal K) '' F) (hne.image _)
  refine ⟨Z, hZ, fun W hW hWZ => hmax _ ⟨W, hW, rfl⟩ ?_⟩
  refine lt_of_le_not_ge (vanishingIdeal_anti_mono hWZ.1) fun h => hWZ.2 ?_
  rw [← zeroLocus_vanishingIdeal (hF Z hZ), ← zeroLocus_vanishingIdeal (hF W hW)]
  exact zeroLocus_anti_mono h

theorem finite_union [Finite σ] {X : Set (σ → K)} (hX : Closed X) :
    ∃ S : Finset (Set (σ → K)), (∀ Z ∈ S, Closed Z ∧ Irr Z) ∧ X = ⋃ Z ∈ S, Z := by
  classical
  by_contra hcon
  obtain ⟨Z, ⟨hZ, hbad⟩, hmin⟩ := exists_minimal
    {Z : Set (σ → K) | Closed Z ∧ ¬ ∃ S : Finset (Set (σ → K)),
      (∀ W ∈ S, Closed W ∧ Irr W) ∧ Z = ⋃ W ∈ S, W} (fun Z h => h.1) ⟨X, hX, hcon⟩
  have good : ∀ W, Closed W → W ⊂ Z → ∃ S : Finset (Set (σ → K)),
      (∀ V ∈ S, Closed V ∧ Irr V) ∧ W = ⋃ V ∈ S, V := fun W hW hWZ => by
    by_contra h
    exact hmin W ⟨hW, h⟩ hWZ
  have hnirr : ¬ Irr Z := fun h => hbad ⟨{Z}, by simp [hZ, h], by simp⟩
  have hne : Z.Nonempty := Set.ne_empty_iff_nonempty.1 fun h => hbad ⟨∅, by simp, by simp [h]⟩
  obtain ⟨Z₁, Z₂, h₁, h₂, hs₁, hs₂, hU⟩ := not_not.1 fun h => hnirr ⟨hne, h⟩
  obtain ⟨S₁, hS₁, e₁⟩ := good Z₁ h₁ hs₁
  obtain ⟨S₂, hS₂, e₂⟩ := good Z₂ h₂ hs₂
  refine hbad ⟨S₁ ∪ S₂, fun W hW => (Finset.mem_union.1 hW).elim (hS₁ W) (hS₂ W), ?_⟩
  rw [Finset.set_biUnion_union, ← e₁, ← e₂, hU]

theorem closed_biUnion (S : Finset (Set (σ → K))) (hS : ∀ Z ∈ S, Closed Z) :
    Closed (⋃ Z ∈ S, Z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using closed_empty
  | insert W S _ ih =>
    rw [Finset.set_biUnion_insert]
    exact closed_union (hS W (Finset.mem_insert_self _ _))
      (ih fun Z hZ => hS Z (Finset.mem_insert_of_mem hZ))

/-- An irreducible set in a finite union of closed sets is in one of them. -/
theorem subset_one {Z : Set (σ → K)} (hZ : Closed Z) (hirr : Irr Z) (S : Finset (Set (σ → K)))
    (hS : ∀ W ∈ S, Closed W) (h : Z ⊆ ⋃ W ∈ S, W) : ∃ W ∈ S, Z ⊆ W := by
  classical
  induction S using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hirr.1; simpa using h hx
  | insert W S _ ih =>
    have hS' : ∀ V ∈ S, Closed V := fun V hV => hS V (Finset.mem_insert_of_mem hV)
    rw [Finset.set_biUnion_insert] at h
    by_cases h1 : Z ⊆ W
    · exact ⟨W, Finset.mem_insert_self _ _, h1⟩
    by_cases h2 : Z ⊆ ⋃ V ∈ S, V
    · obtain ⟨V, hV, hZV⟩ := ih hS' h2
      exact ⟨V, Finset.mem_insert_of_mem hV, hZV⟩
    refine absurd ⟨Z ∩ W, Z ∩ ⋃ V ∈ S, V, closed_inter hZ (hS W (Finset.mem_insert_self _ _)),
      closed_inter hZ (closed_biUnion S hS'), ⟨Set.inter_subset_left, fun h' => h1 fun x hx =>
      (h' hx).2⟩, ⟨Set.inter_subset_left, fun h' => h2 fun x hx => (h' hx).2⟩, ?_⟩ hirr.2
    rw [← Set.inter_union_distrib_left, eq_comm, Set.inter_eq_left]
    exact h

/-- The finite set `S` consists of irreducible closed sets with the union `X`, none of which
contains another. -/
def IsComponents (X : Set (σ → K)) (S : Finset (Set (σ → K))) : Prop :=
  (∀ Z ∈ S, Closed Z ∧ Irr Z) ∧ (∀ Z ∈ S, ∀ W ∈ S, Z ⊆ W → Z = W) ∧ X = ⋃ Z ∈ S, Z

theorem components [Finite σ] {X : Set (σ → K)} (hX : Closed X) : ∃! S, IsComponents X S := by
  classical
  have half : ∀ S S', IsComponents X S → IsComponents X S' → S ⊆ S' := by
    rintro S S' ⟨h1, h2, h3⟩ ⟨h1', -, h3'⟩ Z hZ
    have hZX : Z ⊆ X := h3 ▸ Set.subset_biUnion_of_mem (u := id) (Finset.mem_coe.2 hZ)
    obtain ⟨W, hW, hZW⟩ := subset_one (h1 Z hZ).1 (h1 Z hZ).2 S' (fun W hW => (h1' W hW).1)
      (h3' ▸ hZX)
    have hWX : W ⊆ X := h3' ▸ Set.subset_biUnion_of_mem (u := id) (Finset.mem_coe.2 hW)
    obtain ⟨V, hV, hWV⟩ := subset_one (h1' W hW).1 (h1' W hW).2 S (fun V hV => (h1 V hV).1)
      (h3 ▸ hWX)
    have : Z = V := h2 Z hZ V hV (hZW.trans hWV)
    rwa [Set.Subset.antisymm hZW (this ▸ hWV)]
  obtain ⟨S, hS, hXS⟩ := finite_union hX
  -- omit the sets that are contained in others
  have hmine : IsComponents X (S.filter fun Z => ∀ W ∈ S, Z ⊆ W → Z = W) := by
    refine ⟨?_, ?_, ?_⟩
    · exact fun Z hZ => hS Z (Finset.mem_filter.1 hZ).1
    · exact fun Z hZ W hW => (Finset.mem_filter.1 hZ).2 W (Finset.mem_filter.1 hW).1
    · refine Set.Subset.antisymm (fun x hx => ?_) (hXS ▸ Set.biUnion_subset_biUnion_left
        fun Z hZ => (Finset.mem_filter.1 hZ).1)
      rw [hXS] at hx
      obtain ⟨Z, hZ, hxZ⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨M, hZM, hM⟩ := S.exists_le_maximal hZ
      exact Set.mem_iUnion₂.2 ⟨M, Finset.mem_filter.2 ⟨hM.1, fun W hW h =>
        Set.Subset.antisymm h (hM.2 hW h)⟩, hZM hxZ⟩
  exact ⟨_, hmine, fun S' hS' =>
    Finset.Subset.antisymm (half _ _ hS' hmine) (half _ _ hmine hS')⟩

/-- `geo.varieties.correspondence.proof`. For closed `X ⊆ K^n` and `Y ⊆ K^m`, parts (a), (b), (c);
`Coord X` is `K[X]`, `idl X Z` the ideal of the functions that are zero on `Z`. -/
theorem correspondence [IsAlgClosed K] {n m : ℕ} {X : Set (Fin n → K)} {Y : Set (Fin m → K)}
    (hX : Closed X) (hY : Closed Y) :
    (Set.BijOn (idl X) {Z | Closed Z ∧ Z ⊆ X} {J | J.radical = J} ∧
      (∀ Z Z', Closed Z → Closed Z' → Z ⊆ X → Z' ⊆ X → (idl X Z ≤ idl X Z' ↔ Z' ⊆ Z)) ∧
      Set.BijOn (fun x => idl X {x}) X {J | J.IsMaximal} ∧
      Set.BijOn (idl X) {Z | Closed Z ∧ Z ⊆ X ∧ Irr Z} {J | J.IsPrime}) ∧
    ((∀ α : Coord Y →ₐ[K] Coord X, ∃! φ : PolyMap X Y, φ.pull = α) ∧
      (Isom X Y ↔ Nonempty (Coord X ≃ₐ[K] Coord Y))) ∧
    ∃! S : Finset (Set (Fin n → K)), IsComponents X S := by
  refine ⟨⟨bij_ideals hX, fun Z Z' hZ _ h h' => idl_le_iff hZ h h', bij_points hX, ?_⟩,
    ⟨exists_unique_map hY, isom_iff hX hY⟩, components hX⟩
  refine ⟨fun Z hZ => (irr_iff_prime hZ.1 hZ.2.1).1 hZ.2.2,
    (bij_ideals hX).injOn.mono (fun Z hZ => And.intro (And.left hZ) (And.left (And.right hZ))), fun J hJ => ?_⟩
  obtain ⟨Z, hZ, rfl⟩ := (bij_ideals hX).surjOn (show J.radical = J from hJ.radical)
  exact ⟨Z, ⟨hZ.1, hZ.2, (irr_iff_prime hZ.1 hZ.2).2 hJ⟩, rfl⟩

end Arche.Lessons.Varieties.Correspondence
