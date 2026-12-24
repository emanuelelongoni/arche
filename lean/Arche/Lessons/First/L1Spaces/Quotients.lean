import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# The quotient of a vector space

The operations on cosets, the maps out of a quotient, the isomorphism theorem, and the
description of cosets as solution sets. In the first theorem the quotient is the set of the
cosets themselves, so that nothing about Mathlib's quotient module is taken for granted.
Afterwards Mathlib's `V ⧸ W` stands for the quotient.
-/

namespace Arche.Lessons.First.L1Spaces.Quotients

universe u v w

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- The coset `v + W = {v + w : w ∈ W}` of a set `W` of vectors. -/
abbrev coset (W : Set V) (v : V) : Set V := {x | ∃ w ∈ W, x = v + w}

/-- The set of all cosets of `W`. -/
abbrev Cosets (W : Set V) : Type v := {S : Set V // ∃ v, S = coset W v}

/-- The coset of `v` as an element of the set of all cosets. -/
abbrev cls (W : Set V) (v : V) : Cosets W := ⟨coset W v, v, rfl⟩

/-- Two cosets of an additive subgroup are equal exactly if the difference is in it. -/
theorem coset_eq_iff (W : AddSubgroup V) (v v' : V) :
    coset (W : Set V) v = coset W v' ↔ v - v' ∈ W := by
  constructor
  · intro h
    have hv : v ∈ coset (W : Set V) v := ⟨0, W.zero_mem, by simp⟩
    rw [h] at hv
    obtain ⟨w, hw, e⟩ := hv
    have : v - v' = w := by rw [e]; abel
    rw [this]; exact hw
  · intro h
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(v - v') + w, W.add_mem h hw, by abel⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨-(v - v') + w, W.add_mem (W.neg_mem h) hw, by abel⟩

theorem coset_eq_iff' (W : Submodule K V) (v v' : V) :
    coset (W : Set V) v = coset W v' ↔ v - v' ∈ W :=
  coset_eq_iff W.toAddSubgroup v v'

/-- Step 1, addition. -/
theorem add_well_defined (W : Submodule K V) {v₁ v v₁' v' : V}
    (h : coset (W : Set V) v₁ = coset W v) (h' : coset (W : Set V) v₁' = coset W v') :
    coset (W : Set V) (v₁ + v₁') = coset W (v + v') := by
  rw [coset_eq_iff'] at *
  have e : v₁ + v₁' - (v + v') = (v₁ - v) + (v₁' - v') := by abel
  rw [e]; exact W.add_mem h h'

/-- Step 1, scaling. -/
theorem smul_well_defined (W : Submodule K V) (r : K) {v₁ v : V}
    (h : coset (W : Set V) v₁ = coset W v) :
    coset (W : Set V) (r • v₁) = coset W (r • v) := by
  rw [coset_eq_iff'] at *
  rw [← smul_sub]; exact W.smul_mem r h

/-- Step 2. The operations on representatives make the set of cosets a vector space, and each law
is the law for the chosen vectors. Step 3. The projection is linear and surjective with
kernel `W`. -/
theorem cosets_vector_space (W : Submodule K V) :
    ∃ (_ : AddCommGroup (Cosets (W : Set V))) (_ : Module K (Cosets (W : Set V))),
      (∀ v v' : V, cls (W : Set V) v + cls W v' = cls W (v + v')) ∧
      (∀ (r : K) (v : V), r • cls (W : Set V) v = cls W (r • v)) ∧
      (0 : Cosets (W : Set V)) = cls W (0 : V) ∧
      (∀ v : V, -cls (W : Set V) v = cls W (-v)) ∧
      ∃ π : V →ₗ[K] Cosets (W : Set V),
        (∀ v, π v = cls W v) ∧ Function.Surjective π ∧ LinearMap.ker π = W := by
  let rep : Cosets (W : Set V) → V := fun S => S.2.choose
  have hrep : ∀ v, coset (W : Set V) (rep (cls W v)) = coset W v :=
    fun v => ((cls (W : Set V) v).2.choose_spec).symm
  obtain ⟨add, hadd⟩ : ∃ add : Cosets (W : Set V) → Cosets (W : Set V) → Cosets (W : Set V),
      ∀ v v' : V, add (cls (W : Set V) v) (cls (W : Set V) v') = cls (W : Set V) (v + v') :=
    ⟨fun S T => cls W (rep S + rep T), fun v v' =>
      Subtype.ext (add_well_defined W (hrep v) (hrep v'))⟩
  obtain ⟨sm, hsm⟩ : ∃ sm : K → Cosets (W : Set V) → Cosets (W : Set V),
      ∀ (r : K) (v : V), sm r (cls (W : Set V) v) = cls (W : Set V) (r • v) :=
    ⟨fun r S => cls W (r • rep S), fun r v => Subtype.ext (smul_well_defined W r (hrep v))⟩
  have hsurj : ∀ S : Cosets (W : Set V), ∃ v, S = cls (W : Set V) v := by
    rintro ⟨S, v, rfl⟩; exact ⟨v, rfl⟩
  let _ : Zero (Cosets (W : Set V)) := ⟨cls (W : Set V) (0 : V)⟩
  let _ : Add (Cosets (W : Set V)) := ⟨add⟩
  let _ : Neg (Cosets (W : Set V)) := ⟨sm (-1)⟩
  let grp : AddCommGroup (Cosets (W : Set V)) :=
    { add := add
      zero := cls (W : Set V) (0 : V)
      neg := sm (-1)
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := by
        intro a b c
        obtain ⟨a, rfl⟩ := hsurj a
        obtain ⟨b, rfl⟩ := hsurj b
        obtain ⟨c, rfl⟩ := hsurj c
        change add (add _ _) _ = add _ (add _ _)
        rw [hadd, hadd, hadd, hadd, add_assoc]
      zero_add := by
        intro a
        obtain ⟨a, rfl⟩ := hsurj a
        change add (cls (W : Set V) (0 : V)) _ = _
        rw [hadd, zero_add]
      add_zero := by
        intro a
        obtain ⟨a, rfl⟩ := hsurj a
        change add _ (cls (W : Set V) (0 : V)) = _
        rw [hadd, add_zero]
      neg_add_cancel := by
        intro a
        obtain ⟨a, rfl⟩ := hsurj a
        change add (sm (-1) _) _ = cls (W : Set V) (0 : V)
        rw [hsm, hadd, neg_one_smul, neg_add_cancel]
      add_comm := by
        intro a b
        obtain ⟨a, rfl⟩ := hsurj a
        obtain ⟨b, rfl⟩ := hsurj b
        change add _ _ = add _ _
        rw [hadd, hadd, add_comm] }
  let mod : Module K (Cosets (W : Set V)) :=
    { smul := sm
      one_smul := by
        intro a
        obtain ⟨a, rfl⟩ := hsurj a
        change sm 1 _ = _
        rw [hsm, one_smul]
      mul_smul := by
        intro r s a
        obtain ⟨a, rfl⟩ := hsurj a
        change sm (r * s) _ = sm r (sm s _)
        rw [hsm, hsm, hsm, mul_smul]
      smul_zero := by
        intro r
        change sm r (cls (W : Set V) (0 : V)) = cls (W : Set V) (0 : V)
        rw [hsm, smul_zero]
      smul_add := by
        intro r a b
        obtain ⟨a, rfl⟩ := hsurj a
        obtain ⟨b, rfl⟩ := hsurj b
        change sm r (add _ _) = add (sm r _) (sm r _)
        rw [hadd, hsm, hsm, hsm, hadd, smul_add]
      add_smul := by
        intro r s a
        obtain ⟨a, rfl⟩ := hsurj a
        change sm (r + s) _ = add (sm r _) (sm s _)
        rw [hsm, hsm, hsm, hadd, add_smul]
      zero_smul := by
        intro a
        obtain ⟨a, rfl⟩ := hsurj a
        change sm 0 _ = cls (W : Set V) (0 : V)
        rw [hsm, zero_smul] }
  refine ⟨grp, mod, hadd, hsm, rfl, ?_, ?_⟩
  · intro v
    change sm (-1) _ = _
    rw [hsm, neg_one_smul]
  · let π : V →ₗ[K] Cosets (W : Set V) :=
      { toFun := fun v => cls (W : Set V) v
        map_add' := fun v v' => (hadd v v').symm
        map_smul' := fun r v => (hsm r v).symm }
    refine ⟨π, fun _ => rfl, ?_, ?_⟩
    · intro S
      obtain ⟨v, rfl⟩ := hsurj S
      exact ⟨v, rfl⟩
    · ext v
      rw [LinearMap.mem_ker]
      change cls (W : Set V) v = cls (W : Set V) (0 : V) ↔ _
      rw [Subtype.ext_iff]
      change coset (W : Set V) v = coset W 0 ↔ _
      rw [coset_eq_iff', sub_zero]

/-- Step 4. If scaling of cosets is independent of the choice, the subgroup is a subspace. -/
theorem subspace_of_scaling (W : AddSubgroup V)
    (h : ∀ (r : K) (v v' : V), coset (W : Set V) v = coset W v' →
      coset (W : Set V) (r • v) = coset W (r • v')) (r : K) {w : V} (hw : w ∈ W) :
    r • w ∈ W := by
  have h0 : coset (W : Set V) w = coset W 0 := by
    rw [coset_eq_iff, sub_zero]; exact hw
  have h1 := h r w 0 h0
  rw [coset_eq_iff, smul_zero, sub_zero] at h1
  exact h1

/-- `lin.spaces.quotient-operations.proof`. (a) Sums and multiples of cosets do not depend on the
representatives and make the set of cosets a vector space; (b) the projection is linear and
surjective with kernel `W`; (c) only for subspaces is scaling of cosets well defined. -/
theorem quotient_operations :
    (∀ W : Submodule K V,
      (∀ v₁ v v₁' v' : V, coset (W : Set V) v₁ = coset W v → coset (W : Set V) v₁' = coset W v' →
        coset (W : Set V) (v₁ + v₁') = coset W (v + v')) ∧
      (∀ (r : K) (v₁ v : V), coset (W : Set V) v₁ = coset W v →
        coset (W : Set V) (r • v₁) = coset W (r • v)) ∧
      ∃ (_ : AddCommGroup (Cosets (W : Set V))) (_ : Module K (Cosets (W : Set V))),
        (∀ v v' : V, cls (W : Set V) v + cls W v' = cls W (v + v')) ∧
        (∀ (r : K) (v : V), r • cls (W : Set V) v = cls W (r • v)) ∧
        (0 : Cosets (W : Set V)) = cls W (0 : V) ∧
        (∀ v : V, -cls (W : Set V) v = cls W (-v)) ∧
        ∃ π : V →ₗ[K] Cosets (W : Set V),
          (∀ v, π v = cls W v) ∧ Function.Surjective π ∧ LinearMap.ker π = W) ∧
    (∀ W : AddSubgroup V,
      (∀ (r : K) (v v' : V), coset (W : Set V) v = coset W v' →
        coset (W : Set V) (r • v) = coset W (r • v')) →
      ∃ W' : Submodule K V, (W' : Set V) = W) :=
  ⟨fun W => ⟨fun _ _ _ _ => add_well_defined W, fun r _ _ => smul_well_defined W r,
      cosets_vector_space W⟩,
    fun W h => ⟨{ W with smul_mem' := fun r _ hw => subspace_of_scaling W h r hw }, rfl⟩⟩

section Maps

variable {Y : Type w} [AddCommGroup Y] [Module K Y]

/-- Step 1. The value on a coset is forced. -/
theorem forced (W : Submodule K V) {S S' : (V ⧸ W) →ₗ[K] Y}
    (h : S ∘ₗ W.mkQ = S' ∘ₗ W.mkQ) : S = S' := by
  apply LinearMap.ext
  intro q
  obtain ⟨v, rfl⟩ := W.mkQ_surjective q
  exact LinearMap.congr_fun h v

/-- Step 2. The forced value depends only on the coset, and the map is linear. -/
theorem descends (W : Submodule K V) (T : V →ₗ[K] Y) (hT : ∀ w ∈ W, T w = 0) :
    ∃ S : (V ⧸ W) →ₗ[K] Y, ∀ v : V, S (Submodule.Quotient.mk v) = T v := by
  have hwd : ∀ v v' : V, (Submodule.quotientRel W) v v' → T v = T v' := by
    intro v v' h
    have h1 : v - v' ∈ W := (Submodule.quotientRel_def W).1 h
    have h2 : T v - T v' = 0 := by rw [← map_sub]; exact hT _ h1
    exact sub_eq_zero.1 h2
  exact ⟨{ toFun := Quotient.lift T hwd
           map_add' := by
             intro p q
             obtain ⟨v, rfl⟩ := W.mkQ_surjective p
             obtain ⟨v', rfl⟩ := W.mkQ_surjective q
             exact map_add T v v'
           map_smul' := by
             intro r q
             obtain ⟨v, rfl⟩ := W.mkQ_surjective q
             exact map_smul T r v }, fun _ => rfl⟩

/-- `lin.spaces.quotient-maps.proof`. (a) A linear map that is zero on `W` factors through the
projection in exactly one way, by `v + W ↦ T v`; (b) the image and the kernel of the factor;
(c) composition with the projection is an isomorphism onto the maps that are zero on `W`. -/
theorem quotient_maps (W : Submodule K V) :
    (∀ T : V →ₗ[K] Y, (∀ w ∈ W, T w = 0) →
      ∃ S : (V ⧸ W) →ₗ[K] Y, S ∘ₗ W.mkQ = T ∧
        (∀ S' : (V ⧸ W) →ₗ[K] Y, S' ∘ₗ W.mkQ = T → S' = S) ∧
        (∀ v : V, S (Submodule.Quotient.mk v) = T v) ∧
        LinearMap.range S = LinearMap.range T ∧
        (LinearMap.ker S : Set (V ⧸ W)) =
          {q | ∃ v ∈ LinearMap.ker T, q = Submodule.Quotient.mk v}) ∧
    ∃ Z : Submodule K (V →ₗ[K] Y), (∀ T, T ∈ Z ↔ ∀ w ∈ W, T w = 0) ∧
      ∃ e : ((V ⧸ W) →ₗ[K] Y) ≃ₗ[K] Z, ∀ S, (e S : V →ₗ[K] Y) = S ∘ₗ W.mkQ := by
  constructor
  · intro T hT
    obtain ⟨S, hS⟩ := descends W T hT
    have hc : S ∘ₗ W.mkQ = T := LinearMap.ext hS
    refine ⟨S, hc, fun S' h => forced W (h.trans hc.symm), hS, ?_, ?_⟩
    · ext y
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨v, rfl⟩ := W.mkQ_surjective q
        exact ⟨v, (hS v).symm⟩
      · rintro ⟨v, rfl⟩
        exact ⟨Submodule.Quotient.mk v, hS v⟩
    · ext q
      constructor
      · intro hq
        obtain ⟨v, rfl⟩ := W.mkQ_surjective q
        exact ⟨v, LinearMap.mem_ker.2 ((hS v).symm.trans hq), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact (hS v).trans hv
  · let Z : Submodule K (V →ₗ[K] Y) :=
      { carrier := {T | ∀ w ∈ W, T w = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {S T} hS hT w hw => by
          rw [LinearMap.add_apply, hS w hw, hT w hw, add_zero]
        smul_mem' := fun r T hT w hw => by
          rw [LinearMap.smul_apply, hT w hw, smul_zero] }
    have hzero : ∀ S : (V ⧸ W) →ₗ[K] Y, S ∘ₗ W.mkQ ∈ Z := by
      intro S w hw
      have : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).2 hw
      rw [LinearMap.comp_apply, this, map_zero]
    let c : ((V ⧸ W) →ₗ[K] Y) →ₗ[K] Z :=
      { toFun := fun S => ⟨S ∘ₗ W.mkQ, hzero S⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨Z, fun _ => Iff.rfl, LinearEquiv.ofBijective c ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro S S' h
      exact forced W (congrArg Subtype.val h)
    · rintro ⟨T, hT⟩
      obtain ⟨S, hS⟩ := descends W T hT
      exact ⟨S, Subtype.ext (LinearMap.ext hS)⟩

/-- Step 1 of the isomorphism theorem. -/
theorem quotient_by_kernel (T : V →ₗ[K] Y) :
    ∃ e : (V ⧸ LinearMap.ker T) ≃ₗ[K] LinearMap.range T,
      ∀ v : V, (e (Submodule.Quotient.mk v) : Y) = T v := by
  obtain ⟨S, -, -, hS, himage, hker⟩ :=
    (quotient_maps (Y := Y) (LinearMap.ker T)).1 T (fun _ hw => hw)
  have hker0 : LinearMap.ker S = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    have hq' : q ∈ (LinearMap.ker S : Set (V ⧸ LinearMap.ker T)) := hq
    rw [hker] at hq'
    obtain ⟨v, hv, rfl⟩ := hq'
    exact (Submodule.Quotient.mk_eq_zero _).2 hv
  have hinj : Function.Injective S := LinearMap.ker_eq_bot.1 hker0
  have hmem : ∀ q, S q ∈ LinearMap.range T := fun q => himage ▸ LinearMap.mem_range_self S q
  refine ⟨LinearEquiv.ofBijective (S.codRestrict _ hmem) ⟨?_, ?_⟩, hS⟩
  · intro p q h
    exact hinj (congrArg Subtype.val h)
  · rintro ⟨y, hy⟩
    rw [← himage] at hy
    obtain ⟨q, hq⟩ := hy
    exact ⟨q, Subtype.ext hq⟩

end Maps

/-- Step 2 of the isomorphism theorem. -/
theorem complement_iso (W C : Submodule K V) (hsum : W ⊔ C = ⊤) (hint : W ⊓ C = ⊥) :
    ∃ e : C ≃ₗ[K] V ⧸ W, ∀ c : C, e c = Submodule.Quotient.mk (c : V) := by
  let p : C →ₗ[K] V ⧸ W := W.mkQ ∘ₗ C.subtype
  have hker : LinearMap.ker p = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    have hcW : (c : V) ∈ W := (Submodule.Quotient.mk_eq_zero W).1 hc
    have h0 : (c : V) ∈ W ⊓ C := ⟨hcW, c.2⟩
    rw [hint] at h0
    exact Subtype.ext h0
  refine ⟨LinearEquiv.ofBijective p ⟨LinearMap.ker_eq_bot.1 hker, ?_⟩, fun _ => rfl⟩
  intro q
  obtain ⟨v, rfl⟩ := W.mkQ_surjective q
  have hv : v ∈ W ⊔ C := hsum ▸ Submodule.mem_top
  obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
  refine ⟨⟨c, hc⟩, (Submodule.Quotient.eq W).2 ?_⟩
  have : c - (w + c) = -w := by abel
  change c - (w + c) ∈ W
  rw [this]; exact W.neg_mem hw

/-- `lin.spaces.isomorphism.proof`. (a) `v + ker T ↦ T v` is a well defined isomorphism from
`V / ker T` to the image of `T`. (b) If `V = W ⊕ C`, then `c ↦ c + W` is an isomorphism from `C`
to `V / W`, and any two complements of `W` are isomorphic. -/
theorem isomorphism :
    (∀ (Y : Type w) [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y),
      ∃ e : (V ⧸ LinearMap.ker T) ≃ₗ[K] LinearMap.range T,
        ∀ v : V, (e (Submodule.Quotient.mk v) : Y) = T v) ∧
    (∀ W C : Submodule K V, W ⊔ C = ⊤ → W ⊓ C = ⊥ →
      ∃ e : C ≃ₗ[K] V ⧸ W, ∀ c : C, e c = Submodule.Quotient.mk (c : V)) ∧
    (∀ W C C' : Submodule K V, W ⊔ C = ⊤ → W ⊓ C = ⊥ → W ⊔ C' = ⊤ → W ⊓ C' = ⊥ →
      Nonempty (C ≃ₗ[K] C')) := by
  refine ⟨fun Y _ _ T => quotient_by_kernel T, complement_iso, ?_⟩
  intro W C C' h1 h2 h3 h4
  obtain ⟨e, -⟩ := complement_iso W C h1 h2
  obtain ⟨e', -⟩ := complement_iso W C' h3 h4
  exact ⟨e.trans e'.symm⟩

/-- Step 1. A nonempty solution set is a shift of the kernel, by any of its vectors. -/
theorem solutions_shift {Y : Type w} [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y) (b : Y)
    {v₀ : V} (h₀ : T v₀ = b) : {v | T v = b} = coset (LinearMap.ker T : Set V) v₀ := by
  ext v
  constructor
  · intro hv
    have hv' : T v = b := hv
    refine ⟨v - v₀, ?_, by abel⟩
    change T (v - v₀) = 0
    rw [map_sub, hv', h₀, sub_self]
  · rintro ⟨n, hn, rfl⟩
    have hn' : T n = 0 := hn
    change T (v₀ + n) = b
    rw [map_add, hn', h₀, add_zero]

/-- Step 2. A shifted subspace is given by an equation in the quotient. -/
theorem shift_equation (W : Submodule K V) (v₀ : V) :
    coset (W : Set V) v₀ = {v | W.mkQ v = W.mkQ v₀} := by
  ext v
  change _ ↔ (Submodule.Quotient.mk v : V ⧸ W) = Submodule.Quotient.mk v₀
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [add_sub_cancel_left]; exact hw
  · intro h
    exact ⟨v - v₀, h, by abel⟩

/-- `lin.spaces.cosets-are-solutions.proof`. For a nonempty set `S` of vectors: `S` is the solution
set of a linear equation if and only if it is a shifted subspace `v₀ + W`; then `W` is the set of
the differences of vectors of `S`, and every vector of `S` can be `v₀`. -/
theorem cosets_are_solutions (S : Set V) (hS : S.Nonempty) :
    ((∃ (Y : Type v) (_ : AddCommGroup Y) (_ : Module K Y) (T : V →ₗ[K] Y) (b : Y),
        S = {v | T v = b}) ↔
      ∃ (W : Submodule K V) (v₀ : V), S = coset (W : Set V) v₀) ∧
    (∀ (Y : Type w) [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y) (b : Y),
      S = {v | T v = b} → ∀ v₀ ∈ S, S = coset (LinearMap.ker T : Set V) v₀) ∧
    (∀ (W : Submodule K V) (v₀ : V), S = coset (W : Set V) v₀ →
      (W : Set V) = {x | ∃ s ∈ S, ∃ s' ∈ S, x = s - s'} ∧
      ∀ s ∈ S, S = coset (W : Set V) s) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨Y, _, _, T, b, rfl⟩
    obtain ⟨v₀, h₀⟩ := hS
    exact ⟨LinearMap.ker T, v₀, solutions_shift T b h₀⟩
  · rintro ⟨W, v₀, rfl⟩
    exact ⟨V ⧸ W, inferInstance, inferInstance, W.mkQ, W.mkQ v₀, shift_equation W v₀⟩
  · intro Y _ _ T b h v₀ h₀
    rw [h] at h₀
    rw [h]
    exact solutions_shift T b h₀
  · rintro W v₀ rfl
    constructor
    · ext x
      constructor
      · intro hx
        exact ⟨v₀ + x, ⟨x, hx, rfl⟩, v₀, ⟨0, W.zero_mem, by simp⟩, by abel⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, _, ⟨w', hw', rfl⟩, rfl⟩
        have : v₀ + w - (v₀ + w') = w - w' := by abel
        rw [this]; exact W.sub_mem hw hw'
    · rintro _ ⟨w, hw, rfl⟩
      rw [coset_eq_iff']
      have : v₀ - (v₀ + w) = -w := by abel
      rw [this]; exact W.neg_mem hw

end Arche.Lessons.First.L1Spaces.Quotients
