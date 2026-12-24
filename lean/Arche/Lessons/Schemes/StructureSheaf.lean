import Arche.Lessons.Schemes.Defs

/-!
# Where a function is invertible

Certificate for `geo.schemes.structure-sheaf.proof`. For `f ∈ Γ(X, ⊤)` Mathlib's `X.basicOpen f` is
the set of all points at which the germ of `f` is a unit. The known fact about spectra is
`O(D(a)) = A_a` for an affine open set (`IsAffineOpen.isLocalization_of_eq_basicOpen`).
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Arche.Lessons.Schemes.Defs

namespace Arche.Lessons.Schemes.StructureSheaf

variable {X : Scheme.{u}}

/-- Step 1. On an affine open set `U = Spec O(U)` the germ of `f` at the prime ideal `p` is a unit
exactly if `f` is not in `p`: the stalk is the ring of fractions at `p`. -/
theorem unit_iff {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, ⊤)) (p : Spec Γ(X, U)) :
    IsUnit (X.presheaf.germ ⊤ (hU.fromSpec p) trivial f) ↔
      p ∈ {q : Spec Γ(X, U) | (res le_top f : Γ(X, U)) ∉ q.asIdeal} := by
  have hy : hU.fromSpec p ∈ U := by
    have : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
    rwa [hU.range_fromSpec] at this
  have : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
  let : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hy⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec p)) p.asIdeal :=
    hU.isLocalization_stalk' p hy
  have h := IsLocalization.AtPrime.isUnit_to_map_iff
    (X.presheaf.stalk (hU.fromSpec p)) p.asIdeal (res le_top f : Γ(X, U))
  have e : algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) (res le_top f) =
      X.presheaf.germ ⊤ (hU.fromSpec p) trivial f :=
    TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) _ hy f
  rw [← e]
  exact h

/-- Step 1. The set where `f` is invertible is open, because the affine open sets cover `X`. -/
theorem isOpen_unitSet (f : Γ(X, ⊤)) :
    IsOpen {x : X | IsUnit (X.presheaf.germ ⊤ x trivial f)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV⟩ := Opens.mem_iSup.1 ((iSup_affine_le (⊤ : X.Opens)).ge (trivial : x ∈ ⊤))
  have hA := V.2.1
  obtain ⟨p, hp⟩ : x ∈ Set.range hA.fromSpec := by rw [hA.range_fromSpec]; exact hV
  refine ⟨hA.fromSpec '' {q | (res le_top f : Γ(X, V.1)) ∉ q.asIdeal}, ?_,
    hA.fromSpec.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen _).2, p, ?_, hp⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (unit_iff hA f q).2 hq
  · subst hp
    exact (unit_iff hA f p).1 hx

/-- The sections over `U ∩ X_f`, for `U` affine, are the ring of fractions of `O(U)`. Here `f` may
be a section over a larger open set `W`. -/
theorem loc {W U : X.Opens} (hU : IsAffineOpen U) (h : U ≤ W) (f : Γ(X, W)) :
    let := (res (inf_le_left : U ⊓ X.basicOpen f ≤ U)).toAlgebra
    IsLocalization.Away (res h f) Γ(X, U ⊓ X.basicOpen f) :=
  hU.isLocalization_of_eq_basicOpen (res h f) (homOfLE inf_le_left)
    (X.basicOpen_res f (homOfLE h).op).symm

/-- A section over an affine `U` that vanishes on `U ∩ X_f` is killed by a power of `f`. -/
theorem loc_zero {W U : X.Opens} (hU : IsAffineOpen U) (h : U ≤ W) (f : Γ(X, W)) (s : Γ(X, U))
    (hs : res (inf_le_left : U ⊓ X.basicOpen f ≤ U) s = 0) : ∃ n : ℕ, res h f ^ n * s = 0 := by
  let := (res (inf_le_left : U ⊓ X.basicOpen f ≤ U)).toAlgebra
  have := loc hU h f
  obtain ⟨⟨_, n, rfl⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (res h f))
    Γ(X, U ⊓ X.basicOpen f) s).1 hs
  exact ⟨n, hc⟩

/-- A section over `U ∩ X_f`, for `U` affine, extends to `U` after multiplication by a power of
`f`. -/
theorem loc_surj {W U : X.Opens} (hU : IsAffineOpen U) (h : U ≤ W) (f : Γ(X, W))
    (t : Γ(X, U ⊓ X.basicOpen f)) : ∃ n : ℕ, ∃ s : Γ(X, U),
      res inf_le_left s = res (inf_le_left.trans h) f ^ n * t := by
  let := (res (inf_le_left : U ⊓ X.basicOpen f ≤ U)).toAlgebra
  have := loc hU h f
  obtain ⟨⟨s, _, n, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers (res h f)) t
  refine ⟨n, s, ?_⟩
  have hc' : t * res inf_le_left (res h f ^ n) = res inf_le_left s := hc
  rw [← hc', map_pow, res_res, mul_comm]

/-- Step 1. The restriction of `f` to `X_f` is a unit: the inverses on affine pieces are unique,
so they can be glued. -/
theorem isUnit_res (f : Γ(X, ⊤)) : IsUnit (res (X.basicOpen_le f) f) := by
  let ι := {V : X.Opens // IsAffineOpen V ∧ V ≤ ⊤}
  let U : ι → X.Opens := fun V => V.1 ⊓ X.basicOpen f
  have hle : ∀ i, U i ≤ X.basicOpen f := fun i => inf_le_right
  have hcov : X.basicOpen f ≤ ⨆ i, U i := by
    intro x hx
    obtain ⟨V, hV⟩ := Opens.mem_iSup.1 ((iSup_affine_le (⊤ : X.Opens)).ge (trivial : x ∈ ⊤))
    exact Opens.mem_iSup.2 ⟨V, hV, hx⟩
  have hinv : ∀ i, ∃ g : Γ(X, U i), res le_top f * g = 1 := by
    intro i
    let := (res (inf_le_left : U i ≤ i.1)).toAlgebra
    have : IsLocalization.Away _ Γ(X, U i) := loc i.2.1 le_top f
    have hu : IsUnit (res (inf_le_left : U i ≤ i.1) (res le_top f)) :=
      IsLocalization.Away.algebraMap_isUnit (S := Γ(X, U i)) (res le_top f : Γ(X, i.1))
    rw [res_res] at hu
    exact hu.exists_right_inv
  choose g hg using hinv
  obtain ⟨t, ht⟩ := exists_section U _ hle hcov g fun i j => by
    have h1 := congrArg (res (inf_le_left : U i ⊓ U j ≤ U i)) (hg i)
    have h2 := congrArg (res (inf_le_right : U i ⊓ U j ≤ U j)) (hg j)
    rw [map_mul, res_res, map_one] at h1 h2
    exact left_inv_eq_right_inv ((mul_comm _ _).trans h1) h2
  refine .of_mul_eq_one t (section_ext U _ hle hcov fun i => ?_)
  rw [map_mul, res_res, ht, map_one]
  exact hg i

/-- Step 2, for sections over an open subset `W` that is a finite union of affine open sets: a
section that vanishes where `f` is invertible is killed by a power of `f`. -/
theorem exists_pow_mul_eq_zero {W : X.Opens} {ι : Type*} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hW : ⨆ i, U i = W) (f s : Γ(X, W))
    (hs : res (X.basicOpen_le f) s = 0) : ∃ n : ℕ, f ^ n * s = 0 := by
  have hle : ∀ i, U i ≤ W := fun i => hW ▸ le_iSup U i
  have h1 : ∀ i, ∃ n : ℕ, res (hle i) f ^ n * res (hle i) s = 0 := fun i => by
    refine loc_zero (hU i) (hle i) f _ ?_
    rw [res_res, ← res_res (X.basicOpen_le f) inf_le_right, hs, map_zero]
  choose n hn using h1
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, section_ext U W hle hW.ge fun i => ?_⟩
  have : n i ≤ N := hN ⟨i, rfl⟩
  rw [map_mul, map_pow, map_zero, ← Nat.sub_add_cancel this, pow_add, mul_assoc, hn, mul_zero]

/-- Step 3. A section over `X_f` extends to `X` after multiplication by a power of `f`, if `X` and
the intersections of the pieces have finite affine covers. -/
theorem exists_extension {ι : Type*} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hX : ⨆ i, U i = ⊤)
    (hUU : ∀ i j, ∃ (κ : Type) (_ : Finite κ) (V : κ → X.Opens),
      (∀ k, IsAffineOpen (V k)) ∧ ⨆ k, V k = U i ⊓ U j)
    (f : Γ(X, ⊤)) (t : Γ(X, X.basicOpen f)) :
    ∃ n : ℕ, ∃ s : Γ(X, ⊤), res (X.basicOpen_le f) s = res (X.basicOpen_le f) f ^ n * t := by
  -- one exponent for all pieces
  have h1 : ∀ i, ∃ n : ℕ, ∃ s : Γ(X, U i), res inf_le_left s =
      res (inf_le_left.trans le_top) f ^ n * res (inf_le_right : U i ⊓ X.basicOpen f ≤ _) t :=
    fun i => loc_surj (hU i) le_top f _
  choose n s hs using h1
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  obtain ⟨s', hs'⟩ : ∃ s' : ∀ i, Γ(X, U i), ∀ i, res inf_le_left (s' i) =
      res le_top f ^ N * res (inf_le_right : U i ⊓ X.basicOpen f ≤ _) t := by
    refine ⟨fun i => res le_top f ^ (N - n i) * s i, fun i => ?_⟩
    have : n i ≤ N := hN ⟨i, rfl⟩
    rw [map_mul, map_pow, res_res, hs, ← mul_assoc, ← pow_add, Nat.sub_add_cancel this]
  -- the differences vanish where `f` is invertible
  have h2 : ∀ i j, ∃ k : ℕ, res le_top f ^ k * (res (inf_le_left : U i ⊓ U j ≤ U i) (s' i) -
      res (inf_le_right : U i ⊓ U j ≤ U j) (s' j)) = 0 := by
    intro i j
    obtain ⟨κ, _, V, hV, hVU⟩ := hUU i j
    refine exists_pow_mul_eq_zero V hV hVU _ _ ?_
    set f' : Γ(X, U i ⊓ U j) := res le_top f
    have hb : X.basicOpen f' ≤ X.basicOpen f := by
      rw [X.basicOpen_res f (homOfLE le_top).op]; exact inf_le_right
    have hi : X.basicOpen f' ≤ U i ⊓ X.basicOpen f :=
      le_inf ((X.basicOpen_le f').trans inf_le_left) hb
    have hj : X.basicOpen f' ≤ U j ⊓ X.basicOpen f :=
      le_inf ((X.basicOpen_le f').trans inf_le_right) hb
    have ei := congrArg (res hi) (hs' i)
    have ej := congrArg (res hj) (hs' j)
    rw [map_mul, map_pow, res_res, res_res, res_res] at ei ej
    rw [map_sub, res_res, res_res, ei, ej, sub_self]
  choose k hk using h2
  obtain ⟨K, hK⟩ := (Set.finite_range fun p : ι × ι => k p.1 p.2).bddAbove
  -- glue the sections `f ^ K * s' i`
  obtain ⟨r, hr⟩ := exists_section U ⊤ (fun _ => le_top) hX.ge
    (fun i => res le_top f ^ K * s' i) fun i j => by
      have : k i j ≤ K := hK ⟨(i, j), rfl⟩
      rw [map_mul, map_pow, map_mul, map_pow, res_res, res_res, ← sub_eq_zero, ← mul_sub,
        ← Nat.sub_add_cancel this, pow_add, mul_assoc, hk, mul_zero]
  refine ⟨K + N, r, section_ext (fun i => U i ⊓ X.basicOpen f) _ (fun _ => inf_le_right) ?_
    fun i => ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hX.ge (trivial : x ∈ ⊤))
    exact Opens.mem_iSup.2 ⟨i, hi, hx⟩
  · rw [res_res, ← res_res le_top (inf_le_left : U i ⊓ X.basicOpen f ≤ U i), hr, map_mul, map_pow,
      hs', map_mul, map_pow, res_res, res_res, pow_add, mul_assoc]

/-- The map `Γ(X)_f → O(X_f)`, `s / f ^ n ↦ s * f ^ (-n)`. -/
noncomputable def fracMap (f : Γ(X, ⊤)) : Localization.Away f →+* Γ(X, X.basicOpen f) :=
  IsLocalization.Away.lift (S := Localization.Away f) f (g := res (X.basicOpen_le f)) (isUnit_res f)

theorem fracMap_mk (f s : Γ(X, ⊤)) (n : ℕ) :
    fracMap f (Localization.mk s ⟨f ^ n, n, rfl⟩) * res (X.basicOpen_le f) f ^ n =
      res (X.basicOpen_le f) s := by
  have h : ∀ a, fracMap f (algebraMap _ _ a) = res (X.basicOpen_le f) a :=
    IsLocalization.Away.lift_eq (S := Localization.Away f) f (isUnit_res f)
  rw [← map_pow, ← h, ← h, ← map_mul, Localization.mk_eq_mk']
  congr 1
  exact IsLocalization.mk'_spec (M := Submonoid.powers f) (Localization.Away f) s ⟨f ^ n, n, rfl⟩

/-- The last claim: `Γ(X)_f → O(X_f)` is bijective in the situation of (c). -/
theorem fracMap_bijective {ι : Type*} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hX : ⨆ i, U i = ⊤)
    (hUU : ∀ i j, ∃ (κ : Type) (_ : Finite κ) (V : κ → X.Opens),
      (∀ k, IsAffineOpen (V k)) ∧ ⨆ k, V k = U i ⊓ U j)
    (f : Γ(X, ⊤)) : Function.Bijective (fracMap f) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Localization.induction_on with
    | H y =>
      obtain ⟨s, _, n, rfl⟩ := y
      have h := fracMap_mk f s n
      rw [hz, zero_mul] at h
      obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero U hU hX f s h.symm
      rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
      exact ⟨⟨f ^ k, k, rfl⟩, hk⟩
  · intro t
    obtain ⟨n, s, hs⟩ := exists_extension U hU hX hUU f t
    refine ⟨Localization.mk s ⟨f ^ n, n, rfl⟩, ?_⟩
    refine ((isUnit_res f).pow n).mul_left_injective ?_
    change _ * _ = _ * _
    rw [fracMap_mk, hs, mul_comm]

/-- Certifies `geo.schemes.structure-sheaf.proof`: (a), (b), (c) and the isomorphism
`Γ(X)_f ≅ O(X_f)`. -/
theorem main (X : Scheme.{u}) (f : Γ(X, ⊤)) :
    -- (a)
    ((X.basicOpen f : Set X) = {x | IsUnit (X.presheaf.germ ⊤ x trivial f)} ∧
      IsOpen {x : X | IsUnit (X.presheaf.germ ⊤ x trivial f)} ∧
      (∀ (U : X.Opens) (hU : IsAffineOpen U),
        hU.fromSpec ⁻¹' {x | IsUnit (X.presheaf.germ ⊤ x trivial f)} =
          {p : Spec Γ(X, U) | (res le_top f : Γ(X, U)) ∉ p.asIdeal}) ∧
      IsUnit (res (X.basicOpen_le f) f)) ∧
    -- (b) and (c)
    (∀ (m : ℕ) (U : Fin m → X.Opens), (∀ i, IsAffineOpen (U i)) → ⨆ i, U i = ⊤ →
      (∀ s : Γ(X, ⊤), res (X.basicOpen_le f) s = 0 → ∃ n : ℕ, f ^ n * s = 0) ∧
      ((∀ i j, ∃ (κ : Type) (_ : Finite κ) (V : κ → X.Opens),
          (∀ k, IsAffineOpen (V k)) ∧ ⨆ k, V k = U i ⊓ U j) →
        (∀ t : Γ(X, X.basicOpen f), ∃ n : ℕ, ∃ s : Γ(X, ⊤),
          res (X.basicOpen_le f) s = res (X.basicOpen_le f) f ^ n * t) ∧
        Function.Bijective (fracMap f))) ∧
    -- the case of an affine scheme
    (IsAffine X → Function.Bijective (fracMap f)) := by
  refine ⟨⟨?_, isOpen_unitSet f, fun U hU => Set.ext fun p => unit_iff hU f p, isUnit_res f⟩,
    fun m U hU hX => ⟨exists_pow_mul_eq_zero U hU hX f, fun hUU =>
      ⟨exists_extension U hU hX hUU f, fracMap_bijective U hU hX hUU f⟩⟩, fun _ => ?_⟩
  · ext x; exact X.mem_basicOpen_top f x
  · exact fracMap_bijective (fun _ : Fin 1 => ⊤) (fun _ => isAffineOpen_top X) (by simp)
      (fun _ _ => ⟨Fin 1, inferInstance, fun _ => ⊤, fun _ => isAffineOpen_top X, by simp⟩) f

end Arche.Lessons.Schemes.StructureSheaf
