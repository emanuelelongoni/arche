import Arche.Lessons.Actions.Torsors
import Arche.Lessons.First.W7Embeddings.Count
import Arche.Lessons.First.W7Embeddings.Extend
import Arche.Lessons.First.W7Embeddings.Normal

/-!
# Galois means that the embeddings form a torsor

Certifies `fld.symmetry.torsor.proof`. Mathlib's `IsGalois` and its theorems are not used: Galois
means, as in the atom, that only the elements of `K` are fixed by all automorphisms.
-/

namespace Arche.Lessons.First.W7Symmetry.Torsor

open Polynomial IntermediateField Module
open W7Embeddings.SharedCount W7Embeddings.Normal
open Arche.Lessons.Actions.Torsors (Free)

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]

variable (K L) in
/-- `fld.galois.group`: only the elements of `K` are fixed by all automorphisms over `K`. -/
def IsGal : Prop :=
  ∀ a : L, (∀ g : L ≃ₐ[K] L, g a = a) → a ∈ Set.range (algebraMap K L)

variable (K L Ω) in
/-- The set `X` of the embeddings `L → Ω` that fix `K`. -/
def Emb : Type _ := L →ₐ[K] Ω

instance : FunLike (Emb K L Ω) L Ω := inferInstanceAs (FunLike (L →ₐ[K] Ω) L Ω)

/-- The action `g · x = x ∘ g⁻¹`. -/
instance : MulAction (L ≃ₐ[K] L) (Emb K L Ω) where
  smul g x := AlgHom.comp x (g⁻¹ : L ≃ₐ[K] L).toAlgHom
  one_smul _ := rfl
  mul_smul g h x := AlgHom.ext fun a => congrArg x (by rw [mul_inv_rev]; rfl)

theorem smul_apply (g : L ≃ₐ[K] L) (x : Emb K L Ω) (a : L) : (g • x) a = x (g⁻¹ a) := rfl

/-! ### Step 1 -/

/-- If `x ∘ g⁻¹ = x`, then `g = 1`, because `x` is injective. -/
theorem free : Free (L ≃ₐ[K] L) (Emb K L Ω) := by
  intro g x h
  have h1 : g⁻¹ = 1 := AlgEquiv.ext fun a =>
    (AlgHom.toRingHom (x : L →ₐ[K] Ω)).injective (DFunLike.congr_fun h a)
  exact inv_eq_one.mp h1

/-- So `g ↦ g · x` is injective. -/
theorem orbit_injective (x : Emb K L Ω) : Function.Injective fun g : L ≃ₐ[K] L => g • x :=
  fun _ _ h => Actions.Torsors.cancel_at free h

/-- `X` is the set counted in `fld.embeddings.count`, so `|X| ≤ [L : K]`. -/
theorem card_emb [FiniteDimensional K L] :
    Finite (Emb K L Ω) ∧ Nat.card (Emb K L Ω) ≤ finrank K L := by
  have h := W7Embeddings.Count.step1 (L := L) (algebraMap K Ω)
  have := h.1
  exact ⟨Finite.of_equiv _ (Ext.algHom (K := K) (L := L) (Ω := Ω)),
    (Nat.card_congr (Ext.algHom (K := K) (L := L) (Ω := Ω))).symm.trans_le h.2⟩

theorem card_le (x : Emb K L Ω) [FiniteDimensional K L] :
    Finite (L ≃ₐ[K] L) ∧ Nat.card (L ≃ₐ[K] L) ≤ Nat.card (Emb K L Ω) :=
  have := (card_emb (K := K) (L := L) (Ω := Ω)).1
  ⟨Finite.of_injective _ (orbit_injective x), Nat.card_le_card_of_injective _ (orbit_injective x)⟩

variable (K L) in
/-- The bound `|G| ≤ [L : K]` for every finite extension; the inclusion of `L` in itself is an
embedding. -/
theorem card_aut_le [FiniteDimensional K L] :
    Finite (L ≃ₐ[K] L) ∧ Nat.card (L ≃ₐ[K] L) ≤ finrank K L :=
  have h := card_le (Ω := L) (AlgHom.id K L : L →ₐ[K] L)
  ⟨h.1, h.2.trans card_emb.2⟩

/-- There is an embedding, by `fld.embeddings.extend`. -/
theorem nonempty [FiniteDimensional K L] {r : ℕ} {a : Fin r → L}
    (hgen : adjoin K (Set.range a) = ⊤)
    (hs : ∀ i, ((minpoly K (a i)).map (algebraMap K Ω)).Splits) : Nonempty (Emb K L Ω) := by
  obtain ⟨τ, hτ⟩ := W7Embeddings.Extend.base hgen (f := fun i => minpoly K (a i))
    (fun i => minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _))
    (fun i => minpoly.aeval _ _) hs
  exact ⟨({ τ with commutes' := hτ } : L →ₐ[K] Ω)⟩

/-! ### Step 2 -/

/-- If two embeddings have the same image, then `g = y⁻¹ x` is an automorphism with `y g = x`. -/
theorem compare {x y : L →ₐ[K] Ω} (h : x.fieldRange = y.fieldRange) :
    ∃ g : L ≃ₐ[K] L, ∀ a, y (g a) = x a := by
  have hx (a : L) : ∃ b, y b = x a := by
    have : x a ∈ y.fieldRange := h ▸ ⟨a, rfl⟩
    exact this
  have hy (a : L) : ∃ b, x b = y a := by
    have : y a ∈ x.fieldRange := h ▸ ⟨a, rfl⟩
    exact this
  choose g hg using hx
  choose g' hg' using hy
  have iy : Function.Injective y := y.toRingHom.injective
  have ix : Function.Injective x := x.toRingHom.injective
  let e : L ≃+* L :=
    { toFun := g
      invFun := g'
      left_inv := fun a => ix (by rw [hg', hg])
      right_inv := fun a => iy (by rw [hg, hg'])
      map_mul' := fun a b => iy (by rw [map_mul, hg, hg, hg, map_mul])
      map_add' := fun a b => iy (by rw [map_add, hg, hg, hg, map_add]) }
  exact ⟨AlgEquiv.ofCommutes e fun c => iy ((hg _).trans
    ((x.commutes c).trans (y.commutes c).symm)), hg⟩

/-- `y = x g⁻¹` for some `g` exactly if `x(L) = y(L)`. -/
theorem same_image (x y : Emb K L Ω) :
    (∃ g : L ≃ₐ[K] L, g • x = y) ↔
      AlgHom.fieldRange (x : L →ₐ[K] Ω) = AlgHom.fieldRange (y : L →ₐ[K] Ω) := by
  constructor
  · rintro ⟨g, rfl⟩
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨g a, congrArg x (g.symm_apply_apply a)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨g⁻¹ a, rfl⟩
  · intro h
    obtain ⟨g, hg⟩ := compare h
    exact ⟨g, AlgHom.ext fun a =>
      (hg (g⁻¹ a)).symm.trans (congrArg y (g.apply_symm_apply a))⟩

/-- A normal extension has one image only, so the action is transitive. -/
theorem transitive_of_normal (h : IsNormal K L) [FiniteDimensional K L] :
    MulAction.IsPretransitive (L ≃ₐ[K] L) (Emb K L Ω) := by
  refine ⟨fun x y => (same_image x y).mpr ?_⟩
  have := normal.2 h Ω (AlgHom.toRingHom (x : L →ₐ[K] Ω)) (AlgHom.toRingHom (y : L →ₐ[K] Ω))
    fun c => (AlgHom.commutes (x : L →ₐ[K] Ω) c).trans (AlgHom.commutes (y : L →ₐ[K] Ω) c).symm
  ext b
  exact SetLike.ext_iff.mp this b

/-- If `y : L → Ω'` for a larger field `Ω'`, then `y(L) ⊆ Ω`: the `y(a_i)` are roots of the minimal
polynomials, which have all of their roots in `Ω`. -/
theorem descend {Ω' : Type*} [Field Ω'] [Algebra K Ω'] [Algebra Ω Ω'] [IsScalarTower K Ω Ω']
    [FiniteDimensional K L] {r : ℕ} {a : Fin r → L} (hgen : adjoin K (Set.range a) = ⊤)
    (hs : ∀ i, ((minpoly K (a i)).map (algebraMap K Ω)).Splits) (y : L →ₐ[K] Ω') :
    ∃ y' : L →ₐ[K] Ω, ∀ l, algebraMap Ω Ω' (y' l) = y l := by
  let j : Ω →ₐ[K] Ω' := IsScalarTower.toAlgHom K Ω Ω'
  have hle : y.fieldRange ≤ j.fieldRange := by
    rw [AlgHom.fieldRange_eq_map, ← hgen, adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have h0 : (minpoly K (a i)).map (algebraMap K Ω) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
    have hr : ((minpoly K (a i)).map (algebraMap K Ω)).eval₂ (algebraMap Ω Ω') (y (a i)) = 0 := by
      rw [eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def, aeval_algHom_apply,
        minpoly.aeval, map_zero]
    exact (hs i).mem_range_of_isRoot h0 (by rwa [IsRoot, eval_map])
  have hm (l : L) : y l ∈ j.range := hle ⟨l, rfl⟩
  let e := AlgEquiv.ofInjective j j.toRingHom.injective
  refine ⟨e.symm.toAlgHom.comp (y.codRestrict j.range hm), fun l => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨y l, hm l⟩)

/-- If all images are equal, then `L/K` is normal. A root `b` of an irreducible polynomial `h` with
the root `a ∈ L` is `y(a)` for an embedding `y`, so it lies in `x(L)`. -/
theorem normal_of_transitive [FiniteDimensional K L] {r : ℕ} {a : Fin r → L}
    (hgen : adjoin K (Set.range a) = ⊤)
    (hs : ∀ i, ((minpoly K (a i)).map (algebraMap K Ω)).Splits)
    (h : MulAction.IsPretransitive (L ≃ₐ[K] L) (Emb K L Ω)) : IsNormal K L := by
  obtain ⟨x⟩ := nonempty hgen hs
  refine ⟨inferInstance, fun p hp ⟨c, hc⟩ => ?_⟩
  let Ω' := (p.map (algebraMap K Ω)).SplittingField
  have hsp : (p.map (algebraMap K Ω')).Splits := by
    have := SplittingField.splits (p.map (algebraMap K Ω))
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hs' (i) : ((minpoly K (a i)).map (algebraMap K Ω')).Splits := by
    have := (hs i).map (algebraMap Ω Ω')
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  let k : L →+* Ω' := (algebraMap Ω Ω').comp (AlgHom.toRingHom (x : L →ₐ[K] Ω))
  have hk : k.comp (algebraMap K L) = algebraMap K Ω' := RingHom.ext fun t => by
    rw [IsScalarTower.algebraMap_apply K Ω Ω']
    exact congrArg (algebraMap Ω Ω') (AlgHom.commutes (x : L →ₐ[K] Ω) t)
  have hmem : ∀ b : Ω', aeval b p = 0 → b ∈ k.range := by
    intro b hb
    obtain ⟨ρ, hρ⟩ := send (Algebra.IsIntegral.isIntegral c) (root_minpoly hp hc hb)
    obtain ⟨y, hy⟩ := extend hgen (fun i => Algebra.IsAlgebraic.isAlgebraic _) hs' _ ρ
    obtain ⟨y', hy'⟩ := descend hgen hs y
    have him := (same_image (y' : Emb K L Ω) x).mp (h.exists_smul_eq _ _)
    have : y' c ∈ AlgHom.fieldRange (x : L →ₐ[K] Ω) := him ▸ ⟨c, rfl⟩
    obtain ⟨l, hl⟩ := this
    exact ⟨l, (congrArg (algebraMap Ω Ω') hl).trans
      ((hy' c).trans ((hy (AdjoinSimple.gen K c)).trans hρ))⟩
  refine Splits.of_splits_map_of_injective k.injective ?_ fun b hb => hmem b ?_
  · rwa [Polynomial.map_map, hk]
  · rw [Polynomial.map_map, hk] at hb
    exact (mem_aroots.mp hb).2

/-! ### Step 3 -/

/-- `|X| = [L : K]` exactly if `L/K` is separable: `fld.embeddings.count`, (b) and (c). -/
theorem step3 [FiniteDimensional K L] {r : ℕ} {a : Fin r → L}
    (hgen : adjoin K (Set.range a) = ⊤)
    (hs : ∀ i, ((minpoly K (a i)).map (algebraMap K Ω)).Splits) :
    Nat.card (Emb K L Ω) = finrank K L ↔ SepExt K L := by
  have e : Nat.card (Emb K L Ω) = Nat.card (Ext (algebraMap K Ω) L) :=
    (Nat.card_congr (Ext.algHom (K := K) (L := L) (Ω := Ω))).symm
  rw [e]
  exact ⟨W7Embeddings.Count.step2 _, fun h => W7Embeddings.Count.step3 _ a hgen hs fun i => h _⟩

/-! ### Step 5 -/

/-- If `|G| = [L : K]`, then `g ↦ g · x` is surjective, so the action is transitive. -/
theorem transitive_of_card [FiniteDimensional K L]
    (h : Nat.card (L ≃ₐ[K] L) = finrank K L) :
    MulAction.IsPretransitive (L ≃ₐ[K] L) (Emb K L Ω) := by
  have := (card_emb (K := K) (L := L) (Ω := Ω)).1
  have surj (x : Emb K L Ω) : Function.Surjective fun g : L ≃ₐ[K] L => g • x :=
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨orbit_injective x,
      le_antisymm (card_le x).2 (card_emb.2.trans h.ge)⟩).2
  exact ⟨fun x y => surj x y⟩

/-- In a torsor `|G| = |X|`. -/
theorem card_of_transitive (h : MulAction.IsPretransitive (L ≃ₐ[K] L) (Emb K L Ω))
    (x : Emb K L Ω) : Nat.card (L ≃ₐ[K] L) = Nat.card (Emb K L Ω) :=
  Nat.card_congr (Equiv.ofBijective _ ⟨orbit_injective x, fun y => h.exists_smul_eq x y⟩)

/-! ### Step 6 -/

variable (K L) in
/-- The field `L^G` of the elements that all automorphisms over `K` fix. -/
def fixed : IntermediateField K L :=
  { FixedPoints.subfield (L ≃ₐ[K] L) L with algebraMap_mem' := fun c g => g.commutes c }

theorem mem_fixed {a : L} : a ∈ fixed K L ↔ ∀ g : L ≃ₐ[K] L, g a = a := Iff.rfl

/-- If `|G| = [L : K]`, then `|G| ≤ [L : L^G]` leaves only `[L^G : K] = 1`. -/
theorem gal_of_card [FiniteDimensional K L] (h : Nat.card (L ≃ₐ[K] L) = finrank K L) :
    IsGal K L := by
  let up (g : L ≃ₐ[K] L) : L ≃ₐ[fixed K L] L :=
    AlgEquiv.ofCommutes g.toRingEquiv fun c => c.2 g
  have inj : Function.Injective up := fun g g' e =>
    AlgEquiv.ext fun a => show up g a = up g' a from DFunLike.congr_fun e a
  obtain ⟨fin, le⟩ := card_aut_le (fixed K L) L
  have h1 := (Nat.card_le_card_of_injective up inj).trans le
  have h2 := finrank_mul_finrank K (fixed K L) L
  rw [h, ← h2] at h1
  have pos : 0 < finrank (fixed K L) L := finrank_pos
  have pos' : 0 < finrank K (fixed K L) := finrank_pos
  have h3 : finrank K (fixed K L) = 1 := by nlinarith
  intro a ha
  have hm : a ∈ fixed K L := ha
  rw [finrank_eq_one_iff.mp h3] at hm
  exact mem_bot.mp hm

/-- If `L^G = K`, the minimal polynomial of `a` divides `(X - b₁)⋯(X - b_s)`, where the `b_i` are
the different `g(a)`. So it splits over `L` without multiple roots. -/
theorem minpoly_of_gal [FiniteDimensional K L] (h : IsGal K L) (a : L) :
    ((minpoly K a).map (algebraMap K L)).Splits ∧ (minpoly K a).Separable := by
  classical
  have := (card_aut_le K L).1
  have := Fintype.ofFinite (L ≃ₐ[K] L)
  let B : Finset L := Finset.univ.image fun g : L ≃ₐ[K] L => g a
  let q : L[X] := ∏ b ∈ B, (X - C b)
  -- every `g` permutes the `b_i`
  have perm (g : L ≃ₐ[K] L) : B.image g = B := by
    ext b
    simp only [B, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    exact ⟨fun ⟨t, ht⟩ => ⟨g * t, ht⟩, fun ⟨t, ht⟩ => ⟨g⁻¹ * t,
      (g.apply_symm_apply (t a)).trans ht⟩⟩
  have qfix (g : L ≃ₐ[K] L) : q.map (g : L →+* L) = q := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    conv_rhs => rw [show q = ∏ b ∈ B, (X - C b) from rfl, ← perm g,
      Finset.prod_image (g.injective.injOn)]
    rfl
  -- so the coefficients lie in `K`
  obtain ⟨p, hp⟩ : ∃ p : K[X], p.map (algebraMap K L) = q := by
    refine (mem_lifts q).mp ((lifts_iff_coeff_lifts q).mpr fun n => h _ fun g => ?_)
    have := congrArg (fun f : L[X] => f.coeff n) (qfix g)
    simpa [coeff_map] using this
  have hroot : aeval a p = 0 := by
    rw [← eval_map_algebraMap, hp, eval_prod]
    exact Finset.prod_eq_zero (i := a)
      (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩) (by simp)
  have hdvd : (minpoly K a).map (algebraMap K L) ∣ q :=
    hp ▸ Polynomial.map_dvd _ (minpoly.dvd K a hroot)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => X_sub_C_ne_zero b
  have hsep : q.Separable := separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ e => e
  exact ⟨(Splits.prod fun b _ => Splits.X_sub_C b).of_dvd hq hdvd,
    (separable_map _).mp (hsep.of_dvd hdvd)⟩

/-- So a Galois extension is separable and normal. -/
theorem normal_separable_of_gal [FiniteDimensional K L] (h : IsGal K L) :
    IsNormal K L ∧ SepExt K L := by
  refine ⟨⟨inferInstance, fun p hp ⟨a, ha⟩ => ?_⟩, fun a =>
    sepElt_iff.mpr ⟨Algebra.IsAlgebraic.isAlgebraic a, (minpoly_of_gal h a).2⟩⟩
  -- `p` is a constant times the minimal polynomial of its root
  have hu := minpoly.eq_of_irreducible hp ha
  have hdvd : p ∣ minpoly K a := hu ▸ dvd_mul_right _ _
  exact (minpoly_of_gal h a).1.of_dvd
    (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)))
    (Polynomial.map_dvd _ hdvd)

/-- `fld.symmetry.torsor.proof`. Here `G = Aut(L/K)`, `X` is the set of the embeddings `L → Ω` over
`K` with the action `x ∘ g⁻¹`, and the minimal polynomials of the generators `a_i` split over `Ω`.
Parts (a), (b), (c) and the four equivalent conditions (d). -/
theorem torsor [FiniteDimensional K L] (r : ℕ) (a : Fin r → L)
    (hgen : adjoin K (Set.range a) = ⊤)
    (hs : ∀ i, ((minpoly K (a i)).map (algebraMap K Ω)).Splits) :
    (∀ (g : L ≃ₐ[K] L) (x : Emb K L Ω) (l : L), (g • x) l = x (g⁻¹ l)) ∧
    (Nonempty (Emb K L Ω) ∧ Free (L ≃ₐ[K] L) (Emb K L Ω) ∧
      Finite (L ≃ₐ[K] L) ∧ Finite (Emb K L Ω) ∧
      Nat.card (L ≃ₐ[K] L) ≤ Nat.card (Emb K L Ω) ∧ Nat.card (Emb K L Ω) ≤ finrank K L) ∧
    (MulAction.IsPretransitive (L ≃ₐ[K] L) (Emb K L Ω) ↔ IsNormal K L) ∧
    (Nat.card (Emb K L Ω) = finrank K L ↔ SepExt K L) ∧
    [IsNormal K L ∧ SepExt K L,
      (Free (L ≃ₐ[K] L) (Emb K L Ω) ∧ MulAction.IsPretransitive (L ≃ₐ[K] L) (Emb K L Ω) ∧
        Nonempty (Emb K L Ω)) ∧ Nat.card (Emb K L Ω) = finrank K L,
      Nat.card (L ≃ₐ[K] L) = finrank K L,
      IsGal K L].TFAE := by
  have ne := nonempty hgen hs
  have s2 : MulAction.IsPretransitive (L ≃ₐ[K] L) (Emb K L Ω) ↔ IsNormal K L :=
    ⟨normal_of_transitive hgen hs, fun h => transitive_of_normal h⟩
  have s3 := step3 (Ω := Ω) hgen hs
  obtain ⟨x⟩ := ne
  refine ⟨fun _ _ _ => rfl, ⟨⟨x⟩, free, (card_le x).1, card_emb.1, (card_le x).2, card_emb.2⟩,
    s2, s3, ?_⟩
  tfae_have 1 ↔ 2 := ⟨fun h => ⟨⟨free, s2.mpr h.1, ⟨x⟩⟩, s3.mpr h.2⟩,
    fun h => ⟨s2.mp h.1.2.1, s3.mp h.2⟩⟩
  tfae_have 2 → 3 := fun h => (card_of_transitive h.1.2.1 x).trans h.2
  tfae_have 3 → 2 := fun h => ⟨⟨free, transitive_of_card h, ⟨x⟩⟩,
    le_antisymm card_emb.2 (h.ge.trans (card_le x).2)⟩
  tfae_have 3 → 4 := gal_of_card
  tfae_have 4 → 1 := normal_separable_of_gal
  tfae_finish

/-- The equivalence without a choice of `Ω`, for later use. -/
theorem gal_iff [FiniteDimensional K L] :
    (IsGal K L ↔ IsNormal K L ∧ SepExt K L) ∧
      (IsGal K L ↔ Nat.card (L ≃ₐ[K] L) = finrank K L) := by
  obtain ⟨r, a, hgen, -⟩ := generators (K := K) (L := L)
  have h := (torsor (Ω := AlgebraicClosure L) r a hgen fun i => IsAlgClosed.splits _).2.2.2.2
  exact ⟨h.out 4 1, h.out 4 3⟩

end Arche.Lessons.First.W7Symmetry.Torsor
