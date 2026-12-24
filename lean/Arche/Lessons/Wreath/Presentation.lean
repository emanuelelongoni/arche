import Arche.Lessons.Wreath.Restricted
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
The presentation of the restricted wreath product from presentations of the two groups, and two
facts on finite presentations that the theorem of Baumslag cites.
-/

namespace Arche.Lessons.Wreath.Presentation

open Subgroup Restricted
open scoped commutatorElement

universe u v
variable {A : Type u} {Q : Type v} [Group A] [Group Q] {X Y : Type*}

/-! ### Facts on free groups and normal closures -/

/-- A subgroup of a free group that contains the generators is everything. -/
lemma free_mem {K : Subgroup (FreeGroup X)} (h : ∀ x, FreeGroup.of x ∈ K) (w : FreeGroup X) :
    w ∈ K := by
  have : closure (Set.range (FreeGroup.of (α := X))) ≤ K := by
    rw [closure_le]; rintro _ ⟨x, rfl⟩; exact h x
  exact this (by rw [FreeGroup.closure_range_of]; exact mem_top w)

/-- An element of a normal closure is in the normal closure of finitely many of the relations. -/
lemma finite_part {F : Type*} [Group F] (R : Set F) {g : F} (hg : g ∈ normalClosure R) :
    ∃ R₀ ⊆ R, R₀.Finite ∧ g ∈ normalClosure R₀ := by
  let N : Subgroup F :=
    { carrier := {g | ∃ R₀ ⊆ R, R₀.Finite ∧ g ∈ normalClosure R₀}
      one_mem' := ⟨∅, Set.empty_subset _, Set.finite_empty, one_mem _⟩
      mul_mem' := by
        rintro a b ⟨R₁, h₁, f₁, m₁⟩ ⟨R₂, h₂, f₂, m₂⟩
        exact ⟨R₁ ∪ R₂, Set.union_subset h₁ h₂, f₁.union f₂,
          mul_mem (normalClosure_mono Set.subset_union_left m₁)
            (normalClosure_mono Set.subset_union_right m₂)⟩
      inv_mem' := by
        rintro a ⟨R₁, h₁, f₁, m₁⟩
        exact ⟨R₁, h₁, f₁, inv_mem m₁⟩ }
  have : N.Normal := ⟨by
    rintro a ⟨R₁, h₁, f₁, m₁⟩ g
    exact ⟨R₁, h₁, f₁, normalClosure_normal.conj_mem _ m₁ g⟩⟩
  exact (normalClosure_le_normal (N := N) fun r hr =>
    ⟨{r}, by simpa using hr, Set.finite_singleton r, subset_normalClosure rfl⟩) hg

/-- If finitely many elements normally generate the same subgroup as `R`, finitely many elements of
`R` do. -/
lemma finite_subset {F : Type*} [Group F] {R : Set F}
    (h : (normalClosure R).IsFinitelyNormallyGenerated) :
    ∃ R₀ ⊆ R, R₀.Finite ∧ normalClosure R₀ = normalClosure R := by
  obtain ⟨S, fS, hS⟩ := h
  have (s : F) (hs : s ∈ S) := finite_part R (hS ▸ subset_normalClosure hs : s ∈ normalClosure R)
  choose! T T1 T2 T3 using this
  refine ⟨⋃ s ∈ S, T s, Set.iUnion₂_subset T1, fS.biUnion T2,
    le_antisymm (normalClosure_mono (Set.iUnion₂_subset T1)) ?_⟩
  rw [← hS]
  exact normalClosure_le_normal fun s hs =>
    normalClosure_mono (Set.subset_biUnion_of_mem hs) (T3 s hs)

/-- Finite presentability does not depend on the finite set of generators. -/
lemma any_generators {G : Type*} [Group G] [h : Group.IsFinitelyPresented G] [Finite X]
    (φ : FreeGroup X →* G) (hφ : Function.Surjective φ) : φ.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨n, ψ, hψ, S, fS, hS⟩ := h
  choose a ha using hφ
  choose b hb using hψ
  -- write the generators of each side as words in the other
  let u : FreeGroup (Fin n) →* FreeGroup X := FreeGroup.lift fun i => a (ψ (.of i))
  let v : FreeGroup X →* FreeGroup (Fin n) := FreeGroup.lift fun i => b (φ (.of i))
  have hu : φ.comp u = ψ := FreeGroup.ext_hom _ _ fun i => by simp [u, ha]
  have hv : ψ.comp v = φ := FreeGroup.ext_hom _ _ fun i => by simp [v, hb]
  let T : Set (FreeGroup X) := u '' S ∪ Set.range fun i => (.of i)⁻¹ * u (v (.of i))
  refine ⟨T, (fS.image _).union (Set.finite_range _), le_antisymm ?_ fun z hz => ?_⟩
  · apply normalClosure_le_normal
    rintro _ (⟨s, hs, rfl⟩ | ⟨i, rfl⟩)
    · show φ (u s) = 1
      rw [← MonoidHom.comp_apply, hu]
      exact (hS ▸ subset_normalClosure hs : s ∈ ψ.ker)
    · show φ ((.of i)⁻¹ * u (v (.of i))) = 1
      rw [map_mul, ← MonoidHom.comp_apply φ u, hu, ← MonoidHom.comp_apply ψ v, hv, map_inv,
        inv_mul_cancel]
  · have h1 : u (v z) ∈ normalClosure T := by
      have : v z ∈ normalClosure S := by
        rw [hS, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hv]; exact hz
      have le : normalClosure S ≤ (normalClosure T).comap u :=
        normalClosure_le_normal fun s hs => subset_normalClosure (.inl ⟨s, hs, rfl⟩)
      exact le this
    have h2 : (QuotientGroup.mk' (normalClosure T)) = (QuotientGroup.mk' _).comp (u.comp v) :=
      FreeGroup.ext_hom _ _ fun i => QuotientGroup.eq.mpr (subset_normalClosure (.inr ⟨i, rfl⟩))
    have h3 : z⁻¹ * u (v z) ∈ normalClosure T := QuotientGroup.eq.mp (DFunLike.congr_fun h2 z)
    simpa using mul_mem h1 (inv_mem h3)

/-! ### Step 2: a presentation of the wreath product -/

/-- The relator `[q̄ x q̄⁻¹, y]`. -/
def com (bar : Q → FreeGroup Y) (q : Q) (x y : X) : FreeGroup (X ⊕ Y) :=
  ⁅FreeGroup.map Sum.inr (bar q) * .of (.inl x) * (FreeGroup.map Sum.inr (bar q))⁻¹, .of (.inl y)⁆

/-- The relators `R`, `T` and `[q̄ x q̄⁻¹, y]` for `q ≠ 1`. -/
def Rels (R : Set (FreeGroup X)) (T : Set (FreeGroup Y)) (bar : Q → FreeGroup Y) :
    Set (FreeGroup (X ⊕ Y)) :=
  FreeGroup.map Sum.inl '' R ∪ FreeGroup.map Sum.inr '' T ∪
    {r | ∃ q : Q, q ≠ 1 ∧ ∃ x y : X, r = com bar q x y}

/-- The homomorphism from words in `X ∪ Y` to `W`. -/
noncomputable def toW (α : FreeGroup X →* A) (β : FreeGroup Y →* Q) : FreeGroup (X ⊕ Y) →* W A Q :=
  FreeGroup.lift (Sum.elim (fun x => inA (α (.of x))) fun y => inQ (β (.of y)))

section
variable (α : FreeGroup X →* A) (β : FreeGroup Y →* Q)

lemma toW_inl (w : FreeGroup X) : toW α β (FreeGroup.map Sum.inl w) = inA (α w) := by
  have : (toW α β).comp (FreeGroup.map Sum.inl) = inA.comp α :=
    FreeGroup.ext_hom _ _ fun x => by simp [toW]
  exact DFunLike.congr_fun this w

lemma toW_inr (w : FreeGroup Y) : toW α β (FreeGroup.map Sum.inr w) = inQ (β w) := by
  have : (toW α β).comp (FreeGroup.map Sum.inr) = inQ.comp β :=
    FreeGroup.ext_hom _ _ fun x => by simp [toW]
  exact DFunLike.congr_fun this w

/-- If the conjugates of the generators commute with the generators, so do all words. -/
lemma commute_words {P : Type*} [Group P] (ι : FreeGroup X →* P) (s : P)
    (h : ∀ x y : X, Commute (s * ι (.of x) * s⁻¹) (ι (.of y))) (u v : FreeGroup X) :
    Commute (s * ι u * s⁻¹) (ι v) := by
  have h1 (y : X) (u : FreeGroup X) : Commute (s * ι u * s⁻¹) (ι (.of y)) := by
    let K := (centralizer {ι (.of y)}).comap ((MulAut.conj s).toMonoidHom.comp ι)
    have : u ∈ K := free_mem (fun x => mem_comap.mpr (mem_centralizer_singleton_iff.mpr (h x y))) u
    exact mem_centralizer_singleton_iff.mp this
  let K := (centralizer {s * ι u * s⁻¹}).comap ι
  have : v ∈ K := free_mem (fun y => mem_comap.mpr (mem_centralizer_singleton_iff.mpr (h1 y u).symm)) v
  exact (show Commute _ _ from mem_centralizer_singleton_iff.mp this).symm

/-- Step 2. The wreath product has the presentation with the generators `X ∪ Y` and the relators
`Rels R T bar`. -/
theorem presentation {R : Set (FreeGroup X)} {T : Set (FreeGroup Y)} {bar : Q → FreeGroup Y}
    (hα : Function.Surjective α) (kα : α.ker = normalClosure R)
    (kβ : β.ker = normalClosure T) (hbar : ∀ q, β (bar q) = q) :
    Function.Surjective (toW α β) ∧ (toW α β).ker = normalClosure (Rels R T bar) := by
  have hβ : Function.Surjective β := fun q => ⟨_, hbar q⟩
  -- the relations hold in `W`
  have hold : ∀ r ∈ Rels R T bar, toW α β r = 1 := by
    rintro _ ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨q, hq, x, y, rfl⟩)
    · rw [toW_inl, show α r = 1 from (kα ▸ subset_normalClosure hr : r ∈ α.ker), map_one]
    · rw [toW_inr, show β r = 1 from (kβ ▸ subset_normalClosure hr : r ∈ β.ker), map_one]
    · rw [com, map_commutatorElement, map_mul, map_mul, map_inv, toW_inr, hbar,
        ← FreeGroup.map.of, ← FreeGroup.map.of, toW_inl, toW_inl]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (conj_comm hq _ _).eq
  let P := FreeGroup (X ⊕ Y) ⧸ normalClosure (Rels R T bar)
  let mk : FreeGroup (X ⊕ Y) →* P := QuotientGroup.mk' _
  have mk1 {r} (hr : r ∈ normalClosure (Rels R T bar)) : mk r = 1 :=
    (QuotientGroup.eq_one_iff r).mpr hr
  -- the images of `A` and `Q`
  have k1 : α.ker ≤ (mk.comp (FreeGroup.map Sum.inl)).ker := by
    rw [kα]
    exact normalClosure_le_normal fun r hr =>
      mk1 (subset_normalClosure (.inl (.inl ⟨r, hr, rfl⟩)))
  have k2 : β.ker ≤ (mk.comp (FreeGroup.map Sum.inr)).ker := by
    rw [kβ]
    exact normalClosure_le_normal fun r hr =>
      mk1 (subset_normalClosure (.inl (.inr ⟨r, hr, rfl⟩)))
  let ι : A →* P := α.liftOfSurjective hα ⟨_, k1⟩
  let σ : Q →* P := β.liftOfSurjective hβ ⟨_, k2⟩
  have hι (w) : ι (α w) = mk (FreeGroup.map Sum.inl w) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, k1⟩ w
  have hσ (w) : σ (β w) = mk (FreeGroup.map Sum.inr w) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, k2⟩ w
  have comm (q : Q) (hq : q ≠ 1) (a b : A) : Commute (σ q * ι a * (σ q)⁻¹) (ι b) := by
    obtain ⟨u, rfl⟩ := hα a
    obtain ⟨v, rfl⟩ := hα b
    refine commute_words (ι.comp α) (σ q) (fun x y => ?_) u v
    show Commute (σ q * ι (α _) * (σ q)⁻¹) (ι (α _))
    have := mk1 (subset_normalClosure (.inr ⟨q, hq, x, y, rfl⟩))
    rw [com, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, map_mul, map_mul,
      map_inv] at this
    have e : σ q = mk (FreeGroup.map Sum.inr (bar q)) := by rw [← hσ, hbar]
    rw [hι, hι, e, FreeGroup.map.of, FreeGroup.map.of]
    exact this
  have gen : closure (Set.range ι ∪ Set.range σ) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    induction p using QuotientGroup.induction_on with | H w =>
    refine free_mem (K := (closure (Set.range ι ∪ Set.range σ)).comap mk) (fun z => ?_) w
    apply Subgroup.subset_closure
    cases z with
    | inl x => exact .inl ⟨α (.of x), by rw [hι, FreeGroup.map.of]⟩
    | inr y => exact .inr ⟨β (.of y), by rw [hσ, FreeGroup.map.of]⟩
  let f : P →* W A Q := QuotientGroup.lift _ (toW α β) (normalClosure_le_normal hold)
  have bij := recognise ι σ comm gen f
    (fun a => by obtain ⟨w, rfl⟩ := hα a; rw [hι]; exact toW_inl α β w)
    (fun q => by obtain ⟨w, rfl⟩ := hβ q; rw [hσ]; exact toW_inr α β w)
  refine ⟨fun w => ?_, le_antisymm (fun r hr => ?_) (normalClosure_le_normal hold)⟩
  · obtain ⟨p, rfl⟩ := bij.2 w
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨r, rfl⟩
  · exact (QuotientGroup.eq_one_iff r).mp (bij.1 ((show f (mk r) = 1 from hr).trans (map_one f).symm))
end

end Arche.Lessons.Wreath.Presentation
