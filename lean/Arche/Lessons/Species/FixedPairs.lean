import Arche.Lessons.Species.CycleProducts
import Arche.Lessons.Species.SumProduct

/-! Pairs of a permutation `σ` and a structure that `σ` fixes, with a product over the cycles of
`σ` as weight. More generally a permutation of the parts of a structure is prescribed: then the
structure is carried to itself by `σ` followed by an automorphism `θ` of the species. -/

namespace Arche.Lessons.Species.FixedPairs
open Shared Shared.Joyal Operations SumProduct CycleProducts Equiv PowerSeries
set_option linter.unusedSectionVars false

variable {F G H K : Joyal} {U V : Type} [Finite U] [Finite V]
  {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The pairs `(σ, a)` with `θ (H[σ] a) = a`. -/
def fixed (H : Joyal) (θ : Iso H H) : Joyal where
  Str U _ := {z : Perm U × H.Str U // θ.app U (H.map z.1 z.2) = z.2}
  map e z := ⟨(e.permCongr z.1.1, H.map e z.1.2), by
    have h : H.map (e.permCongr z.1.1) (H.map e z.1.2) = H.map e (H.map z.1.1 z.1.2) :=
      H.map_square (fun x => by simp) _
    exact (congrArg _ h).trans ((θ.nat e _).trans (congrArg _ z.2))⟩
  fin U _ := inferInstance
  map_id z := Subtype.ext (Prod.ext (Equiv.ext fun _ => rfl) (H.map_id _))
  map_comp e f z := Subtype.ext (Prod.ext (Equiv.ext fun _ => rfl) (H.map_comp e f _))

/-- The product over the cycles of `σ`. -/
noncomputable def fixedWeight (H : Joyal) (θ : Iso H H) (g : ℕ+ → R) : Weight (fixed H θ) R :=
  ⟨fun _ _ z => cycleProd g z.1.1, fun e z => cycleProd_conj g e z.1.1⟩

/-- The series of the pairs. -/
noncomputable def fixedSeries (H : Joyal) (θ : Iso H H) (g : ℕ+ → R) : R⟦X⟧ :=
  series (fixedWeight H θ g)

/-- For each `σ` count the structures. -/
lemma total_fixed (θ : Iso H H) (g : ℕ+ → R) (U : Type) [Finite U] :
    total (fixedWeight H θ g) U = ∑ᶠ σ : Perm U,
      cycleProd g σ * (Nat.card {a : H.Str U // θ.app U (H.map σ a) = a} : R) := by
  let e : (fixed H θ).Str U ≃ Σ σ : Perm U, {a : H.Str U // θ.app U (H.map σ a) = a} :=
    ⟨fun z => ⟨z.1.1, z.1.2, z.2⟩, fun s => ⟨(s.1, s.2.1), s.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine (finsum_eq_of_bijective (g := fun s : Σ σ : Perm U,
    {a : H.Str U // θ.app U (H.map σ a) = a} => cycleProd g s.1) e e.bijective
      fun _ => rfl).trans ?_
  rw [sumSigma]
  refine finsum_congr fun σ => ?_
  have := Fintype.ofFinite {a : H.Str U // θ.app U (H.map σ a) = a}
  rw [finsum_eq_sum_of_fintype]
  change ∑ _i : {a : H.Str U // θ.app U (H.map σ a) = a}, cycleProd g σ = _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, mul_comm]

/-- An isomorphism that commutes with the automorphisms. -/
lemma fixedSeries_iso (e : Iso H K) (θ : Iso H H) (η : Iso K K) (g : ℕ+ → R)
    (h : ∀ (U : Type) [Finite U] (a : H.Str U), e.app U (θ.app U a) = η.app U (e.app U a)) :
    fixedSeries H θ g = fixedSeries K η g := by
  refine series_iso (F := fixed H θ) (G := fixed K η) (Iso.ofBijective
    (fun U _ z => ⟨(z.1.1, e.app U z.1.2), ?_⟩) ?_ ?_) _ _ ?_
  · rw [← e.nat, ← h, z.2]
  · intro U V _ _ σ z
    exact Subtype.ext (Prod.ext rfl (e.nat σ _))
  · intro U _
    constructor
    · rintro ⟨⟨σ, a⟩, ha⟩ ⟨⟨τ, b⟩, hb⟩ eq
      have : (σ, e.app U a) = (τ, e.app U b) := congrArg Subtype.val eq
      exact Subtype.ext (Prod.ext (Prod.mk.inj this).1
        ((e.app U).injective (Prod.mk.inj this).2))
    · rintro ⟨⟨σ, b⟩, hb⟩
      refine ⟨⟨(σ, (e.app U).symm b), (e.app U).injective ?_⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      · rw [h, e.nat, Equiv.apply_symm_apply]; exact hb
      · exact Equiv.apply_symm_apply _ _
  · intro U _ a; rfl

/-! ### Products -/

lemma eq_mul {s t : (mul F G).Str U} (h : s = t) : ∃ h' : s.1 = t.1,
    F.map (castSet h') s.2.1 = t.2.1 ∧ G.map (castSet (congrArg compl h')) s.2.2 = t.2.2 := by
  subst h
  exact ⟨rfl, F.map_eq_self (fun _ => rfl) _, G.map_eq_self (fun _ => rfl) _⟩

/-- The restriction of a permutation to an invariant set. -/
def onSet (σ : Perm U) {A : Set U} (h : σ.symm ⁻¹' A = A) : Perm A := (restrict σ A).trans (castSet h)

@[simp] lemma onSet_coe (σ : Perm U) {A : Set U} (h : σ.symm ⁻¹' A = A) (x : A) :
    (onSet σ h x : U) = σ x := rfl

lemma compl_invariant {σ : Perm U} {A : Set U} (h : σ.symm ⁻¹' A = A) : σ.symm ⁻¹' Aᶜ = Aᶜ := by
  rw [Set.preimage_compl, h]

/-- A structure `(A, a, b)` is fixed exactly if `A` is invariant and the restrictions fix `a`
and `b`. -/
lemma fixed_mul_iff (θ : Iso F F) (η : Iso G G) (σ : Perm U) (s : (mul F G).Str U) :
    (mulCongr θ η).app U ((mul F G).map σ s) = s ↔ ∃ h : σ.symm ⁻¹' s.1 = s.1,
      θ.app _ (F.map (onSet σ h) s.2.1) = s.2.1 ∧
        η.app _ (G.map (onSet σ (compl_invariant h)) s.2.2) = s.2.2 := by
  have h₁ (h : σ.symm ⁻¹' s.1 = s.1) : F.map (castSet h) (θ.app _ (F.map (restrict σ s.1) s.2.1)) =
      θ.app _ (F.map (onSet σ h) s.2.1) := by
    rw [← θ.nat, ← F.map_comp]; rfl
  have h₂ (h : σ.symm ⁻¹' s.1 = s.1) : G.map (castSet (congrArg compl h))
      (η.app _ (G.map (restrict σ s.1ᶜ) s.2.2)) =
        η.app _ (G.map (onSet σ (compl_invariant h)) s.2.2) := by
    exact (η.nat _ _).symm.trans (congrArg _ (G.map_comp _ _ _).symm)
  constructor
  · intro e
    obtain ⟨h, a, b⟩ := eq_mul e
    exact ⟨h, (h₁ h).symm.trans a, (h₂ h).symm.trans b⟩
  · rintro ⟨h, a, b⟩
    exact mul_ext h ((h₁ h).trans a) ((h₂ h).trans b)

/-- The restrictions of `σ` run through all pairs of permutations of `A` and `Aᶜ`. -/
def split (θ : Iso F F) (η : Iso G G) (U : Type) [Finite U]
    (z : (fixed (mul F G) (mulCongr θ η)).Str U) : (mul (fixed F θ) (fixed G η)).Str U :=
  have h := (fixed_mul_iff θ η z.1.1 z.1.2).mp z.2
  ⟨z.1.2.1, ⟨(onSet z.1.1 h.1, z.1.2.2.1), h.2.1⟩,
    ⟨(onSet z.1.1 (compl_invariant h.1), z.1.2.2.2), h.2.2⟩⟩

lemma split_bijective (θ : Iso F F) (η : Iso G G) (U : Type) [Finite U] :
    Function.Bijective (split θ η U) := by
  classical
  constructor
  · rintro ⟨⟨σ, s⟩, hs⟩ ⟨⟨τ, t⟩, ht⟩ e
    obtain ⟨h, h₁, h₂⟩ := eq_mul e
    have h : s.1 = t.1 := h
    have h₁ := congrArg Subtype.val h₁
    have h₂ := congrArg Subtype.val h₂
    refine Subtype.ext (Prod.ext (Equiv.ext fun x => ?_)
      (mul_ext h (congrArg Prod.snd h₁) (congrArg Prod.snd h₂)))
    by_cases hx : x ∈ t.1
    · exact congrArg Subtype.val (Equiv.congr_fun (congrArg Prod.fst h₁) ⟨x, hx⟩)
    · exact congrArg Subtype.val (Equiv.congr_fun (congrArg Prod.fst h₂) ⟨x, hx⟩)
  · rintro ⟨A, ⟨⟨α, a⟩, ha⟩, ⟨⟨β, b⟩, hb⟩⟩
    let σ : Perm U := (Equiv.Set.sumCompl A).permCongr (Equiv.sumCongr α β)
    have sα (x : A) : σ x = α x := by simp [σ, Equiv.permCongr_apply]
    have sβ (x : (Aᶜ : Set U)) : σ x = β x := by simp [σ, Equiv.permCongr_apply]
    have hA : σ.symm ⁻¹' A = A := by
      ext x
      rw [Set.mem_preimage]
      obtain ⟨y, rfl⟩ := σ.surjective x
      rw [Equiv.symm_apply_apply]
      by_cases hy : y ∈ A
      · exact ⟨fun _ => (sα ⟨y, hy⟩) ▸ (α ⟨y, hy⟩).2, fun _ => hy⟩
      · exact ⟨fun h => absurd h hy, fun h => absurd ((sβ ⟨y, hy⟩) ▸ h) (β ⟨y, hy⟩).2⟩
    have e₁ : onSet σ hA = α := Equiv.ext fun x => Subtype.ext (sα x)
    have e₂ : onSet σ (compl_invariant hA) = β := Equiv.ext fun x => Subtype.ext (sβ x)
    refine ⟨⟨(σ, ⟨A, a, b⟩), (fixed_mul_iff θ η σ ⟨A, a, b⟩).mpr
      ⟨hA, by rw [e₁]; exact ha, by rw [e₂]; exact hb⟩⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (Prod.ext e₁ rfl))
      (Subtype.ext (Prod.ext e₂ rfl))))

/-- The series of a product. -/
theorem fixedSeries_mul (θ : Iso F F) (η : Iso G G) (g : ℕ+ → R) :
    fixedSeries (mul F G) (mulCongr θ η) g = fixedSeries F θ g * fixedSeries G η g := by
  unfold fixedSeries
  rw [← series_mul]
  refine series_iso (F := fixed (mul F G) (mulCongr θ η)) (G := mul (fixed F θ) (fixed G η))
    (Iso.ofBijective (fun U _ => split θ η U) ?_ fun U _ => split_bijective θ η U) _ _ ?_
  · rintro U V _ _ e z
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (Prod.ext ?_ rfl))
      (Subtype.ext (Prod.ext ?_ rfl))))
    · exact Equiv.ext fun x => rfl
    · exact Equiv.ext fun x => rfl
  · rintro U _ z
    exact (cycleProd_split g z.1.1 z.1.2.1 _ _ (fun _ => rfl) fun _ => rfl).symm

end Arche.Lessons.Species.FixedPairs
