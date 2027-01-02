import Arche.Lessons.GroupProofs.FreeProducts1.TwoFactors
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic

/-! The factors of a free product, by mapping the product back onto a factor. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeProducts1.Retract

open Shared Diamond Evaluate TwoFactors

universe u v w x

/-- If `r` undoes `j`, kills `S`, and `S` and the image of `j` generate, then `r` induces an
isomorphism from the quotient by the normal closure `N` of `S`: with `q` the quotient map, `q ∘ j` is
onto and has a left inverse. So the kernel of `r` is `N`. -/
theorem ker_retraction {P : Type w} {A : Type x} [Group P] [Group A] {r : P →* A} {j : A →* P}
    {S : Set P} (hj : r.comp j = MonoidHom.id A) (hS : ∀ s ∈ S, r s = 1)
    (gen : Subgroup.closure (Set.range j ∪ S) = ⊤) :
    r.ker = Subgroup.normalClosure S ∧
      ∃ e : P ⧸ Subgroup.normalClosure S ≃* A, ∀ z : P, e (z : P ⧸ Subgroup.normalClosure S) = r z := by
  have le : Subgroup.normalClosure S ≤ r.ker := Subgroup.normalClosure_le_normal hS
  let q := QuotientGroup.mk' (Subgroup.normalClosure S)
  let r' : P ⧸ Subgroup.normalClosure S →* A := QuotientGroup.lift _ r le
  have left : ∀ a, r' (q (j a)) = a := fun a => DFunLike.congr_fun hj a
  have onto : Function.Surjective (q.comp j) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    rintro z -
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ z
    have : Subgroup.closure (Set.range j ∪ S) ≤ (q.comp j).range.comap q := by
      rw [Subgroup.closure_le]
      rintro _ (⟨a, rfl⟩ | hs)
      · exact ⟨a, rfl⟩
      · refine ⟨1, ?_⟩
        rw [map_one]
        exact ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure hs)).symm
    rw [gen] at this
    exact this trivial
  have bij : Function.Bijective r' := by
    refine ⟨fun a b hab => ?_, fun a => ⟨_, left a⟩⟩
    obtain ⟨a, rfl⟩ := onto a
    obtain ⟨b, rfl⟩ := onto b
    have : a = b := (left a).symm.trans (hab.trans (left b))
    rw [this]
  refine ⟨le_antisymm (fun z hz => ?_) le, MulEquiv.ofBijective r' bij, fun z => rfl⟩
  exact (QuotientGroup.eq_one_iff z).1 (bij.1 (a₂ := 1) (hz.trans (map_one r').symm))

section Two
variable {G : Type u} {H : Type v} {P : Type w} [Group G] [Group H] [Group P]
  {jG : G →* P} {jH : H →* P}

/-- Statement 1: the retraction, from the identity of `G` and the trivial homomorphism of `H`. -/
theorem retraction (h : IsFreeProduct₂.{u, v, w, max u v w} jG jH) :
    ∃! r : P →* G, r.comp jG = MonoidHom.id G ∧ r.comp jH = 1 :=
  IsFreeProduct₂.lower.{u, v, w, u} h G (MonoidHom.id G) 1

theorem injective_of_retraction {r : P →* G} (hr : r.comp jG = MonoidHom.id G) :
    Function.Injective jG :=
  Function.LeftInverse.injective (g := r) fun g => DFunLike.congr_fun hr g

/-- Statement 2: the two images meet in the identity only. -/
theorem range_inf {r : P →* G} (hG : r.comp jG = MonoidHom.id G) (hH : r.comp jH = 1) :
    jG.range ⊓ jH.range = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨g, rfl⟩, ⟨k, hk⟩⟩
  have h₁ : r (jG g) = g := DFunLike.congr_fun hG g
  have h₂ : r (jH k) = 1 := DFunLike.congr_fun hH k
  rw [hk, h₁] at h₂
  rw [h₂, map_one]
  exact Subgroup.one_mem _

/-- The commutator of non-identity elements of the two factors is not the identity: it belongs to a
reduced sequence of length four. -/
theorem commutator_ne_one (h : IsFreeProduct₂.{u, v, w, max u v w} jG jH) {g : G} {k : H}
    (hg : g ≠ 1) (hk : k ≠ 1) : jG g * jH k * (jG g)⁻¹ * (jH k)⁻¹ ≠ 1 := by
  intro e
  have e₁ : iso₂ h (inG g * inH k * (inG g)⁻¹ * (inH k)⁻¹) = 1 := by
    simpa only [map_mul, map_inv, iso₂_inG, iso₂_inH] using e
  rw [map_eq_one_iff _ (iso₂ h).injective, commutator_eq_rho,
    rho_self ⟨_, isReduced_commutator hg hk⟩] at e₁
  exact absurd (congrArg Subtype.val e₁) (List.cons_ne_nil _ _)

end Two

/-- Statements 1 to 4 of the theorem on the factors of a free product `(P, jG, jH)`. -/
structure Factors {G : Type u} {H : Type v} {P : Type w} [Group G] [Group H] [Group P]
    (jG : G →* P) (jH : H →* P) : Prop where
  /-- There is exactly one retraction onto `G`. -/
  retraction : ∃! r : P →* G, r.comp jG = MonoidHom.id G ∧ r.comp jH = 1
  /-- The factor `G` embeds. -/
  injective : Function.Injective jG
  /-- The images meet in the identity only. -/
  inter : jG.range ⊓ jH.range = ⊥
  /-- The retraction is onto, its kernel is the normal closure of the image of `H`, and it induces an
  isomorphism of the quotient with `G`. -/
  kernel : ∀ r : P →* G, r.comp jG = MonoidHom.id G → r.comp jH = 1 →
    Function.Surjective r ∧ r.ker = Subgroup.normalClosure (Set.range jH) ∧
    ∃ e : P ⧸ Subgroup.normalClosure (Set.range jH) ≃* G,
      ∀ z : P, e (z : P ⧸ Subgroup.normalClosure (Set.range jH)) = r z
  /-- There is exactly one homomorphism `π` to the direct product with the stated values. -/
  toProd : ∃! π : P →* G × H, (∀ g, π (jG g) = (g, 1)) ∧ ∀ k, π (jH k) = (1, k)
  /-- `π` has the two retractions as coordinates. -/
  toProd_eq : ∀ π : P →* G × H, (∀ g, π (jG g) = (g, 1)) → (∀ k, π (jH k) = (1, k)) →
    ∀ (rG : P →* G) (rH : P →* H), rG.comp jG = MonoidHom.id G → rG.comp jH = 1 →
      rH.comp jH = MonoidHom.id H → rH.comp jG = 1 → ∀ z, π z = (rG z, rH z)
  /-- `π` is onto. -/
  toProd_surjective : ∀ π : P →* G × H, (∀ g, π (jG g) = (g, 1)) → (∀ k, π (jH k) = (1, k)) →
    Function.Surjective π
  /-- Commutators of non-identity elements of the factors are non-identity elements of the kernel. -/
  commutator : ∀ π : P →* G × H, (∀ g, π (jG g) = (g, 1)) → (∀ k, π (jH k) = (1, k)) →
    ∀ (g : G) (k : H), g ≠ 1 → k ≠ 1 →
      jG g * jH k * (jG g)⁻¹ * (jH k)⁻¹ ∈ π.ker ∧ jG g * jH k * (jG g)⁻¹ * (jH k)⁻¹ ≠ 1
  /-- `π` is injective only if one of the factors is trivial. -/
  toProd_injective : ∀ π : P →* G × H, (∀ g, π (jG g) = (g, 1)) → (∀ k, π (jH k) = (1, k)) →
    Function.Injective π → Subsingleton G ∨ Subsingleton H

theorem factors {G : Type u} {H : Type v} {P : Type w} [Group G] [Group H] [Group P]
    {jG : G →* P} {jH : H →* P} (h : IsFreeProduct₂.{u, v, w, max u v w} jG jH) :
    Factors jG jH := by
  obtain ⟨r, ⟨hG, hH⟩, -⟩ := retraction h
  have comm : ∀ π : P →* G × H, (∀ g, π (jG g) = (g, 1)) → (∀ k, π (jH k) = (1, k)) →
      ∀ (g : G) (k : H), g ≠ 1 → k ≠ 1 →
      jG g * jH k * (jG g)⁻¹ * (jH k)⁻¹ ∈ π.ker ∧ jG g * jH k * (jG g)⁻¹ * (jH k)⁻¹ ≠ 1 :=
    fun π h₁ h₂ g k hg hk => ⟨by simp [MonoidHom.mem_ker, h₁, h₂], commutator_ne_one h hg hk⟩
  refine
    { retraction := retraction h
      injective := injective_of_retraction hG
      inter := range_inf hG hH
      kernel := fun r hG hH => ⟨fun g => ⟨jG g, DFunLike.congr_fun hG g⟩,
        ker_retraction hG (by rintro _ ⟨k, rfl⟩; exact DFunLike.congr_fun hH k) (generate₂ h)⟩
      toProd := ?_
      toProd_eq := ?_
      toProd_surjective := ?_
      commutator := comm
      toProd_injective := ?_ }
  · have := IsFreeProduct₂.lower.{u, v, w, max u v} h (G × H) (MonoidHom.inl G H)
      (MonoidHom.inr G H)
    simpa only [DFunLike.ext_iff, MonoidHom.comp_apply, MonoidHom.inl_apply,
      MonoidHom.inr_apply] using this
  · intro π h₁ h₂ rG rH a b c d z
    -- the coordinates of `π` are the retractions, by the uniqueness in statement 1
    have e₁ : (MonoidHom.fst G H).comp π = rG := (retraction h).unique
      ⟨MonoidHom.ext fun g => by simp [h₁], MonoidHom.ext fun k => by simp [h₂]⟩ ⟨a, b⟩
    have e₂ : (MonoidHom.snd G H).comp π = rH :=
      (IsFreeProduct₂.lower.{u, v, w, v} h H 1 (MonoidHom.id H)).unique
        ⟨MonoidHom.ext fun g => by simp [h₁], MonoidHom.ext fun k => by simp [h₂]⟩ ⟨d, c⟩
    rw [← e₁, ← e₂]
    rfl
  · rintro π h₁ h₂ ⟨g, k⟩
    exact ⟨jG g * jH k, by simp [h₁, h₂]⟩
  · intro π h₁ h₂ inj
    by_contra hn
    rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at hn
    obtain ⟨_, _⟩ := hn
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    obtain ⟨k, hk⟩ := exists_ne (1 : H)
    obtain ⟨c₁, c₂⟩ := comm π h₁ h₂ g k hg hk
    exact c₂ (inj (c₁.trans (map_one π).symm))

/-- The retraction onto one factor of a free product of any family: it is induced by the identity of
that factor and the trivial homomorphisms of the others, and its kernel is the normal closure of the
images of the others. -/
theorem family {I : Type u} {G : I → Type v} [∀ i, Group (G i)] {P : Type w} [Group P]
    {j : ∀ i, G i →* P} (h : IsFreeProduct.{u, v, w, max u v w} j) (i : I) :
    (∃! r : P →* G i, r.comp (j i) = MonoidHom.id (G i) ∧ ∀ k, k ≠ i → r.comp (j k) = 1) ∧
    Function.Injective (j i) ∧
    ∀ r : P →* G i, r.comp (j i) = MonoidHom.id (G i) → (∀ k, k ≠ i → r.comp (j k) = 1) →
      Function.Surjective r ∧
      r.ker = Subgroup.normalClosure (⋃ k, ⋃ (_ : k ≠ i), Set.range (j k)) := by
  classical
  have key : ∃! r : P →* G i,
      r.comp (j i) = MonoidHom.id (G i) ∧ ∀ k, k ≠ i → r.comp (j k) = 1 := by
    have := IsFreeProduct.lower.{u, v, w, v} h (G i)
      (Pi.mulSingle (M := fun k => G k →* G i) i (MonoidHom.id (G i)))
    refine (existsUnique_congr fun r => ?_).1 this
    constructor
    · intro hr
      exact ⟨by rw [hr, Pi.mulSingle_eq_same],
        fun k hk => by rw [hr, Pi.mulSingle_eq_of_ne hk]⟩
    · rintro ⟨h₁, h₂⟩ k
      by_cases hk : k = i
      · subst hk
        rw [h₁, Pi.mulSingle_eq_same]
      · rw [h₂ k hk, Pi.mulSingle_eq_of_ne hk]
  have inj : Function.Injective (j i) := by
    obtain ⟨r, ⟨hr, -⟩, -⟩ := key
    exact injective_of_retraction hr
  refine ⟨key, inj, fun r h₁ h₂ =>
    ⟨fun g => ⟨j i g, DFunLike.congr_fun h₁ g⟩, (ker_retraction h₁ ?_ ?_).1⟩⟩
  · intro s hs
    simp only [Set.mem_iUnion] at hs
    obtain ⟨k, hk, g, rfl⟩ := hs
    exact DFunLike.congr_fun (h₂ k hk) g
  · rw [eq_top_iff, ← generate h]
    refine Subgroup.closure_mono (Set.iUnion_subset fun k => ?_)
    by_cases hk : k = i
    · subst hk
      exact Set.subset_union_left
    · exact (Set.subset_iUnion₂ (s := fun k (_ : k ≠ i) => Set.range (j k)) k hk).trans
        Set.subset_union_right

/-- `grp.free.free-product-factors-embed.proof-retract-onto-a-factor`: the four statements for every
free product of two groups, the formula for the retraction on reduced sequences, and the retraction
and its kernel for each factor of a free product of a family. -/
theorem factors_embed :
    (∀ (G : Type u) (H : Type v) (P : Type w) [Group G] [Group H] [Group P]
      (jG : G →* P) (jH : H →* P), IsFreeProduct₂.{u, v, w, max u v w} jG jH → Factors jG jH) ∧
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] (r : FreeProd G H →* G),
      r.comp inG = MonoidHom.id G → r.comp inH = 1 →
      ∀ z : FreeProd G H, r z = (partG z.1).prod) ∧
    (∀ (I : Type u) (G : I → Type v) [∀ i, Group (G i)] (P : Type w) [Group P]
      (j : ∀ i, G i →* P), IsFreeProduct.{u, v, w, max u v w} j → ∀ i,
      (∃! r : P →* G i, r.comp (j i) = MonoidHom.id (G i) ∧ ∀ k, k ≠ i → r.comp (j k) = 1) ∧
      Function.Injective (j i) ∧
      ∀ r : P →* G i, r.comp (j i) = MonoidHom.id (G i) → (∀ k, k ≠ i → r.comp (j k) = 1) →
        Function.Surjective r ∧
        r.ker = Subgroup.normalClosure (⋃ k, ⋃ (_ : k ≠ i), Set.range (j k))) :=
  ⟨fun _ _ _ _ _ _ _ _ h => factors h, fun _ _ _ _ _ h₁ h₂ z => retraction_formula h₁ h₂ z,
    fun _ _ _ _ _ _ h i => family h i⟩

end Arche.Lessons.GroupProofs.FreeProducts1.Retract
