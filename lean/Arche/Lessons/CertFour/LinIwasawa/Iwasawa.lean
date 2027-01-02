import Mathlib
import Arche.Lessons.CertFour.LinIwasawa.Shared
import Arche.Lessons.CertFour.LinIwasawa.Blocks
import Arche.Lessons.CertFour.LinIwasawa.NormalSubgroups

namespace Arche.Lessons.CertFour.LinIwasawa.Iwasawa

open MulAction Shared
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- Source: grp.linear.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element. -/
theorem factorisation (H : Subgroup G) (hH : SubTransitive H X) (x : X) :
    (Set.univ : Set G) = (H : Set G) * (stabilizer G x : Set G) := by
  refine (Set.eq_univ_of_forall fun g => ?_).symm
  obtain ⟨h, hh, hx⟩ := hH x (g • x)
  have hs : h⁻¹ * g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, ← hx, inv_smul_smul]
  exact Set.mem_mul.2 ⟨h, hh, h⁻¹ * g, hs, mul_inv_cancel_left h g⟩

/-- Source:
grp.linear.iwasawa-factorisation-for-normal-subgroups.proof-normalise-the-product. -/
theorem normaliseProduct (hp : Primitive G X) (x : X) (A : Subgroup G)
    (hA : NormalIn A (stabilizer G x)) (hgen : ConjugatesGenerate A)
    (N : Subgroup G) [hN : N.Normal] :
    N ≤ kernel G X ∨ (Set.univ : Set G) = (N : Set G) * (A : Set G) := by
  by_cases hK : N ≤ kernel G X
  · exact Or.inl hK
  right
  -- Step 1
  have ht : SubTransitive N X :=
    (NormalSubgroups.byMaximalStabiliser hp N).resolve_left hK
  -- Step 2
  have hG := factorisation N ht x
  -- Step 3: `NA` is a subgroup, normalised by `G_x` and by `N`
  have hmul : ((N ⊔ A : Subgroup G) : Set G) = (N : Set G) * (A : Set G) :=
    Subgroup.normal_mul N A
  have hs : ∀ s ∈ stabilizer G x, ∀ y ∈ N ⊔ A, s * y * s⁻¹ ∈ N ⊔ A := by
    intro s hs y hy
    obtain ⟨n, hn, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hy
    have : s * (n * a) * s⁻¹ = (s * n * s⁻¹) * (s * a * s⁻¹) := by group
    rw [this]
    exact Subgroup.mul_mem_sup (hN.conj_mem n hn s) (hA.2 s hs a ha)
  have hn : ∀ n ∈ N, ∀ y ∈ N ⊔ A, n * y * n⁻¹ ∈ N ⊔ A := fun n hn y hy =>
    (N ⊔ A).mul_mem ((N ⊔ A).mul_mem (le_sup_left (a := N) hn) hy)
      ((N ⊔ A).inv_mem (le_sup_left (a := N) hn))
  have hnormal : ∀ g : G, ∀ y ∈ N ⊔ A, g * y * g⁻¹ ∈ N ⊔ A := by
    intro g y hy
    obtain ⟨n, hn', s, hs', rfl⟩ := Set.mem_mul.1 (hG ▸ Set.mem_univ g)
    have := hn n hn' _ (hs s hs' y hy)
    have e : n * s * y * (n * s)⁻¹ = n * (s * y * s⁻¹) * n⁻¹ := by group
    rwa [e]
  -- Step 4
  have htop : N ⊔ A = ⊤ := by
    refine top_le_iff.1 (hgen ▸ (Subgroup.closure_le _).2 ?_)
    rintro _ ⟨g, a, ha, rfl⟩
    exact hnormal g a (le_sup_right (a := N) ha)
  rw [← hmul, htop, Subgroup.coe_top]

/-- The second isomorphism theorem for `G = NA`: `A/(A ∩ N) ≅ G/N`. -/
noncomputable def secondIso (N A : Subgroup G) [N.Normal]
    (h : (Set.univ : Set G) = (N : Set G) * (A : Set G)) :
    A ⧸ ((QuotientGroup.mk' N).comp A.subtype).ker ≃* G ⧸ N :=
  QuotientGroup.quotientKerEquivOfSurjective _ (by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨n, hn, a, ha, rfl⟩ := Set.mem_mul.1 (h ▸ Set.mem_univ g)
    refine ⟨⟨a, ha⟩, ?_⟩
    have : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    rw [map_mul, this, one_mul]
    rfl)

/-- The kernel in `secondIso` is `A ∩ N`. -/
theorem secondIso_ker (N A : Subgroup G) [N.Normal] :
    ((QuotientGroup.mk' N).comp A.subtype).ker = N.subgroupOf A := by
  ext a
  simp [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]

/-- If `G/N` is abelian then `G' ≤ N`. -/
theorem derived_le (N : Subgroup G) [N.Normal] (h : ∀ a b : G ⧸ N, a * b = b * a) :
    commutator G ≤ N := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [← QuotientGroup.eq_one_iff, commutatorElement_def]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  rw [h (a : G ⧸ N) b]
  group

/-- If every normal subgroup is inside `K` or is everything, `G/K` is simple. -/
theorem simple_of_dichotomy (hp : Primitive G X)
    (h : ∀ N : Subgroup G, N.Normal → N ≤ kernel G X ∨ N = ⊤) :
    IsSimpleGroup (G ⧸ kernel G X) := by
  -- some element moves a point
  have hne : kernel G X ≠ ⊤ := by
    obtain ⟨x, y, hxy⟩ := hp.two
    obtain ⟨g, hg⟩ := hp.trans x y
    exact fun e => hxy ((mem_kernel.1 (e ▸ Subgroup.mem_top g) x).symm.trans hg)
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top_of_normal := fun M hM => ?_ }
  · obtain ⟨g, -, hg⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hne)
    exact ⟨g, 1, fun e => hg ((QuotientGroup.eq_one_iff g).1 e)⟩
  · -- correspondence: `M` is the image of its preimage
    have hback := Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective (kernel G X)) M
    rcases h (M.comap (QuotientGroup.mk' _)) (hM.comap _) with h | h
    · left
      rw [← hback, eq_bot_iff]
      rintro _ ⟨g, hg, rfl⟩
      exact (QuotientGroup.eq_one_iff g).2 (h hg)
    · right
      rw [← hback, h, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]

/-- Source: grp.linear.iwasawa.proof-normal-subgroup-times-point-stabiliser. -/
theorem criterion (hp : Primitive G X) (x : X) (A : Subgroup G)
    (hA : NormalIn A (stabilizer G x)) (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hgen : ConjugatesGenerate A) :
    ((∀ N : Subgroup G, N.Normal →
        N ≤ kernel G X ∨
          ((Set.univ : Set G) = (N : Set G) * (A : Set G) ∧ commutator G ≤ N)) ∧
      ∀ N : Subgroup G, N.Normal → N ≤ kernel G X ∨ commutator G ≤ N) ∧
    (commutator G = ⊤ → IsSimpleGroup (G ⧸ kernel G X)) := by
  have one : ∀ N : Subgroup G, N.Normal →
        N ≤ kernel G X ∨
          ((Set.univ : Set G) = (N : Set G) * (A : Set G) ∧ commutator G ≤ N) := by
    intro N hN
    refine (normaliseProduct hp x A hA hgen N).imp_right fun h => ⟨h, ?_⟩
    -- Step 5: `G/N ≅ A/(A ∩ N)` is abelian
    have hq : ∀ a b : A ⧸ ((QuotientGroup.mk' N).comp A.subtype).ker, a * b = b * a := by
      intro a b
      induction a using QuotientGroup.induction_on with | H a =>
      induction b using QuotientGroup.induction_on with | H b =>
      have e : a * b = b * a := Subtype.ext (hab a a.2 b b.2)
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, e]
    refine derived_le N fun a b => ?_
    apply (secondIso N A h).symm.injective
    rw [map_mul, map_mul, hq]
  refine ⟨⟨one, fun N hN => (one N hN).imp_right And.right⟩, fun hperf => ?_⟩
  exact simple_of_dichotomy hp fun N hN =>
    (one N hN).imp_right fun h => top_le_iff.1 (hperf ▸ h.2)

/-- Source: grp.linear.iwasawa.proof-pass-to-the-quotient. -/
theorem passToQuotient (hp : Primitive G X) (x : X) (A : Subgroup G)
    (hA : NormalIn A (stabilizer G x)) (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hgen : ConjugatesGenerate A) (N : Subgroup G) [hN : N.Normal] :
    N ≤ kernel G X ∨
      ((Set.univ : Set G) = (N : Set G) * (A : Set G) ∧ commutator G ≤ N) := by
  by_cases hK : N ≤ kernel G X
  · exact Or.inl hK
  right
  have hG := factorisation N ((NormalSubgroups.byMaximalStabiliser hp N).resolve_left hK) x
  let π := QuotientGroup.mk' N
  -- `π(G_x) = G/N`
  have hsurj : ∀ q : G ⧸ N, ∃ s ∈ stabilizer G x, π s = q := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨n, hn, s, hs, rfl⟩ := Set.mem_mul.1 (hG ▸ Set.mem_univ g)
    refine ⟨s, hs, ?_⟩
    have : π n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    change π s = π (n * s)
    rw [map_mul, this, one_mul]
  -- `π(A)` is normal
  have hnormal : (A.map π).Normal := by
    constructor
    rintro _ ⟨a, ha, rfl⟩ q
    obtain ⟨s, hs, rfl⟩ := hsurj q
    exact ⟨s * a * s⁻¹, hA.2 s hs a ha, by simp⟩
  -- every conjugate of `A` maps into `π(A)`, and they generate
  have htop : A.map π = ⊤ := by
    have h1 : (⊤ : Subgroup G) ≤ (A.map π).comap π := by
      rw [← hgen, Subgroup.closure_le]
      rintro _ ⟨g, a, ha, rfl⟩
      change π (g * a * g⁻¹) ∈ A.map π
      rw [map_mul, map_mul, map_inv]
      exact hnormal.conj_mem _ (Subgroup.mem_map_of_mem π ha) _
    refine (Subgroup.eq_top_iff' _).2 fun q => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact h1 (Subgroup.mem_top g)
  constructor
  · refine (Set.eq_univ_of_forall fun g => ?_).symm
    obtain ⟨a, ha, hag⟩ : π g ∈ A.map π := htop ▸ Subgroup.mem_top _
    refine Set.mem_mul.2 ⟨g * a⁻¹, ?_, a, ha, by simp⟩
    refine (QuotientGroup.eq_one_iff _).1 (?_ : π (g * a⁻¹) = 1)
    rw [map_mul, map_inv, hag, mul_inv_cancel]
  · refine derived_le N fun p q => ?_
    obtain ⟨a, ha, rfl⟩ : p ∈ A.map π := htop ▸ Subgroup.mem_top _
    obtain ⟨b, hb, rfl⟩ : q ∈ A.map π := htop ▸ Subgroup.mem_top _
    rw [← map_mul, ← map_mul, hab a ha b hb]

end Arche.Lessons.CertFour.LinIwasawa.Iwasawa
