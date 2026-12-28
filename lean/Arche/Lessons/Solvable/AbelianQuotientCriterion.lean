import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# The abelian quotient criterion and the abelianisation

Two proofs of `grp.solvable.abelian-quotient-criterion`, and the universal property
`grp.solvable.abelianisation-universal-property`.
-/

namespace Arche.Lessons.Solvable.AbelianQuotientCriterion

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- `N` is normal and `G / N` is abelian. -/
def AbelianKernel (N : Subgroup G) : Prop := ∃ _ : N.Normal, ∀ x y : G ⧸ N, x * y = y * x

/-- The four statements of the criterion for the group `G`. In statement 2, `G'` is moreover the
least normal subgroup with abelian quotient. -/
def Criterion (G : Type*) [Group G] : Prop :=
  (commutator G).Normal ∧
  ((∀ (N : Subgroup G) [N.Normal], (∀ x y : G ⧸ N, x * y = y * x) ↔ commutator G ≤ N) ∧
    IsLeast {N : Subgroup G | AbelianKernel N} (commutator G)) ∧
  (∀ H : Subgroup G, commutator G ≤ H → AbelianKernel H) ∧
  ((∀ a b : G, a * b = b * a) ↔ commutator G = ⊥)

/-- `G'` is contained in a subgroup exactly when all commutators are. -/
lemma commutator_le_iff (H : Subgroup G) : commutator G ≤ H ↔ ∀ a b : G, ⁅a, b⁆ ∈ H := by
  rw [commutator_eq_closure, closure_le]
  exact ⟨fun h a b => h ⟨a, b, rfl⟩, by rintro h _ ⟨a, b, rfl⟩; exact h a b⟩

/-- `grp.solvable.abelian-quotient-criterion.proof-commutators-die-in-the-quotient`. -/
theorem criterion_by_commutators (G : Type*) [Group G] : Criterion G := by
  -- Statement 1: conjugation maps commutators to commutators
  have s1 : (commutator G).Normal := by
    have hc (g : G) : (commutator G).map (MulAut.conj g).toMonoidHom ≤ commutator G := by
      rw [commutator_eq_closure, MonoidHom.map_closure]
      refine closure_mono ?_
      rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
      exact ⟨_, _, (map_commutatorElement (MulAut.conj g).toMonoidHom a b).symm⟩
    exact ⟨fun x hx g => hc g ⟨x, hx, rfl⟩⟩
  -- Statement 2: two cosets commute exactly when the commutator lies in `N`
  have s2 : ∀ (N : Subgroup G) [N.Normal],
      (∀ x y : G ⧸ N, x * y = y * x) ↔ commutator G ≤ N := by
    intro N _
    have key (a b : G) : (a : G ⧸ N) * b = b * a ↔ ⁅a, b⁆ ∈ N := by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← QuotientGroup.eq_one_iff]
      exact Iff.of_eq (congrArg (· = 1) (map_commutatorElement (QuotientGroup.mk' N) a b).symm)
    rw [commutator_le_iff]
    refine ⟨fun h a b => (key a b).mp (h a b), fun h x y => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact (key a b).mpr (h a b)
  refine ⟨s1, ⟨s2, ⟨s1, (s2 _).mpr le_rfl⟩, fun N ⟨_, h⟩ => (s2 N).mp h⟩, fun H hH => ?_, ?_⟩
  · -- Statement 3: `g h g⁻¹ = [g, h] h`
    have hn : H.Normal := ⟨fun h hh g => by
      have e : g * h * g⁻¹ = ⁅g, h⁆ * h := by rw [commutatorElement_def]; group
      rw [e]
      exact H.mul_mem ((commutator_le_iff H).mp hH g h) hh⟩
    exact ⟨hn, (s2 H).mpr hH⟩
  · -- Statement 4: `G` is abelian exactly when every commutator is trivial
    rw [← le_bot_iff, commutator_le_iff]
    simp only [mem_bot, commutatorElement_eq_one_iff_mul_comm]

/-- `grp.solvable.abelian-quotient-criterion.proof-intersect-all-abelian-kernels`. The subgroup `M`
is the intersection of all normal subgroups with abelian quotient. -/
theorem criterion_by_intersection (G : Type*) [Group G] : Criterion G := by
  let M : Subgroup G := sInf {N | AbelianKernel N}
  -- Step 1: `G / M` embeds in the product of the abelian quotients
  have step1 : AbelianKernel M := by
    have hn : M.Normal := ⟨fun x hx g => mem_sInf.mpr fun N hN =>
      hN.1.conj_mem x (mem_sInf.mp hx N hN) g⟩
    have (N : {N : Subgroup G // AbelianKernel N}) : N.1.Normal := N.2.1
    let φ : G →* (∀ N : {N : Subgroup G // AbelianKernel N}, G ⧸ N.1) :=
      MonoidHom.pi fun N => QuotientGroup.mk' N.1
    have hker : φ.ker = M := by
      ext g
      rw [MonoidHom.mem_ker, mem_sInf]
      constructor
      · intro h N hN
        have := hN.1
        exact (QuotientGroup.eq_one_iff g).mp (congrFun h ⟨N, hN⟩)
      · exact fun h => funext fun N => (QuotientGroup.eq_one_iff g).mpr (h N.1 N.2)
    let e : G ⧸ M ≃* φ.range :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
    refine ⟨hn, fun x y => e.injective (Subtype.ext ?_)⟩
    rw [map_mul, map_mul]
    exact funext fun N => N.2.2 _ _
  have hleast (N : Subgroup G) (hN : AbelianKernel N) : M ≤ N := sInf_le hN
  -- Step 2: `G' ≤ M`
  have step2 : commutator G ≤ M := by
    refine le_sInf fun N ⟨hn, hN⟩ => (commutator_le_iff N).mpr fun a b => ?_
    have h : QuotientGroup.mk' N ⁅a, b⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hN _ _
    exact (QuotientGroup.eq_one_iff _).mp h
  -- Step 3: `G'` is one of the subgroups that are intersected
  have hG' : AbelianKernel (commutator G) := by
    have mem := (commutator_le_iff (commutator G)).mp le_rfl
    have hn : (commutator G).Normal := ⟨fun x hx g => by
      have e : g * x * g⁻¹ = ⁅g, x⁆ * x := by rw [commutatorElement_def]; group
      rw [e]
      exact mul_mem (mem g x) hx⟩
    refine ⟨hn, fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ y
    have e : a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
    have h1 : QuotientGroup.mk' (commutator G) ⁅a, b⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (mem a b)
    rw [← map_mul, e, map_mul, h1, one_mul, map_mul]
  have hM : M = commutator G := le_antisymm (hleast _ hG') step2
  -- Statement 2: `G / N` is an image of `G / G'` when `G' ≤ N`
  have s2 : ∀ (N : Subgroup G) [N.Normal],
      (∀ x y : G ⧸ N, x * y = y * x) ↔ commutator G ≤ N := by
    intro N hn
    refine ⟨fun h => hM ▸ hleast N ⟨hn, h⟩, fun h => ?_⟩
    have := hG'.1
    let f : G ⧸ commutator G →* G ⧸ N :=
      QuotientGroup.lift _ (QuotientGroup.mk' N) fun g hg => (QuotientGroup.eq_one_iff g).mpr (h hg)
    have hf : Function.Surjective f := fun y => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨(g : G ⧸ commutator G), rfl⟩
    intro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← map_mul, hG'.2, map_mul]
  refine ⟨hG'.1, ⟨s2, hG', fun N hN => hM ▸ hleast N hN⟩, fun H hH => ?_, ?_⟩
  · -- Statement 3: `H / G'` is normal in the abelian group `G / G'`, and `H` is its inverse image
    have := hG'.1
    have hq : (H.map (QuotientGroup.mk' (commutator G))).Normal :=
      ⟨fun x hx g => by rwa [hG'.2 g x, mul_inv_cancel_right]⟩
    have hn : H.Normal := by
      have h := hq.comap (QuotientGroup.mk' (commutator G))
      rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hH] at h
    exact ⟨hn, (s2 H).mpr hH⟩
  · -- Statement 4: `G ≅ G / 1`
    rw [← le_bot_iff, ← s2 ⊥]
    let e : G ⧸ (⊥ : Subgroup G) ≃* G := QuotientGroup.quotientBot
    refine ⟨fun h x y => e.injective ?_, fun h a b => e.symm.injective ?_⟩
    · rw [map_mul, map_mul, h]
    · rw [map_mul, map_mul, h]

/-- `grp.solvable.abelianisation-universal-property.proof-kernel-contains-commutators`. The
abelianisation is `G / G'`, and `mk'` is the projection `π`. -/
theorem abelianisation_universal {A : Type*} [CommGroup A] :
    (∀ f : G →* A,
      (∃! h : G ⧸ commutator G →* A, f = h.comp (QuotientGroup.mk' (commutator G))) ∧
      ∀ h : G ⧸ commutator G →* A, f = h.comp (QuotientGroup.mk' (commutator G)) →
        (∀ g : G, h (g : G ⧸ commutator G) = f g) ∧ h.range = f.range) ∧
    Function.Bijective fun h : G ⧸ commutator G →* A =>
      h.comp (QuotientGroup.mk' (commutator G)) := by
  have hinj : Function.Injective fun h : G ⧸ commutator G →* A =>
      h.comp (QuotientGroup.mk' (commutator G)) := by
    intro h h' e
    refine MonoidHom.ext fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact DFunLike.congr_fun e g
  have hex (f : G →* A) : ∃ h : G ⧸ commutator G →* A,
      h.comp (QuotientGroup.mk' (commutator G)) = f := by
    have hker : commutator G ≤ f.ker := (commutator_le_iff _).mpr fun a b => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    exact ⟨QuotientGroup.lift _ f fun g hg => hker hg, MonoidHom.ext fun _ => rfl⟩
  refine ⟨fun f => ⟨?_, ?_⟩, hinj, hex⟩
  · obtain ⟨h, hh⟩ := hex f
    exact ⟨h, hh.symm, fun h' e => hinj (e.symm.trans hh.symm)⟩
  · rintro h rfl
    refine ⟨fun _ => rfl, ?_⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨_, rfl⟩

end Arche.Lessons.Solvable.AbelianQuotientCriterion
