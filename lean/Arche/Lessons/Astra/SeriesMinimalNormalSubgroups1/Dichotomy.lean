import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Orbit
import Arche.Lessons.Solvable.ActionOnMinimalNormal

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Dichotomy
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.SimplePowers
open Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts
open Arche.Lessons.Solvable.AbelianMinimalNormal Arche.Lessons.Solvable.ActionOnMinimalNormal
open scoped IsMulCommutative

variable {G : Type*} [Group G] {N : Subgroup G} {k : ℕ}

def LinearCase (N : Subgroup G) [N.Normal] : Prop :=
  ∃ (_ : IsMulCommutative N) (p : ℕ), p.Prime ∧ ElementaryAt p N ∧
    ∃ (_ : Module (ZMod p) (Additive N))
      (c : G →* LinearMap.GeneralLinearGroup (ZMod p) (Additive N)),
      (∀ (g : G) (x : N), (c g : Additive N →ₗ[ZMod p] Additive N) (Additive.ofMul x) =
        Additive.ofMul ((MulAut.conjNormal g : MulAut N) x)) ∧
      ∀ U : Submodule (ZMod p) (Additive N),
        (∀ g : G, ∀ v ∈ U, (c g : Additive N →ₗ[ZMod p] Additive N) v ∈ U) → U = ⊥ ∨ U = ⊤

private theorem linear [N.Normal] [Finite N] (mn : MinimalNormal N)
    (full : Subgroup.center N = ⊤) : LinearCase N := by
  have comm (a b : N) : a*b = b*a :=
    Subgroup.mem_center_iff.mp (show b ∈ Subgroup.center N by rw [full]; trivial) a
  let : IsMulCommutative N := ⟨⟨comm⟩⟩
  obtain ⟨p,hp,he⟩ := elementary_by_torsion N mn
    (fun a ha b hb => congrArg Subtype.val (comm ⟨a,ha⟩ ⟨b,hb⟩)) inferInstance
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,c,hc,_,_,_,_,_,_,irr⟩ := invariant_subspaces_are_normal_subgroups p N he.1
  exact ⟨inferInstance,p,hp,he,m,c,hc,(irr.mp mn).2⟩

private theorem nonabelian {T : Fin k → Subgroup G} (h : IsInternalProduct T)
    (simple : ∀ i, IsSimpleGroup (T i)) (z : Subgroup.center G = ⊥) :
    NonabelianSimple T := by
  intro i
  refine ⟨simple i, ?_⟩
  by_contra! ab
  let : IsSimpleGroup (T i) := simple i
  obtain ⟨a,ha⟩ := exists_ne (1 : T i)
  have central : (a : G) ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro x
    rw [← mul_inv_eq_iff_eq_mul, conj_eq h x a.property,
      ab _ (coord h i x).property _ a.property, mul_inv_cancel_right]
  rw [z] at central
  exact ha (Subtype.ext (Subgroup.mem_bot.mp central))

private theorem transitive [N.Normal] (mn : MinimalNormal N) {T : Fin k → Subgroup N}
    (ht : IsInternalProduct T) (hs : NonabelianSimple T) (i j : Fin k) :
    ∃ g : G, (T i).map (MulAut.conjNormal g : MulAut N).toMonoidHom = T j := by
  let c := MulAut.conjNormal (H := N)
  let O : Set (Fin k) := {a | ∃ g : G, (T i).map (c g).toMonoidHom = T a}
  have oi : i ∈ O := ⟨1, Orbit.initial c (T i)⟩
  have normal : ((part T O).map N.subtype).Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    have stable : part T O ≤ (part T O).comap (c g).toMonoidHom := by
      obtain ⟨π,hπ⟩ := automorphism_permutes ht hs (c g)
      refine iSup₂_le fun a ha => Subgroup.map_le_iff_le_comap.mp ?_
      rw [hπ]
      apply le_part
      obtain ⟨u,hu⟩ := ha
      refine ⟨g*u, ?_⟩
      rw [← hπ, ← hu, Subgroup.map_map, map_mul]
      rfl
    exact ⟨c g x, stable hx, rfl⟩
  have ne : part T O ≠ ⊥ := fun e => ne_bot hs i (bot_unique ((le_part oi).trans_eq e))
  have full := (Orbit.lift mn normal).resolve_left ne
  have all := part_injective ht hs (full.trans (part_univ ht).symm)
  exact (show j ∈ O by rw [all]; trivial)

def ProductCase (N : Subgroup G) [N.Normal] : Prop :=
  ¬ IsMulCommutative N ∧ Subgroup.center N = ⊥ ∧
  ∃ (n : ℕ) (T : Fin (n+1) → Subgroup N),
    IsInternalProduct T ∧ NonabelianSimple T ∧
    (∀ i j, Nonempty (T i ≃* T j)) ∧
    (∀ K : Subgroup N, MinimalNormal K ↔ ∃ i, K = T i) ∧
    (∀ (m : ℕ) (U : Fin m → Subgroup N), IsInternalProduct U →
      (∀ i, IsSimpleGroup (U i)) → m = n+1 ∧ ∃ σ : Fin m ≃ Fin (n+1), ∀ i, U i = T (σ i)) ∧
    (∀ g : G, ∃ π : Equiv.Perm (Fin (n+1)), ∀ i,
      (T i).map (MulAut.conjNormal g : MulAut N).toMonoidHom = T (π i)) ∧
    ∀ i j, ∃ g : G, (T i).map (MulAut.conjNormal g : MulAut N).toMonoidHom = T j

private theorem product [N.Normal] [Finite N] (mn : MinimalNormal N)
    (z : Subgroup.center N = ⊥) : ProductCase N := by
  have notcomm : ¬ IsMulCommutative N := by
    intro ab
    obtain ⟨a,ha⟩ := N.ne_bot_iff_exists_ne_one.mp mn.2.1
    have mem : a ∈ Subgroup.center N := Subgroup.mem_center_iff.mpr fun b => mul_comm b a
    rw [z] at mem
    exact ha (Subgroup.mem_bot.mp mem)
  obtain ⟨S,_,simple,n,⟨e⟩⟩ := (Orbit.conjugates N mn).1
  obtain ⟨T,ht,iso⟩ := exists_internal e
  have sim (i) : IsSimpleGroup (T i) := by
    obtain ⟨f⟩ := iso i
    let : Nontrivial (T i) := f.toEquiv.nontrivial
    exact IsSimpleGroup.isSimpleGroup_of_surjective f.symm.toMonoidHom f.symm.surjective
  have hs := nonabelian ht sim z
  refine ⟨notcomm,z,n,T,ht,hs,?_,minimalNormal_iff ht hs,?_,
    fun g => automorphism_permutes ht hs (MulAut.conjNormal g),transitive mn ht hs⟩
  · intro i j
    obtain ⟨f⟩ := iso i
    obtain ⟨g⟩ := iso j
    exact ⟨f.trans g.symm⟩
  · intro m U hu su
    exact factors_unique ht hs hu (nonabelian hu su z)

theorem dichotomy (N : Subgroup G) [Finite N] (mn : MinimalNormal N) :
    let _ : N.Normal := mn.1
    (LinearCase N ∨ ProductCase N) ∧ ¬ (LinearCase N ∧ ProductCase N) := by
  let : N.Normal := mn.1
  refine ⟨?_, fun ⟨⟨ab,_⟩,prod⟩ => prod.1 ab⟩
  have norm : ((Subgroup.center N).map N.subtype).Normal := inferInstance
  rcases Orbit.lift mn norm with bot|top
  · exact Or.inr (product mn bot)
  · exact Or.inl (linear mn top)

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Dichotomy
