import Mathlib

namespace Arche.Lessons.NoncommutativeRings.Burnside

open Module LinearMap Submodule
noncomputable section

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [Nontrivial V] [FiniteDimensional K V] (A : Subalgebra K (Module.End K V))

def Irreducible : Prop := ∀ U : Submodule K V, (∀ a ∈ A, ∀ x ∈ U, a x ∈ U) →
  U = ⊥ ∨ U = ⊤

/-- ring.noncomm.burnside.proof-by-density -/
theorem byDensity (h : Irreducible A) : A = ⊤ := by
  classical
  have simple : IsSimpleModule A V := by
    refine (isSimpleModule_iff A V).mpr ⟨fun U => ?_⟩
    have hu := h (U.restrictScalars K) (fun a ha x hx => U.smul_mem (⟨a,ha⟩ : A) hx)
    rcases hu with e|e
    · left; exact SetLike.ext fun x => SetLike.ext_iff.mp e x
    · right; exact SetLike.ext fun x => SetLike.ext_iff.mp e x
  have scalar (f : Module.End A V) : ∃ c : K, ∀ x, f x = c • x := by
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars K)
    obtain ⟨x,hx,nz⟩ := hc.exists_hasEigenvector
    let g : Module.End A V := f - c • LinearMap.id
    have hz : g x = 0 := sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hx)
    have hg := g.injective_or_eq_zero.resolve_left (fun i => nz (i (hz.trans (map_zero g).symm)))
    exact ⟨c,fun y => sub_eq_zero.mp (show g y = 0 by rw [hg]; rfl)⟩
  apply eq_top_iff.mpr
  intro T _
  let b := Module.finBasis K V
  let F : Module.End (Module.End A V) V :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := by
        intro f x
        obtain ⟨c,hc⟩ := scalar f
        change T (f x) = f (T x)
        rw [hc,hc,map_smul] }
  obtain ⟨a,ha⟩ := jacobson_density F (Finset.univ.image b)
  have e : T = a.val := b.ext (fun i => ha _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
  rw [e]
  exact a.property

omit [IsAlgClosed K] [Nontrivial V] [FiniteDimensional K V] in
private theorem transitive (h : Irreducible A) (x : V) (hx : x ≠ 0) (y : V) :
    ∃ a : A, a.val x = y := by
  let ev : A →ₗ[K] V :=
    { toFun := fun a => a.val x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have full : LinearMap.range ev = ⊤ := by
    have stable : ∀ a ∈ A, ∀ z ∈ LinearMap.range ev, a z ∈ LinearMap.range ev := by
      rintro a ha _ ⟨b,rfl⟩
      exact ⟨(⟨a,ha⟩ : A)*b,rfl⟩
    apply (h _ stable).resolve_left
    intro e
    have hm : x ∈ LinearMap.range ev := ⟨1,rfl⟩
    rw [e] at hm
    exact hx hm
  exact range_eq_top.mp full y

private theorem minimal (h : Irreducible A) :
    ∃ T : A, ∃ y : V, ∃ f : Dual K V, y ≠ 0 ∧ f ≠ 0 ∧ ∀ x, T.val x = f x • y := by
  classical
  let rank := fun T : A => finrank K (LinearMap.range T.val)
  have existsRank : ∃ n, ∃ T : A, T.val ≠ 0 ∧ rank T = n := ⟨_,1,one_ne_zero,rfl⟩
  obtain ⟨T,nt,rt⟩ := Nat.find_spec existsRank
  obtain ⟨x,hx⟩ : ∃ x, T.val x ≠ 0 := by
    by_contra! e
    exact nt (LinearMap.ext e)
  let y := T.val x
  have proportional (z : V) : ∃ c : K, c • y = T.val z := by
    by_contra hn
    obtain ⟨S,hs⟩ := transitive A h y hx z
    let U := LinearMap.range T.val
    have : Nontrivial U := ⟨⟨⟨y,⟨x,rfl⟩⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩
    let B : Module.End K U := T.val.rangeRestrict.comp (S.val.comp U.subtype)
    obtain ⟨c,hc⟩ := B.exists_eigenvalue
    let D : Module.End K U := B - c • LinearMap.id
    let P : A := (T*S - c • (1 : A))*T
    have formula (w : V) : P.val w = T.val (S.val (T.val w)) - c • T.val w := rfl
    have np : P.val ≠ 0 := by
      intro e
      have zero : P.val x = 0 := by rw [e]; rfl
      rw [formula,show S.val (T.val x) = z from hs] at zero
      exact hn ⟨c,(sub_eq_zero.mp zero).symm⟩
    have notOnto : ¬ Function.Surjective D := by
      obtain ⟨v,hv,nv⟩ := hc.exists_hasEigenvector
      have kill : D v = 0 := sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hv)
      exact fun sur => nv (LinearMap.injective_iff_surjective.mpr sur (kill.trans (map_zero D).symm))
    have smaller : LinearMap.range P.val < U := by
      apply lt_of_le_not_ge
      · rintro _ ⟨w,rfl⟩
        exact (D (T.val.rangeRestrict w)).property
      · intro le
        apply notOnto
        intro v
        obtain ⟨w,hw⟩ := le v.property
        exact ⟨T.val.rangeRestrict w,Subtype.ext hw⟩
    have lt : rank P < rank T := Submodule.finrank_lt_finrank_of_lt smaller
    rw [rt] at lt
    exact Nat.find_min existsRank lt ⟨P,np,rfl⟩
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one K hx
  let f := d.comp T.val
  have nf : f ≠ 0 := fun e => one_ne_zero (hd.symm.trans (show f x = 0 by rw [e]; rfl))
  refine ⟨T,y,f,hx,nf,fun w => ?_⟩
  obtain ⟨c,hc⟩ := proportional w
  change T.val w = d (T.val w) • y
  rw [← hc,map_smul,show d y = 1 from hd,smul_eq_mul,mul_one]

/-- ring.noncomm.burnside.proof-by-rank-one -/
theorem byRankOne (h : Irreducible A) : A = ⊤ := by
  classical
  obtain ⟨T,y,f,ny,nf,form⟩ := minimal A h
  let pre : A →ₗ[K] Dual K V :=
    { toFun := fun S => f.comp S.val
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let W := LinearMap.range pre
  have full : W = ⊤ := by
    have ann : W.dualCoannihilator = ⊥ := by
      by_contra hn
      obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      apply nf
      apply LinearMap.ext
      intro v
      obtain ⟨S,rfl⟩ := transitive A h x nx v
      exact (Submodule.mem_dualCoannihilator x).mp hx (pre S) ⟨S,rfl⟩
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),ann]
    simp
  have elementary (v : V) (g : Dual K V) : g.smulRight v ∈ A := by
    obtain ⟨S,hs⟩ := transitive A h y ny v
    obtain ⟨P,rfl⟩ := (show g ∈ LinearMap.range pre from range_eq_top.mp full g)
    have e : (S*T*P).val = (pre P).smulRight v := by
      ext w
      change S.val (T.val (P.val w)) = f (P.val w) • v
      rw [form,map_smul,hs]
    rw [← e]
    exact (S*T*P).property
  apply eq_top_iff.mpr
  intro L _
  let b := Module.finBasis K V
  have e : L = ∑ i, (b.coord i).smulRight (L (b i)) := by
    ext x
    have eq := congrArg L (b.sum_repr x)
    rw [map_sum] at eq
    simpa [LinearMap.sum_apply, Basis.coord_apply] using eq.symm
  rw [e]
  exact A.sum_mem fun i _ => elementary _ _

end
end Arche.Lessons.NoncommutativeRings.Burnside
