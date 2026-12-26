import Arche.Lessons.Astra.LinearPslSimple1.Counts
import Arche.Lessons.Astra.LinearPslSimple1.Intersect

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
namespace Arche.Lessons.Astra.LinearPslSimple1.Normal
open Shared
variable {F : Type*} [Field F] {n : ℕ}

theorem sl (hn : 2 ≤ n) (hf : Good n F) (N : Subgroup SL(n,F)) :
    N.Normal ↔ N ≤ Subgroup.center SL(n,F) ∨ N = ⊤ := by
  constructor
  · intro h
    have := simple hn hf
    let q := QuotientGroup.mk' (Subgroup.center SL(n,F))
    have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
    have hk : q.ker = Subgroup.center SL(n,F) := QuotientGroup.ker_mk' _
    have : (N.map q).Normal := Subgroup.Normal.map h q hs
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map q) with hm | hm
    · left
      rw [← hk]
      exact (Subgroup.map_eq_bot_iff _).mp hm
    · right
      have he : N ⊔ Subgroup.center SL(n,F) = ⊤ := by
        rw [← hk, ← Subgroup.comap_map_eq, hm, Subgroup.comap_top]
      apply top_le_iff.mp
      calc
        ⊤ = commutator SL(n,F) := (perfect hn hf).symm
        _ = ⁅N,N⁆ := by
          unfold commutator
          rw [← he, Subgroup.commutator_sup_right, Subgroup.commutator_center_left,
            Subgroup.commutator_sup_left, Subgroup.commutator_center_right, sup_bot_eq, sup_bot_eq]
        _ ≤ N := Subgroup.commutator_le_left _ _
  · rintro (h|rfl)
    · exact Subgroup.normal_of_le_center h
    · infer_instance

abbrev S (n : ℕ) (F : Type*) [Field F] := (toGL : SL(n,F) →* GL (Fin n) F).range
abbrev P (n : ℕ) (F : Type*) [Field F] := (toPGL : SL(n,F) →* PGL(n,F)).range
abbrev det (n : ℕ) (F : Type*) [Field F] := (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ)

lemma above (N : Subgroup (GL (Fin n) F)) :
    S n F ≤ N ↔ ∃ D : Subgroup Fˣ, N = D.comap (det n F) := by
  unfold S
  rw [range_toGL_eq_ker_det]
  constructor
  · intro h
    exact ⟨N.map (det n F),(Subgroup.comap_map_eq_self h).symm⟩
  · rintro ⟨D,rfl⟩ x hx
    change det n F x ∈ D
    rw [show det n F x = 1 from hx]
    exact D.one_mem

lemma above_normal {N : Subgroup (GL (Fin n) F)} (h : S n F ≤ N) : N.Normal := by
  obtain ⟨D,rfl⟩ := (above N).mp h
  infer_instance

lemma gl (hn : 2 ≤ n) (hf : Good n F) (N : Subgroup (GL (Fin n) F)) :
    N.Normal ↔ N ≤ Subgroup.center (GL (Fin n) F) ∨ S n F ≤ N :=
  ⟨Intersect.gl hn hf (sl hn hf) N, fun h ↦ h.elim Subgroup.normal_of_le_center above_normal⟩

lemma nonzero (F : Type*) [Field F] (hn : 2 ≤ n) : P n F ≠ ⊥ := by
  intro he
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := fun he ↦ zero_ne_one (congrArg Fin.val he)
  let t := SpecialLinearGroup.transvection hij (1:F)
  have hm : toPGL t ∈ P n F := ⟨t,rfl⟩
  rw [he, Subgroup.mem_bot] at hm
  have hz : t ∈ Subgroup.center SL(n,F) := by
    rw [← toPGL_ker]
    exact hm
  exact one_ne_zero ((transvection_mem_center_iff hij _).mp hz)

lemma disjoint (F : Type*) [Field F] (hn : 2 ≤ n) :
    ¬ S n F ≤ Subgroup.center (GL (Fin n) F) := by
  intro h
  apply nonzero F hn
  apply (P n F).eq_bot_iff_forall.mpr
  rintro _ ⟨s,rfl⟩
  exact ProjGenLinGroup.mk_eq_one.mpr (h (show toGL s ∈ S n F from ⟨s,rfl⟩))

lemma pgl (hn : 2 ≤ n) (hf : Good n F) (N : Subgroup PGL(n,F)) :
    N.Normal ↔ N = ⊥ ∨ P n F ≤ N := by
  let q := (ProjGenLinGroup.mk : GL (Fin n) F →* PGL(n,F))
  have hs : Function.Surjective q := ProjGenLinGroup.mk_surjective
  have he : (N.comap q).map q = N := Subgroup.map_comap_eq_self_of_surjective hs N
  constructor
  · intro h
    rcases (gl hn hf (N.comap q)).mp (by infer_instance) with hz|hs'
    · left
      rw [← he]
      apply (Subgroup.map_eq_bot_iff _).mpr
      unfold q
      rw [ProjGenLinGroup.ker_mk]
      exact hz
    · right
      rintro _ ⟨s,rfl⟩
      exact hs' (show toGL s ∈ S n F from ⟨s,rfl⟩)
  · rintro (rfl|h)
    · infer_instance
    have h' : S n F ≤ N.comap q := by
      rintro _ ⟨s,rfl⟩
      exact h (show toPGL s ∈ P n F from ⟨s,rfl⟩)
    rw [← he]
    exact Subgroup.Normal.map (above_normal h') q hs

lemma pgl_simple (hn : 2 ≤ n) (hf : Good n F) :
    IsSimpleGroup PGL(n,F) ↔ ∀ r : Fˣ, ∃ a : Fˣ, a ^ n = r := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have ht : P n F = ⊤ ↔ ∀ r : Fˣ, ∃ a : Fˣ, a ^ n = r := by
    have he : P n F = (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range := by
      ext g
      constructor
      · rintro ⟨s,rfl⟩
        exact ⟨QuotientGroup.mk s,rfl⟩
      · rintro ⟨s,rfl⟩
        obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective s
        exact ⟨s,rfl⟩
    rw [he, MonoidHom.range_eq_top, ProjectiveSpecialLinearGroup.toPGL_surj_iff, Fintype.card_fin]
  rw [← ht]
  constructor
  · intro hs
    have : (P n F).Normal := (pgl hn hf _).mpr (.inr le_rfl)
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left (nonzero F hn)
  · intro hs
    have : Nontrivial PGL(n,F) := Function.Injective.nontrivial
      (ProjectiveSpecialLinearGroup.toPGL_injective (n := Fin n) (R := F))
    refine IsSimpleGroup.mk fun N h ↦ ?_
    exact ((pgl hn hf _).mp h).imp_right (fun hN ↦ top_le_iff.mp (hs ▸ hN))

theorem kinds (F : Type*) [Field F] (hn : 2 ≤ n) :
    (∀ N : Subgroup (GL (Fin n) F), N ≤ Subgroup.center (GL (Fin n) F) → N.Normal) ∧
    (∀ N : Subgroup (GL (Fin n) F), S n F ≤ N ↔ ∃ D : Subgroup Fˣ, N = D.comap (det n F)) ∧
    (∀ N : Subgroup (GL (Fin n) F), S n F ≤ N → N.Normal) ∧
    Function.Injective (Subgroup.comap (det n F)) ∧
    (∀ N : Subgroup (GL (Fin n) F), ¬ (N ≤ Subgroup.center (GL (Fin n) F) ∧ S n F ≤ N)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact ⟨fun _ ↦ Subgroup.normal_of_le_center, above, fun _ ↦ above_normal,
    Subgroup.comap_injective GeneralLinearGroup.det_surjective,
    fun _ h ↦ disjoint F hn (h.2.trans h.1)⟩

theorem classification (hn : 2 ≤ n) (hf : Good n F) :
    (∀ N : Subgroup SL(n,F), N.Normal ↔ N ≤ Subgroup.center SL(n,F) ∨ N = ⊤) ∧
    (∀ N : Subgroup (GL (Fin n) F), N.Normal ↔ N ≤ Subgroup.center (GL (Fin n) F) ∨ S n F ≤ N) ∧
    (∀ N : Subgroup (GL (Fin n) F), N ≤ Subgroup.center (GL (Fin n) F) → N.Normal) ∧
    (∀ N : Subgroup (GL (Fin n) F), S n F ≤ N ↔ ∃ D : Subgroup Fˣ, N = D.comap (det n F)) ∧
    (∀ N : Subgroup (GL (Fin n) F), S n F ≤ N → N.Normal) ∧
    Function.Injective (Subgroup.comap (det n F)) ∧
    (∀ N : Subgroup (GL (Fin n) F), ¬ (N ≤ Subgroup.center (GL (Fin n) F) ∧ S n F ≤ N)) ∧
    (∀ N : Subgroup PGL(n,F), N.Normal ↔ N = ⊥ ∨ P n F ≤ N) ∧
    (IsSimpleGroup PGL(n,F) ↔ ∀ r : Fˣ, ∃ a : Fˣ, a ^ n = r) ∧
    (Finite F →
      Nat.card {N : Subgroup SL(n,F) // N.Normal} = (n.gcd (Nat.card F - 1)).divisors.card + 1 ∧
      Nat.card {N : Subgroup (GL (Fin n) F) // N.Normal} = 2 * (Nat.card F - 1).divisors.card ∧
      Nat.card {N : Subgroup PGL(n,F) // N.Normal} = (n.gcd (Nat.card F - 1)).divisors.card + 1 ∧
      (IsSimpleGroup SL(n,F) ↔ n.gcd (Nat.card F - 1) = 1) ∧
      (IsSimpleGroup PGL(n,F) ↔ n.gcd (Nat.card F - 1) = 1)) := by
  obtain ⟨a,b,c,d,e⟩ := kinds F hn
  exact ⟨sl hn hf, gl hn hf, a,b,c,d,e,pgl hn hf, pgl_simple hn hf,
    fun _ ↦ Counts.counts hn hf (sl hn hf) (gl hn hf) (pgl hn hf) (disjoint F hn) (nonzero F hn)⟩

end Arche.Lessons.Astra.LinearPslSimple1.Normal
