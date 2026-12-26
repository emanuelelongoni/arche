import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.ResiduallyFinite

/-- A group is residually finite if every nonidentity element has nonidentity image in some finite
quotient. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧ (g : G ⧸ N) ≠ 1

/-- The definition agrees with Mathlib's. -/
theorem residuallyFinite_iff (G : Type*) [Group G] :
    IsResiduallyFinite G ↔ Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
  refine forall₂_congr fun g _ => ⟨?_, ?_⟩
  · rintro ⟨N, hN, hfin, hg⟩
    exact ⟨{ toSubgroup := N, isNormal' := hN, isFiniteIndex' := Subgroup.finiteIndex_of_finite_quotient },
      fun h => hg ((QuotientGroup.eq_one_iff g).mpr h)⟩
  · rintro ⟨N, hg⟩
    exact ⟨N.toSubgroup, inferInstance, inferInstance,
      fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩

/-- An injective partial map of a finite set, given by its list of pairs `s i ↦ t i`, extends to a
permutation: the two complements have the same size. -/
theorem exists_perm_extending {V I : Type*} [Finite V] {s t : I → V} (hs : Function.Injective s)
    (ht : Function.Injective t) : ∃ p : Equiv.Perm V, ∀ i, p (s i) = t i := by
  classical
  have := Fintype.ofFinite V
  let e : {v // v ∈ Set.range s} ≃ {v // v ∈ Set.range t} :=
    (Equiv.ofInjective s hs).symm.trans (Equiv.ofInjective t ht)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (s i) ⟨i, rfl⟩]
  have h : (Equiv.ofInjective s hs).symm ⟨s i, ⟨i, rfl⟩⟩ = i := by
    rw [Equiv.symm_apply_eq]; rfl
  change ((Equiv.ofInjective t ht) ((Equiv.ofInjective s hs).symm ⟨s i, ⟨i, rfl⟩⟩) : V) = t i
  rw [h]
  rfl

section Completion

variable {X : Type*} (w : List (X × Bool))

/-- The path that reads `w`, on the vertices `0, …, |w|`: the positions of `w` that carry the
symbol `x` are the edges with the label `x`. -/
def Edge (x : X) : Type := {i : Fin w.length // (w[i]).1 = x}

variable {w}

/-- Where the generator `x` moves from, at the edge `i`. -/
def src {x : X} (i : Edge w x) : Fin (w.length + 1) := if (w[i.1]).2 then i.1.succ else i.1.castSucc

/-- Where the generator `x` moves to, at the edge `i`. -/
def tgt {x : X} (i : Edge w x) : Fin (w.length + 1) := if (w[i.1]).2 then i.1.castSucc else i.1.succ

/-- In a reduced word neighbouring letters with the same symbol have the same sign. -/
theorem sign_eq (hw : FreeGroup.IsReduced w) {i j : Fin w.length} (hij : (i : ℕ) + 1 = j)
    (h : (w[i]).1 = (w[j]).1) : (w[i]).2 = (w[j]).2 := by
  have h1 := List.isChain_iff_getElem.mp hw i (by omega)
  simp only [hij] at h1
  exact h1 h

/-- The path of a reduced word is folded: no two edges with the same label have the same start,
and no two have the same end. -/
theorem folded (hw : FreeGroup.IsReduced w) (x : X) :
    Function.Injective (src : Edge w x → _) ∧ Function.Injective (tgt : Edge w x → _) := by
  constructor <;>
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
    refine Subtype.ext (Fin.ext ?_)
    have hv := congrArg Fin.val h
    simp only [src, tgt] at hv
    have h1 := fun e : (i : ℕ) + 1 = j => sign_eq hw e (hi.trans hj.symm)
    have h2 := fun e : (j : ℕ) + 1 = i => sign_eq hw e (hj.trans hi.symm)
    cases hbi : (w[i]).2 <;> cases hbj : (w[j]).2 <;>
      simp only [hbi, hbj, Bool.false_eq_true, ite_true, ite_false, Fin.val_succ, Fin.val_castSucc,
        reduceCtorEq, imp_false] at hv h1 h2 ⊢ <;> omega

/-- Completion to finite index for the trivial subgroup and one element `g ≠ e`: some subgroup of
finite index does not contain `g`. The path that reads `g` is completed to a permutation of its
vertices for each symbol, and the subgroup is the stabiliser of the end from which `g` is read. -/
theorem exists_finite_index_avoiding_word (g : FreeGroup X) (hg : g ≠ 1) :
    ∃ K : Subgroup (FreeGroup X), K.FiniteIndex ∧ g ∉ K := by
  classical
  set w := g.toWord
  have hw : FreeGroup.IsReduced w := FreeGroup.isReduced_toWord
  choose p hp using fun x => exists_perm_extending (folded hw x).1 (folded hw x).2
  let ρ : FreeGroup X →* Equiv.Perm (Fin (w.length + 1)) := FreeGroup.lift p
  -- one letter moves the vertex `i + 1` to the vertex `i`
  have hstep (i : Fin w.length) : ρ (FreeGroup.mk [w[i]]) i.succ = i.castSucc := by
    have h1 := hp (w[i]).1 ⟨i, rfl⟩
    rcases hy : w[i] with ⟨x, b⟩
    simp only [src, tgt, hy] at h1
    cases b
    · have h2 : ρ (FreeGroup.mk [(x, false)]) = (p x)⁻¹ := by simp [ρ]
      rw [h2, Equiv.Perm.inv_eq_iff_eq]
      simpa using h1.symm
    · have h2 : ρ (FreeGroup.mk [(x, true)]) = p x := by simp [ρ]
      rw [h2]
      simpa using h1
  -- so the final segment of `w` from `i` on moves the last vertex to the vertex `i`
  have hread (k : ℕ) : ∀ i : Fin (w.length + 1), (i : ℕ) + k = w.length →
      ρ (FreeGroup.mk (w.drop i)) (Fin.last _) = i := by
    induction k with
    | zero =>
      intro i hi
      rw [List.drop_eq_nil_of_le (by omega), ← FreeGroup.one_eq_mk, map_one]
      exact Fin.ext (by simp; omega)
    | succ k ih =>
      intro i hi
      have hlt : (i : ℕ) < w.length := by omega
      rw [List.drop_eq_getElem_cons hlt, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul,
        Equiv.Perm.mul_apply]
      have h1 := ih (Fin.succ ⟨i, hlt⟩) (by simp; omega)
      simp only [Fin.val_succ] at h1
      rw [h1]
      exact hstep ⟨i, hlt⟩
  let K : Subgroup (FreeGroup X) :=
    (MulAction.stabilizer (Equiv.Perm (Fin (w.length + 1))) (Fin.last w.length)).comap ρ
  refine ⟨K, ?_, fun hK => ?_⟩
  · have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_ker ρ
    exact Subgroup.finiteIndex_of_le (H := ρ.ker) fun a ha => by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp ha]; exact Subgroup.one_mem _
  · have h1 := hread w.length 0 (by simp)
    rw [Fin.val_zero, List.drop_zero, show FreeGroup.mk w = g from FreeGroup.mk_toWord] at h1
    have h2 : ρ g (Fin.last _) = Fin.last _ := hK
    have h3 := congrArg Fin.val (h1.symm.trans h2)
    have h4 : w.length = 0 := h3.symm
    exact hg (FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp h4))

end Completion

/-- The same for any free group. -/
theorem exists_finite_index_avoiding {F : Type*} [Group F] [IsFreeGroup F] (g : F) (hg : g ≠ 1) :
    ∃ K : Subgroup F, K.FiniteIndex ∧ g ∉ K := by
  let e := IsFreeGroup.toFreeGroup F
  obtain ⟨K, hK, hgK⟩ := exists_finite_index_avoiding_word (e g) (by simpa using hg)
  refine ⟨K.comap e.toMonoidHom, ⟨?_⟩, hgK⟩
  rw [Subgroup.index_comap_of_surjective K e.surjective]
  exact hK.index_ne_zero

/-- `grp.free.residually-finite.proof-separate-from-the-trivial-subgroup`. Every free group, of any
rank, is residually finite. -/
theorem free_residuallyFinite (F : Type*) [Group F] [IsFreeGroup F] :
    IsResiduallyFinite F := by
  intro g hg
  obtain ⟨K, hK, hgK⟩ := exists_finite_index_avoiding g hg
  -- the action on the left cosets of `K` has finite image
  let φ : F →* Equiv.Perm (F ⧸ K) := MulAction.toPermHom F (F ⧸ K)
  -- `g` moves the coset `K` to `gK ≠ K`
  have hφ : φ g ≠ 1 := by
    intro h
    have h1 : g • ((1 : F) : F ⧸ K) = ((1 : F) : F ⧸ K) :=
      DFunLike.congr_fun h ((1 : F) : F ⧸ K)
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one] at h1
    exact hgK (by simpa using h1)
  -- the image is the quotient of `F` by the kernel
  refine ⟨φ.ker, inferInstance, ?_, fun h => hφ ((QuotientGroup.eq_one_iff g).mp h)⟩
  exact Finite.of_equiv φ.range (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv

end Arche.Lessons.GroupProofs.FreeUniversal2.ResiduallyFinite
