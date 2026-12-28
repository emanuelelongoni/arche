import Arche.Lessons.Singular.Cellular

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Nets

open Set
open scoped unitInterval

/-- Only the incidence and parameter order of the arcs in top.drawings.drawing
are needed. E indexes edges, not oriented edge ends. -/
structure Drawing (M E : Type*) where
  corners : Set M
  finite : corners.Finite
  arc : E → I → M
  simple : ∀ e, Function.Injective (arc e)
  start : ∀ e, arc e 0 ∈ corners
  finish : ∀ e, arc e 1 ∈ corners
  inside : ∀ e t, 0 < t → t < 1 → arc e t ∉ corners
  unique : ∀ e t, 0 < t → t < 1 → ∀ f s, arc e t = arc f s → e = f

namespace Drawing
variable {M E E' : Type*} (A : Drawing M E) (B : Drawing M E') (X : Set M)

def lines : Set M := A.corners ∪ {x | ∃ e t, A.arc e t = x}

/-- An edge starts a piece at parameter zero and at every crossing. -/
def labels : Set (E × I) :=
  (fun e => (e,(0:I))) '' univ ∪ {p | A.arc p.1 p.2 ∈ X}

/-- Actual closed subarc up to and including the next cut (or the final endpoint). -/
def piece (p : E × I) : Set M :=
  A.arc p.1 '' {s | p.2 ≤ s ∧ ∀ u, p.2 < u → A.arc p.1 u ∈ X → s ≤ u}

def splitEdges := A.piece X '' A.labels X

lemma countLabels [Finite E] (fin : X.Finite) (onLines : X ⊆ A.lines)
    (away : Disjoint A.corners X) :
    (A.labels X).Finite ∧ (A.labels X).ncard = Nat.card E + X.ncard := by
  let cuts : Set (E × I) := {p | A.arc p.1 p.2 ∈ X}
  have bij : BijOn (fun p => A.arc p.1 p.2) cuts X := by
    refine ⟨fun _ h => h, ?_, ?_⟩
    · rintro ⟨e,t⟩ he ⟨f,s⟩ _ eq
      have n : A.arc e t ∉ A.corners := fun h => disjoint_left.mp away h he
      have ht : 0 < t := unitInterval.pos_iff_ne_zero.mpr (by rintro rfl; exact n (A.start e))
      have ht' : t < 1 := unitInterval.lt_one_iff_ne_one.mpr (by rintro rfl; exact n (A.finish e))
      obtain rfl := A.unique e t ht ht' f s eq
      exact Prod.ext rfl (A.simple e eq)
    · intro x hx
      rcases onLines hx with h|⟨e,t,rfl⟩
      · exact (disjoint_left.mp away h hx).elim
      exact ⟨(e,t),hx,rfl⟩
  have fc := bij.finite_iff_finite.mpr fin
  have fst : Function.Injective (fun e : E => (e,(0:I))) := fun _ _ h => congrArg Prod.fst h
  have d : Disjoint ((fun e : E => (e,(0:I))) '' univ) cuts := by
    rw [disjoint_left]
    rintro _ ⟨e,_,rfl⟩ he
    exact disjoint_left.mp away (A.start e) he
  exact ⟨(finite_univ.image _).union fc, by
    rw [labels,ncard_union_eq d (finite_univ.image _) fc, ncard_image_of_injective _ fst,
      ncard_univ, bij.ncard_eq]⟩

/-- A nonempty piece contains an interior point away from the cuts, even for
many cuts of the same original edge. -/
lemma witness (fin : X.Finite) (away : Disjoint A.corners X)
    {p : E × I} (hp : p ∈ A.labels X) :
    ∃ t, 0 < t ∧ t < 1 ∧ A.arc p.1 t ∈ A.piece X p ∧ A.arc p.1 t ∉ X := by
  classical
  have lt : p.2 < 1 := by
    rcases hp with ⟨e,_,rfl⟩|h
    · exact zero_lt_one
    apply unitInterval.lt_one_iff_ne_one.mpr
    intro e
    exact disjoint_left.mp away (A.finish p.1) (e ▸ (show A.arc p.1 p.2 ∈ X from h))
  let next := insert (1:I) ((A.arc p.1 ⁻¹' X) ∩ Ioi p.2)
  have f : next.Finite := ((fin.preimage (A.simple p.1).injOn).inter_of_left _).insert _
  have one : (1:I) ∈ f.toFinset := f.mem_toFinset.mpr (Or.inl rfl)
  let m := f.toFinset.min' ⟨1,one⟩
  have ml : p.2 < m := by
    have hm : m ∈ next := f.mem_toFinset.mp (Finset.min'_mem _ _)
    rcases hm with hm|hm
    · exact hm.symm ▸ lt
    exact hm.2
  obtain ⟨t,pt,tm⟩ := exists_between ml
  have min (u : I) (hu : p.2 < u) (hx : A.arc p.1 u ∈ X) : t < u :=
    tm.trans_le (Finset.min'_le _ _ (f.mem_toFinset.mpr (Or.inr ⟨hx,hu⟩)))
  exact ⟨t,unitInterval.nonneg'.trans_lt pt,tm.trans_le unitInterval.le_one',
    ⟨t,⟨pt.le,fun u hu hx => (min u hu hx).le⟩,rfl⟩,fun h => (min t pt h).false⟩

lemma pieces [Finite E] (fin : X.Finite) (onLines : X ⊆ A.lines)
    (away : Disjoint A.corners X) :
    (A.splitEdges X).Finite ∧ (A.splitEdges X).ncard = Nat.card E + X.ncard := by
  obtain ⟨f,c⟩ := A.countLabels X fin onLines away
  suffices hi : InjOn (A.piece X) (A.labels X) from ⟨f.image _,hi.ncard_image.trans c⟩
  rintro ⟨e,s⟩ he ⟨d,r⟩ _ eq
  obtain ⟨t,ht,ht',mem,_⟩ := A.witness X fin away he
  rw [eq] at mem
  obtain ⟨u,_,hu⟩ := mem
  obtain rfl := A.unique e t ht ht' d u hu.symm
  have first (i j : I) (h : A.piece X (e,i) = A.piece X (e,j)) : j ≤ i := by
    have ini : A.arc e i ∈ A.piece X (e,i) := ⟨i,⟨le_rfl,fun _ h' _ => h'.le⟩,rfl⟩
    rw [h] at ini
    obtain ⟨v,hv,ev⟩ := ini
    exact (A.simple e ev) ▸ (show j ≤ v from hv.1)
  exact Prod.ext rfl (le_antisymm (first r s eq.symm) (first s r eq))

lemma disjoint_pieces (fin : X.Finite) (away : Disjoint A.corners X)
    (cross : X = A.lines ∩ B.lines) : Disjoint (A.splitEdges X) (B.splitEdges X) := by
  rw [disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,_,e⟩
  obtain ⟨t,_,_,mem,notMem⟩ := A.witness X fin away hp
  rw [← e] at mem
  obtain ⟨u,_,eq⟩ := mem
  apply notMem
  rw [cross]
  exact ⟨Or.inr ⟨p.1,t,rfl⟩,Or.inr ⟨q.1,u,eq⟩⟩

end Drawing

/-- Apply the common Euler characteristic of top.drawings.smooth-surfaces (b)
to the two original nets and the net obtained by cutting both at X.
All three face counts are natural numbers; the Euler identity is over ℤ. -/
lemma byEuler {M E E' : Type*} [Finite E] [Finite E']
    (A : Drawing M E) (B : Drawing M E') (X : Set M)
    (cross : X = A.lines ∩ B.lines) (fin : X.Finite)
    (a : Disjoint A.corners B.lines) (b : Disjoint B.corners A.lines)
    (F F' total : ℕ) (χ : ℤ)
    (eA : (A.corners.ncard:ℤ) - Nat.card E + F = χ)
    (eB : (B.corners.ncard:ℤ) - Nat.card E' + F' = χ)
    (eAB : ((A.corners ∪ B.corners ∪ X).ncard:ℤ) -
      (A.splitEdges X ∪ B.splitEdges X).ncard + total = χ) :
    (A.corners ∪ B.corners ∪ X).ncard = A.corners.ncard + B.corners.ncard + X.ncard ∧
    (A.splitEdges X ∪ B.splitEdges X).ncard = Nat.card E + Nat.card E' + 2*X.ncard ∧
    (total:ℤ) = F + (F':ℤ) + X.ncard - χ := by
  have xa : X ⊆ A.lines := by rw [cross]; exact inter_subset_left
  have xb : X ⊆ B.lines := by rw [cross]; exact inter_subset_right
  have da := a.mono_right xb
  have db := b.mono_right xa
  have d : Disjoint A.corners B.corners := a.mono_right (fun _ h => Or.inl h)
  have corners : (A.corners ∪ B.corners ∪ X).ncard =
      A.corners.ncard + B.corners.ncard + X.ncard := by
    rw [ncard_union_eq (disjoint_union_left.mpr ⟨da,db⟩) (A.finite.union B.finite) fin,
      ncard_union_eq d A.finite B.finite]
  obtain ⟨fa,ca⟩ := A.pieces X fin xa da
  obtain ⟨fb,cb⟩ := B.pieces X fin xb db
  have edges : (A.splitEdges X ∪ B.splitEdges X).ncard =
      Nat.card E + Nat.card E' + 2*X.ncard := by
    rw [ncard_union_eq (A.disjoint_pieces B X fin da cross) fa fb,ca,cb]
    omega
  rw [corners,edges] at eAB
  exact ⟨corners,edges,by omega⟩

open Arche.Lessons.Cells.Complex (CW)
open Arche.Lessons.Singular

/-- A net presented as its finite two-dimensional cell decomposition.
The 0-cells index its corners and the 1-cells index its edges.
The faces are the 2-cells. -/
structure Net (M : Type) [TopologicalSpace M] (V E : Type) where
  cells : CW.{0,0} M
  fin : ∀ n, Finite (cells.Cell n)
  dim : ∀ n, 3 ≤ n → IsEmpty (cells.Cell n)
  vertices : cells.Cell 0 ≃ V
  edges : cells.Cell 1 ≃ E

noncomputable def euler (M : Type) [TopologicalSpace M] : ℤ :=
  ∑ n ∈ Finset.range 3, (-1:ℤ)^n * Module.finrank ℚ (Chains.HAbs ℚ M n)

noncomputable def Net.faces {M : Type} [TopologicalSpace M] {V E : Type} (N : Net M V E) :=
  Nat.card (N.cells.Cell 2)

lemma Net.euler_eq {M : Type} [TopologicalSpace M] {V E : Type} (N : Net M V E) :
    (Nat.card V : ℤ) - Nat.card E + N.faces = euler M := by
  let inst := N.fin
  have h := (Cellular.certificate.2.2.1 ℚ M N.cells 3 N.dim).2
  change _ = euler M at h
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.card_congr N.vertices,Nat.card_congr N.edges] at h
  unfold Net.faces
  norm_num at h
  linear_combination h

theorem certificate {M E E' : Type} [TopologicalSpace M] [Finite E] [Finite E']
    (A : Drawing M E) (B : Drawing M E') (X : Set M)
    (cross : X = A.lines ∩ B.lines) (fin : X.Finite)
    (a : Disjoint A.corners B.lines) (b : Disjoint B.corners A.lines)
    (P : Net M A.corners E) (Q : Net M B.corners E')
    (R : Net M ↥(A.corners ∪ B.corners ∪ X) ↥(A.splitEdges X ∪ B.splitEdges X)) :
    (A.corners ∪ B.corners ∪ X).ncard = A.corners.ncard + B.corners.ncard + X.ncard ∧
    (A.splitEdges X ∪ B.splitEdges X).ncard = Nat.card E + Nat.card E' + 2*X.ncard ∧
    (R.faces:ℤ) = P.faces + (Q.faces:ℤ) + X.ncard - euler M :=
  byEuler A B X cross fin a b P.faces Q.faces R.faces (euler M)
    P.euler_eq Q.euler_eq R.euler_eq

end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Nets
