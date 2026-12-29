import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RadialCells

/-! Subdivision into flags, by coning from each open cell in increasing order of dimension. This gives one map on the whole space and proves the incidence description of every simplex. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Cellulation

open Set Metric Filter Topology
open scoped Classical unitInterval
open Function Arche.Lessons.Singular.Space
open Arche.Lessons.Simplicial.Chains (Complex)
open OrderComplex RadialCells
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000


variable {X V : Type} [TopologicalSpace X] [T2Space X] [Fintype V] [LinearOrder V]

structure Cells (X V : Type) [TopologicalSpace X] [T2Space X] where
  dim : V → ℕ
  cell : V → Set X
  contain : ∀ i j x, x ∈ cell i → x ∈ closure (cell j) → cell i ⊆ closure (cell j)
  less : ∀ i j, i ≠ j → cell i ⊆ closure (cell j) → dim i < dim j
  cover : ∀ x, ∃ i, x ∈ cell i
  unique : ∀ i j x, x ∈ cell i → x ∈ cell j → i = j
  point : ∀ i, dim i = 0 → ∃ x, cell i = {x}
  disc : ∀ i, 0 < dim i → Nonempty (Radial (cell i))

namespace Cells
variable (A : Cells X V)
def R : Ranking V where
  dim := A.dim
  below i j := i ≠ j ∧ A.cell i ⊆ closure (A.cell j)
  lower := fun h => A.less _ _ h.1 h.2
  trans := by
    rintro i j k ⟨ij,h⟩ ⟨jk,g⟩
    exact ⟨fun e => (ne_of_lt ((A.less _ _ ij h).trans (A.less _ _ jk g))) (congrArg A.dim e),
      h.trans (closure_minimal g isClosed_closure)⟩

lemma between {i j : V} {x} (hx : x ∈ A.cell i) (hy : x ∈ border (A.cell j)) :
    A.R.below i j := ⟨fun e => hy.2 (e ▸ hx),A.contain i j x hx hy.1⟩

lemma boundary {i j : V} (h : A.R.below i j) : A.cell i ⊆ border (A.cell j) :=
  fun x hx => ⟨h.2 hx,fun e => h.1 (A.unique _ _ x hx e)⟩

def owner (x : X) := (A.cover x).choose
lemma owns (x : X) : x ∈ A.cell (A.owner x) := (A.cover x).choose_spec
lemma who {i : V} {x} (hx : x ∈ A.cell i) : A.owner x = i :=
  A.unique _ _ x (A.owns x) hx

def Stage (z : X → full V) (n : ℕ) :=
  ∀ i, A.dim i < n → ContinuousOn z (closure (A.cell i)) ∧ BijOn z (A.cell i) (A.R.core i)
variable {A} {z : X → full V} {n : ℕ}

lemma Stage.inj (h : A.Stage z n) {i j} (hi : A.dim i < n) (hj : A.dim j < n)
    {x y} (hx : x ∈ A.cell i) (hy : y ∈ A.cell j) (e : z x = z y) : x = y := by
  have a : i = j := A.R.only_top (((h i hi).2.mapsTo hx : z x ∈ A.R.core i))
    (e.symm ▸ (h j hj).2.mapsTo hy)
  subst j
  exact (h i hi).2.injOn hx hy e

lemma Stage.front (h : A.Stage z n) {j} (hj : A.dim j = n) :
    ContinuousOn z (border (A.cell j)) ∧ BijOn z (border (A.cell j)) (A.R.rim j) := by
  have lt {i} (e : A.R.below i j) : A.dim i < n := (A.R.lower e).trans_eq hj
  refine ⟨?_,?_,?_,?_⟩
  · let U := fun i : {i // A.R.below i j} => closure (A.cell i.val)
    have c := (locallyFinite_of_finite U).continuousOn_iUnion
      (fun _ => isClosed_closure) (fun i => (h i.val (lt i.2)).1)
    exact c.mono fun x hx => mem_iUnion.mpr
      ⟨⟨A.owner x,A.between (A.owns x) hx⟩,subset_closure (A.owns x)⟩
  · intro x hx
    have e := A.between (A.owns x) hx
    exact ⟨_,e,(h _ (lt e)).2.mapsTo (A.owns x)⟩
  · intro x hx y hy eq
    exact h.inj (lt (A.between (A.owns x) hx)) (lt (A.between (A.owns y) hy))
      (A.owns x) (A.owns y) eq
  · rintro w ⟨i,e,hw⟩
    obtain ⟨x,hx,eq⟩ := (h i (lt e)).2.surjOn hw
    exact ⟨x,A.boundary e hx,eq⟩

lemma Stage.extend (h : A.Stage z n) (i : V) :
    ∃ f : X → full V, EqOn f z (border (A.cell i)) ∧ (A.dim i < n → f = z) ∧
      (A.dim i ≤ n → ContinuousOn f (closure (A.cell i)) ∧ BijOn f (A.cell i) (A.R.core i)) := by
  rcases lt_trichotomy (A.dim i) n with m|m|m
  · exact ⟨z,fun _ _ => rfl,fun _ => rfl,fun _ => h i m⟩
  · rcases Nat.eq_zero_or_pos (A.dim i) with zero|pos
    · obtain ⟨x,e⟩ := A.point i zero
      refine ⟨fun _ => vertex i,?_,fun a => (a.ne m).elim,fun _ => ?_⟩
      · simp [border,e]
      · rw [e]
        refine ⟨continuousOn_const,fun _ _ => A.R.point i,?_,?_⟩
        · exact injOn_singleton _ _
        · exact fun y hy => ⟨x,rfl,(A.R.bottom zero hy).symm⟩
    obtain ⟨G⟩ := A.disc i pos
    obtain ⟨f,c,a,b⟩ := G.add A.R i z (h.front m).1 (h.front m).2
    exact ⟨f,a,fun e => (e.ne m).elim,fun _ => ⟨c,b⟩⟩
  · exact ⟨z,fun _ _ => rfl,fun _ => rfl,fun a => (m.not_ge a).elim⟩

lemma Stage.next (h : A.Stage z n) : ∃ f, A.Stage f (n+1) := by
  choose g eg same step using h.extend
  let f := fun x => g (A.owner x) x
  refine ⟨f,fun i hi => ?_⟩
  have eq : EqOn f (g i) (closure (A.cell i)) := by
    intro x hx
    by_cases m : x ∈ A.cell i
    · simp [f,A.who m]
    have b : x ∈ border (A.cell i) := ⟨hx,m⟩
    have a : A.dim (A.owner x) < A.dim i := A.R.lower (A.between (A.owns x) b)
    unfold f
    rw [same _ (lt_of_lt_of_le a (Nat.le_of_lt_succ hi))]
    exact (eg i b).symm
  obtain ⟨c,b⟩ := step i (Nat.le_of_lt_succ hi)
  exact ⟨c.congr eq,b.congr (eq.mono subset_closure).symm⟩

theorem build (A : Cells X V) (n : ℕ) : ∃ f, A.Stage f n := by
  induction n with
  | zero => exact ⟨fun x => vertex (A.owner x),fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih => obtain ⟨_,h⟩ := ih; exact h.next

variable (A)
theorem realize [CompactSpace X] :
    ∃ e : X ≃ₜ sp A.R.complex, ∀ i x, x ∈ A.cell i ↔ (e x).val ∈ A.R.core i := by
  let n := Finset.univ.sup A.dim + 1
  obtain ⟨f,h⟩ := A.build n
  have lt (i) : A.dim i < n := Nat.lt_succ_of_le (Finset.le_sup (f := A.dim) (Finset.mem_univ _))
  have mem (x) : f x ∈ sp A.R.complex := ((h _ (lt _)).2.mapsTo (A.owns x)).1
  let g := fun x => (⟨f x,mem x⟩ : sp A.R.complex)
  have c : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    apply (locallyFinite_of_finite (fun i => closure (A.cell i))).continuous _ (fun _ =>
      isClosed_closure) (fun i => (h i (lt i)).1)
    exact eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨_,subset_closure (A.owns x)⟩)
  have b : Bijective g := by
    refine ⟨fun x y e => h.inj (lt _) (lt _) (A.owns x) (A.owns y) (congrArg Subtype.val e),?_⟩
    intro y
    obtain ⟨i,hy⟩ := A.R.exists_top y.2
    obtain ⟨x,_,e⟩ := (h i (lt i)).2.surjOn hy
    exact ⟨x,Subtype.ext e⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g b) c,fun i x =>
    ⟨fun hx => (h i (lt i)).2.mapsTo hx,fun hx => ?_⟩⟩
  have e := A.R.only_top (i := A.owner x) ((h _ (lt _)).2.mapsTo (A.owns x)) (j := i) hx
  rw [← e]
  exact A.owns x


/-- The order complex really subdivides an edge into two 1-simplices. -/
def segment (v e : V) : Set (sp A.R.complex) := {x | supp x.val ⊆ {v,e}}

lemma side {v e : V} (h : A.R.below v e) : ({v,e} : Finset V) ∈ A.R.complex.faces := by
  intro i hi j hj n
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  grind

lemma halves (f : X ≃ₜ sp A.R.complex) (hf : ∀ i x, x ∈ A.cell i ↔ (f x).val ∈ A.R.core i)
    {e i j : V} (hi : A.dim i = 0) (hj : A.dim j = 0)
    (ends : ∀ v, A.R.below v e ↔ v = i ∨ v = j) :
    A.R.below i e ∧ A.R.below j e ∧
    closure (A.cell e) = f.symm '' A.segment i e ∪ f.symm '' A.segment j e := by
  have bi := (ends i).mpr (.inl rfl)
  have bj := (ends j).mpr (.inr rfl)
  refine ⟨bi,bj,?_⟩
  ext x
  have mem (U : Set (sp A.R.complex)) : x ∈ f.symm '' U ↔ f x ∈ U := by
    constructor
    · rintro ⟨y,hy,rfl⟩; rwa [f.apply_symm_apply]
    · exact fun h => ⟨_,h,f.symm_apply_apply _⟩
  rw [← image_union,mem]
  obtain ⟨k,hx⟩ := A.cover x
  have h := (hf k x).mp hx
  constructor
  · intro he
    by_cases b : k = e
    · subst k
      have sub (v) (hv : v ∈ supp (f x).val) (ne : v ≠ e) : v = i ∨ v = j :=
        (ends v).mp (h.2.2 _ hv ne)
      by_cases m : i ∈ supp (f x).val
      · left
        intro v hv
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_cases a : v = e
        · exact .inr a
        rcases sub v hv a with a'|a'
        · exact .inl a'
        subst v
        by_cases n : j = i
        · exact .inl n
        rcases h.1 j hv i m n with l|l
        · have : A.dim j < A.dim i := A.R.lower l
          omega
        · have : A.dim i < A.dim j := A.R.lower l
          omega
      · right
        intro v hv
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_cases a : v = e
        · exact .inr a
        exact .inl ((sub v hv a).resolve_left (fun eq => m (eq ▸ hv)))
    rcases (ends k).mp ⟨b,A.contain _ _ x hx he⟩ with rfl|rfl
    · left
      intro v hv
      have a : v = k := by
        by_contra n
        have : A.dim v < A.dim k := A.R.lower (h.2.2 v hv n)
        omega
      simp [a]
    · right
      intro v hv
      have a : v = k := by
        by_contra n
        have : A.dim v < A.dim k := A.R.lower (h.2.2 v hv n)
        omega
      simp [a]
  · intro m
    have d : k ∈ ({i,e} : Finset V) ∨ k ∈ ({j,e} : Finset V) :=
      m.imp (fun u => u h.2.1) (fun u => u h.2.1)
    simp only [Finset.mem_insert,Finset.mem_singleton] at d
    rcases d with (rfl|rfl)|(rfl|rfl)
    · exact bi.2 hx
    · exact subset_closure hx
    · exact bj.2 hx
    · exact subset_closure hx
end Cells

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Cellulation
