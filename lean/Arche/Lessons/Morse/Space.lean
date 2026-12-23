import Arche.Lessons.Simplicial.Collapse
import Mathlib.Topology.Homotopy.Contractible

/-! The space of a finite simplicial complex, and collapses as deformations of this space (used for
top.morse.false-collapsible.witness). -/
noncomputable section
namespace Arche.Lessons.Morse.Space
open Finset
open Arche.Lessons.Simplicial.Chains (Complex IsMap simplex)
open Arche.Lessons.Simplicial.Collapse

variable {V W : Type} [Fintype V] [Fintype W]

/-- The space `|K|`: all functions `x ≥ 0` on the vertices with the sum `1` (so the values lie in
`[0,1]`) for which `{v : x(v) > 0}` is a simplex. It has the topology of a subset of `ℝ^V`. -/
def space (K : Complex V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, v ∈ s ↔ 0 < x v}

variable {K : Complex V} {L : Complex W}

/-- It is enough that `x` vanishes outside of a simplex. -/
lemma memSpace {x : V → ℝ} : x ∈ space K ↔
    (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, v ∉ s → x v = 0 := by
  classical
  refine and_congr_right fun pos => and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,fun v hv => ((pos v).eq_or_lt.resolve_right fun g => hv ((h v).mpr g)).symm⟩
  · rintro ⟨s,hs,h⟩
    refine ⟨univ.filter fun v => 0 < x v,K.down hs fun v hv => ?_,fun v => by simp⟩
    by_contra g
    exact (mem_filter.mp hv).2.ne' (h v g)

/-- The space of a finite complex is compact. -/
instance compact (K : Complex V) : CompactSpace (space K) := by
  refine isCompact_iff_compactSpace.mp ?_
  have e : space K = ⋃ s ∈ K.faces, {x : V → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∀ v, v ∉ s → x v = 0} := by
    ext x
    simp only [memSpace,Set.mem_iUnion,Set.mem_ofPred_eq,exists_prop]
    exact ⟨fun ⟨a,b,s,c,d⟩ => ⟨s,c,a,b,d⟩,fun ⟨s,c,a,b,d⟩ => ⟨a,b,s,c,d⟩⟩
  rw [e]
  refine (Set.toFinite _).isCompact_biUnion fun s _ => ?_
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)) ?_ fun x hx =>
    ⟨fun v => hx.1 v,fun v => ?_⟩
  · have e : {x : V → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∀ v, v ∉ s → x v = 0} =
        (⋂ v, {x | 0 ≤ x v}) ∩ ({x | ∑ v, x v = 1} ∩ ⋂ v, ⋂ (_ : v ∉ s), {x | x v = 0}) := by
      ext x; simp
    rw [e]
    refine (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun v =>
        isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const))
  · change x v ≤ 1
    rw [← hx.2.1]
    exact single_le_sum (fun v _ => hx.1 v) (mem_univ v)

section maps
variable [DecidableEq W] {f : V → W}

/-- A map of the vertices moves the weights. -/
def push (f : V → W) (x : V → ℝ) (w : W) : ℝ := ∑ v, if f v = w then x v else 0

lemma pushMem (hf : IsMap K L f) {x : V → ℝ} (hx : x ∈ space K) : push f x ∈ space L := by
  obtain ⟨a,b,s,hs,c⟩ := memSpace.mp hx
  refine memSpace.mpr ⟨fun w => sum_nonneg fun v _ => ?_,?_,s.image f,hf s hs,fun w hw => ?_⟩
  · split
    · exact a v
    · rfl
  · unfold push
    rw [sum_comm,← b]
    exact sum_congr rfl fun v _ => by rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  · refine sum_eq_zero fun v _ => ?_
    split
    · next e => exact c v fun h => hw (e ▸ mem_image_of_mem f h)
    · rfl

/-- The map of the spaces that belongs to a simplicial map. -/
def along (hf : IsMap K L f) : C(space K,space L) where
  toFun x := ⟨push f x.val,pushMem hf x.prop⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
    refine continuous_finsetSum _ fun v _ => ?_
    split
    · exact (continuous_apply v).comp continuous_subtypeVal
    · exact continuous_const
end maps

section collapse
variable [LinearOrder V] {s : Finset V} {a : V} (h : Free K s a)

/-- The smallest weight on `s`. -/
def small (x : V → ℝ) : ℝ := s.inf' h.ne x

/-- Move the weight `t · small x` from each vertex of `s` to `a`. -/
def move (t : ℝ) (x : V → ℝ) (v : V) : ℝ :=
  x v - (if v ∈ s then t * small h x else 0) + if v = a then t * small h x * s.card else 0

lemma smallContinuous : Continuous (small h) :=
  Continuous.finset_inf'_apply h.ne fun v _ => continuous_apply v

lemma smallNonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ small h x :=
  (le_inf'_iff _ _).mpr fun v _ => hx v

lemma smallLe {x : V → ℝ} {v : V} (hv : v ∈ s) : small h x ≤ x v := inf'_le _ hv

lemma moveZero {t : ℝ} {x : V → ℝ} (e : t * small h x = 0) : move h t x = x := by
  funext v
  simp [move,e]

/-- During the move the point stays in `|K|`, and at the end it lies in the smaller complex. -/
lemma moveMem {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {x : V → ℝ} (hx : x ∈ space K) :
    move h t x ∈ space K ∧ (t = 1 → move h t x ∈ space (remove h)) := by
  have pos := hx.1
  have m0 := smallNonneg h pos
  have nonneg (v : V) : 0 ≤ move h t x v := by
    have b : 0 ≤ if v = a then t * small h x * s.card else 0 := by split <;> positivity
    have c : (if v ∈ s then t * small h x else 0) ≤ x v := by
      split
      · next hv => nlinarith [smallLe h (x := x) hv]
      · exact pos v
    unfold move
    linarith
  have total : ∑ v, move h t x v = 1 := by
    unfold move
    rw [sum_add_distrib,sum_sub_distrib,hx.2.1,sum_ite_mem,univ_inter,sum_const,sum_ite_eq',
      ite_eq_left (mem_univ _),nsmul_eq_mul]
    ring
  obtain ⟨σ,hσ,c⟩ := hx.2.2
  rcases m0.eq_or_lt with m | m
  · have e : move h t x = x := moveZero h (by rw [← m,mul_zero])
    rw [e]
    refine ⟨hx,fun _ => ⟨hx.1,hx.2.1,σ,⟨hσ,fun sub => ?_⟩,c⟩⟩
    exact m.not_lt ((lt_inf'_iff _ ).mpr fun v hv => (c v).mp (sub hv))
  · have sub : s ⊆ σ := fun v hv => (c v).mpr (m.trans_le (smallLe h hv))
    have big : σ ⊆ insert a s := by
      rcases h.only σ hσ sub with e | e
      · rw [e]; exact subset_insert _ _
      · rw [e]
    have out (v : V) (hv : v ∉ insert a s) : move h t x v = 0 := by
      have x0 : x v = 0 := ((pos v).eq_or_lt.resolve_right fun g => hv (big ((c v).mpr g))).symm
      rw [mem_insert,not_or] at hv
      simp [move,x0,hv.1,hv.2]
    refine ⟨memSpace.mpr ⟨nonneg,total,_,h.large,out⟩,fun e => ?_⟩
    obtain ⟨v,hv,g⟩ := exists_mem_eq_inf' h.ne x
    have va : v ≠ a := by rintro rfl; exact h.out hv
    refine memSpace.mpr ⟨nonneg,total,(insert a s).erase v,
      ⟨K.down h.large (erase_subset _ _),fun q => notMem_erase v _ (q hv)⟩,fun w hw => ?_⟩
    by_cases wv : w = v
    · subst wv
      have : small h x = x w := g
      simp [move,hv,va,e,this]
    · exact out w fun q => hw (mem_erase.mpr ⟨wv,q⟩)

/-- One collapse does not change the space up to homotopy. -/
theorem collapseEquiv : Nonempty (ContinuousMap.HomotopyEquiv (space K) (space (remove h))) := by
  have cont : Continuous fun p : ℝ × (V → ℝ) => move h p.1 p.2 := by
    refine continuous_pi fun v => ?_
    have := smallContinuous h
    unfold move
    by_cases p : v ∈ s <;> by_cases q : v = a <;> simp only [p,ite_true,ite_false] <;>
      simp only [q,ite_true,ite_false] <;> fun_prop
  have back : ∀ x ∈ space (remove h), x ∈ space K := fun x hx =>
    ⟨hx.1,hx.2.1,hx.2.2.imp fun _ g => ⟨g.1.1,g.2⟩⟩
  have fix : ∀ x ∈ space (remove h), ∀ t, move h t x = x := by
    intro x hx t
    obtain ⟨σ,hσ,c⟩ := hx.2.2
    obtain ⟨v,hv,g⟩ := not_subset.mp hσ.2
    have : x v ≤ 0 := not_lt.mp fun q => g ((c v).mpr q)
    refine moveZero h ?_
    rw [le_antisymm ((smallLe h hv).trans this) (smallNonneg h hx.1),mul_zero]
  let r : C(space K,space (remove h)) :=
    ⟨fun x => ⟨move h 1 x.val,(moveMem h zero_le_one le_rfl x.prop).2 rfl⟩,
      (cont.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk _⟩
  let i : C(space (remove h),space K) :=
    ⟨fun x => ⟨x.val,back x.val x.prop⟩,continuous_subtypeVal.subtype_mk _⟩
  refine ⟨⟨r,i,⟨ContinuousMap.Homotopy.symm ?_⟩,?_⟩⟩
  · exact {
      toFun := fun p => ⟨move h p.1 p.2.val,(moveMem h p.1.prop.1 p.1.prop.2 p.2.prop).1⟩
      continuous_toFun := (cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (moveZero h (by simp))
      map_one_left := fun x => rfl }
  · have : r.comp i = ContinuousMap.id _ := by
      ext x
      exact congrFun (fix x.val x.prop 1) _
    rw [this]

/-- What is true: the space of a complex that collapses to a vertex is contractible. -/
theorem contractible (hK : Collapsible K) : ContractibleSpace (space K) := by
  obtain ⟨v,hv⟩ := hK
  induction hv using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have mem : (Pi.single v 1 : V → ℝ) ∈ space (simplex {v}) :=
      memSpace.mpr ⟨fun w => by by_cases e : w = v <;> simp [e],by simp,{v},
        Subset.refl _,fun w hw => by simp [mem_singleton.not.mp hw]⟩
    have one : ∀ x ∈ space (simplex {v}), x = Pi.single v 1 := by
      intro x hx
      obtain ⟨_,b,s,hs,c⟩ := memSpace.mp hx
      have z (w : V) (hw : w ≠ v) : x w = 0 := c w fun g => hw (mem_singleton.mp (hs g))
      rw [sum_eq_single v (fun w _ hw => z w hw) (by simp)] at b
      funext w
      by_cases e : w = v
      · rw [e,b]; simp
      · rw [z w e]; simp [e]
    have : Unique (space (simplex {v})) := ⟨⟨⟨_,mem⟩⟩,fun x => Subtype.ext (one x.val x.prop)⟩
    infer_instance
  | head step _ ih =>
    obtain ⟨s,a,h,rfl⟩ := step
    obtain ⟨e⟩ := collapseEquiv h
    exact e.contractibleSpace
end collapse

end Arche.Lessons.Morse.Space
