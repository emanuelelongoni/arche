import Arche.Lessons.Morse.Paths

/-! The Euler characteristic from the lower neighbours (step 1 of top.morse.heights.proof). -/
noncomputable section
namespace Arche.Lessons.Morse.Heights
open Finset Paths
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex)

variable {V : Type} [Finite V] [DecidableEq V]

/-- The complex `K_v` of all simplices `σ` with `v ∉ σ`, `σ ∪ {v} ∈ K` and `h(w) < h(v)` for all
`w ∈ σ`. -/
def lower (K : Complex V) (h : V → ℝ) (v : V) : Complex V where
  faces := {s | s = ∅ ∨ (v ∉ s ∧ insert v s ∈ K.faces ∧ ∀ w ∈ s, h w < h v)}
  empty := .inl rfl
  down := by
    rintro s t (rfl | ⟨a,b,c⟩) sub
    · exact .inl (subset_empty.mp sub)
    · exact .inr ⟨fun g => a (sub g),K.down b (insert_subset_insert _ sub),fun w g => c w (sub g)⟩

open Classical in
/-- The simplices of `K`. -/
def simplices (K : Complex V) : Finset (Finset V) :=
  let := Fintype.ofFinite V
  univ.filter fun s => s ∈ K.faces ∧ s.Nonempty

omit [DecidableEq V] in
lemma memSimplices {K : Complex V} {s : Finset V} :
    s ∈ simplices K ↔ s ∈ K.faces ∧ s.Nonempty := by simp [simplices]

omit [DecidableEq V] in
/-- The Euler characteristic as a sum over the simplices. -/
lemma chiSum (K : Complex V) : chi K = ∑ s ∈ simplices K, (-1 : ℤ)^(s.card - 1) := by
  classical
  let := Fintype.ofFinite V
  have g : ∀ s ∈ simplices K, s.card - 1 ∈ range (Nat.card V) := fun s hs => by
    have a := (memSimplices.mp hs).2.card_pos
    have b := card_le_univ s
    rw [mem_range,Nat.card_eq_fintype_card]
    omega
  rw [← sum_fiberwise_of_maps_to g,chi]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2],sum_const,nsmul_eq_mul,mul_comm]
  congr 2
  change ({s | s ∈ K.faces ∧ s.card = n + 1} : Set (Finset V)).ncard = _
  rw [← Set.ncard_coe_finset]
  congr 1
  ext s
  simp only [coe_filter,memSimplices,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,b⟩
    have : s.Nonempty := card_pos.mp (by omega)
    exact ⟨⟨a,this⟩,by omega⟩
  · rintro ⟨⟨a,b⟩,c⟩
    have := b.card_pos
    exact ⟨a,by omega⟩

omit [DecidableEq V] in
/-- The Euler characteristic of the empty complex is `0`. -/
lemma chiEmpty {K : Complex V} (h : ∀ s ∈ K.faces, s = ∅) : chi K = 0 := by
  rw [chiSum]
  refine sum_eq_zero fun s hs => ?_
  obtain ⟨a,b⟩ := memSimplices.mp hs
  exact (b.ne_empty (h s a)).elim

variable {K : Complex V} {h : V → ℝ}

omit [DecidableEq V] in
/-- Each simplex has exactly one highest vertex. -/
lemma highest (inj : ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w) {s : Finset V}
    (hs : s ∈ simplices K) : ∃! v, v ∈ s ∧ ∀ w ∈ s, w ≠ v → h w < h v := by
  obtain ⟨a,b⟩ := memSimplices.mp hs
  obtain ⟨v,hv,max⟩ := exists_max_image s h b
  have one {w} (hw : w ∈ s) : {w} ∈ K.faces := K.down a (singleton_subset_iff.mpr hw)
  refine ⟨v,⟨hv,fun w hw ne => (max w hw).lt_of_ne fun e => ne (inj _ _ (one hw) (one hv) e)⟩,?_⟩
  rintro u ⟨hu,g⟩
  by_contra ne
  exact (g v hv (Ne.symm ne)).not_ge (max u hu)

/-- Step 1. The simplices with the highest vertex `v` are `{v}` and the `σ ∪ {v}` with `σ ∈ K_v`. So
they contribute `1 - χ(K_v)`. -/
lemma contribution {v : V} (hv : {v} ∈ K.faces) :
    ∑ s ∈ (simplices K).filter (fun s => v ∈ s ∧ ∀ w ∈ s, w ≠ v → h w < h v), (-1 : ℤ)^(s.card - 1) =
      1 - chi (lower K h v) := by
  classical
  have notIn {s} (hs : s ∈ simplices (lower K h v)) : v ∉ s ∧ insert v s ∈ K.faces ∧
      ∀ w ∈ s, h w < h v := by
    obtain ⟨a,b⟩ := memSimplices.mp hs
    exact a.resolve_left b.ne_empty
  have e : (simplices K).filter (fun s => v ∈ s ∧ ∀ w ∈ s, w ≠ v → h w < h v) =
      insert {v} ((simplices (lower K h v)).image (insert v)) := by
    ext s
    simp only [mem_filter,mem_insert,mem_image]
    constructor
    · rintro ⟨hs,a,b⟩
      by_cases g : (s.erase v).Nonempty
      · refine .inr ⟨s.erase v,memSimplices.mpr ⟨.inr ⟨notMem_erase _ _,?_,fun w hw => ?_⟩,g⟩,
          insert_erase a⟩
        · rw [insert_erase a]; exact (memSimplices.mp hs).1
        · exact b w (mem_of_mem_erase hw) (ne_of_mem_erase hw)
      · left
        rw [← insert_erase a,not_nonempty_iff_eq_empty.mp g]
        rfl
    · rintro (rfl | ⟨t,ht,rfl⟩)
      · refine ⟨memSimplices.mpr ⟨hv,singleton_nonempty _⟩,mem_singleton_self _,fun w hw ne => ?_⟩
        exact (ne (mem_singleton.mp hw)).elim
      · obtain ⟨_,b,c⟩ := notIn ht
        refine ⟨memSimplices.mpr ⟨b,insert_nonempty _ _⟩,mem_insert_self _ _,fun w hw ne => ?_⟩
        exact c w ((mem_insert.mp hw).resolve_left ne)
  have new : ({v} : Finset V) ∉ (simplices (lower K h v)).image (insert v) := by
    intro g
    obtain ⟨t,ht,e⟩ := mem_image.mp g
    obtain ⟨x,hx⟩ := (memSimplices.mp ht).2
    have : x ∈ ({v} : Finset V) := e ▸ mem_insert_of_mem hx
    exact (notIn ht).1 (mem_singleton.mp this ▸ hx)
  have injOn : Set.InjOn (insert v) (simplices (lower K h v) : Set (Finset V)) := by
    intro s hs t ht e
    rw [← erase_insert (notIn hs).1,← erase_insert (notIn ht).1]
    exact congrArg (·.erase v) e
  rw [e,sum_insert new,sum_image injOn,chiSum,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have := (memSimplices.mp ht).2.card_pos
  rw [card_insert_of_notMem (notIn ht).1,Nat.add_sub_cancel]
  obtain ⟨m,hm⟩ : ∃ m, t.card = m + 1 := ⟨t.card - 1,by omega⟩
  rw [hm,Nat.add_sub_cancel,pow_succ]
  ring

/-- Step 1 of top.morse.heights.proof. The first formula: `χ(K) = ∑ (1 - χ(K_v))`, summed over the
vertices of `K`. Here `K` is any finite complex and `h` has different values on its vertices. -/
theorem formula (inj : ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w) :
    chi K = ∑ᶠ v : Vertex K, (1 - chi (lower K h v.val)) := by
  classical
  let := Fintype.ofFinite (Vertex K)
  rw [finsum_eq_sum_of_fintype,chiSum]
  have g (s : Finset V) (hs : s ∈ simplices K) : ∃ v : Vertex K, v.val ∈ s ∧
      ∀ w ∈ s, w ≠ v.val → h w < h v.val := by
    obtain ⟨v,a,_⟩ := highest inj hs
    exact ⟨⟨v,K.down (memSimplices.mp hs).1 (singleton_subset_iff.mpr a.1)⟩,a⟩
  rw [sum_congr rfl fun (v : Vertex K) _ => (contribution (h := h) v.prop).symm]
  rw [sum_comm' (t' := simplices K) (s' := fun s => univ.filter fun v : Vertex K => v.val ∈ s ∧
    ∀ w ∈ s, w ≠ v.val → h w < h v.val) (by intro v s; simp only [mem_filter,mem_univ,true_and]; tauto)]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨v,hv⟩ := g s hs
  have e : (univ.filter fun v : Vertex K => v.val ∈ s ∧ ∀ w ∈ s, w ≠ v.val → h w < h v.val) = {v} := by
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨fun hw => Subtype.ext ((highest inj hs).unique hw hv),?_⟩
    rintro rfl
    exact hv
  rw [e,sum_singleton]

end Arche.Lessons.Morse.Heights
