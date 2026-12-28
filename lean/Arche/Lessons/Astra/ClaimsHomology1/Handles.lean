import Arche.Lessons.Astra.ClaimsHomology1.Ball

namespace Arche.Lessons.Astra.ClaimsHomology1.Handles

open Ball Set Relation

abbrev Bridge := {p : Sign × Fin 3 // p.1 p.2 = false}

def src (e : Bridge) : Sign := e.val.1
def axis (e : Bridge) : Fin 3 := e.val.2
def dst (e : Bridge) : Sign := Function.update (src e) (axis e) true

def tree : Finset Bridge := Finset.univ.filter fun e => ∀ j < axis e, src e j = false
def Next (s t : Sign) := ∃ e ∈ tree, src e = s ∧ dst e = t

set_option maxRecDepth 5000
set_option maxHeartbeats 800000
theorem counts : Fintype.card Sign = 8 ∧ Fintype.card Bridge = 12 ∧
    tree.card = 7 ∧ (Finset.univ \ tree).card = 5 := by
  decide +kernel

/-- Turn on the three bits from high to low. -/
theorem connected (s : Sign) : ReflTransGen Next (fun _ => false) s := by
  let a : Sign := ![false,false,s 2]
  let b : Sign := ![false,s 1,s 2]
  have step (u : Sign) (i : Fin 3) (hu : ∀ j ≤ i, u j = false)
      (v : Sign) (hv : ∀ j, j ≠ i → u j = v j) : ReflTransGen Next u v := by
    cases h : v i
    · have he : u = v := by
        ext j
        by_cases ij : j = i
        · rw [ij,h,hu i le_rfl]
        · exact hv j ij
      rw [he]
    · apply ReflTransGen.single
      refine ⟨⟨(u,i),hu i le_rfl⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun j hj => hu j (le_of_lt hj)⟩,rfl,?_⟩
      change Function.update u i true = v
      ext j
      by_cases ij : j = i
      · simp [ij,h]
      · simp [ij,hv j ij]
  exact (step _ 2 (fun _ _ => rfl) a (by intro j hj; fin_cases j <;> first | rfl | exact absurd hj (by decide))).trans <|
    (step a 1 (by intro j hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)) b (by intro j hj; fin_cases j <;> first | rfl | exact absurd hj (by decide))).trans <|
      step b 0 (by intro j hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)) s (by intro j hj; fin_cases j <;> first | rfl | exact absurd hj (by decide))

def disc (a : ℝ) (e : Bridge) : Set X := block a (src e) ∩ {x | x (axis e) = 0}

lemma zero {a : ℝ} {x : X} {s t : Sign} {i : Fin 3} (hs : x ∈ block a s)
    (ht : x ∈ block a t) (hne : s i ≠ t i) : x i = 0 := by
  have h := (mem_block.mp hs).2 i
  have k := (mem_block.mp ht).2 i
  unfold Ball.flip at h k
  cases h₁ : s i <;> cases h₂ : t i <;> simp [h₁,h₂] at hne h k <;> linarith

lemma outer {a : ℝ} (ha : 0 < a) {x : X} {s : Sign} (hs : x ∈ block a s)
    {i : Fin 3} (hi : x i = 0) (j : Fin 3) (hj : j ≠ i) : a ≤ Ball.flip s x j := by
  have h : ¬a ≤ Ball.flip s x i := by simp [Ball.flip,hi,ha]
  have k := hs.2
  unfold enough at k
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (simp at h ⊢; rcases k with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> first | assumption | linarith)

lemma unique {a : ℝ} (ha : 0 < a) {x : X} {s : Sign} (hs : x ∈ block a s)
    {i j : Fin 3} (hi : x i = 0) (hj : x j = 0) : i = j := by
  by_contra h
  have hk := outer ha hs hi j (Ne.symm h)
  simp [Ball.flip,hj] at hk; linarith

theorem rectangle {a : ℝ} (ha : 0 < a) (e : Bridge) (x : X) :
    x ∈ disc a e ↔ x (axis e) = 0 ∧
      ∀ j, j ≠ axis e → Ball.flip (src e) x j ∈ Icc a 1 := by
  constructor
  · rintro ⟨hb,hx⟩
    exact ⟨hx,fun j hj => ⟨outer ha hb hx j hj,(hb.1 j).2⟩⟩
  · rintro ⟨hx,h⟩
    refine ⟨⟨fun i => ?_,?_⟩,hx⟩
    · by_cases hi : i = axis e
      · simp [hi,Ball.flip,hx]
      exact ⟨ha.le.trans (h i hi).1,(h i hi).2⟩
    · unfold enough
      generalize axis e = i at h
      fin_cases i
      · exact Or.inr (Or.inr ⟨(h 1 (by decide)).1,(h 2 (by decide)).1⟩)
      · exact Or.inr (Or.inl ⟨(h 0 (by decide)).1,(h 2 (by decide)).1⟩)
      · exact Or.inl ⟨(h 0 (by decide)).1,(h 1 (by decide)).1⟩

theorem attach (a : ℝ) (e : Bridge) : block a (src e) ∩ block a (dst e) = disc a e := by
  ext x
  constructor
  · rintro ⟨hs,ht⟩
    refine ⟨hs,zero hs ht (i := axis e) ?_⟩
    have h : src e (axis e) = false := e.property
    simp [dst,h]
  · rintro ⟨hs,hx⟩
    change x (axis e) = 0 at hx
    refine ⟨hs,mem_block.mpr ⟨(mem_block.mp hs).1,fun i => ?_⟩⟩
    by_cases h : i = axis e
    · simp [Ball.flip,h,hx]
    · simpa only [Ball.flip,dst,Function.update_of_ne h] using (mem_block.mp hs).2 i

theorem separate {a : ℝ} (ha : 0 < a) {e f : Bridge} (hef : e ≠ f) :
    Disjoint (disc a e) (disc a f) := by
  rw [Set.disjoint_left]
  rintro x ⟨hs,hx⟩ ⟨ht,hy⟩
  have he := unique ha hs (i := axis e) (j := axis f) hx hy
  apply hef
  apply Subtype.ext
  apply Prod.ext _ he
  change src e = src f
  funext i
  by_cases hi : i = axis e
  · have hh : src f (axis f) = false := f.property
    rw [hi,show src e (axis e) = false from e.property,he,hh]
  · by_contra hn
    exact hi (unique ha hs (zero hs ht hn) hx)

theorem exhaustive {a : ℝ} (ha : 0 < a) {s t : Sign} (hst : s ≠ t)
    {x : X} (hs : x ∈ block a s) (ht : x ∈ block a t) :
    ∃ e, x ∈ disc a e ∧ ((src e = s ∧ dst e = t) ∨ (src e = t ∧ dst e = s)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hst
  have hx := zero hs ht hi
  have h (u v : Sign) (hu : x ∈ block a u) (hv : x ∈ block a v)
      (u0 : u i = false) (v1 : v i = true) :
      ∃ e, x ∈ disc a e ∧ src e = u ∧ dst e = v := by
    refine ⟨⟨(u,i),u0⟩,⟨hu,hx⟩,rfl,?_⟩
    change Function.update u i true = v
    funext j
    by_cases hj : j = i
    · simp [hj,v1]
    rw [Function.update_of_ne hj]
    by_contra hn
    exact hj (unique ha hs (zero hu hv hn) hx)
  cases eq : s i
  · obtain ⟨e,he,h₁,h₂⟩ := h s t hs ht eq (by cases hh : t i <;> simp_all)
    exact ⟨e,he,Or.inl ⟨h₁,h₂⟩⟩
  · obtain ⟨e,he,h₁,h₂⟩ := h t s ht hs (by cases hh : t i <;> simp_all) eq
    exact ⟨e,he,Or.inr ⟨h₁,h₂⟩⟩

end Arche.Lessons.Astra.ClaimsHomology1.Handles
