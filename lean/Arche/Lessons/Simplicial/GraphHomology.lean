import Arche.Lessons.Simplicial.Components

/-! The homology over `ℤ` of a complex of dimension 1 with six vertices and six edges, whose cycles are
the combinations of two given ones (used for top.simplicial.false-homology.witness). -/
noncomputable section
namespace Arche.Lessons.Simplicial.GraphHomology
open Chains Components

/-- The complex `K` has no simplices of dimension `≥ 2`, its edges are `{a j, b j}`, and the columns `x`
with `∂x = 0` are the combinations of two triangles, whose edges are numbered `0,1,2` and `3,4,5`. -/
structure Graph (K : Complex (Fin 6)) (a b : Fin 6 → Fin 6) : Prop where
  small : ∀ s ∈ K.faces, s.card ≤ 2
  ne : ∀ j, a j ≠ b j
  inj : ∀ i j, ({a i,b i} : Finset (Fin 6)) = {a j,b j} → i = j
  edges : ∀ s : Finset (Fin 6), s ∈ K.faces ∧ s.card = 2 ↔ ∃ j, s = {a j,b j}
  cycles : ∀ x : Fin 6 → ℤ, (∀ v, ∑ j, x j * ((if b j = v then 1 else 0) - if a j = v then 1 else 0) = 0) ↔
    x 1 = x 0 ∧ x 2 = -x 0 ∧ x 4 = x 3 ∧ x 5 = -x 3

variable {K : Complex (Fin 6)} {a b : Fin 6 → Fin 6} (g : Graph K a b)

include g in
/-- There are no chains in the degrees `≥ 2` (index `≥ 3`). -/
lemma noChains {k : ℕ} (hk : 3 ≤ k) : C ℤ K k = ⊥ := by
  rw [← span_faces,Submodule.span_eq_bot]
  rintro _ ⟨s,rfl⟩
  have := g.small _ s.prop.1
  have := s.prop.2
  omega

include g in
lemma high {n : ℕ} (hn : 2 ≤ n) : Subsingleton (H ℤ K false (n+1)) := by
  have : Subsingleton (Z ℤ K false (n+1)) := by
    rw [Submodule.subsingleton_iff_eq_bot,Z,noChains g (by omega),bot_inf_eq]
  exact (Submodule.mkQ_surjective _).subsingleton

/-- The chain with the coefficient `x j` at the edge from `a j` to `b j`. -/
def chain (a b : Fin 6 → Fin 6) : (Fin 6 → ℤ) →ₗ[ℤ] E ℤ (Fin 6) :=
  Fintype.linearCombination ℤ fun j => word ℤ [a j,b j]

/-- Up to signs the edges are elements of the basis. -/
lemma signs (g : Graph K a b) (j : Fin 6) : ∃ e : ℤ, e * e = 1 ∧
    word ℤ [a j,b j] = e • basis ℤ {a j,b j} := by
  have nd : [a j,b j].Nodup := by simpa using g.ne j
  rcases oriented ℤ nd with h | h
  · exact ⟨1,by norm_num,by simpa using h⟩
  · exact ⟨-1,by norm_num,by simpa using h⟩

include g in
lemma chainInj : Function.Injective (chain a b) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  choose e he h using signs g
  have li := (basis ℤ (V := Fin 6)).linearIndependent.comp
    (fun j => ({a j,b j} : Finset (Fin 6))) g.inj
  have z := Fintype.linearIndependent_iff.mp li (fun j => x j * e j) (by
    rw [← hx,chain,Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h,smul_smul]
    rfl)
  funext j
  have := z j
  have : x j * (e j * e j) = 0 := by rw [← mul_assoc,this,zero_mul]
  rwa [he,mul_one] at this

include g in
lemma chainRange : LinearMap.range (chain a b) = C ℤ K 2 := by
  rw [chain,Fintype.range_linearCombination]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact gen ℤ (l := [a j,b j]) (by simpa using ((g.edges _).mpr ⟨j,rfl⟩).1)
  · rw [← span_faces,Submodule.span_le]
    rintro _ ⟨s,rfl⟩
    obtain ⟨j,hj⟩ := (g.edges s.val).mp s.prop
    obtain ⟨e,he,h⟩ := signs g j
    have : basis ℤ s.val = e • word ℤ [a j,b j] := by rw [h,smul_smul,he,one_smul,hj]
    dsimp only
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

/-- The vertices are independent. -/
lemma vertices (y : Fin 6 → ℤ) : ∑ v, y v • vtx ℤ v = 0 ↔ ∀ v, y v = 0 := by
  constructor
  · intro h
    have li : LinearIndependent ℤ fun v : Vertex (simplex (Finset.univ : Finset (Fin 6))) =>
      vtx ℤ v.val := coordInj ℤ _
    exact Fintype.linearIndependent_iff.mp (li.comp (fun v => ⟨v,Finset.subset_univ _⟩)
      fun v w h => congrArg Subtype.val h) y h
  · intro h
    exact Finset.sum_eq_zero fun v _ => by rw [h,zero_smul]

/-- The boundary in coordinates: the edge from `a` to `b` goes to `b - a`. -/
lemma boundary (x : Fin 6 → ℤ) : diff ℤ false 2 (chain a b x) =
    ∑ v, (∑ j, x j * ((if b j = v then 1 else 0) - if a j = v then 1 else 0)) • vtx ℤ v := by
  rw [chain,Fintype.linearCombination_apply,map_sum]
  simp only [map_smul,edgeDiff,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_smul,sub_smul,ite_smul,one_smul,zero_smul]
  rw [← Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq]
  simp

include g in
/-- The cycles are the combinations of the two triangles, and there are no boundaries in degree 1 (index
2). So `H₁ ≅ ℤ²`. -/
theorem first : Nonempty (H ℤ K false 2 ≃ₗ[ℤ] (Fin 2 → ℤ)) := by
  let two : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 6 → ℤ) := {
    toFun := fun y => ![y 0,y 0,-y 0,y 1,y 1,-y 1]
    map_add' := fun y z => by funext j; fin_cases j <;> simp <;> ring
    map_smul' := fun r y => by funext j; fin_cases j <;> simp }
  have mem (x : Fin 6 → ℤ) : chain a b x ∈ Z ℤ K false 2 ↔
      x 1 = x 0 ∧ x 2 = -x 0 ∧ x 4 = x 3 ∧ x 5 = -x 3 := by
    rw [Z,Submodule.mem_inf,LinearMap.mem_ker,boundary,vertices,g.cycles]
    exact and_iff_right (chainRange g ▸ ⟨x,rfl⟩)
  let q : (Fin 2 → ℤ) →ₗ[ℤ] H ℤ K false 2 := (Submodule.mkQ _).comp
    (((chain a b).comp two).codRestrict (Z ℤ K false 2) fun y => (mem _).mpr (by simp [two]))
  have none : B ℤ K false 2 = ⊥ := by rw [B,noChains g le_rfl,Submodule.map_bot]
  refine ⟨(LinearEquiv.ofBijective q ⟨?_,?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have : chain a b (two y) ∈ B ℤ K false 2 :=
      (Submodule.Quotient.mk_eq_zero ((B ℤ K false 2).comap (Z ℤ K false 2).subtype)).mp hy
    rw [none,Submodule.mem_bot] at this
    have := chainInj g (this.trans (map_zero _).symm)
    funext i
    fin_cases i
    · exact congrFun this 0
    · exact congrFun this 3
  · intro y
    obtain ⟨⟨z,hz⟩,rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x,rfl⟩ : z ∈ LinearMap.range (chain a b) := chainRange g ▸ hz.1
    obtain ⟨h1,h2,h4,h5⟩ := (mem x).mp hz
    refine ⟨![x 0,x 3],congrArg (Submodule.mkQ _) (Subtype.ext (congrArg (chain a b) ?_))⟩
    funext j
    fin_cases j <;> simp [two,h1,h2,h4,h5]

/-- If the vertices fall into two parts, and each vertex is a chosen one of its part or joined to it by an
edge, then `H₀ ≅ ℤ²`. -/
theorem zeroth (p : Fin 6 → Fin 2) (r : Fin 2 → Fin 6) (all : ∀ v : Fin 6, {v} ∈ K.faces)
    (pr : ∀ i, p (r i) = i) (same : ∀ v w, v ≠ w → {v,w} ∈ K.faces → p v = p w)
    (near : ∀ v, v = r (p v) ∨ v ≠ r (p v) ∧ {v,r (p v)} ∈ K.faces) :
    Nat.card (Parts (edge K)) = 2 ∧ Nonempty (H ℤ K false 1 ≃ₗ[ℤ] (Fin 2 → ℤ)) := by
  let e : Parts (edge K) ≃ Fin 2 := {
    toFun := Quotient.lift (fun v => p v.val) fun v w h => by
      induction (h : Relation.EqvGen (edge K) v w) with
      | rel v w h => exact same _ _ (fun k => h.1 (Subtype.ext k)) h.2
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    invFun := fun i => part (edge K) ⟨r i,all _⟩
    left_inv := by
      rintro ⟨v⟩
      refine Quotient.sound (s := Relation.EqvGen.setoid (edge K)) ?_
      rcases near v.val with h | h
      · have : v = ⟨r (p v.val),all _⟩ := Subtype.ext h
        exact this ▸ .refl _
      · exact .symm _ _ (.rel _ _ ⟨fun k => h.1 (congrArg Subtype.val k),h.2⟩)
    right_inv := pr }
  exact ⟨by rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin],
    ⟨((homologyBasis ℤ K).reindex e).equivFun⟩⟩

end Arche.Lessons.Simplicial.GraphHomology
