import Mathlib

open Module Submodule
namespace Arche.Lessons.Dimension.Complements

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma basisSet (W : Submodule K V) :
    ∃ B : Set V, LinearIndepOn K id B ∧ span K B = W := by
  have h := linearIndepOn_empty K (id : V → V)
  have e := Set.empty_subset (W : Set V)
  exact ⟨_, h.linearIndepOn_extend e, (h.span_extend_eq_span e).trans (span_eq W)⟩

private lemma extendSet {B : Set V} (h : LinearIndepOn K id B)
    (U : Submodule K V) (e : B ⊆ U) :
    ∃ A : Set V, Disjoint B A ∧ LinearIndepOn K id (B ∪ A) ∧ span K (B ∪ A) = U := by
  refine ⟨h.extend e \ B, Set.disjoint_sdiff_right, ?_⟩
  rw [Set.union_sdiff_self, Set.union_eq_self_of_subset_left (h.subset_extend e)]
  exact ⟨h.linearIndepOn_extend e, (h.span_extend_eq_span e).trans (span_eq U)⟩
private lemma split (W : Submodule K V) : ∃ C : Submodule K V, IsCompl W C := by
  obtain ⟨B,hB,eB⟩ := basisSet W
  obtain ⟨A,d,h,e⟩ := extendSet hB ⊤ (fun _ _ => mem_top)
  have full : W ⊔ span K A = ⊤ := by rw [← eB, ← span_union, e]
  have zero := disjoint_span_of_linearIndepOn_id_union d h
  rw [eB] at zero
  exact ⟨_, zero, codisjoint_iff.mpr full⟩

/-- lin.dimension.complement.proof -/
theorem complement (W : Submodule K V) :
    (∃ C : Submodule K V, IsCompl W C) ∧
    ∀ C : Submodule K V, IsCompl W C → ∀ x : V, ∃! p : W × C, p.1.val + p.2.val = x := by
  refine ⟨split W, fun C h x => ?_⟩
  obtain ⟨w,hw,c,hc,e⟩ := mem_sup.mp (show x ∈ W ⊔ C by rw [h.sup_eq_top]; exact mem_top)
  refine ⟨(⟨w,hw⟩,⟨c,hc⟩),e,?_⟩
  rintro ⟨u,v⟩ eq
  change u.val + v.val = x at eq
  have diff : u.val - w = c - v.val := by rw [sub_eq_sub_iff_add_eq_add,eq,add_comm c,e]
  have zero := disjoint_def.mp h.disjoint _ (W.sub_mem u.property hw)
    (by rw [diff]; exact C.sub_mem hc v.property)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp zero))
    (Subtype.ext (sub_eq_zero.mp (diff.symm.trans zero)).symm)

private abbrev Comps (W : Submodule K V) := {D : Submodule K V // IsCompl W D}

section
variable {W C : Submodule K V}

private noncomputable def graphOf (h : IsCompl W C) (f : C →ₗ[K] W) : Comps W := by
  let g := C.subtype + W.subtype.comp f
  refine ⟨LinearMap.range g, disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro _ m ⟨c,rfl⟩
    change c.val + (f c).val ∈ W at m
    have z : c = 0 := Subtype.ext (disjoint_def.mp h.disjoint c.val
      (by simpa using W.sub_mem m (f c).property) c.property)
    rw [z,map_zero]
  · intro x _
    obtain ⟨w,hw,c,hc,e⟩ := mem_sup.mp (show x ∈ W ⊔ C by rw [h.sup_eq_top]; exact mem_top)
    let y : C := ⟨c,hc⟩
    refine mem_sup.mpr ⟨_,W.sub_mem hw (f y).property,_,⟨y,rfl⟩,?_⟩
    change w - (f y).val + (c + (f y).val) = x
    rw [← e]
    abel

private noncomputable def tilt (D : Comps W) : C →ₗ[K] W :=
  -((W.projectionOnto D.val D.property).comp C.subtype)

private noncomputable def graphs (h : IsCompl W C) : (C →ₗ[K] W) ≃ Comps W where
  toFun := graphOf h
  invFun := tilt
  left_inv f := by
    apply LinearMap.ext
    intro c
    let D := graphOf h f
    have m : c.val + (f c).val ∈ D.val := ⟨c,rfl⟩
    have e := (projectionOnto_apply_eq_zero_iff D.property).mpr m
    rw [map_add,projectionOnto_apply_left] at e
    change -(W.projectionOnto D.val D.property c.val) = f c
    exact (neg_eq_iff_add_eq_zero.mpr e)
  right_inv D := by
    apply Subtype.ext
    apply le_antisymm
    · rintro _ ⟨c,rfl⟩
      change c.val + -(W.projection D.val D.property c.val) ∈ D.val
      rw [← sub_eq_add_neg]
      exact sub_projection_mem D.property _
    · intro d hd
      obtain ⟨w,hw,c,hc,e⟩ := mem_sup.mp (show d ∈ W ⊔ C by rw [h.sup_eq_top]; exact mem_top)
      refine ⟨⟨c,hc⟩,?_⟩
      change c + -(W.projection D.val D.property c) = d
      have z := (projection_apply_eq_zero_iff D.property).mpr hd
      rw [← e,map_add, (projection_apply_left D.property ⟨w,hw⟩)] at z
      rw [← e,eq_neg_of_add_eq_zero_right z,neg_neg,add_comm]
end

variable [FiniteDimensional K V] [Finite K]

/-- lin.dimension.complement-count.proof-by-graphs -/
theorem byGraphs (W : Submodule K V) :
    Nat.card (Comps W) = Nat.card K ^ (finrank K W * (finrank K V - finrank K W)) := by
  obtain ⟨C,h⟩ := split W
  have dim := finrank_add_eq_of_isCompl h
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype W := @Fintype.ofFinite W (Module.finite_of_finite K)
  have images : (Fin (finrank K C) → W) ≃ (C →ₗ[K] W) := ((finBasis K C).constr K).toEquiv
  rw [← Nat.card_congr (graphs h), ← Nat.card_congr images, Nat.card_fun,
    Nat.card_eq_fintype_card (α := W), Module.card_eq_pow_finrank (K := K), Nat.card_eq_fintype_card (α := K), Nat.card_fin, ← pow_mul,
    show finrank K V - finrank K W = finrank K C by omega]

-- Independence modulo W means independence after adjoining a fixed basis of W.
private abbrev Lists (W : Submodule K V) (j : ℕ) :=
  {v : Fin j → V // LinearIndependent K (W.mkQ ∘ v)}

variable {W : Submodule K V} {j : ℕ}

omit [FiniteDimensional K V] [Finite K] in
private lemma independent (v : Lists W j) :
    LinearIndependent K v.val ∧ Disjoint W (span K (Set.range v.val)) := by
  have d := Submodule.range_ker_disjoint v.property
  rw [ker_mkQ] at d
  exact ⟨LinearIndependent.of_comp W.mkQ v.property,d.symm⟩

omit [Finite K] in
private lemma sizeSpan (v : Lists W j) :
    finrank K ↥(W ⊔ span K (Set.range v.val)) = finrank K W + j := by
  let S := span K (Set.range v.val)
  let f := W.subtype.coprod S.subtype
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    rintro ⟨w,s⟩ h
    change w.val + s.val = 0 at h
    have e := eq_neg_of_add_eq_zero_left h
    have z := disjoint_def.mp (independent v).2 w.val w.property
      (by rw [e]; exact S.neg_mem s.property)
    exact Prod.ext (Subtype.ext z) (Subtype.ext (by simpa [z] using h))
  have r : LinearMap.range f = W ⊔ S := by simp [f,LinearMap.range_coprod]
  rw [← r, LinearMap.finrank_range_of_inj inj, finrank_prod,
    finrank_span_eq_card (independent v).1,Fintype.card_fin]

omit [FiniteDimensional K V] [Finite K] in
private lemma nextChoice (v : Fin (j+1) → V) :
    LinearIndependent K (W.mkQ ∘ v) ↔ LinearIndependent K (W.mkQ ∘ Fin.tail v) ∧
      v 0 ∉ span K (Set.range (Fin.tail v)) ⊔ W := by
  rw [linearIndependent_finSucc]
  change _ ∧ W.mkQ (v 0) ∉ span K (Set.range (W.mkQ ∘ Fin.tail v)) ↔ _
  rw [Set.range_comp, ← map_span, ← mem_comap, comap_map_eq,ker_mkQ]
  rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def addOne (W : Submodule K V) (j : ℕ) :
    Lists W (j+1) ≃ Σ v : Lists W j, ((↑(span K (Set.range v.val) ⊔ W) : Set V)ᶜ : Set V) where
  toFun x := ⟨⟨Fin.tail x.val, ((nextChoice _).mp x.property).1⟩,
    ⟨x.val 0, ((nextChoice _).mp x.property).2⟩⟩
  invFun x := ⟨Fin.cons x.2.val x.1.val, (nextChoice _).mpr (by
    simp only [Fin.tail_cons,Fin.cons_zero]
    exact ⟨x.1.property,x.2.property⟩)⟩
  left_inv x := by simp only [Fin.cons_self_tail,Subtype.coe_eta]
  right_inv := fun ⟨_,_⟩ => by
    simp only [Fin.cons_zero,Subtype.coe_eta,Sigma.mk.inj_iff,Fin.tail_cons,heq_eq_eq,and_self]

private lemma countLists (W : Submodule K V) (m : ℕ) :
    Nat.card (Lists W m) =
      ∏ i : Fin m, (Nat.card K ^ finrank K V - Nat.card K ^ (finrank K W + i.val)) := by
  classical
  have : Finite V := Module.finite_of_finite K
  induction m with
  | zero =>
    have : Nonempty (Lists W 0) := ⟨⟨0,linearIndependent_empty_type⟩⟩
    rw [Nat.card_eq_one_iff_unique.mpr (show Subsingleton (Lists W 0) ∧ Nonempty _ from ⟨inferInstance,this⟩)]
    simp
  | succ m ih =>
    let _ := Fintype.ofFinite (Lists W m)
    have count (v : Lists W m) :
        Nat.card ((↑(span K (Set.range v.val) ⊔ W) : Set V)ᶜ : Set V) =
        Nat.card K ^ finrank K V - Nat.card K ^ (finrank K W + m) := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, ← Nat.card_coe_set_eq, sup_comm]
      change Nat.card V - Nat.card ↥(W ⊔ span K (Set.range v.val)) = _
      rw [Module.natCard_eq_pow_finrank (K := K) (V := V),
        Module.natCard_eq_pow_finrank (K := K) (V := ↥(W ⊔ span K (Set.range v.val))),sizeSpan]
    rw [Nat.card_congr (addOne W m), Nat.card_sigma, Fin.prod_univ_castSucc]
    simp only [count, Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
      ih,Fin.val_castSucc,Fin.val_last]

private abbrev Ordered (D : Comps W) (m : ℕ) :=
  {u : Fin m → D.val // LinearIndependent K u}

private noncomputable def forget (D : Comps W) (u : Ordered D j) : Lists W j := by
  have li := u.property.map' D.val.subtype D.val.ker_subtype
  refine ⟨_,li.map ?_⟩
  rw [ker_mkQ,Set.range_comp,← map_span]
  exact D.property.disjoint.symm.mono_left
    (by rw [map_le_iff_le_comap,comap_subtype_eq_top.mpr le_rfl]; exact le_top)

omit [Finite K] in
private lemma recovers (D : Comps W) (u : Ordered D j)
    (len : finrank K W + j = finrank K V) :
    span K (Set.range (forget D u).val) = D.val := by
  have dim := finrank_add_eq_of_isCompl D.property
  have full : span K (Set.range u.val) = ⊤ := by
    apply eq_top_of_finrank_eq
    rw [finrank_span_eq_card u.property,Fintype.card_fin]
    omega
  change span K (Set.range (D.val.subtype ∘ u.val)) = _
  rw [Set.range_comp, ← map_span,full]
  simp

omit [Finite K] in
private lemma classify (len : finrank K W + j = finrank K V) :
    Function.Bijective (fun p : Σ D : Comps W, Ordered D j => forget p.1 p.2) := by
  constructor
  · rintro ⟨D,u⟩ ⟨E,v⟩ eq
    change forget D u = forget E v at eq
    have same : D = E := Subtype.ext (by rw [← recovers D u len,eq,recovers E v len])
    subst E
    have uv : u = v := Subtype.ext (funext fun i => Subtype.ext
      (congrArg (fun x : Lists W j => x.val i) eq))
    rw [uv]
  · intro v
    let S := span K (Set.range v.val)
    have full : W ⊔ S = ⊤ := eq_top_of_finrank_eq ((sizeSpan v).trans len)
    let D : Comps W := ⟨S,(independent v).2,codisjoint_iff.mpr full⟩
    let u : Fin j → D.val := fun i => ⟨v.val i,subset_span (Set.mem_range_self i)⟩
    have li : LinearIndependent K u := LinearIndependent.of_comp D.val.subtype (independent v).1
    exact ⟨⟨D,⟨u,li⟩⟩,rfl⟩

/-- lin.dimension.complement-count.proof-by-bases -/
theorem byBases (W : Submodule K V) :
    Nat.card (Comps W) = Nat.card K ^ (finrank K W * (finrank K V - finrank K W)) := by
  classical
  let k := finrank K W
  let n := finrank K V
  let l := n - k
  let q := Nat.card K
  have len : k + l = n := Nat.add_sub_of_le W.finrank_le
  have : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (Comps W)
  let bases := ∏ i : Fin l, (q ^ l - q ^ i.val)
  have count (D : Comps W) : Nat.card (Ordered D l) = bases := by
    have dim : finrank K D.val = l := Nat.add_left_cancel
      ((finrank_add_eq_of_isCompl D.property).trans len.symm)
    have a := card_linearIndependent (K := K) (V := D.val) dim.ge
    rw [dim,← Nat.card_eq_fintype_card] at a
    exact a
  have total : Nat.card (Comps W) * bases = Nat.card (Lists W l) := by
    rw [← Nat.card_congr (Equiv.ofBijective _ (classify (W := W) (j := l) len)),
      Nat.card_sigma]
    simp only [count,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  have pos : 0 < bases := by
    have hq : 1 < q := by rw [show q = Fintype.card K from Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    exact Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.isLt)
  apply Nat.mul_right_cancel pos
  rw [total,countLists]
  change (∏ i : Fin l, (q ^ n - q ^ (k + i.val))) = q ^ (k*l) * bases
  have factor (i : Fin l) : q ^ n - q ^ (k + i.val) = q ^ k * (q ^ l - q ^ i.val) := by
    rw [← len,pow_add,pow_add,Nat.mul_sub]
  simp only [factor,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← pow_mul,bases]

end Arche.Lessons.Dimension.Complements
