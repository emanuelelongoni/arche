import Arche.Lessons.Astra.AbelianSmithNormalForm2.Box

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Kernel

open Module Submodule

variable {F : Type*} [AddCommGroup F] {n : ℕ}

/-- A shear fixes all basis entries but one. -/
lemma reduce (b : Basis (Fin n) ℤ F) (f : F →ₗ[ℤ] ℤ) (u : F) (hu : f u = 1) :
    ∃ (c : Basis (Fin n) ℤ F) (i : Fin n), f (c i) = 1 ∧ ∀ j, j ≠ i → f (c j) = 0 := by
  obtain ⟨c,_,uniq⟩ := Box.thin (fun _ : Basis (Fin n) ℤ F => True)
    (fun c i => f (c i)) (fun _ => True) ⟨b,trivial⟩ (by
      intro c _ i j _ _ ne q
      have hz : c.coord i (q • c j) = 0 := by
        rw [map_smul]
        simp [Basis.coord_apply,ne]
      refine ⟨c.map (LinearEquiv.transvection hz),trivial,?_,?_⟩
      · rw [Basis.map_apply]
        change f (c i + c.coord i (c i) • q • c j) = _
        simp [Basis.coord_apply]
      · intro l hl
        rw [Basis.map_apply]
        change f (c l + c.coord i (c l) • q • c j) = _
        simp [Basis.coord_apply,hl.symm])
  have total : ∑ i, c.repr u i * f (c i) = 1 := by
    simpa only [map_sum,map_smul,smul_eq_mul,hu] using congrArg f (c.sum_repr u)
  obtain ⟨i,hi⟩ : ∃ i, f (c i) ≠ 0 := by
    by_contra! h
    simp [h] at total
  have rest (j) (ne : j ≠ i) : f (c j) = 0 := by
    by_contra hj
    exact ne (uniq j i trivial trivial hj hi)
  rw [Finset.sum_eq_single i (fun j _ ne => by rw [rest j ne,mul_zero])
    (by simp)] at total
  rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right (total ▸ isUnit_one :
      IsUnit (c.repr u i * f (c i)))) with h|h
  · exact ⟨c,i,h,rest⟩
  · refine ⟨c.map (LinearEquiv.neg ℤ),i,?_,?_⟩
    · simp [h]
    · intro j ne; simp [rest j ne]

lemma adapted (b : Basis (Fin (n+1)) ℤ F) (i : Fin (n+1)) (f : F →ₗ[ℤ] ℤ)
    (hi : f (b i) = 1) (rest : ∀ j, j ≠ i → f (b j) = 0) :
    ∃ (c : Basis (Fin (n+1)) ℤ F) (d : Basis (Fin n) ℤ f.ker),
      f (c 0) = 1 ∧ (∀ j, f (c (Fin.succ j)) = 0) ∧
        (∀ j, (d j : F) = c j.succ) ∧ ∀ x, f x = c.repr x 0 := by
  let e := Equiv.swap i 0
  let c := b.reindex e
  have h0 : f (c 0) = 1 := by simp [c,e,hi]
  have hs (j : Fin n) : f (c j.succ) = 0 := by
    rw [show c = b.reindex e from rfl,Basis.reindex_apply]
    apply rest
    intro h
    have := e.symm.injective (h.trans (show i = e.symm 0 by simp [e]))
    exact Fin.succ_ne_zero _ this
  have first (x : F) : f x = c.repr x 0 := by
    have eq := congrArg f (c.sum_repr x)
    simpa [-Basis.sum_repr,map_sum,Fin.sum_univ_succ,h0,hs] using eq.symm
  let v : Fin n → f.ker := fun j => ⟨c j.succ,hs j⟩
  have li : LinearIndependent ℤ v := LinearIndependent.of_comp f.ker.subtype
    (c.linearIndependent.comp Fin.succ (Fin.succ_injective n))
  have gen : ⊤ ≤ span ℤ (Set.range v) := by
    intro x _
    have eq : ∑ j : Fin n, c.repr x j.succ • v j = x := by
      apply Subtype.ext
      have hx : c.repr x 0 = 0 := (first x).symm.trans x.property
      simpa [-Basis.sum_repr,Fin.sum_univ_succ,hx,v] using c.sum_repr x
    rw [← eq]
    exact sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_range_self _))
  exact ⟨c,Basis.mk li gen,h0,hs,fun j => by rw [Basis.mk_apply],first⟩

theorem kernelBasis (b : Basis (Fin n) ℤ F) (f : F →ₗ[ℤ] ℤ) (u : F) (hu : f u = 1) :
    Nonempty (Basis (Fin (n-1)) ℤ f.ker) := by
  obtain ⟨c,i,hi,rest⟩ := reduce b f u hu
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨_,d,_⟩ := adapted c i f hi rest
    exact ⟨d⟩

theorem certificate (b : Basis (Fin n) ℤ F) (f : F →ₗ[ℤ] ℤ) (u : F) (hu : f u = 1) :
    (∃ m, n = m+1 ∧ ∃ (c : Basis (Fin (m+1)) ℤ F) (d : Basis (Fin m) ℤ f.ker),
      f (c 0) = 1 ∧ (∀ j, f (c (Fin.succ j)) = 0) ∧
        (∀ j, (d j : F) = c j.succ) ∧ ∀ x, f x = c.repr x 0) ∧
    IsCompl (ℤ ∙ u) f.ker ∧ Nonempty ((ℤ ∙ u) ≃ₗ[ℤ] ℤ) := by
  have eq (a : ℤ) : f (a • u) = a := by simp [hu]
  refine ⟨?_,⟨disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩,?_⟩
  · obtain ⟨c,i,hi,rest⟩ := reduce b f u hu
    cases n with
    | zero => exact i.elim0
    | succ n => exact ⟨n,rfl,adapted c i f hi rest⟩
  · intro x hx h
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
    rw [LinearMap.mem_ker,eq] at h
    simp [h]
  · apply top_unique
    intro x _
    exact mem_sup.mpr ⟨f x • u,mem_span_singleton.mpr ⟨_,rfl⟩,
      x - f x • u,by rw [LinearMap.mem_ker,map_sub,eq,sub_self],by abel⟩
  · refine ⟨LinearEquiv.ofBijective (f.domRestrict (ℤ ∙ u)) ⟨?_,?_⟩⟩
    · intro x y he
      change f x = f y at he
      obtain ⟨a,ha⟩ := mem_span_singleton.mp x.property
      obtain ⟨b,hb⟩ := mem_span_singleton.mp y.property
      rw [← ha,← hb,eq,eq] at he
      exact Subtype.ext (ha.symm.trans (he ▸ hb))
    · exact fun a => ⟨⟨a • u,mem_span_singleton.mpr ⟨_,rfl⟩⟩,eq a⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm2.Kernel
