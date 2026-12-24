import Mathlib
namespace Arche.Lessons.NoncommutativeRings.RadicalAlgebra

variable {A : Type*} [Ring A]

lemma nil [IsArtinianRing A] [IsNoetherianRing A] : IsNilpotent (Ring.jacobson A) := by
  let J := Ring.jacobson A
  obtain ⟨k,hk⟩ := IsArtinian.monotone_stabilizes
    (⟨(J ^ ·), @Ideal.pow_le_pow_right _ _ _⟩ : ℕ →o (Submodule A A)ᵒᵈ)
  let P := J ^ k
  have stable : J * P = P := by
    rw [show P = J ^ k from rfl, ← Ideal.IsTwoSided.pow_succ]
    exact (hk _ k.le_succ).symm
  refine ⟨k, ?_⟩
  change P = ⊥
  by_contra hn
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨N,hN,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A P)).resolve_left bot_ne_top
  have : IsSimpleModule A (P ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  have killed := IsSemisimpleModule.jacobson_le_annihilator A (P ⧸ N)
  have incl : J * P ≤ N.map P.subtype := by
    apply Ideal.mul_le.mpr
    intro x hx y hy
    let v : P := ⟨y,hy⟩
    have hz := Module.mem_annihilator.mp (killed hx) (N.mkQ v)
    rw [← map_smul] at hz
    exact ⟨x • v, (Submodule.Quotient.mk_eq_zero N).mp hz, rfl⟩
  rw [stable] at incl
  apply hN.1
  apply top_unique
  intro v _
  obtain ⟨w,hw,e⟩ := incl v.property
  exact (P.subtype_injective (show P.subtype w = P.subtype v from e)) ▸ hw

lemma contained (L : Ideal A) (hn : IsNilpotent L) : L ≤ Ring.jacobson A := by
  obtain ⟨m,hm⟩ := hn
  intro x hx
  have inv (r : A) : IsUnit (1-r*x) := by
    have h := Ideal.pow_mem_pow (L.mul_mem_left r hx) m
    rw [hm] at h
    have e : (r*x)^m = 0 := h
    rw [← IsUnit.neg_iff, neg_sub]
    refine ⟨⟨r*x-1,-∑ i ∈ Finset.range m, (r*x)^i, ?_, ?_⟩,rfl⟩
    · simp [mul_geom_sum, e]
    · simp [geom_sum_mul, e]
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  by_contra nx
  have top : I ⊔ Ideal.span {x} = ⊤ :=
    (Ideal.isMaximal_def.mp hI).2 _ (lt_of_le_not_ge le_sup_left (by
      intro le
      apply nx
      apply le
      apply le_sup_right (a := I) (b := Ideal.span {x})
      exact Ideal.subset_span (by simp)))
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp
    (show (1:A) ∈ I ⊔ Ideal.span {x} by rw [top]; trivial)
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hb
  exact (Ideal.isMaximal_def.mp hI).1 (Ideal.eq_top_of_isUnit_mem I ha
    (by rw [eq_sub_of_add_eq e]; exact inv r))

lemma split [IsArtinianRing A] (h : Ring.jacobson A = ⊥) : IsSemisimpleRing A := by
  obtain ⟨s,hs⟩ := Finset.exists_inf_le (Subtype.val (p := fun m : Ideal A => IsCoatom m))
  have simple (m : s) : IsSimpleModule A (A ⧸ m.val.val) :=
    isSimpleModule_iff_isCoatom.mpr m.val.property
  let f : A →ₗ[A] ∀ m : s, A ⧸ m.val.val := LinearMap.pi fun m => m.val.val.mkQ
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    rw [← h, Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro I hI
    apply hs ⟨I,Ideal.isMaximal_def.mp hI⟩
    apply Submodule.mem_finsetInf.mpr
    intro i hi
    exact (Submodule.Quotient.mk_eq_zero i.val).mp (congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩)
  exact IsSemisimpleModule.of_injective f inj

/-- ring.noncomm.radical-algebra.proof, both parts including the quotient. -/
theorem structureTheorem (K : Type*) [Field K] [Algebra K A] [Module.Finite K A] :
    IsNilpotent (Ring.jacobson A) ∧ (∀ L : Ideal A, IsNilpotent L → L ≤ Ring.jacobson A) ∧
    (IsSemisimpleRing A ↔ Ring.jacobson A = ⊥) ∧ IsSemisimpleRing (A ⧸ Ring.jacobson A) := by
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have : IsNoetherianRing A := isNoetherian_of_tower K inferInstance
  refine ⟨nil, contained, ⟨?_, split⟩, split (Ring.jacobson_quotient_jacobson A)⟩
  intro hs
  have kill := IsSemisimpleModule.jacobson_le_annihilator A A
  exact le_bot_iff.mp fun x hx => by
    simpa using Module.mem_annihilator.mp (kill hx) (1:A)
end Arche.Lessons.NoncommutativeRings.RadicalAlgebra
