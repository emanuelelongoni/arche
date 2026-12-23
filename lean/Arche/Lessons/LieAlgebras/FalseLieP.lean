import Mathlib

namespace Arche.Lessons.LieAlgebras.FalseLieP
attribute [local instance 100] LieRing.ofAssociativeRing
open Polynomial LieAlgebra Module
noncomputable section
variable (K : Type*) [Field K] (p : ℕ) [CharP K p]
abbrev V := K[X] ⧸ Ideal.span {(X : K[X])^p}
abbrev q := Ideal.Quotient.mkₐ K (Ideal.span {(X : K[X])^p})

def D : End K (V K p) :=
  ((Ideal.span {(X : K[X])^p}).restrictScalars K).liftQ
    ((q K p).toLinearMap.comp derivative) (by
      intro f hf
      obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp (show f ∈ Ideal.span {(X : K[X])^p} from hf)
      change q K p (derivative (X^p*g)) = 0
      rw [derivative_mul, derivative_X_pow, CharP.cast_eq_zero K p]
      simp only [C_0, zero_mul, zero_add]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))

def M : End K (V K p) := LinearMap.mul K _ (q K p X)

lemma weyl : D K p * M K p - M K p * D K p = 1 := by
  apply LinearMap.ext
  intro v
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective v
  change D K p (q K p X * q K p f) - q K p X * q K p (derivative f) = q K p f
  rw [← map_mul]
  change q K p (derivative (X*f)) - _ = _
  simp [derivative_mul]

variable {K} {U : Type*} [AddCommGroup U] [Module K U]
variable (d m : End K U)

lemma bracket (h : d*m-m*d = 1) (a b c e f g : K) :
    ⁅a • d + b • m + c • (1 : End K U), e • d + f • m + g • (1 : End K U)⁆ =
      (a*f-b*e) • (1 : End K U) := by
  have hd : ⁅d,m⁆ = 1 := h
  have hm : ⁅m,d⁆ = -1 := by rw [← lie_skew, hd]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hd, hm,
    show ∀ t : End K U, ⁅t,(1 : End K U)⁆ = 0 from fun t => by simp [LieRing.of_associative_ring_bracket],
    show ∀ t : End K U, ⁅(1 : End K U),t⁆ = 0 from fun t => by simp [LieRing.of_associative_ring_bracket], smul_zero, smul_neg,
    add_zero, zero_add, smul_smul, sub_smul, mul_comm f a, mul_comm e b]
  abel

def space (h : d*m-m*d = 1) : LieSubalgebra K (End K U) where
  carrier := {x | ∃ a b c : K, x = a • d + b • m + c • (1 : End K U)}
  zero_mem' := ⟨0,0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨e,f,g,rfl⟩
    exact ⟨a+e,b+f,c+g,by simp only [add_smul]; abel⟩
  smul_mem' := by
    rintro t _ ⟨a,b,c,rfl⟩
    exact ⟨t*a,t*b,t*c,by simp [smul_add, mul_smul]⟩
  lie_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨e,f,g,rfl⟩
    exact ⟨0,0,a*f-b*e,by rw [bracket d m h]; simp⟩

lemma exampleSpace (h : d*m-m*d = 1) :
    IsSolvable (space d m h) ∧
    ∀ v : U, (∀ x : space d m h, ∃ a : K, x.val v = a • v) → v = 0 := by
  let L := space d m h
  let x : L := ⟨d,1,0,0,by simp⟩
  let y : L := ⟨m,0,1,0,by simp⟩
  let z : L := ⟨1,0,0,1,by simp⟩
  have derived : (derivedSeries K L 1).toSubmodule = K ∙ z := by
    refine (coe_derivedSeries_one_eq K L).trans ?_
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,v,rfl⟩
      obtain ⟨a,b,c,hu⟩ := u.property
      obtain ⟨e,f,g,hv⟩ := v.property
      apply Submodule.mem_span_singleton.mpr
      refine ⟨a*f-b*e, Subtype.ext ?_⟩
      change _ • (1 : End K U) = ⁅u.val,v.val⁆
      rw [hu,hv,bracket d m h]
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact Submodule.subset_span ⟨x,y,Subtype.ext h⟩
  constructor
  · apply IsSolvable.mk (R := K) (k := 2)
    change ⁅derivedSeries K L 1, derivedSeries K L 1⁆ = (⊥ : LieIdeal K L)
    apply eq_bot_iff.mpr
    rw [LieSubmodule.lie_le_iff]
    intro u hu v hv
    change u ∈ (derivedSeries K L 1).toSubmodule at hu
    change v ∈ (derivedSeries K L 1).toSubmodule at hv
    rw [derived] at hu hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [smul_lie, lie_smul]
  · intro v hv
    obtain ⟨a,ha⟩ := hv x
    obtain ⟨b,hb⟩ := hv y
    change d v = _ at ha
    change m v = _ at hb
    have e : d (m v) - m (d v) = v := DFunLike.congr_fun h v
    rw [hb,ha,map_smul,map_smul,ha,hb,smul_comm,sub_self] at e
    exact e.symm

/-- ring.lie.false-lie-p.witness. Truncated differentiation and multiplication. -/
theorem witness (k : Type*) [Field k] [CharP k p] (hp : 0 < p) :
    finrank k (V k p) = p ∧ Nontrivial (V k p) ∧
    IsSolvable (space (D k p) (M k p) (weyl k p)) ∧
    ∀ v : V k p, (∀ x : space (D k p) (M k p) (weyl k p), ∃ a : k, x.val v = a • v) → v = 0 := by
  have dim : finrank k (V k p) = p := by
    unfold V
    rw [finrank_quotient_span_eq_natDegree, natDegree_X_pow]
  exact ⟨dim, nontrivial_of_finrank_pos (dim.symm ▸ hp), exampleSpace _ _ (weyl k p)⟩
end
end Arche.Lessons.LieAlgebras.FalseLieP
