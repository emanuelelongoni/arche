import Mathlib

set_option autoImplicit false
namespace Arche.RootCopy
open Polynomial
noncomputable section
open scoped Classical
universe u v

theorem transport {R : Type u} [Ring R] {S : Type v} (e : R ≃ S) :
    letI := e.symm.ring
    ∃ h : R ≃+* S, (∀ a, h a = e a) ∧
      (∀ a b, a+b = e (e.symm a + e.symm b)) ∧
      (∀ a b, a*b = e (e.symm a * e.symm b)) ∧
      h 0 = 0 ∧ h 1 = 1 ∧
      ∀ p : R[X], ∀ a, (p.map h.toRingHom).eval (h a) = h (p.eval a) := by
  let := e.symm.ring
  let h : R ≃+* S := e.symm.ringEquiv.symm
  refine ⟨h,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,map_zero h,map_one h,?_⟩
  intro p a
  exact eval_map_apply h.toRingHom a

variable {F E : Type u} [Field F] [Field E]

theorem quotient (f : F[X]) (hf : Irreducible f) :
    letI : Fact (Irreducible f) := ⟨hf⟩
    (Ideal.span {f}).IsMaximal ∧ IsField (AdjoinRoot f) ∧ Function.Injective (AdjoinRoot.of f) ∧
    (∀ p : F[X], (p.map (AdjoinRoot.of f)).eval (AdjoinRoot.root f) = AdjoinRoot.mk f p) ∧
    (f.map (AdjoinRoot.of f)).eval (AdjoinRoot.root f) = 0 := by
  let : Fact (Irreducible f) := ⟨hf⟩
  have formula (p : F[X]) :
      (p.map (AdjoinRoot.of f)).eval (AdjoinRoot.root f) = AdjoinRoot.mk f p := by
    conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [eval_map,eval₂_eq_sum,Polynomial.sum,map_sum]
    simp only [map_mul,map_pow]
    rfl
  exact ⟨PrincipalIdealRing.isMaximal_of_irreducible hf,Field.toIsField _,
    (AdjoinRoot.of f).injective,formula,(formula f).trans AdjoinRoot.mk_self⟩

/-- Left summand for old elements, right summand for exactly the missing elements. -/
abbrev Fresh (i : F →+* E) := (Set.range i)ᶜ

def unpack (i : F →+* E) : F ⊕ ↥(Fresh i) ≃ E :=
  (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range i))

theorem rename (i : F →+* E) :
    letI := (unpack i).field
    ∃ h : E ≃+* (F ⊕ ↥(Fresh i)), (∀ a, h (i a) = Sum.inl a) ∧
      (∀ z : ↥(Fresh i), h z.val = Sum.inr z) ∧
      (∀ a b, (Sum.inl (a+b) : F ⊕ ↥(Fresh i)) = Sum.inl a + Sum.inl b) ∧
      (∀ a b, (Sum.inl (a*b) : F ⊕ ↥(Fresh i)) = Sum.inl a * Sum.inl b) ∧
      ∀ p : F[X], ∀ z, (p.map (h.toRingHom.comp i)).eval (h z) = h ((p.map i).eval z) := by
  let := (unpack i).field
  let h : E ≃+* (F ⊕ ↥(Fresh i)) := (unpack i).ringEquiv.symm
  have old (a : F) : h (i a) = Sum.inl a := (unpack i).symm_apply_apply (Sum.inl a)
  refine ⟨h,old,fun z => (unpack i).symm_apply_apply (Sum.inr z),?_,?_,?_⟩
  · intro a b
    rw [← old,← old,← old,map_add,map_add]
  · intro a b
    rw [← old,← old,← old,map_mul,map_mul]
  · intro p z
    rw [← Polynomial.map_map]
    exact eval_map_apply h.toRingHom z

theorem countableFailure :
    Nonempty (ℚ ≃ ℚ ⊕ Unit) ∧ ¬ ∃ e : ℚ ≃ ℚ ⊕ Unit, ∀ q, e q = Sum.inl q := by
  refine ⟨inferInstance,?_⟩
  rintro ⟨e,he⟩
  obtain ⟨q,hq⟩ := e.surjective (Sum.inr ())
  rw [he] at hq
  contradiction

private theorem leastFactor (p : F[X]) (hp : 0 < p.natDegree) :
    ∃ f : F[X], Irreducible f ∧ f ∣ p := by
  let P (n : ℕ) := ∃ f : F[X], f ∣ p ∧ f.natDegree = n ∧ 0 < n
  have ex : ∃ n, P n := ⟨_,p,dvd_refl p,rfl,hp⟩
  obtain ⟨f,fd,deg,pos⟩ := Nat.find_spec ex
  have fp : 0 < f.natDegree := deg.symm ▸ pos
  refine ⟨f,⟨not_isUnit_of_natDegree_pos f fp,?_⟩,fd⟩
  intro u v e
  have nz : u*v ≠ 0 := by rw [← e]; intro h; simp [h] at fp
  have zeroUnit (t : F[X]) (nt : t ≠ 0) (ht : t.natDegree = 0) : IsUnit t :=
    isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree nt,ht];rfl)
  by_cases hu : u.natDegree = 0
  · exact Or.inl (zeroUnit _ (left_ne_zero_of_mul nz) hu)
  have low := Nat.find_min' ex (m := u.natDegree)
    ⟨u,dvd_trans (show u ∣ f from ⟨v,e⟩) fd,rfl,Nat.pos_of_ne_zero hu⟩
  rw [e,natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at deg
  exact Or.inr (zeroUnit v (right_ne_zero_of_mul nz) (by omega))

theorem explicitRoot (p : F[X]) (hp : 0 < p.natDegree) :
    ∃ (T : Type u) (_ : Field (F ⊕ T)) (j : F →+* (F ⊕ T)) (a : F ⊕ T),
      (∀ r : F, j r = Sum.inl r) ∧ Function.Injective j ∧ (p.map j).eval a = 0 := by
  obtain ⟨f,hf,div⟩ := leastFactor p hp
  let : Fact (Irreducible f) := ⟨hf⟩
  let i := AdjoinRoot.of f
  let := (unpack i).field
  obtain ⟨h,old,_,_,_,eval⟩ := rename i
  refine ⟨↥(Fresh i),inferInstance,h.toRingHom.comp i,h (AdjoinRoot.root f),old,
    (h.toRingHom.comp i).injective,?_⟩
  rw [eval,(quotient f hf).2.2.2.1,AdjoinRoot.mk_eq_zero.mpr div,map_zero]

theorem root (p : F[X]) (hp : 0 < p.natDegree) :
    ∃ (L : Type u) (_ : Field L) (j : F →+* L) (a : L),
      Function.Injective j ∧ (p.map j).eval a = 0 := by
  obtain ⟨T,inst,j,a,_,inj,h⟩ := explicitRoot p hp
  exact ⟨F ⊕ T,inst,j,a,inj,h⟩

end
end Arche.RootCopy
