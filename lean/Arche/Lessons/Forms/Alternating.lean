import Mathlib
import Arche.Lessons.Forms.Basics

noncomputable section
namespace Arche.Lessons.Forms.Alternating
open Module Basics Submodule
universe u
variable {K : Type*} [Field K]

private def join (I : Type) : Fin 2 ⊕ (I × Fin 2) ≃ Option I × Fin 2 where
  toFun := Sum.elim (fun i => (none,i)) (fun p => (some p.1,p.2))
  invFun := fun (i,j) => i.elim (.inl j) (fun k => .inr (k,j))
  left_inv := by rintro (i|⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨(_|i),j⟩ <;> rfl

def paired {E : Type u} [AddCommGroup E] [Module K E] (b : LinearMap.BilinForm K E)
    {I : Type} (a : Basis (I × Fin 2) K E) : Prop :=
  (∀ i, b (a (i,0)) (a (i,1)) = 1) ∧ (∀ i, b (a (i,1)) (a (i,0)) = -1) ∧
  (∀ i j, i ≠ j → ∀ k l, b (a (i,k)) (a (j,l)) = 0) ∧ ∀ i, b (a i) (a i) = 0

private lemma construct (n : ℕ) :
    ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E],
    finrank K E = n → ∀ b : LinearMap.BilinForm K E, (∀ x, b x x = 0) → regular b ⊤ →
    ∃ (I : Type) (_ : Fintype I) (a : Basis (I × Fin 2) K E), paired b a := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ dim b alt nd
    have skew (x y) : b y x = -b x y := by
      have h := alt (x+y)
      simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    cases subsingleton_or_nontrivial E with
    | inl h =>
      exact ⟨Empty,inferInstance,Basis.empty E,by simp [paired]⟩
    | inr h =>
      obtain ⟨e,ne⟩ := exists_ne (0 : E)
      obtain ⟨w,hw⟩ : ∃ w, b e w ≠ 0 := by
        by_contra! z
        exact ne (nd e (by simp) fun y _ => z y)
      let f := (b e w)⁻¹ • w
      have ef : b e f = 1 := by simp [f,hw]
      have fe : b f e = -1 := by rw [skew,ef]
      have coeff (x y : K) (u : b (x • e + y • f) f = 0)
          (v : b (x • e + y • f) e = 0) : x = 0 ∧ y = 0 := by
        simpa [alt,ef,fe] using And.intro u v
      have li : LinearIndependent K ![e,f] := by
        rw [linearIndependent_fin2]
        change f ≠ 0 ∧ ∀ a : K, a • f ≠ e
        constructor
        · intro z; rw [z] at ef; simp at ef
        · intro a ha
          have z : (1:K) • e + (-a) • f = 0 := by rw [neg_smul,ha,one_smul,add_neg_cancel]
          exact one_ne_zero (coeff 1 (-a) (by rw [z]; simp) (by rw [z]; simp)).1
      let U := span K (Set.range ![e,f])
      have em : e ∈ U := subset_span ⟨0,rfl⟩
      have fm : f ∈ U := subset_span ⟨1,rfl⟩
      have reg : regular b U := by
        intro x hx hh
        rw [show U = span K ({e,f} : Set E) by exact congrArg (span K) (Matrix.range_cons_cons_empty e f ![])] at hx
        obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hx
        obtain ⟨rfl,rfl⟩ := coeff c d (hh f fm) (hh e em)
        simp
      obtain ⟨split,rest⟩ := splitSpace b U reg
      let W := perp b U
      have lt : finrank K W < n := by
        rw [← dim]
        apply Submodule.finrank_lt
        intro eq
        exact one_ne_zero (ef.symm.trans ((show e ∈ W by simp [eq]) f fm))
      have nw : regular (b.restrict W) ⊤ := by
        intro x _ hx
        exact Subtype.ext (rest nd x x.property fun y hy => hx ⟨y,hy⟩ (by simp))
      obtain ⟨I,fi,a,ha⟩ := ih _ lt rfl (b.restrict W) (fun x => alt x) nw
      let plane : Basis (Fin 2) K U := Basis.span li
      let c := ((plane.prod a).map (prodEquivOfIsCompl U W split)).reindex (join I)
      have l (k) : c (none,k) = (plane k : E) := by
        simp [c,join,Basis.prod_apply]
      have r (i k) : c (some i,k) = (a (i,k) : E) := by
        simp [c,join,Basis.prod_apply]
      have p0 : (plane 0 : E) = e := by rw [show plane = Basis.span li from rfl, Basis.coe_span_apply]; rfl
      have p1 : (plane 1 : E) = f := by rw [show plane = Basis.span li from rfl, Basis.coe_span_apply]; rfl
      refine ⟨Option I,inferInstance,c,?_,?_,?_,fun i => alt _⟩
      · rintro (_|i)
        · rw [l,l,p0,p1,ef]
        · rw [r,r]; exact ha.1 i
      · rintro (_|i)
        · rw [l,l,p0,p1,fe]
        · rw [r,r]; exact ha.2.1 i
      · rintro (_|i) (_|j) ne k t
        · exact (ne rfl).elim
        · rw [l,r,skew,(show b (a (j,t)) (plane k) = 0 from
            (a (j,t)).property _ (plane k).property),neg_zero]
        · rw [r,l]; exact (a (i,k)).property _ (plane t).property
        · rw [r,r]; exact ha.2.2.1 i j (fun h => ne (congrArg some h)) k t

/-- lin.forms.alternating.proof. Each pair is indexed by 0 and 1, in that order. -/
theorem alternating {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (b : LinearMap.BilinForm K E) (alt : ∀ x, b x x = 0) (nd : regular b ⊤) :
    (∃ (I : Type) (_ : Fintype I) (a : Basis (I × Fin 2) K E), paired b a) ∧
    Even (finrank K E) := by
  obtain ⟨I,fi,a,h⟩ := construct _ rfl b alt nd
  refine ⟨⟨I,fi,a,h⟩,Fintype.card I,?_⟩
  rw [finrank_eq_card_basis a,Fintype.card_prod,Fintype.card_fin,mul_two]

