import Mathlib
import Arche.Lessons.Forms.Conics
import Arche.Lessons.Forms.Reflections

namespace Arche.Lessons.Forms.FiniteFields
open Reflections Conics Module LinearMap
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V}

section
variable [Fintype K] [FiniteDimensional K V]

/-- lin.forms.finite-values.proof -/
theorem values (h : ringChar K ≠ 2) (s : B.IsSymm) (nd : B.Nondegenerate)
    (n : 2 ≤ finrank K V) (c : K) : ∃ v, B v v = c := by
  classical
  let := invertibleOfNonzero (two h)
  obtain ⟨b,hb⟩ := BilinForm.exists_orthogonal_basis
    (B := B) ⟨fun x y => s.eq x y⟩
  let i : Fin (finrank K V) := ⟨0,by omega⟩
  let j : Fin (finrank K V) := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  have z : B (b i) (b j) = 0 := hb ne
  have w : B (b j) (b i) = 0 := hb ne.symm
  have non := hb.not_isOrtho_basis_self_of_separatingLeft nd.1
  obtain ⟨x,y,e⟩ := binary h (non i) (non j) c
  refine ⟨x • b i + y • b j,?_⟩
  simp [z,w]
  linear_combination e
end

abbrev Space (K : Type*) (n : ℕ) := Fin (n+1) → K
def wt (n : ℕ) (d : K) (i : Fin (n+1)) : K := if i = Fin.last n then d else 1
def model (n : ℕ) (d : K) : LinearMap.BilinForm K (Space K n) :=
  Matrix.toBilin' (Matrix.diagonal (wt n d))

lemma eval (n : ℕ) (d : K) (x y : Space K n) :
    model n d x y = ∑ i, x i * wt n d i * y i := by
  simp [model,Matrix.toBilin'_apply,Matrix.diagonal_apply, mul_ite,ite_mul]

lemma symmetric (n : ℕ) (d : K) : (model n d).IsSymm := by
  constructor
  intro x y
  rw [eval,eval]
  apply Finset.sum_congr rfl
  intros; ring

lemma regular (n : ℕ) {d : K} (hd : d ≠ 0) : (model n d).Nondegenerate := by
  have sep (x : Space K n) (hx : ∀ y, model n d x y = 0) : x = 0 := by
    funext i
    have e := hx (Pi.single i 1)
    have nz : wt n d i ≠ 0 := by unfold wt; split <;> simp [hd]
    simpa [eval,Pi.single_apply,mul_ite,nz] using e
  exact ⟨sep,fun x hx => sep x (fun y => ((symmetric n d).eq x y).trans (hx y))⟩

lemma cons (n : ℕ) (d : K) (x : Space K (n+1)) :
    model (n+1) d x x = x 0*x 0 + model n d (fun i => x i.succ) (fun i => x i.succ) := by
  rw [eval,Fin.sum_univ_succ,eval]
  simp [wt]

/-- lin.forms.finite-classification.proof, step 1. -/
theorem normal [Fintype K] [FiniteDimensional K V] (h : ringChar K ≠ 2)
    (s : B.IsSymm) (nd : B.Nondegenerate) (n : ℕ) (hn : finrank K V = n+1) :
    ∃ d : K, d ≠ 0 ∧ ∃ T : Space K n ≃ₗ[K] V, ∀ x, B (T x) (T x) = model n d x x := by
  let := invertibleOfNonzero (two h)
  induction n generalizing V with
  | zero =>
    let E : K ≃ₗ[K] V := LinearEquiv.ofFinrankEq _ _ (by simp [hn])
    have scale (t : K) : B (E t) (E t) = t * B (E 1) (E 1) * t := by
      have et : E t = t • E 1 := by rw [← map_smul]; simp
      rw [et]; simp; ring
    obtain ⟨v,hv⟩ := pick s nd (by omega)
    obtain ⟨t,rfl⟩ := E.surjective v
    rw [scale] at hv
    refine ⟨B (E 1) (E 1),by intro z; simp [z] at hv,
      (LinearEquiv.piUnique K (fun _ : Fin 1 => K)).trans E,fun x => ?_⟩
    change B (E (x 0)) (E (x 0)) = _
    rw [scale,eval]
    simp [wt]
  | succ n ih =>
    obtain ⟨e,he⟩ := values h s nd (by omega) 1
    have ne : B e e ≠ 0 := by rw [he]; exact one_ne_zero
    let U := perp B e
    have sr : (B.restrict U).IsSymm := ⟨fun x y => s.eq x.val y.val⟩
    obtain ⟨d,hd,R,hr⟩ := ih sr (B.restrict_nondegenerate_orthogonal_spanSingleton nd s.isRefl ne)
      (Nat.succ.inj ((dim ne).trans hn))
    let L := LinearEquiv.toSpanNonzeroSingleton K V e (by intro z; simp [z] at ne)
    let D := Submodule.prodEquivOfIsCompl _ _ (BilinForm.isCompl_span_singleton_orthogonal ne)
    let M := Fin.consLinearEquiv K (fun _ : Fin (n+2) => K)
    refine ⟨d,hd,M.symm.trans ((L.prodCongr R).trans D),fun x => ?_⟩
    let y : Space K n := fun i => x i.succ
    let u := R y
    have z : B e u = 0 := (Reflections.mem _ _).mp u.property
    have z' : B u e = 0 := (s.eq _ _).trans z
    have eq : B u u = model n d y y := hr y
    rw [cons]
    change B (x 0 • e + u.val) (x 0 • e + u.val) = x 0*x 0 + model n d y y
    simp [z,z',eq,he]


def Iso (n : ℕ) (d d' : K) : Prop :=
  ∃ T : Space K n ≃ₗ[K] Space K n, ∀ x, model n d (T x) (T x) = model n d' x x

lemma gram (n : ℕ) (d : K) : toMatrix₂' K (model n d) = Matrix.diagonal (wt n d) := by
  ext i j
  simp [toMatrix₂'_apply,eval,Pi.single_apply,Matrix.diagonal_apply,ite_mul,mul_ite,
    eq_comm]
  split <;> simp_all

lemma det (n : ℕ) (d : K) : (toMatrix₂' K (model n d)).det = d := by
  rw [gram,Matrix.det_diagonal]
  simp [wt]

/-- lin.forms.finite-classification.proof, determinant and rescaling. -/
theorem criterion [Invertible (2 : K)] (n : ℕ) {d d' : K} (hd : d ≠ 0) (hd' : d' ≠ 0) :
    Iso n d d' ↔ IsSquare (d'/d) := by
  constructor
  · rintro ⟨T,h⟩
    have form : (model n d).compl₁₂ T.toLinearMap T.toLinearMap = model n d' := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      exact Reflections.polar (symmetric n d') (symmetric n d) T h x y
    have m := congrArg (fun A : LinearMap.BilinForm K (Space K n) => (toMatrix₂' K A).det) form
    rw [toMatrix₂'_compl₁₂,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,det,det] at m
    refine ⟨(toMatrix' T.toLinearMap).det,?_⟩
    rw [div_eq_iff hd,← m]; ring
  · rintro ⟨t,ht⟩
    rw [div_eq_iff hd] at ht
    have nt : t ≠ 0 := by intro z; simp [z,hd'] at ht
    let u : Fin (n+1) → Kˣ := fun i => if i = Fin.last n then Units.mk0 t nt else 1
    let T : Space K n ≃ₗ[K] Space K n := LinearEquiv.piCongrRight
      (fun i => LinearEquiv.smulOfUnit (u i))
    refine ⟨T,fun x => ?_⟩
    rw [eval,eval]
    apply Finset.sum_congr rfl
    intro i _
    change ((u i : K)*x i)*wt n d i*((u i : K)*x i) = _
    by_cases hi : i = Fin.last n
    · simp [u,wt,hi,ht]; ring
    · simp [u,wt,hi]

/-- lin.forms.finite-classification.proof, two distinct exhaustive representatives. -/
theorem classes [Fintype K] (h : ringChar K ≠ 2) (n : ℕ) :
    ∃ r : K, r ≠ 0 ∧ (model n (1 : K)).Nondegenerate ∧ (model n r).Nondegenerate ∧
      ¬ Iso n 1 r ∧ ∀ d : K, d ≠ 0 → Iso n 1 d ∨ Iso n r d := by
  classical
  let := invertibleOfNonzero (two h)
  have missing : ∃ r : K, ¬ IsSquare r := by
    by_contra! all
    have e : Finset.univ.image (fun x : K => x^2) = Finset.univ := by
      ext r
      obtain ⟨x,hx⟩ := all r
      exact iff_of_true (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,by rw [sq,← hx]⟩)
        (Finset.mem_univ _)
    have m := squares h
    rw [e,Finset.card_univ] at m
    have := Fintype.one_lt_card (α := K)
    omega
  obtain ⟨r,ns⟩ := missing
  have hr := quadraticChar_neg_one_iff_not_isSquare.mpr ns
  have nr : r ≠ 0 := by intro e; rw [e,quadraticChar_zero] at hr; norm_num at hr
  refine ⟨r,nr,regular n one_ne_zero,regular n nr,?_,?_⟩
  · rw [criterion n one_ne_zero nr,div_one]
    exact quadraticChar_neg_one_iff_not_isSquare.mp hr
  intro d hd
  rw [criterion n one_ne_zero hd,div_one,criterion n nr hd]
  by_cases sq : IsSquare d
  · exact Or.inl sq
  right
  apply (quadraticChar_one_iff_isSquare (div_ne_zero hd nr)).mp
  rw [divSign nr,hr,quadraticChar_neg_one_iff_not_isSquare.mpr sq]
  norm_num

/-- lin.forms.finite-classification.proof, all three steps in dimension n + 1. -/
theorem classification [Fintype K] [FiniteDimensional K V] (h : ringChar K ≠ 2)
    (s : B.IsSymm) (nd : B.Nondegenerate) (n : ℕ) (hn : finrank K V = n+1) :
    (∃ d : K, d ≠ 0 ∧ ∃ T : Space K n ≃ₗ[K] V, ∀ x, B (T x) (T x) = model n d x x) ∧
    (∀ d d' : K, d ≠ 0 → d' ≠ 0 → (Iso n d d' ↔ IsSquare (d'/d))) ∧
    (∃ r : K, r ≠ 0 ∧ (model n (1 : K)).Nondegenerate ∧ (model n r).Nondegenerate ∧
      ¬ Iso n 1 r ∧ ∀ d : K, d ≠ 0 → Iso n 1 d ∨ Iso n r d) := by
  let := invertibleOfNonzero (two h)
  exact ⟨normal h s nd n hn,fun _ _ => criterion n,classes h n⟩
end
end Arche.Lessons.Forms.FiniteFields
