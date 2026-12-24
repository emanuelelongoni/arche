import Mathlib
import Arche.Lessons.Forms.Basics

/-! nt.quadratic.representing.proof: zeros and values of quadratic forms. Forms are quadratic forms on
vector spaces, and `⟨t⟩` is `t • sq` on the line `K`. -/

namespace Arche.Lessons.QuadraticForms.Representing
open QuadraticMap Forms.Basics

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A form is isotropic if it has a zero other than the obvious one. -/
def Isotropic (q : QuadraticForm K V) : Prop := ∃ x, x ≠ 0 ∧ q x = 0

/-- The form `⟨t⟩` in one variable. -/
abbrev line (t : K) : QuadraticForm K K := t • QuadraticMap.sq

lemma line_apply (t x : K) : line t x = t*(x*x) := by simp [line]

/-- The idea: along a line through a zero the form is a linear function. -/
lemma alongLine (q : QuadraticForm K V) {e : V} (he : q e = 0) (x : V) (s : K) :
    q (x+s•e) = q x + s*polar q x e := by
  have p := polar_smul_right q s x e
  rw [polar,QuadraticMap.map_smul,he,smul_zero,sub_zero,smul_eq_mul] at p
  linear_combination p

lemma nonzeroPolar (two : (2 : K) ≠ 0) {q : QuadraticForm K V} (nd : q.Nondegenerate) {e : V} (ne : e ≠ 0) :
    ∃ x, polar q x e ≠ 0 := by
  let := invertibleOfNonzero two
  by_contra! h
  exact ne ((nondegenerate_polar_iff.mpr nd).2 e h)

/-- nt.quadratic.representing.proof, step 1. -/
theorem allValues (two : (2 : K) ≠ 0) {q : QuadraticForm K V} (nd : q.Nondegenerate) (iso : Isotropic q) (c : K) :
    ∃ x, q x = c := by
  obtain ⟨e,ne,he⟩ := iso
  obtain ⟨x,hx⟩ := nonzeroPolar two nd ne
  exact ⟨x+((c-q x)/polar q x e)•e,by rw [alongLine q he]; field_simp; ring⟩

/-- nt.quadratic.representing.proof, step 2: values and zeros in one more variable. -/
theorem value_iff (two : (2 : K) ≠ 0) {q : QuadraticForm K V} (nd : q.Nondegenerate) (t : K) :
    (∃ x, q x = t) ↔ Isotropic (q.prod (line (-t))) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨(x,1),by simp,by rw [QuadraticMap.prod_apply,line_apply,hx]; ring⟩
  · rintro ⟨⟨x,s⟩,ne,h⟩
    rw [QuadraticMap.prod_apply,line_apply] at h
    by_cases hs : s = 0
    · subst hs
      exact allValues two nd ⟨x,by simpa using ne,by simpa using h⟩ t
    · refine ⟨s⁻¹•x,?_⟩
      rw [QuadraticMap.map_smul,smul_eq_mul]
      field_simp
      linear_combination h

/-- nt.quadratic.representing.proof, step 2: the space is the orthogonal sum of `Kx` and its orthogonal
complement. -/
theorem splitOff (two : (2 : K) ≠ 0) {q : QuadraticForm K V} (nd : q.Nondegenerate) {t : K} (ht : t ≠ 0)
    {x : V} (hx : q x = t) :
    ∃ (U : Submodule K V) (q₁ : QuadraticForm K U), q₁.Nondegenerate ∧ q.Equivalent ((line t).prod q₁) := by
  let := invertibleOfNonzero two
  let b := associated (R := K) q
  have sym (y z : V) : b y z = b z y := associated_isSymm K q y z
  have diag (y : V) : b y y = q y := associated_eq_self_apply K q y
  have ne : x ≠ 0 := by rintro rfl; exact ht (by rw [← hx,map_zero])
  have reg : regular b (K ∙ x) := by
    intro y hy h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have z := h x (Submodule.mem_span_singleton_self x)
    rw [map_smul,LinearMap.smul_apply,diag,hx,smul_eq_mul] at z
    rw [(mul_eq_zero.mp z).resolve_right ht,zero_smul]
  obtain ⟨compl,rest⟩ := splitSpace b (K ∙ x) reg
  have all : regular b ⊤ := fun y _ h => (nondegenerate_associated_iff.mpr nd).1 y fun z => h z trivial
  let U := perp b (K ∙ x)
  refine ⟨U,q.comp U.subtype,?_,?_⟩
  · refine nondegenerate_associated_iff.mp ((LinearMap.IsRefl.nondegenerate_iff_separatingLeft ?_).mpr ?_)
    · exact fun y z h => (associated_isSymm K _ z y).trans h
    · intro y h
      apply Subtype.ext
      refine rest all y y.2 fun z hz => ?_
      have := h ⟨z,hz⟩
      rwa [associated_comp] at this
  · let e : (K × U) ≃ₗ[K] V := ((LinearEquiv.toSpanNonzeroSingleton K V x ne).prodCongr (LinearEquiv.refl K U)).trans
      (Submodule.prodEquivOfIsCompl _ _ compl)
    have val (s : K) (u : U) : e (s,u) = s•x+u := rfl
    refine QuadraticMap.Equivalent.symm ⟨⟨e,?_⟩⟩
    rintro ⟨s,u⟩
    change q (e (s,u)) = line t s + q u
    have o : b x u = 0 := (sym _ _).trans (u.2 x (Submodule.mem_span_singleton_self x))
    have o' : b u x = 0 := u.2 x (Submodule.mem_span_singleton_self x)
    rw [val,← diag,map_add b,LinearMap.add_apply,map_add (b (s•x)),map_add (b u),map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,o,o',diag,diag,hx,line_apply]
    simp only [smul_eq_mul]; ring

/-- A nondegenerate form in at least one variable has a value that is not zero. -/
lemma someValue (two : (2 : K) ≠ 0) [Nontrivial V] {q : QuadraticForm K V} (nd : q.Nondegenerate) : ∃ x, q x ≠ 0 := by
  by_contra! h
  obtain ⟨e,ne⟩ := exists_ne (0 : V)
  obtain ⟨x,hx⟩ := nonzeroPolar two nd ne
  exact hx (by simp [polar,h])

/-- nt.quadratic.representing.proof, step 3. -/
theorem common (two : (2 : K) ≠ 0) [Nontrivial V] [Nontrivial W] {q : QuadraticForm K V} {q' : QuadraticForm K W}
    (nd : q.Nondegenerate) (nd' : q'.Nondegenerate) (iso : Isotropic (q.prod (-q'))) :
    ∃ t, t ≠ 0 ∧ (∃ x, q x = t) ∧ ∃ y, q' y = t := by
  obtain ⟨⟨x,y⟩,ne,h⟩ := iso
  rw [QuadraticMap.prod_apply,neg_apply] at h
  have e : q x = q' y := by linear_combination h
  by_cases z : q x = 0
  · by_cases hx : x = 0
    · have hy : y ≠ 0 := by rintro rfl; exact ne (by rw [hx]; rfl)
      obtain ⟨v,hv⟩ := someValue two nd
      exact ⟨q v,hv,⟨v,rfl⟩,allValues two nd' ⟨y,hy,e.symm.trans z⟩ _⟩
    · obtain ⟨v,hv⟩ := someValue two nd'
      exact ⟨q' v,hv,allValues two nd ⟨x,hx,z⟩ _,⟨v,rfl⟩⟩
  · exact ⟨q x,z,⟨x,rfl⟩,⟨y,e.symm⟩⟩

/-- nt.quadratic.representing.proof, all three parts. The spaces may also have infinite dimension. -/
theorem representing {K : Type*} [Field K] (two : (1 : K)+1 ≠ 0) :
    (∀ {V : Type*} [AddCommGroup V] [Module K V] (q : QuadraticForm K V), q.Nondegenerate →
      (Isotropic q → ∀ c, ∃ x, q x = c) ∧
      ∀ t : K, t ≠ 0 → ((∃ x, q x = t) ↔ Isotropic (q.prod (line (-t)))) ∧
        ((∃ x, q x = t) → ∃ (U : Submodule K V) (q₁ : QuadraticForm K U),
          q₁.Nondegenerate ∧ q.Equivalent ((line t).prod q₁))) ∧
    ∀ {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Nontrivial V] [Nontrivial W]
      (q' : QuadraticForm K V) (q'' : QuadraticForm K W), q'.Nondegenerate → q''.Nondegenerate →
      Isotropic (q'.prod (-q'')) → ∃ t, t ≠ 0 ∧ (∃ x, q' x = t) ∧ ∃ y, q'' y = t := by
  rw [one_add_one_eq_two] at two
  exact ⟨fun q nd => ⟨allValues two nd,fun t ht => ⟨value_iff two nd t,fun ⟨_,hx⟩ => splitOff two nd ht hx⟩⟩,
    fun _ _ nd nd' iso => common two nd nd' iso⟩

end Arche.Lessons.QuadraticForms.Representing
