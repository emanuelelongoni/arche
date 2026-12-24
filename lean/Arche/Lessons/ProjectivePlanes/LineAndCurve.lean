import Mathlib
namespace Arche.Lessons.ProjectivePlanes.LineAndCurve
open Polynomial
variable {K : Type*} [Field K]

-- Store a degree d binary form by G(X,1). Its i-th coefficient
-- multiplies s^i t^(d-i). None represents (1:0).
def value (d : ℕ) (g : K[X]) : Option K → K
  | none => g.coeff d
  | some a => g.eval a

lemma infinity {d : ℕ} {g : K[X]} (ng : g ≠ 0) (deg : g.natDegree ≤ d)
    (h : value d g none = 0) : g.natDegree < d := by
  apply lt_of_le_of_ne deg
  rintro rfl
  exact leadingCoeff_ne_zero.mpr ng h

-- The affine factors homogenise to s-at. Each division uses one degree.
lemma factor {g : K[X]} {a : K} (h : g.eval a = 0) :
    X - C a ∣ g := dvd_iff_isRoot.mpr h

lemma finiteFactors (g : K[X]) (ng : g ≠ 0) :
    ∃ S : Finset K, (∀ a, a ∈ S ↔ g.eval a = 0) ∧ S.card ≤ g.natDegree := by
  classical
  let S := g.roots.toFinset
  have roots : ∀ a, a ∈ S ↔ g.eval a = 0 := by
    intro a
    simp [S,mem_roots ng,IsRoot]
  have divides : (S.val.map fun a => X - C a).prod ∣ g :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots ng S.val).mpr
      (by simp [S]; exact Multiset.dedup_le _)
  have size := natDegree_le_of_dvd divides ng
  rw [natDegree_multiset_prod_X_sub_C_eq_card] at size
  exact ⟨S,roots,size⟩

/-- geo.projective.line-and-curve.proof (a). The zero set is enumerated without repeats. -/
theorem binary (d : ℕ) (g : K[X]) (ng : g ≠ 0) (deg : g.natDegree ≤ d) :
    ∃ S : Finset (Option K), (∀ a, a ∈ S ↔ value d g a = 0) ∧ S.card ≤ d := by
  classical
  obtain ⟨T,ht,sz⟩ := finiteFactors g ng
  let e : K ↪ Option K := ⟨some,Option.some_injective K⟩
  have missing : none ∉ T.map e := by simp [e]
  by_cases h : value d g none = 0
  · have drop := infinity ng deg h
    refine ⟨insert none (T.map e),?_,?_⟩
    · rintro (_|a)
      · simp [h]
      · simp [e,ht,value]
    · rw [Finset.card_insert_of_notMem missing,Finset.card_map]
      omega
  · refine ⟨T.map e,?_,?_⟩
    · rintro (_|a)
      · simp [h,missing]
      · simp [e,ht,value]
    · simpa using sz.trans deg

-- In coordinates (x,y,z) with z the given linear form, write F(X,1,Z)
-- as a polynomial in Z with coefficients in K[X]. The bound on each
-- coefficient restores the missing y powers uniquely.
structure PlaneForm (K : Type*) [Field K] (d : ℕ) where
  poly : Polynomial K[X]
  degreeZ : poly.natDegree ≤ d
  degreeX : ∀ i, (poly.coeff i).natDegree ≤ d-i

def restriction {d : ℕ} (f : PlaneForm K d) := f.poly.coeff 0

lemma nonzero {d : ℕ} (f : PlaneForm K d) (h : ¬ X ∣ f.poly) :
    restriction f ≠ 0 := by
  intro zero
  exact h (X_dvd_iff.mpr zero)

/-- geo.projective.line-and-curve.proof (b), in a basis adapted to the line. -/
theorem plane (d : ℕ) (f : PlaneForm K d) (h : ¬ X ∣ f.poly) :
    ∃ S : Finset (Option K), (∀ a, a ∈ S ↔ value d (restriction f) a = 0) ∧
      S.card ≤ d := by
  apply binary d _ (nonzero f h)
  exact f.degreeX 0
abbrev Vec (K : Type*) := Fin 3 → K
open LinearMap Module
lemma lineFrame (l : Vec K →ₗ[K] K) (n : l ≠ 0) :
    ∃ T : Vec K ≃ₗ[K] Vec K, ∀ p, T p 2 = l p := by
  obtain ⟨i,hi⟩ : ∃ i, l (Pi.single i 1) ≠ 0 := by
    by_contra! h
    apply n
    apply LinearMap.ext
    intro x
    have e : x = ∑ i, x i • (Pi.single i 1 : Vec K) := by
      ext j; simp [Pi.single_apply]
    rw [e,map_sum]
    simp [h]
  let σ := Equiv.swap (2 : Fin 3) i
  have si : σ 2 = i := Equiv.swap_apply_left _ _
  let f : Vec K →ₗ[K] Vec K :=
    { toFun := fun x => ![x (σ 0),x (σ 1),l x]
      map_add' := by intros; ext j; fin_cases j <;> simp
      map_smul' := by intros; ext j; fin_cases j <;> simp }
  have inj : Function.Injective f := by
    rw [← ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have z : f x = 0 := hx
    have a : x (σ 0) = 0 := congrFun z 0
    have b : x (σ 1) = 0 := congrFun z 1
    have c : l x = 0 := congrFun z 2
    have e : x = x i • (Pi.single i 1 : Vec K) := by
      ext j
      obtain ⟨k,rfl⟩ := σ.surjective j
      have u : σ 0 ≠ i := by rw [← si]; exact σ.injective.ne (by decide)
      have v : σ 1 ≠ i := by rw [← si]; exact σ.injective.ne (by decide)
      fin_cases k <;> simp [a,b,si,u,v]
    rw [e,map_smul,smul_eq_mul] at c
    change x = 0
    rw [e,(mul_eq_zero.mp c).resolve_right hi,zero_smul]
  exact ⟨LinearEquiv.ofInjectiveEndo f inj,fun _ => rfl⟩

def rep : Option K → Vec K
  | none => ![1,0,0]
  | some a => ![a,1,0]

open scoped Classical in
noncomputable def parameter (v : Vec K) : Option K :=
  if v 1 = 0 then none else some (v 0/v 1)

lemma normalise (v : Vec K) (n : v ≠ 0) (z : v 2 = 0) :
    ∃ k : K, k ≠ 0 ∧ v = k • rep (parameter v) := by
  by_cases h : v 1 = 0
  · have u : v 0 ≠ 0 := fun e => n (by ext i; fin_cases i <;> simp [e,h,z])
    exact ⟨_,u,by ext i; fin_cases i <;> simp [rep,parameter,h,z]⟩
  exact ⟨_,h,by ext i; fin_cases i <;> simp [rep,parameter,h,z]; field_simp⟩

/-- geo.projective.line-and-curve.proof. For each line choose coordinates before
quantifying over all degree d forms in those coordinates. The list covers every
common zero up to multiplication by a nonzero scalar. -/
theorem intersection (l : Vec K →ₗ[K] K) (n : l ≠ 0) :
    ∃ T : Vec K ≃ₗ[K] Vec K, (∀ p, T p 2 = l p) ∧
    ∀ d (f : PlaneForm K d), ¬ X ∣ f.poly →
      ∃ S : Finset (Option K), S.card ≤ d ∧
        ∀ p ≠ 0, l p = 0 → value d (restriction f) (parameter (T p)) = 0 →
          ∃ a ∈ S, ∃ k : K, k ≠ 0 ∧ p = k • T.symm (rep a) := by
  obtain ⟨T,eq⟩ := lineFrame l n
  refine ⟨T,eq,?_⟩
  intro d f nf
  obtain ⟨S,hs,sz⟩ := plane d f nf
  refine ⟨S,sz,?_⟩
  intro p np lp zero
  obtain ⟨k,nk,e⟩ := normalise (T p) (by simpa using np) ((eq p).trans lp)
  refine ⟨_,(hs _).mpr zero,k,nk,T.injective ?_⟩
  rw [map_smul,T.apply_symm_apply]
  exact e
/-- geo.projective.line-and-curve.proof, both the binary bound and its plane application. -/
theorem bounds :
    (∀ d (g : K[X]), g ≠ 0 → g.natDegree ≤ d →
      ∃ S : Finset (Option K), (∀ a, a ∈ S ↔ value d g a = 0) ∧ S.card ≤ d) ∧
    (∀ l : Vec K →ₗ[K] K, l ≠ 0 →
    ∃ T : Vec K ≃ₗ[K] Vec K, (∀ p, T p 2 = l p) ∧
    ∀ d (f : PlaneForm K d), ¬ X ∣ f.poly →
      ∃ S : Finset (Option K), S.card ≤ d ∧
        ∀ p ≠ 0, l p = 0 → value d (restriction f) (parameter (T p)) = 0 →
          ∃ a ∈ S, ∃ k : K, k ≠ 0 ∧ p = k • T.symm (rep a)) :=
  ⟨binary,intersection⟩
end Arche.Lessons.ProjectivePlanes.LineAndCurve
