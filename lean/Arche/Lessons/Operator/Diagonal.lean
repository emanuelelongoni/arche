import Mathlib
import Arche.Lessons.Operator.Coprime
noncomputable section
open Polynomial Module LinearMap Finset
namespace Arche.Lessons.Operator.Diagonal
open Coprime
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]

def HasBasis (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (P : V → Prop) := ∃ b : Basis (Fin (finrank K V)) K V, ∀ i, P (b i)

lemma reindex {ι : Type*} (b : Basis ι K V) {P : V → Prop} (h : ∀ i, P (b i)) :
    HasBasis K P := by
  let e := b.indexEquiv (finBasis K V)
  exact ⟨b.reindex e, fun i => by simpa using h (e.symm i)⟩

lemma extractBasis {P : V → Prop} (h : Submodule.span K {x | P x} = ⊤) :
    HasBasis K P := by
  obtain ⟨b,sub,sp,li⟩ := exists_linearIndependent K {x | P x}
  apply reindex (Basis.mk li (by simp [sp,h]))
  intro i
  simpa using (show P (i : V) from sub i.property)

def Diag (T : End K V) := HasBasis K fun x => ∃ a : K, T x = a • x

def factors (s : Finset K) : K[X] := ∏ a ∈ s, (X - C a)

variable (T : End K V)

lemma minimal (h : Diag T) : ∃ s, minpoly K T = factors s := by
  classical
  obtain ⟨b,hb⟩ := h
  choose a ha using hb
  let s := univ.image a
  have kills : aeval T (factors s) = 0 := by
    apply b.ext
    intro i
    have d : X - C (a i) ∣ factors s :=
      dvd_prod_of_mem (fun t => X - C t) (mem_image_of_mem a (mem_univ i))
    rw [End.aeval_apply_of_mem_apply_eq_smul (ha i), show eval (a i) (factors s) = 0
      from dvd_iff_isRoot.mp d, zero_smul, LinearMap.zero_apply]
  have div := minpoly.dvd K T kills
  have rev : factors s ∣ minpoly K T := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ ne => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ne).isUnit
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    apply dvd_iff_isRoot.mpr
    have z := End.aeval_apply_of_mem_apply_eq_smul (p := minpoly K T) (ha i)
    rw [minpoly.aeval, LinearMap.zero_apply] at z
    exact (smul_eq_zero.mp z.symm).resolve_right (b.ne_zero i)
  exact ⟨s, eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral T))
    (monic_prod_X_sub_C _root_.id s) (associated_of_dvd_dvd div rev)⟩

omit [FiniteDimensional K V] in
lemma eigenPiece (a : K) (x : V) : x ∈ piece T (X - C a) ↔ T x = a • x := by
  simp [piece, Algebra.algebraMap_eq_smul_one, sub_eq_zero]

open scoped Classical in
omit [FiniteDimensional K V] in
lemma decompose (s : Finset K) (h : aeval T (factors s) = 0) :
    DirectSum.IsInternal (fun a : s => piece T (X - C (a : K))) := by
  have split := splitMany T (univ : Finset s) (fun a => X - C (a : K))
    (fun i j ne => isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (fun e => ne (Subtype.ext e))).isUnit)
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_iff_supIndep_univ.mpr split.2)
  rw [← sup_univ_eq_iSup, ← split.1, ker_eq_top]
  simpa [← s.prod_attach (fun a => X - C a), factors] using h

lemma joinPieces (s : Finset K) (h : aeval T (factors s) = 0) : Diag T := by
  classical
  have ds := decompose T s h
  let b := fun a : s => finBasis K (piece T (X - C (a : K)))
  apply reindex (ds.collectedBasis b)
  exact fun i => ⟨i.1, (eigenPiece T _ _).mp (ds.collectedBasis_mem b i)⟩

open scoped Classical in
lemma partition (s : Finset K) (hs : s.Nonempty) :
    ∑ i ∈ s, Lagrange.basis s _root_.id i = 1 := by
  have inj := Function.injective_id.injOn (s := (s : Set K))
  apply eq_of_degrees_lt_of_eval_index_eq s inj
  · apply lt_of_le_of_lt (degree_sum_le _ _)
    rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe #s)]
    intro i hi
    rw [Lagrange.degree_basis inj hi, Nat.cast_withBot, WithBot.coe_lt_coe]
    exact Nat.pred_lt hs.card_pos.ne'
  · simpa using hs.card_pos
  intro i hi
  rw [eval_finsetSum, eval_one, sum_eq_single_of_mem i hi, Lagrange.eval_basis_self inj hi]
  exact fun j _ ne => Lagrange.eval_basis_of_ne ne hi

open scoped Classical in
omit [FiniteDimensional K V] in
lemma projection (s : Finset K) (h : aeval T (factors s) = 0)
    (a : K) (ha : a ∈ s) (x : V) :
    T (aeval T (Lagrange.basis s _root_.id a) x) = a • aeval T (Lagrange.basis s _root_.id a) x := by
  apply (eigenPiece T _ _).mp
  rw [piece, mem_ker, ← mul_apply_eq_comp, ← map_mul]
  have d : factors s ∣ (X - C a) * Lagrange.basis s _root_.id a := by
    unfold factors
    rw [← mul_prod_erase _ (fun t => X - C t) ha]
    simp only [Lagrange.basis, Lagrange.basisDivisor, id_eq, prod_mul_distrib]
    refine ⟨∏ t ∈ s.erase a, C (a-t)⁻¹, ?_⟩
    ac_rfl
  obtain ⟨r,hr⟩ := d
  rw [hr, map_mul, h, zero_mul, LinearMap.zero_apply]

open scoped Classical in
omit [FiniteDimensional K V] in
lemma expansion (s : Finset K) (h : aeval T (factors s) = 0) (x : V) :
    ∑ a ∈ s, aeval T (Lagrange.basis s _root_.id a) x = x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [factors] using (DFunLike.congr_fun h x).symm
  rw [← LinearMap.sum_apply, ← map_sum, partition s hs, map_one, one_apply_eq_self]

lemma interpolate (s : Finset K) (h : aeval T (factors s) = 0) : Diag T := by
  classical
  apply extractBasis
  apply top_unique
  intro x _
  rw [← expansion T s h x]
  exact Submodule.sum_mem _ fun a ha =>
    Submodule.subset_span (show ∃ t : K, _ from ⟨a,projection T s h a ha x⟩)


def Criterion : Prop :=
  (Diag T ↔ ∃ s, minpoly K T = factors s) ∧
  (∀ s : Finset K, aeval T (factors s) = 0 → Diag T) ∧
  (Diag T → ∀ (U : Submodule K V) (hu : ∀ x ∈ U, T x ∈ U), Diag (T.restrict hu))

omit [FiniteDimensional K V] in
lemma passes (U : Submodule K V) (hu : ∀ x ∈ U, T x ∈ U) {p : K[X]}
    (h : aeval T p = 0) : aeval (T.restrict hu) p = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [restricted,h]
  rfl

/-- lin.operator.diagonalisable.proof-by-coprime-kernels -/
theorem byKernels : Criterion T := by
  refine ⟨⟨minimal T, ?_⟩, joinPieces T, ?_⟩
  · rintro ⟨s,hs⟩
    exact joinPieces T s (hs ▸ minpoly.aeval K T)
  · intro hd U hu
    obtain ⟨s,hs⟩ := minimal T hd
    exact joinPieces _ s (passes T U hu (hs ▸ minpoly.aeval K T))

/-- lin.operator.diagonalisable.proof-by-interpolation -/
theorem byInterpolation : Criterion T := by
  refine ⟨⟨minimal T, ?_⟩, interpolate T, ?_⟩
  · rintro ⟨s,hs⟩
    exact interpolate T s (hs ▸ minpoly.aeval K T)
  · intro hd U hu
    obtain ⟨s,hs⟩ := minimal T hd
    exact interpolate _ s (passes T U hu (hs ▸ minpoly.aeval K T))


omit [FiniteDimensional K V] in
lemma eigenPow {x : V} {a : K} (h : T x = a • x) (n : ℕ) :
    (T^n) x = a^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]

def shear (K : Type*) [Field K] : End K (K × K) where
  toFun x := (x.1 + x.2, x.2)
  map_add' x y := by simp; abel
  map_smul' a x := by simp [mul_add]

/-- x.lin.operator.cube.solution -/
theorem cube :
    ((1 : K) + 1 ≠ 0 → T^3 = T → Diag T ∧
      ∀ a : K, ∀ x : V, x ≠ 0 → T x = a • x → a = 0 ∨ a = 1 ∨ a = -1) ∧
    ((1 : K) + 1 = 0 → shear K ^ 3 = shear K ∧ ¬ Diag (shear K)) := by
  classical
  constructor
  · intro hn ht
    have ne : (1 : K) ≠ -1 := fun e => hn (eq_neg_iff_add_eq_zero.mp e)
    have fac : factors ({0,1,-1} : Finset K) = X^3 - X := by
      simp [factors, ne]
      ring
    refine ⟨joinPieces T {0,1,-1} (by rw [fac]; simp [ht]), ?_⟩
    intro a x hx he
    have eq := eigenPow T he 3
    rw [ht, he] at eq
    have z : a * (a-1) * (a+1) = 0 := by
      rw [show a*(a-1)*(a+1) = a^3-a by ring, sub_eq_zero]
      exact (smul_left_injective K hx eq).symm
    simpa [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc] using z
  · intro hc
    let u := shear K
    have sq : u^2 = 1 := by
      apply LinearMap.ext
      intro x
      have hh := congrArg (fun a : K => a*x.2) hc
      simp [add_mul] at hh
      simp [u, shear, pow_two, add_assoc, hh]
    refine ⟨show u^3 = u by rw [pow_succ,sq,one_mul], ?_⟩
    have nil : (u-1)^2 = 0 := by
      ext <;> simp [u, shear, pow_two]
    rintro ⟨b,hb⟩
    have eq : u = 1 := by
      apply b.ext
      intro i
      obtain ⟨a,ha⟩ := hb i
      have ev : (u-1) (b i) = (a-1) • b i := by simp [u,ha,sub_smul]
      have z := eigenPow _ ev 2
      rw [nil,LinearMap.zero_apply] at z
      have ea := (smul_eq_zero.mp z.symm).resolve_right (b.ne_zero i)
      have : a = 1 := sub_eq_zero.mp (by simpa using ea)
      simpa [u,this] using ha
    have bad := DFunLike.congr_fun eq (0,1)
    simp [u,shear] at bad
