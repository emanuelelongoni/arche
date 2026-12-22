import Mathlib
import Arche.Lessons.Operator.Coprime
import Arche.Lessons.Operator.Diagonal
import Arche.Lessons.Operator.Simultaneous
noncomputable section
open Polynomial Module LinearMap Finset
namespace Arche.Lessons.Operator.JordanChevalley
open Coprime Diagonal Simultaneous
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V] (T : End K V)

def Pair (p : End K V × End K V) :=
  T = p.1 + p.2 ∧ Commute p.1 p.2 ∧ Diag p.1 ∧ IsNilpotent p.2

-- Step 3, after the cross-commutations have been established.
lemma agree {D E N M : End K V} (hd : Diag D) (he : Diag E)
    (hn : IsNilpotent N) (hm : IsNilpotent M) (hc : Commute D E)
    (hmc : Commute M N) (eq : D + N = E + M) : E = D ∧ M = N := by
  have diff : D - E = M - N := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm M, eq]
  have nil : IsNilpotent (D-E) := diff.symm ▸ hmc.isNilpotent_sub hm hn
  let F : Bool → End K V := fun i => if i then D else E
  have diag (i) : Diag (F i) := by cases i; exact he; exact hd
  have comm (i j) : Commute (F i) (F j) := by
    cases i <;> cases j
    · exact Commute.refl _
    · exact hc.symm
    · exact hc
    · exact Commute.refl _
  obtain ⟨b,hb⟩ := (byDimension F diag).mp comm
  obtain ⟨m,hpow⟩ := nil
  have zero : D-E = 0 := by
    apply b.ext
    intro i
    obtain ⟨a,ha⟩ := hb i true
    obtain ⟨c,hc'⟩ := hb i false
    change D (b i) = a • b i at ha
    change E (b i) = c • b i at hc'
    have ev : (D-E) (b i) = (a-c) • b i := by rw [LinearMap.sub_apply,ha,hc',sub_smul]
    have z := eigenPow _ ev m
    rw [hpow,LinearMap.zero_apply] at z
    have d : IsNilpotent (a-c) := ⟨m,(smul_eq_zero.mp z.symm).resolve_right (b.ne_zero i)⟩
    rw [ev,d.eq_zero,zero_smul,LinearMap.zero_apply]
  exact ⟨(sub_eq_zero.mp zero).symm,sub_eq_zero.mp (diff.symm.trans zero)⟩

variable {ι : Type*} [Fintype ι]

lemma construct (a : ι → K) (e : ι → ℕ)
    (h : aeval T (∏ i, (X - C (a i)) ^ e i) = 0)
    (hin : Function.Injective a) :
    (∃! p, Pair T p) ∧ ∃ d : K[X], Pair T (aeval T d, aeval T (X-d)) := by
  classical
  let q := fun i => (X - C (a i)) ^ e i
  let U := fun i => piece T (q i)
  have cop (i j : ι) (ne : i ≠ j) : IsCoprime (q i) (q j) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hin.ne ne)).isUnit).pow
  have split := splitMany T univ q cop
  have full : univ.sup U = ⊤ := split.1.symm.trans (ker_eq_top.mpr h)
  have ds : DirectSum.IsInternal U :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_iff_supIndep_univ.mpr split.2) ((sup_univ_eq_iSup U).symm.trans full)
  let L := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) ds
  let D : End K V := (DirectSum.toModule K ι V (fun i => a i • (U i).subtype)).comp
    L.symm.toLinearMap
  have scalar (i) (x : V) (hx : x ∈ U i) : D x = a i • x := by
    have eq : L.symm x = DirectSum.lof K ι (fun j => ↥(U j)) i ⟨x,hx⟩ := by
      apply L.injective
      rw [L.apply_symm_apply]
      exact (DirectSum.coeLinearMap_lof U i ⟨x,hx⟩).symm
    unfold D
    rw [comp_apply,LinearEquiv.coe_coe,eq,DirectSum.toModule_lof]
    rfl
  let b := fun i => finBasis K (U i)
  let B := ds.collectedBasis b
  have mem (k) : B k ∈ U k.1 := ds.collectedBasis_mem b k
  have hd : Diag D := reindex B fun k => ⟨a k.1,scalar _ _ (mem k)⟩
  let N := T - D
  have action (i) (n : ℕ) (x : V) (hx : x ∈ U i) :
      (N^n) x = (aeval T (X - C (a i)) ^ n) x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have nx : N x = aeval T (X - C (a i)) x := by
        simp [N,scalar i x hx,Algebra.algebraMap_eq_smul_one]
      have inv : N x ∈ U i := by
        change T x - D x ∈ U i
        rw [scalar i x hx]
        exact (U i).sub_mem (stable T (q i) x hx) ((U i).smul_mem _ hx)
      rw [pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,ih _ inv,nx]
  have hn : IsNilpotent N := by
    refine ⟨univ.sup e,B.ext fun k => ?_⟩
    have kill : (N ^ e k.1) (B k) = 0 := by
      rw [action _ _ _ (mem k), ← map_pow]
      exact mem k
    obtain ⟨n,hs⟩ := Nat.exists_eq_add_of_le (le_sup (f := e) (mem_univ k.1))
    rw [hs,add_comm,pow_add,mul_apply_eq_comp,kill,map_zero,LinearMap.zero_apply]
  have central (S : End K V) (hs : Commute S T) : Commute S D := by
    apply B.ext
    intro k
    have inv : S (B k) ∈ U k.1 := by
      change aeval T (q k.1) (S (B k)) = 0
      rw [← mul_apply_eq_comp, ← (polyComm T hs _).eq,mul_apply_eq_comp,
        show aeval T (q k.1) (B k) = 0 from mem k,map_zero]
    rw [mul_apply_eq_comp,mul_apply_eq_comp,scalar _ _ (mem k),map_smul,scalar _ _ inv]
  have dt := (central T (Commute.refl T)).symm
  have dn : Commute D N := dt.sub_right (Commute.refl D)
  have valid : Pair T (D,N) := ⟨(add_sub_cancel _ _).symm,dn,hd,hn⟩
  refine ⟨⟨(D,N),valid,?_⟩,?_⟩
  case refine_2 =>
    obtain ⟨d,hd'⟩ := prescribe q (fun i => C (a i)) cop
    have poly : aeval T d = D := by
      apply B.ext
      intro k
      rw [residue T (hd' k.1) _ (mem k), scalar _ _ (mem k)]
      simp [Algebra.algebraMap_eq_smul_one]
    refine ⟨d,?_⟩
    rw [map_sub,aeval_X,poly]
    exact valid
  rintro ⟨E,M⟩ ⟨ht,hem,he,hm⟩
  change T = E + M at ht
  have et : Commute E T := ht.symm ▸ (Commute.refl E).add_right hem
  have ed := central E et
  have mt : Commute M T := ht.symm ▸ hem.symm.add_right (Commute.refl M)
  have md : Commute M D := by
    rw [show M = T-E by rw [ht,add_sub_cancel_left]]
    exact dt.symm.sub_left ed
  have mn : Commute M N := mt.sub_right md
  have same := agree hd he hn hm ed.symm mn (by rw [← ht]; exact add_sub_cancel _ _)
  exact Prod.ext same.1 same.2

/-- lin.operator.jordan-chevalley.proof -/
theorem decomposition (hs : (minpoly K T).Splits) : (∃! p, Pair T p) ∧ ∃ d : K[X], Pair T (aeval T d, aeval T (X-d)) := by
  classical
  let r := (minpoly K T).roots
  have fact : minpoly K T = ∏ a : r.toFinset, (X - C (a : K)) ^ r.count (a : K) := by
    calc
      _ = _ := hs.eq_prod_roots_of_monic (minpoly.monic (Algebra.IsIntegral.isIntegral T))
      _ = _ := Finset.prod_multiset_map_count r (fun x => X - C x)
      _ = _ := (Finset.prod_coe_sort r.toFinset (fun x => (X - C x) ^ r.count x)).symm
  exact construct T (fun a : r.toFinset => (a : K)) (fun a => r.count (a : K))
    (by rw [← fact,minpoly.aeval]) Subtype.val_injective
