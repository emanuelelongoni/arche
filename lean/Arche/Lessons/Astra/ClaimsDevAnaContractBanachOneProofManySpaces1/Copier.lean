import Arche.Developments.OneProof.Pictures
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open Set TopologicalSpace Arche.Developments.OneProof.Pictures
namespace Arche.Lessons.Astra.ClaimsDevAnaContractBanachOneProofManySpaces1.Copier
noncomputable section
variable (a : Fin 3 → Plane)

def S (i : Fin 3) (x : Plane) := (1/2:ℝ) • x + a i

lemma short : Shorten (1/2) (S a) := by
  intro i x y
  rw [dist_eq_norm,dist_eq_norm,S,S,add_sub_add_right_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by norm_num)]

abbrev T := Arche.Developments.OneProof.Pictures.round (S a) (short a)

lemma inside (K : Picture) (hk : T a K = K) (C : Set Plane) (hc : IsCompact C)
    (hne : C.Nonempty) (hin : copies (S a) C ⊆ C) : (K : Set Plane) ⊆ C := by
  obtain ⟨-,ne,co,fix⟩ := nested (short a).continuous hc hne hin
  let L : Picture := ⟨⟨_,co⟩,ne⟩
  have e : K = L := round_unique (by norm_num) (by norm_num) (short a) hk
    (NonemptyCompacts.ext fix)
  rw [e]
  intro x hx
  exact mem_iInter.mp (show x ∈ ⋂ n, (copies (S a))^[n] C from hx) 0

lemma diameter (x y : Plane) (hx : x ∈ sheet) (hy : y ∈ sheet) : dist x y ≤ Real.sqrt 2 := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
  have h (i : Fin 2) : (x i - y i)^2 ≤ (1:ℝ)^2 :=
    sq_le_sq' (by linarith [(hx i).1,(hy i).2]) (by linarith [(hx i).2,(hy i).1])
  linarith [h 0,h 1]

def corners := range fun i => (2:ℝ) • a i

lemma line (h : Collinear ℝ (range a)) : Collinear ℝ (convexHull ℝ (corners a)) := by
  unfold Collinear
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr
  obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mp h
  refine ⟨(2:ℝ) • p,(2:ℝ) • v,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨r,hr⟩ := hv _ (mem_range_self i)
  exact ⟨r,by dsimp only; rw [hr,vadd_eq_add,vadd_eq_add,smul_add,smul_comm (2:ℝ) r]⟩

theorem certificate (ha : ∀ i j, a i j ∈ Icc (0:ℝ) (1/2)) :
    (∀ Y : Set Plane, Y.Nonempty → IsClosed Y → Y ⊆ sheet →
      (copies (S a) Y).Nonempty ∧ IsClosed (copies (S a) Y) ∧ copies (S a) Y ⊆ sheet) ∧
    (∃! K : Picture, copies (S a) K = (K : Set Plane)) ∧
    ∀ K : Picture, copies (S a) K = (K : Set Plane) →
      (K : Set Plane) ⊆ sheet ∧ (K : Set Plane) ⊆ convexHull ℝ (corners a) ∧
      ((∀ i, a i = a 0) → (K : Set Plane) = {(2:ℝ) • a 0}) ∧
      (Collinear ℝ (range a) → Collinear ℝ (K : Set Plane)) ∧
      ∀ Y : Picture, (Y : Set Plane) ⊆ sheet → ∀ n : ℕ,
        dist ((T a)^[n] Y) K ≤ (1/2:ℝ)^n * dist Y K ∧
        (1/2:ℝ)^n * dist Y K ≤ (1/2:ℝ)^n * Real.sqrt 2 := by
  have inv : copies (S a) sheet ⊆ sheet := by
    intro z hz
    obtain ⟨i,x,hx,rfl⟩ := mem_copies.mp hz
    intro j
    simp [S]
    constructor <;> linarith [(hx j).1,(hx j).2,(ha i j).1,(ha i j).2]
  refine ⟨?_,?_,?_⟩
  · intro Y hn hc hy
    let P : Picture := ⟨⟨Y,isCompact_sheet.of_isClosed_subset hc hy⟩,hn⟩
    exact ⟨(T a P).nonempty,(T a P).isCompact.isClosed,(copies_mono _ hy).trans inv⟩
  · obtain ⟨K,hk⟩ := exists_fixed (by norm_num) (by norm_num) (short a)
    exact ⟨K,congrArg (fun P : Picture => (P : Set Plane)) hk,fun L hl =>
      round_unique (by norm_num) (by norm_num) (short a) (NonemptyCompacts.ext hl) hk⟩
  intro K hK
  have hk : T a K = K := NonemptyCompacts.ext hK
  have ks := inside a K hk sheet isCompact_sheet nonempty_sheet inv
  have vertex (i) : (2:ℝ) • a i ∈ convexHull ℝ (corners a) :=
    subset_convexHull ℝ _ (mem_range_self i)
  have kh : (K : Set Plane) ⊆ convexHull ℝ (corners a) := by
    apply inside a K hk _ ((Set.finite_range _).isCompact_convexHull ℝ) ⟨_,vertex 0⟩
    intro z hz
    obtain ⟨i,x,hx,rfl⟩ := mem_copies.mp hz
    have hm := convex_convexHull ℝ _ hx (vertex i) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa [S,smul_smul] using hm
  refine ⟨ks,kh,?_,fun h => (line a h).subset kh,?_⟩
  · intro he
    have sub : (K : Set Plane) ⊆ {(2:ℝ) • a 0} := by
      refine kh.trans (convexHull_min ?_ (convex_singleton _))
      rintro _ ⟨i,rfl⟩
      dsimp only
      rw [he i]
      exact mem_singleton _
    obtain ⟨x,hx⟩ := K.nonempty
    exact Subset.antisymm sub (singleton_subset_iff.mpr ((mem_singleton_iff.mp (sub hx)) ▸ hx))
  intro Y hy n
  have h := dist_iterate_le (by norm_num) (short a) Y K n
  rw [Function.iterate_fixed hk] at h
  refine ⟨h,mul_le_mul_of_nonneg_left ((isLeast_dist Y K).2 ⟨Real.sqrt_nonneg _,?_,?_⟩)
    (by positivity)⟩
  · obtain ⟨y,hyy⟩ := K.nonempty
    exact fun x hx => ⟨y,hyy,diameter x y (hy hx) (ks hyy)⟩
  · obtain ⟨x,hxx⟩ := Y.nonempty
    exact fun y hy' => ⟨x,hxx,diameter y x (ks hy') (hy hxx)⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaContractBanachOneProofManySpaces1.Copier
