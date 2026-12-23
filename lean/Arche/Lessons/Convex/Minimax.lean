import Mathlib
import Arche.Lessons.Convex.Duality
import Arche.Lessons.Convex.Cone

open Matrix Set
open scoped Pointwise
namespace Arche.Lessons.Convex.Minimax
open Arche.Lessons.Convex.Duality
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
noncomputable section

-- The set-valued simplex API supplies compactness in the ambient space.
set_option linter.deprecated false in
abbrev P (I : Type) [Fintype I] := stdSimplex ℝ I
omit [Nonempty I] in
lemma pureStrategy [DecidableEq I] (i : I) : Pi.single i 1 ∈ P I := by
  exact ⟨fun j => by simp [Pi.single_apply]; split <;> norm_num, by simp⟩

def lo (A : Matrix I J ℝ) (p : I → ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (Aᵀ *ᵥ p)
def hi (A : Matrix I J ℝ) (q : J → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (A *ᵥ q)

def Game (A : Matrix I J ℝ) : Prop :=
  ∃ v : ℝ, IsGreatest (lo A '' P I) v ∧ IsLeast (hi A '' P J) v ∧
    ∃ p ∈ P I, ∃ q ∈ P J, (∀ z ∈ P J, v ≤ p ⬝ᵥ (A *ᵥ z)) ∧
      ∀ z ∈ P I, z ⬝ᵥ (A *ᵥ q) ≤ v

omit [Nonempty I] in
lemma minimum (A : Matrix I J ℝ) (p : I → ℝ) :
    IsLeast ((fun q => p ⬝ᵥ (A *ᵥ q)) '' P J) (lo A p) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (Aᵀ *ᵥ p)
  constructor
  · refine ⟨Pi.single j 1, pureStrategy j, ?_⟩
    dsimp only
    rw [← dotProduct_transpose_mulVec, single_dotProduct, one_mul]
    exact hj.symm
  rintro _ ⟨q,hq,rfl⟩
  have h : lo A p • (1 : J → ℝ) ≤ Aᵀ *ᵥ p := fun i => by
    simpa only [lo,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using Finset.inf'_le (Aᵀ *ᵥ p) (Finset.mem_univ i)
  dsimp only
  rw [← dotProduct_transpose_mulVec]
  simpa only [dotProduct_smul, dotProduct_one, hq.2, smul_eq_mul, mul_one] using
    dotProduct_le_dotProduct_of_nonneg_left h (show 0 ≤ q from hq.1)

omit [Nonempty J] in
lemma maximum (A : Matrix I J ℝ) (q : J → ℝ) :
    IsGreatest ((fun p => p ⬝ᵥ (A *ᵥ q)) '' P I) (hi A q) := by
  classical
  obtain ⟨i,_,hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (A *ᵥ q)
  constructor
  · refine ⟨Pi.single i 1, pureStrategy i, ?_⟩
    dsimp only
    rw [single_dotProduct, one_mul]
    exact hi'.symm
  rintro _ ⟨p,hp,rfl⟩
  have h : A *ᵥ q ≤ hi A q • (1 : I → ℝ) := fun i => by
    simpa only [hi,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using Finset.le_sup' (A *ᵥ q) (Finset.mem_univ i)
  simpa only [dotProduct_smul, dotProduct_one, hp.2, smul_eq_mul, mul_one] using
    dotProduct_le_dotProduct_of_nonneg_left h (show 0 ≤ p from hp.1)

lemma saddle (A : Matrix I J ℝ) (p : I → ℝ) (q : J → ℝ) (v : ℝ)
    (hp : p ∈ P I) (hq : q ∈ P J)
    (l : ∀ z ∈ P J, v ≤ p ⬝ᵥ (A *ᵥ z)) (u : ∀ z ∈ P I, z ⬝ᵥ (A *ᵥ q) ≤ v) :
    Game A := by
  have a : ∀ z ∈ P I, lo A z ≤ v :=
    fun z hz => le_trans ((minimum A z).2 ⟨q,hq,rfl⟩) (u z hz)
  have b : ∀ z ∈ P J, v ≤ hi A z :=
    fun z hz => le_trans (l z hz) ((maximum A z).2 ⟨p,hp,rfl⟩)
  obtain ⟨r,hr,er⟩ := (minimum A p).1
  obtain ⟨s,hs,es⟩ := (maximum A q).1
  exact ⟨v, ⟨⟨p,hp,le_antisymm (a p hp) ((l r hr).trans_eq er)⟩,
    by rintro _ ⟨z,hz,rfl⟩; exact a z hz⟩,
    ⟨⟨q,hq,le_antisymm (es.symm.trans_le (u s hs)) (b q hq)⟩,
    by rintro _ ⟨z,hz,rfl⟩; exact b z hz⟩, p,hp,q,hq,l,u⟩

omit [Nonempty I] in
lemma normalize {x : I → ℝ} {w : ℝ} (hx : 0 ≤ x) (hw : 0 < w)
    (e : (1 : I → ℝ) ⬝ᵥ x = w) : w⁻¹ • x ∈ P I := by
  refine ⟨smul_nonneg (inv_pos.mpr hw).le hx, ?_⟩
  rw [← one_dotProduct, dotProduct_smul, e, smul_eq_mul, inv_mul_cancel₀ hw.ne']

/-- geo.convex.minimax.proof-by-duality -/
theorem byDuality (A : Matrix I J ℝ) : Game A := by
  obtain ⟨d,hd⟩ := (Set.finite_range fun ij : I × J => A ij.1 ij.2).bddBelow
  let s := 1 - d
  let B := Matrix.of fun i j => A i j + s
  have pos : ∀ i j, 1 ≤ B i j := by
    intro i j
    change 1 ≤ A i j + (1-d)
    linarith [show d ≤ A i j from hd ⟨(i,j),rfl⟩]
  have shift : ∀ p ∈ P I, ∀ q ∈ P J, p ⬝ᵥ (B *ᵥ q) = p ⬝ᵥ (A *ᵥ q) + s := by
    intro p hp q hq
    have e : B *ᵥ q = A *ᵥ q + s • (1 : I → ℝ) := by
      ext i
      simp [B, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2]
    rw [e, dotProduct_add, dotProduct_smul, dotProduct_one, hp.2, smul_eq_mul, mul_one]
  have hn : (X B 1).Nonempty := ⟨0,le_rfl,by rw [mulVec_zero]; exact zero_le_one⟩
  have hb : BddAbove (((1 : J → ℝ) ⬝ᵥ ·) '' X B 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    let i := Classical.arbitrary I
    exact (dotProduct_le_dotProduct_of_nonneg_right
      (show (1 : J → ℝ) ≤ B i from pos i) hx.1).trans (hx.2 i)
  obtain ⟨w,hx,hy⟩ := (duality B 1 1).2 hn hb
  obtain ⟨x,fx,ex⟩ := hx.1
  obtain ⟨y,fy,ey⟩ := hy.1
  have hw : 0 < w := by
    obtain ⟨r,hr⟩ := (Set.finite_range (B *ᵥ (1 : J → ℝ))).bddAbove
    obtain ⟨t,ht⟩ := exists_gt (max 0 r)
    obtain ⟨ht0,htr⟩ := max_lt_iff.mp ht
    have f : t⁻¹ • (1 : J → ℝ) ∈ X B 1 := by
      refine ⟨smul_nonneg (by positivity) zero_le_one, ?_⟩
      rw [mulVec_smul]
      intro i
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ ht0, Pi.one_apply, mul_one]
      exact (hr ⟨i,rfl⟩).trans htr.le
    apply lt_of_lt_of_le _ (hx.2 ⟨_,f,rfl⟩)
    dsimp only
    rw [dotProduct_smul, one_dotProduct_one, smul_eq_mul]
    positivity
  have hp := normalize fy.1 hw ey
  have hq := normalize fx.1 hw ex
  apply saddle A _ _ (w⁻¹-s) hp hq
  · intro z hz
    have k := dotProduct_le_dotProduct_of_nonneg_left fy.2 (show 0 ≤ z from hz.1)
    rw [dotProduct_one, hz.2, dotProduct_transpose_mulVec] at k
    rw [sub_le_iff_le_add, ← shift _ hp _ hz, smul_dotProduct, smul_eq_mul]
    exact le_mul_of_one_le_right (inv_pos.mpr hw).le k
  · intro z hz
    have k := dotProduct_le_dotProduct_of_nonneg_left fx.2 (show 0 ≤ z from hz.1)
    rw [dotProduct_one, hz.2] at k
    rw [le_sub_iff_add_le, ← shift _ hz _ hq, mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact mul_le_of_le_one_right (inv_pos.mpr hw).le k


set_option linter.deprecated false in
omit [Nonempty I] in
lemma compactP : IsCompact (P I) := isCompact_stdSimplex ℝ I

set_option linter.deprecated false in
omit [Nonempty I] in
lemma convexP : Convex ℝ (P I) := convex_stdSimplex ℝ I

-- The upward closure of the attainable loss vectors.
omit [Nonempty J] in
private lemma enforce (A : Matrix I J ℝ) (q : J → ℝ) (hq : q ∈ P J)
    (best : ∀ z ∈ P J, hi A q ≤ hi A z) (v : ℝ) (hv : v < hi A q) :
    ∃ u : I → ℝ, u ≠ 0 ∧ 0 ≤ u ∧ ∀ z ∈ P J, v * (∑ i, u i) < u ⬝ᵥ (A *ᵥ z) := by
  classical
  let K := A.mulVec '' P J + Ici (0 : I → ℝ)
  let a := v • (1 : I → ℝ)
  have hc : IsClosed K := isClosed_Ici.add_left_of_isCompact
    (compactP.image A.mulVecLin.continuous_of_finiteDimensional)
  have cv : Convex ℝ K := (convexP.linear_image A.mulVecLin).add (convex_Ici _)
  have mem : ∀ z ∈ P J, ∀ s : I → ℝ, 0 ≤ s → A *ᵥ z + s ∈ K :=
    fun z hz s hs => Set.add_mem_add ⟨z,hz,rfl⟩ (mem_Ici.mpr hs)
  have out : a ∉ K := by
    rintro ⟨_,⟨z,hz,rfl⟩,s,hs,e⟩
    apply hv.not_ge
    apply (best z hz).trans
    apply Finset.sup'_le
    intro i _
    have f := congrFun e i
    change (A *ᵥ z) i + s i = v * 1 at f
    linarith [show 0 ≤ s i from hs i]
  obtain ⟨w,hw,c,k⟩ := Cone.separate hc ⟨_,mem q hq 0 le_rfl⟩ cv out
  let u := -w
  have sep : ∀ z ∈ P J, ∀ s : I → ℝ, 0 ≤ s → u ⬝ᵥ a < u ⬝ᵥ (A *ᵥ z + s) := by
    intro z hz s hs
    obtain ⟨h,g⟩ := k _ (mem z hz s hs)
    unfold u
    rw [neg_dotProduct, neg_dotProduct]
    exact neg_lt_neg (h.trans g)
  have sign : 0 ≤ u := by
    intro i
    by_contra! h
    change u i < 0 at h
    obtain ⟨t,ht⟩ := exists_gt (max 0 ((u ⬝ᵥ (A *ᵥ q) - u ⬝ᵥ a) / (-u i)))
    obtain ⟨ht0,ht1⟩ := max_lt_iff.mp ht
    have big := (div_lt_iff₀ (neg_pos.mpr h)).mp ht1
    have f := sep q hq (Pi.single i t) (by
      intro j
      simp [Pi.single_apply]; split <;> simp [ht0.le])
    rw [dotProduct_add, dotProduct_single] at f
    linarith
  refine ⟨u,neg_ne_zero.mpr hw,sign,fun z hz => ?_⟩
  simpa only [a, dotProduct_smul, smul_eq_mul, dotProduct_one, add_zero] using sep z hz 0 le_rfl

/-- geo.convex.minimax.proof-by-separation -/
theorem bySeparation (A : Matrix I J ℝ) : Game A := by
  classical
  have cl : Continuous (lo A) := by
    unfold lo
    exact Continuous.finset_inf'_apply (f := fun j p => (Aᵀ *ᵥ p) j)
      _ fun j _ => (continuous_apply j).comp Aᵀ.mulVecLin.continuous_of_finiteDimensional
  have ch : Continuous (hi A) := by
    unfold hi
    exact Continuous.finset_sup'_apply (f := fun i q => (A *ᵥ q) i)
      _ fun i _ => (continuous_apply i).comp A.mulVecLin.continuous_of_finiteDimensional
  obtain ⟨p,hp,pl⟩ := compactP.exists_isMaxOn
    ⟨_,pureStrategy (Classical.arbitrary I)⟩ cl.continuousOn
  obtain ⟨q,hq,qh⟩ := compactP.exists_isMinOn
    ⟨_,pureStrategy (Classical.arbitrary J)⟩ ch.continuousOn
  have easy : lo A p ≤ hi A q :=
    le_trans ((minimum A p).2 ⟨q,hq,rfl⟩) ((maximum A q).2 ⟨p,hp,rfl⟩)
  have approach : ∀ v < hi A q, v < lo A p := by
    intro v hv
    obtain ⟨u,hu,sign,h⟩ := enforce A q hq (fun _ hz => qh hz) v hv
    have pos : 0 < ∑ i, u i := by
      obtain ⟨i,hi'⟩ := Function.ne_iff.mp hu
      exact Finset.sum_pos' (fun j _ => sign j) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (sign i) hi'.symm⟩
    have hs := normalize sign pos (one_dotProduct u)
    obtain ⟨z,hz,e⟩ := (minimum A ((∑ i, u i)⁻¹ • u)).1
    apply lt_of_lt_of_le _ (pl hs)
    rw [← e]
    dsimp only
    rw [smul_dotProduct, smul_eq_mul, lt_inv_mul_iff₀ pos, mul_comm]
    exact h z hz
  have eq : lo A p = hi A q := easy.eq_of_not_lt fun h => lt_irrefl _ (approach _ h)
  apply saddle A p q (lo A p) hp hq
  · exact fun z hz => (minimum A p).2 ⟨z,hz,rfl⟩
  · rw [eq]
    exact fun z hz => (maximum A q).2 ⟨z,hz,rfl⟩

end
end Arche.Lessons.Convex.Minimax
