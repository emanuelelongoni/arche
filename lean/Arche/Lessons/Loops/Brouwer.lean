import Mathlib
import Arche.Lessons.Loops.Degree
import Arche.Lessons.Loops.ThreeColours
noncomputable section
namespace Arche.Lessons.Loops.Brouwer
open Degree ThreeColours Filter Topology
abbrev T := {x : C3 → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
instance : CompactSpace T := by
  change CompactSpace ↥{x : C3 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : C3 → ℝ)) (b := 1))
  · exact (isClosed_le (continuous_const (y := (0 : C3 → ℝ))) continuous_id).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply (A := fun _ : C3 => ℝ) i) continuous_const)
  · intro x hx
    refine ⟨hx.1,fun i => ?_⟩
    exact (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2.le
def S := {z : ℂ | -1/3 ≤ z.re ∧ -1/3 ≤ z.im ∧ z.re + z.im ≤ 1/3}
def proj (x : T) : ℂ := ⟨x.val 0 - 1/3,x.val 1 - 1/3⟩
@[fun_prop] lemma cp : Continuous proj := by
  have E : proj = fun x : T => ((x.val 0 - 1/3 : ℝ) : ℂ) + ((x.val 1 - 1/3 : ℝ) : ℂ)*Complex.I := by
    funext x; apply Complex.ext <;> simp [proj]
  rw [E]
  have h (i : C3) : Continuous (fun x : T => ((x.val i - 1/3 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (((continuous_apply i).comp continuous_subtypeVal).sub continuous_const)
  exact (h 0).add ((h 1).mul continuous_const)
lemma total (x : T) : x.val 0 + x.val 1 + x.val 2 = 1 := by
  simpa [add_assoc,C3,Fin.sum_univ_succ] using x.property.2
lemma inside (x : T) : proj x ∈ S := by
  unfold S proj
  simp only [Set.mem_ofPred_eq]
  have := total x
  have a := x.property.1 0
  have b := x.property.1 1
  have d := x.property.1 2
  exact ⟨by linarith, by linarith, by linarith⟩
def back (z : S) : T := ⟨![z.val.re+1/3,z.val.im+1/3,1/3-z.val.re-z.val.im],by
  obtain ⟨a,b,c⟩ := z.property
  constructor
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [C3, Fin.sum_univ_succ]; ring⟩
def chart : T ≃ₜ S where
  toFun x := ⟨proj x,inside x⟩
  invFun := back
  left_inv x := by
    apply Subtype.ext
    funext i
    have := total x
    fin_cases i <;> simp [back,proj]; linarith
  right_inv z := by apply Subtype.ext; apply Complex.ext <;> simp [proj,back]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

def radial : Disc ≃ₜ T := by
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    obtain ⟨u,v,w⟩ := hx
    obtain ⟨p,q,r⟩ := hy
    simp only [S, Set.mem_ofPred_eq, Complex.add_re,Complex.add_im,Complex.smul_re, Complex.smul_im,smul_eq_mul]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left u ha,mul_le_mul_of_nonneg_left p hb],
      by nlinarith [mul_le_mul_of_nonneg_left v ha,mul_le_mul_of_nonneg_left q hb],
      by nlinarith [mul_le_mul_of_nonneg_left w ha,mul_le_mul_of_nonneg_left r hb]⟩
  have hn : S ∈ 𝓝 0 := by
    have A := Complex.continuous_re.continuousAt (x := (0:ℂ))
    have B := Complex.continuous_im.continuousAt (x := (0:ℂ))
    filter_upwards [A.eventually (Ioi_mem_nhds (show (-1:ℝ)/3 < (0:ℂ).re by norm_num)),
      B.eventually (Ioi_mem_nhds (show (-1:ℝ)/3 < (0:ℂ).im by norm_num)),
      (A.add B).eventually (Iio_mem_nhds (show (0:ℂ).re + (0:ℂ).im < 1/3 by norm_num))]
      with z a b d using ⟨le_of_lt a,le_of_lt b,le_of_lt d⟩
  have hk : IsCompact S := by
    rw [← show Set.range proj = S from Set.ext fun z => ⟨by rintro ⟨x,rfl⟩; exact inside x,
      fun hz => ⟨back ⟨z,hz⟩,congrArg Subtype.val (chart.apply_symm_apply ⟨z,hz⟩)⟩⟩]
    exact isCompact_range (by fun_prop)
  let D := Metric.closedBall (0:ℂ) 1
  have dc := convex_closedBall (0:ℂ) (1:ℝ)
  have dn := Metric.closedBall_mem_nhds (0:ℂ) zero_lt_one
  have db := NormedSpace.isVonNBounded_of_isBounded ℝ (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1))
  have sb := NormedSpace.isVonNBounded_of_isBounded ℝ hk.isBounded
  let g := gaugeRescaleHomeomorph D S dc dn db hc hn sb
  have im : g '' D = S := by
    simpa only [Metric.isClosed_closedBall.closure_eq,hk.isClosed.closure_eq] using
      image_gaugeRescaleHomeomorph_closure dc dn db hc hn sb
  exact (Homeomorph.setCongr (show {z : ℂ | ‖z‖ ≤ 1} = D by ext; simp [D])).trans
    ((g.image D).trans ((Homeomorph.setCongr im).trans chart.symm))

def point (n i j : ℕ) : T :=
  if h : i ≤ j ∧ j ≤ n ∧ 0 < n then
    ⟨![((j:ℝ)-i)/n,(i:ℝ)/n,((n:ℝ)-j)/n],by
      have u : (i:ℝ) ≤ j := by exact_mod_cast h.1
      have v : (j:ℝ) ≤ n := by exact_mod_cast h.2.1
      have w : (0:ℝ) < n := by exact_mod_cast h.2.2
      constructor
      · intro k
        fin_cases k <;> simp <;> positivity
      · simp [C3,Fin.sum_univ_succ]; field_simp; ring⟩
  else back ⟨0,by norm_num [S]⟩

lemma nearby {n i j a b d e : ℕ} (hn : 0 < n)
    (h : a ≤ b ∧ b ≤ n ∧ i ≤ a ∧ a ≤ i+1 ∧ j ≤ b ∧ b ≤ j+1)
    (g : d ≤ e ∧ e ≤ n ∧ i ≤ d ∧ d ≤ i+1 ∧ j ≤ e ∧ e ≤ j+1) (k : C3) :
    (point n a b).val k - (point n d e).val k ≤ 2/(n:ℝ) := by
  have A : (a:ℝ) ≤ d+1 := by exact_mod_cast (show a ≤ d+1 by omega)
  have D : (d:ℝ) ≤ a+1 := by exact_mod_cast (show d ≤ a+1 by omega)
  have B : (b:ℝ) ≤ e+1 := by exact_mod_cast (show b ≤ e+1 by omega)
  have E : (e:ℝ) ≤ b+1 := by exact_mod_cast (show e ≤ b+1 by omega)
  simp only [point,dite_eq_left (show a ≤ b ∧ b ≤ n ∧ 0 < n from ⟨h.1,h.2.1,hn⟩),
    dite_eq_left (show d ≤ e ∧ e ≤ n ∧ 0 < n from ⟨g.1,g.2.1,hn⟩)]
  fin_cases k <;> simp <;> rw [← add_div] <;> apply div_le_div_of_nonneg_right _ (by positivity) <;> linarith

lemma equal {x y : T} (h : ∀ i, x.val i ≤ y.val i) : x = y := by
  apply Subtype.ext
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp
    (x.property.2.trans y.property.2.symm) i (Finset.mem_univ _)

lemma triangle (f : C(T,T)) : ∃ x, f x = x := by
  by_contra! no
  have move (x : T) : ∃ i, (f x).val i < x.val i := by
    by_contra! H
    exact no x (equal H).symm
  choose col hc using move
  have positive (x : T) : 0 < x.val (col x) := lt_of_le_of_lt ((f x).property.1 _) (hc x)
  have pick (n : ℕ) (hn : 0 < n) : ∃ p : C3 → T, (∀ k, col (p k) = k) ∧
      ∀ k l m, (p k).val m - (p l).val m ≤ 2/(n:ℝ) := by
    let c := fun a b => col (point n a b)
    have nz (i j k) (h : (point n i j).val k = 0) : c i j ≠ k := by
      intro e
      have := positive (point n i j)
      unfold c at e
      rw [e,h] at this
      exact lt_irrefl _ this
    have H := parity c n hn
      (fun j hj => nz 0 j 1 (by simp [point,hj,hn]))
      (fun j hj => nz j j 0 (by simp [point,hj,hn]))
      (fun i hi => nz i n 2 (by simp [point,hi,hn]))
    obtain ⟨i,j,h⟩ := mesh c n H
    choose a b hab using h
    have bounds (k) : a k ≤ b k ∧ b k ≤ n ∧ i ≤ a k ∧ a k ≤ i+1 ∧ j ≤ b k ∧ b k ≤ j+1 := by
      obtain ⟨A,B,C,D,E,F,_⟩ := hab k
      exact ⟨A,B,C,D,E,F⟩
    exact ⟨fun k => point n (a k) (b k),fun k => (hab k).2.2.2.2.2.2,
      fun k l => nearby hn (bounds k) (bounds l)⟩
  choose p hp hd using fun n => pick (n+1) (by omega)
  obtain ⟨x,φ,hφ,hx⟩ := CompactSpace.tendsto_subseq (fun n => p n 0)
  have small : Tendsto (fun n => 2/((↑(φ n + 1)):ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop).const_mul 2
  have lim (k) : Tendsto (fun n => p (φ n) k) atTop (𝓝 x) := by
    rw [tendsto_subtype_rng,tendsto_pi_nhds] at hx ⊢
    intro m
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using (hx m).sub small)
      (by simpa only [add_zero] using (hx m).add small)
    · intro n
      exact sub_le_comm.mp (hd (φ n) 0 k m)
    · intro n
      exact sub_le_iff_le_add'.mp (hd (φ n) k 0 m)
  apply no x
  apply equal
  intro k
  have L := (f.continuous.tendsto x).comp (lim k)
  have P := lim k
  rw [tendsto_subtype_rng,tendsto_pi_nhds] at L P
  apply le_of_tendsto_of_tendsto (L k) (P k)
  exact Eventually.of_forall fun n => by
    have := hc (p (φ n) k)
    rw [hp] at this
    exact this.le

/-- top.loops.brouwer.proof-by-coloured-triangles -/
theorem coloured (f : C(Disc,Disc)) : ∃ z, f z = z := by
  obtain ⟨x,h⟩ := triangle ⟨fun x => radial (f (radial.symm x)),by fun_prop⟩
  exact ⟨radial.symm x,radial.injective (h.trans (radial.apply_symm_apply x).symm)⟩
end Arche.Lessons.Loops.Brouwer





