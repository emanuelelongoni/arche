import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Chains
import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Angles

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Cut
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

open Chains

/-!
Cut the region bounded by X with the half-plane L ≤ 1. In each direction
keep the nearer of the old boundary and the line. Between successive
intersections the removed boundary is replaced by one straight chord.
-/

def clip (L : ℂ →ₗ[ℝ] ℝ) (X : ℝ → ℂ) (t : ℝ) : ℂ :=
  (max 1 (L (X t)))⁻¹ • X t

variable {X : ℝ → ℂ} {L : ℂ →ₗ[ℝ] ℝ} {a b s t l r : ℝ} {N : ℂ → ℝ} {F : ℝ → ℝ}

lemma kept (h : L (X t) ≤ 1) : clip L X t = X t := by
  rw [clip, max_eq_left h, inv_one, one_smul]

lemma on_line (h : 1 ≤ L (X t)) : L (clip L X t) = 1 := by
  rw [clip, max_eq_right h, map_smul, smul_eq_mul, inv_mul_cancel₀ (by linarith)]

lemma radial (hX : Radial X) (L : ℂ →ₗ[ℝ] ℝ) : Radial (clip L X) := by
  have p (t : ℝ) : 0 < max 1 (L (X t)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨?_,fun t => ?_,fun t => (hX.ray t).smul (inv_pos.mpr (p t))⟩
  · have c := L.continuous_of_finiteDimensional.comp hX.cont
    exact ((continuous_const.max c).inv₀ (fun t => (p t).ne')).smul hX.cont
  · rw [clip, clip, hX.period t]

lemma straight (h : IsNorm ℝ N) (hX : Radial X)
    (out : ∀ u ∈ Icc l r, 1 ≤ L (X u)) (m : s ∈ Icc l r) :
    N (clip L X s - clip L X l) + N (clip L X r - clip L X s) =
      N (clip L X r - clip L X l) := by
  have ray := (radial hX L).ray
  apply Angles.through h
  exact Angles.one_side (ray l) (ray r) (ray s) (Angles.narrow hX L out)
    m.1 m.2 L (on_line (out l ⟨le_rfl, m.1.trans m.2⟩))
      (on_line (out r ⟨m.1.trans m.2,le_rfl⟩)) (on_line (out s m))

def Last (L : ℂ →ₗ[ℝ] ℝ) (X : ℝ → ℂ) (a t l : ℝ) : Prop :=
  IsGreatest (Icc a t ∩ {u | L (X u) ≤ 1}) l

lemma Last.out (hX : Radial X) (last : Last L X a t l) (lt : l < t) :
    ∀ u ∈ Icc l t, 1 ≤ L (X u) := by
  have p (u : ℝ) (ul : l < u) (ut : u ≤ t) : 1 < L (X u) :=
    lt_of_not_ge fun k => ul.not_ge (last.2 ⟨⟨last.1.1.1.trans ul.le,ut⟩,k⟩)
  have lc := L.continuous_of_finiteDimensional.comp hX.cont
  have pl : 1 ≤ L (X l) := by
    obtain ⟨x,hx,h⟩ := intermediate_value_Icc lt.le lc.continuousOn ⟨last.1.2,(p t lt le_rfl).le⟩
    have e := le_antisymm (last.2 ⟨⟨last.1.1.1.trans hx.1,hx.2⟩,h.le⟩) hx.1
    exact e ▸ h.ge
  rintro u ⟨hu,ut⟩
  rcases hu.eq_or_lt with rfl|e
  · exact pl
  · exact (p u e ut).le

lemma next_crossing (hX : Radial X) (sr : s ≤ r) (es : 1 < L (X s)) (er : L (X r) ≤ 1) :
    ∃ j ∈ Icc s r, L (X j) ≤ 1 ∧ ∀ u ∈ Icc s j, 1 ≤ L (X u) := by
  have c := L.continuous_of_finiteDimensional.comp hX.cont
  obtain ⟨j,⟨⟨sj,jr⟩,ej⟩,low⟩ := (isCompact_Icc.inter_right
    (isClosed_le c continuous_const)).exists_isLeast
      (show (Icc s r ∩ {u | L (X u) ≤ 1}).Nonempty from ⟨r,⟨sr,le_rfl⟩,er⟩)
  refine ⟨j,⟨sj,jr⟩,ej,?_⟩
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' sj c.continuousOn ⟨ej,es.le⟩
  have e := le_antisymm hx.2 (low ⟨⟨hx.1,hx.2.trans jr⟩,h.le⟩)
  rintro u ⟨su,uj⟩
  rcases uj.eq_or_lt with rfl|lt
  · exact e ▸ h.ge
  · exact le_of_not_gt fun k => lt.not_ge (low ⟨⟨su,lt.le.trans jr⟩,k.le⟩)

/-- Compare the chord through the clipped point to the old path up to
any subsequent retained point. Use the first return to the line. -/
lemma bridge (h : IsNorm ℝ N) (hX : Radial X) (c : Controls N X F a b)
    (prev : Last L X a s l) (sr : s ≤ r) (rb : r ≤ b) (er : L (X r) ≤ 1) :
    N (clip L X s - X l) + N (X r - clip L X s) ≤ F r - F l := by
  have al := prev.1.1.1
  have ls := prev.1.1.2
  have el : L (X l) ≤ 1 := prev.1.2
  rcases ls.eq_or_lt with e|lt
  · subst l
    rw [kept el,sub_self,h.zero,zero_add]
    exact c s r al sr rb
  have left := prev.out hX lt
  have es : 1 < L (X s) := lt_of_not_ge fun k => lt.not_ge
    (prev.2 ⟨⟨al.trans ls,le_rfl⟩,k⟩)
  obtain ⟨j,⟨sj,jr⟩,ej,right⟩ := next_crossing hX sr es er
  have arc : ∀ u ∈ Icc l j, 1 ≤ L (X u) := by
    intro u hu
    rcases le_total u s with e|e
    · exact left u ⟨hu.1,e⟩
    · exact right u ⟨e,hu.2⟩
  have eq := straight h hX arc ⟨ls,sj⟩
  rw [kept el, kept ej] at eq
  have lj := ls.trans sj
  linarith only [eq,tri h (clip L X s) (X j) (X r), c l j al lj (jr.trans rb),
    c j r (al.trans lj) jr rb]

/-- On each removed arc, restart the old cumulative bound at the
previous intersection and add distance measured along the new chord. -/
lemma cost (h : IsNorm ℝ N) (hX : Radial X) (ab : a ≤ b) (ha : L (X a) ≤ 1)
    (hb : L (X b) ≤ 1) {K : ℝ} (old : Cost N X a b K) : Cost N (clip L X) a b K := by
  obtain ⟨G,c,k⟩ := old
  have closed : IsClosed {u | L (X u) ≤ 1} :=
    isClosed_le (L.continuous_of_finiteDimensional.comp hX.cont) continuous_const
  have last : ∀ t : ℝ, ∃ l, a ≤ t → Last L X a t l := by
    intro t
    by_cases at' : a ≤ t
    · obtain ⟨l,hl⟩ := (isCompact_Icc.inter_right closed).exists_isGreatest
        (show (Icc a t ∩ {u | L (X u) ≤ 1}).Nonempty from ⟨a,⟨le_rfl,at'⟩,ha⟩)
      exact ⟨l,fun _ => hl⟩
    · exact ⟨a,fun e => (at' e).elim⟩
  choose p hp using last
  let H := fun t => G (p t) + N (clip L X t - X (p t))
  have keep (t : ℝ) (e : a ≤ t) (u : L (X t) ≤ 1) : H t = G t := by
    have eq := le_antisymm (hp t e).1.1.2 ((hp t e).2 ⟨⟨e,le_rfl⟩,u⟩)
    dsimp only [H]
    rw [eq,kept u,sub_self,h.zero,add_zero]
  refine ⟨H,?_,by rw [keep a le_rfl ha,keep b ab hb]; exact k⟩
  intro s t as' st tb
  have ps := hp s as'
  have pt := hp t (as'.trans st)
  have ls := ps.1.1.2
  have rt := pt.1.1.2
  have er : L (X (p t)) ≤ 1 := pt.1.2
  dsimp only [H]
  rcases le_total s (p t) with sr|rs
  · have u := bridge h hX c ps sr (rt.trans tb) er
    linarith only [u,tri h (clip L X s) (X (p t)) (clip L X t)]
  have eq : p s = p t :=
    le_antisymm (pt.2 ⟨⟨ps.1.1.1,ls.trans st⟩,ps.1.2⟩)
      (ps.2 ⟨⟨pt.1.1.1,rs⟩,pt.1.2⟩)
  rw [eq]
  rcases rt.eq_or_lt with e|lt
  · have u := le_antisymm st (e.ge.trans rs)
    rw [u,sub_self,h.zero,sub_self]
  have line := straight h hX (pt.out hX lt) ⟨rs,st⟩
  rw [kept er] at line
  linarith only [line]

/-- A line cut cannot increase the perimeter. Start at a retained point
and afterwards allow any starting angle again. -/
theorem shorter (h : IsNorm ℝ N) (hX : Radial X) (L : ℂ →ₗ[ℝ] ℝ)
    {K : ℝ} (old : Bound N X K) : Bound N (clip L X) K := by
  have good : ∃ t, L (X t) ≤ 1 := by
    by_contra! e
    have q := Angles.narrow (a := 0) (b := π) hX L (fun t _ => (e t).le)
    linarith
  obtain ⟨t,ht⟩ := good
  refine from_start (a := t) h (radial hX L).period
    (cost h hX (by linarith [Real.pi_pos]) ht ?_ (old t))
  rw [hX.period t]
  exact ht

def Covers (X : ℝ → ℂ) (t : ℝ) (x : ℂ) := ∃ r : ℝ, 1 ≤ r ∧ X t = r • x

lemma Covers.cut {x : ℂ} (cv : Covers X t x) (le : L x ≤ 1) : Covers (clip L X) t x := by
  obtain ⟨r,hr,e⟩ := cv
  have p : 0 < max 1 (L (X t)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have w : max 1 (L (X t)) ≤ r := by
    refine max_le hr ?_
    rw [e,map_smul,smul_eq_mul]
    exact mul_le_of_le_one_right (by linarith) le
  refine ⟨(max 1 (L (X t)))⁻¹ * r, (one_le_inv_mul₀ p).mpr w, ?_⟩
  rw [clip,mul_smul,← e]

lemma Covers.touch {x : ℂ} (cv : Covers X t x) (eq : L x = 1) : clip L X t = x := by
  obtain ⟨r,hr,e⟩ := cv
  rw [clip,e,map_smul,smul_eq_mul,eq,mul_one,max_eq_right hr,smul_smul,
    inv_mul_cancel₀ (by linarith), one_smul]

/-- Cut successively along supporting lines of the inner polygon.
Keep every inner vertex covered and fix the ones already reached. -/
theorem compare (h : IsNorm ℝ N) {K : ℝ} (hX : Radial X) (old : Bound N X K)
    {n : ℕ} {t : ℕ → ℝ} {p : ℕ → ℂ} (ord : Turn n t)
    (cv : ∀ i ≤ n, Covers X (t i) (p i))
    (support : ∀ i ≤ n, ∃ L : ℂ →ₗ[ℝ] ℝ, L (p i) = 1 ∧ ∀ j ≤ n, L (p j) ≤ 1) :
    travel N n p ≤ K := by
  have partials (m : ℕ) (hm : m ≤ n+1) :
      ∃ Y, Radial Y ∧ Bound N Y K ∧ (∀ i ≤ n, Covers Y (t i) (p i)) ∧
        ∀ i < m, Y (t i) = p i := by
    induction m with
    | zero => exact ⟨X,hX,old,cv,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ m ih =>
      obtain ⟨Y,hY,b,c,fixed⟩ := ih (by omega)
      have mn : m ≤ n := by omega
      obtain ⟨L,eq,le⟩ := support m mn
      refine ⟨clip L Y,radial hY L,shorter h hY L b,fun i hi => (c i hi).cut (le i hi),?_⟩
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|e
      · exact (c i mn).touch eq
      · have keep : L (Y (t i)) ≤ 1 := by rw [fixed i e]; exact le _ (e.le.trans mn)
        exact (kept keep).trans (fixed i e)
  obtain ⟨Y,_,b,_,e⟩ := partials (n+1) le_rfl
  refine le_trans (le_of_eq ?_) (sum_le b ord)
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  simp only [Function.comp_apply,e (i+1) (by omega),e i (by omega)]

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Cut
