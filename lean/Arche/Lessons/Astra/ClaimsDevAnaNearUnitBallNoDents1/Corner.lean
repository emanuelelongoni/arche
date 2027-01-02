import Arche.Lessons.Astra.ClaimsDevAnaNearUnitBallNoDents1.Comparison
import Arche.Lessons.First.W5Near.NormMetric
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaNearUnitBallNoDents1.Corner
open Arche.Lessons.First.W5Near.NormMetric
abbrev E := ℝ × ℝ
abbrev Form := E →ₗ[ℝ] ℝ
variable (S : Finset E) (N : E → ℝ)

/-- Closed sectors between consecutive corner rays cover the plane.
U,V are coordinates in the two bounding vectors of the sector.
The last condition is the value on the segment joining them. -/
def Polygon : Prop :=
  ∀ x : E, ∃ p ∈ S, ∃ q ∈ S, ∃ U V : Form,
    U p = 1 ∧ V p = 0 ∧ U q = 0 ∧ V q = 1 ∧
    (∀ y, y = U y • p + V y • q) ∧ 0 ≤ U x ∧ 0 ≤ V x ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 → N (a • p + b • q) = 1

variable (hom : ∀ (t : ℝ) p, N (t • p) = |t| * N p)
def OnEdge (p q : E) := ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → N (a • p + b • q) = a+b

include hom in
lemma cone (p q : E)
    (edge : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 → N (a • p + b • q) = 1) :
    OnEdge N p q := by
  intro a b ha hb
  rcases (add_nonneg ha hb).eq_or_lt with hz | hz
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    simpa [ea,eb] using hom 0 p
  have he := edge (a/(a+b)) (b/(a+b)) (by positivity) (by positivity)
    (by rw [← add_div,div_self hz.ne'])
  have ht := hom (a+b) ((a/(a+b)) • p + (b/(a+b)) • q)
  rw [he,abs_of_pos hz,mul_one,smul_add,smul_smul,smul_smul,
    mul_div_cancel₀ _ hz.ne',mul_div_cancel₀ _ hz.ne'] at ht
  exact ht

include hom in
lemma cover (poly : Polygon S N) (x : E) :
    ∃ p ∈ S, ∃ q ∈ S, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • p + b • q ∧ OnEdge N p q := by
  obtain ⟨p,hp,q,hq,U,V,-,-,-,-,d,hu,hv,e⟩ := poly x
  exact ⟨p,hp,q,hq,U x,V x,hu,hv,d x,cone N hom p q e⟩

/-- Cut a sector at U=0. A bound on the negative side needs only
the negative corners and the cut itself. -/
lemma cut (U L : Form) (axis : ∀ x, U x = 0 → L x ≤ N x)
    (p q : E) (e : OnEdge N p q) (hp : L p ≤ 1) (up : U p < 0)
    (hq : U q < 0 → L q ≤ 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (neg : a * U p + b * U q < 0) : a * L p + b * L q ≤ a+b := by
  rcases lt_or_ge (U q) 0 with uq | uq
  · linarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left (hq uq) hb]
  have z := axis (U q • p + (-U p) • q) (by simp [mul_comm])
  rw [e _ _ uq (by linarith),map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at z
  apply le_of_mul_le_mul_left _ (neg_pos.mpr up)
  linarith only [mul_le_mul_of_nonneg_left z hb,
    mul_nonneg (neg_nonneg.mpr neg.le) (sub_nonneg.mpr hp)]

variable (poly : Polygon S N) (unit : ∀ p ∈ S, N p = 1)
    (test : ∀ p ∈ S, ∀ q ∈ S, N (p+q) ≤ 2)

include hom poly in
lemma half (U L : Form) (axis : ∀ x, U x = 0 → L x ≤ N x)
    (bd : ∀ p ∈ S, U p < 0 → L p ≤ 1) (x : E) (hx : U x < 0) : L x ≤ N x := by
  obtain ⟨p,hp,q,hq,a,b,ha,hb,rfl,e⟩ := cover S N hom poly x
  simp only [map_add,map_smul,smul_eq_mul,e a b ha hb] at hx ⊢
  rcases lt_or_ge (U p) 0 with up | up
  · exact cut N U L axis p q e (bd p hp up) up (bd q hq) a b ha hb hx
  have uq : U q < 0 := by
    by_contra! h
    linarith [mul_nonneg ha up,mul_nonneg hb h]
  have eq : OnEdge N q p := fun i j hi hj => by rw [add_comm,e _ _ hj hi,add_comm]
  rw [add_comm,add_comm a b]
  exact cut N U L axis q p eq (bd q hq uq) uq (bd p hp) b a hb ha (by linarith)


/- If U+V exceeds 1 at some corner with U negative, tilt the form
until it just supports all negative corners. Adding the U-axis
corner to a touching corner then contradicts the pair test. -/
include hom poly test in
lemma negative (U V : Form) (p : E) (hp : p ∈ S) (up : U p = 1) (vp : V p = 0)
    (axis : ∀ x, U x = 0 → V x ≤ N x)
    (sector : ∀ x, 0 ≤ U x → 0 ≤ V x → U x + V x ≤ N x)
    (z : E) (hz : z ∈ S) (uz : U z < 0) : U z + V z ≤ 1 := by
  by_contra! bad
  let A := S.filter fun y => U y < 0
  let f (y : E) := (U y + V y - 1) / (-U y)
  have za : z ∈ A := Finset.mem_filter.mpr ⟨hz,uz⟩
  obtain ⟨w,hw,mx⟩ := Finset.exists_max_image A f ⟨z,za⟩
  obtain ⟨ws,uw⟩ := Finset.mem_filter.mp hw
  have pos : 0 < f w := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) (mx z za)
  let L : Form := U + V + f w • U
  have val (y) : L y = U y + V y + f w * U y := rfl
  have touch : L w = 1 := by
    rw [val]
    have h : f w * (-U w) = U w + V w - 1 := div_mul_cancel₀ _ (by linarith)
    linarith
  have bd (y) (hy : y ∈ S) (uy : U y < 0) : L y ≤ 1 := by
    have h := (div_le_iff₀ (neg_pos.mpr uy)).mp (mx y (Finset.mem_filter.mpr ⟨hy,uy⟩))
    rw [val]
    linarith
  have ax (y) (h : U y = 0) : L y ≤ N y := by simpa [val,h] using axis y h
  have top := test w ws p hp
  rcases lt_or_ge (U (w+p)) 0 with hn | hn
  · have h := half S N hom poly U L ax bd _ hn
    rw [map_add,touch,val p,up,vp] at h
    linarith
  · rw [val] at touch
    have lt := mul_neg_of_pos_of_neg pos uw
    have hv : 0 ≤ V (w+p) := by rw [map_add,vp]; linarith
    have h := sector _ hn hv
    rw [map_add,map_add,up,vp] at h
    linarith

include hom poly test unit in
lemma support (x : E) : ∃ L : Form, L x = N x ∧ ∀ y, L y ≤ N y := by
  obtain ⟨p,hp,q,hq,U,V,up,vp,uq,vq,d,ux,vx,e⟩ := poly x
  have pos (y) (u : 0 ≤ U y) (v : 0 ≤ V y) : U y + V y = N y :=
    (cone N hom p q e _ _ u v).symm.trans (congrArg N (d y).symm)
  have au (y) (h : U y = 0) : V y ≤ N y := by
    have H := congrArg N (d y)
    rw [h,zero_smul,zero_add,hom,unit _ hq,mul_one] at H
    exact (le_abs_self _).trans H.ge
  have av (y) (h : V y = 0) : U y ≤ N y := by
    have H := congrArg N (d y)
    rw [h,zero_smul,add_zero,hom,unit _ hp,mul_one] at H
    exact (le_abs_self _).trans H.ge
  have bd (z) (hz : z ∈ S) : U z + V z ≤ 1 := by
    rcases lt_or_ge (U z) 0 with hu | hu
    · exact negative S N hom poly test U V p hp up vp au
        (fun y u v => (pos y u v).le) z hz hu
    rcases lt_or_ge (V z) 0 with hv | hv
    · rw [add_comm]
      exact negative S N hom poly test V U q hq vq uq av
        (fun y v u => (add_comm _ _).trans_le (pos y u v).le) z hz hv
    exact ((pos z hu hv).trans (unit _ hz)).le
  refine ⟨U+V,pos x ux vx,fun y => ?_⟩
  obtain ⟨r,hr,s,hs,a,b,ha,hb,rfl,ed⟩ := cover S N hom poly y
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ed _ _ ha hb,
    LinearMap.add_apply,LinearMap.add_apply]
  linarith [mul_le_mul_of_nonneg_left (bd r hr) ha,mul_le_mul_of_nonneg_left (bd s hs) hb]

include hom poly unit in
theorem certificate :
    (IsNorm ℝ N ↔ ∀ p ∈ S, ∀ q ∈ S, N (p+q) ≤ 2) ∧
    (IsNorm ℝ N → Comparison.Sharp S N) := by
  have rep (x : E) : ∃ p ∈ S, ∃ q ∈ S, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ x = a • p + b • q ∧ N x = a+b := by
    obtain ⟨p,hp,q,hq,a,b,ha,hb,rfl,e⟩ := cover S N hom poly x
    exact ⟨p,hp,q,hq,a,b,ha,hb,rfl,e _ _ ha hb⟩
  refine ⟨⟨?_,?_⟩,fun h => Comparison.sharp S N unit hom h.add_le rep⟩
  · intro h p hp q hq
    linarith [h.add_le p q,unit p hp,unit q hq]
  intro ht
  refine ⟨?_,?_,hom,?_⟩
  · intro x
    obtain ⟨_,_,_,_,a,b,ha,hb,_,h⟩ := rep x
    linarith
  · intro x hx
    obtain ⟨p,_,q,_,a,b,ha,hb,d,h⟩ := rep x
    rw [d,show a = 0 by linarith,show b = 0 by linarith]
    simp
  · intro x y
    obtain ⟨L,hL,h⟩ := support S N hom poly unit ht (x+y)
    rw [← hL,map_add]
    exact add_le_add (h x) (h y)

end Arche.Lessons.Astra.ClaimsDevAnaNearUnitBallNoDents1.Corner
