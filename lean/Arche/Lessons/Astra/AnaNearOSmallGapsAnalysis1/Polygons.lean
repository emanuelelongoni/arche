import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Cut

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Polygons
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

open Angles Chains

/-!
For a convex hull containing 0 in its interior, normalize each ray by
the gauge. No polygon formula for the length is assumed.
-/

variable {n i j : ℕ} {t : ℕ → ℝ} {p : ℕ → ℂ} {N : ℂ → ℝ}

def border (n : ℕ) (p : ℕ → ℂ) := Shared.unit (gauge (hull n p))

lemma hconv (n) (p) : Convex ℝ (hull n p) := convex_convexHull ℝ _

lemma at_zero (P : Polygon n t p) : hull n p ∈ 𝓝 (0:ℂ) :=
  mem_interior_iff_mem_nhds.mp P.inside

lemma positive (P : Polygon n t p) {z : ℂ} (nz : z ≠ 0) : 0 < gauge (hull n p) z :=
  (gauge_pos (absorbent_nhds_zero (at_zero P)) ((hull_compact n p).isVonNBounded ℝ)).mpr nz

lemma radial (P : Polygon n t p) : Radial (border n p) where
  cont := (((continuous_gauge (hconv n p) (at_zero P)).comp dir_cont).inv₀
    (fun s => (positive P (dir_ne s)).ne')).smul dir_cont
  period s := by rw [border,Shared.unit,Shared.unit,dir_per]
  ray s := ⟨_,inv_pos.mpr (positive P (dir_ne s)),rfl⟩

lemma one (P : Polygon n t p) (a : ℝ) : gauge (hull n p) (border n p a) = 1 := by
  have pos := positive P (dir_ne a)
  rw [border,Shared.unit,gauge_smul_of_nonneg (inv_nonneg.mpr pos.le),smul_eq_mul,inv_mul_cancel₀ pos.ne']

lemma vertex (P : Polygon n t p) (hi : i ≤ n) : gauge (hull n p) (p i) = 1 :=
  (gauge_eq_one_iff_mem_frontier (hconv n p) (at_zero P)).mpr
    ⟨subset_closure (hull_mem p hi),P.boundary i hi⟩

lemma covers (P : Polygon n t p) {a : ℝ} {x : ℂ} (hx : Ray a x) (mem : x ∈ hull n p) :
    Cut.Covers (border n p) a x := by
  let G := gauge (hull n p)
  have f : border n p a = (G x)⁻¹ • x := by
    obtain ⟨r,hr,rfl⟩ := hx
    dsimp only [border,Shared.unit,G]
    rw [gauge_smul_of_nonneg hr.le,smul_eq_mul,smul_smul,mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hr.ne',mul_one]
  exact ⟨_,(one_le_inv₀ (positive P hx.ne)).mpr (gauge_le_one_of_mem mem),f⟩

lemma at_vertex (P : Polygon n t p) (hi : i ≤ n) : border n p (t i) = p i := by
  obtain ⟨r,hr,e⟩ := covers P (P.ray i hi) (hull_mem p hi)
  have q := one P (t i)
  rw [e,gauge_smul_of_nonneg (zero_le_one.trans hr),smul_eq_mul,vertex P hi,mul_one] at q
  rw [e,q,one_smul]

lemma outside_gap (P : Polygon n t p) (hi : i < n) (hj : j ≤ n) :
    t (i+1)-2*π ≤ t j ∧ t j ≤ t i+2*π ∧ (t j ≤ t i ∨ t (i+1) ≤ t j) := by
  have x (k : ℕ) (hk : k ≤ n) := P.mono (Nat.zero_le n) hk (Nat.zero_le k)
  have y (k : ℕ) (hk : k ≤ n) := P.mono hk (mem_Iic.mpr le_rfl) hk
  refine ⟨by linarith [y (i+1) hi, x j hj, P.last],
    by linarith [x i hi.le, y j hj, P.last], ?_⟩
  rcases le_or_gt j i with e|e
  · exact Or.inl (P.mono hj hi.le e)
  · exact Or.inr (P.mono hi hj e)

/-- A gap of at least π would put the entire hull in a half-plane
through 0, contradicting the interior point condition. -/
lemma gap (P : Polygon n t p) (hi : i < n) : t (i+1) < t i+π := by
  by_contra! h
  let u := p i
  let L : ℂ →ₗ[ℝ] ℝ := {
    toFun := det u
    map_add' := by intros; simp only [det, Complex.add_re, Complex.add_im]; ring
    map_smul' := by intros; simp only [det_right,RingHom.id_apply, smul_eq_mul] }
  have le (k : ℕ) (hk : k ≤ n) : L (p k) ≤ 0 := by
    obtain ⟨lo,up,z⟩ := outside_gap P hi hk
    change det (p i) (p k) ≤ 0
    rcases z with e|e
    · rw [swap]
      exact neg_nonpos.mpr (nonneg (P.ray k hk) (P.ray i hi.le) e (by linarith))
    · exact later (P.ray i hi.le) (P.ray k hk) (h.trans e) up
  let w := border n p (t i+π/2)
  have mem : w ∈ hull n p := by
    have := (gauge_eq_one_iff_mem_frontier (hconv n p) (at_zero P)).mp
      (one P (t i+π/2))
    exact (hull_compact n p).isClosed.closure_subset this.1
  have posi : 0 < L w := pos (P.ray i hi.le) ((radial P).ray _)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  exact posi.not_ge (lin_hull L le mem)

/-- A vertex outside the open angular gap has a nonpositive coordinate.
If its two coordinates added to more than one, the other endpoint
would have gauge strictly less than one. -/
lemma coord_bound (P : Polygon n t p) {x y z : ℂ}
    (hx : gauge (hull n p) x = 1) (hy : gauge (hull n p) y = 1)
    (hz : gauge (hull n p) z = 1) {s r : ℝ} (e : s • x + r • y = z) (hs : s ≤ 0) :
    s + r ≤ 1 := by
  by_contra! big
  have hr : 0 ≤ r := by linarith
  have eq : r • y = z + (-s) • x := by rw [← e,neg_smul]; abel
  have w := gauge_add_le (hconv n p) (absorbent_nhds_zero (at_zero P)) z ((-s) • x)
  rw [← eq, gauge_smul_of_nonneg hr, gauge_smul_of_nonneg (neg_nonneg.mpr hs),
    smul_eq_mul, smul_eq_mul, hx,hy,hz] at w
  linarith

def line (x y : ℂ) : ℂ →ₗ[ℝ] ℝ := first x y + second x y

lemma side (P : Polygon n t p) (hi : i < n) (lt : t i < t (i+1)) :
    let L := line (p i) (p (i+1))
    L (p i) = 1 ∧ L (p (i+1)) = 1 ∧ ∀ j ≤ n, L (p j) ≤ 1 := by
  have a := P.ray i hi.le
  have b := P.ray (i+1) hi
  have d := pos a b lt (gap P hi)
  obtain ⟨xx,xy,yx,yy⟩ := values d.ne'
  simp only [line, LinearMap.add_apply, xx, xy, yx, yy, zero_add, add_zero, true_and]
  intro j hj
  obtain ⟨l,u,out⟩ := outside_gap P hi hj
  have e := basis d.ne' (p j)
  rcases exterior a b (P.ray j hj) lt l u out with f|g
  · exact coord_bound P (vertex P hi.le) (vertex P hi) (vertex P hj) e
      (div_nonpos_of_nonpos_of_nonneg f d.le)
  · rw [add_comm]
    exact coord_bound P (vertex P hi) (vertex P hi.le) (vertex P hj)
      ((add_comm _ _).trans e) (div_nonpos_of_nonpos_of_nonneg g d.le)

lemma edge_line (P : Polygon n t p) (hi : i < n) (lt : t i < t (i+1))
    (a : ℝ) (ha : a ∈ Icc (t i) (t (i+1))) :
    line (p i) (p (i+1)) (border n p a) = 1 := by
  let z := border n p a
  have hz : z ∈ hull n p := by
    have := (gauge_eq_one_iff_mem_frontier (hconv n p) (at_zero P)).mp (one P a)
    exact (hull_compact n p).isClosed.closure_subset this.1
  refine le_antisymm (lin_hull _ (side P hi lt).2.2 hz) ?_
  have x := P.ray i hi.le
  have y := P.ray (i+1) hi
  obtain ⟨l,r⟩ := cone x y ((radial P).ray a) lt (gap P hi) ha.1 ha.2
  have u := gauge_add_le (hconv n p) (absorbent_nhds_zero (at_zero P))
    (first (p i) (p (i+1)) z • p i) (second (p i) (p (i+1)) z • p (i+1))
  rw [basis (pos x y lt (gap P hi)).ne',gauge_smul_of_nonneg l,gauge_smul_of_nonneg r,
    smul_eq_mul,smul_eq_mul,vertex P hi.le,vertex P hi,mul_one,mul_one] at u
  exact (one P a).symm.le.trans u

lemma cost_edge (h : IsNorm ℝ N) (P : Polygon n t p) (hi : i < n) :
    let X := border n p
    Cost N X (t i) (t (i+1)) (N (X (t (i+1))-X (t i))) := by
  dsimp only
  rcases (P.mono hi.le hi i.le_succ).eq_or_lt with e|lt
  · rw [e,sub_self,h.zero]
    exact singleton h _ _
  let X := border n p
  refine ⟨fun a => N (X a-X (t i)),?_,by dsimp only [X]; rw [sub_self,h.zero,sub_zero]⟩
  intro s u hs su hu
  have ray := (radial P).ray
  have f := edge_line P hi lt
  have seg := one_side (ray (t i)) (ray u) (ray s) (hu.trans_lt (gap P hi)) hs su
    _ (f _ ⟨le_rfl,lt.le⟩) (f _ ⟨hs.trans su,hu⟩) (f _ ⟨hs,su.trans hu⟩)
  exact le_sub_iff_add_le'.mpr (Angles.through h seg).le

lemma bound (h : IsNorm ℝ N) (P : Polygon n t p) :
    Bound N (border n p) (travel N n p) := by
  have h' := of_edges h (radial P).period P.toTurn (fun _ => cost_edge h P)
  have e : travel N n (border n p ∘ t) = travel N n p := by
    apply Finset.sum_congr rfl
    intro i hi
    have x := Finset.mem_range.mp hi
    simp only [Function.comp_apply, at_vertex P (i := i+1) x,at_vertex P x.le]
  rwa [e] at h'

lemma bracket {d : ℝ} (l : t 0 ≤ d) (r : d < t n) :
    ∃ i < n, t i ≤ d ∧ d < t (i+1) := by
  induction n with
  | zero => exact (r.not_ge l).elim
  | succ n ih =>
    rcases lt_or_ge d (t n) with e|e
    · obtain ⟨i,hi,z⟩ := ih e
      exact ⟨i,hi.trans n.lt_succ_self,z⟩
    · exact ⟨n,n.lt_succ_self,e,r⟩

lemma support (P : Polygon n t p) (j : ℕ) (hj : j ≤ n) :
    ∃ L : ℂ →ₗ[ℝ] ℝ, L (p j) = 1 ∧ ∀ k ≤ n, L (p k) ≤ 1 := by
  have pick (k : ℕ) (hk : k ≤ n) (hne : t k < t n) :
      ∃ L : ℂ →ₗ[ℝ] ℝ, L (p k) = 1 ∧ ∀ m ≤ n, L (p m) ≤ 1 := by
    obtain ⟨i,hi,lo,up⟩ := bracket (P.mono (Nat.zero_le n) hk k.zero_le) hne
    refine ⟨_,?_,(side P hi (lo.trans_lt up)).2.2⟩
    rw [← at_vertex P hk]
    exact edge_line P hi (lo.trans_lt up) _ ⟨lo,up.le⟩
  rcases (P.mono hj (mem_Iic.mpr le_rfl) hj).eq_or_lt with e|e
  · have eq : p j = p 0 := by rw [← at_vertex P hj,e,at_vertex P le_rfl,P.closed]
    rw [eq]
    exact pick 0 (Nat.zero_le _) (by linarith [P.last,Real.pi_pos])
  · exact pick j hj e

/-- Step 1, using any interior point of the smaller polygon as origin. -/
theorem mono (h : IsNorm ℝ N) {m : ℕ} {u : ℕ → ℝ} {q : ℕ → ℂ}
    (R : Polygon n t p) (Q : Polygon m u q) (sub : hull n p ⊆ hull m q) :
    travel N n p ≤ travel N m q :=
  Cut.compare h (radial Q) (bound h Q) R.toTurn
    (fun i hi => covers Q (R.ray i hi) (sub (hull_mem p hi))) (support R)

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Polygons
