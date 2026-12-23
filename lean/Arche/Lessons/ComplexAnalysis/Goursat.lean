import Mathlib
import Arche.Lessons.ComplexAnalysis.Primitive
namespace Arche.Lessons.ComplexAnalysis.Goursat
open Primitive Filter Metric Set MeasureTheory
open scoped Topology
noncomputable section

def mid (x y : ℂ) := (x+y)/2

lemma splitSeg {f : ℂ → ℂ} {x y : ℂ} (h : ContinuousOn f (segment ℝ x y))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    seg f x (AffineMap.lineMap x y t) + seg f (AffineMap.lineMap x y t) y = seg f x y := by
  let L := fun u : ℝ => AffineMap.lineMap x y u
  have reparam (a b : ℝ) : seg f (L a) (L b) = (∫ u in a..b, f (L u)) * (y-x) := by
    have e (u : ℝ) : AffineMap.lineMap (L a) (L b) u = L ((b-a)*u+a) := by
      simp [L, AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    have d : L b - L a = ((b-a : ℝ):ℂ)*(y-x) := by
      simp [L, AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    have q := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun u => f (L u)) (b-a) a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, Complex.real_smul] at q
    simp only [seg, e, d, ← q]
    ring
  have C : ContinuousOn (fun u => f (L u)) (Icc 0 1) := by
    refine h.comp (show ContinuousOn L _ by unfold L; fun_prop) ?_
    rw [segment_eq_image_lineMap]
    exact mapsTo_image _ _
  have E := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := 0) (b := t) (c := 1)
    (C.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    (C.mono (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1)).intervalIntegrable
  have A := reparam 0 t
  have B := reparam t 1
  simp only [L, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at A B
  rw [A, B, ← add_mul, E]
  rfl

structure Tri where
  x : ℂ
  y : ℂ
  z : ℂ

namespace Tri
variable (T : Tri)

def K := convexHull ℝ ({T.x,T.y,T.z} : Set ℂ)
def J (f : ℂ → ℂ) := seg f T.x T.y + seg f T.y T.z + seg f T.z T.x
def P := dist T.x T.y + dist T.y T.z + dist T.z T.x
def A : Tri := ⟨T.x, mid T.x T.y, mid T.z T.x⟩
def B : Tri := ⟨mid T.x T.y,T.y,mid T.y T.z⟩
def C : Tri := ⟨mid T.z T.x,mid T.y T.z,T.z⟩
def D : Tri := ⟨mid T.y T.z,mid T.z T.x,mid T.x T.y⟩
lemma cv : Convex ℝ T.K := convex_convexHull _ _
lemma cp : IsCompact T.K := (by simp : ({T.x,T.y,T.z} : Set ℂ).Finite).isCompact_convexHull ℝ
lemma vx : T.x ∈ T.K := subset_convexHull ℝ _ (by simp)
lemma vy : T.y ∈ T.K := subset_convexHull ℝ _ (by simp)
lemma vz : T.z ∈ T.K := subset_convexHull ℝ _ (by simp)
lemma pos : 0 ≤ T.P := by unfold P; positivity
lemma diam : Metric.diam T.K ≤ T.P := by
  rw [K, convexHull_diam]
  apply diam_le_of_forall_dist_le T.pos
  simp only [mem_insert_iff, mem_singleton_iff]
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) <;>
    simp only [P, dist_self] <;> grind [dist_comm, dist_nonneg]

lemma half {x y : ℂ} (hx : x ∈ T.K) (hy : y ∈ T.K) : mid x y ∈ T.K := by
  convert T.cv.lineMap_mem hx hy (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num) using 1
  simp [mid, AffineMap.lineMap_apply_module, Complex.real_smul]; ring

lemma children {S : Tri} (h : S = T.A ∨ S = T.B ∨ S = T.C ∨ S = T.D) :
    S.K ⊆ T.K ∧ S.P = T.P / 2 := by
  have xy := T.half T.vx T.vy
  have yz := T.half T.vy T.vz
  have zx := T.half T.vz T.vx
  have e (x y : ℂ) : dist x (mid x y) = dist x y / 2 := by
    rw [dist_eq_norm, dist_eq_norm, show x - mid x y = (x-y)/2 by unfold mid; ring,
      norm_div, Complex.norm_ofNat]
  have g (x y : ℂ) : dist (mid x y) y = dist x y / 2 := by
    rw [dist_eq_norm, dist_eq_norm, show mid x y - y = (x-y)/2 by unfold mid; ring,
      norm_div, Complex.norm_ofNat]
  have k (x y z : ℂ) : dist (mid x y) (mid y z) = dist z x / 2 := by
    rw [dist_comm z, dist_eq_norm, dist_eq_norm,
      show mid x y - mid y z = (x-z)/2 by unfold mid; ring, norm_div, Complex.norm_ofNat]
  have l (x y z : ℂ) : dist (mid y z) (mid x y) = dist z x / 2 := by
    rw [dist_comm, k]
  rcases h with rfl|rfl|rfl|rfl <;> constructor
  all_goals try
    apply convexHull_min _ T.cv
    simp only [A,B,C,D,insert_subset_iff,singleton_subset_iff]
    exact ⟨by first | assumption | exact T.vx, by first | assumption | exact T.vy,
      by first | assumption | exact T.vz⟩
  all_goals simp only [P,A,B,C,D,e,g,k,l]; ring

lemma split {f : ℂ → ℂ} (h : ContinuousOn f T.K) :
    T.J f = T.A.J f + T.B.J f + T.C.J f + T.D.J f := by
  have e {x y : ℂ} (hx : x ∈ T.K) (hy : y ∈ T.K) :
      seg f x (mid x y) + seg f (mid x y) y = seg f x y := by
    have m : mid x y = AffineMap.lineMap x y (1/2:ℝ) := by
      simp [mid, AffineMap.lineMap_apply_module, Complex.real_smul]; ring
    rw [m]
    exact splitSeg (h.mono (T.cv.segment_subset hx hy)) (by constructor <;> norm_num)
  simp only [J,A,B,C,D]
  rw [← e T.vx T.vy, ← e T.vy T.vz, ← e T.vz T.vx,
    reverseSeg f (mid T.x T.y) (mid T.z T.x),
    reverseSeg f (mid T.y T.z) (mid T.x T.y),
    reverseSeg f (mid T.z T.x) (mid T.y T.z)]
  ring

lemma estimate {f : ℂ → ℂ} {m : ℝ} (h : ∀ w ∈ T.K, ‖f w‖ ≤ m) :
    ‖T.J f‖ ≤ m*T.P := by
  have b {x y : ℂ} (hx : x ∈ T.K) (hy : y ∈ T.K) : ‖seg f x y‖ ≤ m*dist x y := by
    rw [seg, norm_mul, dist_comm, dist_eq_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => f (AffineMap.lineMap x y t)) (a := 0) (b := 1) (C := m)
      (fun t ht => h _ (T.cv.lineMap_mem hx hy (by
        rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le,ht.2⟩)))
  rw [P, mul_add, mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (b T.vx T.vy) (b T.vy T.vz))) (b T.vz T.vx))

lemma subtractLinear {f : ℂ → ℂ} (hc : ContinuousOn f T.K) (a b : ℂ) :
    T.J (fun w => f w - (a+w*b)) = T.J f := by
  let F := fun w : ℂ => a*w+w^2*b/2
  have edge {x y : ℂ} (hx : x ∈ T.K) (hy : y ∈ T.K) :
      seg (fun w => f w - (a+w*b)) x y = seg f x y - (F y-F x) := by
    let L := fun t : ℝ => AffineMap.lineMap x y t
    have cl : Continuous L := by unfold L; fun_prop
    have cf : ContinuousOn (fun t => f (L t)) (uIcc 0 1) := by
      apply hc.comp cl.continuousOn
      rw [uIcc_of_le zero_le_one]
      exact fun _ ht => T.cv.lineMap_mem hx hy ht
    have cg : Continuous (fun t => a+L t*b) := by fun_prop
    have v : ∀ t : ℝ, HasDerivAt L (y-x) t := by
      intro t
      have E : L = fun t : ℝ => x+(t:ℂ)*(y-x) := by
        ext1 u
        simp [L,AffineMap.lineMap_apply_module,Complex.real_smul]; ring
      rw [E]
      simpa using (((hasDerivAt_id' (t:ℂ)).mul_const (y-x)).const_add x).comp_ofReal
    have d : ∀ w, HasDerivAt F (a+w*b) w := by
      intro w
      convert ((hasDerivAt_id' w).const_mul a).add
        ((((hasDerivAt_id' w).pow 2).mul_const b).div_const 2) using 1
      ring
    have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := F ∘ L) (f' := fun t => (a+L t*b)*(y-x))
      (fun t _ => by simpa [mul_comm] using (d (L t)).scomp t (v t))
      ((cg.mul continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const] at E
    simp only [Function.comp_apply,L,AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero] at E
    unfold seg
    rw [intervalIntegral.integral_sub cf.intervalIntegrable (cg.intervalIntegrable _ _), sub_mul,E]
  rw [J, edge T.vx T.vy, edge T.vy T.vz, edge T.vz T.vx,J]
  ring

lemma heavy {f : ℂ → ℂ} (hc : ContinuousOn f T.K) :
    ∃ S : Tri, S.K ⊆ T.K ∧ S.P = T.P/2 ∧ ‖T.J f‖ ≤ 4*‖S.J f‖ := by
  have e := (norm_add_le (T.A.J f+T.B.J f+T.C.J f) (T.D.J f))
  rw [← T.split hc] at e
  by_contra! h
  have H (S : Tri) (hs : S = T.A ∨ S = T.B ∨ S = T.C ∨ S = T.D) :=
    h S (T.children hs).1 (T.children hs).2
  linarith [H T.A (by simp),H T.B (by simp),H T.C (by simp),H T.D (by simp),
    norm_add_le (T.A.J f+T.B.J f) (T.C.J f),norm_add_le (T.A.J f) (T.B.J f)]

lemma regular {f : ℂ → ℂ} (hc : ContinuousOn f T.K)
    (hd : ∀ w ∈ T.K, DifferentiableAt ℂ f w) : T.J f = 0 := by
  let V := {S : Tri // S.K ⊆ T.K}
  have step (S : V) : ∃ R : V, R.val.K ⊆ S.val.K ∧ R.val.P = S.val.P/2 ∧
      ‖S.val.J f‖ ≤ 4*‖R.val.J f‖ := by
    obtain ⟨R,h,k,l⟩ := S.val.heavy (hc.mono S.property)
    exact ⟨⟨R,h.trans S.property⟩,h,k,l⟩
  choose nextT hn hp hj using step
  let s : ℕ → V := Nat.rec ⟨T,Subset.rfl⟩ (fun _ S => nextT S)
  have nest : Antitone (fun n => (s n).val.K) := antitone_nat_of_succ_le fun n => hn (s n)
  have per (n : ℕ) : (s n).val.P = (1/2:ℝ)^n*T.P := by
    induction n with
    | zero => simp [s]
    | succ n ih => rw [show s (n+1) = nextT (s n) by rfl,hp,ih,pow_succ]; ring
  have big (n : ℕ) : ‖T.J f‖ ≤ 4^n * ‖(s n).val.J f‖ := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hj (s n)) (by positivity))
  obtain ⟨w,hw,φ,hφ,lim⟩ := T.cp.tendsto_subseq
    (x := fun n => (s n).val.x) (fun n => (s n).property (s n).val.vx)
  have inside (n : ℕ) : w ∈ (s n).val.K := by
    apply (s n).val.cp.isClosed.mem_of_tendsto lim
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with m hm
    exact nest hm (s (φ m)).val.vx
  have small : Tendsto (fun n => (s n).val.P) atTop (𝓝 0) := by
    simp_rw [per]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const T.P
  have bound (ε : ℝ) (he : 0 < ε) : ‖T.J f‖ ≤ ε*T.P^2 := by
    obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp
      ((hd w hw).hasDerivAt.isLittleO.bound he)
    obtain ⟨n,hn'⟩ := (small.eventually (gt_mem_nhds hδ)).exists
    let S := (s n).val
    have b : ‖S.J f‖ ≤ ε*S.P*S.P := by
      rw [← S.subtractLinear (hc.mono (s n).property) (f w-w*deriv f w) (deriv f w)]
      apply S.estimate
      intro v hv
      have dv := (dist_le_diam_of_mem S.cp.isBounded hv (inside n)).trans S.diam
      have q := H (dv.trans_lt hn')
      simp only [smul_eq_mul] at q
      rw [show f v - (f w - w*deriv f w + v*deriv f w) =
        f v - f w - (v-w)*deriv f w by ring]
      rw [dist_eq_norm] at dv
      exact q.trans (mul_le_mul_of_nonneg_left dv he.le)
    refine (big n).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans ?_)
    dsimp [S]
    rw [per]
    have eq : (4:ℝ)^n*((1/2:ℝ)^n)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]; norm_num
    exact le_of_eq (by linear_combination ε*T.P^2 * eq)
  have q := ge_of_tendsto (f := fun ε : ℝ => ε*T.P^2)
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (T.P^2) :
      Tendsto _ (𝓝[>] (0:ℝ)) _) (eventually_mem_nhdsWithin.mono fun ε h => bound ε h)
  simpa using q

-- A vertex can contribute one descendant, an edge point three and an
-- interior point six. At a shared midpoint the three vertex counts add.
def slots (a b c : ℝ) : ℝ :=
  if a < 0 ∨ b < 0 ∨ c < 0 then 0
  else if a = 1 ∨ b = 1 ∨ c = 1 then 1
  else if a = 0 ∨ b = 0 ∨ c = 0 then 3 else 6

set_option maxHeartbeats 800000 in
lemma budget (a b c : ℝ) (h : a+b+c = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    slots (2*a-1) (2*b) (2*c) + slots (2*a) (2*b-1) (2*c) +
    slots (2*a) (2*b) (2*c-1) + slots (1-2*a) (1-2*b) (1-2*c) ≤ slots a b c := by
  unfold slots
  grind (branches := 500)

def Address (p : ℂ) (a b c : ℝ) :=
  ∀ u v w : ℝ, u+v+w = 1 → u • T.x + v • T.y + w • T.z = p →
    u = a ∧ v = b ∧ w = c

lemma bary {p : ℂ} (h : p ∈ T.K) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
      a • T.x + b • T.y + c • T.z = p := by
  let S := {q : ℂ | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
      a • T.x + b • T.y + c • T.z = q}
  have cvS : Convex ℝ S := by
    rintro _ ⟨a,b,c,ha,hb,hc,e,rfl⟩ _ ⟨d,g,j,hd,hg,hj,l,rfl⟩ u v hu hv uv
    refine ⟨u*a+v*d,u*b+v*g,u*c+v*j,by positivity,by positivity,by positivity,?_,?_⟩
    · linear_combination u*e+v*l+uv
    · module
  refine convexHull_min (s := {T.x,T.y,T.z}) ?_ cvS h
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨⟨1,0,0,by norm_num⟩,⟨0,1,0,by norm_num⟩,⟨0,0,1,by norm_num⟩⟩

lemma addresses {p : ℂ} {a b c : ℝ} (h : T.Address p a b c) :
    T.A.Address p (2*a-1) (2*b) (2*c) ∧ T.B.Address p (2*a) (2*b-1) (2*c) ∧
    T.C.Address p (2*a) (2*b) (2*c-1) ∧ T.D.Address p (1-2*a) (1-2*b) (1-2*c) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro u v w e q
  · have H := h (u+(v+w)/2) (v/2) (w/2) (by linarith) (by
      rw [← q]; simp [A,mid,Complex.real_smul]; ring)
    grind
  · have H := h (u/2) (v+(u+w)/2) (w/2) (by linarith) (by
      rw [← q]; simp [B,mid,Complex.real_smul]; ring)
    grind
  · have H := h (u/2) (v/2) (w+(u+v)/2) (by linarith) (by
      rw [← q]; simp [C,mid,Complex.real_smul]; ring)
    grind
  · have H := h ((v+w)/2) ((u+w)/2) ((u+v)/2) (by linarith) (by
      rw [← q]; simp [D,mid,Complex.real_smul]; ring)
    grind

lemma exceptional {p : ℂ} {f : ℂ → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hc : ContinuousOn f T.K) (hd : ∀ w ∈ T.K, w ≠ p → DifferentiableAt ℂ f w)
    (hb : ∀ w ∈ T.K, ‖f w‖ ≤ M) {a b c : ℝ} (addr : T.Address p a b c) (n : ℕ) :
    ‖T.J f‖ ≤ slots a b c * M * (1/2:ℝ)^n * T.P := by
  induction n generalizing T a b c with
  | zero =>
    by_cases h : p ∈ T.K
    swap
    · rw [T.regular hc (fun z hz => hd z hz (by rintro rfl; contradiction)),norm_zero]
      have h0 : 0 ≤ slots a b c := by unfold slots; split_ifs <;> norm_num
      have := T.pos
      positivity
    obtain ⟨u,v,w,hu,hv,hw,e,q⟩ := T.bary h
    obtain ⟨rfl,rfl,rfl⟩ := addr u v w e q
    have h1 : 1 ≤ slots u v w := by unfold slots; split_ifs <;> grind
    simpa using (T.estimate hb).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hm h1) T.pos)
  | succ n ih =>
    by_cases h : p ∈ T.K
    swap
    · rw [T.regular hc (fun z hz => hd z hz (by rintro rfl; contradiction)),norm_zero]
      have h0 : 0 ≤ slots a b c := by unfold slots; split_ifs <;> norm_num
      have := T.pos
      positivity
    obtain ⟨u,v,w,hu,hv,hw,e,q⟩ := T.bary h
    obtain ⟨rfl,rfl,rfl⟩ := addr u v w e q
    have child (S : Tri) (hs : S = T.A ∨ S = T.B ∨ S = T.C ∨ S = T.D)
        {i j k : ℝ} (ad : S.Address p i j k) :
        ‖S.J f‖ ≤ slots i j k * (M * (1/2:ℝ)^(n+1) * T.P) := by
      obtain ⟨sub,per⟩ := T.children hs
      have hS := ih S (hc.mono sub) (fun z hz => hd z (sub hz))
        (fun z hz => hb z (sub hz)) ad
      rw [per] at hS
      exact hS.trans (le_of_eq (by rw [pow_succ]; ring))
    obtain ⟨i,j,k,l⟩ := T.addresses addr
    rw [T.split hc]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (child T.A (by simp) i) (child T.B (by simp) j))) (child T.C (by simp) k)))
      (child T.D (by simp) l) |>.trans ?_)
    rw [← add_mul, ← add_mul, ← add_mul]
    have := T.pos
    exact (mul_le_mul_of_nonneg_right (budget u v w e hu hv hw) (by positivity)).trans
      (le_of_eq (by ring))

end Tri

/-- ana.complex.goursat.proof. Midpoint subdivision, a nested sequence
away from the exceptional point, and at most six surviving contributions. -/
theorem goursat (U : Set ℂ) (ho : IsOpen U) (p : ℂ) (_hp : p ∈ U) (f : ℂ → ℂ)
    (hc : ContinuousOn f U) (hd : ∀ w ∈ U, w ≠ p → DifferentiableWithinAt ℂ f U w)
    (T : Tri) (sub : T.K ⊆ U) : T.J f = 0 := by
  have C := hc.mono sub
  have D (w) (hw : w ∈ T.K) (ne : w ≠ p) :=
    (hd w (sub hw) ne).differentiableAt (ho.mem_nhds (sub hw))
  by_cases h : p ∈ T.K
  swap
  · exact T.regular C (fun w hw => D w hw (by rintro rfl; contradiction))
  by_cases col : Collinear ℝ {T.x,T.y,T.z}
  · have E {x y z : ℂ} (hx : x ∈ T.K) (hz : z ∈ T.K) (hy : Wbtw ℝ x y z) :
        seg f x y + seg f y z + seg f z x = 0 := by
      have hy' := hy.mem_segment
      rw [segment_eq_image_lineMap] at hy'
      obtain ⟨t,ht,rfl⟩ := hy'
      rw [splitSeg (C.mono (T.cv.segment_subset hx hz)) ht,reverseSeg f x z,add_neg_cancel]
    unfold Tri.J
    rcases col.wbtw_or_wbtw_or_wbtw with l|l|l
    · exact E T.vx T.vz l
    · linear_combination E T.vy T.vx l
    · linear_combination E T.vz T.vy l
  obtain ⟨a,b,c,_,_,_,e,q⟩ := T.bary h
  have ad : T.Address p a b c := by
    intro u v w s t
    have H := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
      ![T.x,T.y,T.z]).mp (affineIndependent_iff_not_collinear_set.mpr col)
    have l : ∑ i : Fin 3, ![u,v,w] i = 1 := by simpa [Fin.sum_univ_succ,add_assoc] using s
    have r : ∑ i : Fin 3, ![a,b,c] i = 1 := by simpa [Fin.sum_univ_succ,add_assoc] using e
    have eq := H _ _ l r (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ l,
        Finset.affineCombination_eq_linear_combination _ _ _ r]
      simpa [Fin.sum_univ_succ,add_assoc] using t.trans q.symm)
    exact ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2⟩
  obtain ⟨M,hM⟩ := T.cp.exists_bound_of_continuousOn C
  have hm := (norm_nonneg _).trans (hM p h)
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (Tri.slots a b c*M)).mul_const T.P
  simpa using ge_of_tendsto lim (Eventually.of_forall (T.exceptional hm C D hM ad))
end
end Arche.Lessons.ComplexAnalysis.Goursat
