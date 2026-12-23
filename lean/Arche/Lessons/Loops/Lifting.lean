import Mathlib
open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Loops.Lifting

def e (t : ℝ) := Circle.exp (t * (2 * π))
@[fun_prop] lemma ce : Continuous e := by unfold e; fun_prop
@[simp] lemma e0 : e 0 = 1 := by simp [e]
@[simp] lemma e1 : e 1 = 1 := by simp [e]
lemma eadd (a b : ℝ) : e (a+b) = e a * e b := by simp [e, add_mul, Circle.exp_add]
lemma esub (a b : ℝ) : e (a-b) = e a / e b := by simp [e, sub_mul, Circle.exp_sub]
lemma integral {a : ℝ} : e a = 1 ↔ ∃ n : ℤ, a = n := by
  simp [e, Circle.exp_eq_one, Real.pi_ne_zero]

variable {X : Type*} [TopologicalSpace X]
lemma constant [PreconnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (h : ∀ t, e (f t) = 1) (a b : X) : f a = f b := by
  choose n hn using fun t => integral.mp (h t)
  have hc : Continuous n := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
    (by change Continuous (fun t => (n t : ℝ)); simp_rw [← hn]; exact hf)
  rw [hn, hn b, isPreconnected_univ.constant hc.continuousOn (Set.mem_univ a) (Set.mem_univ b)]

def Lifts (f : C(X,Circle)) (p : X) (x : ℝ) (g : C(X,ℝ)) :=
  g p = x ∧ ∀ t, e (g t) = f t

lemma unique [PreconnectedSpace X] {f : C(X,Circle)} {p : X} {x : ℝ}
    {g h : C(X,ℝ)} (u : Lifts f p x g) (v : Lifts f p x h) : g = h := by
  ext t
  have H := constant (g.continuous.sub h.continuous)
    (fun s => by simp only [Pi.sub_apply]; rw [esub, u.2, v.2, div_self']) t p
  simpa [u.1,v.1,sub_eq_zero] using H

def ell (z : Circle) := (z : ℂ).arg / (2 * π)
lemma sectionE (z : Circle) : e (ell z) = z := by
  unfold e ell
  rw [div_mul_cancel₀ _ (by positivity), Circle.exp_arg]
@[simp] lemma ell1 : ell 1 = 0 := by simp [ell]
lemma epi : Circle.exp π = -1 := by
  apply Subtype.ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]
lemma arglt {z : Circle} (h : z ≠ -1) : (z : ℂ).arg < π :=
  (Complex.arg_le_pi _).lt_of_ne fun H => h ((Circle.exp_arg z).symm.trans (by rw [H,epi]))
lemma cell {z : Circle} (h : z ≠ -1) : ContinuousAt ell z :=
  ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr
    ⟨(arglt h).ne,z.coe_ne_zero⟩)).comp continuousAt_subtypeVal).div_const _

lemma halfAngle {z : Circle} (h : z ≠ -1) :
    ell z ∈ Set.Ioo (-(1/2:ℝ)) (1/2) ∧
    ell z = Real.arctan ((z : ℂ).im / (1 + (z : ℂ).re)) / π := by
  have lo := Complex.neg_pi_lt_arg (z : ℂ)
  have hi := arglt h
  constructor
  · unfold ell
    exact ⟨(lt_div_iff₀ Real.two_pi_pos).mpr (by linarith),
      (div_lt_iff₀ Real.two_pi_pos).mpr (by linarith)⟩
  let a := (z : ℂ).arg / 2
  have l : -(π/2) < a := by unfold a; linarith
  have r : a < π/2 := by unfold a; linarith
  have s : Real.sin (2*a) = (z : ℂ).im := by
    unfold a; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Complex.sin_arg]; simp
  have c : Real.cos (2*a) = (z : ℂ).re := by
    unfold a; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Complex.cos_arg z.coe_ne_zero]; simp
  have ht : (z : ℂ).im / (1 + (z : ℂ).re) = Real.tan a := by
    rw [← s, ← c, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos,
      show 1 + (2 * Real.cos a ^ 2 - 1) = 2 * Real.cos a ^ 2 by ring]
    have := Real.cos_pos_of_mem_Ioo ⟨l,r⟩
    field_simp
  rw [ht, Real.arctan_tan l r]
  unfold a ell
  ring

lemma near {z w : Circle} (h : dist z w < 2) : z / w ≠ -1 := by
  intro H
  rw [div_eq_iff_eq_mul, neg_one_mul] at H
  subst z
  change dist (-(w : ℂ)) (w : ℂ) < 2 at h
  rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul] at h
  norm_num at h


-- For paths the sample at time u is stopped at the requested endpoint.
set_option maxHeartbeats 600000 in
lemma mesh {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (H : C(Y × I,Circle)) (p : Y) (x : ℝ)
    (start : ∀ q, H (q,0) = e x) (fixed : ∀ t, H (p,t) = e x) :
    ∃ g : C(Y,ℝ), g p = x ∧ ∀ q, e (g q) = H (q,1) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) 2 (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  let t (i : ℕ) : I := ⟨min ((i:ℝ)/(n+1)) 1, by
    exact ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩⟩
  have t0 : t 0 = 0 := by ext; simp [t]
  have tn : t (n+1) = 1 := by ext; simp [t,div_self (by positivity : (n:ℝ)+1 ≠ 0)]
  let A (i : ℕ) (q : Y) := H (q,t i)
  let d (i : ℕ) (q : Y) := ell (A (i+1) q / A i q)
  have short (i : ℕ) (hi : i < n+1) (q : Y) : A (i+1) q / A i q ≠ -1 := by
    apply near
    apply hδ
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    refine ⟨hd, ?_⟩
    change dist (t (i+1) : ℝ) (t i : ℝ) < δ
    have le : (i:ℝ)+1 ≤ n+1 := by exact_mod_cast hi
    have pos : 0 < (n:ℝ)+1 := by positivity
    simp only [t, Real.dist_eq, Nat.cast_add, Nat.cast_one,
      min_eq_left ((div_le_one pos).mpr le),
      min_eq_left ((div_le_one pos).mpr (by linarith : (i:ℝ) ≤ n+1)),
      ← sub_div, add_sub_cancel_left, abs_of_pos (by positivity : 0 < 1 / ((n:ℝ)+1))]
    exact hn
  have cd (i) (hi : i ∈ Finset.range (n+1)) : Continuous (d i) := by
    have ca (j) : Continuous (A j) := H.continuous.comp (continuous_id.prodMk continuous_const)
    refine continuous_iff_continuousAt.mpr fun q =>
      (cell (short i (Finset.mem_range.mp hi) q)).comp
        (f := fun y => A (i+1) y / A i y) ((ca _).div' (ca _)).continuousAt
  refine ⟨⟨fun q => x + ∑ i ∈ Finset.range (n+1), d i q,
    continuous_const.add (continuous_finsetSum _ cd)⟩, ?_, ?_⟩
  · simp [d,A,fixed]
  intro q
  have tel (k : ℕ) : e (x + ∑ i ∈ Finset.range k, d i q) = A k q := by
    induction k with
    | zero => simp [A,t0,start]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← add_assoc, eadd, ih]
      unfold d
      rw [sectionE, mul_div_cancel]
  have ht := tel (n+1)
  unfold A at ht
  rw [tn] at ht
  exact ht

/-- top.loops.path-lifting.proof-by-small-steps -/
theorem smallSteps (f : C(I,Circle)) (x : ℝ) (hx : e x = f 0) :
    ∃! g, Lifts f 0 x g := by
  let H : C(I × I,Circle) := ⟨fun q => f (min q.1 q.2), by fun_prop⟩
  obtain ⟨g,hg,h⟩ := mesh H 0 x (by simp [H,hx]) (by simp [H,hx])
  have u : Lifts f 0 x g := ⟨hg,fun q => by simpa [H,min_eq_left (show q ≤ 1 from q.property.2)] using h q⟩
  exact ⟨g,u,fun _ v => unique v u⟩

/-- top.loops.lifting.proof -/
theorem convexLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K) (f : C(K,Circle))
    (p : K) (x : ℝ) (hx : e x = f p) : ∃! g, Lifts f p x g := by
  let :=  isCompact_iff_compactSpace.mp hc
  let :=  hv.contractibleSpace ⟨_,p.property⟩
  let S (q : K × I) : K := ⟨(1-(q.2:ℝ)) • p.val + (q.2:ℝ) • q.1.val,
    hv p.property q.1.property (sub_nonneg.mpr q.2.property.2) q.2.property.1 (by ring)⟩
  let H : C(K × I,Circle) := ⟨fun q => f (S q), by unfold S; fun_prop⟩
  have hp (t : I) : S (p,t) = p := by
    apply Subtype.ext; simp [S,← add_smul]
  have h0 (q : K) : S (q,0) = p := by apply Subtype.ext; simp [S]
  have h1 (q : K) : S (q,1) = q := by apply Subtype.ext; simp [S]
  obtain ⟨g,hg,h⟩ := mesh H p x (by simp [H,h0,hx]) (by simp [H,hp,hx])
  have u : Lifts f p x g := ⟨hg,by simpa [H,h1] using h⟩
  exact ⟨g,u,fun _ v => unique v u⟩



lemma square (f : C(I × I,Circle)) (x : ℝ) (hx : e x = f (0,0)) :
    ∃ g, Lifts f (0,0) x g := by
  let H : C((I × I) × I,Circle) :=
    ⟨fun q => f (q.1.1 * q.2, q.1.2 * q.2), by fun_prop⟩
  obtain ⟨g,hg,h⟩ := mesh H (0,0) x (by simp [H,hx]) (by simp [H,hx])
  exact ⟨g,hg,fun q => by simpa [H] using h q⟩



-- A stopped lift encodes exactly the restriction to [0,s].
def stopped (f : C(I,Circle)) (s : I) : C(I,Circle) :=
  ⟨fun t => f (min t s),by fun_prop⟩

lemma localAngle (f : C(I,Circle)) (c : I) :
    ∃ δ > 0, ∀ s : I, dist s c < δ → ∀ y : ℝ, e y = f s →
    ∃ b : I → ℝ, b s = y ∧ ContinuousOn b (Metric.ball c δ) ∧
      ∀ t ∈ Metric.ball c δ, e (b t) = f t := by
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := c))
    2 (by norm_num)
  refine ⟨δ,hd,fun s hs y hy => ?_⟩
  let a (t) := ell (f t / f c) + ell (f c)
  have ha (t) : e (a t) = f t := by unfold a; rw [eadd,sectionE,sectionE,div_mul_cancel]
  have shift : e (y - a s) = 1 := by rw [esub,hy,ha,div_self']
  refine ⟨fun t => a t + (y - a s), by simp, ?_,fun t _ => by rw [eadd,ha,shift,mul_one]⟩
  exact ContinuousOn.add (ContinuousOn.add (fun t ht =>
    ((cell (near (h ht))).comp (f := fun u => f u / f c)
      (f.continuous.div' continuous_const).continuousAt).continuousWithinAt)
        continuousOn_const) continuousOn_const

/-- top.loops.path-lifting.proof-by-a-supremum -/
theorem supremum (f : C(I,Circle)) (x : ℝ) (hx : e x = f 0) :
    ∃! g, Lifts f 0 x g := by
  have uniq (s : I) {g h} (u : Lifts (stopped f s) 0 x g)
      (v : Lifts (stopped f s) 0 x h) := unique u v
  let S := {s : I | ∃ g, Lifts (stopped f s) 0 x g}
  have ne : S.Nonempty := ⟨0,ContinuousMap.const _ x,rfl,fun t => by simp [stopped,hx]⟩
  let c := sSup S
  obtain ⟨δ,hd,h⟩ := localAngle f c
  obtain ⟨s,hs,ds⟩ := Metric.mem_closure_iff.mp (sSup_mem_closure ne) δ hd
  have sc : s ≤ c := le_sSup hs
  obtain ⟨g,hg⟩ := hs
  obtain ⟨b,hb,cb,eb⟩ := h s (by rwa [dist_comm]) (g s) (by simp [hg.2,stopped])
  have extend (r : I) (cr : c ≤ r) (dr : dist c r < δ) : r ∈ S := by
    let m (t : I) := max s (min t r)
    have sr := sc.trans cr
    have inside (t) : m t ∈ Metric.ball c δ := by
      have l : s.val ≤ (m t).val := le_max_left s (min t r)
      have u : (m t).val ≤ r.val := max_le sr (min_le_right t r)
      change dist (m t).val c.val < δ
      change dist c.val s.val < δ at ds
      change dist c.val r.val < δ at dr
      rw [Real.dist_eq,abs_lt] at ds dr ⊢
      constructor <;> linarith
    have cm : Continuous (fun t => b (m t)) :=
      cb.comp_continuous (by unfold m; fun_prop) inside
    let G : C(I,ℝ) := ⟨fun t => g t + (b (m t) - g s),
      g.continuous.add (cm.sub continuous_const)⟩
    refine ⟨G,?_,fun t => ?_⟩
    · simp [G,m,hb,hg.1]
    change e (g t + (b (m t) - g s)) = f (min t r)
    rcases le_total t s with ht|ht
    · rw [show m t = s from max_eq_left ((min_le_left _ _).trans ht),hb,sub_self,add_zero,hg.2]
      simp [stopped,min_eq_left ht,min_eq_left (ht.trans sr)]
    · rw [eadd,esub,eb _ (inside t),hg.2,hg.2]
      simp [stopped,min_eq_right ht,m,max_eq_right (le_min ht sr)]
  have last : c = 1 := by
    by_contra hn
    have lt : c < 1 := lt_of_le_of_ne (show c ≤ 1 from c.property.2) hn
    have cl : c ∈ closure (Set.Ioi c) := by
      rw [closure_Ioi' (a := c) ⟨1,lt⟩]; exact le_refl c
    obtain ⟨r,hr,dr⟩ := Metric.mem_closure_iff.mp cl δ hd
    exact (not_le_of_gt (show c < r from hr)) (le_sSup (extend r (le_of_lt hr) dr))
  obtain ⟨G,hG⟩ := extend c le_rfl (by simpa using hd)
  have stop : stopped f c = f := by
    ext t; simp [stopped,last,min_eq_left (show t ≤ 1 from t.property.2)]
  rw [stop] at hG
  exact ⟨G,hG,fun _ v => uniq c (by rwa [stop]) (by rwa [stop])⟩



