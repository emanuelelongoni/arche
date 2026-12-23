import Mathlib
import Arche.Lessons.ComplexAnalysis.CauchyRiemann
open MeasureTheory Metric Set Filter Complex
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.Conjugate
variable {U : Set ℂ} {u : ℂ → ℝ}

/-! ### Definitions -/

/-- `∂u/∂x`. -/
def dx (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z 1
/-- `∂u/∂y`. -/
def dy (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z I

/-- Harmonic functions, as in `Arche.Lessons.Pde.MeanValue.Harm` with the coordinates `x`, `y` of the
complex plane. -/
def Harmonic (U : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ z ∈ U, ContDiffAt ℝ 2 u z ∧ dx (dx u) z + dy (dy u) z = 0

/-- A piecewise continuously differentiable path `γ : [a,b] → U`: it is continuous, and the interval
has a finite partition such that `γ` is continuously differentiable on each closed part. -/
structure IsPath (U : Set ℂ) (γ : ℝ → ℂ) (a b : ℝ) : Prop where
  le : a ≤ b
  cont : ContinuousOn γ (Icc a b)
  maps : MapsTo γ (Icc a b) U
  pieces : ∃ (N : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = a ∧ t N = b ∧
    ∀ k < N, ContDiffOn ℝ 1 γ (Icc (t k) (t (k+1)))

/-- `∫_γ (-∂u/∂y dx + ∂u/∂x dy)`. The derivative of `γ` exists except at finitely many points. -/
def period (u : ℂ → ℝ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  ∫ s in a..b, (-dy u (γ s) * (deriv γ s).re + dx u (γ s) * (deriv γ s).im)

/-- Condition (b): all integrals over closed paths are zero. -/
def NoPeriods (U : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ (γ : ℝ → ℂ) (a b : ℝ), IsPath U γ a b → γ a = γ b → period u γ a b = 0

/-- Condition (a). -/
def RealPart (U : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ U, (f z).re = u z

/-- `g = ∂u/∂x - i ∂u/∂y`. -/
def grad (u : ℂ → ℝ) (z : ℂ) : ℂ := (dx u z : ℂ) - I * (dy u z : ℂ)

/-! ### Step 1 -/

lemma dSmooth {z : ℂ} (h : ContDiffAt ℝ 2 u z) (v : ℂ) : ContDiffAt ℝ 1 (fun w => fderiv ℝ u w v) z :=
  (h.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const

lemma second {z : ℂ} (h : ContDiffAt ℝ 2 u z) (v w : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ u y v) z w = fderiv ℝ (fderiv ℝ u) z w v := by
  have d := (h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply d (differentiableAt_const v)]
  simp

lemma apart (u : ℂ → ℝ) (z w : ℂ) : fderiv ℝ u z w = dx u z * w.re + dy u z * w.im := by
  have hw : w = w.re • (1 : ℂ) + w.im • I := by apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,mul_comm w.im]
  rfl

/-- `g` is holomorphic: the equations of Cauchy and Riemann are the equation of Laplace and the
symmetry of the second derivatives. -/
theorem gradHol (hu : Harmonic U u) : DifferentiableOn ℂ (grad u) U := by
  intro z hz
  obtain ⟨c,l⟩ := hu z hz
  have d1 := ((dSmooth c 1).differentiableAt one_ne_zero).hasFDerivAt
  have d2 := ((dSmooth c I).differentiableAt one_ne_zero).hasFDerivAt
  have d : HasFDerivAt (grad u) ((ofRealCLM.comp (fderiv ℝ (dx u) z)) -
      I • (ofRealCLM.comp (fderiv ℝ (dy u) z))) z :=
    (ofRealCLM.hasFDerivAt.comp z d1).sub ((ofRealCLM.hasFDerivAt.comp z d2).const_smul I)
  refine ((ComplexAnalysis.CauchyRiemann.cauchyRiemann _ _).1.mpr
    ⟨d.differentiableAt,?_⟩).differentiableWithinAt
  rw [d.fderiv]
  have s : fderiv ℝ (dx u) z I = fderiv ℝ (dy u) z 1 := by
    rw [show dx u = fun y => fderiv ℝ u y 1 from rfl,show dy u = fun y => fderiv ℝ u y I from rfl,
      second c,second c]
    exact (c.isSymmSndFDerivAt (by simp)).eq I 1
  change fderiv ℝ (dx u) z 1 + fderiv ℝ (dy u) z I = 0 at l
  constructor
  · simp
    linarith
  · simp [s]

lemma gradCont (hu : Harmonic U u) : ContinuousOn (grad u) U := (gradHol hu).continuousOn

/-- For a holomorphic function `f' = ∂(Re f)/∂x - i ∂(Re f)/∂y`. -/
lemma derivRe {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    deriv f z = grad (fun w => (f w).re) z := by
  have d := (reCLM.hasFDerivAt (x := f z)).comp z (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have e : fderiv ℝ (fun w => (f w).re) z = _ := d.fderiv
  unfold grad dx dy
  rw [e]
  apply Complex.ext <;> simp

/-- ana.potential.conjugate.proof, step 1, second half. -/
theorem primitiveIff (op : IsOpen U) (con : IsConnected U) (hu : Harmonic U u) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    (∀ z ∈ U, deriv f z = grad u z) ↔ ∃ c : ℝ, ∀ z ∈ U, (f z).re - u z = c := by
  let q := fun z => (f z).re - u z
  have df (z) (hz : z ∈ U) := hf.differentiableAt (op.mem_nhds hz)
  have dr (z) (hz : z ∈ U) : DifferentiableAt ℝ (fun w => (f w).re) z :=
    reCLM.differentiableAt.comp z ((df z hz).restrictScalars ℝ)
  have du (z) (hz : z ∈ U) := (hu z hz).1.differentiableAt (by decide)
  have eq (z) (hz : z ∈ U) : deriv f z = grad u z ↔ fderiv ℝ q z = 0 := by
    have e : fderiv ℝ q z = fderiv ℝ (fun w => (f w).re) z - fderiv ℝ u z :=
      fderiv_sub (dr z hz) (du z hz)
    rw [derivRe (df z hz),e]
    constructor
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp [grad,dx,dy] at h1 h2
      ext w
      have hw : w = w.re • (1 : ℂ) + w.im • I := by simp [Complex.real_smul]
      rw [hw]
      simp only [map_add,map_smul,sub_apply,h1,h2,sub_self]
      simp
    · intro h
      have k (w : ℂ) : fderiv ℝ (fun w => (f w).re) z w = fderiv ℝ u z w := by
        have := congrArg (· w) h
        simpa [sub_eq_zero] using this
      simp [grad,dx,dy,k]
  constructor
  · intro h
    obtain ⟨z0,h0⟩ := con.nonempty
    refine ⟨q z0,fun z hz => ?_⟩
    exact op.is_const_of_fderiv_eq_zero (𝕜 := ℝ) con.isPreconnected
      (fun w hw => ((dr w hw).sub (du w hw)).differentiableWithinAt)
      (fun w hw => (eq w hw).mp (h w hw)) hz h0
  · rintro ⟨c,h⟩ z hz
    refine (eq z hz).mpr ?_
    have ev : q =ᶠ[𝓝 z] fun _ => c := by
      filter_upwards [op.mem_nhds hz] with w hw using h w hw
    rw [ev.fderiv_eq]
    simp

/-! ### Integrals along paths -/

/-- Integration of a derivative along a piecewise continuously differentiable path. -/
lemma along {γ : ℝ → ℂ} {a b : ℝ} (h : IsPath U γ a b) {g F : ℂ → ℂ} (cg : ContinuousOn g U)
    (hF : ∀ z ∈ U, HasDerivAt F (g z) z) :
    IntervalIntegrable (fun s => g (γ s) * deriv γ s) volume a b ∧
    ∫ s in a..b, g (γ s) * deriv γ s = F (γ b) - F (γ a) := by
  obtain ⟨N,t,mt,t0,tN,cd⟩ := h.pieces
  have sub (k) (hk : k < N) : Icc (t k) (t (k+1)) ⊆ Icc a b :=
    Icc_subset_Icc (t0 ▸ mt (Nat.zero_le k)) (tN ▸ mt hk)
  have cF : ContinuousOn F U := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have piece (k) (hk : k < N) :
      IntervalIntegrable (fun s => g (γ s) * deriv γ s) volume (t k) (t (k+1)) ∧
      ∫ s in t k..t (k+1), g (γ s) * deriv γ s = F (γ (t (k+1))) - F (γ (t k)) := by
    rcases (mt (Nat.le_succ k)).eq_or_lt with e|lt
    · rw [show t (k+1) = t k from e.symm]
      simp
    have cγ := h.cont.mono (sub k hk)
    have dw := (cd k hk).continuousOn_derivWithin (uniqueDiffOn_Icc lt) le_rfl
    have inner {s : ℝ} (hs : s ∈ Ioo (t k) (t (k+1))) : HasDerivAt γ (deriv γ s) s :=
      (((cd k hk).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero).hasDerivAt
    have i : IntervalIntegrable (fun s => g (γ s) * deriv γ s) volume (t k) (t (k+1)) := by
      have c : ContinuousOn (fun s => g (γ s) * derivWithin γ (Icc (t k) (t (k+1))) s)
          (Icc (t k) (t (k+1))) := (cg.comp cγ fun s hs => h.maps (sub k hk hs)).mul dw
      refine (c.intervalIntegrable_of_Icc lt.le).congr_ae ?_
      rw [uIoc_of_le lt.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    refine ⟨i,?_⟩
    refine integral_eq_of_hasDerivAt_off_countable_of_le (F ∘ γ) _ lt.le countable_empty
      (cF.comp cγ fun s hs => h.maps (sub k hk hs)) (fun s hs => ?_) i
    have m := h.maps (sub k hk (Ioo_subset_Icc_self hs.1))
    have q := (hF _ m).scomp s (inner hs.1)
    rwa [smul_eq_mul,mul_comm] at q
  have i := IntervalIntegrable.trans_iterate fun k hk => (piece k hk).1
  rw [t0,tN] at i
  refine ⟨i,?_⟩
  have q := intervalIntegral.sum_integral_adjacent_intervals fun k hk => (piece k hk).1
  rw [t0,tN] at q
  rw [← q,Finset.sum_congr rfl fun k hk => (piece k (Finset.mem_range.mp hk)).2,
    Finset.sum_range_sub (fun k => F (γ (t k))),t0,tN]

/-- The imaginary part of `∫_γ g dz` is the period. -/
lemma imPeriod {γ : ℝ → ℂ} {a b : ℝ}
    (i : IntervalIntegrable (fun s => grad u (γ s) * deriv γ s) volume a b) :
    (∫ s in a..b, grad u (γ s) * deriv γ s).im = period u γ a b := by
  have q := imCLM.intervalIntegral_comp_comm i
  refine q.symm.trans (intervalIntegral.integral_congr fun s _ => ?_)
  simp [grad]
  ring

/-- ana.potential.conjugate.proof, step 2, from (a) to (b). -/
theorem realPeriods (op : IsOpen U) (con : IsConnected U) (hu : Harmonic U u) (h : RealPart U u) :
    NoPeriods U u := by
  obtain ⟨f,df,ref⟩ := h
  have d := (primitiveIff op con hu df).mpr ⟨0,fun z hz => sub_eq_zero.mpr (ref z hz)⟩
  intro γ a b p cl
  obtain ⟨i,q⟩ := along p (gradCont hu) (F := f) fun z hz =>
    d z hz ▸ (df.differentiableAt (op.mem_nhds hz)).hasDerivAt
  rw [← imPeriod i,q,cl,sub_self,zero_im]

/-! ### From (b) to (a): integrals over polygons -/

/-- The integral over a segment. -/
def edge (g : ℂ → ℂ) (x y : ℂ) : ℂ := (∫ t in (0:ℝ)..1, g (x + t * (y - x))) * (y - x)

lemma edgeRev (g : ℂ → ℂ) (x y : ℂ) : edge g y x = - edge g x y := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => g (x + t * (y - x))) 1
  simp only [sub_self,sub_zero] at e
  unfold edge
  rw [← e]
  have : (fun t : ℝ => g (x + ((1 - t : ℝ) : ℂ) * (y - x))) = fun t : ℝ => g (y + t * (x - y)) := by
    funext t
    congr 1
    push_cast
    ring
  rw [this]
  ring

/-- `Chain U g x y w`: a polygon in `U` from `x` to `y` with the integral `w`. -/
inductive Chain (U : Set ℂ) (g : ℂ → ℂ) (x : ℂ) : ℂ → ℂ → Prop
  | refl : Chain U g x x 0
  | step {y w} (z : ℂ) : Chain U g x y w → segment ℝ y z ⊆ U → Chain U g x z (w + edge g y z)

variable {g : ℂ → ℂ}
lemma Chain.trans {x y z w w' : ℂ} (p : Chain U g x y w) (q : Chain U g y z w') :
    Chain U g x z (w + w') := by
  induction q with
  | refl => simpa using p
  | step z _ s ih => rw [← add_assoc]; exact ih.step z s

lemma Chain.rev {x y w : ℂ} (p : Chain U g x y w) : Chain U g y x (-w) := by
  induction p with
  | refl => simpa using Chain.refl
  | step z _ s ih =>
    have q := (Chain.refl (U := U) (g := g) (x := z)).step _ (segment_symm ℝ _ z ▸ s)
    have := q.trans ih
    rwa [edgeRev,zero_add,← neg_add,add_comm] at this

lemma Chain.data {x y w : ℂ} (p : Chain U g x y w) : ∃ (N : ℕ) (v : ℕ → ℂ), v 0 = x ∧ v N = y ∧
    (∀ k < N, segment ℝ (v k) (v (k+1)) ⊆ U) ∧ w = ∑ k ∈ Finset.range N, edge g (v k) (v (k+1)) := by
  induction p with
  | refl => exact ⟨0,fun _ => x,rfl,rfl,by simp,by simp⟩
  | @step y w z _ s ih =>
    obtain ⟨N,v,h0,hN,sv,e⟩ := ih
    let v' := fun k => if k ≤ N then v k else z
    have a (k) (h : k ≤ N) : v' k = v k := ite_eq_left h
    have b : v' (N+1) = z := ite_eq_right (by omega)
    refine ⟨N+1,v',by rw [a 0 (by omega),h0],b,fun k hk => ?_,?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l|rfl
      · rw [a k l.le,a (k+1) l]
        exact sv k l
      · rw [a k le_rfl,b,hN]
        exact s
    rw [Finset.sum_range_succ,a N le_rfl,b,hN,e]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have l := Finset.mem_range.mp hk
    rw [a k l.le,a (k+1) l]

def clamp (t : ℝ) : ℝ := max 0 (min t 1)
/-- The polygon as a path on `[0,N]`; on `[k,k+1]` it runs from `v k` to `v (k+1)`. -/
def poly (v : ℕ → ℂ) (N : ℕ) (s : ℝ) : ℂ :=
  v 0 + ∑ k ∈ Finset.range N, (clamp (s - k) : ℂ) * (v (k+1) - v k)

lemma polyOn (v : ℕ → ℂ) {N k : ℕ} (hk : k < N) {s : ℝ} (hs : s ∈ Icc (k:ℝ) ((k+1 : ℕ):ℝ)) :
    poly v N s = v k + ((s - k : ℝ) : ℂ) * (v (k+1) - v k) := by
  have h2 : s ≤ k + 1 := by exact_mod_cast hs.2
  have split := Finset.sum_range_add_sum_Ico (fun j => (clamp (s - j) : ℂ) * (v (j+1) - v j)) hk.le
  have one : ∑ j ∈ Finset.range k, (clamp (s - j) : ℂ) * (v (j+1) - v j) = v k - v 0 := by
    rw [← Finset.sum_range_sub v]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : (j:ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
    have c : clamp (s - j) = 1 := by
      unfold clamp
      rw [min_eq_right (by linarith [hs.1])]
      simp
    simp [c]
  have two : ∑ j ∈ Finset.Ico k N, (clamp (s - j) : ℂ) * (v (j+1) - v j) =
      ((s - k : ℝ) : ℂ) * (v (k+1) - v k) := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.mpr ⟨le_rfl,hk⟩)]
    · have c : clamp (s - k) = s - k := by
        unfold clamp
        rw [min_eq_left (by linarith),max_eq_right (by linarith [hs.1])]
      rw [c]
    · intro j hj ne
      have : (k:ℝ) + 1 ≤ j := by
        have := (Finset.mem_Ico.mp hj).1
        exact_mod_cast (show k + 1 ≤ j by omega)
      have c : clamp (s - j) = 0 := by
        unfold clamp
        exact max_eq_left ((min_le_left _ _).trans (by linarith))
      simp [c]
  rw [poly,← split,one,two]
  ring

lemma polyCont (v : ℕ → ℂ) (N : ℕ) : Continuous (poly v N) := by
  have c : Continuous clamp := by unfold clamp; fun_prop
  unfold poly
  refine continuous_const.add (continuous_finsetSum _ fun k _ => ?_)
  exact (continuous_ofReal.comp (c.comp (continuous_id.sub continuous_const))).mul continuous_const

lemma polyPath {v : ℕ → ℂ} {N : ℕ} (hN : 0 < N) (s : ∀ k < N, segment ℝ (v k) (v (k+1)) ⊆ U) :
    IsPath U (poly v N) 0 N := by
  refine ⟨Nat.cast_nonneg N,(polyCont v N).continuousOn,fun t ht => ?_,N,fun k => k,Nat.mono_cast,by simp,rfl,fun k hk => ?_⟩
  · obtain ⟨k,hk,m⟩ : ∃ k < N, t ∈ Icc (k:ℝ) ((k+1:ℕ):ℝ) := by
      rcases ht.2.eq_or_lt with e|l
      · refine ⟨N-1,by omega,?_⟩
        rw [Nat.sub_add_cancel hN,e]
        exact ⟨by exact_mod_cast Nat.sub_le N 1,le_rfl⟩
      · exact ⟨⌊t⌋₊,(Nat.floor_lt ht.1).mpr l,Nat.floor_le ht.1,by
          push_cast; exact (Nat.lt_floor_add_one t).le⟩
    rw [polyOn v hk m]
    apply s k hk
    rw [segment_eq_image']
    refine ⟨t - k,⟨by linarith [m.1],by have := m.2; push_cast at this; linarith⟩,?_⟩
    simp [Complex.real_smul]
  · refine ContDiffOn.congr ?_ fun t ht => polyOn v hk ht
    exact ContDiff.contDiffOn (contDiff_const.add
      ((ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_const))

/-- The integral along the polygon is the sum over the segments. -/
lemma polyIntegral (cg : ContinuousOn g U) {v : ℕ → ℂ} {N : ℕ}
    (s : ∀ k < N, segment ℝ (v k) (v (k+1)) ⊆ U) :
    IntervalIntegrable (fun t => g (poly v N t) * deriv (poly v N) t) volume 0 N ∧
    ∫ t in (0:ℝ)..N, g (poly v N t) * deriv (poly v N) t =
      ∑ k ∈ Finset.range N, edge g (v k) (v (k+1)) := by
  have piece (k) (hk : k < N) :
      IntervalIntegrable (fun t => g (poly v N t) * deriv (poly v N) t) volume (k:ℝ) ((k+1:ℕ):ℝ) ∧
      ∫ t in (k:ℝ)..((k+1:ℕ):ℝ), g (poly v N t) * deriv (poly v N) t = edge g (v k) (v (k+1)) := by
    have lt : (k:ℝ) < ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self k
    let G := fun t : ℝ => g (v k + ((t - k : ℝ) : ℂ) * (v (k+1) - v k)) * (v (k+1) - v k)
    have cG : ContinuousOn G (Icc (k:ℝ) ((k+1:ℕ):ℝ)) := by
      refine (cg.comp (by fun_prop) fun t ht => ?_).mul continuousOn_const
      apply s k hk
      rw [segment_eq_image']
      refine ⟨t - k,⟨by linarith [ht.1],by have := ht.2; push_cast at this; linarith⟩,?_⟩
      simp [Complex.real_smul]
    have eq : ∀ᵐ t ∂volume.restrict (uIoc (k:ℝ) ((k+1:ℕ):ℝ)),
        G t = g (poly v N t) * deriv (poly v N) t := by
      rw [uIoc_of_le lt.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ev : poly v N =ᶠ[𝓝 t] fun t => v k + ((t - k : ℝ) : ℂ) * (v (k+1) - v k) := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr using polyOn v hk hr
      have d : HasDerivAt (fun t : ℝ => v k + ((t - k : ℝ) : ℂ) * (v (k+1) - v k))
          (v (k+1) - v k) t := by
        simpa using ((((hasDerivAt_id t).sub_const (k:ℝ)).ofReal_comp).mul_const
          (v (k+1) - v k)).const_add (v k)
      rw [(d.congr_of_eventuallyEq ev).deriv,ev.self_of_nhds]
    refine ⟨(cG.intervalIntegrable_of_Icc lt.le).congr_ae eq,?_⟩
    rw [← intervalIntegral.integral_congr_ae_restrict eq]
    have sh := intervalIntegral.integral_comp_sub_right (a := (k:ℝ)) (b := ((k+1:ℕ):ℝ))
      (fun t : ℝ => g (v k + (t : ℂ) * (v (k+1) - v k)) * (v (k+1) - v k)) (k:ℝ)
    refine sh.trans ?_
    rw [show ((k+1:ℕ):ℝ) - k = 1 by push_cast; ring,sub_self,intervalIntegral.integral_mul_const]
    rfl
  have i := IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k:ℝ)) fun k hk => (piece k hk).1
  have q := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ))
    fun k hk => (piece k hk).1
  simp only [Nat.cast_zero] at i q
  exact ⟨i,q.symm.trans (Finset.sum_congr rfl fun k hk => (piece k (Finset.mem_range.mp hk)).2)⟩

/-- The real part of the integral of `g` over a chain is the difference of the values of `u`. -/
lemma chainRe (hu : Harmonic U u) {x y w : ℂ} (p : Chain U (grad u) x y w) : w.re = u y - u x := by
  induction p with
  | refl => simp
  | @step y w z _ s ih =>
    have m (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : y + t * (z - y) ∈ U := by
      apply s
      rw [segment_eq_image']
      exact ⟨t,ht,by simp [Complex.real_smul]⟩
    have c : ContinuousOn (fun t : ℝ => grad u (y + t * (z - y))) (Icc 0 1) :=
      (gradCont hu).comp (by fun_prop) m
    have i := (c.mul (continuousOn_const (c := z - y))).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have q : (edge (grad u) y z).re = u z - u y := by
      unfold edge
      rw [← intervalIntegral.integral_mul_const]
      have r := reCLM.intervalIntegral_comp_comm i
      refine r.symm.trans ?_
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (f := fun t : ℝ => u (y + t * (z - y)))
        (f' := fun t : ℝ => reCLM (grad u (y + t * (z - y)) * (z - y))) (fun t ht => ?_)
        ((reCLM.continuous.comp_continuousOn (c.mul continuousOn_const)).intervalIntegrable_of_Icc
          zero_le_one)
      · refine ftc.trans ?_
        simp
      rw [uIcc_of_le zero_le_one] at ht
      have du := ((hu _ (m t ht)).1.differentiableAt (by decide)).hasFDerivAt
      have dl : HasDerivAt (fun t : ℝ => y + t * (z - y)) (z - y) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (z - y)).const_add y
      have q := du.comp_hasDerivAt t dl
      refine q.congr_deriv ?_
      rw [apart]
      simp [grad]
    rw [add_re,ih,q]
    ring

/-- With (b) the integral of `g` over a closed chain is zero. -/
lemma closedChain (hu : Harmonic U u) (h : NoPeriods U u) {x w : ℂ}
    (p : Chain U (grad u) x x w) : w = 0 := by
  have r : w.re = 0 := by simpa using chainRe hu p
  obtain ⟨N,v,h0,hN,s,e⟩ := p.data
  refine Complex.ext r ?_
  rcases N.eq_zero_or_pos with z|pN
  · simp [e,z]
  have path := polyPath pN s
  obtain ⟨i,q⟩ := polyIntegral (gradCont hu) s
  have start : poly v N 0 = v 0 := by
    have := polyOn v pN (s := 0) ⟨by simp,by simp⟩
    simpa using this
  have stop : poly v N N = v N := by
    have := polyOn v (k := N-1) (N := N) (by omega) (s := N)
      ⟨by exact_mod_cast Nat.sub_le N 1,by rw [Nat.sub_add_cancel pN]⟩
    rw [Nat.sub_add_cancel pN] at this
    rw [this,Nat.cast_sub pN]
    simp
  have z := h _ 0 N path (by rw [start,stop,h0,hN])
  rw [← imPeriod i,q,← e] at z
  exact z

/-- The integral over the segment from `a` to `z` as a function of `z` has the derivative `g(a)`
at `a`. -/
lemma edgeDeriv {a : ℂ} (hg : ∀ᶠ z in 𝓝 a, ContinuousAt g z) : HasDerivAt (edge g a) (g a) a := by
  let L := StrongDual.smulRightL ℂ ℂ ℂ 1
  have d : HasFDerivAt (fun b => curveIntegral (fun z => L (g z)) (Path.segment a b)) (L (g a)) a :=
    HasFDerivAt.curveIntegral_segment_source' (hg.mono fun z hz => L.continuous.continuousAt.comp hz)
  have e : (fun b => curveIntegral (fun z => L (g z)) (Path.segment a b)) = edge g a := by
    funext b
    rw [curveIntegral_segment,edge,← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [L,AffineMap.lineMap_apply,Complex.real_smul,mul_comm,add_comm]
  rw [e] at d
  have q := d.hasDerivAt
  simpa [L] using q

/-- ana.potential.conjugate.proof, step 2, from (b) to (a). -/
theorem periodsReal (op : IsOpen U) (con : IsConnected U) (hu : Harmonic U u) (h : NoPeriods U u) :
    RealPart U u := by
  obtain ⟨z0,h0⟩ := con.nonempty
  have cg := gradCont hu
  have near (c) (hc : c ∈ U) : ∃ r > 0, ball c r ⊆ U := Metric.isOpen_iff.mp op c hc
  have seg {c z : ℂ} {r : ℝ} (s : ball c r ⊆ U) (hz : z ∈ ball c r) : segment ℝ c z ⊆ U :=
    ((convex_ball c r).segment_subset (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hz))) hz).trans s
  -- Every point of `U` is the end of a polygon from `z0`.
  have reach : ∀ z ∈ U, ∃ w, Chain U (grad u) z0 z w := by
    let A := {z | z ∈ U ∧ ∃ w, Chain U (grad u) z0 z w}
    have oA : IsOpen A := by
      rw [Metric.isOpen_iff]
      rintro z ⟨hz,w,p⟩
      obtain ⟨r,pr,s⟩ := near z hz
      exact ⟨r,pr,fun y hy => ⟨s hy,_,p.step y (seg s hy)⟩⟩
    have sub := con.isPreconnected.subset_of_closure_inter_subset oA ⟨z0,h0,h0,0,Chain.refl⟩
      fun z hz => by
        obtain ⟨r,pr,s⟩ := near z hz.2
        obtain ⟨y,⟨_,w,p⟩,hy⟩ := Metric.mem_closure_iff.mp hz.1 r pr
        refine ⟨hz.2,_,p.step z ?_⟩
        rw [segment_symm]
        exact seg s (by rwa [mem_ball,dist_comm])
    exact fun z hz => (sub hz).2
  choose! W hW using reach
  let f := fun z => (u z0 : ℂ) + W z
  have loc (c) (hc : c ∈ U) : HasDerivAt f (grad u c) c := by
    obtain ⟨r,pr,s⟩ := near c hc
    have d := (edgeDeriv (g := grad u) (a := c) (by
      filter_upwards [op.mem_nhds hc] with z hz using cg.continuousAt (op.mem_nhds hz))).const_add (f c)
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds c pr] with z hz
    have q := closedChain hu h (((hW c hc).step z (seg s hz)).trans (hW z (s hz)).rev)
    simp only [f]
    linear_combination -q
  refine ⟨f,fun z hz => (loc z hz).differentiableAt.differentiableWithinAt,fun z hz => ?_⟩
  have := chainRe hu (hW z hz)
  simp [f,this]

/-- ana.potential.conjugate.proof, step 3. -/
theorem unique (op : IsOpen U) (con : IsConnected U) (hu : Harmonic U u) {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ U) (h₂ : DifferentiableOn ℂ f₂ U) (r₁ : ∀ z ∈ U, (f₁ z).re = u z)
    (r₂ : ∀ z ∈ U, (f₂ z).re = u z) : ∃ c : ℝ, ∀ z ∈ U, f₁ z - f₂ z = I * c := by
  have d₁ := (primitiveIff op con hu h₁).mpr ⟨0,fun z hz => sub_eq_zero.mpr (r₁ z hz)⟩
  have d₂ := (primitiveIff op con hu h₂).mpr ⟨0,fun z hz => sub_eq_zero.mpr (r₂ z hz)⟩
  obtain ⟨z0,h0⟩ := con.nonempty
  have const (z) (hz : z ∈ U) : f₁ z - f₂ z = f₁ z0 - f₂ z0 := by
    refine op.is_const_of_deriv_eq_zero con.isPreconnected (f := fun z => f₁ z - f₂ z)
      (h₁.sub h₂) (fun w hw => ?_) hz h0
    have a := h₁.differentiableAt (op.mem_nhds hw)
    have b := h₂.differentiableAt (op.mem_nhds hw)
    rw [(a.hasDerivAt.fun_sub b.hasDerivAt).deriv,d₁ w hw,d₂ w hw,sub_self]
    rfl
  refine ⟨(f₁ z0 - f₂ z0).im,fun z hz => ?_⟩
  rw [const z hz]
  apply Complex.ext
  · simp [r₁ z0 h0,r₂ z0 h0]
  · simp

/-! ### Step 4: Cauchy's theorem for simply connected sets

In a disc a holomorphic function has a primitive (Mathlib). The primitives over the discs in `U`
differ by constants, so their values form a covering space of `U` with the discrete fibre `ℂ`. For a
simply connected `U` the identity lifts to it. The lift is a primitive on `U`. -/

/-- The complex numbers with the discrete topology. -/
def Fib := ℂ
instance : TopologicalSpace Fib := ⊥
instance : DiscreteTopology Fib := ⟨rfl⟩
/-- The point of the fibre as a complex number. -/
def Fib.val (w : Fib) : ℂ := w
/-- Translation of the fibre. -/
def shift (c : ℂ) (w : Fib) : Fib := (c + w.val : ℂ)

section Covering
variable (r : U → ℝ) (F : U → ℂ → ℂ)

/-- Over the disc with number `i` the point `w` of the fibre stands for the value `F i z + w`. -/
def core (pr : ∀ i, 0 < r i)
    (hF : ∀ i, ∀ z ∈ ball i.val (r i), HasDerivAt (F i) (g z) z) : FiberBundleCore U U Fib where
  baseSet i := {z | z.val ∈ ball i.val (r i)}
  isOpen_baseSet i := isOpen_ball.preimage continuous_subtypeVal
  indexAt := id
  mem_baseSet_at z := mem_ball_self (pr z)
  coordChange i j z w := shift (F i z - F j z) w
  coordChange_self i z _ w := by
    change (F i z - F i z) + w.val = w.val
    rw [sub_self,zero_add]
  continuousOn_coordChange i j := by
    rintro ⟨z,w⟩ ⟨⟨hi,hj⟩,_⟩
    -- The difference of the two primitives is constant near `z`.
    let T := ball i.val (r i) ∩ ball j.val (r j)
    have oT : IsOpen T := isOpen_ball.inter isOpen_ball
    have c : ∀ y ∈ T, F i y - F j y = F i z - F j z := fun y hy =>
      oT.is_const_of_deriv_eq_zero ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
        (f := fun y => F i y - F j y)
        (fun x hx => ((hF i x hx.1).fun_sub (hF j x hx.2)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [((hF i x hx.1).fun_sub (hF j x hx.2)).deriv,sub_self]; rfl) hy ⟨hi,hj⟩
    refine ContinuousAt.continuousWithinAt ?_
    have k : ContinuousAt (fun p : U × Fib => shift (F i z - F j z) p.2) (z,w) :=
      ((continuous_of_discreteTopology (f := shift (F i z - F j z))).comp
        continuous_snd).continuousAt
    refine k.congr ?_
    have ev : ∀ᶠ p : U × Fib in 𝓝 (z,w), p.1.val ∈ T :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt.eventually (oT.mem_nhds ⟨hi,hj⟩)
    filter_upwards [ev] with p hp
    exact congrArg (fun t : ℂ => shift t p.2) (c _ hp).symm
  coordChange_comp i j k z _ w := by
    change (F j z - F k z) + ((F i z - F j z) + w.val) = (F i z - F k z) + w.val
    ring
end Covering

/-- A holomorphic function on a simply connected open set has a primitive. -/
theorem simplyPrimitive (op : IsOpen U) (sc : IsSimplyConnected U) (hg : DifferentiableOn ℂ g U) :
    ∃ S : ℂ → ℂ, ∀ z ∈ U, HasDerivAt S (g z) z := by
  classical
  have near (i : U) : ∃ r > 0, ball i.val r ⊆ U := Metric.isOpen_iff.mp op i i.2
  choose r pr sr using near
  have loc (i : U) : ∃ F : ℂ → ℂ, ∀ z ∈ ball i.val (r i), HasDerivAt F (g z) z := by
    obtain ⟨F,hF⟩ := (convex_ball i.val (r i)).exists_forall_hasDerivWithinAt (hg.mono (sr i))
    exact ⟨F,fun z hz => (hF z hz).hasDerivAt (isOpen_ball.mem_nhds hz)⟩
  choose F hF using loc
  let Z := core (g := g) r F pr hF
  have := sc.simplyConnectedSpace
  have := op.locallyPathConnectedSpace
  obtain ⟨z0,h0⟩ := sc.nonempty
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := Fib) (E := Z.Fiber)
  obtain ⟨s,⟨_,hs⟩,_⟩ := cov.existsUnique_continuousMap_lifts (ContinuousMap.id U)
    (a₀ := ⟨z0,h0⟩) (e₀ := ⟨⟨z0,h0⟩,(0 : ℂ)⟩) rfl
  have ps (z : U) : (s z).proj = z := congrFun hs z
  let val : Z.TotalSpace → ℂ := fun p => F p.proj p.proj.val + Fib.val p.snd
  let S : ℂ → ℂ := fun z => if h : z ∈ U then val (s ⟨z,h⟩) else 0
  refine ⟨S,fun z hz => ?_⟩
  let i : U := ⟨z,hz⟩
  -- In the chart with number `i` the lift is constant near `z`.
  let c : U → Fib := fun y => (Z.localTriv i (s y)).2
  have mem : s i ∈ (Z.localTriv i).source := by
    rw [Z.mem_localTriv_source]
    change (s i).proj.val ∈ ball z (r i)
    rw [ps]
    exact mem_ball_self (pr i)
  have cc : ContinuousAt c i := continuous_snd.continuousAt.comp
    (((Z.localTriv i).continuousOn.continuousAt ((Z.localTriv i).open_source.mem_nhds mem)).comp
      s.continuous.continuousAt)
  have ev : ∀ᶠ y in 𝓝 i, c y = c i := cc.eventually_mem (mem_nhds_discrete.mpr (mem_singleton _))
  have eq (y : U) : val (s y) = F i y + (c y).val := by
    change F (s y).proj (s y).proj.val + Fib.val (s y).snd =
      F i y + ((F (s y).proj (s y).proj.val - F i (s y).proj.val) + Fib.val (s y).snd)
    rw [ps y]
    ring
  have ev' : S =ᶠ[𝓝 z] fun y => F i y + (c i).val := by
    have q := op.isOpenEmbedding_subtypeVal.map_nhds_eq i
    change ∀ᶠ y in 𝓝 i.val, S y = F i y + (c i).val
    rw [← q,eventually_map]
    filter_upwards [ev] with y hy
    simp only [S,y.2,dite_true]
    exact (eq y).trans (congrArg (fun t : Fib => F i y + t.val) hy)
  exact ((hF i z (mem_ball_self (pr i))).add_const _).congr_of_eventuallyEq ev'

/-- ana.potential.conjugate.proof, step 4. -/
theorem simplyPeriods (op : IsOpen U) (sc : IsSimplyConnected U) (hu : Harmonic U u) :
    NoPeriods U u := by
  obtain ⟨S,hS⟩ := simplyPrimitive op sc (gradHol hu)
  intro γ a b p cl
  obtain ⟨i,q⟩ := along p (gradCont hu) hS
  rw [← imPeriod i,q,cl,sub_self,zero_im]

/-- ana.potential.conjugate.proof. The equivalence of (a) and (b), uniqueness up to a constant `ic`
(and each such constant is allowed), and the case of simply connected sets. -/
theorem conjugate (op : IsOpen U) (con : IsConnected U) (hu : Harmonic U u) :
    (RealPart U u ↔ NoPeriods U u) ∧
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f U → (∀ z ∈ U, (f z).re = u z) → ∀ h : ℂ → ℂ,
      (DifferentiableOn ℂ h U ∧ ∀ z ∈ U, (h z).re = u z) ↔ ∃ c : ℝ, ∀ z ∈ U, h z = f z + I * c) ∧
    (IsSimplyConnected U → RealPart U u ∧ NoPeriods U u) := by
  refine ⟨⟨realPeriods op con hu,periodsReal op con hu⟩,fun f df rf h => ⟨?_,?_⟩,fun sc => ?_⟩
  · rintro ⟨dh,rh⟩
    obtain ⟨c,e⟩ := unique op con hu dh df rh rf
    exact ⟨c,fun z hz => by rw [← e z hz]; ring⟩
  · rintro ⟨c,e⟩
    refine ⟨(df.add_const (I * c)).congr e,fun z hz => ?_⟩
    rw [e z hz]
    simp [rf z hz]
  · have q := simplyPeriods op sc hu
    exact ⟨periodsReal op con hu q,q⟩

end Arche.Lessons.Potential.Conjugate
