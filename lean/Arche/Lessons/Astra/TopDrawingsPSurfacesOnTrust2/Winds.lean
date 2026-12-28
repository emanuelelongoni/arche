import Mathlib
import Arche.Lessons.VectorFields.RotationSum

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Winds

open Matrix Set Arche.Lessons.VectorFields.Rotation
open scoped ComplexConjugate
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

/-- Step 2. In the coordinates of a chart, the positive square root of the metric. -/
def root (G : M) : M :=
  (Real.sqrt (G.trace + 2 * Real.sqrt G.det))⁻¹ • (G + Real.sqrt G.det • (1 : M))

lemma denom {G : M} (h : G.PosDef) : 0 < G.trace + 2 * Real.sqrt G.det :=
  add_pos h.trace_pos (mul_pos two_pos (Real.sqrt_pos.mpr h.det_pos))

lemma positive {G : M} (h : G.PosDef) : (root G).PosDef :=
  (h.add (PosDef.one.smul (Real.sqrt_pos.mpr h.det_pos))).smul
    (inv_pos.mpr (Real.sqrt_pos.mpr (denom h)))

lemma square {G : M} (h : G.PosDef) : root G * root G = G := by
  let d := Real.sqrt G.det
  have d2 : d^2 = G 0 0 * G 1 1 - G 0 1 * G 1 0 :=
    (Real.sq_sqrt h.det_pos.le).trans (det_fin_two _)
  have eq : (G + d • (1:M)) * (G + d • (1:M)) = (G.trace + 2*d) • G := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, trace_fin_two] <;>
      first | ring1 | linear_combination d2
  unfold root
  rw [smul_mul_assoc, mul_smul_comm, eq, smul_smul, smul_smul, ← sq, inv_pow,
    Real.sq_sqrt (denom h).le, inv_mul_cancel₀ (denom h).ne', one_smul]

lemma root_cont {X : Type*} [TopologicalSpace X] {S : Set X} {G : X → M}
    (c : ContinuousOn G S) (h : ∀ t ∈ S, (G t).PosDef) : ContinuousOn (fun t => root (G t)) S := by
  have dt := (continuous_id.matrix_det (n := Fin 2) (R := ℝ)).comp_continuousOn c
  have tr := (continuous_id.matrix_trace (n := Fin 2) (R := ℝ)).comp_continuousOn c
  exact (((tr.add (continuousOn_const.mul dt.sqrt)).sqrt).inv₀
    (fun t ht => (Real.sqrt_pos.mpr (denom (h t ht))).ne')).smul
      (c.add (dt.sqrt.smul continuousOn_const))

def act (A : M) (z : ℂ) : ℂ :=
  ⟨A 0 0 * z.re + A 0 1 * z.im, A 1 0 * z.re + A 1 1 * z.im⟩

lemma act_cont : Continuous (fun x : M × ℂ => act x.1 x.2) := by
  rw [show (fun x : M × ℂ => act x.1 x.2) =
    (fun x : M × ℂ => ((x.1 0 0 * x.2.re + x.1 0 1 * x.2.im : ℝ) : ℂ) +
      (x.1 1 0 * x.2.re + x.1 1 1 * x.2.im : ℝ) * Complex.I) by
    funext x; apply Complex.ext <;> simp [act]]
  fun_prop

lemma act_ne {A : M} (h : A.PosDef) {z : ℂ} (hz : z ≠ 0) : act A z ≠ 0 := by
  intro he
  have eq : A *ᵥ ![z.re,z.im] = A *ᵥ 0 := by
    rw [mulVec_zero]
    ext i
    fin_cases i
    · simpa [mulVec, dotProduct, Fin.sum_univ_two, act] using congrArg Complex.re he
    · simpa [mulVec, dotProduct, Fin.sum_univ_two, act] using congrArg Complex.im he
  have n := mulVec_injective_of_isUnit h.isUnit eq
  exact hz (Complex.ext (congrFun n 0) (congrFun n 1))

def q (G : M) (v w : ℂ) := act (root G) v * conj (act (root G) w)

lemma q_ne {G : M} {v w : ℂ} (h : G.PosDef) (hv : v ≠ 0) (hw : w ≠ 0) :
    q G v w ≠ 0 :=
  mul_ne_zero (act_ne (positive h) hv) ((map_ne_zero _).mpr (act_ne (positive h) hw))

lemma gram {G : M} (h : G.PosDef) : (root G)ᵀ * root G = G := by
  rw [← conjTranspose_eq_transpose_of_trivial, (positive h).isHermitian.eq, square h]

lemma act_mul (A B : M) (v : ℂ) : act A (act B v) = act (A*B) v := by
  apply Complex.ext <;> simp [act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The metric pairing and signed area are the two components of the comparison. -/
def pairing (G : M) (v w : ℂ) :=
  v.re * (act G w).re + v.im * (act G w).im

def area (v w : ℂ) := v.re * w.im - v.im * w.re

lemma area_act (A : M) (v w : ℂ) : area (act A v) (act A w) = A.det * area v w := by
  simp [area, act, Matrix.det_fin_two]
  ring

lemma components (A : M) (v w : ℂ) :
    (act A v * conj (act A w)).re = pairing (Aᵀ * A) v w ∧
    (act A v * conj (act A w)).im = - (A.det * area v w) := by
  rw [← area_act]
  constructor <;> simp [pairing, area, act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Step 3. Apply the chart derivative to both fields. The Gram matrices agree;
the signed areas agree up to the sign of the chart determinant. -/
theorem chart {G H A : M} (g : G.PosDef) (h : H.PosDef) (e : G = Aᵀ * H * A)
    (v w : ℂ) :
    (0 < A.det → q H (act A v) (act A w) = q G v w) ∧
    (A.det < 0 → q H (act A v) (act A w) = conj (q G v w)) := by
  let B := root H * A
  have bg : Bᵀ * B = G := by
    unfold B
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (root H)ᵀ, gram h, ← Matrix.mul_assoc, ← e]
  have sq : B.det^2 = (root G).det^2 := by
    simpa [Matrix.det_mul, pow_two] using congrArg Matrix.det (bg.trans (gram g).symm)
  have hd := (positive g).det_pos
  have hh := (positive h).det_pos
  unfold q
  rw [act_mul, act_mul]
  change (0 < A.det → act B v * conj (act B w) = _) ∧
    (A.det < 0 → act B v * conj (act B w) = _)
  obtain ⟨r,i⟩ := components B v w
  obtain ⟨r',i'⟩ := components (root G) v w
  rw [bg] at r
  rw [gram g] at r'
  constructor
  · intro d
    have b : 0 < B.det := by unfold B; rw [Matrix.det_mul]; exact mul_pos hh d
    have eq : B.det = (root G).det := by nlinarith
    apply Complex.ext
    · exact r.trans r'.symm
    · rw [i,i',eq]
  · intro d
    have b : B.det < 0 := by unfold B; rw [Matrix.det_mul]; exact mul_neg_of_pos_of_neg hh d
    have eq : B.det = -(root G).det := by nlinarith
    apply Complex.ext
    · rw [Complex.conj_re, r,r']
    · rw [Complex.conj_im, i,i',eq]; ring

variable {a b : ℝ}

lemma act_cont_on {X : Type*} [TopologicalSpace X] {S : Set X} {A : X → M} {v : X → ℂ}
    (ha : ContinuousOn A S) (hv : ContinuousOn v S) :
    ContinuousOn (fun x => act (A x) (v x)) S := by
  change ContinuousOn ((fun p : M × ℂ => act p.1 p.2) ∘ (fun t => (A t, v t))) S
  apply act_cont.comp_continuousOn
  exact ha.prodMk hv

lemma transformed {G : ℝ → M} {v : ℝ → ℂ} (c : ContinuousOn G (Icc a b))
    (h : ∀ t ∈ Icc a b, (G t).PosDef) (cv : ContinuousOn v (Icc a b)) :
    ContinuousOn (fun t => act (root (G t)) (v t)) (Icc a b) :=
  act_cont_on (root_cont c h) cv

lemma straight {G : ℝ → M} {v : ℝ → ℂ} (hab : a ≤ b)
    (c : ContinuousOn G (Icc a b)) (h : ∀ t ∈ Icc a b, (G t).PosDef) (cg : G a = G b)
    (cv : ContinuousOn v (Icc a b)) (nv : ∀ t ∈ Icc a b, v t ≠ 0) (cl : v a = v b) :
    rot (fun t => act (root (G t)) (v t)) a b = rot v a b := by
  let H (p : ℝ × ℝ) := act ((1-p.1) • root (G p.2) + p.1 • (1:M)) (v p.2)
  have cont : ContinuousOn H (Icc 0 1 ×ˢ Icc a b) := by
    have hg := (root_cont c h).comp (continuous_snd.continuousOn (s := Icc (0:ℝ) 1 ×ˢ Icc a b))
      (fun _ hx => hx.2)
    have hv := cv.comp (continuous_snd.continuousOn (s := Icc (0:ℝ) 1 ×ˢ Icc a b))
      (fun _ hx => hx.2)
    unfold H
    apply act_cont_on _ hv
    exact ((continuousOn_const.sub continuous_fst.continuousOn).smul
      hg).add (continuous_fst.continuousOn.smul continuousOn_const)
  have nz : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc a b, H p ≠ 0 := by
    rintro ⟨u,t⟩ ⟨⟨hu,hu'⟩,ht⟩
    apply act_ne _ (nv t ht)
    change PosDef ((1-u) • root (G t) + u • (1:M))
    rcases lt_or_eq_of_le hu' with h1 | h1
    · exact ((positive (h t ht)).smul (sub_pos.mpr h1)).add_posSemidef
        (PosSemidef.one.smul hu)
    · change u = 1 at h1; simp [h1, PosDef.one]
  have e := rot_homotopy hab cont nz (fun u _ => by simp [H,cg,cl])
  have one (z : ℂ) : act 1 z = z := by apply Complex.ext <;> simp [act]
  simpa [H,one] using e

/-- Step 4. On any closed path the rotation is the difference of the two rotations. -/
theorem difference {G : ℝ → M} {v w : ℝ → ℂ} (hab : a ≤ b)
    (c : ContinuousOn G (Icc a b)) (h : ∀ t ∈ Icc a b, (G t).PosDef) (cg : G a = G b)
    (cv : ContinuousOn v (Icc a b)) (nv : ∀ t ∈ Icc a b, v t ≠ 0) (cl : v a = v b)
    (cw : ContinuousOn w (Icc a b)) (nw : ∀ t ∈ Icc a b, w t ≠ 0) (cl' : w a = w b) :
    rot (fun t => q (G t) (v t) (w t)) a b = rot v a b - rot w a b := by
  have hw := transformed c h cw
  have hn (t) (ht : t ∈ Icc a b) := act_ne (positive (h t ht)) (nw t ht)
  unfold q
  rw [rot_mul (d := fun t => conj (act (root (G t)) (w t))) hab (transformed c h cv) (fun t ht => act_ne (positive (h t ht)) (nv t ht))
      (Complex.continuous_conj.comp_continuousOn hw) (fun t ht => (map_ne_zero _).mpr (hn t ht)),
    rot_conj hab hw hn, straight hab c h cg cv nv cl, straight hab c h cg cw nw cl', sub_eq_add_neg]

/-- Step 6, the signed-area calculation once the two interiors lie on opposite sides. -/
lemma orientation {A : M} {τ τ' n : ℂ} {c : ℝ} (ha : A.det ≠ 0)
    (tangent : act A τ = (c : ℂ) * τ') (left : 0 < area τ n)
    (outside : area τ' (act A n) ≤ 0) :
    area τ' (act A n) < 0 ∧ c * A.det < 0 := by
  have eq : A.det * area τ n = c * area τ' (act A n) := by
    rw [← area_act, tangent]; simp [area]; ring
  have neg := lt_of_le_of_ne outside (fun he => mul_ne_zero ha left.ne' (by rw [eq,he,mul_zero]))
  refine ⟨neg, ?_⟩
  rcases ha.lt_or_gt with h | h
  · have e := mul_neg_of_neg_of_pos h left
    rw [eq] at e
    exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left e neg.le) h
  · have e := mul_pos h left
    rw [eq] at e
    exact mul_neg_of_neg_of_pos (neg_of_mul_pos_left e neg.le) h

structure Arc where
  a : ℝ
  b : ℝ
  ab : a ≤ b
  G : ℝ → M
  v : ℝ → ℂ
  w : ℝ → ℂ
  cg : ContinuousOn G (Icc a b)
  pg : ∀ t ∈ Icc a b, (G t).PosDef
  cv : ContinuousOn v (Icc a b)
  nv : ∀ t ∈ Icc a b, v t ≠ 0
  cw : ContinuousOn w (Icc a b)
  nw : ∀ t ∈ Icc a b, w t ≠ 0

def Arc.Q (p : Arc) (t : ℝ) := q (p.G t) (p.v t) (p.w t)

def Paired (p r : Arc) : Prop := ∃ (φ : ℝ → ℝ) (A : ℝ → M),
    ContinuousOn φ (Icc r.a r.b) ∧ MapsTo φ (Icc r.a r.b) (Icc p.a p.b) ∧
    (∀ t ∈ Icc r.a r.b, p.G (φ t) = (A t)ᵀ * r.G t * A t ∧
      r.v t = act (A t) (p.v (φ t)) ∧ r.w t = act (A t) (p.w (φ t))) ∧
    (((∀ t ∈ Icc r.a r.b, 0 < (A t).det) ∧ φ r.a = p.b ∧ φ r.b = p.a) ∨
     ((∀ t ∈ Icc r.a r.b, (A t).det < 0) ∧ φ r.a = p.a ∧ φ r.b = p.b))

lemma edge {p r : Arc} (h : Paired p r) : rot r.Q r.a r.b = -rot p.Q p.a p.b := by
  obtain ⟨φ,A,c,m,e,s⟩ := h
  have cp : ContinuousOn p.Q (Icc p.a p.b) :=
    (transformed p.cg p.pg p.cv).mul
      (Complex.continuous_conj.comp_continuousOn (transformed p.cg p.pg p.cw))
  have np (t) (ht : t ∈ Icc p.a p.b) : p.Q t ≠ 0 := q_ne (p.pg t ht) (p.nv t ht) (p.nw t ht)
  rcases s with ⟨d,i,j⟩ | ⟨d,i,j⟩
  · refine Eq.trans (rot_congr ?_) (rot_reverse p.ab r.ab cp np c m i j)
    intro t ht
    obtain ⟨g,v,w⟩ := e t ht
    unfold Arc.Q
    rw [v,w]
    exact (chart (p.pg _ (m ht)) (r.pg t ht) g _ _).1 (d t ht)
  · rw [← rot_comp p.ab r.ab cp np c m i j]
    refine Eq.trans (rot_congr ?_) (rot_conj (c := fun t => p.Q (φ t)) r.ab (cp.comp c m)
      (fun t ht => np _ (m ht)))
    intro t ht
    obtain ⟨g,v,w⟩ := e t ht
    unfold Arc.Q
    rw [v,w]
    exact (chart (p.pg _ (m ht)) (r.pg t ht) g _ _).2 (d t ht)

/-- Step 7. Sum over oriented edge occurrences paired by the change of chart. -/
theorem cancel {ι : Type*} [Fintype ι] (p : ι → Arc) (σ : Equiv.Perm ι)
    (h : ∀ i, Paired (p i) (p (σ i))) :
    (∑ i, rot (p i).Q (p i).a (p i).b) = 0 := by
  have e := Equiv.sum_comp σ (fun i => rot (p i).Q (p i).a (p i).b)
  simp only [fun i => edge (h i), Finset.sum_neg_distrib] at e
  linarith
open Arche.Lessons.VectorFields.RotationSum Filter
open scoped Topology

structure Strip where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  cd : c < d
  l : ℝ → ℝ
  u : ℝ → ℝ
  cl : ContinuousOn l (Icc a b)
  cu : ContinuousOn u (Icc a b)
  bounds : ∀ x ∈ Icc a b, c ≤ l x ∧ l x ≤ u x ∧ u x ≤ d

namespace Strip
variable (s : Strip)

def base (z : ℂ) := max s.a (min s.b z.re)
def pull (z : ℂ) : ℂ := ⟨s.base z, max (s.l (s.base z)) (min (s.u (s.base z)) z.im)⟩
def region : Set ℂ := {z | z.re ∈ Icc s.a s.b ∧ z.im ∈ Icc (s.l z.re) (s.u z.re)}
def inside : Set ℂ := {z | z.re ∈ Ioo s.a s.b ∧ z.im ∈ Ioo (s.l z.re) (s.u z.re)}
def border := s.pull ∘ frame s.a s.b s.c s.d

lemma base_mem (z : ℂ) : s.base z ∈ Icc s.a s.b :=
  ⟨le_max_left _ _,max_le s.ab.le (min_le_left _ _)⟩

lemma mem (z : ℂ) : s.pull z ∈ s.region :=
  ⟨s.base_mem z, le_max_left _ _, max_le (s.bounds _ (s.base_mem z)).2.1 (min_le_left _ _)⟩

lemma id_on {z : ℂ} (h : z ∈ s.region) : s.pull z = z := by
  have e : s.base z = z.re := by simp [base,min_eq_right h.1.2,max_eq_right h.1.1]
  simp [pull,e,min_eq_right h.2.2,max_eq_right h.2.1]

lemma restrict {z : ℂ} (h : s.pull z ∈ s.inside) : s.pull z = z := by
  have aux {x y t : ℝ} (hx : max x (min y t) ∈ Ioo x y) : max x (min y t) = t := by
    rcases le_total (min y t) x with k|k
    · exact False.elim (hx.1.ne (max_eq_left k).symm)
    rw [max_eq_right k] at hx ⊢
    rcases le_total y t with j|j
    · exact False.elim (hx.2.ne (min_eq_left j))
    exact min_eq_right j
  exact Complex.ext (aux h.1) (aux h.2)

lemma cont : Continuous s.pull := by
  have cb : Continuous s.base := by unfold base; fun_prop
  have h := s.cl.comp_continuous cb s.base_mem
  have k := s.cu.comp_continuous cb s.base_mem
  have eq : s.pull = fun z => (s.base z : ℂ) +
      ((max (s.l (s.base z)) (min (s.u (s.base z)) z.im) : ℝ) : ℂ) * Complex.I := by
    funext z; exact Complex.mk_eq_add_mul_I _ _
  rw [eq]
  exact (Complex.continuous_ofReal.comp cb).add
    ((Complex.continuous_ofReal.comp (h.max (k.min Complex.continuous_im))).mul continuous_const)

lemma core {z : ℂ} (h : z ∈ s.inside) : z ∈ Core s.a s.b s.c s.d := by
  obtain ⟨l,_,u⟩ := s.bounds z.re (Ioo_subset_Icc_self h.1)
  exact ⟨h.1,l.trans_lt h.2.1, h.2.2.trans_le u⟩

lemma near {z : ℂ} (h : z ∈ s.inside) : ∀ᶠ w in 𝓝 z, s.pull w = w := by
  have m : Icc s.a s.b ∈ 𝓝 z.re := Icc_mem_nhds h.1.1 h.1.2
  have l := (s.cl.continuousAt m).comp (Complex.continuous_re.continuousAt (x := z))
  have u := (s.cu.continuousAt m).comp (Complex.continuous_re.continuousAt (x := z))
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds m,
    l.eventually_lt Complex.continuous_im.continuousAt h.2.1,
    Complex.continuous_im.continuousAt.eventually_lt u h.2.2] with w hw hl hu
  exact s.id_on ⟨hw,hl.le,hu.le⟩

structure Field where
  v : ℂ → ℂ
  cv : ContinuousOn v s.region
  Z : Finset ℂ
  zeros : ∀ z, z ∈ Z ↔ z ∈ s.region ∧ v z = 0
  interior : ∀ z ∈ Z, z ∈ s.inside
  N : ℂ → ℝ
  index : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, circ v z r = N z

/-- Step 5. Use the clamped rectangle frame as the strip border parametrisation,
including any pauses along the two vertical sides. -/
theorem local_sum (f : s.Field) :
    rot (fun t => f.v (s.border t)) 0 4 = ∑ z ∈ f.Z, f.N z := by
  refine sum_index (g := f.v ∘ s.pull) f.N f.Z.card s.ab s.cd
    (f.cv.comp s.cont.continuousOn (fun _ _ => s.mem _)) f.Z le_rfl ?_
    (fun z hz => s.core (f.interior z hz)) ?_
  · intro z
    constructor
    · intro hz
      have h := s.core (f.interior z hz)
      obtain ⟨m,e⟩ := (f.zeros z).mp hz
      exact ⟨⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩, by simp [s.id_on m,e]⟩
    · rintro ⟨_,hz⟩
      have e := (f.zeros _).mpr ⟨s.mem z,hz⟩
      rwa [s.restrict (f.interior _ e)] at e
  · intro z hz
    obtain ⟨δ,hd,k⟩ := Metric.eventually_nhds_iff_ball.mp (s.near (f.interior z hz))
    filter_upwards [Ioo_mem_nhdsGT hd,f.index z hz] with r hr ir
    rw [← ir]
    apply rot_congr
    intro t _
    simp only [Function.comp_apply]
    congr 1
    apply k
    simpa [Metric.mem_ball,dist_eq_norm,Complex.norm_exp_ofReal_mul_I,abs_of_pos hr.1] using hr.2
end Strip

structure Face where
  s : Strip
  v : s.Field
  w : s.Field
  G : ℂ → M
  cg : ContinuousOn G s.region
  pg : ∀ z ∈ s.region, (G z).PosDef
  n : ℕ
  cut : ℕ → ℝ
  mono : Monotone cut
  start : cut 0 = 0
  stop : cut n = 4

namespace Face
variable (f : Face)

lemma bcont : Continuous f.s.border := f.s.cont.comp (continuous_frame _ _ _ _)

lemma nz (u : f.s.Field) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : u.v (f.s.border t) ≠ 0 := by
  intro h
  have k := u.interior _ ((u.zeros _).mpr ⟨f.s.mem _,h⟩)
  have e := f.s.restrict k
  have r := f.s.core k
  rw [e] at r
  exact (frame_mem f.s.ab.le f.s.cd.le ht).2 r

lemma cut_mem {i : ℕ} (hi : i ≤ f.n) : f.cut i ∈ Icc (0:ℝ) 4 :=
  ⟨f.start ▸ f.mono (Nat.zero_le i), f.stop ▸ f.mono hi⟩

lemma sub (i : Fin f.n) : Icc (f.cut i) (f.cut (i.val+1)) ⊆ Icc (0:ℝ) 4 :=
  Icc_subset_Icc (f.cut_mem i.isLt.le).1 (f.cut_mem i.isLt).2

def arc (i : Fin f.n) : Arc where
  a := f.cut i
  b := f.cut (i.val+1)
  ab := f.mono (Nat.le_succ _)
  G := f.G ∘ f.s.border
  v := f.v.v ∘ f.s.border
  w := f.w.v ∘ f.s.border
  cg := f.cg.comp f.bcont.continuousOn (fun _ _ => f.s.mem _)
  pg := fun _ _ => f.pg _ (f.s.mem _)
  cv := f.v.cv.comp f.bcont.continuousOn (fun _ _ => f.s.mem _)
  nv := fun t ht => f.nz _ t (f.sub i ht)
  cw := f.w.cv.comp f.bcont.continuousOn (fun _ _ => f.s.mem _)
  nw := fun t ht => f.nz _ t (f.sub i ht)

def comparison (t : ℝ) :=
  q (f.G (f.s.border t)) (f.v.v (f.s.border t)) (f.w.v (f.s.border t))

theorem total :
    (∑ i, rot (f.arc i).Q (f.arc i).a (f.arc i).b) =
      (∑ z ∈ f.v.Z, f.v.N z) - ∑ z ∈ f.w.Z, f.w.N z := by
  have cm : MapsTo f.s.border (Icc (0:ℝ) 4) f.s.region := fun _ _ => f.s.mem _
  have g := f.cg.comp f.bcont.continuousOn cm
  have v := f.v.cv.comp f.bcont.continuousOn cm
  have w := f.w.cv.comp f.bcont.continuousOn cm
  have p (t : ℝ) (_ : t ∈ Icc (0:ℝ) 4) := f.pg (f.s.border t) (f.s.mem _)
  have cc : ContinuousOn f.comparison (Icc 0 4) :=
    (transformed g p v).mul (Complex.continuous_conj.comp_continuousOn (transformed g p w))
  have ne (t) (ht : t ∈ Icc (0:ℝ) 4) : f.comparison t ≠ 0 :=
    q_ne (p t ht) (f.nz _ t ht) (f.nz _ t ht)
  have cl : f.s.border 0 = f.s.border 4 := congrArg f.s.pull frame_closed
  have le : (0:ℝ) ≤ 4 := by norm_num
  obtain ⟨θ,hθ⟩ := pathAngle cc ne
  calc
    _ = ∑ i : Fin f.n, (θ (f.cut (i.val+1)) - θ (f.cut i.val)) / (2 * Real.pi) := by
      apply Finset.sum_congr rfl
      intro i _
      exact rot_along ne hθ (φ := id) (f.arc i).ab continuousOn_id (f.sub i)
    _ = rot f.comparison 0 4 := by
      rw [← Finset.sum_div,rot_eq le ne hθ]
      congr 1
      have e := Finset.sum_range_sub (fun i => θ (f.cut i)) f.n
      rw [← Fin.sum_univ_eq_sum_range, f.start, f.stop] at e
      exact e
    _ = _ := by
      rw [← f.s.local_sum f.v, ← f.s.local_sum f.w]
      exact difference le g p (congrArg f.G cl) v (f.nz f.v) (congrArg f.v.v cl)
        w (f.nz f.w) (congrArg f.w.v cl)
end Face

/-- For a finite family of strips with paired edge occurrences the two sums of
local indices agree. The pairing specifies the chart derivative, coordinate and
metric changes, and the direction of traversal on the other side of each edge. -/
theorem certificate {ι : Type*} [Fintype ι] (f : ι → Face)
    (σ : Equiv.Perm (Σ i, Fin (f i).n))
    (h : ∀ e, Paired ((f e.1).arc e.2) ((f (σ e).1).arc (σ e).2)) :
    (∑ i, ∑ z ∈ (f i).v.Z, (f i).v.N z) = ∑ i, ∑ z ∈ (f i).w.Z, (f i).w.N z := by
  have k := cancel (fun e : Σ i, Fin (f i).n => (f e.1).arc e.2) σ h
  rw [Fintype.sum_sigma] at k
  simp only [Face.total, Finset.sum_sub_distrib] at k
  exact sub_eq_zero.mp k

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Winds
