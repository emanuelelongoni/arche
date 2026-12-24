import Mathlib

noncomputable section
namespace Arche.Lessons.Haar.Mean
open Set
variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]

abbrev F (G : Type) [MetricSpace G] := C(G, ℝ)
abbrev Op (G : Type) [MetricSpace G] [CompactSpace G] := F G →L[ℝ] F G
def τ (b : Bool) (g x : G) := if b then x*g else g*x
def tr (b : Bool) (g : G) : Op G :=
  ContinuousMap.compCLM ℝ ℝ ⟨τ b g, by unfold τ; cases b <;> simp <;> fun_prop⟩
def K (c : ℝ) : F G := ContinuousMap.const G c
def av (b : Bool) : Set (Op G) := convexHull ℝ (range (tr b))
def Q (b : Bool) (f : F G) := closure ((fun A : Op G => A f) '' av b)

lemma basic (b : Bool) (g : G) : tr b g ∈ av b :=
  subset_convexHull ℝ _ (mem_range_self g)

lemma inductionAv {P : Op G → Prop} {b : Bool}
    (base : ∀ g, P (tr b g))
    (step : ∀ A B, P A → P B → ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 → P (r • A + s • B))
    {A : Op G} (ha : A ∈ av b) : P A :=
  convexHull_min (t := {a | P a}) (range_subset_iff.mpr base)
    (fun {x} hx {y} hy {r s} => step x y hx hy r s) ha

lemma compose {b : Bool} {A B : Op G} (ha : A ∈ av b) (hb : B ∈ av b) :
    A.comp B ∈ av b := by
  have cv := convex_convexHull ℝ (range (tr (G := G) b))
  refine inductionAv (P := fun a => a.comp B ∈ av b) (fun g => ?_) ?_ ha
  · refine inductionAv (P := fun a => (tr b g).comp a ∈ av b) (fun h => ?_) ?_ hb
    · convert basic b (τ b h g) using 1
      ext f x
      change f (τ b h (τ b g x)) = f (τ b (τ b h g) x)
      cases b <;> simp [τ, mul_assoc]
    · intro a d ha hd r s hr hs e
      convert cv ha hd hr hs e using 1
      all_goals rfl
  · intro a d ha hd r s hr hs e
    exact cv ha hd hr hs e

lemma orbit (b : Bool) (f : F G) :
    (fun A : Op G => A f) '' av b = convexHull ℝ (range fun g => tr b g f) := by
  let L : Op G →ₗ[ℝ] F G := { toFun := fun a => a f, map_add' := by intros; rfl,
                              map_smul' := by intros; rfl }
  exact (L.image_convexHull (range (tr b))).trans (by rw [← range_comp]; rfl)

lemma contract {b : Bool} {A : Op G} (ha : A ∈ av b) (f : F G) : ‖A f‖ ≤ ‖f‖ := by
  refine inductionAv (P := fun a => ‖a f‖ ≤ ‖f‖) (fun g =>
    ((tr b g f).norm_le (norm_nonneg f)).mpr (fun x => f.norm_coe_le_norm (τ b g x))) ?_ ha
  intro a d ha hd r s hr hs e
  refine (norm_add_le (r • a f) (s • d f)).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
  linarith [congrArg (fun t : ℝ => t * ‖f‖) e, mul_le_mul_of_nonneg_left ha hr,mul_le_mul_of_nonneg_left hd hs]

lemma compactQ (b : Bool) (f : F G) : IsCompact (Q b f) := by
  let e := (ContinuousMap.isometryEquivBoundedOfCompact G ℝ).toHomeomorph
  unfold Q
  rw [← e.isCompact_image, e.image_closure]
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖f‖)
    (isCompact_closedBall _ _)
  · rintro _ x ⟨_,⟨A,ha,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ((A f).norm_coe_le_norm x).trans (contract ha f)
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hp
  have hc : Continuous fun p : G × G => f (τ b p.1 p.2) := by
    cases b <;> simp [τ] <;> fun_prop
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε hp
  refine ⟨δ,hd,?_⟩
  rintro x y hxy ⟨_,⟨_,⟨A,ha,rfl⟩,rfl⟩⟩
  refine inductionAv (P := fun a => dist (a f x) (a f y) < ε) (fun g =>
    hδ (a := (g,x)) (b := (g,y)) (by simp [Prod.dist_eq,hxy])) ?_ ha
  intro a d ha hd r t hr ht he
  rw [dist_eq_norm] at ha hd ⊢
  change ‖r • a f x + t • d f x - (r • a f y + t • d f y)‖ < ε
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg ht]
  rcases hr.eq_or_lt with h|h
  · subst r; simp at he; simpa [he] using hd
  linarith [mul_lt_mul_of_pos_left ha h, mul_le_mul_of_nonneg_left hd.le ht,
    congrArg (fun z : ℝ => z * ε) he]

lemma stable {b : Bool} {f h : F G} (hh : h ∈ Q b f) {A : Op G} (ha : A ∈ av b) :
    A h ∈ Q b f := by
  apply closure_minimal (t := A ⁻¹' Q b f) _ (isClosed_closure.preimage A.continuous) hh
  rintro _ ⟨B,hb,rfl⟩
  exact subset_closure ⟨A.comp B, compose ha hb, rfl⟩

def peak (f : F G) := sSup (f '' univ)

omit [IsTopologicalGroup G] in
lemma maximum (f : F G) : ∃ x, f x = peak f ∧ ∀ y, f y ≤ peak f := by
  obtain ⟨x, hx, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
  have he : f x = peak f := (IsGreatest.csSup_eq
    (show IsGreatest (f '' univ) (f x) from ⟨mem_image_of_mem _ hx,
      by rintro _ ⟨y,hy,rfl⟩; exact h hy⟩)).symm
  exact ⟨x, he, fun y => (h (mem_univ y)).trans_eq he⟩

lemma cover (b : Bool) (U : Set G) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ s : Finset G, ∀ x, ∃ g ∈ s, τ b g x ∈ U := by
  let V := fun g => τ b g ⁻¹' U
  have op : ∀ g, IsOpen (V g) := fun g => ho.preimage (by unfold τ; cases b <;> simp <;> fun_prop)
  have cov : univ ⊆ ⋃ g, V g := by
    obtain ⟨y,hy⟩ := hne
    intro x _
    apply mem_iUnion.mpr
    refine ⟨if b then x⁻¹*y else y*x⁻¹, ?_⟩
    cases b <;> simp [V, τ, hy]
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V op cov
  exact ⟨s, fun x => by simpa [V] using hs (mem_univ x)⟩

/-- top.haar.mean.proof, step 1. Minimize the maximum and lower it by
a finite cover unless the minimizer is constant. -/
theorem approximate (b : Bool) (f : F G) : ∃ c, K c ∈ Q b f := by
  have cp : Continuous (peak (G := G)) :=
    isCompact_univ.continuous_sSup (f := fun a : F G => ⇑a) continuous_eval
  obtain ⟨h,hh,hm⟩ := (compactQ b f).exists_isMinOn
    ⟨tr b 1 f, subset_closure ⟨_, basic b 1, rfl⟩⟩ cp.continuousOn
  refine ⟨peak h, ?_⟩
  obtain ⟨_,_,ub⟩ := maximum h
  suffices ∀ x, h x = peak h by rwa [← show h = K (peak h) from ContinuousMap.ext this]
  intro x
  by_contra hn
  obtain ⟨s,hs⟩ := cover b {y | h y < peak h} (isOpen_lt h.continuous continuous_const)
    ⟨x, lt_of_le_of_ne (ub x) hn⟩
  have pos : 0 < (s.card : ℝ) := by
    obtain ⟨g,hg,_⟩ := hs x
    exact_mod_cast Finset.card_pos.mpr ⟨g,hg⟩
  let w := (s.card : ℝ)⁻¹
  have sum : ∑ _g ∈ s, w = 1 := by simp [w, pos.ne']
  let a := ∑ g ∈ s, w • tr b g h
  have ha : a ∈ Q b f := by
    have cv : Convex ℝ (Q b f) := by unfold Q; rw [orbit]; exact (convex_convexHull _ _).closure
    exact cv.sum_mem (fun _ _ => inv_nonneg.mpr pos.le) sum (fun g _ => stable hh (basic b g))
  obtain ⟨y,hy,_⟩ := maximum a
  obtain ⟨g,hg,hg'⟩ := hs y
  have low : a y < peak h := by
    unfold a
    rw [ContinuousMap.sum_apply]
    change ∑ i ∈ s, w * h (τ b i y) < _
    calc
      _ < ∑ _i ∈ s, w * peak h := Finset.sum_lt_sum
        (fun i _ => mul_le_mul_of_nonneg_left (ub (τ b i y)) (inv_nonneg.mpr pos.le))
        ⟨g,hg,mul_lt_mul_of_pos_left hg' (inv_pos.mpr pos)⟩
      _ = _ := by rw [← Finset.sum_mul, sum, one_mul]
  exact (not_lt_of_ge (hm ha)) (hy ▸ low)
lemma fixK {b : Bool} {A : Op G} (ha : A ∈ av b) (c : ℝ) : A (K c) = K c := by
  refine inductionAv (P := fun a => a (K c) = K c) (fun _ => rfl) ?_ ha
  intro a d ha hd r s _ _ e
  change r • a (K c) + s • d (K c) = _
  rw [ha,hd,← add_smul,e,one_smul]

lemma exchange {A B : Op G} (ha : A ∈ av false) (hb : B ∈ av true) (f : F G) :
    A (B f) = B (A f) := by
  refine inductionAv (P := fun a => a (B f) = B (a f)) (fun g => ?_) ?_ ha
  · refine inductionAv (P := fun a => tr false g (a f) = a (tr false g f)) (fun h => ?_) ?_ hb
    · ext x
      exact congrArg f (mul_assoc g x h)
    · intro a d ha hd r s _ _ _
      simp [ha,hd]
  · intro a d ha hd r s _ _ _
    simp [ha,hd]

def Near (b : Bool) (f : F G) (c : ℝ) := ∀ ε : ℝ, 0 < ε →
  ∃ A ∈ av (G := G) b, ‖A f - K c‖ < ε

lemma nearQ {b : Bool} {f : F G} {c : ℝ} : Near b f c ↔ K c ∈ Q b f := by
  unfold Near Q
  simp only [Metric.mem_closure_iff, exists_mem_image, dist_comm (K c), dist_eq_norm]

lemma compareSides {f : F G} {c d : ℝ} (hc : Near false f c) (hd : Near true f d) :
    c = d := by
  by_contra hn
  have hp : 0 < ‖(K d : F G) - K c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h => hn (congrArg (fun a : F G => a 1) h.symm)))
  obtain ⟨A,ha,hA⟩ := hc _ (half_pos hp)
  obtain ⟨B,hb,hB⟩ := hd _ (half_pos hp)
  have x := (contract hb _).trans_lt hA
  have y := (contract ha _).trans_lt hB
  rw [map_sub,fixK hb] at x
  rw [map_sub,fixK ha,exchange ha hb,norm_sub_rev] at y
  linarith [norm_sub_le_norm_sub_add_norm_sub (K d) (B (A f)) (K c)]

/-- top.haar.mean.proof steps 2–3 and the common exchange argument of
top.haar.mean.proof-by-random-walk. Both choices of side give one linear functional. -/
theorem assemble (exist : ∀ b, ∀ f : F G, ∃ c, K c ∈ Q b f) :
    ∃ I : F G →ₗ[ℝ] ℝ, (∀ b f c, Near b f c ↔ c = I f) ∧
      ∀ b (A : Op G), A ∈ av b → ∀ f, I (A f) = I f := by
  choose v hv using exist
  let m := v false
  have spec (b : Bool) (f : F G) (c : ℝ) : Near b f c ↔ c = m f := by
    have l := nearQ.mpr (hv false f)
    have r := nearQ.mpr (hv true f)
    have e := compareSides l r
    cases b
    · exact ⟨fun h => (compareSides h r).trans e.symm, fun h => h.symm ▸ l⟩
    · exact ⟨fun h => (compareSides l h).symm, fun h => (h.trans e).symm ▸ r⟩
  have inv (b) (A : Op G) (ha : A ∈ av b) (f) : m (A f) = m f := by
    apply (spec b f _).mp
    intro ε hp
    obtain ⟨B,hb,h⟩ := (spec b (A f) _).mpr rfl ε hp
    exact ⟨B.comp A,compose hb ha,h⟩
  have add (f h) : m (f+h) = m f + m h := by
    symm
    apply (spec false _ _).mp
    intro ε hp
    obtain ⟨A,ha,hA⟩ := (spec false f _).mpr rfl _ (half_pos hp)
    obtain ⟨B,hb,hB⟩ := (spec false (A h) _).mpr rfl _ (half_pos hp)
    rw [inv _ _ ha] at hB
    have x := (contract hb _).trans_lt hA
    rw [map_sub, fixK hb] at x
    refine ⟨B.comp A,compose hb ha,?_⟩
    change ‖B (A (f+h)) - (K (m f) + K (m h))‖ < ε
    rw [map_add,map_add,add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have scale (r : ℝ) (f) : m (r • f) = r * m f := by
    symm
    apply (spec false _ _).mp
    apply nearQ.mpr
    have ht : Continuous (fun x : F G => r • x) := by fun_prop
    apply closure_minimal (t := (fun x : F G => r • x) ⁻¹' Q false (r • f)) _
      (isClosed_closure.preimage ht) (hv false f)
    rintro _ ⟨A,ha,rfl⟩
    exact subset_closure ⟨A,ha,map_smul A r f⟩
  exact ⟨{ toFun := m, map_add' := add, map_smul' := scale },spec,inv⟩
open scoped ComplexOrder
abbrev Z (G : Type) [MetricSpace G] := C(G, ℂ)
def shift (b : Bool) (g : G) (f : Z G) : Z G :=
  ⟨fun x => f (τ b g x), by cases b <;> simp [τ] <;> fun_prop⟩
def rev (f : Z G) : Z G := ⟨fun x => f x⁻¹, by fun_prop⟩
def R (f : Z G) : F G := ⟨fun x => (f x).re, by fun_prop⟩
def D (f : Z G) : F G := ⟨fun x => (f x).im, by fun_prop⟩
def liftR (f : F G) : Z G := ⟨fun x => f x, by fun_prop⟩

def extend (m : F G →ₗ[ℝ] ℝ) : Z G →ₗ[ℂ] ℂ where
  toFun f := ↑(m (R f)) + ↑(m (D f)) * Complex.I
  map_add' f h := by
    rw [show R (f+h) = R f + R h from rfl, show D (f+h) = D f + D h from rfl]
    simp only [map_add, Complex.ofReal_add]
    ring
  map_smul' c f := by
    rw [show R (c • f) = c.re • R f - c.im • D f from rfl,
        show D (c • f) = c.re • D f + c.im • R f from rfl]
    simp only [map_add,map_sub,map_smul,smul_eq_mul,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_mul,RingHom.id_apply]
    apply Complex.ext <;> simp

structure Good (J : Z G →ₗ[ℂ] ℂ) : Prop where
  unit : J 1 = 1
  pos : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ J f
  left : ∀ g f, J (shift false g f) = J f

lemma determine (J : Z G →ₗ[ℂ] ℂ) (hj : Good J) (f : F G) (c : ℝ)
    (hc : K c ∈ Q false f) : J (liftR f) = c := by
  have inv {A : Op G} (ha : A ∈ av false) : J (liftR (A f)) = J (liftR f) := by
    refine inductionAv (b := false) (P := fun a => J (liftR (a f)) = J (liftR f))
      (fun g => hj.left g (liftR f)) ?_ ha
    intro a d ha hd r s _ _ e
    have eq : liftR ((r • a + s • d) f) = (r : ℂ) • liftR (a f) + (s : ℂ) • liftR (d f) := by
      ext x
      change ((r * a f x + s * d f x : ℝ) : ℂ) = (r : ℂ) * (a f x) + (s : ℂ) * (d f x)
      simp
    rw [eq,map_add,map_smul,map_smul,ha,hd,← add_smul,← Complex.ofReal_add,e]
    simp
  have unit (t : ℝ) : J (liftR (K t)) = t := by
    rw [show liftR (K t) = (t : ℂ) • (1 : Z G) by ext; simp [liftR,K],map_smul,hj.unit]
    simp
  have mono {u v : F G} (h : ∀ x, u x ≤ v x) : J (liftR u) ≤ J (liftR v) := by
    rw [← sub_nonneg, ← map_sub]
    apply hj.pos
    intro x
    rw [ContinuousMap.sub_apply, sub_nonneg]
    exact Complex.le_def.mpr ⟨h x,rfl⟩
  let S := {h : F G | ((c - ‖h-K c‖ : ℝ) : ℂ) ≤ J (liftR f) ∧
    J (liftR f) ≤ ((c + ‖h-K c‖ : ℝ) : ℂ)}
  have closed : IsClosed S := by
    exact (isClosed_le (f := fun h : F G => ((c - ‖h-K c‖ : ℝ) : ℂ)) (by fun_prop)
      (continuous_const (y := J (liftR f)))).inter (isClosed_le
        (continuous_const (y := J (liftR f))) (g := fun h : F G => ((c + ‖h-K c‖ : ℝ) : ℂ)) (by fun_prop))
  have mem : K c ∈ S := by
    apply closure_minimal _ closed hc
    rintro _ ⟨a,ha,rfl⟩
    have bd (x : G) : |a f x - c| ≤ ‖a f - K c‖ := (a f - K c).norm_coe_le_norm x
    unfold S
    simp only [mem_ofPred_eq]
    rw [← inv ha, ← unit, ← unit]
    exact ⟨mono (fun x => by change c - _ ≤ a f x; linarith [(abs_le.mp (bd x)).1]),
      mono (fun x => by change a f x ≤ c + _; linarith [(abs_le.mp (bd x)).2])⟩
  simp [S] at mem
  exact le_antisymm mem.2 mem.1

def Result (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] :=
  ∃ I : Z G →ₗ[ℂ] ℂ, Good I ∧ (∀ J, Good J → J = I) ∧
    (∀ g f, I (shift true g f) = I f) ∧ (∀ f, I (rev f) = I f) ∧
    ∀ f, (∀ x, 0 ≤ f x) → f ≠ 0 → 0 < I f

lemma finish (exist : ∀ b, ∀ f : F G, ∃ c, K c ∈ Q b f) : Result G := by
  obtain ⟨m,spec,inv⟩ := assemble exist
  have unit (c : ℝ) : m (K c) = c := by
    symm
    apply (spec false _ _).mp
    exact nearQ.mpr (subset_closure ⟨_,basic false 1,rfl⟩)
  have mono {f h : F G} (hle : ∀ x, f x ≤ h x) : m f ≤ m h := by
    rw [← sub_nonneg,← map_sub]
    have mem := nearQ.mp ((spec false (h-f) _).mpr rfl)
    apply closure_minimal (t := {a : F G | 0 ≤ a 1}) _
      (isClosed_le continuous_const (continuous_eval_const 1)) mem
    rintro _ ⟨A,ha,rfl⟩
    refine inductionAv (b := false) (P := fun a => 0 ≤ a (h-f) 1)
      (fun g => sub_nonneg.mpr (hle (g*1))) ?_ ha
    intro a d ha hd r s hr hs _
    exact add_nonneg (mul_nonneg hr ha) (mul_nonneg hs hd)
  have strict (f : F G) (hf : ∀ x, 0 ≤ f x) (y : G) (hy : 0 < f y) : 0 < m f := by
    obtain ⟨s,hs⟩ := cover false {x | f y/2 < f x} (isOpen_lt continuous_const f.continuous)
      ⟨y, half_lt_self hy⟩
    have e : m (K (f y/2)) ≤ m (∑ g ∈ s, tr false g f) := by
      apply mono
      intro x
      obtain ⟨g,hg,h⟩ := hs x
      rw [ContinuousMap.sum_apply]
      exact le_trans (le_of_lt h) (Finset.single_le_sum
        (f := fun i => tr false i f x) (fun i _ => hf (i*x)) hg)
    rw [unit,map_sum] at e
    by_contra! h
    exact (not_le_of_gt (half_pos hy)) (e.trans (Finset.sum_nonpos
      (fun g _ => (inv _ _ (basic false g) f).trans_le h)))
  let I := extend m
  have trans (b) (g : G) (f : Z G) : I (shift b g f) = I f := by
    change ↑(m (tr b g (R f))) + ↑(m (tr b g (D f))) * Complex.I = _
    rw [inv _ _ (basic b g),inv _ _ (basic b g)]
    rfl
  have real (f : Z G) (hf : ∀ x, 0 ≤ f x) : I f = ↑(m (R f)) := by
    have z : D f = 0 := ContinuousMap.ext fun x => (Complex.nonneg_iff.mp (hf x)).2.symm
    simp [I,extend,z]
  have good : Good I := by
    refine ⟨?_,?_,trans false⟩
    · rw [real 1 (fun _ => zero_le_one)]
      change ((m (K 1) : ℝ) : ℂ) = 1
      rw [unit,Complex.ofReal_one]
    · intro f hf
      rw [real f hf]
      exact Complex.nonneg_iff.mpr ⟨(map_zero m).symm.trans_le
        (mono (h := R f) fun x => (Complex.nonneg_iff.mp (hf x)).1),rfl⟩
  have uniq (J) (hj : Good J) : J = I := by
    have e (u : F G) := determine J hj u _ (nearQ.mp ((spec false u _).mpr rfl))
    apply LinearMap.ext
    intro f
    have de : liftR (R f) + Complex.I • liftR (D f) = f := by
      apply ContinuousMap.ext
      intro x
      change ↑(f x).re + Complex.I * ↑(f x).im = f x
      rw [mul_comm,Complex.re_add_im]
    calc
      J f = J (liftR (R f) + Complex.I • liftR (D f)) := congrArg J de.symm
      _ = I f := by rw [map_add,map_smul,e,e,smul_eq_mul,mul_comm]; rfl
  let J : Z G →ₗ[ℂ] ℂ :=
    { toFun := fun f => I (rev f)
      map_add' := fun f h => map_add I (rev f) (rev h)
      map_smul' := fun c f => map_smul I c (rev f) }
  have revGood : Good J := by
    refine ⟨good.unit,fun f hf => good.pos _ (fun x => hf x⁻¹),?_⟩
    intro g f
    change I (rev (shift false g f)) = I (rev f)
    rw [show rev (shift false g f) = shift true g⁻¹ (rev f) by ext; simp [rev,shift,τ]]
    exact trans _ _ _
  refine ⟨I,good,uniq,trans true,fun f => DFunLike.congr_fun (uniq J revGood) f,?_⟩
  intro f hf hn
  have hp : ∃ y, 0 < R f y := by
    by_contra! h
    apply hn
    exact ContinuousMap.ext fun x => Complex.ext
      (le_antisymm (h x) (Complex.nonneg_iff.mp (hf x)).1) (Complex.nonneg_iff.mp (hf x)).2.symm
  obtain ⟨y,hy⟩ := hp
  rw [real f hf]
  have h := strict (R f) (fun x => (Complex.nonneg_iff.mp (hf x)).1) y hy
  exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨h.le,rfl⟩)
    (fun e => h.ne (congrArg Complex.re e))

/-- top.haar.mean.proof. Existence, uniqueness, both symmetries and strict positivity. -/
theorem mean : Result G := finish approximate

omit [CompactSpace G] in
/-- top.haar.mean.proof and top.haar.mean.proof-by-random-walk, finite group formula. -/
theorem finiteFormula [Fintype G] (J : Z G →ₗ[ℂ] ℂ) (hj : Good J) (f : Z G) :
    J f = (∑ x, f x) / Fintype.card G := by
  have eq : ∑ g, shift false g f = (∑ x, f x) • (1 : Z G) := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    exact Equiv.sum_comp (Equiv.mulRight x) f
  have h := congrArg J eq
  rw [map_sum,map_smul,hj.unit,smul_eq_mul,mul_one] at h
  simp only [hj.left,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)).mpr (by rw [mul_comm]; exact h)
open MeasureTheory
open scoped CompactlySupported

def FullResult (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] :=
  Result G ∧ (∀ [Fintype G] (J : Z G →ₗ[ℂ] ℂ), Good J →
    ∀ f, J f = (∑ x, f x) / Fintype.card G) ∧
  ∀ [MeasurableSpace G] [BorelSpace G] (J : Z G →ₗ[ℂ] ℂ), Good J →
    ∃ ν : Measure G, ∀ f : Z G, (∫ x, f x ∂ν) = J f

lemma completeMean (exist : ∀ b, ∀ f : F G, ∃ c, K c ∈ Q b f) : FullResult G := by
  refine ⟨finish exist,fun J h => finiteFormula J h,?_⟩
  intro ms bs J hj
  obtain ⟨m,spec,_⟩ := assemble exist
  have real (u : F G) := determine J hj u _ (nearQ.mp ((spec false u _).mpr rfl))
  let a : (G →C_c ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => m u.toContinuousMap
      map_add' := fun u v => map_add m u.toContinuousMap v.toContinuousMap
      map_smul' := fun c u => map_smul m c u.toContinuousMap }
  have pos (u) (h : 0 ≤ u) : 0 ≤ a u := by
    have nonneg := hj.pos (liftR u.toContinuousMap) (fun x =>
      Complex.nonneg_iff.mpr ⟨h x,rfl⟩)
    rw [real] at nonneg
    exact (Complex.nonneg_iff.mp nonneg).1
  let L := PositiveLinearMap.mk₀ a pos
  let ν := RealRMK.rieszMeasure L
  refine ⟨ν,fun f => ?_⟩
  have integral (u : F G) : (∫ x, u x ∂ν) = m u :=
    RealRMK.integral_rieszMeasure L ⟨u,HasCompactSupport.of_compactSpace _⟩
  have int (u : Z G) := u.continuous.integrable_of_hasCompactSupport
    (μ := ν) (HasCompactSupport.of_compactSpace _)
  have de : liftR (R f) + Complex.I • liftR (D f) = f := by
    apply ContinuousMap.ext
    intro x
    change ↑(f x).re + Complex.I * ↑(f x).im = f x
    rw [mul_comm,Complex.re_add_im]
  have lift (u : F G) : (∫ x, liftR u x ∂ν) = J (liftR u) := by
    change (∫ x, (u x : ℂ) ∂ν) = _
    rw [integral_complex_ofReal,integral,real]
  suffices ∀ u v : Z G, (∫ x, u x ∂ν) = J u → (∫ x, v x ∂ν) = J v →
      (∫ x, (u + Complex.I • v) x ∂ν) = J (u + Complex.I • v) by
    rw [← de]
    exact this _ _ (lift _) (lift _)
  intro u v hu hv
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  rw [integral_add (int u) ((int v).const_mul _),integral_const_mul,hu,hv,map_add,map_smul]
  rfl

/-- top.haar.mean.proof, including the finite formula and the Riesz remark. -/
theorem certificate : FullResult G := completeMean approximate
end Arche.Lessons.Haar.Mean
