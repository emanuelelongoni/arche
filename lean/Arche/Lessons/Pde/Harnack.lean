import Mathlib
import Arche.Lessons.Pde.PoissonBall
open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Pde.Harnack
open Arche.Lessons.Pde.MeanValue Arche.Lessons.Pde.PoissonBall
variable {n : ℕ} {u : E n → ℝ} {a x : E n} {R : ℝ}

def lo (n : ℕ) (s : ℝ) := (1-s)/(1+s)^(n-1)
def hi (n : ℕ) (s : ℝ) := (1+s)/(1-s)^(n-1)

lemma bounds (hn : 2 ≤ n) (hx : x ∈ B n) (θ : S n) :
    lo n ‖x‖ ≤ K x θ.val ∧ K x θ.val ≤ hi n ‖x‖ := by
  have a : ‖x‖ < 1 := by simpa [B] using hx
  have b := norm_sub_norm_le θ.val x
  rw [norm_sub_rev,show ‖θ.val‖ = 1 by simp] at b
  have c := norm_sub_le x θ.val
  rw [show ‖θ.val‖ = 1 by simp,add_comm] at c
  have d : 0 < 1 - ‖x‖ := sub_pos.mpr a
  have z : 0 ≤ 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have e (t : ℝ) : t^n = t^(n-1)*t := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  constructor
  · refine le_trans (b := (1-‖x‖^2)/(1+‖x‖)^n) ?_
      (div_le_div_of_nonneg_left z (pow_pos (d.trans_le b) _) (pow_le_pow_left₀ (by positivity) c _))
    rw [e]
    unfold lo
    field_simp
    nlinarith
  · refine le_trans (div_le_div_of_nonneg_left z (pow_pos d _) (pow_le_pow_left₀ d.le b _)) ?_
    rw [e]
    unfold hi
    field_simp
    nlinarith

lemma unit (hn : 2 ≤ n) (hu : Harm (B n) u) (cu : ContinuousOn u (closedBall 0 1))
    (pos : ∀ z ∈ closedBall (0:E n) 1, 0 ≤ u z) (hx : x ∈ B n) :
    lo n ‖x‖ * u 0 ≤ u x ∧ u x ≤ hi n ‖x‖ * u 0 := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let g := fun θ : S n => u θ.val
  have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp
    (cu.mono sphere_subset_closedBall)
  obtain ⟨v,_,_,_,form,uniq⟩ := poisson hn g cg
  have eq := uniq u cu hu (fun _ => rfl)
  have f (y : E n) (hy : y ∈ B n) : u y = (area n)⁻¹ * J g weight y :=
    (eq (ball_subset_closedBall hy)).trans ((form y hy).trans (Wform g y).symm)
  have m : u 0 = (area n)⁻¹ * ∫ θ, g θ ∂σ n := by
    simpa [J,weight,K] using f 0 (mem_ball_self one_pos)
  have ig := cg.integrable_of_hasCompactSupport (μ := σ n) (HasCompactSupport.of_compactSpace _)
  have ik : Integrable (fun θ : S n => g θ * K x θ.val) (σ n) := regI regK cg hx
  have ng (θ : S n) : 0 ≤ g θ := pos _ (sphere_subset_closedBall θ.property)
  rw [f x hx,m, mul_left_comm (lo _ _),mul_left_comm (hi _ _) (area n)⁻¹,
    ← integral_const_mul (lo n ‖x‖),← integral_const_mul (hi n ‖x‖)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr areaPos.le)
    exact integral_mono (ig.const_mul (lo n ‖x‖)) ik fun θ => by
      simpa [mul_comm,weight] using mul_le_mul_of_nonneg_right (bounds hn hx θ).1 (ng θ)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr areaPos.le)
  exact integral_mono ik (ig.const_mul (hi n ‖x‖)) fun θ => by
    simpa [mul_comm,weight] using mul_le_mul_of_nonneg_right (bounds hn hx θ).2 (ng θ)

lemma rescale (hu : Harm (ball a R) u) {t : ℝ} (pt : 0 < t) (st : t < R) :
    Harm (B n) (fun y => u (a+t • y)) ∧
    ContinuousOn (fun y => u (a+t • y)) (closedBall 0 1) ∧
    ∀ y ∈ closedBall (0:E n) 1, a+t • y ∈ ball a R := by
  let T := fun y : E n => a+t • y
  have sm : ContDiff ℝ 2 T := by unfold T; fun_prop
  have inside (y : E n) (hy : y ∈ closedBall 0 1) : T y ∈ ball a R := by
    have le : ‖y‖ ≤ 1 := by simpa using hy
    simpa [T,dist_eq_norm,norm_smul,abs_of_pos pt] using
      (mul_le_of_le_one_right pt.le le).trans_lt st
  refine ⟨?_,fun y hy => ((hu _ (inside y hy)).1.continuousAt.comp (f := T)
    sm.continuous.continuousAt).continuousWithinAt,inside⟩
  intro y hy
  have a' := hu _ (inside y (ball_subset_closedBall hy))
  refine ⟨a'.1.comp y sm.contDiffAt,?_⟩
  have chain (f : E n → ℝ) (i : Fin n) (z : E n) (df : DifferentiableAt ℝ f (T z)) :
      D (f ∘ T) i z = t * D f i (T z) := by
    have d := df.hasFDerivAt.comp z
      (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul t).const_add a)
    unfold D
    erw [d.fderiv]
    simp [T]
  have dd (i) : D (D (u ∘ T) i) i y = t * (t * D (D u i) i (T y)) := by
    have eq : D (u ∘ T) i =ᶠ[𝓝 y] fun z => t * (D u i ∘ T) z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact chain u i z ((hu _ (inside z (ball_subset_closedBall hz))).1.differentiableAt (by decide))
    have h : DifferentiableAt ℝ (D u i) (T y) :=
      (dSmooth (k := 1) (v := e i) a'.1).differentiableAt one_ne_zero
    rw [← chain _ i y h]
    change fderiv ℝ (D (u ∘ T) i) y (e i) = _
    rw [eq.fderiv_eq,((h.comp y (sm.differentiable (by decide) y)).hasFDerivAt.const_mul t).fderiv]
    rfl
  change ∑ i, D (D (u ∘ T) i) i y = 0
  simp_rw [dd,← Finset.mul_sum,a'.2,mul_zero]

lemma normalized (hn : 2 ≤ n) (hu : Harm (ball a R) u)
    (pos : ∀ z ∈ ball a R, 0 ≤ u z) (hx : dist x a < R) :
    lo n (dist x a / R) * u a ≤ u x ∧ u x ≤ hi n (dist x a / R) * u a := by
  have b (t : ℝ) (pt : dist x a < t) (st : t < R) :
      lo n (dist x a / t) * u a ≤ u x ∧ u x ≤ hi n (dist x a / t) * u a := by
    have p := dist_nonneg.trans_lt pt
    obtain ⟨h,c,i⟩ := rescale hu p st
    let y := t⁻¹ • (x-a)
    have l : ‖y‖ = dist x a / t := by simp [y,norm_smul,abs_of_pos p,dist_eq_norm,div_eq_inv_mul]
    have m : y ∈ B n := by simp [B,l,(div_lt_one p).mpr pt]
    have d := unit hn h c (fun z hz => pos _ (i z hz)) m
    rw [l,show a+t • y = x by simp [y,smul_inv_smul₀ p.ne']] at d
    simpa using d
  have pr := dist_nonneg.trans_lt hx
  have l : 0 < 1-dist x a/R := sub_pos.mpr ((div_lt_one pr).mpr hx)
  have f : ∀ᶠ t in 𝓝[<] R, lo n (dist x a / t) * u a ≤ u x ∧
      u x ≤ hi n (dist x a / t) * u a := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with t h k
    exact b t k h
  have lt : ContinuousAt (fun t => lo n (dist x a / t) * u a) R := by
    unfold lo
    fun_prop (disch := positivity)
  have ht : ContinuousAt (fun t => hi n (dist x a / t) * u a) R := by
    unfold hi
    fun_prop (disch := positivity)
  exact ⟨le_of_tendsto (lt.continuousWithinAt (s := Iio R)) (f.mono fun _ h => h.1),
    ge_of_tendsto (ht.continuousWithinAt (s := Iio R)) (f.mono fun _ h => h.2)⟩

/-- ana.pde.harnack.proof, part (a). Sharp bounds with the original dimensional factors. -/
theorem oneBall (hn : 2 ≤ n) (hu : Harm (ball a R) u)
    (pos : ∀ z ∈ ball a R, 0 ≤ u z) (hx : dist x a < R) :
    R^(n-2)*(R-dist x a)/(R+dist x a)^(n-1)*u a ≤ u x ∧
    u x ≤ R^(n-2)*(R+dist x a)/(R-dist x a)^(n-1)*u a := by
  have p := dist_nonneg.trans_lt hx
  have z : R^(n-1) = R^(n-2)*R := by rw [← pow_succ,show n-2+1=n-1 by omega]
  have e := normalized hn hu pos hx
  unfold lo hi at e
  rw [show 1+dist x a/R = (R+dist x a)/R by field_simp,
    show 1-dist x a/R = (R-dist x a)/R by field_simp,div_pow,div_pow,z] at e
  simp only [div_div_eq_mul_div,div_mul_eq_mul_div] at e
  convert e using 2 <;> field_simp

variable {U : Set (E n)}
def Good (U : Set (E n)) (f : E n → ℝ) := Harm U f ∧ ∀ z ∈ U, 0 ≤ f z

lemma half (hn : 2 ≤ n) (p : 0 < R) (sub : ball a R ⊆ U)
    (hu : Good U u) (hx : x ∈ ball a (R/2)) :
    u x ≤ 2^n * u a ∧ u a ≤ 2^n * u x := by
  let s := dist x a/R
  have ps : 0 ≤ s := by unfold s; positivity
  have hs : s < 1/2 := (div_lt_iff₀ p).mpr (by linarith [mem_ball.mp hx])
  have pa := hu.2 a (sub (mem_ball_self p))

  obtain ⟨l,h⟩ := normalized (a := a) (R := R) hn (fun z hz => hu.1 z (sub hz))
    (fun z hz => hu.2 z (sub hz)) (show dist x a < R by linarith [mem_ball.mp hx])
  have pow : (2:ℝ)^n = 2*2^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have hi' : hi n s ≤ 2^n := by
    refine (div_le_div₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : 1+s ≤ 2)
      (by positivity : 0 < (1/2:ℝ)^(n-1))
      (pow_le_pow_left₀ (by norm_num) (by linarith : 1/2 ≤ 1-s) (n-1))).trans_eq ?_
    rw [pow,div_pow,one_pow,one_div,div_inv_eq_mul]
  have lo' : 1/2^n ≤ lo n s := by
    rw [pow,← div_div]
    exact div_le_div₀ (by linarith) (by linarith) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  refine ⟨h.trans (mul_le_mul_of_nonneg_right hi' pa),?_⟩
  have j := (mul_le_mul_of_nonneg_right lo' pa).trans l
  rwa [one_div,inv_mul_le_iff₀ (by positivity)] at j

def link (U : Set (E n)) (x y : E n) (k : ℕ) :=
  ∀ f, Good U f → f x ≤ ((2:ℝ)^n)^k * f y

lemma join {y z : E n} {i j : ℕ} (a : link U x y i) (b : link U y z j) :
    link U x z (i+j) := by
  intro f h
  rw [pow_add,mul_assoc]
  exact (a f h).trans (mul_le_mul_of_nonneg_left (b f h) (by positivity))

/-- ana.pde.harnack.proof, part (b). A finite cover by half-balls, finite
chains along paths between their centres and a uniform exponent. -/
theorem compact (hn : 2 ≤ n) (op : IsOpen U) (con : IsConnected U)
    {A : Set (E n)} (ka : IsCompact A) (sub : A ⊆ U) :
    ∃ C : ℝ, ∀ x ∈ A, ∀ y ∈ A, ∀ f, Harm U f → (∀ z ∈ U, 0 ≤ f z) → f x ≤ C * f y := by
  classical
  choose r pr inc using fun a : U => Metric.mem_nhds_iff.mp (op.mem_nhds a.property)
  let V := fun a : U => ball a.val (r a/2)
  have cover : U ⊆ ⋃ a, V a := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (pr _))⟩
  have one (a : U) {z} (hz : z ∈ V a) : link U z a 1 ∧ link U a z 1 := by
    constructor
    · intro f h
      rw [pow_one]
      exact (half hn (pr a) (inc a) h hz).1
    intro f h
    rw [pow_one]
    exact (half hn (pr a) (inc a) h hz).2
  obtain ⟨s,hs⟩ := ka.elim_finite_subcover V (fun _ => isOpen_ball) (sub.trans cover)
  have path (a b : U) : ∃ k, link U a b k := by
    have j := (op.isConnected_iff_isPathConnected.mp con).joinedIn _ a.property _ b.property
    let P := range j.somePath
    have cp : IsPreconnected P := isPreconnected_range j.somePath.continuous
    have sp : P ⊆ U := by
      rintro _ ⟨t,rfl⟩
      exact j.somePath_mem t
    obtain ⟨v,hv⟩ := (isCompact_range j.somePath.continuous).elim_finite_subcover
      V (fun _ => isOpen_ball) (sp.trans cover)
    let L := fun x y => ∃ k, link U x y k ∧ link U y x k
    have pairs : ∀ x ∈ P, ∀ᶠ y in 𝓝[P] x, L x y := by
      intro x hx
      obtain ⟨c,_,hc⟩ := mem_iUnion₂.mp (hv hx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hc)] with y hy
      exact ⟨1+1,join (one c hc).1 (one c hy).2,join (one c hy).1 (one c hc).2⟩
    have tr : ∀ x y z, x ∈ P → y ∈ P → z ∈ P → L x y → L y z → L x z := by
      rintro x y z _ _ _ ⟨i,h,k⟩ ⟨l,m,o⟩
      exact ⟨i+l,join h m,by rw [add_comm]; exact join o k⟩
    have sy : ∀ x y, x ∈ P → y ∈ P → L x y → L y x := by
      rintro x y _ _ ⟨i,h,k⟩
      exact ⟨i,k,h⟩
    obtain ⟨k,h,_⟩ := cp.induction₂ L pairs tr sy
      (show a.val ∈ P from ⟨0,j.somePath.source⟩) (show b.val ∈ P from ⟨1,j.somePath.target⟩)
    exact ⟨k,h⟩
  choose k hk using path
  let N := s.sup fun a => s.sup (k a)
  refine ⟨((2:ℝ)^n)^(1+N+1),fun x hx y hy f h p => ?_⟩
  obtain ⟨a,ha,xa⟩ := mem_iUnion₂.mp (hs hx)
  obtain ⟨b,hb,yb⟩ := mem_iUnion₂.mp (hs hy)
  have l := join (join (one a xa).1 (hk a b)) (one b yb).2
  have le : k a b ≤ N := (Finset.le_sup (f := k a) hb).trans
    (Finset.le_sup (f := fun z => s.sup (k z)) ha)
  exact (l f ⟨h,p⟩).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)) (p y (sub hy)))

/-- ana.pde.harnack.proof. The sharp ball estimates and uniform compact comparison. -/
theorem harnack (hn : 2 ≤ n) :
    (∀ (a : E n) (R : ℝ) (u : E n → ℝ), Harm (ball a R) u →
      (∀ z ∈ ball a R, 0 ≤ u z) → ∀ x, dist x a < R →
      R^(n-2)*(R-dist x a)/(R+dist x a)^(n-1)*u a ≤ u x ∧
      u x ≤ R^(n-2)*(R+dist x a)/(R-dist x a)^(n-1)*u a) ∧
    (∀ U : Set (E n), IsOpen U → IsConnected U → ∀ A, IsCompact A → A ⊆ U →
      ∃ C : ℝ, ∀ x ∈ A, ∀ y ∈ A, ∀ f, Harm U f → (∀ z ∈ U, 0 ≤ f z) → f x ≤ C * f y) :=
  ⟨fun _ _ _ hu hp _ hx => oneBall hn hu hp hx,fun _ op con _ => compact hn op con⟩

end Arche.Lessons.Pde.Harnack
