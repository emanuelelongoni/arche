import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Fermat
open Filter Topology
open scoped RealInnerProductSpace
abbrev V := EuclideanSpace ℝ (Fin 2)
def S (a b c p : V) := ‖a-p‖+‖b-p‖+‖c-p‖
def U (a p : V) := ‖a-p‖⁻¹ • (a-p)
def cosine (p a b : V) := ⟪U a p,U b p⟫
def aligned (a f d : V) := ∃ t : ℝ, a-f=t • d
def triangle (a b c : V) :=
  ∀ f d, aligned a f d → aligned b f d → aligned c f d → False

lemma unit {a f : V} (h : a ≠ f) : ‖U a f‖=1 := by
  simp [U,norm_smul, norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)]

lemma radial (a f : V) : ‖a-f‖ • U a f = a-f := by
  by_cases h : a=f
  · simp [h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)) _

lemma support (a f p u : V) (hu : ‖u‖≤1) (r : ‖a-f‖ • u=a-f) :
    ‖a-f‖+⟪f-p,u⟫ ≤ ‖a-p‖ ∧
    (p ≠ f → ‖a-p‖ ≤ ‖a-f‖+⟪f-p,u⟫ → aligned a f (p-f)) := by
  have e : ⟪a-f,u⟫ = ‖a-f‖ := by
    by_cases h : a=f
    · simp [h]
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    rw [← real_inner_smul_right,r,real_inner_self_eq_norm_sq,pow_two]
  have k : ⟪a-p,u⟫ = ‖a-f‖+⟪f-p,u⟫ := by
    rw [← e,← inner_add_left]; congr 1; abel
  have le := (real_inner_le_norm (a-p) u).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)
  rw [k] at le
  refine ⟨le,fun ne rev => ?_⟩
  have eq := le.antisymm rev
  have z : a-p=‖a-p‖ • u := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have d := norm_sub_sq_real (a-p) (‖a-p‖ • u)
    rw [real_inner_smul_right,k,eq,norm_smul,Real.norm_eq_abs,abs_norm] at d
    nlinarith [sq_le_sq₀ (mul_nonneg (norm_nonneg (a-p)) (norm_nonneg u)) (norm_nonneg (a-p)) |>.2
      (mul_le_of_le_one_right (norm_nonneg (a-p)) hu)]
  have l : p-f=(‖a-f‖-‖a-p‖) • u := by rw [sub_smul,r,← z]; abel
  have nz : ‖a-f‖-‖a-p‖ ≠ 0 := by
    intro h; rw [h,zero_smul] at l; exact ne (sub_eq_zero.mp l)
  exact ⟨‖a-f‖/(‖a-f‖-‖a-p‖), by rw [l,smul_smul,div_mul_cancel₀ _ nz,r]⟩

lemma strict {a b c : V} (tri : triangle a b c) (f u v w : V)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (hw : ‖w‖≤1)
    (ra : ‖a-f‖ • u=a-f) (rb : ‖b-f‖ • v=b-f) (rc : ‖c-f‖ • w=c-f)
    (sum : u+v+w=0) (p : V) (ne : p ≠ f) : S a b c f < S a b c p := by
  obtain ⟨ha,ea⟩ := support a f p u hu ra
  obtain ⟨hb,eb⟩ := support b f p v hv rb
  obtain ⟨hc,ec⟩ := support c f p w hw rc
  have e := congrArg (fun x => ⟪f-p,x⟫) sum
  simp only [inner_add_right,inner_zero_right] at e
  by_contra! h
  unfold S at h
  exact tri f (p-f) (ea ne (by linarith)) (eb ne (by linarith)) (ec ne (by linarith))

lemma minimum (a b c : V) : ∃ f, ∀ p, S a b c f ≤ S a b c p := by
  apply Continuous.exists_forall_le (by unfold S; fun_prop)
  rw [tendsto_atTop]
  intro m
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (m+‖a‖))] with p hp
  change _ ≤ ‖p‖ at hp
  have h := norm_sub_norm_le p a
  rw [norm_sub_rev] at h
  unfold S; linarith [norm_nonneg (b-p),norm_nonneg (c-p)]

lemma derivative {a f : V} (h : a ≠ f) (w : V) :
    HasDerivAt (fun t : ℝ => ‖a-(f+t • w)‖) (-⟪U a f,w⟫) 0 := by
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have d := (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add f).const_sub a
  have e := d.norm_sq.sqrt (by simp [nz])
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul,add_zero,one_smul,inner_neg_right] at e
  convert e using 1
  unfold U; rw [real_inner_smul_left]; field_simp

lemma exclude {a b c : V} (hb : b ≠ a) (hc : c ≠ a)
    (small : -1/2 < cosine a b c) (m : ∀ p, S a b c a ≤ S a b c p) : False := by
  let w := U b a + U c a
  have big : 1 < ‖w‖ := by
    have e := norm_add_sq_real (U b a) (U c a)
    rw [unit hb,unit hc] at e
    unfold cosine at small
    change ‖w‖^2 = _ at e
    nlinarith [norm_nonneg w]
  -- Use t w instead of unit speed, so the first distance is t ‖w‖.
  have d := (((hasDerivAt_id' (0:ℝ)).mul_const ‖w‖).add
    (derivative hb w)).add (derivative hc w)
  have pos := ge_of_tendsto d.tendsto_slope_zero_right
    (b := (0:ℝ)) (by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)] with t ht
      rw [smul_eq_mul]; apply mul_nonneg (inv_nonneg.mpr (le_of_lt (show 0<t from ht)))
      apply sub_nonneg.mpr
      have l := m (a+t • w)
      simp [S,norm_smul,abs_of_pos (show 0<t from ht)] at l
      simpa using l)
  have e : ⟪U b a,w⟫ + ⟪U c a,w⟫ = ‖w‖^2 := by
    rw [← inner_add_left]; exact real_inner_self_eq_norm_sq w
  nlinarith

lemma angle {u v w : V} (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1)
    (e : u+v+w=0) : ⟪u,v⟫ = -1/2 := by
  have h := norm_add_sq_real u v
  rw [eq_neg_of_add_eq_zero_left e,norm_neg,hu,hv,hw] at h; linarith

/-- geo.plane.fermat.proof (a). The angle tests use cosines. -/
theorem smallAngles (a b c : V) (tri : triangle a b c)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (ha : -1/2 < cosine a b c) (hb : -1/2 < cosine b c a) (hc : -1/2 < cosine c a b) :
    ∃ f, (∀ p, p ≠ f → S a b c f < S a b c p) ∧ a ≠ f ∧ b ≠ f ∧ c ≠ f ∧
      cosine f a b = -1/2 ∧ cosine f b c = -1/2 ∧ cosine f c a = -1/2 := by
  obtain ⟨f,m⟩ := minimum a b c
  have af : a ≠ f := by rintro rfl; exact exclude ab.symm ca ha m
  have bf : b ≠ f := by
    rintro rfl; apply exclude bc.symm ab hb; intro p
    have := m p; unfold S at *; linarith
  have cf : c ≠ f := by
    rintro rfl; apply exclude ca.symm bc hc; intro p
    have := m p; unfold S at *; linarith
  let w := U a f + U b f + U c f
  have localMin : IsLocalMin (fun t : ℝ => S a b c (f+t • w)) 0 := by
    exact Filter.Eventually.of_forall fun t => by simpa using m (f+t • w)
  have d := localMin.hasDerivAt_eq_zero
    (((derivative af w).add (derivative bf w)).add (derivative cf w))
  have sum : U a f + U b f + U c f = 0 := by
    apply norm_eq_zero.mp
    change ‖w‖=0
    have e : ⟪U a f+U b f+U c f,w⟫=‖w‖^2 := real_inner_self_eq_norm_sq w
    rw [inner_add_left,inner_add_left] at e
    nlinarith
  exact ⟨f, strict tri f _ _ _ (unit af).le (unit bf).le (unit cf).le
    (radial _ _) (radial _ _) (radial _ _) sum,af,bf,cf,
    angle (unit af) (unit bf) (unit cf) sum,
    angle (unit bf) (unit cf) (unit af) (by rw [← sum]; abel),
    angle (unit cf) (unit af) (unit bf) (by rw [← sum]; abel)⟩

/-- geo.plane.fermat.proof (b), including the exact threshold. -/
theorem largeAngle (a b c : V) (tri : triangle a b c) (ba : b ≠ a) (ca : c ≠ a)
    (h : cosine a b c ≤ -1/2) : ∀ p, p ≠ a → S a b c a < S a b c p := by
  have bound : ‖-(U b a+U c a)‖ ≤ 1 := by
    rw [norm_neg]
    have e := norm_add_sq_real (U b a) (U c a)
    rw [unit ba,unit ca] at e
    unfold cosine at h; nlinarith
  exact strict tri a _ _ _ bound (unit ba).le (unit ca).le (by simp)
    (radial _ _) (radial _ _) (by abel)

/-- geo.plane.fermat.proof. Both alternatives for a noncollinear triple. -/
theorem fermat (a b c : V) (tri : triangle a b c) :
    (-1/2 < cosine a b c → -1/2 < cosine b c a → -1/2 < cosine c a b →
      ∃ f, (∀ p, p ≠ f → S a b c f < S a b c p) ∧ a ≠ f ∧ b ≠ f ∧ c ≠ f ∧
        cosine f a b = -1/2 ∧ cosine f b c = -1/2 ∧ cosine f c a = -1/2) ∧
    (cosine a b c ≤ -1/2 → ∀ p, p ≠ a → S a b c a < S a b c p) := by
  have same (x d : V) : aligned x x d := ⟨0,by simp⟩
  have other (y x : V) : aligned y x (y-x) := ⟨1,by simp⟩
  have ab : a ≠ b := by
    rintro rfl; exact tri a (c-a) (same _ _) (same _ _) (other _ _)
  have bc : b ≠ c := by
    rintro rfl; exact tri b (a-b) (other _ _) (same _ _) (same _ _)
  have ca : c ≠ a := by
    rintro rfl; exact tri c (b-c) (same _ _) (other _ _) (same _ _)
  exact ⟨smallAngles a b c tri ab bc ca, largeAngle a b c tri ab.symm ca⟩
end Arche.Lessons.PlaneGeometry.Fermat
