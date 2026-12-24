import Arche.Lessons.CircleMaps.Continuity

/-! Poincaré's theorem on irrational rotation numbers. -/

namespace Arche.Lessons.CircleMaps.Semiconjugacy
open Set Filter Topology Function Shared
noncomputable section

/-- The equations of part (a), with `h` nondecreasing. -/
structure Solves (F : Lift) (h : ℝ → ℝ) : Prop where
  mono : Monotone h
  add_one : ∀ x, h (x+1) = h x + 1
  turn : ∀ x, h (F x) = h x + F.rho

/-- The homeomorphism `φ` of the circle turns the map of `F` into the rotation by `ρ(F)`. -/
def Conjugates (F : Lift) (φ : RZ ≃ₜ RZ) : Prop :=
  ∀ z, φ (F.circle z) = φ z + (F.rho : RZ)

/-- The forward orbit of `z` under the map of the circle with the lift `F` is dense. -/
def DenseOrbit (F : Lift) (z : RZ) : Prop := Dense (range fun n : ℕ => F.circle^[n] z)

/-- Multiples of an irrational number have integral values only trivially. -/
lemma pairs {r : ℝ} (irr : Irrational r) {n m k l : ℤ} (h : n * r + m = k * r + l) :
    n = k ∧ m = l := by
  have e : n = k := by
    by_contra no
    exact (irr.intCast_mul (sub_ne_zero.mpr no)).ne_int (l - m) (by push_cast; linarith)
  subst e
  exact ⟨rfl, by exact_mod_cast add_left_cancel h⟩

lemma forward (F : Lift) (irr : Irrational F.rho) (y : ℝ) (q : ℕ) (hq : 1 ≤ q) (p : ℤ) :
    (y + p < (F ^ q) y ↔ (p:ℝ) < q * F.rho) ∧ ((F ^ q) y < y + p ↔ q * F.rho < (p:ℝ)) := by
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨a,b⟩ := (Continuity.continuity F F).1 q p hq
  rw [div_lt_iff₀' pos] at a
  rw [lt_div_iff₀' pos] at b
  rw [F.pow_apply]
  have ne : q * F.rho ≠ (p:ℝ) := (irr.natCast_mul (by omega)).ne_int p
  rcases ne.lt_or_gt with h | h
  · have := b.mp h y
    exact ⟨⟨fun h' => (this.not_gt h').elim, fun h' => (h.not_gt h').elim⟩, fun _ => h, fun _ => this⟩
  · have := a.mp h y
    exact ⟨⟨fun _ => h, fun _ => this⟩, fun h' => (this.not_gt h').elim, fun h' => (h.not_gt h').elim⟩

/-- Step 1: an orbit has the order of the rotation. -/
lemma order (F : Lift) (irr : Irrational F.rho) (x : ℝ) (n m k l : ℤ) :
    (F ^ n) x + m < (F ^ k) x + l ↔ n * F.rho + m < k * F.rho + l := by
  rcases lt_trichotomy n k with h | rfl | h
  · obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h.le)
    obtain rfl : k = q + n := by omega
    have := (forward F irr ((F ^ n) x) q (by omega) (m - l)).1
    rw [F.zpow_add_apply, zpow_natCast]
    push_cast at this ⊢
    constructor
    · intro h; have := this.mp (by linarith); linarith
    · intro h; have := this.mpr (by linarith); linarith
  · simp
  · obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h.le)
    obtain rfl : n = q + k := by omega
    have := (forward F irr ((F ^ k) x) q (by omega) (l - m)).2
    rw [F.zpow_add_apply, zpow_natCast]
    push_cast at this ⊢
    constructor
    · intro h; have := this.mp (by linarith); linarith
    · intro h; have := this.mpr (by linarith); linarith

/-- The numbers `nα+m` with `F^n(0)+m ≤ x`. -/
def marks (F : Lift) (x : ℝ) : Set ℝ :=
  {v | ∃ n m : ℤ, (F ^ n) 0 + m ≤ x ∧ v = n * F.rho + m}

/-- Step 2: the function `h`. -/
def height (F : Lift) (x : ℝ) : ℝ := sSup (marks F x)

lemma marks_lub (F : Lift) (irr : Irrational F.rho) (x : ℝ) : IsLUB (marks F x) (height F x) := by
  apply isLUB_csSup
  · exact ⟨_, 0, ⌊x⌋, by simpa using Int.floor_le x, rfl⟩
  · refine ⟨((⌊x⌋ + 1 : ℤ) : ℝ), ?_⟩
    rintro _ ⟨n,m,h,rfl⟩
    have := (order F irr 0 n m 0 (⌊x⌋ + 1)).mp (by
      rw [zpow_zero, Lift.one_apply]
      push_cast
      linarith [Int.lt_floor_add_one x])
    simpa using this.le

lemma height_move (F : Lift) (irr : Irrational F.rho) {x y c : ℝ}
    (h : ∀ v, v + c ∈ marks F y ↔ v ∈ marks F x) : height F y = height F x + c := by
  apply (marks_lub F irr y).unique
  obtain ⟨a,b⟩ := marks_lub F irr x
  constructor
  · intro v hv
    have := a ((h (v - c)).mp (by simpa using hv))
    linarith
  · intro u hu
    have := b (a := u - c) fun v hv => by linarith [hu ((h v).mpr hv)]
    linarith

lemma height_solves (F : Lift) (irr : Irrational F.rho) : Solves F (height F) where
  mono x y h := (marks_lub F irr x).mono (marks_lub F irr y)
    fun _ ⟨n,m,a,b⟩ => ⟨n,m,a.trans h,b⟩
  add_one x := by
    apply height_move F irr
    intro v
    constructor
    · rintro ⟨n,m,a,b⟩
      exact ⟨n,m-1,by push_cast; linarith,by push_cast; linarith⟩
    · rintro ⟨n,m,a,b⟩
      exact ⟨n,m+1,by push_cast; linarith,by push_cast; linarith⟩
  turn x := by
    apply height_move F irr
    have key (n m : ℤ) : (F ^ (n+1)) 0 + m ≤ F x ↔ (F ^ n) 0 + m ≤ x := by
      rw [add_comm n, F.zpow_add_apply, zpow_one, ← F.map_add_int, F.strictMono.le_iff_le]
    intro v
    constructor
    · rintro ⟨n,m,a,b⟩
      exact ⟨n-1,m,(key _ _).mp (by simpa using a),by push_cast; linarith⟩
    · rintro ⟨n,m,a,b⟩
      exact ⟨n+1,m,(key _ _).mpr a,by push_cast; linarith⟩

lemma height_orbit (F : Lift) (irr : Irrational F.rho) (n m : ℤ) :
    height F ((F ^ n) 0 + m) = n * F.rho + m := by
  apply (marks_lub F irr _).unique
  apply IsGreatest.isLUB
  refine ⟨⟨n,m,le_rfl,rfl⟩, ?_⟩
  rintro _ ⟨k,l,h,rfl⟩
  exact not_lt.mp fun h' => h.not_gt ((order F irr 0 n m k l).mpr h')

/-- Kronecker's theorem in the form used here. -/
lemma between {r : ℝ} (irr : Irrational r) {x y : ℝ} (h : x < y) :
    ∃ n m : ℤ, x < n * r + m ∧ n * r + m < y := by
  obtain ⟨n,m,_,a,b⟩ := Approximation.Kronecker.smallSteps irr h
  exact ⟨n,-m,by push_cast; linarith,by push_cast; linarith⟩

lemma height_continuous (F : Lift) (irr : Irrational F.rho) : Continuous (height F) := by
  apply (height_solves F irr).mono.continuous_of_denseRange
  apply dense_of_exists_between
  intro x y h
  obtain ⟨n,m,a,b⟩ := between irr h
  exact ⟨_,⟨_,height_orbit F irr n m⟩,a,b⟩

namespace Solves
variable {F : Lift} {h k : ℝ → ℝ}

lemma add_int (H : Solves F h) (x : ℝ) (m : ℤ) : h (x+m) = h x + m := by
  let L : CircleDeg1Lift := ⟨⟨h,H.mono⟩,H.add_one⟩
  exact L.map_add_int x m

lemma power (H : Solves F h) (n : ℤ) (x : ℝ) : h ((F ^ n) x) = h x + n * F.rho := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [F.zpow_add_apply, ih, zpow_one, H.turn]
    push_cast; ring
  | pred n ih =>
    have e : h x = h (F⁻¹ x) + F.rho := by rw [← H.turn, F.apply_inv_self]
    rw [sub_eq_add_neg, F.zpow_add_apply, ih, zpow_neg_one, e]
    push_cast; ring

/-- Step 3: two solutions differ by a constant. -/
lemma unique (irr : Irrational F.rho) (K : Solves F k) (H : Solves F h) (x : ℝ) :
    k x - h x = k 0 - h 0 := by
  have val {g : ℝ → ℝ} (G : Solves F g) (n m : ℤ) :
      g ((F ^ n) 0 + m) = g 0 + (n * F.rho + m) := by rw [G.add_int, G.power]; ring
  apply eq_of_forall_dist_le
  intro e he
  obtain ⟨n,m,a,b⟩ := between irr (show h x - h 0 - e < h x - h 0 by linarith)
  obtain ⟨n',m',a',b'⟩ := between irr (show h x - h 0 < h x - h 0 + e by linarith)
  have l : (F ^ n) 0 + m ≤ x := not_lt.mp fun no => by
    have := H.mono no.le
    rw [val H] at this
    linarith
  have r : x ≤ (F ^ n') 0 + m' := not_lt.mp fun no => by
    have := H.mono no.le
    rw [val H] at this
    linarith
  have l' := K.mono l
  have r' := K.mono r
  rw [val K] at l' r'
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- Step 4: if `h` is constant on `[a,b]`, the intervals `F^n([a,b])+m` have no common points. -/
lemma apart (irr : Irrational F.rho) (H : Solves F h) {a b x y : ℝ} (e : h a = h b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {n m k l : ℤ}
    (c : (F ^ n) x + m = (F ^ k) y + l) : n = k ∧ m = l := by
  have val {z : ℝ} (hz : z ∈ Icc a b) : h z = h a :=
    le_antisymm ((H.mono hz.2).trans e.symm.le) (H.mono hz.1)
  have := congrArg h c
  rw [H.add_int, H.add_int, H.power, H.power, val hx, val hy] at this
  exact pairs irr (by linarith)

lemma flat (H : Solves F h) (no : ¬ StrictMono h) : ∃ a b, a < b ∧ h a = h b := by
  unfold StrictMono at no
  push Not at no
  obtain ⟨a,b,ab,l⟩ := no
  exact ⟨a,b,ab,(H.mono ab.le).antisymm l⟩

lemma strict_of_dense (irr : Irrational F.rho) (H : Solves F h) {z : RZ} (d : DenseOrbit F z) :
    StrictMono h := by
  by_contra no
  obtain ⟨a,b,ab,e⟩ := H.flat no
  let U : Set RZ := (fun x : ℝ => (x : RZ)) '' Ioo a b
  have oU : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have nU : U.Nonempty := (nonempty_Ioo.mpr ab).image _
  -- the orbit enters the arc at most once
  have once (i j : ℕ) (hi : F.circle^[i] z ∈ U) (hj : F.circle^[j] z ∈ U) : i = j := by
    induction z using circle_ind with
    | h w =>
    rw [F.circle_iterate] at hi hj
    obtain ⟨x,hx,ex⟩ := hi
    obtain ⟨y,hy,ey⟩ := hj
    obtain ⟨m,hm⟩ := coe_eq.mp ex
    obtain ⟨l,hl⟩ := coe_eq.mp ey
    have back (n : ℕ) (u : ℝ) (r : ℤ) (h : F^[n] w = u + r) : (F ^ (-(n:ℤ))) u + r = w := by
      rw [← Lift.map_add_int, ← h, ← F.pow_apply, ← zpow_natCast, ← F.zpow_add_apply]
      simp
    have := (H.apart irr e (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
      ((back i x m hm).trans (back j y l hl).symm)).1
    omega
  -- a dense orbit enters it again after any visit
  obtain ⟨_,hi,i,rfl⟩ := d.inter_open_nonempty U oU nU
  obtain ⟨_,hj,⟨j,rfl⟩,ne⟩ :=
    (d.sdiff_singleton (F.circle^[i] z)).inter_open_nonempty U oU nU
  exact ne (by rw [once i j hi hj]; rfl)

/-- A strictly increasing solution, as a lift. -/
def lift (H : Solves F h) (c : Continuous h) (s : StrictMono h) : Lift := Lift.of h c s H.add_one

lemma conjugates (H : Solves F h) (c : Continuous h) (s : StrictMono h) :
    Conjugates F (H.lift c s).circle := circle_ind fun x => by
  rw [F.circle_coe, Lift.circle_coe, Lift.circle_coe, ← AddCircle.coe_add]
  exact congrArg _ (H.turn x)

end Solves

/-- The forward orbits of an irrational rotation are dense. -/
lemma rotation_dense {r : ℝ} (irr : Irrational r) (z : RZ) :
    DenseRange fun n : ℕ => z + ((n * r : ℝ) : RZ) := by
  induction z using circle_ind with
  | h w =>
  apply dense_iff_inter_open.mpr
  rintro U oU ⟨u,hu⟩
  induction u using circle_ind with
  | h u =>
  have oV : IsOpen {t : ℝ | ((w + t : ℝ) : RZ) ∈ U} :=
    oU.preimage ((AddCircle.continuous_mk' 1).comp (continuous_const.add continuous_id))
  obtain ⟨e,he,B⟩ := Metric.isOpen_iff.mp oV (u - w) (by simpa using hu)
  obtain ⟨n,m,hn,a,b⟩ := Approximation.Kronecker.smallSteps irr
    (show u - w - e < u - w + e by linarith)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hn)
  have := B (show (((q:ℕ):ℤ) * r - m : ℝ) ∈ Metric.ball (u - w) e by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine ⟨_, this, q, ?_⟩
  change (w : RZ) + ((q * r : ℝ) : RZ) = _
  rw [← AddCircle.coe_add]
  exact coe_eq.mpr ⟨-m, by push_cast; ring⟩

lemma dense_of_conjugates {F : Lift} (irr : Irrational F.rho) {φ : RZ ≃ₜ RZ}
    (c : Conjugates F φ) (z : RZ) : DenseOrbit F z := by
  have it (n : ℕ) : φ (F.circle^[n] z) = φ z + ((n * F.rho : ℝ) : RZ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', c, ih, add_assoc, ← AddCircle.coe_add]
      congr 2; push_cast; ring
  have := φ.symm.surjective.denseRange.comp (rotation_dense irr (φ z)) φ.symm.continuous
  convert this using 1
  unfold DenseOrbit DenseRange
  congr! 2
  funext n
  exact (φ.symm_apply_eq.mpr (it n).symm).symm

/-- top.circle-maps.semiconjugacy.proof -/
theorem semiconjugacy (F : Lift) (irr : Irrational F.rho) :
    (∃ h : ℝ → ℝ, Continuous h ∧ Solves F h) ∧
    ∀ h : ℝ → ℝ, Continuous h → Solves F h →
      (∀ k, Solves F k → ∃ c, ∀ x, k x - h x = c) ∧
      ((∃ z, DenseOrbit F z) ↔ StrictMono h) ∧
      (StrictMono h ↔ ∃ φ, Conjugates F φ) ∧
      ((∃ φ, Conjugates F φ) → ∀ z, DenseOrbit F z) ∧
      (∃ π : RZ → RZ, Continuous π ∧ Surjective π ∧
        (∀ x : ℝ, π x = (h x : RZ)) ∧ ∀ z, π (F.circle z) = π z + (F.rho : RZ)) := by
  refine ⟨⟨height F, height_continuous F irr, height_solves F irr⟩, fun h c H => ?_⟩
  have conj (s : StrictMono h) : ∃ φ, Conjugates F φ := ⟨_, H.conjugates c s⟩
  have dense (e : ∃ φ, Conjugates F φ) (z : RZ) : DenseOrbit F z := by
    obtain ⟨φ,hφ⟩ := e
    exact dense_of_conjugates irr hφ z
  have strict : (∃ z, DenseOrbit F z) → StrictMono h := fun ⟨_,d⟩ => H.strict_of_dense irr d
  refine ⟨fun k K => ⟨_, K.unique irr H⟩, ⟨strict, fun s => ⟨0, dense (conj s) 0⟩⟩,
    ⟨conj, fun e => strict ⟨0, dense e 0⟩⟩, dense,
    down h H.add_one, down_continuous _ c, ?_, fun x => rfl, ?_⟩
  · let L : CircleDeg1Lift := ⟨⟨h,H.mono⟩,H.add_one⟩
    have sur : Surjective h := L.continuous_iff_surjective.mp c
    apply circle_ind
    intro y
    obtain ⟨x,rfl⟩ := sur y
    exact ⟨x,rfl⟩
  · apply circle_ind
    intro x
    rw [F.circle_coe, down_coe, down_coe, H.turn, AddCircle.coe_add]

end
end Arche.Lessons.CircleMaps.Semiconjugacy
