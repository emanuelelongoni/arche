import Arche.Lessons.Approximation.Kronecker

/-! Lifts of orientation preserving homeomorphisms of the circle `ℝ/ℤ`: the group of lifts,
the homeomorphism of the circle, integer iterates, and the rotation number. -/

namespace Arche.Lessons.CircleMaps.Shared
open Set Filter Topology Function
noncomputable section

/-- The circle `ℝ/ℤ`. -/
abbrev RZ := AddCircle (1 : ℝ)

/-- A lift: a continuous strictly increasing `F : ℝ → ℝ` with `F (x+1) = F x + 1`. -/
structure Lift extends CircleDeg1Lift where
  cont' : Continuous toFun
  strict' : StrictMono toFun

namespace Lift

instance : FunLike Lift ℝ ℝ where
  coe F := F.toCircleDeg1Lift
  coe_injective := by
    rintro ⟨F, _, _⟩ ⟨G, _, _⟩ h
    have : F = G := DFunLike.coe_injective h
    subst this
    rfl

@[ext] lemma ext {F G : Lift} (h : ∀ x, F x = G x) : F = G := DFunLike.ext _ _ h

/-- A lift from a function with the three properties. -/
def of (F : ℝ → ℝ) (c : Continuous F) (s : StrictMono F) (h : ∀ x, F (x+1) = F x + 1) : Lift where
  toFun := F
  monotone' := s.monotone
  map_add_one' := h
  cont' := c
  strict' := s

@[simp] lemma of_apply (F : ℝ → ℝ) (c s h) (x : ℝ) : of F c s h x = F x := rfl
@[simp] lemma coe_of (F : ℝ → ℝ) (c s h) : ⇑(of F c s h) = F := rfl

variable (F G : Lift)

@[simp] lemma coe_base : ⇑F.toCircleDeg1Lift = F := rfl
lemma continuous : Continuous F := F.cont'
lemma strictMono : StrictMono F := F.strict'
@[simp] lemma map_add_one (x : ℝ) : F (x+1) = F x + 1 := F.toCircleDeg1Lift.map_add_one x
@[simp] lemma map_add_int (x : ℝ) (m : ℤ) : F (x+m) = F x + m := F.toCircleDeg1Lift.map_add_int x m
lemma surjective : Surjective F := F.toCircleDeg1Lift.continuous_iff_surjective.mp F.continuous

instance : One Lift := ⟨of id continuous_id strictMono_id fun _ => rfl⟩
instance : Mul Lift := ⟨fun F G => of (F ∘ G) (F.continuous.comp G.continuous)
  (F.strictMono.comp G.strictMono) (fun x => by simp)⟩
@[simp] lemma one_apply (x : ℝ) : (1 : Lift) x = x := rfl
@[simp] lemma mul_apply (x : ℝ) : (F * G) x = F (G x) := rfl

/-- The order isomorphism of the line given by a lift. -/
def order : ℝ ≃o ℝ := F.strictMono.orderIsoOfSurjective F F.surjective
@[simp] lemma order_apply (x : ℝ) : F.order x = F x := rfl

instance : Inv Lift := ⟨fun F => of F.order.symm F.order.symm.continuous F.order.symm.strictMono (fun x => by
  apply F.strictMono.injective
  rw [map_add_one]
  change F.order _ = F.order _ + 1
  simp)⟩

instance : Group Lift := Group.ofLeftAxioms (fun _ _ _ => rfl) (fun _ => rfl)
  (fun F => ext fun x => F.order.symm_apply_apply x)

@[simp] lemma inv_apply_self (x : ℝ) : F⁻¹ (F x) = x := by rw [← mul_apply]; simp
@[simp] lemma apply_inv_self (x : ℝ) : F (F⁻¹ x) = x := by rw [← mul_apply]; simp

lemma pow_apply (n : ℕ) (x : ℝ) : (F ^ n) x = F^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply, ih, iterate_succ_apply']

lemma coe_pow (n : ℕ) : ⇑(F ^ n) = F^[n] := funext (F.pow_apply n)

lemma base_pow (n : ℕ) (x : ℝ) : (F.toCircleDeg1Lift ^ n) x = (F ^ n) x := by
  rw [CircleDeg1Lift.coe_pow, pow_apply]
  rfl

lemma zpow_add_apply (n k : ℤ) (x : ℝ) : (F ^ (n+k)) x = (F ^ n) ((F ^ k) x) := by
  rw [zpow_add, mul_apply]

/-- The translation by `c`. -/
def shift (c : ℝ) : Lift := of (fun x => x + c) (by fun_prop) (fun _ _ h => by simpa using h)
  (fun x => by ring)
@[simp] lemma shift_apply (c x : ℝ) : shift c x = x + c := rfl

/-- The rotation number. -/
def rho : ℝ := F.toCircleDeg1Lift.translationNumber

/-- The defining limit of the rotation number, along the orbit of any point. -/
lemma rho_limit (x : ℝ) : Tendsto (fun n : ℕ => (F^[n] x - x) / n) atTop (𝓝 F.rho) := by
  have h := F.toCircleDeg1Lift.tendsto_translationNumber x
  simp only [base_pow, pow_apply] at h
  exact h

lemma rho_unique {r x : ℝ} (h : Tendsto (fun n : ℕ => (F^[n] x - x) / n) atTop (𝓝 r)) :
    F.rho = r := tendsto_nhds_unique (F.rho_limit x) h

/-- The rotation number read off from any bounds of all iterates at one point. -/
lemma le_rho {c x : ℝ} (h : ∀ n : ℕ, n * c ≤ F^[n] x - x) : c ≤ F.rho := by
  apply ge_of_tendsto (F.rho_limit x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h n

lemma rho_le {c x : ℝ} (h : ∀ n : ℕ, F^[n] x - x ≤ n * c) : F.rho ≤ c := by
  apply le_of_tendsto (F.rho_limit x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h n

lemma rho_shift (c : ℝ) : (shift c).rho = c := by
  have it (n : ℕ) : (shift c)^[n] 0 = n * c := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih]; push_cast; simp; ring
  exact le_antisymm (rho_le _ fun n => by rw [it]; simp) (le_rho _ fun n => by rw [it]; simp)

/-- A lift that fixes a point has rotation number zero. -/
lemma rho_of_fixed {x : ℝ} (h : F x = x) : F.rho = 0 := by
  have it (n : ℕ) : F^[n] x = x := iterate_fixed h n
  exact le_antisymm (rho_le _ fun n => by rw [it]; simp) (le_rho _ fun n => by rw [it]; simp)

end Lift

/-- The map of the circle given by a map of the line that commutes with `x ↦ x+1`. -/
def down (h : ℝ → ℝ) (H : ∀ x, h (x+1) = h x + 1) : RZ → RZ :=
  Periodic.lift (f := fun x => (h x : RZ)) (c := (1:ℝ)) (fun x => by
    change ((h (x+1) : ℝ) : RZ) = h x
    rw [H, AddCircle.coe_add_period])

@[simp] lemma down_coe (h : ℝ → ℝ) (H) (x : ℝ) : down h H (x : RZ) = (h x : RZ) := rfl

lemma down_continuous {h : ℝ → ℝ} (H) (c : Continuous h) : Continuous (down h H) :=
  continuous_quot_lift _ ((AddCircle.continuous_mk' 1).comp c)

lemma circle_ind {P : RZ → Prop} (h : ∀ x : ℝ, P x) (z : RZ) : P z :=
  QuotientAddGroup.induction_on z h

lemma coe_eq {x y : ℝ} : (x : RZ) = y ↔ ∃ m : ℤ, y = x + m := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun m => ?_
  rw [zsmul_eq_mul, mul_one]
  constructor <;> intro h <;> linarith

namespace Lift
variable (F G : Lift)

/-- The homeomorphism of the circle with the lift `F`. -/
def circle : RZ ≃ₜ RZ where
  toFun := down F F.map_add_one
  invFun := down (F⁻¹ : Lift) (F⁻¹ : Lift).map_add_one
  left_inv := circle_ind fun x => by simp
  right_inv := circle_ind fun x => by simp
  continuous_toFun := down_continuous _ F.continuous
  continuous_invFun := down_continuous _ (F⁻¹ : Lift).continuous

@[simp] lemma circle_coe (x : ℝ) : F.circle (x : RZ) = (F x : RZ) := rfl

lemma circle_iterate (n : ℕ) (x : ℝ) : F.circle^[n] (x : RZ) = (F^[n] x : RZ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, circle_coe, iterate_succ_apply']

end Lift

/-- A lift is determined by the map of the circle up to an integer. -/
lemma lift_unique {F G : Lift} (h : ∀ z, F.circle z = G.circle z) :
    ∃ m : ℤ, ∀ x, G x = F x + m := by
  have disc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    isDiscrete_iff_discreteTopology.mpr
      Real.isClosedEmbedding_intCast.toIsEmbedding.toHomeomorph.discreteTopology
  have same (x : ℝ) : ∃ m : ℤ, G x = F x + m := coe_eq.mp (h x)
  obtain ⟨m,hm⟩ := same 0
  refine ⟨m, fun x => ?_⟩
  have e := isPreconnected_univ.constant_of_mapsTo disc
    (G.continuous.sub F.continuous).continuousOn
    (fun y _ => let ⟨i,hi⟩ := same y; ⟨i, by change (i:ℝ) = G y - F y; linarith⟩) (mem_univ x) (mem_univ 0)
  change G x - F x = G 0 - F 0 at e
  linarith

/-- The rotation number of a power. -/
lemma Lift.rho_pow (F : Lift) (q : ℕ) : (F ^ q).rho = q * F.rho := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Lift.rho_of_fixed 1 (x := 0) rfl
  apply Lift.rho_unique (x := 0)
  have H := ((F.rho_limit 0).comp (show Tendsto (fun n => q*n) atTop atTop from
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hq) tendsto_id)).const_mul (q:ℝ)
  refine H.congr fun n => ?_
  change (q:ℝ) * ((F^[q*n] 0 - 0) / ((q*n : ℕ):ℝ)) = _
  rw [Lift.coe_pow, ← iterate_mul]
  push_cast
  field_simp

/-- Adding an integer to a lift adds it to the rotation number. -/
lemma Lift.rho_add_int {F G : Lift} (m : ℤ) (h : ∀ x, G x = F x + m) : G.rho = F.rho + m := by
  have it (n : ℕ) : G^[n] 0 = F^[n] 0 + n * (m:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', ih, h, iterate_succ_apply', ← Int.cast_natCast n (R := ℝ),
        ← Int.cast_mul, F.map_add_int]
      push_cast; ring
  apply Lift.rho_unique (x := 0)
  apply ((F.rho_limit 0).add_const (m:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [it]
  field_simp
  ring

/-- A continuous positive function of period one has a positive lower bound. -/
lemma lower {d : ℝ → ℝ} (c : Continuous d) (p : ∀ x, d (x+1) = d x) (h : ∀ x, 0 < d x) :
    ∃ e > 0, ∀ x, e ≤ d x := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    c.continuousOn
  refine ⟨d z, h z, fun x => ?_⟩
  have e : d (Int.fract x) = d x := by
    have P : Periodic d 1 := p
    have := P.sub_int_mul_eq (x := x) ⌊x⌋
    rwa [mul_one] at this
  rw [← e]
  exact hz ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩

/-- The sums of changes of `g` over subdivisions in `[0,1]` are at most `V`. -/
def VariationAtMost (g : ℝ → ℝ) (V : ℝ) : Prop :=
  ∀ (m : ℕ) (t : ℕ → ℝ), 1 ≤ m → 0 ≤ t 0 → (∀ i < m, t i ≤ t (i+1)) → t m ≤ 1 →
    ∑ i ∈ Finset.range m, |g (t (i+1)) - g (t i)| ≤ V

/-- Intervals whose integer translates do not overlap can be moved into `[c,c+1]`, where `c` is
the left end of one of them. -/
lemma place {ι : Type*} {u v : ι → ℝ} (lt : ∀ i, u i < v i)
    (ap : ∀ i j (m l : ℤ), ¬(i = j ∧ m = l) → v i + m ≤ u j + l ∨ v j + l ≤ u i + m) (o : ι) :
    ∃ m : ι → ℤ, ∀ i, u o ≤ u i + m i ∧ v i + m i ≤ u o + 1 := by
  refine ⟨fun i => -⌊u i - u o⌋, fun i => ?_⟩
  have a := Int.floor_le (u i - u o)
  have b := Int.lt_floor_add_one (u i - u o)
  refine ⟨by push_cast; linarith, ?_⟩
  rcases ap i o (-⌊u i - u o⌋) 1 (by rintro ⟨rfl,h⟩; simp at h) with h | h
  · simpa using h
  · push_cast at h
    linarith [lt o]

/-- The changes of `g` over intervals in `[a,b]` that do not overlap add up to at most
the variation. -/
lemma packed (g : ℝ → ℝ) {ι : Type*} [DecidableEq ι] (S : Finset ι) {u v : ι → ℝ} {a : ℝ}
    (lt : ∀ i, u i < v i) (lo : ∀ i, a ≤ u i)
    (ap : ∀ i j, i ≠ j → v i ≤ u j ∨ v j ≤ u i) :
    ∀ b, (∀ i ∈ S, v i ≤ b) →
      ∑ i ∈ S, edist (g (v i)) (g (u i)) ≤ eVariationOn g (Icc a b) := by
  induction S using Finset.induction_on_max_value v with
  | empty => simp
  | insert i s hi top ih =>
    intro b hb
    rw [Finset.sum_insert hi, add_comm]
    have left := ih (u i) fun j hj => by
      rcases ap i j (by rintro rfl; exact hi hj) with h | h
      · linarith [top j hj, lt j]
      · exact h
    have right : edist (g (v i)) (g (u i)) ≤ eVariationOn g (Icc (u i) (v i)) :=
      eVariationOn.edist_le g ⟨(lt i).le,le_rfl⟩ ⟨le_rfl,(lt i).le⟩
    refine (add_le_add left right).trans ((eVariationOn.add_le_union g
      (s := Icc a (u i)) (t := Icc (u i) (v i)) fun x hx y hy => hx.2.trans hy.1).trans (eVariationOn.mono g ?_))
    have := hb i (Finset.mem_insert_self _ _)
    rintro x (hx | hx)
    · exact ⟨hx.1, hx.2.trans ((lt i).le.trans this)⟩
    · exact ⟨(lo i).trans hx.1, hx.2.trans this⟩

end
end Arche.Lessons.CircleMaps.Shared
