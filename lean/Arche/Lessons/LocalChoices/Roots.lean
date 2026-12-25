import Arche.Lessons.LocalChoices.Classes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! Certificate for `x.top.choices.roots.solution`: the `m`-th roots of the function `z ↦ z^n` on the
circle form a torsor under the constant sheaf with the group `μ_m`; its cocycle for three arcs. -/

namespace Arche.Lessons.LocalChoices.Roots
open TopologicalSpace Arche.Lessons.Sheaves

/-! ### Arcs -/

/-- The point `e^{2πix}` of the circle. -/
noncomputable def e (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x)

lemma coe_e (x : ℝ) : (e x : ℂ) = Complex.exp (2 * Real.pi * Complex.I * x) := by
  rw [e, Circle.coe_exp]; push_cast; ring_nf

lemma e_continuous : Continuous e := Circle.exp.continuous.comp (continuous_const.mul continuous_id)

lemma e_isOpenMap : IsOpenMap e :=
  isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isOpenMap

lemma e_eq_iff {x y : ℝ} : e x = e y ↔ ∃ k : ℤ, x = y + k := by
  rw [e, e, Circle.exp_eq_exp]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  apply mul_left_cancel₀ Real.two_pi_pos.ne'
  rw [h]; ring

lemma e_surjective (z : Circle) : ∃ x, e x = z :=
  ⟨Complex.arg z / (2 * Real.pi), by
    rw [e, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩

/-- The arc of all `e^{2πix}` with `a < x < b`. -/
noncomputable def arc (a b : ℝ) : Opens Circle := ⟨e '' Set.Ioo a b, e_isOpenMap _ isOpen_Ioo⟩

lemma e_mem_arc {a b x : ℝ} (hx : x ∈ Set.Ioo a b) : e x ∈ arc a b := ⟨x, hx, rfl⟩

/-- On an interval of length at most `1` the number `x` is determined by the point. -/
lemma eq_of_e_eq {a b x y : ℝ} (hab : b - a ≤ 1) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (h : e x = e y) : x = y := by
  obtain ⟨k, hk⟩ := e_eq_iff.1 h
  have h1 : (k : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < k := by linarith [hx.1, hy.2]
  have : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  simpa [this] using hk

/-! ### Step 1: the torsor -/

variable (m : ℕ)

/-- The group `μ_m = {ζ ∈ ℂ : ζ^m = 1}`, written additively. -/
abbrev Mu := Additive (rootsOfUnity m ℂ)

variable {m}

/-- The complex number of an element of `μ_m`. -/
def val (ζ : Mu m) : ℂ := ((ζ.toMul : ℂˣ) : ℂ)

@[simp] lemma val_zero : val (0 : Mu m) = 1 := rfl
@[simp] lemma val_add (ζ η : Mu m) : val (ζ + η) = val ζ * val η := rfl
lemma val_pow (ζ : Mu m) : val ζ ^ m = 1 := by
  have h := congrArg Units.val ((mem_rootsOfUnity m _).1 ζ.toMul.2)
  rwa [Units.val_pow_eq_pow_val, Units.val_one] at h
lemma val_injective : Function.Injective (val (m := m)) := fun _ _ h =>
  Additive.toMul.injective (Subtype.ext (Units.ext h))

variable [NeZero m] {n : ℤ}

lemma exists_val {z : ℂ} (hz : z ^ m = 1) : ∃ ζ : Mu m, val ζ = z :=
  ⟨Additive.ofMul (rootsOfUnity.mkOfPowEq z hz), rfl⟩

/-- A function to `μ_m` that is continuous as a function to `ℂ` is locally constant, because `μ_m` is
finite. -/
lemma locallyConstant_of_continuous {Y : Type} [TopologicalSpace Y] {ζ : Y → Mu m}
    (h : Continuous fun y => val (ζ y)) : IsLocallyConstant ζ := by
  have : Finite (Mu m) := inferInstanceAs (Finite (rootsOfUnity m ℂ))
  have hc : Continuous fun y => (⟨val (ζ y), ζ y, rfl⟩ : Set.range (val (m := m))) :=
    h.subtype_mk _
  exact IsLocallyConstant.desc ζ (Set.rangeFactorization val)
    ((IsLocallyConstant.iff_continuous _).2 hc) fun a b hab =>
      val_injective (congrArg Subtype.val hab)

/-- A root has no zeros. -/
lemma root_ne_zero {z : Circle} {w : ℂ} (h : w ^ m = (z : ℂ) ^ n) : w ≠ 0 := by
  rintro rfl
  rw [zero_pow (NeZero.ne m)] at h
  exact zpow_ne_zero n z.coe_ne_zero h.symm

/-- `e^{2πinx/m}` is a root at the point `e^{2πix}`. -/
lemma exp_root (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * n * x / m) ^ m = (e x : ℂ) ^ n := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [coe_e, ← Complex.exp_natCast_mul, ← Complex.exp_intCast_mul]
  congr 1
  field_simp

/-- On an arc that belongs to an interval of length at most `1` the function `e^{2πinx/m}` is a
continuous root. -/
lemma exists_root {a b : ℝ} (hab : b - a ≤ 1) :
    ∃ r : arc a b → ℂ, (Continuous r ∧ ∀ z, r z ^ m = ((z : Circle) : ℂ) ^ n) ∧
      ∀ x (hx : x ∈ Set.Ioo a b),
        r ⟨e x, e_mem_arc hx⟩ = Complex.exp (2 * Real.pi * Complex.I * n * x / m) := by
  choose x hx hxe using fun z : arc a b => z.2
  have hval : ∀ y (hy : y ∈ Set.Ioo a b), x ⟨e y, e_mem_arc hy⟩ = y := fun y hy =>
    eq_of_e_eq hab (hx _) hy (hxe _)
  -- the parametrisation of the arc is an open surjection, so `x` is continuous
  let q : Set.Ioo a b → arc a b := fun y => ⟨e y, e_mem_arc y.2⟩
  have hq : IsOpenQuotientMap q :=
    { surjective := fun z => ⟨⟨x z, hx z⟩, Subtype.ext (hxe z)⟩
      continuous := (e_continuous.comp continuous_subtypeVal).subtype_mk _
      isOpenMap := (e_isOpenMap.comp isOpen_Ioo.isOpenMap_subtypeVal).subtype_mk _ }
  have hxc : Continuous x := hq.isQuotientMap.continuous_iff.2 (by
    have : x ∘ q = Subtype.val := funext fun y => hval y.1 y.2
    rw [this]; exact continuous_subtypeVal)
  refine ⟨fun z => Complex.exp (2 * Real.pi * Complex.I * n * x z / m), ⟨by fun_prop, fun z => ?_⟩,
    fun y hy => by simp only [hval y hy]⟩
  rw [exp_root, hxe]

/-- The torsor of the continuous functions `r` with `r(z)^m = z^n`; a locally constant function `ζ`
with values in `μ_m` acts by `r ↦ rζ`. -/
noncomputable def rootTorsor (m : ℕ) [NeZero m] (n : ℤ) :
    Torsor (constantSheaf Circle (Mu m)) where
  sec U := {r : U → ℂ // Continuous r ∧ ∀ z, r z ^ m = ((z : Circle) : ℂ) ^ n}
  res h r := ⟨fun z => r.1 ⟨z.1, h z.2⟩,
    r.2.1.comp (continuous_subtypeVal.subtype_mk _), fun z => r.2.2 ⟨z.1, h z.2⟩⟩
  res_self _ _ := rfl
  res_res _ _ _ := rfl
  isSheaf := by
    -- continuous functions are glued, and the property is tested at each point
    intro ι W U hW hU s hs
    obtain ⟨r, hr, hu⟩ := functions_isSheaf (continuousCondition Circle ℂ) ι W U hW hU
      (fun i => ⟨(s i).1, (s i).2.1⟩) fun i j => by
        have h := congrArg Subtype.val (hs i j)
        exact Subtype.ext h
    refine ⟨⟨r.1, r.2, fun z => ?_⟩, fun i => ?_, fun t ht => ?_⟩
    rotate_left
    · have h := congrArg Subtype.val (hr i)
      exact Subtype.ext h
    · have h := congrArg Subtype.val (hu ⟨t.1, t.2.1⟩ fun i => by
        have h := congrArg Subtype.val (ht i)
        exact Subtype.ext h)
      exact Subtype.ext h
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU z.2)
    have h1 : r.1 z = (s i).1 ⟨z.1, hi⟩ := congrFun (congrArg Subtype.val (hr i)) ⟨z.1, hi⟩
    rw [h1]
    exact (s i).2.2 ⟨z.1, hi⟩
  act r ζ := ⟨fun z => r.1 z * val (ζ.1 z),
    r.2.1.mul (IsLocallyConstant.continuous (IsLocallyConstant.comp ζ.2 val)), fun z => by
      rw [mul_pow, val_pow, mul_one, r.2.2]⟩
  act_zero r := Subtype.ext (funext fun z => mul_one _)
  act_act r ζ η := Subtype.ext (funext fun z => mul_assoc _ _ _)
  res_act _ _ _ := rfl
  exists_diff {U} r r' := by
    have h0 : ∀ z, r.1 z ≠ 0 := fun z => root_ne_zero (r.2.2 z)
    -- `r'/r` is continuous with values in `μ_m`
    have h1 : ∀ z, (r'.1 z / r.1 z) ^ m = 1 := fun z => by
      rw [div_pow, r.2.2, r'.2.2, div_self (zpow_ne_zero n (Circle.coe_ne_zero _))]
    choose ζ hζ using fun z => exists_val (h1 z)
    refine ⟨⟨ζ, locallyConstant_of_continuous ?_⟩, Subtype.ext (funext fun z => ?_), fun η hη =>
      Subtype.ext (funext fun z => val_injective ?_)⟩
    · simp only [hζ]
      exact r'.2.1.div r.2.1 h0
    · change r'.1 z = r.1 z * val (ζ z)
      rw [hζ, mul_div_cancel₀ _ (h0 z)]
    · have : r'.1 z = r.1 z * val (η.1 z) := congrFun (congrArg Subtype.val hη) z
      change _ = val (ζ z)
      rw [hζ, this, mul_div_cancel_left₀ _ (h0 z)]
  cover z := by
    obtain ⟨x, rfl⟩ := e_surjective z
    obtain ⟨r, hr, -⟩ := exists_root (m := m) (n := n) (a := x - 1 / 2) (b := x + 1 / 2)
      (by linarith)
    exact ⟨_, e_mem_arc ⟨by linarith, by linarith⟩, ⟨⟨r, hr⟩⟩⟩

/-! ### Step 2: the three arcs and the cocycle -/

/-- The lower ends of the intervals. -/
noncomputable def lo : Fin 3 → ℝ := ![-(1 / 4), 1 / 12, 5 / 12]
/-- The upper ends of the intervals. -/
noncomputable def hi : Fin 3 → ℝ := ![1 / 4, 7 / 12, 11 / 12]

/-- The arcs `U_0`, `U_1`, `U_2`. -/
noncomputable def U (k : Fin 3) : Opens Circle := arc (lo k) (hi k)

lemma length_le (k : Fin 3) : hi k - lo k ≤ 1 := by
  fin_cases k <;> simp [lo, hi] <;> norm_num

lemma U_cover : ⨆ k, U k = ⊤ := by
  refine top_le_iff.1 fun z _ => Opens.mem_iSup.2 ?_
  obtain ⟨x, rfl⟩ := e_surjective z
  -- move `x` by an integer into `[-1/6, 5/6)`
  have he : e (Int.fract (x + 1 / 6) - 1 / 6) = e x :=
    e_eq_iff.2 ⟨-⌊x + 1 / 6⌋, by push_cast; rw [Int.fract]; ring⟩
  have h0 := Int.fract_nonneg (x + 1 / 6)
  have h1 := Int.fract_lt_one (x + 1 / 6)
  rw [← he]
  set y := Int.fract (x + 1 / 6)
  rcases lt_or_ge y (1 / 3) with h | h
  · exact ⟨0, e_mem_arc ⟨by simp [lo]; linarith, by simp [hi]; linarith⟩⟩
  rcases lt_or_ge y (2 / 3) with h' | h'
  · exact ⟨1, e_mem_arc ⟨by simp [lo]; linarith, by simp [hi]; linarith⟩⟩
  · exact ⟨2, e_mem_arc ⟨by simp [lo]; linarith, by simp [hi]; linarith⟩⟩

/-- An integer in an open interval between two neighbouring integers around `c`. -/
lemma int_eq {k c : ℤ} (h1 : ((c : ℝ) - 1) < k) (h2 : (k : ℝ) < c + 1) : k = c := by
  have h1' : c - 1 < k := by exact_mod_cast h1
  have h2' : k < c + 1 := by exact_mod_cast h2
  omega

/-- For a point of `U_0 ∩ U_1` the numbers in the two intervals are equal, in `(1/12, 1/4)`. -/
lemma mem_01 {z : Circle} : z ∈ U 0 ⊓ U 1 ↔ ∃ x ∈ Set.Ioo (1 / 12 : ℝ) (1 / 4), e x = z := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
    simp only [lo, hi, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ioo] at hx hy
    obtain ⟨k, hk⟩ := e_eq_iff.1 h
    have : k = 0 := int_eq (by push_cast; linarith) (by push_cast; linarith)
    subst this
    simp only [Int.cast_zero, add_zero] at hk
    subst hk
    exact ⟨y, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e_mem_arc ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩,
      e_mem_arc ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩⟩

/-- For a point of `U_1 ∩ U_2` the numbers in the two intervals are equal, in `(5/12, 7/12)`. -/
lemma mem_12 {z : Circle} : z ∈ U 1 ⊓ U 2 ↔ ∃ x ∈ Set.Ioo (5 / 12 : ℝ) (7 / 12), e x = z := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
    simp only [lo, hi, Matrix.cons_val_one, Matrix.cons_val, Set.mem_Ioo] at hx hy
    obtain ⟨k, hk⟩ := e_eq_iff.1 h
    have : k = 0 := int_eq (by push_cast; linarith) (by push_cast; linarith)
    subst this
    simp only [Int.cast_zero, add_zero] at hk
    subst hk
    exact ⟨y, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e_mem_arc ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩,
      e_mem_arc ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩⟩

/-- For a point of `U_0 ∩ U_2` the number in the interval of `U_0` lies in `(-1/4, -1/12)`, and the
one for `U_2` is greater by `1`. -/
lemma mem_02 {z : Circle} : z ∈ U 0 ⊓ U 2 ↔ ∃ x ∈ Set.Ioo (-(1 / 4) : ℝ) (-(1 / 12)), e x = z := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, h⟩⟩
    simp only [lo, hi, Matrix.cons_val_zero, Matrix.cons_val, Set.mem_Ioo] at hx hy
    obtain ⟨k, hk⟩ := e_eq_iff.1 h
    have : k = 1 := int_eq (by push_cast; linarith) (by push_cast; linarith)
    subst this
    push_cast at hk
    exact ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e_mem_arc ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩, ?_⟩
    rw [show e x = e (x + 1) from e_eq_iff.2 ⟨-1, by push_cast; ring⟩]
    exact e_mem_arc ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩

/-- The choice `r_k(e^{2πix}) = e^{2πinx/m}` for `x` in the interval of `U_k`. -/
def IsChoice (r : ∀ k, (rootTorsor m n).sec (U k)) : Prop :=
  ∀ k x (hx : x ∈ Set.Ioo (lo k) (hi k)),
    (r k).1 ⟨e x, e_mem_arc hx⟩ = Complex.exp (2 * Real.pi * Complex.I * n * x / m)

lemma exists_choice : ∃ r : ∀ k, (rootTorsor m n).sec (U k), IsChoice r := by
  choose r h hr using fun k => exists_root (m := m) (n := n) (length_le k)
  exact ⟨fun k => ⟨r k, h k⟩, hr⟩

/-- The value of a difference at the point `e^{2πix} = e^{2πiy}`. -/
lemma difference_val {r : ∀ k, (rootTorsor m n).sec (U k)} (hr : IsChoice r)
    {f : Z1 (constantSheaf Circle (Mu m)) U} (hf : (rootTorsor m n).Differences r f.1)
    {j k : Fin 3} {z : Circle} (hz : z ∈ U j ⊓ U k) {x y : ℝ} (hx : x ∈ Set.Ioo (lo j) (hi j))
    (hy : y ∈ Set.Ioo (lo k) (hi k)) (hxz : e x = z) (hyz : e y = z) :
    val ((f.1 j k).1 ⟨z, hz⟩) = Complex.exp (2 * Real.pi * Complex.I * n * (y - x) / m) := by
  have h : (r k).1 ⟨z, hz.2⟩ = (r j).1 ⟨z, hz.1⟩ * val ((f.1 j k).1 ⟨z, hz⟩) :=
    congrFun (congrArg Subtype.val (hf j k)) ⟨z, hz⟩
  have h1 : (r j).1 ⟨z, hz.1⟩ = Complex.exp (2 * Real.pi * Complex.I * n * x / m) := by
    subst hxz; exact hr j x hx
  have h2 : (r k).1 ⟨z, hz.2⟩ = Complex.exp (2 * Real.pi * Complex.I * n * y / m) := by
    subst hyz; exact hr k y hy
  rw [h1, h2] at h
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * Real.pi * Complex.I * n * x / m))
  rw [← h, ← Complex.exp_add]
  congr 1
  ring

/-- Step 2: the differences are `1` on `U_0 ∩ U_1` and on `U_1 ∩ U_2`, and `e^{2πin/m}` on
`U_0 ∩ U_2`. -/
lemma cocycle_values {r : ∀ k, (rootTorsor m n).sec (U k)} (hr : IsChoice r)
    {f : Z1 (constantSheaf Circle (Mu m)) U} (hf : (rootTorsor m n).Differences r f.1) :
    (∀ z, val ((f.1 0 1).1 z) = 1) ∧ (∀ z, val ((f.1 1 2).1 z) = 1) ∧
      ∀ z, val ((f.1 0 2).1 z) = Complex.exp (2 * Real.pi * Complex.I * n / m) := by
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
  · obtain ⟨x, hx, hxz⟩ := mem_01.1 hz
    rw [difference_val hr hf hz (x := x) (y := x)
      ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩
      ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩ hxz hxz]
    simp
  · obtain ⟨x, hx, hxz⟩ := mem_12.1 hz
    rw [difference_val hr hf hz (x := x) (y := x)
      ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩
      ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩ hxz hxz]
    simp
  · obtain ⟨x, hx, hxz⟩ := mem_02.1 hz
    rw [difference_val hr hf hz (x := x) (y := x + 1)
      ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩
      ⟨by simp [lo]; linarith [hx.1], by simp [hi]; linarith [hx.2]⟩ hxz
      ((e_eq_iff.2 ⟨1, by push_cast; ring⟩).trans hxz)]
    congr 1
    push_cast
    ring

/-! ### Step 3: the class -/

/-- The arcs and their intersections in pairs are connected, and all three have no common point. -/
lemma arcs_connected : (∀ k, IsConnected (U k : Set Circle)) ∧
    IsConnected (U 0 ⊓ U 1 : Set Circle) ∧ IsConnected (U 1 ⊓ U 2 : Set Circle) ∧
    IsConnected (U 0 ⊓ U 2 : Set Circle) ∧ ∀ z, ¬ (z ∈ U 0 ∧ z ∈ U 1 ∧ z ∈ U 2) := by
  have key : ∀ a b : ℝ, a < b → IsConnected (e '' Set.Ioo a b) := fun a b h =>
    (isConnected_Ioo h).image _ e_continuous.continuousOn
  refine ⟨fun k => key _ _ (by fin_cases k <;> simp [lo, hi] <;> norm_num), ?_, ?_, ?_, ?_⟩
  · convert key (1 / 12) (1 / 4) (by norm_num) using 1
    ext z; exact mem_01
  · convert key (5 / 12) (7 / 12) (by norm_num) using 1
    ext z; exact mem_12
  · convert key (-(1 / 4)) (-(1 / 12)) (by norm_num) using 1
    ext z; exact mem_02
  · rintro z ⟨h0, h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := mem_01.1 ⟨h0, h1⟩
    obtain ⟨y, hy, h⟩ := mem_12.1 ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := e_eq_iff.1 h
    have h3 : (0 : ℝ) < k := by linarith [hx.2, hy.1]
    have h4 : (k : ℝ) < 1 := by linarith [hx.1, hy.2]
    have h3' : 0 < k := by exact_mod_cast h3
    have h4' : k < 1 := by exact_mod_cast h4
    omega

/-- `e^{2πin/m} = 1` means that `m` divides `n`. -/
lemma exp_eq_one_iff : Complex.exp (2 * Real.pi * Complex.I * n / m) = 1 ↔ (m : ℤ) ∣ n := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  rw [div_eq_iff hm]
  constructor
  · intro h
    have h' : (n : ℂ) = ((m * k : ℤ) : ℂ) := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      rw [h]; push_cast; ring
    exact_mod_cast h'
  · rintro rfl
    push_cast; ring

/-- If the class is trivial, `m` divides `n`: the corrections are constants `ζ_0, ζ_1, ζ_2`. -/
lemma dvd_of_cls {r : ∀ k, (rootTorsor m n).sec (U k)} (hr : IsChoice r)
    {f : Z1 (constantSheaf Circle (Mu m)) U} (hf : (rootTorsor m n).Differences r f.1)
    (h : cls _ U f = 0) : (m : ℤ) ∣ n := by
  obtain ⟨b, hb⟩ := (cls_eq_zero_iff f).1 h
  have hc : ∀ k, ∃ ζ : Mu m, ∀ z, (b k).1 z = ζ := fun k => by
    have : ConnectedSpace (U k) := isConnected_iff_connectedSpace.1 (arcs_connected.1 k)
    obtain ⟨z0⟩ : Nonempty (U k) := inferInstance
    exact ⟨(b k).1 z0, fun z => IsLocallyConstant.apply_eq_of_preconnectedSpace (b k).2 z z0⟩
  choose ζ hζ using hc
  have hb' : ∀ j k (z : (U j ⊓ U k : Opens Circle)), (f.1 j k).1 z = ζ k - ζ j := fun j k z => by
    have h1 : (f.1 j k).1 z = (b k).1 ⟨z.1, z.2.2⟩ - (b j).1 ⟨z.1, z.2.1⟩ :=
      congrFun (congrArg Subtype.val (hb j k)) z
    rw [h1, hζ, hζ]
  obtain ⟨h01, h12, h02⟩ := cocycle_values hr hf
  obtain ⟨z01, hz01⟩ := arcs_connected.2.1.nonempty
  obtain ⟨z12, hz12⟩ := arcs_connected.2.2.1.nonempty
  obtain ⟨z02, hz02⟩ := arcs_connected.2.2.2.1.nonempty
  have e1 : ζ 1 - ζ 0 = 0 := val_injective ((hb' 0 1 ⟨z01, hz01⟩) ▸ h01 _)
  have e2 : ζ 2 - ζ 1 = 0 := val_injective ((hb' 1 2 ⟨z12, hz12⟩) ▸ h12 _)
  have e3 := h02 ⟨z02, hz02⟩
  rw [hb', ← sub_add_sub_cancel (ζ 2) (ζ 1) (ζ 0), e1, e2, add_zero, val_zero] at e3
  exact exp_eq_one_iff.1 e3.symm

/-- If `m` divides `n`, then `z^{n/m}` is a root on the circle. -/
lemma global_root (h : (m : ℤ) ∣ n) : Nonempty ((rootTorsor m n).sec ⊤) := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨⟨fun z => ((z.1 : Circle) : ℂ) ^ q, ?_, fun z => ?_⟩⟩
  · have hc : Continuous fun z : (⊤ : Opens Circle) => ((z.1 : Circle) : ℂ) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact hc.zpow₀ q fun z => Or.inl (Circle.coe_ne_zero _)
  · rw [← zpow_natCast, ← zpow_mul, mul_comm]

/-- Certifies `x.top.choices.roots.solution`, for `m ≥ 1` and every integer `n`. (a) The continuous
`r : V → ℂ` with `r(z)^m = z^n`, with the action `r ↦ rζ`, are the torsor `rootTorsor m n` under the
constant sheaf with the group `μ_m`. (b) The arcs `U_0, U_1, U_2` cover the circle, there are roots
with `r_k(e^{2πix}) = e^{2πinx/m}`, and their differences are `1` on `U_0 ∩ U_1` and `U_1 ∩ U_2` and
`e^{2πin/m}` on `U_0 ∩ U_2`. (c) The class is trivial, and there is a continuous root on the whole
circle, exactly if `m` divides `n`. -/
theorem certify (m : ℕ) [NeZero m] (n : ℤ) :
    (∀ (V : Opens Circle) (r : V → ℂ), (Continuous r ∧ ∀ z, r z ^ m = ((z : Circle) : ℂ) ^ n) ↔
      ∃ s : (rootTorsor m n).sec V, s.1 = r) ∧
    (∀ (V : Opens Circle) (s : (rootTorsor m n).sec V) (ζ : (constantSheaf Circle (Mu m)).sec V) z,
      ((rootTorsor m n).act s ζ).1 z = s.1 z * val (ζ.1 z)) ∧
    ⨆ k, U k = ⊤ ∧
    (∃ r : ∀ k, (rootTorsor m n).sec (U k), IsChoice r) ∧
    (∀ (r : ∀ k, (rootTorsor m n).sec (U k)) (f : Z1 (constantSheaf Circle (Mu m)) U),
      IsChoice r → (rootTorsor m n).Differences r f.1 →
        (∀ z, val ((f.1 0 1).1 z) = 1) ∧ (∀ z, val ((f.1 1 2).1 z) = 1) ∧
        ∀ z, val ((f.1 0 2).1 z) = Complex.exp (2 * Real.pi * Complex.I * n / m)) ∧
    (∀ hT : ∀ k, Nonempty ((rootTorsor m n).sec (U k)),
      (rootTorsor m n).cls hT = 0 ↔ (m : ℤ) ∣ n) ∧
    ((∃ r : Circle → ℂ, Continuous r ∧ ∀ z : Circle, r z ^ m = (z : ℂ) ^ n) ↔ (m : ℤ) ∣ n) := by
  have hcls : ∀ hT : ∀ k, Nonempty ((rootTorsor m n).sec (U k)),
      (rootTorsor m n).cls hT = 0 ↔ (m : ℤ) ∣ n := fun hT => by
    obtain ⟨r, hr⟩ := exists_choice (m := m) (n := n)
    have hf := (rootTorsor m n).differences_cocycle r
    exact ⟨fun h => dvd_of_cls hr hf ((Classes.cls_eq hf hT).symm.trans h),
      fun h => (Classes.global_iff U_cover _ hT).1 (global_root h)⟩
  refine ⟨fun V r => ⟨fun h => ⟨⟨r, h⟩, rfl⟩, ?_⟩, fun _ _ _ _ => rfl, U_cover, exists_choice,
    fun r f hr hf => cocycle_values hr hf, hcls, ?_⟩
  · rintro ⟨s, rfl⟩
    exact s.2
  · obtain ⟨t, -⟩ := exists_choice (m := m) (n := n)
    rw [← hcls fun k => ⟨t k⟩, ← Classes.global_iff U_cover]
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨⟨fun z => r z.1, hr.comp continuous_subtypeVal, fun z => h z.1⟩⟩
    · rintro ⟨s⟩
      exact ⟨fun z => s.1 ⟨z, trivial⟩, s.2.1.comp (continuous_id.subtype_mk _),
        fun z => s.2.2 ⟨z, trivial⟩⟩

end Arche.Lessons.LocalChoices.Roots
