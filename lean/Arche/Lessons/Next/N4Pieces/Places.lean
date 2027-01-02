import Arche.Lessons.Next.N4Pieces.Components
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! The spaces of arrangements of `n` different points on the line, on the circle, in the plane. -/

namespace Arche.Lessons.Next.N4Pieces.Places

open Set Topology Function

/-- The arrangements: the `n`-tuples of points of `Y` that are different from each other, with the
subspace topology of the product. -/
abbrev F (n : ℕ) (Y : Type*) : Type _ := {y : Fin n → Y // Injective y}

/-! Step 1 is the theorem `Components.pieces`. It gives also which points share a component. -/

lemma same_piece {X ι : Type*} [TopologicalSpace X] {V : ι → Set X}
    (h : ∀ i, ∀ x ∈ V i, connectedComponent x = V i) (hc : ∀ x, ∃ i, x ∈ V i) (x y : X) :
    connectedComponent x = connectedComponent y ↔ ∃ i, x ∈ V i ∧ y ∈ V i := by
  constructor
  · intro hxy
    obtain ⟨i, hi⟩ := hc x
    exact ⟨i, hi, h i x hi ▸ hxy ▸ mem_connectedComponent⟩
  · rintro ⟨i, hx, hy⟩
    rw [h i x hx, h i y hy]

/-! Step 2: an open interval -/

section Line

variable {n : ℕ} {Y : Type*} [LinearOrder Y]

/-- The numbers of a tuple of different numbers can be put in order. -/
lemma exists_order {x : Fin n → Y} (hx : Injective x) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) :=
  ⟨Tuple.sort x, (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Equiv.injective _))⟩

/-- They can be put in order in only one way. -/
lemma order_unique {x : Fin n → Y} (hx : Injective x) {σ τ : Equiv.Perm (Fin n)}
    (h1 : StrictMono (x ∘ σ)) (h2 : StrictMono (x ∘ τ)) : σ = τ := by
  have h : x ∘ σ = x ∘ τ := (h1.range_inj_of_wellFoundedLT h2).1 (by
    rw [σ.surjective.range_comp, τ.surjective.range_comp])
  exact Equiv.ext fun i => hx (congrFun h i)

lemma same_order {Z : Type*} [LinearOrder Z] {x : Fin n → Y} {y : Fin n → Z} (hx : Injective x) :
    (∃ σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) ∧ StrictMono (y ∘ σ)) ↔
      ∀ i j, x i < x j ↔ y i < y j := by
  constructor
  · rintro ⟨σ, h1, h2⟩ i j
    have e1 := h1.lt_iff_lt (a := σ.symm i) (b := σ.symm j)
    have e2 := h2.lt_iff_lt (a := σ.symm i) (b := σ.symm j)
    simp only [comp_apply, Equiv.apply_symm_apply] at e1 e2
    exact e1.trans e2.symm
  · intro h
    obtain ⟨σ, hσ⟩ := exists_order hx
    exact ⟨σ, hσ, fun i j hij => (h _ _).1 (hσ hij)⟩

variable [TopologicalSpace Y]

/-- The arrangements with the order `σ`. -/
def V (σ : Equiv.Perm (Fin n)) : Set (F n Y) := {y | StrictMono (y.1 ∘ σ)}

lemma V_open [OrderClosedTopology Y] (σ : Equiv.Perm (Fin n)) : IsOpen (V σ : Set (F n Y)) := by
  have : (V σ : Set (F n Y)) = ⋂ i, ⋂ j, ⋂ (_ : i < j), {y | y.1 (σ i) < y.1 (σ j)} := by
    ext y
    simp only [mem_iInter]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt
      ((continuous_apply _).comp continuous_subtypeVal)
      ((continuous_apply _).comp continuous_subtypeVal)

/-- The point `(1 - t) y + t z` of an interval, with what the proof uses about it. -/
structure Segments (Y : Type*) [LinearOrder Y] [TopologicalSpace Y] where
  /-- the point -/
  c : unitInterval → Y → Y → Y
  cont : ∀ y z, Continuous fun t => c t y z
  zero : ∀ y z, c 0 y z = y
  one : ∀ y z, c 1 y z = z
  mono : ∀ t {y y' z z'}, y < y' → z < z' → c t y z < c t y' z'

lemma seg_lt (t : unitInterval) {y y' z z' : ℝ} (h1 : y < y') (h2 : z < z') :
    (1 - (t : ℝ)) * y + t * z < (1 - (t : ℝ)) * y' + t * z' := by
  have h0 := t.2.1
  rcases t.2.2.lt_or_eq with h | h
  · have := mul_lt_mul_of_pos_left h1 (sub_pos.2 h)
    have := mul_le_mul_of_nonneg_left h2.le h0
    linarith
  · rw [h]; linarith

/-- The line. -/
def segReal : Segments ℝ where
  c t y z := (1 - (t : ℝ)) * y + t * z
  cont y z := by fun_prop
  zero y z := by simp
  one y z := by simp
  mono t := seg_lt t

/-- The interval from `0` to `1`. -/
abbrev J : Type := Ioo (0 : ℝ) 1

/-- The interval is convex. -/
def segJ : Segments J where
  c t y z := ⟨(1 - (t : ℝ)) * y + t * z,
    (convex_Ioo (0 : ℝ) 1) y.2 z.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩
  cont y z := by fun_prop
  zero y z := by simp
  one y z := by simp
  mono t _ _ _ _ h1 h2 := seg_lt t h1 h2

/-- The set of the arrangements with the order `σ` contains with two points their segment. -/
lemma V_path (S : Segments Y) (hne : ∃ a : Fin n → Y, StrictMono a) (σ : Equiv.Perm (Fin n)) :
    IsPathConnected (V σ : Set (F n Y)) := by
  rw [isPathConnected_iff]
  constructor
  · obtain ⟨a, ha⟩ := hne
    refine ⟨⟨a ∘ σ.symm, ha.injective.comp σ.symm.injective⟩, ?_⟩
    show StrictMono ((a ∘ σ.symm) ∘ σ)
    simpa [comp_assoc] using ha
  · intro y hy z hz
    have hm : ∀ t, StrictMono ((fun i => S.c t (y.1 i) (z.1 i)) ∘ σ) := fun t i j hij =>
      S.mono t (hy hij) (hz hij)
    have hi : ∀ t, Injective fun i => S.c t (y.1 i) (z.1 i) := fun t => by
      have := (hm t).injective.comp σ.symm.injective
      simpa [comp_assoc] using this
    refine ⟨⟨⟨fun t => ⟨fun i => S.c t (y.1 i) (z.1 i), hi t⟩, ?_⟩, ?_, ?_⟩, hm⟩
    · exact (continuous_pi fun i => S.cont _ _).subtype_mk _
    · exact Subtype.ext (funext fun i => S.zero _ _)
    · exact Subtype.ext (funext fun i => S.one _ _)

omit [TopologicalSpace Y] in
lemma V_disj (y : F n Y) (σ τ : Equiv.Perm (Fin n)) (h1 : y ∈ V σ) (h2 : y ∈ V τ) : σ = τ :=
  order_unique y.2 h1 h2

omit [TopologicalSpace Y] in
lemma V_cover (y : F n Y) : ∃ σ, y ∈ V σ := exists_order y.2

end Line

lemma tuple_real (n : ℕ) : ∃ a : Fin n → ℝ, StrictMono a :=
  ⟨fun i => (i : ℕ), fun _ _ h => Nat.cast_lt.2 h⟩

lemma tuple_J (n : ℕ) : ∃ a : Fin n → J, StrictMono a := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun i => ⟨((i : ℕ) + 1 : ℝ) / (n + 1), by positivity, ?_⟩, fun i j h => ?_⟩
  · rw [div_lt_one hn]
    have : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.2
    linarith
  · refine Subtype.mk_lt_mk.2 (div_lt_div_of_pos_right ?_ hn)
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
    linarith

/-! Step 3: the circle -/

section CirclePart

open Complex

/-- The point `e^{2πit}` of the circle. -/
noncomputable def e (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

lemma e_continuous : Continuous e := by unfold e; fun_prop

lemma e_coe (t : ℝ) : (e t : ℂ) = Complex.exp ((2 * Real.pi * t : ℝ) * I) := Circle.coe_exp _

lemma neg_e (t : ℝ) : -(e t : ℂ) = Complex.exp ((2 * Real.pi * t - Real.pi : ℝ) * I) := by
  rw [e_coe, ofReal_sub, sub_mul, Complex.exp_sub, exp_pi_mul_I, div_neg, div_one]

lemma arg_neg_e {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    arg (-(e t : ℂ)) = 2 * Real.pi * t - Real.pi := by
  have hp := Real.pi_pos
  rw [neg_e, arg_exp_mul_I, toIocMod_eq_self]
  constructor
  · nlinarith [ht.1]
  · nlinarith [ht.2]

lemma neg_mem_slit {w : Circle} (hw : w ≠ 1) : -(w : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  simp only [neg_re, neg_im, neg_eq_zero] at h1 h2
  have h3 : normSq (w : ℂ) = 1 := Circle.normSq_coe w
  rw [normSq_apply, h2] at h3
  have h4 : (w : ℂ).re = 1 := by nlinarith
  exact hw (Circle.ext (Complex.ext (by simpa using h4) (by simpa using h2)))

lemma turn_mem {w : Circle} (hw : w ≠ 1) :
    arg (-(w : ℂ)) / (2 * Real.pi) + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
  have hp := Real.pi_pos
  have h1 := neg_pi_lt_arg (-(w : ℂ))
  have h2 := (arg_le_pi (-(w : ℂ))).lt_of_ne (mem_slitPlane_iff_arg.1 (neg_mem_slit hw)).1
  have h3 : -(1 / 2) < arg (-(w : ℂ)) / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have h4 : arg (-(w : ℂ)) / (2 * Real.pi) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  constructor <;> linarith

lemma e_ne_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : e t ≠ 1 := fun h => by
  have hp := Real.pi_pos
  have h1 := arg_neg_e ht
  rw [h, Circle.coe_one, arg_neg_one] at h1
  nlinarith [ht.2]

lemma e_turn (w : Circle) : e (arg (-(w : ℂ)) / (2 * Real.pi) + 1 / 2) = w := by
  apply Circle.ext
  have hp := Real.pi_pos.ne'
  have h := neg_e (arg (-(w : ℂ)) / (2 * Real.pi) + 1 / 2)
  have h1 : 2 * Real.pi * (arg (-(w : ℂ)) / (2 * Real.pi) + 1 / 2) - Real.pi = arg (-(w : ℂ)) := by
    field_simp; ring
  have h2 := norm_mul_exp_arg_mul_I (-(w : ℂ))
  rw [norm_neg, Circle.norm_coe, ofReal_one, one_mul] at h2
  rw [h1, h2] at h
  exact neg_injective h

/-- The map `t ↦ e^{2πit}` is a homeomorphism from `(0,1)` to the circle without `1`. -/
noncomputable def cut : J ≃ₜ {w : Circle // w ≠ 1} where
  toFun t := ⟨e t, e_ne_one t.2⟩
  invFun w := ⟨arg (-(w.1 : ℂ)) / (2 * Real.pi) + 1 / 2, turn_mem w.2⟩
  left_inv t := Subtype.ext (by
    have hp := Real.pi_pos.ne'
    show arg (-(e t : ℂ)) / (2 * Real.pi) + 1 / 2 = t
    rw [arg_neg_e t.2]; field_simp; ring)
  right_inv w := Subtype.ext (e_turn w.1)
  continuous_toFun := (e_continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun w => ?_) _
    have h1 : ContinuousAt (fun w : {w : Circle // w ≠ 1} => arg (-(w.1 : ℂ))) w :=
      ContinuousAt.comp (f := fun w : {w : Circle // w ≠ 1} => -(w.1 : ℂ))
        (continuousAt_arg (neg_mem_slit w.2)) (by fun_prop)
    exact (h1.div_const _).add_const _

/-- A homeomorphism of the places gives one of the arrangements. -/
def mapF (m : ℕ) {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (h : Y ≃ₜ Z) :
    F m Y ≃ₜ F m Z where
  toFun y := ⟨h ∘ y.1, h.injective.comp y.2⟩
  invFun z := ⟨h.symm ∘ z.1, h.symm.injective.comp z.2⟩
  left_inv y := Subtype.ext (funext fun i => h.symm_apply_apply _)
  right_inv z := Subtype.ext (funext fun i => h.apply_symm_apply _)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact h.continuous.comp ((continuous_apply i).comp continuous_subtypeVal)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact h.symm.continuous.comp ((continuous_apply i).comp continuous_subtypeVal)

/-- The circle is turned until the first point is at `1`. -/
noncomputable def turnFirst (m : ℕ) : F (m + 1) Circle ≃ₜ Circle × F m {w : Circle // w ≠ 1} where
  toFun z := (z.1 0, ⟨fun k : Fin m => ⟨z.1 k.succ / z.1 0, fun h =>
    Fin.succ_ne_zero k (z.2 (div_eq_one.1 h))⟩, fun k l h => by
      have := congrArg Subtype.val h
      exact Fin.succ_injective _ (z.2 (div_left_injective this))⟩)
  invFun w := ⟨Fin.cons w.1 fun k => w.1 * (w.2.1 k).1, by
    rw [Fin.cons_injective_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact (w.2.1 k).2 (mul_eq_left.1 hk)
    · exact fun k l h => w.2.2 (Subtype.ext (mul_left_cancel h))⟩
  left_inv z := by
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · simp
  right_inv w := by
    refine Prod.ext rfl (Subtype.ext (funext fun k => Subtype.ext ?_))
    simp
  continuous_toFun := by
    have h : ∀ i, Continuous fun z : F (m + 1) Circle => z.1 i := fun i =>
      (continuous_apply i).comp continuous_subtypeVal
    exact (h 0).prodMk ((continuous_pi fun k : Fin m =>
      ((h k.succ).div' (h 0)).subtype_mk _).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases ?_ (fun k => ?_) i
    · exact continuous_fst
    · simp only [Fin.cons_succ]
      exact continuous_fst.mul (continuous_subtypeVal.comp ((continuous_apply k).comp
        (continuous_subtypeVal.comp continuous_snd)))

/-- The arrangements on the circle are a circle times the arrangements in `(0,1)`. -/
noncomputable def H (m : ℕ) : F (m + 1) Circle ≃ₜ Circle × F m J :=
  (turnFirst m).trans ((Homeomorph.refl _).prodCongr (mapF m cut).symm)

/-- The angle from `0` up to, but not including, `2π` through which one goes in the positive sense
from `z` to `w`. -/
noncomputable def angle (z w : Circle) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (arg ((w : ℂ) / z))

/-- The angle is what its name says. -/
lemma angle_spec (z w : Circle) :
    0 ≤ angle z w ∧ angle z w < 2 * Real.pi ∧ (w : ℂ) = z * Complex.exp (angle z w * I) := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0 (arg ((w : ℂ) / z))
  refine ⟨h.1, by rw [zero_add] at h; exact h.2, ?_⟩
  have h1 : Circle.exp (angle z w) = w / z := by
    rw [angle, toIcoMod, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq, ← Circle.coe_div,
      Circle.exp_arg]
  have h2 := congrArg (fun u : Circle => (z : ℂ) * u) h1
  simp only [Circle.coe_exp, Circle.coe_div] at h2
  rw [h2, mul_div_cancel₀ _ (Circle.coe_ne_zero z)]

lemma angle_e (z : Circle) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : angle z (z * e t) = 2 * Real.pi * t := by
  have hp := Real.pi_pos
  rw [angle, Circle.coe_mul, mul_div_cancel_left₀ _ (Circle.coe_ne_zero z), e_coe, arg_exp_mul_I,
    toIocMod, toIcoMod_sub_zsmul, toIcoMod_eq_self]
  constructor
  · positivity
  · nlinarith

lemma angle_self (z : Circle) : angle z z = 0 := by
  have := angle_e z le_rfl one_pos
  simpa [e] using this

/-- The numbers in `(0,1)` are the angles, as parts of the whole turn. -/
lemma angle_H {m : ℕ} (x : F (m + 1) Circle) (k : Fin m) :
    angle (x.1 0) (x.1 k.succ) = 2 * Real.pi * ((H m x).2.1 k : ℝ) := by
  have h : e ((H m x).2.1 k : ℝ) = x.1 k.succ / x.1 0 := e_turn _
  have h2 : x.1 k.succ = x.1 0 * e ((H m x).2.1 k : ℝ) := by rw [h]; simp
  conv_lhs => rw [h2]
  exact angle_e _ ((H m x).2.1 k).2.1.le ((H m x).2.1 k).2.2

/-- The product of the circle and the arrangements in `(0,1)` with the order `σ`. -/
noncomputable def W {m : ℕ} (σ : Equiv.Perm (Fin m)) : Set (F (m + 1) Circle) := H m ⁻¹' (univ ×ˢ V σ)

lemma W_pieces (m : ℕ) : Components.ArePieces (W (m := m)) :=
  Components.pieces (W (m := m))
    (fun σ => (isOpen_univ.prod (V_open σ)).preimage (H m).continuous)
    (fun σ => (H m).isPathConnected_preimage.2
      (isPathConnected_univ.prod (V_path segJ (tuple_J m) σ)))
    (fun _ σ τ h1 h2 => V_disj _ σ τ h1.2 h2.2)
    (fun x => (V_cover (H m x).2).imp fun _ h => ⟨mem_univ _, h⟩)

lemma circle_same {m : ℕ} (x y : F (m + 1) Circle) :
    connectedComponent x = connectedComponent y ↔
      ∀ i j, angle (x.1 0) (x.1 i) < angle (x.1 0) (x.1 j) ↔
        angle (y.1 0) (y.1 i) < angle (y.1 0) (y.1 j) := by
  have hp := Real.two_pi_pos
  rw [same_piece (W_pieces m).1 fun x => (V_cover (H m x).2).imp fun _ h => ⟨mem_univ _, h⟩]
  have h1 : (∃ σ, x ∈ W σ ∧ y ∈ W σ) ↔
      ∃ σ : Equiv.Perm (Fin m), StrictMono ((H m x).2.1 ∘ σ) ∧ StrictMono ((H m y).2.1 ∘ σ) :=
    exists_congr fun σ => and_congr (and_iff_right (mem_univ _)) (and_iff_right (mem_univ _))
  rw [h1, same_order (H m x).2.2]
  have pos : ∀ (z : F (m + 1) Circle) k, 0 < 2 * Real.pi * ((H m z).2.1 k : ℝ) := fun z k =>
    mul_pos hp ((H m z).2.1 k).2.1
  constructor
  · intro h i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · simp only [angle_self, angle_H, pos]
    · simp only [angle_self, angle_H, (pos _ _).not_gt]
    · simp only [angle_H, mul_lt_mul_iff_right₀ hp]
      exact h k l
  · intro h k l
    have := h k.succ l.succ
    simp only [angle_H, mul_lt_mul_iff_right₀ hp] at this
    exact this

/-- Every order with the first point at the beginning occurs. -/
lemma circle_occurs {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (h0 : σ ⟨0, hn⟩ = ⟨0, hn⟩) :
    ∃ x : F n Circle, StrictMono fun k => angle (x.1 ⟨0, hn⟩) (x.1 (σ k)) := by
  have hp := Real.two_pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ k : Fin n, angle 1 (e ((k : ℕ) / n)) = 2 * Real.pi * ((k : ℕ) / n) := fun k => by
    have := angle_e 1 (t := (k : ℕ) / n) (by positivity)
      ((div_lt_one hn').2 (by exact_mod_cast k.2))
    rwa [one_mul] at this
  have hm : StrictMono fun k : Fin n => angle 1 (e ((k : ℕ) / n)) := fun k l h => by
    simp only [key]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by exact_mod_cast h) hn') hp
  refine ⟨⟨fun i => e (((σ.symm i : Fin n) : ℕ) / n), fun i j h => ?_⟩, ?_⟩
  · exact σ.symm.injective (hm.injective (congrArg (angle 1) h))
  · have h1 : σ.symm ⟨0, hn⟩ = ⟨0, hn⟩ := by rw [Equiv.symm_apply_eq, h0]
    have h2 : e 0 = 1 := by simp [e]
    simpa [h1, h2] using hm

end CirclePart

/-! Step 4: the plane -/

section Plane

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- One point walks from its place to a free place, around the others. -/
lemma walk {n : ℕ} (x : F n Plane) (i : Fin n) (z : Plane) (hz : ∀ j, j ≠ i → z ≠ x.1 j)
    (y : F n Plane) (hy : y.1 = update x.1 i z) : Joined x y := by
  have hD : ({p | ∃ j, j ≠ i ∧ x.1 j = p} : Set Plane).Countable :=
    ((finite_range x.1).subset (by rintro p ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)).countable
  have hr : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨γ, hγ⟩ := (hD.isPathConnected_compl_of_one_lt_rank hr).joinedIn (x.1 i)
    (by rintro ⟨j, hj, h⟩; exact hj (x.2 h)) z (by rintro ⟨j, hj, h⟩; exact hz j hj h.symm)
  have hinj : ∀ t, Injective (update x.1 i (γ t)) := fun t j k hjk => by
    by_cases hj : j = i <;> by_cases hk : k = i
    · rw [hj, hk]
    · subst hj
      rw [update_self, update_of_ne hk] at hjk
      exact absurd ⟨k, hk, hjk.symm⟩ (hγ t)
    · subst hk
      rw [update_self, update_of_ne hj] at hjk
      exact absurd ⟨j, hj, hjk⟩ (hγ t)
    · rw [update_of_ne hj, update_of_ne hk] at hjk
      exact x.2 hjk
  refine ⟨⟨⟨fun t => ⟨update x.1 i (γ t), hinj t⟩, ?_⟩, ?_, ?_⟩⟩
  · exact (continuous_const.update i γ.continuous).subtype_mk _
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp [hy])

/-- The points go one after the other to places that are new. -/
lemma walk_all {n : ℕ} (x z : F n Plane) (h : ∀ i j, z.1 i ≠ x.1 j) : Joined x z := by
  have hinj : ∀ k : ℕ, Injective fun i : Fin n => if (i : ℕ) < k then z.1 i else x.1 i := by
    intro k i j hij
    dsimp only at hij
    split_ifs at hij
    · exact z.2 hij
    · exact absurd hij (h _ _)
    · exact absurd hij.symm (h _ _)
    · exact x.2 hij
  have main : ∀ k ≤ n, Joined x ⟨_, hinj k⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => by simpa using Joined.refl x
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (walk _ ⟨k, hk⟩ (z.1 ⟨k, hk⟩) (fun j hj => ?_) _ ?_)
      · dsimp only
        split_ifs
        · exact fun h' => hj (z.2 h').symm
        · exact h _ _
      · funext j
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; simp
        · have : (j : ℕ) ≠ k := fun h' => hj (Fin.ext h')
          rw [update_of_ne hj]
          have : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
          simp only [this]
  simpa using main n le_rfl

lemma plane_joined {n : ℕ} (x y : F n Plane) : Joined x y := by
  -- `n` different points that are different from all `x i` and all `y j`
  have hinf : (range x.1 ∪ range y.1)ᶜ.Infinite :=
    ((finite_range x.1).union (finite_range y.1)).infinite_compl
  let f := hinf.natEmbedding
  let z : F n Plane := ⟨fun i => f (i : ℕ), fun i j h =>
    Fin.ext (f.injective (Subtype.ext h))⟩
  have hz : ∀ i, z.1 i ∈ (range x.1 ∪ range y.1)ᶜ := fun i => (f (i : ℕ)).2
  exact (walk_all x z fun i j h => hz i (Or.inl ⟨j, h.symm⟩)).trans
    (walk_all y z fun i j h => hz i (Or.inr ⟨j, h.symm⟩)).symm

lemma plane_pathConnected (n : ℕ) : PathConnectedSpace (F n Plane) := by
  have hinf : (univ : Set Plane).Infinite := infinite_univ
  let f := hinf.natEmbedding
  exact ⟨⟨⟨fun i => f (i : ℕ), fun i j h => Fin.ext (f.injective (Subtype.ext h))⟩⟩, plane_joined⟩

end Plane

/-- top.connected.places.proof. The components of the spaces of arrangements of `n ≥ 1` different
points on the line, on the circle and in the plane: their number, which arrangements share one, and
that they are open and path connected. -/
theorem places (n : ℕ) (hn : 1 ≤ n) :
    -- (a) one component for each order `σ`
    (Nat.card (ConnectedComponents (F n ℝ)) = n.factorial ∧
      (∀ σ : Equiv.Perm (Fin n), ∃ x : F n ℝ,
        connectedComponent x = {y | StrictMono (y.1 ∘ σ)}) ∧
      ∀ x y : F n ℝ, connectedComponent x = connectedComponent y ↔
        ∀ i j, x.1 i < x.1 j ↔ y.1 i < y.1 j) ∧
    -- (b) one component for each order in which one meets the points from the first point on
    (Nat.card (ConnectedComponents (F n Circle)) = (n - 1).factorial ∧
      (∀ σ : Equiv.Perm (Fin n), σ ⟨0, hn⟩ = ⟨0, hn⟩ →
        ∃ x : F n Circle, StrictMono fun k => angle (x.1 ⟨0, hn⟩) (x.1 (σ k))) ∧
      ∀ x y : F n Circle, connectedComponent x = connectedComponent y ↔
        ∀ i j, angle (x.1 ⟨0, hn⟩) (x.1 i) < angle (x.1 ⟨0, hn⟩) (x.1 j) ↔
          angle (y.1 ⟨0, hn⟩) (y.1 i) < angle (y.1 ⟨0, hn⟩) (y.1 j)) ∧
    -- (c) one component
    Nat.card (ConnectedComponents (F n Plane)) = 1 ∧
    -- the components are open, and paths join their points
    (∀ x : F n ℝ, IsOpen (connectedComponent x) ∧
      ∀ y ∈ connectedComponent x, JoinedIn (connectedComponent x) x y) ∧
    (∀ x : F n Circle, IsOpen (connectedComponent x) ∧
      ∀ y ∈ connectedComponent x, JoinedIn (connectedComponent x) x y) ∧
    (∀ x : F n Plane, IsOpen (connectedComponent x) ∧
      ∀ y ∈ connectedComponent x, JoinedIn (connectedComponent x) x y) := by
  obtain ⟨a1, a2, a3⟩ := Components.pieces (V (n := n) (Y := ℝ)) V_open
    (V_path segReal (tuple_real n)) V_disj V_cover
  have := plane_pathConnected n
  obtain ⟨-, c2, c3⟩ := Components.pieces (fun _ : Unit => (univ : Set (F n Plane)))
    (fun _ => isOpen_univ) (fun _ => isPathConnected_univ) (fun _ _ _ _ _ => rfl)
    (fun _ => ⟨(), mem_univ _⟩)
  refine ⟨⟨?_, fun σ => ?_, fun x y => ?_⟩, ⟨?_, circle_occurs hn, ?_⟩, ?_, a3, ?_, c3⟩
  · rw [a2, Nat.card_perm, Nat.card_fin]
  · obtain ⟨x, hx⟩ := (V_path segReal (tuple_real n) σ).nonempty
    exact ⟨x, a1 σ x hx⟩
  · rw [same_piece a1 V_cover]
    exact same_order x.2
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [(W_pieces m).2.1, Nat.card_perm, Nat.card_fin, Nat.add_sub_cancel]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact circle_same
  · rw [c2, Nat.card_unique]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (W_pieces m).2.2

end Arche.Lessons.Next.N4Pieces.Places
