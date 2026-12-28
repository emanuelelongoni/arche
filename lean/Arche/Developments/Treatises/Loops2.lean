import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic
import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.ComplSingleton
import Arche.Developments.Treatises.Loops

/-!
Certificates for the treatise "Loops and coverings", second part: the cords themselves. The wall is the
plane without its nails, a cord is a path on it that begins and ends at one point, and "pulling about"
is homotopy of paths with the ends held fast.

The computation of the fundamental group of the plane without two points is taken from TauCeti, where
it is proved with the theorem of Seifert and van Kampen.
-/

namespace Arche.Developments.Treatises.Loops2
open Complex Topology Loops
open scoped Real

/-- The wall without the nails in `N`. -/
abbrev Wall (N : Set ℂ) := {z : ℂ // z ∉ N}

/-! ### One nail -/

/-- The ramp over the wall with one nail at `p`. The points of the ramp are the points of a plane,
which "has no hole, and can be spread out flat". The point `u` lies over `p + exp u`, so that the
points over one place of the wall are a whole storey, `2πi`, apart. -/
noncomputable def ramp (p : ℂ) (u : ℂ) : Wall {p} := ⟨p + exp u, by simp [exp_ne_zero]⟩

/-- "Such a thing is called a covering." -/
theorem ramp_covering (p : ℂ) : IsCoveringMap (ramp p) := by
  let e : {z : ℂ // z ≠ 0} ≃ₜ Wall {p} := (Homeomorph.addLeft p).subtype fun z => by simp
  exact isCoveringMap_exp.homeomorph_comp e

theorem ramp_surjective (p : ℂ) : Function.Surjective (ramp p) := by
  rintro ⟨z, hz⟩
  have : z - p ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
  exact ⟨log (z - p), Subtype.ext (by simp [ramp, exp_log this])⟩

theorem ramp_eq {p u v : ℂ} : ramp p u = ramp p v ↔ ∃ n : ℤ, u = v + n * (2 * π * I) := by
  rw [← exp_eq_exp_iff_exists_int, ramp, ramp, Subtype.mk.injEq, add_right_inj]

variable {p : ℂ} {z : Wall {p}}

/-- `Γ` is a path on the ramp above the path `γ` on the wall. -/
def Above {x y : Wall {p}} (Γ : C(unitInterval, ℂ)) (γ : Path x y) : Prop := ∀ t, ramp p (Γ t) = γ t

/-- "A path below, and a point above its beginning, determine one path above." -/
theorem one_path_above {x y : Wall {p}} (γ : Path x y) (u : ℂ) (hu : ramp p u = x) :
    ∃! Γ : C(unitInterval, ℂ), Γ 0 = u ∧ Above Γ γ := by
  have cov := ramp_covering p
  have h0 : γ.toContinuousMap 0 = ramp p u := by simp [hu]
  refine ⟨cov.liftPath γ.toContinuousMap u h0, ⟨cov.liftPath_zero .., fun t =>
    congrFun (cov.liftPath_lifts γ.toContinuousMap u h0) t⟩, ?_⟩
  rintro Γ ⟨a, b⟩
  exact (cov.eq_liftPath_iff' h0).mpr ⟨funext b, a⟩

theorem storeys (γ : Path z z) : ∃ n : ℤ, ∀ Γ : C(unitInterval, ℂ), Above Γ γ →
    Γ 1 = Γ 0 + n * (2 * π * I) := by
  obtain ⟨u, hu⟩ := ramp_surjective p z
  obtain ⟨Γ, ⟨h0, h⟩, -⟩ := one_path_above γ u hu
  obtain ⟨n, hn⟩ := ramp_eq.mp ((h 1).trans (by rw [γ.target, ← γ.source, ← h 0]) :
    ramp p (Γ 1) = ramp p (Γ 0))
  refine ⟨n, fun Δ hΔ => ?_⟩
  obtain ⟨k, hk⟩ := ramp_eq.mp ((hΔ 0).trans (h 0).symm)
  -- `Γ` moved up by `k` storeys is a path above `γ` with the same beginning as `Δ`.
  let Γ' : C(unitInterval, ℂ) := ⟨fun t => Γ t + k * (2 * π * I), by fun_prop⟩
  have hΓ' : Above Γ' γ := fun t => (ramp_eq.mpr ⟨k, rfl⟩).trans (h t)
  have : Δ = Γ' := (one_path_above γ (Δ 0) ((hΔ 0).trans γ.source)).unique ⟨rfl, hΔ⟩ ⟨hk.symm, hΓ'⟩
  have a := DFunLike.congr_fun this 1
  have b := DFunLike.congr_fun this 0
  simp only [Γ', ContinuousMap.coe_mk] at a b
  rw [a, b, hn]
  ring

/-- "It begins on some storey and ends over the same point, `n` storeys higher." -/
noncomputable def turns (γ : Path z z) : ℤ := (storeys γ).choose

theorem turns_spec (γ : Path z z) (Γ : C(unitInterval, ℂ)) (h : Above Γ γ) :
    Γ 1 = Γ 0 + turns γ * (2 * π * I) := (storeys γ).choose_spec Γ h

theorem turns_eq (γ : Path z z) (Γ : C(unitInterval, ℂ)) (h : Above Γ γ) (n : ℤ)
    (hn : Γ 1 = Γ 0 + n * (2 * π * I)) : turns γ = n := by
  have := (turns_spec γ Γ h).symm.trans hn
  have := mul_right_cancel₀ two_pi_I_ne_zero (add_left_cancel this)
  exact_mod_cast this

theorem turns_homotopic (γ γ' : Path z z) : γ.Homotopic γ' ↔ turns γ = turns γ' := by
  obtain ⟨u, hu⟩ := ramp_surjective p z
  obtain ⟨Γ, ⟨h0, h⟩, -⟩ := one_path_above γ u hu
  obtain ⟨Γ', ⟨h0', h'⟩, -⟩ := one_path_above γ' u hu
  have cov := ramp_covering p
  have e : ramp p ∘ Γ = γ := funext h
  have e' : ramp p ∘ Γ' = γ' := funext h'
  constructor
  · intro H
    refine (turns_eq γ' Γ' h' _ ?_).symm
    have := cov.monodromy_eq_apply_one (e := ⟨u, hu⟩) e h0
    have k := cov.monodromy_eq_apply_one (e := ⟨u, hu⟩) e' h0'
    rw [← Path.Homotopic.Quotient.eq.mpr H, this] at k
    rw [← k, h0', ← h0]
    exact turns_spec γ Γ h
  · intro H
    have ends : Γ' 1 = Γ 1 := by rw [turns_spec γ Γ h, turns_spec γ' Γ' h', h0, h0', H]
    let a : Path u (Γ 1) := ⟨Γ, h0, rfl⟩
    let b : Path u (Γ 1) := ⟨Γ', h0', ends⟩
    have H := (SimplyConnectedSpace.paths_homotopic a b).map ⟨ramp p, cov.continuous⟩
    have z1 : ramp p (Γ 1) = z := (h 1).trans γ.target
    have H := H.pathCast hu.symm z1.symm
    have ea : (a.map cov.continuous).cast hu.symm z1.symm = γ := by ext1; exact e
    have eb : (b.map cov.continuous).cast hu.symm z1.symm = γ' := by ext1; exact e'
    exact ea ▸ eb ▸ H

theorem turns_trans (γ γ' : Path z z) : turns (γ.trans γ') = turns γ + turns γ' := by
  obtain ⟨u, hu⟩ := ramp_surjective p z
  obtain ⟨Γ, ⟨h0, h⟩, -⟩ := one_path_above γ u hu
  obtain ⟨Γ', ⟨h0', h'⟩, -⟩ := one_path_above γ' (Γ 1) ((h 1).trans γ.target)
  let a : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
  let b : Path (Γ 1) (Γ' 1) := ⟨Γ', h0', rfl⟩
  refine turns_eq _ (a.trans b).toContinuousMap (fun t => ?_) _ ?_
  · change ramp p ((a.trans b) t) = (γ.trans γ') t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact h _
    · exact h' _
  · change (a.trans b) 1 = (a.trans b) 0 + _
    rw [Path.source, Path.target, turns_spec γ' Γ' h', h0', turns_spec γ Γ h]
    push_cast
    ring

theorem turns_refl : turns (Path.refl z) = 0 := by
  have := turns_trans (Path.refl z) (Path.refl z)
  rw [Path.refl_trans_refl] at this
  omega

theorem turns_symm (γ : Path z z) : turns γ.symm = - turns γ := by
  have := turns_trans γ γ.symm
  have e : (γ.trans γ.symm).Homotopic (.refl z) := ⟨(Path.Homotopy.reflTransSymm γ).symm⟩
  rw [(turns_homotopic _ _).mp e, turns_refl] at this
  omega

theorem turns_surjective (n : ℤ) : ∃ γ : Path z z, turns γ = n := by
  obtain ⟨u, hu⟩ := ramp_surjective p z
  let Γ : C(unitInterval, ℂ) := ⟨fun t => u + ((t : ℝ) : ℂ) * (n * (2 * π * I)), by fun_prop⟩
  refine ⟨⟨⟨fun t => ramp p (Γ t), (ramp_covering p).continuous.comp Γ.continuous⟩, ?_, ?_⟩,
    turns_eq _ Γ (fun t => rfl) n (by simp [Γ])⟩
  · simp [Γ, hu]
  · rw [← hu]
    exact ramp_eq.mpr ⟨n, by simp [Γ]⟩

/-- "The number `n` survives every deformation. {winding} It is also all that survives. [...] One nail
turns loops into whole numbers, and one loop after another into their sum."

Take one nail `p` and loops at any point `z` of the wall without `p`. Every loop has, over each point
above `z`, exactly one path above it; all these paths rise by the same number `turns γ` of storeys.
Two loops can be pulled into each other, with the ends held fast and never over the nail, exactly
when their numbers are equal; every whole number occurs; and one loop after the other gives the sum. -/
theorem winding (p : ℂ) (z : Wall {p}) :
    IsCoveringMap (ramp p) ∧
      (∀ γ : Path z z, ∀ u, ramp p u = z → ∃! Γ : C(unitInterval, ℂ), Γ 0 = u ∧ Above Γ γ) ∧
      (∀ (γ : Path z z) (Γ : C(unitInterval, ℂ)), Above Γ γ → Γ 1 = Γ 0 + turns γ * (2 * π * I)) ∧
      (∀ γ γ' : Path z z, γ.Homotopic γ' ↔ turns γ = turns γ') ∧
      (∀ n : ℤ, ∃ γ : Path z z, turns γ = n) ∧
      ∀ γ γ' : Path z z, turns (γ.trans γ') = turns γ + turns γ' :=
  ⟨ramp_covering p, one_path_above, turns_spec, turns_homotopic, turns_surjective, turns_trans⟩

/-! ### Two nails: the cords -/

/-- Pull nails out of the wall: what was a point of the wall still is one. -/
def pull {N M : Set ℂ} (h : M ⊆ N) : C(Wall N, Wall M) :=
  ⟨fun z => ⟨z.val, fun m => z.property (h m)⟩, by fun_prop⟩

/-- The left nail is at `0` and the right nail at `1`. A cord begins and ends at the point `1/2`
between them. -/
noncomputable def ring : Wall {0, 1} := ⟨1 / 2, by norm_num⟩

/-- The letter `a`: once round the left nail on a circle, across the line upwards from the nail to
the right, and back below. -/
noncomputable def roundLeft : Path ring ring where
  toFun t := ⟨1 / 2 * exp (-(2 * π * I * (t : ℝ))), by
    have h : ‖1 / 2 * exp (-(2 * π * I * (t : ℝ)))‖ = 1 / 2 := by simp [norm_exp]
    rintro (e | e) <;> rw [e] at h <;> norm_num at h⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [ring])
  target' := Subtype.ext (by simp [ring, exp_neg])

/-- The letter `b`: the same round the right nail, across the line upwards from it to the right. -/
noncomputable def roundRight : Path ring ring where
  toFun t := ⟨1 - 1 / 2 * exp (-(2 * π * I * (t : ℝ))), by
    have h : ‖1 / 2 * exp (-(2 * π * I * (t : ℝ)))‖ = 1 / 2 := by simp [norm_exp]
    rintro (e | e)
    · rw [← sub_eq_zero.mp e] at h
      norm_num at h
    · rw [sub_eq_self.mp e] at h
      norm_num at h⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by norm_num [ring])
  target' := Subtype.ext (by norm_num [ring, exp_neg])

/-- The pieces of cord for the two letters. -/
noncomputable def round : Fin 2 → Path ring ring := ![roundLeft, roundRight]

/-- The cord that a word describes: one piece for each letter, in the order of the word. A barred
letter is the same piece run backwards. -/
noncomputable def cord : Word (Fin 2) → Path ring ring
  | [] => .refl ring
  | (i, true) :: w => (round i).trans (cord w)
  | (i, false) :: w => (round i).symm.trans (cord w)

open TauCeti ThricePuncturedSphere in
/-- The library's plane without `0` and `1` is our wall. -/
noncomputable def same : Wall {0, 1} ≃ₜ ThricePuncturedSphere :=
  (Homeomorph.refl ℂ).subtype fun z => by simp

open TauCeti ThricePuncturedSphere in
theorem same_ring : same ring = basePt := rfl

open TauCeti ThricePuncturedSphere FundamentalGroup in
/-- The element of the free group that belongs to a loop. -/
noncomputable def name (γ : Path ring ring) : FreeGroup (Fin 2) :=
  (fundamentalGroupMulEquivFreeGroup
    (fromPath (Path.Homotopic.Quotient.mk (γ.map same.continuous))))⁻¹

theorem name_eq (γ δ : Path ring ring) : name γ = name δ ↔ γ.Homotopic δ := by
  rw [name, name, inv_inj, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h
    have h := Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath h)
    have h := h.map ⟨same.symm, same.symm.continuous⟩
    have e (γ : Path ring ring) : (γ.map same.continuous).map same.symm.continuous = γ := by
      ext1; funext t; exact same.symm_apply_apply _
    exact e γ ▸ e δ ▸ h
  · intro h
    exact congrArg _ (Path.Homotopic.Quotient.eq.mpr (h.map ⟨same, same.continuous⟩))

theorem name_refl : name (.refl ring) = 1 := by
  rw [name, inv_eq_one, EmbeddingLike.map_eq_one_iff]
  rfl

theorem name_trans (γ δ : Path ring ring) : name (γ.trans δ) = name γ * name δ := by
  rw [name, name, name, ← mul_inv_rev, ← map_mul, Path.map_trans]
  rfl

theorem name_symm (γ : Path ring ring) : name γ.symm = (name γ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← name_trans, ← name_refl, name_eq]
  exact ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩

open TauCeti ThricePuncturedSphere in
theorem name_round (i : Fin 2) : name (round i) = FreeGroup.of i := by
  have key (i : Fin 2) (γ : Path basePt basePt)
      (h : ∀ t, ((round i).symm t : ℂ) = γ t)
      (hγ : fundamentalGroupMulEquivFreeGroup
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = FreeGroup.of i) :
      name (round i) = FreeGroup.of i := by
    rw [← inv_inj, ← name_symm, name, inv_inj, ← hγ]
    congr 3
    ext1; funext t
    exact Subtype.ext (h t)
  have turn (t : unitInterval) :
      exp (-(2 * π * I * ((unitInterval.symm t : unitInterval) : ℝ))) = exp (2 * π * I * t) := by
    rw [unitInterval.coe_symm_eq, ← exp_periodic.sub_eq (2 * π * I * t)]
    congr 1
    push_cast
    ring
  fin_cases i
  · refine key 0 γ0 (fun t => ?_) fundamentalGroupMulEquivFreeGroup_periph0
    rw [coe_γ0_eq_exp, ← turn t]
    rfl
  · refine key 1 γ1 (fun t => ?_) fundamentalGroupMulEquivFreeGroup_periph1
    rw [coe_γ1_eq_exp, ← turn t]
    rfl

theorem name_cord (w : Word (Fin 2)) : name (cord w) = FreeGroup.mk w := by
  induction w with
  | nil => exact name_refl
  | cons l w ih =>
    obtain ⟨i, _ | _⟩ := l
    · rw [cord, name_trans, ih, name_symm, name_round]; rfl
    · rw [cord, name_trans, ih, name_round]; rfl

/-- "*The cord comes free exactly when its word cancels.*"

The wall is the plane without the nails `0` and `1`. The cord of a word can be pulled together to
nothing, with its ends held fast and never over a nail, exactly when the word cancels. -/
theorem cord_free_iff (w : Word (Fin 2)) :
    (cord w).Homotopic (.refl ring) ↔ Cancels w := by
  rw [← name_eq, name_cord, name_refl, cancels_iff_mk]

/-- Two words give cords that can be pulled into each other exactly when they give the same element
of the free group on two letters. -/
theorem cord_homotopic_iff (v w : Word (Fin 2)) :
    (cord v).Homotopic (cord w) ↔ FreeGroup.mk v = FreeGroup.mk w := by
  rw [← name_eq, name_cord, name_cord]

/-- "The words that do not cancel are therefore a faithful list of all the ways to lay a cord, and
they form the *free group* on two letters."

Every closed path on the wall with two nails, however wild, can be pulled into the cord of exactly
one word in which no letter stands next to its opposite. The group of closed paths, one after the
other and up to pulling about, is the free group on two letters: `Φ` is a one to one map onto the free
group that turns "one after the other" into the product, and sends the way round the nail `i` to the
letter `i`. -/
theorem faithful_list :
    (∀ γ : Path ring ring, ∃! w : Word (Fin 2), FreeGroup.IsReduced w ∧ γ.Homotopic (cord w)) ∧
      ∃ Φ : Path.Homotopic.Quotient ring ring ≃ FreeGroup (Fin 2),
        (∀ γ δ, Φ (γ.trans δ) = Φ γ * Φ δ) ∧ (∀ i, Φ (.mk (round i)) = FreeGroup.of i) ∧
          ∀ w, Φ (.mk (cord w)) = FreeGroup.mk w := by
  constructor
  · intro γ
    refine ⟨(name γ).toWord, ⟨FreeGroup.isReduced_toWord, ?_⟩, ?_⟩
    · rw [← name_eq, name_cord, FreeGroup.mk_toWord]
    · rintro w ⟨red, h⟩
      rw [← name_eq, name_cord] at h
      rw [h, FreeGroup.toWord_mk, red.reduce_eq]
  · let Φ : Path.Homotopic.Quotient ring ring → FreeGroup (Fin 2) :=
      Quotient.lift name fun γ δ h => (name_eq γ δ).mpr h
    have hΦ : Function.Bijective Φ := by
      constructor
      · rintro ⟨γ⟩ ⟨δ⟩ h
        exact Path.Homotopic.Quotient.eq.mpr ((name_eq γ δ).mp h)
      · intro g
        exact ⟨.mk (cord g.toWord), (name_cord _).trans FreeGroup.mk_toWord⟩
    refine ⟨.ofBijective Φ hΦ, ?_, name_round, name_cord⟩
    rintro ⟨γ⟩ ⟨δ⟩
    exact name_trans γ δ

/-! ### Pulling out a nail -/

/-- How often the letter of the nail `i` stands in the word, the barred ones counted negatively. -/
def count (i : Fin 2) : Word (Fin 2) → ℤ
  | [] => 0
  | (j, b) :: w => (if j = i then (if b then 1 else -1) else 0) + count i w

theorem mk_strike {i j : Fin 2} (h : i ≠ j) (w : Word (Fin 2)) :
    FreeGroup.mk (strike i w) = FreeGroup.of j ^ count j w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨k, b⟩ := l
    by_cases hk : k = j
    · subst hk
      have : strike i ((k, b) :: w) = [(k, b)] ++ strike i w := by simp [strike, h.symm]
      rw [this, ← FreeGroup.mul_mk, ih, count, zpow_add]
      congr 1
      cases b
      · rw [ite_eq_left rfl, ite_eq_right (by simp), zpow_neg_one]; rfl
      · simp [FreeGroup.of]
    · have hk' : k = i := by omega
      have : strike i ((k, b) :: w) = strike i w := by simp [strike, hk']
      rw [this, ih, count, ite_eq_right hk, zero_add]

theorem cancels_strike {i j : Fin 2} (h : i ≠ j) (w : Word (Fin 2)) :
    Cancels (strike i w) ↔ count j w = 0 := by
  rw [cancels_iff_mk, mk_strike h]
  constructor
  · intro e
    let φ : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift fun _ => .ofAdd 1
    have h : φ (FreeGroup.of j ^ count j w) = 1 := by rw [e, map_one φ]
    rw [map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul, ofAdd_eq_one] at h
    simpa using h
  · intro e
    rw [e, zpow_zero]

/-- The place of a nail. -/
def nail : Fin 2 → ℂ := ![0, 1]

theorem nail_mem (j : Fin 2) : {nail j} ⊆ ({0, 1} : Set ℂ) := by
  fin_cases j <;> simp [nail]

/-- What the cord `γ` is after all nails but `j` have been pulled out. -/
noncomputable def left (j : Fin 2) (γ : Path ring ring) :
    Path (pull (nail_mem j) ring) (pull (nail_mem j) ring) :=
  γ.map (pull (nail_mem j)).continuous

/-- A path that closes: the logarithm of `1 - exp (-2πit) / 2`. -/
noncomputable def gentle : C(unitInterval, ℂ) :=
  ⟨fun t => log (1 - 1 / 2 * exp (-(2 * π * I * (t : ℝ)))), by
    refine Continuous.clog (by fun_prop) fun t => .inl ?_
    have h : ‖1 / 2 * exp (-(2 * π * I * (t : ℝ)))‖ = 1 / 2 := by simp [norm_exp]
    have := re_le_norm (1 / 2 * exp (-(2 * π * I * (t : ℝ))))
    rw [sub_re, one_re]
    linarith⟩

theorem exp_gentle (t : unitInterval) :
    exp (gentle t) = 1 - 1 / 2 * exp (-(2 * π * I * (t : ℝ))) := by
  refine exp_log fun e => ?_
  have h : ‖1 / 2 * exp (-(2 * π * I * (t : ℝ)))‖ = 1 / 2 := by simp [norm_exp]
  rw [← sub_eq_zero.mp e] at h
  norm_num at h

theorem gentle_ends : gentle 1 = gentle 0 := by simp [gentle, exp_neg]

theorem turns_round (i j : Fin 2) : turns (left j (round i)) = if i = j then -1 else 0 := by
  let steep (c : ℂ) : C(unitInterval, ℂ) := ⟨fun t => c - 2 * π * I * (t : ℝ), by fun_prop⟩
  have half : exp (log (1 / 2 : ℂ)) = 1 / 2 := exp_log (by norm_num)
  fin_cases i <;> fin_cases j
  · refine turns_eq _ (steep (log (1 / 2))) (fun t => Subtype.ext ?_) _ (by simp [steep]; ring)
    change (0 : ℂ) + exp (log (1 / 2) - _) = 1 / 2 * exp (-_)
    rw [sub_eq_add_neg, exp_add, half, zero_add]
  · refine turns_eq _ (gentle + .const _ (π * I)) (fun t => Subtype.ext ?_) _
      (by simp [gentle_ends])
    change (1 : ℂ) + exp (gentle t + π * I) = 1 / 2 * exp (-_)
    rw [exp_add, exp_gentle, exp_pi_mul_I]
    ring
  · refine turns_eq _ gentle (fun t => Subtype.ext ?_) _ (by simp [gentle_ends])
    change (0 : ℂ) + exp (gentle t) = 1 - 1 / 2 * exp (-_)
    rw [exp_gentle, zero_add]
  · refine turns_eq _ (steep (log (1 / 2) + π * I)) (fun t => Subtype.ext ?_) _
      (by simp [steep]; ring)
    change (1 : ℂ) + exp (log (1 / 2) + π * I - _) = 1 - 1 / 2 * exp (-_)
    rw [sub_eq_add_neg, exp_add, exp_add, half, exp_pi_mul_I]
    ring

theorem turns_cord (j : Fin 2) (w : Word (Fin 2)) : turns (left j (cord w)) = - count j w := by
  have tr (γ δ : Path ring ring) : left j (γ.trans δ) = (left j γ).trans (left j δ) :=
    Path.map_trans ..
  have sy (γ : Path ring ring) : left j γ.symm = (left j γ).symm := rfl
  induction w with
  | nil => exact turns_refl
  | cons l w ih =>
    obtain ⟨i, _ | _⟩ := l
    · rw [cord, tr, turns_trans, ih, sy, turns_symm, turns_round, count]
      split_ifs <;> simp_all; ring
    · rw [cord, tr, turns_trans, ih, turns_round, count]
      split_ifs <;> simp_all; ring

/-- "What does it mean to pull out a nail? Its line no longer counts. Strike its letter from the word.
The picture falls if what is left cancels to nothing."

When the nail `i` is pulled out and only the other nail `j` is left, the cord of the word `w` comes
free exactly when `w` without the letter of `i` cancels. It then depends on one number: how often the
letter of `j` stands in `w`, the barred ones counted negatively. -/
theorem pull_nail {i j : Fin 2} (h : i ≠ j) (w : Word (Fin 2)) :
    ((left j (cord w)).Homotopic (.refl _) ↔ Cancels (strike i w)) ∧
      (Cancels (strike i w) ↔ count j w = 0) := by
  refine ⟨?_, cancels_strike h w⟩
  rw [turns_homotopic, turns_cord, turns_refl, cancels_strike h, neg_eq_zero]

/-- "Is there a way to lay the cord so that the picture hangs, but falls whichever nail you pull out?"
"*So the picture hangs.*"

The cord of `a b ā b̄` cannot be pulled free on the wall with both nails, and it can as soon as either
nail is gone. The usual way `a b` hangs from both nails and from each of them alone. The cord of a
word with fewer than four letters does not solve the puzzle. -/
theorem picture :
    ¬ (cord puzzle).Homotopic (.refl ring) ∧
      (∀ j, (left j (cord puzzle)).Homotopic (.refl _)) ∧
      (¬ (cord [(0, true), (1, true)]).Homotopic (.refl ring) ∧
        ∀ j, ¬ (left j (cord [(0, true), (1, true)])).Homotopic (.refl _)) ∧
      ∀ w, ¬ (cord w).Homotopic (.refl ring) → (∀ j, (left j (cord w)).Homotopic (.refl _)) →
        4 ≤ w.length := by
  have other (j : Fin 2) : j + 1 ≠ j := by revert j; decide
  refine ⟨?_, fun j => ?_, ⟨?_, fun j => ?_⟩, fun w h k => ?_⟩
  · rw [cord_free_iff]; decide
  · rw [(pull_nail (other j) _).1]; revert j; decide
  · rw [cord_free_iff]; decide
  · rw [(pull_nail (other j) _).1]; revert j; decide
  · refine strike_shortest.{0}.2.2.2.1 w ⟨(cord_free_iff w).not.mp h, fun i => ?_⟩
    exact (pull_nail (other i).symm w).1.mp (k _)

/-! ### Leaving the wall -/

open TauCeti in
/-- "Hang the nails in the air instead, as two points of space. Now any cord slips past them, and no
loop remembers anything." This holds for every cord, however wild: space without two points is in one
piece, and in it every two paths with the same ends can be pulled into each other. -/
theorem space (p q : EuclideanSpace ℝ (Fin 3)) :
    SimplyConnectedSpace {x : EuclideanSpace ℝ (Fin 3) // x ∉ ({p, q} : Set _)} ∧
      ∀ (x y : {x : EuclideanSpace ℝ (Fin 3) // x ∉ ({p, q} : Set _)}) (γ δ : Path x y),
        γ.Homotopic δ := by
  let E := EuclideanSpace ℝ (Fin 3)
  have dim : 2 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have one : SimplyConnectedSpace ({q}ᶜ : Set E) :=
    (simplyConnectedSpace_compl_singleton_iff dim q).mpr inferInstance
  have two : SimplyConnectedSpace {x : E // x ∉ ({p, q} : Set _)} := by
    by_cases h : p = q
    · subst h
      let e : {x : E // x ∉ ({p, p} : Set _)} ≃ₜ ({p}ᶜ : Set E) :=
        (Homeomorph.refl E).subtype fun x => by simp
      exact e.toHomotopyEquiv.simplyConnectedSpace
    · let U : TopologicalSpace.Opens E := ⟨{q}ᶜ, isOpen_compl_singleton⟩
      have : SimplyConnectedSpace U := one
      let p' : U := ⟨p, h⟩
      have := (simplyConnectedSpace_compl_singleton_iff (X := U) dim p').mpr this
      let e : {x : E // x ∉ ({p, q} : Set _)} ≃ₜ ({p'}ᶜ : Set U) :=
        { toFun := fun x => ⟨⟨x.1, fun e => x.2 (.inr e)⟩, fun e => x.2 (.inl congr(($e).1))⟩
          invFun := fun x => ⟨x.1.1, by
            rintro (e | e)
            · exact x.2 (Subtype.ext e)
            · exact x.1.2 e⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact e.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨two, fun x y γ δ => SimplyConnectedSpace.paths_homotopic γ δ⟩

end Arche.Developments.Treatises.Loops2
