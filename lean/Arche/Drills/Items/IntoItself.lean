import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.grp.cosets.one-way-monoid.into-itself.yaml`.

The maps of the real line are members of `Equiv.Perm ℝ`, and `f * g` means: first `g`, then `f`. The
groups of maps in the drills are subgroups `L` of `Equiv.Perm ℝ`, and the shifts by integers, as a
subgroup of `L`, are `shifts.subgroupOf L`. An element `x` passes for `H` if `conj x H ⊆ H`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.IntoItself

/-- The set `xHx⁻¹` of all `xhx⁻¹` with `h` in `H`. -/
def conj {G : Type*} [Group G] (x : G) (H : Subgroup G) : Set G := (fun h => x * h * x⁻¹) '' H

/-- The left coset `xH`. -/
def left {G : Type*} [Group G] (x : G) (H : Subgroup G) : Set G := (fun h => x * h) '' H

/-- The right coset `Hx`. -/
def right {G : Type*} [Group G] (H : Subgroup G) (x : G) : Set G := (fun h => h * x) '' H

/-- The set `HxH` of all `hxh'` with `h` and `h'` in `H`. -/
def double {G : Type*} [Group G] (H : Subgroup G) (x : G) : Set G :=
  {y | ∃ h ∈ H, ∃ h' ∈ H, h * x * h' = y}

/-! ### What holds in every group -/

section General

variable {G : Type*} [Group G] {H : Subgroup G}

theorem passes_iff {x : G} : conj x H ⊆ H ↔ ∀ h ∈ H, x * h * x⁻¹ ∈ H := Set.image_subset_iff

theorem passes_one : conj (1 : G) H ⊆ H := passes_iff.2 fun h hh => by simpa using hh

theorem passes_mul {x y : G} (hx : conj x H ⊆ H) (hy : conj y H ⊆ H) : conj (x * y) H ⊆ H :=
  passes_iff.2 fun h hh => by
    have := passes_iff.1 hx _ (passes_iff.1 hy h hh)
    simpa [mul_assoc] using this

theorem passes_pow {x : G} (hx : conj x H ⊆ H) (n : ℕ) : conj (x ^ n) H ⊆ H := by
  induction n with
  | zero => simpa using passes_one
  | succ n ih => exact pow_succ x n ▸ passes_mul ih hx

theorem passes_mem {h : G} (hh : h ∈ H) : conj h H ⊆ H :=
  passes_iff.2 fun _ hk => H.mul_mem (H.mul_mem hh hk) (H.inv_mem hh)

/-- `xHx⁻¹ = H` exactly when `x` and `x⁻¹` both pass. -/
theorem conj_eq_iff {x : G} : conj x H = H ↔ conj x H ⊆ H ∧ conj x⁻¹ H ⊆ H := by
  constructor
  · intro e
    refine ⟨e.subset, passes_iff.2 fun h hh => ?_⟩
    obtain ⟨k, hk, rfl⟩ := e.symm.subset hh
    simpa [mul_assoc] using hk
  · rintro ⟨h1, h2⟩
    refine h1.antisymm fun h hh => ⟨x⁻¹ * h * x, ?_, by simp [mul_assoc]⟩
    simpa using passes_iff.1 h2 h hh

/-- If two generators pass together with their inverses, the subgroup is normal. -/
theorem normal_of_two {t u : G} (hG : Subgroup.closure {t, u} = ⊤) (ht : conj t H = H)
    (hu : conj u H = H) : H.Normal := by
  have all : ∀ g : G, conj g H ⊆ H ∧ conj g⁻¹ H ⊆ H := fun g => by
    have hg : g ∈ Subgroup.closure {t, u} := hG ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      exacts [conj_eq_iff.1 ht, conj_eq_iff.1 hu]
    | one => exact ⟨passes_one, by simpa using passes_one⟩
    | mul x y _ _ hx hy =>
      exact ⟨passes_mul hx.1 hy.1, by rw [mul_inv_rev]; exact passes_mul hy.2 hx.2⟩
    | inv x _ hx => exact ⟨hx.2, by simpa using hx.1⟩
  exact ⟨fun h hh g => passes_iff.1 (all g).1 h hh⟩

/-- Each of `Hx ⊆ xH` and `x⁻¹H ⊆ Hx⁻¹` says that `x⁻¹` passes. -/
theorem back (H : Subgroup G) (x : G) :
    (right H x ⊆ left x H ↔ conj x⁻¹ H ⊆ H) ∧
    (left x⁻¹ H ⊆ right H x⁻¹ ↔ conj x⁻¹ H ⊆ H) := by
  rw [passes_iff]
  refine ⟨⟨fun h k hk => ?_, ?_⟩, ⟨fun h k hk => ?_, ?_⟩⟩
  · obtain ⟨l, hl, e⟩ := h ⟨k, hk, rfl⟩
    have e : x * l = k * x := e
    rwa [inv_inv, mul_assoc, ← e, inv_mul_cancel_left]
  · rintro h _ ⟨k, hk, rfl⟩
    exact ⟨x⁻¹ * k * x, by simpa using h k hk, by simp [mul_assoc]⟩
  · obtain ⟨l, hl, e⟩ := h ⟨k, hk, rfl⟩
    have e : l * x⁻¹ = x⁻¹ * k := e
    rwa [← e, mul_inv_cancel_right]
  · rintro h _ ⟨k, hk, rfl⟩
    exact ⟨x⁻¹ * k * x, by simpa using h k hk, by simp [mul_assoc]⟩

theorem inv_eq (x : G) : x⁻¹ = (x ^ 10)⁻¹ * x ^ 9 := by group

theorem conj_eq_of_pow_mem {x : G} (h : conj x H ⊆ H) (hx : x ^ 10 ∈ H) : conj x H = H :=
  conj_eq_iff.2 ⟨h, by
    rw [inv_eq x]; exact passes_mul (passes_mem (H.inv_mem hx)) (passes_pow h 9)⟩

end General

/-! ### The maps of the line -/

/-- The map `t ↦ at + b` of the real line, for `a ≠ 0`. -/
noncomputable def line (a : ℝ) (ha : a ≠ 0) (b : ℝ) : Equiv.Perm ℝ where
  toFun t := a * t + b
  invFun t := a⁻¹ * (t - b)
  left_inv t := by field_simp; ring
  right_inv t := by field_simp; ring

theorem line_apply (a : ℝ) (ha : a ≠ 0) (b t : ℝ) : line a ha b t = a * t + b := rfl

/-- The subgroup of the shifts `t ↦ t + m` by integers `m`. -/
def shifts : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | ∃ m : ℤ, ∀ t, f t = t + m}
  one_mem' := ⟨0, fun t => by simp⟩
  mul_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨n + m, fun t => by rw [Equiv.Perm.mul_apply, hm, hn]; push_cast; ring⟩
  inv_mem' := by
    rintro f ⟨m, hm⟩
    exact ⟨-m, fun t => by rw [Equiv.Perm.inv_eq_iff_eq, hm]; push_cast; ring⟩

theorem inv_line {x : Equiv.Perm ℝ} {a b : ℝ} (ha : a ≠ 0) (hx : ∀ t, x t = a * t + b) (t : ℝ) :
    x⁻¹ t = a⁻¹ * t + -(a⁻¹ * b) := by
  rw [Equiv.Perm.inv_eq_iff_eq, hx]
  field_simp
  ring

/-- The group of the maps `t ↦ at + b` with rational numbers `a ≠ 0` and `b`. -/
def rational : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | ∃ a b : ℚ, a ≠ 0 ∧ ∀ t, f t = a * t + b}
  one_mem' := ⟨1, 0, one_ne_zero, fun t => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun t => by
      rw [Equiv.Perm.mul_apply, hf, hg]; push_cast; ring⟩
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    exact ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun t => by
      rw [inv_line (Rat.cast_ne_zero.2 ha) hf]; push_cast; ring⟩

/-- The group of the maps `t ↦ 2ᵏt + b` with an integer `k` and a rational number `b`. -/
def powersOfTwo : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | ∃ (k : ℤ) (b : ℚ), ∀ t, f t = 2 ^ k * t + b}
  one_mem' := ⟨0, 0, fun t => by simp⟩
  mul_mem' := by
    rintro f g ⟨k, b, hf⟩ ⟨l, d, hg⟩
    exact ⟨k + l, 2 ^ k * d + b, fun t => by
      rw [Equiv.Perm.mul_apply, hf, hg, zpow_add₀ two_ne_zero]; push_cast; ring⟩
  inv_mem' := by
    rintro f ⟨k, b, hf⟩
    exact ⟨-k, -((2 ^ k)⁻¹ * b), fun t => by
      rw [inv_line (zpow_ne_zero k two_ne_zero) hf, zpow_neg]; push_cast; ring⟩

/-- The group of the maps `t ↦ at + b` with real numbers `a ≠ 0` and `b`. -/
def affine : Subgroup (Equiv.Perm ℝ) where
  carrier := {f | ∃ a b : ℝ, a ≠ 0 ∧ ∀ t, f t = a * t + b}
  one_mem' := ⟨1, 0, one_ne_zero, fun t => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun t => by
      rw [Equiv.Perm.mul_apply, hf, hg]; ring⟩
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    exact ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, inv_line ha hf⟩

/-- The group generated by the doubling `q ↦ 2q` and the shift `q ↦ q + 1`. -/
noncomputable def twoMaps : Subgroup (Equiv.Perm ℝ) :=
  Subgroup.closure {line 2 two_ne_zero 0, line 1 one_ne_zero 1}

/-- The shifts by integers are the powers of the shift by `1`. -/
theorem mem_shifts_iff {u : Equiv.Perm ℝ} (hu : ∀ t, u t = t + 1) (f : Equiv.Perm ℝ) :
    f ∈ shifts ↔ ∃ m : ℤ, u ^ m = f := by
  have nat : ∀ (n : ℕ) (t : ℝ), (u ^ n) t = t + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro t; rw [pow_succ, Equiv.Perm.mul_apply, hu, ih]; push_cast; ring
  have pow : ∀ (m : ℤ) (t : ℝ), (u ^ m) t = t + m := fun m t => by
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · simpa using nat n t
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, nat]; push_cast; ring
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, Equiv.ext fun t => (pow m t).trans (hm t).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, pow m⟩

theorem shifts_le_rational : shifts ≤ rational := by
  rintro f ⟨m, hm⟩
  exact ⟨1, m, one_ne_zero, fun t => by simp [hm]⟩

theorem shifts_le_powersOfTwo : shifts ≤ powersOfTwo := by
  rintro f ⟨m, hm⟩
  exact ⟨0, m, fun t => by simp [hm]⟩

theorem shifts_le_affine : shifts ≤ affine := by
  rintro f ⟨m, hm⟩
  exact ⟨1, m, one_ne_zero, fun t => by simp [hm]⟩

theorem shifts_le_twoMaps : shifts ≤ twoMaps := by
  intro f hf
  obtain ⟨m, rfl⟩ :=
    (mem_shifts_iff (u := line 1 one_ne_zero 1) (fun t => by simp [line_apply]) f).1 hf
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) m

/-- Conjugation by `t ↦ at + b` makes the shift by `m` into the shift by `am`. -/
theorem conj_shift {x h : Equiv.Perm ℝ} {a b m : ℝ} (hx : ∀ t, x t = a * t + b)
    (hh : ∀ t, h t = t + m) (t : ℝ) : (x * h * x⁻¹) t = t + a * m := by
  have e : t = a * x⁻¹ t + b := (x.apply_symm_apply t).symm.trans (hx (x⁻¹ t))
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hh]
  linarith

section InAGroupOfMaps

variable {L : Subgroup (Equiv.Perm ℝ)}

/-- If `x` is `t ↦ at + b`, then `xHx⁻¹` consists of the shifts by integer multiples of `a`. -/
theorem mem_conj (hL : shifts ≤ L) {x : L} {a b : ℝ} (hx : ∀ t, x.1 t = a * t + b) (f : L) :
    f ∈ conj x (shifts.subgroupOf L) ↔ ∃ m : ℤ, ∀ t, f.1 t = t + a * m := by
  constructor
  · rintro ⟨h, ⟨m, hm⟩, rfl⟩
    exact ⟨m, conj_shift hx hm⟩
  · rintro ⟨m, hm⟩
    have hs : ∀ t, line 1 one_ne_zero m t = t + m := fun t => by simp [line_apply]
    exact ⟨⟨line 1 one_ne_zero m, hL ⟨m, hs⟩⟩, ⟨m, hs⟩,
      Subtype.ext (Equiv.ext fun t => (conj_shift hx hs t).trans (hm t).symm)⟩

theorem passes_line (hL : shifts ≤ L) {x : L} {a b : ℝ} (hx : ∀ t, x.1 t = a * t + b) :
    conj x (shifts.subgroupOf L) ⊆ shifts.subgroupOf L ↔ ∃ n : ℤ, a = n := by
  constructor
  · intro h
    have hs : ∀ t, line 1 one_ne_zero 1 t = t + 1 := fun t => by simp [line_apply]
    obtain ⟨n, hn⟩ := passes_iff.1 h ⟨line 1 one_ne_zero 1, hL ⟨1, by simpa using hs⟩⟩
      ⟨1, by simpa using hs⟩
    have := (conj_shift hx hs 0).symm.trans (hn 0)
    exact ⟨n, by simpa using this⟩
  · rintro ⟨n, rfl⟩ f hf
    obtain ⟨m, hm⟩ := (mem_conj hL hx f).1 hf
    exact ⟨n * m, fun t => by rw [Int.cast_mul]; exact hm t⟩

theorem conj_eq_line (hL : shifts ≤ L) {x : L} {a b : ℝ} (ha : a ≠ 0)
    (hx : ∀ t, x.1 t = a * t + b) :
    conj x (shifts.subgroupOf L) = shifts.subgroupOf L ↔ a = 1 ∨ a = -1 := by
  have hi : ∀ t, (x⁻¹).1 t = a⁻¹ * t + -(a⁻¹ * b) := inv_line ha hx
  rw [conj_eq_iff, passes_line hL hx, passes_line hL hi]
  constructor
  · rintro ⟨⟨n, hn⟩, m, hm⟩
    have e : n * m = 1 := by
      have : (n : ℝ) * m = 1 := by rw [← hn, ← hm, mul_inv_cancel₀ ha]
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e with rfl | rfl
    · left; simpa using hn
    · right; simpa using hn
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by simp⟩, 1, by simp⟩
    · exact ⟨⟨-1, by simp⟩, -1, by norm_num⟩

/-- Doubling passes for the shifts by integers. -/
theorem two_passes (hL : shifts ≤ L) {x : L} (hx : ∀ t, x.1 t = 2 * t) :
    conj x (shifts.subgroupOf L) ⊆ shifts.subgroupOf L :=
  (passes_line hL (b := 0) (by simpa using hx)).2 ⟨2, by simp⟩

/-- The inverse of doubling does not pass. -/
theorem half_fails (hL : shifts ≤ L) {x : L} (hx : ∀ t, x.1 t = 2 * t) :
    ¬ conj x⁻¹ (shifts.subgroupOf L) ⊆ shifts.subgroupOf L := fun h => by
  have e := (conj_eq_line hL two_ne_zero (b := 0) (by simpa using hx)).1
    (conj_eq_iff.2 ⟨two_passes hL hx, h⟩)
  norm_num at e

end InAGroupOfMaps

/-- No integer is `p / q` if `q` does not divide `p`. -/
theorem not_int {a : ℝ} (p q : ℤ) (hq : (q : ℝ) ≠ 0) (ha : a = p / q) (h : ¬ q ∣ p) :
    ¬ ∃ n : ℤ, a = n := by
  rintro ⟨n, hn⟩
  refine h ⟨n, ?_⟩
  have : (p : ℝ) = q * n := by rw [← hn, ha]; field_simp
  exact_mod_cast this

/-! ### Who passes? -/

/-- Drill `dev.grp.cosets.one-way-monoid.into-itself/scale-and-shift`. For the shifts `H` by
integers, in the group of all bijections of the real line: the maps `3t`, `-t` and `t + 1/2` carry
`H` into `H`, and `t/3` and `3t/2` do not, because the shift by `1` becomes the shift by `1/3` and
by `3/2`. If `x` is `t ↦ at + b`, then `xhx⁻¹` is the shift by `am` for `h` the shift by `m`, and
all these lie in `H` exactly when `a` is an integer. For all `a ≠ 0` and `b` there is such an
`x`. -/
theorem scale_and_shift :
    ((∀ x : Equiv.Perm ℝ, (∀ t, x t = 3 * t) → ∀ h ∈ shifts, x * h * x⁻¹ ∈ shifts) ∧
      (∀ x : Equiv.Perm ℝ, (∀ t, x t = t / 3) → ¬ ∀ h ∈ shifts, x * h * x⁻¹ ∈ shifts) ∧
      (∀ x : Equiv.Perm ℝ, (∀ t, x t = -t) → ∀ h ∈ shifts, x * h * x⁻¹ ∈ shifts) ∧
      (∀ x : Equiv.Perm ℝ, (∀ t, x t = 3 * t / 2) → ¬ ∀ h ∈ shifts, x * h * x⁻¹ ∈ shifts) ∧
      (∀ x : Equiv.Perm ℝ, (∀ t, x t = t + 1 / 2) → ∀ h ∈ shifts, x * h * x⁻¹ ∈ shifts)) ∧
    (∀ (x : Equiv.Perm ℝ) (a b : ℝ), (∀ t, x t = a * t + b) →
      (∀ (h : Equiv.Perm ℝ) (m : ℝ), (∀ t, h t = t + m) → ∀ t, (x * h * x⁻¹) t = t + a * m) ∧
      ((∀ h ∈ shifts, x * h * x⁻¹ ∈ shifts) ↔ ∃ n : ℤ, a = n)) ∧
    (∀ h : Equiv.Perm ℝ, (∀ t, h t = t + 1) → h ∈ shifts ∧
      (∀ x : Equiv.Perm ℝ, (∀ t, x t = t / 3) → ∀ t, (x * h * x⁻¹) t = t + 1 / 3) ∧
      ∀ x : Equiv.Perm ℝ, (∀ t, x t = 3 * t / 2) → ∀ t, (x * h * x⁻¹) t = t + 3 / 2) ∧
    ∀ a b : ℝ, a ≠ 0 → ∃ x : Equiv.Perm ℝ, ∀ t, x t = a * t + b := by
  have key : ∀ (x : Equiv.Perm ℝ) (a b : ℝ), (∀ t, x t = a * t + b) →
      ((∀ h ∈ shifts, x * h * x⁻¹ ∈ shifts) ↔ ∃ n : ℤ, a = n) := by
    intro x a b hx
    constructor
    · intro H
      have hs : ∀ t, line 1 one_ne_zero 1 t = t + 1 := fun t => by simp [line_apply]
      obtain ⟨n, hn⟩ := H (line 1 one_ne_zero 1) ⟨1, by simpa using hs⟩
      have := (conj_shift hx hs 0).symm.trans (hn 0)
      exact ⟨n, by simpa using this⟩
    · rintro ⟨n, rfl⟩ h ⟨m, hm⟩
      exact ⟨n * m, fun t => by rw [Int.cast_mul]; exact conj_shift hx hm t⟩
  refine ⟨⟨fun x hx => (key x 3 0 (by simpa using hx)).2 ⟨3, by simp⟩,
    fun x hx => fun h => not_int 1 3 (by norm_num) (by norm_num) (by norm_num)
      ((key x (1 / 3) 0 (fun t => by rw [hx]; ring)).1 h),
    fun x hx => (key x (-1) 0 (fun t => by rw [hx]; ring)).2 ⟨-1, by simp⟩,
    fun x hx => fun h => not_int 3 2 (by norm_num) (by norm_num) (by norm_num)
      ((key x (3 / 2) 0 (fun t => by rw [hx]; ring)).1 h),
    fun x hx => (key x 1 (1 / 2) (fun t => by rw [hx]; ring)).2 ⟨1, by simp⟩⟩,
    fun x a b hx => ⟨fun h m hh => conj_shift hx hh, key x a b hx⟩,
    fun h hh => ⟨⟨1, by simpa using hh⟩, fun x hx t => ?_, fun x hx t => ?_⟩,
    fun a b ha => ⟨line a ha b, line_apply a ha b⟩⟩
  · rw [conj_shift (a := 1 / 3) (b := 0) (fun t => by rw [hx]; ring) hh]; ring
  · rw [conj_shift (a := 3 / 2) (b := 0) (fun t => by rw [hx]; ring) hh]; ring

/-- Drill `dev.grp.cosets.one-way-monoid.into-itself/which-products-pass`. In every group, if `x`
and `y` pass for `H` and `h` lies in `H`, then `xy`, `hx` and `x²y³` pass; every element of `H`
passes. In the group of the maps `2ᵏt + b`, with `H` the shifts by integers, `x(t) = 2t` and
`y(t) = t` pass, and `x⁻¹` and `x⁻¹y`, which is `x⁻¹`, do not: `x⁻¹` carries the shift by `1` to the
shift by `1/2`, which is not in `H`. -/
theorem which_products_pass :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (x y h : G), conj x H ⊆ H → conj y H ⊆ H → h ∈ H →
      conj (x * y) H ⊆ H ∧ conj (h * x) H ⊆ H ∧ conj (x ^ 2 * y ^ 3) H ⊆ H ∧ conj h H ⊆ H) ∧
    (∀ x y : powersOfTwo, (∀ t, x.1 t = 2 * t) → (∀ t, y.1 t = t) →
      conj x (shifts.subgroupOf powersOfTwo) ⊆ shifts.subgroupOf powersOfTwo ∧
      conj y (shifts.subgroupOf powersOfTwo) ⊆ shifts.subgroupOf powersOfTwo ∧
      ¬ conj x⁻¹ (shifts.subgroupOf powersOfTwo) ⊆ shifts.subgroupOf powersOfTwo ∧
      ¬ conj (x⁻¹ * y) (shifts.subgroupOf powersOfTwo) ⊆ shifts.subgroupOf powersOfTwo ∧
      x⁻¹ * y = x⁻¹ ∧
      ∀ h : powersOfTwo, (∀ t, h.1 t = t + 1) → h ∈ shifts.subgroupOf powersOfTwo ∧
        (∀ t, (x⁻¹ * h * x⁻¹⁻¹).1 t = t + 1 / 2) ∧
        x⁻¹ * h * x⁻¹⁻¹ ∉ shifts.subgroupOf powersOfTwo) ∧
    (∃ x : powersOfTwo, ∀ t, x.1 t = 2 * t) ∧ (∃ y : powersOfTwo, ∀ t, y.1 t = t) ∧
    ∃ h : powersOfTwo, ∀ t, h.1 t = t + 1 := by
  refine ⟨fun G _ H x y h hx hy hh => ⟨passes_mul hx hy, passes_mul (passes_mem hh) hx,
    passes_mul (passes_pow hx 2) (passes_pow hy 3), passes_mem hh⟩, fun x y hx hy => ?_,
    ⟨⟨line 2 two_ne_zero 0, 1, 0, fun t => by simp [line_apply]⟩, fun t => by simp [line_apply]⟩,
    ⟨1, fun t => rfl⟩,
    ⟨⟨line 1 one_ne_zero 1, 0, 1, fun t => by simp [line_apply]⟩, fun t => by simp [line_apply]⟩⟩
  obtain rfl : y = 1 := Subtype.ext (Equiv.ext hy)
  have no := half_fails shifts_le_powersOfTwo hx
  refine ⟨two_passes shifts_le_powersOfTwo hx, passes_one, no, by rwa [mul_one], mul_one _,
    fun h hh => ?_⟩
  have half : ∀ t, (x⁻¹ * h * x⁻¹⁻¹).1 t = t + 1 / 2 := fun t => by
    have := conj_shift (inv_line (x := x.1) two_ne_zero (b := 0) (by simpa using hx)) hh t
    rw [show t + 1 / 2 = t + 2⁻¹ * 1 by ring]
    exact this
  refine ⟨⟨1, by simpa using hh⟩, half, ?_⟩
  rintro ⟨n, hn⟩
  refine not_int (a := 1 / 2) 1 2 (by norm_num) (by norm_num) (by norm_num) ⟨n, ?_⟩
  have := (half 0).symm.trans (hn 0)
  simpa using this

/-! ### There and back -/

/-- Drill `dev.grp.cosets.one-way-monoid.into-itself/normaliser-of-the-shifts`. In the group of the
maps `at + b` with rational `a ≠ 0` and `b`, with `H` the shifts by integers, `xHx⁻¹ = H` holds for
`-t`, `t + 1/2` and `-t + 5/3`, and not for `3t` and `t/2`. For `x(t) = at + b` the set `xHx⁻¹`
consists of the shifts by integer multiples of `a`, and it is `H` exactly when `a = 1` or `a = -1`.
For `3t` it lies properly in `H`, and for `t/2` it contains `H` properly. All five maps lie in the
group. -/
theorem normaliser_of_the_shifts :
    ((∀ x : rational, (∀ t, x.1 t = 3 * t) →
        conj x (shifts.subgroupOf rational) ≠ shifts.subgroupOf rational ∧
        conj x (shifts.subgroupOf rational) ⊂ shifts.subgroupOf rational) ∧
      (∀ x : rational, (∀ t, x.1 t = -t) →
        conj x (shifts.subgroupOf rational) = shifts.subgroupOf rational) ∧
      (∀ x : rational, (∀ t, x.1 t = t + 1 / 2) →
        conj x (shifts.subgroupOf rational) = shifts.subgroupOf rational) ∧
      (∀ x : rational, (∀ t, x.1 t = -t + 5 / 3) →
        conj x (shifts.subgroupOf rational) = shifts.subgroupOf rational) ∧
      (∀ x : rational, (∀ t, x.1 t = t / 2) →
        conj x (shifts.subgroupOf rational) ≠ shifts.subgroupOf rational ∧
        (shifts.subgroupOf rational : Set rational) ⊂ conj x (shifts.subgroupOf rational))) ∧
    (∀ (x : rational) (a b : ℚ), a ≠ 0 → (∀ t, x.1 t = a * t + b) →
      (∀ f : rational, f ∈ conj x (shifts.subgroupOf rational) ↔
        ∃ m : ℤ, ∀ t, f.1 t = t + a * m) ∧
      (conj x (shifts.subgroupOf rational) = shifts.subgroupOf rational ↔ a = 1 ∨ a = -1)) ∧
    ∀ a b : ℚ, a ≠ 0 → ∃ x : rational, ∀ t, x.1 t = a * t + b := by
  have key : ∀ (x : rational) (a b : ℝ), a ≠ 0 → (∀ t, x.1 t = a * t + b) →
      (conj x (shifts.subgroupOf rational) = shifts.subgroupOf rational ↔ a = 1 ∨ a = -1) :=
    fun x a b ha hx => conj_eq_line shifts_le_rational ha hx
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    fun x a b ha hx => ⟨mem_conj shifts_le_rational hx, ?_⟩, fun a b ha =>
      ⟨⟨line a (Rat.cast_ne_zero.2 ha) b, a, b, ha, fun t => rfl⟩, fun t => rfl⟩⟩
  · have hx' : ∀ t, x.1 t = 3 * t + 0 := by simpa using hx
    have ne : conj x (shifts.subgroupOf rational) ≠ shifts.subgroupOf rational := fun e => by
      have := (key x 3 0 (by norm_num) hx').1 e
      norm_num at this
    exact ⟨ne, ((passes_line shifts_le_rational hx').2 ⟨3, by simp⟩).ssubset_of_ne ne⟩
  · exact (key x (-1) 0 (by norm_num) (fun t => by rw [hx]; ring)).2 (Or.inr rfl)
  · exact (key x 1 (1 / 2) (by norm_num) (fun t => by rw [hx]; ring)).2 (Or.inl rfl)
  · exact (key x (-1) (5 / 3) (by norm_num) (fun t => by rw [hx]; ring)).2 (Or.inr rfl)
  · have hx' : ∀ t, x.1 t = 1 / 2 * t + 0 := fun t => by rw [hx]; ring
    have ne : conj x (shifts.subgroupOf rational) ≠ shifts.subgroupOf rational := fun e => by
      have := (key x (1 / 2) 0 (by norm_num) hx').1 e
      norm_num at this
    refine ⟨ne, Set.ssubset_iff_subset_ne.2 ⟨?_, ne.symm⟩⟩
    rintro f ⟨m, hm⟩
    exact (mem_conj shifts_le_rational hx' f).2 ⟨2 * m, fun t => by
      rw [Subgroup.subtype_apply] at hm
      rw [hm]; push_cast; ring⟩
  · rw [key x a b (Rat.cast_ne_zero.2 ha) hx]
    norm_cast

/-! ### Which coset lies in which? -/

/-- Drill `dev.grp.cosets.one-way-monoid.into-itself/inclusions-of-cosets`. In every group, if
`xHx⁻¹ ⊆ H`, then `xH ⊆ Hx`, `x²H ⊆ Hx²`, `Hx⁻¹ ⊆ x⁻¹H` and `HxH = Hx`; and each of `Hx ⊆ xH` and
`x⁻¹H ⊆ Hx⁻¹` holds exactly when `x⁻¹` passes too. In the group of the maps `at + b`, with `H` the
shifts by integers and `x(t) = 2t`, the element `x` passes and these two inclusions fail. There `xH`
consists of the maps `2t + 2m` and `Hx` of the maps `2t + m`. -/
theorem inclusions_of_cosets :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (x : G),
      (conj x H ⊆ H → left x H ⊆ right H x ∧ left (x ^ 2) H ⊆ right H (x ^ 2) ∧
        right H x⁻¹ ⊆ left x⁻¹ H ∧ double H x = right H x) ∧
      (right H x ⊆ left x H ↔ conj x⁻¹ H ⊆ H) ∧
      (left x⁻¹ H ⊆ right H x⁻¹ ↔ conj x⁻¹ H ⊆ H)) ∧
    (∀ x : affine, (∀ t, x.1 t = 2 * t) →
      conj x (shifts.subgroupOf affine) ⊆ shifts.subgroupOf affine ∧
      ¬ right (shifts.subgroupOf affine) x ⊆ left x (shifts.subgroupOf affine) ∧
      ¬ left x⁻¹ (shifts.subgroupOf affine) ⊆ right (shifts.subgroupOf affine) x⁻¹ ∧
      (∀ f : affine, f ∈ left x (shifts.subgroupOf affine) ↔
        ∃ m : ℤ, ∀ t, f.1 t = 2 * t + 2 * m) ∧
      ∀ f : affine, f ∈ right (shifts.subgroupOf affine) x ↔ ∃ m : ℤ, ∀ t, f.1 t = 2 * t + m) ∧
    ∃ x : affine, ∀ t, x.1 t = 2 * t := by
  refine ⟨fun G _ H x => ⟨fun h => ?_, back H x⟩, fun x hx => ?_,
    ⟨⟨line 2 two_ne_zero 0, 2, 0, two_ne_zero, fun t => rfl⟩, fun t => by simp [line_apply]⟩⟩
  · rw [passes_iff] at h
    refine ⟨?_, ?_, ?_, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨x * k * x⁻¹, h k hk, by simp⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨x * (x * k * x⁻¹) * x⁻¹, h _ (h k hk), by simp [pow_two, mul_assoc]⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨x * k * x⁻¹, h k hk, by simp [mul_assoc]⟩
    · rintro _ ⟨k, hk, l, hl, rfl⟩
      exact ⟨k * (x * l * x⁻¹), H.mul_mem hk (h l hl), by simp [mul_assoc]⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, hk, 1, H.one_mem, mul_one _⟩
  · have no := half_fails shifts_le_affine hx
    have hs : ∀ (m : ℤ) (t : ℝ), line 1 one_ne_zero m t = t + m := fun m t => by
      simp [line_apply]
    refine ⟨two_passes shifts_le_affine hx, fun h => no ((back _ x).1.1 h),
      fun h => no ((back _ x).2.1 h), fun f => ⟨?_, ?_⟩, fun f => ⟨?_, ?_⟩⟩
    · rintro ⟨h, ⟨m, hm⟩, rfl⟩
      refine ⟨m, fun t => ?_⟩
      change x.1 (h.1 t) = _
      rw [hx, show h.1 t = t + m from hm t]; ring
    · rintro ⟨m, hm⟩
      refine ⟨⟨line 1 one_ne_zero m, shifts_le_affine ⟨m, hs m⟩⟩, ⟨m, hs m⟩,
        Subtype.ext (Equiv.ext fun t => ?_)⟩
      change x.1 (line 1 one_ne_zero m t) = _
      rw [hx, hs, hm]; ring
    · rintro ⟨h, ⟨m, hm⟩, rfl⟩
      refine ⟨m, fun t => ?_⟩
      change h.1 (x.1 t) = _
      rw [hx, show h.1 (2 * t) = 2 * t + m from hm _]
    · rintro ⟨m, hm⟩
      refine ⟨⟨line 1 one_ne_zero m, shifts_le_affine ⟨m, hs m⟩⟩, ⟨m, hs m⟩,
        Subtype.ext (Equiv.ext fun t => ?_)⟩
      change line 1 one_ne_zero m (x.1 t) = _
      rw [hx, hs, hm]

/-! ### Is one way enough? -/

/-- Drill `dev.grp.cosets.one-way-monoid.into-itself/when-one-inclusion-is-enough`. In every group,
if `xHx⁻¹ ⊆ H`, then each of `x¹⁰ = e`, `x¹⁰ ∈ H` and "`G` is abelian" gives `xHx⁻¹ = H`; the
inverse of `x` is `x⁹` in the first case and `h⁻¹x⁹` with `h = x¹⁰` in the second. In the group of
the maps `2ᵏt + b`, with `H` the shifts by integers and `x(t) = 2t`, the inclusion holds, `H` is
generated by the shift by `1` and is infinite, and `xHx⁻¹` consists of the shifts by even integers
and is not `H`. -/
theorem when_one_inclusion_is_enough :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (x : G), conj x H ⊆ H →
      (x ^ 10 = 1 → conj x H = H) ∧ (x ^ 10 ∈ H → conj x H = H) ∧
      ((∀ a b : G, a * b = b * a) → conj x H = H)) ∧
    (∀ (G : Type*) [Group G] (x : G), (x ^ 10 = 1 → x⁻¹ = x ^ 9) ∧ x⁻¹ = (x ^ 10)⁻¹ * x ^ 9) ∧
    (∀ x u : powersOfTwo, (∀ t, x.1 t = 2 * t) → (∀ t, u.1 t = t + 1) →
      conj x (shifts.subgroupOf powersOfTwo) ⊆ shifts.subgroupOf powersOfTwo ∧
      shifts.subgroupOf powersOfTwo = Subgroup.zpowers u ∧
      (shifts.subgroupOf powersOfTwo : Set powersOfTwo).Infinite ∧
      (∀ f : powersOfTwo, f ∈ conj x (shifts.subgroupOf powersOfTwo) ↔
        ∃ m : ℤ, Even m ∧ ∀ t, f.1 t = t + m) ∧
      conj x (shifts.subgroupOf powersOfTwo) ≠ shifts.subgroupOf powersOfTwo) ∧
    (∃ x : powersOfTwo, ∀ t, x.1 t = 2 * t) ∧ ∃ u : powersOfTwo, ∀ t, u.1 t = t + 1 := by
  refine ⟨fun G _ H x h => ⟨fun e => conj_eq_of_pow_mem h (e ▸ H.one_mem),
    conj_eq_of_pow_mem h, fun c => ?_⟩,
    fun G _ x => ⟨fun e => by simpa [e] using inv_eq x, inv_eq x⟩, fun x u hx hu => ?_,
    ⟨⟨line 2 two_ne_zero 0, 1, 0, fun t => by simp [line_apply]⟩, fun t => by simp [line_apply]⟩,
    ⟨⟨line 1 one_ne_zero 1, 0, 1, fun t => by simp [line_apply]⟩, fun t => by simp [line_apply]⟩⟩
  · refine conj_eq_iff.2 ⟨h, passes_iff.2 fun k hk => ?_⟩
    rwa [c x⁻¹ k, mul_inv_cancel_right]
  · have hx' : ∀ t, x.1 t = 2 * t + 0 := by simpa using hx
    refine ⟨two_passes shifts_le_powersOfTwo hx, ?_, ?_, fun f => ?_, fun e =>
      half_fails shifts_le_powersOfTwo hx (conj_eq_iff.1 e).2⟩
    · ext f
      rw [Subgroup.mem_subgroupOf, mem_shifts_iff hu, Subgroup.mem_zpowers_iff]
      simp only [Subtype.ext_iff, Subgroup.coe_zpow]
    · have hs : ∀ (m : ℤ) (t : ℝ), line 1 one_ne_zero m t = t + m := fun m t => by
        simp [line_apply]
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℤ =>
        (⟨line 1 one_ne_zero m, shifts_le_powersOfTwo ⟨m, hs m⟩⟩ : powersOfTwo)) ?_
        fun m => ⟨m, hs m⟩
      intro m n e
      have := congrArg (fun f : powersOfTwo => f.1 0) e
      simpa [line_apply] using this
    · rw [mem_conj shifts_le_powersOfTwo hx']
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨2 * m, even_two_mul m, fun t => by rw [hm]; push_cast; ring⟩
      · rintro ⟨_, ⟨m, rfl⟩, hm⟩
        exact ⟨m, fun t => by rw [hm]; push_cast; ring⟩

/-! ### Repair the test -/

/-- Drill `dev.grp.cosets.one-way-monoid.into-itself/what-repairs-the-test`. Let `t` and `u`
generate a group and pass for `H`. If `H` is finite, or `t² = u² = e`, or `tu = ut`, then `H` is
normal; in the first case `tHt⁻¹ = H` and `uHu⁻¹ = H`, and in the last the group is abelian. In
the group generated by `t(q) = 2q` and `u(q) = q + 1`, with `H` the powers of `u`, both generators
pass, `H` is abelian and generated by one element, and `H` is not normal: `t⁻¹ut` is the shift by
`1/2`, which is not in `H`. -/
theorem what_repairs_the_test :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (t u : G), Subgroup.closure {t, u} = ⊤ →
      conj t H ⊆ H → conj u H ⊆ H →
      ((H : Set G).Finite → conj t H = H ∧ conj u H = H ∧ H.Normal) ∧
      (t ^ 2 = 1 ∧ u ^ 2 = 1 → H.Normal) ∧
      (t * u = u * t → (∀ a b : G, a * b = b * a) ∧ H.Normal)) ∧
    (∀ t u : twoMaps, (∀ q, t.1 q = 2 * q) → (∀ q, u.1 q = q + 1) →
      Subgroup.closure {t, u} = ⊤ ∧
      conj t (Subgroup.zpowers u) ⊆ Subgroup.zpowers u ∧
      conj u (Subgroup.zpowers u) ⊆ Subgroup.zpowers u ∧
      (∀ a ∈ Subgroup.zpowers u, ∀ b ∈ Subgroup.zpowers u, a * b = b * a) ∧
      (∀ q, (t⁻¹ * u * t).1 q = q + 1 / 2) ∧ t⁻¹ * u * t ∉ Subgroup.zpowers u ∧
      ¬ (Subgroup.zpowers u).Normal) ∧
    (∃ t : twoMaps, ∀ q, t.1 q = 2 * q) ∧ ∃ u : twoMaps, ∀ q, u.1 q = q + 1 := by
  refine ⟨fun G _ H t u hG ht hu => ⟨fun hf => ?_, fun ⟨h1, h2⟩ => ?_, fun c => ?_⟩,
    fun t u ht hu => ?_,
    ⟨⟨line 2 two_ne_zero 0, Subgroup.subset_closure (by simp)⟩, fun t => by simp [line_apply]⟩,
    ⟨⟨line 1 one_ne_zero 1, Subgroup.subset_closure (by simp)⟩, fun t => by simp [line_apply]⟩⟩
  · have eq : ∀ x : G, conj x H ⊆ H → conj x H = H := fun x hx =>
      Set.eq_of_subset_of_ncard_le hx (Set.ncard_image_of_injective _ fun a b e => by
        simpa using e).ge hf
    exact ⟨eq t ht, eq u hu, normal_of_two hG (eq t ht) (eq u hu)⟩
  · have inv : ∀ x : G, x ^ 2 = 1 → x⁻¹ = x := fun x e => inv_eq_of_mul_eq_one_left (by
      rwa [← pow_two])
    exact normal_of_two hG (conj_eq_iff.2 ⟨ht, by rwa [inv t h1]⟩)
      (conj_eq_iff.2 ⟨hu, by rwa [inv u h2]⟩)
  · have two : ∀ x ∈ ({t, u} : Set G), ∀ y ∈ ({t, u} : Set G), x * y = y * x := by
      rintro x (rfl | rfl) y (rfl | rfl)
      exacts [rfl, c, c.symm, rfl]
    have ab : ∀ a b : G, a * b = b * a := by
      have first : ∀ a, ∀ y ∈ ({t, u} : Set G), a * y = y * a := fun a y hy => by
        have ha : a ∈ Subgroup.closure {t, u} := hG ▸ Subgroup.mem_top a
        have le : Subgroup.closure {t, u} ≤ Subgroup.centralizer {y} :=
          (Subgroup.closure_le _).2 fun x hx => Subgroup.mem_centralizer_singleton_iff.2
            (two x hx y hy)
        exact Subgroup.mem_centralizer_singleton_iff.1 (le ha)
      intro a b
      have hb : b ∈ Subgroup.closure {t, u} := hG ▸ Subgroup.mem_top b
      have le : Subgroup.closure {t, u} ≤ Subgroup.centralizer {a} :=
        (Subgroup.closure_le _).2 fun x hx => Subgroup.mem_centralizer_singleton_iff.2
          (first a x hx).symm
      exact (Subgroup.mem_centralizer_singleton_iff.1 (le hb)).symm
    exact ⟨ab, ⟨fun h hh g => by rwa [ab g h, mul_inv_cancel_right]⟩⟩
  · have hH : Subgroup.zpowers u = shifts.subgroupOf twoMaps := by
      ext f
      rw [Subgroup.mem_subgroupOf, mem_shifts_iff hu, Subgroup.mem_zpowers_iff]
      simp only [Subtype.ext_iff, Subgroup.coe_zpow]
    have half : ∀ q, (t⁻¹ * u * t).1 q = q + 1 / 2 := fun q => by
      change t.1⁻¹ (u.1 (t.1 q)) = _
      rw [Equiv.Perm.inv_eq_iff_eq, ht, ht, hu]; ring
    have out : t⁻¹ * u * t ∉ Subgroup.zpowers u := by
      rw [hH]
      rintro ⟨n, hn⟩
      refine not_int (a := 1 / 2) 1 2 (by norm_num) (by norm_num) (by norm_num) ⟨n, ?_⟩
      have := (half 0).symm.trans (hn 0)
      simpa using this
    refine ⟨?_, ?_, passes_mem (Subgroup.mem_zpowers u), ?_, half, out, fun n => out ?_⟩
    · have e : ({t, u} : Set twoMaps) =
          Subtype.val ⁻¹' {line 2 two_ne_zero 0, line 1 one_ne_zero 1} := by
        have et : t.1 = line 2 two_ne_zero 0 := Equiv.ext fun q => by simp [ht, line_apply]
        have eu : u.1 = line 1 one_ne_zero 1 := Equiv.ext fun q => by simp [hu, line_apply]
        ext f
        rw [← et, ← eu]
        exact or_congr Subtype.ext_iff Subtype.ext_iff
      rw [e]
      exact Subgroup.closure_closure_coe_preimage
    · rw [hH]; exact two_passes shifts_le_twoMaps ht
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact zpow_mul_comm u m n
    · simpa using n.conj_mem u (Subgroup.mem_zpowers u) t⁻¹

end Arche.Drills.Items.IntoItself
