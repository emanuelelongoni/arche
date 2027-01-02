import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Steady observers, and a fall that begins again at every moment

Certificates of `phys.observers.galilei.proof` and `phys.observers.free-fall.proof`.
An event is a pair `(t, x) : ℝ × V`.
-/

namespace Arche.Lessons.Physics.Frames

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## What all steady observers agree on -/

/-- The map `[a, w, b]`: `(t, x) ↦ (t + a, x + t w + b)`. -/
def change (a : ℝ) (w b : V) (e : ℝ × V) : ℝ × V := (e.1 + a, e.2 + e.1 • w + b)

/-- A steady change of observer: a map of the form `[a, w, b]`. -/
def IsSteady (g : ℝ × V → ℝ × V) : Prop := ∃ (a : ℝ) (w b : V), g = change a w b

/-- The events `(t, x(t))` of a path. -/
def events (x : ℝ → V) : Set (ℝ × V) := Set.range fun t => (t, x t)

/-- The uniform motion `t ↦ x₀ + t v`. -/
def uniform (x₀ v : V) (t : ℝ) : V := x₀ + t • v

/-- Step 1: first `[a, w, b]`, then `[a', w', b']`. -/
theorem change_comp (a a' : ℝ) (w b w' b' : V) :
    change a' w' b' ∘ change a w b = change (a + a') (w + w') (b + b' + a • w') := by
  funext e
  refine Prod.ext ?_ ?_
  · simp only [change, Function.comp_apply]; ring
  · simp only [change, Function.comp_apply]; module

/-- Step 1: the identity is `[0, 0, 0]`. -/
theorem change_zero : change 0 (0 : V) 0 = id := by
  funext e; simp [change]

/-- Step 1: `[-a, -w, -b + a w]` undoes `[a, w, b]`, from both sides. -/
theorem change_undo (a : ℝ) (w b : V) :
    change (-a) (-w) (-b + a • w) ∘ change a w b = id ∧
      change a w b ∘ change (-a) (-w) (-b + a • w) = id := by
  constructor <;> rw [change_comp, ← change_zero] <;> congr 1 <;> first | ring1 | module

/-- `[a, w, b]` as a permutation of the events. -/
def changePerm (a : ℝ) (w b : V) : Equiv.Perm (ℝ × V) where
  toFun := change a w b
  invFun := change (-a) (-w) (-b + a • w)
  left_inv := congrFun (change_undo a w b).1
  right_inv := congrFun (change_undo a w b).2

/-- (a): the steady changes of observer, as a subgroup of the permutations of the events. -/
def steadyGroup (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Subgroup (Equiv.Perm (ℝ × V)) where
  carrier := {g | IsSteady g}
  one_mem' := ⟨0, 0, 0, change_zero.symm⟩
  mul_mem' := by
    rintro g' g ⟨a', w', b', h'⟩ ⟨a, w, b, h⟩
    exact ⟨a + a', w + w', b + b' + a • w', by rw [Equiv.Perm.coe_mul, h, h', change_comp]⟩
  inv_mem' := by
    rintro g ⟨a, w, b, h⟩
    have hg : g = changePerm a w b := Equiv.ext fun e => congrFun h e
    exact ⟨-a, -w, -b + a • w, by rw [hg]; rfl⟩

/-- Step 2: the difference of two events after the change. -/
theorem change_sub (a : ℝ) (w b : V) (t t' : ℝ) (x x' : V) :
    change a w b (t', x') - change a w b (t, x) = (t' - t, x' - x + (t' - t) • w) := by
  refine Prod.ext ?_ ?_
  · simp only [change, Prod.fst_sub]; ring
  · simp only [change, Prod.snd_sub]; module

/-- The path that `[a, w, b]` makes of the path `x`. -/
def newPath (a : ℝ) (w b : V) (x : ℝ → V) (τ : ℝ) : V := x (τ - a) + (τ - a) • w + b

/-- Step 3: the events of `x` become the events of the new path. -/
theorem image_events (a : ℝ) (w b : V) (x : ℝ → V) :
    change a w b '' events x = events (newPath a w b x) := by
  ext e
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + a, by simp [change, newPath]⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨_, ⟨τ - a, rfl⟩, by simp [change, newPath]⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The events determine the path. -/
theorem events_injective : Function.Injective (events : (ℝ → V) → Set (ℝ × V)) := by
  intro x y h
  funext t
  obtain ⟨s, hs⟩ : (t, x t) ∈ events y := h ▸ ⟨t, rfl⟩
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 hs
  exact h2.symm

/-- Step 3: the new path of a uniform motion. -/
theorem newPath_uniform (a : ℝ) (w b x₀ v : V) :
    newPath a w b (uniform x₀ v) = uniform (x₀ + b - a • (v + w)) (v + w) := by
  funext τ; simp only [newPath, uniform]; module

/-- A uniform motion has only one velocity. -/
theorem uniform_velocity {x₀ v y₀ u : V} (h : uniform x₀ v = uniform y₀ u) : v = u := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [uniform, zero_smul, add_zero, one_smul] at h0 h1
  rw [h0] at h1
  exact add_left_cancel h1

/-- Step 4: the first derivative of the new path. -/
theorem newPath_hasDerivAt {x : ℝ → V} (hx : Differentiable ℝ x) (a : ℝ) (w b : V) (τ : ℝ) :
    HasDerivAt (newPath a w b x) (deriv x (τ - a) + w) τ := by
  have h1 : HasDerivAt (fun τ => x (τ - a)) (deriv x (τ - a)) τ :=
    (hx (τ - a)).hasDerivAt.comp_sub_const τ a
  have h2 : HasDerivAt (fun τ : ℝ => (τ - a) • w) w τ := by
    simpa using ((hasDerivAt_id τ).sub_const a).smul_const w
  exact (h1.add h2).add_const b

/-- Step 4: the added part has the second derivative `0`. -/
theorem newPath_hasDerivAt_two {x : ℝ → V} (hx : Differentiable ℝ x)
    (hx' : Differentiable ℝ (deriv x)) (a : ℝ) (w b : V) (τ : ℝ) :
    HasDerivAt (deriv (newPath a w b x)) (deriv (deriv x) (τ - a)) τ := by
  have h : deriv (newPath a w b x) = fun τ => deriv x (τ - a) + w :=
    funext fun τ => (newPath_hasDerivAt hx a w b τ).deriv
  rw [h]
  exact ((hx' (τ - a)).hasDerivAt.comp_sub_const τ a).add_const w

/-- **phys.observers.galilei.proof**. The parts (a), (b), (c), (d) in this order. In front of (c)
stands the sentence of the statement that a steady change of observer takes the events of a path to
the events of exactly one other path. -/
theorem galilei :
    -- (a) the steady changes of observer are exactly the members of a group of permutations
    (∀ g : ℝ × V → ℝ × V, IsSteady g ↔ ∃ p ∈ steadyGroup V, ⇑p = g) ∧
    -- (b) two events
    (∀ (t t' : ℝ) (x x' : V),
      (∀ g : ℝ × V → ℝ × V, IsSteady g → (g (t', x')).1 - (g (t, x)).1 = t' - t) ∧
      (t' = t → ∀ g : ℝ × V → ℝ × V, IsSteady g → (g (t', x')).2 - (g (t, x)).2 = x' - x) ∧
      (t' ≠ t → ∀ y : V, ∃ g : ℝ × V → ℝ × V, IsSteady g ∧ (g (t', x')).2 - (g (t, x)).2 = y) ∧
      (t' ≠ t → ∃ g : ℝ × V → ℝ × V, IsSteady g ∧ (g (t', x')).2 = (g (t, x)).2)) ∧
    -- a path becomes a path
    (∀ g : ℝ × V → ℝ × V, IsSteady g → ∀ x : ℝ → V, ∃! y : ℝ → V, g '' events x = events y) ∧
    -- (c) uniform motions
    ((∀ (a : ℝ) (w b x₀ v : V), ∃ y₀ : V,
        change a w b '' events (uniform x₀ v) = events (uniform y₀ (v + w))) ∧
      (∀ x₀ v : V, ∃ g : ℝ × V → ℝ × V, IsSteady g ∧
        ∃ y₀ : V, g '' events (uniform x₀ v) = events fun _ => y₀) ∧
      (∀ g : ℝ × V → ℝ × V, IsSteady g → ∀ x₀ v x₀' v' y₀ u y₀' u' : V,
        g '' events (uniform x₀ v) = events (uniform y₀ u) →
        g '' events (uniform x₀' v') = events (uniform y₀' u') → u' - u = v' - v)) ∧
    -- (d) accelerations at corresponding events
    (∀ g : ℝ × V → ℝ × V, IsSteady g → ∀ x y : ℝ → V, g '' events x = events y →
      Differentiable ℝ x → Differentiable ℝ (deriv x) →
        Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧
          ∀ t : ℝ, deriv (deriv y) (g (t, x t)).1 = deriv (deriv x) t) := by
  refine ⟨fun g => ⟨?_, ?_⟩, fun t t' x x' => ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨a, w, b, rfl⟩
    exact ⟨changePerm a w b, ⟨a, w, b, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · rintro _ ⟨a, w, b, rfl⟩
    exact congrArg Prod.fst (change_sub a w b t t' x x')
  · rintro rfl _ ⟨a, w, b, rfl⟩
    simpa using congrArg Prod.snd (change_sub a w b t' t' x x')
  · exact fun h y => shift h y
  · intro h
    obtain ⟨g, hg, h0⟩ := shift (x := x) (x' := x') h 0
    exact ⟨g, hg, sub_eq_zero.1 h0⟩
  · rintro _ ⟨a, w, b, rfl⟩ x
    exact ⟨newPath a w b x, image_events a w b x,
      fun y hy => events_injective (hy.symm.trans (image_events a w b x))⟩
  · intro a w b x₀ v
    exact ⟨_, by rw [image_events, newPath_uniform]⟩
  · intro x₀ v
    refine ⟨change 0 (-v) 0, ⟨0, -v, 0, rfl⟩, x₀, ?_⟩
    rw [image_events, newPath_uniform]
    congr 1
    funext τ
    simp [uniform]
  · rintro _ ⟨a, w, b, rfl⟩ x₀ v x₀' v' y₀ u y₀' u' h h'
    rw [image_events, newPath_uniform] at h h'
    rw [← uniform_velocity (events_injective h), ← uniform_velocity (events_injective h')]
    abel
  · rintro _ ⟨a, w, b, rfl⟩ x y h hx hx'
    rw [image_events] at h
    obtain rfl := events_injective h
    refine ⟨fun τ => (newPath_hasDerivAt hx a w b τ).differentiableAt,
      fun τ => (newPath_hasDerivAt_two hx hx' a w b τ).differentiableAt, fun t => ?_⟩
    rw [(newPath_hasDerivAt_two hx hx' a w b _).deriv]
    simp [change]
where
  /-- Step 2, the last part: the choice `w = (y - (x' - x)) / (t' - t)`. -/
  shift {t t' : ℝ} {x x' : V} (h : t' ≠ t) (y : V) :
      ∃ g : ℝ × V → ℝ × V, IsSteady g ∧ (g (t', x')).2 - (g (t, x)).2 = y := by
    refine ⟨_, ⟨0, (t' - t)⁻¹ • (y - (x' - x)), 0, rfl⟩, ?_⟩
    have h2 := congrArg Prod.snd (change_sub 0 ((t' - t)⁻¹ • (y - (x' - x))) 0 t t' x x')
    rw [Prod.snd_sub] at h2
    rw [h2, smul_inv_smul₀ (sub_ne_zero.2 h)]
    exact add_sub_cancel _ _

/-! ## A fall that begins again at every moment -/

/-- The hypotheses of the statement. Functions on `[0, ∞)` are functions on `ℝ` of which only the
values at `t ≥ 0` are used. -/
structure Falls (s v : ℝ → V) : Prop where
  start : Tendsto (fun h : ℝ => h⁻¹ • s h) (𝓝[>] 0) (𝓝 0)
  again : ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → s (t + h) = s t + h • v t + s h

/-- Step 1: exchange `t` and `h`, then put `h = 1`. -/
theorem Falls.velocity {s v : ℝ → V} (H : Falls s v) {t : ℝ} (ht : 0 ≤ t) :
    v t = (2 * t) • ((1 / 2 : ℝ) • v 1) := by
  have swap : ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → h • v t = t • v h := by
    intro t h ht hh
    have h1 := H.again t h ht hh
    have h2 := H.again h t hh ht
    rw [add_comm h t, h1] at h2
    have h3 : s t + s h + h • v t = s t + s h + t • v h := by
      calc _ = s t + h • v t + s h := by abel
        _ = _ := h2
        _ = _ := by abel
    exact add_left_cancel h3
  have := swap t 1 ht zero_le_one
  rw [one_smul] at this
  rw [this, smul_smul]
  congr 1; ring

/-- Step 2: what is left, `r(t) = s(t) - t² c`, is additive. -/
theorem Falls.rest_add {s v : ℝ → V} (H : Falls s v) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) :
    s (t + h) - (t + h) ^ 2 • ((1 / 2 : ℝ) • v 1) =
      (s t - t ^ 2 • ((1 / 2 : ℝ) • v 1)) + (s h - h ^ 2 • ((1 / 2 : ℝ) • v 1)) := by
  rw [H.again t h ht hh, H.velocity ht]
  module

/-- `h² c / h = h c → 0`, used in Steps 2 and 4. -/
theorem square_small (c : V) :
    Tendsto (fun h : ℝ => h⁻¹ • (h ^ 2 • c)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun h : ℝ => h • c) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ => h • c) (𝓝 0) (𝓝 ((0 : ℝ) • c)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have : h ≠ 0 := ne_of_gt hh
  rw [smul_smul]
  congr 1; field_simp

/-- Step 3: an additive function with `r(h)/h → 0` is `0`. -/
theorem additive_small {r : ℝ → V} (add : ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → r (t + h) = r t + r h)
    (small : Tendsto (fun h : ℝ => h⁻¹ • r h) (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) : r t = 0 := by
  have r0 : r 0 = 0 := by simpa using add 0 0 le_rfl le_rfl
  rcases ht.eq_or_lt with rfl | ht
  · exact r0
  have mul : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → r (n * u) = (n : ℝ) • r u := by
    intro n u hu
    induction n with
    | zero => simp [r0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add _ _ (mul_nonneg n.cast_nonneg hu) hu, ih, add_smul, one_smul]
  have lim0 : Tendsto (fun n : ℕ => t / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
    · exact div_pos ht n.cast_add_one_pos
  have lim : Tendsto (fun n : ℕ => t • ((t / ((n : ℝ) + 1))⁻¹ • r (t / ((n : ℝ) + 1))))
      atTop (𝓝 0) := by
    simpa using (small.comp lim0).const_smul t
  have const : ∀ n : ℕ, t • ((t / ((n : ℝ) + 1))⁻¹ • r (t / ((n : ℝ) + 1))) = r t := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have h := mul (n + 1) (t / ((n : ℝ) + 1)) (by positivity)
    rw [Nat.cast_succ, mul_div_cancel₀ t hn] at h
    rw [h, smul_smul]
    congr 1
    field_simp
  simp only [const] at lim
  exact tendsto_nhds_unique tendsto_const_nhds lim

/-- **phys.observers.free-fall.proof**. If the same fall begins again at every moment, then
`s(t) = t² c` and `v(t) = 2 t c` for exactly one `c`, and conversely. -/
theorem free_fall :
    (∀ s v : ℝ → V, Falls s v →
      ∃! c : V, ∀ t : ℝ, 0 ≤ t → s t = t ^ 2 • c ∧ v t = (2 * t) • c) ∧
    (∀ (c : V) (s v : ℝ → V), (∀ t : ℝ, 0 ≤ t → s t = t ^ 2 • c ∧ v t = (2 * t) • c) →
      Falls s v) := by
  constructor
  · intro s v H
    refine ⟨(1 / 2 : ℝ) • v 1, fun t ht => ⟨?_, H.velocity ht⟩, fun c hc => ?_⟩
    · refine sub_eq_zero.1 (additive_small (r := fun t => s t - t ^ 2 • ((1 / 2 : ℝ) • v 1))
        (fun t h ht hh => H.rest_add ht hh) ?_ ht)
      simpa [smul_sub] using H.start.sub (square_small ((1 / 2 : ℝ) • v 1))
    · -- `c = s(1)` for each such `c`
      have h1 : s 1 = c := by simpa using (hc 1 zero_le_one).1
      have h2 : s 1 = (1 / 2 : ℝ) • v 1 := by
        have := additive_small (r := fun t => s t - t ^ 2 • ((1 / 2 : ℝ) • v 1))
          (fun t h ht hh => H.rest_add ht hh)
          (by simpa [smul_sub] using H.start.sub (square_small ((1 / 2 : ℝ) • v 1))) zero_le_one
        simpa [sub_eq_zero] using this
      exact h1.symm.trans h2
  · intro c s v hc
    refine ⟨?_, fun t h ht hh => ?_⟩
    · refine (square_small c).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [(hc h (le_of_lt hh)).1]
    · rw [(hc _ (add_nonneg ht hh)).1, (hc t ht).1, (hc t ht).2, (hc h hh).1]
      module

end Arche.Lessons.Physics.Frames
