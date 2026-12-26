import Arche.Lessons.Next.N3Radicals.Star
import Arche.Lessons.MissingAlgebra.Parameters.NoFormula

/-! # How many layers of root signs a formula needs (`fld.parameter.layers`) -/

namespace Arche.Lessons.Next.N3Radicals.Layers

open Polynomial Set Topology unitInterval Arche.Lessons.MissingAlgebra.Parameters
open Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (L lift_comm cyc cyc_inv three_cycle
  two_more)

/-- The set `B` of all `t` for which `f_t = xⁿ - nx + t` has `n` different roots. -/
def Base (n : ℕ) : Set ℂ := {t | {x | (fam n t).IsRoot x}.ncard = n}

/-- The spaces `Y_N → B` of a formula with `N` layers: `Y₀ = B`, and `Y_{i+1}` is the set of all
`(y, ρ₁, …, ρ_k)` with `ρ_j ^ m_j = g_j(y)`, for finitely many continuous functions
`g₁, …, g_k` on `Y_i` and integers `m_j ≥ 1`. -/
inductive Formula (B : Type) [TopologicalSpace B] :
    (N : ℕ) → (Y : Type) → TopologicalSpace Y → (Y → B) → Prop
  | base : Formula B 0 B inferInstance id
  | step {N : ℕ} {Y : Type} {t : TopologicalSpace Y} {p : Y → B} (T : Formula B N Y t p)
      (k : ℕ) (m : Fin k → ℕ) (hm : ∀ j, 1 ≤ m j) (g : Fin k → C(Y, ℂ)) :
      Formula B (N + 1) {q : Y × (Fin k → ℂ) // ∀ j, q.2 j ^ m j = g j q.1} inferInstance
        (fun q => p q.1.1)

/-- There is a formula with `N` layers that gives a root. -/
def GivesRoot (n N : ℕ) : Prop :=
  ∃ (Y : Type) (t : TopologicalSpace Y) (p : Y → Base n) (_ : Formula (Base n) N Y t p)
    (h : C(Y, ℂ)), ∀ y, (fam n (p y)).IsRoot (h y)

/-! ### Step 1. Lifts of iterated commutators -/

/-- One layer with several root signs: each of them is followed along the same loops. -/
theorem lift_layer {Y : Type*} [TopologicalSpace Y] {k : ℕ} {m : Fin k → ℕ} (hm : ∀ j, 1 ≤ m j)
    {g : Fin k → C(Y, ℂ)} {y : Y} {ρ₀ : Fin k → ℂ} (h : ∀ j, ρ₀ j ^ m j = g j y)
    (α β : Path y y) :
    ∃ Γ : Path (⟨(y, ρ₀), h⟩ : {q : Y × (Fin k → ℂ) // ∀ j, q.2 j ^ m j = g j q.1}) ⟨(y, ρ₀), h⟩,
      ∀ s, (Γ s).1.1 = NoFormula.comm α β s := by
  choose Γ hΓ using fun j => lift_comm (hm j) (h j) α β
  exact ⟨{
    toFun := fun s => ⟨(NoFormula.comm α β s, fun j => (Γ j s).1.2), fun j => by
      rw [← hΓ j s]; exact (Γ j s).2⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (Prod.ext (NoFormula.comm α β).source (funext fun j => by simp))
    target' := Subtype.ext (Prod.ext (NoFormula.comm α β).target (funext fun j => by simp)) }, fun s => rfl⟩

theorem lift_loop {B : Type} [TopologicalSpace B] {N : ℕ} {Y : Type} {t : TopologicalSpace Y}
    {p : Y → B} (T : Formula B N Y t p) :
    ∀ (y : Y), ∀ γ ∈ L (p y) N, ∃ Γ : Path y y, ∀ s, p (Γ s) = γ s := by
  induction T with
  | base => exact fun y γ _ => ⟨γ, fun s => rfl⟩
  | @step N Y t p T k m hm g ih =>
    rintro ⟨⟨y, ρ₀⟩, h⟩ _ ⟨α, hα, β, hβ, rfl⟩
    obtain ⟨α', hα'⟩ := ih y α hα
    obtain ⟨β', hβ'⟩ := ih y β hβ
    obtain ⟨Γ, hΓ⟩ := lift_layer hm h α' β'
    refine ⟨Γ, fun s => ?_⟩
    change p (Γ s).1.1 = _
    rw [hΓ]
    simp only [NoFormula.comm, Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp [hα', hβ']

/-- Over every point of `B` there is a point of `Y_N`. -/
theorem surjective {B : Type} [TopologicalSpace B] {N : ℕ} {Y : Type}
    {t : TopologicalSpace Y} {p : Y → B} (T : Formula B N Y t p) : Function.Surjective p := by
  induction T with
  | base => exact Function.surjective_id
  | @step N Y t p T k m hm g ih =>
    intro b
    obtain ⟨y, rfl⟩ := ih b
    choose z hz using fun j => IsAlgClosed.exists_pow_nat_eq (g j y) (hm j)
    exact ⟨⟨(y, z), hz⟩, rfl⟩

/-- Layers without root signs can be added. -/
theorem pad {n N : ℕ} (h : GivesRoot n N) (d : ℕ) : GivesRoot n (N + d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    obtain ⟨Y, t, p, T, h, hh⟩ := ih
    exact ⟨_, _, _, T.step 0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0),
      ⟨fun q => h q.1.1, by fun_prop⟩, fun q => hh q.1.1⟩

/-! ### Step 2. A loop in `L_N` that moves a root -/

section
variable {n : ℕ} {b : Base n} {r : Fin n → ℂ}

/-- A loop in `L_i` moves the roots `r₁, …, r_n` by the permutation `v`. -/
def Reach (b : Base n) (r : Fin n → ℂ) (i : ℕ) (v : Equiv.Perm (Fin n)) : Prop :=
  ∃ γ ∈ L b i, ∀ k, Moves n (fun s => (γ s : ℂ)) (r k) (r (v k))

/-- The permutation of `αβᾱβ̄` is a commutator, and each commutator occurs. -/
theorem Reach.comm {i : ℕ} {v w : Equiv.Perm (Fin n)} (h : Reach b r i v) (h' : Reach b r i w) :
    Reach b r (i + 1) (w⁻¹ * v⁻¹ * w * v) := by
  obtain ⟨α, hα, mα⟩ := h
  obtain ⟨β, hβ, mβ⟩ := h'
  refine ⟨NoFormula.comm α β, ⟨α, hα, β, hβ, rfl⟩, fun k => ?_⟩
  refine moves_trans (Subtype.val : Base n → ℂ) (moves_trans _ (moves_trans _ (mα k) (mβ _))
    (moves_symm _ (x := r (v⁻¹ (w (v k)))) ?_)) (moves_symm _ ?_)
  · simpa using mα (v⁻¹ (w (v k)))
  · simpa using mβ (w⁻¹ (v⁻¹ (w (v k))))

/-- For `n ≥ 5` every cycle of length three belongs to a loop in `L_i`, for each `i`. -/
theorem reach_cycle (hn : 5 ≤ n) (h0 : ∀ v, Reach b r 0 v) (i : ℕ) :
    ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → Reach b r i (cyc x y z) := by
  induction i with
  | zero => exact fun x y z _ _ _ => h0 _
  | succ i ih =>
    intro x y z hxy hxz hyz
    obtain ⟨d, e, h1, h2, h3, h4, h5, h6, h7⟩ := two_more (by simpa using hn) x y z
    have h := (ih e z x h6 h4 hxz.symm).comm (ih d y x h2 h1 hxy.symm)
    rwa [← cyc_inv x y d, ← cyc_inv x z e, inv_inv, inv_inv, ← three_cycle (by
      simp [hxy, hxz, hyz, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm])] at h

/-- For `n ≥ 5` or `N = n - 2` each root is moved by a loop in `L_N`. -/
theorem reach_moves (hn : 2 ≤ n) (h0 : ∀ v, Reach b r 0 v) {N : ℕ} (hN : 5 ≤ n ∨ N = n - 2)
    (k : Fin n) : ∃ v, Reach b r N v ∧ v k ≠ k := by
  by_cases h5 : 5 ≤ n
  · obtain ⟨y, z, h1, -, -, h2, -, -, h3⟩ := two_more (by simpa using h5) k k k
    refine ⟨cyc k y z, reach_cycle h5 h0 N k y z h1.symm h2.symm h3.symm, ?_⟩
    rw [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm,
      Equiv.swap_apply_left]
    exact h1
  obtain rfl : N = n - 2 := hN.resolve_left h5
  obtain rfl | rfl | rfl : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  · -- the exchange of the two roots
    exact ⟨Equiv.swap 0 1, h0 _, by revert k; decide⟩
  · -- a commutator of two exchanges is a cycle of length three
    exact ⟨_, (h0 (Equiv.swap 0 1)).comm (h0 (Equiv.swap 0 2)), by revert k; decide⟩
  · -- two cycles of length three, and their commutator `(1 2)(3 4)`
    have c1 := (h0 (Equiv.swap 0 2)).comm (h0 (Equiv.swap 0 1))
    have c2 := (h0 (Equiv.swap 0 3)).comm (h0 (Equiv.swap 0 1))
    rw [show (Equiv.swap 0 1)⁻¹ * (Equiv.swap 0 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 2 =
      (cyc 0 1 2 : Equiv.Perm (Fin 4)) by decide] at c1
    rw [show (Equiv.swap 0 1)⁻¹ * (Equiv.swap 0 3)⁻¹ * Equiv.swap 0 1 * Equiv.swap 0 3 =
      (cyc 0 1 3 : Equiv.Perm (Fin 4)) by decide] at c2
    have h := c1.comm c2
    rw [show (cyc 0 1 3)⁻¹ * (cyc 0 1 2)⁻¹ * cyc 0 1 3 * cyc 0 1 2 =
      (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) by decide] at h
    exact ⟨_, h, by revert k; decide⟩

end

/-! ### Step 3. The contradiction -/

theorem mem_base {n : ℕ} (hn : 2 ≤ n) {t : ℂ} : t ∈ Base n ↔ t ∈ B n := ncard_iff hn

theorem zero_mem {n : ℕ} (hn : 2 ≤ n) : (0 : ℂ) ∈ Base n := by
  rw [mem_base hn]
  change (0 : ℂ) ^ (n - 1) ≠ _
  rw [zero_pow (by omega)]
  exact (pow_ne_zero _ (nsub_ne hn)).symm

/-- A list of the `n` roots of `f_t`. -/
theorem list_roots {n : ℕ} (hn : 2 ≤ n) (b : Base n) :
    ∃ r : Fin n → ℂ, Function.Injective r ∧ ∀ x, (fam n b).IsRoot x ↔ ∃ i, r i = x := by
  have h := exists_list (a := co n b) (by rw [gen_co hn]; exact b.2)
  rwa [gen_co hn] at h

/-- By part (c) of `fld.parameter.star` the loops in `L₀` give all permutations. -/
theorem reach_zero {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℂ} (hr : Function.Injective r)
    (hroot : ∀ x, (fam n 0).IsRoot x ↔ ∃ i, r i = x) (v : Equiv.Perm (Fin n)) :
    Reach ⟨0, zero_mem hn⟩ r 0 v := by
  let e : Fin n ≃ {x // (fam n 0).IsRoot x} := Equiv.ofBijective
    (fun i => ⟨r i, (hroot _).2 ⟨i, rfl⟩⟩) ⟨fun i j h => hr (congrArg Subtype.val h),
      fun x => let ⟨i, hi⟩ := (hroot x).1 x.2; ⟨i, Subtype.ext hi⟩⟩
  obtain ⟨γ, hm⟩ := permutation hn ((e.symm.trans v).trans e)
  refine ⟨⟨⟨fun s => ⟨γ s, (mem_base hn).2 (γ s).2⟩, by fun_prop⟩,
    Subtype.ext (show (γ 0 : ℂ) = 0 by rw [γ.source]; rfl),
    Subtype.ext (show (γ 1 : ℂ) = 0 by rw [γ.target]; rfl)⟩, mem_univ _, fun k => ?_⟩
  have := hm (e k)
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
  exact this

/-- Part (a) for `n ≥ 5` or exactly `n - 2` layers. -/
theorem none {n N : ℕ} (hn : 2 ≤ n) (hN : 5 ≤ n ∨ N = n - 2) : ¬ GivesRoot n N := by
  rintro ⟨Y, t, p, T, h, hh⟩
  obtain ⟨y, hy⟩ := surjective T ⟨0, zero_mem hn⟩
  obtain ⟨r, hr, hroot⟩ := list_roots hn (p y)
  have h0 (v) : Reach (p y) r 0 v := by
    rw [hy] at hroot ⊢; exact reach_zero hn hr hroot v
  -- the root `x₀ = h(y)`, and a loop in `L_N` along which it moves
  obtain ⟨k, hk⟩ := (hroot _).1 (hh y)
  obtain ⟨v, ⟨γ, hγ, hm⟩, hv⟩ := reach_moves hn h0 hN k
  -- `h` along the lift of the loop follows `x₀` and returns
  obtain ⟨Γ, hΓ⟩ := lift_loop T y γ hγ
  have back : Moves n (fun s => (γ s : ℂ)) (r k) (r k) :=
    ⟨h.comp Γ.toContinuousMap, by simp [hk], by simp [hk], fun s => by
      have := hh (Γ s); rwa [hΓ] at this⟩
  refine hv (hr (moves_unique hn (γ := γ.map continuous_subtypeVal)
    (fun s => (mem_base hn).1 (γ s).2) (hm k) back))

/-! ### Step 4. Formulas for `n = 2` and `n = 3` -/

/-- One more layer with one root sign `ρ ^ m = g(y)`. -/
abbrev Sign {Y : Type} [TopologicalSpace Y] (m : ℕ) (g : C(Y, ℂ)) : Type :=
  {q : Y × (Fin 1 → ℂ) // ∀ j, q.2 j ^ m = g q.1}

theorem Formula.sign {B : Type} [TopologicalSpace B] {N : ℕ} {Y : Type} {t : TopologicalSpace Y}
    {p : Y → B} (T : Formula B N Y t p) {m : ℕ} (hm : 1 ≤ m) (g : C(Y, ℂ)) :
    Formula B (N + 1) (Sign m g) inferInstance (fun q => p q.1.1) :=
  T.step 1 (fun _ => m) (fun _ => hm) (fun _ => g)

theorem two : GivesRoot 2 1 := by
  let g : C(Base 2, ℂ) := ⟨fun t => 1 - (t : ℂ), by fun_prop⟩
  refine ⟨Sign 2 g, inferInstance, _, Formula.base.sign (by norm_num) g,
    ⟨fun q => 1 + q.1.2 0, by fun_prop⟩, fun q => ?_⟩
  have h : q.1.2 0 ^ 2 = 1 - (q.1.1 : ℂ) := q.2 0
  change (fam 2 (q.1.1 : ℂ)).IsRoot (1 + q.1.2 0)
  rw [root_iff]
  push_cast
  linear_combination h

/-- The calculation for `n = 3`. -/
theorem cardano {t ρ u : ℂ} (h1 : ρ ^ 2 = t ^ 2 - 4) (h2 : u ^ 3 = (-t + ρ) / 2) :
    u ≠ 0 ∧ (fam 3 t).IsRoot (u + 1 / u) := by
  have hprod : (-t + ρ) / 2 * ((-t - ρ) / 2) = 1 := by linear_combination -h1 / 4
  have hu : u ≠ 0 := by
    rintro rfl
    rw [← h2] at hprod
    simp at hprod
  refine ⟨hu, ?_⟩
  have h3 : (1 / u) ^ 3 = (-t - ρ) / 2 := by
    rw [div_pow, one_pow, h2, eq_comm, eq_div_iff (left_ne_zero_of_mul_eq_one hprod), mul_comm]
    exact hprod
  have h4 : u * (1 / u) = 1 := by field_simp
  rw [root_iff]
  push_cast
  linear_combination h2 + h3 + 3 * (u + 1 / u) * h4

/-- The formula with two layers for `n = 3`, as in the statement. Its points are all `(t, ρ, u)` with
`t ∈ B`, `ρ² = t² - 4` and `u³ = (-t + ρ)/2`. -/
theorem three : ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → Base 3)
    (_ : Formula (Base 3) 2 Y inferInstance p) (ρ u h : C(Y, ℂ)),
    (∀ y, ρ y ^ 2 = (p y : ℂ) ^ 2 - 4 ∧ u y ^ 3 = (-(p y : ℂ) + ρ y) / 2 ∧ u y ≠ 0 ∧
      h y = u y + 1 / u y ∧ (fam 3 (p y)).IsRoot (h y)) ∧
    ∀ (t : Base 3) (a c : ℂ), a ^ 2 = (t : ℂ) ^ 2 - 4 → c ^ 3 = (-(t : ℂ) + a) / 2 →
      ∃ y, p y = t ∧ ρ y = a ∧ u y = c := by
  let g₁ : C(Base 3, ℂ) := ⟨fun t => (t : ℂ) ^ 2 - 4, by fun_prop⟩
  let g₂ : C(Sign 2 g₁, ℂ) := ⟨fun q => (-(q.1.1 : ℂ) + q.1.2 0) / 2, by fun_prop⟩
  let ρ : C(Sign 3 g₂, ℂ) := ⟨fun y => y.1.1.1.2 0, by fun_prop⟩
  let u : C(Sign 3 g₂, ℂ) := ⟨fun y => y.1.2 0, by fun_prop⟩
  have h1 (y : Sign 3 g₂) : ρ y ^ 2 = (y.1.1.1.1 : ℂ) ^ 2 - 4 := y.1.1.2 0
  have h2 (y : Sign 3 g₂) : u y ^ 3 = (-(y.1.1.1.1 : ℂ) + ρ y) / 2 := y.2 0
  have hu (y) := cardano (h1 y) (h2 y)
  exact ⟨Sign 3 g₂, inferInstance, _,
    (Formula.base.sign (by norm_num) g₁).sign (by norm_num) g₂, ρ, u,
    ⟨fun y => u y + 1 / u y, u.continuous.add (continuous_const.div u.continuous fun y => (hu y).1)⟩,
    fun y => ⟨h1 y, h2 y, (hu y).1, rfl, (hu y).2⟩,
    fun t a c ha hc => ⟨⟨(⟨(t, fun _ => a), fun _ => ha⟩, fun _ => c), fun _ => hc⟩, rfl, rfl, rfl⟩⟩

/-- `fld.parameter.layers.proof`. Let `n ≥ 2`, and let `B` be the set of the `t` for which
`f_t = xⁿ - nx + t` has `n` different roots. (a) If a formula with `N` layers on `B`, each with
finitely many root signs over arbitrary continuous functions, gives a root for every choice of the
values of the root signs, then `n ≤ 4` and `N ≥ n - 1`. (b) For `n = 2` there is one with one layer,
and for `n = 3` one with two layers, namely `u + 1/u` with `u³ = (-t + ρ)/2` and `ρ² = t² - 4`. -/
theorem main :
    (∀ n N : ℕ, 2 ≤ n → GivesRoot n N → n ≤ 4 ∧ n - 1 ≤ N) ∧
    GivesRoot 2 1 ∧ GivesRoot 3 2 ∧
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : Y → Base 3)
      (_ : Formula (Base 3) 2 Y inferInstance p) (ρ u h : C(Y, ℂ)),
      (∀ y, ρ y ^ 2 = (p y : ℂ) ^ 2 - 4 ∧ u y ^ 3 = (-(p y : ℂ) + ρ y) / 2 ∧ u y ≠ 0 ∧
        h y = u y + 1 / u y ∧ (fam 3 (p y)).IsRoot (h y)) ∧
      ∀ (t : Base 3) (a c : ℂ), a ^ 2 = (t : ℂ) ^ 2 - 4 → c ^ 3 = (-(t : ℂ) + a) / 2 →
        ∃ y, p y = t ∧ ρ y = a ∧ u y = c := by
  refine ⟨fun n N hn h => ?_, two, ?_, three⟩
  · have h5 : n ≤ 4 := by
      by_contra! h5
      exact none hn (Or.inl h5) h
    refine ⟨h5, ?_⟩
    by_contra! hN
    -- a formula with fewer layers becomes one with `n - 2` layers
    have := pad h (n - 2 - N)
    rw [show N + (n - 2 - N) = n - 2 by omega] at this
    exact none hn (Or.inr rfl) this
  · obtain ⟨Y, t, p, T, ρ, u, h, hh, -⟩ := three
    exact ⟨Y, t, p, T, h, fun y => (hh y).2.2.2.2⟩

end Arche.Lessons.Next.N3Radicals.Layers
