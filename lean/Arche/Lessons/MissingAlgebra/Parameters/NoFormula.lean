import Arche.Lessons.MissingAlgebra.Parameters.Loops
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible

/-! # No formula for the roots from degree five on (`fld.parameter.no-formula`) -/

namespace Arche.Lessons.MissingAlgebra.Parameters.NoFormula

open Polynomial Set Topology unitInterval Loops

/-- The spaces `Y_N → B` of a formula with roots: `Y₀ = B`, and
`Y_{i+1} = {(y, ρ) ∈ Y_i × ℂ : ρ^m = g(y)}` for an `m ≥ 1` and a continuous `g : Y_i → ℂ`. -/
inductive Tower (B : Type) [TopologicalSpace B] :
    (N : ℕ) → (Y : Type) → TopologicalSpace Y → (Y → B) → Prop
  | base : Tower B 0 B inferInstance id
  | step {N : ℕ} {Y : Type} {t : TopologicalSpace Y} {p : Y → B} (T : Tower B N Y t p)
      (m : ℕ) (hm : 1 ≤ m) (g : C(Y, ℂ)) :
      Tower B (N + 1) {q : Y × ℂ // q.2 ^ m = g q.1} inferInstance (fun q => p q.1.1)

/-! ### Step 1. A continuous root along a path -/

/-- On an open convex set of parameters where `c` is not zero there is a continuous root. -/
theorem root_interval {m : ℕ} (hm : 1 ≤ m) {c : ℝ → ℂ} (hc : Continuous c) {K : Set ℝ}
    (hK : IsOpen K) (hcon : Convex ℝ K) (h0 : ∀ s ∈ K, c s ≠ 0) {s₀ : ℝ} (hs : s₀ ∈ K) {ρ₀ : ℂ}
    (h : ρ₀ ^ m = c s₀) :
    ∃ ρ : ℝ → ℂ, ContinuousOn ρ K ∧ ρ s₀ = ρ₀ ∧ ∀ s ∈ K, ρ s ^ m = c s := by
  have : ContractibleSpace K := hcon.contractibleSpace ⟨s₀, hs⟩
  have : LocallyPathConnectedSpace K := hK.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    (isCoveringMapOn_npow (𝕜 := ℂ) m (by exact_mod_cast (by omega : m ≠ 0))).existsUnique_continuousMap_lifts
      (⟨fun s : K => c s, by fun_prop⟩ : C(K, ℂ)) (a₀ := ⟨s₀, hs⟩) (e₀ := ρ₀) h
      fun s => h0 s s.2
  classical
  refine ⟨fun s => if hs : s ∈ K then F ⟨s, hs⟩ else 0, ?_, by simp [hs, hF0], fun s hs => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    ext s; simp
  · simpa [hs] using congrFun hF ⟨s, hs⟩

theorem root_line {m : ℕ} (hm : 1 ≤ m) {c : ℝ → ℂ} (hc : Continuous c) {ρ₀ : ℂ}
    (h : ρ₀ ^ m = c 0) : ∃ ρ : ℝ → ℂ, Continuous ρ ∧ ρ 0 = ρ₀ ∧ ∀ s, ρ s ^ m = c s := by
  have hm0 : m ≠ 0 := by omega
  -- the intervals of the set where `c` is not zero
  let S : Set ℝ := {s | c s ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun hc continuous_const
  have key : ∀ K : Set ℝ, ∃ ρ : ℝ → ℂ, (∃ s ∈ S, K = connectedComponentIn S s) →
      ContinuousOn ρ K ∧ (0 ∈ K → ρ 0 = ρ₀) ∧ ∀ s ∈ K, ρ s ^ m = c s := by
    intro K
    by_cases hK : ∃ s ∈ S, K = connectedComponentIn S s
    · obtain ⟨s, hs, rfl⟩ := hK
      have ho : IsOpen (connectedComponentIn S s) := hS.connectedComponentIn
      have hv : Convex ℝ (connectedComponentIn S s) :=
        isPreconnected_connectedComponentIn.ordConnected.convex
      have hn : ∀ x ∈ connectedComponentIn S s, c x ≠ 0 := fun x hx =>
        connectedComponentIn_subset S s hx
      by_cases h0 : (0 : ℝ) ∈ connectedComponentIn S s
      · obtain ⟨ρ, h1, h2, h3⟩ := root_interval hm hc ho hv hn h0 h
        exact ⟨ρ, fun _ => ⟨h1, fun _ => h2, h3⟩⟩
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c s) hm
        obtain ⟨ρ, h1, h2, h3⟩ :=
          root_interval hm hc ho hv hn (mem_connectedComponentIn hs) hz
        exact ⟨ρ, fun _ => ⟨h1, fun h => absurd h h0, h3⟩⟩
    · exact ⟨0, fun h => absurd h hK⟩
  choose R hR using key
  let ρ : ℝ → ℂ := fun s => if s ∈ S then R (connectedComponentIn S s) s else 0
  have hpow : ∀ s, ρ s ^ m = c s := fun s => by
    by_cases hs : s ∈ S
    · simp only [ρ, hs, ite_true]
      exact (hR _ ⟨s, hs, rfl⟩).2.2 s (mem_connectedComponentIn hs)
    · have : c s = 0 := not_not.1 hs
      simp [ρ, hs, this, hm0]
  refine ⟨ρ, continuous_iff_continuousAt.2 fun s => ?_, ?_, hpow⟩
  · by_cases hs : s ∈ S
    · -- inside one of the intervals
      have hn := hS.connectedComponentIn.mem_nhds (mem_connectedComponentIn hs)
      refine ((hR _ ⟨s, hs, rfl⟩).1.continuousAt hn).congr ?_
      filter_upwards [hn] with x hx
      have hx' : x ∈ S := connectedComponentIn_subset S s hx
      simp only [ρ, hx', ite_true, connectedComponentIn_eq hx]
    · -- at a zero of `c`, because `|ρ|ᵐ = |c|`
      have h0 : c s = 0 := not_not.1 hs
      have hρ : ρ s = 0 := by simp [ρ, hs]
      have hnorm : ∀ x, ‖ρ x‖ = ‖c x‖ ^ ((m : ℝ)⁻¹) := fun x => by
        rw [← hpow x, norm_pow, Real.pow_rpow_inv_natCast (norm_nonneg _) hm0]
      rw [ContinuousAt, hρ, tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hnorm]
      have : Continuous fun x => ‖c x‖ ^ ((m : ℝ)⁻¹) :=
        hc.norm.rpow_const fun _ => Or.inr (by positivity)
      have h := this.tendsto s
      rwa [h0, norm_zero, Real.zero_rpow (by positivity)] at h
  · by_cases hs : (0 : ℝ) ∈ S
    · simp only [ρ, hs, ite_true]
      exact (hR _ ⟨0, hs, rfl⟩).2.1 (mem_connectedComponentIn hs)
    · have h0 : c 0 = 0 := not_not.1 hs
      rw [h0] at h
      simp [ρ, hs, pow_eq_zero_iff hm0 |>.1 h]

theorem root_path {m : ℕ} (hm : 1 ≤ m) (c : C(I, ℂ)) {ρ₀ : ℂ} (h : ρ₀ ^ m = c 0) :
    ∃ ρ : C(I, ℂ), ρ 0 = ρ₀ ∧ ∀ s, ρ s ^ m = c s := by
  obtain ⟨ρ, h1, h2, h3⟩ := root_line hm (c := IccExtend zero_le_one c)
    (c.continuous.Icc_extend') (ρ₀ := ρ₀) (by rw [h]; simp)
  exact ⟨⟨fun s => ρ s, by fun_prop⟩, by simpa using h2, fun s => by simp [h3]⟩

/-! ### Step 2. Iterated commutators of loops -/

/-- `α` followed by `β`, then `α` backwards and `β` backwards. -/
noncomputable def comm {X : Type*} [TopologicalSpace X] {x : X} (α β : Path x x) : Path x x :=
  ((α.trans β).trans α.symm).trans β.symm

/-- `L₀` consists of all loops at `x`, and `L_{i+1}` of the commutators of the loops in `L_i`. -/
def L {X : Type*} [TopologicalSpace X] (x : X) : ℕ → Set (Path x x)
  | 0 => univ
  | i + 1 => {γ | ∃ α ∈ L x i, ∃ β ∈ L x i, γ = comm α β}

section
variable {Y : Type*} [TopologicalSpace Y] {m : ℕ} {g : C(Y, ℂ)}

/-- A path in `Y` and a root of `g` along it are a path in the next space. -/
def pair {y z : Y} (δ : Path y z) (ρ : C(I, ℂ)) (h : ∀ s, ρ s ^ m = g (δ s)) {u v : ℂ}
    (hu : u ^ m = g y) (hv : v ^ m = g z) (h0 : ρ 0 = u) (h1 : ρ 1 = v) :
    Path (⟨(y, u), hu⟩ : {q : Y × ℂ // q.2 ^ m = g q.1}) ⟨(z, v), hv⟩ where
  toFun s := ⟨(δ s, ρ s), h s⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Prod.ext δ.source h0)
  target' := Subtype.ext (Prod.ext δ.target h1)

/-- The root along `αβᾱβ̄` which begins with `ρ₀` returns to `ρ₀`. -/
theorem lift_comm (hm : 1 ≤ m) {y : Y} {ρ₀ : ℂ} (h : ρ₀ ^ m = g y) (α β : Path y y) :
    ∃ Γ : Path (⟨(y, ρ₀), h⟩ : {q : Y × ℂ // q.2 ^ m = g q.1}) ⟨(y, ρ₀), h⟩,
      ∀ s, (Γ s).1.1 = comm α β s := by
  -- the last value of a root along a loop is `ω ρ₀` with `ω ^ m = 1`
  have key (δ : Path y y) : ∃ (ρ : C(I, ℂ)) (ω : ℂ), ρ 0 = ρ₀ ∧ ρ 1 = ω * ρ₀ ∧ ω ^ m = 1 ∧
      ∀ s, ρ s ^ m = g (δ s) := by
    obtain ⟨ρ, h0, hρ⟩ := root_path hm (g.comp δ.toContinuousMap) (ρ₀ := ρ₀) (by simpa using h)
    have h1 : ρ 1 ^ m = ρ₀ ^ m := by rw [hρ, h]; simp
    by_cases hz : ρ₀ = 0
    · subst hz
      rw [zero_pow (by omega), pow_eq_zero_iff (by omega)] at h1
      exact ⟨ρ, 1, h0, by simp [h1], one_pow m, hρ⟩
    · exact ⟨ρ, ρ 1 / ρ₀, h0, by field_simp, by
        rw [div_pow, h1, div_self (pow_ne_zero _ hz)], hρ⟩
  obtain ⟨ρα, a, a0, a1, ha, hα⟩ := key α
  obtain ⟨ρβ, b, b0, b1, hb, hβ⟩ := key β
  have e1 : (a * ρ₀) ^ m = g y := by rw [mul_pow, ha, one_mul, h]
  have e2 : (a * b * ρ₀) ^ m = g y := by rw [mul_pow, mul_pow, ha, hb, one_mul, one_mul, h]
  have e3 : (b * ρ₀) ^ m = g y := by rw [mul_pow, hb, one_mul, h]
  -- the four roots, one after the other
  let P1 := pair α ρα hα h e1 a0 a1
  let P2 := pair β ⟨fun s => a * ρβ s, by fun_prop⟩ (fun s => by simp [mul_pow, ha, hβ]) e1 e2
    (by simp [b0]) (by simp [b1, mul_assoc])
  let P3 := pair α ⟨fun s => b * ρα s, by fun_prop⟩ (fun s => by simp [mul_pow, hb, hα]) e3 e2
    (by simp [a0]) (by simp [a1]; ring)
  let P4 := pair β ρβ hβ h e3 b0 b1
  refine ⟨((P1.trans P2).trans P3.symm).trans P4.symm, fun s => ?_⟩
  simp only [comm, Path.trans_apply, Path.symm_apply]
  split_ifs <;> rfl

end

/-- A loop in `L_N` has, for every point over its base point, a lift that begins and ends there. -/
theorem lift_loop {B : Type} [TopologicalSpace B] {N : ℕ} {Y : Type} {t : TopologicalSpace Y}
    {p : Y → B} (T : Tower B N Y t p) :
    ∀ (y : Y), ∀ γ ∈ L (p y) N, ∃ Γ : Path y y, ∀ s, p (Γ s) = γ s := by
  induction T with
  | base => exact fun y γ _ => ⟨γ, fun s => rfl⟩
  | @step N Y t p T m hm g ih =>
    rintro ⟨⟨y, ρ₀⟩, h⟩ _ ⟨α, hα, β, hβ, rfl⟩
    obtain ⟨α', hα'⟩ := ih y α hα
    obtain ⟨β', hβ'⟩ := ih y β hβ
    obtain ⟨Γ, hΓ⟩ := lift_comm hm h α' β'
    refine ⟨Γ, fun s => ?_⟩
    change p (Γ s).1.1 = _
    rw [hΓ]
    simp only [comm, Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp [hα', hβ']

/-- Over every point of `B` there is a point of `Y_N`. -/
theorem tower_surjective {B : Type} [TopologicalSpace B] {N : ℕ} {Y : Type}
    {t : TopologicalSpace Y} {p : Y → B} (T : Tower B N Y t p) : Function.Surjective p := by
  induction T with
  | base => exact Function.surjective_id
  | @step N Y t p T m hm g ih =>
    intro b
    obtain ⟨y, rfl⟩ := ih b
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (g y) hm
    exact ⟨⟨(y, z), hz⟩, rfl⟩

/-! ### Step 3. Three-cycles are commutators -/

/-- The cycle `a ↦ b ↦ c ↦ a`. -/
def cyc {α : Type*} [DecidableEq α] (a b c : α) : Equiv.Perm α :=
  Equiv.swap a b * Equiv.swap b c

theorem cyc_inv {α : Type*} [DecidableEq α] (a b c : α) : (cyc a b c)⁻¹ = cyc c b a := by
  rw [cyc, cyc, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_comm b c,
    Equiv.swap_comm a b]

/-- With `σ = (a b d)` and `τ = (a c e)` one has `στσ⁻¹ = (b c e)` and `στσ⁻¹τ⁻¹ = (a b c)`. -/
theorem three_cycle {α : Type*} [DecidableEq α] {a b c d e : α} (h : [a, b, c, d, e].Nodup) :
    cyc a b c = cyc a b d * cyc a c e * (cyc a b d)⁻¹ * (cyc a c e)⁻¹ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10, -⟩ := h
  have sa : cyc a b d a = b := by
    rw [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_left]
  have sc : cyc a b d c = c := by
    rw [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm h5) h8,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h2) (Ne.symm h5)]
  have se : cyc a b d e = e := by
    rw [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm h7) (Ne.symm h10),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h4) (Ne.symm h7)]
  have hconj : cyc a b d * cyc a c e * (cyc a b d)⁻¹ = cyc b c e := by
    generalize cyc a b d = g at sa sc se
    have e1 := Equiv.swap_apply_apply g a c
    have e2 := Equiv.swap_apply_apply g c e
    rw [sa, sc] at e1
    rw [sc, se] at e2
    rw [cyc, cyc, show g * (Equiv.swap a c * Equiv.swap c e) * g⁻¹ =
      (g * Equiv.swap a c * g⁻¹) * (g * Equiv.swap c e * g⁻¹) by group, ← e1, ← e2]
  have hs : Equiv.swap b c * Equiv.swap a c * Equiv.swap b c = Equiv.swap a b := by
    have := Equiv.swap_apply_apply (Equiv.swap b c) a c
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right, Equiv.swap_inv] at this
    exact this.symm
  rw [hconj, cyc_inv, cyc, cyc, cyc, ← hs, Equiv.swap_comm c a, Equiv.swap_comm e c]
  simp only [mul_assoc, Equiv.swap_mul_self, mul_one, Equiv.swap_mul_self_mul]

/-! ### Step 4. A loop that moves a root -/

section
variable {n : ℕ} {P : MvPolynomial (Fin n) ℂ}

theorem moves_trans {a b c : Base P} {α : Path a b} {β : Path b c} {x y z : ℂ}
    (h : Moves α x y) (h' : Moves β y z) : Moves (α.trans β) x z := by
  obtain ⟨ξ, h0, h1, hξ⟩ := h
  obtain ⟨η, k0, k1, hη⟩ := h'
  let X : Path x y := ⟨ξ, h0, h1⟩
  let Z : Path y z := ⟨η, k0, k1⟩
  refine ⟨(X.trans Z).toContinuousMap, (X.trans Z).source, (X.trans Z).target, fun s => ?_⟩
  change (gen (α.trans β s).1).IsRoot ((X.trans Z) s)
  simp only [Path.trans_apply]
  split_ifs
  · exact hξ _
  · exact hη _

theorem moves_symm {a b : Base P} {α : Path a b} {x y : ℂ} (h : Moves α x y) :
    Moves α.symm y x := by
  obtain ⟨ξ, h0, h1, hξ⟩ := h
  let X : Path x y := ⟨ξ, h0, h1⟩
  exact ⟨X.symm.toContinuousMap, X.symm.source, X.symm.target, fun s => hξ _⟩

/-- The roots of `f_a`. -/
abbrev Rts (a : Base P) := {x : ℂ // (gen a.1).IsRoot x}

/-- If `α` and `β` move the roots by `πα` and `πβ`, then `αβᾱβ̄` moves them by
`πβ⁻¹ πα⁻¹ πβ πα`. -/
theorem comm_moves {a : Base P} {α β : Path a a} {πα πβ : Equiv.Perm (Rts a)}
    (hα : ∀ x : Rts a, Moves α x (πα x)) (hβ : ∀ x : Rts a, Moves β x (πβ x)) (x : Rts a) :
    Moves (comm α β) x ((πβ⁻¹ * πα⁻¹ * πβ * πα) x) := by
  refine moves_trans (moves_trans (moves_trans (hα x) (hβ _)) (moves_symm
    (x := (πα⁻¹ (πβ (πα x))).1) ?_)) (moves_symm ?_)
  · simpa using hα (πα⁻¹ (πβ (πα x)))
  · simpa using hβ (πβ⁻¹ (πα⁻¹ (πβ (πα x))))

theorem card_rts (a : Base P) : Nat.card (Rts a) = n := a.2.2

/-- Two more points beside three given ones. -/
theorem two_more {α : Type*} [Finite α] (h : 5 ≤ Nat.card α) (a b c : α) :
    ∃ d e : α, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  have ex (s : Finset α) (hs : s.card < 5) : ∃ x, x ∉ s := by
    by_contra! hx
    have := Finset.card_le_card (fun x _ => hx x : (Finset.univ : Finset α) ⊆ s)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨d, hd⟩ := ex {a, b, c} (Finset.card_le_three.trans_lt (by norm_num))
  obtain ⟨e, he⟩ := ex {a, b, c, d} (Finset.card_le_four.trans_lt (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd he
  exact ⟨d, e, hd.1, hd.2.1, hd.2.2, he.1, he.2.1, he.2.2.1, he.2.2.2⟩

open Classical in
theorem loop_cycle (hn : 5 ≤ n) (a₀ : Base P) (i : ℕ) :
    ∀ a b c : Rts a₀, a ≠ b → a ≠ c → b ≠ c →
      ∃ γ ∈ L a₀ i, ∀ x : Rts a₀, Moves γ x (cyc a b c x) := by
  induction i with
  | zero =>
    intro a b c _ _ _
    obtain ⟨γ, hγ⟩ := permutation P a₀ (cyc a b c)
    exact ⟨γ, mem_univ _, hγ⟩
  | succ i ih =>
    intro a b c hab hac hbc
    have hcard : 5 ≤ Nat.card (Rts a₀) := by rw [card_rts]; exact hn
    have : Finite (Rts a₀) := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨d, e, h1, h2, h3, h4, h5, h6, h7⟩ := two_more hcard a b c
    -- `πβ = σ⁻¹` and `πα = τ⁻¹` with `σ = (a b d)` and `τ = (a c e)`
    obtain ⟨β, hβL, hβ⟩ := ih d b a h2 h1 hab.symm
    obtain ⟨α, hαL, hα⟩ := ih e c a h6 h4 hac.symm
    refine ⟨comm α β, ⟨α, hαL, β, hβL, rfl⟩, fun x => ?_⟩
    have h := comm_moves hα hβ x
    rwa [← cyc_inv a b d, ← cyc_inv a c e, inv_inv, inv_inv, ← three_cycle (by
      simp [hab, hac, hbc, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm])] at h

end

/-! ### Step 5. The contradiction -/

/-- `fld.parameter.no-formula.proof`. For `n ≥ 5` and `P ≠ 0` there is no formula with roots on
`B`: there are no spaces `Y₀ = B, …, Y_N`, each given by a root `ρ^m = g(y)` of an arbitrary
continuous function on the previous one, with a continuous `h : Y_N → ℂ` such that `h(y)` is a root
of `f_a` for every `a ∈ B` and every point `y` over `a`. -/
theorem noFormula {n : ℕ} (hn : 5 ≤ n) (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    ¬ ∃ (N : ℕ) (Y : Type) (t : TopologicalSpace Y) (p : Y → Base P) (_ : Tower (Base P) N Y t p)
      (h : C(Y, ℂ)), ∀ y, (gen (p y).1).IsRoot (h y) := by
  rintro ⟨N, Y, t, p, T, h, hh⟩
  obtain ⟨⟨-, ⟨a₀, ha₀⟩, -⟩, -⟩ := loops (by omega) P hP
  obtain ⟨y, hy⟩ := tower_surjective T ⟨a₀, ha₀⟩
  -- a loop in `L_N` along which `x₀ = h(y)` moves to another root `x₁`
  let x₀ : Rts (p y) := ⟨h y, hh y⟩
  have hcard : 5 ≤ Nat.card (Rts (p y)) := by rw [card_rts]; exact hn
  have : Finite (Rts (p y)) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨x₁, x₂, h1, -, -, h2, -, -, h3⟩ := two_more hcard x₀ x₀ x₀
  classical
  obtain ⟨γ, hγ, hmove⟩ := loop_cycle hn (p y) N x₀ x₁ x₂ h1.symm h2.symm h3.symm
  have hx : cyc x₀ x₁ x₂ x₀ = x₁ := by
    rw [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm,
      Equiv.swap_apply_left]
  obtain ⟨ξ, ξ0, ξ1, hξ⟩ := hmove x₀
  rw [hx] at ξ1
  -- its lift to `Y_N` begins and ends in `y`, and `h` along it is the path of the root `x₀`
  obtain ⟨Γ, hΓ⟩ := lift_loop T y γ hγ
  have hu := (follow P γ.toContinuousMap (x := h y)
    (by change (gen (γ 0).1).IsRoot _; rw [γ.source]; exact hh y)).unique
    (y₁ := ξ) (y₂ := h.comp Γ.toContinuousMap) ⟨ξ0, hξ⟩
    ⟨by simp, fun s => by have := hh (Γ s); rw [hΓ] at this; exact this⟩
  have : (x₁ : ℂ) = h y := by rw [← ξ1, hu]; simp
  exact h1 (Subtype.ext this)

end Arche.Lessons.MissingAlgebra.Parameters.NoFormula
