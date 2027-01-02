import Mathlib
import Arche.Lessons.Permutations.Cycles
import Arche.Lessons.CertFour.PermCycles.Shared

namespace Arche.Lessons.CertFour.PermCycles.Transpositions

open Equiv Equiv.Perm Shared

variable {X : Type*} [DecidableEq X]

/-- `(a₀ a_{k-1}) ⋯ (a₀ a₂)(a₀ a₁)`, a product of `k - 1` factors; the last one acts first. -/
def star (a : ℕ → X) (k : ℕ) : List (Perm X) :=
  (List.range (k - 1)).reverse.map fun i => swap (a 0) (a (i + 1))

/-- `(a₀ a₁)(a₁ a₂) ⋯ (a_{k-2} a_{k-1})`, a product of `k - 1` factors. -/
def chain (a : ℕ → X) (k : ℕ) : List (Perm X) :=
  (List.range (k - 1)).map fun i => swap (a i) (a (i + 1))

theorem star_length (a : ℕ → X) (k : ℕ) : (star a k).length = k - 1 := by simp [star]
theorem chain_length (a : ℕ → X) (k : ℕ) : (chain a k).length = k - 1 := by simp [chain]

theorem star_swaps {a : ℕ → X} {k : ℕ} (ha : Set.InjOn a (Set.Iio k)) :
    ∀ τ ∈ star a k, τ.IsSwap := by
  intro τ hτ
  simp only [star, List.mem_map, List.mem_reverse, List.mem_range] at hτ
  obtain ⟨i, hi, rfl⟩ := hτ
  refine swap_isSwap_iff.mpr fun e => ?_
  have := ha (show (0 : ℕ) < k by omega) (show i + 1 < k by omega) e
  omega

theorem chain_swaps {a : ℕ → X} {k : ℕ} (ha : Set.InjOn a (Set.Iio k)) :
    ∀ τ ∈ chain a k, τ.IsSwap := by
  intro τ hτ
  simp only [chain, List.mem_map, List.mem_range] at hτ
  obtain ⟨i, hi, rfl⟩ := hτ
  refine swap_isSwap_iff.mpr fun e => ?_
  have := ha (show i < k by omega) (show i + 1 < k by omega) e
  omega

/-- What both proofs show about a cycle with `k ≥ 2` distinct entries. -/
def Formulas (k : ℕ) (a : ℕ → X) : Prop :=
  ∀ c : Perm X, Spells k a c → c = (star a k).prod ∧ c = (chain a k).prod

omit [DecidableEq X] in
/-- A product of permutations that all fix a point fixes it. -/
theorem prod_fixes (L : List (Perm X)) (x : X) (h : ∀ c ∈ L, c x = x) : L.prod x = x := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.prod_cons, Perm.mul_apply, ih fun d hd => h d (List.mem_cons_of_mem _ hd),
      h c List.mem_cons_self]

section FollowEachPoint

variable {a : ℕ → X} {k : ℕ}

omit [DecidableEq X] in
private theorem ne_of (ha : Set.InjOn a (Set.Iio k)) {i j : ℕ} (hi : i < k) (hj : j < k)
    (h : i ≠ j) : a i ≠ a j := fun e => h (ha hi hj e)

/-- Cut the star at the factor `(a₀ a_{p+1})`. -/
private theorem star_cut (a : ℕ → X) (p q : ℕ) :
    star a (p + 1 + q + 1) =
      ((List.range q).reverse.map fun i => swap (a 0) (a (p + 1 + i + 1))) ++
        swap (a 0) (a (p + 1)) :: star a (p + 1) := by
  simp [star, List.range_add, List.range_succ, List.map_reverse, Function.comp_def]

private theorem chain_cut (a : ℕ → X) (p q : ℕ) :
    chain a (p + 1 + q + 1) =
      chain a (p + 1) ++ swap (a p) (a (p + 1)) ::
        ((List.range q).map fun i => swap (a (p + 1 + i)) (a (p + 1 + i + 1))) := by
  simp [chain, List.range_add, List.range_succ, Function.comp_def]

/-- The first formula, one point at a time. -/
private theorem star_spells (ha : Set.InjOn a (Set.Iio k)) (hk : 2 ≤ k) :
    Spells k a (star a k).prod := by
  -- `(a₀ a_{p+1})` sends `a_{p+1}` to `a₀`, and the factors to its right fix `a_{p+1}`
  have right (p : ℕ) (hp : p + 1 < k) : (star a (p + 1)).prod (a (p + 1)) = a (p + 1) := by
    apply prod_fixes
    intro c hc
    simp only [star, List.mem_map, List.mem_reverse, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact swap_apply_of_ne_of_ne (ne_of ha hp (by omega) (by omega))
      (ne_of ha hp (by omega) (by omega))
  have left (p q : ℕ) (hk : k = p + 1 + q + 1) (j : ℕ) (hj : 0 < j) (hj' : j ≤ p + 1) :
      ((List.range q).reverse.map fun i => swap (a 0) (a (p + 1 + i + 1))).prod (a j) = a j := by
    apply prod_fixes
    intro c hc
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact swap_apply_of_ne_of_ne (ne_of ha (by omega) (by omega) (by omega))
      (ne_of ha (by omega) (by omega) (by omega))
  constructor
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · -- `a₀` goes to `a₁`, which the other factors fix
      obtain ⟨q, rfl⟩ : ∃ q, k = 0 + 1 + q + 1 := ⟨k - 2, by omega⟩
      rw [star_cut, List.prod_append, List.prod_cons, Perm.mul_apply, Perm.mul_apply]
      have e : (star a (0 + 1)).prod (a 0) = a 0 := rfl
      rw [e, swap_apply_left, left 0 q rfl 1 one_pos le_rfl, Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      by_cases last : p + 2 = k
      · -- the last point is moved only by the factor applied last
        subst last
        have cut : star a (p + 2) = swap (a 0) (a (p + 1)) :: star a (p + 1) := by
          simpa using star_cut a p 0
        rw [cut, List.prod_cons, Perm.mul_apply, right p hi, swap_apply_right, Nat.mod_self]
      · obtain ⟨q, rfl⟩ : ∃ q, k = (p + 1) + 1 + q + 1 := ⟨k - p - 3, by omega⟩
        have cut : star a (p + 1 + 1) = swap (a 0) (a (p + 1)) :: star a (p + 1) := by
          simpa using star_cut a p 0
        rw [star_cut, cut, List.prod_append, List.prod_cons, List.prod_cons, Perm.mul_apply,
          Perm.mul_apply, Perm.mul_apply, right p hi, swap_apply_right, swap_apply_left,
          left (p + 1) q rfl (p + 1 + 1) (by omega) le_rfl, Nat.mod_eq_of_lt (by omega)]
  · intro x hx
    apply prod_fixes
    intro c hc
    simp only [star, List.mem_map, List.mem_reverse, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact swap_apply_of_ne_of_ne (hx 0 (by omega)).symm (hx (i + 1) (by omega)).symm

/-- The second formula, one point at a time. -/
private theorem chain_spells (ha : Set.InjOn a (Set.Iio k)) (hk : 2 ≤ k) :
    Spells k a (chain a k).prod := by
  -- the last point is carried down to `a₀`
  have down (p : ℕ) (hp : p < k) : (chain a (p + 1)).prod (a p) = a 0 := by
    induction p with
    | zero => rfl
    | succ p ih =>
      have cut : chain a (p + 1 + 1) = chain a (p + 1) ++ [swap (a p) (a (p + 1))] := by
        simpa using chain_cut a p 0
      rw [cut, List.prod_append, List.prod_singleton, Perm.mul_apply, swap_apply_right,
        ih (by omega)]
  constructor
  · intro i hi
    by_cases last : i + 1 = k
    · subst last
      rw [down i hi, Nat.mod_self]
    · obtain ⟨q, rfl⟩ : ∃ q, k = i + 1 + q + 1 := ⟨k - i - 2, by omega⟩
      have r : ((List.range q).map fun j =>
          swap (a (i + 1 + j)) (a (i + 1 + j + 1))).prod (a i) = a i := by
        apply prod_fixes
        intro c hc
        simp only [List.mem_map, List.mem_range] at hc
        obtain ⟨j, hj, rfl⟩ := hc
        exact swap_apply_of_ne_of_ne (ne_of ha hi (by omega) (by omega))
          (ne_of ha hi (by omega) (by omega))
      have l : (chain a (i + 1)).prod (a (i + 1)) = a (i + 1) := by
        apply prod_fixes
        intro c hc
        simp only [chain, List.mem_map, List.mem_range] at hc
        obtain ⟨j, hj, rfl⟩ := hc
        exact swap_apply_of_ne_of_ne (ne_of ha (by omega) (by omega) (by omega))
          (ne_of ha (by omega) (by omega) (by omega))
      rw [chain_cut, List.prod_append, List.prod_cons, Perm.mul_apply, Perm.mul_apply, r,
        swap_apply_left, l, Nat.mod_eq_of_lt (by omega)]
  · intro x hx
    apply prod_fixes
    intro c hc
    simp only [chain, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact swap_apply_of_ne_of_ne (hx i (by omega)).symm (hx (i + 1) (by omega)).symm

end FollowEachPoint

/-- Every permutation is a product of transpositions, one fewer than its length for each cycle. -/
theorem exists_factorisation [Fintype X] (σ : Perm X) :
    ∃ L : List (Perm X), (∀ τ ∈ L, τ.IsSwap) ∧ L.prod = σ ∧ L.length = weight σ := by
  obtain ⟨cs, orbits, hp, hc, hd⟩ :=
    Arche.Lessons.Permutations.Cycles.cyclesDecompositionFromOrbitFactors σ
  clear orbits
  subst hp
  induction cs with
  | nil => exact ⟨[], by simp, rfl, by simp [weight_one]⟩
  | cons c cs ih =>
    obtain ⟨d, hd'⟩ := List.pairwise_cons.mp hd
    obtain ⟨L, sw, pr, len⟩ := ih (fun e he => hc e (List.mem_cons_of_mem _ he)) hd'
    have cyc := hc c List.mem_cons_self
    obtain ⟨x, hx, _⟩ := id cyc
    -- write the cycle with its entries and replace it by the first formula
    have word : (c.toList x).formPerm = c := (formPerm_toList c x).trans (cyc.cycleOf_eq hx)
    let l := c.toList x
    have nd : l.Nodup := nodup_toList c x
    let k := l.length
    let a : ℕ → X := fun i => l.getD i x
    have ha : Set.InjOn a (Set.Iio k) := by
      intro i hi j hj e
      have hi : i < l.length := hi
      have hj : j < l.length := hj
      simp only [a, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
      exact (nd.getElem_inj_iff).mp e
    have entries : (List.range k).map a = l := by
      apply List.ext_getElem (by simp [k])
      intro i h1 h2
      simp [a, h2]
    have two : 2 ≤ k := by
      have := two_le_length_toList_iff_mem_supportFinset.mpr (mem_supportFinset_iff.mpr hx)
      exact this
    have sp : Spells k a c := by
      have := spells_formPerm ha
      rwa [entries, word] at this
    have eq : c = (star a k).prod := sp.unique (star_spells ha two)
    have wt : weight c = k - 1 := by
      rw [← word]; exact weight_formPerm nd
    refine ⟨star a k ++ L, ?_, ?_, ?_⟩
    · intro τ hτ
      rcases List.mem_append.mp hτ with h | h
      · exact star_swaps ha τ h
      · exact sw τ h
    · rw [List.prod_append, ← eq, pr, List.prod_cons]
    · rw [List.length_append, star_length, len, List.prod_cons,
        weight_mul (disjoint_prod_right _ d), wt]

/-- Source: grp.permutations.cycle-as-transpositions.proof-follow-each-point. -/
theorem followEachPoint {n : ℕ} :
    (∀ (k : ℕ) (a : ℕ → Fin n), 2 ≤ k → Set.InjOn a (Set.Iio k) →
      (∃ c, Spells k a c) ∧
      (∀ c, Spells k a c → c = (star a k).prod ∧ c = (chain a k).prod) ∧
      ((star a k).length = k - 1 ∧ ∀ τ ∈ star a k, τ.IsSwap) ∧
      ((chain a k).length = k - 1 ∧ ∀ τ ∈ chain a k, τ.IsSwap)) ∧
    (1 ≤ n →
      (∀ σ : Perm (Fin n),
        numCycles σ ≤ n ∧ (σ.cycleType.map (· - 1)).sum = n - numCycles σ ∧
        ∃ L : List (Perm (Fin n)), (∀ τ ∈ L, τ.IsSwap) ∧ L.prod = σ ∧
          L.length = n - numCycles σ) ∧
      n - numCycles (1 : Perm (Fin n)) = 0) ∧
    ∀ h : 2 ≤ n, (swap ⟨0, by omega⟩ ⟨1, by omega⟩ : Perm (Fin n)).IsSwap ∧
      (1 : Perm (Fin n)) = swap ⟨0, by omega⟩ ⟨1, by omega⟩ * swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  refine ⟨fun k a hk ha => ⟨⟨_, spells_formPerm ha⟩, fun c hc =>
      ⟨hc.unique (star_spells ha hk), hc.unique (chain_spells ha hk)⟩,
      ⟨star_length a k, star_swaps ha⟩, chain_length a k, chain_swaps ha⟩, fun _ => ⟨fun σ => ?_, ?_⟩,
      fun h => ⟨swap_isSwap_iff.mpr (by simp), (swap_mul_self _ _).symm⟩⟩
  · have total := numCycles_add_weight σ
    rw [Fintype.card_fin] at total
    obtain ⟨L, sw, pr, len⟩ := exists_factorisation σ
    exact ⟨by omega, by change weight σ = _; omega, L, sw, pr, by omega⟩
  · have total := numCycles_add_weight (1 : Perm (Fin n))
    rw [weight_one, Fintype.card_fin] at total
    omega

section PeelOff

variable {a : ℕ → X}

/-- `(a₀ … a_k) = (a₀ a_k)(a₀ … a_{k-1})`. -/
private theorem insert_left {k : ℕ} (hk : 2 ≤ k) (ha : Set.InjOn a (Set.Iio (k + 1))) {c : Perm X}
    (hc : Spells k a c) : Spells (k + 1) a (swap (a 0) (a k) * c) := by
  constructor
  · intro i hi
    rw [Perm.mul_apply]
    rcases Nat.lt_trichotomy (i + 1) k with h | h | h
    · rw [hc.1 i (by omega), Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
      exact swap_apply_of_ne_of_ne (ne_of ha (by omega) (by omega) (by omega))
        (ne_of ha (by omega) (by omega) (by omega))
    · rw [hc.1 i (by omega), h, Nat.mod_self, swap_apply_left, Nat.mod_eq_of_lt (by omega)]
    · obtain rfl : i = k := by omega
      rw [hc.2 (a i) fun j hj => ne_of ha (by omega) (by omega) (by omega), swap_apply_right,
        Nat.mod_self]
  · intro x hx
    rw [Perm.mul_apply, hc.2 x fun i hi => hx i (by omega)]
    exact swap_apply_of_ne_of_ne (hx 0 (by omega)).symm (hx k (by omega)).symm

/-- `(a₀ … a_k) = (a₀ … a_{k-1})(a_{k-1} a_k)`. -/
private theorem insert_right {k : ℕ} (hk : 1 ≤ k) (ha : Set.InjOn a (Set.Iio (k + 1))) {c : Perm X}
    (hc : Spells k a c) : Spells (k + 1) a (c * swap (a (k - 1)) (a k)) := by
  constructor
  · intro i hi
    rw [Perm.mul_apply]
    rcases Nat.lt_trichotomy (i + 1) k with h | h | h
    · rw [swap_apply_of_ne_of_ne (ne_of ha (by omega) (by omega) (by omega))
        (ne_of ha (by omega) (by omega) (by omega)), hc.1 i (by omega), Nat.mod_eq_of_lt h,
        Nat.mod_eq_of_lt (by omega)]
    · obtain rfl : i = k - 1 := by omega
      rw [swap_apply_left, hc.2 (a k) fun j hj => ne_of ha (by omega) (by omega) (by omega),
        Nat.mod_eq_of_lt (by omega), h]
    · obtain rfl : i = k := by omega
      rw [swap_apply_right, hc.1 (i - 1) (by omega), Nat.sub_add_cancel hk, Nat.mod_self,
        Nat.mod_self]
  · intro x hx
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (hx (k - 1) (by omega)).symm (hx k (by omega)).symm]
    exact hc.2 x fun i hi => hx i (by omega)

/-- Source: grp.permutations.cycle-as-transpositions.proof-peel-off-the-last-point. -/
theorem peelOffTheLastPoint (k : ℕ) (a : ℕ → X) (hk : 2 ≤ k) (ha : Set.InjOn a (Set.Iio k)) :
    (∃ c, Spells k a c) ∧
    ∀ c, Spells k a c → c = (star a k).prod ∧ c = (chain a k).prod := by
  refine ⟨⟨_, spells_formPerm ha⟩, ?_⟩
  suffices h : Spells k a (star a k).prod ∧ Spells k a (chain a k).prod from
    fun c hc => ⟨hc.unique h.1, hc.unique h.2⟩
  induction k, hk using Nat.le_induction with
  | base =>
    have e1 : (star a 2).prod = swap (a 0) (a 1) := by simp [star]
    have e2 : (chain a 2).prod = swap (a 0) (a 1) := by simp [chain]
    have base : Spells 2 a (swap (a 0) (a 1)) := by
      constructor
      · intro i hi
        interval_cases i <;> simp
      · intro x hx
        exact swap_apply_of_ne_of_ne (hx 0 (by omega)).symm (hx 1 (by omega)).symm
    exact ⟨e1 ▸ base, e2 ▸ base⟩
  | succ k hk ih =>
    obtain ⟨h1, h2⟩ := ih (ha.mono fun i (hi : i < k) => Nat.lt_succ_of_lt hi)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e1 : (star a (j + 1 + 1)).prod = swap (a 0) (a (j + 1)) * (star a (j + 1)).prod := by
      simp [star, List.range_succ]
    have e2 : (chain a (j + 1 + 1)).prod = (chain a (j + 1)).prod * swap (a j) (a (j + 1)) := by
      simp [chain, List.range_succ]
    rw [e1, e2]
    exact ⟨insert_left hk ha h1, insert_right (by omega) ha h2⟩

end PeelOff

end Arche.Lessons.CertFour.PermCycles.Transpositions
