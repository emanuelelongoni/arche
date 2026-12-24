import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-!
# The alternating groups are simple: fix a point and go down one degree
-/

namespace Arche.Lessons.SmallSimple.Alternating

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- The `3`-cycle `i ↦ j ↦ k ↦ i`. -/
def cyc (i j k : α) : Perm α := swap i j * swap j k

section
variable {i j k : α}

lemma cyc_first (hij : i ≠ j) (hik : i ≠ k) : cyc i j k i = j := by
  simp [cyc, swap_apply_of_ne_of_ne hij hik]

lemma cyc_second (hik : i ≠ k) (hjk : j ≠ k) : cyc i j k j = k := by
  simp [cyc, swap_apply_of_ne_of_ne hik.symm hjk.symm]

lemma cyc_three [Fintype α] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : (cyc i j k).IsThreeCycle := by
  have := isThreeCycle_swap_mul_swap_same hij.symm hjk hik
  rwa [swap_comm j i] at this

end

lemma cyc_other {i j k p : α} (hi : p ≠ i) (hj : p ≠ j) (hk : p ≠ k) : cyc i j k p = p := by
  simp [cyc, swap_apply_of_ne_of_ne hj hk, swap_apply_of_ne_of_ne hi hj]

variable [Fintype α]

/-- Step 1: a nontrivial normal subgroup of `A_n`, `n ≥ 6`, contains a permutation different from
the identity that fixes a point. -/
lemma fixes_a_point (hn : 6 ≤ Fintype.card α) (N : Subgroup (alternatingGroup α)) [N.Normal]
    (hN : N ≠ ⊥) : ∃ ρ ∈ N, ρ ≠ 1 ∧ ∃ p : α, (ρ : Perm α) p = p := by
  obtain ⟨σ, hσ, hσ1⟩ := N.bot_or_exists_ne_one.resolve_left hN
  obtain ⟨i, hi⟩ : ∃ i, (σ : Perm α) i ≠ i := by
    by_contra h
    push Not at h
    exact hσ1 (Subtype.ext (Perm.ext h))
  obtain ⟨j, hj⟩ : ∃ j, j = (σ : Perm α) i := ⟨_, rfl⟩
  have hij : i ≠ j := fun h => hi (by rw [← hj, ← h])
  -- a point `k` different from `i`, `j` and `σ j`
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j, (σ : Perm α) j} : Finset α) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_three (a := i) (b := j) (c := (σ : Perm α) j)
    rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨hki, hkj, hkσ⟩ := hk
  have h3 := cyc_three hij (Ne.symm hki) (Ne.symm hkj)
  let τ : alternatingGroup α := ⟨cyc i j k, h3.mem_alternatingGroup⟩
  refine ⟨σ * τ * σ⁻¹ * τ⁻¹, ?_, ?_, ?_⟩
  · have e : σ * τ * σ⁻¹ * τ⁻¹ = σ * (τ * σ⁻¹ * τ⁻¹) := by group
    rw [e]
    exact N.mul_mem hσ ((‹N.Normal›).conj_mem _ (N.inv_mem hσ) τ)
  · intro h
    have h' : σ * τ * σ⁻¹ = τ := by rwa [mul_inv_eq_one] at h
    have h2 : (σ : Perm α) (cyc i j k ((σ : Perm α)⁻¹ j)) = cyc i j k j :=
      congrArg (fun g : alternatingGroup α => (g : Perm α) j) h'
    rw [Perm.inv_eq_iff_eq.2 hj, cyc_first hij (Ne.symm hki),
      cyc_second (Ne.symm hki) (Ne.symm hkj)] at h2
    exact hkσ h2.symm
  · -- at most five points move
    obtain ⟨p, hp⟩ : ∃ p, p ∉ ({i, j, k, (σ : Perm α) j, (σ : Perm α) k} : Finset α) := by
      by_contra h
      push Not at h
      have h1 := Finset.card_le_five (a := i) (b := j) (c := k) (d := (σ : Perm α) j)
        (e := (σ : Perm α) k)
      rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    obtain ⟨pi, pj, pk, pσj, pσk⟩ := hp
    refine ⟨p, ?_⟩
    change (σ : Perm α) (cyc i j k ((σ : Perm α)⁻¹ ((cyc i j k)⁻¹ p))) = p
    have e1 : (cyc i j k)⁻¹ p = p := Perm.inv_eq_iff_eq.2 (cyc_other pi pj pk).symm
    rw [e1, cyc_other]
    · simp
    · intro h; exact pj (by rw [hj, ← h]; simp)
    · intro h; exact pσj (by rw [← h]; simp)
    · intro h; exact pσk (by rw [← h]; simp)

/-- Step 2, the end: a normal subgroup of `A_n`, `n ≥ 5`, that contains one `3`-cycle contains
all of them, and is `A_n`. -/
lemma top_of_three_cycle (hn : 5 ≤ Fintype.card α) (N : Subgroup (alternatingGroup α)) [N.Normal]
    (c : alternatingGroup α) (h3 : (c : Perm α).IsThreeCycle) (hc : c ∈ N) : N = ⊤ := by
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  obtain ⟨u, hu⟩ := isConj_iff.1 (alternatingGroup.isThreeCycle_isConj
    (by rw [Nat.card_eq_fintype_card]; exact hn) h3 hg)
  rw [← hu]
  exact (‹N.Normal›).conj_mem _ hc u

/-- A normal subgroup of `A_n`, `n ≥ 6`, that contains all elements fixing one point `p` contains
a `3`-cycle. -/
lemma top_of_stabiliser (hn : 6 ≤ Fintype.card α) (N : Subgroup (alternatingGroup α)) [N.Normal]
    (p : α) (h : ∀ g : alternatingGroup α, (g : Perm α) p = p → g ∈ N) : N = ⊤ := by
  have hc : 2 < (Finset.univ.erase p).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]; omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hc
  have h3 := cyc_three hab hac hbc
  exact top_of_three_cycle (by omega) N ⟨cyc a b c, h3.mem_alternatingGroup⟩ h3
    (h _ (cyc_other (Finset.ne_of_mem_erase ha).symm (Finset.ne_of_mem_erase hb).symm
      (Finset.ne_of_mem_erase hc).symm))

/-! ### Degree five

The prose cites the simplicity of `A₅`. It is proved here by the commutator with a `3`-cycle; the
finite check runs over the elements of `A₅`. -/

lemma five_order_three : ∀ x : Perm (Fin 5), x ^ 3 = 1 → x ≠ 1 →
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x = cyc a b c := by
  unfold cyc
  decide +kernel

lemma five_commutator : ∀ x : Perm (Fin 5), sign x = 1 → x ≠ 1 → x ^ 3 = 1 ∨
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (cyc a b c * x * (cyc a b c)⁻¹ * x⁻¹) ^ 3 = 1 ∧
      cyc a b c * x * (cyc a b c)⁻¹ * x⁻¹ ≠ 1 := by
  unfold cyc
  decide +kernel

/-- `A₅` is simple. -/
lemma five (N : Subgroup (alternatingGroup (Fin 5))) [N.Normal] (hN : N ≠ ⊥) : N = ⊤ := by
  have key : ∀ y ∈ N, y ≠ 1 → (y : Perm (Fin 5)) ^ 3 = 1 → N = ⊤ := by
    intro y hy hy1 hy3
    obtain ⟨a, b, c, hab, hac, hbc, e⟩ := five_order_three y hy3 (fun h => hy1 (Subtype.ext h))
    exact top_of_three_cycle (by simp) N y (e ▸ cyc_three hab hac hbc) hy
  obtain ⟨x, hx, hx1⟩ := N.bot_or_exists_ne_one.resolve_left hN
  rcases five_commutator x (mem_alternatingGroup.1 x.2) (fun h => hx1 (Subtype.ext h)) with
    h | ⟨a, b, c, hab, hac, hbc, h3, h1⟩
  · exact key x hx hx1 h
  · let g : alternatingGroup (Fin 5) := ⟨cyc a b c, (cyc_three hab hac hbc).mem_alternatingGroup⟩
    exact key (g * x * g⁻¹ * x⁻¹)
      (N.mul_mem ((‹N.Normal›).conj_mem _ hx g) (N.inv_mem hx))
      (fun h => h1 (congrArg Subtype.val h)) h3

/-- Step 2: induction on the degree, starting with `A₅`. -/
lemma normal_eq_top (m : ℕ) : ∀ (α : Type*) [Fintype α] [DecidableEq α], Fintype.card α = m + 5 →
    ∀ N : Subgroup (alternatingGroup α), N.Normal → N ≠ ⊥ → N = ⊤ := by
  induction m with
  | zero =>
    intro α _ _ hα N hN hb
    -- the cited theorem that `A₅` is simple, carried to a set with five elements
    let e := (Fintype.equivFinOfCardEq hα).altCongrHom
    have hN' : (N.comap e.symm.toMonoidHom) = ⊤ := by
      refine five _ fun hbot => hb ?_
      rw [Subgroup.eq_bot_iff_forall]
      intro y hy
      have : e y ∈ N.comap e.symm.toMonoidHom := by simpa using hy
      rw [hbot, Subgroup.mem_bot] at this
      exact e.injective (by rw [this, map_one])
    rw [eq_top_iff]
    intro y _
    have : e y ∈ N.comap e.symm.toMonoidHom := hN' ▸ Subgroup.mem_top _
    simpa using this
  | succ m ih =>
    intro α _ _ hα N hN hb
    obtain ⟨ρ, hρ, hρ1, p, hp⟩ := fixes_a_point (by omega) N hb
    -- `H_p`, the group of the elements that fix `p`, is a copy of the smaller alternating group
    let s : Finset α := Finset.univ.erase p
    have hs : Fintype.card s = m + 5 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
      omega
    have hrange : ∀ g : alternatingGroup α, (g : Perm α) p = p →
        ∃ k, alternatingGroup.ofSubtype s k = g := by
      intro g hg
      refine (alternatingGroup.mem_range_ofSubtype_iff s g).2 fun q hq => ?_
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ q⟩
      rintro rfl
      exact Perm.mem_supportFinset_iff.1 hq hg
    have htop : N.comap (alternatingGroup.ofSubtype s) = ⊤ := by
      refine ih s hs _ inferInstance fun hbot => ?_
      obtain ⟨k, hk⟩ := hrange ρ hp
      have : k ∈ N.comap (alternatingGroup.ofSubtype s) := by rwa [Subgroup.mem_comap, hk]
      rw [hbot, Subgroup.mem_bot] at this
      exact hρ1 (by rw [← hk, this, map_one])
    refine top_of_stabiliser (by omega) N p fun g hg => ?_
    obtain ⟨k, rfl⟩ := hrange g hg
    exact Subgroup.mem_comap.1 (htop ▸ Subgroup.mem_top k)

/-- `grp.permutations.an-simple.proof-by-point-stabilisers`: for `n ≥ 5` the alternating group
`A_n` is simple. -/
theorem alternating_simple {n : ℕ} (hn : 5 ≤ n) : IsSimpleGroup (alternatingGroup (Fin n)) := by
  have : Nontrivial (alternatingGroup (Fin n)) :=
    alternatingGroup.nontrivial_of_three_le_card (by rw [Nat.card_fin]; omega)
  refine ⟨fun N hN => ?_⟩
  by_cases hb : N = ⊥
  · exact Or.inl hb
  · exact Or.inr (normal_eq_top (n - 5) (Fin n) (by rw [Fintype.card_fin]; omega) N hN hb)

end Arche.Lessons.SmallSimple.Alternating
