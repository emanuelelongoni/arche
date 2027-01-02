import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.ZMod.QuotientGroup

/-! The transfer computed from an arbitrary left transversal: the index `g(i)`, the factors `hᵢ`, the
value `V(g)` in `H/H'`, part 1 of the theorem on the transfer, and the cycles of `g` on the left cosets.
Independence of the choice of the members, and multiplicativity of `V` are *not* proved here. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ExtensionsTransfer2.Shared

variable {G : Type*} [Group G] {H : Subgroup G} {ι κ : Type*}

/-- The family `t` is a left transversal of `H`: every `x` in `G` lies in exactly one coset `tᵢ H`. -/
def IsTransversal (H : Subgroup G) (t : ι → G) : Prop := ∀ x : G, ∃! i, (t i)⁻¹ * x ∈ H

/-- The index of the member of the transversal that represents the coset `xH`. -/
noncomputable def ix {t : ι → G} (ht : IsTransversal H t) (x : G) : ι := (ht x).choose

theorem ix_mem {t : ι → G} (ht : IsTransversal H t) (x : G) : (t (ix ht x))⁻¹ * x ∈ H :=
  (ht x).choose_spec.1

theorem ix_eq {t : ι → G} (ht : IsTransversal H t) {x : G} {i : ι} (h : (t i)⁻¹ * x ∈ H) :
    ix ht x = i := ((ht x).choose_spec.2 i h).symm

theorem ix_congr {t : ι → G} (ht : IsTransversal H t) {x y : G} (h : x⁻¹ * y ∈ H) :
    ix ht x = ix ht y := by
  refine ix_eq ht ?_
  have := H.mul_mem (ix_mem ht y) (H.inv_mem h)
  simpa [mul_assoc] using this

theorem ix_self {t : ι → G} (ht : IsTransversal H t) (i : ι) : ix ht (t i) = i :=
  ix_eq ht (by simp)

/-- The index `g(i)`, determined by `g tᵢ ∈ t_{g(i)} H`. -/
noncomputable def idx {t : ι → G} (ht : IsTransversal H t) (g : G) (i : ι) : ι := ix ht (g * t i)

/-- The factor `hᵢ = t_{g(i)}⁻¹ g tᵢ`, an element of `H`. -/
noncomputable def factor {t : ι → G} (ht : IsTransversal H t) (g : G) (i : ι) : H :=
  ⟨(t (idx ht g i))⁻¹ * (g * t i), ix_mem ht _⟩

/-- `V(g) = h₁ ⋯ hₙ H'`, in the abelian group `H/H'`, for the transversal `t`. -/
noncomputable def V [Fintype ι] {t : ι → G} (ht : IsTransversal H t) (g : G) : Group.Abelianization H :=
  ∏ i, Group.Abelianization.of (factor ht g i)

/-- `g tᵢ = t_{g(i)} hᵢ`. -/
theorem mul_eq {t : ι → G} (ht : IsTransversal H t) (g : G) (i : ι) :
    g * t i = t (idx ht g i) * factor ht g i := by simp [factor]

/-- The equation `g tᵢ = tⱼ h` with `h` in `H` determines the index and the factor. -/
theorem eq_of_mul_eq {t : ι → G} (ht : IsTransversal H t) {g : G} {i j : ι} {h : H}
    (e : g * t i = t j * h) : idx ht g i = j ∧ factor ht g i = h := by
  have hj : idx ht g i = j := ix_eq ht (by rw [e]; simp)
  refine ⟨hj, Subtype.ext ?_⟩
  simp [factor, hj, e]

/-- `(gg')(i) = g(g'(i))`, and the factor of `gg'` at `i` is `h_{g'(i)} h'ᵢ`. -/
theorem idx_factor_mul {t : ι → G} (ht : IsTransversal H t) (g g' : G) (i : ι) :
    idx ht (g * g') i = idx ht g (idx ht g' i) ∧
      factor ht (g * g') i = factor ht g (idx ht g' i) * factor ht g' i := by
  refine eq_of_mul_eq ht ?_
  rw [mul_assoc, mul_eq ht g' i, ← mul_assoc, mul_eq ht g, Subgroup.coe_mul, mul_assoc]

theorem idx_one {t : ι → G} (ht : IsTransversal H t) (i : ι) : idx ht 1 i = i :=
  (eq_of_mul_eq ht (h := 1) (by simp)).1

/-- Part 1: `i ↦ g(i)` is a permutation, undone by `g⁻¹`. -/
noncomputable def perm {t : ι → G} (ht : IsTransversal H t) (g : G) : Equiv.Perm ι where
  toFun := idx ht g
  invFun := idx ht g⁻¹
  left_inv i := by rw [← (idx_factor_mul ht _ _ i).1, inv_mul_cancel, idx_one]
  right_inv i := by rw [← (idx_factor_mul ht _ _ i).1, mul_inv_cancel, idx_one]

/-- The product does not depend on the order: for every enumeration of the index set, the coset of the
ordered product `h₁ h₂ ⋯ hₙ` formed in `H` is `V(g)`. -/
theorem V_eq_ordered [Fintype ι] {t : ι → G} (ht : IsTransversal H t) (g : G) {n : ℕ}
    (e : Fin n ≃ ι) :
    V ht g = Group.Abelianization.of (List.ofFn fun k => factor ht g (e k)).prod := by
  rw [V, ← e.prod_comp, map_list_prod, List.map_ofFn, List.prod_ofFn]
  rfl

/-- The members of a transversal correspond to the left cosets. -/
noncomputable def toCoset {t : ι → G} (ht : IsTransversal H t) : ι ≃ G ⧸ H :=
  Equiv.ofBijective (fun i => (t i : G ⧸ H)) ⟨fun i j h => by
    rw [← ix_self ht i, ← ix_self ht j]
    exact ix_congr ht (QuotientGroup.eq.1 h), fun q => by
    induction q using QuotientGroup.induction_on with
    | H x => exact ⟨ix ht x, QuotientGroup.eq.2 (ix_mem ht x)⟩⟩

theorem toCoset_ix {t : ι → G} (ht : IsTransversal H t) (x : G) :
    toCoset ht (ix ht x) = (x : G ⧸ H) := QuotientGroup.eq.2 (ix_mem ht x)

theorem card_eq_index [Fintype ι] {t : ι → G} (ht : IsTransversal H t) :
    Fintype.card ι = H.index := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (toCoset ht)]; rfl

/-- A family that meets each coset once is a transversal. -/
theorem isTransversal_of_bijective {t : ι → G}
    (h : Function.Bijective fun i => (t i : G ⧸ H)) : IsTransversal H t := by
  intro x
  obtain ⟨i, hi, hu⟩ := h.existsUnique (x : G ⧸ H)
  exact ⟨i, QuotientGroup.eq.1 hi, fun j hj => hu j (QuotientGroup.eq.2 hj)⟩

/-- Two transversals can be numbered so that `t'ᵢ H = tᵢ H`. -/
theorem exists_numbering {t : ι → G} {s : κ → G} (ht : IsTransversal H t) (hs : IsTransversal H s) :
    ∃ e : ι ≃ κ, IsTransversal H (s ∘ e) ∧ ∀ i, (t i : G ⧸ H) = s (e i) := by
  let e : ι ≃ κ := (toCoset ht).trans (toCoset hs).symm
  have he (i : ι) : (t i : G ⧸ H) = s (e i) := ((toCoset hs).apply_symm_apply (toCoset ht i)).symm
  have hc : (fun i => ((s ∘ e) i : G ⧸ H)) = toCoset ht := funext fun i => (he i).symm
  exact ⟨e, isTransversal_of_bijective (hc ▸ (toCoset ht).bijective), he⟩

/-- Renumbering a transversal does not change the value. -/
theorem renumber [Fintype ι] [Fintype κ] {t : ι → G} (ht : IsTransversal H t) (e : κ ≃ ι)
    (hs : IsTransversal H (t ∘ e)) (g : G) : V hs g = V ht g := by
  rw [V, V, ← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  exact (eq_of_mul_eq hs (j := e.symm (idx ht g (e i)))
    (by simpa using mul_eq ht g (e i))).2

theorem out_isTransversal (H : Subgroup G) : IsTransversal H (Quotient.out : G ⧸ H → G) := by
  refine isTransversal_of_bijective ?_
  have : (fun q : G ⧸ H => ((Quotient.out q : G) : G ⧸ H)) = id := funext QuotientGroup.out_eq'
  exact this ▸ Function.bijective_id

/-! ### Cycles of `g` on the left cosets -/

/-- The length of the cycle of `g` on `G/H` that contains `xH`: the number of cosets in it. -/
noncomputable def cycleLength (H : Subgroup G) (g x : G) : ℕ :=
  Nat.card (MulAction.orbit (Subgroup.zpowers g) (x : G ⧸ H))

/-- The elements `xⱼ` are a choice of one element for each cycle of `g` on `G/H`: every coset is
`gᵏ xⱼ H` for exactly one `j` (and some integer `k`). -/
def CycleReps (H : Subgroup G) (g : G) (x : κ → G) : Prop :=
  ∀ q : G ⧸ H, ∃! j, ∃ k : ℤ, g ^ k • (x j : G ⧸ H) = q

theorem cycleLength_eq [H.FiniteIndex] (g x : G) :
    cycleLength H g x = Function.minimalPeriod (g • ·) (x : G ⧸ H) := by
  have := Fintype.ofFinite (MulAction.orbit (Subgroup.zpowers g) (x : G ⧸ H))
  rw [cycleLength, Nat.card_eq_fintype_card, MulAction.minimalPeriod_eq_card]

theorem cycleLength_pos [H.FiniteIndex] (g x : G) : 0 < cycleLength H g x := by
  have : Nonempty (MulAction.orbit (Subgroup.zpowers g) (x : G ⧸ H)) :=
    ⟨⟨_, MulAction.mem_orbit_self _⟩⟩
  exact Nat.card_pos

/-- `gᵐ xH = xH` for the length `m` of the cycle. -/
theorem pow_cycleLength_smul [H.FiniteIndex] (g x : G) :
    g ^ cycleLength H g x • (x : G ⧸ H) = x := by
  rw [cycleLength_eq]; exact MulAction.pow_smul_eq_iff_minimalPeriod_dvd.2 dvd_rfl

/-- `gᵏ xⱼ H`, for `0 ≤ k < nⱼ` and all `j`, is each coset of `H` exactly once. -/
theorem cycle_bijective [H.FiniteIndex] {g : G} {x : κ → G} (hx : CycleReps H g x) :
    Function.Bijective fun p : Σ j, Fin (cycleLength H g (x j)) =>
      ((g ^ (p.2 : ℕ) * x p.1 : G) : G ⧸ H) := by
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    change g ^ (k : ℕ) • (x i : G ⧸ H) = g ^ (l : ℕ) • (x j : G ⧸ H) at h
    obtain rfl : i = j := (hx (g ^ (l : ℕ) • (x j : G ⧸ H))).unique
      ⟨k, by rw [zpow_natCast, h]⟩ ⟨l, by rw [zpow_natCast]⟩
    have hk := k.2.trans_eq (cycleLength_eq g (x i))
    have hl := l.2.trans_eq (cycleLength_eq g (x i))
    have := Function.iterate_injOn_Iio_minimalPeriod (f := (g • ·)) (x := (x i : G ⧸ H))
      (Set.mem_Iio.2 hk) (Set.mem_Iio.2 hl) (by simpa only [smul_iterate_apply] using h)
    rw [Fin.ext this]
  · intro q
    obtain ⟨j, ⟨k, rfl⟩, -⟩ := hx q
    have hp : (0 : ℤ) < cycleLength H g (x j) := by exact_mod_cast cycleLength_pos g (x j)
    refine ⟨⟨j, ⟨(k % cycleLength H g (x j)).toNat, ?_⟩⟩, ?_⟩
    · have := Int.emod_lt_of_pos k hp
      have := Int.emod_nonneg k hp.ne'
      omega
    · change g ^ (k % cycleLength H g (x j)).toNat • (x j : G ⧸ H) = _
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hp.ne'), cycleLength_eq,
        MulAction.zpow_smul_mod_minimalPeriod]

/-- The cycle lengths add up to the index. -/
theorem sum_cycleLength [H.FiniteIndex] [Fintype κ] {g : G} {x : κ → G} (hx : CycleReps H g x) :
    ∑ j, cycleLength H g (x j) = H.index := by
  rw [Subgroup.index, ← Nat.card_congr (Equiv.ofBijective _ (cycle_bijective hx)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- The representatives that Mathlib chooses for the orbits of the powers of `g` are such a choice. -/
theorem cycleReps_out (H : Subgroup G) (g : G) :
    CycleReps H g fun r : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ H) => r.out.out := by
  intro q
  have key (r : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ H)) :
      (∃ k : ℤ, g ^ k • ((r.out.out : G) : G ⧸ H) = q) ↔ r = Quotient.mk'' q := by
    rw [QuotientGroup.out_eq']
    constructor
    · rintro ⟨k, hk⟩
      rw [← Quotient.out_eq' r]
      refine (Quotient.sound' ?_).symm
      exact MulAction.orbitRel_apply.2 ⟨⟨g ^ k, k, rfl⟩, hk⟩
    · intro h
      have : (Quotient.mk'' r.out : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (G ⧸ H)) =
          Quotient.mk'' q := by rw [Quotient.out_eq', h]
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' this.symm)
      exact ⟨k, hk⟩
  exact ⟨_, (key _).2 rfl, fun r hr => (key r).1 hr⟩

end Arche.Lessons.GroupProofs.ExtensionsTransfer2.Shared
