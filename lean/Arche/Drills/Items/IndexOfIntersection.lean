import Arche.Drills.Claims.IndexOfIntersection

/-! Certificates for the fixed drills of `grp.cosets.index-of-intersection`. The index
`[H : H ∩ K]` is `(H ⊓ K).relIndex H`. An index is `0` in Lean when it is infinite, so “finite” is
written `≠ 0`. Points `1, 2, 3, 4` are `0, 1, 2, 3`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.IndexOfIntersection

open Arche.Drills.Claims.ProductSubgroup Arche.Drills.Claims.IndexOfIntersection

/-! ### How many can one see? -/

/-- In a commutative group `HK` is a subgroup, `[H : H ∩ K] = [HK : K]`, and by the tower law this
divides `[G:K]`. -/
theorem commutative {G : Type*} [CommGroup G] (H K : Subgroup G) :
    ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) ∧
      (H ⊓ K).relIndex H = K.relIndex L ∧ K.relIndex L * L.index = K.index ∧
      (H ⊓ K).relIndex H ∣ K.index := by
  obtain ⟨L, hL⟩ := (criterion H K).mpr (mul_comm _ _).subset
  obtain ⟨e, t, -⟩ := subgroup_divides H K L hL
  exact ⟨L, hL, e, t, e ▸ Dvd.intro _ t⟩

/-- The stabiliser of `4` in `S₄` has index 4, and the powers of `(2 3 4)` meet three of its left
cosets. -/
theorem three_occurs : fix4.index = 4 ∧
    (Subgroup.zpowers (c[1, 2, 3] : Equiv.Perm (Fin 4)) ⊓ fix4).relIndex
      (Subgroup.zpowers (c[1, 2, 3] : Equiv.Perm (Fin 4))) = 3 := by
  constructor
  · rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Subgroup.inf_relIndex_left]
    have o : orderOf (c[1, 2, 3] : Equiv.Perm (Fin 4)) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    have d := fix4.relIndex_dvd_card (Subgroup.zpowers (c[1, 2, 3] : Equiv.Perm (Fin 4)))
    rw [Nat.card_zpowers, o] at d
    refine ((Nat.dvd_prime Nat.prime_three).mp d).resolve_left fun h => ?_
    have := (mem_fix4 _).mp (Subgroup.relIndex_eq_one.mp h (Subgroup.mem_zpowers _))
    revert this; decide

/-- `grp.cosets.index-of-intersection/four-strips`: for `[G:K] = 4` the index is at most 4 and so
never 6; it is 1 for `H = K` and 4 for `H = G`; it is 3 in the example in `S₄`, and never 3 in a
commutative group. -/
theorem four_strips :
    (∀ (G : Type*) [Group G] (K : Subgroup G), K.index = 4 →
      (∀ H : Subgroup G, (H ⊓ K).relIndex H ≠ 0 ∧ (H ⊓ K).relIndex H ≤ 4 ∧
        (H ⊓ K).relIndex H ≠ 6) ∧
      (K ⊓ K).relIndex K = 1 ∧ (⊤ ⊓ K).relIndex ⊤ = 4) ∧
    (fix4.index = 4 ∧
      (Subgroup.zpowers (c[1, 2, 3] : Equiv.Perm (Fin 4)) ⊓ fix4).relIndex
        (Subgroup.zpowers (c[1, 2, 3] : Equiv.Perm (Fin 4))) = 3 ∧ ¬ 3 ∣ 4) ∧
    (∀ (G : Type*) [CommGroup G] (H K : Subgroup G), K.index = 4 →
      (H ⊓ K).relIndex H ≠ 3) := by
  refine ⟨fun G _ K h => ⟨fun H => ?_, ?_, ?_⟩, ⟨three_occurs.1, three_occurs.2, by decide⟩,
    fun G _ H K h e => ?_⟩
  · obtain ⟨a, b, -⟩ := bound H K (by omega)
    exact ⟨a, by omega, by omega⟩
  · rw [inf_idem, Subgroup.relIndex_self]
  · rw [top_inf_eq, Subgroup.relIndex_top_right, h]
  · obtain ⟨L, -, -, -, d⟩ := commutative H K
    rw [e, h] at d
    revert d; decide

/-- `grp.cosets.index-of-intersection/four-and-six`: besides the claim of the page, every element of
`4ℤ` is in exactly one of `12ℤ`, `4 + 12ℤ`, `8 + 12ℤ`. -/
theorem four_and_six :
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6).relIndex
      (AddSubgroup.zmultiples 4) = 3 ∧
    (AddSubgroup.zmultiples (6 : ℤ)).index = 6 ∧
    AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6 = AddSubgroup.zmultiples 12 ∧
    (∀ x ∈ AddSubgroup.zmultiples (4 : ℤ), ∃! c : ℤ, (c = 0 ∨ c = 4 ∨ c = 8) ∧
      x ∈ c +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ)) ∧
    (∀ c : ℤ, (c = 0 ∨ c = 4 ∨ c = 8) →
      c +ᵥ (AddSubgroup.zmultiples (12 : ℤ) : Set ℤ) ⊆ AddSubgroup.zmultiples (4 : ℤ)) ∧
    {q : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ) | ∃ x ∈ AddSubgroup.zmultiples (4 : ℤ),
      (x : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) = q}.ncard = 3 ∧
    (∀ r : ℤ, (∃ x ∈ AddSubgroup.zmultiples (4 : ℤ),
      x ∈ r +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ)) ↔ Even r) := by
  obtain ⟨six, even, -, three, -, -⟩ := Claims.IndexOfIntersection.four_and_six
  refine ⟨index_inter, six, inter, fun x hx => ?_, fun c hc x hx => ?_, three, even⟩
  · simp only [Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe, Int.mem_zmultiples_iff,
      vadd_eq_add] at hx ⊢
    refine ⟨x % 12, ⟨by omega, by omega⟩, ?_⟩
    rintro c ⟨h1, h2⟩
    omega
  · simp only [Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe, Int.mem_zmultiples_iff,
      vadd_eq_add] at hx ⊢
    omega

/-- `grp.cosets.index-of-intersection/divides-commutative`. -/
theorem divides_commutative {G : Type*} [CommGroup G] (H K : Subgroup G) (fin : K.index ≠ 0) :
    (H ⊓ K).relIndex H ≠ 0 ∧ (H ⊓ K).relIndex H ∣ K.index ∧
    ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) ∧
      (H ⊓ K).relIndex H = K.relIndex L ∧ K.relIndex L * L.index = K.index := by
  obtain ⟨L, h1, h2, h3, h4⟩ := commutative H K
  exact ⟨(bound H K fin).1, h4, L, h1, h2, h3⟩

/-- `grp.cosets.index-of-intersection/divides-in-general`: the example in `S₃`, with 2 and 3. -/
theorem divides_in_general :
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), K.index ≠ 0 →
      (H ⊓ K).relIndex H ∣ K.index) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      (K : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 2} ∧
      (H ⊓ K).relIndex H = 2 ∧ K.index = 3 ∧ ¬ 2 ∣ 3) := by
  obtain ⟨H, K, hH, hK⟩ := in_s3_exists
  obtain ⟨two, three⟩ := three_and_two H K hH hK
  refine ⟨fun h => ?_, H, K, hH, hK, two, three, by decide⟩
  have := h _ H K (by omega)
  rw [two, three] at this
  revert this; decide

/-! ### Two subgroups at once -/

/-- `grp.cosets.index-of-intersection/two-and-three`: the two indices, and `H` meets every left
coset of `K`. The group may be infinite: `2ℤ` and `3ℤ` in `ℤ`. -/
theorem two_and_three :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 2 → K.index = 3 →
      2 ∣ (H ⊓ K).index ∧ 3 ∣ (H ⊓ K).index ∧ (H ⊓ K).index ≤ 2 * 3 ∧
      (H ⊓ K).index = 6 ∧ (H ⊓ K).relIndex H = 3 ∧
      ∀ g : G, ∃ h ∈ H, h ∈ g • (K : Set G)) ∧
    (AddSubgroup.zmultiples (2 : ℤ)).index = 2 ∧ (AddSubgroup.zmultiples (3 : ℤ)).index = 3 := by
  refine ⟨fun G _ H K hH hK => ?_, Int.index_zmultiples 2, Int.index_zmultiples 3⟩
  obtain ⟨all, six⟩ := coprime H K (by omega) (by omega) (by
    rw [hH, hK]; intro d h2 h3; exact Nat.dvd_one.mp ((Nat.dvd_sub h3 h2)))
  have t := tower H K
  rw [hH, hK] at six
  rw [six, hH] at t
  refine ⟨by omega, by omega, by omega, six, by omega, fun g => ?_⟩
  obtain ⟨h, hh, k, hk, e⟩ := all.symm ▸ Set.mem_univ g
  refine ⟨h, hh, k⁻¹, K.inv_mem hk, ?_⟩
  simp only [smul_eq_mul] at e ⊢
  rw [← e, mul_inv_cancel_right]

/-- `grp.cosets.index-of-intersection/finitely-many`: `2ℤ, 4ℤ, 8ℤ, …` are different subgroups of
finite index, only `0` is in all of them, and `{0}` has infinitely many cosets. Finitely many
subgroups of finite index always meet in one of finite index. -/
theorem finitely_many :
    (¬ ∀ (G : Type) [Group G] (H : ℕ → Subgroup G), Function.Injective H →
      (∀ n, (H n).index ≠ 0) → (⨅ n, H n).index ≠ 0) ∧
    (Function.Injective (fun n : ℕ => AddSubgroup.zmultiples ((2 : ℤ) ^ (n + 1))) ∧
      (∀ n : ℕ, (AddSubgroup.zmultiples ((2 : ℤ) ^ (n + 1))).index = 2 ^ (n + 1)) ∧
      (⨅ n : ℕ, AddSubgroup.zmultiples ((2 : ℤ) ^ (n + 1))) = ⊥ ∧
      Infinite (ℤ ⧸ (⊥ : AddSubgroup ℤ))) ∧
    (∀ (G : Type*) [Group G] (n : ℕ) (H : Fin n → Subgroup G),
      (∀ i, (H i).index ≠ 0) → (⨅ i, H i).index ≠ 0) := by
  have ind : ∀ n : ℕ, (AddSubgroup.zmultiples ((2 : ℤ) ^ (n + 1))).index = 2 ^ (n + 1) := by
    intro n; rw [Int.index_zmultiples, Int.natAbs_pow]; rfl
  have inj : Function.Injective (fun n : ℕ => AddSubgroup.zmultiples ((2 : ℤ) ^ (n + 1))) := by
    intro a b h
    have := congrArg AddSubgroup.index h
    simp only [ind] at this
    have := Nat.pow_right_injective le_rfl this
    omega
  have bot : (⨅ n : ℕ, AddSubgroup.zmultiples ((2 : ℤ) ^ (n + 1))) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_iInf] at hx
    have h := Int.mem_zmultiples_iff.mp (hx x.natAbs)
    rw [AddSubgroup.mem_bot]
    refine Int.eq_zero_of_abs_lt_dvd h ?_
    have : x.natAbs < 2 ^ (x.natAbs + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have inf : Infinite (ℤ ⧸ (⊥ : AddSubgroup ℤ)) :=
    Infinite.of_injective (fun n : ℤ => (n : ℤ ⧸ (⊥ : AddSubgroup ℤ))) fun a b h => by
      have := QuotientAddGroup.eq.mp h
      rw [AddSubgroup.mem_bot] at this
      omega
  refine ⟨fun h => ?_, ⟨inj, ind, bot, inf⟩, fun G _ n H h => Subgroup.index_iInf_ne_zero h⟩
  refine h (Multiplicative ℤ)
    (fun n => AddSubgroup.toSubgroup (AddSubgroup.zmultiples ((2 : ℤ) ^ (n + 1))))
    (fun a b e => inj (AddSubgroup.toSubgroup.injective e))
    (fun n => by rw [AddSubgroup.index_toSubgroup, ind]; positivity) ?_
  rw [← OrderIso.map_iInf, bot, AddSubgroup.index_toSubgroup, AddSubgroup.index]
  exact Nat.card_eq_zero_of_infinite

end Arche.Drills.Items.IndexOfIntersection
