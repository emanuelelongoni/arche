import Arche.Drills.Claims.ProductSubgroup

/-! Certificates for the claims of the page `grp.cosets.index-of-intersection`. The index
`[H : H ∩ K]` is `(H ⊓ K).relIndex H`. An index is `0` in Lean when it is infinite, so “finite” is
written `≠ 0`. Points `1, 2, 3` are `0, 1, 2`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.IndexOfIntersection

open Arche.Drills.Claims.ProductSubgroup

/-! ### Shared -/

/-- `h(H ∩ K) ↦ hK` is a bijection onto the set of left cosets `hK` with `h ∈ H`. -/
theorem seen {G : Type*} [Group G] (H K : Subgroup G) :
    (H ⊓ K).relIndex H = {q : G ⧸ K | ∃ h ∈ H, (h : G ⧸ K) = q}.ncard := by
  rw [Subgroup.inf_relIndex_left]
  let f : H ⧸ K.subgroupOf H → {q : G ⧸ K | ∃ h ∈ H, (h : G ⧸ K) = q} := fun q =>
    Quotient.liftOn' q (fun h => ⟨((h : G) : G ⧸ K), h, h.2, rfl⟩) fun a b h =>
      Subtype.ext (QuotientGroup.eq.mpr (by
        simpa [Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp h))
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro p q h
    induction p using QuotientGroup.induction_on with
    | H a =>
      induction q using QuotientGroup.induction_on with
      | H b =>
        have h' : ((a : G) : G ⧸ K) = (b : G) := Subtype.ext_iff.mp h
        exact QuotientGroup.eq.mpr (by
          simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp h')
  · rintro ⟨_, h, hh, rfl⟩
    exact ⟨QuotientGroup.mk ⟨h, hh⟩, rfl⟩

/-- The bound, for finite `[G:K]`, and when it is reached. -/
theorem bound {G : Type*} [Group G] (H K : Subgroup G) (fin : K.index ≠ 0) :
    (H ⊓ K).relIndex H ≠ 0 ∧ (H ⊓ K).relIndex H ≤ K.index ∧
    ((H ⊓ K).relIndex H = K.index ↔ (H : Set G) * (K : Set G) = Set.univ) := by
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero fin
  have univ : K.index = (Set.univ : Set (G ⧸ K)).ncard := (Set.ncard_univ _).symm
  rw [seen, univ]
  refine ⟨?_, Set.ncard_le_ncard (Set.subset_univ _), fun h => ?_, fun h => ?_⟩
  · exact Set.ncard_ne_zero_of_mem (a := ((1 : G) : G ⧸ K)) ⟨1, H.one_mem, rfl⟩
  · have all := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h.ge
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨a, ha, e⟩ := all.symm ▸ Set.mem_univ (g : G ⧸ K)
    exact ⟨a, ha, a⁻¹ * g, QuotientGroup.eq.mp e, by simp⟩
  · congr 1
    refine Set.eq_univ_of_forall fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨a, ha, k, hk, rfl⟩ := h.symm ▸ Set.mem_univ g
      exact ⟨a, ha, QuotientGroup.eq.mpr (by simpa using hk)⟩

/-- `[G : H ∩ K] = [G:H] [H : H ∩ K]`. -/
theorem tower {G : Type*} [Group G] (H K : Subgroup G) :
    (H ⊓ K).index = H.index * (H ⊓ K).relIndex H := by
  rw [mul_comm, Subgroup.relIndex_mul_index inf_le_left]

/-! ### The claims -/

/-- `grp.cosets.index-of-intersection#coprime`. -/
theorem coprime {G : Type*} [Group G] (H K : Subgroup G) (hH : H.index ≠ 0) (hK : K.index ≠ 0)
    (co : ∀ d, d ∣ H.index → d ∣ K.index → d = 1) :
    (H : Set G) * (K : Set G) = Set.univ ∧ (H ⊓ K).index = H.index * K.index := by
  have co' : Nat.Coprime H.index K.index := co _ (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  obtain ⟨n0, le, eq⟩ := bound H K hK
  have t := tower H K
  have d : H.index * K.index ∣ (H ⊓ K).index :=
    co'.mul_dvd_of_dvd_of_dvd (Subgroup.index_dvd_of_le inf_le_left)
      (Subgroup.index_dvd_of_le inf_le_right)
  have r : (H ⊓ K).relIndex H = K.index := by
    rw [t] at d
    exact le.antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero n0)
      (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hH) d))
  exact ⟨eq.mp r, by rw [t, r]⟩

/-- `4ℤ ∩ 6ℤ = 12ℤ`. -/
theorem inter : AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6 =
    AddSubgroup.zmultiples 12 := by
  ext x
  simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
  omega

/-- `[4ℤ : 12ℤ] = 3`. -/
theorem index_inter : (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6).relIndex
    (AddSubgroup.zmultiples 4) = 3 := by
  have h := AddSubgroup.relIndex_mul_index
    (inf_le_left : AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6 ≤ _)
  have h12 : (AddSubgroup.zmultiples (12 : ℤ)).index = 12 := Int.index_zmultiples 12
  have h4 : (AddSubgroup.zmultiples (4 : ℤ)).index = 4 := Int.index_zmultiples 4
  have e : (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6).index = 12 := by
    rw [inter, h12]
  rw [e, h4] at h
  omega

/-- `grp.cosets.index-of-intersection#four-and-six`. The coset `r + 6ℤ` is met exactly when `r` is
even, and the cosets met are the three different ones of `0`, `2` and `4`. -/
theorem four_and_six :
    (AddSubgroup.zmultiples (6 : ℤ)).index = 6 ∧
    (∀ r : ℤ, (∃ x ∈ AddSubgroup.zmultiples (4 : ℤ),
      x ∈ r +ᵥ (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ)) ↔ Even r) ∧
    {q : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ) | ∃ x ∈ AddSubgroup.zmultiples (4 : ℤ),
      (x : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) = q} = {((0 : ℤ) : ℤ ⧸ _), ((2 : ℤ) : ℤ ⧸ _),
        ((4 : ℤ) : ℤ ⧸ _)} ∧
    {q : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ) | ∃ x ∈ AddSubgroup.zmultiples (4 : ℤ),
      (x : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) = q}.ncard = 3 ∧
    AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6 = AddSubgroup.zmultiples 12 ∧
    (AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6).relIndex
      (AddSubgroup.zmultiples 4) = 3 := by
  have eq : ∀ a b : ℤ, (a : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) = b ↔ 6 ∣ -a + b := fun a b => by
    rw [QuotientAddGroup.eq, Int.mem_zmultiples_iff]
  have three : {q : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ) | ∃ x ∈ AddSubgroup.zmultiples (4 : ℤ),
      (x : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) = q} = {((0 : ℤ) : ℤ ⧸ _), ((2 : ℤ) : ℤ ⧸ _),
        ((4 : ℤ) : ℤ ⧸ _)} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Int.mem_zmultiples_iff] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eq]
      have : x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 4 := by omega
      rcases this with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by rw [Int.mem_zmultiples_iff]; omega, rfl⟩
      · exact ⟨8, by rw [Int.mem_zmultiples_iff]; omega, by rw [eq]; omega⟩
      · exact ⟨4, by rw [Int.mem_zmultiples_iff], rfl⟩
  refine ⟨Int.index_zmultiples 6, fun r => ?_, three, ?_, inter, index_inter⟩
  · simp only [Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe, Int.mem_zmultiples_iff,
      vadd_eq_add, Int.even_iff]
    constructor
    · rintro ⟨x, h1, h2⟩; omega
    · intro h; exact ⟨4 * r, by omega, by omega⟩
  · rw [three, Set.ncard_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> rw [Ne, eq] <;> omega

/-- `grp.cosets.index-of-intersection#orbit-of-k`: `H` acts by `h • gK = hgK`; the orbit of `K` and
its stabiliser; and the orbit of `gK` consists of the left cosets of `K` that lie in `HgK`. -/
theorem orbit_of_k {G : Type*} [Group G] (H K : Subgroup G) :
    (∀ (h : H) (g : G), h • (g : G ⧸ K) = ((h * g : G) : G ⧸ K)) ∧
    MulAction.orbit H ((1 : G) : G ⧸ K) = {q | ∃ h ∈ H, (h : G ⧸ K) = q} ∧
    (∀ h : H, h ∈ MulAction.stabilizer H ((1 : G) : G ⧸ K) ↔ (h : G) ∈ H ⊓ K) ∧
    (∀ g x : G, (x : G ⧸ K) ∈ MulAction.orbit H (g : G ⧸ K) ↔
      x • (K : Set G) ⊆ (H : Set G) * {g} * (K : Set G)) := by
  have act : ∀ (h : H) (g : G), h • (g : G ⧸ K) = ((h * g : G) : G ⧸ K) := fun _ _ => rfl
  refine ⟨act, ?_, fun h => ?_, fun g x => ⟨?_, fun s => ?_⟩⟩
  · ext q
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h, h.2, by simp only [act, mul_one]⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, by simp only [act, mul_one]⟩
  · rw [MulAction.mem_stabilizer_iff, act, mul_one, eq_comm, QuotientGroup.eq]
    simp
  · rintro ⟨h, e⟩ _ ⟨k, hk, rfl⟩
    have e' : (h * g : G)⁻¹ * x ∈ K := QuotientGroup.eq.mp e
    refine ⟨h * g, Set.mul_mem_mul h.2 rfl, (h * g : G)⁻¹ * x * k, K.mul_mem e' hk, ?_⟩
    simp [mul_assoc]
  · obtain ⟨_, ⟨h, hh, _, rfl, rfl⟩, k, hk, e⟩ := s ⟨1, K.one_mem, mul_one x⟩
    refine ⟨⟨h, hh⟩, QuotientGroup.eq.mpr ?_⟩
    simp only at e
    change (h * _)⁻¹ * x ∈ K
    rw [← e, inv_mul_cancel_left]; exact hk

/-- `grp.cosets.index-of-intersection#normal-inside`. -/
theorem normal_inside {G : Type*} [Group G] (H : Subgroup G) :
    (H.index ≠ 0 → ∃ N : Subgroup G, N.Normal ∧ N.index ≠ 0 ∧ N ≤ H) ∧
    (∀ g g' : G, g • (H : Set G) = g' • (H : Set G) →
      (fun x => g * x * g⁻¹) '' (H : Set G) = (fun x => g' * x * g'⁻¹) '' (H : Set G)) := by
  constructor
  · intro fin
    have : H.FiniteIndex := ⟨fin⟩
    exact ⟨H.normalCore, inferInstance, Subgroup.FiniteIndex.index_ne_zero, H.normalCore_le⟩
  · have half : ∀ g g' : G, g⁻¹ * g' ∈ H →
        (fun x => g' * x * g'⁻¹) '' (H : Set G) ⊆ (fun x => g * x * g⁻¹) '' (H : Set G) := by
      rintro g g' h _ ⟨x, hx, rfl⟩
      exact ⟨g⁻¹ * g' * x * (g⁻¹ * g')⁻¹, H.mul_mem (H.mul_mem h hx) (H.inv_mem h), by
        simp only; group⟩
    intro g g' e
    have mem : g⁻¹ * g' ∈ H := by
      have : g' ∈ g • (H : Set G) := e ▸ ⟨1, H.one_mem, mul_one g'⟩
      simpa [Set.mem_smul_set_iff_inv_smul_mem] using this
    exact (half g' g (by simpa using H.inv_mem mem)).antisymm (half g g' mem)

/-- `grp.cosets.index-of-intersection#subgroup-divides`. `L` is the subgroup `HK`. The equality of
indices holds without finiteness, as numbers with `0` for infinite. -/
theorem subgroup_divides {G : Type*} [Group G] (H K L : Subgroup G)
    (hL : (L : Set G) = (H : Set G) * (K : Set G)) :
    (H ⊓ K).relIndex H = K.relIndex L ∧ K.relIndex L * L.index = K.index ∧
    (K.index ≠ 0 → (H ⊓ K).relIndex H ≠ 0 ∧ (H ⊓ K).relIndex H ∣ K.index) := by
  have mem : ∀ x, x ∈ L ↔ x ∈ (H : Set G) * (K : Set G) := fun x => by rw [← hL]; rfl
  have le : K ≤ L := fun k hk => (mem k).mpr ⟨1, H.one_mem, k, hk, one_mul k⟩
  have e : (H ⊓ K).relIndex H = K.relIndex L := by
    rw [← L.inf_relIndex_left K, seen, seen]
    congr 1
    ext q
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h, (mem h).mpr ⟨h, hh, 1, K.one_mem, mul_one h⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h, hh, k, hk, rfl⟩ := (mem x).mp hx
      exact ⟨h, hh, QuotientGroup.eq.mpr (by simpa using hk)⟩
  have t := Subgroup.relIndex_mul_index le
  exact ⟨e, t, fun fin => ⟨(bound H K fin).1, e ▸ Dvd.intro _ t⟩⟩

/-- `grp.cosets.index-of-intersection#remainders`. -/
theorem remainders (m n : ℤ) (_hm : 0 < m) (hn : 0 < n) (co : ∀ d, 0 < d → d ∣ m → d ∣ n → d = 1) :
    (AddSubgroup.zmultiples m : Set ℤ) + (AddSubgroup.zmultiples n : Set ℤ) = Set.univ ∧
    ∀ r, 0 ≤ r → r < n → ∃ x ∈ AddSubgroup.zmultiples m, x % n = r := by
  have g : Int.gcd m n = 1 := by
    have := co (Int.gcd m n) (by exact_mod_cast Int.gcd_pos_of_ne_zero_right m hn.ne')
      (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)
    exact_mod_cast this
  obtain ⟨a, b, e⟩ := Int.isCoprime_iff_gcd_eq_one.mpr g
  constructor
  · refine Set.eq_univ_of_forall fun x => ⟨x * a * m, ?_, x * b * n, ?_, ?_⟩
    · exact Int.mem_zmultiples_iff.mpr (Dvd.intro_left _ rfl)
    · exact Int.mem_zmultiples_iff.mpr (Dvd.intro_left _ rfl)
    · simp only; linear_combination x * e
  · intro r h0 hr
    refine ⟨r * a * m, Int.mem_zmultiples_iff.mpr (Dvd.intro_left _ rfl), ?_⟩
    have : r * a * m = r + n * (-(r * b)) := by linear_combination r * e
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 hr]

/-- `grp.cosets.index-of-intersection#three-and-two`. -/
theorem three_and_two (H K : Subgroup (Equiv.Perm (Fin 3)))
    (hH : (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1})
    (hK : (K : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 2}) :
    (H ⊓ K).relIndex H = 2 ∧ K.index = 3 := by
  have cH : Nat.card H = 2 := by
    change (H : Set (Equiv.Perm (Fin 3))).ncard = 2
    rw [hH]; exact Set.ncard_pair (by decide)
  have cK : Nat.card K = 2 := by
    change (K : Set (Equiv.Perm (Fin 3))).ncard = 2
    rw [hK]; exact Set.ncard_pair (by decide)
  have six : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have bot : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    replace h1 : x ∈ (H : Set (Equiv.Perm (Fin 3))) := h1
    replace h2 : x ∈ (K : Set (Equiv.Perm (Fin 3))) := h2
    rw [hH] at h1
    rw [hK] at h2
    rcases h1 with rfl | rfl
    · exact Subgroup.one_mem _
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      exact absurd h2 (by decide)
  constructor
  · rw [bot, Subgroup.relIndex_bot_left, cH]
  · have := K.card_mul_index
    rw [cK, six] at this
    omega

end Arche.Drills.Claims.IndexOfIntersection
