import Arche.Drills.Items.ProductSubgroup

/-! Certificates for the fixed drills of `dev.grp.cosets.product-formula.permute`. Points `1, 2, 3, 4` are
`0, 1, 2, 3`, and permutations are composed from right to left. The symmetries of a triangle are the
permutations of its three corners. The join `⟨H, K⟩` is `H ⊔ K`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.SubgroupsPermute

open Arche.Drills.Claims.ProductSubgroup Arche.Drills.Items.ProductSubgroup

/-! ### Shared -/

/-- `HK = KH` exactly when `HK` is a subgroup. -/
theorem permute_iff {G : Type*} [Group G] (H K : Subgroup G) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) ↔
      ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) := by
  rw [criterion]
  exact ⟨fun e => e.symm.subset, fun h => (flip h).antisymm h⟩

/-- If `K` is normal, then `HK = KH`. -/
theorem permute_of_normal {G : Type*} [Group G] (H K : Subgroup G) (n : K.Normal) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  rw [permute_iff, criterion]
  rintro _ ⟨k, hk, h, hh, rfl⟩
  exact ⟨h, hh, h⁻¹ * k * h, by simpa using n.conj_mem k hk h⁻¹, by group⟩

/-- If `HK` is the whole group, then `HK = KH`. -/
theorem permute_of_full {G : Type*} [Group G] (H K : Subgroup G)
    (e : (H : Set G) * (K : Set G) = Set.univ) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  rw [← inv_product H K, e, Set.inv_univ]

/-- A turn of a triangle other than `e` and a reflection do not commute. -/
theorem turn_reflection : ∀ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → a ≠ 1 →
    Equiv.Perm.sign b = -1 → a * b ≠ b * a := by decide +kernel

/-! ### What does the equation say? -/

/-- `dev.grp.cosets.product-formula.permute/what-follows`. From `HK = KH` it follows that each `hk` is some
`k'h'`, and that `HK` is a subgroup, which is even the same as `HK = KH`. It does not follow that
`hk = kh`: the turns of a triangle permute with `{e, (1 2)}`, and no turn but `e` commutes with a
reflection. It does not follow that `H` or `K` is normal: if `HK` is the whole group, then `HK = KH`, and
`S₄` is the product of the stabiliser of `4` and the powers of `(1 2 3 4)`, neither of which is normal. -/
theorem what_follows :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) →
      (∀ h ∈ H, ∀ k ∈ K, ∃ h' ∈ H, ∃ k' ∈ K, h * k = k' * h') ∧
      (∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G))) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = {g | Equiv.Perm.sign g = 1} ∧
      (K : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) =
        (K : Set (Equiv.Perm (Fin 3))) * (H : Set (Equiv.Perm (Fin 3))) ∧
      ¬ ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 4)),
      (H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) = Set.univ ∧
      (H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) =
        (K : Set (Equiv.Perm (Fin 4))) * (H : Set (Equiv.Perm (Fin 4))) ∧
      ¬ (H.Normal ∨ K.Normal)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      ((H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) ↔
        ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ∧
      ((H : Set G) * (K : Set G) = Set.univ →
        (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))) ∧
    (∀ a b : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → a ≠ 1 → Equiv.Perm.sign b = -1 →
      a * b ≠ b * a) := by
  refine ⟨fun G _ H K e => ⟨fun h hh k hk => ?_, (permute_iff H K).mp e⟩,
    ⟨alternatingGroup (Fin 3), T3, ?_, rfl, ?_, fun c => ?_⟩,
    ⟨fix4, C4, fix4_mul_C4, permute_of_full _ _ fix4_mul_C4, ?_⟩,
    fun G _ H K => ⟨permute_iff H K, permute_of_full H K⟩, turn_reflection⟩
  · obtain ⟨k', hk', h', hh', e'⟩ := e ▸ Set.mul_mem_mul hh hk
    exact ⟨h', hh', k', hk', e'.symm⟩
  · ext g; exact Equiv.Perm.mem_alternatingGroup
  · exact (permute_of_normal T3 (alternatingGroup (Fin 3)) inferInstance).symm
  · exact turn_reflection c[0, 1, 2] (Equiv.swap 0 1) (by decide) (by decide) (by decide)
      (c _ (Equiv.Perm.mem_alternatingGroup.mpr (by decide)) _ (Or.inr rfl))
  · rintro (n | n)
    · exact conj_fix4.2 (n.conj_mem _ conj_fix4.1 _)
    · exact conj_C4 (n.conj_mem _ (Subgroup.mem_zpowers _) _)

/-! ### Push into the interval -/

/-- `dev.grp.cosets.product-formula.permute/clamp`: the three numbers, the same in the other order, and
that the order never matters if the lower end is not above the upper one. A number between the ends
stays. -/
theorem clamp :
    (min 5 (max 1 2) = 2 ∧ min 5 (max 3 2) = 3 ∧ min 5 (max 7 2) = 5) ∧
    (max (min 5 1) 2 = 2 ∧ max (min 5 3) 2 = 3 ∧ max (min 5 7) 2 = 5) ∧
    (∀ a b c : ℤ, c ≤ a → min a (max b c) = max (min a b) c) ∧
    (∀ a b c : ℤ, c ≤ b → b ≤ a → min a (max b c) = b) := by
  refine ⟨by decide, by decide, fun a b c h => ?_, fun a b c h h' => ?_⟩ <;> omega

/-- `dev.grp.cosets.product-formula.permute/gcd-lcm`: the four numbers, the factorisations, and the
exponents of `2`, `3` and `5` in the result, each found by pushing the exponent in `12` into the interval
from the exponent in `10` to the exponent in `40`. -/
theorem gcd_lcm :
    (Nat.lcm 12 10 = 60 ∧ Nat.gcd 40 (Nat.lcm 12 10) = 20 ∧ Nat.gcd 40 12 = 4 ∧
      Nat.lcm (Nat.gcd 40 12) 10 = 20) ∧
    10 ∣ 40 ∧
    (40 = 2 ^ 3 * 3 ^ 0 * 5 ^ 1 ∧ 12 = 2 ^ 2 * 3 ^ 1 * 5 ^ 0 ∧ 10 = 2 ^ 1 * 3 ^ 0 * 5 ^ 1) ∧
    (min 3 (max 2 1) = 2 ∧ min 0 (max 1 0) = 0 ∧ min 1 (max 0 1) = 1) ∧
    20 = 2 ^ 2 * 3 ^ 0 * 5 ^ 1 := by
  decide

/-! ### Enough for the law with joins -/

/-- If `HK = KH`, then the join of `H` and `K` consists of the products. -/
theorem mem_join {G : Type*} [Group G] {H K : Subgroup G}
    (e : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  obtain ⟨M, hM⟩ := (permute_iff H K).mp e
  have le : H ⊔ K ≤ M := by
    refine sup_le (fun h hh => ?_) fun k hk => ?_
    · rw [← SetLike.mem_coe, hM]; exact ⟨h, hh, 1, K.one_mem, mul_one h⟩
    · rw [← SetLike.mem_coe, hM]; exact ⟨1, H.one_mem, k, hk, one_mul k⟩
  have := le hx
  rwa [← SetLike.mem_coe, hM] at this

/-- The law for joins, for `H ≤ L` and `HK = KH`. -/
theorem join_law {G : Type*} [Group G] (H K L : Subgroup G) (hL : H ≤ L)
    (e : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L := by
  refine le_antisymm (sup_le (le_inf le_sup_left hL) (inf_le_inf_right L le_sup_right)) ?_
  rintro x ⟨hx, hxL⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := mem_join e hx
  exact Subgroup.mul_mem_sup hh ⟨hk, (L.mul_mem_cancel_left (hL hh)).mp hxL⟩

/-- `{e, s, r², sr²}` in the symmetries of a square, where `r²` is the half turn. -/
def middle : Subgroup (DihedralGroup 4) where
  carrier := {x | x = 1 ∨ x = .sr 0 ∨ x = .r 2 ∨ x = .sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have : ∀ x y : DihedralGroup 4, (x = 1 ∨ x = .sr 0 ∨ x = .r 2 ∨ x = .sr 2) →
        (y = 1 ∨ y = .sr 0 ∨ y = .r 2 ∨ y = .sr 2) →
        (x * y = 1 ∨ x * y = .sr 0 ∨ x * y = .r 2 ∨ x * y = .sr 2) := by decide +kernel
    exact fun {x y} => this x y
  inv_mem' := by
    have : ∀ x : DihedralGroup 4, (x = 1 ∨ x = .sr 0 ∨ x = .r 2 ∨ x = .sr 2) →
        (x⁻¹ = 1 ∨ x⁻¹ = .sr 0 ∨ x⁻¹ = .r 2 ∨ x⁻¹ = .sr 2) := by decide +kernel
    exact fun {x} => this x

theorem middle_normal : middle.Normal := by
  have : ∀ x : DihedralGroup 4, (x = 1 ∨ x = .sr 0 ∨ x = .r 2 ∨ x = .sr 2) →
      ∀ g : DihedralGroup 4, (g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = .sr 0 ∨ g * x * g⁻¹ = .r 2 ∨
        g * x * g⁻¹ = .sr 2) := by decide +kernel
  exact ⟨this⟩

/-- `dev.grp.cosets.product-formula.permute/which-condition`, for `H ≤ L`. The law
`⟨H, K ∩ L⟩ = ⟨H, K⟩ ∩ L` holds if `HK = KH`; if `K` is normal, for then `HK = KH`; and if `K ≤ L`, for
then both sides are `⟨H, K⟩`. That `L` is normal is not enough. In the symmetries of a square let `s = sr 0`
and `t = sr 1`; the axes of `sr i` and `sr (i + 1)` are neighbours, as `st` is a quarter turn, and `sr 2` is
the product of `s` and the half turn `r 2`. With `H = {e, s}`, `K = {e, t}` and `L = {e, s, r 2, sr 2}`, which
is normal, the left side is `H` and the right side is `L`, and `H ≠ L`. -/
theorem which_condition :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), H ≤ L →
      ((H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
      (K.Normal → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L) ∧
      (K ≤ L → H ⊔ (K ⊓ L) = (H ⊔ K) ⊓ L)) ∧
    (∃ H K L : Subgroup (DihedralGroup 4),
      (H : Set (DihedralGroup 4)) = {1, .sr 0} ∧ (K : Set (DihedralGroup 4)) = {1, .sr 1} ∧
      (L : Set (DihedralGroup 4)) = {1, .sr 0, .r 2, .sr 2} ∧
      H ≤ L ∧ L.Normal ∧ H ⊔ (K ⊓ L) = H ∧ (H ⊔ K) ⊓ L = L ∧ H ⊔ (K ⊓ L) ≠ (H ⊔ K) ⊓ L) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G),
      (K.Normal → (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
      (H ≤ L → K ≤ L → H ⊔ (K ⊓ L) = H ⊔ K ∧ (H ⊔ K) ⊓ L = H ⊔ K)) ∧
    ((.sr 0 * .sr 1 : DihedralGroup 4) = .r 1 ∧ (.sr 0 * .r 2 : DihedralGroup 4) = .sr 2 ∧
      (.sr 0 * .sr 2 : DihedralGroup 4) = .r 2) := by
  have below : ∀ (G : Type _) [Group G] (H K L : Subgroup G), H ≤ L → K ≤ L →
      H ⊔ (K ⊓ L) = H ⊔ K ∧ (H ⊔ K) ⊓ L = H ⊔ K := fun G _ H K L hH hK =>
    ⟨by rw [inf_eq_left.mpr hK], inf_eq_left.mpr (sup_le hH hK)⟩
  refine ⟨fun G _ H K L hL => ⟨join_law H K L hL, fun n => join_law H K L hL (permute_of_normal H K n),
    fun hK => by rw [inf_eq_left.mpr hK, inf_eq_left.mpr (sup_le hL hK)]⟩, ?_,
    fun G _ H K L => ⟨permute_of_normal H K, below G H K L⟩, by decide⟩
  let H := pair (.sr 0 : DihedralGroup 4) (by decide)
  let K := pair (.sr 1 : DihedralGroup 4) (by decide)
  have hH : ∀ x, x ∈ H ↔ x = 1 ∨ x = .sr 0 := fun _ => Iff.rfl
  have hK : ∀ x, x ∈ K ↔ x = 1 ∨ x = .sr 1 := fun _ => Iff.rfl
  have hM : ∀ x, x ∈ middle ↔ x = 1 ∨ x = .sr 0 ∨ x = .r 2 ∨ x = .sr 2 := fun _ => Iff.rfl
  have le : H ≤ middle := by
    intro x hx
    rcases (hH x).mp hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have meet : K ⊓ middle = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rw [Subgroup.mem_bot]
    rcases (hK x).mp h1 with rfl | rfl
    · rfl
    · exact absurd ((hM _).mp h2) (by decide)
  have full : H ⊔ K = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    have s : (.sr 0 : DihedralGroup 4) ∈ H ⊔ K :=
      (le_sup_left : H ≤ H ⊔ K) ((hH _).mpr (Or.inr rfl))
    have t : (.sr 1 : DihedralGroup 4) ∈ H ⊔ K :=
      (le_sup_right : K ≤ H ⊔ K) ((hK _).mpr (Or.inr rfl))
    have all : ∀ x : DihedralGroup 4, ∃ i : Fin 4,
        x = (.sr 0 * .sr 1) ^ (i : ℕ) ∨ x = .sr 0 * (.sr 0 * .sr 1) ^ (i : ℕ) := by decide +kernel
    obtain ⟨i, rfl | rfl⟩ := all x
    · exact Subgroup.pow_mem _ (Subgroup.mul_mem _ s t) _
    · exact Subgroup.mul_mem _ s (Subgroup.pow_mem _ (Subgroup.mul_mem _ s t) _)
  have l : H ⊔ (K ⊓ middle) = H := by rw [meet, sup_bot_eq]
  have r : (H ⊔ K) ⊓ middle = middle := by rw [full, top_inf_eq]
  refine ⟨H, K, middle, rfl, rfl, rfl, le, middle_normal, l, r, ?_⟩
  rw [l, r]
  intro e
  have : (.r 2 : DihedralGroup 4) ∈ H := e ▸ (hM _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  exact absurd ((hH _).mp this) (by decide)

/-! ### A subgroup and its conjugate -/

/-- The conjugate `gMg⁻¹`. -/
abbrev conj {G : Type*} [Group G] (g : G) (M : Subgroup G) : Subgroup G :=
  M.map (MulAut.conj g).toMonoidHom

/-- No group is the product of a proper subgroup and one of its conjugates. -/
theorem product_ne {G : Type*} [Group G] (M : Subgroup G) (proper : M ≠ ⊤) (g : G) :
    (M : Set G) * (conj g M : Set G) ≠ Set.univ :=
  fun e => proper (conjugates M g e)

/-- If `gMg⁻¹` lies in `M` and is not `M`, then `M` lies strictly inside `g⁻¹Mg`. -/
theorem above {G : Type*} [Group G] (M : Subgroup G) (g : G) (le : conj g M ≤ M)
    (ne : conj g M ≠ M) : M < conj g⁻¹ M := by
  refine lt_of_le_of_ne (fun x hx => ⟨g * x * g⁻¹, le ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩)
    fun e => ne (le_antisymm le fun x hx => ?_)
  have : g⁻¹ * x * g ∈ M := by
    rw [e]; exact ⟨x, hx, by simp⟩
  exact ⟨_, this, by simp [mul_assoc]⟩

/-- A conjugate of a proper subgroup is proper. -/
theorem conj_proper {G : Type*} [Group G] (M : Subgroup G) (proper : M ≠ ⊤) (g : G) :
    conj g M ≠ ⊤ := by
  intro top
  refine proper ((Subgroup.eq_top_iff' M).mpr fun x => ?_)
  obtain ⟨y, hy, e⟩ := top.symm ▸ Subgroup.mem_top (g * x * g⁻¹)
  have : y = x := by simpa [mul_assoc] using e
  exact this ▸ hy

/-- A conjugate of a maximal subgroup that lies in it is equal to it. -/
theorem not_below {G : Type*} [Group G] (M : Subgroup G) (max : IsCoatom M) (g : G)
    (ne : conj g M ≠ M) : ¬ conj g M ≤ M :=
  fun le => conj_proper M max.1 g⁻¹ (max.2 _ (above M g le ne))

/-- `{e, (1 2)}` is maximal in `S₃`, and its conjugate by `(1 2 3)` is another subgroup. -/
theorem T3_maximal : IsCoatom T3 ∧ conj c[0, 1, 2] T3 ≠ T3 := by
  constructor
  · refine Subgroup.isCoatom_of_index_prime ?_
    have two : Nat.card T3 = 2 := by
      change (T3 : Set (Equiv.Perm (Fin 3))).ncard = 2
      exact Set.ncard_pair (by decide)
    have six : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have := T3.card_mul_index
    rw [two, six] at this
    have : T3.index = 3 := by omega
    rw [this]; exact Nat.prime_three
  · intro e
    have m : c[0, 1, 2] * Equiv.swap 0 1 * (c[0, 1, 2])⁻¹ ∈ T3 := by
      rw [← e]; exact ⟨_, Or.inr rfl, rfl⟩
    have m' : (c[0, 1, 2] * Equiv.swap 0 1 * (c[0, 1, 2])⁻¹ : Equiv.Perm (Fin 3)) = 1 ∨
      (c[0, 1, 2] * Equiv.swap 0 1 * (c[0, 1, 2])⁻¹ : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 := m
    revert m'; decide

/-- `dev.grp.cosets.product-formula.permute/maximal-not-normal`, in every group, finite or not. If `M` is
maximal and `N = gMg⁻¹ ≠ M`, then `⟨M, N⟩ = G` and `MN ≠ G`. So the first and the third option are never
true, and the answer does not depend on `G` and `M`. The steps: `N ≤ M` would give `M < g⁻¹Mg` with a
proper subgroup `g⁻¹Mg`; and `MN ≠ G` for every proper subgroup `M`, maximal or not. Such an `M` exists
in `S₃`. -/
theorem maximal_not_normal :
    (∀ (G : Type*) [Group G] (M : Subgroup G) (g : G), IsCoatom M → conj g M ≠ M →
      (M ⊔ conj g M = ⊤ ∧ (M : Set G) * (conj g M : Set G) ≠ Set.univ) ∧
      ¬ (M ⊔ conj g M = ⊤ ∧ (M : Set G) * (conj g M : Set G) = Set.univ) ∧
      ¬ (M ⊔ conj g M ≠ ⊤ ∧ (M : Set G) * (conj g M : Set G) ≠ Set.univ)) ∧
    (∀ (G : Type*) [Group G] (M : Subgroup G) (g : G), conj g M ≠ M →
      (conj g M ≤ M → M < conj g⁻¹ M) ∧ (M ≠ ⊤ → conj g⁻¹ M ≠ ⊤) ∧
      (IsCoatom M → ¬ conj g M ≤ M)) ∧
    (∀ (G : Type*) [Group G] (M : Subgroup G) (g : G), M ≠ ⊤ →
      (M : Set G) * (conj g M : Set G) ≠ Set.univ) ∧
    (∃ (M : Subgroup (Equiv.Perm (Fin 3))) (g : Equiv.Perm (Fin 3)),
      IsCoatom M ∧ conj g M ≠ M) := by
  refine ⟨fun G _ M g max ne => ?_, fun G _ M g ne => ⟨fun le => above M g le ne,
    fun p => conj_proper M p g⁻¹, fun max => not_below M max g ne⟩, fun G _ M g p => product_ne M p g,
    T3, _, T3_maximal⟩
  have join : M ⊔ conj g M = ⊤ :=
    max.2 _ (lt_of_le_of_ne le_sup_left fun e =>
      not_below M max g ne (le_sup_right.trans e.symm.le))
  have prod := product_ne M max.1 g
  exact ⟨⟨join, prod⟩, fun h => prod h.2, fun h => h.1 join⟩

/-! ### Permuting with everything -/

/-- A maximal subgroup that permutes with its conjugates is normal: the products `B(gBg⁻¹)` form a
subgroup above `B`, and it is not the whole group. -/
theorem maximal_normal {G : Type*} [Group G] (B : Subgroup G) (m : IsCoatom B)
    (e : ∀ g : G, (B : Set G) * (conj g B : Set G) = (conj g B : Set G) * (B : Set G)) :
    B.Normal := by
  refine ⟨fun x hx g => ?_⟩
  by_cases ne : conj g B = B
  · have : g * x * g⁻¹ ∈ conj g B := ⟨x, hx, rfl⟩
    rwa [ne] at this
  · exfalso
    have join : B ⊔ conj g B = ⊤ :=
      m.2 _ (lt_of_le_of_ne le_sup_left fun e' =>
        not_below B m g ne (le_sup_right.trans e'.symm.le))
    refine product_ne B m.1 g (Set.eq_univ_of_forall fun y => ?_)
    exact mem_join (e g) (join.symm ▸ Subgroup.mem_top y)

/-- The map `t ↦ ut + v` from `ℤ/8` to itself, with `u = 5` if `five` is true, and `u = 1` if not. -/
@[ext] structure Aff where
  five : Bool
  v : ZMod 8
deriving DecidableEq, Fintype

namespace Aff

/-- The factor `u`. -/
def u (x : Aff) : ZMod 8 := if x.five then 5 else 1

/-- The value of the map at `t`. -/
def at_ (x : Aff) (t : ZMod 8) : ZMod 8 := x.u * t + x.v

instance : Mul Aff := ⟨fun x y => ⟨xor x.five y.five, x.u * y.v + x.v⟩⟩
instance : One Aff := ⟨⟨false, 0⟩⟩
instance : Inv Aff := ⟨fun x => ⟨x.five, -(x.u * x.v)⟩⟩

/-- The `16` maps form a group. -/
instance : Group Aff := Group.ofLeftAxioms (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The product is composition, the right factor first, and different elements are different maps. -/
theorem at_mul : (∀ x y : Aff, ∀ t, (x * y).at_ t = x.at_ (y.at_ t)) ∧
    ∀ x y : Aff, (∀ t, x.at_ t = y.at_ t) → x = y := by
  constructor <;> decide +kernel

/-- The map `t ↦ 5t`. -/
def b : Aff := ⟨true, 0⟩

/-- Conjugating by `b` raises each element to its fifth power. -/
theorem conj_b : ∀ x : Aff, b * x * b⁻¹ = x ^ 5 := by decide +kernel

/-- The subgroup `{e, b}`. -/
def B : Subgroup Aff := pair b (by decide)

/-- `B` permutes with every subgroup `X`, since `b` takes `X` into itself. -/
theorem B_permutes (X : Subgroup Aff) :
    (B : Set Aff) * (X : Set Aff) = (X : Set Aff) * (B : Set Aff) := by
  symm
  rw [permute_iff, criterion]
  rintro _ ⟨c, hc, x, hx, rfl⟩
  rcases hc with rfl | rfl
  · exact ⟨x, hx, 1, B.one_mem, by simp⟩
  · refine ⟨x ^ 5, X.pow_mem hx 5, b, Or.inr rfl, ?_⟩
    simp only [← conj_b, inv_mul_cancel_right]

theorem B_not_normal : ¬ B.Normal := by
  intro n
  have m : (⟨false, 1⟩ * b * (⟨false, 1⟩ : Aff)⁻¹) = 1 ∨ (⟨false, 1⟩ * b * (⟨false, 1⟩ : Aff)⁻¹) = b :=
    n.conj_mem b (Or.inr rfl) ⟨false, 1⟩
  revert m; decide +kernel

end Aff

/-- `dev.grp.cosets.product-formula.permute/with-every-subgroup`. Let `BX = XB` for every subgroup `X`. Then
each `BX` is a subgroup, and this is even the same as `BX = XB`. If `B` is maximal, then `B` is normal;
for this it is enough that `B` permutes with its conjugates. It does not follow that `bX = Xb` for all `X`
and `b`: take for `B` the whole group `S₃`, for `b` any turn but `e`, and for `X` the subgroup of `e` and
any reflection. And `B` need not be normal: in the group of the `16` maps `t ↦ ut + v` of `ℤ/8` with
`u = 1` or `5`, the subgroup of `e` and `t ↦ 5t` permutes with every subgroup and is not normal. -/
theorem with_every_subgroup :
    (∀ (G : Type*) [Group G] (B : Subgroup G),
      (∀ X : Subgroup G, (B : Set G) * (X : Set G) = (X : Set G) * (B : Set G)) →
      (∀ X : Subgroup G, ∃ L : Subgroup G, (L : Set G) = (B : Set G) * (X : Set G)) ∧
      (IsCoatom B → B.Normal)) ∧
    (∃ B : Subgroup (Equiv.Perm (Fin 3)),
      (∀ X : Subgroup (Equiv.Perm (Fin 3)), (B : Set (Equiv.Perm (Fin 3))) * (X : Set _) =
        (X : Set (Equiv.Perm (Fin 3))) * (B : Set _)) ∧
      ¬ ∀ X : Subgroup (Equiv.Perm (Fin 3)), ∀ b ∈ B,
        ({b} : Set (Equiv.Perm (Fin 3))) * (X : Set _) = (X : Set (Equiv.Perm (Fin 3))) * {b}) ∧
    (∃ B : Subgroup Aff, (∀ X : Subgroup Aff, (B : Set Aff) * (X : Set Aff) =
        (X : Set Aff) * (B : Set Aff)) ∧
      ¬ B.Normal ∧ Nat.card B = 2 ∧ Nat.card Aff = 16) ∧
    (∀ (G : Type*) [Group G] (B : Subgroup G),
      (∀ X : Subgroup G, (B : Set G) * (X : Set G) = (X : Set G) * (B : Set G) ↔
        ∃ L : Subgroup G, (L : Set G) = (B : Set G) * (X : Set G)) ∧
      (IsCoatom B → (∀ g : G, (B : Set G) * (conj g B : Set G) = (conj g B : Set G) * (B : Set G)) →
        B.Normal)) ∧
    (∀ a s : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → a ≠ 1 → Equiv.Perm.sign s = -1 →
      ({a} : Set (Equiv.Perm (Fin 3))) * {1, s} ≠ {1, s} * {a}) := by
  have move : ∀ a s : Equiv.Perm (Fin 3), Equiv.Perm.sign a = 1 → a ≠ 1 →
      Equiv.Perm.sign s = -1 →
      ({a} : Set (Equiv.Perm (Fin 3))) * {1, s} ≠ {1, s} * {a} := by
    intro a s h1 h2 h3 e
    have m : a * s ∈ ({1, s} : Set (Equiv.Perm (Fin 3))) * {a} :=
      e ▸ Set.mul_mem_mul rfl (Or.inr rfl)
    obtain ⟨y, rfl | rfl, _, rfl, h⟩ := m
    · have : s = 1 := by simpa using h.symm
      rw [this] at h3; revert h3; decide
    · exact turn_reflection _ _ h1 h2 h3 h.symm
  refine ⟨fun G _ B e => ⟨fun X => (permute_iff B X).mp (e X), fun m => maximal_normal B m fun g => e _⟩,
    ⟨⊤, fun X => ?_, fun h => ?_⟩, ⟨Aff.B, Aff.B_permutes, Aff.B_not_normal, ?_, ?_⟩,
    fun G _ B => ⟨fun X => permute_iff B X, maximal_normal B⟩, move⟩
  · exact (permute_of_normal X ⊤ inferInstance).symm
  · exact move c[0, 1, 2] (Equiv.swap 0 1) (by decide) (by decide) (by decide)
      (h T3 c[0, 1, 2] (Subgroup.mem_top _))
  · change (Aff.B : Set Aff).ncard = 2
    exact Set.ncard_pair (by decide)
  · rw [Nat.card_eq_fintype_card]; decide +kernel

end Arche.Drills.Items.SubgroupsPermute
