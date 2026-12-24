import Mathlib

/-! Certificates for the fixed drills of `grp.cosets.dedekind-law`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.Dedekind

/-- The law, with `L` a subgroup, `H` any subset of `L` and `K` any subset. -/
theorem law {G : Type*} [Group G] (H K : Set G) (L : Subgroup G) (hHL : H ⊆ L) :
    H * (K ∩ L) = H * K ∩ L := by
  ext x
  constructor
  · rintro ⟨h, hh, k, ⟨hk, hl⟩, rfl⟩
    exact ⟨⟨h, hh, k, hk, rfl⟩, L.mul_mem (hHL hh) hl⟩
  · rintro ⟨⟨h, hh, k, hk, rfl⟩, hx⟩
    exact ⟨h, hh, k, ⟨hk, (L.mul_mem_cancel_left (hHL hh)).mp hx⟩, rfl⟩

/-! ### Work out both sides -/

theorem inf_eq (a b c : ℤ) (h : ∀ x, a ∣ x ∧ b ∣ x ↔ c ∣ x) :
    AddSubgroup.zmultiples a ⊓ AddSubgroup.zmultiples b = AddSubgroup.zmultiples c := by
  ext x
  simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
  exact h x

/-- `aℤ + bℤ = cℤ`, as sets, if `c` divides both and is a combination of them. -/
theorem add_eq (a b c u v : ℤ) (ha : c ∣ a) (hb : c ∣ b) (h : c = a * u + b * v) :
    (AddSubgroup.zmultiples a : Set ℤ) + (AddSubgroup.zmultiples b : Set ℤ) =
      AddSubgroup.zmultiples c := by
  ext x
  simp only [Set.mem_add, SetLike.mem_coe, Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact dvd_add (ha.trans hy) (hb.trans hz)
  · rintro ⟨k, rfl⟩
    exact ⟨a * (u * k), dvd_mul_right _ _, b * (v * k), dvd_mul_right _ _, by rw [h]; ring⟩

/-- A subgroup of `ℤ` is `mℤ` for at most one `m > 0`. -/
theorem generator_unique (m n : ℤ) (hm : 0 < m) (hn : 0 < n)
    (h : AddSubgroup.zmultiples m = AddSubgroup.zmultiples n) : m = n := by
  have h1 : n ∣ m := by
    rw [← Int.mem_zmultiples_iff, ← h]; exact AddSubgroup.mem_zmultiples m
  have h2 : m ∣ n := by
    rw [← Int.mem_zmultiples_iff, h]; exact AddSubgroup.mem_zmultiples n
  exact Int.dvd_antisymm hm.le hn.le h2 h1

/-- `grp.cosets.dedekind-law/both-sides`: for `H = 30ℤ`, `K = 4ℤ`, `L = 6ℤ` we have `H ≤ L`,
`K ∩ L = 12ℤ`, `H + (K ∩ L) = 6ℤ`, `H + K = 2ℤ` and `(H + K) ∩ L = 6ℤ`, and the positive generator
is determined by the subgroup. -/
theorem both_sides :
    AddSubgroup.zmultiples (30 : ℤ) ≤ AddSubgroup.zmultiples 6 ∧
    AddSubgroup.zmultiples (4 : ℤ) ⊓ AddSubgroup.zmultiples 6 = AddSubgroup.zmultiples 12 ∧
    (AddSubgroup.zmultiples (30 : ℤ) : Set ℤ) +
      ((AddSubgroup.zmultiples 4 ⊓ AddSubgroup.zmultiples 6 : AddSubgroup ℤ) : Set ℤ) =
      AddSubgroup.zmultiples (6 : ℤ) ∧
    (AddSubgroup.zmultiples (30 : ℤ) : Set ℤ) + (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ) =
      AddSubgroup.zmultiples (2 : ℤ) ∧
    ((AddSubgroup.zmultiples (30 : ℤ) : Set ℤ) + (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ)) ∩
      (AddSubgroup.zmultiples (6 : ℤ) : Set ℤ) = AddSubgroup.zmultiples (6 : ℤ) ∧
    (Int.gcd 30 12 = 6 ∧ Int.gcd 30 4 = 2) ∧
    (∀ m n : ℤ, 0 < m → 0 < n →
      AddSubgroup.zmultiples m = AddSubgroup.zmultiples n → m = n) := by
  have i := inf_eq 4 6 12 (by omega)
  have s := add_eq 30 4 2 1 (-7) (by decide) (by decide) (by decide)
  refine ⟨?_, i, ?_, s, ?_, by decide, generator_unique⟩
  · intro x
    simp only [Int.mem_zmultiples_iff]; omega
  · rw [i]; exact add_eq 30 12 6 1 (-2) (by decide) (by decide) (by decide)
  · rw [s, ← AddSubgroup.coe_inf, inf_eq 2 6 6 (by omega)]

/-! ### Three lines in the plane -/

/-- For three different lines `H`, `K`, `L` through the origin of the plane, `H + (K ∩ L) = H`,
`(H + K) ∩ L = L`, `H + K` is the whole plane, and `H ≠ L`; two of them meet in the origin only. -/
theorem three_lines (H K L : Submodule ℝ (ℝ × ℝ)) (hH : Module.finrank ℝ H = 1)
    (hK : Module.finrank ℝ K = 1) (hL : Module.finrank ℝ L = 1)
    (hHK : H ≠ K) (hKL : K ≠ L) (hHL : H ≠ L) :
    K ⊓ L = ⊥ ∧
    (H : Set (ℝ × ℝ)) + ((K : Set (ℝ × ℝ)) ∩ L) = H ∧
    ((H : Set (ℝ × ℝ)) + K) ∩ L = L ∧
    (H : Set (ℝ × ℝ)) + (K : Set (ℝ × ℝ)) = Set.univ ∧ (H : Set (ℝ × ℝ)) ≠ L := by
  have meet : ∀ A B : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ A = 1 → Module.finrank ℝ B = 1 →
      A ≠ B → A ⊓ B = ⊥ := by
    intro A B hA hB ne
    by_contra h
    have pos : Module.finrank ℝ (A ⊓ B : Submodule ℝ (ℝ × ℝ)) ≠ 0 := by
      rwa [Ne, Submodule.finrank_eq_zero]
    have e1 : A ⊓ B = A := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have e2 : A ⊓ B = B := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact ne (e1.symm.trans e2)
  have b := meet K L hK hL hKL
  have top : H ⊔ K = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq H K
    rw [meet H K hH hK hHK, finrank_bot, hH, hK] at this
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  have u : (H : Set (ℝ × ℝ)) + (K : Set (ℝ × ℝ)) = Set.univ := by
    rw [← Submodule.coe_sup, top]; rfl
  refine ⟨b, ?_, by rw [u, Set.univ_inter], u, fun h => hHL (SetLike.coe_injective h)⟩
  rw [← Submodule.coe_inf, b]
  simp

/-- Three different lines through the origin exist. -/
theorem lines_exist : ∃ H K L : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ H = 1 ∧
    Module.finrank ℝ K = 1 ∧ Module.finrank ℝ L = 1 ∧ H ≠ K ∧ K ≠ L ∧ H ≠ L := by
  have ne : ∀ v w : ℝ × ℝ, v.1 * w.2 ≠ v.2 * w.1 →
      Submodule.span ℝ {v} ≠ Submodule.span ℝ {w} := by
    intro v w h e
    have : v ∈ Submodule.span ℝ {w} := e ▸ Submodule.mem_span_singleton_self v
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp this
    apply h; simp; ring
  exact ⟨Submodule.span ℝ {(1, 0)}, Submodule.span ℝ {(0, 1)}, Submodule.span ℝ {(1, 1)},
    finrank_span_singleton (by simp), finrank_span_singleton (by simp),
    finrank_span_singleton (by simp), ne _ _ (by simp), ne _ _ (by simp), ne _ _ (by simp)⟩

/-- A subspace of the plane, as a subgroup of its additive group written multiplicatively. -/
abbrev toG (U : Submodule ℝ (ℝ × ℝ)) : Subgroup (Multiplicative (ℝ × ℝ)) :=
  U.toAddSubgroup.toSubgroup

/-- Three subgroups of one group as the explanation of the fault asks for them. -/
theorem example_exists : ∃ H K L : Subgroup (Multiplicative (ℝ × ℝ)),
    (H : Set (Multiplicative (ℝ × ℝ))) * (K : Set (Multiplicative (ℝ × ℝ))) =
      Set.univ ∧ L ≠ ⊥ ∧ K ⊓ L = ⊥ ∧ H ⊓ L = ⊥ := by
  obtain ⟨H, K, L, hH, hK, hL, a, b, c⟩ := lines_exist
  have h1 := three_lines H K L hH hK hL a b c
  have h2 := three_lines K H L hK hH hL a.symm c b
  have bot : ∀ U V : Submodule ℝ (ℝ × ℝ), U ⊓ V = ⊥ → toG U ⊓ toG V = ⊥ := by
    intro U V h
    rw [eq_bot_iff]
    intro x hx
    have : Multiplicative.toAdd x ∈ U ⊓ V := hx
    rw [h] at this
    exact this
  refine ⟨toG H, toG K, toG L, h1.2.2.2.1, ?_, bot K L h1.1, bot H L h2.1⟩
  intro h
  have : L = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : Multiplicative.ofAdd x ∈ toG L := hx
    rw [h] at this
    exact this
  rw [this, finrank_bot] at hL
  omega

/-! ### What the containment does -/

/-- `grp.cosets.dedekind-law/fault-any-three`: the first two lines hold for any three subgroups. The
third does not follow: `x = hk` can lie in `L` with neither `h⁻¹` nor `k` in `L`. The last line
follows from the third, and with `H ≤ L` the third holds. Whenever `HK = G`, `L ≠ {e}`,
`K ∩ L = {e}` and `H ∩ L = {e}`, one side is `L`, the other is `H`, and the claimed inclusion
fails; such subgroups exist. -/
theorem fault_any_three :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G) (x : G), x ∈ (H : Set G) * K ∩ L →
      (∃ h ∈ H, ∃ k ∈ K, x = h * k) ∧
      ∀ h ∈ H, ∀ k ∈ K, x = h * k →
        k = h⁻¹ * x ∧
        (h⁻¹ ∈ L ∧ x ∈ L → k ∈ L) ∧
        (k ∈ L → k ∈ K ⊓ L ∧ x ∈ (H : Set G) * ((K ⊓ L : Subgroup G) : Set G)) ∧
        (H ≤ L → h⁻¹ ∈ L ∧ x ∈ L)) ∧
    (¬ ∀ (G : Type) [Group G] (H K L : Subgroup G) (x : G), x ∈ (H : Set G) * K ∩ L →
      ∀ h ∈ H, ∀ k ∈ K, x = h * k → h⁻¹ ∈ L ∨ k ∈ L) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G), (H : Set G) * (K : Set G) = Set.univ → L ≠ ⊥ →
      K ⊓ L = ⊥ → H ⊓ L = ⊥ →
        (H : Set G) * K ∩ L = L ∧ (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = H ∧
        ¬ (H : Set G) * K ∩ L ⊆ (H : Set G) * ((K ⊓ L : Subgroup G) : Set G)) ∧
    (∃ H K L : Subgroup (Multiplicative (ℝ × ℝ)),
      (H : Set (Multiplicative (ℝ × ℝ))) * (K : Set (Multiplicative (ℝ × ℝ))) =
      Set.univ ∧ L ≠ ⊥ ∧ K ⊓ L = ⊥ ∧ H ⊓ L = ⊥) := by
  refine ⟨?_, ?_, ?_, example_exists⟩
  · rintro G _ H K L x ⟨⟨h, hh, k, hk, e⟩, hx⟩
    refine ⟨⟨h, hh, k, hk, e.symm⟩, ?_⟩
    rintro h hh k hk rfl
    exact ⟨by simp, fun a => by simpa using L.mul_mem a.1 a.2,
      fun a => ⟨⟨hk, a⟩, h, hh, k, ⟨hk, a⟩, rfl⟩, fun a => ⟨L.inv_mem (a hh), hx⟩⟩
  · intro all
    obtain ⟨H, K, L, u, hL, hKL, hHL⟩ := example_exists
    obtain ⟨⟨x, hx⟩, ne'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hL
    have ne : x ≠ 1 := fun e => ne' (Subtype.ext e)
    obtain ⟨h, hh, k, hk, e⟩ : (x : Multiplicative (ℝ × ℝ)) ∈
        (H : Set (Multiplicative (ℝ × ℝ))) * K := by rw [u]; trivial
    have e' : (x : Multiplicative (ℝ × ℝ)) = h * k := e.symm
    have iff : h⁻¹ ∈ L ↔ k ∈ L := by
      have hx' : h * k ∈ L := e' ▸ hx
      rw [L.inv_mem_iff]
      exact ⟨fun a => (L.mul_mem_cancel_left a).mp hx', fun a => (L.mul_mem_cancel_right a).mp hx'⟩
    have both : h⁻¹ ∈ L ∧ k ∈ L := by
      rcases all _ H K L x ⟨⟨h, hh, k, hk, e⟩, hx⟩ h hh k hk e' with a | a
      · exact ⟨a, iff.mp a⟩
      · exact ⟨iff.mpr a, a⟩
    have k1 : k ∈ K ⊓ L := ⟨hk, both.2⟩
    have h1 : h ∈ H ⊓ L := ⟨hh, L.inv_mem_iff.mp both.1⟩
    rw [hKL, Subgroup.mem_bot] at k1
    rw [hHL, Subgroup.mem_bot] at h1
    exact ne (by rw [e', k1, h1, one_mul])
  · intro G _ H K L u hL hKL hHL
    have r : (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = H := by
      rw [hKL]; simp
    have l : (H : Set G) * K ∩ L = L := by rw [u, Set.univ_inter]
    refine ⟨l, r, ?_⟩
    rw [l, r]
    intro sub
    apply hL
    rw [← hHL]
    exact (inf_eq_right.mpr (SetLike.coe_subset_coe.mp sub)).symm

/-- `grp.cosets.dedekind-law/always-true`: `H(K ∩ L) ⊆ HK ∩ HL` holds for any three subgroups of any
group. The other two statements fail, and they fail for any three different lines through the
origin of the plane: there `H + (K ∩ L) = H`, `(H + K) ∩ L = L`, and `(H + K) ∩ (H + L)` is the
whole plane. -/
theorem always_true :
    (∀ (G : Type*) [Group G] (H K L : Subgroup G),
      (H : Set G) * ((K : Set G) ∩ L) ⊆ (H : Set G) * K ∩ ((H : Set G) * L)) ∧
    (¬ ∀ (G : Type) [Group G] (H K L : Subgroup G),
      (H : Set G) * ((K : Set G) ∩ L) = (H : Set G) * K ∩ ((H : Set G) * L)) ∧
    (¬ ∀ (G : Type) [Group G] (H K L : Subgroup G),
      (H : Set G) * ((K : Set G) ∩ L) ⊆ (H : Set G) * K ∩ L) ∧
    (∀ H K L : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ H = 1 → Module.finrank ℝ K = 1 →
      Module.finrank ℝ L = 1 → H ≠ K → K ≠ L → H ≠ L →
        (H : Set (ℝ × ℝ)) + ((K : Set (ℝ × ℝ)) ∩ L) = H ∧
        ((H : Set (ℝ × ℝ)) + K) ∩ L = L ∧
        ((H : Set (ℝ × ℝ)) + K) ∩ ((H : Set (ℝ × ℝ)) + L) = Set.univ ∧
        (H : Set (ℝ × ℝ)) ≠ Set.univ ∧ ¬ (H : Set (ℝ × ℝ)) ⊆ L) ∧
    (∃ H K L : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ H = 1 ∧ Module.finrank ℝ K = 1 ∧
      Module.finrank ℝ L = 1 ∧ H ≠ K ∧ K ≠ L ∧ H ≠ L) := by
  have lines : ∀ H K L : Submodule ℝ (ℝ × ℝ), Module.finrank ℝ H = 1 → Module.finrank ℝ K = 1 →
      Module.finrank ℝ L = 1 → H ≠ K → K ≠ L → H ≠ L →
        (H : Set (ℝ × ℝ)) + ((K : Set (ℝ × ℝ)) ∩ L) = H ∧
        ((H : Set (ℝ × ℝ)) + K) ∩ L = L ∧
        ((H : Set (ℝ × ℝ)) + K) ∩ ((H : Set (ℝ × ℝ)) + L) = Set.univ ∧
        (H : Set (ℝ × ℝ)) ≠ Set.univ ∧ ¬ (H : Set (ℝ × ℝ)) ⊆ L := by
    intro H K L hH hK hL a b c
    have h1 := three_lines H K L hH hK hL a b c
    have h2 := three_lines H L K hH hL hK c b.symm a
    refine ⟨h1.2.1, h1.2.2.1, by rw [h1.2.2.2.1, h2.2.2.2.1, Set.univ_inter], ?_, ?_⟩
    · intro h
      have t : H = ⊤ := SetLike.coe_injective h
      rw [t, finrank_top, Module.finrank_prod, Module.finrank_self] at hH
      omega
    · intro h
      exact c (Submodule.eq_of_le_of_finrank_le h (by omega))
  obtain ⟨H, K, L, hH, hK, hL, a, b, c⟩ := lines_exist
  obtain ⟨l1, l2, l3, l4, l5⟩ := lines H K L hH hK hL a b c
  refine ⟨?_, fun h => ?_, fun h => ?_, lines, H, K, L, hH, hK, hL, a, b, c⟩
  · rintro G _ H K L _ ⟨h, hh, k, ⟨hk, hl⟩, rfl⟩
    exact ⟨⟨h, hh, k, hk, rfl⟩, ⟨h, hh, k, hl, rfl⟩⟩
  · have : (H : Set (ℝ × ℝ)) + ((K : Set (ℝ × ℝ)) ∩ L) =
        ((H : Set (ℝ × ℝ)) + K) ∩ ((H : Set (ℝ × ℝ)) + L) := h _ (toG H) (toG K) (toG L)
    rw [l1, l3] at this
    exact l4 this
  · have : (H : Set (ℝ × ℝ)) + ((K : Set (ℝ × ℝ)) ∩ L) ⊆ ((H : Set (ℝ × ℝ)) + K) ∩ L :=
      h _ (toG H) (toG K) (toG L)
    rw [l1, l2] at this
    exact l5 this

/-- `grp.cosets.dedekind-law/a-subgroup-above`: if `G = HK` and `H ≤ L`, every element of `L` is a
product of an element of `H` and an element of `K ∩ L`; as sets, `H(K ∩ L) = HK ∩ L = L`. -/
theorem a_subgroup_above {G : Type*} [Group G] (H K L : Subgroup G)
    (hG : (H : Set G) * (K : Set G) = Set.univ) (hHL : H ≤ L) :
    (∀ l ∈ L, ∃ h ∈ H, ∃ k ∈ K ⊓ L, l = h * k) ∧
    (H : Set G) * ((K : Set G) ∩ L) = (H : Set G) * K ∩ L ∧ (H : Set G) * K ∩ L = L := by
  have e := law (H : Set G) K L hHL
  have e' : (H : Set G) * K ∩ L = L := by rw [hG, Set.univ_inter]
  refine ⟨fun l hl => ?_, e, e'⟩
  have : l ∈ (H : Set G) * ((K : Set G) ∩ L) := by rw [e, e']; exact hl
  obtain ⟨h, hh, k, hk, rfl⟩ := this
  exact ⟨h, hh, k, hk, rfl⟩

end Arche.Drills.Items.Dedekind
