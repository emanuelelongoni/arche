import Arche.Lessons.CountingInvolutions.SubgroupLattice

/-!
The isomorphism between the subgroup lattices of the two groups of order 27, and what it forgets.
-/

namespace Arche.Lessons.CountingInvolutions.SameLattice

open Subgroup SubgroupLattice

/-- The abelian group `⟨x, y | x⁹, y³, y x y⁻¹ = x⟩`. -/
abbrev G := X false
/-- The nonabelian group `⟨x, y | x⁹, y³, y x y⁻¹ = x⁴⟩`. -/
abbrev M := X true

/-- `G ≅ C₉ × C₃`. -/
lemma G_iso : Nonempty (G ≃* Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) := by
  have one : ∀ j, tw false j = 1 := by decide
  exact ⟨{ toFun := fun g => (.ofAdd g.i, .ofAdd g.j)
           invFun := fun p => ⟨p.1.toAdd, p.2.toAdd⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_mul' := fun g h => by
             rw [mul_def, one, one_mul]; rfl }⟩

lemma G_comm (g h : G) : g * h = h * g := by
  obtain ⟨e⟩ := G_iso
  exact e.injective (by rw [map_mul, map_mul, mul_comm])

/-- Subgroups with the same name, other than the whole group, are isomorphic. -/
lemma same_type (n : I) (h : n ≠ .top) : Nonempty (name false n ≃* name true n) := by
  have c : Nat.card (name false n) = Nat.card (name true n) := by rw [card_name, card_name]
  cases n with
  | bot => exact ⟨(MulEquiv.ofUnique : (⊥ : Subgroup G) ≃* (⊥ : Subgroup M))⟩
  | top => exact absurd rfl h
  | V =>
    obtain ⟨e⟩ := V_iso false
    obtain ⟨e'⟩ := V_iso true
    exact ⟨e.symm.trans e'⟩
  | A n =>
    have : IsCyclic (name false (.A n)) := inferInstanceAs (IsCyclic (zpowers _))
    have : IsCyclic (name true (.A n)) := inferInstanceAs (IsCyclic (zpowers _))
    exact ⟨mulEquivOfCyclicCardEq c⟩
  | B n =>
    have : IsCyclic (name false (.B n)) := inferInstanceAs (IsCyclic (zpowers _))
    have : IsCyclic (name true (.B n)) := inferInstanceAs (IsCyclic (zpowers _))
    exact ⟨mulEquivOfCyclicCardEq c⟩

/-- Send each subgroup of `G` in the list to the subgroup of `M` with the same name. -/
theorem lattice_iso : ∃ Φ : Subgroup G ≃o Subgroup M,
    (∀ n, Φ (name false n) = name true n) ∧ (∀ K, Nat.card (Φ K) = Nat.card K) ∧
    ∀ K : Subgroup G, K ≠ ⊤ → Nonempty (K ≃* Φ K) := by
  let e := Equiv.ofBijective _ (name_bijective (t := false))
  let e' := Equiv.ofBijective _ (name_bijective (t := true))
  let Φ : Subgroup G ≃o Subgroup M :=
    { toEquiv := e.symm.trans e'
      map_rel_iff' := fun {K L} => by
        obtain ⟨n, rfl⟩ := e.surjective K
        obtain ⟨m, rfl⟩ := e.surjective L
        show e' (e.symm (e n)) ≤ e' (e.symm (e m)) ↔ _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        exact (inclusions n m).trans (inclusions n m).symm }
  have hΦ (n) : Φ (name false n) = name true n := congrArg e' (e.symm_apply_apply n)
  refine ⟨Φ, hΦ, fun K => ?_, fun K hK => ?_⟩
  · obtain ⟨n, rfl⟩ := name_bijective.2 K
    rw [hΦ, card_name, card_name]
  · obtain ⟨n, rfl⟩ := name_bijective.2 K
    rw [hΦ]
    exact same_type n fun h => hK (by rw [h]; rfl)

/-- The statements about elements and subgroups that hold for both groups. -/
structure Common (t : Bool) : Prop where
  /-- The group is given by the presentation. -/
  presented : ∃ e : PresentedGroup (rels t) ≃* X t, e (.of false) = x t ∧ e (.of true) = y t
  card : Nat.card (X t) = 27
  normal : ∀ g : X t, ∃! p : Fin 9 × Fin 3, x t ^ (p.1 : ℕ) * y t ^ (p.2 : ℕ) = g
  central : x t ^ 3 ∈ center (X t)
  cubes : ∀ i j : ℕ, (x t ^ i * y t ^ j) ^ 3 = x t ^ (3 * i)
  /-- The elements with `g³ = 1` are the `x^i y^j` with `3 ∣ i`, and they form the group `V`. -/
  killed : ∀ i j : ℕ, x t ^ i * y t ^ j ∈ V t ↔ 3 ∣ i
  V_type : Nonempty (V t ≃* SmallLattice.C)
  /-- The ten subgroups are all different, and there are no others. -/
  list : Function.Bijective (name t)
  orders : ∀ n, Nat.card (name t n) = ord n
  inclusion : ∀ n m, name t n ≤ name t m ↔ table n m = true
  /-- There are 18 elements of order 9, and each `⟨x⟩`, `⟨xy⟩`, `⟨xy²⟩` has 6 generators. -/
  eighteen : Nat.card {g : X t // orderOf g = 9} = 18
  six : ∀ n, Nat.card {g : X t // zpowers g = name t (.B n)} = 6

lemma common (t : Bool) : Common t where
  presented := presentation
  card := card_X
  normal := by
    have : ∀ t (g : X t), ∃ p : Fin 9 × Fin 3, x t ^ (p.1 : ℕ) * y t ^ (p.2 : ℕ) = g ∧
      ∀ q : Fin 9 × Fin 3, x t ^ (q.1 : ℕ) * y t ^ (q.2 : ℕ) = g → q = p := by decide
    exact this t
  central := by
    rw [mem_center_iff]
    have : ∀ t (g : X t), g * x t ^ 3 = x t ^ 3 * g := by decide
    exact this t
  cubes := fun i j => by
    have := normal_form (t := t) (3 * i) 0
    rw [pow_zero, mul_one] at this
    rw [normal_form, cube, this]
    simp
  killed := fun i j => by
    show (x t ^ i * y t ^ j) ^ 3 = 1 ↔ _
    have : 3 * (i : ZMod 9) = ((3 * i : ℕ) : ZMod 9) := by push_cast; rfl
    rw [normal_form, cube, one_def, X.mk.injEq]
    simp only [and_true]
    rw [this, ZMod.natCast_eq_zero_iff]
    omega
  V_type := (V_iso t).map MulEquiv.symm
  list := name_bijective
  orders := card_name
  inclusion := inclusions
  eighteen := by
    have h (g : X t) : orderOf g = 9 ↔ g ^ 3 ≠ 1 :=
      ⟨fun h e => by have := orderOf_dvd_of_pow_eq_one e; rw [h] at this; omega, order9⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
    clear h; revert t; decide
  six := fun n => by
    have h (g : X t) : zpowers g = name t (.B n) ↔
        g ^ 3 ≠ 1 ∧ ∃ i : Fin 9, gb t n ^ (i : ℕ) = g := by
      constructor
      · intro h
        have o : orderOf g = 9 := by rw [← Nat.card_zpowers, h, card_name]; rfl
        refine ⟨fun e => ?_, (mem_zpow _ _).mp (h ▸ mem_zpowers g : g ∈ name t (.B n))⟩
        have := orderOf_dvd_of_pow_eq_one e
        rw [o] at this
        omega
      · rintro ⟨h3, hi⟩
        exact eq_of_le_of_card_ge (zpowers_le.mpr ((mem_zpow _ _).mpr hi))
          (by rw [card_name, Nat.card_zpowers, order9 h3]; rfl)
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
    clear h; revert t n; decide

/-- grp.order.eg-same-subgroup-lattice. The example `C₃ × C₃` and `S₃`; the two groups of order 27
with their elements and their ten subgroups; the isomorphism of lattices; and what is forgotten. -/
theorem sameLattice :
    -- the small example
    ((∃ e : Fin 4 ≃ SmallLattice.Mid (Subgroup SmallLattice.C), ∀ n, Nat.card (e n).1 = 3) ∧
      (∃ e : Fin 4 ≃ SmallLattice.Mid (Subgroup SmallLattice.S),
        Nat.card (e 0).1 = 3 ∧ ∀ n ≠ 0, Nat.card (e n).1 = 2) ∧
      ∀ σ : SmallLattice.Mid (Subgroup SmallLattice.C) ≃ SmallLattice.Mid (Subgroup SmallLattice.S),
        ∃ Φ : Subgroup SmallLattice.C ≃o Subgroup SmallLattice.S,
          Φ ⊥ = ⊥ ∧ Φ ⊤ = ⊤ ∧ ∀ k : SmallLattice.Mid (Subgroup SmallLattice.C), Φ k = σ k) ∧
    -- the two groups
    (Nonempty (G ≃* Multiplicative (ZMod 9) × Multiplicative (ZMod 3)) ∧
      (∀ g h : G, g * h = h * g) ∧ (∃ g h : M, g * h ≠ h * g) ∧ Common false ∧ Common true) ∧
    -- the isomorphism
    (∃ Φ : Subgroup G ≃o Subgroup M,
      (∀ n, Φ (name false n) = name true n) ∧ (∀ K, Nat.card (Φ K) = Nat.card K) ∧
      ∀ K : Subgroup G, K ≠ ⊤ → Nonempty (K ≃* Φ K)) ∧
    -- what is forgotten
    ((∀ K : Subgroup G, K.Normal) ∧ x true * y true * (x true)⁻¹ = (x true ^ 3)⁻¹ * y true ∧
      ¬ (zpowers (y true)).Normal) := by
  obtain ⟨s1, s2, -, -, s3, -⟩ := SmallLattice.small
  refine ⟨⟨s1, s2, s3⟩, ⟨G_iso, G_comm, ⟨x true, y true, by decide⟩, common _, common _⟩,
    lattice_iso, fun K => ⟨fun k hk g => ?_⟩, by decide, fun h => ?_⟩
  · rw [G_comm g k, mul_inv_cancel_right]; exact hk
  · have := h.conj_mem _ (mem_zpowers (y true)) (x true)
    rw [mem_zpow] at this
    revert this
    decide

end Arche.Lessons.CountingInvolutions.SameLattice
