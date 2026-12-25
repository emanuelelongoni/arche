import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-! # Ore's theorem: distributive subgroup lattices and locally cyclic groups

Three proofs of the order cluster. A locally cyclic group is abelian with a distributive subgroup
lattice, by reduction to one cyclic subgroup. Conversely a group with a distributive subgroup lattice
is abelian and locally cyclic, through a quotient `C_p × C_p`. The finite case is proved a second
time, one prime at a time. -/

namespace Arche.Lessons.GroupProofs.Order.OreDistributive

open Subgroup

universe u v

/-- The distributive law (D) in the lattice of subgroups. -/
def Distributive (G : Type u) [Group G] : Prop :=
  ∀ A B C : Subgroup G, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)

/-- Every finitely generated subgroup is cyclic. -/
def LocallyCyclic (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → IsCyclic H

/-! ## Cyclic groups: subgroups are divisors -/

/-- The lattice of natural numbers under divisibility is distributive: compare exponents. -/
theorem lcm_gcd_distrib (a b c : ℕ) :
    Nat.lcm a (Nat.gcd b c) = Nat.gcd (Nat.lcm a b) (Nat.lcm a c) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hbc : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_left hb
  have hab := Nat.lcm_ne_zero ha hb
  have hac := Nat.lcm_ne_zero ha hc
  refine Nat.eq_of_factorization_eq (Nat.lcm_ne_zero ha hbc) (Nat.gcd_ne_zero_left hab) fun p => ?_
  rw [Nat.factorization_lcm ha hbc, Nat.factorization_gcd hb hc, Nat.factorization_gcd hab hac,
    Nat.factorization_lcm ha hb, Nat.factorization_lcm ha hc]
  simp only [Finsupp.sup_apply, Finsupp.inf_apply]
  exact sup_inf_left _ _ _

section CyclicCase
variable {T : Type u} [Group T] [IsCyclic T]

/-- Every divisor of `|T|` is an index; for infinite `T`, where `Nat.card T = 0`, every natural
number is one. -/
theorem exists_index {d : ℕ} (hd : d ∣ Nat.card T) : ∃ D : Subgroup T, D.index = d := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic T›
  refine ⟨zpowers (g ^ (d : ℤ)), ?_⟩
  have ho : orderOf g = Nat.card T := by rw [← Nat.card_zpowers, hg, card_top]
  rw [index_zpowers_zpow hg, Int.gcd_natCast_natCast, ho, Nat.gcd_eq_left hd]

theorem index_inf (H K : Subgroup T) : (H ⊓ K).index = Nat.lcm H.index K.index := by
  obtain ⟨D, hD⟩ := exists_index (Nat.lcm_dvd H.index_dvd_card K.index_dvd_card)
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (IsCyclic.subgroup_le_iff_index_dvd.mp inf_le_left)
    (IsCyclic.subgroup_le_iff_index_dvd.mp inf_le_right))
  rw [← hD, ← IsCyclic.subgroup_le_iff_index_dvd]
  exact le_inf (IsCyclic.subgroup_le_iff_index_dvd.mpr (hD ▸ Nat.dvd_lcm_left _ _))
    (IsCyclic.subgroup_le_iff_index_dvd.mpr (hD ▸ Nat.dvd_lcm_right _ _))

theorem index_sup (H K : Subgroup T) : (H ⊔ K).index = Nat.gcd H.index K.index := by
  obtain ⟨D, hD⟩ := exists_index ((Nat.gcd_dvd_left H.index K.index).trans H.index_dvd_card)
  refine Nat.dvd_antisymm (Nat.dvd_gcd (IsCyclic.subgroup_le_iff_index_dvd.mp le_sup_left)
    (IsCyclic.subgroup_le_iff_index_dvd.mp le_sup_right)) ?_
  rw [← hD, ← IsCyclic.subgroup_le_iff_index_dvd]
  exact sup_le (IsCyclic.subgroup_le_iff_index_dvd.mpr (hD ▸ Nat.gcd_dvd_left _ _))
    (IsCyclic.subgroup_le_iff_index_dvd.mpr (hD ▸ Nat.gcd_dvd_right _ _))

/-- The subgroup lattice of a cyclic group, finite or infinite, is distributive, because meets and
joins are least common multiples and greatest common divisors of indices. -/
theorem distributive_of_cyclic : Distributive T := fun A B C => by
  rw [IsCyclic.subgroup_eq_iff_index_eq, index_inf, index_sup, index_sup, index_inf, index_inf,
    lcm_gcd_distrib]

end CyclicCase

/-! ## Locally cyclic implies distributive -/

variable {G : Type u} [Group G]

theorem closure_pair_fg (a b : G) : (closure {a, b}).FG :=
  (Subgroup.fg_iff _).mpr ⟨{a, b}, rfl, by simp⟩

theorem comm_of_locallyCyclic (h : LocallyCyclic G) (a b : G) : a * b = b * a := by
  have := h _ (closure_pair_fg a b)
  obtain ⟨t, ht⟩ := (closure {a, b}).isCyclic_iff_exists_zpowers_eq.mp this
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (ht ▸ subset_closure (by simp) : a ∈ zpowers t)
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (ht ▸ subset_closure (by simp) : b ∈ zpowers t)
  exact zpow_mul_comm t i j

/-- `grp.order.ore-locally-cyclic.proof-reduce-to-a-cyclic-subgroup`. An element `g = bc` of
`A ∩ (B ∨ C)` is tested inside the cyclic group `T = ⟨b, c⟩`, whose subgroups are divisors. -/
theorem reduce_to_a_cyclic_subgroup (G : Type u) [Group G] :
    (LocallyCyclic G → (∀ a b : G, a * b = b * a) ∧ Distributive G) ∧
    (IsCyclic G → Distributive G) := by
  have main : LocallyCyclic G → (∀ a b : G, a * b = b * a) ∧ Distributive G := by
    intro h
    have comm := comm_of_locallyCyclic h
    refine ⟨comm, fun A B C => le_antisymm ?_
      (sup_le (inf_le_inf_left A le_sup_left) (inf_le_inf_left A le_sup_right))⟩
    let _ : CommGroup G := { ‹Group G› with mul_comm := comm }
    rintro g ⟨hgA, hg⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := Subgroup.mem_sup.mp hg
    let T : Subgroup G := closure {b, c}
    have : IsCyclic T := h _ (closure_pair_fg b c)
    have hbT : b ∈ T := subset_closure (by simp)
    have hcT : c ∈ T := subset_closure (by simp)
    -- the traces of the three subgroups on `T`
    have inT : (⟨b * c, T.mul_mem hbT hcT⟩ : T) ∈
        A.subgroupOf T ⊓ (B.subgroupOf T ⊔ C.subgroupOf T) := by
      refine ⟨hgA, ?_⟩
      exact mul_mem (mem_sup_left (show (⟨b, hbT⟩ : T) ∈ B.subgroupOf T from hb))
        (mem_sup_right (show (⟨c, hcT⟩ : T) ∈ C.subgroupOf T from hc))
    rw [distributive_of_cyclic (T := T)] at inT
    have back : (A.subgroupOf T ⊓ B.subgroupOf T) ⊔ (A.subgroupOf T ⊓ C.subgroupOf T) ≤
        ((A ⊓ B) ⊔ (A ⊓ C)).comap T.subtype :=
      sup_le (fun x hx => mem_sup_left (show (x : G) ∈ A ⊓ B from ⟨hx.1, hx.2⟩))
        (fun x hx => mem_sup_right (show (x : G) ∈ A ⊓ C from ⟨hx.1, hx.2⟩))
    exact back inT
  exact ⟨main, fun hc => (main fun H _ => inferInstance).2⟩

/-! ## Distributive implies locally cyclic -/

/-- Step 1. Distributivity splits `⟨ab⟩` into two parts that centralise `a`. -/
theorem comm_of_distributive (h : Distributive G) (a b : G) : a * b = b * a := by
  have hX : zpowers (a * b) ≤ zpowers a ⊔ zpowers b := zpowers_le_of_mem
    (mul_mem (mem_sup_left (mem_zpowers a)) (mem_sup_right (mem_zpowers b)))
  have split : zpowers (a * b) = (zpowers (a * b) ⊓ zpowers a) ⊔ (zpowers (a * b) ⊓ zpowers b) := by
    rw [← h, inf_eq_left.mpr hX]
  have hC : zpowers (a * b) ≤ centralizer {a} := by
    rw [split]
    refine sup_le ?_ ?_
    · rintro _ ⟨-, k, rfl⟩
      exact mem_centralizer_singleton_iff.mpr ((Commute.refl a).zpow_left k).eq
    · rintro x ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
      have cab : Commute x (a * b) := hk ▸ (Commute.refl (a * b)).zpow_left k
      have cb : Commute x b := hl ▸ (Commute.refl b).zpow_left l
      have ca : Commute x (a * b * b⁻¹) := cab.mul_right cb.inv_right
      rw [mul_inv_cancel_right] at ca
      exact mem_centralizer_singleton_iff.mpr ca.eq
  have : a * b * a = a * (a * b) :=
    mem_centralizer_singleton_iff.mp (hC (mem_zpowers (a * b)))
  -- `(ab)a = a(ab)`, and `a` cancels
  rw [mul_assoc] at this
  exact (mul_left_cancel this).symm

/-- Step 2, the interval below a subgroup. -/
theorem Distributive.subgroup (h : Distributive G) (H : Subgroup G) : Distributive H := by
  intro A B C
  apply map_injective H.subtype_injective
  rw [map_inf _ _ _ H.subtype_injective, Subgroup.map_sup, Subgroup.map_sup,
    map_inf _ _ _ H.subtype_injective, map_inf _ _ _ H.subtype_injective, h]

/-- Step 2, the interval above a kernel: preimages embed the subgroup lattice of a quotient. -/
theorem Distributive.of_surjective {Q : Type v} [Group Q] (h : Distributive G) (f : G →* Q)
    (hf : Function.Surjective f) : Distributive Q := by
  intro A B C
  apply comap_injective hf
  rw [comap_inf, ← comap_sup_eq f _ _ hf, ← comap_sup_eq f _ _ hf, comap_inf, comap_inf, h]

/-- Step 3. In a group of order `p²`, three distinct subgroups of order `p` break the law. -/
theorem not_distributive_of_three {Q : Type u} [Group Q] {p : ℕ} (hp : p.Prime)
    (hQ : Nat.card Q = p ^ 2) {A B C : Subgroup Q} (hA : Nat.card A = p) (hB : Nat.card B = p)
    (hC : Nat.card C = p) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) : ¬ Distributive Q := by
  have fin : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; exact pow_ne_zero _ hp.ne_zero)
  -- two of them meet trivially
  have meet : ∀ {X Y : Subgroup Q}, Nat.card X = p → Nat.card Y = p → X ≠ Y → X ⊓ Y = ⊥ := by
    intro X Y hX hY hne
    rcases (Nat.dvd_prime hp).mp (hX ▸ card_dvd_of_le (inf_le_left : X ⊓ Y ≤ X)) with h | h
    · exact Subgroup.card_eq_one.mp h
    · have e1 : X ⊓ Y = X := eq_of_le_of_card_ge inf_le_left (hX.trans h.symm).le
      have e2 : X ⊓ Y = Y := eq_of_le_of_card_ge inf_le_right (hY.trans h.symm).le
      exact absurd (e1.symm.trans e2) hne
  -- the product `BC` has `p²` elements
  have join : B ⊔ C = ⊤ := by
    have inj := mul_injective_of_disjoint (disjoint_iff.mpr (meet hB hC hBC))
    have bij := inj.bijective_of_nat_card_le (by rw [Nat.card_prod, hB, hC, hQ, sq])
    refine eq_top_iff.mpr fun q _ => ?_
    obtain ⟨⟨b, c⟩, rfl⟩ := bij.2 q
    exact mul_mem (mem_sup_left b.2) (mem_sup_right c.2)
  intro h
  have := h A B C
  rw [join, inf_top_eq, meet hA hB hAB, meet hA hC hAC, sup_bot_eq] at this
  rw [this, card_bot] at hA
  exact hp.one_lt.ne hA

/-- Step 3 for `C_p × C_p` itself, with the subgroups generated by `(u, e)`, `(e, v)`, `(u, v)`. -/
theorem not_distributive_square {p : ℕ} (hp : p.Prime) :
    ¬ Distributive (Multiplicative (ZMod p × ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  let x (a b : ZMod p) : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (a, b)
  have ord : ∀ a b, (a, b) ≠ (0 : ZMod p × ZMod p) → Nat.card (zpowers (x a b)) = p := by
    intro a b hab
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime ?_ fun h => hab (Multiplicative.ofAdd.injective h)
    apply Multiplicative.toAdd.injective
    change p • (a, b) = 0
    simp
  have mem : ∀ {a b c d}, zpowers (x a b) = zpowers (x c d) → ∃ k : ℤ, k * c = a ∧ k * d = b := by
    intro a b c d h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (h ▸ mem_zpowers (x a b))
    have : k • (c, d) = (a, b) := Multiplicative.ofAdd.injective hk
    exact ⟨k, by simpa using congrArg Prod.fst this, by simpa using congrArg Prod.snd this⟩
  refine not_distributive_of_three hp (by simp [sq])
    (ord 1 0 (by simp)) (ord 0 1 (by simp)) (ord 1 1 (by simp)) ?_ ?_ ?_
  · intro h
    obtain ⟨k, h1, -⟩ := mem h
    simp at h1
  · intro h
    obtain ⟨k, h1, h2⟩ := mem h
    simp only [mul_one] at h1 h2
    simp [h1] at h2
  · intro h
    obtain ⟨k, h1, h2⟩ := mem h
    simp only [mul_one] at h1 h2
    simp [h1] at h2

/-- Step 4, the quotient. A finitely generated abelian group `ℤ^s × C_{d_1} × ⋯ × C_{d_t}` with
`d_1 ∣ ⋯ ∣ d_t` that is not cyclic has `s + t ≥ 2`, and two of its coordinates can be reduced
modulo one prime. -/
theorem two_coordinates (A : Type u) [AddCommGroup A] [AddGroup.FG A] (hA : ¬ IsAddCyclic A) :
    ∃ p : ℕ, p.Prime ∧ ∃ φ : A →+ ZMod p × ZMod p, Function.Surjective φ := by
  classical
  obtain ⟨s, ι, _, q, hq, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  have : ∀ i, NeZero (q i ^ e i) := fun i => ⟨pow_ne_zero _ (hq i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (q i ^ e i)) :=
    Finite.of_equiv _ (DirectSum.addEquivProd fun i => ZMod (q i ^ e i)).symm.toEquiv
  obtain ⟨d, ⟨chain, big, ⟨g⟩⟩, -⟩ := TauCeti.AddCommGroup.existsUnique_invariantFactors
    (DirectSum ι fun i => ZMod (q i ^ e i))
  let E : A ≃+ (Fin s →₀ ℤ) × (∀ i : Fin d.length, ZMod d[i]) :=
    f.trans ((AddEquiv.refl _).prodCongr g)
  suffices h : ∃ p : ℕ, p.Prime ∧
      ∃ φ : (Fin s →₀ ℤ) × (∀ i : Fin d.length, ZMod d[i]) →+ ZMod p × ZMod p,
        Function.Surjective φ by
    obtain ⟨p, hp, φ, hφ⟩ := h
    exact ⟨p, hp, φ.comp E.toAddMonoidHom, hφ.comp E.surjective⟩
  -- the coordinates, reduced modulo `p`
  let free (p : ℕ) (i : Fin s) : (Fin s →₀ ℤ) × (∀ i : Fin d.length, ZMod d[i]) →+ ZMod p :=
    (Int.castAddHom (ZMod p)).comp ((FunLike.evalAddMonoidHom (Fin s →₀ ℤ) i).comp (AddMonoidHom.fst _ _))
  let tors (p : ℕ) (i : Fin d.length) (h : p ∣ d[i]) :
      (Fin s →₀ ℤ) × (∀ i : Fin d.length, ZMod d[i]) →+ ZMod p :=
    (ZMod.castHom h (ZMod p)).toAddMonoidHom.comp
      ((Pi.evalAddMonoidHom (fun i : Fin d.length => ZMod d[i]) i).comp (AddMonoidHom.snd _ _))
  rcases Nat.lt_or_ge 1 s with hs | hs
  · -- two free coordinates
    refine ⟨2, Nat.prime_two, (free 2 ⟨0, by omega⟩).prod (free 2 ⟨1, hs⟩), ?_⟩
    rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    refine ⟨(Finsupp.single ⟨0, by omega⟩ a + Finsupp.single ⟨1, hs⟩ b, 0), ?_⟩
    simp [free]
  · rcases Nat.eq_zero_or_pos d.length with ht | ht
    · -- no torsion and at most one free coordinate
      exfalso
      apply hA
      have : IsEmpty (Fin d.length) := by rw [ht]; infer_instance
      interval_cases s
      · have : Subsingleton A := E.injective.subsingleton
        infer_instance
      · refine isAddCyclic_of_surjective ((E.symm : _ →+ A).comp
          ((Finsupp.singleAddHom (0 : Fin 1)).prod (0 : ℤ →+ ∀ i : Fin d.length, ZMod d[i]))) ?_
        refine E.symm.surjective.comp ?_
        rintro ⟨x, y⟩
        refine ⟨x 0, Prod.ext ?_ (Subsingleton.elim _ _)⟩
        refine Finsupp.ext fun i => ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp
    · -- a prime dividing `d_1`
      have h1 : d[(⟨0, ht⟩ : Fin d.length)] ≠ 1 := (big _ (List.getElem_mem _)).ne'
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      rcases Nat.eq_zero_or_pos s with hs0 | hs0
      · subst hs0
        rcases Nat.lt_or_ge 1 d.length with ht1 | ht1
        · -- two torsion coordinates
          have hpd' : p ∣ d[(⟨1, ht1⟩ : Fin d.length)] :=
            hpd.trans (List.pairwise_iff_getElem.mp chain 0 1 ht ht1 Nat.zero_lt_one)
          refine ⟨p, hp, (tors p ⟨0, ht⟩ hpd).prod (tors p ⟨1, ht1⟩ hpd'), ?_⟩
          rintro ⟨a, b⟩
          obtain ⟨a, rfl⟩ := ZMod.castHom_surjective hpd a
          obtain ⟨b, rfl⟩ := ZMod.castHom_surjective hpd' b
          refine ⟨(0, Pi.single ⟨0, ht⟩ a + Pi.single ⟨1, ht1⟩ b), ?_⟩
          simp [tors]
        · -- one torsion coordinate
          exfalso
          apply hA
          have one : ∀ i : Fin d.length, i = ⟨0, ht⟩ := fun i => Fin.ext (by omega)
          refine isAddCyclic_of_surjective ((E.symm : _ →+ A).comp
            ((0 : ZMod d[(⟨0, ht⟩ : Fin d.length)] →+ (Fin 0 →₀ ℤ)).prod
              (AddMonoidHom.single (fun i : Fin d.length => ZMod d[i]) ⟨0, ht⟩))) ?_
          refine E.symm.surjective.comp ?_
          rintro ⟨x, y⟩
          refine ⟨y ⟨0, ht⟩, Prod.ext (Subsingleton.elim _ _) ?_⟩
          funext i
          obtain rfl := one i
          simp
      · -- one free and one torsion coordinate
        refine ⟨p, hp, (free p ⟨0, hs0⟩).prod (tors p ⟨0, ht⟩ hpd), ?_⟩
        rintro ⟨a, b⟩
        obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
        obtain ⟨b, rfl⟩ := ZMod.castHom_surjective hpd b
        refine ⟨(Finsupp.single ⟨0, hs0⟩ a, Pi.single ⟨0, ht⟩ b), ?_⟩
        simp [free, tors]

/-- Step 4. A subgroup with two generators is cyclic. -/
theorem pair_cyclic (h : Distributive G) (a b : G) : IsCyclic (closure {a, b}) := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := comm_of_distributive h }
  by_contra hc
  have : Group.FG (closure {a, b}) := (Group.fg_iff_subgroup_fg _).mpr (closure_pair_fg a b)
  obtain ⟨p, hp, φ, hφ⟩ := two_coordinates (Additive (closure {a, b}))
    (fun h' => hc (isAddCyclic_additive_iff.mp h'))
  exact not_distributive_square hp
    ((h.subgroup (closure {a, b})).of_surjective (AddMonoidHom.toMultiplicativeRight φ) hφ)

/-- Step 5. Induction on the number of generators. -/
theorem finset_cyclic (h : Distributive G) (s : Finset G) : ∃ t, zpowers t = closure (s : Set G) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨r, hr⟩ := (closure {a, t}).isCyclic_iff_exists_zpowers_eq.mp (pair_cyclic h a t)
    refine ⟨r, ?_⟩
    rw [hr, Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, Set.insert_eq,
      Subgroup.closure_union, ← ht, zpowers_eq_closure t]

/-- `grp.order.ore-locally-cyclic.proof-ab-is-central-then-a-klein-quotient`. -/
theorem ab_is_central_then_a_klein_quotient (G : Type u) [Group G] (h : Distributive G) :
    (∀ a b : G, a * b = b * a) ∧ LocallyCyclic G ∧ (Finite G → IsCyclic G) := by
  have loc : LocallyCyclic G := by
    intro H hH
    obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff _).mp hH
    lift s to Finset G using hs
    exact (closure (s : Set G)).isCyclic_iff_exists_zpowers_eq.mpr (finset_cyclic h s)
  refine ⟨comm_of_distributive h, loc, fun _ => ?_⟩
  -- all elements together are a finite generating set
  have top : (⊤ : Subgroup G).FG := (Subgroup.fg_iff _).mpr ⟨Set.univ, by simp, Set.finite_univ⟩
  have := loc ⊤ top
  exact isCyclic_of_surjective (⊤ : Subgroup G).subtype fun x => ⟨⟨x, mem_top x⟩, rfl⟩

/-! ## The finite case, one prime at a time -/

/-- An abelian `p`-group with a distributive subgroup lattice has at most one maximal subgroup. -/
theorem maximal_unique {P : Type u} [CommGroup P] [Finite P] {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p P) (h : Distributive P) {M N : Subgroup P} (hM : IsCoatom M)
    (hN : IsCoatom N) : M = N := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hne
  have iM : M.index = p := hP.isCoatom_iff_index_eq_prime.mp hM
  have iN : N.index = p := hP.isCoatom_iff_index_eq_prime.mp hN
  have join : M ⊔ N = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne le_sup_left fun e => ?_)
    have : N ≤ M := e ▸ le_sup_right
    rcases hN.le_iff.mp this with e' | e'
    · exact hM.1 e'
    · exact hne e'
  -- `D = M ∩ N` has index `p²`
  let D : Subgroup P := M ⊓ N
  have iD : D.index = p ^ 2 := by
    rw [← relIndex_mul_index (inf_le_left : D ≤ M), inf_relIndex_left, ← relIndex_sup_right, join,
      relIndex_top_right, iM, iN, sq]
  have cQ : Nat.card (P ⧸ D) = p ^ 2 := iD
  have surj := QuotientGroup.mk'_surjective D
  let A := M.map (QuotientGroup.mk' D)
  let B := N.map (QuotientGroup.mk' D)
  have cardOf : ∀ K : Subgroup P, D ≤ K → K.index = p →
      Nat.card (K.map (QuotientGroup.mk' D)) = p := by
    intro K hK iK
    have i : (K.map (QuotientGroup.mk' D)).index = p := by
      rw [index_map_eq K surj (by rwa [QuotientGroup.ker_mk']), iK]
    have := (K.map (QuotientGroup.mk' D)).card_mul_index
    rw [i, cQ, sq] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  have cA : Nat.card A = p := cardOf M inf_le_left iM
  have cB : Nat.card B = p := cardOf N inf_le_right iN
  have hAB : A ≠ B := by
    intro e
    have := congrArg (comap (QuotientGroup.mk' D)) e
    rw [comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact inf_le_left),
      comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact inf_le_right)] at this
    exact hne this
  have meet : A ⊓ B = ⊥ := by
    rcases (Nat.dvd_prime hp).mp (cA ▸ card_dvd_of_le (inf_le_left : A ⊓ B ≤ A)) with h | h
    · exact Subgroup.card_eq_one.mp h
    · exact absurd ((eq_of_le_of_card_ge inf_le_left (cA.trans h.symm).le).symm.trans
        (eq_of_le_of_card_ge inf_le_right (cB.trans h.symm).le)) hAB
  -- a non-trivial element in each
  have nontriv : ∀ K : Subgroup (P ⧸ D), Nat.card K = p → ∃ x ∈ K, x ≠ 1 := fun K hK =>
    K.ne_bot_iff_exists_ne_one.mp (fun e => hp.one_lt.ne (by rw [← hK, e, card_bot])) |>.elim
      fun x hx => ⟨x, x.2, fun e => hx (Subtype.ext e)⟩
  obtain ⟨x, hxA, hx⟩ := nontriv A cA
  obtain ⟨y, hyB, hy⟩ := nontriv B cB
  have hyA : y ∉ A := fun hyA => hy (mem_bot.mp (meet ▸ mem_inf.mpr ⟨hyA, hyB⟩))
  have hxB : x ∉ B := fun hxB => hx (mem_bot.mp (meet ▸ mem_inf.mpr ⟨hxA, hxB⟩))
  have xyA : x * y ∉ A := fun hm => hyA ((A.mul_mem_cancel_left hxA).mp hm)
  have xyB : x * y ∉ B := fun hm => hxB ((B.mul_mem_cancel_right hyB).mp hm)
  have powA : ∀ K : Subgroup (P ⧸ D), Nat.card K = p → ∀ z ∈ K, z ^ p = 1 := fun K hK z hz => by
    have := pow_card_eq_one' (x := (⟨z, hz⟩ : K))
    rw [hK] at this
    exact congrArg Subtype.val this
  have cC : Nat.card (zpowers (x * y)) = p := by
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime ?_ fun e => xyA (e ▸ A.one_mem)
    rw [mul_pow, powA A cA x hxA, powA B cB y hyB, one_mul]
  exact not_distributive_of_three hp cQ cA cB cC hAB
    (fun e => xyA (e ▸ mem_zpowers (x * y))) (fun e => xyB (e ▸ mem_zpowers (x * y)))
    (h.of_surjective _ surj)

/-- An abelian `p`-group with a distributive subgroup lattice is cyclic: an element outside the only
maximal subgroup generates it. -/
theorem primary_cyclic {P : Type u} [CommGroup P] [Finite P] {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p P) (h : Distributive P) : ∃ g : P, zpowers g = ⊤ := by
  rcases subsingleton_or_nontrivial P with hs | hs
  · exact ⟨1, Subsingleton.elim _ _⟩
  · obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup P)).resolve_left bot_ne_top
    obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
      by_contra! hall
      exact hM.1 (eq_top_iff.mpr fun x _ => hall x)
    refine ⟨g, ?_⟩
    rcases eq_top_or_exists_le_coatom (zpowers g) with e | ⟨N, hN, hgN⟩
    · exact e
    · exact absurd (maximal_unique hp hP h hN hM ▸ hgN (mem_zpowers g)) hg

/-- `grp.order.ore-locally-cyclic.proof-finite-case-through-the-primary-parts`. -/
theorem finite_case_through_the_primary_parts (G : Type u) [Group G] [Finite G]
    (h : Distributive G) : IsCyclic G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := comm_of_distributive h }
  -- a generator of each primary part
  have part : ∀ p : ℕ, p.Prime → ∃ g : G, orderOf g = p ^ (Nat.card G).factorization p := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    obtain ⟨g, hg⟩ := primary_cyclic hp P.isPGroup (h.subgroup (P : Subgroup G))
    refine ⟨g, ?_⟩
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hg, card_top]
    exact P.card_eq_multiplicity
  -- cyclic groups of coprime orders are multiplied one after the other
  have build : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∃ g : G, orderOf g = ∏ p ∈ s, p ^ (Nat.card G).factorization p := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by simp⟩
    | insert p s hps ih =>
      intro hs
      obtain ⟨x, hx⟩ := part p (hs p (Finset.mem_insert_self p s))
      obtain ⟨y, hy⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
      refine ⟨x * y, ?_⟩
      rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime, Finset.prod_insert hps, hx, hy]
      rw [hx, hy]
      refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes (hs p (Finset.mem_insert_self p s))
        (hs q (Finset.mem_insert_of_mem hq))).mpr fun e => hps (e ▸ hq)
  obtain ⟨g, hg⟩ := build (Nat.card G).primeFactors fun p => Nat.prime_of_mem_primeFactors
  refine isCyclic_of_orderOf_eq_card g (hg.trans ?_)
  exact Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'

end Arche.Lessons.GroupProofs.Order.OreDistributive
