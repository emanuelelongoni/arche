import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! Finite groups with at most three conjugacy classes, by solving the class equation in unit
fractions; and the case of two classes again, by the orders of the elements. -/

namespace Arche.Lessons.Catalogue.Actions.FewConjugacyClasses

open MulAction Function

variable {G : Type*} [Group G]

/-- In a commutative group every class has one element. -/
theorem classes_of_commutative (h : ∀ a b : G, a * b = b * a) :
    Nat.card (ConjClasses G) = Nat.card G := by
  refine (Nat.card_congr (Equiv.ofBijective (ConjClasses.mk : G → ConjClasses G) ⟨?_, ?_⟩)).symm
  · intro a b e
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e)
    rw [← hc, h c a, mul_inv_cancel_right]
  · exact ConjClasses.mk_surjective

/-- A finite group of prime order is commutative. -/
theorem commutative_of_prime {p : ℕ} (hp : p.Prime) (h : Nat.card G = p) (a b : G) :
    a * b = b * a := by
  have := Fact.mk hp
  have := isCyclic_of_prime_card h
  exact (IsCyclic.commGroup (α := G)).mul_comm a b

/-- The class of `x`, as a set. -/
abbrev cls (x : G) : Set G := (ConjClasses.mk x).carrier

theorem mem_cls {x y : G} : y ∈ cls x ↔ ConjClasses.mk y = ConjClasses.mk x :=
  ConjClasses.mem_carrier_iff_mk_eq

/-- The class of `x` has `|G| / |C(x)|` elements. -/
theorem class_size [Finite G] (x : G) :
    (cls x).ncard * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer, cls, ← ConjAct.orbit_eq_carrier_conjClasses,
    ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup (ConjAct G) x)

/-- The centraliser of `x ≠ 1` contains `1` and `x`. -/
theorem two_le_centraliser [Finite G] {x : G} (hx : x ≠ 1) :
    2 ≤ Nat.card (Subgroup.centralizer {x}) := by
  have sub : ({1, x} : Set G) ⊆ Subgroup.centralizer {x} := by
    rintro y (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have h := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_pair hx.symm] at h
  exact h

theorem cls_one : cls (1 : G) = {1} := by
  ext y
  rw [mem_cls, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
  rfl

/-- The class equation for a list of all the classes. -/
theorem class_sum [Finite G] : ∑ᶠ c : ConjClasses G, c.carrier.ncard = Nat.card G :=
  Group.sum_card_conj_classes_eq_card G

/-- Statement 1. -/
theorem one_class [Finite G] : Nat.card (ConjClasses G) = 1 ↔ ∀ g : G, g = 1 := by
  constructor
  · intro h g
    have := (Nat.card_eq_one_iff_unique.mp h).1
    have e : ConjClasses.mk g = ConjClasses.mk 1 := Subsingleton.elim _ _
    exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e)
  · intro h
    rw [classes_of_commutative (fun a b => by rw [h a, h b]), Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => (h a).trans (h b).symm⟩, ⟨1⟩⟩

/-- A group with two classes: `1` and one more. -/
theorem two_representatives [Finite G] (h : Nat.card (ConjClasses G) = 2) :
    ∃ x : G, x ≠ 1 ∧ ∀ y : G, y ≠ 1 → ConjClasses.mk y = ConjClasses.mk x := by
  obtain ⟨a, ha, only⟩ := (Nat.card_eq_two_iff' (ConjClasses.mk (1 : G))).mp h
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
  refine ⟨x, fun e => ha (by rw [e]), fun y hy => only _ fun e => hy ?_⟩
  exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e)

/-- Statement 2, solving `1/|G| + 1/c = 1`. -/
theorem two_classes [Finite G] : Nat.card (ConjClasses G) = 2 ↔ Nat.card G = 2 := by
  classical
  constructor
  · intro h
    obtain ⟨x, hx, only⟩ := two_representatives h
    have whole : (Set.univ : Set G) = cls 1 ∪ cls x := by
      refine (Set.eq_univ_iff_forall.mpr fun y => ?_).symm
      by_cases hy : y = 1
      · exact Or.inl (hy ▸ mem_cls.mpr rfl)
      · exact Or.inr (mem_cls.mpr (only y hy))
    have dis : Disjoint (cls 1) (cls x) := by
      rw [cls_one, Set.disjoint_singleton_left, mem_cls]
      intro e
      exact hx (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e))
    have sum : 1 + (cls x).ncard = Nat.card G := by
      rw [← Set.ncard_univ, whole, Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _), cls_one,
        Set.ncard_singleton]
    -- the size `n - 1` of the second class divides `n`, hence `1`
    have div : (cls x).ncard ∣ 1 := by
      have d : (cls x).ncard ∣ Nat.card G := ⟨_, (class_size x).symm⟩
      rw [← sum] at d
      exact (Nat.dvd_add_left dvd_rfl).mp d
    rw [Nat.dvd_one.mp div] at sum
    exact sum.symm
  · intro h
    rw [classes_of_commutative (commutative_of_prime Nat.prime_two h), h]

/-- The three unit fractions: `1/n + 1/b + 1/c = 1` with `2 ≤ c ≤ b ≤ n`. -/
theorem fractions {n b c : ℕ} (h : b * c + n * c + n * b = n * b * c) (hc : 2 ≤ c) (cb : c ≤ b)
    (bn : b ≤ n) :
    (n = 3 ∧ b = 3 ∧ c = 3) ∨ (n = 4 ∧ b = 4 ∧ c = 2) ∨ (n = 6 ∧ b = 3 ∧ c = 2) := by
  have c3 : c ≤ 3 := by
    by_contra! k
    have h1 : b * c ≤ n * b := by nlinarith
    have h2 : n * c ≤ n * b := Nat.mul_le_mul_left n cb
    have h3 : n * b * 4 ≤ n * b * c := Nat.mul_le_mul_left _ k
    have h4 : 0 < n * b := Nat.mul_pos (by omega) (by omega)
    omega
  interval_cases c
  · have b4 : b ≤ 4 := by
      by_contra! k
      nlinarith
    interval_cases b <;> omega
  · have b3 : b ≤ 3 := by
      by_contra! k
      nlinarith
    interval_cases b
    omega

/-- With three classes: representatives `1, x, y`, and the class equation in unit fractions. -/
theorem three_representatives [Finite G] (h : Nat.card (ConjClasses G) = 3) :
    ∃ x y : G, x ≠ 1 ∧ y ≠ 1 ∧ ConjClasses.mk x ≠ ConjClasses.mk y ∧
      (∀ g : G, g = 1 ∨ g ∈ cls x ∨ g ∈ cls y) ∧
      1 + (cls x).ncard + (cls y).ncard = Nat.card G ∧
      Nat.card (Subgroup.centralizer {y}) ≤ Nat.card (Subgroup.centralizer {x}) := by
  classical
  have := Fintype.ofFinite (ConjClasses G)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at h
  have rest : (Finset.univ.erase (ConjClasses.mk (1 : G))).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), h]
  obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.mp rest
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
  obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective b
  have hx : ConjClasses.mk x ≠ ConjClasses.mk 1 :=
    (Finset.mem_erase.mp (e ▸ Finset.mem_insert_self _ _)).1
  have hy : ConjClasses.mk y ≠ ConjClasses.mk 1 :=
    (Finset.mem_erase.mp (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have all (g : G) : g = 1 ∨ g ∈ cls x ∨ g ∈ cls y := by
    by_cases hg : g = 1
    · exact Or.inl hg
    have m : ConjClasses.mk g ∈ Finset.univ.erase (ConjClasses.mk (1 : G)) :=
      Finset.mem_erase.mpr ⟨fun k => hg (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp k)),
        Finset.mem_univ _⟩
    rw [e, Finset.mem_insert, Finset.mem_singleton] at m
    exact Or.inr (m.imp mem_cls.mpr mem_cls.mpr)
  have sum : 1 + (cls x).ncard + (cls y).ncard = Nat.card G := by
    rw [← class_sum, finsum_eq_sum_of_fintype,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (ConjClasses.mk (1 : G))), e,
      Finset.sum_pair ab, ← add_assoc]
    congr 2
    exact (congrArg Set.ncard cls_one).trans (Set.ncard_singleton 1) |>.symm
  have nx : x ≠ 1 := fun k => hx (by rw [k])
  have ny : y ≠ 1 := fun k => hy (by rw [k])
  rcases le_total (Nat.card (Subgroup.centralizer {y})) (Nat.card (Subgroup.centralizer {x})) with
    k | k
  · exact ⟨x, y, nx, ny, ab, all, sum, k⟩
  · exact ⟨y, x, ny, nx, ab.symm, fun g => (all g).imp_right Or.symm, by omega, k⟩

/-- The case `n = 4` does not occur: a second one-element class makes the quotient by the centre
cyclic, so the group is commutative, and then it has four classes. -/
theorem not_four [Finite G] (h : Nat.card G = 4) {x : G} (hx : x ≠ 1)
    (cx : Nat.card (Subgroup.centralizer {x}) = 4) : ∀ a b : G, a * b = b * a := by
  have central : x ∈ Subgroup.center G := by
    have top : Subgroup.centralizer {x} = ⊤ := Subgroup.eq_top_of_card_eq _ (cx.trans h.symm)
    rw [Subgroup.mem_center_iff]
    intro g
    have : g ∈ Subgroup.centralizer {x} := top ▸ Subgroup.mem_top g
    exact Subgroup.mem_centralizer_singleton_iff.mp this
  have big : 2 ≤ Nat.card (Subgroup.center G) := by
    have sub : ({1, x} : Set G) ⊆ Subgroup.center G := by
      rintro y (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact central
    have h := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_pair hx.symm] at h
    exact h
  have mul := (Subgroup.center G).card_mul_index
  rw [h] at mul
  have small : (Subgroup.center G).index = 1 ∨ (Subgroup.center G).index = 2 := by
    have : (Subgroup.center G).index ≤ 2 := by nlinarith
    interval_cases (Subgroup.center G).index <;> omega
  have cyc : IsCyclic (G ⧸ Subgroup.center G) := by
    rcases small with k | k
    · have : Subsingleton (G ⧸ Subgroup.center G) := (Nat.card_eq_one_iff_unique.mp k).1
      infer_instance
    · have := Fact.mk Nat.prime_two
      exact isCyclic_of_prime_card k
  exact (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm

/-- The case `n = 6`: the action on the class of three elements is faithful, so `G ≅ S₃`. -/
theorem six [Finite G] (h : Nat.card G = 6) {x t : G}
    (hx : x ≠ 1) (all : ∀ g : G, g = 1 ∨ g ∈ cls x ∨ g ∈ cls t)
    (ne : ConjClasses.mk x ≠ ConjClasses.mk t)
    (ht : t ≠ 1) (sx : (cls x).ncard = 2) (st : (cls t).ncard = 3)
    (ct : Nat.card (Subgroup.centralizer {t}) = 2) : Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  classical
  let K := orbit (ConjAct G) t
  have eqK : K = cls t := ConjAct.orbit_eq_carrier_conjClasses t
  have cardK : Nat.card K = 3 := by rw [Nat.card_coe_set_eq, eqK, st]
  let ρ : G →* Equiv.Perm K := (toPermHom (ConjAct G) K).comp ConjAct.toConjAct.toMonoidHom
  -- an element of the kernel commutes with every element of the class
  have ker (m : G) (hm : m ∈ ρ.ker) (k : G) (hk : k ∈ cls t) : m * k = k * m := by
    have e := congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp hm) ⟨k, eqK ▸ hk⟩)
    change m * k * m⁻¹ = k at e
    exact mul_inv_eq_iff_eq_mul.mp e
  have tt : t ∈ cls t := mem_cls.mpr rfl
  -- the centraliser of `t` is `{1, t}`
  have small (m : G) (hm : m * t = t * m) : m = 1 ∨ m = t := by
    have sub : ({1, t} : Set G) ⊆ Subgroup.centralizer {t} := by
      rintro y (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
    have eq : ({1, t} : Set G) = Subgroup.centralizer {t} := by
      refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
      rw [Set.ncard_pair ht.symm]
      exact ct.le
    exact eq.ge (Subgroup.mem_centralizer_singleton_iff.mpr hm)
  -- the kernel is a union of classes; it does not contain the class of `x`
  have noX (y : G) (hy : y ∈ cls x) : y ∉ ρ.ker := by
    intro hm
    rcases small y (ker y hm t tt) with rfl | rfl
    · exact hx (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (mem_cls.mp hy)))
    · exact ne (mem_cls.mp hy).symm
  -- nor that of `t`: it would have `6 - 2 = 4` elements
  have noT (y : G) (hy : y ∈ cls t) : y ∉ ρ.ker := by
    intro hm
    have whole : ∀ k ∈ cls t, k ∈ ρ.ker := by
      intro k hk
      obtain ⟨c, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((mem_cls.mp hy).trans (mem_cls.mp hk).symm))
      exact (MonoidHom.normal_ker ρ).conj_mem y hm c
    have eq : (ρ.ker : Set G) = (cls x)ᶜ := by
      ext g
      constructor
      · exact fun hg hx => noX g hx hg
      · intro hg
        rcases all g with rfl | k | k
        · exact ρ.ker.one_mem
        · exact (hg k).elim
        · exact whole g k
    have four : Nat.card ρ.ker = 4 := by
      have c := Set.ncard_add_ncard_compl (cls x)
      rw [sx, h] at c
      change Nat.card (ρ.ker : Set G) = 4
      rw [Nat.card_coe_set_eq, eq]
      omega
    have d := Subgroup.card_subgroup_dvd_card ρ.ker
    rw [four, h] at d
    omega
  have inj : Injective ρ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    rcases all g with k | k | k
    · exact Subgroup.mem_bot.mpr k
    · exact (noX g k hg).elim
    · exact (noT g k hg).elim
  have bij : Bijective ρ := (Nat.bijective_iff_injective_and_card ρ).mpr
    ⟨inj, by rw [h, Nat.card_perm, cardK]; rfl⟩
  exact ⟨(MulEquiv.ofBijective ρ bij).trans (Finite.equivFinOfCardEq cardK).permCongrHom⟩

/-- The symmetric group on three points has three classes. -/
theorem symmetric_three : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- Statement 3. -/
theorem three_classes [Finite G] : Nat.card (ConjClasses G) = 3 ↔
    (IsCyclic G ∧ Nat.card G = 3) ∨ Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  constructor
  · intro h
    obtain ⟨x, t, hx, ht, ne, all, sum, le⟩ := three_representatives h
    have sx := class_size x
    have st := class_size t
    have pos : 0 < Nat.card G := Nat.card_pos
    have two := two_le_centraliser ht
    have cn : Nat.card (Subgroup.centralizer {x}) ≤ Nat.card G :=
      Nat.le_of_dvd pos (Subgroup.card_subgroup_dvd_card _)
    -- the class equation, multiplied by `b c` instead of divided by `n`
    have eq : Nat.card (Subgroup.centralizer {x}) * Nat.card (Subgroup.centralizer {t}) +
        Nat.card G * Nat.card (Subgroup.centralizer {t}) +
        Nat.card G * Nat.card (Subgroup.centralizer {x}) =
        Nat.card G * Nat.card (Subgroup.centralizer {x}) *
          Nat.card (Subgroup.centralizer {t}) := by
      generalize Nat.card (Subgroup.centralizer {x}) = b at *
      generalize Nat.card (Subgroup.centralizer {t}) = c at *
      generalize Nat.card G = n at *
      calc b * c + n * c + n * b = b * c + ((cls x).ncard * b) * c + ((cls t).ncard * c) * b := by
            rw [sx, st]
        _ = (1 + (cls x).ncard + (cls t).ncard) * b * c := by ring
        _ = n * b * c := by rw [sum]
    rcases fractions eq two le cn with ⟨n, _, _⟩ | ⟨n, b, _⟩ | ⟨n, b, c⟩
    · have := Fact.mk Nat.prime_three
      exact Or.inl ⟨isCyclic_of_prime_card n, n⟩
    · have four := classes_of_commutative (not_four n hx b)
      omega
    · rw [b, n] at sx
      rw [c, n] at st
      exact Or.inr (six n hx all ne ht (by omega) (by omega) c)
  · rintro (⟨_, h⟩ | ⟨⟨f⟩⟩)
    · rw [classes_of_commutative (commutative_of_prime Nat.prime_three h), h]
    · rw [← symmetric_three]
      refine Nat.card_congr (Quotient.congr f.toEquiv fun a b => ?_)
      change IsConj a b ↔ IsConj (f a) (f b)
      constructor
      · exact fun k => f.toMonoidHom.map_isConj k
      · intro k
        have := f.symm.toMonoidHom.map_isConj k
        simpa using this

/-- Atom: `grp.actions.few-classes.proof-unit-fractions`.
The finite groups with one, two and three conjugacy classes, and the bound for `|G| ≥ 3`. -/
theorem few_classes [Finite G] :
    (Nat.card (ConjClasses G) = 1 ↔ ∀ g : G, g = 1) ∧
    (Nat.card (ConjClasses G) = 2 ↔ Nat.card G = 2) ∧
    (Nat.card (ConjClasses G) = 3 ↔
      (IsCyclic G ∧ Nat.card G = 3) ∨ Nonempty (G ≃* Equiv.Perm (Fin 3))) ∧
    (3 ≤ Nat.card G → 3 ≤ Nat.card (ConjClasses G)) := by
  refine ⟨one_class, two_classes, three_classes, fun h => ?_⟩
  have pos : 0 < Nat.card (ConjClasses G) := Nat.card_pos
  have a : Nat.card (ConjClasses G) ≠ 1 := by
    intro k
    have all := one_class.mp k
    have : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => (all a).trans (all b).symm⟩, ⟨1⟩⟩
    omega
  have b : Nat.card (ConjClasses G) ≠ 2 := by
    intro k
    have := two_classes.mp k
    omega
  omega

/-- In a finite group of odd order only the identity is conjugate to its inverse. -/
theorem odd_order_self_inverse [Finite G] (odd : Odd (Nat.card G)) {x : G}
    (h : IsConj x x⁻¹) : x = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have ho : Odd (orderOf g) := odd.of_dvd_nat (orderOf_dvd_natCard g)
  have inv : g * x⁻¹ * g⁻¹ = x := by
    have := congrArg Inv.inv hg
    simpa [mul_assoc] using this
  -- `g ^ 2` commutes with `x`, and `g` is a power of `g ^ 2`
  have square : Commute (g ^ 2) x := by
    have : g ^ 2 * x * (g ^ 2)⁻¹ = x := by
      calc g ^ 2 * x * (g ^ 2)⁻¹ = g * (g * x * g⁻¹) * g⁻¹ := by
            rw [sq, mul_inv_rev]; simp only [mul_assoc]
        _ = x := by rw [hg, inv]
    exact mul_inv_eq_iff_eq_mul.mp this
  have com : Commute g x := by
    obtain ⟨k, hk⟩ := ho
    have : g = (g ^ 2) ^ (k + 1) := by
      rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, ← hk, pow_succ, pow_orderOf_eq_one,
        one_mul]
    rw [this]
    exact square.pow_left _
  have self : x = x⁻¹ := by rw [← hg, com.eq, mul_inv_cancel_right]
  have two : x ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [self]
    exact inv_mul_cancel x
  have d2 := orderOf_dvd_of_pow_eq_one two
  have od : Odd (orderOf x) := odd.of_dvd_nat (orderOf_dvd_natCard x)
  rcases (Nat.dvd_prime Nat.prime_two).mp d2 with k | k
  · exact orderOf_eq_one_iff.mp k
  · rw [k] at od
    exact (by decide : ¬ Odd 2) od |>.elim

/-- Atom: `grp.actions.few-classes.proof-element-orders`.
A finite group has exactly two conjugacy classes if and only if its order is two; by the orders of
the elements, which are all equal to one prime. -/
theorem two_classes_by_orders [Finite G] : Nat.card (ConjClasses G) = 2 ↔ Nat.card G = 2 := by
  constructor
  · intro h
    obtain ⟨x, hx, only⟩ := two_representatives h
    have conj (y : G) (hy : y ≠ 1) : IsConj y x :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (only y hy)
    have order (y : G) (hy : y ≠ 1) : orderOf y = orderOf x := by
      obtain ⟨c, hc⟩ := isConj_iff.mp (conj y hy)
      rw [← hc]
      exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective y).symm
    -- every prime divisor of `|G|` is the common order
    have prime (q : ℕ) (hq : q.Prime) (d : q ∣ Nat.card G) : q = orderOf x := by
      have := Fact.mk hq
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q d
      rw [← hy]
      exact order y fun e => hq.one_lt.ne' (by rw [← hy, e, orderOf_one])
    by_cases two : 2 ∣ Nat.card G
    · have o := prime 2 Nat.prime_two two
      have inv (g : G) : g ^ 2 = 1 := by
        by_cases hg : g = 1
        · rw [hg, one_pow]
        · rw [o, ← order g hg, pow_orderOf_eq_one]
      have com : ∀ a b : G, a * b = b * a := fun a b => by
        have ia (g : G) : g⁻¹ = g := inv_eq_of_mul_eq_one_left (by rw [← sq, inv])
        rw [← ia (a * b), mul_inv_rev, ia, ia]
      rw [← classes_of_commutative com, h]
    · have odd : Odd (Nat.card G) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        exact two
      have self : IsConj x x⁻¹ := (conj x⁻¹ (inv_ne_one.mpr hx)).symm
      exact (hx (odd_order_self_inverse odd self)).elim
  · intro h
    rw [classes_of_commutative (commutative_of_prime Nat.prime_two h), h]

end Arche.Lessons.Catalogue.Actions.FewConjugacyClasses
