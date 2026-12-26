import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

/-! # The automorphism group of a finite `p`-group acts on the Frattini quotient -/

namespace Arche.Lessons.PGroups.AutOnFrattiniQuotient

open Subgroup
open scoped commutatorElement

universe u

section Induced

variable {G : Type*} [Group G]

/-- The homomorphism `α ↦ (xN ↦ α(x)N)` from `Aut(G)` to `Aut(G/N)`, for a characteristic `N`. -/
def induced (N : Subgroup G) [hN : N.Characteristic] : MulAut G →* MulAut (G ⧸ N) where
  toFun α := QuotientGroup.congr N N α (characteristic_iff_map_eq.1 hN α)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on
    rfl
  map_mul' α β := by
    ext x
    induction x using QuotientGroup.induction_on
    rfl

@[simp] theorem induced_mk (N : Subgroup G) [N.Characteristic] (α : MulAut G) (x : G) :
    induced N α (x : G ⧸ N) = (α x : G) := rfl

theorem mem_ker_induced (N : Subgroup G) [N.Characteristic] {α : MulAut G} :
    α ∈ (induced N).ker ↔ ∀ x, ∃ u ∈ N, α x = x * u := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x
    have : ((α x : G) : G ⧸ N) = x := by rw [← induced_mk, h]; rfl
    exact ⟨x⁻¹ * α x, QuotientGroup.eq.1 this.symm, (mul_inv_cancel_left _ _).symm⟩
  · intro h
    ext x
    induction x using QuotientGroup.induction_on with | H x =>
    obtain ⟨u, hu, e⟩ := h x
    rw [induced_mk, e]
    exact QuotientGroup.mk_mul_of_mem x hu

variable (G) in
/-- The homomorphism `ρ : Aut(G) → Aut(G/Φ(G))`, `ρ(α)(xΦ) = α(x)Φ`. -/
def ρ : MulAut G →* MulAut (G ⧸ frattini G) := induced (frattini G)

end Induced

/-- The statement `grp.pgroups.aut-acts-on-frattini-quotient` for a group `G` of order `p ^ n`, with
`d = Group.rank G`, the least number of generators. A basis of `V = G/Φ(G)` is given by its coordinate
map, an isomorphism from `V` to `(ℤ/p)ᵈ`, written multiplicatively. -/
structure Claim (p n : ℕ) (G : Type*) [Group G] [Finite G] : Prop where
  /-- `[G : Φ(G)] = p ^ d`, so the least number of generators is the rank `d(G)`. -/
  index_frattini : (frattini G).index = p ^ Group.rank G
  rank_le : Group.rank G ≤ n
  /-- Part 1: an automorphism maps `Φ(G)` onto itself. -/
  map_frattini (α : MulAut G) : (frattini G).map α.toMonoidHom = frattini G
  /-- Part 1: the homomorphism `ρ` is given by the rule `ρ(α)(xΦ) = α(x)Φ`. -/
  rule (α : MulAut G) (x : G) : ρ G α (x : G ⧸ frattini G) = (α x : G)
  /-- Part 1: `V` has a basis with `d` elements. -/
  basis : Nonempty (G ⧸ frattini G ≃* Multiplicative (Fin (Group.rank G) → ZMod p))
  /-- Part 1: each basis identifies `Aut(V)` with `GL_d(𝔽_p)`, acting on the coordinates. -/
  linear (c : G ⧸ frattini G ≃* Multiplicative (Fin (Group.rank G) → ZMod p)) :
    ∃ e : MulAut (G ⧸ frattini G) ≃* GL (Fin (Group.rank G)) (ZMod p), ∀ β v,
      (c (β v)).toAdd = (e β).1.mulVec (c v).toAdd
  /-- Part 2: the elements of the kernel, -/
  mem_ker (α : MulAut G) : α ∈ (ρ G).ker ↔ ∀ x, ∃ u ∈ frattini G, α x = x * u
  /-- which is a normal subgroup, -/
  normal : (ρ G).ker.Normal
  /-- contains the inner automorphisms, -/
  inner : (MulAut.conj : G →* MulAut G).range ≤ (ρ G).ker
  /-- has an order that divides `|Φ| ^ d = p ^ (d (n - d))`, -/
  bound : Nat.card (ρ G).ker ∣ Nat.card (frattini G) ^ Group.rank G
  card_pow : Nat.card (frattini G) ^ Group.rank G = p ^ (Group.rank G * (n - Group.rank G))
  /-- and is a `p`-group. -/
  isPGroup : IsPGroup p (ρ G).ker
  /-- Part 3: `Aut(G)/K` is isomorphic to the image of `ρ`, -/
  image : Nonempty (MulAut G ⧸ (ρ G).ker ≃* (ρ G).range)
  /-- and so to a subgroup of `GL_d(𝔽_p)`. -/
  image_linear : ∃ H : Subgroup (GL (Fin (Group.rank G)) (ZMod p)),
    Nonempty (MulAut G ⧸ (ρ G).ker ≃* H)

section Elementary

variable {p : ℕ} [hp : Fact p.Prime]

/-- An elementary abelian group has a basis. -/
theorem exists_coordinates {E : Type*} [Group E] [Finite E] (hc : ∀ x y : E, x * y = y * x)
    (h : ∀ x : E, x ^ p = 1) : ∃ m, Nonempty (E ≃* Multiplicative (Fin m → ZMod p)) := by
  let _ : CommGroup E := { ‹Group E› with mul_comm := hc }
  let _ : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule (n := p) fun x => h x.toMul
  have : Module.Finite (ZMod p) (Additive E) := Module.Finite.of_finite
  exact ⟨_, ⟨MulEquiv.toAdditive.symm
    ((Module.finBasis (ZMod p) (Additive E)).equivFun.toAddEquiv : Additive E ≃+ _)⟩⟩

/-- A homomorphism to an elementary abelian group kills the Frattini subgroup. -/
theorem frattini_le_ker {G E : Type*} [Group G] [Group E] (hc : ∀ x y : E, x * y = y * x)
    (h : ∀ x : E, x ^ p = 1) (f : G →* E) : frattini G ≤ f.ker := by
  let _ : CommGroup E := { ‹Group E› with mul_comm := hc }
  let _ : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule (n := p) fun x => h x.toMul
  intro z hz
  rw [MonoidHom.mem_ker]
  refine Additive.ofMul.injective ((Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun ψ => ?_)
  -- The kernel of the composite with a linear form is everything or a maximal subgroup.
  let g : G →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => .ofAdd (ψ (.ofMul (f x)))) fun x y => by
      rw [map_mul, ofMul_mul, map_add, ofAdd_add]
  suffices z ∈ g.ker from congrArg Multiplicative.toAdd this
  have hi : g.ker.index ∣ p := by
    rw [index_ker]
    have := g.range.card_subgroup_dvd_card
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
  rcases (Nat.dvd_prime hp.out).1 hi with h1 | h1
  · rw [index_eq_one.1 h1]; trivial
  · exact frattini_le_coatom (isCoatom_of_index_prime (h1.symm ▸ hp.out)) hz

/-- In coordinates, the automorphisms of an elementary abelian group are the invertible matrices. -/
theorem linear {E : Type*} [Group E] {d : ℕ} (c : E ≃* Multiplicative (Fin d → ZMod p)) :
    ∃ e : MulAut E ≃* GL (Fin d) (ZMod p), ∀ β v, (c (β v)).toAdd = (e β).1.mulVec (c v).toAdd := by
  let s (β : MulAut E) : (Fin d → ZMod p) ≃+ (Fin d → ZMod p) :=
    { toFun := fun w => (c (β (c.symm (.ofAdd w)))).toAdd
      invFun := fun w => (c (β.symm (c.symm (.ofAdd w)))).toAdd
      left_inv := fun w => by simp
      right_inv := fun w => by simp
      map_add' := fun v w => by simp }
  let t : MulAut E ≃* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) :=
    { toFun := fun β =>
        { s β with map_smul' := ZMod.map_smul (s β) }
      invFun := fun l => (c.trans (AddEquiv.toMultiplicative l.toAddEquiv)).trans c.symm
      left_inv := fun β => by
        ext v
        change c.symm (c (β (c.symm (c v)))) = β v
        rw [c.symm_apply_apply, c.symm_apply_apply]
      right_inv := fun l => by
        ext1 v
        change (c (c.symm (.ofAdd (l (c (c.symm (.ofAdd v))).toAdd)))).toAdd = l v
        rw [c.apply_symm_apply, c.apply_symm_apply]
        rfl
      map_mul' := fun β γ => by
        ext1 v
        change (c (β (γ (c.symm (.ofAdd v))))).toAdd
          = (c (β (c.symm (c (γ (c.symm (.ofAdd v))))))).toAdd
        rw [c.symm_apply_apply] }
  let e := (t.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) _).symm).trans
    Matrix.GeneralLinearGroup.toLin.symm
  refine ⟨e, fun β v => ?_⟩
  have h1 : Matrix.GeneralLinearGroup.toLin (e β) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) _).symm (t β) :=
    MulEquiv.apply_symm_apply _ _
  have h2 := Matrix.GeneralLinearGroup.toLin_apply (e β) (c v).toAdd
  rw [h1] at h2
  refine Eq.trans ?_ h2
  change _ = (c (β (c.symm (c v)))).toAdd
  rw [c.symm_apply_apply]

end Elementary

section Frattini

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]

theorem pow_mem_frattini (hG : IsPGroup p G) (x : G) : x ^ p ∈ frattini G := by
  have := hG.isNilpotent
  rw [frattini, Order.radical]
  simp only [mem_iInf]
  intro M hM
  have : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  exact hG.isCoatom_iff_index_eq_prime.1 hM ▸ M.pow_index_mem x

theorem commutator_mem_frattini (hG : IsPGroup p G) (x y : G) : ⁅x, y⁆ ∈ frattini G := by
  have := hG.isNilpotent
  rw [frattini, Order.radical]
  simp only [mem_iInf]
  intro M hM
  have : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card (p := p) (hG.isCoatom_iff_index_eq_prime.1 hM)
  have : IsMulCommutative (G ⧸ M) := IsCyclic.isMulCommutative
  exact Normal.quotient_commutative_iff_commutator_le.1 this
    (commutator_mem_commutator (mem_top x) (mem_top y))

theorem quotient_comm (hG : IsPGroup p G) (x y : G ⧸ frattini G) : x * y = y * x := by
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  rw [← commutatorElement_eq_one_iff_mul_comm]
  exact (QuotientGroup.eq_one_iff _).2 (commutator_mem_frattini hG x y)

theorem quotient_pow (hG : IsPGroup p G) (x : G ⧸ frattini G) : x ^ p = 1 := by
  induction x using QuotientGroup.induction_on with | H x =>
  exact (QuotientGroup.eq_one_iff _).2 (pow_mem_frattini hG x)

omit hp in
/-- Elements whose classes generate `G/Φ(G)` generate `G`. -/
theorem generate {ι : Type*} (x : ι → G)
    (h : closure (Set.range fun i => (x i : G ⧸ frattini G)) = ⊤) :
    closure (Set.range x) = ⊤ := by
  refine frattini_nongenerating (eq_top_iff.2 fun g _ => ?_)
  have h1 : (closure (Set.range x)).map (QuotientGroup.mk' (frattini G)) = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; exact h
  obtain ⟨y, hy, e⟩ := mem_map.1 (h1 ▸ mem_top (g : G ⧸ frattini G))
  rw [← mul_inv_cancel_left y g]
  exact mul_mem (mem_sup_left hy) (mem_sup_right (QuotientGroup.eq.1 e))

/-- The preimages of the unit vectors generate. -/
theorem closure_unit_vectors {E : Type*} [Group E] {d : ℕ}
    (c : E ≃* Multiplicative (Fin d → ZMod p)) :
    closure (Set.range fun i => c.symm (.ofAdd (Pi.single i 1))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have h : c v ∈ (closure (Set.range fun i => c.symm (.ofAdd (Pi.single i 1)))).map
      c.toMonoidHom := by
    have : c v = ∏ i, (Multiplicative.ofAdd (Pi.single i 1 : Fin d → ZMod p)) ^
        ((c v).toAdd i).val := by
      apply Multiplicative.toAdd.injective
      have h (i : Fin d) (a : ZMod p) :
          a.val • (Pi.single i 1 : Fin d → ZMod p) = Pi.single i a := by
        rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      simp only [toAdd_prod, toAdd_pow, toAdd_ofAdd, h]
      exact (Finset.univ_sum_single _).symm
    rw [this]
    exact prod_mem fun i _ => pow_mem
      (mem_map.2 ⟨_, Subgroup.subset_closure (Set.mem_range_self i), c.apply_symm_apply _⟩) _
  obtain ⟨w, hw, e⟩ := h
  exact c.injective e ▸ hw

/-- The dimension of `G/Φ(G)` is the least number of generators of `G`. -/
theorem dimension_eq_rank {m : ℕ} (c : G ⧸ frattini G ≃* Multiplicative (Fin m → ZMod p)) :
    m = Group.rank G := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := Group.rank_spec G
    let T : Finset (Fin m → ZMod p) := S.image fun g : G => (c (g : G ⧸ frattini G)).toAdd
    have key (g : G) : (c (g : G ⧸ frattini G)).toAdd ∈ Submodule.span (ZMod p) (T : Set _) := by
      have hg : g ∈ closure (S : Set G) := hc ▸ mem_top g
      induction hg using closure_induction with
      | mem g hg => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg))
      | one => rw [QuotientGroup.mk_one, map_one]; exact zero_mem _
      | mul a b _ _ ha hb => rw [QuotientGroup.mk_mul, map_mul]; exact add_mem ha hb
      | inv a _ ha => rw [QuotientGroup.mk_inv, map_inv]; exact neg_mem ha
    have ht : Submodule.span (ZMod p) (T : Set (Fin m → ZMod p)) = ⊤ := eq_top_iff.2 fun w _ => by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (c.symm (.ofAdd w))
      have := key g
      rwa [hg, c.apply_symm_apply] at this
    have h1 := finrank_span_finset_le_card (R := ZMod p) T
    rw [Set.finrank, ht, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.trans (Finset.card_image_le.trans hS.le)
  · choose x hx using fun i : Fin m =>
      QuotientGroup.mk_surjective (c.symm (.ofAdd (Pi.single i 1)))
    have hg := generate x (by simp_rw [hx]; exact closure_unit_vectors c)
    have := Group.rank_le (S := Finset.univ.image x) (by simpa using hg)
    exact this.trans (Finset.card_image_le.trans (by simp))

theorem exists_basis (hG : IsPGroup p G) :
    Nonempty (G ⧸ frattini G ≃* Multiplicative (Fin (Group.rank G) → ZMod p)) := by
  obtain ⟨m, ⟨c⟩⟩ := exists_coordinates (quotient_comm hG) (quotient_pow hG)
  obtain rfl := dimension_eq_rank c
  exact ⟨c⟩

theorem index_eq (hG : IsPGroup p G) : (frattini G).index = p ^ Group.rank G := by
  obtain ⟨c⟩ := exists_basis hG
  rw [index_eq_card, Nat.card_congr c.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun]
  simp

/-- There are `d` elements of `G` whose classes generate `G/Φ(G)`. -/
theorem exists_lifted_basis (hG : IsPGroup p G) : ∃ x : Fin (Group.rank G) → G,
    closure (Set.range fun i => (x i : G ⧸ frattini G)) = ⊤ := by
  obtain ⟨c⟩ := exists_basis hG
  choose x hx using fun i => QuotientGroup.mk_surjective (c.symm (.ofAdd (Pi.single i 1)))
  exact ⟨x, by simp_rw [hx]; exact closure_unit_vectors c⟩

variable {n : ℕ} (hn : Nat.card G = p ^ n)
include hn

theorem rank_le : Group.rank G ≤ n := by
  have := (frattini G).index_dvd_card
  rwa [index_eq (IsPGroup.of_card hn), hn, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at this

theorem card_frattini : Nat.card (frattini G) = p ^ (n - Group.rank G) := by
  have h := (frattini G).card_mul_index
  rw [index_eq (IsPGroup.of_card hn), hn] at h
  refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos (Group.rank G)) (h.trans ?_)
  rw [← pow_add, Nat.sub_add_cancel (rank_le hn)]

theorem card_frattini_pow : Nat.card (frattini G) ^ Group.rank G =
    p ^ (Group.rank G * (n - Group.rank G)) := by
  rw [card_frattini hn, ← pow_mul, mul_comm]

/-- Everything but the bound on the order of the kernel, as in Proof A. -/
theorem claim_of_bound (h : Nat.card (ρ G).ker ∣ p ^ (Group.rank G * (n - Group.rank G))) :
    Claim p n G := by
  have hG : IsPGroup p G := IsPGroup.of_card hn
  refine ⟨index_eq hG, rank_le hn, fun α => characteristic_iff_map_eq.1 inferInstance α,
    fun _ _ => rfl, exists_basis hG, linear, fun α => mem_ker_induced _, inferInstance, ?_,
    card_frattini_pow hn ▸ h, card_frattini_pow hn, ?_,
    ⟨QuotientGroup.quotientKerEquivRange _⟩, ?_⟩
  · rintro _ ⟨g, rfl⟩
    refine (mem_ker_induced _).2 fun x => ⟨⁅x⁻¹, g⁆, commutator_mem_frattini hG _ _, ?_⟩
    rw [MulAut.conj_apply, commutatorElement_def]
    group
  · obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 h
    exact IsPGroup.of_card hk
  · obtain ⟨c⟩ := exists_basis hG
    obtain ⟨e, -⟩ := linear c
    exact ⟨(ρ G).range.map e.toMonoidHom,
      ⟨(QuotientGroup.quotientKerEquivRange _).trans (e.subgroupMap _)⟩⟩

end Frattini

section ProofA

variable {G : Type*} [Group G] [Finite G] {d : ℕ}

/-- The tuples `(y₁, …, y_d)` with `y_k ∈ x_k Φ`. -/
def Lifts (x : Fin d → G) : Type _ :=
  {y : Fin d → G // ∀ k, (y k : G ⧸ frattini G) = x k}

/-- The kernel of `ρ` permutes the tuples. -/
instance (x : Fin d → G) : MulAction (ρ G).ker (Lifts x) where
  smul α y := ⟨fun k => α.1 (y.1 k), fun k => by
    rw [← y.2 k]
    exact congrArg (fun β : MulAut (G ⧸ frattini G) => β (y.1 k)) α.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [Finite G] in
theorem card_lifts (x : Fin d → G) : Nat.card (Lifts x) = Nat.card (frattini G) ^ d := by
  let e : Lifts x ≃ (Fin d → frattini G) :=
    { toFun := fun y k => ⟨(x k)⁻¹ * y.1 k, QuotientGroup.eq.1 (y.2 k).symm⟩
      invFun := fun u => ⟨fun k => x k * u k, fun k => QuotientGroup.mk_mul_of_mem _ (u k).2⟩
      left_inv := fun y => Subtype.ext (funext fun k => mul_inv_cancel_left _ _)
      right_inv := fun u => funext fun k => Subtype.ext (inv_mul_cancel_left _ _) }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

theorem stabilizer_eq_bot {x : Fin d → G}
    (hx : closure (Set.range fun i => (x i : G ⧸ frattini G)) = ⊤) (y : Lifts x) :
    MulAction.stabilizer (ρ G).ker y = ⊥ := by
  have hy : closure (Set.range y.1) = ⊤ := generate y.1 (by simp_rw [y.2]; exact hx)
  refine (eq_bot_iff_forall _).2 fun α hα => Subtype.ext (MulEquiv.toMonoidHom_injective ?_)
  refine MonoidHom.eq_of_eqOn_dense hy ?_
  rintro _ ⟨k, rfl⟩
  have h : α • y = y := hα
  exact congrArg (fun t : Lifts x => t.1 k) h

/-- `grp.pgroups.aut-acts-on-frattini-quotient.proof-free-action-on-generating-tuples`. -/
theorem free_action_on_generating_tuples {p n : ℕ} (hp : p.Prime) (hn : Nat.card G = p ^ n) :
    Claim p n G := by
  have := Fact.mk hp
  refine claim_of_bound hn ?_
  obtain ⟨x, hx⟩ := exists_lifted_basis (IsPGroup.of_card hn)
  have e : Lifts x ≃ Quotient (MulAction.orbitRel (ρ G).ker (Lifts x)) × (ρ G).ker :=
    MulAction.selfEquivOrbitsQuotientProd (stabilizer_eq_bot hx)
  rw [← card_frattini_pow hn, ← card_lifts x, Nat.card_congr e, Nat.card_prod]
  exact dvd_mul_left _ _

end ProofA

section ProofB

variable {p : ℕ} {G : Type u} [Group G]

/-- The central layer `N = {z ∈ Z(G) ∩ Φ(G) : z ^ p = 1}`. -/
def layer (p : ℕ) (G : Type u) [Group G] : Subgroup G where
  carrier := {z | z ∈ center G ∧ z ∈ frattini G ∧ z ^ p = 1}
  one_mem' := ⟨one_mem _, one_mem _, one_pow p⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by
    rw [Commute.mul_pow (mem_center_iff.1 hb.1 a), ha.2.2, hb.2.2, one_mul]⟩
  inv_mem' := fun ha => ⟨inv_mem ha.1, inv_mem ha.2.1, by rw [inv_pow, ha.2.2, inv_one]⟩

instance : (layer p G).Characteristic := characteristic_iff_le_comap.2 fun α z hz =>
  ⟨characteristic_iff_le_comap.1 inferInstance α hz.1,
    characteristic_iff_le_comap.1 inferInstance α hz.2.1, by
      change α z ^ p = 1
      rw [← map_pow, hz.2.2, map_one]⟩

theorem layer_le : layer p G ≤ frattini G := fun _ hz => hz.2.1

theorem layer_comm (x y : layer p G) : x * y = y * x :=
  Subtype.ext (mem_center_iff.1 y.2.1 x)

theorem layer_pow (x : layer p G) : x ^ p = 1 := Subtype.ext x.2.2.2

theorem layer_ne_bot [hp : Fact p.Prime] [Finite G] (hG : IsPGroup p G) (h : frattini G ≠ ⊥) :
    layer p G ≠ ⊥ := by
  have := hG.isNilpotent
  have h1 := Group.IsNilpotent.inf_center_ne_bot_of_normal h
  have := (nontrivial_iff_ne_bot _).2 h1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := ↥(frattini G ⊓ center G)) p
    ((hG.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  intro h0
  have h1 : z ^ p = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  have h2 : (z : G) ∈ layer p G := ⟨z.2.2, z.2.1, congrArg Subtype.val h1⟩
  rw [h0, mem_bot] at h2
  rw [show z = 1 from Subtype.ext h2, orderOf_one] at hz
  exact hp.out.one_lt.ne hz

/-- The Frattini subgroup of `G/N` is `Φ(G)/N`. -/
theorem comap_frattini [Fact p.Prime] [Finite G] (hG : IsPGroup p G) :
    (frattini (G ⧸ layer p G)).comap (QuotientGroup.mk' (layer p G)) = frattini G := by
  apply le_antisymm
  · intro x hx
    have := frattini_le_ker (quotient_comm hG) (quotient_pow hG)
      (QuotientGroup.lift (layer p G) (QuotientGroup.mk' (frattini G)) fun z hz =>
        (QuotientGroup.eq_one_iff z).2 (layer_le hz)) hx
    exact (QuotientGroup.eq_one_iff x).1 this
  · exact frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective _)

theorem rank_quotient [hp : Fact p.Prime] [Finite G] (hG : IsPGroup p G) :
    Group.rank (G ⧸ layer p G) = Group.rank G := by
  have h := index_comap_of_surjective (frattini (G ⧸ layer p G))
    (QuotientGroup.mk'_surjective (layer p G))
  rw [comap_frattini hG, index_eq hG, index_eq (hG.to_quotient _)] at h
  exact (Nat.pow_right_injective hp.out.two_le h).symm

/-- The homomorphism `θ : K(G) → K(G/N)`. -/
def θ [Fact p.Prime] [Finite G] (hG : IsPGroup p G) : (ρ G).ker →* (ρ (G ⧸ layer p G)).ker :=
  ((induced (layer p G)).comp (ρ G).ker.subtype).codRestrict _ fun α => by
    refine (mem_ker_induced _).2 fun x => ?_
    induction x using QuotientGroup.induction_on with | H x =>
    obtain ⟨u, hu, e⟩ := (mem_ker_induced _).1 α.2 x
    exact ⟨u, by rw [← comap_frattini hG] at hu; exact hu, congrArg _ e⟩

theorem layer_kernel_le : (induced (layer p G)).ker ≤ (ρ G).ker := fun β hβ =>
  (mem_ker_induced _).2 fun x => by
    obtain ⟨u, hu, e⟩ := (mem_ker_induced _).1 hβ x
    exact ⟨u, layer_le hu, e⟩

/-- For `β` in the kernel `L` of `Aut(G) → Aut(G/N)`, the homomorphism `f_β(g) = g⁻¹ β(g)`. -/
def f (β : (induced (layer p G)).ker) : G →* layer p G :=
  MonoidHom.mk' (fun g => ⟨g⁻¹ * β.1 g, by
    obtain ⟨u, hu, e⟩ := (mem_ker_induced _).1 β.2 g
    rwa [e, inv_mul_cancel_left]⟩) fun g h => Subtype.ext (by
      obtain ⟨u, hu, e⟩ := (mem_ker_induced _).1 β.2 g
      change (g * h)⁻¹ * β.1 (g * h) = g⁻¹ * β.1 g * (h⁻¹ * β.1 h)
      rw [map_mul, e, inv_mul_cancel_left, ← mul_assoc u, ← mem_center_iff.1 hu.1 h⁻¹]
      group)

theorem apply_eq (β : (induced (layer p G)).ker) (g : G) : β.1 g = g * f β g :=
  (mul_inv_cancel_left g (β.1 g)).symm

/-- `β` fixes every element of `N`, because `f_β` kills `Φ(G)`. -/
theorem fixes [Fact p.Prime] (β : (induced (layer p G)).ker) {z : G} (hz : z ∈ layer p G) :
    β.1 z = z := by
  have : f β z = 1 := frattini_le_ker layer_comm layer_pow (f β) (layer_le hz)
  rw [apply_eq, this, coe_one, mul_one]

theorem f_mul [Fact p.Prime] (β γ : (induced (layer p G)).ker) (g : G) :
    f (β * γ) g = f β g * f γ g := by
  refine Subtype.ext (mul_left_cancel (a := g) ?_)
  rw [← apply_eq]
  change β.1 (γ.1 g) = _
  rw [apply_eq γ, map_mul, fixes β (f γ g).2, apply_eq β, mul_assoc]
  rfl

/-- The order of `L` divides `|N| ^ d`: a homomorphism `f_β`, which kills `Φ(G)`, is determined by its
values on `d` elements that lift a basis of `G/Φ(G)`. -/
theorem card_layer_kernel [Fact p.Prime] [Finite G] (hG : IsPGroup p G) :
    Nat.card (induced (layer p G)).ker ∣ Nat.card (layer p G) ^ Group.rank G := by
  obtain ⟨x, hx⟩ := exists_lifted_basis hG
  let F : (induced (layer p G)).ker →* (Fin (Group.rank G) → layer p G) :=
    MonoidHom.mk' (fun β k => f β (x k)) fun β γ => funext fun k => f_mul β γ (x k)
  have hF : Function.Injective F := (injective_iff_map_eq_one F).2 fun β hβ => by
    have h1 : f β = 1 := MonoidHom.eq_of_eqOn_dense (generate x hx) (by
      rintro _ ⟨k, rfl⟩
      exact congrFun hβ k)
    refine Subtype.ext (MulEquiv.ext fun g => ?_)
    rw [apply_eq, h1]
    exact mul_one g
  have := card_dvd_of_injective F hF
  rwa [Nat.card_fun, Nat.card_fin] at this

/-- The induction of Proof B. -/
theorem bound_by_layers [hp : Fact p.Prime] (n : ℕ) (G : Type u) [Group G] [Finite G]
    (hn : Nat.card G = p ^ n) :
    Nat.card (ρ G).ker ∣ p ^ (Group.rank G * (n - Group.rank G)) := by
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  have hG : IsPGroup p G := IsPGroup.of_card hn
  by_cases hΦ : frattini G = ⊥
  · have : (ρ G).ker = ⊥ := (eq_bot_iff_forall _).2 fun α hα => MulEquiv.ext fun x => by
      obtain ⟨u, hu, e⟩ := (mem_ker_induced _).1 hα x
      rw [hΦ, mem_bot] at hu
      rw [e, hu, mul_one]
      rfl
    rw [this, card_bot]
    exact one_dvd _
  · obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 (hG.to_subgroup (layer p G))
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact layer_ne_bot hG hΦ (card_eq_one.1 (hm.trans (pow_zero p)))
    have hmn : m ≤ n := by
      have := (layer p G).card_subgroup_dvd_card
      rwa [hm, hn, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at this
    have hq : Nat.card (G ⧸ layer p G) = p ^ (n - m) := by
      have := card_eq_card_quotient_mul_card_subgroup (layer p G)
      rw [hm, hn] at this
      refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos m) (this.symm.trans ?_)
      rw [← pow_add, Nat.sub_add_cancel hmn]
    have h1 := ih (n - m) (by omega) (G ⧸ layer p G) hq
    have hr := rank_le hq
    rw [rank_quotient hG] at h1 hr
    -- The kernel of `θ` is `L`.
    have hk : (θ hG).ker = (induced (layer p G)).ker.subgroupOf (ρ G).ker := by
      ext α
      rw [MonoidHom.mem_ker, mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
      rfl
    have h2 := card_layer_kernel hG
    rw [hm, ← pow_mul] at h2
    have h3 := (θ hG).ker.card_mul_index
    rw [index_ker, hk, Nat.card_congr (subgroupOfEquivOfLe layer_kernel_le).toEquiv] at h3
    rw [← h3, show Group.rank G * (n - Group.rank G)
      = m * Group.rank G + Group.rank G * (n - m - Group.rank G) by
        rw [mul_comm m, ← mul_add]; congr 1; omega, pow_add]
    exact mul_dvd_mul h2 ((card_subgroup_dvd_card _).trans h1)

/-- `grp.pgroups.aut-acts-on-frattini-quotient.proof-stabiliser-of-a-chain`. -/
theorem stabiliser_of_a_chain [Finite G] {n : ℕ} (hp : p.Prime) (hn : Nat.card G = p ^ n) :
    Claim p n G := by
  have := Fact.mk hp
  exact claim_of_bound hn (bound_by_layers n G hn)

end ProofB

end Arche.Lessons.PGroups.AutOnFrattiniQuotient
