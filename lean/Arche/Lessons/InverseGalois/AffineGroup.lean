import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! The proof of fld.inverse-galois.affine-group: a normal subgroup with p elements. -/
namespace Arche.Lessons.InverseGalois.AffineGroup
open MulAction Equiv
variable {X : Type*} {p : ℕ}

/-- (b) The points can be numbered so that each element of the group is a map `x ↦ a x + b`. -/
def Affine (p : ℕ) (G : Subgroup (Perm X)) : Prop :=
  ∃ e : X ≃ ZMod p, ∀ g ∈ G, ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, e (g x) = a * e x + b

/-- (c) Only the identity fixes two different points. -/
def Sharp (G : Subgroup (Perm X)) : Prop :=
  ∀ g ∈ G, ∀ x y : X, x ≠ y → g x = x → g y = y → g = 1

section Known
variable {G : Type*} [Group G] [MulAction G X]

/-- A normal subgroup of a transitive group has orbits of one size, and the size divides the number
of the points. -/
lemma orbit_card_dvd [Finite X] [IsPretransitive G X] (A : Subgroup G) [A.Normal] (x : X) :
    Nat.card (orbit A x) ∣ Nat.card X := by
  have same (y : X) : Nat.card (orbit A y) = Nat.card (orbit A x) := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G x y
    refine Nat.card_congr ((MulAction.toPerm g⁻¹).subtypeEquiv fun z => ?_)
    change z ∈ orbit A (g • x) ↔ g⁻¹ • z ∈ orbit A x
    constructor
    · rintro ⟨⟨a,ha⟩,rfl⟩
      refine ⟨⟨g⁻¹*a*g,by simpa using ‹A.Normal›.conj_mem a ha g⁻¹⟩,?_⟩
      change (g⁻¹*a*g) • x = g⁻¹ • a • g • x
      simp only [mul_smul]
    · rintro ⟨⟨a,ha⟩,h⟩
      refine ⟨⟨g*a*g⁻¹,‹A.Normal›.conj_mem a ha g⟩,?_⟩
      change a • x = g⁻¹ • z at h
      change (g*a*g⁻¹) • g • x = z
      rw [mul_smul,mul_smul,inv_smul_smul,h,smul_inv_smul]
  have : Finite (Quotient (orbitRel A X)) := inferInstance
  have : Fintype (Quotient (orbitRel A X)) := Fintype.ofFinite _
  have : ∀ ω : Quotient (orbitRel A X), Finite (orbitRel.Quotient.orbit ω) := fun _ => inferInstance
  rw [Nat.card_congr (selfEquivSigmaOrbits' A X),Nat.card_sigma]
  refine Finset.dvd_sum fun ω _ => dvd_of_eq ?_
  induction ω using Quotient.inductionOn with
  | h y => exact (same y).symm

/-- An abelian group with a faithful transitive action has as many elements as there are points. -/
lemma regular_card (A : Type*) [Group A] [MulAction A X] [FaithfulSMul A X]
    (comm : ∀ a b : A, a * b = b * a) (x : X) (tr : ∀ y, ∃ a : A, a • x = y) :
    Nat.card A = Nat.card X := by
  refine Nat.card_congr (Equiv.ofBijective (fun a : A => a • x) ⟨?_,tr⟩)
  intro a b (h : a • x = b • x)
  apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨c,rfl⟩ := tr y
  rw [← mul_smul,comm a c,mul_smul,h,← mul_smul,comm c b,mul_smul]
end Known

/-- The last group different from 1 in the derived series is abelian and normal. -/
lemma last_derived (G : Type*) [Group G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  have ex : ∃ n, Subgroup.derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  obtain ⟨k,hk⟩ : ∃ k, Nat.find ex = k + 1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro h
    have := Nat.find_spec ex
    rw [h,Subgroup.derivedSeries_zero] at this
    exact top_ne_bot this
  refine ⟨Subgroup.derivedSeries G k,Subgroup.derivedSeries_normal G k,
    Nat.find_min ex (by omega),fun a ha b hb => ?_⟩
  have last := Nat.find_spec ex
  rw [hk,Subgroup.derivedSeries_succ] at last
  have := Subgroup.commutator_mem_commutator ha hb
  rw [last,Subgroup.mem_bot] at this
  exact commutatorElement_eq_one_iff_mul_comm.mp this

variable [Fact p.Prime] {G : Subgroup (Perm X)}

/-- The orbit of a point under a group of prime order that moves some point is everything. -/
lemma circle [Finite X] (hX : Nat.card X = p) {c : Perm X} (hc : orderOf c = p) (x : X) :
    Function.Bijective fun i : ZMod p => (c^i.val) x := by
  classical
  have := Fintype.ofFinite X
  have pr : p.Prime := Fact.out
  -- All cycles have the length 1 or `p`, so `c` is one cycle of length `p`.
  have cyc : c.IsCycle := Equiv.Perm.isCycle_of_prime_order' (hc ▸ pr)
    (by rw [hc,← Nat.card_eq_fintype_card,hX]; have := pr.pos; omega)
  have supp : c.supportFinset = Finset.univ := Finset.eq_univ_of_card _
    (by rw [← cyc.orderOf,hc,← hX,Nat.card_eq_fintype_card])
  have mv (y : X) : c y ≠ y := Equiv.Perm.mem_supportFinset_iff.mp (by rw [supp]; exact Finset.mem_univ y)
  have surj : Function.Surjective fun i : ZMod p => (c^i.val) x := by
    intro y
    obtain ⟨n,hn⟩ := (cyc.sameCycle (mv x) (mv y)).exists_nat_pow_eq
    refine ⟨n,?_⟩
    change (c^(n : ZMod p).val) x = y
    rw [ZMod.val_natCast,← hc,pow_mod_orderOf,hn]
  exact (Nat.bijective_iff_surjective_and_card _).mpr ⟨surj,by rw [hX,Nat.card_zmod]⟩

/-- Step 1. The numbering of the points along the cycle of a normal subgroup with p elements. -/
lemma numbering [Finite X] (hX : Nat.card X = p) (tr : ∀ x y : X, ∃ g ∈ G, g x = y)
    (sol : Group.IsSolvable G) : Affine p G := by
  classical
  have pr : p.Prime := Fact.out
  have two : 1 < Nat.card X := hX ▸ pr.one_lt
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp two
  have : IsPretransitive G X := ⟨fun x y => by
    obtain ⟨g,hg,e⟩ := tr x y; exact ⟨⟨g,hg⟩,e⟩⟩
  have : Nontrivial G := by
    obtain ⟨x,y,ne⟩ := exists_pair_ne X
    obtain ⟨g,hg,e⟩ := tr x y
    exact ⟨⟨g,hg⟩,1,fun h => ne ((Perm.congr_fun (congrArg Subtype.val h) x).symm.trans e)⟩
  obtain ⟨A,nor,ne,ab⟩ := last_derived G
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  -- The common size of the orbits is not 1, so it is p.
  have trA (x : X) (y : X) : ∃ a : A, a • x = y := by
    have big : ∃ z : X, Nat.card (orbit A z) ≠ 1 := by
      by_contra h
      push Not at h
      apply ne
      rw [eq_bot_iff]
      intro a ha
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext
      apply Equiv.ext
      intro z
      have := (Nat.card_eq_one_iff_unique.mp (h z)).1
      exact congrArg Subtype.val (Subsingleton.elim
        (⟨(⟨a,ha⟩ : A) • z,mem_orbit _ _⟩ : orbit A z) ⟨z,mem_orbit_self _⟩)
    obtain ⟨z,hz⟩ := big
    have full : Nat.card (orbit A z) = Nat.card X := by
      rw [hX]
      exact ((Nat.dvd_prime pr).mp (hX ▸ orbit_card_dvd A z)).resolve_left hz
    have univ : orbit A z = Set.univ := Set.eq_of_subset_of_ncard_le
      (Set.subset_univ _) (by rw [Set.ncard_univ,← full,Nat.card_coe_set_eq]) (Set.toFinite _)
    have hx : x ∈ orbit A z := univ ▸ Set.mem_univ x
    have hy : y ∈ orbit A z := univ ▸ Set.mem_univ y
    rw [← orbit_eq_iff.mpr hx] at hy
    exact hy
  have cardA : Nat.card A = p :=
    (regular_card A (fun a b => Subtype.ext (ab a a.2 b b.2)) x₀ (trA x₀)).trans hX
  -- A generator of A.
  have : IsCyclic A := isCyclic_of_prime_card cardA
  obtain ⟨c,hc⟩ := IsCyclic.exists_generator (α := A)
  let d : Perm X := (c : G)
  have ordc : orderOf c = p := (orderOf_eq_card_of_forall_mem_zpowers hc).trans cardA
  have ordd : orderOf d = p := by
    rw [show d = (G.subtype.comp A.subtype) c from rfl,
      orderOf_injective _ (Subtype.val_injective.comp Subtype.val_injective)]
    exact ordc
  let e : ZMod p ≃ X := Equiv.ofBijective _ (circle hX ordd x₀)
  have he (n : ℕ) : e n = (d^n) x₀ := by
    change (d^(n : ZMod p).val) x₀ = _
    rw [ZMod.val_natCast,← ordd,pow_mod_orderOf]
  refine ⟨e.symm,fun g hg => ?_⟩
  -- Conjugation by g raises c to a power a.
  obtain ⟨a,ha⟩ : ∃ a : ℕ, g * d * g⁻¹ = d^a := by
    have m := nor.conj_mem c c.2 ⟨g,hg⟩
    obtain ⟨a,ha⟩ := (mem_powers_iff_mem_zpowers.mpr (hc ⟨_,m⟩))
    exact ⟨a,(congrArg (fun t : A => ((t : G) : Perm X)) ha).symm⟩
  obtain ⟨b,hb⟩ : ∃ b : ℕ, g x₀ = (d^b) x₀ :=
    ⟨(e.symm (g x₀)).val,(e.apply_symm_apply (g x₀)).symm⟩
  refine ⟨a,b,?_,fun x => ?_⟩
  · intro h
    have : d^a = 1 := orderOf_dvd_iff_pow_eq_one.mp (ordd ▸ (ZMod.natCast_eq_zero_iff a p).mp h)
    rw [this,mul_inv_eq_one,mul_eq_left] at ha
    rw [ha,orderOf_one] at ordd
    exact pr.one_lt.ne ordd
  · obtain ⟨i,rfl⟩ := e.surjective x
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_eq]
    calc g (e i) = (g * d^i.val) x₀ := rfl
      _ = ((g * d * g⁻¹)^i.val * g) x₀ := by rw [conj_pow]; simp
      _ = (d^(a*i.val)) ((d^b) x₀) := by rw [ha,← pow_mul,Perm.mul_apply,hb]
      _ = e ((a*i.val+b : ℕ) : ZMod p) := by rw [he,pow_add]; rfl
      _ = e (a*i+b) := by push_cast; rw [ZMod.natCast_zmod_val]

/-- Step 2. A map `x ↦ a x + b` with two fixed points is the identity. -/
lemma sharp_of_affine (h : Affine p G) : Sharp G := by
  obtain ⟨e,he⟩ := h
  intro g hg x y ne hx hy
  obtain ⟨a,b,_,ab⟩ := he g hg
  have ex := ab x
  have ey := ab y
  rw [hx] at ex
  rw [hy] at ey
  have a1 : a = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (e.injective.ne ne))
    linear_combination ey - ex
  have b0 : b = 0 := by rw [a1] at ex; linear_combination -ex
  apply Equiv.ext
  intro z
  apply e.injective
  rw [ab z,a1,b0,one_mul,add_zero]; rfl

/-- The elements without fixed points. -/
def free (G : Subgroup (Perm X)) : Set G := {g | ∀ x, g.1 x ≠ x}

lemma mem_free {g : G} : g ∈ free G ↔ ∀ x, g.1 x ≠ x := Iff.rfl

/-- Step 3. There are exactly p - 1 elements without fixed points, by counting the others. -/
lemma free_card [Finite X] (hX : Nat.card X = p) (tr : ∀ x y : X, ∃ g ∈ G, g x = y)
    (sh : Sharp G) : Nat.card (free G) = p - 1 := by
  classical
  have pr : p.Prime := Fact.out
  have := Fintype.ofFinite X
  have : Fintype G := Fintype.ofFinite _
  have : IsPretransitive G X := ⟨fun x y => by
    obtain ⟨g,hg,e⟩ := tr x y; exact ⟨⟨g,hg⟩,e⟩⟩
  obtain ⟨x₀⟩ : Nonempty X := (Nat.card_pos_iff.mp (hX ▸ pr.pos)).1
  let m := Nat.card (stabilizer G x₀)
  have size (x : X) : Nat.card (stabilizer G x) = m ∧ Nat.card G = p * m := by
    have s (y : X) : p * Nat.card (stabilizer G y) = Nat.card G := by
      rw [← hX,← index_stabilizer_of_transitive G y,Subgroup.index_mul_card]
    exact ⟨Nat.eq_of_mul_eq_mul_left pr.pos ((s x).trans (s x₀).symm),(s x₀).symm⟩
  -- Each g ≠ 1 with a fixed point has exactly one.
  let F : Finset G := {g | g ≠ 1 ∧ ∃ x, g.1 x = x}
  have cardF : F.card = p * (m-1) := by
    have eq : F = Finset.univ.biUnion fun x : X => ({g : G | g ≠ 1 ∧ g.1 x = x} : Finset G) := by
      ext g; simp [F]
    rw [eq,Finset.card_biUnion]
    · have each (x : X) : ({g : G | g ≠ 1 ∧ g.1 x = x} : Finset G).card = m-1 := by
        have : ({g : G | g ≠ 1 ∧ g.1 x = x} : Finset G) =
            ({g : G | g.1 x = x} : Finset G).erase 1 := by ext g; simp
        rw [this,Finset.card_erase_of_mem (by simp),← (size x).1,Nat.card_eq_fintype_card,
          Fintype.card_subtype]
        rfl
      simp only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul]
      rw [← hX,Nat.card_eq_fintype_card]
    · intro x _ y _ ne
      apply Finset.disjoint_left.mpr
      intro g hx hy
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
      exact hx.1 (Subtype.ext (sh g g.2 x y ne hx.2 hy.2))
  have split : Nat.card (free G) + F.card + 1 = Nat.card G := by
    have h1 : (1:G) ∉ F := by simp [F]
    have compl : (Finset.univ.filter (· ∈ free G)) = (insert 1 F)ᶜ := by
      ext g
      simp only [mem_free,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_compl,Finset.mem_insert,F,not_or,not_and,not_exists]
      constructor
      · intro h
        exact ⟨fun e => h x₀ (by rw [e]; rfl),fun _ => h⟩
      · rintro ⟨n,h⟩; exact h n
    have c := Finset.card_compl_add_card (insert 1 F)
    rw [← compl,Finset.card_insert_of_notMem h1] at c
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← c,Fintype.card_subtype,add_assoc]
  have mpos : 0 < m := Nat.card_pos
  have q := (size x₀).2
  obtain ⟨k,hk⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  rw [cardF,q,hk,Nat.add_sub_cancel,mul_add,mul_one] at split
  omega

/-- Step 3. These elements and the identity are the powers of one element of order p, and they
form a normal subgroup. -/
lemma kernel [Finite X] (hX : Nat.card X = p) (tr : ∀ x y : X, ∃ g ∈ G, g x = y)
    (sh : Sharp G) : ∃ c : G, orderOf c = p ∧
      (∀ g : G, g ∈ Subgroup.zpowers c ↔ g = 1 ∨ g ∈ free G) ∧ (Subgroup.zpowers c).Normal := by
  classical
  have pr : p.Prime := Fact.out
  obtain ⟨x₀⟩ : Nonempty X := (Nat.card_pos_iff.mp (hX ▸ pr.pos)).1
  have : IsPretransitive G X := ⟨fun x y => by
    obtain ⟨g,hg,e⟩ := tr x y; exact ⟨⟨g,hg⟩,e⟩⟩
  have dv : p ∣ Nat.card G := by
    rw [← hX,← index_stabilizer_of_transitive G x₀]; exact Subgroup.index_dvd_card _
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' p dv
  have ord : orderOf c.1 = p := by rw [Subgroup.orderOf_coe,hc]
  -- The powers of c different from 1 have no fixed point.
  have sub : (Subgroup.zpowers c : Set G) \ {1} ⊆ free G := by
    rintro g ⟨hg,g1⟩ x hx
    have og : orderOf g = p := ((Nat.dvd_prime pr).mp (hc ▸ orderOf_dvd_of_mem_zpowers hg)).resolve_left
      (fun h => g1 (orderOf_eq_one_iff.mp h))
    have inj := (circle hX (c := g.1) (by rw [Subgroup.orderOf_coe,og]) x).1
    have : (0 : ZMod p) = 1 := inj (by
      have : Fact (1 < p) := ⟨pr.one_lt⟩
      simp [ZMod.val_one,hx])
    exact zero_ne_one this
  have eq : (Subgroup.zpowers c : Set G) \ {1} = free G := by
    apply Set.eq_of_subset_of_ncard_le sub _ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq,free_card hX tr sh,Set.ncard_sdiff_singleton_of_mem (one_mem _),
      ← Nat.card_coe_set_eq]
    change _ ≤ Nat.card (Subgroup.zpowers c) - 1
    rw [Nat.card_zpowers,hc]
  have mem (g : G) : g ∈ Subgroup.zpowers c ↔ g = 1 ∨ g ∈ free G := by
    rw [← eq]
    by_cases h : g = 1
    · simp [h,one_mem]
    · simp [h]
  refine ⟨c,hc,mem,⟨fun g hg k => ?_⟩⟩
  -- A conjugate of an element without fixed points has none.
  rw [mem] at hg ⊢
  rcases hg with rfl|hg
  · left; group
  · right
    intro x hx
    apply hg (k.1⁻¹ x)
    apply k.1.injective
    have e : k.1 (k.1⁻¹ x) = x := k.1.apply_symm_apply x
    rw [e]
    exact hx

/-- Step 4. The stabiliser is abelian, because it embeds into the automorphisms of a cyclic group. -/
lemma solvable [Finite X] (hX : Nat.card X = p) (tr : ∀ x y : X, ∃ g ∈ G, g x = y)
    (sh : Sharp G) : Group.IsSolvable G := by
  classical
  have pr : p.Prime := Fact.out
  obtain ⟨x₀⟩ : Nonempty X := (Nat.card_pos_iff.mp (hX ▸ pr.pos)).1
  have : IsPretransitive G X := ⟨fun x y => by
    obtain ⟨g,hg,e⟩ := tr x y; exact ⟨⟨g,hg⟩,e⟩⟩
  obtain ⟨c,hc,mem,nor⟩ := kernel hX tr sh
  let P := Subgroup.zpowers c
  let H := stabilizer G x₀
  have cardP : Nat.card P = p := by rw [Nat.card_zpowers,hc]
  -- An element of H that commutes with c is 1.
  have cent (h : G) (hh : h ∈ H) (com : h * c = c * h) : h = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨i,rfl⟩ := (circle hX (c := c.1) (by rw [Subgroup.orderOf_coe,hc]) x₀).2 x
    have k : h * c^i.val = c^i.val * h := (Commute.pow_right com _)
    calc h.1 ((c.1^i.val) x₀) = (h * c^i.val).1 x₀ := rfl
      _ = (c^i.val * h).1 x₀ := by rw [k]
      _ = (c.1^i.val) (h.1 x₀) := rfl
      _ = (c.1^i.val) x₀ := congrArg _ hh
  -- Conjugation is an injective homomorphism from H to the automorphisms of P.
  let φ : H →* MulAut P := (MulAut.conjNormal (H := P)).comp H.subtype
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro h e
    apply Subtype.ext
    apply cent h h.2
    have := congrArg Subtype.val (DFunLike.congr_fun e (⟨c,Subgroup.mem_zpowers c⟩ : P))
    change h.1 * c * h.1⁻¹ = c at this
    exact mul_inv_eq_iff_eq_mul.mp this
  -- The automorphisms of a cyclic group commute.
  have autComm (α β : MulAut P) : α * β = β * α := by
    have power (γ : MulAut P) : ∃ n : ℤ, ∀ z : P, γ z = z^n := by
      obtain ⟨n,hn⟩ := MonoidHom.map_cyclic γ.toMonoidHom
      exact ⟨n,hn⟩
    obtain ⟨m,hm⟩ := power α
    obtain ⟨n,hn⟩ := power β
    apply MulEquiv.ext
    intro z
    apply Subtype.ext
    change (α (β z)).1 = (β (α z)).1
    rw [hm,hn,hn,hm,← zpow_mul,← zpow_mul,mul_comm]
  have abH (h k : H) : h * k = k * h := inj (by rw [map_mul,map_mul,autComm])
  -- H meets P in 1, and G = H P, so G/P is isomorphic to H.
  let ψ : H →* G ⧸ P := (QuotientGroup.mk' P).comp H.subtype
  have ψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro h e
    have hp : h.1 ∈ P := (QuotientGroup.eq_one_iff _).mp e
    exact Subtype.ext (((mem _).mp hp).resolve_right fun f => f x₀ h.2)
  have ψbij : Function.Bijective ψ := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨ψinj,?_⟩
    apply Nat.eq_of_mul_eq_mul_left pr.pos
    calc p * Nat.card H = Nat.card G := by
          rw [← hX,← index_stabilizer_of_transitive G x₀,Subgroup.index_mul_card]
      _ = p * Nat.card (G ⧸ P) := by
          rw [Subgroup.card_eq_card_quotient_mul_card_subgroup P,cardP,mul_comm]
  have solP : Group.IsSolvable P := Group.isSolvable_of_comm fun a b => mul_comm' a b
  have solQ : Group.IsSolvable (G ⧸ P) := Group.isSolvable_of_comm fun a b => by
    obtain ⟨h,rfl⟩ := ψbij.2 a
    obtain ⟨k,rfl⟩ := ψbij.2 b
    rw [← map_mul,abH,map_mul]
  exact Group.isSolvable_of_subgroup_quotient P

/-- fld.inverse-galois.affine-group.proof -/
theorem affineGroup (p : ℕ) (hp : p.Prime) (X : Type*) (hX : Nat.card X = p)
    (G : Subgroup (Perm X)) (tr : ∀ x y : X, ∃ g ∈ G, g x = y) :
    List.TFAE [Group.IsSolvable G,
      ∃ e : X ≃ ZMod p, ∀ g ∈ G, ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, e (g x) = a * e x + b,
      ∀ g ∈ G, ∀ x y : X, x ≠ y → g x = x → g y = y → g = 1] := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite X := (Nat.card_pos_iff.mp (hX ▸ hp.pos)).2
  tfae_have 1 → 2 := numbering hX tr
  tfae_have 2 → 3 := sharp_of_affine
  tfae_have 3 → 1 := solvable hX tr
  tfae_finish

end Arche.Lessons.InverseGalois.AffineGroup
