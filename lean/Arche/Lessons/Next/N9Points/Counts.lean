import Arche.Lessons.Matchings.BirkhoffLattice
import Arche.Lessons.GroupProofs.Order.DiamondCriterion
import Arche.Lessons.GroupProofs.Order.DistributiveLattices
import Arche.Lessons.Next.N6Mirror.FiniteOrders
import Arche.Lessons.First.W2Laws.Boolean

/-!
What the irreducible elements of a finite distributive lattice count, the diamond as the lattice for
which the count fails, and two computations: the divisors of `72` and the circuits with three
switches. `Irr` and the map `D(x) = {p irreducible | p ≤ x}` are those of the certificate of
`comb.order.birkhoff`. A finite lattice that is not empty has a least and a greatest element; they are
named by `OrderBot` and `BoundedOrder`.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Arche.Lessons.Next.N9Points.Counts

open Arche.Lessons.Matchings.BirkhoffLattice

universe u v

/-! ## `alg.points.counts` -/

section Chains

variable {P : Type u} [PartialOrder P]

/-- An element that is comparable with all elements of a maximal chain belongs to it. -/
theorem mem_of_comparable {C : Set P} (hC : IsMaxChain (· ≤ ·) C) {m : P}
    (h : ∀ x ∈ C, m ≤ x ∨ x ≤ m) : m ∈ C := by
  have : C = insert m C := hC.2 (hC.1.insert fun x hx _ => h x hx) (Set.subset_insert m C)
  rw [this]
  exact Set.mem_insert m C

/-- If a number `r x` grows strictly, and between `x < y` one can always go up by exactly one, then a
maximal chain takes each value from the least to the greatest exactly once. -/
theorem maximal_chain [Finite P] (r : P → ℕ) (hr : StrictMono r) {o t : P} (ho : ∀ x, o ≤ x)
    (ht : ∀ x, x ≤ t) (h0 : r o = 0)
    (one : ∀ x y, x < y → ∃ z, x < z ∧ z ≤ y ∧ r z = r x + 1)
    {C : Set P} (hC : IsMaxChain (· ≤ ·) C) : C.ncard = r t + 1 := by
  classical
  have oC : o ∈ C := mem_of_comparable hC fun x _ => Or.inl (ho x)
  have tC : t ∈ C := mem_of_comparable hC fun x _ => Or.inr (ht x)
  have inj : Set.InjOn r C := by
    intro x hx y hy e
    by_contra ne
    rcases hC.1 hx hy ne with h | h
    · exact (hr (lt_of_le_of_ne h ne)).ne e
    · exact (hr (lt_of_le_of_ne h (Ne.symm ne))).ne e.symm
  have im : r '' C = Set.Iic (r t) := by
    refine Set.Subset.antisymm ?_ fun j hj => ?_
    · rintro _ ⟨x, _, rfl⟩
      exact hr.monotone (ht x)
    -- the last member `x` with at most `j`
    obtain ⟨x, ⟨hx, hxj⟩, xmax⟩ := Set.exists_max_image {x | x ∈ C ∧ r x ≤ j} r
      (Set.toFinite _) ⟨o, oC, by omega⟩
    refine ⟨x, hx, le_antisymm hxj ?_⟩
    by_contra hlt
    have xt : x < t := lt_of_le_of_ne (ht x) fun e => by
      subst e
      exact hlt hj
    -- the next member `y`
    obtain ⟨y, ⟨hy, hxy⟩, ymin⟩ := Set.exists_min_image {y | y ∈ C ∧ x < y} r
      (Set.toFinite _) ⟨t, tC, xt⟩
    obtain ⟨z, hxz, hzy, hz⟩ := one x y hxy
    have zC : z ∈ C := mem_of_comparable hC fun w hw => by
      by_cases hwx : w ≤ x
      · exact Or.inr (hwx.trans hxz.le)
      · have xw : x < w := by
          have ne : x ≠ w := fun e => hwx e.ge
          exact lt_of_le_of_ne ((hC.1 hx hw ne).resolve_right hwx) ne
        have ryw := ymin w ⟨hw, xw⟩
        refine Or.inl (hzy.trans ?_)
        by_contra hyw
        have ne : y ≠ w := fun e => hyw e.le
        exact absurd (hr (lt_of_le_of_ne ((hC.1 hy hw ne).resolve_left hyw) ne.symm)) (by omega)
    have := xmax z ⟨zC, by omega⟩
    omega
  rw [← inj.ncard_image, im, Set.ncard_eq_toFinset_card', Set.toFinset_Iic, Nat.card_Iic]

end Chains

section Counts

variable {L : Type u} [DistribLattice L] [Fintype L] [BoundedOrder L]

omit [Fintype L] in
theorem D_mono {x y : L} (h : x ≤ y) : D x ⊆ D y := fun _ hp => le_trans hp h

theorem D_injective : Function.Injective (D : L → Set {p : L // Irr p}) := fun _ _ e =>
  representation.1.1 (Subtype.ext e)

theorem le_of_D {x y : L} (h : D x ⊆ D y) : x ≤ y := by
  have : D (x ⊓ y) = D x := by rw [(representation.2 x y).1, Set.inter_eq_left.2 h]
  exact inf_eq_left.1 (D_injective this)

omit [Fintype L] in
theorem D_bot : D (⊥ : L) = ∅ := Set.eq_empty_of_forall_notMem fun p hp =>
  p.2.1 (le_bot_iff.1 hp)

omit [Fintype L] in
theorem D_top : D (⊤ : L) = Set.univ := Set.eq_univ_of_forall fun _ => le_top

/-- Step 1. If `D ⊊ D'` are lower sets and `p` is minimal in `D' \ D`, then `D ∪ {p}` is a lower set
between them. -/
theorem add_one {x y : L} (h : x < y) :
    ∃ z, x < z ∧ z ≤ y ∧ (D z).ncard = (D x).ncard + 1 := by
  have ne : (D y \ D x).Nonempty := by
    by_contra e
    exact h.not_ge (le_of_D (Set.sdiff_eq_empty.1 (Set.not_nonempty_iff_eq_empty.1 e)))
  obtain ⟨p, hp⟩ := (Set.toFinite (D y \ D x)).exists_minimal ne
  have low : IsLowerSet (insert p (D x)) := by
    rintro a b hba (rfl | ha)
    · by_cases hb : b ∈ D x
      · exact Or.inr hb
      · exact Or.inl (le_antisymm hba (hp.2 ⟨le_trans hba hp.1.1, hb⟩ hba))
    · exact Or.inr (le_trans hba ha)
  obtain ⟨z, hz⟩ := representation.1.2 ⟨_, low⟩
  have hz : D z = insert p (D x) := congrArg Subtype.val hz
  refine ⟨z, lt_of_le_of_ne (le_of_D (hz ▸ Set.subset_insert _ _)) ?_, le_of_D ?_, ?_⟩
  · rintro rfl
    exact hp.1.2 (hz ▸ Set.mem_insert _ _)
  · rw [hz]
    exact Set.insert_subset hp.1.1 (D_mono h.le)
  · rw [hz, Set.ncard_insert_of_notMem hp.1.2]

/-- Step 1. A maximal chain begins with `∅`, ends with `J`, and each step adds one element. -/
theorem chain_card {C : Set L} (hC : IsMaxChain (· ≤ ·) C) :
    C.ncard = Nat.card {p : L // Irr p} + 1 := by
  have := maximal_chain (fun x : L => (D x).ncard)
    (fun x y h => Set.ncard_lt_ncard
      ⟨D_mono h.le, fun h' => h.not_ge (le_of_D h')⟩) (fun _ => bot_le) (fun _ => le_top)
    (by simp [D_bot]) (fun _ _ => add_one) hC
  rwa [D_top, Set.ncard_univ] at this

/-- `alg.points.counts.proof`. `L` is a finite distributive lattice that is not empty, and `k` is the
number of its irreducible elements. (a) Every maximal chain has `k + 1` elements, so `k` steps.
(b) `k + 1 ≤ |L| ≤ 2 ^ k`. (c) `L` is a Boolean algebra, that is, every element has a complement, if
and only if no two different irreducible elements are comparable. -/
theorem counts :
    (∀ C : Set L, IsMaxChain (· ≤ ·) C → C.ncard = Nat.card {p : L // Irr p} + 1) ∧
    (Nat.card {p : L // Irr p} + 1 ≤ Nat.card L ∧ Nat.card L ≤ 2 ^ Nat.card {p : L // Irr p}) ∧
    ((∀ x : L, ∃ y, x ⊓ y = ⊥ ∧ x ⊔ y = ⊤) ↔
      ∀ p q : {p : L // Irr p}, p ≠ q → ¬ p ≤ q ∧ ¬ q ≤ p) := by
  classical
  refine ⟨fun C hC => chain_card hC, ⟨?_, ?_⟩, fun h p q ne => ?_, fun h x => ?_⟩
  · -- Step 2
    rw [← chain_card (maxChain_spec (r := ((· ≤ ·) : L → L → Prop)))]
    exact Set.ncard_le_card _
  · refine (Nat.card_le_card_of_injective _ D_injective).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
  · -- Step 3, second half
    have no : ∀ p q : {p : L // Irr p}, p ≠ q → ¬ p ≤ q := by
      intro p q ne hpq
      obtain ⟨y, h1, h2⟩ := h p.1
      have hq : q ∈ D p.1 ∪ D y := by
        rw [← (representation.2 _ _).2, h2, D_top]
        trivial
      have qy : q ∈ D y := hq.resolve_left fun hqp => ne (le_antisymm hpq hqp)
      have py : p ∈ D y := le_trans (show p.1 ≤ q.1 from hpq) qy
      have : p ∈ D (p.1 ⊓ y) := by
        rw [(representation.2 _ _).1]
        exact ⟨show p.1 ≤ p.1 from le_rfl, py⟩
      rw [h1, D_bot] at this
      exact this
    exact ⟨no p q ne, no q p ne.symm⟩
  · -- Step 3, first half: every subset is a lower set
    have low : IsLowerSet (D x)ᶜ := fun a b hba ha => by
      by_cases e : b = a
      · exact e ▸ ha
      · exact absurd hba (h b a e).1
    obtain ⟨y, hy⟩ := representation.1.2 ⟨_, low⟩
    have hy : D y = (D x)ᶜ := congrArg Subtype.val hy
    refine ⟨y, D_injective ?_, D_injective ?_⟩
    · rw [(representation.2 _ _).1, hy, D_bot, Set.inter_compl_self]
    · rw [(representation.2 _ _).2, hy, D_top, Set.union_compl_self]

end Counts

/-! ## `alg.points.false-lower-sets` -/

section Diamond

open Arche.Lessons.GroupProofs.Order.DiamondCriterion (M3)

/-- Irreducible elements in any lattice with a least element. For a distributive lattice this is the
definition `Irr`. -/
def IrrIn {L : Type u} [Lattice L] [OrderBot L] (p : L) : Prop :=
  p ≠ ⊥ ∧ ∀ x y, p = x ⊔ y → p = x ∨ p = y

/-- The map of the claim, `x ↦ {p irreducible | p ≤ x}`, with values in the lower sets. -/
def below {L : Type u} [Lattice L] [OrderBot L] (x : L) : LowerSet {p : L // IrrIn p} :=
  ⟨{p | p.1 ≤ x}, fun _ _ h h' => le_trans h h'⟩

/-- Each element of a finite lattice is the join of the irreducible elements below it. -/
theorem join_of_below {L : Type u} [Lattice L] [OrderBot L] [Finite L] (x : L) :
    IsLUB {p | IrrIn p ∧ p ≤ x} x := by
  refine ⟨fun p hp => hp.2, ?_⟩
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro b hb
    by_cases hz : x = ⊥
    · exact hz ▸ bot_le
    by_cases hi : IrrIn x
    · exact hb ⟨hi, le_rfl⟩
    unfold IrrIn at hi
    push Not at hi
    obtain ⟨y, z, e, hy, hz'⟩ := hi hz
    have yl : y ≤ x := e ▸ le_sup_left
    have zl : z ≤ x := e ▸ le_sup_right
    rw [e]
    exact sup_le (ih y (lt_of_le_of_ne yl hy.symm) fun p hp => hb ⟨hp.1, hp.2.trans yl⟩)
      (ih z (lt_of_le_of_ne zl hz'.symm) fun p hp => hb ⟨hp.1, hp.2.trans zl⟩)

theorem below_le {L : Type u} [Lattice L] [OrderBot L] [Finite L] {x y : L} :
    below x ≤ below y ↔ x ≤ y :=
  ⟨fun h => (join_of_below x).2 fun p hp => h (a := ⟨p, hp.1⟩) hp.2,
    fun h _ hp => le_trans hp h⟩

theorem below_injective {L : Type u} [Lattice L] [OrderBot L] [Finite L] :
    Function.Injective (below : L → _) := fun _ _ e =>
  le_antisymm (below_le.1 e.le) (below_le.1 e.ge)

/-- In a distributive lattice `r = r ∧ (p ∨ q) = (r ∧ p) ∨ (r ∧ q)`. -/
theorem prime_of_distributive {L : Type u} [Lattice L] [OrderBot L]
    (dist : ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) {r p q : L} (hr : IrrIn r) (h : r ≤ p ⊔ q) :
    r ≤ p ∨ r ≤ q := by
  have e : r = r ⊓ p ⊔ r ⊓ q := by rw [← dist, inf_eq_left.2 h]
  exact (hr.2 _ _ e).imp (fun a => inf_eq_left.1 a.symm) fun a => inf_eq_left.1 a.symm

/-- The map is onto exactly for the distributive lattices. -/
theorem below_surjective_iff {L : Type u} [Lattice L] [OrderBot L] [Finite L] :
    Function.Surjective (below : L → _) ↔ ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by
  constructor
  · intro h
    let e : L ≃o LowerSet {p : L // IrrIn p} :=
      RelIso.ofSurjective (OrderEmbedding.ofMapLEIff below fun _ _ => below_le) h
    intro x y z
    apply e.injective
    simp only [map_inf, map_sup]
    exact inf_sup_left _ _ _
  · intro dist
    have := Fintype.ofFinite L
    let _ : DistribLattice L := { (inferInstance : Lattice L) with
      le_sup_inf := (DistribLattice.ofInfSupLe fun x y z => (dist x y z).le).le_sup_inf }
    intro U
    obtain ⟨x, hx⟩ := (representation (L := L)).1.2 ⟨U.carrier, U.lower⟩
    exact ⟨x, LowerSet.ext (congrArg Subtype.val hx)⟩

instance : DecidableRel (α := M3) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (M3.le x y = true))

instance : OrderBot M3 where
  bot := .zero
  bot_le := by decide

/-- The irreducible elements of the diamond are the three in the middle. -/
theorem irr_diamond (x : M3) : IrrIn x ↔ x = .p ∨ x = .q ∨ x = .r := by
  unfold IrrIn
  revert x
  decide

theorem no_two_comparable (a b : {p : M3 // IrrIn p}) (h : b ≤ a) : b = a := by
  have key : ∀ a b : M3, (a = .p ∨ a = .q ∨ a = .r) → (b = .p ∨ b = .q ∨ b = .r) → b ≤ a → b = a := by
    decide
  exact Subtype.ext (key a.1 b.1 ((irr_diamond _).1 a.2) ((irr_diamond _).1 b.2) h)

theorem eight : Nat.card (LowerSet {p : M3 // IrrIn p}) = 8 := by
  classical
  have e : LowerSet {p : M3 // IrrIn p} ≃ Set {p : M3 // IrrIn p} :=
    { toFun := fun U => U
      invFun := fun s => ⟨s, fun a b h ha => no_two_comparable a b h ▸ ha⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have three : Nat.card {p : M3 // IrrIn p} = 3 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight irr_diamond), Nat.card_eq_fintype_card]
    decide
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card, three]
  rfl

/-- `alg.points.false-lower-sets.witness`. In the diamond the irreducible elements are `p, q, r`, all
eight subsets of them are lower sets, and there are only five elements; `r ≤ p ∨ q` although `r` is
below neither, which cannot happen to an irreducible element of a distributive lattice. So the claim
is false. What is true: the map is injective for every finite lattice, each element being the join of
the irreducible elements below it, and it is surjective exactly for the distributive ones. -/
theorem false_lower_sets :
    ((∀ x : M3, IrrIn x ↔ x = .p ∨ x = .q ∨ x = .r) ∧ (M3.one = .p ⊔ .q) ∧
      (∀ s : Set {p : M3 // IrrIn p}, IsLowerSet s) ∧
      Nat.card (Set {p : M3 // IrrIn p}) = 8 ∧ Nat.card M3 = 5 ∧
      (M3.r ≤ .p ⊔ .q ∧ ¬ M3.r ≤ .p ∧ ¬ M3.r ≤ .q)) ∧
    (¬ ∀ (L : Type) [Lattice L] [OrderBot L] [Finite L],
      Function.Bijective (below : L → LowerSet {p : L // IrrIn p})) ∧
    (∀ (L : Type u) [Lattice L] [OrderBot L], (∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) →
      ∀ r p q : L, IrrIn r → r ≤ p ⊔ q → r ≤ p ∨ r ≤ q) ∧
    ∀ (L : Type u) [Lattice L] [OrderBot L] [Finite L],
      (∀ x : L, IsLUB {p | IrrIn p ∧ p ≤ x} x) ∧
      Function.Injective (below : L → LowerSet {p : L // IrrIn p}) ∧
      (Function.Surjective (below : L → LowerSet {p : L // IrrIn p}) ↔
        ∀ x y z : L, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z) := by
  have low (s : Set {p : M3 // IrrIn p}) : IsLowerSet s :=
    fun a b h ha => no_two_comparable a b h ▸ ha
  have e : LowerSet {p : M3 // IrrIn p} ≃ Set {p : M3 // IrrIn p} :=
    ⟨fun U => U, fun s => ⟨s, low s⟩, fun _ => rfl, fun _ => rfl⟩
  have five : Nat.card M3 = 5 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨irr_diamond, by decide, low, (Nat.card_congr e).symm.trans eight, five,
    by decide, by decide, by decide⟩, fun h => ?_,
    fun L _ _ dist r p q => prime_of_distributive dist,
    fun L _ _ _ => ⟨join_of_below, below_injective, below_surjective_iff⟩⟩
  have := Nat.card_congr (Equiv.ofBijective _ (h M3))
  rw [eight, five] at this
  exact absurd this (by decide)

end Diamond

/-! ## `x.alg.points.finite` -/

section Divisors

open Arche.Lessons.GroupProofs.Order.DistributiveLattices (gcd_lcm)

/-- The divisors of `n`, ordered by divisibility. -/
def Dv (n : ℕ) : Type := {d : ℕ // d ∣ n}

instance (n : ℕ) : Lattice (Dv n) where
  le a b := a.1 ∣ b.1
  le_refl a := dvd_refl a.1
  le_trans _ _ _ h k := dvd_trans h k
  le_antisymm _ _ h k := Subtype.ext (Nat.dvd_antisymm h k)
  sup a b := ⟨Nat.lcm a.1 b.1, Nat.lcm_dvd a.2 b.2⟩
  inf a b := ⟨Nat.gcd a.1 b.1, (Nat.gcd_dvd_left _ _).trans a.2⟩
  le_sup_left a b := Nat.dvd_lcm_left a.1 b.1
  le_sup_right a b := Nat.dvd_lcm_right a.1 b.1
  sup_le _ _ _ h k := Nat.lcm_dvd h k
  inf_le_left a b := Nat.gcd_dvd_left a.1 b.1
  inf_le_right a b := Nat.gcd_dvd_right a.1 b.1
  le_inf _ _ _ h k := Nat.dvd_gcd h k

theorem Dv.distributive {n : ℕ} (a b c : Dv n) : a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c :=
  Subtype.ext (gcd_lcm a.1 b.1 c.1)

instance (n : ℕ) : DistribLattice (Dv n) where
  le_sup_inf := (DistribLattice.ofInfSupLe fun a b c : Dv n => (Dv.distributive a b c).le).le_sup_inf

instance (n : ℕ) : BoundedOrder (Dv n) where
  top := ⟨n, dvd_refl n⟩
  le_top a := a.2
  bot := ⟨1, one_dvd n⟩
  bot_le a := one_dvd a.1

theorem Dv.finite {n : ℕ} (hn : n ≠ 0) : Finite (Dv n) :=
  Finite.of_injective (fun d : Dv n => (⟨d.1, Nat.mem_divisors.2 ⟨d.2, hn⟩⟩ : Nat.divisors n))
    fun _ _ e => Subtype.ext (congrArg (fun x => x.1) e)

noncomputable instance (n : ℕ) [NeZero n] : Fintype (Dv n) :=
  have := Dv.finite (NeZero.ne n)
  Fintype.ofFinite _

/-- Step 1. A divisor is irreducible exactly if it is a power of a prime, different from `1`. -/
theorem irr_iff_primePow {n : ℕ} (hn : n ≠ 0) (d : Dv n) : Irr d ↔ IsPrimePow d.1 := by
  have h0 : d.1 ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ d.2))
  constructor
  · -- if two primes divide `d`, it is the least common multiple of two smaller divisors
    rintro ⟨h1, h2⟩
    have h1 : d.1 ≠ 1 := fun h => h1 (Subtype.ext h)
    let p := d.1.minFac
    have pp : p.Prime := Nat.minFac_prime h1
    have mul := Nat.ordProj_mul_ordCompl_eq_self d.1 p
    have cop : Nat.Coprime (p ^ d.1.factorization p) (d.1 / p ^ d.1.factorization p) :=
      (Nat.coprime_ordCompl pp h0).pow_left _
    have lcm := cop.lcm_eq_mul.trans mul
    have a1 : p ^ d.1.factorization p ∣ d.1 := Nat.ordProj_dvd _ _
    have a2 : d.1 / p ^ d.1.factorization p ∣ d.1 := Nat.ordCompl_dvd _ _
    refine (exists_ordCompl_eq_one_iff_isPrimePow h1).2 ⟨p, pp, ?_⟩
    rcases h2 ⟨_, a1.trans d.2⟩ ⟨_, a2.trans d.2⟩ (Subtype.ext lcm.symm) with h | h
    · have h : d.1 = p ^ d.1.factorization p := congrArg Subtype.val h
      rw [← h, Nat.div_self (Nat.pos_of_ne_zero h0)]
    · -- the part without `p` is not `d`, since `p` divides `d`
      have h : d.1 = d.1 / p ^ d.1.factorization p := congrArg Subtype.val h
      exact absurd (h ▸ Nat.minFac_dvd d.1 : p ∣ d.1 / p ^ d.1.factorization p)
        (Nat.not_dvd_ordCompl pp h0)
  · -- of two divisors of a power of a prime one is a multiple of the other
    intro h
    obtain ⟨p, k, hp, hk, e⟩ := (isPrimePow_nat_iff _).1 h
    refine ⟨fun h => ?_, fun x y hxy => ?_⟩
    · have h : d.1 = 1 := congrArg Subtype.val h
      exact not_isPrimePow_one (R := ℕ) (h ▸ ‹IsPrimePow d.1›)
    · have ex : d.1 = Nat.lcm x.1 y.1 := congrArg Subtype.val hxy
      obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).1 (e ▸ ex ▸ Nat.dvd_lcm_left x.1 y.1 : x.1 ∣ p ^ k)
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).1 (e ▸ ex ▸ Nat.dvd_lcm_right x.1 y.1 : y.1 ∣ p ^ k)
      rcases le_total i j with h | h
      · exact Or.inr (Subtype.ext (ex.trans (Nat.lcm_eq_right (hi ▸ hj ▸ pow_dvd_pow p h))))
      · exact Or.inl (Subtype.ext (ex.trans (Nat.lcm_eq_left (hi ▸ hj ▸ pow_dvd_pow p h))))

end Divisors

section Reconstruct

variable {L : Type u} [DistribLattice L] [Fintype L] [BoundedOrder L]
variable {P : Type v} [PartialOrder P]

/-- A finite distributive lattice is the lattice of the lower sets of its irreducible elements, read
on any order `P` isomorphic to these. -/
noncomputable def lowerIso (e : {p : L // Irr p} ≃o P) : L ≃o LowerSet P :=
  (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
      (fun x : L => (⟨D x, fun _ _ h h' => le_trans h h'⟩ : LowerSet {p : L // Irr p}))
      fun _ _ => ⟨fun h => le_of_D h, fun h => D_mono h⟩)
    fun U => (representation.1.2 ⟨U.carrier, U.lower⟩).imp fun _ hx =>
      LowerSet.ext (congrArg Subtype.val hx)).trans (LowerSet.map e)

/-- An injective map onto the irreducible elements that respects and reflects the order. -/
noncomputable def irrIso (f : P → L) (le : ∀ a b, f a ≤ f b ↔ a ≤ b)
    (range : ∀ x : L, Irr x ↔ ∃ a, f a = x) : {p : L // Irr p} ≃o P :=
  (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
      (fun a => (⟨f a, (range _).2 ⟨a, rfl⟩⟩ : {p : L // Irr p})) fun a b => le a b)
    fun x => ((range x.1).1 x.2).imp fun _ h => Subtype.ext h).symm

/-- Lower sets of two orders side by side are chosen independently. -/
def lowerSum (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] :
    LowerSet (P ⊕ Q) ≃ LowerSet P × LowerSet Q where
  toFun U := (⟨{x | .inl x ∈ U}, fun _ _ h hx => U.lower (Sum.inl_le_inl_iff.2 h) hx⟩,
    ⟨{x | .inr x ∈ U}, fun _ _ h hx => U.lower (Sum.inr_le_inr_iff.2 h) hx⟩)
  invFun V := ⟨{x | Sum.elim (· ∈ V.1) (· ∈ V.2) x}, by
    rintro (a | a) (b | b) h hx
    · exact V.1.lower (Sum.inl_le_inl_iff.1 h) hx
    · exact absurd h Sum.not_inr_le_inl
    · exact absurd h Sum.not_inl_le_inr
    · exact V.2.lower (Sum.inr_le_inr_iff.1 h) hx⟩
  left_inv U := by ext (x | x) <;> rfl
  right_inv V := rfl

/-- Monotone maps from two orders side by side are chosen independently. -/
def monoSum (P : Type u) (Q : Type v) (R : Type) [PartialOrder P] [PartialOrder Q] [PartialOrder R] :
    (P ⊕ Q →o R) ≃ (P →o R) × (Q →o R) where
  toFun f := (⟨fun x => f (.inl x), fun _ _ h => f.monotone (Sum.inl_le_inl_iff.2 h)⟩,
    ⟨fun x => f (.inr x), fun _ _ h => f.monotone (Sum.inr_le_inr_iff.2 h)⟩)
  invFun g := ⟨Sum.elim g.1 g.2, by
    rintro (a | a) (b | b) h
    · exact g.1.monotone (Sum.inl_le_inl_iff.1 h)
    · exact absurd h Sum.not_inl_le_inr
    · exact absurd h Sum.not_inr_le_inl
    · exact g.2.monotone (Sum.inr_le_inr_iff.1 h)⟩
  left_inv f := by ext (x | x) <;> rfl
  right_inv g := rfl

end Reconstruct

section Finite

open Arche.Lessons.Next.N6Mirror.FiniteOrders (inv Respects rowIso finite_orders)

/-- The two chains `2 < 4 < 8` and `3 < 9` side by side. -/
def power : Fin 3 ⊕ Fin 2 → Dv 72
  | .inl i => ⟨2 ^ (i.1 + 1), by revert i; decide⟩
  | .inr j => ⟨3 ^ (j.1 + 1), by revert j; decide⟩

theorem power_le (a b : Fin 3 ⊕ Fin 2) : power a ≤ power b ↔ a ≤ b := by
  change (power a).1 ∣ (power b).1 ↔ a ≤ b
  rcases a with a | a <;> rcases b with b | b
  · rw [Sum.inl_le_inl_iff]
    revert a b
    decide
  · refine iff_of_false ?_ Sum.not_inl_le_inr
    revert a b
    decide
  · refine iff_of_false ?_ Sum.not_inr_le_inl
    revert a b
    decide
  · rw [Sum.inr_le_inr_iff]
    revert a b
    decide

theorem irr_72 (d : Dv 72) : Irr d ↔ d.1 = 2 ∨ d.1 = 4 ∨ d.1 = 8 ∨ d.1 = 3 ∨ d.1 = 9 := by
  rw [irr_iff_primePow (by decide)]
  have : ∀ d ∈ Nat.divisors 72, IsPrimePow d ↔ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 3 ∨ d = 9 := by
    simp only [isPrimePow_nat_iff_bounded]
    decide +kernel
  exact this d.1 (Nat.mem_divisors.2 ⟨d.2, by decide⟩)

noncomputable def iso72 : {p : Dv 72 // Irr p} ≃o Fin 3 ⊕ Fin 2 :=
  irrIso power power_le fun x => by
    rw [irr_72]
    constructor
    · rintro (h | h | h | h | h)
      exacts [⟨.inl 0, Subtype.ext h.symm⟩, ⟨.inl 1, Subtype.ext h.symm⟩,
        ⟨.inl 2, Subtype.ext h.symm⟩, ⟨.inr 0, Subtype.ext h.symm⟩, ⟨.inr 1, Subtype.ext h.symm⟩]
    · rintro ⟨a, rfl⟩
      revert a
      decide

/-- The chain `2 < 4 < 8`. -/
def power8 (i : Fin 3) : Dv 8 := ⟨2 ^ (i.1 + 1), by revert i; decide⟩

noncomputable def iso8 : {p : Dv 8 // Irr p} ≃o Fin 3 :=
  irrIso power8 (fun a b => by
    change (power8 a).1 ∣ (power8 b).1 ↔ a ≤ b
    revert a b
    decide) fun x => by
    rw [irr_iff_primePow (by decide)]
    have : ∀ d ∈ Nat.divisors 8, IsPrimePow d ↔ d = 2 ∨ d = 4 ∨ d = 8 := by
      simp only [isPrimePow_nat_iff_bounded]
      decide +kernel
    rw [this x.1 (Nat.mem_divisors.2 ⟨x.2, by decide⟩)]
    constructor
    · rintro (h | h | h)
      exacts [⟨0, Subtype.ext h.symm⟩, ⟨1, Subtype.ext h.symm⟩, ⟨2, Subtype.ext h.symm⟩]
    · rintro ⟨a, rfl⟩
      revert a
      decide

/-- Step 1. The first `0, 1, 2` or `3` members of one chain, the first `0, 1` or `2` of the other. -/
theorem lower_72 : Nat.card (LowerSet {p : Dv 72 // Irr p}) = 4 * 3 := by
  rw [Nat.card_congr (LowerSet.map iso72).toEquiv, Nat.card_congr (lowerSum _ _), Nat.card_prod,
    ← Nat.card_congr (rowIso 3).toEquiv, ← Nat.card_congr (rowIso 2).toEquiv, Nat.card_fin,
    Nat.card_fin]

theorem divisors_72 : Nat.card (Dv 72) = (3 + 1) * (2 + 1) := by
  have e : Dv 72 ≃ Nat.divisors 72 := Equiv.subtypeEquivRight fun d => by simp
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num,
    Nat.Coprime.card_divisors_mul (by norm_num), Nat.divisors_prime_pow Nat.prime_two,
    Nat.divisors_prime_pow Nat.prime_three]
  simp

/-- The points `p, q, r, s`. -/
inductive Four | p | q | r | s
  deriving DecidableEq, Fintype

/-- The order with `p < r`, `q < r` and `q < s`. -/
def Four.leB : Four → Four → Bool
  | .p, .r => true
  | .q, .r => true
  | .q, .s => true
  | x, y => x == y

instance : PartialOrder Four where
  le x y := Four.leB x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := Four) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (Four.leB x y = true))

/-- The lower sets of the four points as finite sets. -/
def lowerFour : Finset (Finset Four) := Finset.univ.filter fun s => ∀ a ∈ s, ∀ b, b ≤ a → b ∈ s

theorem mem_lowerFour (s : Finset Four) : s ∈ lowerFour ↔ IsLowerSet (s : Set Four) := by
  simp only [lowerFour, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h a b hb ha => h a ha b hb, fun h a ha b hb => h hb ha⟩

/-- Step 2. With neither of `p, q` one lower set, with `p` alone one, with `q` alone two, with both
four. -/
theorem four_cases :
    (lowerFour.filter fun s => Four.p ∉ s ∧ Four.q ∉ s).card = 1 ∧
    (lowerFour.filter fun s => Four.p ∈ s ∧ Four.q ∉ s).card = 1 ∧
    (lowerFour.filter fun s => Four.p ∉ s ∧ Four.q ∈ s).card = 2 ∧
    (lowerFour.filter fun s => Four.p ∈ s ∧ Four.q ∈ s).card = 4 := by decide +kernel

theorem card_lowerFour : lowerFour.card = 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := four_cases
  have a := Finset.card_filter_add_card_filter_not (s := lowerFour) fun s => Four.p ∈ s
  have b := Finset.card_filter_add_card_filter_not (s := lowerFour.filter fun s => Four.p ∈ s)
    fun s => Four.q ∈ s
  have c := Finset.card_filter_add_card_filter_not (s := lowerFour.filter fun s => ¬ Four.p ∈ s)
    fun s => Four.q ∈ s
  simp only [Finset.filter_filter] at b c
  omega

theorem card_lower_Four : Nat.card (LowerSet Four) = 8 := by
  classical
  let e : LowerSet Four ≃ lowerFour :=
    { toFun := fun U => ⟨(U : Set Four).toFinset, by
        rw [mem_lowerFour, Set.coe_toFinset]; exact U.lower⟩
      invFun := fun s => ⟨s.1, (mem_lowerFour s.1).1 s.2⟩
      left_inv := fun U => by ext x; simp
      right_inv := fun s => by ext x; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_lowerFour]

/-- The lattice of the lower sets of the four points has these points as its irreducible elements. -/
theorem irr_lower_Four : Nonempty ({E : LowerSet Four // Irr E} ≃o Four) := by
  classical
  have := finite_orders.{0, 0, 0}.2.2.2.1 Four
  refine ⟨irrIso LowerSet.Iic this.2.2.1 fun E => ?_⟩
  have h := this.2.1 E
  rw [show (∃ a, LowerSet.Iic a = E) ↔ ∃ a, E = LowerSet.Iic a from
    exists_congr fun _ => eq_comm, ← h]
  unfold Irr Arche.Lessons.Next.N6Mirror.Irreducible.IsIrreducible
  refine and_congr (not_congr ?_) (forall₂_congr fun U V => ?_)
  · rw [← LowerSet.coe_bot, SetLike.coe_set_eq]
  · rw [← LowerSet.coe_sup, SetLike.coe_set_eq, eq_comm (a := E) (b := U), eq_comm (a := E) (b := V)]

/-- A monotone list of `m` values out of three. -/
theorem card_mono (m : ℕ) : Nat.card (Fin m →o Fin 3) =
    (Finset.univ.filter fun f : Fin m → Fin 3 => ∀ i j, i ≤ j → f i ≤ f j).card := by
  classical
  let e : (Fin m →o Fin 3) ≃ {f : Fin m → Fin 3 // ∀ i j, i ≤ j → f i ≤ f j} :=
    ⟨fun f => ⟨f, f.monotone⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The maps of part (c). -/
def Keeps (h : Dv 8 → Dv 72) : Prop :=
  (∀ a b c : Dv 8, c.1 = Nat.gcd a.1 b.1 → (h c).1 = Nat.gcd (h a).1 (h b).1) ∧
  (∀ a b c : Dv 8, c.1 = Nat.lcm a.1 b.1 → (h c).1 = Nat.lcm (h a).1 (h b).1) ∧
  (∀ a : Dv 8, a.1 = 1 → (h a).1 = 1) ∧ ∀ a : Dv 8, a.1 = 8 → (h a).1 = 72

theorem keeps_iff (h : Dv 8 → Dv 72) : Keeps h ↔ (∀ a b, h (a ⊓ b) = h a ⊓ h b) ∧
    (∀ a b, h (a ⊔ b) = h a ⊔ h b) ∧ h ⊥ = ⊥ ∧ h ⊤ = ⊤ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun a b => Subtype.ext (h1 a b _ rfl), fun a b => Subtype.ext (h2 a b _ rfl),
      Subtype.ext (h3 _ rfl), Subtype.ext (h4 _ rfl)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun a b c e => ?_, fun a b c e => ?_, fun a e => ?_, fun a e => ?_⟩
    · obtain rfl : c = a ⊓ b := Subtype.ext e
      exact congrArg Subtype.val (h1 a b)
    · obtain rfl : c = a ⊔ b := Subtype.ext e
      exact congrArg Subtype.val (h2 a b)
    · obtain rfl : a = ⊥ := Subtype.ext e
      exact congrArg Subtype.val h3
    · obtain rfl : a = ⊤ := Subtype.ext e
      exact congrArg Subtype.val h4

/-- Step 3. The maps correspond to the monotone maps from the two chains to the chain `2 < 4 < 8`. -/
theorem maps_backwards : Nat.card {h : Dv 8 → Dv 72 // Keeps h} = Nat.card (Fin 3 ⊕ Fin 2 →o Fin 3) := by
  let e8 := lowerIso iso8
  let e72 := lowerIso iso72
  let conj : (Dv 8 → Dv 72) ≃ (LowerSet (Fin 3) → LowerSet (Fin 3 ⊕ Fin 2)) :=
    Equiv.arrowCongr e8.toEquiv e72.toEquiv
  have hc (h) (U : LowerSet (Fin 3)) : conj h U = e72 (h (e8.symm U)) := rfl
  have keep (h : Dv 8 → Dv 72) : Keeps h ↔ Respects (conj h) := by
    rw [keeps_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨fun U V => ?_, fun U V => ?_, ?_, ?_⟩
      · simp only [hc, map_sup, h2]
      · simp only [hc, map_inf, h1]
      · simp only [hc, map_bot, h3]
      · simp only [hc, map_top, h4]
    · rintro ⟨h2, h1, h3, h4⟩
      refine ⟨fun a b => e72.injective ?_, fun a b => e72.injective ?_, e72.injective ?_,
        e72.injective ?_⟩
      · simpa only [hc, map_inf, OrderIso.symm_apply_apply] using h1 (e8 a) (e8 b)
      · simpa only [hc, map_sup, OrderIso.symm_apply_apply] using h2 (e8 a) (e8 b)
      · simpa only [hc, map_bot] using h3
      · simpa only [hc, map_top] using h4
  have back := finite_orders.{0, 0, 0}.2.2.1 (Fin 3 ⊕ Fin 2) (Fin 3)
  let u : (Fin 3 ⊕ Fin 2 →o Fin 3) → {h : LowerSet (Fin 3) → LowerSet (Fin 3 ⊕ Fin 2) // Respects h} :=
    fun f => ⟨inv f, Arche.Lessons.Next.N6Mirror.FiniteOrders.inv_respects f⟩
  have hu : Function.Bijective u := by
    refine ⟨fun f g e => ?_, fun h => ?_⟩
    · exact (back _ (u g).2).unique (congrArg Subtype.val e) rfl
    · obtain ⟨f, hf, _⟩ := back h.1 h.2
      exact ⟨f, Subtype.ext hf⟩
  rw [Nat.card_congr (conj.subtypeEquiv keep), Nat.card_congr (Equiv.ofBijective u hu)]

/-- `x.alg.points.finite.solution`. (a) A divisor is irreducible exactly if it is a power of a prime
other than `1`; for `72` these are `2 ∣ 4 ∣ 8` and `3 ∣ 9`, with no relation between the two chains;
there are `4 · 3` lower sets and `(3 + 1)(2 + 1)` divisors. (b) A finite distributive lattice whose
irreducible elements are ordered like `p < r`, `q < r`, `q < s` has eight elements, and each maximal
chain has five elements, so four steps; there is such a lattice. (c) There are `60` maps. -/
theorem solution :
    ((∀ n : ℕ, n ≠ 0 → ∀ d : Dv n, Irr d ↔ IsPrimePow d.1) ∧
      (∀ d : Dv 72, Irr d ↔ d.1 = 2 ∨ d.1 = 4 ∨ d.1 = 8 ∨ d.1 = 3 ∨ d.1 = 9) ∧
      (2 ∣ 4 ∧ 4 ∣ 8 ∧ 3 ∣ 9 ∧ ∀ a ∈ [2, 4, 8], ∀ b ∈ [3, 9], ¬ a ∣ b ∧ ¬ b ∣ a) ∧
      Nat.card (LowerSet {p : Dv 72 // Irr p}) = 4 * 3 ∧
      72 = 2 ^ 3 * 3 ^ 2 ∧ Nat.card (Dv 72) = (3 + 1) * (2 + 1)) ∧
    ((∀ (L : Type u) [DistribLattice L] [Fintype L] [BoundedOrder L],
        Nonempty ({p : L // Irr p} ≃o Four) →
          Nat.card L = 8 ∧ ∀ C : Set L, IsMaxChain (· ≤ ·) C → C.ncard = 4 + 1) ∧
      Nat.card (LowerSet Four) = 8 ∧ Nonempty ({E : LowerSet Four // Irr E} ≃o Four)) ∧
    Nat.card {h : Dv 8 → Dv 72 // Keeps h} = 60 := by
  refine ⟨⟨fun n hn => irr_iff_primePow hn, irr_72, by decide, lower_72, by norm_num, divisors_72⟩,
    ⟨fun L _ _ _ ⟨e⟩ => ⟨?_, fun C hC => ?_⟩, card_lower_Four, irr_lower_Four⟩, ?_⟩
  · rw [Nat.card_congr (lowerIso e).toEquiv, card_lower_Four]
  · rw [counts.1 C hC, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    rfl
  · have ten : Nat.card (Fin 3 →o Fin 3) = 10 := by rw [card_mono]; decide +kernel
    have six : Nat.card (Fin 2 →o Fin 3) = 6 := by rw [card_mono]; decide +kernel
    rw [maps_backwards, Nat.card_congr (monoSum _ _ _), Nat.card_prod, ten, six]

end Finite

/-! ## `alg.points.eg-circuits` -/

section Circuits

open Arche.Lessons.First.W2Laws.Clone (Op termOps)
open Arche.Lessons.First.W2Laws.Boolean (lat boolean_operations lattice_term lattice_of_monotone)

/-- The circuits with `n` switches: the term operations of the lattice `{0,1}`. -/
def Term2 (n : ℕ) : Set (Op (Fin 2) n) := termOps lat n

/-- `f` preserves the order. -/
def Mono {n : ℕ} (f : Op (Fin 2) n) : Prop := ∀ u v : Fin n → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v

instance {n : ℕ} (f : Op (Fin 2) n) : Decidable (Mono f) :=
  inferInstanceAs (Decidable (∀ u v : Fin n → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v))

/-- The circuits are the maps that preserve the order and are neither of the two constants. -/
theorem circuit_iff {n : ℕ} (hn : 1 ≤ n) (f : Op (Fin 2) n) :
    f ∈ Term2 n ↔ Mono f ∧ f ≠ (fun _ => 0) ∧ f ≠ fun _ => 1 := by
  refine ((boolean_operations.1 n hn).2 f).trans ?_
  rw [and_comm]
  refine and_congr Iff.rfl ⟨fun h => ⟨fun e => h ⟨0, fun x => congrFun e x⟩,
    fun e => h ⟨1, fun x => congrFun e x⟩⟩, ?_⟩
  rintro ⟨h0, h1⟩ ⟨c, hc⟩
  rcases (show ∀ c : Fin 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
  exacts [h0 (funext hc), h1 (funext hc)]

/-- Leaving out the two constants. -/
theorem circuits_card {n : ℕ} (hn : 1 ≤ n) :
    (Term2 n).ncard + 2 = Nat.card {f : Op (Fin 2) n // Mono f} := by
  classical
  have e : {f : Op (Fin 2) n | Mono f} =
      insert (fun _ => 0) (insert (fun _ => 1) (Term2 n)) := by
    ext f
    rw [Set.mem_insert_iff, Set.mem_insert_iff, circuit_iff hn]
    constructor
    · intro h
      by_cases h0 : f = fun _ => 0
      · exact Or.inl h0
      · by_cases h1 : f = fun _ => 1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨h, h0, h1⟩)
    · rintro (rfl | rfl | h)
      · exact fun _ _ _ => le_rfl
      · exact fun _ _ _ => le_rfl
      · exact h.1
  have c := Nat.card_coe_set_eq {f : Op (Fin 2) n | Mono f}
  refine Eq.trans ?_ c.symm
  rw [e, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem]
  · exact fun h => ((circuit_iff hn _).1 h).2.2 rfl
  · rintro (h | h)
    · exact absurd (congrFun h fun _ => 0) (by simp)
    · exact ((circuit_iff hn _).1 h).2.1 rfl

/-- A map with `n + 1` switches is a pair of maps with `n` switches, `g = f(·, 0)` and `h = f(·, 1)`,
and it preserves the order exactly if `g` and `h` do and `g ≤ h`. -/
def split (n : ℕ) : {f : Op (Fin 2) (n + 1) // Mono f} ≃
    {q : Op (Fin 2) n × Op (Fin 2) n // Mono q.1 ∧ Mono q.2 ∧ ∀ x, q.1 x ≤ q.2 x} where
  toFun f := ⟨(fun x => f.1 (Fin.snoc (α := fun _ => Fin 2) x 0),
      fun x => f.1 (Fin.snoc (α := fun _ => Fin 2) x 1)),
    fun u v h => f.2 _ _ fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [h],
    fun u v h => f.2 _ _ fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [h],
    fun x => f.2 _ _ fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp⟩
  invFun q := ⟨fun x => if x (Fin.last n) = 0 then q.1.1 (Fin.init x) else q.1.2 (Fin.init x), by
    obtain ⟨⟨g, h⟩, hg, hh, hgh⟩ := q
    intro u v huv
    have hi : ∀ i, Fin.init u i ≤ Fin.init v i := fun i => huv i.castSucc
    have hl := huv (Fin.last n)
    change (if _ then g _ else h _) ≤ if _ then g _ else h _
    split_ifs with h1 h2 h2
    · exact hg _ _ hi
    · exact (hgh _).trans (hh _ _ hi)
    · rw [h2] at hl
      exact absurd (Fin.le_zero_iff.1 hl) h1
    · exact hh _ _ hi⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change (if _ then f.1 _ else f.1 _) = _
    split_ifs with h
    · rw [← h, Fin.snoc_init_self]
    · rw [← (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide) _ h, Fin.snoc_init_self]
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext <;> funext x <;> simp

/-- The six maps with two switches: `0`, `x ∧ y`, `x`, `y`, `x ∨ y`, `1`. -/
def sixMaps : List (Op (Fin 2) 2) :=
  [fun _ => 0, fun x => x 0 ⊓ x 1, fun x => x 0, fun x => x 1, fun x => x 0 ⊔ x 1, fun _ => 1]

theorem six_maps : sixMaps.Nodup ∧ ∀ f : Op (Fin 2) 2, Mono f ↔ f ∈ sixMaps := by decide +kernel

/-- For the six maps `g` the numbers of the possible `h ≥ g`. -/
theorem partners : (sixMaps.map fun g => (sixMaps.filter fun h => ∀ x, g x ≤ h x).length) =
    [6, 5, 3, 3, 2, 1] := by decide +kernel

theorem mono_one : Nat.card {f : Op (Fin 2) 1 // Mono f} = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem mono_two : Nat.card {f : Op (Fin 2) 2 // Mono f} = 6 := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun f => f ∈ sixMaps.toFinset) fun f => by
    rw [List.mem_toFinset, six_maps.2]), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup six_maps.1]
  rfl

theorem mono_three : Nat.card {f : Op (Fin 2) 3 // Mono f} = 20 := by
  classical
  let S : Finset (Op (Fin 2) 2) := sixMaps.toFinset
  let above (g : Op (Fin 2) 2) : Finset (Op (Fin 2) 2) := S.filter fun h => ∀ x, g x ≤ h x
  have e : {q : Op (Fin 2) 2 × Op (Fin 2) 2 // Mono q.1 ∧ Mono q.2 ∧ ∀ x, q.1 x ≤ q.2 x} ≃
      S.sigma above :=
    { toFun := fun q => ⟨⟨q.1.1, q.1.2⟩, by
        have h := q.2
        rw [six_maps.2, six_maps.2] at h
        simpa only [S, above, Finset.mem_sigma, Finset.mem_filter, List.mem_toFinset] using h⟩
      invFun := fun q => ⟨(q.1.1, q.1.2), by
        rw [six_maps.2, six_maps.2]
        simpa only [S, above, Finset.mem_sigma, Finset.mem_filter, List.mem_toFinset] using q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr (split 2), Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_sigma, List.sum_toFinset _ six_maps.1]
  have : (sixMaps.map fun g => (above g).card) = [6, 5, 3, 3, 2, 1] := by
    rw [← partners]
    refine List.map_congr_left fun g _ => ?_
    rw [← List.toFinset_card_of_nodup (six_maps.1.filter _), List.toFinset_filter]
    simp [above, S]
  rw [this]
  rfl

/-! ### The irreducible circuits with three switches -/

theorem circuit_iff' (f : Op (Fin 2) 3) :
    f ∈ Term2 3 ↔ Mono f ∧ f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1 := by
  refine ⟨fun h => lattice_term h, fun ⟨h, h0, h1⟩ => lattice_of_monotone h ?_⟩
  rintro ⟨c, hc⟩
  exact absurd (h0.symm.trans ((hc _).trans ((hc _).symm.trans h1))) (by decide)

/-- The lattice of the circuits with three switches; joins and meets are taken in each point. -/
def Circ : Sublattice (Op (Fin 2) 3) where
  carrier := Term2 3
  supClosed' f hf g hg := by
    refine (circuit_iff' _).2 ?_
    rw [circuit_iff'] at hf hg
    exact ⟨fun u v h => sup_le_sup (hf.1 u v h) (hg.1 u v h), by simp [hf.2.1, hg.2.1],
      by simp [hf.2.2, hg.2.2]⟩
  infClosed' f hf g hg := by
    refine (circuit_iff' _).2 ?_
    rw [circuit_iff'] at hf hg
    exact ⟨fun u v h => inf_le_inf (hf.1 u v h) (hg.1 u v h), by simp [hf.2.1, hg.2.1],
      by simp [hf.2.2, hg.2.2]⟩

theorem circ_iff (f : Op (Fin 2) 3) :
    f ∈ Circ ↔ Mono f ∧ f (fun _ => 0) = 0 ∧ f (fun _ => 1) = 1 := circuit_iff' f

/-- The product of the letters in `S`. -/
def product (S : Finset (Fin 3)) : Op (Fin 2) 3 := fun x => if ∀ i ∈ S, x i = 1 then 1 else 0

theorem product_eq_one {S : Finset (Fin 3)} {x : Fin 3 → Fin 2} :
    product S x = 1 ↔ ∀ i ∈ S, x i = 1 := by
  unfold product
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

theorem fin2_le {a b : Fin 2} : a ≤ b ↔ (a = 1 → b = 1) := by revert a b; decide

theorem product_mem {S : Finset (Fin 3)} (hS : S.Nonempty) : product S ∈ Circ := by
  rw [circ_iff]
  refine ⟨fun u v h => fin2_le.2 fun hu => product_eq_one.2 fun i hi => ?_, ?_, ?_⟩
  · exact fin2_le.1 (h i) (product_eq_one.1 hu i hi)
  · obtain ⟨i, hi⟩ := hS
    exact ite_eq_right fun h => absurd (h i hi) zero_ne_one
  · exact ite_eq_left fun _ _ => rfl

/-- The least circuit is `x ∧ y ∧ z`. -/
instance : OrderBot Circ where
  bot := ⟨product Finset.univ, product_mem Finset.univ_nonempty⟩
  bot_le f := fun x => fin2_le.2 fun h => by
    have : x = fun _ => 1 := funext fun i => product_eq_one.1 h i (Finset.mem_univ i)
    rw [this]
    exact ((circ_iff _).1 f.2).2.2

/-- The place at which exactly the letters in `S` are `1`. -/
def place (S : Finset (Fin 3)) : Fin 3 → Fin 2 := fun i => if i ∈ S then 1 else 0

/-- A circuit is above the product of `S` exactly if it is `1` at the place of `S`. -/
theorem product_le {S : Finset (Fin 3)} {f : Op (Fin 2) 3} (hf : Mono f) :
    product S ≤ f ↔ f (place S) = 1 := by
  constructor
  · exact fun h => fin2_le.1 (h (place S)) (product_eq_one.2 fun i hi => ite_eq_left hi)
  · refine fun h x => fin2_le.2 fun hx => fin2_le.1 (hf _ _ fun i => fin2_le.2 fun hi => ?_) h
    exact product_eq_one.1 hx i (by by_contra hn; simp [place, hn] at hi)

/-- Every circuit is a join of products of letters. -/
theorem join_of_products (f : Circ) :
    ∃ s : Finset {S : Finset (Fin 3) // S.Nonempty},
      s.sup (fun S => (⟨product S.1, product_mem S.2⟩ : Circ)) = f := by
  classical
  obtain ⟨hf, h0, -⟩ := (circ_iff _).1 f.2
  refine ⟨Finset.univ.filter fun S => f.1 (place S.1) = 1, le_antisymm ?_ fun x => ?_⟩
  · exact Finset.sup_le fun S hS => (product_le hf).2 (Finset.mem_filter.1 hS).2
  · refine fin2_le.2 fun hx => ?_
    let S : Finset (Fin 3) := Finset.univ.filter fun i => x i = 1
    have hxS : place S = x := funext fun i => by
      by_cases h : x i = 1
      · simp [place, S, h]
      · simp only [place, S, Finset.mem_filter, Finset.mem_univ, true_and, h, ite_false]
        exact ((show ∀ a : Fin 2, a ≠ 1 → a = 0 by decide) _ h).symm
    have hS : S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [hS] at hxS
      have : x = fun _ => 0 := hxS.symm.trans (funext fun i => by simp [place])
      rw [this, h0] at hx
      exact absurd hx (by decide)
    have le := Finset.le_sup (f := fun S : {S : Finset (Fin 3) // S.Nonempty} =>
      (⟨product S.1, product_mem S.2⟩ : Circ)) (b := ⟨S, hS⟩)
      (s := Finset.univ.filter fun S => f.1 (place S.1) = 1)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (show f.1 (place S) = 1 by rw [hxS]; exact hx)⟩)
    exact fin2_le.1 (le x) (product_eq_one.2 fun i hi => (Finset.mem_filter.1 hi).2)

/-- The six products and letters: `x ∧ y`, `x ∧ z`, `y ∧ z` as `inl 2`, `inl 1`, `inl 0`, where the
number is that of the letter left out, and `x`, `y`, `z` as `inr 0`, `inr 1`, `inr 2`. -/
def six : Fin 3 ⊕ Fin 3 → Op (Fin 2) 3
  | .inl i => fun x => x (i + 1) ⊓ x (i + 2)
  | .inr i => fun x => x i

/-- The letters that occur in one of the six. -/
def letters : Fin 3 ⊕ Fin 3 → Finset (Fin 3)
  | .inl i => {i + 1, i + 2}
  | .inr i => {i}

theorem six_eq (a : Fin 3 ⊕ Fin 3) : six a = product (letters a) := by
  funext x
  revert a x
  decide +kernel

theorem letters_nonempty (a : Fin 3 ⊕ Fin 3) : (letters a).Nonempty := by
  rcases a with i | i <;> simp [letters]

theorem letters_ne_univ : ∀ a : Fin 3 ⊕ Fin 3, letters a ≠ Finset.univ := by decide +kernel

theorem exists_letters : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ Finset.univ → ∃ a, letters a = S := by
  decide +kernel

theorem product_injective {S T : Finset (Fin 3)} (h : product S = product T) : S = T := by
  have key (S T : Finset (Fin 3)) (h : product S = product T) : T ⊆ S := fun i hi => by
    have : product T (place S) = 1 := h ▸ product_eq_one.2 fun i hi => ite_eq_left hi
    by_contra hn
    have := product_eq_one.1 this i hi
    simp [place, hn] at this
  exact Finset.Subset.antisymm (key T S h.symm) (key S T h)

/-- The irreducible circuits with three switches are the six products and letters. -/
theorem irr_circuits (f : Circ) : IrrIn f ↔ ∃ a, f.1 = six a := by
  constructor
  · rintro ⟨h0, h⟩
    have si : SupIrred f := ⟨fun hm => h0 hm.eq_bot,
      fun b c e => (h b c e.symm).imp Eq.symm Eq.symm⟩
    obtain ⟨s, hs⟩ := join_of_products f
    obtain ⟨S, -, hS⟩ := si.finset_sup_eq hs
    obtain ⟨a, ha⟩ := exists_letters S.1 S.2 fun e => h0 (hS.symm.trans (Subtype.ext (by
      change product S.1 = product Finset.univ
      rw [e])))
    exact ⟨a, by rw [six_eq, ha, ← hS]⟩
  · rintro ⟨a, ha⟩
    rw [six_eq] at ha
    refine ⟨fun e => letters_ne_univ a (product_injective ?_), fun g h e => ?_⟩
    · rw [← ha, e]
      rfl
    · -- one of the two is `1` at the place of `a`
      have e' : f.1 = g.1 ⊔ h.1 := congrArg Subtype.val e
      have one : g.1 (place (letters a)) ⊔ h.1 (place (letters a)) = 1 := by
        have := congrFun e' (place (letters a))
        rw [ha] at this
        exact this.symm.trans (product_eq_one.2 fun i hi => ite_eq_left hi)
      have gf : g ≤ f := e ▸ le_sup_left
      have hf : h ≤ f := e ▸ le_sup_right
      rcases (show ∀ a b : Fin 2, a ⊔ b = 1 → a = 1 ∨ b = 1 by decide) _ _ one with h1 | h1
      · refine Or.inl (le_antisymm (show f.1 ≤ g.1 from ?_) gf)
        rw [ha]
        exact (product_le ((circ_iff _).1 g.2).1).2 h1
      · refine Or.inr (le_antisymm (show f.1 ≤ h.1 from ?_) hf)
        rw [ha]
        exact (product_le ((circ_iff _).1 h.2).1).2 h1

/-- The order of the six: each letter is above the two products that contain it, and there are no
other relations between different elements. -/
theorem six_order : ∀ a b : Fin 3 ⊕ Fin 3, (∀ x, six a x ≤ six b x) ↔
    a = b ∨ ∃ i j, a = .inl i ∧ b = .inr j ∧ (j = i + 1 ∨ j = i + 2) := by decide +kernel

/-- The lower sets of the six. -/
def lowerSix : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  Finset.univ.filter fun s => ∀ b ∈ s, ∀ a, (∀ x, six a x ≤ six b x) → a ∈ s

/-- The products in a lower set. -/
def products (s : Finset (Fin 3 ⊕ Fin 3)) : Finset (Fin 3) := Finset.univ.filter fun i => .inl i ∈ s

theorem lower_cases :
    (lowerSix.filter fun s => (products s).card = 3).card = 8 ∧
    (lowerSix.filter fun s => (products s).card = 2).card = 3 * 2 ∧
    (lowerSix.filter fun s => (products s).card = 1).card = 3 ∧
    (lowerSix.filter fun s => (products s).card = 0) = {∅} ∧ lowerSix.card = 8 + 6 + 3 + 1 := by
  have turn : ∀ i : Fin 3, i = i + 1 + 1 ∨ i = i + 1 + 2 := by decide
  have turn' : ∀ i : Fin 3, i = i + 2 + 1 ∨ i = i + 2 + 2 := by decide
  have key : ∀ s : Finset (Fin 3 ⊕ Fin 3), s ∈ lowerSix ↔ ∀ i, .inr i ∈ s →
      .inl (i + 1) ∈ s ∧ .inl (i + 2) ∈ s := by
    intro s
    simp only [lowerSix, Finset.mem_filter, Finset.mem_univ, true_and, six_order]
    constructor
    · exact fun h i hi => ⟨h _ hi _ (Or.inr ⟨_, _, rfl, rfl, turn _⟩),
        h _ hi _ (Or.inr ⟨_, _, rfl, rfl, turn' _⟩)⟩
    · rintro h b hb a (rfl | ⟨i, j, rfl, rfl, hj⟩)
      · exact hb
      · rcases hj with rfl | rfl
        · convert (h _ hb).2 using 2
          exact (show ∀ i : Fin 3, i = i + 1 + 2 by decide) i
        · convert (h _ hb).1 using 2
          exact (show ∀ i : Fin 3, i = i + 2 + 1 by decide) i
  have e : lowerSix = Finset.univ.filter fun s : Finset (Fin 3 ⊕ Fin 3) => ∀ i, .inr i ∈ s →
      .inl (i + 1) ∈ s ∧ .inl (i + 2) ∈ s := by
    ext s
    simp [key]
  rw [e]
  decide +kernel

/-- `alg.points.eg-circuits`. The circuits with `n ≥ 1` switches are the maps that preserve the order
and are not constant. With the constants there are six for `n = 2`, listed here; a map with three
switches is a pair `g ≤ h` of these, and for the six `g` there are `6, 5, 3, 3, 2, 1` choices of `h`,
in sum `20`. So there are `1`, `4` and `18` circuits with one, two and three switches. The least
circuit with three switches is `x ∧ y ∧ z`, every one is a join of products of letters, and the
irreducible ones are the three products of two letters and the three letters. Each letter is above the
two products that contain it. Their lower sets with three, two, one and no products number `8`,
`3 · 2`, `3` and `1`, in sum `18`. -/
theorem circuits :
    (∀ n, 1 ≤ n → ∀ f : Op (Fin 2) n, f ∈ Term2 n ↔
      Mono f ∧ f ≠ (fun _ => 0) ∧ f ≠ fun _ => 1) ∧
    (sixMaps.Nodup ∧ (∀ f : Op (Fin 2) 2, Mono f ↔ f ∈ sixMaps) ∧
      Nonempty ({f : Op (Fin 2) 3 // Mono f} ≃
        {q : Op (Fin 2) 2 × Op (Fin 2) 2 // Mono q.1 ∧ Mono q.2 ∧ ∀ x, q.1 x ≤ q.2 x}) ∧
      (sixMaps.map fun g => (sixMaps.filter fun h => ∀ x, g x ≤ h x).length) = [6, 5, 3, 3, 2, 1] ∧
      Nat.card {f : Op (Fin 2) 3 // Mono f} = 20) ∧
    ((Term2 1).ncard = 1 ∧ (Term2 2).ncard = 4 ∧ (Term2 3).ncard = 18) ∧
    ((∀ x, (⊥ : Circ).1 x = x 0 ⊓ x 1 ⊓ x 2) ∧
      (∀ f : Circ, ∃ s : Finset {S : Finset (Fin 3) // S.Nonempty},
        s.sup (fun S => (⟨product S.1, product_mem S.2⟩ : Circ)) = f) ∧
      (∀ f : Circ, IrrIn f ↔ ∃ a, f.1 = six a) ∧
      ∀ a b : Fin 3 ⊕ Fin 3, six a ≤ six b ↔
        a = b ∨ ∃ i j, a = .inl i ∧ b = .inr j ∧ (j = i + 1 ∨ j = i + 2)) ∧
    ((lowerSix.filter fun s => (products s).card = 3).card = 8 ∧
      (lowerSix.filter fun s => (products s).card = 2).card = 3 * 2 ∧
      (lowerSix.filter fun s => (products s).card = 1).card = 3 ∧
      (lowerSix.filter fun s => (products s).card = 0) = {∅} ∧ lowerSix.card = 8 + 6 + 3 + 1) := by
  have h1 := circuits_card (n := 1) (by decide)
  have h2 := circuits_card (n := 2) (by decide)
  have h3 := circuits_card (n := 3) (by decide)
  rw [mono_one] at h1
  rw [mono_two] at h2
  rw [mono_three] at h3
  exact ⟨fun n hn => circuit_iff hn, ⟨six_maps.1, six_maps.2, ⟨split 2⟩, partners, mono_three⟩,
    ⟨by omega, by omega, by omega⟩, ⟨by change ∀ x, product Finset.univ x = _; decide +kernel,
      join_of_products, irr_circuits, six_order⟩, lower_cases⟩

end Circuits

end Arche.Lessons.Next.N9Points.Counts
