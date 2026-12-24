import Arche.Lessons.PermutationGroups.Primitive
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Transitive groups of rank 3 and their strongly regular graphs. -/

namespace Arche.Lessons.PermutationGroups.RankThree

open MulAction Pointwise Relation Arche.Lessons.PermutationGroups.Defs

variable {G X : Type*} [Group G] [MulAction G X]

/-- The neighbours of `x` in the graph of `O`. -/
def nbr (O : Set (X × X)) (x : X) : Set X := {y | (x, y) ∈ O}

/-- Every point has `k` neighbours, two joined points have `l` common neighbours, and two
different points that are not joined have `m` common neighbours. -/
structure Params (O : Set (X × X)) (k l m : ℕ) : Prop where
  deg : ∀ x, (nbr O x).ncard = k
  joined : ∀ x y, (x, y) ∈ O → (nbr O x ∩ nbr O y).ncard = l
  apart : ∀ x y, x ≠ y → (x, y) ∉ O → (nbr O x ∩ nbr O y).ncard = m

/-- The two nontrivial orbitals of a transitive action of rank 3. -/
structure Two (G : Type*) [Group G] [MulAction G X] (O O' : Set (X × X)) : Prop where
  orb : IsOrbital G O
  orb' : IsOrbital G O'
  nt : O ≠ trivialOrbital X
  nt' : O' ≠ trivialOrbital X
  ne : O ≠ O'

variable {O O' : Set (X × X)}

lemma Two.swap (h : Two G O O') : Two G O' O := ⟨h.orb', h.orb, h.nt', h.nt, h.ne.symm⟩

/-- There are no other nontrivial orbitals. -/
lemma Two.only [Finite X] [IsPretransitive G X] (h : Two G O O') (hr : rank G X = 3)
    {P : Set (X × X)} (hP : IsOrbital G P) (hnt : P ≠ trivialOrbital X) : P = O ∨ P = O' := by
  obtain ⟨⟨x, _⟩, _⟩ := h.orb.nonempty
  have : Nonempty X := ⟨x⟩
  have sub : ({trivialOrbital X, O, O'} : Set (Set (X × X))) ⊆ {O | IsOrbital G O} := by
    rintro _ (rfl | rfl | rfl)
    · exact isOrbital_trivial
    · exact h.orb
    · exact h.orb'
  have card : ({trivialOrbital X, O, O'} : Set (Set (X × X))).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨_, _, _, h.nt.symm, h.nt'.symm, h.ne, rfl⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [card, ← hr, rank_eq_ncard])
    (Set.toFinite _)
  have hm : P ∈ ({trivialOrbital X, O, O'} : Set (Set (X × X))) := by rw [eq]; exact hP
  exact hm.resolve_left hnt

/-- Two different points are joined in exactly one of the two graphs. -/
lemma Two.mem_iff [Finite X] [IsPretransitive G X] (h : Two G O O') (hr : rank G X = 3)
    {x y : X} (hxy : x ≠ y) : (x, y) ∈ O' ↔ (x, y) ∉ O := by
  constructor
  · exact fun h1 h2 => h.ne (h.orb.eq_of_mem h.orb' h2 h1)
  · intro hn
    have hm := mem_orbit_self (M := G) (x, y)
    rcases h.only hr (isOrbital_orbit (G := G) (x, y))
      (fun e => hxy (e ▸ hm : (x, y) ∈ trivialOrbital X)) with e | e
    · exact absurd (e ▸ hm) hn
    · exact e ▸ hm

/-- Step 1. If one of the two orbitals is fixed by `O ↦ O*`, so is the other. -/
lemma Two.selfPaired [Finite X] [IsPretransitive G X] (h : Two G O O') (hr : rank G X = 3)
    (hs : SelfPaired O) : SelfPaired O' := by
  have hnt : paired O' ≠ trivialOrbital X := by
    obtain ⟨⟨x, y⟩, hxy⟩ := h.orb'.nonempty
    intro e
    have : (y, x) ∈ trivialOrbital X := e ▸ (show (y, x) ∈ paired O' from hxy)
    exact h.orb'.ne h.nt' hxy (Eq.symm this)
  rcases h.only hr h.orb'.paired hnt with e | e
  · exact absurd ((Eq.symm hs).trans (congrArg paired e.symm)) h.ne
  · exact e

/-- Step 1. A self-paired nontrivial orbital exists exactly if the order is even. -/
lemma Two.even_iff [Finite X] [IsPretransitive G X] [FaithfulSMul G X] (h : Two G O O')
    (hr : rank G X = 3) : (SelfPaired O ∧ SelfPaired O') ↔ Even (Nat.card G) := by
  have : Finite G := Finite.of_injective _ (toPerm_injective (α := G) (β := X))
  constructor
  · rintro ⟨hs, -⟩
    obtain ⟨x, y, hxy, g, h1, h2⟩ := (selfPaired_iff h.orb).1 hs
    have even : Even (orderOf g) := by
      by_contra ho
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 ho
      have sq : ∀ j : ℕ, (g ^ 2) ^ j • x = x := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, mul_smul, pow_two, mul_smul, h1, h2, ← pow_two, ih]
      have : g ^ orderOf g • x = y := by
        rw [hj, add_comm, pow_add, pow_one, mul_smul, pow_mul, sq, h1]
      rw [pow_orderOf_eq_one, one_smul] at this
      exact h.orb.ne h.nt hxy this
    exact even.trans_dvd (orderOf_dvd_natCard g)
  · intro he
    -- Cauchy's theorem gives an element `t` of order `2`, which exchanges `x` and `t x`
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 he.two_dvd
    have t2 : t * t = 1 := by rw [← pow_two, ← ht, pow_orderOf_eq_one]
    have t1 : t ≠ 1 := fun e => by rw [e, orderOf_one] at ht; omega
    obtain ⟨x, hx⟩ : ∃ x : X, t • x ≠ x := by
      by_contra hn
      push Not at hn
      exact t1 (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => by rw [hn, one_smul])
    have hm := mem_orbit_self (M := G) (x, t • x)
    have hs : SelfPaired (orbit G (x, t • x)) :=
      (selfPaired_iff (isOrbital_orbit _)).2 ⟨x, t • x, hm, t, rfl, by
        rw [← mul_smul, t2, one_smul]⟩
    rcases h.only hr (isOrbital_orbit (G := G) (x, t • x))
      (fun e => hx (e ▸ hm : (x, t • x) ∈ trivialOrbital X).symm) with e | e
    · rw [e] at hs; exact ⟨hs, h.selfPaired hr hs⟩
    · rw [e] at hs; exact ⟨h.swap.selfPaired hr hs, hs⟩

/-- The neighbours of `g x` are the images of the neighbours of `x`. -/
lemma nbr_smul (hO : IsOrbital G O) (g : G) (x : X) : nbr O (g • x) = g • nbr O x := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change (g • x, y) ∈ O ↔ (x, g⁻¹ • y) ∈ O
  rw [← hO.smul_mem_iff g (x := x), smul_inv_smul]

/-- Step 2. The number of common neighbours is constant on every orbital. -/
lemma common_const (hO : IsOrbital G O) {P : Set (X × X)} (hP : IsOrbital G P) {x y x' y' : X}
    (h : (x, y) ∈ P) (h' : (x', y') ∈ P) :
    (nbr O x ∩ nbr O y).ncard = (nbr O x' ∩ nbr O y').ncard := by
  obtain ⟨g, rfl, rfl⟩ := hP.exists_smul h h'
  rw [nbr_smul hO, nbr_smul hO, ← Set.smul_set_inter, Set.ncard_smul_set]

/-- Step 2. The parameters exist, and `0 < k < v - 1`. -/
lemma Two.params [Finite X] [IsPretransitive G X] (h : Two G O O') (hr : rank G X = 3) :
    ∃ k l m, 0 < k ∧ k < Nat.card X - 1 ∧ Params O k l m := by
  obtain ⟨⟨a, b⟩, hab⟩ := h.orb.nonempty
  obtain ⟨⟨c, d⟩, hcd⟩ := h.orb'.nonempty
  have hcd' : c ≠ d := h.orb'.ne h.nt' hcd
  have deg : ∀ x, (nbr O x).ncard = (nbr O a).ncard := by
    intro x
    obtain ⟨g, rfl⟩ := exists_smul_eq G a x
    rw [nbr_smul h.orb, Set.ncard_smul_set]
  refine ⟨(nbr O a).ncard, (nbr O a ∩ nbr O b).ncard, (nbr O c ∩ nbr O d).ncard, ?_, ?_,
    deg, fun x y hxy => common_const h.orb h.orb hxy hab, fun x y hne hxy =>
      common_const h.orb h.orb' ((h.mem_iff hr hne).2 hxy) hcd⟩
  · exact (Set.ncard_pos (Set.toFinite _)).2 ⟨b, hab⟩
  · -- the neighbours of `c` are different from `c` and `d`
    rw [← deg c]
    have sub : nbr O c ⊆ ({c, d} : Set X)ᶜ := by
      rintro y hy (rfl | rfl)
      · exact h.orb.ne h.nt hy rfl
      · exact (h.mem_iff hr hcd').1 hcd hy
    have h1 := Set.ncard_le_ncard sub (Set.toFinite _)
    have h2 := Set.ncard_add_ncard_compl ({c, d} : Set X)
    rw [Set.ncard_pair hcd'] at h2
    omega

/-- Step 3. If `m = 0`, being equal or joined is an equivalence relation. -/
lemma equiv_zero [Finite X] {k l : ℕ} (hs : SelfPaired O) (hp : Params O k l 0) :
    Equivalence fun x y : X => x = y ∨ (x, y) ∈ O where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (hs.symm h)
  trans := by
    rintro x y z (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · by_contra hn
      push Not at hn
      have := (Set.ncard_eq_zero (Set.toFinite _)).1 (hp.apart x z hn.1 hn.2)
      have hy : y ∈ nbr O x ∩ nbr O z := ⟨h1, hs.symm h2⟩
      rw [this] at hy
      exact hy

/-- Step 3. If `m = k`, being equal or not joined means having the same neighbours. -/
lemma same_nbr [Finite X] {k l : ℕ} (irr : ∀ x : X, (x, x) ∉ O)
    (hp : Params O k l k) (x y : X) : (x = y ∨ (x, y) ∉ O) ↔ nbr O x = nbr O y := by
  constructor
  · rintro (rfl | hn)
    · rfl
    by_cases hxy : x = y
    · rw [hxy]
    have hc := hp.apart x y hxy hn
    have e1 := Set.eq_of_subset_of_ncard_le (s := nbr O x ∩ nbr O y) Set.inter_subset_left
      (by rw [hc, hp.deg]) (Set.toFinite _)
    have e2 := Set.eq_of_subset_of_ncard_le (s := nbr O x ∩ nbr O y) Set.inter_subset_right
      (by rw [hc, hp.deg]) (Set.toFinite _)
    exact e1.symm.trans e2
  · intro e
    refine Or.inr fun hxy => irr y ?_
    -- `y` is a neighbour of `x` and not of itself
    have : y ∈ nbr O x := hxy
    rwa [e] at this

lemma equiv_top [Finite X] {k l : ℕ} (irr : ∀ x : X, (x, x) ∉ O)
    (hp : Params O k l k) : Equivalence fun x y : X => x = y ∨ (x, y) ∉ O where
  refl _ := Or.inl rfl
  symm := fun {x y} h => by rw [same_nbr irr hp] at h ⊢; exact h.symm
  trans := fun {x y z} h1 h2 => by rw [same_nbr irr hp] at h1 h2 ⊢; exact h1.trans h2

/-- Two points in different components are not equal, not joined, and have no common neighbour. -/
lemma far (hs : SelfPaired O) {x y : X} (hxy : ¬ EqvGen (Arrow O) x y) :
    x ≠ y ∧ (x, y) ∉ O ∧ ∀ z, (x, z) ∈ O → (y, z) ∉ O := by
  refine ⟨?_, fun h => hxy (EqvGen.rel _ _ h), fun z h1 h2 => hxy ?_⟩
  · rintro rfl; exact hxy (EqvGen.refl _)
  · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ h1) (EqvGen.rel _ _ (hs.symm h2))

/-- Step 4. -/
lemma Two.primitive_iff [Finite X] [IsPretransitive G X] (h : Two G O O') (hr : rank G X = 3)
    (hs : SelfPaired O) {k l m : ℕ} (hp : Params O k l m) :
    IsPreprimitive G X ↔ 0 < m ∧ m < k := by
  have irr : ∀ x : X, (x, x) ∉ O := fun x hx => h.orb.ne h.nt hx rfl
  obtain ⟨⟨a, b⟩, hab⟩ := h.orb.nonempty
  obtain ⟨⟨c, d⟩, hcd⟩ := h.orb'.nonempty
  have hab' : a ≠ b := h.orb.ne h.nt hab
  have hcd' : c ≠ d := h.orb'.ne h.nt' hcd
  have hcdO : (c, d) ∉ O := (h.mem_iff hr hcd').1 hcd
  have : Nontrivial X := ⟨a, b, hab'⟩
  have hmk : m ≤ k := by
    rw [← hp.apart c d hcd' hcdO, ← hp.deg c]
    exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  constructor
  · intro _
    constructor
    · by_contra h0
      obtain rfl : m = 0 := by omega
      let r : Setoid X := ⟨_, equiv_zero hs hp⟩
      have inv : ∀ (g : G) x y, r x y → r (g • x) (g • y) := by
        rintro g x y (e | e)
        · exact Or.inl (by rw [e])
        · exact Or.inr (h.orb.smul_mem g e)
      exact (rel_all (G := G) r inv hab' (Or.inr hab) c d).elim hcd' hcdO
    · by_contra h0
      obtain rfl : m = k := by omega
      let r : Setoid X := ⟨_, equiv_top irr hp⟩
      have inv : ∀ (g : G) x y, r x y → r (g • x) (g • y) := by
        rintro g x y (e | e)
        · exact Or.inl (by rw [e])
        · exact Or.inr (by rwa [h.orb.smul_mem_iff])
      exact (rel_all (G := G) r inv hcd' (Or.inr hcdO) a b).elim hab' (fun e => e hab)
  · rintro ⟨h0, hk⟩
    by_contra hn
    rw [(Primitive.primitive (G := G) (X := X)).1] at hn
    push Not at hn
    obtain ⟨P, hP, hPnt, hPc⟩ := hn
    simp only [Connected, not_forall] at hPc
    obtain ⟨x, y, hxy⟩ := hPc
    rcases h.only hr hP hPnt with rfl | rfl
    · -- the graph of `O` is not connected, so `m = 0`
      obtain ⟨h1, h2, h3⟩ := far hs hxy
      have := hp.apart x y h1 h2
      rw [Set.eq_empty_of_forall_notMem fun z (hz : z ∈ nbr P x ∩ nbr P y) => h3 z hz.1 hz.2,
        Set.ncard_empty] at this
      omega
    · -- the graph of `O'` is not connected, so `m = k`
      have hs' := h.selfPaired hr hs
      obtain ⟨h1, h2, h3⟩ := far hs' hxy
      have hxyO : (x, y) ∈ O := by
        by_contra hc; exact h2 ((h.mem_iff hr h1).2 hc)
      have none : ∀ u v, (u, v) ∈ O → ∀ z, (u, z) ∈ P → (v, z) ∉ P := by
        intro u v huv z h4 h5
        obtain ⟨g, rfl, rfl⟩ := h.orb.exists_smul huv hxyO
        exact h3 (g • z) (hP.smul_mem g h4) (hP.smul_mem g h5)
      have sub : nbr O c ⊆ nbr O c ∩ nbr O d := by
        intro w hw
        refine ⟨hw, ?_⟩
        by_contra hdw
        have hwd : d ≠ w := by rintro rfl; exact hcdO hw
        exact none c w hw d hcd (hs'.symm ((h.mem_iff hr hwd).2 hdw))
      have := Set.ncard_le_ncard sub (Set.toFinite _)
      rw [hp.apart c d hcd' hcdO, hp.deg] at this
      omega

/-- grp.permutation-groups.rank-three.proof. Let `G` act faithfully and transitively with rank 3
on a finite set `X` (for example, let `G` be a group of permutations of `X`), and let `O` and
`O'` be the two nontrivial orbitals.
(a) If `O` is self-paired, so is `O'`, and both are self-paired exactly if `|G|` is even.
Let `O` be self-paired. (b) The parameters `k`, `l`, `m` of the graph of `O` exist, and
`0 < k < v - 1`. (c) If `m = 0`, being equal or joined is an equivalence relation, and if
`m = k`, being equal or not joined is one. (d) The action is primitive exactly if
`0 < m < k`. -/
theorem rank_three [Finite X] [IsPretransitive G X] [FaithfulSMul G X] (hr : rank G X = 3)
    (O O' : Set (X × X)) (hO : IsOrbital G O) (hO' : IsOrbital G O')
    (hnt : O ≠ trivialOrbital X) (hnt' : O' ≠ trivialOrbital X) (hne : O ≠ O') :
    ((SelfPaired O → SelfPaired O') ∧ ((SelfPaired O ∧ SelfPaired O') ↔ Even (Nat.card G))) ∧
    (SelfPaired O →
      (∃ k l m, 0 < k ∧ k < Nat.card X - 1 ∧ Params O k l m) ∧
      ∀ k l m, Params O k l m →
        (m = 0 → Equivalence fun x y : X => x = y ∨ (x, y) ∈ O) ∧
        (m = k → Equivalence fun x y : X => x = y ∨ (x, y) ∉ O) ∧
        (IsPreprimitive G X ↔ 0 < m ∧ m < k)) := by
  have h : Two G O O' := ⟨hO, hO', hnt, hnt', hne⟩
  refine ⟨⟨h.selfPaired hr, h.even_iff hr⟩, fun hs => ⟨h.params hr, fun k l m hp =>
    ⟨?_, ?_, h.primitive_iff hr hs hp⟩⟩⟩
  · rintro rfl; exact equiv_zero hs hp
  · rintro rfl; exact equiv_top (fun x hx => hO.ne hnt hx rfl) hp

end Arche.Lessons.PermutationGroups.RankThree
