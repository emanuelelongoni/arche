import Arche.Lessons.Products.InfiniteCyclicCancellation
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for the fixed drills of `dev.grp.products.cancellation.count-the-maps`. `S₃` is
`Equiv.Perm (Fin 3)` and the group of the symmetries of a square is `DihedralGroup 4`. The residues
modulo `n` under addition are `ZMod n`, and `Multiplicative (ZMod n)` where the group is written with
a product. The group `G_k` is `InfiniteCyclicCancellation.G k`, where `k` is an invertible residue
modulo `11`. -/

namespace Arche.Drills.Items.CountTheMaps

open Arche.Lessons.Products.InfiniteCyclicCancellation

/-! ### Read the factor off the product -/

/-- The number of solutions of `x ^ n = 1` in a group. -/
noncomputable def solutions (G : Type*) [Group G] (n : ℕ) : ℕ := Nat.card {x : G // x ^ n = 1}

/-- The solutions in a product are the pairs of solutions. -/
theorem solutions_prod (G H : Type*) [Group G] [Group H] (n : ℕ) :
    solutions (G × H) n = solutions G n * solutions H n := by
  rw [solutions, solutions, solutions, ← Nat.card_prod]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun x => Prod.ext_iff).trans
    (Equiv.subtypeProdEquivProd (p := fun x : G => x ^ n = 1) (q := fun y : H => y ^ n = 1)))

/-- For a prime `p` the solutions of `x ^ p = 1` are `1` and the elements of order `p`. -/
theorem order_prime (G : Type*) [Group G] (p : ℕ) (hp : p.Prime) :
    Nat.card {x : G // orderOf x = p} = solutions G p - 1 := by
  have h : {x : G | orderOf x = p} = {x : G | x ^ p = 1} \ {1} := by
    ext x
    have := Fact.mk hp
    exact orderOf_eq_prime_iff
  change {x : G | orderOf x = p}.ncard = {x : G | x ^ p = 1}.ncard - 1
  rw [h, Set.ncard_sdiff_singleton_of_mem (by simp)]

/-- Drill `divide-the-counts`. Let `A` be any group such that `x ^ 2 = e` has `16` and `x ^ 3 = e` has
`27` solutions in `A × S₃`. Then the numbers in `A` are `4` and `9`, and there are `3` elements of order
`2` and `8` of order `3`. In `S₃` the numbers of solutions are `4` and `3`. In all groups a pair is a
solution exactly when both entries are. For `A = C₆ × C₆` the product has `16` and `27` solutions. -/
theorem divide_the_counts :
    (∀ (A : Type*) [Group A], solutions (A × Equiv.Perm (Fin 3)) 2 = 16 →
      solutions (A × Equiv.Perm (Fin 3)) 3 = 27 →
      solutions A 2 = 4 ∧ Nat.card {x : A // orderOf x = 2} = 3 ∧
      solutions A 3 = 9 ∧ Nat.card {x : A // orderOf x = 3} = 8) ∧
    (solutions (Equiv.Perm (Fin 3)) 2 = 4 ∧ solutions (Equiv.Perm (Fin 3)) 3 = 3) ∧
    (∀ (G H : Type*) [Group G] [Group H] (n : ℕ) (g : G) (h : H),
      (g, h) ^ n = 1 ↔ g ^ n = 1 ∧ h ^ n = 1) ∧
    (solutions ((Multiplicative (ZMod 6) × Multiplicative (ZMod 6)) × Equiv.Perm (Fin 3)) 2 = 16 ∧
      solutions ((Multiplicative (ZMod 6) × Multiplicative (ZMod 6)) × Equiv.Perm (Fin 3)) 3 = 27) := by
  have s2 : solutions (Equiv.Perm (Fin 3)) 2 = 4 := by
    rw [solutions, Nat.card_eq_fintype_card]; decide
  have s3 : solutions (Equiv.Perm (Fin 3)) 3 = 3 := by
    rw [solutions, Nat.card_eq_fintype_card]; decide
  have c2 : solutions (Multiplicative (ZMod 6)) 2 = 2 := by
    rw [solutions, Nat.card_eq_fintype_card]; decide
  have c3 : solutions (Multiplicative (ZMod 6)) 3 = 3 := by
    rw [solutions, Nat.card_eq_fintype_card]; decide
  refine ⟨fun A _ h2 h3 => ?_, ⟨s2, s3⟩, fun G H _ _ n g h => Prod.ext_iff, ?_, ?_⟩
  · rw [solutions_prod, s2] at h2
    rw [solutions_prod, s3] at h3
    rw [order_prime A 2 Nat.prime_two, order_prime A 3 Nat.prime_three]
    omega
  · rw [solutions_prod, solutions_prod, s2, c2]
  · rw [solutions_prod, solutions_prod, s3, c3]

/-! ### From all maps to the injective ones -/

/-- The group with four elements in which every square is `0`, written with a product. -/
abbrev V := Multiplicative (ZMod 2 × ZMod 2)

/-- An element `a` of `V`. -/
def va : V := .ofAdd (1, 0)
/-- An element `b` of `V`, so that `V` consists of `e`, `a`, `b` and `ab`. -/
def vb : V := .ofAdd (0, 1)

/-- The images of `a` and `b` under a homomorphism from `V`: two elements that commute, with trivial
squares. -/
abbrev Pairs (T : Type*) [Group T] := {p : T × T // p.1 ^ 2 = 1 ∧ p.2 ^ 2 = 1 ∧ p.1 * p.2 = p.2 * p.1}

/-- The value at a given element of the homomorphism that belongs to a pair. -/
def value {T : Type*} [Group T] (p : T × T) (x : V) : T :=
  p.1 ^ x.toAdd.1.val * p.2 ^ x.toAdd.2.val

/-- Homomorphisms from `V` are the same as such pairs. -/
def homs (T : Type*) [Group T] : (V →* T) ≃ Pairs T where
  toFun f := ⟨(f va, f vb), by rw [← map_pow, show va ^ 2 = 1 from rfl, map_one],
    by rw [← map_pow, show vb ^ 2 = 1 from rfl, map_one], by rw [← map_mul, ← map_mul, mul_comm]⟩
  invFun p :=
    { toFun := value p.1
      map_one' := by simp [value]
      map_mul' := fun x y => by
        obtain ⟨⟨a, b⟩, h1, h2, h3⟩ := p
        have ha : ∀ i j : ZMod 2, a ^ (i + j).val = a ^ i.val * a ^ j.val := fun i j => by
          rw [ZMod.val_add, ← pow_eq_pow_mod _ h1, pow_add]
        have hb : ∀ i j : ZMod 2, b ^ (i + j).val = b ^ i.val * b ^ j.val := fun i j => by
          rw [ZMod.val_add, ← pow_eq_pow_mod _ h2, pow_add]
        have hc : Commute a b := h3
        change a ^ (x.toAdd.1 + y.toAdd.1).val * b ^ (x.toAdd.2 + y.toAdd.2).val = _
        rw [ha, hb]
        exact (hc.pow_pow _ _).mul_mul_mul_comm _ _ }
  left_inv f := by
    ext x
    change f va ^ _ * f vb ^ _ = f x
    rw [← map_pow, ← map_pow, ← map_mul]
    have h : ∀ x : V, va ^ x.toAdd.1.val * vb ^ x.toAdd.2.val = x := by decide
    exact congrArg f (h x)
  right_inv p := Subtype.ext (Prod.ext (by change value p.1 va = _; simp [value, va, ZMod.val_one])
    (by change value p.1 vb = _; simp [value, vb, ZMod.val_one]))

/-- A homomorphism takes the values that belong to its pair. -/
theorem value_homs {T : Type*} [Group T] (f : V →* T) (x : V) : f x = value (homs T f).1 x :=
  (DFunLike.congr_fun ((homs T).symm_apply_apply f) x).symm

/-- A count of homomorphisms by a property of their values is a count of pairs. -/
theorem count_homs {T : Type*} [Group T] (P : (V → T) → Prop) :
    Nat.card {f : V →* T // P f} = Nat.card {p : Pairs T // P (value p.1)} :=
  Nat.card_congr ((homs T).subtypeEquiv fun f => by rw [show (f : V → T) = _ from funext (value_homs f)])

/-- The size of a kernel as a finite count. -/
theorem card_ker {T : Type*} [Group T] [DecidableEq T] (f : V →* T) :
    Nat.card f.ker = (Finset.univ.filter fun x : V => f x = 1).card := by
  change Nat.card {x : V // f x = 1} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The counts for the model `V`. -/
theorem model_counts :
    Nat.card (V →* DihedralGroup 4) = 28 ∧
    Nat.card {f : V →* DihedralGroup 4 // Nat.card f.ker = 4} = 1 ∧
    Nat.card {f : V →* DihedralGroup 4 // Nat.card f.ker = 2} = 15 ∧
    Nat.card {f : V →* DihedralGroup 4 // Nat.card f.ker = 1} = 12 ∧
    ∀ v : V, v ≠ 1 → Nat.card {f : V →* DihedralGroup 4 // ∀ x, f x = 1 ↔ x = 1 ∨ x = v} = 5 := by
  have key : ∀ n, Nat.card {f : V →* DihedralGroup 4 // Nat.card f.ker = n} =
      Fintype.card {p : Pairs (DihedralGroup 4) //
        (Finset.univ.filter fun x : V => value p.1 x = 1).card = n} := fun n => by
    simp only [card_ker]
    rw [count_homs fun g => (Finset.univ.filter fun x : V => g x = 1).card = n,
      Nat.card_eq_fintype_card]
  refine ⟨?_, ?_, ?_, ?_, fun v hv => ?_⟩
  · rw [Nat.card_congr (homs _), Nat.card_eq_fintype_card]; decide +kernel
  · rw [key]; decide +kernel
  · rw [key]; decide +kernel
  · rw [key]; decide +kernel
  · rw [count_homs fun g => ∀ x, g x = 1 ↔ x = 1 ∨ x = v, Nat.card_eq_fintype_card]
    revert v; decide +kernel

/-- Drill `sort-by-the-kernel`. Let `V` be any group with four elements in which every square is `e`.
There are `28` homomorphisms from `V` to the group of the square. The kernel has four elements for
exactly `1` of them, two for `15` and one for `12`. The subgroups of `V` with two elements are the three
`{e, v}` with `v ≠ e`, and each is the kernel of exactly `5` homomorphisms. The group of the square has
eight elements, and five of them have order two. Only the trivial homomorphism has all of `V` as its
kernel. -/
theorem sort_by_the_kernel (V : Type*) [Group V] (h4 : Nat.card V = 4) (h2 : ∀ x : V, x ^ 2 = 1) :
    Nat.card (V →* DihedralGroup 4) = 28 ∧
    (Nat.card {f : V →* DihedralGroup 4 // Nat.card f.ker = 4} = 1 ∧
      Nat.card {f : V →* DihedralGroup 4 // Nat.card f.ker = 2} = 15 ∧
      Nat.card {f : V →* DihedralGroup 4 // Nat.card f.ker = 1} = 12) ∧
    (∀ f : V →* DihedralGroup 4, Nat.card f.ker = 4 ↔ f = 1) ∧
    (∀ f : V →* DihedralGroup 4, Nat.card f.ker = 1 ↔ Function.Injective f) ∧
    Nat.card {K : Subgroup V // Nat.card K = 2} = 3 ∧
    (∀ K : Subgroup V, Nat.card K = 2 → Nat.card {f : V →* DihedralGroup 4 // f.ker = K} = 5) ∧
    Nat.card (DihedralGroup 4) = 8 ∧ Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 := by
  have fin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have nt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have : IsKleinFour V := ⟨h4, (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg =>
    orderOf_eq_prime (h2 g) hg⟩
  have : IsKleinFour CountTheMaps.V := ⟨by rw [Nat.card_eq_fintype_card]; decide,
    (Monoid.exponent_eq_prime_iff Nat.prime_two).2 fun g hg =>
      orderOf_eq_prime (by revert g; decide) hg⟩
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := CountTheMaps.V) (G₂ := V)
  obtain ⟨m0, m4, m2, m1, m5⟩ := model_counts
  let E : (V →* DihedralGroup 4) ≃ (CountTheMaps.V →* DihedralGroup 4) :=
    { toFun := fun f => f.comp e.toMonoidHom
      invFun := fun f => f.comp e.symm.toMonoidHom
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  have ker : ∀ f : V →* DihedralGroup 4, Nat.card f.ker = Nat.card (E f).ker := fun f =>
    (Nat.card_congr (e.toEquiv.subtypeEquiv fun x => Iff.rfl)).symm
  have tr : ∀ n, Nat.card {f : V →* DihedralGroup 4 // Nat.card f.ker = n} =
      Nat.card {f : CountTheMaps.V →* DihedralGroup 4 // Nat.card f.ker = n} := fun n =>
    Nat.card_congr (E.subtypeEquiv fun f => by rw [ker])
  -- A subgroup with two elements consists of `1` and one other element.
  have two : ∀ K : Subgroup V, Nat.card K = 2 → ∃ v, v ≠ 1 ∧ ∀ x, x ∈ K ↔ x = 1 ∨ x = v := by
    intro K hK
    obtain ⟨x, y, hxy, h⟩ := Set.ncard_eq_two.1 (show (K : Set V).ncard = 2 from hK)
    have h1 : (1 : V) ∈ (K : Set V) := K.one_mem
    have mem : ∀ z, z ∈ K ↔ z = x ∨ z = y := fun z => by
      rw [← SetLike.mem_coe, h]; rfl
    rw [h] at h1
    rcases h1 with h1 | h1
    · exact ⟨y, by rw [h1]; exact hxy.symm, by rw [h1]; exact mem⟩
    · exact ⟨x, by rw [h1]; exact hxy, fun z => by rw [h1, mem, or_comm]⟩
  have sub : Nat.card {K : Subgroup V // Nat.card K = 2} = 3 := by
    let F : {v : V // v ≠ 1} → {K : Subgroup V // Nat.card K = 2} := fun v =>
      ⟨Subgroup.zpowers v.1, by rw [Nat.card_zpowers, orderOf_eq_prime (h2 v.1) v.2]⟩
    have bij : Function.Bijective F := by
      constructor
      · intro v w h
        have hK := (F w).2
        obtain ⟨u, -, hu⟩ := two _ hK
        have h1 : v.1 ∈ (F w).1 := by rw [← h]; exact Subgroup.mem_zpowers v.1
        have h2 : w.1 ∈ (F w).1 := Subgroup.mem_zpowers w.1
        exact Subtype.ext ((((hu _).1 h1).resolve_left v.2).trans
          (((hu _).1 h2).resolve_left w.2).symm)
      · rintro ⟨K, hK⟩
        obtain ⟨v, hv, h⟩ := two K hK
        refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
        exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 ((h v).2 (Or.inr rfl)))
          (by rw [hK, Nat.card_zpowers, orderOf_eq_prime (h2 v) hv])
    rw [← Nat.card_congr (Equiv.ofBijective F bij)]
    change ({1}ᶜ : Set V).ncard = 3
    rw [Set.ncard_compl, h4, Set.ncard_singleton]
  refine ⟨(Nat.card_congr E).trans m0, ⟨(tr 4).trans m4, (tr 2).trans m2, (tr 1).trans m1⟩,
    fun f => ⟨fun h => ?_, ?_⟩, fun f => ?_, sub, fun K hK => ?_, DihedralGroup.nat_card, ?_⟩
  · have : f.ker = ⊤ := Subgroup.eq_top_of_card_eq _ (h.trans h4.symm)
    exact MonoidHom.ker_eq_top_iff.1 this
  · rintro rfl
    rw [MonoidHom.ker_one, Subgroup.card_top, h4]
  · rw [Subgroup.card_eq_one, MonoidHom.ker_eq_bot_iff]
  · obtain ⟨v, hv, h⟩ := two K hK
    rw [← m5 (e.symm v) (by simpa using hv)]
    refine Nat.card_congr (E.subtypeEquiv fun f => ?_)
    rw [Subgroup.ext_iff]
    refine e.toEquiv.symm.forall_congr fun x => ?_
    change (f x = 1 ↔ x ∈ K) ↔ (f (e (e.symm x)) = 1 ↔ e.symm x = 1 ∨ e.symm x = e.symm v)
    rw [h, e.apply_symm_apply, e.symm.injective.eq_iff, e.symm.map_eq_one_iff]
  · rw [order_prime _ 2 Nat.prime_two, solutions, Nat.card_eq_fintype_card]
    decide +kernel

/-- A group with one element has an injective homomorphism into every group, and every group has a
surjective one onto it. -/
theorem one_element (G H : Type*) [Group G] [Group H] (h : Nat.card G = 1) :
    (∃ f : G →* H, Function.Injective f) ∧ ∃ g : H →* G, Function.Surjective g := by
  have := (Nat.card_eq_one_iff_unique.1 h).1
  exact ⟨⟨1, fun _ _ _ => Subsingleton.elim _ _⟩, ⟨1, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩⟩

/-- Drill `maps-in-both-directions`. For all finite groups `G` and `H` the first, the second and the
fourth line give an isomorphism: the injective homomorphisms are bijective, and so are the surjective
ones. The third line does not: the group with one element has an injective homomorphism into every
group, every group has a surjective one onto it, and there are groups that are not isomorphic to it. An
injective homomorphism from `G` to `H` gives `|G| ≤ |H|`, a surjective one `|G| ≥ |H|`. -/
theorem maps_in_both_directions :
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
      ((∃ f : G →* H, Function.Injective f) → (∃ g : H →* G, Function.Injective g) →
        Nonempty (G ≃* H) ∧ ∀ f : G →* H, Function.Injective f → Function.Bijective f) ∧
      ((∃ f : G →* H, Function.Surjective f) → (∃ g : H →* G, Function.Surjective g) →
        Nonempty (G ≃* H) ∧ ∀ f : G →* H, Function.Surjective f → Function.Bijective f) ∧
      ((∃ f : G →* H, Function.Injective f) → (∃ g : G →* H, Function.Surjective g) →
        Nonempty (G ≃* H)) ∧
      ((∃ f : G →* H, Function.Injective f) → Nat.card G ≤ Nat.card H) ∧
      ((∃ f : G →* H, Function.Surjective f) → Nat.card H ≤ Nat.card G)) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      (∃ f : G →* H, Function.Injective f) → (∃ g : H →* G, Function.Surjective g) →
        Nonempty (G ≃* H)) ∧
    (∀ (G H : Type*) [Group G] [Group H], Nat.card G = 1 →
      (∃ f : G →* H, Function.Injective f) ∧ ∃ g : H →* G, Function.Surjective g) := by
  refine ⟨fun G H _ _ _ _ => ?_, fun h => ?_, fun G H _ _ h => one_element G H h⟩
  · have inj : ∀ f : G →* H, Nat.card G = Nat.card H → Function.Injective f →
        Function.Bijective f := fun f h i => (Nat.bijective_iff_injective_and_card f).2 ⟨i, h⟩
    have sur : ∀ f : G →* H, Nat.card G = Nat.card H → Function.Surjective f →
        Function.Bijective f := fun f h i => (Nat.bijective_iff_surjective_and_card f).2 ⟨i, h⟩
    refine ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ => ?_, fun ⟨f, hf⟩ ⟨g, hg⟩ => ?_, fun ⟨f, hf⟩ ⟨g, hg⟩ => ?_,
      fun ⟨f, hf⟩ => Nat.card_le_card_of_injective f hf,
      fun ⟨f, hf⟩ => Nat.card_le_card_of_surjective f hf⟩
    · have h := (Nat.card_le_card_of_injective f hf).antisymm (Nat.card_le_card_of_injective g hg)
      exact ⟨⟨MulEquiv.ofBijective f (inj f h hf)⟩, fun f => inj f h⟩
    · have h := (Nat.card_le_card_of_surjective g hg).antisymm
        (Nat.card_le_card_of_surjective f hf)
      exact ⟨⟨MulEquiv.ofBijective f (sur f h hf)⟩, fun f => sur f h⟩
    · have h := (Nat.card_le_card_of_injective f hf).antisymm
        (Nat.card_le_card_of_surjective g hg)
      exact ⟨MulEquiv.ofBijective f (inj f h hf)⟩
  · obtain ⟨a, b⟩ := one_element (Multiplicative (ZMod 1)) (Multiplicative (ZMod 2)) (by simp)
    obtain ⟨e⟩ := h _ _ a b
    simpa using Nat.card_congr e.toEquiv

/-! ### Groups that swallow a factor -/

/-- Put an element in front of a sequence. -/
def putInFront : ZMod 2 × (ℕ → ZMod 2) ≃+ (ℕ → ZMod 2) where
  toFun p n := n.casesOn p.1 p.2
  invFun f := (f 0, fun n => f (n + 1))
  left_inv _ := rfl
  right_inv f := by ext n; cases n <;> rfl
  map_add' p q := by ext n; cases n <;> rfl

/-- The sequences of residues modulo `2` with only finitely many ones. -/
def finitelyManyOnes : AddSubgroup (ℕ → ZMod 2) where
  carrier := {f | {n | f n = 1}.Finite}
  zero_mem' := by simp
  add_mem' {f g} hf hg := (hf.union hg).subset fun n hn => by
    have : ∀ x y : ZMod 2, x + y = 1 → x = 1 ∨ y = 1 := by decide
    exact this _ _ hn
  neg_mem' {f} hf := hf.subset fun n hn => by
    have : ∀ x : ZMod 2, -x = 1 → x = 1 := by decide
    exact this _ hn

/-- A sequence has finitely many ones exactly when it still has with one more entry in front. -/
theorem front_mem (p : ZMod 2 × (ℕ → ZMod 2)) :
    putInFront p ∈ finitelyManyOnes ↔ p.2 ∈ finitelyManyOnes := by
  constructor
  · intro h
    exact Set.Finite.preimage (f := Nat.succ) Nat.succ_injective.injOn h
  · intro h
    refine ((h.image Nat.succ).insert 0).subset fun n hn => ?_
    cases n with
    | zero => exact Set.mem_insert _ _
    | succ n => exact Set.mem_insert_of_mem _ ⟨n, hn, rfl⟩

/-- The same map for the sequences with only finitely many ones. -/
def putInFrontFinite : ZMod 2 × finitelyManyOnes ≃+ finitelyManyOnes where
  toFun p := ⟨putInFront (p.1, p.2.1), (front_mem _).2 p.2.2⟩
  invFun f := (f.1 0, ⟨fun n => f.1 (n + 1), (front_mem (f.1 0, fun n => f.1 (n + 1))).1 (by
    have : putInFront (f.1 0, fun n => f.1 (n + 1)) = f.1 := putInFront.right_inv f.1
    rw [this]; exact f.2)⟩)
  left_inv _ := rfl
  right_inv f := Subtype.ext (putInFront.right_inv f.1)
  map_add' p q := Subtype.ext (putInFront.map_add (p.1, p.2.1) (q.1, q.2.1))

/-- Twice `(1, 0)` is `0` in every `C₂ × G`. -/
theorem double (G : Type*) [AddGroup G] : ((1, 0) + (1, 0) : ZMod 2 × G) = 0 :=
  Prod.ext (show (1 + 1 : ZMod 2) = 0 by decide) (add_zero (0 : G))

/-- `(1, 0)` has order two in every `C₂ × G`. -/
theorem order_two (G : Type*) [AddGroup G] : addOrderOf ((1, 0) : ZMod 2 × G) = 2 := by
  rw [Prod.addOrderOf_mk, ZMod.addOrderOf_one, addOrderOf_zero]; rfl

/-- `(1, 0)` is not twice an element of `C₂ × G`. -/
theorem not_twice (G : Type*) [AddGroup G] : ¬ ∃ y : ZMod 2 × G, y + y = (1, 0) := fun ⟨y, h⟩ => by
  have : ∀ z : ZMod 2, z + z ≠ 1 := by decide
  exact this y.1 (congrArg Prod.fst h)

/-- If `x + x = 0` only for `x = 0`, then `G` does not swallow `C₂`. -/
theorem no_involution (G : Type*) [AddGroup G] (h : ∀ x : G, x + x = 0 → x = 0) :
    IsEmpty (ZMod 2 × G ≃+ G) := by
  refine ⟨fun e => ?_⟩
  have h1 : e (1, 0) = 0 := h _ (by
    rw [← map_add, double, map_zero])
  have h2 := e.injective (h1.trans e.map_zero.symm)
  exact absurd (show (1 : ZMod 2) = 0 from congrArg Prod.fst h2) (by decide)

/-- Drill `swallow-a-factor`. `C₂ × G` is isomorphic to `G` for all sequences of residues modulo `2` and
for those with only finitely many ones, and the element of `C₂` can be put in front of the row. It is not
isomorphic to `G` for the integers, the sequences of integers, the sequences of residues modulo `4`, and
the rows of a hundred residues modulo `2`. In the integers and the sequences of integers `x + x = 0` only
for `x = 0`, but `(1, 0)` has order two in every `C₂ × G`. In the sequences of residues modulo `4` every
`x` with `x + x = 0` is some `y + y`, but in `C₂ × G` the element `(1, 0)` is not. The last two groups have
`2 ^ 101` and `2 ^ 100` elements. -/
theorem swallow_a_factor :
    (∃ e : ZMod 2 × (ℕ → ZMod 2) ≃+ (ℕ → ZMod 2),
      ∀ c f, e (c, f) 0 = c ∧ ∀ n, e (c, f) (n + 1) = f n) ∧
    (∃ e : ZMod 2 × finitelyManyOnes ≃+ finitelyManyOnes,
      ∀ c f, (e (c, f)).1 0 = c ∧ ∀ n, (e (c, f)).1 (n + 1) = f.1 n) ∧
    IsEmpty (ZMod 2 × ℤ ≃+ ℤ) ∧
    IsEmpty (ZMod 2 × (ℕ → ℤ) ≃+ (ℕ → ℤ)) ∧
    IsEmpty (ZMod 2 × (ℕ → ZMod 4) ≃+ (ℕ → ZMod 4)) ∧
    IsEmpty (ZMod 2 × (Fin 100 → ZMod 2) ≃+ (Fin 100 → ZMod 2)) ∧
    ((∀ x : ℤ, x + x = 0 → x = 0) ∧ (∀ x : ℕ → ℤ, x + x = 0 → x = 0)) ∧
    (∀ (G : Type*) [AddGroup G], addOrderOf ((1, 0) : ZMod 2 × G) = 2 ∧
      ¬ ∃ y : ZMod 2 × G, y + y = (1, 0)) ∧
    (∀ x : ℕ → ZMod 4, x + x = 0 → ∃ y, y + y = x) ∧
    Nat.card (ZMod 2 × (Fin 100 → ZMod 2)) = 2 ^ 101 ∧
    Nat.card (Fin 100 → ZMod 2) = 2 ^ 100 := by
  have z1 : ∀ x : ℤ, x + x = 0 → x = 0 := fun x h => by omega
  have z2 : ∀ x : ℕ → ℤ, x + x = 0 → x = 0 := fun x h => funext fun n => z1 _ (congrFun h n)
  have c1 : Nat.card (Fin 100 → ZMod 2) = 2 ^ 100 := by simp
  have c2 : Nat.card (ZMod 2 × (Fin 100 → ZMod 2)) = 2 ^ 101 := by
    rw [Nat.card_prod, c1, Nat.card_zmod]; norm_num
  have four : ∀ x : ℕ → ZMod 4, x + x = 0 → ∃ y, y + y = x := fun x h => by
    have : ∀ x : ZMod 4, x + x = 0 → ∃ y, y + y = x := by decide
    choose y hy using fun n => this (x n) (congrFun h n)
    exact ⟨y, funext hy⟩
  refine ⟨⟨putInFront, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩,
    ⟨putInFrontFinite, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, no_involution _ z1, no_involution _ z2,
    ⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨z1, z2⟩, fun G _ => ⟨order_two G, not_twice G⟩, four, c2, c1⟩
  · obtain ⟨y, hy⟩ := four (e (1, 0)) (by
      rw [← map_add, double, map_zero])
    exact not_twice _ ⟨e.symm y, by rw [← map_add, hy, e.symm_apply_apply]⟩
  · have h := Nat.card_congr e.toEquiv
    rw [c1, c2] at h
    norm_num at h

/-! ### A step and its powers -/

/-- `(y, j)` conjugates `(x, 0)` to `(k ^ j x, 0)`. -/
theorem conjugate (k : (ZMod 11)ˣ) (x y : ZMod 11) (j : ℤ) :
    pt k y j * pt k x 0 * (pt k y j)⁻¹ = pt k ((k ^ j : (ZMod 11)ˣ) * x) 0 := by
  rw [mul_inv_eq_iff_eq_mul, pt_mul, pt_mul, pt_ext]
  exact ⟨by simp [add_comm], by ring⟩

/-- An isomorphism carries `(x, 0)` to some `(x', 0)`, and it carries `(0, 1)` to some `(y, 1)` or
`(y, -1)`. -/
theorem image {k l : (ZMod 11)ˣ} (θ : G k ≃* G l) :
    (∀ x, ∃ u, θ (pt k x 0) = pt l u 0) ∧
      ∃ y j, θ (pt k 0 1) = pt l y j ∧ (j = 1 ∨ j = -1) := by
  have torsion (x : ZMod 11) : ∃ u, θ (pt k x 0) = pt l u 0 := by
    have h : IsOfFinOrder (θ (pt k x 0)) :=
      θ.toMonoidHom.isOfFinOrder ((finite_order_iff k x 0).mpr rfl)
    have zero := (finite_order_iff l (θ (pt k x 0)).left.toAdd (θ (pt k x 0)).right.toAdd).mp h
    exact ⟨(θ (pt k x 0)).left.toAdd, pt_ext.mpr ⟨rfl, zero⟩⟩
  let j := (θ (pt k 0 1)).right.toAdd
  have hy : θ (pt k 0 1) = pt l (θ (pt k 0 1)).left.toAdd j := rfl
  refine ⟨torsion, _, j, hy, ?_⟩
  have coordinate (x : ZMod 11) (m : ℤ) : second l (θ (pt k x m)) = .ofAdd (m * j) := by
    obtain ⟨v, hv⟩ := torsion x
    rw [pt_split, map_mul, map_zpow, hv, map_mul, map_zpow]
    change (1 : Z) * (.ofAdd j) ^ m = _
    rw [one_mul, ← ofAdd_zsmul, smul_eq_mul]
  obtain ⟨p, hp⟩ := θ.surjective (pt l 0 1)
  have unit : p.right.toAdd * j = 1 := by
    have h := coordinate p.left.toAdd p.right.toAdd
    have hp' : θ (pt k p.left.toAdd p.right.toAdd) = pt l 0 1 := hp
    rw [hp'] at h
    exact (congrArg Multiplicative.toAdd h).symm
  exact (Int.eq_one_or_neg_one_of_mul_eq_one' unit).imp And.right And.right

/-- `(x, j) ↦ (x, -j)` is an isomorphism from `G_k` to the group of the inverse of `k`. -/
def turnBack (k : (ZMod 11)ˣ) : G k ≃* G k⁻¹ where
  toFun p := pt k⁻¹ p.left.toAdd (-p.right.toAdd)
  invFun p := pt k p.left.toAdd (-p.right.toAdd)
  left_inv p := pt_ext.mpr ⟨rfl, neg_neg p.right.toAdd⟩
  right_inv p := pt_ext.mpr ⟨rfl, neg_neg p.right.toAdd⟩
  map_mul' p q := by
    rw [pt_mul, pt_ext, inv_zpow', neg_neg]
    exact ⟨rfl, neg_add p.right.toAdd q.right.toAdd⟩

/-- `G_k` and `G_l` are isomorphic exactly when `l` is `k` or the inverse of `k`. -/
theorem isomorphic_iff (k l : (ZMod 11)ˣ) : Nonempty (G k ≃* G l) ↔ l = k ∨ l = k⁻¹ := by
  constructor
  · rintro ⟨θ⟩
    obtain ⟨torsion, y, j, hy, sign⟩ := image θ
    obtain ⟨u, hu⟩ := torsion 1
    have nonzero : u ≠ 0 := by
      intro h
      have : pt k 1 0 = pt k 0 0 := θ.injective (by rw [hu, h, ← one_eq, ← one_eq, map_one])
      exact absurd (pt_ext.mp this).1 (by decide)
    have left : θ (pt k k 0) = pt l (k * u) 0 := by
      have : pt k k 0 = pt k 1 0 ^ (k : ZMod 11).val := by
        rw [pt_pow_left, ZMod.natCast_zmod_val, mul_one]
      rw [this, map_pow, hu, pt_pow_left, ZMod.natCast_zmod_val]
    have relation := congrArg θ (conjugate k 1 0 1)
    rw [zpow_one, mul_one, left, map_mul, map_mul, map_inv, hy, hu, conjugate, pt_ext] at relation
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have h : l ^ j = k := Units.ext (mul_right_cancel₀ nonzero relation.1)
    rcases sign with rfl | rfl
    · exact Or.inl (by rw [← h, zpow_one])
    · exact Or.inr (by rw [← h, zpow_neg_one, inv_inv])
  · rintro (rfl | rfl)
    · exact ⟨MulEquiv.refl _⟩
    · exact ⟨turnBack k⟩

/-- The multipliers `3`, `4`, `5` and `9` as invertible residues modulo `11`. -/
def three : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩
/-- The residue `4`. -/
def four : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩
/-- The residue `5`. -/
def five : (ZMod 11)ˣ := ⟨5, 9, by decide, by decide⟩
/-- The residue `9`. -/
def nine : (ZMod 11)ˣ := ⟨9, 5, by decide, by decide⟩

/-- Drill `which-steps-give-the-same-group`. Among the four, only `G_4` is isomorphic to `G_3`, by
`(x, j) ↦ (x, -j)`. For all `k` and `l` not divisible by `11`, `G_k` and `G_l` are isomorphic exactly when
`l` is `k` or its inverse modulo `11`. So `G_k` is isomorphic to `G_3` exactly for the residues `3` and
`4`. The multiplication is the one of the question, the elements of finite order are the `(x, 0)`, and
`(y, j)` conjugates `(x, 0)` to `(k ^ j x, 0)`. Every isomorphism carries `(0, 1)` to some `(y, 1)` or
`(y, -1)`. The residues `4`, `5` and `9` are powers of `3`, but `2` is not, for `2 ^ 5` is not `1` and
`3 ^ 5` is. -/
theorem which_steps_give_the_same_group :
    (IsEmpty (G two ≃* G three) ∧ Nonempty (G four ≃* G three) ∧ IsEmpty (G five ≃* G three) ∧
      IsEmpty (G nine ≃* G three)) ∧
    (∀ k l : (ZMod 11)ˣ, Nonempty (G k ≃* G l) ↔ l = k ∨ l = k⁻¹) ∧
    (∀ k : (ZMod 11)ˣ, Nonempty (G k ≃* G three) ↔ (k : ZMod 11) = 3 ∨ (k : ZMod 11) = 4) ∧
    (∃ e : G three ≃* G four, ∀ x j, e (pt three x j) = pt four x (-j)) ∧
    (∀ (k : (ZMod 11)ˣ) (x x' : ZMod 11) (j j' : ℤ),
      pt k x j * pt k x' j' = pt k (x + (k ^ j : (ZMod 11)ˣ) * x') (j + j')) ∧
    (∀ (k : (ZMod 11)ˣ) (p : G k), ∃! q : ZMod 11 × ℤ, p = pt k q.1 q.2) ∧
    (∀ (k : (ZMod 11)ˣ) (x : ZMod 11) (j : ℤ), IsOfFinOrder (pt k x j) ↔ j = 0) ∧
    (∀ (k : (ZMod 11)ˣ) (x y : ZMod 11) (j : ℤ),
      pt k y j * pt k x 0 * (pt k y j)⁻¹ = pt k ((k ^ j : (ZMod 11)ˣ) * x) 0) ∧
    (∀ (k l : (ZMod 11)ˣ) (θ : G k ≃* G l),
      ∃ y j, θ (pt k 0 1) = pt l y j ∧ (j = 1 ∨ j = -1)) ∧
    ((3 : ZMod 11) * 4 = 1 ∧ (3 : ZMod 11) ^ 3 = 5 ∧ (3 : ZMod 11) ^ 2 = 9 ∧ (3 : ZMod 11) ^ 4 = 4 ∧
      (2 : ZMod 11) ^ 5 ≠ 1 ∧ (3 : ZMod 11) ^ 5 = 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, isomorphic_iff, fun k => ?_, ⟨turnBack three, fun _ _ => rfl⟩, pt_mul,
    fun k p => ⟨(p.left.toAdd, p.right.toAdd), rfl, ?_⟩, finite_order_iff, conjugate,
    fun k l θ => (image θ).2, by decide⟩
  · rw [← not_nonempty_iff, isomorphic_iff]; decide
  · rw [isomorphic_iff]; decide
  · rw [← not_nonempty_iff, isomorphic_iff]; decide
  · rw [← not_nonempty_iff, isomorphic_iff]; decide
  · rw [isomorphic_iff]
    have : ∀ k : (ZMod 11)ˣ, (three = k ∨ three = k⁻¹) ↔ (k : ZMod 11) = 3 ∨ (k : ZMod 11) = 4 := by
      intro k
      rw [eq_comm, ← inv_eq_iff_eq_inv, eq_comm (a := three⁻¹), Units.ext_iff, Units.ext_iff]
      rfl
    exact this k
  · rintro ⟨x, j⟩ rfl
    rfl

end Arche.Drills.Items.CountTheMaps
