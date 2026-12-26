import Arche.Lessons.Nilpotent.ClassTwoPairing
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The index of the centre is a square when the derived subgroup is cyclic

For a finite group `G` of class at most two with `G'` cyclic, the commutator pairing on `G/Z(G)`
is studied in two ways: by splitting off hyperbolic pairs, and by counting homomorphisms on a
maximal abelian subgroup.
-/

namespace Arche.Lessons.Nilpotent.CentreIndexSquare

open Subgroup
open scoped commutatorElement

universe u v

/-! ### Splitting off a hyperbolic pair -/

section Pairs

variable {A : Type u} [CommGroup A] {C : Type v} [CommGroup C]

theorem swap (β : A →* A →* C) (alt : ∀ a, β a a = 1) (a b : A) : β b a = (β a b)⁻¹ := by
  have h := alt (a * b)
  rw [map_mul β, MonoidHom.mul_apply, map_mul, map_mul, alt, alt, one_mul, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

/-- Step 1: an element `a` whose order is the exponent `m` pairs with some `b` to a value of
order `m`. -/
theorem exists_partner [Finite A] [IsCyclic C] (β : A →* A →* C)
    (nondeg : ∀ a, (∀ b, β a b = 1) → a = 1) (a : A) (ha : orderOf a = Monoid.exponent A) :
    ∃ b, orderOf (β a b) = Monoid.exponent A := by
  obtain ⟨⟨_, b, rfl⟩, hb⟩ := IsCyclic.exists_generator (α := (β a).range)
  refine ⟨b, Nat.dvd_antisymm ?_ ?_⟩
  · refine orderOf_dvd_of_pow_eq_one ?_
    rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  · rw [← ha]
    refine orderOf_dvd_of_pow_eq_one (nondeg _ fun y => ?_)
    rw [map_pow, MonoidHom.pow_apply]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hb ⟨β a y, y, rfl⟩)
    have hk : β a b ^ k = β a y := congrArg Subtype.val hk
    rw [← hk, ← zpow_natCast, zpow_comm, zpow_natCast, pow_orderOf_eq_one, one_zpow]

/-- Step 2: in a finite cyclic group the elements killed by the order of `c` are the powers
of `c`. -/
theorem mem_zpowers_of_pow [Finite C] [IsCyclic C] (c z : C) (hz : z ^ orderOf c = 1) :
    z ∈ zpowers c := by
  have hle : zpowers c ≤ (powMonoidHom (orderOf c) : C →* C).ker := by
    rw [zpowers_le]; exact pow_orderOf_eq_one c
  have hcard : Nat.card (powMonoidHom (orderOf c) : C →* C).ker ≤ Nat.card (zpowers c) := by
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_zpowers]
    exact Nat.gcd_le_right _ (orderOf_pos c)
  rw [eq_of_le_of_card_ge hle hcard]
  exact hz

/-- The claim of the proof: a finite abelian group with a non-degenerate alternating pairing into a
finite cyclic group is isomorphic to `B × B`. -/
theorem square_of_pairing [Finite C] [IsCyclic C] (n : ℕ) : ∀ (A : Type u) [CommGroup A] [Finite A],
    Nat.card A = n → ∀ β : A →* A →* C, (∀ a, β a a = 1) → (∀ a, (∀ b, β a b = 1) → a = 1) →
      ∃ (B : Type u) (_ : CommGroup B), Nonempty (A ≃* B × B) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ hn β alt nondeg
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨A, inferInstance, ⟨MulEquiv.ofBijective (MonoidHom.prod (MonoidHom.id A) (MonoidHom.id A))
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩⟩⟩
  obtain ⟨a, ha⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := A))
  have hm : 1 < Monoid.exponent A := by
    have h1 : Monoid.exponent A ≠ 1 := fun h =>
      not_subsingleton A (Monoid.exp_eq_one_iff.1 h)
    have h0 : Monoid.exponent A ≠ 0 := Monoid.exponent_ne_zero_of_finite
    omega
  -- step 1
  obtain ⟨b, hb⟩ := exists_partner β nondeg a ha
  set m := Monoid.exponent A with hmdef
  set c := β a b with hc
  have hba : β b a = c⁻¹ := swap β alt a b
  -- step 2
  have powers (x y : A) : β x y ∈ zpowers c := mem_zpowers_of_pow c _ (by
    rw [hb, ← map_pow, Monoid.pow_exponent_eq_one, map_one])
  -- step 3
  have hbo : orderOf b = m := by
    refine Nat.dvd_antisymm (Monoid.order_dvd_exponent b) ?_
    rw [← hb]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [hc, ← map_pow, pow_orderOf_eq_one, map_one]
  have left (i j : ℤ) : β a (a ^ i * b ^ j) = c ^ j := by
    rw [map_mul, map_zpow, map_zpow, alt, one_zpow, one_mul]
  have right (i j : ℤ) : β b (a ^ i * b ^ j) = (c ^ i)⁻¹ := by
    rw [map_mul, map_zpow, map_zpow, alt, one_zpow, mul_one, hba, inv_zpow]
  -- step 4
  let P : Subgroup A := (β a).ker ⊓ (β b).ker
  let φ : (zpowers a × zpowers b) × P →* A :=
    ((zpowers a).subtype.coprod (zpowers b).subtype).coprod P.subtype
  have hφ (x : zpowers a) (y : zpowers b) (p : P) : φ ((x, y), p) = x * y * p := rfl
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨p, hp⟩⟩ h
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hx
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hy
    rw [hφ] at h
    dsimp only at h
    have hpa : β a p = 1 := hp.1
    have hpb : β b p = 1 := hp.2
    have h1 := congrArg (β a) h
    have h2 := congrArg (β b) h
    rw [map_mul, left, hpa, mul_one, map_one, ← orderOf_dvd_iff_zpow_eq_one, hb] at h1
    rw [map_mul, right, hpb, mul_one, map_one, inv_eq_one, ← orderOf_dvd_iff_zpow_eq_one, hb] at h2
    have ea : a ^ i = 1 := orderOf_dvd_iff_zpow_eq_one.1 (ha ▸ h2)
    have eb : b ^ j = 1 := orderOf_dvd_iff_zpow_eq_one.1 (hbo ▸ h1)
    rw [ea, eb, one_mul, one_mul] at h
    simp only [ea, eb, h]
    rfl
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨s, hs⟩ := mem_zpowers_iff.1 (powers a y)
    obtain ⟨t, ht⟩ := mem_zpowers_iff.1 (powers b y)
    refine ⟨((⟨a ^ (-t), zpow_mem (mem_zpowers a) _⟩, ⟨b ^ s, zpow_mem (mem_zpowers b) _⟩),
      ⟨(a ^ (-t) * b ^ s)⁻¹ * y, ?_, ?_⟩), ?_⟩
    · change β a _ = 1
      rw [map_mul, map_inv, left, hs, inv_mul_cancel]
    · change β b _ = 1
      rw [map_mul, map_inv, right, zpow_neg, inv_inv, ht, inv_mul_cancel]
    · rw [hφ]; exact mul_inv_cancel_left _ _
  let e := MulEquiv.ofBijective φ ⟨inj, surj⟩
  -- step 5
  let γ : P →* P →* C := MonoidHom.mk' (fun x => (β x).comp P.subtype) fun x y => by
    ext z
    change β (x * y : A) z = β x z * β y z
    rw [map_mul, MonoidHom.mul_apply]
  have hγ (x y : P) : γ x y = β x y := rfl
  have nondegP (x : P) (h : ∀ y, γ x y = 1) : x = 1 := by
    refine Subtype.ext (nondeg _ fun y => ?_)
    obtain ⟨⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, p⟩, rfl⟩ := surj y
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hu
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hv
    have hxa : β x a = 1 := by rw [swap β alt a x, show β a x = 1 from x.2.1, inv_one]
    have hxb : β x b = 1 := by rw [swap β alt b x, show β b x = 1 from x.2.2, inv_one]
    rw [hφ, map_mul, map_mul, map_zpow, map_zpow, hxa, hxb, one_zpow, one_zpow, one_mul, one_mul]
    exact h p
  -- induction
  have card : Nat.card A = m * m * Nat.card P := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zpowers,
      Nat.card_zpowers, ha, hbo]
  have lt : Nat.card P < n := by
    have : 0 < Nat.card P := Nat.card_pos
    rw [← hn, card]
    nlinarith [Nat.mul_le_mul hm.le hm.le]
  obtain ⟨B, _, ⟨f⟩⟩ := ih _ lt P rfl γ (fun x => alt x) nondegP
  have g : zpowers b ≃* zpowers a := mulEquivOfCyclicCardEq (by
    rw [Nat.card_zpowers, Nat.card_zpowers, ha, hbo])
  exact ⟨zpowers a × B, inferInstance, ⟨e.symm.trans
    ((((MulEquiv.refl _).prodCongr g).prodCongr f).trans (MulEquiv.prodProdProdComm _ _ _ _))⟩⟩

end Pairs

/-! ### The cyclic factors of `B × B` -/

section Multiplicity

/-- The number of solutions of `x ^ n = 1`. -/
noncomputable def torsion (X : Type*) [Monoid X] (n : ℕ) : ℕ := Nat.card {x : X // x ^ n = 1}

theorem torsion_congr {X Y : Type*} [Monoid X] [Monoid Y] (e : X ≃* Y) (n : ℕ) :
    torsion X n = torsion Y n :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change x ^ n = 1 ↔ e x ^ n = 1
    rw [← map_pow, MulEquiv.map_eq_one_iff])

theorem torsion_square (B : Type*) [Monoid B] (n : ℕ) : torsion (B × B) n = torsion B n ^ 2 := by
  rw [sq, torsion, torsion, ← Nat.card_prod]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun x => by rw [Prod.ext_iff]; rfl).trans
    Equiv.subtypeProdEquivProd)

theorem torsion_product {ι : Type*} [Fintype ι] (q : ι → ℕ) (hq : ∀ i, IsPrimePow (q i)) (n : ℕ) :
    torsion (∀ i, Multiplicative (ZMod (q i))) n = ∏ i, (q i).gcd n := by
  have : ∀ i, NeZero (q i) := fun i => ⟨(hq i).ne_zero⟩
  have split : {x : ∀ i, Multiplicative (ZMod (q i)) // x ^ n = 1} ≃
      ∀ i, {x : Multiplicative (ZMod (q i)) // x ^ n = 1} :=
    (Equiv.subtypeEquivRight fun x => by rw [funext_iff]; rfl).trans
      (Equiv.subtypePiEquivPi (p := fun i (x : Multiplicative (ZMod (q i))) => x ^ n = 1))
  rw [torsion, Nat.card_congr split, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := IsCyclic.card_powMonoidHom_ker (G := Multiplicative (ZMod (q i))) n
  rw [show Nat.card (Multiplicative (ZMod (q i))) = q i from Nat.card_zmod _] at this
  exact this

theorem gcd_step {p : ℕ} (hp : p.Prime) (q k : ℕ) :
    q.gcd (p ^ (k + 1)) = q.gcd (p ^ k) * if p ^ (k + 1) ∣ q then p else 1 := by
  split_ifs with h
  · rw [Nat.gcd_eq_right h, Nat.gcd_eq_right ((pow_dvd_pow p k.le_succ).trans h), pow_succ]
  · rw [mul_one]
    refine Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
      (Nat.gcd_dvd_gcd_of_dvd_right _ (pow_dvd_pow p k.le_succ))
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right q (p ^ (k + 1)))
    rcases hj.eq_or_lt with rfl | hj
    · exact absurd (e ▸ Nat.gcd_dvd_left _ _) h
    · rw [e]; exact pow_dvd_pow p (by omega)

variable {B : Type*} [CommGroup B] [Finite B] {ι : Type*} [Fintype ι] {q : ι → ℕ}

/-- The number of factors whose order is divisible by `p ^ (k + 1)` is even, because
`|A[p^(k+1)]| / |A[p^k]|` is that power of `p`, and for `A ≅ B × B` it is a square. -/
theorem even_card_dvd (hq : ∀ i, IsPrimePow (q i))
    (e : B × B ≃* ∀ i, Multiplicative (ZMod (q i))) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Even (Finset.univ.filter fun i => p ^ (k + 1) ∣ q i).card := by
  have pos (n : ℕ) : 0 < n → torsion B n ≠ 0 := fun _ => by
    have : Nonempty {x : B // x ^ n = 1} := ⟨⟨1, one_pow n⟩⟩
    exact Nat.card_pos.ne'
  have key : torsion B (p ^ (k + 1)) ^ 2 = torsion B (p ^ k) ^ 2 *
      p ^ (Finset.univ.filter fun i => p ^ (k + 1) ∣ q i).card := by
    rw [← torsion_square, ← torsion_square, torsion_congr e, torsion_congr e, torsion_product q hq,
      torsion_product q hq, Finset.prod_congr rfl fun i _ => gcd_step hp (q i) k,
      Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have := congrArg (fun n => n.factorization p) key
  rw [Nat.factorization_mul (pow_ne_zero _ (pos _ (pow_pos hp.pos _)))
    (pow_ne_zero _ hp.ne_zero), add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Nat.factorization_pow, smul_apply, smul_apply, smul_apply,
    hp.factorization_self, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one] at this
  rw [Nat.even_iff]
  omega

/-- In a decomposition of `B × B` into cyclic groups of prime power order, each order occurs an even
number of times. -/
theorem even_multiplicity (hq : ∀ i, IsPrimePow (q i))
    (e : B × B ≃* ∀ i, Multiplicative (ZMod (q i))) (m : ℕ) :
    Even (Finset.univ.filter fun i => q i = m).card := by
  classical
  by_cases hm : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).1 hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have split : (Finset.univ.filter fun i => p ^ (k + 1) ∣ q i) =
        (Finset.univ.filter fun i => q i = p ^ (k + 1)) ∪
          Finset.univ.filter fun i => p ^ (k + 1 + 1) ∣ q i := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        obtain ⟨r, l, hr, hl, hrl⟩ := (isPrimePow_nat_iff _).1 (hq i)
        rw [← hrl] at h ⊢
        obtain rfl : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).1
          (hp.dvd_of_dvd_pow ((dvd_pow_self p (by omega)).trans h))
        have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h
        rcases this.eq_or_lt with h' | h'
        · exact .inl (congrArg (p ^ ·) h'.symm)
        · exact .inr (pow_dvd_pow p h')
      · rintro (h | h)
        · exact h.symm.dvd
        · exact (pow_dvd_pow p (Nat.le_succ _)).trans h
    have disj : Disjoint (Finset.univ.filter fun i => q i = p ^ (k + 1))
        (Finset.univ.filter fun i => p ^ (k + 1 + 1) ∣ q i) := by
      rw [Finset.disjoint_filter]
      intro i _ h h'
      rw [h] at h'
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h'
      omega
    have h1 := even_card_dvd hq e hp k
    rw [split, Finset.card_union_of_disjoint disj, Nat.even_add] at h1
    exact h1.2 (even_card_dvd hq e hp (k + 1))
  · rw [Finset.filter_eq_empty_iff.2 fun i _ h => hm ((show q i = m from h) ▸ hq i)]
    exact Even.zero

end Multiplicity

/-! ### Counting homomorphisms -/

section Counting

/-- A finite abelian group `X` whose exponent divides the order of the finite cyclic group `C` has
`|X|` homomorphisms to `C`: they are the characters of `X`. -/
theorem card_hom_cyclic (X : Type*) [CommGroup X] [Finite X] (C : Type*) [CommGroup C] [Finite C]
    [IsCyclic C] (h : Monoid.exponent X ∣ Nat.card C) : Nat.card (X →* C) = Nat.card X := by
  have : NeZero (Nat.card C) := ⟨Nat.card_pos.ne'⟩
  have : NeZero (Monoid.exponent X) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hroots := HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ (Nat.card C)
  have cyc : IsCyclic (rootsOfUnity (Nat.card C) ℂ) := inferInstance
  let e : C ≃* rootsOfUnity (Nat.card C) ℂ := mulEquivOfCyclicCardEq hroots.symm
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity X ℂ]
  refine Nat.card_eq_of_bijective
    (fun f : X →* C => ((rootsOfUnity (Nat.card C) ℂ).subtype.comp e.toMonoidHom).comp f) ⟨?_, ?_⟩
  · intro f g hfg
    ext x
    exact e.injective (Subtype.ext (DFunLike.congr_fun hfg x))
  · intro χ
    have mem (x : X) : χ x ∈ rootsOfUnity (Nat.card C) ℂ := by
      rw [mem_rootsOfUnity, ← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.1 h, map_one]
    refine ⟨e.symm.toMonoidHom.comp (χ.codRestrict _ mem), ?_⟩
    ext x
    simp

/-- A subgroup `L` that is its own orthogonal under a non-degenerate pairing has order the square
root of `|A|`. -/
theorem card_eq_sq_of_self_orthogonal {A : Type*} [CommGroup A] [Finite A] {C : Type*} [CommGroup C]
    [Finite C] [IsCyclic C] (hexp : Monoid.exponent A ∣ Nat.card C) (β : A →* A →* C)
    (nondeg : ∀ y, (∀ x, β x y = 1) → y = 1) (L : Subgroup A)
    (hL : ∀ y, (∀ l ∈ L, β l y = 1) ↔ y ∈ L) : Nat.card A = Nat.card L ^ 2 := by
  have homs (X : Type _) [CommGroup X] [Finite X] (h : Monoid.exponent X ∣ Monoid.exponent A) :
      Nat.card (X →* C) = Nat.card X := card_hom_cyclic X C (h.trans hexp)
  have : Finite (A →* C) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (L →* C) := Finite.of_injective _ DFunLike.coe_injective
  -- `ψ` is bijective
  let ψ : A →* A →* C := β.flip
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    exact fun y hy => nondeg y fun x => DFunLike.congr_fun hy x
  have hψ' : Function.Surjective ψ :=
    (hψ.bijective_of_nat_card_le (homs A dvd_rfl).le).2
  -- `ρ` is surjective, by a count
  let ρ : (A →* C) →* (L →* C) := MonoidHom.domRestrictHom L C
  have hker : Nat.card ρ.ker = Nat.card (A ⧸ L) := by
    rw [Nat.card_congr (MonoidHom.domRestrictHomKerEquiv C L).toEquiv,
      homs (A ⧸ L) (Group.exponent_quotient_dvd L)]
  have hLc : Nat.card (L →* C) = Nat.card L :=
    homs L (Monoid.exponent_submonoid_dvd L.toSubmonoid)
  have hρ : Function.Surjective ρ := by
    rw [← MonoidHom.range_eq_top]
    refine eq_top_of_card_eq _ ?_
    have h1 := card_mul_index ρ.ker
    rw [index_ker, hker, homs A dvd_rfl, L.card_eq_card_quotient_mul_card_subgroup] at h1
    rw [hLc]
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  -- the kernel of `φ = ρ ∘ ψ` is the orthogonal of `L`, that is `L`
  let φ := ρ.comp ψ
  have hφ : φ.ker = L := by
    ext y
    rw [← hL y, MonoidHom.mem_ker]
    exact ⟨fun h l hl => DFunLike.congr_fun h ⟨l, hl⟩, fun h => MonoidHom.ext fun l => h l l.2⟩
  have index : Nat.card (A ⧸ L) = Nat.card L := by
    have := index_ker φ
    rw [hφ, MonoidHom.range_eq_top.2 (show Function.Surjective φ from hρ.comp hψ'), card_top, hLc] at this
    exact this
  rw [L.card_eq_card_quotient_mul_card_subgroup, index, sq]

end Counting

/-! ### The theorems for `G` -/

section Group

/-- A map that is multiplicative in each variable, as a homomorphism of homomorphisms. -/
def bundle {A : Type*} [CommGroup A] {C : Type*} [CommGroup C] (β : A → A → C)
    (h1 : ∀ a a' b, β (a * a') b = β a b * β a' b) (h2 : ∀ a b b', β a (b * b') = β a b * β a b') :
    A →* A →* C :=
  MonoidHom.mk' (fun a => MonoidHom.mk' (β a) (h2 a)) fun a a' => MonoidHom.ext (h1 a a')

variable (G : Type u) [Group G] [Finite G] [Group.IsNilpotent G]

/-- Certifies `grp.nilpotent.centre-index-square.proof-split-off-hyperbolic-pairs`. -/
theorem split_off_hyperbolic_pairs (h : Group.nilpotencyClass G ≤ 2)
    (hc : IsCyclic (commutator G)) :
    (∃ (B : Type u) (_ : CommGroup B), Nonempty (G ⧸ center G ≃* B × B) ∧
      (center G).index = Nat.card B ^ 2) ∧
    IsSquare (center G).index ∧
    -- each cyclic group of prime power order occurs an even number of times
    ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i, IsPrimePow (q i)) →
      Nonempty (G ⧸ center G ≃* ∀ i, Multiplicative (ZMod (q i))) →
        ∀ m, Even (Finset.univ.filter fun i => q i = m).card := by
  obtain ⟨β, -, ⟨commA, commC, h1, h2, alt⟩, rad, -, -, -, -⟩ :=
    ClassTwoPairing.commutator_pairing.{u, 0} h
  let iA : CommGroup (G ⧸ center G) := { (inferInstance : Group (G ⧸ center G)) with
    mul_comm := commA }
  let iC : CommGroup (commutator G) := { (inferInstance : Group (commutator G)) with
    mul_comm := commC }
  obtain ⟨B, iB, ⟨e⟩⟩ := square_of_pairing (C := commutator G) _ (G ⧸ center G) rfl
    (bundle β h1 h2) alt fun a ha => (Set.ext_iff.1 rad a).1 ha
  have card : (center G).index = Nat.card B ^ 2 := by
    rw [index, Nat.card_congr e.toEquiv, Nat.card_prod, sq]
  have : Finite B := Finite.of_injective (fun b => e.symm (b, 1)) fun b b' hb =>
    congrArg Prod.fst (e.symm.injective hb)
  exact ⟨⟨B, iB, ⟨e⟩, card⟩, ⟨Nat.card B, card.trans (sq _)⟩,
    fun ι _ q hq ⟨f⟩ m => even_multiplicity hq (e.symm.trans f) m⟩

/-- Certifies `grp.nilpotent.centre-index-square.proof-maximal-abelian-subgroup-is-lagrangian`. -/
theorem maximal_abelian_subgroup_is_lagrangian (h : Group.nilpotencyClass G ≤ 2)
    (hc : IsCyclic (commutator G)) (M : Subgroup G)
    (hM : Maximal (fun X : Subgroup G => ∀ x ∈ X, ∀ y ∈ X, x * y = y * x) M) :
    center G ≤ M ∧ (center G).index = (center G).relIndex M ^ 2 := by
  -- an element that commutes with `M` lies in `M`
  have self (g : G) (hg : ∀ m ∈ M, m * g = g * m) : g ∈ M := by
    have comm : ∀ x ∈ closure (insert g (M : Set G)), ∀ y ∈ closure (insert g (M : Set G)),
        x * y = y * x := by
      have gens : ∀ x ∈ insert g (M : Set G), ∀ y ∈ insert g (M : Set G), x * y = y * x := by
        rintro x (rfl | hx) y (rfl | hy)
        · rfl
        · exact (hg y hy).symm
        · exact hg x hx
        · exact hM.prop x hx y hy
      have := closure_le_centralizer_centralizer (insert g (M : Set G))
      intro x hx y hy
      have hx' : x ∈ centralizer (insert g (M : Set G)) := by
        refine (closure_le _).2 (fun z hz => ?_) hx
        exact mem_centralizer_iff.2 fun w hw => gens w hw z hz
      exact (mem_centralizer_iff.1 (this hy) x hx')
    exact hM.le_of_ge comm (fun m hm => subset_closure (.inr hm)) (subset_closure (.inl rfl))
  have hZ : center G ≤ M := fun z hz => self z fun m _ => mem_center_iff.1 hz m
  refine ⟨hZ, ?_⟩
  obtain ⟨β, hβ, ⟨commA, commC, h1, h2, alt⟩, rad, -, -, -, exps⟩ :=
    ClassTwoPairing.commutator_pairing.{u, 0} h
  let iA : CommGroup (G ⧸ center G) := { (inferInstance : Group (G ⧸ center G)) with
    mul_comm := commA }
  let iC : CommGroup (commutator G) := { (inferInstance : Group (commutator G)) with
    mul_comm := commC }
  have key := card_eq_sq_of_self_orthogonal (C := commutator G)
    (exps.dvd.trans Group.exponent_dvd_nat_card) (bundle β h1 h2)
    (fun y hy => (Set.ext_iff.1 rad y).1 fun x => by
      have := swap (bundle β h1 h2) alt x y
      rw [hy x, inv_one] at this
      exact this)
    (M.map (QuotientGroup.mk' (center G))) (fun y => by
      induction y using QuotientGroup.induction_on with | H g =>
      constructor
      · intro hy
        refine mem_map_of_mem (QuotientGroup.mk' (center G)) (self g fun m hm => ?_)
        have := congrArg Subtype.val (hy m (mem_map_of_mem _ hm))
        exact commutatorElement_eq_one_iff_mul_comm.1 ((hβ m g).symm.trans this)
      · rintro ⟨g', hg', e⟩ _ ⟨m, hm, rfl⟩
        rw [← e]
        exact Subtype.ext ((hβ m g').trans
          (commutatorElement_eq_one_iff_mul_comm.2 (hM.prop m hm g' hg'))))
  have card := relIndex_ker M (QuotientGroup.mk' (center G))
  rw [QuotientGroup.ker_mk'] at card
  rw [card]
  exact key

end Group

end Arche.Lessons.Nilpotent.CentreIndexSquare
