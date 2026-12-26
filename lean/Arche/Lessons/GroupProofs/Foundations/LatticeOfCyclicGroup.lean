import Arche.Lessons.GroupProofs.Foundations.SubgroupsOfCyclicGroups
import Mathlib.Order.Hom.Lattice
import Mathlib.Tactic

/-!
# The lattice of subgroups of a finite cyclic group

Two proofs that the subgroups of a cyclic group of order `n` are ordered like the divisors of `n`.
The first compares the exponents, replaced by their greatest common divisors with `n`. The second
matches the subgroups with the subgroups of the integers that contain `nℤ`.
-/

namespace Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup

open Subgroup Arche.Lessons.GroupProofs.Foundations.IntegerLattice
  Arche.Lessons.GroupProofs.Foundations.SubgroupsOfCyclicGroups

/-! ### The divisors of `n` -/

/-- The set `D(n)` of divisors of `n`, to be ordered by divisibility. -/
@[ext] structure DivisorsOf (n : ℕ) where
  /-- The divisor. -/
  val : ℕ
  dvd : val ∣ n

/-- `D(n)` ordered by divisibility. -/
instance (n : ℕ) : PartialOrder (DivisorsOf n) where
  le c d := c.val ∣ d.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := DivisorsOf.ext (Nat.dvd_antisymm h h')

theorem le_iff {n : ℕ} {c d : DivisorsOf n} : c ≤ d ↔ c.val ∣ d.val := Iff.rfl

/-- In `D(n)` the meet is the greatest common divisor and the join the least common multiple. -/
instance (n : ℕ) : Lattice (DivisorsOf n) where
  inf c d := ⟨Nat.gcd c.val d.val, (Nat.gcd_dvd_left _ _).trans c.dvd⟩
  sup c d := ⟨Nat.lcm c.val d.val, Nat.lcm_dvd c.dvd d.dvd⟩
  inf_le_left c d := Nat.gcd_dvd_left c.val d.val
  inf_le_right c d := Nat.gcd_dvd_right c.val d.val
  le_inf _ _ _ h h' := Nat.dvd_gcd h h'
  le_sup_left c d := Nat.dvd_lcm_left c.val d.val
  le_sup_right c d := Nat.dvd_lcm_right c.val d.val
  sup_le _ _ _ h h' := Nat.lcm_dvd h h'

/-- The complementary divisor `n / c`. -/
def codivisor {n : ℕ} (c : DivisorsOf n) : DivisorsOf n := ⟨n / c.val, Nat.div_dvd_of_dvd c.dvd⟩

theorem codivisor_codivisor {n : ℕ} (hn : 0 < n) (c : DivisorsOf n) :
    codivisor (codivisor c) = c :=
  DivisorsOf.ext (Nat.div_div_self c.dvd hn.ne')

theorem codivisor_le {n : ℕ} (hn : 0 < n) {c d : DivisorsOf n} (h : c ≤ d) :
    codivisor d ≤ codivisor c := by
  obtain ⟨t, ht⟩ := le_iff.mp h
  obtain ⟨s, hs⟩ := d.dvd
  have hd : 0 < d.val := Nat.pos_of_dvd_of_pos d.dvd hn
  have hc : 0 < c.val := Nat.pos_of_dvd_of_pos c.dvd hn
  have h1 : n / d.val = s := Nat.div_eq_of_eq_mul_right hd hs
  have h2 : n / c.val = t * s := Nat.div_eq_of_eq_mul_right hc (hs.trans (by rw [ht, mul_assoc]))
  change n / d.val ∣ n / c.val
  rw [h1, h2]
  exact dvd_mul_left s t

/-- The bijection `c ↦ n / c` of `D(n)` onto itself reverses divisibility. -/
def codivisorIso {n : ℕ} (hn : 0 < n) : DivisorsOf n ≃o (DivisorsOf n)ᵒᵈ where
  toFun c := OrderDual.toDual (codivisor c)
  invFun c := codivisor (OrderDual.ofDual c)
  left_inv := codivisor_codivisor hn
  right_inv c := congrArg OrderDual.toDual (codivisor_codivisor hn (OrderDual.ofDual c))
  map_rel_iff' := by
    intro c d
    change codivisor d ≤ codivisor c ↔ c ≤ d
    refine ⟨fun h => ?_, codivisor_le hn⟩
    have := codivisor_le hn h
    rwa [codivisor_codivisor hn, codivisor_codivisor hn] at this

/-! ### The statement -/

variable {G : Type*} [Group G]

/-- The whole theorem on the subgroup lattice of `G = ⟨g⟩` with `g` of order `n`. The conjuncts are
part 1, part 2, the two indexings of part 3, the orders in part 4, the exponents in part 4, and the
replacement of an exponent by its greatest common divisor with `n`. -/
def CyclicLattice (g : G) (n : ℕ) : Prop :=
  (∀ a b : ℤ, zpowers (g ^ a) ≤ zpowers (g ^ b) ↔ Int.gcd n b ∣ Int.gcd n a) ∧
  (∀ A B : Subgroup G, A ≤ B ↔ Nat.card A ∣ Nat.card B) ∧
  (∃ (φ : DivisorsOf n ≃o Subgroup G) (ψ : DivisorsOf n ≃o (Subgroup G)ᵒᵈ),
    (∀ d, Nat.card (φ d) = d.val ∧ ∀ H : Subgroup G, Nat.card H = d.val → H = φ d) ∧
    ∀ c, OrderDual.ofDual (ψ c) = zpowers (g ^ c.val) ∧
      OrderDual.ofDual (ψ c) = φ (codivisor c)) ∧
  (∀ A B : Subgroup G, Nat.card (A ⊓ B : Subgroup G) = Nat.gcd (Nat.card A) (Nat.card B) ∧
    Nat.card (A ⊔ B : Subgroup G) = Nat.lcm (Nat.card A) (Nat.card B)) ∧
  (∀ a b : ℕ, a ∣ n → b ∣ n →
    zpowers (g ^ a) ⊓ zpowers (g ^ b) = zpowers (g ^ Nat.lcm a b) ∧
    zpowers (g ^ a) ⊔ zpowers (g ^ b) = zpowers (g ^ Nat.gcd a b)) ∧
  (∀ a : ℤ, zpowers (g ^ a) = zpowers (g ^ Int.gcd n a))

/-- For a divisor `c` of `n` the subgroup of powers of `g ^ c` has order `n / c`. -/
theorem card_zpowers_divisor {g : G} {n : ℕ} (hn : 0 < n) (ho : orderOf g = n) {c : ℕ}
    (hc : c ∣ n) : Nat.card (zpowers (g ^ c)) = n / c := by
  rw [Nat.card_zpowers, orderOf_pow_of_dvd (Nat.pos_of_dvd_of_pos hc hn).ne' (ho ▸ hc), ho]

/-! ### Proof A: containment is divisibility -/

/-- `g ^ a` and `g ^ gcd(n, a)` have the same powers. -/
theorem zpowers_gcd {g : G} {n : ℕ} (ho : orderOf g = n) (a : ℤ) :
    zpowers (g ^ a) = zpowers (g ^ Int.gcd n a) := by
  apply le_antisymm
  · obtain ⟨t, ht⟩ : (Int.gcd n a : ℤ) ∣ a := Int.gcd_dvd_right n a
    refine zpowers_le_of_mem (mem_zpowers_iff.mpr ⟨t, ?_⟩)
    rw [← zpow_natCast, ← zpow_mul, ← ht]
  · refine zpowers_le_of_mem (mem_zpowers_iff.mpr ⟨Int.gcdB n a, ?_⟩)
    rw [← zpow_mul, ← zpow_natCast g (Int.gcd n a), Int.gcd_eq_gcd_ab, zpow_add, zpow_mul g n,
      zpow_natCast, ← ho, pow_orderOf_eq_one, one_zpow, one_mul]

/-- For divisors of `n`, containment is divisibility of the exponents. -/
theorem zpowers_le_iff_of_dvd {g : G} {n : ℕ} (ho : orderOf g = n) {a b : ℕ} (hb : b ∣ n) :
    zpowers (g ^ a) ≤ zpowers (g ^ b) ↔ b ∣ a := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (h (mem_zpowers (g ^ a)))
    have hdiv : (n : ℤ) ∣ a - b * t := by
      rw [← ho, orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, ht,
        mul_inv_cancel]
    obtain ⟨s, hs⟩ := hdiv
    have ha : (a : ℤ) = b * t + n * s := by rw [← hs]; ring
    have : (b : ℤ) ∣ a := by
      rw [ha]
      exact dvd_add (dvd_mul_right _ _) ((Int.natCast_dvd_natCast.mpr hb).mul_right s)
    exact_mod_cast this
  · rintro ⟨t, rfl⟩
    rw [pow_mul]
    exact zpowers_le_of_mem (pow_mem (mem_zpowers _) t)

/-- Atom `grp.foundations.subgroup-lattice-of-cyclic.proof-containment-is-divisibility`.
Exponents are replaced by divisors of `n`, for which containment is divisibility. Orders and the
two indexings follow, and meets and joins are carried over from the divisors of `n`. -/
theorem lattice_by_divisibility (g : G) (hg : ∀ x, x ∈ zpowers g) (n : ℕ) (hn : 0 < n)
    (ho : orderOf g = n) : CyclicLattice g n := by
  obtain ⟨-, hfin⟩ := subgroups_by_least_exponent g hg
  obtain ⟨-, ⟨hdiv, hone⟩, -, -⟩ := hfin n hn ho
  have part1 : ∀ a b : ℤ, zpowers (g ^ a) ≤ zpowers (g ^ b) ↔ Int.gcd n b ∣ Int.gcd n a := by
    intro a b
    rw [zpowers_gcd ho a, zpowers_gcd ho b]
    exact zpowers_le_iff_of_dvd ho (by exact_mod_cast Int.gcd_dvd_left n b)
  -- part 2: write `A` and `B` with divisors of `n` as exponents
  have part2 : ∀ A B : Subgroup G, A ≤ B ↔ Nat.card A ∣ Nat.card B := by
    intro A B
    let a : DivisorsOf n := ⟨Nat.card A, hdiv A⟩
    let b : DivisorsOf n := ⟨Nat.card B, hdiv B⟩
    have hA : A = zpowers (g ^ (codivisor a).val) := (hone _ (hdiv A)).2.2 A rfl
    have hB : B = zpowers (g ^ (codivisor b).val) := (hone _ (hdiv B)).2.2 B rfl
    calc A ≤ B ↔ zpowers (g ^ (codivisor a).val) ≤ zpowers (g ^ (codivisor b).val) := by
          rw [← hA, ← hB]
      _ ↔ (codivisor b).val ∣ (codivisor a).val := zpowers_le_iff_of_dvd ho (codivisor b).dvd
      _ ↔ a ≤ b := (codivisorIso hn).le_iff_le (x := a) (y := b)
  -- part 3
  let φ : DivisorsOf n ≃o Subgroup G :=
    { toFun := fun d => zpowers (g ^ (n / d.val))
      invFun := fun H => ⟨Nat.card H, hdiv H⟩
      left_inv := fun d => DivisorsOf.ext (hone _ d.dvd).1
      right_inv := fun H => ((hone _ (hdiv H)).2.2 H rfl).symm
      map_rel_iff' := by
        intro c d
        refine (part2 _ _).trans ?_
        change Nat.card (zpowers (g ^ (n / c.val))) ∣ Nat.card (zpowers (g ^ (n / d.val))) ↔ _
        rw [(hone _ c.dvd).1, (hone _ d.dvd).1]
        rfl }
  have hφ : ∀ d, φ d = zpowers (g ^ (n / d.val)) := fun _ => rfl
  have hφc : ∀ d, Nat.card (φ d) = d.val := fun d => (hone _ d.dvd).1
  let ψ : DivisorsOf n ≃o (Subgroup G)ᵒᵈ := (codivisorIso hn).trans φ.dual
  have hψφ : ∀ c, OrderDual.ofDual (ψ c) = φ (codivisor c) := fun _ => rfl
  have hψ : ∀ c, OrderDual.ofDual (ψ c) = zpowers (g ^ c.val) := by
    intro c
    rw [hψφ, hφ]
    exact congrArg (fun d : DivisorsOf n => zpowers (g ^ d.val)) (codivisor_codivisor hn c)
  refine ⟨part1, part2, ⟨φ, ψ, fun d => ⟨hφc d, (hone _ d.dvd).2.2⟩, fun c => ⟨hψ c, hψφ c⟩⟩, ?_, ?_,
    zpowers_gcd ho⟩
  · intro A B
    obtain ⟨a, rfl⟩ := φ.surjective A
    obtain ⟨b, rfl⟩ := φ.surjective B
    rw [← φ.map_inf, ← φ.map_sup, hφc, hφc, hφc, hφc]
    exact ⟨rfl, rfl⟩
  · intro a b ha hb
    have h1 := congrArg OrderDual.ofDual (ψ.map_sup ⟨a, ha⟩ ⟨b, hb⟩)
    have h2 := congrArg OrderDual.ofDual (ψ.map_inf ⟨a, ha⟩ ⟨b, hb⟩)
    rw [ofDual_sup, hψ, hψ, hψ] at h1
    rw [ofDual_inf, hψ, hψ, hψ] at h2
    exact ⟨h1.symm, h2.symm⟩

/-! ### Proof B: carry the lattice of the integers across -/

/-- The subgroup `{g ^ k : k ∈ E}` of `G`. -/
def pushforward (g : G) (E : AddSubgroup ℤ) : Subgroup G where
  carrier := {x | ∃ k ∈ E, g ^ k = x}
  one_mem' := ⟨0, E.zero_mem, zpow_zero g⟩
  mul_mem' := by
    rintro _ _ ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
    exact ⟨k + l, E.add_mem hk hl, zpow_add g k l⟩
  inv_mem' := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨-k, E.neg_mem hk, zpow_neg g k⟩

/-- The matching `H ↦ {k : g ^ k ∈ H}` between the subgroups of `G` and the subgroups of the
integers that contain `nℤ`. -/
def matching (g : G) (hg : ∀ x, x ∈ zpowers g) (n : ℕ) (ho : orderOf g = n) :
    Subgroup G ≃o {E : AddSubgroup ℤ // multiples n ≤ E} where
  toFun H := ⟨exponents g H, fun k hk => by
    obtain ⟨t, rfl⟩ := mem_multiples.mp hk
    rw [mem_exponents, zpow_mul, zpow_natCast, ← ho, pow_orderOf_eq_one, one_zpow]
    exact H.one_mem⟩
  invFun E := pushforward g E.1
  left_inv H := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg x)
      exact ⟨k, hx, rfl⟩
  right_inv E := by
    apply Subtype.ext
    ext k
    constructor
    · rintro ⟨l, hl, hkl⟩
      have hdiv : (n : ℤ) ∣ k - l := by
        rw [← ho, orderOf_dvd_iff_zpow_eq_one, zpow_sub, hkl, mul_inv_cancel]
      have := E.1.add_mem (E.2 (mem_multiples.mpr hdiv)) hl
      rwa [sub_add_cancel] at this
    · intro hk
      exact ⟨k, hk, rfl⟩
  map_rel_iff' := by
    intro A B
    constructor
    · intro h x hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg x)
      exact h (show k ∈ exponents g A from hx)
    · intro h k hk
      exact h hk

/-- The subgroup `cℤ` for a divisor `c` of `n`, which contains `nℤ`. -/
def multiplesOver {n : ℕ} (c : DivisorsOf n) : {E : AddSubgroup ℤ // multiples n ≤ E} :=
  ⟨multiples c.val, (multiples_le_iff n c.val).mpr c.dvd⟩

/-- The subgroups of the integers that contain `nℤ` are the `cℤ` with `c ∣ n`, in reverse order. -/
noncomputable def divisorsIso (n : ℕ) :
    DivisorsOf n ≃o {E : AddSubgroup ℤ // multiples n ≤ E}ᵒᵈ where
  toEquiv := Equiv.ofBijective (fun c => OrderDual.toDual (multiplesOver c)) (by
    constructor
    · intro c d h
      have h' : multiples c.val = multiples d.val := congrArg Subtype.val h
      exact DivisorsOf.ext ((existsUnique_multiples (multiples c.val)).unique rfl h')
    · intro E
      obtain ⟨c, hc, -⟩ := existsUnique_multiples (OrderDual.ofDual E).1
      have hcn : c ∣ n := (multiples_le_iff n c).mp (hc ▸ (OrderDual.ofDual E).2)
      exact ⟨⟨c, hcn⟩, congrArg OrderDual.toDual (Subtype.ext hc.symm)⟩)
  map_rel_iff' := fun {c d} => multiples_le_iff d.val c.val

/-- The forward image of `cℤ` consists of the powers of `g ^ c`. -/
theorem pushforward_multiples (g : G) (c : ℕ) : pushforward g (multiples c) = zpowers (g ^ c) := by
  ext x
  rw [mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨t, rfl⟩ := mem_multiples.mp hk
    exact ⟨t, by rw [zpow_mul, zpow_natCast]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨c * t, mem_multiples.mpr (dvd_mul_right _ _), by rw [zpow_mul, zpow_natCast]⟩

/-- The exponents of the subgroup of powers of `g ^ a` are `aℤ + nℤ = gcd(n, a)ℤ`. -/
theorem exponents_zpowers {g : G} {n : ℕ} (ho : orderOf g = n) (a : ℤ) :
    exponents g (zpowers (g ^ a)) = multiples (Int.gcd n a) := by
  have hsum : (multiples (Int.gcd n a) : Set ℤ) =
      {x | ∃ u v : ℤ, x = u * n + v * a.natAbs} := by
    have h := latticeOfZ.2.2.2.1 n a.natAbs
    rw [← h.2, h.1]
    rfl
  ext k
  rw [← SetLike.mem_coe (p := multiples (Int.gcd n a)), hsum, mem_exponents, mem_zpowers_iff]
  have habs : ∀ t : ℤ, ∃ v : ℤ, v * a.natAbs = a * t := by
    intro t
    obtain ⟨v, hv⟩ := (Int.natAbs_dvd.mpr (dvd_mul_right a t) : (a.natAbs : ℤ) ∣ a * t)
    exact ⟨v, by rw [hv, mul_comm]⟩
  constructor
  · rintro ⟨t, ht⟩
    have hdiv : (n : ℤ) ∣ k - a * t := by
      rw [← ho, orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_mul, ht, mul_inv_cancel]
    obtain ⟨u, hu⟩ := hdiv
    obtain ⟨v, hv⟩ := habs t
    exact ⟨u, v, by rw [hv, mul_comm u, ← hu]; ring⟩
  · rintro ⟨u, v, rfl⟩
    obtain ⟨t, ht⟩ : a ∣ v * a.natAbs := (Int.dvd_natAbs.mpr dvd_rfl).mul_left v
    refine ⟨t, ?_⟩
    rw [ht, zpow_add, mul_comm u, zpow_mul g n, zpow_natCast, ← ho, pow_orderOf_eq_one, one_zpow,
      one_mul, zpow_mul]

/-- Atom `grp.foundations.subgroup-lattice-of-cyclic.proof-pull-back-to-the-integers`.
The matching with the subgroups of the integers that contain `nℤ` is an order isomorphism.
Containment, intersections and joins are read off there. -/
theorem lattice_by_pulling_back (g : G) (hg : ∀ x, x ∈ zpowers g) (n : ℕ) (hn : 0 < n)
    (ho : orderOf g = n) : CyclicLattice g n := by
  let μ := matching g hg n ho
  have hμ : ∀ H, (μ H).1 = exponents g H := fun _ => rfl
  -- indexing by exponent: `c ↦ cℤ ↦ ⟨g ^ c⟩`
  let ψ : DivisorsOf n ≃o (Subgroup G)ᵒᵈ := (divisorsIso n).trans μ.symm.dual
  have hψ : ∀ c, OrderDual.ofDual (ψ c) = zpowers (g ^ c.val) :=
    fun c => pushforward_multiples g c.val
  have hcard : ∀ c, Nat.card (OrderDual.ofDual (ψ c) : Subgroup G) = (codivisor c).val := by
    intro c
    rw [hψ]
    exact card_zpowers_divisor hn ho c.dvd
  have hsurj : ∀ A : Subgroup G, ∃ c, OrderDual.ofDual (ψ c) = A :=
    fun A => (ψ.surjective (OrderDual.toDual A)).imp fun _ h => congrArg OrderDual.ofDual h
  -- part 1
  have part1 : ∀ a b : ℤ, zpowers (g ^ a) ≤ zpowers (g ^ b) ↔ Int.gcd n b ∣ Int.gcd n a := by
    intro a b
    rw [← multiples_le_iff, ← exponents_zpowers ho, ← exponents_zpowers ho]
    exact (μ.le_iff_le (x := zpowers (g ^ a)) (y := zpowers (g ^ b))).symm
  -- part 2, from the orders `n / c`
  have part2 : ∀ A B : Subgroup G, A ≤ B ↔ Nat.card A ∣ Nat.card B := by
    intro A B
    obtain ⟨a, rfl⟩ := hsurj A
    obtain ⟨b, rfl⟩ := hsurj B
    rw [hcard, hcard]
    exact (ψ.le_iff_le (x := b) (y := a)).trans ((codivisorIso hn).le_iff_le (x := b) (y := a)).symm
  -- indexing by order
  let φ : DivisorsOf n ≃o Subgroup G :=
    { toFun := fun d => OrderDual.ofDual (ψ (codivisor d))
      invFun := fun H => codivisor (ψ.symm (OrderDual.toDual H))
      left_inv := fun d => by simp [codivisor_codivisor hn]
      right_inv := fun H => by simp [codivisor_codivisor hn]
      map_rel_iff' := by
        intro c d
        exact (ψ.le_iff_le (x := codivisor d) (y := codivisor c)).trans
          ((codivisorIso hn).le_iff_le (x := c) (y := d)) }
  have hφ : ∀ d, φ d = OrderDual.ofDual (ψ (codivisor d)) := fun _ => rfl
  have hφc : ∀ d, Nat.card (φ d) = d.val := by
    intro d
    rw [hφ, hcard, codivisor_codivisor hn]
  have huniq : ∀ d, ∀ H : Subgroup G, Nat.card H = d.val → H = φ d := by
    intro d H hH
    apply le_antisymm
    · rw [part2, hH, hφc]
    · rw [part2, hH, hφc]
  -- part 4, exponents
  have hinf : ∀ a b : DivisorsOf n,
      OrderDual.ofDual (ψ a) ⊓ OrderDual.ofDual (ψ b) = OrderDual.ofDual (ψ (a ⊔ b)) := by
    intro a b
    have hexp : ∀ c, exponents g (OrderDual.ofDual (ψ c)) = multiples c.val := fun c =>
      congrArg Subtype.val (μ.apply_symm_apply (multiplesOver c))
    apply μ.injective
    apply Subtype.ext
    have hmeet : exponents g (OrderDual.ofDual (ψ a) ⊓ OrderDual.ofDual (ψ b)) =
        exponents g (OrderDual.ofDual (ψ a)) ⊓ exponents g (OrderDual.ofDual (ψ b)) := by
      ext k; rfl
    rw [hμ, hμ, hmeet, hexp, hexp, hexp]
    exact latticeOfZ.2.2.1 a.val b.val
  have hsup : ∀ a b : DivisorsOf n,
      OrderDual.ofDual (ψ a) ⊔ OrderDual.ofDual (ψ b) = OrderDual.ofDual (ψ (a ⊓ b)) := by
    intro a b
    have hZ : multiples a.val ⊔ multiples b.val = multiples (a ⊓ b).val :=
      (latticeOfZ.2.2.2.1 a.val b.val).1
    -- the join in the integers contains `nℤ`, so it is the join among the subgroups that do
    have hjoin : IsLUB {multiplesOver a, multiplesOver b} (multiplesOver (a ⊓ b)) := by
      constructor
      · rintro _ (rfl | rfl)
        · exact (le_sup_left.trans_eq hZ : multiples a.val ≤ multiples (a ⊓ b).val)
        · exact (le_sup_right.trans_eq hZ : multiples b.val ≤ multiples (a ⊓ b).val)
      · intro E hE
        exact (hZ.symm.trans_le (sup_le (hE (Set.mem_insert _ _))
          (hE (Set.mem_insert_of_mem _ rfl))) : multiples (a ⊓ b).val ≤ E.1)
    have hcarry : IsLUB {OrderDual.ofDual (ψ a), OrderDual.ofDual (ψ b)}
        (OrderDual.ofDual (ψ (a ⊓ b))) :=
      isGLB_transport μ.symm.dual (a := OrderDual.toDual (multiplesOver a))
        (b := OrderDual.toDual (multiplesOver b)) (c := OrderDual.toDual (multiplesOver (a ⊓ b)))
        hjoin
    exact isLUB_pair.unique hcarry
  refine ⟨part1, part2, ⟨φ, ψ, fun d => ⟨hφc d, huniq d⟩, fun c => ⟨hψ c, ?_⟩⟩, ?_, ?_, ?_⟩
  · rw [hφ, codivisor_codivisor hn]
  · intro A B
    obtain ⟨a, rfl⟩ := hsurj A
    obtain ⟨b, rfl⟩ := hsurj B
    rw [hinf, hsup, hcard, hcard, hcard, hcard]
    exact ⟨congrArg DivisorsOf.val (congrArg OrderDual.ofDual ((codivisorIso hn).map_sup a b)),
      congrArg DivisorsOf.val (congrArg OrderDual.ofDual ((codivisorIso hn).map_inf a b))⟩
  · intro a b ha hb
    have h1 := hinf ⟨a, ha⟩ ⟨b, hb⟩
    have h2 := hsup ⟨a, ha⟩ ⟨b, hb⟩
    rw [hψ, hψ, hψ] at h1 h2
    exact ⟨h1, h2⟩
  · intro a
    apply μ.injective
    apply Subtype.ext
    rw [hμ, hμ, exponents_zpowers ho, ← zpow_natCast, exponents_zpowers ho]
    congr 1
    exact (Nat.gcd_eq_right (by exact_mod_cast Int.gcd_dvd_left n a)).symm

end Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup
