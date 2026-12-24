import Arche.Lessons.Cosets.SubgroupProducts

set_option autoImplicit false

namespace Arche.Lessons.Cosets.ProductProblem19

/-!
Certificate for `x.grp.cosets.product-of-subgroups.19.solution`.

Part (a) computes `|HKL|` in `V₄`, `S₃` and `C₂³` for the cyclic subgroups of order two named in the
solution; part (b) deduces that no function of the seven numbers `|H|, |K|, |L|, |H ∩ K|, |H ∩ L|,
|K ∩ L|, |H ∩ K ∩ L|` gives `|HKL|`, because `V₄` and `C₂³` share the seven numbers and differ in
`|HKL|`, and evaluates the inclusion–exclusion candidate; part (c) applies the two-factor product
formula twice for subgroups that permute in pairs, and checks in `V₄` that `HK ∩ L = L` while the
pairwise intersections with `L` are trivial. The finite computations are done with `decide` on
`Finset`s, transported to the subgroups `zpowers a` by the bridge `zpowers a = {1, a}` for `a² = 1`.
-/

open Subgroup
open scoped Pointwise
open Arche.Lessons.Cosets.SubgroupProducts

/-! ### Bridge from `Finset` computations to subgroups -/

/-- An element of order dividing two generates the two-element set `{1, a}`. -/
theorem zpowersOfInvolution {G : Type*} [Group G] [DecidableEq G] (a : G) (sq : a * a = 1) :
    (zpowers a : Set G) = ↑({1, a} : Finset G) := by
  ext x
  simp only [SetLike.mem_coe, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have two : a ^ (2 : ℤ) = 1 := by rw [zpow_two, sq]
    have split : a ^ k = a ^ (k % 2) := by
      conv_lhs => rw [← Int.emod_add_ediv_mul k 2]
      rw [zpow_add, mul_comm (k / 2) 2, zpow_mul, two, one_zpow, mul_one]
    change a ^ k = 1 ∨ a ^ k = a
    rw [split]
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [h] <;> simp
  · rintro (h | h) <;> rw [h]
    · exact (zpowers a).one_mem
    · exact mem_zpowers a

/-- The order of a subgroup is the size of a `Finset` with the same elements. -/
theorem cardOfFinset {G : Type*} [Group G] (H : Subgroup G) (s : Finset G)
    (eq : (H : Set G) = ↑s) : Nat.card H = s.card := by
  change Nat.card ↥(H : Set G) = s.card
  rw [eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The product set of three subgroups is the product of `Finset`s with the same elements. -/
theorem tripleProductOfFinsets {G : Type*} [Group G] [DecidableEq G] (H K L : Subgroup G)
    (s t u : Finset G) (hs : (H : Set G) = ↑s) (ht : (K : Set G) = ↑t) (hu : (L : Set G) = ↑u) :
    ((H : Set G) * (K : Set G) * (L : Set G)).ncard = (s * t * u).card := by
  rw [hs, ht, hu, ← Finset.coe_mul, ← Finset.coe_mul, Set.ncard_coe_finset]

/-- The seven numbers and `|HKL|` for three subgroups whose elements are given by `Finset`s. -/
theorem dataOfFinsets {G : Type*} [Group G] [DecidableEq G] (H K L : Subgroup G)
    (s t u : Finset G) (hs : (H : Set G) = ↑s) (ht : (K : Set G) = ↑t) (hu : (L : Set G) = ↑u) :
    Nat.card H = s.card ∧ Nat.card K = t.card ∧ Nat.card L = u.card ∧
    Nat.card (H ⊓ K : Subgroup G) = (s ∩ t).card ∧ Nat.card (H ⊓ L : Subgroup G) = (s ∩ u).card ∧
    Nat.card (K ⊓ L : Subgroup G) = (t ∩ u).card ∧
    Nat.card (H ⊓ K ⊓ L : Subgroup G) = (s ∩ t ∩ u).card ∧
    ((H : Set G) * (K : Set G) * (L : Set G)).ncard = (s * t * u).card := by
  refine ⟨cardOfFinset H s hs, cardOfFinset K t ht, cardOfFinset L u hu, ?_, ?_, ?_, ?_,
    tripleProductOfFinsets H K L s t u hs ht hu⟩ <;>
  · apply cardOfFinset
    simp only [coe_inf, hs, ht, hu, Finset.coe_inter]

/-! ### The three groups and their subgroups -/

/-- `V₄`. -/
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
/-- `S₃`. -/
abbrev S3 := Equiv.Perm (Fin 3)
/-- `C₂ × C₂ × C₂`. -/
abbrev C222 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- In `V₄`: `a`, `b`, and `ab`. -/
def v4a : V4 := Multiplicative.ofAdd (1, 0)
def v4b : V4 := Multiplicative.ofAdd (0, 1)
def v4ab : V4 := Multiplicative.ofAdd (1, 1)
/-- In `S₃`: the transpositions `(1 2)`, `(1 3)`, `(2 3)`. -/
def s3a : S3 := Equiv.swap 0 1
def s3b : S3 := Equiv.swap 0 2
def s3c : S3 := Equiv.swap 1 2
/-- In `C₂³`: the three standard generators. -/
def c2a : C222 := Multiplicative.ofAdd (1, 0, 0)
def c2b : C222 := Multiplicative.ofAdd (0, 1, 0)
def c2c : C222 := Multiplicative.ofAdd (0, 0, 1)

/-- In `V₄`, `ab` is the product of `a` and `b`. -/
theorem v4ab_eq : v4ab = v4a * v4b := by decide

/-- The seven numbers and `|HKL|` for `H = ⟨x⟩`, `K = ⟨y⟩`, `L = ⟨z⟩` with `x² = y² = z² = 1`. -/
theorem involutionData {G : Type*} [Group G] [DecidableEq G] (x y z : G)
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1) :
    let H := zpowers x; let K := zpowers y; let L := zpowers z
    Nat.card H = ({1, x} : Finset G).card ∧ Nat.card K = ({1, y} : Finset G).card ∧
    Nat.card L = ({1, z} : Finset G).card ∧
    Nat.card (H ⊓ K : Subgroup G) = (({1, x} : Finset G) ∩ {1, y}).card ∧
    Nat.card (H ⊓ L : Subgroup G) = (({1, x} : Finset G) ∩ {1, z}).card ∧
    Nat.card (K ⊓ L : Subgroup G) = (({1, y} : Finset G) ∩ {1, z}).card ∧
    Nat.card (H ⊓ K ⊓ L : Subgroup G) = (({1, x} : Finset G) ∩ {1, y} ∩ {1, z}).card ∧
    ((H : Set G) * (K : Set G) * (L : Set G)).ncard =
      (({1, x} : Finset G) * {1, y} * {1, z}).card :=
  dataOfFinsets _ _ _ _ _ _ (zpowersOfInvolution x hx) (zpowersOfInvolution y hy)
    (zpowersOfInvolution z hz)

/-- The statement of part (a) for one example: the three subgroups have order `2`, every
intersection of two or three is trivial (order `1`), and `|HKL| = n`. -/
def ExampleData {G : Type*} [Group G] (H K L : Subgroup G) (n : ℕ) : Prop :=
  Nat.card H = 2 ∧ Nat.card K = 2 ∧ Nat.card L = 2 ∧
  Nat.card (H ⊓ K : Subgroup G) = 1 ∧ Nat.card (H ⊓ L : Subgroup G) = 1 ∧
  Nat.card (K ⊓ L : Subgroup G) = 1 ∧ Nat.card (H ⊓ K ⊓ L : Subgroup G) = 1 ∧
  ((H : Set G) * (K : Set G) * (L : Set G)).ncard = n

/-- Bridge: the `Finset` computations give `ExampleData` for the generated subgroups. -/
theorem exampleDataOfInvolutions {G : Type*} [Group G] [DecidableEq G] (x y z : G) (n : ℕ)
    (hx : x * x = 1) (hy : y * y = 1) (hz : z * z = 1)
    (c1 : ({1, x} : Finset G).card = 2) (c2 : ({1, y} : Finset G).card = 2)
    (c3 : ({1, z} : Finset G).card = 2) (i1 : (({1, x} : Finset G) ∩ {1, y}).card = 1)
    (i2 : (({1, x} : Finset G) ∩ {1, z}).card = 1) (i3 : (({1, y} : Finset G) ∩ {1, z}).card = 1)
    (i4 : (({1, x} : Finset G) ∩ {1, y} ∩ {1, z}).card = 1)
    (p : (({1, x} : Finset G) * {1, y} * {1, z}).card = n) :
    ExampleData (zpowers x) (zpowers y) (zpowers z) n := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := involutionData x y z hx hy hz
  exact ⟨d1.trans c1, d2.trans c2, d3.trans c3, d4.trans i1, d5.trans i2, d6.trans i3,
    d7.trans i4, d8.trans p⟩

/-- Part (a), `V₄`: with `H = ⟨a⟩`, `K = ⟨b⟩`, `L = ⟨ab⟩`, `|HKL| = 4`. The product count is
the existing `exerciseThreeProductSizes`. -/
theorem partAKlein : ExampleData (zpowers v4a) (zpowers v4b) (zpowers v4ab) 4 :=
  exampleDataOfInvolutions _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) exerciseThreeProductSizes.1

/-- Part (a), `S₃`: with `H = ⟨(1 2)⟩`, `K = ⟨(1 3)⟩`, `L = ⟨(2 3)⟩`, `|HKL| = 6`. -/
theorem partASymmetric : ExampleData (zpowers s3a) (zpowers s3b) (zpowers s3c) 6 :=
  exampleDataOfInvolutions _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) exerciseThreeProductSizes.2.1

/-- Part (a), `S₃`: `HKL` is all of `S₃`. -/
theorem partASymmetricAll :
    (zpowers s3a : Set S3) * (zpowers s3b : Set S3) * (zpowers s3c : Set S3) = Set.univ := by
  rw [zpowersOfInvolution s3a (by decide), zpowersOfInvolution s3b (by decide),
    zpowersOfInvolution s3c (by decide), ← Finset.coe_mul, ← Finset.coe_mul,
    ← Finset.coe_univ]
  congr 1
  decide

/-- Part (a), `C₂³`: with the three standard generators, `|HKL| = 8`. -/
theorem partACube : ExampleData (zpowers c2a) (zpowers c2b) (zpowers c2c) 8 :=
  exampleDataOfInvolutions _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) exerciseThreeProductSizes.2.2

/-- Part (b): no function of the seven numbers gives `|HKL|` for all finite groups. The `V₄` and
`C₂³` examples of part (a) have the same seven numbers and different `|HKL|`. -/
theorem partBNoFormula :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
      ∀ (G : Type) [Group G] [Finite G] (H K L : Subgroup G),
        ((H : Set G) * (K : Set G) * (L : Set G)).ncard =
          f (Nat.card H) (Nat.card K) (Nat.card L) (Nat.card (H ⊓ K : Subgroup G))
            (Nat.card (H ⊓ L : Subgroup G)) (Nat.card (K ⊓ L : Subgroup G))
            (Nat.card (H ⊓ K ⊓ L : Subgroup G)) := by
  rintro ⟨f, hf⟩
  have v := hf V4 (zpowers v4a) (zpowers v4b) (zpowers v4ab)
  have c := hf C222 (zpowers c2a) (zpowers c2b) (zpowers c2c)
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := partAKlein
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := partACube
  rw [v1, v2, v3, v4, v5, v6, v7, v8] at v
  rw [c1, c2, c3, c4, c5, c6, c7, c8] at c
  omega

/-- The inclusion–exclusion candidate `|H||K||L| · |H ∩ K ∩ L| / (|H ∩ K||H ∩ L||K ∩ L|)`. -/
noncomputable def candidate {G : Type*} [Group G] (H K L : Subgroup G) : ℕ :=
  Nat.card H * Nat.card K * Nat.card L * Nat.card (H ⊓ K ⊓ L : Subgroup G) /
    (Nat.card (H ⊓ K : Subgroup G) * Nat.card (H ⊓ L : Subgroup G) *
      Nat.card (K ⊓ L : Subgroup G))

/-- With the seven numbers `2, 2, 2, 1, 1, 1, 1`, the candidate is `8`. -/
theorem candidateOfData {G : Type*} [Group G] (H K L : Subgroup G) (n : ℕ)
    (d : ExampleData H K L n) : candidate H K L = 8 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, _⟩ := d
  unfold candidate
  rw [d1, d2, d3, d4, d5, d6, d7]

/-- Remark in part (b): the candidate gives `8` in all three examples, so it is right only for
`C₂³`. -/
theorem partBCandidate :
    candidate (zpowers v4a) (zpowers v4b) (zpowers v4ab) = 8 ∧
    candidate (zpowers s3a) (zpowers s3b) (zpowers s3c) = 8 ∧
    candidate (zpowers c2a) (zpowers c2b) (zpowers c2c) = 8 ∧
    ((zpowers v4a : Set V4) * (zpowers v4b : Set V4) * (zpowers v4ab : Set V4)).ncard ≠
      candidate (zpowers v4a) (zpowers v4b) (zpowers v4ab) ∧
    ((zpowers s3a : Set S3) * (zpowers s3b : Set S3) * (zpowers s3c : Set S3)).ncard ≠
      candidate (zpowers s3a) (zpowers s3b) (zpowers s3c) ∧
    ((zpowers c2a : Set C222) * (zpowers c2b : Set C222) * (zpowers c2c : Set C222)).ncard =
      candidate (zpowers c2a) (zpowers c2b) (zpowers c2c) := by
  have v := candidateOfData _ _ _ _ partAKlein
  have s := candidateOfData _ _ _ _ partASymmetric
  have c := candidateOfData _ _ _ _ partACube
  refine ⟨v, s, c, ?_, ?_, ?_⟩
  · rw [v, partAKlein.2.2.2.2.2.2.2]; decide
  · rw [s, partASymmetric.2.2.2.2.2.2.2]; decide
  · rw [c, partACube.2.2.2.2.2.2.2]

/-- Part (c): for subgroups of a finite group that permute in pairs,
`|HKL| = |H||K||L| / (|H ∩ K| · |HK ∩ L|)`, where `HK = H ⊔ K`. This is the existing
`exercisePermutingThreeProductFormula`, which applies the product formula to `H, K` and then to
`HK, L`. -/
theorem partCFormula (G : Type) [Group G] [Finite G] (H K L : Subgroup G)
    (hk : (H : Set G) * K = (K : Set G) * H)
    (hl : (H : Set G) * L = (L : Set G) * H)
    (kl : (K : Set G) * L = (L : Set G) * K) :
    ((H : Set G) * (K : Set G) * (L : Set G)).ncard =
      Nat.card H * Nat.card K * Nat.card L /
        (Nat.card (H ⊓ K : Subgroup G) * Nat.card ((H ⊔ K) ⊓ L : Subgroup G)) :=
  exercisePermutingThreeProductFormula H K L hk hl kl

/-- Part (c), the `V₄` example: `HK ∩ L = L` although `H ∩ L` and `K ∩ L` are trivial. -/
theorem partCKlein :
    (zpowers v4a ⊔ zpowers v4b) ⊓ zpowers v4ab = zpowers v4ab ∧
    zpowers v4a ⊓ zpowers v4ab = ⊥ ∧ zpowers v4b ⊓ zpowers v4ab = ⊥ := by
  obtain ⟨_, _, _, _, d5, d6, _, _⟩ := partAKlein
  refine ⟨inf_eq_right.mpr ?_, card_eq_one.mp d5, card_eq_one.mp d6⟩
  rw [zpowers_le, v4ab_eq]
  exact mul_mem_sup (mem_zpowers _) (mem_zpowers _)

/-- The number of triples `(h, k, l) ∈ H × K × L` with `h * k * l = g`. -/
noncomputable def fibre {G : Type*} [Group G] (H K L : Subgroup G) (g : G) : ℕ :=
  Set.ncard {t : G × G × G | t.1 ∈ H ∧ t.2.1 ∈ K ∧ t.2.2 ∈ L ∧ t.1 * t.2.1 * t.2.2 = g}

/-- Remark: in `S₃`, `(1 3 2) = (1 2)(1 3)` has two factorisations `hkl` and `(1 2)` has one. -/
theorem remarkUnequalFibres :
    fibre (zpowers s3a) (zpowers s3b) (zpowers s3c) (s3a * s3b) = 2 ∧
    fibre (zpowers s3a) (zpowers s3b) (zpowers s3c) s3a = 1 := by
  have mem (x y : S3) (h : x * x = 1) : y ∈ zpowers x ↔ y ∈ ({1, x} : Finset S3) := by
    rw [← SetLike.mem_coe, zpowersOfInvolution x h, Finset.mem_coe]
  have bridge (g : S3) : fibre (zpowers s3a) (zpowers s3b) (zpowers s3c) g =
      (Finset.univ.filter fun t : S3 × S3 × S3 =>
        t.1 ∈ ({1, s3a} : Finset S3) ∧ t.2.1 ∈ ({1, s3b} : Finset S3) ∧
          t.2.2 ∈ ({1, s3c} : Finset S3) ∧ t.1 * t.2.1 * t.2.2 = g).card := by
    rw [fibre, ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
      mem s3a _ (by decide), mem s3b _ (by decide), mem s3c _ (by decide)]
  rw [bridge, bridge]
  decide

/-- The remark's permutation: `(1 2)(1 3) = (1 3 2)`, read right to left; zero-based, it sends
`0 ↦ 2 ↦ 1 ↦ 0`. -/
theorem s3ab_eq : (s3a * s3b) 0 = 2 ∧ (s3a * s3b) 2 = 1 ∧ (s3a * s3b) 1 = 0 := by
  decide

/-- Exercise 19: parts (a), (b), (c) and the closing remark. -/
theorem solution :
    -- (a)
    ExampleData (zpowers v4a) (zpowers v4b) (zpowers v4ab) 4 ∧
    ExampleData (zpowers s3a) (zpowers s3b) (zpowers s3c) 6 ∧
    (zpowers s3a : Set S3) * (zpowers s3b : Set S3) * (zpowers s3c : Set S3) = Set.univ ∧
    ExampleData (zpowers c2a) (zpowers c2b) (zpowers c2c) 8 ∧
    -- (b)
    (¬ ∃ f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ,
      ∀ (G : Type) [Group G] [Finite G] (H K L : Subgroup G),
        ((H : Set G) * (K : Set G) * (L : Set G)).ncard =
          f (Nat.card H) (Nat.card K) (Nat.card L) (Nat.card (H ⊓ K : Subgroup G))
            (Nat.card (H ⊓ L : Subgroup G)) (Nat.card (K ⊓ L : Subgroup G))
            (Nat.card (H ⊓ K ⊓ L : Subgroup G))) ∧
    (candidate (zpowers v4a) (zpowers v4b) (zpowers v4ab) = 8 ∧
      candidate (zpowers s3a) (zpowers s3b) (zpowers s3c) = 8 ∧
      candidate (zpowers c2a) (zpowers c2b) (zpowers c2c) = 8 ∧
      ((zpowers v4a : Set V4) * (zpowers v4b : Set V4) * (zpowers v4ab : Set V4)).ncard ≠
        candidate (zpowers v4a) (zpowers v4b) (zpowers v4ab) ∧
      ((zpowers s3a : Set S3) * (zpowers s3b : Set S3) * (zpowers s3c : Set S3)).ncard ≠
        candidate (zpowers s3a) (zpowers s3b) (zpowers s3c) ∧
      ((zpowers c2a : Set C222) * (zpowers c2b : Set C222) * (zpowers c2c : Set C222)).ncard =
        candidate (zpowers c2a) (zpowers c2b) (zpowers c2c)) ∧
    -- (c)
    (∀ (G : Type) [Group G] [Finite G] (H K L : Subgroup G),
      (H : Set G) * K = (K : Set G) * H → (H : Set G) * L = (L : Set G) * H →
      (K : Set G) * L = (L : Set G) * K →
      ((H : Set G) * (K : Set G) * (L : Set G)).ncard =
        Nat.card H * Nat.card K * Nat.card L /
          (Nat.card (H ⊓ K : Subgroup G) * Nat.card ((H ⊔ K) ⊓ L : Subgroup G))) ∧
    ((zpowers v4a ⊔ zpowers v4b) ⊓ zpowers v4ab = zpowers v4ab ∧
      zpowers v4a ⊓ zpowers v4ab = ⊥ ∧ zpowers v4b ⊓ zpowers v4ab = ⊥) ∧
    -- remark
    ((s3a * s3b) 0 = 2 ∧ (s3a * s3b) 2 = 1 ∧ (s3a * s3b) 1 = 0) ∧
    (fibre (zpowers s3a) (zpowers s3b) (zpowers s3c) (s3a * s3b) = 2 ∧
      fibre (zpowers s3a) (zpowers s3b) (zpowers s3c) s3a = 1) :=
  ⟨partAKlein, partASymmetric, partASymmetricAll, partACube, partBNoFormula, partBCandidate,
    fun G _ _ H K L hk hl kl => partCFormula G H K L hk hl kl, partCKlein, s3ab_eq,
    remarkUnequalFibres⟩

end Arche.Lessons.Cosets.ProductProblem19
