import Mathlib
import Arche.Lessons.PGroups.Order16WithoutElementOfOrder8

/-!
grp.pgroups.order-16-without-element-of-order-8.proof-by-three-squares.

The non-abelian groups of order 16 with no element of order 8, by their centre, their one commutator
`z` different from the identity, and the squares of the three nontrivial classes modulo the centre.
The models, the abelian subgroup of order 8 and the table of the centres come from earlier certificates.
-/

namespace Arche.Lessons.PGroups.ThreeSquares

open Subgroup Order16Models Order16Invariants Order16WithoutElementOfOrder8
open scoped IsMulCommutative

/-! ### Step 1: the centre has four elements -/

section Centre

variable {D : Type} [CommGroup D] [Finite D]

/-- An automorphism with `τ² = 1` of a noncyclic abelian group of order 8 does not have exactly two
fixed elements. -/
theorem fixedNotTwo (card : Nat.card D = 8)
    (shape : (∀ x : D, x ^ 2 = 1) ∨ ∃ a b : D, Basis42 a b)
    (τ : MulAut D) (twice : ∀ x, τ (τ x) = x) (F : Subgroup D) (hF : ∀ x, x ∈ F ↔ τ x = x) :
    Nat.card F ≠ 2 := by
  intro two
  rcases shape with sq | ⟨a, b, B⟩
  · -- the homomorphism `δ(a) = τ(a) a`
    let δ : D →* D := τ.toMonoidHom * MonoidHom.id D
    have hδ (x : D) : δ x = τ x * x := rfl
    have ker : δ.ker = F := by
      ext x
      rw [MonoidHom.mem_ker, hδ, hF, mul_eq_one_iff_eq_inv,
        inv_eq_of_mul_eq_one_right ((pow_two x).symm.trans (sq x))]
    have range : δ.range ≤ F := by
      rintro _ ⟨x, rfl⟩
      rw [hF, hδ, map_mul, twice, mul_comm]
    have h := δ.ker.index_mul_card
    rw [index_ker, ker, two, card] at h
    have := card_le_of_le range
    omega
  · -- `F` is `{e, a²}`, so there is no further fixed element
    have fs : τ (a ^ 2) = a ^ 2 := by
      rcases B.words (τ a) with h | h
      · exact (B.nontriv (τ.injective (by rw [map_pow, h.2, map_one]))).elim
      · rw [map_pow, h.2]
    have none : ∀ f, τ f = f → f = 1 ∨ f = a ^ 2 := by
      intro f hf
      by_contra! h
      have sub : ({1, a ^ 2, f} : Set D) ⊆ F := by
        rintro x (rfl | rfl | rfl)
        · exact F.one_mem
        · exact (hF _).mpr fs
        · exact (hF _).mpr hf
      have three : ({1, a ^ 2, f} : Set D).ncard = 3 :=
        Set.ncard_eq_three.mpr ⟨1, a ^ 2, f, B.nontriv.symm, h.1.symm, h.2.symm, rfl⟩
      have := Set.ncard_le_ncard sub
      rw [three] at this
      change 3 ≤ Nat.card F at this
      omega
    have bb : b * b = 1 := (pow_two b).symm.trans B.bit
    have ab : a * b ≠ 1 := fun h => B.out (by
      rw [show b = a⁻¹ from (inv_eq_of_mul_eq_one_right h).symm]
      exact inv_mem (mem_zpowers a))
    have b1 := B.bne
    have b2 : b ≠ a ^ 2 := fun h => B.out (h ▸ pow_mem (mem_zpowers a) 2)
    have a1 : a ≠ 1 := fun h => B.nontriv (by rw [h, one_pow])
    have fix : ∀ x, x ^ 2 = a ^ 2 → τ x ≠ x := by
      intro x hx h
      rcases none x h with rfl | rfl
      · exact B.nontriv (by rw [← hx, one_pow])
      · exact B.nontriv (by rw [← hx, B.square])
    have ac2 : (a * b) ^ 2 = a ^ 2 := by rw [mul_pow, B.bit, mul_one]
    -- a fixed element of order 2 other than `a²`
    have done : ∀ f, τ f = f → f = b ∨ f = a ^ 2 * b → False := by
      rintro f hf (rfl | rfl)
      · exact (none _ hf).elim b1 b2
      · rcases none _ hf with h | h
        · have : b = a ^ 2 := by
            rw [← inv_eq_of_mul_eq_one_right h]
            exact inv_eq_of_mul_eq_one_right ((pow_two _).symm.trans B.square)
          exact b2 this
        · exact b1 (mul_left_cancel (h.trans (mul_one _).symm))
    have order4 : ∀ x, x ^ 2 = a ^ 2 → (τ x) ^ 2 = a ^ 2 := by
      intro x hx; rw [← map_pow, hx, fs]
    have four (x : D) (hx : x ^ 2 = a ^ 2) : x = a ∨ x = a⁻¹ ∨ x = a * b ∨ x = a⁻¹ * b := by
      rcases B.words x with h | h
      · exact (B.nontriv (hx.symm.trans h.2)).elim
      · exact h.1
    rcases four _ (order4 a rfl) with h | h | h | h
    · exact fix a rfl h
    · -- `τ(a) = a⁻¹`; then `τ(c) = c⁻¹` for `c = ab`, and `ac` is fixed
      have hi : τ a⁻¹ = a := by rw [map_inv, h, inv_inv]
      have hc : τ (a * b) = a⁻¹ * b := by
        rcases four _ (order4 _ ac2) with k | k | k | k
        · have := τ.injective (k.trans hi.symm)
          have : b = a⁻¹ * a⁻¹ :=
            (inv_mul_cancel_left a b).symm.trans (congrArg (a⁻¹ * ·) this)
          exact (B.out (this ▸ mul_mem (inv_mem (mem_zpowers a)) (inv_mem (mem_zpowers a)))).elim
        · exact (b1 (mul_left_cancel ((τ.injective (k.trans h.symm)).trans (mul_one a).symm))).elim
        · exact (fix _ ac2 k).elim
        · exact k
      have hb : τ b = b := by
        rw [map_mul, h] at hc
        exact mul_left_cancel hc
      exact done (a * (a * b)) (by
        rw [map_mul, h, hc, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_two, inv_pow]
        rw [inv_eq_of_mul_eq_one_right ((pow_two _).symm.trans B.square)])
        (Or.inr (by rw [← mul_assoc, ← pow_two]))
    · -- `τ(a) = c`; then `a τ(a)` is fixed
      exact done (a * τ a) (by rw [map_mul, twice, mul_comm])
        (Or.inr (by rw [h, ← mul_assoc, ← pow_two]))
    · exact done (a * τ a) (by rw [map_mul, twice, mul_comm])
        (Or.inl (by rw [h, mul_inv_cancel_left]))

end Centre

variable {G H : Type} [Group G] [Group H]

/-- Step 1. The centre has order 4. -/
theorem centreFour [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    (no8 : ∀ x : G, orderOf x ≠ 8) : Nat.card (center G) = 4 := by
  obtain ⟨A, card, idx, normal, comm⟩ := orderFourthAbelian size
  have shape := abelianEight (D := A) card (fun x => by rw [← orderOf_coe]; exact no8 x)
  obtain ⟨t, ht⟩ := outside (K := A) (by rw [card, size]; decide)
  obtain ⟨τ, s, o⟩ := outsideElement idx ht
  have le : center G ≤ A := by
    intro c hc
    by_contra out
    obtain ⟨τ', s', o'⟩ := outsideElement idx out
    obtain ⟨x, hx⟩ := o'.moves nc
    refine hx (Subtype.ext ?_)
    rw [← o'.act]
    exact fixed.mpr (mem_center_iff.mp hc x).symm
  have key (x : A) : (x : G) ∈ center G ↔ τ x = x := by
    constructor
    · intro h
      apply Subtype.ext
      rw [← o.act]
      exact fixed.mpr (mem_center_iff.mp h t)
    · intro h
      rw [mem_center_iff]
      intro g
      rcases cosets o.idx o.out g with hg | ⟨y, hy, rfl⟩
      · exact (inside (⟨g, hg⟩ : A) x).eq
      · exact ((o.comm h).mul_left (inside (⟨y, hy⟩ : A) x)).eq
  let F := (center G).subgroupOf A
  have cF : Nat.card F = Nat.card (center G) := Nat.card_congr (subgroupOfEquivOfLe le).toEquiv
  have hF (x : A) : x ∈ F ↔ τ x = x := by rw [← key]; exact mem_subgroupOf
  have not2 := fixedNotTwo card shape τ o.twice F hF
  have not8 : Nat.card F ≠ 8 := by
    intro h
    obtain ⟨x, hx⟩ := o.moves nc
    have top : F = ⊤ := eq_top_of_card_eq F (h.trans card.symm)
    exact hx ((hF x).mp (top ▸ mem_top x))
  have not1 : Nat.card (center G) ≠ 1 := by
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have := (IsPGroup.of_card (p := 2) (n := 4) size).center_nontrivial
    exact (Finite.one_lt_card (α := center G)).ne'
  have dvd := F.card_subgroup_dvd_card
  rw [card] at dvd
  rw [← cF] at not1 ⊢
  have := Nat.le_of_dvd (by decide) dvd
  generalize Nat.card F = m at *
  interval_cases m <;> omega

/-! ### Step 2: the centre and three of its elements determine the group -/

/-- `x` and `y` represent two different nontrivial classes modulo a centre of order 4, their squares
are `p` and `q`, and their commutator is `z ≠ 1`. -/
structure Data (x y : G) (p q z : center G) : Prop where
  size : Nat.card G = 16
  four : Nat.card (center G) = 4
  sx : x * x = p
  sy : y * y = q
  comm : x * y = z * (y * x)
  ne : z ≠ 1

theorem past (c : center G) (g : G) : g * (c : G) = c * g := mem_center_iff.mp c.property g

theorem past' (c : center G) (g h : G) : g * ((c : G) * h) = c * (g * h) := by
  rw [← mul_assoc, past, mul_assoc]

theorem collect (c d : center G) (h : G) : (c : G) * ((d : G) * h) = ((c * d : center G) : G) * h := by
  rw [coe_mul, mul_assoc]

theorem collect' (c d : center G) : (c : G) * (d : G) = ((c * d : center G) : G) := rfl

theorem Data.zz {x y : G} {p q z : center G} (d : Data x y p q z) : z * z = 1 := by
  -- from `x² y = y x²`
  have h : (p : G) * y = ((z * z : center G) : G) * (y * p) := by
    rw [← d.sx, mul_assoc, d.comm, past', ← mul_assoc x y x, d.comm, mul_assoc, collect, mul_assoc]
  rw [past p y] at h
  apply Subtype.ext
  exact (mul_eq_right.mp h.symm)

theorem Data.back {x y : G} {p q z : center G} (d : Data x y p q z) : y * x = z * (x * y) := by
  rw [d.comm, collect, d.zz, coe_one, one_mul]

/-- The normal form `c xⁱ yʲ`. -/
def form (x y : G) (r : center G × Fin 2 × Fin 2) : G :=
  r.1 * (x ^ r.2.1.val * y ^ r.2.2.val)

/-- Products of normal forms are computed from `p`, `q`, `z` and the multiplication in the centre. -/
def rule {Z : Type} [Group Z] (p q z : Z) (r s : Z × Fin 2 × Fin 2) : Z × Fin 2 × Fin 2 :=
  (r.1 * s.1 * p ^ (r.2.1.val * s.2.1.val) * q ^ (r.2.2.val * s.2.2.val) *
    z ^ (r.2.2.val * s.2.1.val), r.2.1 + s.2.1, r.2.2 + s.2.2)

theorem Data.mul {x y : G} {p q z : center G} (d : Data x y p q z)
    (r s : center G × Fin 2 × Fin 2) :
    form x y r * form x y s = form x y (rule p q z r s) := by
  obtain ⟨c, i, j⟩ := r
  obtain ⟨c', k, l⟩ := s
  have sx' (g : G) : x * (x * g) = p * g := by rw [← mul_assoc, d.sx]
  have back' (g : G) : y * (x * g) = z * (x * (y * g)) := by
    rw [← mul_assoc, d.back, mul_assoc, mul_assoc]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [form, rule] <;>
    simp only [mul_assoc, past' _ x, past' _ y, past _ x, past _ y, d.sx, d.sy, d.back, sx',
      back', collect, collect'] <;>
    simp only [mul_comm, mul_left_comm]

theorem Data.bijective {x y : G} {p q z : center G} (d : Data x y p q z) :
    Function.Bijective (form x y) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [d.size]; decide)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · -- the exponents are read off from the commutators with `y` and `x`
    have zn : (z : G) ≠ 1 := fun h => d.ne (Subtype.ext h)
    have sy' (g : G) : y * (y * g) = q * g := by rw [← mul_assoc, d.sy]
    have comm' (g : G) : x * (y * g) = z * (y * (x * g)) := by
      rw [← mul_assoc, d.comm, mul_assoc, mul_assoc]
    have ey (r) : form x y r * y = (z : G) ^ r.2.1.val * (y * form x y r) := by
      obtain ⟨c, i, j⟩ := r
      fin_cases i <;> fin_cases j <;> simp [form] <;>
        simp only [mul_assoc, past' _ y, past _ y, d.sy, d.comm, sy', collect, collect'] <;>
        simp only [mul_comm, mul_left_comm]
    have ex (r) : x * form x y r = (z : G) ^ r.2.2.val * (form x y r * x) := by
      obtain ⟨c, i, j⟩ := r
      fin_cases i <;> fin_cases j <;> simp [form] <;>
        simp only [mul_assoc, past' _ x, past _ x, past _ y, d.sx, d.comm, comm', collect, collect'] <;>
        simp only [mul_comm, mul_left_comm]
    have pw {i k : Fin 2} (h : (z : G) ^ i.val = (z : G) ^ k.val) : i = k := by
      fin_cases i <;> fin_cases k
      · rfl
      · exact (zn (by simpa using h.symm)).elim
      · exact (zn (by simpa using h)).elim
      · rfl
    intro r s h
    have h₁ := ey r
    have h₂ := ex r
    rw [h, ey s] at h₁
    rw [h, ex s] at h₂
    have i := pw (mul_right_cancel h₁)
    have j := pw (mul_right_cancel h₂)
    unfold form at h
    rw [i, j] at h
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) (Prod.ext i.symm j.symm)
  · rw [Nat.card_prod, Nat.card_prod, d.four, d.size, Nat.card_fin]

/-- Two groups with normal forms and corresponding product rules are isomorphic. -/
theorem sameRule {P Q K L : Type} [Mul K] [Mul L] (e : P ≃ Q) {f : P → K} {g : Q → L}
    (bf : Function.Bijective f) (bg : Function.Bijective g) (m : P → P → P) (m' : Q → Q → Q)
    (hf : ∀ r s, f r * f s = f (m r s)) (hg : ∀ r s, g r * g s = g (m' r s))
    (he : ∀ r s, e (m r s) = m' (e r) (e s)) : ∃ φ : K ≃* L, ∀ r, φ (f r) = g (e r) := by
  let φ : K ≃ L := (Equiv.ofBijective f bf).symm.trans (e.trans (Equiv.ofBijective g bg))
  have hφ (r) : φ (f r) = g (e r) := by
    change g (e ((Equiv.ofBijective f bf).symm (f r))) = _
    rw [Equiv.ofBijective_symm_apply_apply]
  refine ⟨⟨φ, fun a b => ?_⟩, hφ⟩
  obtain ⟨r, rfl⟩ := bf.2 a
  obtain ⟨s, rfl⟩ := bf.2 b
  change φ _ = φ _ * φ _
  rw [hf, hφ, hφ, hφ, hg, he]

/-- Step 2. The group is determined up to isomorphism by `Z` and the elements `x²`, `y²`, `z`. -/
theorem determined {x y : G} {p q z : center G} {x' y' : H} {p' q' z' : center H}
    (d : Data x y p q z) (d' : Data x' y' p' q' z') (e : center G ≃* center H)
    (hp : e p = p') (hq : e q = q') (hz : e z = z') : Nonempty (H ≃* G) := by
  obtain ⟨φ, -⟩ := sameRule (e.toEquiv.prodCongr (Equiv.refl _)) d.bijective d'.bijective
    (rule p q z) (rule p' q' z') d.mul d'.mul (fun r s => by
      subst hp hq hz
      simp [rule])
  exact ⟨φ.symm⟩

/-- The pair `(y, x)`. -/
theorem Data.swap {x y : G} {p q z : center G} (d : Data x y p q z) : Data y x q p z :=
  ⟨d.size, d.four, d.sy, d.sx, d.back, d.ne⟩

/-- `(xy)² = x² y² z`: the pair `(xy, x)`. -/
theorem Data.third {x y : G} {p q z : center G} (d : Data x y p q z) :
    Data (x * y) x (p * q * z) p z := by
  refine ⟨d.size, d.four, ?_, d.sx, ?_, d.ne⟩
  · rw [mul_assoc, ← mul_assoc y x y, d.back, mul_assoc, mul_assoc, d.sy, past', ← mul_assoc x x,
      d.sx, collect', collect']
    congr 1
    exact mul_comm _ _
  · rw [mul_assoc, d.back, past']

/-- Step 2, first part. Squares lie in the centre, and two elements that do not commute give data. -/
theorem someData [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    (four : Nat.card (center G) = 4) : ∃ (x y : G) (p q z : center G), Data x y p q z := by
  have cQ : Nat.card (G ⧸ center G) = 4 := by
    have := (center G).card_eq_card_quotient_mul_card_subgroup
    rw [size, four] at this
    omega
  have notCyclic : ¬ IsCyclic (G ⧸ center G) := fun cyc =>
    nc ((QuotientGroup.mk' (center G)).isMulCommutative_of_isCyclic_of_ker_le_center
      (by rw [QuotientGroup.ker_mk']))
  have sq (g : G ⧸ center G) : g ^ 2 = 1 := by
    by_contra h
    have h4 : g ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (cQ ▸ orderOf_dvd_natCard g)
    have o : orderOf g = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) h h4
    exact notCyclic (isCyclic_of_orderOf_eq_card g (o.trans cQ.symm))
  have square (g : G) : g * g ∈ center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ← pow_two]
    exact sq _
  have commutator (x y : G) : x * y * (y * x)⁻¹ ∈ center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul]
    exact (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_iff_pow_eq_one.mpr (sq g)) _ _).eq
  obtain ⟨x, y, h⟩ : ∃ x y : G, x * y ≠ y * x := by
    by_contra! h
    exact nc ⟨⟨h⟩⟩
  exact ⟨x, y, ⟨_, square x⟩, ⟨_, square y⟩, ⟨_, commutator x y⟩, size, four, rfl, rfl,
    (inv_mul_cancel_right _ _).symm, fun e => h (mul_inv_eq_one.mp (congrArg Subtype.val e))⟩

/-! ### Step 3: a cyclic centre -/

/-- Replace `x` by `xw` with `w` in the centre. -/
theorem Data.shift {x y : G} {p q z : center G} (d : Data x y p q z) (w : center G) :
    Data (x * w) y (p * (w * w)) q z := by
  refine ⟨d.size, d.four, ?_, d.sy, ?_, d.ne⟩
  · rw [past, mul_assoc, past', d.sx, collect, collect']
    congr 1
    exact mul_comm _ _
  · rw [past, mul_assoc, d.comm, past' w y x, past' w (z : G)]

/-- With a cyclic centre one may take `x² = y² = 1` and `z = w²`. -/
theorem cyclicForm {x y : G} {p q z w : center G} (d : Data x y p q z)
    (fourth : ∀ g : G, g ^ 4 = 1) (hw : orderOf w = 4) :
    ∃ x y : G, Data x y 1 1 (w * w) := by
  have : Finite (center G) := Nat.finite_of_card_ne_zero (by rw [d.four]; decide)
  have w4 : w ^ 4 = 1 := hw ▸ pow_orderOf_eq_one w
  have ww : w ^ 2 ≠ 1 := by
    rw [Ne, ← orderOf_dvd_iff_pow_eq_one, hw]; decide
  have two (c : center G) (hc : c * c = 1) : c = 1 ∨ c = w * w := by
    have mem : c ∈ zpowers w := by
      rw [eq_top_of_card_eq (zpowers w) (by rw [Nat.card_zpowers, hw, d.four])]; trivial
    obtain ⟨i, rfl⟩ := fourPowers hw mem
    fin_cases i
    · exact Or.inl (pow_zero w)
    · exact (ww (by rw [pow_two]; simpa using hc)).elim
    · exact Or.inr (pow_two w)
    · change w ^ 3 * w ^ 3 = 1 at hc
      rw [← pow_add, pow_eq_pow_mod 6 w4] at hc
      exact (ww hc).elim
  have www : w * w * (w * w) = 1 := by rw [← pow_two, ← pow_two, ← pow_mul]; exact w4
  have fix {x y : G} {p q z : center G} (d : Data x y p q z) : ∃ x', Data x' y 1 q z := by
    have hp : p * p = 1 := by
      apply Subtype.ext
      change (p : G) * p = 1
      rw [← d.sx, ← pow_two, ← pow_two, ← pow_mul]
      exact fourth x
    rcases two p hp with rfl | rfl
    · exact ⟨x, d⟩
    · exact ⟨_, www ▸ d.shift w⟩
  obtain ⟨x₁, d₁⟩ := fix d
  obtain ⟨y₁, d₂⟩ := fix d₁.swap
  exact ⟨x₁, y₁, (two z d.zz).resolve_left d.ne ▸ d₂.swap⟩

/-! ### Step 4: a Klein four-group as centre -/

section Klein

variable {Z Y : Type} [CommGroup Z] [CommGroup Y]

/-- In a Klein four-group with `z ≠ 1` and `u ≠ 1, z` the elements are `zⁱ uʲ`. -/
theorem kleinForm (four : Nat.card Z = 4) (sq : ∀ c : Z, c * c = 1) {z u : Z} (z1 : z ≠ 1)
    (u1 : u ≠ 1) (uz : u ≠ z) :
    Function.Bijective (fun r : Fin 2 × Fin 2 => z ^ r.1.val * u ^ r.2.val) := by
  have : Finite Z := Nat.finite_of_card_ne_zero (by rw [four]; decide)
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [four]⟩
  have ne : z * u ≠ 1 := fun h =>
    uz ((inv_eq_of_mul_eq_one_right h).symm.trans (inv_eq_of_mul_eq_one_right (sq z)))
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [eq_comm]

/-- An isomorphism of Klein four-groups can be prescribed on `z` and `u`. -/
theorem kleinIso (four : Nat.card Z = 4) (sq : ∀ c : Z, c * c = 1) {z u : Z} (z1 : z ≠ 1)
    (u1 : u ≠ 1) (uz : u ≠ z) (four' : Nat.card Y = 4) (sq' : ∀ c : Y, c * c = 1) {z' u' : Y}
    (z1' : z' ≠ 1) (u1' : u' ≠ 1) (uz' : u' ≠ z') : ∃ e : Z ≃* Y, e z = z' ∧ e u = u' := by
  have add {X : Type} [CommGroup X] (s : ∀ c : X, c * c = 1) (a b : X) (r t : Fin 2 × Fin 2) :
      a ^ r.1.val * b ^ r.2.val * (a ^ t.1.val * b ^ t.2.val) =
        a ^ (r + t).1.val * b ^ (r + t).2.val := by
    have one (c : X) (i j : Fin 2) : c ^ i.val * c ^ j.val = c ^ (i + j).val := by
      fin_cases i <;> fin_cases j <;> simp [s]
    rw [mul_mul_mul_comm, one, one]; rfl
  obtain ⟨e, he⟩ := sameRule (Equiv.refl _) (kleinForm four sq z1 u1 uz)
    (kleinForm four' sq' z1' u1' uz') (· + ·) (· + ·) (add sq z u) (add sq' z' u') fun _ _ => rfl
  exact ⟨e, by simpa using he (1, 0), by simpa using he (0, 1)⟩

end Klein

/-- Step 4. In a suitable naming of the classes the squares are those of one of the four lines
`z·1·1`, `z·z·z`, `z·u·u`, `u·1·uz`. The third square is `x² y² z`. -/
theorem fourLines {x y : G} {p q z : center G} (d : Data x y p q z)
    (sq : ∀ c : center G, c * c = 1) :
    ∃ (x y : G) (p q : center G), Data x y p q z ∧
      ((p = z ∧ q = 1) ∨ (p = z ∧ q = z) ∨ (p = z ∧ q ≠ 1 ∧ q ≠ z) ∨ (p ≠ 1 ∧ p ≠ z ∧ q = 1)) := by
  by_cases p1 : p = 1
  · by_cases q1 : q = 1
    · exact ⟨_, _, _, _, d.third, Or.inl ⟨by simp [p1, q1], p1⟩⟩
    by_cases qz : q = z
    · exact ⟨_, _, _, _, d.swap, Or.inl ⟨qz, p1⟩⟩
    · exact ⟨_, _, _, _, d.swap, Or.inr (Or.inr (Or.inr ⟨q1, qz, p1⟩))⟩
  by_cases pz : p = z
  · by_cases q1 : q = 1
    · exact ⟨_, _, _, _, d, Or.inl ⟨pz, q1⟩⟩
    by_cases qz : q = z
    · exact ⟨_, _, _, _, d, Or.inr (Or.inl ⟨pz, qz⟩)⟩
    · exact ⟨_, _, _, _, d, Or.inr (Or.inr (Or.inl ⟨pz, q1, qz⟩))⟩
  by_cases q1 : q = 1
  · exact ⟨_, _, _, _, d, Or.inr (Or.inr (Or.inr ⟨p1, pz, q1⟩))⟩
  by_cases qz : q = z
  · exact ⟨_, _, _, _, d.swap, Or.inr (Or.inr (Or.inl ⟨qz, p1, pz⟩))⟩
  -- both squares are `u` or `uz`
  obtain ⟨⟨i, j⟩, h⟩ := (kleinForm d.four sq d.ne p1 pz).2 q
  have cases : q = p ∨ q = z * p := by
    fin_cases i <;> fin_cases j <;> simp at h
    · exact (q1 h.symm).elim
    · exact Or.inl h.symm
    · exact (qz h.symm).elim
    · exact Or.inr h.symm
  rcases cases with h | h
  · exact ⟨_, _, _, _, d.third, Or.inr (Or.inr (Or.inl ⟨by rw [h, sq, one_mul], p1, pz⟩))⟩
  · refine ⟨_, _, _, _, d.third.swap, Or.inr (Or.inr (Or.inr ⟨p1, pz, ?_⟩))⟩
    rw [h, mul_left_comm, sq, mul_one, sq]

/-! ### Step 5: the five groups -/

/-- Read membership in the centre off the earlier table. -/
theorem memCentre {K : Type} [Group K] {S : Finset K} (h : (↑(center K) : Set K) = ↑S) (x : K) :
    x ∈ center K ↔ x ∈ S := by
  change x ∈ (↑(center K) : Set K) ↔ _
  rw [h]; rfl

def zD : center TimesD := ⟨TimesD.r ^ 2, (memCentre centerTimesD _).mpr (by decide +kernel)⟩
def zQ : center TimesQ := ⟨TimesQ.A ^ 2, (memCentre centerTimesQ _).mpr (by decide +kernel)⟩
def zB : center By4 := ⟨By4.a ^ 2, (memCentre centerBy4 _).mpr (by decide +kernel)⟩
def uB : center By4 := ⟨By4.b ^ 2, (memCentre centerBy4 _).mpr (by decide +kernel)⟩
def zS : center Shear := ⟨Shear.c, (memCentre centerShear _).mpr (by decide +kernel)⟩
def uS : center Shear := ⟨Shear.a ^ 2, (memCentre centerShear _).mpr (by decide +kernel)⟩
def wC : center Central := ⟨Central.w, (memCentre centerCentral _).mpr (by decide +kernel)⟩

/-- `C₂ × D₄`: `z = r²`, and the squares of `r`, `s` are `z`, `1`. -/
theorem dataD : Data TimesD.r TimesD.s zD 1 zD :=
  ⟨sizesTimesD.1, sizesTimesD.2.2, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd (congrArg Subtype.val h) (by decide +kernel)⟩

/-- `C₂ × Q₈`: `z = A²`, and the squares of `A`, `B` are `z`, `z`. -/
theorem dataQ : Data TimesQ.A TimesQ.B zQ zQ zQ :=
  ⟨sizesTimesQ.1, sizesTimesQ.2.2, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd (congrArg Subtype.val h) (by decide +kernel)⟩

/-- `C₄ ⋊ C₄`: `z = a²`, and the squares of `a`, `b` are `z`, `b²`. -/
theorem dataB : Data By4.a By4.b zB uB zB :=
  ⟨sizesBy4.1, sizesBy4.2.2, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd (congrArg Subtype.val h) (by decide +kernel)⟩

/-- `(C₄ × C₂) ⋊ C₂`: `z = c`, and the squares of `a`, `d` are `a²`, `1`. -/
theorem dataS : Data Shear.a Shear.d uS 1 zS :=
  ⟨sizesShear.1, sizesShear.2.2, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd (congrArg Subtype.val h) (by decide +kernel)⟩

/-- `C₄ ∘ D₄`: `z = w²`, and the squares of `x`, `y` are `1`, `1`. -/
theorem dataC : Data Central.x Central.y 1 1 (wC * wC) :=
  ⟨sizesCentral.1, sizesCentral.2.2, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd (congrArg Subtype.val h) (by decide +kernel)⟩

/-- Every element of the centre has the square 1. -/
def KleinCentre (K : Type) [Group K] : Prop := ∀ c : center K, c * c = 1

theorem kleinTest {K : Type} [Group K] {S : Finset K} (h : (↑(center K) : Set K) = ↑S)
    (test : ∀ x ∈ S, x * x = 1) : KleinCentre K := fun c =>
  Subtype.ext (test c ((memCentre h c).mp c.property))

theorem kleinD : KleinCentre TimesD := kleinTest centerTimesD (by decide +kernel)
theorem kleinQ : KleinCentre TimesQ := kleinTest centerTimesQ (by decide +kernel)
theorem kleinB : KleinCentre By4 := kleinTest centerBy4 (by decide +kernel)
theorem kleinS : KleinCentre Shear := kleinTest centerShear (by decide +kernel)

theorem notKleinC : ¬ KleinCentre Central := fun h =>
  absurd (congrArg Subtype.val (h wC)) (by decide +kernel)

/-- A third element of the centre beside `1` and `z`. -/
theorem another {Z : Type} [Group Z] (four : Nat.card Z = 4) (z : Z) : ∃ u : Z, u ≠ 1 ∧ u ≠ z := by
  by_contra! h
  have all : (Set.univ : Set Z) ⊆ {1, z} := fun u _ => by
    by_cases h1 : u = 1
    · exact Or.inl h1
    · exact Or.inr (h u h1)
  have := Set.ncard_le_ncard all
  have := Set.ncard_insert_le (1 : Z) {z}
  rw [Set.ncard_univ, four] at *
  rw [Set.ncard_singleton] at this
  omega

/-- Steps 1 to 5: the group is one of the five models. -/
theorem found [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    (no8 : ∀ x : G, orderOf x ≠ 8) : Found G := by
  have four := centreFour size nc no8
  obtain ⟨x, y, p, q, z, d⟩ := someData size nc four
  by_cases sq : KleinCentre G
  · obtain ⟨x, y, p, q, d, line⟩ := fourLines d sq
    rcases line with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, q1, qz⟩ | ⟨p1, pz, rfl⟩
    · obtain ⟨u, u1, uz⟩ := another four p
      obtain ⟨v, v1, vz⟩ := another dataD.four zD
      obtain ⟨e, ez, -⟩ := kleinIso four sq d.ne u1 uz dataD.four kleinD dataD.ne v1 vz
      exact ⟨.timesd, rfl, determined d dataD e ez (map_one e) ez⟩
    · obtain ⟨u, u1, uz⟩ := another four q
      obtain ⟨v, v1, vz⟩ := another dataQ.four zQ
      obtain ⟨e, ez, -⟩ := kleinIso four sq d.ne u1 uz dataQ.four kleinQ dataQ.ne v1 vz
      exact ⟨.timesq, rfl, determined d dataQ e ez ez ez⟩
    · obtain ⟨e, ez, eu⟩ := kleinIso four sq d.ne q1 qz dataB.four kleinB dataB.ne
        (u' := uB) (fun h => absurd (congrArg Subtype.val h) (by decide +kernel))
        (fun h => absurd (congrArg Subtype.val h) (by decide +kernel))
      exact ⟨.by4, rfl, determined d dataB e ez eu ez⟩
    · obtain ⟨e, ez, eu⟩ := kleinIso four sq d.ne p1 pz dataS.four kleinS dataS.ne
        (u' := uS) (fun h => absurd (congrArg Subtype.val h) (by decide +kernel))
        (fun h => absurd (congrArg Subtype.val h) (by decide +kernel))
      exact ⟨.shear, rfl, determined d dataS e eu (map_one e) ez⟩
  · -- the centre is cyclic
    have order {K : Type} [Group K] (k4 : Nat.card (center K) = 4) {w : center K}
        (hw : w * w ≠ 1) : orderOf w = 4 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by rwa [pow_one, pow_two])
        (orderOf_dvd_iff_pow_eq_one.mp
          ((orderOf_dvd_natCard w).trans (dvd_of_eq k4)))
    have fourth : ∀ g : G, g ^ 4 = 1 := by
      refine (classificationAndFourthPowers size).2.mp fun g => ⟨no8 g, fun h => ?_⟩
      apply no8 (g ^ 2)
      rw [orderOf_pow, h]
      decide
    unfold KleinCentre at sq
    push Not at sq
    obtain ⟨w, hw⟩ := sq
    have ow := order four hw
    have oC := order dataC.four (w := wC) dataC.ne
    obtain ⟨x, y, d⟩ := cyclicForm d fourth ow
    have gen {K : Type} [Group K] (k4 : Nat.card (center K) = 4) {w : center K}
        (hw : orderOf w = 4) (c : center K) : c ∈ zpowers w := by
      have : Finite (center K) := Nat.finite_of_card_ne_zero (by rw [k4]; decide)
      rw [eq_top_of_card_eq (zpowers w) (by rw [Nat.card_zpowers, hw, k4])]; trivial
    let e := mulEquivOfOrderOfEq (gen four ow) (gen dataC.four oC) (ow.trans oC.symm)
    have ew : e w = wC := mulEquivOfOrderOfEq_apply_gen _ _ _
    exact ⟨.central, rfl, determined d dataC e (map_one e) (map_one e) 
      ((map_mul e w w).trans (congrArg₂ (· * ·) ew ew))⟩

/-! ### Step 5: no two are isomorphic -/

/-- The number of elements outside the centre with the square 1: four for each class with the
square `e`. -/
noncomputable def ones (K : Type) [Group K] : ℕ :=
  Nat.card {x : K // x ∉ center K ∧ x * x = 1}

/-- The number of elements outside the centre whose square is a commutator other than 1: four for
each class with the square `z`. -/
noncomputable def commutators (K : Type) [Group K] : ℕ :=
  Nat.card {x : K // x ∉ center K ∧ x * x ≠ 1 ∧ ∃ a b : K, x * x * (b * a) = a * b}

theorem centreIff (e : G ≃* H) (x : G) : e x ∈ center H ↔ x ∈ center G := by
  rw [mem_center_iff, mem_center_iff, e.surjective.forall]
  exact forall_congr' fun g => by rw [← map_mul, ← map_mul, e.injective.eq_iff]

theorem kleinIff (e : G ≃* H) (h : KleinCentre G) : KleinCentre H := by
  intro c
  obtain ⟨x, hx⟩ := e.surjective c
  have hc : x ∈ center G := (centreIff e x).mp (hx ▸ c.property)
  apply Subtype.ext
  change (c : H) * c = 1
  rw [← hx, ← map_mul, show x * x = 1 from congrArg Subtype.val (h ⟨x, hc⟩), map_one]

theorem onesEq (e : G ≃* H) : ones G = ones H :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change _ ↔ e x ∉ center H ∧ e x * e x = 1
    rw [centreIff, ← map_mul, map_eq_one_iff e e.injective])

theorem commutatorsEq (e : G ≃* H) : commutators G = commutators H :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change _ ↔ e x ∉ center H ∧ e x * e x ≠ 1 ∧ ∃ a b : H, e x * e x * (b * a) = a * b
    simp only [centreIff, e.surjective.exists, ← map_mul, e.injective.eq_iff, Ne,
      map_eq_one_iff e e.injective])

theorem countOnes {K : Type} [Group K] [Fintype K] [DecidableEq K] {S : Finset K}
    (h : (↑(center K) : Set K) = ↑S) :
    ones K = (Finset.univ.filter fun x : K => x ∉ S ∧ x * x = 1).card := by
  rw [ones, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [memCentre h])

theorem countCommutators {K : Type} [Group K] [Fintype K] [DecidableEq K] {S : Finset K}
    (h : (↑(center K) : Set K) = ↑S) :
    commutators K = (Finset.univ.filter fun x : K =>
      x ∉ S ∧ x * x ≠ 1 ∧ ∃ a b : K, x * x * (b * a) = a * b).card := by
  rw [commutators, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [memCentre h])

/-- Four times the number of factors `e` and `z` in the lines `z·e·e`, `z·z·z`, `z·u·u`, `u·uz·e`. -/
def factors : Model → ℕ × ℕ
  | .timesd => (8, 4)
  | .timesq => (0, 12)
  | .by4 => (0, 4)
  | .shear => (4, 0)
  | _ => (0, 0)

theorem factorsOf (m : Model) (hm : Five m) (hc : m ≠ .central) :
    KleinCentre m.carrier ∧ (ones m.carrier, commutators m.carrier) = factors m := by
  rcases (fiveLabels m).mp hm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨kleinB, Prod.ext ((countOnes centerBy4).trans (by decide +kernel))
      ((countCommutators centerBy4).trans (by decide +kernel))⟩
  · exact ⟨kleinS, Prod.ext ((countOnes centerShear).trans (by decide +kernel))
      ((countCommutators centerShear).trans (by decide +kernel))⟩
  · exact ⟨kleinD, Prod.ext ((countOnes centerTimesD).trans (by decide +kernel))
      ((countCommutators centerTimesD).trans (by decide +kernel))⟩
  · exact ⟨kleinQ, Prod.ext ((countOnes centerTimesQ).trans (by decide +kernel))
      ((countCommutators centerTimesQ).trans (by decide +kernel))⟩
  · exact (hc rfl).elim

/-- The lines separate the five models. -/
theorem separated {m n : Model} (hm : Five m) (hn : Five n) (e : m.carrier ≃* n.carrier) :
    m = n := by
  by_cases mc : m = .central
  · by_contra ne
    subst mc
    exact notKleinC (kleinIff e.symm (factorsOf n hn (Ne.symm ne)).1)
  by_cases nc : n = .central
  · subst nc
    exact (notKleinC (kleinIff e (factorsOf m hm mc).1)).elim
  have h : factors m = factors n := by
    rw [← (factorsOf m hm mc).2, ← (factorsOf n hn nc).2, onesEq e, commutatorsEq e]
  rcases (fiveLabels m).mp hm with rfl | rfl | rfl | rfl | rfl <;>
    rcases (fiveLabels n).mp hn with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- grp.pgroups.order-16-without-element-of-order-8, by
grp.pgroups.order-16-without-element-of-order-8.proof-by-three-squares. Exactly one of the five models
is isomorphic to `G`, and each of the five is a non-abelian group of order 16 with no element of
order 8. -/
theorem byThreeSquares :
    (∀ (G : Type) [Group G], Nat.card G = 16 → ¬ IsMulCommutative G → (∀ x : G, orderOf x ≠ 8) →
      ∃! m : Model, (m = .by4 ∨ m = .shear ∨ m = .timesd ∨ m = .timesq ∨ m = .central) ∧
        Nonempty (m.carrier ≃* G)) ∧
    ∀ m : Model, (m = .by4 ∨ m = .shear ∨ m = .timesd ∨ m = .timesq ∨ m = .central) →
      Nat.card m.carrier = 16 ∧ ¬ IsMulCommutative m.carrier ∧ ∀ x : m.carrier, orderOf x ≠ 8 := by
  constructor
  · intro G _ size nc no8
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [size]; decide)
    obtain ⟨m, hm, ⟨e⟩⟩ := found size nc no8
    refine ⟨m, ⟨(fiveLabels m).mp hm, ⟨e⟩⟩, ?_⟩
    rintro n ⟨hn, ⟨f⟩⟩
    exact separated ((fiveLabels n).mpr hn) hm (f.trans e.symm)
  · intro m hm
    obtain ⟨card, nc, triple, -⟩ := order16Invariants.1 m
    refine ⟨card, nc, fun x hx => ?_⟩
    have exp : Monoid.exponent m.carrier = 4 :=
      (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) triple).trans ((fiveLabels m).mpr hm)
    have dvd := Monoid.order_dvd_exponent x
    rw [exp, hx] at dvd
    exact (by decide : ¬ 8 ∣ 4) dvd

end Arche.Lessons.PGroups.ThreeSquares
