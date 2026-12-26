import Arche.Lessons.Next.N11Quiet.CosetCount
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Groups with exactly two commutators

If the derived subgroup of a finite group `G` has two elements, then `[G : Z(G)] = 4 ^ s` with
`s ≥ 1`. The proof splits off two elements that do not commute and goes on with the elements that
commute with both. The groups `E s` of triples show that each `s ≥ 1` occurs.
-/

namespace Arche.Lessons.Next.N11Quiet.TwoCommutators

open Subgroup CosetCount
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ### Commutators -/

/-- The commutator `[a, b] = a⁻¹b⁻¹ab`. -/
def c (a b : G) : G := a⁻¹ * (b⁻¹ * a * b)

theorem c_eq (a b : G) : c a b = ⁅a⁻¹, b⁻¹⁆ := by rw [c, commutatorElement_def]; group

theorem c_eq_one {a b : G} : c a b = 1 ↔ b ∈ centralizer {a} := by
  rw [mem_centralizer_singleton_iff, c, inv_mul_eq_one, mul_assoc, eq_inv_mul_iff_mul_eq]
  rfl

theorem c_self (a : G) : c a a = 1 := c_eq_one.2 (mem_centralizer_singleton_iff.2 rfl)

theorem c_swap (a b : G) : c b a = (c a b)⁻¹ := by simp only [c]; group

theorem c_mem (a b : G) : c a b ∈ commutator G :=
  c_eq a b ▸ commutator_mem_commutator (mem_top _) (mem_top _)

/-- If commutators are central, then `[xy, g] = [x, g][y, g]`. -/
theorem c_mul_left (H : ∀ a b : G, c a b ∈ center G) (x y g : G) :
    c (x * y) g = c x g * c y g := by
  have h := mem_center_iff.1 (H x g) y⁻¹
  calc c (x * y) g = y⁻¹ * c x g * (g⁻¹ * y * g) := by simp only [c]; group
    _ = _ := by rw [h, mul_assoc]; rfl

/-- If commutators are central, then `[x, gh] = [x, g][x, h]`. -/
theorem c_mul_right (H : ∀ a b : G, c a b ∈ center G) (x g h : G) :
    c x (g * h) = c x g * c x h := by
  have e' := mem_center_iff.1 (H x g) (c x h)
  calc c x (g * h) = x⁻¹ * h⁻¹ * x * (c x g * h) := by simp only [c]; group
    _ = x⁻¹ * h⁻¹ * x * (h * c x g) := by rw [← mem_center_iff.1 (H x g) h]
    _ = c x h * c x g := by simp only [c]; group
    _ = _ := e'

/-- For central commutators `g ↦ [x, g]` is a homomorphism. -/
def cHom (H : ∀ a b : G, c a b ∈ center G) (x : G) : G →* G where
  toFun := c x
  map_one' := by simp [c]
  map_mul' := c_mul_right H x

/-- The hypothesis of Step 2: `t` is central, `t² = 1`, and all commutators are `1` or `t`. -/
structure Two (t : G) : Prop where
  central : t ∈ center G
  sq : t ^ 2 = 1
  comm : ∀ a b : G, c a b = 1 ∨ c a b = t

theorem Two.mem {t : G} (h : Two t) (a b : G) : c a b ∈ center G := by
  rcases h.comm a b with e | e <;> rw [e]
  exacts [one_mem _, h.central]

theorem Two.card {t : G} (h : Two t) (ne : t ≠ 1) : Nat.card (zpowers t) = 2 := by
  have := Fact.mk Nat.prime_two
  rw [Nat.card_zpowers, orderOf_eq_prime h.sq ne]

/-- If `G' = {1, t}` has two elements, then `t` is central and `t² = 1`. -/
theorem exists_two (h : Nat.card (commutator G) = 2) : ∃ t : G, t ≠ 1 ∧ Two t := by
  obtain ⟨⟨t, ht⟩, ne, uniq⟩ := (Nat.card_eq_two_iff' (1 : commutator G)).1 h
  have ne : t ≠ 1 := fun e => ne (Subtype.ext e)
  have all {g : G} (hg : g ∈ commutator G) (h1 : g ≠ 1) : g = t :=
    congrArg Subtype.val (uniq ⟨g, hg⟩ fun e => h1 (congrArg Subtype.val e))
  refine ⟨t, ne, mem_center_iff.2 fun g => ?_, ?_, fun a b => ?_⟩
  · -- conjugation keeps `G'` and `1`, so it keeps `t`
    have : g * t * g⁻¹ = t := all
      ((inferInstance : (commutator G).Normal).conj_mem t ht g)
      fun e => ne (conj_eq_one_iff.1 e)
    exact mul_inv_eq_iff_eq_mul.1 this
  · by_contra e
    have := all (pow_mem ht 2) e
    rw [pow_two, mul_eq_left] at this
    exact ne this
  · exact or_iff_not_imp_left.2 (all (c_mem a b))

/-! ### Step 1: the share of the commuting pairs -/

theorem M_eq_one {q : G ⧸ center G} : M q = 1 ↔ q = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [M_mk, m_eq_one, QuotientGroup.eq_one_iff]

/-- For `x` outside the centre `g ↦ [x, g]` maps `G` onto `{1, t}` with the kernel `C(x)`, so `C(x)`
is half of the group. -/
theorem half {t : G} (h : Two t) {x : G} (hx : x ∉ center G) : m x = 2 := by
  have k : (cHom h.mem x).ker = centralizer {x} := by ext g; exact c_eq_one
  obtain ⟨g, hg⟩ : ∃ g, c x g ≠ 1 := by
    by_contra! e
    exact hx (mem_center_iff.2 fun g => mem_centralizer_singleton_iff.1 (c_eq_one.1 (e g)))
  have ht : c x g = t := (h.comm x g).resolve_left hg
  have r : (cHom h.mem x).range = zpowers t := by
    refine le_antisymm ?_ (zpowers_le.2 ⟨g, ht⟩)
    rintro _ ⟨a, rfl⟩
    rcases h.comm x a with e | e
    · rw [show cHom h.mem x a = 1 from e]; exact one_mem _
    · rw [show cHom h.mem x a = t from e]; exact mem_zpowers t
  rw [m, ← k, index_ker, r, h.card (ht ▸ hg)]

/-- With `n = [G : Z]` the share is `1 / n + (1 - 1 / n) / 2`: the central elements commute with all
elements, and every other element commutes with half of the group. -/
theorem share [Finite G] (H : ∀ x : G, x ∉ center G → m x = 2) :
    commProb G = 1 / 2 * (1 + 1 / (center G).index) := by
  classical
  have := Fintype.ofFinite (G ⧸ center G)
  have b (q : G ⧸ center G) : 1 / (M q : ℚ) = 1 / 2 + if q = 1 then 1 / 2 else 0 := by
    split_ifs with h
    · rw [M_eq_one.2 h]; norm_num
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [M_mk, H x (mt (QuotientGroup.eq_one_iff x).2 h)]; norm_num
  have e := index_mul_commProb (G := G)
  rw [Finset.sum_congr rfl fun q _ => b q, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← index_eq_card, nsmul_eq_mul] at e
  have n0 : ((center G).index : ℚ) ≠ 0 := Nat.cast_ne_zero.2 index_ne_zero_of_finite
  field_simp
  linarith

/-! ### Step 2: the index of the centre is a power of `4` -/

section Split

variable {t x y : G} (h : Two t) (ne : t ≠ 1) (hxy : c x y = t)

theorem c_yx (h : Two t) (hxy : c x y = t) : c y x = t := by
  rw [c_swap x y, hxy, inv_eq_iff_mul_eq_one, ← pow_two, h.sq]

/-- The map `g ↦ ([x, g], [y, g])`. -/
def pair (h : Two t) (x y : G) : G →* G × G := (cHom h.mem x).prod (cHom h.mem y)

theorem pair_apply (h : Two t) (x y g : G) : pair h x y g = (c x g, c y g) := rfl

/-- Its kernel is `D = C(x) ∩ C(y)`. -/
theorem ker_pair (h : Two t) (x y : G) :
    (pair h x y).ker = centralizer {x} ⊓ centralizer {y} := by
  ext g
  rw [MonoidHom.mem_ker, pair_apply, Prod.mk_eq_one, c_eq_one, c_eq_one, mem_inf]

include h ne hxy

/-- It is onto `{1, t} × {1, t}`, since `x ↦ (1, t)` and `y ↦ (t, 1)`. So `[G : D] = 4`. -/
theorem index_D : (centralizer {x} ⊓ centralizer {y}).index = 4 := by
  have r : (pair h x y).range = (zpowers t).prod (zpowers t) := by
    refine le_antisymm ?_ (prod_le_iff.2 ⟨?_, ?_⟩)
    · rintro _ ⟨g, rfl⟩
      have z (a : G) : c a g ∈ zpowers t := by
        rcases h.comm a g with e | e <;> rw [e]
        exacts [one_mem _, mem_zpowers t]
      exact mem_prod.2 ⟨z x, z y⟩
    · rw [MonoidHom.map_zpowers, zpowers_le]
      exact ⟨y, by rw [pair_apply, hxy, c_self]; rfl⟩
    · rw [MonoidHom.map_zpowers, zpowers_le]
      exact ⟨x, by rw [pair_apply, c_self, c_yx h hxy]; rfl⟩
  rw [← ker_pair h, index_ker, r, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod,
    h.card ne]

omit ne in
/-- `G` is generated by `D`, `x` and `y`, because the images of `x` and `y` generate. -/
theorem generated {K : Subgroup G} (hD : centralizer {x} ⊓ centralizer {y} ≤ K) (hx : x ∈ K)
    (hy : y ∈ K) : K = ⊤ := by
  refine (eq_top_iff' K).2 fun g => ?_
  -- one of `1, x, y, xy` has the same image as `g`
  obtain ⟨k, hk, e⟩ : ∃ k ∈ K, pair h x y k = pair h x y g := by
    have ix : pair h x y x = (1, t) := by rw [pair_apply, c_self, c_yx h hxy]
    have iy : pair h x y y = (t, 1) := by rw [pair_apply, hxy, c_self]
    rw [pair_apply h x y g]
    rcases h.comm x g with e | e <;> rcases h.comm y g with e' | e' <;> rw [e, e']
    · exact ⟨1, one_mem _, map_one _⟩
    · exact ⟨x, hx, ix⟩
    · exact ⟨y, hy, iy⟩
    · exact ⟨x * y, mul_mem hx hy, by rw [map_mul, ix, iy, Prod.mk_mul_mk, one_mul, mul_one]⟩
  have : k⁻¹ * g ∈ K := hD (by
    rw [← ker_pair h, MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel])
  simpa using mul_mem hk this

omit ne in
/-- `Z(D) = Z(G)`. -/
theorem center_D : (center G).subgroupOf (centralizer {x} ⊓ centralizer {y}) =
    center ↥(centralizer {x} ⊓ centralizer {y}) := by
  ext ⟨z, hz⟩
  rw [mem_subgroupOf, mem_center_iff, mem_center_iff]
  refine ⟨fun a g => Subtype.ext (a g), fun a => ?_⟩
  have top : centralizer {z} = ⊤ := generated h hxy
    (fun d hd => mem_centralizer_singleton_iff.2 (congrArg Subtype.val (a ⟨d, hd⟩)))
    (mem_centralizer_singleton_iff.2 (mem_centralizer_singleton_iff.1 hz.1).symm)
    (mem_centralizer_singleton_iff.2 (mem_centralizer_singleton_iff.1 hz.2).symm)
  exact fun g => mem_centralizer_singleton_iff.1 (top ▸ mem_top g)

/-- `[G : Z(G)] = 4 [D : Z(D)]`. -/
theorem index_split : (center G).index =
    4 * (center ↥(centralizer {x} ⊓ centralizer {y})).index := by
  have le : center G ≤ centralizer {x} ⊓ centralizer {y} :=
    le_inf (center_le_centralizer _) (center_le_centralizer _)
  rw [← relIndex_mul_index le, index_D h ne hxy, relIndex, center_D h hxy, mul_comm]

omit ne hxy in
/-- The hypothesis passes to `D`, which contains `t`. -/
theorem two_D (x y : G) : ∃ t' : ↥(centralizer {x} ⊓ centralizer {y}), Two t' := by
  have ht : t ∈ centralizer {x} ⊓ centralizer {y} :=
    ⟨center_le_centralizer _ h.central, center_le_centralizer _ h.central⟩
  exact ⟨⟨t, ht⟩, mem_center_iff.2 fun g => Subtype.ext (mem_center_iff.1 h.central g),
    Subtype.ext h.sq, fun a b => (h.comm a b).imp (fun e => Subtype.ext e) fun e => Subtype.ext e⟩

end Split

/-- Step 2, by induction on the number of elements. -/
theorem index_power (n : ℕ) : ∀ (H : Type*) [Group H] [Finite H], Nat.card H = n →
    ∀ t : H, Two t → ∃ s, (center H).index = 4 ^ s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H _ _ hn t h
    by_cases ab : ∀ x y : H, c x y = 1
    · -- `H` is commutative
      refine ⟨0, index_eq_one.2 ((eq_top_iff' _).2 fun x => mem_center_iff.2 fun g => ?_)⟩
      exact mem_centralizer_singleton_iff.1 (c_eq_one.1 (ab x g))
    · push Not at ab
      obtain ⟨x, y, e⟩ := ab
      have hxy : c x y = t := (h.comm x y).resolve_left e
      have ne : t ≠ 1 := hxy ▸ e
      obtain ⟨t', h'⟩ := two_D h x y
      have card := (centralizer {x} ⊓ centralizer {y} : Subgroup H).index_mul_card
      rw [index_D h ne hxy, hn] at card
      have pos : 0 < Nat.card ↥(centralizer {x} ⊓ centralizer {y} : Subgroup H) := Nat.card_pos
      obtain ⟨s, hs⟩ := ih _ (by omega) _ rfl t' h'
      exact ⟨s + 1, by rw [index_split h ne hxy, hs, pow_succ, mul_comm]⟩

/-- Steps 1 and 2 for a group whose derived subgroup has two elements. -/
theorem index_and_share [Finite G] (hG : Nat.card (commutator G) = 2) :
    ∃ s, 1 ≤ s ∧ (center G).index = 4 ^ s ∧ commProb G = 1 / 2 * (1 + 1 / 4 ^ s) := by
  obtain ⟨t, ne, h⟩ := exists_two hG
  obtain ⟨s, hs⟩ := index_power _ G rfl t h
  refine ⟨s, Nat.one_le_iff_ne_zero.2 ?_, hs, ?_⟩
  · -- `G` is not commutative
    rintro rfl
    have top := index_eq_one.1 hs
    have : commutator G = ⊥ := le_bot_iff.1 (commutator_le.2 fun a _ b _ =>
      mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2
        (mem_center_iff.1 (top ▸ mem_top b : b ∈ center G) a)))
    rw [this, card_bot] at hG
    omega
  · rw [share fun x hx => half h hx, hs]; push_cast; rfl

/-! ### Step 3: the groups of triples -/

/-- The triples `(a, b, c)` with `a, b ∈ F₂ˢ` and `c ∈ F₂`. -/
@[ext] structure E (s : ℕ) where
  a : Fin s → ZMod 2
  b : Fin s → ZMod 2
  c : ZMod 2

namespace E

variable {s : ℕ}

instance : Mul (E s) := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a ⬝ᵥ h.b⟩⟩
instance : One (E s) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (E s) := ⟨fun g => ⟨g.a, g.b, g.c + g.a ⬝ᵥ g.b⟩⟩

@[simp] theorem mul_a (g h : E s) : (g * h).a = g.a + h.a := rfl
@[simp] theorem mul_b (g h : E s) : (g * h).b = g.b + h.b := rfl
@[simp] theorem mul_c (g h : E s) : (g * h).c = g.c + h.c + g.a ⬝ᵥ h.b := rfl
@[simp] theorem one_a : (1 : E s).a = 0 := rfl
@[simp] theorem one_b : (1 : E s).b = 0 := rfl
@[simp] theorem one_c : (1 : E s).c = 0 := rfl

theorem twice (v : Fin s → ZMod 2) : v + v = 0 := funext fun _ => CharTwo.add_self_eq_zero _

instance : Group (E s) where
  mul_assoc g h k := by
    ext1
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · simp only [mul_a, mul_b, mul_c, add_dotProduct, dotProduct_add]; ring
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by
    ext1
    · exact twice g.a
    · exact twice g.b
    · change g.c + g.a ⬝ᵥ g.b + g.c + g.a ⬝ᵥ g.b = 0
      rw [add_assoc]; exact CharTwo.add_self_eq_zero _

/-- The triples as a product of sets. -/
def equiv (s : ℕ) : E s ≃ ((Fin s → ZMod 2) × (Fin s → ZMod 2)) × ZMod 2 where
  toFun g := ((g.a, g.b), g.c)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (E s) := Finite.of_equiv _ (equiv s).symm

theorem card (s : ℕ) : Nat.card (E s) = 2 ^ (2 * s + 1) := by
  rw [Nat.card_congr (equiv s), Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_fin]
  ring

/-- Two triples commute exactly if `a · b' = a' · b`. -/
theorem comm_iff (g h : E s) : g * h = h * g ↔ g.a ⬝ᵥ h.b = h.a ⬝ᵥ g.b := by
  constructor
  · intro e
    have := congrArg E.c e
    rwa [mul_c, mul_c, add_comm h.c, add_right_inj] at this
  · intro e
    ext1
    · exact add_comm _ _
    · exact add_comm _ _
    · rw [mul_c, mul_c, e, add_comm h.c]

/-- The centre consists of the triples `(0, 0, c)`. -/
theorem mem_center {g : E s} : g ∈ center (E s) ↔ g.a = 0 ∧ g.b = 0 := by
  rw [mem_center_iff]
  constructor
  · intro H
    have a0 : g.a = 0 := funext fun i => by
      -- `a' = 0`, and `b'` has a single `1`, at the place `i`
      have := (comm_iff _ _).1 (H ⟨0, Pi.single i 1, 0⟩)
      simpa using this.symm
    refine ⟨a0, funext fun i => ?_⟩
    have := (comm_iff _ _).1 (H ⟨Pi.single i 1, 0, 0⟩)
    simpa using this
  · rintro ⟨ha, hb⟩ h
    rw [comm_iff, ha, hb, dotProduct_zero, zero_dotProduct]

theorem card_center (s : ℕ) : Nat.card (center (E s)) = 2 := by
  rw [← Nat.card_zmod 2]
  exact Nat.card_congr
    { toFun := fun g => g.1.c
      invFun := fun z => ⟨⟨0, 0, z⟩, mem_center.2 ⟨rfl, rfl⟩⟩
      left_inv := fun g => Subtype.ext
        (E.ext (mem_center.1 g.2).1.symm (mem_center.1 g.2).2.symm rfl)
      right_inv := fun _ => rfl }

theorem index_center (s : ℕ) : (center (E s)).index = 4 ^ s := by
  have := (center (E s)).index_mul_card
  rw [card_center, card, pow_succ, pow_mul] at this
  exact Nat.eq_of_mul_eq_mul_right two_pos this

/-- The homomorphism `(a, b, c) ↦ (a, b)` to a commutative group. -/
def proj (s : ℕ) : E s →* Multiplicative ((Fin s → ZMod 2) × (Fin s → ZMod 2)) where
  toFun g := Multiplicative.ofAdd (g.a, g.b)
  map_one' := rfl
  map_mul' g h := congrArg Multiplicative.ofAdd (Prod.ext (mul_a g h) (mul_b g h))

/-- All commutators have the form `(0, 0, c)`, and for `s ≥ 1` the group is not commutative. So the
derived subgroup consists of the two triples `(0, 0, c)`. -/
theorem commutator_eq (hs : 1 ≤ s) : commutator (E s) = center (E s) := by
  have le : commutator (E s) ≤ center (E s) := fun g hg => by
    have := MonoidHom.mem_ker.1 (Group.Abelianization.commutator_le_ker (proj s) hg)
    exact mem_center.2 (Prod.mk.inj (Multiplicative.ofAdd.injective
      (this : Multiplicative.ofAdd (g.a, g.b) = Multiplicative.ofAdd (0, 0))))
  refine eq_of_le_of_card_ge le ?_
  rw [card_center]
  by_contra! small
  have bot : commutator (E s) = ⊥ := eq_bot_of_card_le _ (by omega)
  have top : center (E s) = ⊤ := (eq_top_iff' _).2 fun g => mem_center_iff.2 fun h =>
    commutatorElement_eq_one_iff_mul_comm.1
      (mem_bot.1 (bot ▸ commutator_mem_commutator (mem_top h) (mem_top g)))
  have i := index_center s
  rw [top, index_top] at i
  exact absurd i (Nat.one_lt_pow (by omega) (by norm_num)).ne

theorem mem_commutator (hs : 1 ≤ s) (g : E s) :
    g ∈ commutator (E s) ↔ g = ⟨0, 0, 0⟩ ∨ g = ⟨0, 0, 1⟩ := by
  rw [commutator_eq hs, mem_center]
  constructor
  · rintro ⟨ha, hb⟩
    exact ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) g.c).imp (E.ext ha hb) (E.ext ha hb)
  · rintro (rfl | rfl) <;> exact ⟨rfl, rfl⟩

end E

/-- Certifies `grp.quiet.two-commutators.proof`. Here `commProb G` is the number of pairs `(x, y)`
with `xy = yx`, divided by `|G|²`, and `⬝ᵥ` is the sum of the products of the entries. -/
theorem two_commutators :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card (commutator G) = 2 →
      ∃ s, 1 ≤ s ∧ (center G).index = 4 ^ s ∧ commProb G = 1 / 2 * (1 + 1 / 4 ^ s)) ∧
    -- each `s ≥ 1` occurs
    (∀ (s : ℕ) (a b a' b' : Fin s → ZMod 2) (c c' : ZMod 2),
      (⟨a, b, c⟩ * ⟨a', b', c'⟩ : E s) = ⟨a + a', b + b', c + c' + a ⬝ᵥ b'⟩) ∧
    (∀ s, 1 ≤ s → Nat.card (E s) = 2 ^ (2 * s + 1) ∧ Nat.card (commutator (E s)) = 2 ∧
      (center (E s)).index = 4 ^ s ∧ commProb (E s) = 1 / 2 * (1 + 1 / 4 ^ s)) ∧
    Nat.card (E 2) = 32 ∧ commProb (E 2) = 17 / 32 := by
  have occurs (s : ℕ) (hs : 1 ≤ s) : Nat.card (E s) = 2 ^ (2 * s + 1) ∧
      Nat.card (commutator (E s)) = 2 ∧ (center (E s)).index = 4 ^ s ∧
      commProb (E s) = 1 / 2 * (1 + 1 / 4 ^ s) := by
    have two : Nat.card (commutator (E s)) = 2 := by rw [E.commutator_eq hs, E.card_center]
    obtain ⟨r, -, hr, d⟩ := index_and_share two
    obtain rfl : s = r := Nat.pow_right_injective (by norm_num : 2 ≤ 4)
      ((E.index_center s).symm.trans hr)
    exact ⟨E.card s, two, hr, d⟩
  refine ⟨fun G _ _ h => index_and_share h, fun _ _ _ _ _ _ _ => rfl, occurs, E.card 2, ?_⟩
  rw [(occurs 2 one_le_two).2.2.2]
  norm_num

end Arche.Lessons.Next.N11Quiet.TwoCommutators
