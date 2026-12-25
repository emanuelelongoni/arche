import Arche.Developments.AskOneGroup.Claim2
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-! Certificates for the fixed drills of `dev.cat.universal.represented.ask-one-group`. The operation of a
group is written as multiplication and the neutral element as `1`. Groups lie in any universe `u`; `Z` is the
group of the integers, `Zmod n` the group `Z/n` with the class `cls n k` of `k`, and `S3` the group of the
rearrangements of three things. `ULift` only puts a group into the universe `u`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.AskOneGroup

open CategoryTheory Equiv
open Arche.Lessons.First.W3Natural.PowerMaps (U Z num value)
open Arche.Lessons.First.W3Universal.Arrows (IsUniversalElement)
open Arche.Lessons.First.W3Universal.Questions
open Arche.Developments.AskOneGroup.Claim2 (rules_bijective)

universe u

/-! ### Can one put this question? -/

/-- In every group some elements are chosen. Every homomorphism sends what is chosen to something chosen. -/
def Carried (P : ∀ (G : Type u) [Group G], G → Prop) : Prop :=
  ∀ (B C : Type u) [Group B] [Group C] (f : B →* C) (b : B), P B b → P C (f b)

/-- The same for pairs of elements. -/
def CarriedPairs (P : ∀ (G : Type u) [Group G], G → G → Prop) : Prop :=
  ∀ (B C : Type u) [Group B] [Group C] (f : B →* C) (b c : B), P B b c → P C (f b) (f c)

/-- The rearrangements of three things. -/
abbrev S3 : Type u := ULift.{u} (Perm (Fin 3))

/-- The exchange of the first two things. -/
def s : S3.{u} := ⟨swap 0 1⟩

/-- The exchange of the last two things. -/
def t : S3.{u} := ⟨swap 1 2⟩

theorem s_ne : s.{u} ≠ 1 := fun h => absurd (congrArg ULift.down h) (by decide)
theorem s_sq : s.{u} ^ 2 = 1 := ULift.ext (by decide)
theorem t_sq : t.{u} ^ 2 = 1 := ULift.ext (by decide)
theorem st_cube : (s.{u} * t) ^ 3 = 1 := ULift.ext (by decide)
theorem st_ne : s.{u} * t ≠ t * s := fun h => absurd (congrArg ULift.down h) (by decide)

/-- `carried-by-homomorphisms`: the squares and the pairs with `b c² = c² b` are carried along by all
homomorphisms, and the other three choices are not. The other parts are the examples of the explanation. If
everything is sent to `1`, no element `b ≠ 1` with `b² = 1` stays one, and no pair that does not commute stays
one. And the subgroup `{1, s}` of `S3` has two elements, `s` commutes with all elements of it, but not with
all elements of `S3`. -/
theorem carried_by_homomorphisms :
    (Carried.{u} (fun B _ b => ∃ c : B, b = c ^ 2) ∧
      ¬ Carried.{u} (fun _ _ b => b ≠ 1 ∧ b ^ 2 = 1) ∧
      ¬ Carried.{u} (fun B _ b => ∀ x : B, b * x = x * b) ∧
      CarriedPairs.{u} (fun _ _ b c => b * c ^ 2 = c ^ 2 * b) ∧
      ¬ CarriedPairs.{u} (fun _ _ b c => b * c ≠ c * b)) ∧
    (∀ (B C : Type u) [Group B] [Group C] (b c : B), ¬ ((1 : B →* C) b ≠ 1 ∧ (1 : B →* C) b ^ 2 = 1) ∧
      ¬ (1 : B →* C) b * (1 : B →* C) c ≠ (1 : B →* C) c * (1 : B →* C) b) ∧
    (Nat.card (Subgroup.zpowers s.{u}) = 2 ∧
      (∀ x ∈ Subgroup.zpowers s.{u}, s * x = x * s) ∧ ∃ x : S3.{u}, s * x ≠ x * s) := by
  have central : ∀ x ∈ Subgroup.zpowers s.{u}, s * x = x * s := by
    rintro _ ⟨k, rfl⟩
    exact ((Commute.refl s).zpow_right k).eq
  have gone (B C : Type u) [Group B] [Group C] (b c : B) :
      ¬ ((1 : B →* C) b ≠ 1 ∧ (1 : B →* C) b ^ 2 = 1) ∧
      ¬ (1 : B →* C) b * (1 : B →* C) c ≠ (1 : B →* C) c * (1 : B →* C) b :=
    ⟨fun h => h.1 rfl, fun h => h rfl⟩
  refine ⟨⟨?_, fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩, gone, ?_, central, t, st_ne⟩
  · rintro B C _ _ f _ ⟨c, rfl⟩
    exact ⟨f c, map_pow f c 2⟩
  · exact (gone S3 S3 s s).1 (h S3 S3 1 s ⟨s_ne, s_sq⟩)
  · exact st_ne (h (Subgroup.zpowers s) S3 (Subgroup.zpowers s).subtype ⟨s, Subgroup.mem_zpowers s⟩
      (fun x => Subtype.ext (central x.1 x.2)) t)
  · intro B C _ _ f b c e
    have := congrArg f e
    rwa [map_mul, map_mul, map_pow] at this
  · exact (gone S3 S3 s t).2 (h S3 S3 1 s t st_ne)
  · rw [Nat.card_zpowers]
    exact orderOf_eq_prime s_sq s_ne

/-! ### Which group is it? -/

/-- The question that asks a group `B` for its elements `b` with the property `P`. -/
def ask (P : ∀ (G : Type u) [Group G], G → Prop) (carried : Carried P) : GrpCat.{u} ⥤ Type u where
  obj B := {b : B // P B b}
  map f := TypeCat.ofHom fun b => ⟨f.hom b.1, carried _ _ f.hom b.1 b.2⟩

/-- The question that asks a group `B` for its pairs `(b, c)` with the property `P`. -/
def askPair (P : ∀ (G : Type u) [Group G], G → G → Prop) (carried : CarriedPairs P) :
    GrpCat.{u} ⥤ Type u where
  obj B := {p : B × B // P B p.1 p.2}
  map f := TypeCat.ofHom fun p => ⟨(f.hom p.1.1, f.hom p.1.2), carried _ _ f.hom p.1.1 p.1.2 p.2⟩

/-- "`b` with `b⁴ = 1` and `b⁶ = 1`". -/
def fourAndSix : GrpCat.{u} ⥤ Type u :=
  ask (fun _ _ b => b ^ 4 = 1 ∧ b ^ 6 = 1) fun _ _ _ _ f b h => by
    beta_reduce at h ⊢
    rw [← map_pow, ← map_pow, h.1, h.2, map_one]
    exact ⟨rfl, rfl⟩

/-- "`b, c` with `b² = c² = 1` and `b c = c b`". -/
def commutingExchanges : GrpCat.{u} ⥤ Type u :=
  askPair (fun _ _ b c => b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ b * c = c * b) fun _ _ _ _ f b c h => by
    beta_reduce at h ⊢
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, h.1, h.2.1, h.2.2, map_one]
    exact ⟨rfl, rfl, rfl⟩

/-- "`b, c` with `b³ = 1` and `c = b²`". -/
def cubeAndSquare : GrpCat.{u} ⥤ Type u :=
  askPair (fun _ _ b c => b ^ 3 = 1 ∧ c = b ^ 2) fun _ _ _ _ f b c h => by
    beta_reduce at h ⊢
    rw [← map_pow, ← map_pow, h.1, h.2, map_one]
    exact ⟨rfl, rfl⟩

/-- "`b, c` with `b² = c² = 1` and `(b c)³ = 1`". -/
def twoExchanges : GrpCat.{u} ⥤ Type u :=
  askPair (fun _ _ b c => b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ (b * c) ^ 3 = 1) fun _ _ _ _ f b c h => by
    beta_reduce at h ⊢
    rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, h.1, h.2.1, h.2.2, map_one]
    exact ⟨rfl, rfl, rfl⟩

/-- An answer in `X` from which every answer in every group is copied by exactly one homomorphism is a
universal element. -/
theorem ask_universal {P : ∀ (G : Type u) [Group G], G → Prop} {carried : Carried P} {X : Type u} [Group X]
    {x : X} (hx : P X x)
    (copy : ∀ (B : Type u) [Group B] (b : B), P B b → ∃! h : X →* B, h x = b) :
    IsUniversalElement (ask P carried) (GrpCat.of X) ⟨x, hx⟩ := fun B b => by
  obtain ⟨h, hh, only⟩ := copy B b.1 b.2
  exact ⟨GrpCat.ofHom h, Subtype.ext hh, fun k hk =>
    GrpCat.hom_ext (only k.hom (congrArg Subtype.val hk))⟩

/-- The same for pairs. -/
theorem askPair_universal {P : ∀ (G : Type u) [Group G], G → G → Prop} {carried : CarriedPairs P}
    {X : Type u} [Group X] {x y : X} (hx : P X x y)
    (copy : ∀ (B : Type u) [Group B] (b c : B), P B b c → ∃! h : X →* B, h x = b ∧ h y = c) :
    IsUniversalElement (askPair P carried) (GrpCat.of X) ⟨(x, y), hx⟩ := fun B b => by
  obtain ⟨h, hh, only⟩ := copy B b.1.1 b.1.2 b.2
  exact ⟨GrpCat.ofHom h, Subtype.ext (Prod.ext hh.1 hh.2), fun k hk =>
    GrpCat.hom_ext (only k.hom (Prod.ext_iff.1 (congrArg Subtype.val hk)))⟩

/-- Two groups with a universal answer to the same question have the same number of elements. -/
theorem same_size {F : GrpCat.{u} ⥤ Type u} {X Y : GrpCat.{u}} {x : F.obj X} {y : F.obj Y}
    (hx : IsUniversalElement F X x) (hy : IsUniversalElement F Y y) : Nat.card X = Nat.card Y := by
  obtain ⟨h, hh, -⟩ := hx Y y
  obtain ⟨k, hk, -⟩ := hy X x
  have one (A : GrpCat.{u}) (a : F.obj A) : F.map (𝟙 A) a = a := by
    rw [F.map_id]
    rfl
  have a : h ≫ k = 𝟙 X := (hx X x).unique (by
    rw [F.map_comp]
    exact (congrArg (F.map k) hh).trans hk) (one X x)
  have b : k ≫ h = 𝟙 Y := (hy Y y).unique (by
    rw [F.map_comp]
    exact (congrArg (F.map h) hk).trans hh) (one Y y)
  exact Nat.card_congr ⟨h.hom, k.hom, fun z => ConcreteCategory.congr_hom a z,
    fun z => ConcreteCategory.congr_hom b z⟩

theorem card_Zmod (n : ℕ) : Nat.card (Zmod.{u} n) = n :=
  (Nat.card_congr (Equiv.ulift.trans Multiplicative.toAdd)).trans (Nat.card_zmod n)

/-- An element `b` with `b ^ n = 1` is copied from the class of `1` in `Z/n` by exactly one homomorphism. -/
theorem copy_root {n : ℕ} {B : Type u} [Group B] {b : B} (hb : b ^ n = 1) :
    ∃! h : Zmod.{u} n →* B, h (cls n 1) = b := by
  obtain ⟨h, hh⟩ := exists_modHom hb
  refine ⟨h, (hh 1).trans (zpow_one b), fun k hk => MonoidHom.ext fun z => ?_⟩
  obtain ⟨m, rfl⟩ := cls_surjective n z
  rw [hh, cls_power, map_zpow, hk]

/-- From `b⁴ = 1` and `b⁶ = 1` follows `b² = 1`, and from `b² = 1` follow both. -/
theorem four_six {B : Type u} [Group B] (b : B) : b ^ 4 = 1 ∧ b ^ 6 = 1 ↔ b ^ 2 = 1 := by
  constructor
  · rintro ⟨h4, h6⟩
    rwa [show 6 = 4 + 2 from rfl, pow_add, h4, one_mul] at h6
  · intro h
    rw [show 4 = 2 * 2 from rfl, show 6 = 2 * 3 from rfl, pow_mul, pow_mul, h, one_pow, one_pow]
    exact ⟨rfl, rfl⟩

/-- The two generators of `Z/2 × Z/2` are a commuting pair of elements with `b² = 1`. -/
theorem square_pair : ((cls.{u} 2 1, 1) : Zmod.{u} 2 × Zmod.{u} 2) ^ 2 = 1 ∧
    ((1, cls.{u} 2 1) : Zmod.{u} 2 × Zmod.{u} 2) ^ 2 = 1 ∧
    ((cls.{u} 2 1, 1) : Zmod.{u} 2 × Zmod.{u} 2) * (1, cls 2 1) = (1, cls 2 1) * (cls 2 1, 1) :=
  ⟨Prod.ext (cls_root 2) (one_pow 2), Prod.ext (one_pow 2) (cls_root 2), mul_comm _ _⟩

/-- Two commuting elements with `b² = c² = 1` are copied from `Z/2 × Z/2` by exactly one homomorphism. -/
theorem copy_square (B : Type u) [Group B] (b c : B) (h : b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ b * c = c * b) :
    ∃! k : Zmod.{u} 2 × Zmod.{u} 2 →* B, k (cls 2 1, 1) = b ∧ k (1, cls 2 1) = c := by
  obtain ⟨f, hf, onlyf⟩ := copy_root.{u} h.1
  obtain ⟨g, hg, onlyg⟩ := copy_root.{u} h.2.1
  have comm (x y : Zmod.{u} 2) : Commute (f x) (g y) := by
    obtain ⟨m, rfl⟩ := cls_surjective 2 x
    obtain ⟨n, rfl⟩ := cls_surjective 2 y
    rw [cls_power 2 m, cls_power 2 n, map_zpow, map_zpow, hf, hg]
    exact (show Commute b c from h.2.2).zpow_zpow m n
  refine ⟨f.noncommCoprod g comm, ⟨?_, ?_⟩, fun k hk => MonoidHom.ext fun z => ?_⟩
  · rw [MonoidHom.noncommCoprod_apply, map_one, mul_one, hf]
  · rw [MonoidHom.noncommCoprod_apply, map_one, one_mul, hg]
  · have e1 := DFunLike.congr_fun (onlyf (k.comp (MonoidHom.inl _ _)) hk.1) z.1
    have e2 := DFunLike.congr_fun (onlyg (k.comp (MonoidHom.inr _ _)) hk.2) z.2
    rw [MonoidHom.noncommCoprod_apply, ← e1, ← e2]
    change k z = k (z.1, 1) * k (1, z.2)
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- The product of a word in two letters: `true` stands for `b` and `false` for `c`. -/
def product {B : Type u} [Group B] (b c : B) (w : List Bool) : B :=
  (w.map fun i => if i then b else c).prod

theorem product_cons {B : Type u} [Group B] (b c : B) (i : Bool) (w : List Bool) :
    product b c (i :: w) = (if i then b else c) * product b c w := List.prod_cons

/-- Each rearrangement as one of the six products `1, b, c, b c, c b, b c b` of the two exchanges. -/
def word (p : Perm (Fin 3)) : List Bool :=
  if p = 1 then [] else if p = swap 0 1 then [true] else if p = swap 1 2 then [false]
  else if p = swap 0 1 * swap 1 2 then [true, false] else if p = swap 1 2 * swap 0 1 then [false, true]
  else [true, false, true]

theorem product_word : ∀ p : Perm (Fin 3), product (swap 0 1) (swap 1 2) (word p) = p := by decide

/-- What happens to the word if one multiplies by the first exchange. -/
theorem word_s : ∀ p : Perm (Fin 3), (word p, word (swap 0 1 * p)) ∈
    [([], [true]), ([true], []), ([false], [true, false]), ([true, false], [false]),
      ([false, true], [true, false, true]), ([true, false, true], [false, true])] := by decide

/-- What happens to the word if one multiplies by the second exchange. -/
theorem word_t : ∀ p : Perm (Fin 3), (word p, word (swap 1 2 * p)) ∈
    [([], [false]), ([false], []), ([true], [false, true]), ([false, true], [true]),
      ([true, false], [true, false, true]), ([true, false, true], [true, false])] := by decide

/-- From `b² = c² = 1` and `(b c)³ = 1` follows `b c b = c b c`. -/
theorem braid {B : Type u} [Group B] {b c : B} (h : b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ (b * c) ^ 3 = 1) :
    b * c * b = c * b * c := by
  obtain ⟨hb, hc, h3⟩ := h
  rw [pow_two] at hb hc
  refine mul_right_cancel (b := c * b * c) ?_
  calc b * c * b * (c * b * c) = (b * c) ^ 3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = c * (b * (c * c) * b) * c := by rw [h3, hc, mul_one, hb, mul_one, hc]
    _ = c * b * c * (c * b * c) := by simp only [mul_assoc]

/-- Two elements with `b² = c² = 1` and `(b c)³ = 1` are copied from the two exchanges by exactly one
homomorphism. -/
theorem copy_exchanges (B : Type u) [Group B] (b c : B)
    (h : b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ (b * c) ^ 3 = 1) :
    ∃! k : S3.{u} →* B, k s = b ∧ k t = c := by
  have br := braid h
  have hb : b * b = 1 := by rw [← pow_two, h.1]
  have hc : c * c = 1 := by rw [← pow_two, h.2.1]
  have hb' (x : B) : b * (b * x) = x := by rw [← mul_assoc, hb, one_mul]
  have hc' (x : B) : c * (c * x) = x := by rw [← mul_assoc, hc, one_mul]
  have br' : c * (b * c) = b * (c * b) := by rw [← mul_assoc, ← br, mul_assoc]
  have br'' : c * (b * (c * b)) = b * c := by rw [← br', hc']
  let φ : Perm (Fin 3) → B := fun p => product b c (word p)
  have stepS (p : Perm (Fin 3)) : φ (swap 0 1 * p) = b * φ p := by
    have := word_s p
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      simp [φ, product, e, e', hb, hb']
  have stepT (p : Perm (Fin 3)) : φ (swap 1 2 * p) = c * φ p := by
    have := word_t p
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      simp [φ, product, e, e', hc, hc', br', br'']
  have words (w : List Bool) (q : Perm (Fin 3)) :
      φ (product (swap 0 1) (swap 1 2) w * q) = product b c w * φ q := by
    induction w with
    | nil => simp [product]
    | cons i w ih =>
      rw [product_cons, product_cons, mul_assoc, mul_assoc, ← ih]
      cases i
      · exact stepT _
      · exact stepS _
  have mult (p q : Perm (Fin 3)) : φ (p * q) = φ p * φ q := by
    have := words (word p) q
    rwa [product_word] at this
  have ws : word (swap 0 1) = [true] := by decide
  have wt : word (swap 1 2) = [false] := by decide
  refine ⟨MonoidHom.mk' (fun p => φ p.down) fun p q => mult p.down q.down, ⟨?_, ?_⟩,
    fun k hk => MonoidHom.ext fun p => ?_⟩
  · change product b c (word (swap 0 1)) = b
    simp [ws, product]
  · change product b c (word (swap 1 2)) = c
    simp [wt, product]
  · have all (w : List Bool) : k ⟨product (swap 0 1) (swap 1 2) w⟩ = product b c w := by
      induction w with
      | nil => exact map_one k
      | cons i w ih =>
        rw [product_cons, product_cons, ← ih]
        cases i
        · exact (map_mul k t _).trans (congrArg (· * _) hk.2)
        · exact (map_mul k s _).trans (congrArg (· * _) hk.1)
    have := all (word p.down)
    rwa [product_word] at this

theorem fourAndSix_universal : IsUniversalElement fourAndSix.{u} (GrpCat.of (Zmod.{u} 2))
    ⟨cls 2 1, (four_six _).2 (cls_root 2)⟩ :=
  ask_universal _ fun _ _ b hb => copy_root ((four_six b).1 hb)

theorem commutingExchanges_universal : IsUniversalElement commutingExchanges.{u}
    (GrpCat.of (Zmod.{u} 2 × Zmod.{u} 2)) ⟨((cls 2 1, 1), (1, cls 2 1)), square_pair⟩ :=
  askPair_universal _ copy_square

theorem cubeAndSquare_universal : IsUniversalElement cubeAndSquare.{u} (GrpCat.of (Zmod.{u} 3))
    ⟨(cls 3 1, cls 3 1 ^ 2), cls_root 3, rfl⟩ :=
  askPair_universal _ fun B _ b c h => by
    obtain ⟨k, hk, only⟩ := copy_root.{u} h.1
    exact ⟨k, ⟨hk, by rw [map_pow, hk, h.2]⟩, fun l hl => only l hl.1⟩

theorem twoExchanges_universal : IsUniversalElement twoExchanges.{u} (GrpCat.of S3.{u})
    ⟨(s, t), s_sq, t_sq, st_cube⟩ :=
  askPair_universal _ copy_exchanges

theorem card_S3 : Nat.card S3.{u} = 6 := by
  rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card]
  decide

/-- The question `F` has a universal answer, and every group with a universal answer has `n` elements. -/
def Size (F : GrpCat.{u} ⥤ Type u) (n : ℕ) : Prop :=
  (∃ (X : GrpCat.{u}) (x : F.obj X), IsUniversalElement F X x) ∧
    ∀ (X : GrpCat.{u}) (x : F.obj X), IsUniversalElement F X x → Nat.card X = n

theorem size_of {F : GrpCat.{u} ⥤ Type u} {X : GrpCat.{u}} {x : F.obj X} {n : ℕ}
    (hx : IsUniversalElement F X x) (hn : Nat.card X = n) : Size F n :=
  ⟨⟨X, x, hx⟩, fun _ _ hy => (same_size hy hx).trans hn⟩

/-- `size-of-the-group`: the numbers are `2`, `4`, `3` and `6`, for every group with a universal answer, and
there is such a group. The other parts are the explanation. The universal answers are the class of `1` in
`Z/2`, the two generators of `Z/2 × Z/2`, the classes of `1` and `2` in `Z/3`, and two exchanges in `S3`. In
every group `b⁴ = b⁶ = 1` says the same as `b² = 1`. In `Z/2 × Z/2` the products `1, b, c, b c` are different.
From the last equations follows `b c b = c b c`, and for the two exchanges the products
`1, b, c, b c, c b, b c b` are different and are all elements. -/
theorem size_of_the_group :
    (Size fourAndSix.{u} 2 ∧ Size commutingExchanges.{u} 4 ∧ Size cubeAndSquare.{u} 3 ∧
      Size twoExchanges.{u} 6) ∧
    (IsUniversalElement fourAndSix.{u} (GrpCat.of (Zmod.{u} 2))
        ⟨cls 2 1, (four_six _).2 (cls_root 2)⟩ ∧
      IsUniversalElement commutingExchanges.{u} (GrpCat.of (Zmod.{u} 2 × Zmod.{u} 2))
        ⟨((cls 2 1, 1), (1, cls 2 1)), square_pair⟩ ∧
      IsUniversalElement cubeAndSquare.{u} (GrpCat.of (Zmod.{u} 3))
        ⟨(cls 3 1, cls 3 1 ^ 2), cls_root 3, rfl⟩ ∧
      IsUniversalElement twoExchanges.{u} (GrpCat.of S3.{u}) ⟨(s, t), s_sq, t_sq, st_cube⟩) ∧
    (∀ (B : Type u) [Group B] (b : B), b ^ 4 = 1 ∧ b ^ 6 = 1 ↔ b ^ 2 = 1) ∧
    (let b : Zmod.{u} 2 × Zmod.{u} 2 := (cls 2 1, 1)
      let c : Zmod.{u} 2 × Zmod.{u} 2 := (1, cls 2 1)
      [1, b, c, b * c].Nodup) ∧
    (∀ (B : Type u) [Group B] (b c : B), b ^ 2 = 1 ∧ c ^ 2 = 1 ∧ (b * c) ^ 3 = 1 →
      b * c * b = c * b * c) ∧
    ([1, s.{u}, t, s * t, t * s, s * t * s].Nodup ∧
      ∀ x : S3.{u}, x ∈ [1, s, t, s * t, t * s, s * t * s]) := by
  refine ⟨⟨size_of fourAndSix_universal (card_Zmod 2), size_of commutingExchanges_universal ?_,
    size_of cubeAndSquare_universal (card_Zmod 3), size_of twoExchanges_universal card_S3⟩,
    ⟨fourAndSix_universal, commutingExchanges_universal, cubeAndSquare_universal, twoExchanges_universal⟩,
    fun _ _ => four_six, ?_, fun _ _ _ _ => braid, ?_, ?_⟩
  · exact (Nat.card_prod _ _).trans (by rw [card_Zmod])
  · have ne : cls.{u} 2 1 ≠ 1 := fun h => by
      have := (cls_eq.{u} 2 1 0).1 (h.trans (by rw [cls_power 2 0, zpow_zero]))
      omega
    simp [Prod.ext_iff, ne, ne.symm]
  · have := (show [1, swap 0 1, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1,
      swap 0 1 * swap 1 2 * swap (0 : Fin 3) 1].Nodup by decide).map
        (f := (ULift.up : Perm (Fin 3) → S3.{u})) ULift.up_injective
    exact this
  · intro x
    have := List.mem_map_of_mem (f := (ULift.up : Perm (Fin 3) → S3.{u}))
      ((show ∀ p : Perm (Fin 3), p ∈ [1, swap 0 1, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1,
        swap 0 1 * swap 1 2 * swap 0 1] by decide) x.down)
    exact this

/-! ### How many rules are there? -/

/-- The number of rules that get an answer to `F` and give back an answer to `G` is the number of answers to
`G` in the one group with the universal answer to `F`. -/
theorem count {F : GrpCat.{u} ⥤ Type u} (G : GrpCat.{u} ⥤ Type u) {X : GrpCat.{u}} {x : F.obj X}
    (hx : IsUniversalElement F X x) : Nat.card (F ⟶ G) = Nat.card (G.obj X) :=
  Nat.card_congr (Equiv.ofBijective _ (rules_bijective G hx))

/-- In `S3` the elements with `d³ = 1` are the neutral one and the two rotations. -/
theorem rotations : ∀ d : Perm (Fin 3), d ^ 3 = 1 ↔ d = 1 ∨ d = finRotate 3 ∨ d = (finRotate 3)⁻¹ := by
  decide

/-- `count-rules`: the numbers are `4`, `9`, `1` and `3`. A rule is a natural transformation `F ⟶ G`, where
`F` says what is given (`roots n` are the `b` with `b ^ n = 1`, `U` all elements, `pairs` the commuting pairs)
and `G` what is given back. The second part says that this is a rule in the sense of the drill: a family of
maps, one for each group, such that with the answer `y` for `x` the image of `x` has the image of `y` as its
answer. The third part says for all questions that what is given back for the universal answer decides the
rule and is free. The last parts are the explanation: which groups they are, that in `Z/3` all pairs commute,
that in the integers only `0` has a finite order, and which elements of `S3` have `d³ = 1`. -/
theorem count_rules :
    (Nat.card (commutingExchanges.{u} ⟶ U.{u}) = 4 ∧ Nat.card (roots.{u} 3 ⟶ pairs.{u}) = 9 ∧
      Nat.card (U.{u} ⟶ roots.{u} 2) = 1 ∧ Nat.card (twoExchanges.{u} ⟶ roots.{u} 3) = 3) ∧
    (∀ (F G : GrpCat.{u} ⥤ Type u) (r : ∀ B, F.obj B → G.obj B),
      (∃! α : F ⟶ G, ∀ B x, α.app B x = r B x) ↔
        ∀ (B C : GrpCat.{u}) (f : B ⟶ C) (x : F.obj B) (y : G.obj B),
          r B x = y → r C (F.map f x) = G.map f y) ∧
    (∀ (F G : GrpCat.{u} ⥤ Type u) (X : GrpCat.{u}) (x : F.obj X), IsUniversalElement F X x →
      ∀ y : G.obj X, ∃! α : F ⟶ G, α.app X x = y) ∧
    (IsUniversalElement commutingExchanges.{u} (GrpCat.of (Zmod.{u} 2 × Zmod.{u} 2))
        ⟨((cls 2 1, 1), (1, cls 2 1)), square_pair⟩ ∧
      IsUniversalElement (roots.{u} 3) (GrpCat.of (Zmod.{u} 3)) ⟨cls 3 1, cls_root 3⟩ ∧
      IsUniversalElement U.{u} (GrpCat.of Z.{u}) (num 1) ∧
      IsUniversalElement twoExchanges.{u} (GrpCat.of S3.{u}) ⟨(s, t), s_sq, t_sq, st_cube⟩) ∧
    (∀ b c : Zmod.{u} 3, b * c = c * b) ∧
    (∀ (z : Z.{u}) (n : ℕ), 1 ≤ n → (z ^ n = 1 ↔ z = num 0)) ∧
    ∀ d : S3.{u}, d ^ 3 = 1 ↔ d = 1 ∨ d = ⟨finRotate 3⟩ ∨ d = ⟨(finRotate 3)⁻¹⟩ := by
  have finite_order : ∀ (z : Z.{u}) (n : ℕ), 1 ≤ n → (z ^ n = 1 ↔ z = num 0) := by
    refine fun z n hn => ⟨fun h => ?_, fun h => h ▸ one_pow n⟩
    have h' : n • value z = 0 := congrArg value h
    rcases smul_eq_zero.1 h' with h0 | h0
    · omega
    · exact ULift.ext h0
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun F G r => ⟨?_, fun h => ?_⟩,
    fun F G X x hx y => (rules_bijective G hx).existsUnique y,
    ⟨commutingExchanges_universal, roots_universal 3, elements_universal, twoExchanges_universal⟩,
    mul_comm, finite_order, fun d => ?_⟩
  · rw [count _ commutingExchanges_universal]
    exact (Nat.card_prod _ _).trans (by rw [card_Zmod])
  · rw [count _ (roots_universal 3)]
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv
      fun p : Zmod.{u} 3 × Zmod.{u} 3 => mul_comm p.1 p.2)).trans ?_
    exact (Nat.card_prod _ _).trans (by rw [card_Zmod])
  · rw [count _ elements_universal, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (((finite_order a.1 2 (by decide)).1 a.2).trans
      ((finite_order b.1 2 (by decide)).1 b.2).symm)⟩, ⟨⟨1, one_pow 2⟩⟩⟩
  · rw [count _ twoExchanges_universal]
    have e : {d : S3.{u} // d ^ 3 = 1} ≃ {d : Perm (Fin 3) // d ^ 3 = 1} :=
      Equiv.ulift.subtypeEquiv fun d => ⟨fun h => congrArg ULift.down h, fun h => ULift.ext h⟩
    refine (Nat.card_congr e).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide
  · rintro ⟨α, hα, -⟩ B C f x _ rfl
    rw [← hα, ← hα]
    exact ConcreteCategory.congr_hom (α.naturality f) x
  · refine ⟨{ app := fun B => TypeCat.ofHom (r B), naturality := fun B C f => ?_ }, fun _ _ => rfl,
      fun β hβ => ?_⟩
    · ext x
      exact h B C f x _ rfl
    · ext B x
      exact hβ B x
  · have h := rotations d.down
    constructor
    · intro e
      rcases h.1 (congrArg ULift.down e) with e | e | e
      · exact Or.inl (ULift.ext e)
      · exact Or.inr (Or.inl (ULift.ext e))
      · exact Or.inr (Or.inr (ULift.ext e))
    · rintro (rfl | rfl | rfl)
      · exact one_pow 3
      · exact ULift.ext (by decide)
      · exact ULift.ext (by decide)

end Arche.Drills.Items.AskOneGroup
