import Arche.Lessons.Next.N9Corners.Rectangles
import Arche.Lessons.First.W2Structures.Signatures
import Mathlib.Data.ZMod.Basic

/-! # Latin squares, and three small corners -/

namespace Arche.Lessons.Next.N9Corners.Latin
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff
open Arche.Lessons.UniversalAlgebra.Malcev (Three at3 Identities identities_iff)
open SharedA Rectangles
universe v

/-! ## Latin squares -/

/-- The symbols `·`, `\` and `/`. -/
inductive LSym | mul | ldiv | rdiv

def latinSig : Signature.{0} := ⟨LSym, fun _ => 2⟩

/-- A set with three operations `x y`, `x \ y` and `x / y`. -/
def latinAlg (S : Type) (m l r : S → S → S) : Alg.{0,0} latinSig where
  carrier := S
  op
  | .mul, a => m (a (0 : Fin 2)) (a (1 : Fin 2))
  | .ldiv, a => l (a (0 : Fin 2)) (a (1 : Fin 2))
  | .rdiv, a => r (a (0 : Fin 2)) (a (1 : Fin 2))

section
variable {X : Type}
def mT (t u : Term latinSig X) : Term latinSig X := .app .mul (![t, u] : Fin 2 → _)
def lT (t u : Term latinSig X) : Term latinSig X := .app .ldiv (![t, u] : Fin 2 → _)
def rT (t u : Term latinSig X) : Term latinSig X := .app .rdiv (![t, u] : Fin 2 → _)
end

/-- `x(x\y) ≈ y`, `x\(xy) ≈ y`, `(y/x)x ≈ y` and `(yx)/x ≈ y`. -/
def latinLaws : Set (Term latinSig ℕ × Term latinSig ℕ) :=
  {(mT (.var 0) (lT (.var 0) (.var 1)), .var 1), (lT (.var 0) (mT (.var 0) (.var 1)), .var 1),
    (mT (rT (.var 1) (.var 0)) (.var 0), .var 1), (rT (mT (.var 1) (.var 0)) (.var 0), .var 1)}

/-- `ux = b` and `yu = b` have exactly one solution each. -/
def IsLatin {S : Type} (m : S → S → S) : Prop :=
  (∀ u b, ∃! x, m u x = b) ∧ ∀ u b, ∃! y, m y u = b

/-- A Latin square with `u\b` for the solution of `ux = b` and `b/u` for that of `yu = b`. -/
def LatinAlg (A : Alg.{0,0} latinSig) : Prop :=
  ∃ (S : Type) (m l r : S → S → S), A = latinAlg S m l r ∧ IsLatin m ∧
    (∀ u b, m u (l u b) = b) ∧ ∀ u b, m (r b u) u = b

/-- Every algebra has the form `latinAlg`. -/
lemma alg_eq (A : Alg.{0,0} latinSig) : ∃ (S : Type) (m l r : S → S → S), A = latinAlg S m l r := by
  refine ⟨A.carrier, fun x y => A.op .mul (![x, y] : Fin 2 → _),
    fun x y => A.op .ldiv (![x, y] : Fin 2 → _), fun x y => A.op .rdiv (![x, y] : Fin 2 → _), ?_⟩
  refine congrArg (Alg.mk A.carrier) (funext fun c => funext fun a => ?_)
  cases c <;> exact congrArg (A.op _) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

/-- The four identities describe the Latin squares with these two further operations. -/
lemma latin_defined : DefinedBy LatinAlg latinLaws := by
  intro A
  constructor
  · rintro ⟨S, m, l, r, rfl, ⟨h1, h2⟩, hl, hr⟩ p (rfl | rfl | rfl | rfl) a
    · exact hl (a 0) (a 1)
    · exact (h1 (a 0) (m (a 0) (a 1))).unique (hl _ _) rfl
    · exact hr (a 0) (a 1)
    · exact (h2 (a 0) (m (a 1) (a 0))).unique (hr _ _) rfl
  · intro h
    obtain ⟨S, m, l, r, rfl⟩ := alg_eq A
    let ev (x y : S) : ℕ → S := fun i => if i = 0 then x else y
    have e1 (x y : S) : m x (l x y) = y := h _ (.inl rfl) (ev x y)
    have e2 (x y : S) : l x (m x y) = y := h _ (.inr (.inl rfl)) (ev x y)
    have e3 (x y : S) : m (r y x) x = y := h _ (.inr (.inr (.inl rfl))) (ev x y)
    have e4 (x y : S) : r (m y x) x = y := h _ (.inr (.inr (.inr rfl))) (ev x y)
    exact ⟨S, m, l, r, rfl, ⟨fun u b => ⟨l u b, e1 u b, fun x hx => by rw [← hx, e2]⟩,
      fun u b => ⟨r b u, e3 u b, fun y hy => by rw [← hy, e4]⟩⟩, e1, e3⟩

/-- `p(x,y,z) = (x/(y\y))·(y\z)`. -/
def latinTerm : Term latinSig Three.{0} :=
  mT (rT (.var .x) (lT (.var .y) (.var .y))) (lT (.var .y) (.var .z))

/-- `alg.corners.eg-latin`. -/
theorem latin :
    (∀ (S : Type) (m : S → S → S), IsLatin m ↔
      (∀ u, Function.Bijective fun x => m u x) ∧ ∀ u, Function.Bijective fun y => m y u) ∧
    DefinedBy LatinAlg latinLaws ∧
    (∀ (S : Type) (m l r : S → S → S) (x y z : S),
      at3 (A := latinAlg S m l r) latinTerm x y z = m (r x (l y y)) (l y z)) ∧
    (∀ A, LatinAlg A → Identities A latinTerm) ∧
    ∀ (G : Type) [Group G],
      LatinAlg (latinAlg G (fun x y => x * y) (fun y z => y⁻¹ * z) fun b u => b * u⁻¹) ∧
      ∀ x y z : G, y⁻¹ * y = 1 ∧
        at3 (A := latinAlg G (fun x y => x * y) (fun y z => y⁻¹ * z) fun b u => b * u⁻¹)
          latinTerm x y z = x * y⁻¹ * z := by
  refine ⟨fun S m => ?_, latin_defined, fun _ _ _ _ _ _ _ => rfl, ?_, fun G _ => 
    ⟨?_, fun x y z => ⟨inv_mul_cancel y, ?_⟩⟩⟩
  · simp only [IsLatin, Function.bijective_iff_existsUnique]
  · intro A hA
    have laws := (latin_defined A).mp hA
    obtain ⟨S, m, l, r, rfl, -, hl, hr⟩ := hA
    refine (identities_iff _ _).mpr ⟨fun (x y : S) => hr (l y y) x, fun (x z : S) => ?_⟩
    -- `x (x\x) = x`, so `x/(x\x) = x` by the fourth identity
    have e4 (x y : S) : r (m y x) x = y :=
      laws _ (.inr (.inr (.inr rfl))) fun i => if i = 0 then x else y
    have e : r x (l x x) = x := by
      have := e4 (l x x) x
      rwa [hl] at this
    change m (r x (l x x)) (l x z) = z
    rw [e, hl]
  · exact ⟨G, _, _, _, rfl, ⟨fun u b => ⟨u⁻¹ * b, mul_inv_cancel_left u b, fun x hx => by simp [← hx]⟩,
      fun u b => ⟨b * u⁻¹, inv_mul_cancel_right b u, fun y hy => by simp [← hy]⟩⟩,
      fun u b => mul_inv_cancel_left u b, fun u b => inv_mul_cancel_right b u⟩
  · change x * (y⁻¹ * y)⁻¹ * (y⁻¹ * z) = x * y⁻¹ * z
    rw [inv_mul_cancel, inv_one, mul_one, mul_assoc]

/-! ## Find the fourth corner -/

open Arche.Lessons.First.W2Structures.Signatures (latticeSig latticeAlg)

/-- The pairs (`n` modulo `4`, `n` modulo `6`). -/
def pairs : Set (ZMod 4 × ZMod 6) := {p | ∃ n : ℤ, p = ((n : ZMod 4), (n : ZMod 6))}

def f42 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
def g62 : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide) _

/-- Step 1. The twelve different pairs of `0, …, 11` are all pairs with `f a = g b`. -/
lemma pairs_eq : pairs = {p | f42 p.1 = g62 p.2} := by
  let S : Finset (ZMod 4 × ZMod 6) :=
    (Finset.range 12).image fun n : ℕ => ((n : ZMod 4), (n : ZMod 6))
  let T : Finset (ZMod 4 × ZMod 6) := Finset.univ.filter fun p => f42 p.1 = g62 p.2
  have sat (n : ℤ) : f42 n = g62 n := by rw [map_intCast, map_intCast]
  have sub : S ⊆ T := by
    intro p hp
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have cT : T.card = 12 := by decide
  have cS : S.card = 12 := by decide
  have eq : S = T := Finset.eq_of_subset_of_card_le sub (by rw [cS, cT])
  ext p
  constructor
  · rintro ⟨n, rfl⟩
    exact sat n
  · intro h
    have : p ∈ S := eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp this
    exact ⟨n, by simp⟩

/-- Step 2. The relation `a ≤ b` on the lattice `{0,1}` is a subalgebra. -/
def leLattice : Subalg (pair (latticeAlg (Fin 2)) (latticeAlg (Fin 2))) where
  set := {p | @LE.le (Fin 2) _ p.1 p.2}
  closed c a h := by
    match c, a, h with
    | .meet, _, h => exact inf_le_inf (α := Fin 2) (h (0 : Fin 2)) (h (1 : Fin 2))
    | .join, _, h => exact sup_le_sup (α := Fin 2) (h (0 : Fin 2)) (h (1 : Fin 2))

lemma le_not_cong : ¬ IsCong leLattice := by
  rintro ⟨α, h⟩
  have k := α.equiv.symm ((h (0 : Fin 2) (1 : Fin 2)).mpr (show (0 : Fin 2) ≤ 1 by decide))
  exact absurd (show (1 : Fin 2) ≤ 0 from (h _ _).mp k) (by decide)

/-- The term `x y⁻¹ z`. -/
def groupTerm : Term (gSig Empty) Three.{0} := mulT (mulT (.var .x) (invT (.var .y))) (.var .z)

lemma group_term (G : Type v) [Group G] : Identities (grp G) groupTerm :=
  (identities_iff _ _).mpr ⟨fun (a b : G) => inv_mul_cancel_right a b,
    fun (a b : G) => show a * a⁻¹ * b = b by rw [mul_inv_cancel, one_mul]⟩

/-- Step 3. The relation `≤` as a subalgebra of `G × G`. -/
def leGroup (G : Type v) [Group G] [PartialOrder G]
    (mul : ∀ a b c d : G, a ≤ b → c ≤ d → a * c ≤ b * d) (inv : ∀ a b : G, a ≤ b → a⁻¹ ≤ b⁻¹) :
    Subalg (pair (grp G) (grp G)) where
  set := {p | @LE.le G _ p.1 p.2}
  closed c a h := by
    match c, a, h with
    | .inl .mul, _, h => exact mul _ _ _ _ (h (0 : Fin 2)) (h (1 : Fin 2))
    | .inl .inv, _, h => exact inv _ _ (h (0 : Fin 1))
    | .inl .one, _, _ => exact le_refl (1 : G)

/-- `x.alg.corners.fourth.solution`. (a) The corners, the missing one, and the common quotient
`ℤ/2`. (b) The relation `≤` on `{0,1}`, and that no term has the two identities in all lattices,
nor already on `{0,1}`. (c) An order that respects products and inverses is equality. -/
theorem fourth :
    ((((1 : ℤ) : ZMod 4), ((1 : ℤ) : ZMod 6)) = (1, 1) ∧
      (((7 : ℤ) : ZMod 4), ((7 : ℤ) : ZMod 6)) = (3, 1) ∧
      (((11 : ℤ) : ZMod 4), ((11 : ℤ) : ZMod 6)) = (3, 5) ∧
      (1 - 7 + 11 : ℤ) = 5 ∧ (((5 : ℤ) : ZMod 4), ((5 : ℤ) : ZMod 6)) = (1, 5) ∧
      ((1, 5) : ZMod 4 × ZMod 6) ∈ pairs ∧
      Function.Surjective f42 ∧ Function.Surjective g62 ∧ pairs = {p | f42 p.1 = g62 p.2} ∧
      pairs = {p | (Even p.1.val ∧ Even p.2.val) ∨ (Odd p.1.val ∧ Odd p.2.val)}) ∧
    ((∀ a : Fin 2, (a, a) ∈ leLattice.set) ∧
      leLattice.set = {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (1 : Fin 2))} ∧
      ¬ IsCong leLattice ∧
      (¬ ∃ p : Term latticeSig Three.{0}, Identities (latticeAlg (Fin 2)) p) ∧
      ¬ ∃ p : Term latticeSig Three.{0}, ∀ (L : Type) [Lattice L], Identities (latticeAlg L) p) ∧
    ∀ (G : Type v) [Group G] [PartialOrder G],
      (∀ a b c d : G, a ≤ b → c ≤ d → a * c ≤ b * d) → (∀ a b : G, a ≤ b → a⁻¹ ≤ b⁻¹) →
        ∀ a b : G, a ≤ b → a = b := by
  have diag : ∀ a : Fin 2, (a, a) ∈ leLattice.set := fun a => le_refl a
  have no : ¬ ∃ p : Term latticeSig Three.{0}, Identities (latticeAlg (Fin 2)) p :=
    fun ⟨_, hp⟩ => le_not_cong (cong_of_corners (corners_of_term hp hp leLattice) diag)
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, ⟨5, by decide⟩, by decide,
    by decide, pairs_eq, ?_⟩, ⟨diag, ?_, le_not_cong, no, fun ⟨p, hp⟩ => no ⟨p, hp _⟩⟩, ?_⟩
  · rw [pairs_eq]
    ext ⟨a, b⟩
    revert a b
    decide
  · ext ⟨a, b⟩
    revert a b
    change ∀ a b : Fin 2, a ≤ b ↔ (a, b) ∈ ({(0, 0), (0, 1), (1, 1)} : Set (Fin 2 × Fin 2))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · intro G _ _ mul inv a b h
    obtain ⟨α, hα⟩ := cong_of_corners
      (corners_of_term (group_term G) (group_term G) (leGroup G mul inv)) fun a : G => le_refl a
    exact le_antisymm h ((hα b a).mp (α.equiv.symm ((hα a b).mpr h)))

end Arche.Lessons.Next.N9Corners.Latin
