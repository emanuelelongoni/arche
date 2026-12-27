import Arche.Lessons.Next.N9Corners.SmallPieces
import Arche.Lessons.First.W2Structures.Diamond
import Arche.Lessons.First.W2Structures.IrreducibleGroups

/-! # Told apart by laws

Atom: `x.alg.corners.same-laws.solution`. The diamond is the lattice `M₃` of
`x.alg.structures.diamond`, with `a, b, c` for the elements `p, q, r` of the problem. -/

namespace Arche.Lessons.Next.N9Corners.SameLaws
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.UniversalAlgebra.Birkhoff
open Arche.Lessons.UniversalAlgebra.Malcev hiding latticeSig
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.Signatures (latticeSig latticeAlg)
open Arche.Lessons.First.W2Structures.OneClass (eqCong)
open Arche.Lessons.First.W2Structures.Subdirect
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abSig abAlg)
open Arche.Lessons.First.W2Structures.Diamond (M₃ ofTest spreading)
open SharedB SmallPieces
universe x

/-! ## Step 1 -/

/-- A homomorphism of abelian groups, as a homomorphism of algebras. -/
def abHom {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    Hom (abAlg G) (abAlg H) where
  toFun := f
  map_op
    | .zero, _ => f.map_zero
    | .neg, _ => f.map_neg _
    | .add, _ => f.map_add _ _

/-- `ℤ/4` inside `ℤ/4 ⊕ ℤ/2`. -/
def into : ZMod 4 →+ ZMod 4 × ZMod 2 := AddMonoidHom.inl _ _

/-- `ℤ/4 ⊕ ℤ/2` inside `ℤ/4 ⊕ ℤ/4`. -/
def double : ZMod 4 × ZMod 2 →+ ZMod 4 × ZMod 4 :=
  AddMonoidHom.mk' (fun p => (p.1, 2 * (p.2.val : ZMod 4))) (by decide)

lemma into_injective : Function.Injective into := by decide
lemma double_injective : Function.Injective double := by decide

/-- The image consists of the pairs with an even second entry. -/
lemma double_range : ∀ p : ZMod 4 × ZMod 4, (∃ q, double q = p) ↔ Even p.2 := by
  unfold Even
  decide

lemma groups_same {X : Type x} (t t' : Term abSig X) :
    Holds (abAlg (ZMod 4)) t t' ↔ Holds (abAlg (ZMod 4 × ZMod 2)) t t' := by
  constructor
  · intro h
    let c : Bool → (ZMod 4 × ZMod 4 →+ ZMod 4) :=
      fun b => if b then AddMonoidHom.fst _ _ else AddMonoidHom.snd _ _
    have sq : Holds (abAlg (ZMod 4 × ZMod 4)) t t' := by
      refine holds_of_separated (I := Bool) (A := fun _ => abAlg (ZMod 4)) (fun b => abHom (c b))
        (fun p q e => ?_) fun _ => h
      have h1 : (show ZMod 4 × ZMod 4 from p).1 = (show ZMod 4 × ZMod 4 from q).1 := e true
      have h2 : (show ZMod 4 × ZMod 4 from p).2 = (show ZMod 4 × ZMod 4 from q).2 := e false
      exact Prod.ext h1 h2
    exact holds_of_separated (I := Unit) (fun _ => abHom double)
      (fun _ _ e => double_injective (e ())) fun _ => sq
  · intro h
    exact holds_of_separated (I := Unit) (fun _ => abHom into)
      (fun _ _ e => into_injective (e ())) fun _ => h

/-! ## Step 2 -/

def meetT (p q : Term latticeSig Three) : Term latticeSig Three := .app .meet (![p, q] : Fin 2 → _)
def joinT (p q : Term latticeSig Three) : Term latticeSig Three := .app .join (![p, q] : Fin 2 → _)

/-- The term `(x ∧ y) ∨ (y ∧ z) ∨ (z ∧ x)`. -/
def latticeVote : Term latticeSig Three :=
  joinT (joinT (meetT (.var .x) (.var .y)) (meetT (.var .y) (.var .z))) (meetT (.var .z) (.var .x))

lemma lattice_majority (L : Type) [Lattice L] : Majority (latticeAlg L) latticeVote := by
  rw [majority_iff]
  intro (a : L) (b : L)
  refine ⟨show (a ⊓ a) ⊔ (a ⊓ b) ⊔ (b ⊓ a) = a from ?_, show (a ⊓ b) ⊔ (b ⊓ a) ⊔ (a ⊓ a) = a from ?_,
    show (b ⊓ a) ⊔ (a ⊓ a) ⊔ (a ⊓ b) = a from ?_⟩ <;> simp [inf_comm b a]

/-- An algebra with two elements has only two congruences, so it is irreducible. -/
lemma two_irreducible {τ : Signature} (A : Alg.{0,0} τ) (h : Nat.card A = 2) : Irreducible A := by
  obtain ⟨a, b, ne, all⟩ := Nat.card_eq_two_iff.mp h
  have all (z : A) : z = a ∨ z = b := by
    have : z ∈ ({a, b} : Set A) := all ▸ trivial
    exact this
  refine (irreducible_iff_least A).mpr ⟨⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial,
    fun _ _ => trivial⟩, fun _ _ _ _ => trivial⟩, fun e => ne ((eq_eqCong_iff _).mp e a b trivial),
    fun β hβ => ?_⟩
  have hab : β.rel a b := by
    by_contra n
    refine hβ ((eq_eqCong_iff β).mpr fun c d r => ?_)
    rcases all c with rfl | rfl <;> rcases all d with rfl | rfl
    · rfl
    · exact absurd r n
    · exact absurd (β.equiv.symm r) n
    · rfl
  intro c d _
  rcases all c with rfl | rfl <;> rcases all d with rfl | rfl
  · exact β.equiv.refl _
  · exact hab
  · exact β.equiv.symm hab
  · exact β.equiv.refl _

/-- A lattice with two elements is isomorphic to `{0,1}`. -/
lemma two_iso (L : Type) [Lattice L] (h : Nat.card L = 2) :
    Isomorphic (latticeAlg (Fin 2)) (latticeAlg L) := by
  obtain ⟨a, b, ne, all⟩ := Nat.card_eq_two_iff.mp h
  have lt : a ⊓ b < a ⊔ b := inf_lt_sup.mpr ne
  have all (z : L) : z = a ⊓ b ∨ z = a ⊔ b := by
    have mem (z : L) : z = a ∨ z = b := by
      have : z ∈ ({a, b} : Set L) := all ▸ trivial
      exact this
    rcases mem (a ⊓ b) with h1 | h1 <;> rcases mem (a ⊔ b) with h2 | h2
    · exact absurd (h1.trans h2.symm) lt.ne
    · rw [h1, h2]; exact mem z
    · rw [h1, h2]; exact (mem z).symm
    · exact absurd (h1.trans h2.symm) lt.ne
  let f : Fin 2 → L := ![a ⊓ b, a ⊔ b]
  have mono : Monotone f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact lt.le
    · exact absurd hij (by decide)
    · exact le_rfl
  refine ⟨⟨f, fun | .meet, _ => mono.map_inf _ _ | .join, _ => mono.map_sup _ _⟩, fun i j e => ?_, fun z => ?_⟩
  · have e : f i = f j := e
    change Fin 2 at i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd e lt.ne
    · exact absurd e lt.ne'
    · rfl
  · rcases all z with rfl | rfl
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

lemma one_lt_card {τ : Signature} {A : Alg.{0,0} τ} [Finite A] (h : Irreducible A) :
    1 < Nat.card A := by
  by_contra n
  have : Subsingleton A := Finite.card_le_one_iff_subsingleton.mp (by omega)
  exact not_irreducible_of_subsingleton A (fun a b => Subsingleton.elim a b) h

/-- Step 2, part (b). -/
lemma two_only (L : Type) [Lattice L] : (Irreducible (latticeAlg L) ∧
    ∀ t t' : Term latticeSig ℕ, Holds (latticeAlg (Fin 2)) t t' → Holds (latticeAlg L) t t') ↔
    Nat.card L = 2 := by
  constructor
  · rintro ⟨irr, laws⟩
    have : Finite (latticeAlg (Fin 2)) := inferInstanceAs (Finite (Fin 2))
    obtain ⟨-, fin, le⟩ := (small_pieces _ _ (lattice_majority (Fin 2))).1 _ irr laws
    have le : Nat.card L ≤ Nat.card (Fin 2) := le
    have lt : 1 < Nat.card L := one_lt_card irr
    rw [Nat.card_fin] at le
    omega
  · intro h
    refine ⟨two_irreducible _ h, fun t t' k => ?_⟩
    obtain ⟨f, hf⟩ := two_iso L h
    exact holds_image f hf.2 k

/-! ## Step 3: the pentagon -/

/-- The set `{0, a, c, b, 1}`. -/
inductive N₅ | bot | a | c | b | top
  deriving DecidableEq, Fintype

namespace N₅
/-- `0 < a < c < 1` and `0 < b < 1`. -/
instance : LE N₅ := ⟨fun x y => x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = c)⟩
instance : DecidableLE N₅ := fun x y =>
  inferInstanceAs (Decidable (x = bot ∨ y = top ∨ x = y ∨ (x = a ∧ y = c)))

instance : Lattice N₅ where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  inf x y := if x ≤ y then x else if y ≤ x then y else bot
  sup x y := if x ≤ y then y else if y ≤ x then x else top
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
end N₅
open N₅

/-- The relation that relates only `a` and `c`, beside equal elements. -/
def onlyAC (x y : N₅) : Prop := x = y ∨ (x = a ∧ y = c) ∨ (x = c ∧ y = a)
instance : DecidableRel onlyAC := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ (x = a ∧ y = c) ∨ (x = c ∧ y = a)))

/-- It is a congruence, tested with one entry of a meet or join at a time. -/
def leastN : Cong (latticeAlg N₅) :=
  ofTest onlyAC ⟨by decide, by decide, by decide⟩ (by decide) (by decide)

section
open Arche.Lessons.First.W2Structures.Diamond (refl symm trans meet join)

/-- A congruence that relates `x` and `y` relates the elements between `x ∧ y` and `x ∨ y`. -/
lemma between {L : Type} [Lattice L] (α : Cong (latticeAlg L)) {x y u v : L} (h : α.rel x y)
    (h1 : x ⊓ y ≤ u) (h2 : u ≤ v) (h3 : v ≤ x ⊔ y) : α.rel u v := by
  have k : α.rel (x ⊓ y : L) (x ⊔ y : L) := by
    have k1 := meet α h (refl α y)
    have k2 := join α h (refl α y)
    rw [inf_idem] at k1
    rw [sup_idem] at k2
    exact trans α k1 (symm α k2)
  have k := meet α (join α k (refl α u)) (refl α v)
  rwa [sup_eq_right.mpr h1, inf_eq_left.mpr h2, sup_eq_left.mpr (h2.trans h3),
    inf_eq_right.mpr h3] at k

/-- Step 3. A congruence on the pentagon that relates two different elements relates `a`, `c`. -/
lemma relates_ac (α : Cong (latticeAlg N₅)) {x y : N₅} (h : α.rel x y) (ne : x ≠ y) :
    α.rel N₅.a N₅.c := by
  -- if `b` and `1` are related, so are `0 = b ∧ c` and `c = 1 ∧ c`, and with them `a`
  have b1 (h : α.rel N₅.b N₅.top) : α.rel N₅.a N₅.c :=
    between α (meet α h (refl α N₅.c)) (by decide) (by decide) (by decide)
  -- if `0` and `b` are related, so are `a = 0 ∨ a` and `1 = b ∨ a`, and with them `c`
  have b0 (h : α.rel N₅.bot N₅.b) : α.rel N₅.a N₅.c :=
    between α (join α h (refl α N₅.a)) (by decide) (by decide) (by decide)
  have cases : ∀ x y : N₅, x ≠ y → (x ⊓ y ≤ N₅.a ∧ N₅.c ≤ x ⊔ y) ∨
      (x ⊓ y ≤ N₅.bot ∧ N₅.a ≤ x ⊔ y) ∨ (x ⊓ y ≤ N₅.c ∧ N₅.top ≤ x ⊔ y) ∨
      (x ⊓ y ≤ N₅.bot ∧ N₅.b ≤ x ⊔ y) ∨ (x ⊓ y ≤ N₅.b ∧ N₅.top ≤ x ⊔ y) := by decide
  rcases cases x y ne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact between α h h1 (by decide) h2
  · -- `0` and `a` related: so are `b = 0 ∨ b` and `1 = a ∨ b`
    exact b1 (join α (between α h h1 (by decide) h2) (refl α N₅.b))
  · -- `c` and `1` related: so are `0 = c ∧ b` and `b = 1 ∧ b`
    exact b0 (meet α (between α h h1 (by decide) h2) (refl α N₅.b))
  · exact b0 (between α h h1 (by decide) h2)
  · exact b1 (between α h h1 (by decide) h2)
end

lemma leastN_ne : leastN ≠ eqCong _ := fun e =>
  (by decide : N₅.a ≠ N₅.c) ((eq_eqCong_iff _).mp e N₅.a N₅.c (.inr (.inl ⟨rfl, rfl⟩)))

lemma exists_rel {τ : Signature} {A : Alg.{0,0} τ} {β : Cong A} (h : β ≠ eqCong A) :
    ∃ x y, β.rel x y ∧ x ≠ y := by
  by_contra n
  push Not at n
  exact h ((eq_eqCong_iff β).mpr n)

lemma leastN_le (β : Cong (latticeAlg N₅)) (h : β ≠ eqCong _) : leastN ≤ β := by
  obtain ⟨x, y, r, ne⟩ := exists_rel h
  have ac := relates_ac β r ne
  rintro u v (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact β.equiv.refl _
  · exact ac
  · exact β.equiv.symm ac

lemma pentagon_irreducible : Irreducible (latticeAlg N₅) :=
  (irreducible_iff_least _).mpr ⟨leastN, leastN_ne, leastN_le⟩

/-! ## Step 4: the diamond -/

/-- Step 4. Only equality and the relation of all pairs are congruences. -/
lemma diamond_all (β : Cong (latticeAlg M₃)) (h : β ≠ eqCong _) (u v : M₃) : β.rel u v := by
  obtain ⟨x, y, r, ne⟩ := exists_rel h
  exact spreading β r ne u v

lemma diamond_irreducible : Irreducible (latticeAlg M₃) :=
  (irreducible_iff_least _).mpr ⟨⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial,
    fun _ _ => trivial⟩, fun _ _ _ _ => trivial⟩,
    fun e => (by decide : M₃.bot ≠ M₃.top) ((eq_eqCong_iff _).mp e M₃.bot M₃.top trivial),
    fun β h u v _ => diamond_all β h u v⟩

/-! ## Step 5 -/

/-- Step 5. Only in the pentagon are two of the three elements between `0` and `1` comparable. -/
lemma not_iso : ¬ Isomorphic (latticeAlg N₅) (latticeAlg M₃) := by
  rintro ⟨f, inj, -⟩
  let F : N₅ → M₃ := f
  have mono {x y : N₅} (h : x < y) : F x < F y := by
    have e : F (x ⊓ y) = F x ⊓ F y := f.map_op .meet ![x, y]
    rw [inf_eq_left.mpr h.le] at e
    exact lt_of_le_of_ne (inf_eq_left.mp e.symm) fun e => h.ne (inj e)
  have none : ∀ x y z w : M₃, ¬ ((x ≤ y ∧ x ≠ y) ∧ (y ≤ z ∧ y ≠ z) ∧ (z ≤ w ∧ z ≠ w)) := by decide
  have m1 := mono (show N₅.bot < N₅.a from lt_of_le_of_ne (by decide) (by decide))
  have m2 := mono (show N₅.a < N₅.c from lt_of_le_of_ne (by decide) (by decide))
  have m3 := mono (show N₅.c < N₅.top from lt_of_le_of_ne (by decide) (by decide))
  exact none _ _ _ _ ⟨⟨m1.le, m1.ne⟩, ⟨m2.le, m2.ne⟩, m3.le, m3.ne⟩

/-- If the laws of a finite lattice hold in an irreducible lattice with as many elements, the two
are isomorphic. -/
lemma iso_of_laws {K L : Type} [Lattice K] [Lattice L] [Finite K]
    (irr : Irreducible (latticeAlg L)) (h : Nat.card K ≤ Nat.card L)
    (laws : ∀ t t' : Term latticeSig ℕ, Holds (latticeAlg K) t t' → Holds (latticeAlg L) t t') :
    Isomorphic (latticeAlg K) (latticeAlg L) := by
  have : Finite (latticeAlg K) := inferInstanceAs (Finite K)
  obtain ⟨⟨S, g, hg⟩, -⟩ := (small_pieces _ _ (lattice_majority K)).1 _ irr laws
  exact iso_of_card S g hg h

lemma five_N : Nat.card N₅ = 5 := by rw [Nat.card_eq_fintype_card]; rfl
lemma five_M : Nat.card M₃ = 5 := by rw [Nat.card_eq_fintype_card]; rfl

lemma law_N : ∃ t t' : Term latticeSig ℕ, Holds (latticeAlg N₅) t t' ∧ ¬ Holds (latticeAlg M₃) t t' := by
  by_contra n
  push Not at n
  exact not_iso (iso_of_laws diamond_irreducible (by rw [five_N, five_M]) n)

lemma law_M : ∃ t t' : Term latticeSig ℕ, Holds (latticeAlg M₃) t t' ∧ ¬ Holds (latticeAlg N₅) t t' := by
  by_contra n
  push Not at n
  obtain ⟨f, hf⟩ := iso_of_laws pentagon_irreducible (by rw [five_N, five_M]) n
  obtain ⟨k, h1, h2⟩ := exists_inverse f hf
  exact not_iso ⟨k, Function.LeftInverse.injective h2, Function.RightInverse.surjective h1⟩

/-- `x.alg.corners.same-laws.solution`. (a) `ℤ/4` and `ℤ/4 ⊕ ℤ/2` satisfy the same laws of groups,
since each is isomorphic to a subgroup of the other or of its square. (b) The subdirectly
irreducible lattices that satisfy the laws of `{0,1}` are those with two elements. (c) The pentagon
and the diamond are irreducible, and each has a law that fails in the other. -/
theorem same_laws :
    ((∃ f : ZMod 4 →+ ZMod 4 × ZMod 2, Function.Injective f) ∧
      (∃ f : ZMod 4 × ZMod 2 →+ ZMod 4 × ZMod 4, Function.Injective f ∧
        Set.range f = {p | Even p.2}) ∧
      ∀ (X : Type x) (t t' : Term abSig X),
        Holds (abAlg (ZMod 4)) t t' ↔ Holds (abAlg (ZMod 4 × ZMod 2)) t t') ∧
    (∀ (L : Type) [Lattice L], (Irreducible (latticeAlg L) ∧
      ∀ t t' : Term latticeSig ℕ, Holds (latticeAlg (Fin 2)) t t' → Holds (latticeAlg L) t t') ↔
        Nat.card L = 2) ∧
    ((∃ μ : Cong (latticeAlg N₅), (∀ x y : N₅, μ.rel x y ↔
        x = y ∨ (x = N₅.a ∧ y = N₅.c) ∨ (x = N₅.c ∧ y = N₅.a)) ∧ μ ≠ eqCong _ ∧
          ∀ β, β ≠ eqCong _ → μ ≤ β) ∧
      Irreducible (latticeAlg N₅) ∧
      (∀ β : Cong (latticeAlg M₃), β ≠ eqCong _ → ∀ u v, β.rel u v) ∧
      Irreducible (latticeAlg M₃)) ∧
    (∃ t t' : Term latticeSig ℕ, Holds (latticeAlg N₅) t t' ∧ ¬ Holds (latticeAlg M₃) t t') ∧
    ∃ t t' : Term latticeSig ℕ, Holds (latticeAlg M₃) t t' ∧ ¬ Holds (latticeAlg N₅) t t' :=
  ⟨⟨⟨into, into_injective⟩, ⟨double, double_injective, Set.ext double_range⟩,
      fun _ => groups_same⟩, fun L _ => two_only L,
    ⟨⟨leastN, fun _ _ => Iff.rfl, leastN_ne, leastN_le⟩, pentagon_irreducible, diamond_all,
      diamond_irreducible⟩, law_N, law_M⟩

end Arche.Lessons.Next.N9Corners.SameLaws
