import Mathlib.Algebra.PresentedMonoid.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# Braid groups: the definitions of `grp.braids.braid-group`

**Indices are shifted by one.** The atoms number the strands `1, …, n` and the generators
`σ₁, …, σₙ₋₁`. Here the strands are `Fin n` (that is `0, …, n-1`) and the generators are indexed by
`Fin (n-1)` (that is `0, …, n-2`). So `σ i` is the generator `σ_{i+1}` of the atoms; it crosses the
strands in the positions `i` and `i+1`, and `p (σ i)` is the transposition of `i` and `i+1`.
The definitions make sense for every `n`; `n = 0` is harmless and gives a trivial group.
-/

namespace Arche.Lessons.Braids

variable {n : ℕ}

/-- The left one of the two strands that `σ i` crosses. -/
def lo (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The right one of the two strands that `σ i` crosses. -/
def hi (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

@[simp] lemma lo_val (i : Fin (n - 1)) : (lo i).val = i.val := rfl
@[simp] lemma hi_val (i : Fin (n - 1)) : (hi i).val = i.val + 1 := rfl

/-- The transposition of the neighbours `i` and `i+1`. -/
def s (i : Fin (n - 1)) : Equiv.Perm (Fin n) := Equiv.swap (lo i) (hi i)

/-- Artin's relators, for the group: `σᵢσⱼ(σⱼσᵢ)⁻¹` for `i + 2 ≤ j`, and
`σᵢσⱼσᵢ(σⱼσᵢσⱼ)⁻¹` for `j = i + 1`. -/
def artin (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | (∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧
        r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
      ∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
        r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
          (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}

/-- The braid group `B_n`. -/
abbrev Braid (n : ℕ) : Type := PresentedGroup (artin n)

/-- The generator `σ_{i+1}` of the atoms. -/
def σ (i : Fin (n - 1)) : Braid n := PresentedGroup.of i

/-- Artin's relations between positive words. -/
inductive ArtinRel (n : ℕ) : FreeMonoid (Fin (n - 1)) → FreeMonoid (Fin (n - 1)) → Prop
  | far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
      ArtinRel n (.of i * .of j) (.of j * .of i)
  | near (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
      ArtinRel n (.of i * .of j * .of i) (.of j * .of i * .of j)

/-- The positive braid monoid `B_n⁺`. -/
abbrev Positive (n : ℕ) : Type := PresentedMonoid (ArtinRel n)

/-- The generator `σ_{i+1}` of the atoms as an element of `B_n⁺`. -/
def pσ (i : Fin (n - 1)) : Positive n := PresentedMonoid.of (ArtinRel n) i

/-! ### The relations in the group -/

lemma σ_far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) : σ i * σ j = σ j * σ i := by
  have := PresentedGroup.one_of_mem (rels := artin n) (Or.inl ⟨i, j, h, rfl⟩)
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  simp only [map_mul] at this
  exact this

lemma σ_near (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    σ i * σ j * σ i = σ j * σ i * σ j := by
  have := PresentedGroup.one_of_mem (rels := artin n) (Or.inr ⟨i, j, h, rfl⟩)
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  simp only [map_mul] at this
  exact this

/-- The universal property of `B_n`. -/
def lift {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (far : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (near : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    Braid n →* G :=
  PresentedGroup.toGroup (f := f) (by
    rintro r (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]; exact far i j h
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]; exact near i j h)

@[simp] lemma lift_σ {G : Type*} [Group G] (f : Fin (n - 1) → G) (far) (near) (i) :
    lift f far near (σ i) = f i := PresentedGroup.toGroup.of _

lemma hom_ext {G : Type*} [Group G] {φ ψ : Braid n →* G} (h : ∀ i, φ (σ i) = ψ (σ i)) : φ = ψ :=
  PresentedGroup.ext h

/-- Every braid is a product of generators and their inverses. -/
lemma braid_induction {C : Braid n → Prop} (one : C 1) (gen : ∀ i, C (σ i))
    (inv : ∀ i, C (σ i)⁻¹) (mul : ∀ a b, C a → C b → C (a * b)) (b : Braid n) : C b := by
  induction b using PresentedGroup.induction_on with
  | _ z =>
    induction z using FreeGroup.induction_on with
    | one => simpa using one
    | of i => exact gen i
    | inv_of i _ => rw [map_inv]; exact inv i
    | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy

/-! ### The relations in the monoid -/

lemma pσ_far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) : pσ i * pσ j = pσ j * pσ i := by
  have := PresentedMonoid.mk_eq_mk_of_rel (ArtinRel.far i j h)
  rwa [map_mul, map_mul] at this

lemma pσ_near (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    pσ i * pσ j * pσ i = pσ j * pσ i * pσ j := by
  have := PresentedMonoid.mk_eq_mk_of_rel (ArtinRel.near i j h)
  rwa [map_mul, map_mul, map_mul, map_mul] at this

/-- The universal property of `B_n⁺`. -/
def pLift {M : Type*} [Monoid M] (f : Fin (n - 1) → M)
    (far : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (near : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    Positive n →* M :=
  PresentedMonoid.lift f (by
    intro a b h
    cases h with
    | far i j h => simpa using far i j h
    | near i j h => simpa using near i j h)

@[simp] lemma pLift_pσ {M : Type*} [Monoid M] (f : Fin (n - 1) → M) (far) (near) (i) :
    pLift f far near (pσ i) = f i := rfl

lemma pHom_ext {M : Type*} [Monoid M] {φ ψ : Positive n →* M} (h : ∀ i, φ (pσ i) = ψ (pσ i)) :
    φ = ψ := PresentedMonoid.ext _ h

/-! ### The homomorphisms -/

lemma s_far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) : s i * s j = s j * s i := by
  have ne : ∀ {a b : Fin n}, a.val ≠ b.val → a ≠ b := fun h e => h (congrArg Fin.val e)
  apply Equiv.Perm.Disjoint.commute
  intro x
  by_cases hx : x = lo i ∨ x = hi i
  · right
    refine Equiv.swap_apply_of_ne_of_ne (ne ?_) (ne ?_) <;> rcases hx with rfl | rfl <;>
      simp <;> omega
  · left
    push Not at hx
    exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2

lemma s_near (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    s i * s j * s i = s j * s i * s j := by
  have e : lo j = hi i := Fin.ext h.symm
  have ne : ∀ {a b : Fin n}, a.val ≠ b.val → a ≠ b := fun h e => h (congrArg Fin.val e)
  have h1 : lo i ≠ hi i := ne (by simp)
  have h2 : lo i ≠ hi j := ne (by simp; omega)
  have h3 : hi i ≠ hi j := ne (by simp; omega)
  unfold s
  rw [e, Equiv.swap_mul_swap_mul_swap h1 h2, Equiv.swap_comm (hi i) (hi j),
    Equiv.swap_comm (lo i) (hi i), Equiv.swap_mul_swap_mul_swap h3.symm h2.symm,
    Equiv.swap_comm]

/-- The permutation of a braid: `p(σᵢ)` is the transposition of `i` and `i+1`. Permutations are
multiplied as maps. -/
def p (n : ℕ) : Braid n →* Equiv.Perm (Fin n) := lift s s_far s_near

@[simp] lemma p_σ (i : Fin (n - 1)) : p n (σ i) = s i := lift_σ ..

/-- The exponent sum, as a homomorphism to `ℤ` written multiplicatively. -/
def eHom (n : ℕ) : Braid n →* Multiplicative ℤ :=
  lift (fun _ => Multiplicative.ofAdd 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The exponent sum of a braid. -/
def e (b : Braid n) : ℤ := (eHom n b).toAdd

@[simp] lemma e_σ (i : Fin (n - 1)) : e (σ i) = 1 := by simp [e, eHom]
@[simp] lemma e_one : e (1 : Braid n) = 0 := by simp [e]
@[simp] lemma e_mul (a b : Braid n) : e (a * b) = e a + e b := by simp [e]
@[simp] lemma e_inv (a : Braid n) : e a⁻¹ = -e a := by simp [e]
@[simp] lemma e_pow (a : Braid n) (k : ℕ) : e (a ^ k) = k * e a := by simp [e]
@[simp] lemma e_zpow (a : Braid n) (k : ℤ) : e (a ^ k) = k * e a := by simp [e]

/-- The pure braid group `P_n`. -/
def pure (n : ℕ) : Subgroup (Braid n) := (p n).ker

/-- The homomorphism `B_n⁺ → B_n` with `σᵢ ↦ σᵢ`. -/
def toBraid (n : ℕ) : Positive n →* Braid n := pLift σ σ_far σ_near

@[simp] lemma toBraid_pσ (i : Fin (n - 1)) : toBraid n (pσ i) = σ i := rfl

/-- The length of a positive braid, as a homomorphism to `ℕ` written multiplicatively. -/
def lenHom (n : ℕ) : Positive n →* Multiplicative ℕ :=
  pLift (fun _ => Multiplicative.ofAdd 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The length of a positive braid: the number of letters. -/
def len (x : Positive n) : ℕ := (lenHom n x).toAdd

@[simp] lemma len_pσ (i : Fin (n - 1)) : len (pσ i) = 1 := rfl
@[simp] lemma len_one : len (1 : Positive n) = 0 := rfl
@[simp] lemma len_mul (a b : Positive n) : len (a * b) = len a + len b := by simp [len]

lemma e_toBraid (x : Positive n) : e (toBraid n x) = len x := by
  have : (eHom n).comp (toBraid n) = (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ)).comp
      (lenHom n) := pHom_ext fun i => by simp [eHom, lenHom]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this x)

/-- The product in `B_n⁺` of a word. -/
def word (l : List (Fin (n - 1))) : Positive n := (l.map pσ).prod

@[simp] lemma word_nil : word ([] : List (Fin (n - 1))) = 1 := rfl
@[simp] lemma word_cons (i) (l : List (Fin (n - 1))) : word (i :: l) = pσ i * word l := by
  simp [word]
@[simp] lemma word_append (l k : List (Fin (n - 1))) : word (l ++ k) = word l * word k := by
  simp [word]
@[simp] lemma len_word (l : List (Fin (n - 1))) : len (word l) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih, add_comm]

lemma word_eq_mk (l : List (Fin (n - 1))) :
    word l = PresentedMonoid.mk (ArtinRel n) (FreeMonoid.ofList l) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [word_cons, ih, FreeMonoid.ofList_cons, map_mul]; rfl

lemma word_surjective (x : Positive n) : ∃ l, word l = x := by
  induction x using PresentedMonoid.inductionOn with
  | _ a => exact ⟨FreeMonoid.toList a, word_eq_mk _⟩

end Arche.Lessons.Braids
