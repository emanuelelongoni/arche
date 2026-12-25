import Arche.Lessons.GroupProofs.FreePresentations2.FinitelyManyRelators
import Mathlib.Data.Set.Countable
import Mathlib.Data.PNat.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Lamps in a street, and a list that cannot be cut

For a set `S` of positive whole numbers, `G S = ⟨a, t | a², [tᵏat⁻ᵏ, a] (k ∈ S)⟩`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Obey.Lamps

open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open Arche.Lessons.GroupProofs.FreePresentations2.FinitelyManyRelators

/-! ### The groups -/

/-- The word `tᵏ a t⁻ᵏ`. The letter `0` is `a` and the letter `1` is `t`. -/
def lampWord (k : ℕ) : Word (Fin 2) :=
  List.replicate k (1, true) ++ [(0, true)] ++ List.replicate k (1, false)

/-- The word `[tᵏ a t⁻ᵏ, a]`, where `[g, h] = g h g⁻¹ h⁻¹`. -/
def commWord (k : ℕ) : Word (Fin 2) :=
  lampWord k ++ [(0, true)] ++ FreeGroup.invRev (lampWord k) ++ [(0, false)]

/-- The word `a²`. -/
def squareWord : Word (Fin 2) := [(0, true), (0, true)]

/-- The relators of `G S`. -/
def rels (S : Set ℕ+) : Set (Word (Fin 2)) :=
  insert squareWord ((fun k : ℕ+ => commWord k) '' S)

/-- The group `G S = ⟨a, t | a², [tᵏat⁻ᵏ, a] (k ∈ S)⟩`. -/
abbrev G (S : Set ℕ+) : Type := Pres (rels S)

/-- The generator `a` of `G S`. -/
def a (S : Set ℕ+) : G S := gen (rels S) 0

/-- The generator `t` of `G S`. -/
def t (S : Set ℕ+) : G S := gen (rels S) 1

section values
variable {H : Type*} [Group H] (φ : Fin 2 → H)

lemma val_lampWord (k : ℕ) : val φ (lampWord k) = φ 1 ^ k * φ 0 * (φ 1 ^ k)⁻¹ := by
  simp [lampWord, val, mul_assoc]

lemma val_commWord (k : ℕ) : val φ (commWord k) =
    (φ 1 ^ k * φ 0 * (φ 1 ^ k)⁻¹) * φ 0 * (φ 1 ^ k * φ 0 * (φ 1 ^ k)⁻¹)⁻¹ * (φ 0)⁻¹ := by
  rw [commWord, val_append, val_append, val_append, val_invRev, val_lampWord]
  simp [val]

/-- The commutator has the value `e` exactly when the two elements commute. -/
lemma val_commWord_eq_one (k : ℕ) :
    val φ (commWord k) = 1 ↔ Commute (φ 1 ^ k * φ 0 * (φ 1 ^ k)⁻¹) (φ 0) := by
  rw [val_commWord, ← commutatorElement_def, commutatorElement_eq_one_iff_commute]

lemma val_squareWord : val φ squareWord = φ 0 ^ 2 := by simp [val, squareWord, sq]

end values

/-- The relator for `m` has the value `e` in `G S` exactly when `tᵐat⁻ᵐ` and `a` commute there. -/
lemma bar_commWord (S : Set ℕ+) (m : ℕ) : bar (rels S) (commWord m) = 1 ↔
    Commute (t S ^ m * a S * (t S ^ m)⁻¹) (a S) := val_commWord_eq_one _ m

/-! ### Step 1: a false street with two odd houses -/

/-- The street: houses `i ∈ ℤ`, three places `0, 1, 2` at each (`1, 2, 3` in the prose). -/
abbrev Street := ℤ × Fin 3

/-- Do `f i` at the house `i`. -/
def atHouses (f : ℤ → Equiv.Perm (Fin 3)) : Equiv.Perm Street where
  toFun p := (p.1, f p.1 p.2)
  invFun p := (p.1, (f p.1)⁻¹ p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- `τ` moves one house on. -/
def τ : Equiv.Perm Street where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- What `α` does at each house: at `0` it exchanges the first two places, at `m` the last two. -/
def odd (m : ℕ) (i : ℤ) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 0 1 else if i = m then Equiv.swap 1 2 else 1

/-- The permutation `α`. -/
def α (m : ℕ) : Equiv.Perm Street := atHouses (odd m)

lemma atHouses_mul (f g : ℤ → Equiv.Perm (Fin 3)) :
    atHouses f * atHouses g = atHouses fun i => f i * g i := rfl

lemma α_sq (m : ℕ) : α m ^ 2 = 1 := by
  rw [sq, α, atHouses_mul]
  ext1 p
  change (p.1, (odd m p.1 * odd m p.1) p.2) = p
  have : odd m p.1 * odd m p.1 = 1 := by unfold odd; split_ifs <;> simp
  rw [this]; rfl

lemma τ_pow (k : ℕ) (p : Street) : (τ ^ k) p = (p.1 + k, p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (p.1 + k + 1, p.2) = _
    push_cast; rw [add_assoc]

/-- `τᵏατ⁻ᵏ` does at the house `i` what `α` does at the house `i - k`. -/
lemma conj_α (m k : ℕ) : τ ^ k * α m * (τ ^ k)⁻¹ = atHouses fun i => odd m (i - k) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 p
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, τ_pow, τ_pow]
  change (p.1 + (k : ℤ), odd m p.1 p.2) = (p.1 + (k : ℤ), odd m (p.1 + k - k) p.2)
  rw [add_sub_cancel_right]

/-- Two permutations of this kind commute if they do so at each house. -/
lemma commute_atHouses {f g : ℤ → Equiv.Perm (Fin 3)} (h : ∀ i, Commute (f i) (g i)) :
    Commute (atHouses f) (atHouses g) := by
  rw [Commute, SemiconjBy, atHouses_mul, atHouses_mul]
  exact congrArg atHouses (funext h)

/-- For `k ≠ m` the permutations `τᵏατ⁻ᵏ` and `α` commute: at no house do both do something. -/
lemma commute_of_ne {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≠ m) :
    Commute (τ ^ k * α m * (τ ^ k)⁻¹) (α m) := by
  rw [conj_α]
  refine commute_atHouses fun i => ?_
  by_cases h1 : i = 0 ∨ i = m
  · by_cases h2 : i - k = 0 ∨ i - k = m
    · omega
    · rw [not_or] at h2
      rw [odd, ite_eq_right h2.1, ite_eq_right h2.2]; exact Commute.one_left _
  · rw [not_or] at h1
    rw [show odd m i = 1 by rw [odd, ite_eq_right h1.1, ite_eq_right h1.2]]; exact Commute.one_right _

/-- For `k = m` they do not commute: at the house `m` the one exchanges the first two places and
the other the last two. -/
lemma not_commute {m : ℕ} (hm : 1 ≤ m) : ¬ Commute (τ ^ m * α m * (τ ^ m)⁻¹) (α m) := by
  rw [conj_α]
  intro h
  have := congrArg Prod.snd (Equiv.congr_fun h.eq ((m : ℤ), 0))
  change odd m ((m : ℤ) - m) (odd m m 0) = odd m m (odd m ((m : ℤ) - m) 0) at this
  have h0 : odd m ((m : ℤ) - m) = Equiv.swap 0 1 := by rw [odd, ite_eq_left (sub_self _)]
  have h1 : odd m m = Equiv.swap 1 2 := by rw [odd, ite_eq_right (by omega), ite_eq_left rfl]
  rw [h0, h1] at this
  exact absurd this (by decide)

/-- The homomorphism `G S → Sym(ℤ × {1, 2, 3})`, `a ↦ α`, `t ↦ τ`, for `m ∉ S`. -/
def toStreet {S : Set ℕ+} {m : ℕ+} (hm : m ∉ S) : G S →* Equiv.Perm Street :=
  dyck ![α m, τ] (by
    rintro _ (rfl | ⟨k, hk, rfl⟩)
    · rw [val_squareWord]; exact α_sq m
    · refine (val_commWord_eq_one _ _).2 (commute_of_ne k.pos fun h => hm ?_)
      rwa [← PNat.coe_injective h])

/-- Part (a): the relation for `m ∉ S` does not hold in `G S`. -/
theorem not_commute_of_notMem {S : Set ℕ+} {m : ℕ+} (hm : m ∉ S) :
    ¬ Commute (t S ^ (m : ℕ) * a S * (t S ^ (m : ℕ))⁻¹) (a S) := by
  intro h
  have := h.map (toStreet hm)
  simp only [map_mul, map_inv, map_pow] at this
  rw [show toStreet hm (a S) = α m from dyck_gen _ _ 0,
    show toStreet hm (t S) = τ from dyck_gen _ _ 1] at this
  exact not_commute m.pos this

lemma relator_iff {S : Set ℕ+} (m : ℕ+) : bar (rels S) (commWord m) = 1 ↔ m ∈ S :=
  ⟨fun h => by_contra fun hm => not_commute_of_notMem hm ((bar_commWord S m).1 h),
    fun h => bar_relator (Or.inr ⟨m, h, rfl⟩)⟩

/-- The relation for `k ∈ S` does not follow from the others. -/
lemma comm_independent {S : Set ℕ+} (k : ℕ+) :
    bar (rels S \ {commWord k}) (commWord k) ≠ 1 := by
  intro h
  have sub : rels S \ {commWord k} ⊆ rels (S \ {k}) := by
    rintro _ ⟨rfl | ⟨j, hj, rfl⟩, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨hj, by rintro rfl; exact h2 rfl⟩, rfl⟩
  exact ((relator_iff k).1 (bar_mono sub h)).2 rfl

/-- The relation `a²` does not follow from the others: in `ℤ` they hold for `a ↦ 1`, `t ↦ 0`. -/
lemma square_independent (S : Set ℕ+) : bar (rels S \ {squareWord}) squareWord ≠ 1 := by
  intro h
  let φ : Fin 2 → Multiplicative ℤ := ![Multiplicative.ofAdd 1, 1]
  have hφ : ∀ r ∈ rels S \ {squareWord}, val φ r = 1 := by
    rintro _ ⟨rfl | ⟨j, _, rfl⟩, h2⟩
    · exact absurd rfl h2
    · exact (val_commWord_eq_one _ _).2 (Commute.all _ _)
  have := dyck_bar φ hφ squareWord
  rw [h, map_one, val_squareWord] at this
  exact absurd this (by decide)

/-! ### Step 2: no finite list -/

lemma commWord_injective : Function.Injective fun k : ℕ+ => commWord k := by
  intro j k h
  have := congrArg List.length h
  simp only [commWord, lampWord, List.length_append, FreeGroup.invRev_length,
    List.length_replicate, List.length_cons, List.length_nil] at this
  exact PNat.coe_injective (by omega)

/-- Part (b). -/
theorem not_finitely_presented {S : Set ℕ+} (hS : S.Infinite) {Y : Type*} [Finite Y]
    (R : Set (Word Y)) (hR : R.Finite) : IsEmpty (G S ≃* Pres R) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨R₀, sub, fin, all, -⟩ := finitely_many_relators (rels S) R hR e.symm
  -- the finite set `S₀`
  let S₀ : Set ℕ+ := (fun k : ℕ+ => commWord k) ⁻¹' R₀
  have finS : S₀.Finite := fin.preimage commWord_injective.injOn
  have sub' : R₀ ⊆ rels S₀ := by
    intro r hr
    rcases sub hr with rfl | ⟨k, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, hr, rfl⟩
  obtain ⟨m, hm, hm₀⟩ := hS.exists_notMem_finite finS
  exact hm₀ ((relator_iff m).1 (bar_mono sub' (all _ (Or.inr ⟨m, hm, rfl⟩))))

/-! ### Step 3: uncountably many groups -/

/-- The kernel `N S` of the homomorphism from the free group on `a` and `t` to `G S`. -/
def N (S : Set ℕ+) : Subgroup (FreeGroup (Fin 2)) :=
  (PresentedGroup.mk (FreeGroup.mk '' rels S)).ker

lemma mem_N {S : Set ℕ+} (m : ℕ+) : FreeGroup.mk (commWord m) ∈ N S ↔ m ∈ S := by
  rw [N, MonoidHom.mem_ker, mk_eq_bar, relator_iff]

lemma N_injective : Function.Injective N := fun S S' h =>
  Set.ext fun m => by rw [← mem_N m, h, mem_N m]

instance (S : Set ℕ+) : Countable (G S) := (bar_surjective (rels S)).countable

/-- Only countably many sets `S` give a group isomorphic to a fixed countable group. -/
lemma countable_iso (H : Type*) [Group H] [Countable H] :
    {S : Set ℕ+ | Nonempty (G S ≃* H)}.Countable := by
  -- a homomorphism from the free group is given by two elements of `H`
  have homs : (Set.range fun f : Fin 2 → H => (FreeGroup.lift f).ker).Countable :=
    Set.countable_range _
  refine (homs.preimage_of_injOn N_injective.injOn).mono ?_
  rintro S ⟨e⟩
  let g : FreeGroup (Fin 2) →* H :=
    e.toMonoidHom.comp (PresentedGroup.mk (FreeGroup.mk '' rels S))
  refine ⟨fun x => g (FreeGroup.of x), ?_⟩
  have : FreeGroup.lift (fun x => g (FreeGroup.of x)) = g := by ext x; simp
  change (FreeGroup.lift fun x => g (FreeGroup.of x)).ker = N S
  rw [this]
  ext w
  simp [g, N, MonoidHom.mem_ker]

/-- A list `S₁, S₂, …` never contains all sets of positive whole numbers: the set of the `m` with
`m ∉ Sₘ` is missing. -/
lemma sets_uncountable : ¬ (Set.univ : Set (Set ℕ+)).Countable := by
  intro h
  have := Set.countable_univ_iff.1 h
  -- the list, numbered by the positive whole numbers
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ+)
  let L : ℕ+ → Set ℕ+ := fun m => f m.natPred
  obtain ⟨n, hn⟩ := hf {m : ℕ+ | m ∉ L m}
  have hL : L n.succPNat = {m : ℕ+ | m ∉ L m} := by simpa [L] using hn
  have key : n.succPNat ∈ L n.succPNat ↔ n.succPNat ∉ L n.succPNat := by
    conv_lhs => rw [hL]
    rfl
  exact iff_not_self key

/-- Part (c). -/
theorem uncountably_many : ∃ 𝒞 : Set (Set ℕ+), ¬ 𝒞.Countable ∧
    𝒞.Pairwise fun S S' => IsEmpty (G S ≃* G S') := by
  let iso : Setoid (Set ℕ+) :=
    ⟨fun S S' => Nonempty (G S ≃* G S'), fun _ => ⟨MulEquiv.refl _⟩,
      fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
  -- one set for each isomorphism class
  refine ⟨Set.range (Quotient.out : Quotient iso → Set ℕ+), fun h => ?_, ?_⟩
  · -- a countable union of countable sets
    refine sets_uncountable ((h.biUnion fun S _ => countable_iso (G S)).mono fun S _ => ?_)
    exact Set.mem_biUnion ⟨Quotient.mk iso S, rfl⟩ (Setoid.symm (Quotient.mk_out (s := iso) S))
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine ⟨fun e => hne ?_⟩
    rw [Quotient.out_equiv_out.1 (show iso.r x.out y.out from ⟨e⟩)]

/-- grp.obey.lamps.proof. For sets `S` of positive whole numbers and
`G S = ⟨a, t | a², [tᵏat⁻ᵏ, a] (k ∈ S)⟩`:
(a) if `m ∉ S`, then `tᵐat⁻ᵐ` and `a` do not commute in `G S`, and no relator of `G S` is a
consequence of the others;
(b) if `S` is infinite, `G S` is not isomorphic to a group with finitely many generators and finitely
many relators;
(c) there is an uncountable set of sets `S` whose groups `G S` are pairwise not isomorphic. -/
theorem lamps :
    (∀ (S : Set ℕ+) (m : ℕ+), m ∉ S →
      ¬ Commute (t S ^ (m : ℕ) * a S * (t S ^ (m : ℕ))⁻¹) (a S)) ∧
    (∀ (S : Set ℕ+), ∀ r ∈ rels S, bar (rels S \ {r}) r ≠ 1) ∧
    (∀ S : Set ℕ+, S.Infinite → ∀ (Y : Type*) [Finite Y] (R : Set (Word Y)), R.Finite →
      IsEmpty (G S ≃* Pres R)) ∧
    ∃ 𝒞 : Set (Set ℕ+), ¬ 𝒞.Countable ∧ 𝒞.Pairwise fun S S' => IsEmpty (G S ≃* G S') := by
  refine ⟨fun S m => not_commute_of_notMem, ?_, fun S hS Y _ R hR => not_finitely_presented hS R hR,
    uncountably_many⟩
  rintro S _ (rfl | ⟨k, _, rfl⟩)
  · exact square_independent S
  · exact comm_independent k

end Arche.Lessons.Next.N2Obey.Lamps
