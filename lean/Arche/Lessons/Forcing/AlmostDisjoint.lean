import Arche.Lessons.Forcing.OrderTools
import Arche.Lessons.Forcing.Continuum
import Arche.Lessons.InfiniteSets.AlmostDisjoint

namespace Arche.Lessons.Forcing.AlmostDisjoint

open Set Cardinal

/-- A finite part `s` of the set and a finite list `F` of members of `B` that get no more
elements. -/
@[ext] structure Cond (B : Set (Set ℕ)) where
  s : Finset ℕ
  F : Finset (Set ℕ)
  sub : ↑F ⊆ B

variable {B : Set (Set ℕ)}

/-- Step 1, the order. -/
instance : PartialOrder (Cond B) where
  le q p := p.s ⊆ q.s ∧ p.F ⊆ q.F ∧ ∀ a ∈ p.F, ↑q.s ∩ a ⊆ (p.s : Set ℕ)
  le_refl p := ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ _ => inter_subset_left⟩
  le_trans r q p := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩
    exact ⟨a'.trans a, b'.trans b, fun x hx n hn => c' x hx ⟨c x (b' hx) hn, hn.2⟩⟩
  le_antisymm p q := by
    rintro ⟨a, b, _⟩ ⟨a', b', _⟩
    exact Cond.ext (a'.antisymm a) (b'.antisymm b)

/-- Step 1, the chain condition: `(s, F ∪ F')` is below `(s, F)` and `(s, F')`. -/
theorem ccc : CCC (Cond B) := by
  classical
  refine ccc_of_label Cond.s fun p q e => ?_
  refine ⟨⟨p.s, p.F ∪ q.F, by simpa using ⟨p.sub, q.sub⟩⟩, ?_, ?_⟩
  · exact ⟨Finset.Subset.refl _, Finset.subset_union_left, fun _ _ => inter_subset_left⟩
  · exact ⟨e ▸ Finset.Subset.refl _, Finset.subset_union_right, fun _ _ => e ▸ inter_subset_left⟩

/-- Step 2: a promise can be added. -/
theorem dense_promise {a : Set ℕ} (ha : a ∈ B) : IsDense {p : Cond B | a ∈ p.F} := by
  classical
  intro p
  exact ⟨⟨p.s, insert a p.F, by simpa [insert_subset_iff] using ⟨ha, p.sub⟩⟩,
    Finset.mem_insert_self _ _, Finset.Subset.refl _, Finset.subset_insert _ _,
    fun _ _ => inter_subset_left⟩

/-- Step 2: `a \ ⋃ F` is infinite, and `n` of its elements can be added to `s`. -/
theorem dense_many {a : Set ℕ} (inf : a.Infinite) (fin : ∀ b ∈ B, (a ∩ b).Finite) (n : ℕ) :
    IsDense {p : Cond B | ∃ t : Finset ℕ, n ≤ t.card ∧ ↑t ⊆ ↑p.s ∩ a} := by
  classical
  intro p
  have rest : (a \ ⋃ b ∈ p.F, b).Infinite := by
    have f : (a ∩ ⋃ b ∈ p.F, b).Finite := by
      rw [inter_iUnion₂]
      exact p.F.finite_toSet.biUnion fun b hb => fin b (p.sub hb)
    rw [← sdiff_inter_self_eq_sdiff, inter_comm]
    exact inf.sdiff f
  obtain ⟨t, ht, ct⟩ := rest.exists_subset_card_eq n
  refine ⟨⟨p.s ∪ t, p.F, p.sub⟩, ⟨t, ct.ge, fun x hx => ⟨by simp [Finset.mem_coe.mp hx], (ht hx).1⟩⟩,
    Finset.subset_union_left, Finset.Subset.refl _, ?_⟩
  rintro b hb x ⟨hx, xb⟩
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
  · exact h
  · exact absurd (mem_biUnion (Finset.mem_coe.mpr hb) xb) (ht h).2

/-- Step 3: part (a). -/
theorem coding {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (ma : MartinAt.{0} κ) {A : Set (Set ℕ)}
    (cA : #A ≤ κ) (iA : ∀ a ∈ A, a.Infinite)
    (dA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite) (hB : B ⊆ A) :
    ∃ X : Set ℕ, ∀ a ∈ A, (X ∩ a).Finite ↔ a ∈ B := by
  classical
  have : Nonempty (Cond B) := ⟨⟨∅, ∅, by simp⟩⟩
  have size : #(B ⊕ (↥(A \ B) × ℕ)) ≤ κ := by
    have h₁ : #B ≤ κ := (mk_le_mk_of_subset hB).trans cA
    have h₂ : #↥(A \ B) ≤ κ := (mk_le_mk_of_subset sdiff_subset).trans cA
    simpa using add_le_of_le inf h₁ (mul_le_of_le inf h₂ inf)
  obtain ⟨G, hG, meets⟩ := ma (Cond B) ccc (B ⊕ (↥(A \ B) × ℕ))
    (Sum.elim (fun a => {p | a.1 ∈ p.F})
      fun c => {p | ∃ t : Finset ℕ, c.2 ≤ t.card ∧ ↑t ⊆ ↑p.s ∩ c.1.1}) size (by
    rintro (a | ⟨a, n⟩)
    · exact dense_promise a.2
    · exact dense_many (iA _ a.2.1)
        (fun b hb => dA _ a.2.1 b (hB hb) fun e => a.2.2 (e ▸ hb)) n)
  refine ⟨⋃ p ∈ G, (p.s : Set ℕ), fun a ha => ⟨fun fin => ?_, fun hb => ?_⟩⟩
  · -- for `a ∉ B` the intersection has at least `n` elements for every `n`
    by_contra nb
    obtain ⟨p, hp, t, ct, ht⟩ := meets (Sum.inr (⟨a, ha, nb⟩, fin.toFinset.card + 1))
    have : t ⊆ fin.toFinset := fun x hx =>
      fin.mem_toFinset.mpr ⟨mem_biUnion hp (ht hx).1, (ht hx).2⟩
    exact absurd (Finset.card_le_card this) (by simp only at ct; omega)
  · -- for `a ∈ B` it lies in the part `s` of a condition that promises `a`
    obtain ⟨p, hp, h⟩ := meets (Sum.inl ⟨a, hb⟩)
    refine p.s.finite_toSet.subset ?_
    rintro x ⟨hx, xa⟩
    obtain ⟨q, hq, xq⟩ := mem_iUnion₂.mp hx
    obtain ⟨r, _, rp, rq⟩ := hG.down hp hq
    exact rp.2.2 a h ⟨rq.1 xq, xa⟩

/-- Step 4: part (b), by counting the codes of the parts of a family with `κ` members. -/
theorem count {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (ma : MartinAt.{0} κ) :
    (2 : Cardinal) ^ κ = 2 ^ ℵ₀ := by
  have lt : κ < 𝔠 := two_power_aleph0 ▸ Continuum.below_continuum κ ma
  refine le_antisymm ?_ (power_le_power_left two_ne_zero inf)
  obtain ⟨f, fi, finf, fd⟩ := Arche.Lessons.InfiniteSets.AlmostDisjoint.approximation
  obtain ⟨T, hT⟩ : ∃ T : Set ℝ, #T = κ := le_mk_iff_exists_set.mp (mk_real ▸ lt.le)
  let A : Set (Set ℕ) := f '' T
  have cA : #A = κ := (mk_image_eq fi).trans hT
  have code (B : Set A) : ∃ X : Set ℕ, ∀ a : A, (X ∩ a.1).Finite ↔ a ∈ B := by
    obtain ⟨X, hX⟩ := coding (B := Subtype.val '' B) inf ma cA.le
      (by rintro _ ⟨x, _, rfl⟩; exact finf x)
      (by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ ne; exact fd x y fun e => ne (congrArg f e))
      (by rintro _ ⟨a, _, rfl⟩; exact a.2)
    exact ⟨X, fun a => (hX a a.2).trans (by simp)⟩
  choose X hX using code
  have inj : Function.Injective X := fun B B' e => by
    ext a
    rw [← hX B a, ← hX B' a, e]
  have := mk_le_of_injective inj
  rwa [mk_set, mk_set, cA, mk_nat] at this

/-- `logic.forcing.almost-disjoint.proof` (Solovay). Under `MAκ`, for infinite `κ`: (a) every part
`B` of an almost disjoint family `A` of at most `κ` infinite sets of natural numbers is coded by one
set `X`; (b) `2^κ = 2^ℵ₀`. -/
theorem almost_disjoint {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (ma : MartinAt.{0} κ) :
    (∀ A : Set (Set ℕ), #A ≤ κ → (∀ a ∈ A, a.Infinite) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite) →
      ∀ B ⊆ A, ∃ X : Set ℕ, ∀ a ∈ A, (X ∩ a).Finite ↔ a ∈ B) ∧
    (2 : Cardinal) ^ κ = 2 ^ ℵ₀ :=
  ⟨fun _ cA iA dA _ hB => coding inf ma cA iA dA hB, count inf ma⟩

end Arche.Lessons.Forcing.AlmostDisjoint
