import Arche.Lessons.Forcing.FiniteFunctions
import Arche.Lessons.Forcing.Dense

/-! Sequences of zeros and ones that avoid a countable list. -/

namespace Arche.Lessons.Forcing.Cohen

open Set FiniteFunctions

/-- `Fn(ℕ, {0, 1})`. -/
abbrev P := Fn ℕ Bool

/-- `D_f`: the conditions that differ from `f` at some place of their domain. -/
def differ (f : ℕ → Bool) : Set P := {p | ∃ n j, p.val n = some j ∧ j ≠ f n}

/-- `E_w`: the conditions that contain `w` somewhere in a row. -/
def contain (w : List Bool) : Set P :=
  {p | ∃ k, ∀ (i : ℕ) (h : i < w.length), p.val (k + i) = some w[i]}

/-- Step 1. Write the value `1 - f(n)` at a new place `n`. -/
lemma dense_differ (f : ℕ → Bool) : IsDense (differ f) := by
  intro p
  obtain ⟨n, hn⟩ := p.exists_new
  exact ⟨p.extend n (!f n), ⟨n, _, p.extend_self n _, by simp⟩, Fn.extend_le hn _⟩

/-- A filter that meets `D_f` does not have `f` as its union. -/
lemma ne_of_meets {G : Set P} {f g : ℕ → Bool} (hg : Fn.IsUnion G g)
    (h : (G ∩ differ f).Nonempty) : g ≠ f := by
  rintro rfl
  obtain ⟨p, hp, n, j, hj, ne⟩ := h
  exact ne (hg.apply hp hj).symm

/-- Step 2. Three countable families of dense sets are met by one filter. -/
lemma avoid (M : Set (ℕ → Bool)) (hM : M.Countable) (𝒟 : Set (Set P)) (h𝒟 : 𝒟.Countable)
    (hd : ∀ D ∈ 𝒟, IsDense D) :
    ∃ (G : Set P) (g : ℕ → Bool), IsFilter G ∧ (∀ D ∈ 𝒟, (G ∩ D).Nonempty) ∧
      Fn.IsUnion G g ∧ g ∉ M := by
  have := hM.to_subtype
  have := h𝒟.to_subtype
  obtain ⟨G, hG, -, hm⟩ := Dense.genericFilterCountable (Fn.empty : P)
    (Sum.elim (fun D : 𝒟 => D.1)
      (Sum.elim (fun f : M => differ f.1) fun n : ℕ => {p : P | n ∈ p.dom}))
    (by
      rintro (D | f | n)
      · exact hd D D.2
      · exact dense_differ f.1
      · exact Fn.dense_dom n)
  obtain ⟨g, hg⟩ := Fn.exists_isUnion hG fun n => hm (.inr (.inr n))
  exact ⟨G, g, hG, fun D hD => hm (.inl ⟨D, hD⟩), hg,
    fun h => ne_of_meets hg (hm (.inr (.inl ⟨g, h⟩))) rfl⟩

/-- Step 3. A word can be written after the largest number in the domain. -/
lemma dense_contain (w : List Bool) : IsDense (contain w) := by
  intro p
  obtain ⟨b, hb⟩ := p.finite.bddAbove
  refine ⟨⟨fun n => if n ≤ b then p.val n else w[n - (b + 1)]?, ?_⟩, ⟨b + 1, ?_⟩, ?_⟩
  · apply (finite_Iio (b + 1 + w.length)).subset
    rintro n ⟨j, hj⟩
    by_cases h : n ≤ b
    · simp only [mem_Iio]
      omega
    · simp only [h, ite_false] at hj
      obtain ⟨h', -⟩ := List.getElem?_eq_some_iff.mp hj
      simp only [mem_Iio]
      omega
  · intro i h
    have h1 : ¬ b + 1 + i ≤ b := by omega
    have h2 : b + 1 + i - (b + 1) = i := by omega
    simp only [h1, ite_false, h2]
    exact List.getElem?_eq_getElem h
  · intro n j hj
    have : n ≤ b := hb ⟨j, hj⟩
    simp [this, hj]

/-- The word `w` written `k` times. -/
def power (w : List Bool) (hw : w ≠ []) (k : ℕ) : List Bool :=
  List.ofFn fun t : Fin (k * w.length) =>
    w[t.1 % w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hw))

/-- Step 3. Since `w ^ k` occurs for every `k`, the word `w` occurs infinitely often. -/
lemma occurs {G : Set P} {g : ℕ → Bool} (hg : Fn.IsUnion G g)
    (h : ∀ w : List Bool, w ≠ [] → (G ∩ contain w).Nonempty) (w : List Bool) (hw : w ≠ []) :
    {k | ∀ (i : ℕ) (h : i < w.length), g (k + i) = w[i]}.Infinite := by
  have pos : 0 < w.length := List.length_pos_iff.mpr hw
  intro fin
  have many (k : ℕ) (hk : 1 ≤ k) : k ≤ fin.toFinset.card := by
    have ne : power w hw k ≠ [] := by
      rw [← List.length_pos_iff]
      simpa [power] using ⟨hk, pos⟩
    obtain ⟨p, hp, s, hs⟩ := h _ ne
    have sub : (Finset.range k).image (fun j => s + j * w.length) ⊆ fin.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Finite.mem_toFinset]
      intro i hi
      have hj : j < k := Finset.mem_range.mp hj
      have lt : j * w.length + i < k * w.length := by
        calc j * w.length + i < (j + 1) * w.length := by rw [add_mul]; omega
          _ ≤ k * w.length := Nat.mul_le_mul_right _ hj
      have e := hs (j * w.length + i) (by simpa [power] using lt)
      rw [add_assoc]
      rw [hg.apply hp e]
      simp [power, Nat.mod_eq_of_lt hi]
    have inj : Function.Injective fun j => s + j * w.length := by
      intro a b hab
      exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel hab)
    simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub
  have := many (fin.toFinset.card + 1) (by omega)
  omega

/-- logic.forcing.cohen.proof. Parts (a), (b) and (c). In (c) the sets `E_w` are dense, so that
they may belong to the family in (b). -/
theorem cohen :
    (∀ f : ℕ → Bool, IsDense (differ f)) ∧
    (∀ (M : Set (ℕ → Bool)) (𝒟 : Set (Set P)), M.Countable → 𝒟.Countable →
      (∀ D ∈ 𝒟, IsDense D) →
      ∃ (G : Set P) (g : ℕ → Bool), IsFilter G ∧ (∀ D ∈ 𝒟, (G ∩ D).Nonempty) ∧
        Fn.IsUnion G g ∧ g ∉ M) ∧
    (∀ w : List Bool, IsDense (contain w)) ∧
    ∀ 𝒟 : Set (Set P), (∀ w : List Bool, w ≠ [] → contain w ∈ 𝒟) →
      ∀ (G : Set P) (g : ℕ → Bool), IsFilter G → (∀ D ∈ 𝒟, (G ∩ D).Nonempty) →
        Fn.IsUnion G g → ∀ w : List Bool, w ≠ [] →
          {k | ∀ (i : ℕ) (h : i < w.length), g (k + i) = w[i]}.Infinite :=
  ⟨dense_differ, fun M 𝒟 hM h𝒟 hd => avoid M hM 𝒟 h𝒟 hd, dense_contain,
    fun _ h𝒟 _ _ _ hm hg => occurs hg fun w hw => hm _ (h𝒟 w hw)⟩

end Arche.Lessons.Forcing.Cohen
