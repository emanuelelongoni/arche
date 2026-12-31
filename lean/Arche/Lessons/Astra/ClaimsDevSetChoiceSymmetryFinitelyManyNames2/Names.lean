import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Names

noncomputable section

abbrev Sock := ℕ × Bool
abbrev Swap := ℕ → Bool

def exchange (s : Swap) (x : Sock) : Sock :=
  (x.1, if s x.1 then !x.2 else x.2)

private theorem exchange_twice (s : Swap) (x : Sock) : exchange s (exchange s x) = x := by
  rcases x with ⟨i, b⟩
  cases h : s i <;> simp [exchange, h]

def fixesOutside (D : Finset ℕ) (s : Swap) : Prop := ∀ n ∈ D, s n = false

def Enough {α : Type*} (action : Swap → α → α) (S : α) (D : Finset ℕ) : Prop :=
  ∀ s, fixesOutside D s → action s S = S

def Symmetric {α : Type*} (action : Swap → α → α) (S : α) : Prop :=
  ∃ D, Enough action S D

def moveSet (s : Swap) (S : Set Sock) : Set Sock := exchange s '' S

def moveFamily (s : Swap) (F : Set (Set Sock)) : Set (Set Sock) := moveSet s '' F

def movePair (s : Swap) (P : Sock × Sock) : Sock × Sock :=
  (exchange s P.1, exchange s P.2)

def socks (complete singles : Set ℕ) (label : ℕ → Bool) : Set Sock :=
  {x | x.1 ∈ complete ∨ (x.1 ∈ singles ∧ x.2 = label x.1)}

def ring (n : ℕ) : Set Sock := {x | x.1 = n}
def rings : Set (Set Sock) := Set.range ring

private theorem image_eq_of_mem (s : Swap) (S : Set Sock)
    (h : ∀ x, exchange s x ∈ S ↔ x ∈ S) : moveSet s S = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).2 hy
  · intro hx
    exact ⟨exchange s x, (h x).2 hx, exchange_twice s x⟩

private theorem preserves_socks (complete singles : Set ℕ) (label : ℕ → Bool)
    (s : Swap) (hs : ∀ n ∈ singles, s n = false) :
    moveSet s (socks complete singles label) = socks complete singles label := by
  apply image_eq_of_mem
  rintro ⟨n, x⟩
  by_cases hn : n ∈ singles
  · simp [exchange, socks, hs n hn]
  · simp [exchange, socks, hn]

private theorem enough_socks {complete singles : Set ℕ} (h : Disjoint complete singles)
    (label : ℕ → Bool) (D : Finset ℕ) :
    Enough moveSet (socks complete singles label) D ↔ singles ⊆ (D : Set ℕ) := by
  classical
  constructor
  · intro hD n hn
    by_contra ht
    let s (j : ℕ) : Bool := decide (j = n)
    have hs : fixesOutside D s := by
      intro j hj
      simp [s, show j ≠ n by rintro rfl; exact ht hj]
    have orig : (n, label n) ∈ socks complete singles label := Or.inr ⟨hn, rfl⟩
    have him : exchange s (n, label n) ∈ socks complete singles label := by
      rw [← hD s hs]
      exact ⟨_, orig, rfl⟩
    have hn' : n ∉ complete := fun hc => Set.disjoint_left.mp h hc hn
    simp [exchange, s, socks, hn', hn] at him
  · intro sub s hs
    exact preserves_socks complete singles label s fun n hn => hs n (sub hn)

private theorem each_ring (s : Swap) (n : ℕ) : moveSet s (ring n) = ring n :=
  image_eq_of_mem s (ring n) (fun _ => Iff.rfl)

private theorem family_fixed (s : Swap) {F : Set (Set Sock)}
    (h : ∀ A ∈ F, moveSet s A ∈ F)
    (h' : ∀ A ∈ F, moveSet s (moveSet s A) = A) :
    moveFamily s F = F := by
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact h B hB
  · intro hA
    exact ⟨moveSet s A, h A hA, h' A hA⟩

def evenPairs : Set Sock := socks {n | Even n} ∅ (fun _ => false)
def threeAndUp (b : Bool) : Set Sock := socks {n | 4 ≤ n} {3} (fun _ => b)
def evenSingles (label : ℕ → Bool) : Set Sock := socks ∅ {n | Even n} label

theorem which_need_few_names (b : Bool) (label : ℕ → Bool) :
    Symmetric moveSet evenPairs ∧ Symmetric moveSet (threeAndUp b) ∧
    ¬ Symmetric moveSet (evenSingles label) ∧ Symmetric moveFamily rings := by
  classical
  refine ⟨⟨∅, ?_⟩, ⟨{3}, ?_⟩, ?_, ⟨∅, ?_⟩⟩
  · intro s _
    exact preserves_socks _ _ _ s (by simp)
  · intro s hs
    exact preserves_socks _ _ _ s (by simpa [fixesOutside] using hs)
  · rintro ⟨D, hD⟩
    have h := (enough_socks (by simp : Disjoint (∅ : Set ℕ) {n | Even n}) label D).mp hD
    let n := D.sup id + 1
    have hn : 2 * n ∈ D := h (by exact ⟨n, by omega⟩)
    have le : 2 * n ≤ D.sup id := Finset.le_sup (f := id) hn
    dsimp [n] at le
    omega
  · intro s _
    apply family_fixed s
    · rintro _ ⟨n, rfl⟩
      rw [each_ring]
      exact ⟨n, rfl⟩
    · rintro _ ⟨n, rfl⟩
      rw [each_ring, each_ring]

def unorderedSingles (n : ℕ) : Set (Set Sock) := {{(n, false)}, {(n, true)}}

private theorem unordered_fixed (n : ℕ) (s : Swap) :
    moveFamily s (unorderedSingles n) = unorderedSingles n := by
  have h (A : Set Sock) (hA : A ∈ unorderedSingles n) :
      moveSet s A ∈ unorderedSingles n := by
    rcases (show A = {(n, false)} ∨ A = {(n, true)} by simpa [unorderedSingles] using hA)
      with rfl | rfl <;> cases hs : s n <;> simp [moveSet, exchange, unorderedSingles, hs]
  apply family_fixed s h
  intro A _
  rw [moveSet, moveSet, Set.image_image]
  exact Set.image_congr (fun x _ => exchange_twice s x) |>.trans (Set.image_id A)

def orderedPair (n : ℕ) : Sock × Sock := ((n, false), (n, true))

private theorem enough_ordered (n : ℕ) (D : Finset ℕ) :
    Enough movePair (orderedPair n) D ↔ n ∈ D := by
  classical
  constructor
  · intro h
    by_contra hn
    let s (i : ℕ) : Bool := decide (i = n)
    have hrest : fixesOutside D s := by
      intro i hi
      simp [s, show i ≠ n by rintro rfl; exact hn hi]
    have he := h s hrest
    simp [movePair, orderedPair, exchange, s] at he
  · intro hn s hs
    simp [movePair, orderedPair, exchange, hs n hn]

def LeastSize {α : Type*} (action : Swap → α → α) (S : α) (k : ℕ) : Prop :=
  (∃ D, Enough action S D ∧ D.card = k) ∧ (∀ D, Enough action S D → k ≤ D.card)

theorem how_many_pairs (complete singles : Finset ℕ) (hdisj : Disjoint complete singles)
    (_hc : complete.card = 10) (hp : singles.card = 5) (label : ℕ → Bool) (n : ℕ) :
    LeastSize moveSet (socks complete singles label) 5 ∧
    LeastSize moveFamily (unorderedSingles n) 0 ∧ LeastSize movePair (orderedPair n) 1 := by
  have hdis : Disjoint (complete : Set ℕ) (singles : Set ℕ) := by simpa using hdisj
  refine ⟨⟨⟨singles, (enough_socks hdis label singles).2 (subset_rfl), hp⟩, ?_⟩,
    ⟨⟨∅, fun s _ => unordered_fixed n s, by simp⟩, fun _ _ => Nat.zero_le _⟩,
    ⟨⟨{n}, (enough_ordered n {n}).2 (by simp), by simp⟩, ?_⟩⟩
  · intro D hD
    rw [← hp]
    exact Finset.card_le_card ((enough_socks hdis label D).mp hD)
  · intro D hD
    exact Finset.card_pos.mpr ⟨n, (enough_ordered n D).mp hD⟩

def stationary (S : Set Sock) : Set Sock :=
  {x | x ∈ S ∧ ∀ s : Swap, moveSet s S = S → exchange s x = x}

private theorem stationary_socks {complete singles : Set ℕ} (hd : Disjoint complete singles)
    (label : ℕ → Bool) :
    stationary (socks complete singles label) = (fun n => (n, label n)) '' singles := by
  classical
  ext x
  rcases x with ⟨n, x⟩
  constructor
  · rintro ⟨hm, h⟩
    rcases hm with hc | ⟨hp, he⟩
    · let s (i : ℕ) : Bool := decide (i = n)
      have hs : ∀ i ∈ singles, s i = false := by
        intro i hp
        simp [s, show i ≠ n by rintro rfl; exact Set.disjoint_left.mp hd hc hp]
      have he := h s (preserves_socks _ _ _ s hs)
      cases x <;> simp [exchange, s] at he
    · exact ⟨n, hp, Prod.ext rfl he.symm⟩
  · rintro ⟨i, hi, he⟩
    have e₁ : i = n := congrArg Prod.fst he
    subst i
    have e₂ : label n = x := congrArg Prod.snd he
    subst x
    refine ⟨Or.inr ⟨hi, rfl⟩, fun s hs => ?_⟩
    have hx : exchange s (n, label n) ∈ socks complete singles label := by
      rw [← hs]
      exact ⟨_, Or.inr ⟨hi, rfl⟩, rfl⟩
    have hc : n ∉ complete := fun h => Set.disjoint_left.mp hd h hi
    have hx' : n ∈ complete ∨ (n ∈ singles ∧ (exchange s (n, label n)).2 = label n) := hx
    exact Prod.ext rfl (hx'.resolve_left hc).2

private theorem stationary_count (complete singles : Finset ℕ) (hd : Disjoint complete singles)
    (label : ℕ → Bool) :
    (stationary (socks complete singles label)).ncard = singles.card := by
  rw [stationary_socks (by simpa using hd),
    Set.ncard_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  simp

theorem who_stays (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (label : ℕ → Bool) :
    (stationary (socks {a} {b} label)).ncard = 1 ∧
    (stationary (socks ∅ {a,b,c} label)).ncard = 3 ∧
    (stationary (socks {a,b} ∅ label)).ncard = 0 := by
  classical
  have d₁ : Disjoint ({a} : Finset ℕ) {b} := by simpa using hab
  have d₂ : Disjoint (∅ : Finset ℕ) {a,b,c} := by simp
  have d₃ : Disjoint ({a,b} : Finset ℕ) ∅ := by simp
  exact ⟨by simpa using stationary_count _ _ d₁ label,
    by simpa [hab, hac, hbc] using stationary_count _ _ d₂ label,
    by simpa using stationary_count _ _ d₃ label⟩

def pickers {ι : Type*} (idx : ι → ℕ) : Set (ι → Sock) :=
  {f | ∀ i, (f i).1 = idx i}

def movePicker {ι : Type*} (s : Swap) (f : ι → Sock) : ι → Sock := exchange s ∘ f

private theorem fixed_picker_set {ι : Type*} (idx : ι → ℕ) (s : Swap) :
    movePicker s '' pickers idx = pickers idx := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hf
    refine ⟨movePicker s f, hf, ?_⟩
    funext i
    exact exchange_twice s (f i)

private theorem arbitrary_finite_picker (N : ℕ) (f : Fin N → Sock)
    (hf : f ∈ pickers (fun i : Fin N => i.val)) : Enough movePicker f (Finset.range N) := by
  intro s hs
  funext i
  have he : s (f i).1 = false := by rw [hf i]; exact hs i.val (Finset.mem_range.mpr i.isLt)
  simp [movePicker, exchange, he]

theorem from_each_finite_part :
    (∀ n, (ring n).ncard = 2) ∧
    (∀ N, ∃ f : Fin N → Sock, f ∈ pickers (fun i : Fin N => i.val) ∧
      Enough movePicker f (Finset.range N)) ∧
    (∀ (N : ℕ), (∀ s, movePicker s '' pickers (fun i : Fin N => i.val) =
      pickers (fun i : Fin N => i.val)) ∧
      (∀ f ∈ pickers (fun i : Fin N => i.val), Enough movePicker f (Finset.range N))) ∧
    ¬ ∃ f : ℕ → Sock, f ∈ pickers id ∧ Symmetric movePicker f := by
  classical
  refine ⟨?_, ?_, fun N => ⟨fixed_picker_set _, arbitrary_finite_picker N⟩, ?_⟩
  · intro n
    have e : ring n = Set.range (fun b : Bool => (n, b)) := by
      ext x
      rcases x with ⟨i,b⟩
      cases b <;> simp [ring, eq_comm]
    rw [e, Set.ncard_range_of_injective (fun a b h => congrArg Prod.snd h)]
    simp
  · intro N
    exact ⟨fun i => (i.val, false), fun _ => rfl, arbitrary_finite_picker N _ (fun _ => rfl)⟩
  · rintro ⟨f, hf, D, hD⟩
    obtain ⟨n, hn⟩ := D.exists_notMem
    let s (i : ℕ) : Bool := decide (i = n)
    have hs : fixesOutside D s := by
      intro i hi
      simp [s, show i ≠ n by rintro rfl; exact hn hi]
    have he := congrArg Prod.snd (congrFun (hD s hs) n)
    have hfn : (f n).1 = n := hf n
    simp [movePicker, exchange, hfn, s] at he

end

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Names
