import Arche.Lessons.CombSecondProofs.KneserSpectrum
import Arche.Lessons.GraphSpectra.Hoffman
import Arche.Lessons.Matchings.ErdosKoRado

/-! The theorem of Erdős, Ko and Rado from the least eigenvalue of the Kneser graph. -/

namespace Arche.Lessons.CombSecondProofs.EkrSpectral
open Finset Matrix KneserSpectrum
open Arche.Lessons.GraphSpectra.Hoffman (LeastRoot hoffman)
open Arche.Lessons.Matchings.Sperner (Family)
open Arche.Lessons.Matchings.ErdosKoRado (Meet)
variable {n k : ℕ}

/-- Step 1. The Kneser graph is regular: the sets disjoint from `K` are the `k`-sets among the
other `n - k` elements. -/
lemma regular (hk : 1 ≤ k) :
    adj n k *ᵥ 1 = ((n - k).choose k : ℝ) • (1 : Vert n k → ℝ) := by
  funext K
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have h := count (J := ∅) (Nat.zero_le k) K (disjoint_empty_left _)
  simp only [empty_subset, and_true, card_empty, Nat.sub_zero] at h
  simp [SimpleGraph.neighborFinset_eq_filter, joined hk, ← h]

/-- The least eigenvalue of the previous theorem in the form that Hoffman's bound uses. -/
lemma least (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    LeastRoot (kneserGraph n k) (-((n - k - 1).choose (k - 1) : ℝ)) := by
  have hl := (kneser_spectrum.1 n k hk hn).2
  have h := (kneserGraph n k).isHermitian_adjMatrix ℝ
  have eq : {l : ℝ | Module.End.HasEigenvalue (adj n k).mulVecLin l} = Set.range h.eigenvalues := by
    rw [← h.spectrum_real_eq_range_eigenvalues, ← Matrix.spectrum_mulVecLin]
    ext l
    exact Module.End.hasEigenvalue_iff_mem_spectrum
  rw [eq] at hl
  obtain ⟨i, hi⟩ := hl.1
  exact ⟨fun i => hl.2 ⟨i, rfl⟩, i, hi.symm⟩

/-- `k d = (n - k) c`. -/
lemma degree (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (k : ℝ) * (n - k).choose k = ((n : ℝ) - k) * (n - k - 1).choose (k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, n - (r + 1) = N + 1 := ⟨n - (r + 1) - 1, by omega⟩
  have cast : (n : ℝ) - ((r + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    rw [← hN, Nat.cast_sub (by omega)]
  rw [cast, hN, mul_comm]
  exact_mod_cast (Nat.add_one_mul_choose_eq N r).symm

/-- `(k / n) C(n, k) = C(n - 1, k - 1)`. -/
lemma share (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (k : ℝ) / n * n.choose k = (n - 1).choose (k - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h : (((N + 1) * N.choose r : ℕ) : ℝ) = ((N + 1).choose (r + 1) * (r + 1) : ℕ) :=
    congrArg _ (Nat.add_one_mul_choose_eq N r)
  push_cast at h ⊢
  field_simp
  linarith

/-- Step 2. The bound. -/
lemma bound (hk : 1 ≤ k) (hn : 2 * k ≤ n) (F : Family n) (uniform : ∀ s ∈ F, s.card = k)
    (h : Meet F) : F.card ≤ (n - 1).choose (k - 1) := by
  classical
  let S : Finset (Vert n k) := univ.filter fun K => K.1 ∈ F
  have size : S.card = F.card := by
    refine card_bij (fun K _ => K.1) (fun K i => (mem_filter.mp i).2)
      (fun _ _ _ _ e => Subtype.ext e) fun s i => ?_
    exact ⟨⟨s, uniform s i⟩, mem_filter.mpr ⟨mem_univ _, i⟩, rfl⟩
  -- Step 1: no two members are joined, and the degree is at least one.
  have free : ∀ K ∈ S, ∀ L ∈ S, ¬ (kneserGraph n k).Adj K L := by
    intro K i L j a
    obtain ⟨x, u, v⟩ := h _ (mem_filter.mp i).2 _ (mem_filter.mp j).2
    exact disjoint_left.mp ((joined hk).mp a) u v
  have hd : (1 : ℝ) ≤ (n - k).choose k := by
    exact_mod_cast Nat.choose_pos (show k ≤ n - k by omega)
  have verts : Fintype.card (Vert n k) = n.choose k := by
    rw [← Fintype.card_fin n, ← Fintype.card_finset_len, Fintype.card_fin]
    exact Fintype.card_congr (Equiv.refl _)
  have : Nonempty (Vert n k) := Fintype.card_pos_iff.mp
    (verts ▸ Nat.choose_pos (by omega))
  have key := (hoffman (kneserGraph n k) hd (regular hk) (least hk hn)).2.1 S free
  have pc : (0 : ℝ) < (n - k - 1).choose (k - 1) := by
    exact_mod_cast Nat.choose_pos (show k - 1 ≤ n - k - 1 by omega)
  have pk : (0 : ℝ) < k := by exact_mod_cast hk
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ratio : -(-((n - k - 1).choose (k - 1) : ℝ)) /
      ((n - k).choose k - -((n - k - 1).choose (k - 1) : ℝ)) = k / n := by
    have := degree hk hn
    rw [div_eq_div_iff (by linarith) pn.ne']
    linarith
  rw [ratio, verts, share hk hn, size] at key
  exact_mod_cast key

/-- Step 3. The sets that contain `a`: one chooses the other `k - 1` elements. -/
lemma sharp (a : Fin n) (hk : 1 ≤ k) :
    (∀ s ∈ Matchings.ErdosKoRado.star a k, s.card = k) ∧ Meet (Matchings.ErdosKoRado.star a k) ∧
      (Matchings.ErdosKoRado.star a k).card = (n - 1).choose (k - 1) := by
  classical
  have eq : Matchings.ErdosKoRado.star a k = ((univ.erase a).powersetCard (k - 1)).image (insert a) := by
    ext s
    simp only [Matchings.ErdosKoRado.star, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨h, i⟩
      exact ⟨s.erase a, ⟨erase_subset_erase _ (subset_univ _), by rw [card_erase_of_mem i, h]⟩,
        insert_erase i⟩
    · rintro ⟨t, ⟨h, i⟩, rfl⟩
      have : a ∉ t := fun j => by simpa using h j
      exact ⟨by rw [card_insert_of_notMem this, i]; omega, mem_insert_self _ _⟩
  refine ⟨fun s h => (mem_powersetCard.mp (mem_filter.mp h).1).2,
    fun s i t j => ⟨a, (mem_filter.mp i).2, (mem_filter.mp j).2⟩, ?_⟩
  rw [eq, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ a), card_univ,
    Fintype.card_fin]
  intro s hs t ht e
  have out {s : Finset (Fin n)} (h : s ∈ (univ.erase a).powersetCard (k - 1)) : a ∉ s :=
    fun j => by simpa using (mem_powersetCard.mp h).1 j
  rw [← erase_insert (out hs), ← erase_insert (out ht)]
  exact congrArg (·.erase a) e

/-- comb.order.erdos-ko-rado.proof-by-eigenvalues -/
theorem erdos_ko_rado (hk : 1 ≤ k) (hn : 2 * k ≤ n) (F : Family n)
    (uniform : ∀ s ∈ F, s.card = k) (h : Meet F) :
    F.card ≤ (n - 1).choose (k - 1) ∧
    ∀ a : Fin n, (∀ s ∈ Matchings.ErdosKoRado.star a k, s.card = k) ∧ Meet (Matchings.ErdosKoRado.star a k) ∧
      (Matchings.ErdosKoRado.star a k).card = (n - 1).choose (k - 1) :=
  ⟨bound hk hn F uniform h, fun a => sharp a hk⟩

end Arche.Lessons.CombSecondProofs.EkrSpectral
