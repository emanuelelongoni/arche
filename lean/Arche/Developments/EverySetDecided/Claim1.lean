import Arche.Developments.CloseEnough.Claim1
import Arche.Lessons.First.W4Topology.UltrafilterLimits

set_option autoImplicit false

namespace Arche.Developments.EverySetDecided.Claim1

/-!
Certificate for the claim `m1` of `dev.top.filters.compact-tests.every-set-decided`, stated in the
opening with its pause and in "Large and small".

`ℕ+` are the places `1, 2, 3, …`. A bounded sequence is a function `x : ℕ+ → ℝ` with `|x n| ≤ M` for
some `M`. Filters are families of sets:
* `Proper 𝓕`: `𝓕` is not empty, contains with each set every larger one and with two sets their
  intersection, and `∅` does not belong to it;
* `IsUltra 𝓤`: `𝓤` is a proper filter and contains `A` or `Aᶜ` for every set `A` (`isUltra_iff`);
* `image f 𝓕`: all `V` with `f⁻¹(V)` in `𝓕`; `reaches 𝓕 y`: every open set around `y` is in `𝓕`;
* `HasLimit f 𝓕 y`: the image of `𝓕` under `f` converges to `y`.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Lessons.First.W4Topology.Ultrafilters (IsUltra isUltra_of_proper)
open Arche.Developments.CloseEnough.Claim1

/-- The bounded sequences of real numbers. -/
abbrev BSeq : Type := {x : ℕ+ → ℝ // ∃ M : ℝ, ∀ n, |x n| ≤ M}

/-- The sum of two bounded sequences. -/
def plus (x y : BSeq) : BSeq := ⟨fun n => x.1 n + y.1 n, by
  obtain ⟨M, hM⟩ := x.2
  obtain ⟨K, hK⟩ := y.2
  exact ⟨M + K, fun n => (abs_add_le _ _).trans (add_le_add (hM n) (hK n))⟩⟩

/-- The product of two bounded sequences. -/
def times (x y : BSeq) : BSeq := ⟨fun n => x.1 n * y.1 n, by
  obtain ⟨M, hM⟩ := x.2
  obtain ⟨K, hK⟩ := y.2
  refine ⟨M * K, fun n => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM n) (hK n) (abs_nonneg _) ((abs_nonneg _).trans (hM n))⟩

/-- The usual convergence of a sequence. -/
def Tends (x : ℕ+ → ℝ) (a : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ+, ∀ n ≥ N, |x n - a| < ε

/-- A sequence that converges keeps its usual limit. -/
def Usual (lim : BSeq → ℝ) : Prop := ∀ (x : BSeq) (a : ℝ), Tends x.1 a → lim x = a

/-- The limit of a sum is the sum of the limits. -/
def Sums (lim : BSeq → ℝ) : Prop := ∀ x y, lim (plus x y) = lim x + lim y

/-- The limit of a product is the product of the limits. -/
def Products (lim : BSeq → ℝ) : Prop := ∀ x y, lim (times x y) = lim x * lim y

open Classical in
/-- The sequence that is `1` at the places in `A` and `0` at the others. -/
noncomputable def ind (A : Set ℕ+) : BSeq := ⟨fun n => if n ∈ A then 1 else 0, 1, fun n => by
  by_cases h : n ∈ A <;> simp [h]⟩

/-- The sequence `0, 1, 0, 1, …`. -/
noncomputable def zeroOne : BSeq := ind {n | Even (n : ℕ)}

/-- The sequence `1, 0, 1, 0, …`. -/
noncomputable def oneZero : BSeq := ind {n | Odd (n : ℕ)}

theorem ind_mem {A : Set ℕ+} {n : ℕ+} (h : n ∈ A) : (ind A).1 n = 1 := by simp [ind, h]

theorem ind_notMem {A : Set ℕ+} {n : ℕ+} (h : n ∉ A) : (ind A).1 n = 0 := by simp [ind, h]

theorem times_ind (A B : Set ℕ+) : times (ind A) (ind B) = ind (A ∩ B) := by
  refine Subtype.ext (funext fun n => ?_)
  change (ind A).1 n * (ind B).1 n = _
  by_cases hA : n ∈ A <;> by_cases hB : n ∈ B <;> simp [ind, hA, hB]

theorem plus_ind (A : Set ℕ+) : plus (ind A) (ind Aᶜ) = ind univ := by
  refine Subtype.ext (funext fun n => ?_)
  change (ind A).1 n + (ind Aᶜ).1 n = _
  by_cases hA : n ∈ A <;> simp [ind, hA]

/-- An ultrafilter, in the words of the text. -/
theorem isUltra_iff {X : Type*} (𝓤 : Set (Set X)) :
    IsUltra 𝓤 ↔ Proper 𝓤 ∧ ∀ A, A ∈ 𝓤 ∨ Aᶜ ∈ 𝓤 :=
  ⟨fun h => ⟨h.proper, h.decides⟩, fun h => isUltra_of_proper h.1 h.2⟩

section
variable {lim : BSeq → ℝ}

theorem lim_cofinite (h : Usual lim) {A : Set ℕ+} (hA : Aᶜ.Finite) : lim (ind A) = 1 := by
  refine h _ _ fun ε hε => ?_
  obtain ⟨N, hN⟩ := hA.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnA : n ∈ A := by
    by_contra hc
    exact ((PNat.lt_add_right N 1).trans_le hn).not_ge (hN hc)
  rw [ind_mem hnA, sub_self, abs_zero]
  exact hε

/-- Each term is its own square. -/
theorem lim_ind (h : Products lim) (A : Set ℕ+) : lim (ind A) = 0 ∨ lim (ind A) = 1 := by
  have e := h (ind A) (ind A)
  rw [times_ind, inter_self] at e
  have : lim (ind A) * (lim (ind A) - 1) = 0 := by linarith
  exact (mul_eq_zero.1 this).imp_right sub_eq_zero.1

theorem lim_compl (h : Usual lim) (hs : Sums lim) (A : Set ℕ+) :
    lim (ind Aᶜ) = 1 - lim (ind A) := by
  have e := hs (ind A) (ind Aᶜ)
  rw [plus_ind, lim_cofinite h (by simp)] at e
  linarith

/-- The large sets form an ultrafilter. -/
theorem large_ultra (h : Usual lim) (hs : Sums lim) (hp : Products lim) :
    IsUltra {A | lim (ind A) = 1} where
  empty h0 := by
    have e := lim_compl h hs univ
    have h1 : lim (ind univ) = 1 := lim_cofinite h (by simp)
    rw [compl_univ, h1] at e
    have h0' : lim (ind ∅) = 1 := h0
    linarith
  inter A hA B hB := by
    have hA' : lim (ind A) = 1 := hA
    have hB' : lim (ind B) = 1 := hB
    change lim (ind (A ∩ B)) = 1
    rw [← times_ind, hp, hA', hB', one_mul]
  larger A hA B hAB := by
    have hA' : lim (ind A) = 1 := hA
    have e := hp (ind A) (ind B)
    rw [times_ind, inter_eq_left.2 hAB, hA', one_mul] at e
    exact e.symm
  decides A := by
    rcases lim_ind hp A with h0 | h1
    · refine .inr ?_
      change lim (ind Aᶜ) = 1
      rw [lim_compl h hs, h0, sub_zero]
    · exact .inl h1

end

/-- The claim `m1`. -/
theorem certificate :
    -- the notion of an ultrafilter
    (∀ (X : Type*) (𝓤 : Set (Set X)), IsUltra 𝓤 ↔ Proper 𝓤 ∧ ∀ A, A ∈ 𝓤 ∨ Aᶜ ∈ 𝓤) ∧
    -- the two sequences, at the places `1, 2, 3, …`
    (∀ n : ℕ+, zeroOne.1 n = (if Even (n : ℕ) then 1 else 0) ∧
      oneZero.1 n = if Even (n : ℕ) then 0 else 1) ∧
    -- what such a limit must do
    (∀ lim : BSeq → ℝ, Usual lim → Sums lim → Products lim →
      (lim zeroOne = 0 ∨ lim zeroOne = 1) ∧ lim oneZero = 1 - lim zeroOne ∧
      (∀ A, lim (ind A) = 0 ∨ lim (ind A) = 1) ∧
      IsUltra {A | lim (ind A) = 1} ∧
      (∀ A : Set ℕ+, Aᶜ.Finite → A ∈ {A | lim (ind A) = 1}) ∧
      ∀ A : Set ℕ+, A.Finite → A ∉ {A | lim (ind A) = 1}) ∧
    -- the sets that contain the place 5: an ultrafilter, and the limit along it is the value at 5
    (IsUltra {A : Set ℕ+ | 5 ∈ A} ∧
      ∀ (x : ℕ+ → ℝ) (L : ℝ), HasLimit x {A | 5 ∈ A} L ↔ L = x 5) := by
  refine ⟨fun X => isUltra_iff, fun n => ⟨?_, ?_⟩, fun lim h hs hp => ⟨lim_ind hp _, ?_,
    lim_ind hp, large_ultra h hs hp, fun A => lim_cofinite h, fun A hA h1 => ?_⟩,
    ⟨fun h => h, fun _ hA _ hB => ⟨hA, hB⟩, fun _ hA _ hAB => hAB hA, fun A => em _⟩,
    fun x L => ⟨fun h => ?_, ?_⟩⟩
  · by_cases hn : Even (n : ℕ) <;> simp [zeroOne, ind, hn]
  · by_cases hn : Even (n : ℕ) <;> simp [oneZero, ind, hn]
  · rw [zeroOne, ← lim_compl h hs]
    have e : {n : ℕ+ | Even (n : ℕ)}ᶜ = {n : ℕ+ | Odd (n : ℕ)} :=
      ext fun n => Nat.not_even_iff_odd (n := n)
    rw [e, oneZero]
  · have h2 := lim_cofinite h (A := Aᶜ) (by rwa [compl_compl])
    have h1' : lim (ind A) = 1 := h1
    rw [lim_compl h hs, h1'] at h2
    norm_num at h2
  · by_contra hne
    exact (h {x 5}ᶜ isOpen_compl_singleton hne : x 5 ∈ ({x 5} : Set ℝ)ᶜ) rfl
  · rintro rfl V _ hV
    exact hV

end Arche.Developments.EverySetDecided.Claim1
