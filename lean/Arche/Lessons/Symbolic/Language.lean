import Arche.Lessons.Symbolic.Subshift
import Arche.Lessons.Series.Fekete

/-! A subshift is given by its forbidden words; its entropy; the number of its periodic points. -/

open Set Filter Topology
open Arche.Lessons.Symbolic.Subshift
namespace Arche.Lessons.Symbolic.Language

variable {A : Type}

/-- Agreement on a window that contains the places `i, …, i+n-1` gives the same word there. -/
lemma word_of_agree {x y : Seq A} {i : ℤ} {n N : ℕ} (h : Agree N x y) (a : -(N : ℤ) ≤ i)
    (b : i + n ≤ N) : word x i n = word y i n :=
  word_eq_iff.mpr fun k hk => h _ (by omega) (by omega)

/-- Step 1: every `X_F` is closed and shift-invariant. -/
theorem avoid_isSubshift (F : Set (List A)) : IsSubshift (avoid F) := by
  refine isSubshift_iff.mpr ⟨isClosed_of fun x hx => ?_, fun x => ?_⟩
  · -- a word of `F` that occurs in `x` occurs in all sequences that agree on a window
    obtain ⟨w, hw, i, e⟩ : ∃ w ∈ F, Occurs w x := by simpa [avoid] using hx
    refine ⟨i.natAbs + w.length, fun y h hy => hy w hw ⟨i, ?_⟩⟩
    rw [← word_of_agree h (by omega) (by omega), e]
  · -- `x` and `σ(x)` contain the same words
    have (w : List A) : Occurs w (shift x) ↔ Occurs w x := by
      have key (i : ℤ) : word (shift x) i w.length = word x (i + 1) w.length :=
        word_translate x 1 i _
      constructor
      · rintro ⟨i, h⟩
        exact ⟨i + 1, key i ▸ h⟩
      · rintro ⟨i, h⟩
        exact ⟨i - 1, by rw [key, sub_add_cancel, h]⟩
    simp only [avoid, mem_ofPred_eq, this]

/-- A sequence all of whose windows are allowed lies in the subshift. -/
theorem mem_of_windows {X : Set (Seq A)} (h : IsSubshift X) {x : Seq A}
    (hx : ∀ n : ℕ, word x (-n) (2 * n + 1) ∈ L X) : x ∈ X := by
  refine mem_of_agree h.1 fun n => ?_
  -- a translate of a member in which the word occurs agrees with `x` on `[-n, n]`
  obtain ⟨y, hy, e⟩ := exists_word_at h ⟨hx n, length_word _ _ _⟩ (-n)
  exact ⟨y, hy, agree_iff_word.mpr e.symm⟩

theorem mem_iff {X : Set (Seq A)} (h : IsSubshift X) {x : Seq A} :
    x ∈ X ↔ ∀ i n, word x i n ∈ L X :=
  ⟨fun hx i n => (word_mem hx i n).1, fun hx => mem_of_windows h fun _ => hx _ _⟩

/-- Step 1: `X = X_F` for the set `F` of the words that are not in `L(X)`. -/
theorem eq_avoid {X : Set (Seq A)} (h : IsSubshift X) : X = avoid {w | w ∉ L X} := by
  ext x
  constructor
  · exact fun hx w hw o => hw ⟨x, hx, o⟩
  · intro hx
    refine mem_of_windows h fun n => ?_
    by_contra c
    exact hx _ c ⟨-n, by rw [length_word]⟩

theorem ncard_pos [Finite A] {X : Set (Seq A)} (ne : X.Nonempty) (n : ℕ) :
    0 < (Ln X n).ncard := by
  obtain ⟨x, hx⟩ := ne
  exact (Set.ncard_pos (finite_Ln X n)).mpr ⟨_, word_mem hx 0 n⟩

/-- Step 2: `|L_{m+n}(X)| ≤ |L_m(X)| |L_n(X)|`. -/
theorem ncard_add [Finite A] (X : Set (Seq A)) (m n : ℕ) :
    (Ln X (m + n)).ncard ≤ (Ln X m).ncard * (Ln X n).ncard := by
  rw [← ncard_prod]
  refine ncard_le_ncard_of_injOn (fun w => (w.take m, w.drop m)) ?_ ?_
    ((finite_Ln X m).prod (finite_Ln X n))
  · intro w hw
    obtain ⟨x, hx, i, rfl⟩ := mem_Ln.mp hw
    simp only [word_add]
    rw [List.take_left' (length_word _ _ _), List.drop_left' (length_word _ _ _)]
    exact ⟨word_mem hx _ _, word_mem hx _ _⟩
  · intro u _ v _ e
    rw [← List.take_append_drop m u, ← List.take_append_drop m v]
    exact congrArg₂ _ (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- The numbers `ln|L_n(X)| / n` for `n ≥ 1`. -/
noncomputable def rates (X : Set (Seq A)) : Set ℝ :=
  (fun n : ℕ => Real.log (Ln X n).ncard / n) '' Ici 1

/-- The entropy `h(X)`, defined as the infimum of the rates; `language` shows that it is
their limit. -/
noncomputable def entropy (X : Set (Seq A)) : ℝ := sInf (rates X)

/-- Step 2: the limit exists and is the infimum. -/
theorem entropy_limit [Finite A] {X : Set (Seq A)} (ne : X.Nonempty) :
    Tendsto (fun n : ℕ => Real.log (Ln X n).ncard / n) atTop (𝓝 (entropy X)) ∧
      IsGLB (rates X) (entropy X) := by
  have low : BddBelow (rates X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, -, rfl⟩
    exact div_nonneg (Real.log_natCast_nonneg _) n.cast_nonneg
  refine ⟨?_, isGLB_csInf ⟨_, 1, mem_Ici.mpr le_rfl, rfl⟩ low⟩
  refine (Series.Fekete.fekete (fun n => Real.log (Ln X n).ncard) fun m n _ _ => ?_).1 low
  have p := ncard_pos ne m
  have q := ncard_pos ne n
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by exact_mod_cast ncard_pos ne (m + n))
    (by exact_mod_cast ncard_add X m n)

lemma periodic_eq {x : Seq A} {n : ℕ} (h : shift^[n] x = x) (i : ℤ) : x (i + n) = x i :=
  (shift_iterate x n i).symm.trans (congrFun h i)

/-- Step 3: a sequence with `σ^n(x) = x` is determined by `x_{[0,n-1]}`. -/
theorem periodic_determined {x y : Seq A} {n : ℕ} (hn : 1 ≤ n) (hx : shift^[n] x = x)
    (hy : shift^[n] y = y) (e : word x 0 n = word y 0 n) : x = y := by
  have p : Function.Periodic x (n : ℤ) := periodic_eq hx
  have q : Function.Periodic y (n : ℤ) := periodic_eq hy
  funext i
  have r := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
  have l := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
  have := word_eq_iff.mp e (i % n).toNat (by omega)
  rw [Int.toNat_of_nonneg r, zero_add] at this
  rw [← p.int_mul (i / n) (i % n), ← q.int_mul (i / n) (i % n), Int.cast_id,
    Int.emod_add_ediv_mul] at this
  exact this

theorem ncard_Ln_le [Finite A] (X : Set (Seq A)) (n : ℕ) :
    (Ln X n).ncard ≤ Nat.card A ^ n := by
  have := Fintype.ofFinite A
  calc (Ln X n).ncard ≤ {w : List A | w.length = n}.ncard :=
        ncard_le_ncard (fun _ h => h.2) (finite_length n)
    _ = Nat.card (List.Vector A n) := rfl
    _ = Nat.card A ^ n := by rw [Nat.card_eq_fintype_card, card_vector, Nat.card_eq_fintype_card]

/-- top.symbolic.language.proof, all three parts. -/
theorem language [Finite A] :
    (∀ F : Set (List A), IsSubshift (avoid F)) ∧
    (∀ X : Set (Seq A), IsSubshift X → X = avoid {w | w ∉ L X}) ∧
    (∀ X Y : Set (Seq A), IsSubshift X → IsSubshift Y → L X = L Y → X = Y) ∧
    (∀ X : Set (Seq A), IsSubshift X → X.Nonempty →
      Tendsto (fun n : ℕ => Real.log (Ln X n).ncard / n) atTop (𝓝 (entropy X)) ∧
      IsGLB ((fun n : ℕ => Real.log (Ln X n).ncard / n) '' Ici 1) (entropy X)) ∧
    (∀ X : Set (Seq A), IsSubshift X → ∀ n : ℕ, 1 ≤ n →
      {x ∈ X | shift^[n] x = x}.Finite ∧
      {x ∈ X | shift^[n] x = x}.ncard ≤ (Ln X n).ncard ∧
      (Ln X n).ncard ≤ Nat.card A ^ n) := by
  refine ⟨avoid_isSubshift, fun X h => eq_avoid h, fun X Y hX hY e => ?_,
    fun X _ ne => entropy_limit ne, fun X _ n hn => ?_⟩
  · rw [eq_avoid hX, eq_avoid hY, e]
  · have maps : MapsTo (fun x => word x 0 n) {x ∈ X | shift^[n] x = x} (Ln X n) :=
      fun x hx => word_mem hx.1 0 n
    have inj : InjOn (fun x => word x 0 n) {x ∈ X | shift^[n] x = x} :=
      fun x hx y hy e => periodic_determined hn hx.2 hy.2 e
    exact ⟨Finite.of_injOn maps inj (finite_Ln X n),
      ncard_le_ncard_of_injOn _ maps inj (finite_Ln X n), ncard_Ln_le X n⟩

end Arche.Lessons.Symbolic.Language
