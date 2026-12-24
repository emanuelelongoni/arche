import Mathlib.Data.Set.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Words in sequences, their number, the number of a letter in a word, and uniform
frequencies. A sequence is a function on `ℕ` or on `ℤ`, and a word is a list of letters. -/

namespace Arche.Lessons.Symbolic.Words

variable {A : Type*}

section Both
variable {I : Type*} [AddCommMonoidWithOne I]

/-- The word `x_k x_{k+1} ⋯ x_{k+n-1}` of the length `n` at the place `k`. The index set is
`ℕ` or `ℤ`. -/
def word (x : I → A) (k : I) (n : ℕ) : List A :=
  (List.range n).map fun i : ℕ => x (k + (i : I))

/-- The complexity `p_x(n)`: the number of the different words of length `n` in `x`. -/
noncomputable def complexity (x : I → A) (n : ℕ) : ℕ :=
  (Set.range fun k => word x k n).ncard

@[simp] lemma length_word (x : I → A) (k : I) (n : ℕ) : (word x k n).length = n := by
  simp [word]

@[simp] lemma word_zero (x : I → A) (k : I) : word x k 0 = [] := rfl

lemma word_eq_iff {x y : I → A} {k l : I} {n : ℕ} :
    word x k n = word y l n ↔ ∀ i < n, x (k + (i : I)) = y (l + (i : I)) := by
  simp [word]

lemma word_succ (x : I → A) (k : I) (n : ℕ) :
    word x k (n + 1) = word x k n ++ [x (k + (n : I))] := by
  simp [word, List.range_succ]

lemma word_succ' (x : I → A) (k : I) (n : ℕ) :
    word x k (n + 1) = x k :: word x (k + 1) n := by
  simp only [word, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ => ?_
    simp [add_comm, add_left_comm]

lemma word_add (x : I → A) (k : I) (m n : ℕ) :
    word x k (m + n) = word x k m ++ word x (k + (m : I)) n := by
  simp [word, List.range_add, Function.comp_def, add_assoc]

lemma words_finite [Finite A] (x : I → A) (n : ℕ) :
    (Set.range fun k => word x k n).Finite :=
  (List.finite_length_eq A n).subset (by rintro _ ⟨k, rfl⟩; simp)

lemma complexity_zero (x : I → A) : complexity x 0 = 1 := by
  have h : (Set.range fun k => word x k 0) = {[]} := by simp [Set.range_const]
  rw [complexity, h, Set.ncard_singleton]

/-- A change of the names of the letters does not change the complexity. -/
lemma complexity_comp {B : Type*} {f : A → B} (hf : Function.Injective f) (x : I → A) (n : ℕ) :
    complexity (f ∘ x) n = complexity x n := by
  have h : (Set.range fun k => word (f ∘ x) k n) =
      List.map f '' (Set.range fun k => word x k n) := by
    rw [← Set.range_comp]
    congr 1
    funext k
    simp [word, Function.comp_def]
  rw [complexity, h, Set.ncard_image_of_injective _ (List.map_injective_iff.mpr hf), complexity]

end Both

/-- The word `w` occurs in the sequence `x`. -/
def Occurs (w : List A) (x : ℕ → A) : Prop := ∃ k, word x k w.length = w

/-- The word `w` occurs in every word of a certain length `n₀` of `x`. -/
def Returns (w : List A) (x : ℕ → A) : Prop := ∃ n₀, ∀ k, w <:+: word x k n₀

lemma word_infix (x : ℕ → A) {k n l m : ℕ} (h : k ≤ l) (h' : l + m ≤ k + n) :
    word x l m <:+: word x k n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show a + m ≤ n by omega)
  exact ⟨word x k a, word x (k + (a + m)) b, by subst hb; simp [word_add]⟩

/-- If `w` occurs in every word of length `n₀`, then also in every longer word. -/
lemma Returns.eventually {w : List A} {x : ℕ → A} (h : Returns w x) :
    ∃ n₀, ∀ n ≥ n₀, ∀ k, w <:+: word x k n :=
  let ⟨n₀, h⟩ := h
  ⟨n₀, fun _ hn k => (h k).trans (word_infix x le_rfl (by omega))⟩

/-- The letter `a` has the frequency `ν` in `x`, uniformly in the place `k`. -/
def HasFreq [DecidableEq A] (x : ℕ → A) (a : A) (ν : ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, |((word x k n).count a : ℝ) - n * ν| ≤ ε * n

/-! ### Substitutions on words and on sequences -/

section Substitutions

/-- A substitution applied to a word: the images of the letters one after another. -/
def act (ζ : A → List A) (w : List A) : List A := w.flatMap ζ

/-- The word `ζ^m(b)`. -/
def pow (ζ : A → List A) (m : ℕ) (b : A) : List A := (act ζ)^[m] [b]

/-- A substitution applied to a sequence. The letter at the place `n` is the letter at this place
of the image of the first `n + 1` letters, which has at least `n + 1` letters if no `ζ(b)` is
empty; see `image_spec`. -/
def image (ζ : A → List A) (x : ℕ → A) (n : ℕ) : A := (act ζ (word x 0 (n + 1))).getD n (x 0)

/-- `ζ` is primitive: for some `k ≥ 1` every letter occurs in `ζ^k(b)` for every `b`. -/
def Primitive (ζ : A → List A) : Prop := ∃ k ≥ 1, ∀ a b, a ∈ pow ζ k b

variable {ζ : A → List A}

lemma act_append (u v : List A) : act ζ (u ++ v) = act ζ u ++ act ζ v := List.flatMap_append

lemma iter_append (m : ℕ) (u v : List A) :
    (act ζ)^[m] (u ++ v) = (act ζ)^[m] u ++ (act ζ)^[m] v := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply, act_append, ih]

lemma iter_eq (m : ℕ) (w : List A) : (act ζ)^[m] w = w.flatMap (pow ζ m) := by
  induction w with
  | nil => exact Function.iterate_fixed rfl m
  | cons b w ih => rw [← List.singleton_append, iter_append, ih]; rfl

lemma pow_add (m n : ℕ) (b : A) : pow ζ (m + n) b = (pow ζ n b).flatMap (pow ζ m) := by
  rw [pow, Function.iterate_add_apply, iter_eq]; rfl

lemma length_flatMap_ge {B : A → List A} (hB : ∀ b, B b ≠ []) (w : List A) :
    w.length ≤ (w.flatMap B).length := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have := List.length_pos_iff.mpr (hB b)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

lemma pow_ne (hζ : ∀ b, ζ b ≠ []) (m : ℕ) (b : A) : pow ζ m b ≠ [] := by
  induction m with
  | zero => simp [pow]
  | succ m ih =>
    rw [pow, Function.iterate_succ_apply']
    have := length_flatMap_ge hζ (pow ζ m b)
    have := List.length_pos_iff.mpr ih
    exact List.length_pos_iff.mp (by rw [act]; unfold pow at *; omega)

/-- Every power from `k` on has all letters in every image. -/
lemma mem_pow (hζ : ∀ b, ζ b ≠ []) {k : ℕ} (hk : ∀ a b, a ∈ pow ζ k b) {n : ℕ} (hn : k ≤ n)
    (a b : A) : a ∈ pow ζ n b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (pow_ne hζ t b)
  rw [pow_add]
  exact List.mem_flatMap.mpr ⟨c, hc, hk a c⟩

/-- Words that extend each other are the beginnings of one sequence. -/
lemma prefix_limit {W : ℕ → List A} (hW : ∀ n, W n <+: W (n + 1))
    (len : ∀ n, n < (W (n + 1)).length) (d : A) (m : ℕ) :
    word (fun n => (W (n + 1)).getD n d) 0 (W m).length = W m := by
  have mono {m n : ℕ} (h : m ≤ n) : W m <+: W n := by
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih => exact ih.trans (hW n)
  refine List.ext_getElem (by simp) fun i h h' => ?_
  simp only [word, List.getElem_map, List.getElem_range, Nat.cast_id, zero_add]
  rw [List.getD_eq_getElem _ _ (len i)]
  rcases le_total m (i + 1) with l | l
  · exact ((mono l).getElem h').symm
  · exact (mono l).getElem (len i)

lemma word_prefix (x : ℕ → A) {m n : ℕ} (h : m ≤ n) : word x 0 m <+: word x 0 n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [word_add]
  exact List.prefix_append _ _

/-- The sequence `ζ(x)` begins with `ζ(x_0) ζ(x_1) ⋯ ζ(x_{n-1})` for all `n`. -/
lemma image_spec (hζ : ∀ b, ζ b ≠ []) (x : ℕ → A) (n : ℕ) :
    word (image ζ x) 0 (act ζ (word x 0 n)).length = act ζ (word x 0 n) := by
  refine prefix_limit (W := fun n => act ζ (word x 0 n)) (fun n => ?_) (fun n => ?_) (x 0) n
  · rw [word_succ, act_append]
    exact List.prefix_append _ _
  · have := length_flatMap_ge hζ (word x 0 (n + 1))
    rwa [length_word] at this

lemma iter_image_spec (hζ : ∀ b, ζ b ≠ []) (x : ℕ → A) (m n : ℕ) :
    word ((image ζ)^[m] x) 0 ((act ζ)^[m] (word x 0 n)).length = (act ζ)^[m] (word x 0 n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := image_spec hζ ((image ζ)^[m] x) ((act ζ)^[m] (word x 0 n)).length
    rwa [ih] at this

lemma eq_of_words {x y : ℕ → A} (h : ∀ n, ∃ m > n, word x 0 m = word y 0 m) : x = y := by
  funext n
  obtain ⟨m, hm, e⟩ := h n
  simpa using word_eq_iff.mp e n hm

/-- A sequence is the image of another one as soon as its beginnings are the images. -/
lemma image_eq_of (hζ : ∀ b, ζ b ≠ []) {x y : ℕ → A}
    (h : ∀ n, word y 0 (act ζ (word x 0 n)).length = act ζ (word x 0 n)) : image ζ x = y :=
  eq_of_words fun n => ⟨_, by
      have := length_flatMap_ge hζ (word x 0 (n + 1))
      rwa [length_word] at this,
    (image_spec hζ x (n + 1)).trans (h (n + 1)).symm⟩

/-- A sequence with `ζ(x_n) = x_{2n} x_{2n+1}` for all `n` is fixed by `ζ`. -/
lemma fixed_of_doubling (hζ : ∀ b, ζ b ≠ []) {x : ℕ → A}
    (h : ∀ n, ζ (x n) = [x (2 * n), x (2 * n + 1)]) :
    image ζ x = x := by
  have two (n : ℕ) : act ζ (word x 0 n) = word x 0 (2 * n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [word_succ, act_append, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, word_succ, word_succ]
      simp [act, h]
  exact image_eq_of hζ fun n => by rw [two, length_word]

/-- A fixed sequence is the sequence of the blocks `ζ^m(x_i)`. -/
lemma blocks (hζ : ∀ b, ζ b ≠ []) {x : ℕ → A} {j : ℕ} (hx : (image ζ)^[j] x = x) (t n : ℕ) :
    word x 0 ((word x 0 n).flatMap (pow ζ (j * t))).length =
      (word x 0 n).flatMap (pow ζ (j * t)) := by
  have fix : (image ζ)^[j * t] x = x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hx t
  have := iter_image_spec hζ x (j * t) n
  rwa [fix, iter_eq] at this

end Substitutions

end Arche.Lessons.Symbolic.Words
