import Arche.Lessons.GroupProofs.FreePresentations2.Shared
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Order.Lattice.Nat

/-!
# Walks in a Cayley graph spell words

The Cayley graph of `G` for `S` has the elements of `G` as vertices and an edge labelled `s` from `g`
to `g s` for `g ∈ G` and `s ∈ S`. A word in `S` is a list of pairs `(s, true)`, read `s`, and
`(s, false)`, read `s⁻¹`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.CayleyGraph

open FreePresentations2.Shared

variable {G : Type*} [Group G] (S : Set G)

/-- The value in `G` of a word in `S`. -/
def value (w : Word S) : G := val (fun s : S => (s : G)) w

/-- An edge labelled by an element of `S` joins `g` and `h`, in one of the two directions. -/
def Joined (g h : G) : Prop := ∃ s ∈ S, h = g * s ∨ g = h * s

/-- `v 0, …, v r` is a walk of length `r`. The later values of `v` play no part. -/
def IsWalk (v : ℕ → G) (r : ℕ) : Prop := ∀ i < r, Joined S (v i) (v (i + 1))

/-- The walk `v 0, …, v r`, with `r` the length of `w`, reads the word `w`: step `i` follows an edge
with the label of the letter `i`, forwards for `s` and backwards for `s⁻¹`. -/
def Reads (v : ℕ → G) (w : Word S) : Prop := ∀ (i : ℕ) (h : i < w.length),
  (w[i].2 = true ∧ v (i + 1) = v i * w[i].1) ∨ (w[i].2 = false ∧ v i = v (i + 1) * w[i].1)

/-- There is a walk of length `r` from `g` to `h`. -/
def WalkFromTo (g h : G) (r : ℕ) : Prop := ∃ v : ℕ → G, IsWalk S v r ∧ v 0 = g ∧ v r = h

/-- Any two vertices are joined by a walk. -/
def Connected : Prop := ∀ g h : G, ∃ r, WalkFromTo S g h r

/-- The least length of a walk from `g` to `h`. -/
noncomputable def dist (g h : G) : ℕ := sInf {r | WalkFromTo S g h r}

/-- The word length: the least length of a word in `S` with value `g`. -/
noncomputable def wordLength (g : G) : ℕ := sInf {r | ∃ w : Word S, w.length = r ∧ value S w = g}

variable {S}

/-- Every walk reads a word of the same length. -/
lemma exists_reads {v : ℕ → G} {r : ℕ} (h : IsWalk S v r) :
    ∃ w : Word S, w.length = r ∧ Reads S v w := by
  have (i : Fin r) : ∃ y : S × Bool, (y.2 = true ∧ v (i + 1) = v i * y.1) ∨
      (y.2 = false ∧ v i = v (i + 1) * y.1) := by
    obtain ⟨s, hs, e | e⟩ := h i i.2
    exacts [⟨(⟨s, hs⟩, true), .inl ⟨rfl, e⟩⟩, ⟨(⟨s, hs⟩, false), .inr ⟨rfl, e⟩⟩]
  choose f hf using this
  refine ⟨List.ofFn f, by simp, fun i hi => ?_⟩
  have hi' : i < r := by simpa using hi
  simpa using hf ⟨i, hi'⟩

/-- A sequence that reads a word is a walk. -/
lemma Reads.isWalk {v : ℕ → G} {w : Word S} (h : Reads S v w) : IsWalk S v w.length := by
  intro i hi
  rcases h i hi with ⟨-, e⟩ | ⟨-, e⟩
  exacts [⟨_, w[i].1.2, .inl e⟩, ⟨_, w[i].1.2, .inr e⟩]

lemma value_take_succ (w : Word S) (i : ℕ) (h : i < w.length) :
    value S (w.take (i + 1)) =
      value S (w.take i) * cond w[i].2 (w[i].1 : G) (w[i].1 : G)⁻¹ := by
  rw [← List.take_append_getElem h, value, value, val_append]
  simp [val]

/-- By induction on `i`, `v i = v 0 w₁ ⋯ wᵢ`. -/
lemma Reads.vertex {v : ℕ → G} {w : Word S} (h : Reads S v w) :
    ∀ i ≤ w.length, v i = v 0 * value S (w.take i) := by
  intro i
  induction i with
  | zero => simp [value]
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    rw [value_take_succ w i hi, ← mul_assoc, ← ih]
    rcases h i hi with ⟨b, e⟩ | ⟨b, e⟩
    · simp [b, e]
    · rw [b, e]; simp

/-- The end of a walk is its start times the value of the word. -/
lemma Reads.last {v : ℕ → G} {w : Word S} (h : Reads S v w) :
    v w.length = v 0 * value S w := by
  simpa using h.vertex w.length le_rfl

/-- From any vertex, any word is read by a walk. -/
lemma reads_word (g : G) (w : Word S) : Reads S (fun i => g * value S (w.take i)) w := by
  intro i hi
  dsimp only
  rw [value_take_succ w i hi]
  cases b : w[i].2 <;> simp [mul_assoc]

/-- The walks from `g` to `h` read the words with value `g⁻¹ h`. -/
lemma walk_iff {g h : G} {r : ℕ} :
    WalkFromTo S g h r ↔ ∃ w : Word S, w.length = r ∧ value S w = g⁻¹ * h := by
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    obtain ⟨w, rfl, hw⟩ := exists_reads hv
    exact ⟨w, rfl, by rw [hw.last, inv_mul_cancel_left]⟩
  · rintro ⟨w, rfl, hw⟩
    refine ⟨_, (reads_word g w).isWalk, by simp [value], ?_⟩
    simp [hw]

/-- The values of the words in `S` form `⟨S⟩`. -/
lemma mem_closure_iff {g : G} : g ∈ Subgroup.closure S ↔ ∃ w : Word S, value S w = g := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem s hs => exact ⟨[(⟨s, hs⟩, true)], by simp [value, val]⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u ++ v, val_append _ _ _⟩
    | inv x _ hx =>
      obtain ⟨u, rfl⟩ := hx
      exact ⟨_, val_invRev _ _⟩
  · rintro ⟨w, rfl⟩
    refine list_prod_mem fun x hx => ?_
    obtain ⟨⟨s, b⟩, -, rfl⟩ := List.mem_map.1 hx
    cases b
    exacts [inv_mem (Subgroup.subset_closure s.2), Subgroup.subset_closure s.2]

/-- grp.free.cayley-graph.proof-walks-spell-words.
Every walk reads a word of its length, its end is its start times the value of that word, and every
word is read by a walk from any vertex. (1) The Cayley graph is connected iff `S` generates `G`.
(2) If `S` generates `G`, the least lengths exist and the distance from `g` to `h` is the word length
of `g⁻¹ h`; in particular the distance from `e` to `g` is the word length of `g`. -/
theorem walks_spell_words (S : Set G) :
    ((∀ v r, IsWalk S v r → ∃ w : Word S, w.length = r ∧ Reads S v w) ∧
      (∀ v (w : Word S), Reads S v w → IsWalk S v w.length ∧ v w.length = v 0 * value S w) ∧
      ∀ (g : G) (w : Word S), ∃ v, v 0 = g ∧ Reads S v w) ∧
    (Connected S ↔ Subgroup.closure S = ⊤) ∧
    (Subgroup.closure S = ⊤ →
      (∀ g h, IsLeast {r | WalkFromTo S g h r} (dist S g h)) ∧
      (∀ g, IsLeast {r | ∃ w : Word S, w.length = r ∧ value S w = g} (wordLength S g)) ∧
      (∀ g h, dist S g h = wordLength S (g⁻¹ * h)) ∧
      ∀ g, dist S 1 g = wordLength S g) := by
  have dist_eq (g h : G) : dist S g h = wordLength S (g⁻¹ * h) := by
    simp only [dist, wordLength, walk_iff]
  refine ⟨⟨fun v r => exists_reads, fun v w h => ⟨h.isWalk, h.last⟩,
    fun g w => ⟨_, by simp [value], reads_word g w⟩⟩, ⟨fun h => ?_, fun h g k => ?_⟩, fun h => ?_⟩
  · refine (Subgroup.eq_top_iff' _).2 fun g => mem_closure_iff.2 ?_
    obtain ⟨r, hr⟩ := h 1 g
    obtain ⟨w, -, hw⟩ := walk_iff.1 hr
    exact ⟨w, by simpa using hw⟩
  · obtain ⟨w, hw⟩ := mem_closure_iff.1 (h ▸ Subgroup.mem_top (g⁻¹ * k))
    exact ⟨_, walk_iff.2 ⟨w, rfl, hw⟩⟩
  · have least {A : Set ℕ} (hA : A.Nonempty) : IsLeast A (sInf A) :=
      ⟨Nat.sInf_mem hA, fun _ => Nat.sInf_le⟩
    have words (g : G) : ∃ w : Word S, value S w = g :=
      mem_closure_iff.1 (h ▸ Subgroup.mem_top g)
    refine ⟨fun g k => least ?_, fun g => least ?_, dist_eq, fun g => by simp [dist_eq]⟩
    · obtain ⟨w, hw⟩ := words (g⁻¹ * k)
      exact ⟨_, walk_iff.2 ⟨w, rfl, hw⟩⟩
    · obtain ⟨w, hw⟩ := words g
      exact ⟨_, w, rfl, hw⟩

end Arche.Lessons.GroupProofs.FreePresentations1.CayleyGraph
