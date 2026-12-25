import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.LineOnce.Claim2

/-!
Certificate for the claim `m2` of `dev.comb.graphs.eulerian.every-line-once`, stated in the problem
"A door with two keys".

A sequence of signs is a list, and `w <:+: s` says that `w` is a block of consecutive signs of `s`.
The proof is that of the page, with a longest walk along arrows.
-/

/-! ### A walk that uses every arrow once -/

section Arrows
variable {V E : Type*} [DecidableEq V] (src tgt : E → V)

/-- A list of arrows is a walk: each arrow begins where the one before it ends. -/
def IsWalk (p : List E) : Prop := p.IsChain fun e f => tgt e = src f

variable {src tgt}

/-- A walk leaves each point as often as it comes to it, apart from its beginning and its end. -/
lemma come_and_go (v : V) : ∀ (p : List E) (ne : p ≠ []), IsWalk src tgt p →
    (p.countP fun e => src e = v) + (if tgt (p.getLast ne) = v then 1 else 0) =
      (p.countP fun e => tgt e = v) + (if src (p.head ne) = v then 1 else 0)
  | [e], _, _ => by
    by_cases h1 : src e = v <;> by_cases h2 : tgt e = v <;> simp [h1, h2]
  | e :: f :: p, _, h => by
    unfold IsWalk at h
    rw [List.isChain_cons_cons] at h
    have ih := come_and_go v (f :: p) (by simp) h.2
    rw [List.countP_cons (a := e), List.countP_cons (a := e)]
    simp only [List.getLast_cons_cons, List.head_cons, h.1] at ih ⊢
    by_cases h1 : src e = v <;> by_cases h2 : src f = v <;>
      by_cases h3 : tgt ((f :: p).getLast (by simp)) = v <;>
      simp only [h1, h2, h3, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] at ih ⊢ <;>
      omega

/-- If at every point as many arrows begin as end, and from each arrow a walk leads to each other one,
then some walk uses every arrow exactly once. -/
theorem every_arrow_once [Fintype E] [DecidableEq E] [Nonempty E]
    (balance : ∀ v, (Finset.univ.filter fun e => src e = v).card =
      (Finset.univ.filter fun e => tgt e = v).card)
    (conn : ∀ e f : E, Relation.ReflTransGen (fun e f => tgt e = src f) e f) :
    ∃ p : List E, IsWalk src tgt p ∧ p.Nodup ∧ ∀ e, e ∈ p := by
  -- a longest walk that uses no arrow twice
  obtain ⟨p, ⟨ne, walk, nd⟩, long⟩ : ∃ p : List E, (p ≠ [] ∧ IsWalk src tgt p ∧ p.Nodup) ∧
      ∀ q : List E, IsWalk src tgt q → q.Nodup → q.length ≤ p.length := by
    let P (n : ℕ) : Prop := ∃ p : List E, IsWalk src tgt p ∧ p.Nodup ∧ p.length = n
    have bound (n) (h : P n) : n ≤ Fintype.card E := by
      obtain ⟨p, -, h, rfl⟩ := h
      exact h.length_le_card
    classical
    have one : P 1 := ⟨[Classical.arbitrary E], by simp [IsWalk], by simp, rfl⟩
    obtain ⟨p, h1, h2, h3⟩ := Nat.findGreatest_spec (bound 1 one) one
    have le (n) (h : P n) : n ≤ p.length := h3 ▸ Nat.le_findGreatest (bound n h) h
    refine ⟨p, ⟨?_, h1, h2⟩, fun q h h' => le _ ⟨q, h, h', rfl⟩⟩
    rintro rfl
    exact absurd (le 1 one) (by simp)
  -- at the end of such a walk every arrow is used
  have stuck (q : List E) (hq : q ≠ []) (w : IsWalk src tgt q) (n : q.Nodup)
      (len : q.length = p.length) (f : E) (hf : tgt (q.getLast hq) = src f) : f ∈ q := by
    by_contra no
    have := long (q ++ [f]) (List.isChain_append.mpr ⟨w, by simp, by
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hq, Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hx hy
      exact hf⟩) (List.nodup_append.mpr ⟨n, by simp, by
        intro x hx y hy h
        rw [List.mem_singleton] at hy
        exact no (hy ▸ h ▸ hx)⟩)
    simp [len] at this
  -- it is closed
  have closed : tgt (p.getLast ne) = src (p.head ne) := by
    set v := tgt (p.getLast ne) with hv
    have count (g : E → V) : (p.countP fun e => g e = v) =
        (p.toFinset.filter fun e => g e = v).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
      congr 1
      ext e
      simp
    have out : (p.countP fun e => src e = v) = (Finset.univ.filter fun e => src e = v).card := by
      rw [count]
      congr 1
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and,
        and_iff_right_iff_imp]
      exact fun h => stuck p ne walk nd rfl e h.symm
    have into : (p.countP fun e => tgt e = v) ≤ (Finset.univ.filter fun e => tgt e = v).card := by
      rw [count]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have := come_and_go v p ne walk
    rw [ite_eq_left hv.symm, out, balance v] at this
    by_contra no
    rw [ite_eq_right (Ne.symm no)] at this
    omega
  -- so it can be begun behind each of its arrows
  have onward (e f : E) (he : e ∈ p) (h : tgt e = src f) : f ∈ p := by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem he
    have perm : (b ++ (a ++ [e])).Perm (a ++ e :: b) := by
      rw [List.append_cons a e b]
      exact List.perm_append_comm
    refine perm.mem_iff.mp (stuck (b ++ (a ++ [e])) (by simp) ?_ (perm.nodup_iff.mpr nd)
      perm.length_eq f (by simpa using h))
    unfold IsWalk at walk
    rw [List.append_cons, List.isChain_append] at walk
    refine List.isChain_append.mpr ⟨walk.2.1, walk.1, fun x hx y hy => ?_⟩
    have h1 : (a ++ e :: b).getLast ne = x := by
      have hb : b ≠ [] := by rintro rfl; simp at hx
      rw [List.getLast?_eq_some_getLast hb, Option.mem_some_iff] at hx
      rw [← hx, List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons hb]
    have h2 : (a ++ e :: b).head ne = y := by
      cases a <;> simpa using hy
    rw [← h1, ← h2]
    exact closed
  refine ⟨p, walk, nd, fun e => ?_⟩
  have := conn (p.head ne) e
  induction this with
  | refl => exact List.head_mem ne
  | tail _ h ih => exact onward _ _ ih h

end Arrows

/-! ### The words as arrows -/

/-- The words of `n` signs `0` and `1`. -/
abbrev Word (n : ℕ) := {w : List (Fin 2) // w.length = n}

instance (n : ℕ) : Fintype (Word n) := inferInstanceAs (Fintype (List.Vector (Fin 2) n))

/-- The word `s₁ … sₙ` is an arrow that begins at `s₁ … sₙ₋₁`. -/
def src {n : ℕ} (w : Word n) : List (Fin 2) := w.1.dropLast

/-- The word `s₁ … sₙ` is an arrow that ends at `s₂ … sₙ`. -/
def tgt {n : ℕ} (w : Word n) : List (Fin 2) := w.1.tail

/-- At each point as many arrows begin as end: `s₂ … sₙ s₁` begins where `s₁ … sₙ` ends. -/
lemma balance {n : ℕ} (v : List (Fin 2)) :
    (Finset.univ.filter fun e : Word n => src e = v).card =
      (Finset.univ.filter fun e : Word n => tgt e = v).card := by
  let turn (w : Word n) : Word n := ⟨w.1.rotate 1, by rw [List.length_rotate, w.2]⟩
  have inj : Function.Injective turn := fun a b h =>
    Subtype.ext (List.rotate_injective 1 (congrArg Subtype.val h))
  have key (w : Word n) : src (turn w) = tgt w := by
    obtain ⟨w, h⟩ := w
    cases w <;> simp [src, tgt, turn]
  symm
  refine Finset.card_bij (fun w _ => turn w) ?_ (fun a _ b _ h => inj h) ?_
  · intro w hw
    simpa [key] using hw
  · intro w hw
    obtain ⟨u, rfl⟩ := Finite.injective_iff_surjective.mp inj w
    exact ⟨u, by simpa [key] using hw, rfl⟩

/-- From each word one comes to each other one, by pressing its signs. -/
lemma press {n : ℕ} (a b : Word n) :
    Relation.ReflTransGen (fun e f : Word n => tgt e = src f) a b := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have len (k : ℕ) (hk : k ≤ n) : (((a ++ b).drop k).take n).length = n := by
    simp [ha, hb]; omega
  have go : ∀ (k : ℕ) (hk : k ≤ n), Relation.ReflTransGen (fun e f : Word n => tgt e = src f)
      ⟨a, ha⟩ ⟨((a ++ b).drop k).take n, len k hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : (⟨((a ++ b).drop 0).take n, len 0 hk⟩ : Word n) = ⟨a, ha⟩ :=
        Subtype.ext (by simp [← ha])
      rw [this]
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail ?_
      change (((a ++ b).drop k).take n).tail = (((a ++ b).drop (k + 1)).take n).dropLast
      rw [List.dropLast_eq_take, len _ hk, List.take_take, ← List.drop_one, List.drop_take, List.drop_drop]
      congr 1
      omega
  have := go n le_rfl
  have e : (⟨((a ++ b).drop n).take n, len n le_rfl⟩ : Word n) = ⟨b, hb⟩ :=
    Subtype.ext (by simp [← ha, ha.trans hb.symm])
  rwa [e] at this

/-- Write down the first word, and then the last sign of each further one. Then all words of the walk
are blocks of the sequence. -/
lemma write {n : ℕ} : ∀ (w : Word (n + 1)) (p : List (Word (n + 1))), IsWalk src tgt (w :: p) →
    ∃ s : List (Fin 2), s.length = n + 1 + p.length ∧ w.1 <+: s ∧ ∀ u ∈ w :: p, u.1 <:+: s
  | w, [], _ => ⟨w.1, by simp [w.2], List.prefix_rfl, by simp⟩
  | w, u :: p, h => by
    unfold IsWalk at h
    rw [List.isChain_cons_cons] at h
    obtain ⟨s, len, ⟨t, rfl⟩, all⟩ := write u p h.2
    obtain ⟨w, hw⟩ := w
    cases w with
    | nil => simp at hw
    | cons x w =>
      have e : w = u.1.dropLast := h.1
      have pre : x :: w <+: x :: (u.1 ++ t) := List.cons_prefix_cons.mpr
        ⟨rfl, e ▸ (List.dropLast_prefix _).trans (List.prefix_append _ _)⟩
      refine ⟨x :: (u.1 ++ t), by simp only [List.length_cons] at len ⊢; omega, pre, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact pre.isInfix
      · exact (all v hv).trans (List.suffix_cons _ _).isInfix

/-- The claim `m2`. -/
theorem certificate :
    (∀ n : ℕ, 2 ≤ n →
      -- a sequence with all words of `n` signs has at least `2 ^ n + n - 1` signs
      (∀ s : List (Fin 2), (∀ w : List (Fin 2), w.length = n → w <:+: s) →
        2 ^ n + n - 1 ≤ s.length) ∧
      -- and some sequence with so many signs has them all
      ∃ s : List (Fin 2), (∀ w : List (Fin 2), w.length = n → w <:+: s) ∧
        s.length = 2 ^ n + n - 1) ∧
    -- for `n = 3` one of them is `0001011100`
    ((∀ w : List (Fin 2), w.length = 3 → w <:+: [0, 0, 0, 1, 0, 1, 1, 1, 0, 0]) ∧
      ([0, 0, 0, 1, 0, 1, 1, 1, 0, 0] : List (Fin 2)).length = 2 ^ 3 + 3 - 1) := by
  have number (n : ℕ) : Fintype.card (Word n) = 2 ^ n :=
    (card_vector n).trans (by rw [Fintype.card_fin])
  refine ⟨fun n hn => ⟨fun s all => ?_, ?_⟩, fun w hw => ?_, rfl⟩
  · -- each word begins at a place of its own
    have sub : (Finset.univ : Finset (Word n)).image Subtype.val ⊆
        (Finset.range (s.length + 1 - n)).image fun i => (s.drop i).take n := by
      intro w hw
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨a, b, h⟩ := all w.1 w.2
      refine Finset.mem_image.mpr ⟨a.length, ?_, ?_⟩
      · have := congrArg List.length h
        simp only [List.length_append, w.2] at this
        rw [Finset.mem_range]
        omega
      · rw [← h, List.append_assoc, List.drop_left, List.take_left' w.2]
    have := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, number,
      Finset.card_range] at this
    have := Nat.two_pow_pos n
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : Nonempty (Word (m + 1)) := ⟨⟨List.replicate _ 0, List.length_replicate⟩⟩
    obtain ⟨p, walk, nd, all⟩ := every_arrow_once (src := src (n := m + 1)) balance press
    have len : p.length = 2 ^ (m + 1) := by
      rw [← number, ← List.toFinset_card_of_nodup nd, ← Finset.card_univ]
      congr 1
      ext e
      simp [all e]
    cases p with
    | nil => exact absurd (all this.some) (by simp)
    | cons w p =>
      obtain ⟨s, hs, -, h⟩ := write w p walk
      refine ⟨s, fun u hu => h ⟨u, hu⟩ (all _), ?_⟩
      rw [List.length_cons] at len
      omega
  · have : ∀ w : Word 3, w.1 <:+: [0, 0, 0, 1, 0, 1, 1, 1, 0, 0] := by decide
    exact this ⟨w, hw⟩

end Arche.Developments.LineOnce.Claim2
