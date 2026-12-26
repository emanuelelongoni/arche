import Arche.Lessons.Diophantine.Markov
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card

namespace Arche.Lessons.Next.N5Equations.MarkovWords
open Diophantine.Markov Monoid

/-- The ordered triples of positive integers with `x² + y² + z² = 3xyz`. -/
abbrev M := {t : T // IsSol t}

def one : M := ⟨(1, 1, 1), by norm_num [IsSol, Sol]⟩

lemma nb_nb (i : Fin 3) (t : T) : nb i (nb i t) = t := by
  obtain ⟨x, y, z⟩ := t
  fin_cases i <;> simp [nb]

/-- The three exchanges `a = e 0`, `b = e 1`, `c = e 2`. Each is its own inverse. -/
def e (i : Fin 3) : Equiv.Perm M where
  toFun s := ⟨nb i s.1, nb_sol s.2 i⟩
  invFun s := ⟨nb i s.1, nb_sol s.2 i⟩
  left_inv s := Subtype.ext (nb_nb i s.1)
  right_inv s := Subtype.ext (nb_nb i s.1)

lemma e_e (i : Fin 3) (s : M) : e i (e i s) = s := (e i).left_inv s

/-- The largest number. -/
def top (s : M) : ℤ := mx s.1

/-- Apply the letters of a word one after the other, from left to right. -/
def run (w : List (Fin 3)) (s : M) : M := w.foldl (fun s i => e i s) s

/-- No two neighbours are equal. -/
abbrev Red (w : List (Fin 3)) : Prop := w.IsChain (· ≠ ·)

lemma run_concat (w : List (Fin 3)) (i : Fin 3) (s : M) : run (w ++ [i]) s = e i (run w s) := by
  simp [run]

/-! ### Step 1 -/

lemma up_one (i : Fin 3) : top one < top (e i one) := by
  fin_cases i <;> simp [top, one, e, nb, mx]

/-- A solution other than `(1,1,1)` and the orders of `(1,1,2)` has three different numbers. -/
lemma different {x y z : ℤ} (h : Sol x y z) (n : (x, y, z) ≠ (1, 1, 1)) :
    (x, y, z) = (2, 1, 1) ∨ (x, y, z) = (1, 2, 1) ∨ (x, y, z) = (1, 1, 2) ∨
      (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  simp only [ne_eq, Prod.mk.injEq] at n ⊢
  have key {x y z : ℤ} (h : Sol x y z) (xy : x ≤ y) (yz : y ≤ z) :
      (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 2) ∨ (x < y ∧ y < z) := by
    by_cases n1 : x = 1 ∧ y = 1 ∧ z = 1
    · exact .inl n1
    by_cases n2 : x = 1 ∧ y = 1 ∧ z = 2
    · exact .inr (.inl n2)
    obtain ⟨a, b, -⟩ := sorted h xy yz n1 n2
    exact .inr (.inr ⟨a, b⟩)
  rcases le_total x y with p | p <;> rcases le_total y z with q | q <;>
    rcases le_total x z with s | s
  · have := key h p q; omega
  · have := key h p q; omega
  · have := key h.swap.rot s q; omega
  · have := key h.rot.rot s p; omega
  · have := key h.swap p s; omega
  · have := key h.rot q s; omega
  · have := key h.rot.swap q p; omega
  · have := key h.rot.swap q p; omega

/-- Step 1: at `s ≠ (1,1,1)` exactly one exchange goes down, and the two others go up. -/
lemma step1 (s : M) (n : s ≠ one) :
    ∃ i, top (e i s) < top s ∧ ∀ j, j ≠ i → top s < top (e j s) := by
  obtain ⟨⟨x, y, z⟩, h⟩ := s
  rcases different h (fun k => n (Subtype.ext k)) with k | k | k | ⟨k1, k2, k3⟩
  · cases k
    refine ⟨0, by simp [top, e, nb, mx], fun j hj => ?_⟩
    fin_cases j <;> simp [top, e, nb, mx] at hj ⊢
  · cases k
    refine ⟨1, by simp [top, e, nb, mx], fun j hj => ?_⟩
    fin_cases j <;> simp [top, e, nb, mx] at hj ⊢
  · cases k
    refine ⟨2, by simp [top, e, nb, mx], fun j hj => ?_⟩
    fin_cases j <;> simp [top, e, nb, mx] at hj ⊢
  · exact oneWayDown _ h k1 k2 k3

/-- If `j` goes down at `s`, then every other letter goes up. -/
lemma up_of_down {s : M} {i j : Fin 3} (h : top (e j s) < top s) (ij : i ≠ j) :
    top s < top (e i s) := by
  have n : s ≠ one := by rintro rfl; exact (up_one j).not_gt h
  obtain ⟨k, -, hk⟩ := step1 s n
  obtain rfl : j = k := by_contra fun c => (hk j c).not_gt h
  exact hk i ij

/-! ### Step 2 -/

/-- Step 2: the last letter of a word without equal neighbours makes the largest number grow. -/
lemma climb (w : List (Fin 3)) : ∀ i, Red (w ++ [i]) →
    top (run w one) < top (run (w ++ [i]) one) := by
  induction w using List.reverseRecOn with
  | nil => exact fun i _ => up_one i
  | append_singleton w j ih =>
    intro i h
    have hw : Red (w ++ [j]) := h.left_of_append
    have ji : j ≠ i := by
      rw [List.append_assoc] at h
      simpa using h.right_of_append
    rw [run_concat _ i]
    refine up_of_down (j := j) ?_ ji.symm
    have := ih j hw
    rwa [run_concat, e_e, ← run_concat]

/-- The last letter of the word is the exchange that goes down at the end. -/
lemma last_down {w : List (Fin 3)} {i : Fin 3} (h : Red (w ++ [i])) :
    top (e i (run (w ++ [i]) one)) < top (run (w ++ [i]) one) := by
  have := climb w i h
  rwa [run_concat, e_e, ← run_concat]

/-- A word without equal neighbours that leads back to `(1,1,1)` is empty. -/
lemma moves {w : List (Fin 3)} (h : Red w) (k : run w one = one) : w = [] := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i _ =>
    have := last_down h
    rw [k] at this
    exact absurd this (up_one i).not_gt

/-! ### Steps 3 and 4 -/

/-- Step 3: different words lead to different triples. -/
lemma step3 (w : List (Fin 3)) : ∀ w', Red w → Red w' → run w one = run w' one → w = w' := by
  induction w using List.reverseRecOn with
  | nil => exact fun w' _ h' k => (moves h' k.symm).symm
  | append_singleton w i ih =>
    intro w' h h' k
    induction w' using List.reverseRecOn with
    | nil => exact moves h k
    | append_singleton w' j _ =>
      have d := last_down h
      have d' := last_down h'
      rw [← k] at d'
      obtain rfl : i = j := by_contra fun c => (up_of_down d' c).not_gt d
      rw [run_concat, run_concat] at k
      rw [ih w' h.left_of_append h'.left_of_append ((e i).injective k)]

/-- Step 4: read the way down backwards. -/
lemma step4 (s : M) : ∃ w, Red w ∧ run w one = s := by
  obtain ⟨t, ht⟩ := s
  induction descent t ht using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil, rfl⟩
  | @head t t' d _ ih =>
    obtain ⟨⟨i, rfl⟩, lt⟩ := d
    obtain ⟨w, hw, k⟩ := ih (nb_sol ht i)
    have back : e i (run w one) = ⟨t, ht⟩ := by rw [k]; exact Subtype.ext (nb_nb i t)
    refine ⟨w ++ [i], ?_, by rw [run_concat, back]⟩
    induction w using List.reverseRecOn with
    | nil => exact .singleton i
    | append_singleton w j _ =>
      have ji : j ≠ i := by
        rintro rfl
        have := last_down hw
        rw [back, k] at this
        exact this.not_gt lt
      rw [Red, List.append_assoc, List.isChain_append]
      rw [Red, List.isChain_append] at hw
      refine ⟨hw.1, by simpa using ji, by simpa using hw.2.2⟩

/-! ### Step 5 -/

lemma two_others (i : Fin 3) : ∃ j k, j ≠ k ∧ ∀ l, i ≠ l ↔ l = j ∨ l = k := by
  revert i; decide

lemma disjoint_cons {j k : Fin 3} (h : j ≠ k) (A B : Set (List (Fin 3))) :
    Disjoint (List.cons j '' A) (List.cons k '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, q⟩
  exact h (List.cons.inj q).1.symm

/-- After a letter there are two choices for each further one. -/
lemma after (n : ℕ) : ∀ i, {w | w.length = n ∧ Red (i :: w)}.encard = 2 ^ n := by
  induction n with
  | zero =>
    intro i
    have : {w | w.length = 0 ∧ Red (i :: w)} = {[]} := by
      ext w; simp only [Set.mem_ofPred_eq, List.length_eq_zero_iff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact .singleton i⟩⟩
    rw [this]; simp
  | succ n ih =>
    intro i
    obtain ⟨j, k, jk, h⟩ := two_others i
    have : {w | w.length = n + 1 ∧ Red (i :: w)} =
        List.cons j '' {w | w.length = n ∧ Red (j :: w)} ∪
        List.cons k '' {w | w.length = n ∧ Red (k :: w)} := by
      ext w
      cases w with
      | nil => simp
      | cons l w =>
        have := h l
        simp only [Set.mem_ofPred_eq, List.length_cons, Red, List.isChain_cons_cons, Set.mem_union,
          Set.mem_image, List.cons.injEq] at this ⊢
        constructor
        · rintro ⟨a, b, c⟩
          rcases this.mp b with rfl | rfl
          · exact .inl ⟨w, ⟨by omega, c⟩, rfl, rfl⟩
          · exact .inr ⟨w, ⟨by omega, c⟩, rfl, rfl⟩
        · rintro (⟨_, ⟨a, c⟩, rfl, rfl⟩ | ⟨_, ⟨a, c⟩, rfl, rfl⟩)
          · exact ⟨by omega, this.mpr (.inl rfl), c⟩
          · exact ⟨by omega, this.mpr (.inr rfl), c⟩
    rw [this, Set.encard_union_eq (disjoint_cons jk _ _),
      List.cons_injective.encard_image, List.cons_injective.encard_image, ih, ih, pow_succ, mul_two]

/-- Step 5: the number of words. -/
lemma words (n : ℕ) : {w | w.length = n + 1 ∧ Red w}.encard = 3 * 2 ^ n := by
  have : {w | w.length = n + 1 ∧ Red w} =
      (List.cons 0 '' {w | w.length = n ∧ Red (0 :: w)} ∪
        List.cons 1 '' {w | w.length = n ∧ Red (1 :: w)}) ∪
        List.cons 2 '' {w | w.length = n ∧ Red (2 :: w)} := by
    ext w
    cases w with
    | nil => simp
    | cons l w => fin_cases l <;> simp
  rw [this, Set.encard_union_eq, Set.encard_union_eq (disjoint_cons (by decide) _ _),
    List.cons_injective.encard_image, List.cons_injective.encard_image,
    List.cons_injective.encard_image, after, after, after]
  · ring
  · exact (disjoint_cons (by decide) _ _).union_left (disjoint_cons (by decide) _ _)

lemma step5 (n : ℕ) (hn : 1 ≤ n) :
    {s : M | ∃ w, w.length = n ∧ Red w ∧ run w one = s}.ncard = 3 * 2 ^ (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : {s : M | ∃ w, w.length = n + 1 ∧ Red w ∧ run w one = s} =
      (fun w => run w one) '' {w | w.length = n + 1 ∧ Red w} := by
    ext s; simp [and_assoc]
  have inj : Set.InjOn (fun w => run w one) {w | w.length = n + 1 ∧ Red w} :=
    fun w h w' h' k => step3 w w' h.2 h'.2 k
  rw [this, Set.ncard, inj.encard_image, words]
  norm_cast

/-! ### Step 6 -/

lemma e_sq (i : Fin 3) : e i ^ 2 = 1 := by
  ext1 s; rw [pow_two]; exact e_e i s

lemma e_ne (i : Fin 3) : e i ≠ 1 := fun h => (up_one i).ne' (by rw [h]; rfl)

/-- The group `{1, e i}`. -/
abbrev A (i : Fin 3) : Subgroup (Equiv.Perm M) := Subgroup.zpowers (e i)

lemma mem_A {i : Fin 3} {g : Equiv.Perm M} : g ∈ A i ↔ g = 1 ∨ g = e i := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : e i ^ (2 : ℤ) = 1 := by exact_mod_cast e_sq i
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · left; simp only [zpow_mul, h2, one_zpow]
    · right; simp only [zpow_add, zpow_mul, h2, one_zpow, zpow_one, one_mul]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-- The homomorphism from the free product to the permutations of `M`. -/
def φ : CoprodI (fun i => A i) →* Equiv.Perm M := CoprodI.lift fun i => (A i).subtype

/-- A product of letters as a permutation. The factor on the right acts first. -/
lemma prod_apply (l : List (Fin 3)) (s : M) : (l.map e).prod s = run l.reverse s := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, List.reverse_cons, run_concat]

/-- Every element of the free product is sent to a product of letters without equal neighbours,
and only the neutral element belongs to the empty product. -/
lemma normal_form (x : CoprodI (fun i => A i)) :
    ∃ l, Red l ∧ φ x = (l.map e).prod ∧ (l = [] → x = 1) := by
  classical
  obtain ⟨w, rfl⟩ := (CoprodI.Word.equiv (M := fun i => A i)).symm.surjective x
  change ∃ l, Red l ∧ φ w.prod = (l.map e).prod ∧ (l = [] → w.prod = 1)
  refine ⟨w.toList.map Sigma.fst, (List.isChain_map _).mpr w.chain_ne, ?_, fun h => ?_⟩
  · rw [CoprodI.Word.prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have : ((p.2 : A p.1) : Equiv.Perm M) = e p.1 :=
      (mem_A.mp p.2.2).resolve_left fun h => w.ne_one p hp (Subtype.ext h)
    simpa [φ] using this
  · rw [CoprodI.Word.prod, List.map_eq_nil_iff.mp h]; rfl

/-- A product of letters without equal neighbours that fixes `(1,1,1)` is empty. -/
lemma fixes {l : List (Fin 3)} (h : Red l) (k : (l.map e).prod one = one) : l = [] := by
  rw [prod_apply] at k
  have r : Red l.reverse := List.isChain_reverse.mpr (h.imp fun _ _ h => h.symm)
  simpa using moves r k

lemma φ_injective : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro x h
  obtain ⟨l, hl, p, q⟩ := normal_form x
  exact q (fixes hl (by rw [← p, h]; rfl))

/-- The group that `a`, `b`, `c` generate. -/
abbrev G : Subgroup (Equiv.Perm M) := Subgroup.closure (Set.range e)

lemma φ_range : φ.range = G := by
  rw [φ, CoprodI.range_eq_iSup]
  simp only [Subgroup.range_subtype, A, Subgroup.zpowers_eq_closure]
  rw [← Subgroup.closure_iUnion]
  congr 1; ext g; simp [eq_comm]

/-- Only the neutral element of `G` fixes `(1,1,1)`. -/
lemma fix_one {g : Equiv.Perm M} (hg : g ∈ G) (h : g one = one) : g = 1 := by
  rw [← φ_range] at hg
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨l, hl, p, -⟩ := normal_form x
  rw [p] at h ⊢
  rw [fixes hl h]; rfl

lemma prod_mem (l : List (Fin 3)) : (l.map e).prod ∈ G :=
  Subgroup.list_prod_mem _ fun g hg => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact Subgroup.subset_closure ⟨i, rfl⟩

/-- An element `g_s` takes `(1,1,1)` to `s`. -/
lemma exists_g (s : M) : ∃ g ∈ G, g one = s := by
  obtain ⟨w, -, h⟩ := step4 s
  exact ⟨_, prod_mem w.reverse, by rw [prod_apply, List.reverse_reverse, h]⟩

/-- Step 6: exactly one element of the group takes `s` to `t`. -/
lemma regular (s t : M) : ∃! g : Equiv.Perm M, g ∈ G ∧ g s = t := by
  obtain ⟨p, hp, ps⟩ := exists_g s
  obtain ⟨q, hq, qt⟩ := exists_g t
  refine ⟨q * p⁻¹, ⟨mul_mem hq (inv_mem hp), ?_⟩, ?_⟩
  · rw [← ps, ← qt]; simp
  · rintro g ⟨hg, gs⟩
    have : q⁻¹ * g * p = 1 := fix_one (mul_mem (mul_mem (inv_mem hq) hg) hp) (by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ps, gs, ← qt]; simp)
    rw [mul_assoc, inv_mul_eq_one] at this
    rw [this]; group

/-- nt.equations.markov-words.proof. The letters `a`, `b`, `c` are `0`, `1`, `2`. The first part
spells out the three maps, the last one is the example. -/
theorem markovWords :
    (∀ (x y z : ℤ) (h : IsSol (x, y, z)), (e 0 ⟨_, h⟩).1 = (3 * y * z - x, y, z) ∧
      (e 1 ⟨_, h⟩).1 = (x, 3 * x * z - y, z) ∧ (e 2 ⟨_, h⟩).1 = (x, y, 3 * x * y - z)) ∧
    (∀ s : M, ∃! w : List (Fin 3), w.IsChain (· ≠ ·) ∧ run w one = s) ∧
    (∀ n, 1 ≤ n → {s : M | ∃ w : List (Fin 3), w.length = n ∧ w.IsChain (· ≠ ·) ∧
      run w one = s}.ncard = 3 * 2 ^ (n - 1)) ∧
    ((∀ i, (A i : Set (Equiv.Perm M)) = {1, e i} ∧ Nat.card (A i) = 2) ∧
      Function.Injective (CoprodI.lift fun i => (A i).subtype) ∧
      (CoprodI.lift fun i => (A i).subtype).range = Subgroup.closure (Set.range e)) ∧
    (∀ s t : M, ∃! g : Equiv.Perm M, g ∈ Subgroup.closure (Set.range e) ∧ g s = t) ∧
    (run [0] one).1 = (2, 1, 1) ∧ (run [0, 1] one).1 = (2, 5, 1) ∧
      (run [0, 1, 2] one).1 = (2, 5, 29) := by
  refine ⟨fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun s => ?_, step5, ⟨fun i => ⟨?_, ?_⟩, φ_injective,
    φ_range⟩, regular, by decide, by decide, by decide⟩
  · obtain ⟨w, hw, h⟩ := step4 s
    exact ⟨w, ⟨hw, h⟩, fun w' h' => step3 w' w h'.1 hw (h'.2.trans h.symm)⟩
  · ext g; exact mem_A
  · rw [Nat.card_zpowers]; exact orderOf_eq_prime (e_sq i) (e_ne i)

end Arche.Lessons.Next.N5Equations.MarkovWords
