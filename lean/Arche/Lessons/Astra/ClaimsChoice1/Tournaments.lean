import Mathlib

namespace Arche.Lessons.Astra.ClaimsChoice1.Tournaments

open Multiset

universe u
variable {A : Type u}

/-- One decision for each unordered subset of the indicated size, represented
by a multiset with no repetitions. -/
abbrev Picks (A : Type u) (n : ℕ) :=
  ∀ s : Multiset A, s.Nodup → s.card = n → {x // x ∈ s}

structure Tour (A : Type u) where
  v : A → A → ℕ
  diag : ∀ x, v x x = 0
  pair : ∀ x y, x ≠ y → v x y + v y x = 1

def score (T : Tour A) (s : Multiset A) (x : A) := (s.map (T.v x)).sum

private lemma outside (T : Tour A) (x : A) (s : Multiset A) (hx : x ∉ s) :
    score T s x + (s.map (fun y => T.v y x)).sum = s.card := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons y s ih =>
    rw [mem_cons, not_or] at hx
    specialize ih hx.2
    unfold score at *
    rw [map_cons, map_cons, sum_cons, sum_cons, add_add_add_comm, T.pair x y hx.1, ih,
      card_cons, Nat.add_comm]

private lemma total (T : Tour A) (s : Multiset A) (hs : s.Nodup) :
    2*(s.map (score T s)).sum + s.card = s.card^2 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih =>
    rw [nodup_cons] at hs
    specialize ih hs.2
    have eq : score T (x ::ₘ s) = fun y => T.v y x + score T s y := by
      funext y
      rw [score, map_cons, sum_cons]; rfl
    rw [eq, map_cons, sum_cons, T.diag, zero_add, sum_map_add,
      ← add_assoc (score T s x), outside T x s hs.1, card_cons]
    calc
      _ = 2*(s.map (score T s)).sum + s.card + 2*s.card + 1 := by ring
      _ = _ := by rw [ih]; ring

private lemma lower (f : A → ℕ) (m : ℕ) (s : Multiset A) (hs : ∀ x ∈ s, m ≤ f x) :
    m * s.card ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => rw [card_zero, Nat.mul_zero]; exact Nat.zero_le _
  | cons x s ih =>
    rw [card_cons, Nat.mul_succ, Nat.add_comm, map_cons, sum_cons]
    exact Nat.add_le_add (hs x (mem_cons_self ..)) (ih fun y hy => hs y (mem_cons_of_mem hy))

private lemma upper (f : A → ℕ) (m : ℕ) (s : Multiset A) (hs : ∀ x ∈ s, f x ≤ m) :
    (s.map f).sum ≤ m * s.card := by
  induction s using Multiset.induction_on with
  | empty => rw [card_zero, Nat.mul_zero, map_zero, sum_zero]
  | cons x s ih =>
    rw [card_cons, Nat.mul_succ, Nat.add_comm, map_cons, sum_cons]
    exact Nat.add_le_add (hs x (mem_cons_self ..)) (ih fun y hy => hs y (mem_cons_of_mem hy))

private lemma splitCard (f : A → ℕ) (m : ℕ) (s : Multiset A) :
    (s.filter fun x => m ≤ f x).card + (s.filter fun x => ¬ m ≤ f x).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih =>
    rcases (Decidable.em (m ≤ f x)).symm with h|h
    · rw [filter_cons_of_neg (p := fun a => m ≤ f a) s h, filter_cons_of_pos (p := fun a => ¬ m ≤ f a) s h,
        card_cons, card_cons, ← Nat.add_assoc, ih]
    · rw [filter_cons_of_pos (p := fun a => m ≤ f a) s h, filter_cons_of_neg (p := fun a => ¬ m ≤ f a) s (fun ne => ne h),
        card_cons, card_cons, Nat.add_right_comm, ih]

private lemma singleton (s : Multiset A) (hs : s.card = 1) : ∃! x, x ∈ s ∧ True := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp hs
  exact ⟨a, ⟨mem_singleton.mpr rfl, trivial⟩, fun x h => mem_singleton.mp h.1⟩

private def sole (s : Multiset A) (hs : s.card = 1) : {x // x ∈ s} :=
  ⟨s.choose (fun _ => True) (singleton s hs), s.choose_mem _ (singleton s hs)⟩

private def half (T : Tour A) (s : Multiset A) (m : ℕ) :=
  s.filter fun x => m ≤ score T s x

private def rest (T : Tour A) (s : Multiset A) (m : ℕ) :=
  s.filter fun x => ¬m ≤ score T s x

private lemma proper (T : Tour A) {s : Multiset A} (hs : s.Nodup) (hc : s.card = 4) :
    (half T s 2).card = 1 ∨ (half T s 2).card = 2 ∨ (rest T s 2).card = 1 := by
  have h := total T s hs
  rw [hc] at h
  have l : (half T s 2).card ≠ 4 := by
    intro e
    have he : half T s 2 = s := eq_of_le_of_card_le (filter_le ..) (le_of_eq (hc.trans e.symm))
    have hu := lower _ _ _ (filter_eq_self.mp he)
    rw [hc] at hu
    exact (by decide : ¬ 2*(2*4)+4 ≤ (4:ℕ)^2)
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hu) 4).trans_eq h)
  have r : (rest T s 2).card ≠ 4 := by
    intro e
    have he : rest T s 2 = s := eq_of_le_of_card_le (filter_le ..) (le_of_eq (hc.trans e.symm))
    have hu := upper (score T s) 1 s fun x hx => Nat.le_of_lt_succ
      (Nat.lt_of_not_ge (filter_eq_self.mp he x hx))
    rw [hc] at hu
    exact (by decide : ¬ (4:ℕ)^2 ≤ 2*(1*4)+4)
      (h.symm.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hu) 4))
  have c : (half T s 2).card + (rest T s 2).card = 4 := (splitCard _ _ _).trans hc
  have cases : ∀ i j : Fin 5, i.val + j.val = 4 → i.val ≠ 4 → j.val ≠ 4 →
      i.val = 1 ∨ i.val = 2 ∨ j.val = 1 := by decide
  exact cases ⟨_, Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans_eq c)⟩
    ⟨_, Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans_eq c)⟩ c l r


def promote (T : Tour A) (c : Picks A 2) : Picks A 4 := by
  intro s hs hc
  let h := half T s 2
  let r := rest T s 2
  have hl : h ≤ s := filter_le ..
  have hr : r ≤ s := filter_le ..
  if e : h.card = 1 then
    exact ⟨(sole h e).1, mem_of_le hl (sole h e).2⟩
  else if d : h.card = 2 then
    let w := c h (nodup_of_le hl hs) d
    exact ⟨w.1, mem_of_le hl w.2⟩
  else
    have g := ((proper T hs hc).resolve_left e).resolve_left d
    exact ⟨(sole r g).1, mem_of_le hr (sole r g).2⟩

private lemma two {x y : A} (h : x ≠ y) : (x ::ₘ ({y} : Multiset A)).Nodup :=
  nodup_cons.mpr ⟨fun ne => h (mem_singleton.mp ne), nodup_singleton _⟩

private def point [DecidableEq A] (c : Picks A 2) (x y : A) : ℕ :=
  if h : x = y then 0 else if (c (x ::ₘ {y}) (two h) rfl).1 = x then 1 else 0

def tournament [DecidableEq A] (c : Picks A 2) : Tour A where
  v := point c
  diag x := dite_eq_left rfl
  pair x y h := by
    rw [point, point, dite_eq_right h, dite_eq_right h.symm]
    have swap : x ::ₘ ({y} : Multiset A) = y ::ₘ {x} := cons_swap x y 0
    have e : (c (x ::ₘ {y}) (two h) rfl).1 = (c (y ::ₘ {x}) (two h.symm) rfl).1 := by
      have aux (s t : Multiset A) (eq : s = t) (hs : s.Nodup) (ht : t.Nodup)
          (ms : s.card = 2) (mt : t.card = 2) : (c s hs ms).1 = (c t ht mt).1 := by
        cases eq; rfl
      exact aux _ _ swap _ _ _ _
    rw [← e]
    rcases mem_cons.mp (c (x ::ₘ {y}) (two h) rfl).2 with h₁|h₂
    · rw [h₁, ite_eq_left rfl, ite_eq_right h]
    · rw [mem_singleton.mp h₂, ite_eq_right h.symm, ite_eq_left rfl]

/-- Decidable excluded middle supplies equality tests only. -/
theorem four_from_two (em : ∀ p : Prop, Decidable p) (c : Picks A 2) : Nonempty (Picks A 4) := by
  let : DecidableEq A := fun x y => em (x = y)
  exact ⟨promote (tournament c) c⟩


/-- A renaming must transport every match result. -/
def Renames (e : Equiv.Perm A) (T U : Tour A) : Prop :=
  ∀ x y, U.v (e x) (e y) = T.v x y

def Fair (A : Type u) : Prop :=
  ∃ f : Tour A → A, ∀ T U e, Renames e T U → e (f T) = f U

abbrev Triples (A : Type u) := ∀ s : Finset A, s.card = 3 → {x // x ∈ s}

def FairBoth (A : Type u) : Prop :=
  ∃ f : Tour A → Triples A → A, ∀ T U c d e, Renames e T U →
    (∀ s h, e (c s h).1 = (d (s.map e.toEmbedding) (by simpa using h)).1) →
    e (f T c) = f U d

private def group (T : Tour A) (s : Finset A) :=
  s.filter fun x => s.card/2 ≤ score T s.val x

private def other (T : Tour A) (s : Finset A) :=
  s.filter fun x => ¬s.card/2 ≤ score T s.val x

private def cut (T : Tour A) (s : Finset A) :=
  if (group T s).card ≤ (other T s).card then group T s else other T s

private lemma cut_size (T : Tour A) (s : Finset A)
    (hs : s.card = 2 ∨ s.card = 4 ∨ s.card = 6 ∨ s.card = 8) :
    1 ≤ (cut T s).card ∧ 2 * (cut T s).card ≤ s.card := by
  have eq : (group T s).card + (other T s).card = s.card := splitCard _ _ _
  have t := total T s.val s.nodup
  change 2 * (s.val.map (score T s.val)).sum + s.card = s.card ^ 2 at t
  have hg : (group T s).card ≠ s.card := by
    intro e
    have he := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ s) e.ge
    have h := lower (score T s.val) (s.card/2) s.val (Finset.filter_eq_self.mp he)
    change s.card / 2 * s.card ≤ _ at h
    rcases hs with h'|h'|h'|h' <;> rw [h'] at h t <;> omega
  have ho : (other T s).card ≠ s.card := by
    intro e
    have he := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ s) e.ge
    have h := upper (score T s.val) (s.card/2-1) s.val fun x hx => by
      have g := Finset.filter_eq_self.mp he x hx
      omega
    change (s.card / 2 - 1) * s.card ≥ _ at h
    rcases hs with h'|h'|h'|h' <;> rw [h'] at h t <;> omega
  unfold cut
  split <;> omega

private lemma cut_map {T U : Tour A} {e : Equiv.Perm A} (he : Renames e T U) (s : Finset A) :
    cut U (s.map e.toEmbedding) = (cut T s).map e.toEmbedding := by
  have eq (x : A) : score U (s.map e.toEmbedding).val (e x) = score T s.val x := by
    change (Multiset.map (U.v (e x)) (s.val.map e)).sum = _
    rw [Multiset.map_map, show U.v (e x) ∘ e = T.v x from funext (he x)]
    rfl
  have g : group U (s.map e.toEmbedding) = (group T s).map e.toEmbedding := by
    unfold group
    rw [Finset.filter_map]
    simp only [Finset.card_map, Function.comp_apply, Equiv.toEmbedding_apply, eq]
  have o : other U (s.map e.toEmbedding) = (other T s).map e.toEmbedding := by
    unfold other
    rw [Finset.filter_map]
    simp only [Finset.card_map, Function.comp_apply, Equiv.toEmbedding_apply, eq]
  unfold cut
  rw [g, o, Finset.card_map, Finset.card_map]
  split <;> rfl

private def stage (T : Tour A) (s : Finset A) :=
  if s.card = 2 ∨ s.card = 4 then cut T s else s

variable [Fintype A]

private def pool (T : Tour A) := stage T (cut T Finset.univ)

private lemma pool_map {T U : Tour A} {e : Equiv.Perm A} (he : Renames e T U) :
    pool U = (pool T).map e.toEmbedding := by
  have h := cut_map he Finset.univ
  rw [show Finset.univ.map e.toEmbedding = Finset.univ from Finset.eq_univ_of_card _ (by simp)] at h
  unfold pool stage
  rw [h, Finset.card_map, cut_map he]
  split <;> rfl

private lemma fair_pos (hn : Fintype.card A = 1 ∨ Fintype.card A = 2 ∨ Fintype.card A = 4) :
    Fair A := by
  classical
  rcases hn with h|h
  · obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
    exact ⟨fun _ => x, fun _ _ e _ => hx (e x)⟩
  have size (T : Tour A) : (pool T).card = 1 := by
    have h₁ := cut_size T Finset.univ (by rw [Finset.card_univ]; omega)
    rw [Finset.card_univ] at h₁
    unfold pool stage
    split
    · have := cut_size T (cut T Finset.univ) (by omega)
      omega
    · omega
  choose f hf using fun T => Finset.card_eq_one.mp (size T)
  refine ⟨f, fun T U e he => ?_⟩
  have := pool_map he
  rw [hf, hf, Finset.map_singleton, Finset.singleton_inj] at this
  exact this.symm

omit [Fintype A] in
private lemma obstruct {B : Type*} (a : A ≃ B) (T : Tour B) (e : Equiv.Perm B)
    (he : Renames e T T) (hne : ∀ x, e x ≠ x) : ¬ Fair A := by
  rintro ⟨f,h⟩
  let U : Tour A := ⟨fun x y => T.v (a x) (a y), fun x => T.diag _,
    fun x y hx => T.pair _ _ (a.injective.ne hx)⟩
  let d := (a.trans e).trans a.symm
  have hd : Renames d U U := by
    intro x y
    change T.v (a (a.symm _)) (a (a.symm _)) = T.v (a x) (a y)
    rw [a.apply_symm_apply, a.apply_symm_apply]
    exact he _ _
  exact hne _ (by simpa [d] using congrArg a (h U U d hd))

private def circle (n : ℕ) [NeZero n] (ho : n%2 = 1) : Tour (ZMod n) where
  v x y := if x = y then 0 else if (y-x).val ≤ n/2 then 1 else 0
  diag x := ite_eq_left rfl
  pair x y h := by
    have : NeZero (y-x) := ⟨sub_ne_zero.mpr h.symm⟩
    have hp := (ZMod.val_eq_zero (y-x)).not.mpr (sub_ne_zero.mpr h.symm)
    have hu := ZMod.val_lt (y-x)
    rw [ite_eq_right h, ite_eq_right h.symm, ← neg_sub y x, ZMod.val_neg_of_ne_zero]
    split <;> split <;> omega

private lemma shift (n : ℕ) [NeZero n] (ho : n%2 = 1) :
    Renames (Equiv.addRight 1) (circle n ho) (circle n ho) := by
  intro x y
  simp [circle]

private lemma moved (n : ℕ) [NeZero n] (hn : 1 < n) (x : ZMod n) : x + 1 ≠ x := by
  have : Fact (1 < n) := ⟨hn⟩
  exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero x).symm))

private def tables {B C : Type*} (T : Tour B) (U : Tour C) : Tour (B ⊕ C) where
  v
    | .inl x, .inl y => T.v x y
    | .inl _, .inr _ => 1
    | .inr _, .inl _ => 0
    | .inr x, .inr y => U.v x y
  diag x := by cases x with | inl x => exact T.diag x | inr y => exact U.diag y
  pair x y h := by
    cases x <;> cases y
    · exact T.pair _ _ (fun e => h (congrArg _ e))
    · rfl
    · rfl
    · exact U.pair _ _ (fun e => h (congrArg _ e))

theorem fair_rule (hn : 1 ≤ Fintype.card A) :
    Fair A ↔ Fintype.card A = 1 ∨ Fintype.card A = 2 ∨ Fintype.card A = 4 := by
  refine ⟨fun h => ?_, fair_pos⟩
  by_contra contra
  let n := Fintype.card A
  have : NeZero n := ⟨by unfold n; omega⟩
  by_cases ho : n%2 = 1
  · let a : A ≃ ZMod n := Fintype.equivOfCardEq (by rw [ZMod.card])
    exact obstruct a _ _ (shift n ho) (moved n (by unfold n; omega)) h
  · let m := n - 3
    have hm : 1 < m := by unfold m n; unfold n at ho; omega
    have : NeZero m := ⟨by omega⟩
    have odd : m%2 = 1 := by unfold m n; unfold n at ho; omega
    let a : A ≃ ZMod 3 ⊕ ZMod m := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, ZMod.card, ZMod.card]; unfold m n; unfold n at ho; omega)
    let T := tables (circle 3 (by decide)) (circle m odd)
    let e : Equiv.Perm (ZMod 3 ⊕ ZMod m) := Equiv.sumCongr (Equiv.addRight 1) (Equiv.addRight 1)
    refine obstruct a T e ?_ ?_ h
    · intro x y
      cases x <;> cases y
      · exact shift 3 (by decide) _ _
      · rfl
      · rfl
      · exact shift m odd _ _
    · rintro (x|x)
      · exact fun h => moved 3 (by decide) x (Sum.inl.inj h)
      · exact fun h => moved m hm x (Sum.inr.inj h)


private lemma smaller (hn : Fintype.card A = 6 ∨ Fintype.card A = 8)
    (T : Tour A) : (pool T).card = 1 ∨ (pool T).card = 2 ∨ (pool T).card = 3 := by
  have h := cut_size T Finset.univ (by rw [Finset.card_univ]; omega)
  rw [Finset.card_univ] at h
  unfold pool stage
  split
  · have := cut_size T (cut T Finset.univ) (by omega)
    -- A four-element group can leave two finalists.
    omega
  · omega

private def finalPool (T : Tour A) := stage T (pool T)

private lemma final_size (hn : Fintype.card A = 6 ∨ Fintype.card A = 8)
    (T : Tour A) : (finalPool T).card = 1 ∨ (finalPool T).card = 3 := by
  have h := smaller hn T
  unfold finalPool stage
  split
  · have := cut_size T (pool T) (by omega)
    omega
  · omega

private lemma both_pos (hn : Fintype.card A = 6 ∨ Fintype.card A = 8) : FairBoth A := by
  classical
  have aux (T : Tour A) (c : Triples A) : ∃ x ∈ finalPool T,
      ∀ h, x = (c (finalPool T) h).1 := by
    rcases final_size hn T with h|h
    · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
      exact ⟨x, by simp [hx], fun e => by omega⟩
    · exact ⟨_, (c _ h).2, fun _ => rfl⟩
  choose f hf hg using aux
  refine ⟨f, fun T U c d e he hcd => ?_⟩
  have hmap : finalPool U = (finalPool T).map e.toEmbedding := by
    unfold finalPool stage
    rw [pool_map he, Finset.card_map, cut_map he]
    split <;> rfl
  rcases final_size hn T with h|h
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    have h₁ := hf T c
    have h₂ := hf U d
    rw [hx, Finset.mem_singleton] at h₁
    rw [hmap, hx, Finset.map_singleton, Finset.mem_singleton] at h₂
    rw [h₁,h₂]; rfl
  · have hu : (finalPool U).card = 3 := by rw [hmap, Finset.card_map, h]
    rw [hg T c h, hg U d hu, hcd _ h]
    have congrD (s t : Finset A) (eq : s = t) (h₁ : s.card = 3) (h₂ : t.card = 3) :
        (d s h₁).1 = (d t h₂).1 := by cases eq; rfl
    exact congrD _ _ hmap.symm _ _

/-- On five seats the average of three distinct labels modulo five is
one of them. This provides a rotation-equivariant triple decision. -/
private lemma center (x y z : ZMod 5) (h : x ≠ y) (g : x ≠ z) (l : y ≠ z) :
    2 * (x + (y + z)) = x ∨ 2 * (x + (y + z)) = y ∨ 2 * (x + (y + z)) = z := by
  revert x y z
  decide +kernel

private lemma five (hn : Fintype.card A = 5) : ¬FairBoth A := by
  classical
  let a : A ≃ ZMod 5 := Fintype.equivOfCardEq (by rw [hn, ZMod.card])
  let e := (a.trans (Equiv.addRight 1)).trans a.symm
  have ea (x : A) : a (e x) = a x + 1 := a.apply_symm_apply _
  let T := circle 5 (by decide)
  let U : Tour A := ⟨fun x y => T.v (a x) (a y), fun x => T.diag _,
    fun x y hx => T.pair _ _ (a.injective.ne hx)⟩
  have he : Renames e U U := by
    intro x y
    change T.v (a (e x)) (a (e y)) = T.v (a x) (a y)
    rw [ea,ea]
    exact shift 5 (by decide) _ _
  let c : Triples A := fun s hs => ⟨a.symm (2 * ∑ x ∈ s, a x), by
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hs
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, hxy, hxz, hyz, or_self, not_false_eq_true, Equiv.symm_apply_eq]
    exact center _ _ _ (a.injective.ne hxy) (a.injective.ne hxz) (a.injective.ne hyz)⟩
  have hc (s : Finset A) (hs : s.card = 3) :
      e (c s hs).1 = (c (s.map e.toEmbedding) (by simpa using hs)).1 := by
    apply a.injective
    rw [ea]
    simp only [c, Equiv.apply_symm_apply, Finset.sum_map, Equiv.toEmbedding_apply, ea,
      Finset.sum_add_distrib, Finset.sum_const, hs, nsmul_eq_mul, mul_one]
    rw [mul_add]
    congr 1
  rintro ⟨f,h⟩
  have h₀ := congrArg a (h U U c c e he hc)
  rw [ea] at h₀
  exact moved 5 (by decide) _ h₀

theorem six_eight_five :
    FairBoth (Fin 6) ∧ FairBoth (Fin 8) ∧ ¬ FairBoth (Fin 5) :=
  ⟨both_pos (by simp), both_pos (by simp), five (by simp)⟩

/-- info: 'Arche.Lessons.Astra.ClaimsChoice1.Tournaments.four_from_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_from_two

end Arche.Lessons.Astra.ClaimsChoice1.Tournaments
