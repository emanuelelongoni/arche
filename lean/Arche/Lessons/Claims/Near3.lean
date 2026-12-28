import Mathlib

/-!
Certificates for claims of the inquiry on nearness (batch Near3).
-/

namespace Arche.Lessons.Claims.Near3

open Filter Topology

/-! ### one-and-two -/

/-- The distance of the house with the two distances 1 and 2. -/
def twoDist (m n : ℕ) : ℕ :=
  if m < n then (if n.testBit m then 1 else 2)
  else if n < m then (if m.testBit n then 1 else 2)
  else 0

theorem twoDist_self (n : ℕ) : twoDist n n = 0 := by
  simp [twoDist]

theorem twoDist_comm (m n : ℕ) : twoDist m n = twoDist n m := by
  unfold twoDist
  rcases lt_trichotomy m n with h | h | h
  · simp [h, h.asymm]
  · simp [h]
  · simp [h, h.asymm]

theorem twoDist_range (m n : ℕ) (h : m ≠ n) : twoDist m n = 1 ∨ twoDist m n = 2 := by
  unfold twoDist
  rcases lt_or_gt_of_ne h with h | h
  · simp only [ite_eq_left h]
    split_ifs <;> simp
  · simp only [ite_eq_right h.asymm, ite_eq_left h]
    split_ifs <;> simp

/-- `one-and-two`. -/
theorem one_and_two :
    (∀ m n, m < n → twoDist m n = if n.testBit m then 1 else 2) ∧
    (∀ m n, twoDist m n = twoDist n m) ∧ (∀ n, twoDist n n = 0) ∧
    (∀ m n, twoDist m n = 0 ↔ m = n) ∧
    (∀ x y z, twoDist x z ≤ twoDist x y + twoDist y z) ∧
    (∀ A : Finset ℕ, ∀ f : ℕ → ℕ, (∀ m ∈ A, f m = 1 ∨ f m = 2) →
      ∃ n, n ∉ A ∧ ∀ m ∈ A, twoDist m n = f m) := by
  have hzero : ∀ m n, twoDist m n = 0 ↔ m = n := by
    intro m n
    constructor
    · intro h
      by_contra hne
      rcases twoDist_range m n hne with h' | h' <;> omega
    · rintro rfl
      exact twoDist_self m
  refine ⟨fun m n h => by simp [twoDist, h], twoDist_comm, twoDist_self, hzero, ?_, ?_⟩
  · intro x y z
    by_cases hxy : x = y
    · subst hxy; simp [twoDist_self]
    by_cases hyz : y = z
    · subst hyz; simp [twoDist_self]
    by_cases hxz : x = z
    · subst hxz; simp [twoDist_self]
    have h1 := twoDist_range x y hxy
    have h2 := twoDist_range y z hyz
    have h3 := twoDist_range x z hxz
    omega
  · intro A f hf
    obtain ⟨M, hM⟩ : ∃ M, ∀ m ∈ A, m < M :=
      ⟨A.sup id + 1, fun m hm => Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩
    set n := 2 ^ M + Nat.ofBits (fun i : Fin M => decide (f i = 1)) with hn
    have hge : 2 ^ M ≤ n := Nat.le_add_right _ _
    have hlt : ∀ m ∈ A, m < n := fun m hm =>
      lt_of_lt_of_le ((hM m hm).trans M.lt_two_pow_self) hge
    refine ⟨n, fun hmem => lt_irrefl _ (hlt n hmem), fun m hm => ?_⟩
    have hbit : n.testBit m = decide (f m = 1) := by
      rw [hn, Nat.testBit_two_pow_add_gt (hM m hm), Nat.testBit_ofBits]
      simp [hM m hm]
    simp only [twoDist, ite_eq_left (hlt m hm), hbit]
    rcases hf m hm with h | h <;> simp [h]

/-! ### house -/

/-- Values on the points of a space satisfy the two inequalities of a newcomer on `A`. -/
def Newcomer {X : Type*} [Dist X] (A : Finset X) (f : X → ℚ) : Prop :=
  (∀ a ∈ A, 0 ≤ f a) ∧
    ∀ a ∈ A, ∀ b ∈ A, (f a : ℝ) - f b ≤ dist a b ∧ dist a b ≤ (f a : ℝ) + f b

/-- All distances are rational. -/
def RatDist (X : Type*) [Dist X] : Prop := ∀ x y : X, ∃ q : ℚ, dist x y = q

/-- Each newcomer with rational distances to a finite non-empty set is there. -/
def HouseProp (U : Type*) [Dist U] : Prop :=
  ∀ A : Finset U, A.Nonempty → ∀ f : U → ℚ, Newcomer A f → ∃ u, ∀ a ∈ A, dist u a = f a

/-- A wish: a finite list of (point, wanted distance). -/
abbrev Wish := List (ℕ × ℚ)

def Valid (E : ℕ → ℕ → ℚ) (n : ℕ) (l : Wish) : Prop :=
  l ≠ [] ∧ (∀ p ∈ l, p.1 ≤ n ∧ 0 ≤ p.2) ∧
    ∀ p ∈ l, ∀ q ∈ l, p.2 - q.2 ≤ E p.1 q.1 ∧ E p.1 q.1 ≤ p.2 + q.2

instance (E : ℕ → ℕ → ℚ) (n : ℕ) (l : Wish) : Decidable (Valid E n l) := by
  unfold Valid; infer_instance

def wishAt (n : ℕ) : Wish := (Encodable.decode (α := Wish) n.unpair.1).getD []

/-- Distances of the point added at step `n` to the earlier points. -/
def newDist (E : ℕ → ℕ → ℚ) (n y : ℕ) : ℚ :=
  if h : Valid E n (wishAt n) then
    ((wishAt n).toFinset.image fun p => p.2 + E p.1 y).min'
      (Finset.Nonempty.image (List.toFinset_nonempty_iff _ |>.2 h.1) _)
  else E 0 y

def stage : ℕ → ℕ → ℕ → ℚ
  | 0 => fun _ _ => 0
  | n + 1 => fun i j =>
      if i ≤ n ∧ j ≤ n then stage n i j
      else if i = n + 1 ∧ j ≤ n then newDist (stage n) n j
      else if j = n + 1 ∧ i ≤ n then newDist (stage n) n i
      else 0

structure PM (E : ℕ → ℕ → ℚ) (n : ℕ) : Prop where
  nonneg : ∀ i ≤ n, ∀ j ≤ n, 0 ≤ E i j
  self : ∀ i ≤ n, E i i = 0
  comm : ∀ i ≤ n, ∀ j ≤ n, E i j = E j i
  tri : ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, E i k ≤ E i j + E j k

lemma newDist_spec (E : ℕ → ℕ → ℚ) (n : ℕ) (h : PM E n) :
    (∀ y ≤ n, 0 ≤ newDist E n y) ∧
    (∀ x ≤ n, ∀ y ≤ n, newDist E n x - newDist E n y ≤ E x y ∧
      E x y ≤ newDist E n x + newDist E n y) := by
  by_cases hv : Valid E n (wishAt n)
  · have hmem : ∀ y, ∃ p ∈ wishAt n, newDist E n y = p.2 + E p.1 y := by
      intro y
      have := Finset.min'_mem ((wishAt n).toFinset.image fun p => p.2 + E p.1 y)
        (Finset.Nonempty.image (List.toFinset_nonempty_iff _ |>.2 hv.1) _)
      obtain ⟨p, hp, he⟩ := Finset.mem_image.1 this
      exact ⟨p, List.mem_toFinset.1 hp, by rw [newDist, dite_eq_left hv]; exact he.symm⟩
    have hle : ∀ y, ∀ p ∈ wishAt n, newDist E n y ≤ p.2 + E p.1 y := by
      intro y p hp
      rw [newDist, dite_eq_left hv]
      exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp, rfl⟩)
    refine ⟨fun y hy => ?_, fun x hx y hy => ⟨?_, ?_⟩⟩
    · obtain ⟨p, hp, he⟩ := hmem y
      have := (hv.2.1 p hp)
      rw [he]
      exact add_nonneg this.2 (h.nonneg _ this.1 _ hy)
    · obtain ⟨p, hp, he⟩ := hmem y
      have hpn := (hv.2.1 p hp).1
      have h1 := hle x p hp
      have h2 := h.tri p.1 hpn y hy x hx
      rw [h.comm y hy x hx] at h2
      rw [he]; linarith
    · obtain ⟨p, hp, he⟩ := hmem x
      obtain ⟨q, hq, he'⟩ := hmem y
      have hpn := (hv.2.1 p hp).1
      have hqn := (hv.2.1 q hq).1
      have h1 := h.tri x hx p.1 hpn y hy
      have h2 := h.tri p.1 hpn q.1 hqn y hy
      have h3 := (hv.2.2 p hp q hq).2
      rw [h.comm x hx p.1 hpn] at h1
      rw [he, he']; linarith
  · have hg : ∀ y, newDist E n y = E 0 y := fun y => by rw [newDist, dite_eq_right hv]
    have h0 : 0 ≤ n := Nat.zero_le _
    refine ⟨fun y hy => ?_, fun x hx y hy => ?_⟩
    · rw [hg]; exact h.nonneg 0 h0 y hy
    · rw [hg, hg]
      have h1 := h.tri 0 h0 y hy x hx
      have h2 := h.tri x hx 0 h0 y hy
      rw [h.comm y hy x hx] at h1
      rw [h.comm x hx 0 h0] at h2
      exact ⟨by linarith, h2⟩

lemma stage_old {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : stage (n + 1) i j = stage n i j := by
  simp [stage, hi, hj]

lemma stage_new {n j : ℕ} (hj : j ≤ n) : stage (n + 1) (n + 1) j = newDist (stage n) n j := by
  simp [stage, hj]

lemma stage_new' {n i : ℕ} (hi : i ≤ n) : stage (n + 1) i (n + 1) = newDist (stage n) n i := by
  have : i ≠ n + 1 := by omega
  simp [stage, hi, this]

lemma stage_diag (n : ℕ) : stage (n + 1) (n + 1) (n + 1) = 0 := by
  simp [stage]

lemma stage_pm (n : ℕ) : PM (stage n) n := by
  induction n with
  | zero => constructor <;> intros <;> simp [stage]
  | succ n ih =>
    obtain ⟨g0, g⟩ := newDist_spec _ _ ih
    have split : ∀ i ≤ n + 1, i ≤ n ∨ i = n + 1 := fun i hi => by omega
    have nonneg : ∀ i ≤ n + 1, ∀ j ≤ n + 1, 0 ≤ stage (n + 1) i j := by
      intro i hi j hj
      rcases split i hi with hi | rfl <;> rcases split j hj with hj | rfl
      · rw [stage_old hi hj]; exact ih.nonneg i hi j hj
      · rw [stage_new' hi]; exact g0 i hi
      · rw [stage_new hj]; exact g0 j hj
      · rw [stage_diag]
    have self : ∀ i ≤ n + 1, stage (n + 1) i i = 0 := by
      intro i hi
      rcases split i hi with hi | rfl
      · rw [stage_old hi hi]; exact ih.self i hi
      · rw [stage_diag]
    have comm : ∀ i ≤ n + 1, ∀ j ≤ n + 1, stage (n + 1) i j = stage (n + 1) j i := by
      intro i hi j hj
      rcases split i hi with hi | rfl <;> rcases split j hj with hj | rfl
      · rw [stage_old hi hj, stage_old hj hi]; exact ih.comm i hi j hj
      · rw [stage_new' hi, stage_new hi]
      · rw [stage_new' hj, stage_new hj]
      · rfl
    refine ⟨nonneg, self, comm, ?_⟩
    intro i hi j hj k hk
    by_cases hij : i = j
    · subst hij; rw [self i hi, zero_add]
    by_cases hjk : j = k
    · subst hjk; rw [self j hj, add_zero]
    by_cases hik : i = k
    · subst hik; rw [self i hi]; exact add_nonneg (nonneg i hi j hj) (nonneg j hj i hi)
    rcases split i hi with hi' | rfl <;> rcases split j hj with hj' | rfl <;>
      rcases split k hk with hk' | rfl
    all_goals try omega
    · rw [stage_old hi' hk', stage_old hi' hj', stage_old hj' hk']
      exact ih.tri i hi' j hj' k hk'
    · rw [stage_new' hi', stage_old hi' hj', stage_new' hj']
      have := (g i hi' j hj').1
      linarith
    · rw [stage_old hi' hk', stage_new' hi', stage_new hk']
      exact (g i hi' k hk').2
    · rw [stage_new hk', stage_new hj', stage_old hj' hk']
      have h1 := (g k hk' j hj').1
      rw [ih.comm k hk' j hj'] at h1
      linarith

def D (i j : ℕ) : ℚ := stage (max i j) i j

lemma stage_eq_D {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : stage n i j = D i j := by
  have key : ∀ m, max i j ≤ m → stage m i j = D i j := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [stage_old (le_trans (le_max_left _ _) hm) (le_trans (le_max_right _ _) hm), ih]
  exact key n (max_le hi hj)

lemma D_pm (n : ℕ) : PM D n := by
  have h := stage_pm n
  constructor
  · intro i hi j hj; rw [← stage_eq_D hi hj]; exact h.nonneg i hi j hj
  · intro i hi; rw [← stage_eq_D hi hi]; exact h.self i hi
  · intro i hi j hj; rw [← stage_eq_D hi hj, ← stage_eq_D hj hi]; exact h.comm i hi j hj
  · intro i hi j hj k hk
    rw [← stage_eq_D hi hk, ← stage_eq_D hi hj, ← stage_eq_D hj hk]
    exact h.tri i hi j hj k hk

/-- The natural numbers with the pseudometric built above. -/
def H : Type := ℕ

instance : PseudoMetricSpace H where
  dist i j := ((D i j : ℚ) : ℝ)
  dist_self i := by
    have := (D_pm i).self i le_rfl
    show ((D i i : ℚ) : ℝ) = 0
    rw [this]; simp
  dist_comm i j := by
    have := (D_pm (max i j)).comm i (le_max_left _ _) j (le_max_right _ _)
    show ((D i j : ℚ) : ℝ) = ((D j i : ℚ) : ℝ)
    rw [this]
  dist_triangle i j k := by
    have := (D_pm (max (max i j) k)).tri i
      (le_trans (le_max_left _ _) (le_max_left _ _)) j
      (le_trans (le_max_right _ _) (le_max_left _ _)) k (le_max_right _ _)
    show ((D i k : ℚ) : ℝ) ≤ ((D i j : ℚ) : ℝ) + ((D j k : ℚ) : ℝ)
    exact_mod_cast this

instance : Countable H := inferInstanceAs (Countable ℕ)

lemma house_exists : ∃ (U : Type) (_ : MetricSpace U),
    Countable U ∧ Nonempty U ∧ RatDist U ∧ HouseProp U := by
  have hsurj : Function.Surjective (SeparationQuotient.mk : H → SeparationQuotient H) :=
    SeparationQuotient.surjective_mk
  refine ⟨SeparationQuotient H, inferInstance, hsurj.countable,
    ⟨SeparationQuotient.mk (show H from (0 : ℕ))⟩, ?_, ?_⟩
  · intro x y
    obtain ⟨i, rfl⟩ := hsurj x
    obtain ⟨j, rfl⟩ := hsurj y
    exact ⟨D i j, by rw [SeparationQuotient.dist_mk]; rfl⟩
  · intro A hA f hf
    classical
    choose rep hrep using hsurj
    let r : SeparationQuotient H → ℕ := rep
    have hD : ∀ a b, dist a b = ((D (r a) (r b) : ℚ) : ℝ) := by
      intro a b
      conv_lhs => rw [← hrep a, ← hrep b]
      rw [SeparationQuotient.dist_mk]; rfl
    let l : Wish := A.toList.map fun a => (r a, f a)
    let N : ℕ := A.sup r
    let n := Nat.pair (Encodable.encode l) N
    have hrn : ∀ a ∈ A, r a ≤ n := fun a ha =>
      le_trans (Finset.le_sup (f := r) ha) (Nat.right_le_pair _ _)
    have hwish : wishAt n = l := by
      simp [wishAt, n, Nat.unpair_pair, Encodable.encodek]
    have hmeml : ∀ p, p ∈ l ↔ ∃ a ∈ A, (r a, f a) = p := by
      intro p; simp [l]
    have hv : Valid (stage n) n (wishAt n) := by
      rw [hwish]
      refine ⟨?_, ?_, ?_⟩
      · simp [l, Finset.toList_eq_nil, hA.ne_empty]
      · intro p hp
        obtain ⟨a, ha, rfl⟩ := (hmeml p).1 hp
        exact ⟨hrn a ha, hf.1 a ha⟩
      · intro p hp q hq
        obtain ⟨a, ha, rfl⟩ := (hmeml p).1 hp
        obtain ⟨b, hb, rfl⟩ := (hmeml q).1 hq
        have := hf.2 a ha b hb
        rw [hD] at this
        rw [stage_eq_D (hrn a ha) (hrn b hb)]
        exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    refine ⟨SeparationQuotient.mk (show H from (n + 1 : ℕ)), fun a ha => ?_⟩
    have key : D (n + 1) (r a) = f a := by
      have han := hrn a ha
      rw [← stage_eq_D (n := n + 1) le_rfl (by omega), stage_new han, newDist, dite_eq_left hv]
      apply le_antisymm
      · apply Finset.min'_le
        refine Finset.mem_image.2 ⟨(r a, f a), ?_, ?_⟩
        · rw [List.mem_toFinset, hwish, hmeml]; exact ⟨a, ha, rfl⟩
        · simp [(stage_pm n).self (r a) han]
      · apply Finset.le_min'
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
        rw [List.mem_toFinset, hwish, hmeml] at hp
        obtain ⟨b, hb, rfl⟩ := hp
        have := (hf.2 a ha b hb).1
        rw [dist_comm, hD] at this
        rw [stage_eq_D (hrn b hb) han]
        have h' : f a - f b ≤ D (r b) (r a) := by exact_mod_cast this
        show f a ≤ f b + D (r b) (r a)
        linarith
    conv_lhs => rw [← hrep a]
    rw [SeparationQuotient.dist_mk]
    show ((D (n + 1) (r a) : ℚ) : ℝ) = _
    rw [key]

/-- A finite set of pairs which keeps all distances. -/
def Keeps {X V : Type*} [Dist X] [Dist V] (S : Finset (X × V)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 = dist p.2 q.2

lemma Keeps.swap {X V : Type*} [Dist X] [Dist V] [DecidableEq X] [DecidableEq V]
    {S : Finset (X × V)} (h : Keeps S) : Keeps (S.image Prod.swap) := by
  intro p hp q hq
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
  exact (h p' hp' q' hq').symm

/-- One more point of `X` can be given a partner in `V`. -/
lemma step {X V : Type*} [MetricSpace X] [MetricSpace V] [DecidableEq X] [DecidableEq V]
    [Nonempty V] (hX : RatDist X) (hV : HouseProp V) (S : Finset (X × V)) (hS : Keeps S) (x : X) :
    ∃ v : V, Keeps (insert (x, v) S) := by
  classical
  suffices ∃ v : V, ∀ p ∈ S, dist v p.2 = dist x p.1 by
    obtain ⟨v, hv⟩ := this
    refine ⟨v, fun p hp q hq => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
    · simp
    · exact (hv q hq).symm
    · simp only; rw [dist_comm p.1, dist_comm p.2]; exact (hv p hp).symm
    · exact hS p hp q hq
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Classical.arbitrary V, by simp⟩
  have huniq : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1 := by
    intro p hp q hq h
    apply dist_eq_zero.1
    rw [hS p hp q hq, h, dist_self]
  have hex : ∀ w : V, ∃ t : ℚ, ∀ p ∈ S, p.2 = w → dist x p.1 = t := by
    intro w
    by_cases h : ∃ p ∈ S, p.2 = w
    · obtain ⟨p, hp, hpw⟩ := h
      obtain ⟨t, ht⟩ := hX x p.1
      exact ⟨t, fun q hq hqw => by rw [huniq q hq p hp (hqw.trans hpw.symm), ht]⟩
    · exact ⟨0, fun q hq hqw => absurd ⟨q, hq, hqw⟩ h⟩
  choose f hf using hex
  have hfp : ∀ p ∈ S, (f p.2 : ℝ) = dist x p.1 := fun p hp => (hf p.2 p hp rfl).symm
  have hnew : Newcomer (S.image Prod.snd) f := by
    constructor
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      have : (0 : ℝ) ≤ f p.2 := by rw [hfp p hp]; exact dist_nonneg
      exact_mod_cast this
    · intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
      rw [hfp p hp, hfp q hq, ← hS p hp q hq]
      constructor
      · have := dist_triangle x q.1 p.1
        rw [dist_comm q.1 p.1] at this
        linarith
      · have := dist_triangle p.1 x q.1
        rwa [dist_comm p.1 x] at this
  obtain ⟨v, hv⟩ := hV _ (hne.image _) f hnew
  refine ⟨v, fun p hp => ?_⟩
  rw [hv p.2 (Finset.mem_image_of_mem _ hp), hfp p hp]

lemma extend_iso {U V : Type*} [MetricSpace U] [MetricSpace V] [Countable U] [Countable V]
    [Nonempty U] [Nonempty V] (rU : RatDist U) (rV : RatDist V) (hU : HouseProp U)
    (hV : HouseProp V) (A : Finset U) (B : Finset V) (e : A ≃ B)
    (he : ∀ a b : A, dist (e a : V) (e b : V) = dist (a : U) (b : U)) :
    ∃ F : U ≃ᵢ V, ∀ a : A, F a = (e a : V) := by
  classical
  obtain ⟨u, hu⟩ := exists_surjective_nat U
  obtain ⟨v, hv⟩ := exists_surjective_nat V
  let S0 : Finset (U × V) := A.attach.image fun a : A => ((a : U), (e a : V))
  have hS0 : Keeps S0 := by
    intro p hp q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hq
    exact (he a b).symm
  have both : ∀ (n : ℕ) (S : {S : Finset (U × V) // Keeps S}),
      ∃ T : {T : Finset (U × V) // Keeps T},
        S.1 ⊆ T.1 ∧ (∃ w, (u n, w) ∈ T.1) ∧ ∃ z, (z, v n) ∈ T.1 := by
    intro n S
    obtain ⟨w, hw⟩ := step rU hV S.1 S.2 (u n)
    obtain ⟨z, hz⟩ := step rV hU _ hw.swap (v n)
    refine ⟨⟨_, hz.swap⟩, ?_, ⟨w, ?_⟩, ⟨z, ?_⟩⟩
    · intro p hp
      refine Finset.mem_image.2 ⟨p.swap, Finset.mem_insert_of_mem ?_, Prod.swap_swap _⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hp)
    · refine Finset.mem_image.2 ⟨(w, u n), Finset.mem_insert_of_mem ?_, rfl⟩
      exact Finset.mem_image.2 ⟨(u n, w), Finset.mem_insert_self _ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(v n, z), Finset.mem_insert_self _ _, rfl⟩
  choose next hsub hdom hran using both
  let seq : ℕ → {S : Finset (U × V) // Keeps S} :=
    fun n => Nat.rec ⟨S0, hS0⟩ (fun n S => next n S) n
  have hmono : Monotone fun n => (seq n).1 :=
    monotone_nat_of_le_succ fun n => hsub n (seq n)
  have pair : ∀ m n p q, p ∈ (seq m).1 → q ∈ (seq n).1 → dist p.1 q.1 = dist p.2 q.2 := by
    intro m n p q hp hq
    exact (seq (max m n)).2 p (hmono (le_max_left _ _) hp) q (hmono (le_max_right _ _) hq)
  have dom : ∀ x : U, ∃ w, ∃ n, (x, w) ∈ (seq n).1 := by
    intro x
    obtain ⟨n, rfl⟩ := hu x
    obtain ⟨w, hw⟩ := hdom n (seq n)
    exact ⟨w, n + 1, hw⟩
  choose F hF using dom
  have hFiso : Isometry F := by
    refine Isometry.of_dist_eq fun x y => ?_
    obtain ⟨m, hm⟩ := hF x
    obtain ⟨n, hn⟩ := hF y
    exact (pair m n _ _ hm hn).symm
  have hsurj : Function.Surjective F := by
    intro w
    obtain ⟨n, rfl⟩ := hv w
    obtain ⟨z, hz⟩ := hran n (seq n)
    refine ⟨z, ?_⟩
    obtain ⟨m, hm⟩ := hF z
    have := pair m (n + 1) _ _ hm hz
    simp only [dist_self] at this
    exact dist_eq_zero.1 this.symm
  refine ⟨⟨Equiv.ofBijective F ⟨hFiso.injective, hsurj⟩, hFiso⟩, fun a => ?_⟩
  show F a = (e a : V)
  obtain ⟨m, hm⟩ := hF a
  have h0 : ((a : U), (e a : V)) ∈ (seq 0).1 :=
    Finset.mem_image.2 ⟨a, Finset.mem_attach _ _, rfl⟩
  have := pair m 0 _ _ hm h0
  simp only [dist_self] at this
  exact dist_eq_zero.1 this.symm

lemma embeds {X V : Type*} [MetricSpace X] [MetricSpace V] [Countable X] [Nonempty V]
    (rX : RatDist X) (hV : HouseProp V) : ∃ F : X → V, Isometry F := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨fun x => isEmptyElim x, Isometry.of_dist_eq fun x => isEmptyElim x⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat X
  have one : ∀ (n : ℕ) (S : {S : Finset (X × V) // Keeps S}),
      ∃ T : {T : Finset (X × V) // Keeps T}, S.1 ⊆ T.1 ∧ ∃ w, (u n, w) ∈ T.1 := by
    intro n S
    obtain ⟨w, hw⟩ := step rX hV S.1 S.2 (u n)
    exact ⟨⟨_, hw⟩, Finset.subset_insert _ _, w, Finset.mem_insert_self _ _⟩
  choose next hsub hdom using one
  let seq : ℕ → {S : Finset (X × V) // Keeps S} :=
    fun n => Nat.rec ⟨∅, by intro p hp; simp at hp⟩ (fun n S => next n S) n
  have hmono : Monotone fun n => (seq n).1 :=
    monotone_nat_of_le_succ fun n => hsub n (seq n)
  have dom : ∀ x : X, ∃ w, ∃ n, (x, w) ∈ (seq n).1 := by
    intro x
    obtain ⟨n, rfl⟩ := hu x
    obtain ⟨w, hw⟩ := hdom n (seq n)
    exact ⟨w, n + 1, hw⟩
  choose F hF using dom
  refine ⟨F, Isometry.of_dist_eq fun x y => ?_⟩
  obtain ⟨m, hm⟩ := hF x
  obtain ⟨n, hn⟩ := hF y
  exact ((seq (max m n)).2 _ (hmono (le_max_left _ _) hm) _ (hmono (le_max_right _ _) hn)).symm

/-- `house`: existence, uniqueness with extension of finite partial isometries, and universality. -/
theorem house :
    (∃ (U : Type) (_ : MetricSpace U), Countable U ∧ Nonempty U ∧ RatDist U ∧ HouseProp U) ∧
    (∀ (U V : Type) [MetricSpace U] [MetricSpace V] [Countable U] [Countable V]
      [Nonempty U] [Nonempty V], RatDist U → RatDist V → HouseProp U → HouseProp V →
      ∀ (A : Finset U) (B : Finset V), A.Nonempty → ∀ e : A ≃ B,
        (∀ a b : A, dist (e a : V) (e b : V) = dist (a : U) (b : U)) →
        ∃ F : U ≃ᵢ V, ∀ a : A, F a = (e a : V)) ∧
    (∀ (V : Type) [MetricSpace V] [Nonempty V], HouseProp V →
      ∀ (X : Type) [MetricSpace X] [Countable X], RatDist X → ∃ F : X → V, Isometry F) :=
  ⟨house_exists,
    fun _ _ _ _ _ _ _ _ rU rV hU hV A B _ e he => extend_iso rU rV hU hV A B e he,
    fun _ _ _ hV _ _ _ rX => embeds rX hV⟩

/-! ### no-distance -/

/-- `no-distance`. -/
theorem no_distance :
    ¬ ∃ d : (ℝ → ℝ) → (ℝ → ℝ) → ℝ,
      (∀ f g, 0 ≤ d f g) ∧ (∀ f g, d f g = 0 ↔ f = g) ∧ (∀ f g, d f g = d g f) ∧
      (∀ f g h, d f h ≤ d f g + d g h) ∧
      ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
        Tendsto (fun n => d (F n) f) atTop (𝓝 0) ↔
          ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
  classical
  rintro ⟨d, hnn, h0, -, -, hconv⟩
  let e : ℝ → ℝ → ℝ := fun s => Pi.single s 1
  have hfin : ∀ m : ℕ, {s : ℝ | 1 / ((m : ℝ) + 1) ≤ d (e s) 0}.Finite := by
    intro m
    by_contra hinf
    let s := Set.Infinite.natEmbedding _ hinf
    let t : ℕ → ℝ := fun n => (s n : ℝ)
    have tinj : Function.Injective t := fun a b h => s.injective (Subtype.ext h)
    have hpt : ∀ x, Tendsto (fun n => e (t n) x) atTop (𝓝 ((0 : ℝ → ℝ) x)) := by
      intro x
      apply tendsto_const_nhds.congr'
      have : ∀ᶠ n in atTop, t n ≠ x := by
        have : {n | t n = x}.Finite := by
          apply Set.Subsingleton.finite
          intro a ha b hb
          exact tinj (ha.trans hb.symm)
        rw [← Nat.cofinite_eq_atTop]
        exact this.eventually_cofinite_notMem
      filter_upwards [this] with n hn
      simp [e, Pi.single_eq_of_ne (Ne.symm hn)]
    have h1 := (hconv (fun n => e (t n)) 0).2 hpt
    have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 0 :=
      ge_of_tendsto h1 (Eventually.of_forall fun n => (s n).2)
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hcover : (Set.univ : Set ℝ) ⊆ ⋃ m : ℕ, {s : ℝ | 1 / ((m : ℝ) + 1) ≤ d (e s) 0} := by
    intro s _
    have hne : e s ≠ 0 := by
      intro h
      have := congrFun h s
      simp [e] at this
    have hpos : 0 < d (e s) 0 :=
      lt_of_le_of_ne (hnn _ _) (fun h => hne ((h0 _ _).1 h.symm))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨m, hm.le⟩
  exact Cardinal.not_countable_real
    ((Set.countable_iUnion fun m => (hfin m).countable).mono hcover)

/-! ### capital -/

/-- The table in which all journeys go through the capital `none`. -/
def cap {n : ℕ} (h : Fin n → ℝ) : Option (Fin n) → Option (Fin n) → ℝ
  | none, none => 0
  | none, some i => h i
  | some i, none => h i
  | some i, some j => if i = j then 0 else h i + h j

/-- `capital`. -/
theorem capital (n : ℕ) (hn : 3 ≤ n) (h : Fin n → ℝ) (hh : ∀ i, 0 < h i) :
    ((∀ i, cap h none (some i) = h i) ∧ (∀ i j, i ≠ j → cap h (some i) (some j) = h i + h j)) ∧
    ((∀ x y, 0 ≤ cap h x y) ∧ (∀ x y, cap h x y = 0 ↔ x = y) ∧ (∀ x y, cap h x y = cap h y x) ∧
      (∀ x y z, cap h x z ≤ cap h x y + cap h y z)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Option (Fin n) → E),
      ¬ ∀ x y, dist (p x) (p y) = cap h x y) ∧
    ((∀ i j, h i = h j) → ∃ k : ℕ, ∃ p : Fin n → EuclideanSpace ℝ (Fin k),
      ∀ i j, dist (p i) (p j) = cap h (some i) (some j)) := by
  have nn : ∀ x y, 0 ≤ cap h x y := by
    intro x y
    rcases x with _ | i <;> rcases y with _ | j <;> simp only [cap]
    · exact le_rfl
    · exact (hh j).le
    · exact (hh i).le
    · split_ifs
      · exact le_rfl
      · exact (add_pos (hh i) (hh j)).le
  refine ⟨⟨fun i => rfl, fun i j hij => by simp [cap, hij]⟩, ⟨nn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y
    rcases x with _ | i <;> rcases y with _ | j <;> simp only [cap]
    · exact iff_of_false (hh j).ne' (by simp)
    · exact iff_of_false (hh i).ne' (by simp)
    · by_cases hij : i = j
      · simp [hij]
      · rw [ite_eq_right hij]
        exact iff_of_false (add_pos (hh i) (hh j)).ne' (by simpa using hij)
  · intro x y
    rcases x with _ | i <;> rcases y with _ | j <;> simp only [cap]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij, add_comm]
  · intro x y z
    let r : Option (Fin n) → ℝ := fun x => x.elim 0 h
    have r0 : ∀ x, 0 ≤ r x := by
      rintro (_ | i)
      · exact le_rfl
      · exact (hh i).le
    have rle : ∀ x y, cap h x y ≤ r x + r y := by
      rintro (_ | i) (_ | j) <;> simp only [cap, r, Option.elim_none, Option.elim_some,
        add_zero, zero_add, le_refl]
      split_ifs
      · exact (add_pos (hh i) (hh j)).le
      · exact le_rfl
    have req : ∀ x y, x ≠ y → cap h x y = r x + r y := by
      rintro (_ | i) (_ | j) hne
      · exact absurd rfl hne
      · simp [cap, r]
      · simp [cap, r]
      · have : i ≠ j := fun e => hne (by rw [e])
        simp [cap, r, this]
    have self : ∀ x, cap h x x = 0 := by
      rintro (_ | i) <;> simp [cap]
    by_cases hxy : x = y
    · subst hxy; rw [self, zero_add]
    by_cases hyz : y = z
    · subst hyz; rw [self, add_zero]
    rw [req x y hxy, req y z hyz]
    linarith [rle x z, r0 y]
  · intro E _ _ p hp
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let v : Fin n → E := fun i => p (some i) - p none
    have hv : ∀ i, ‖v i‖ = h i := by
      intro i
      show ‖p (some i) - p none‖ = h i
      rw [← dist_eq_norm, hp]; rfl
    have hin : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = -(h i * h j) := by
      intro i j hij
      have h1 : ‖v i - v j‖ = h i + h j := by
        show ‖(p (some i) - p none) - (p (some j) - p none)‖ = _
        rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hp]
        simp [cap, hij]
      have h2 := norm_sub_sq_real (v i) (v j)
      rw [h1, hv, hv] at h2
      linear_combination (1/2 : ℝ) * h2
    have self : ∀ i, inner ℝ (v i) (v i) = h i * h i := by
      intro i
      rw [real_inner_self_eq_norm_mul_norm, hv]
    have n01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have n02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have n12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    let w : E := (h i1 * h i2) • v i0 + (h i0 * h i2) • v i1 + (h i0 * h i1) • v i2
    have hw : inner ℝ w w = -(3 * (h i0 * h i1 * h i2) ^ 2) := by
      simp only [w, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, self, hin _ _ n01, hin _ _ n02, hin _ _ n12,
        hin _ _ n01.symm, hin _ _ n02.symm, hin _ _ n12.symm]
      ring
    have h0 : 0 ≤ inner ℝ w w := real_inner_self_nonneg
    have : 0 < (h i0 * h i1 * h i2) ^ 2 := by
      have := mul_pos (mul_pos (hh i0) (hh i1)) (hh i2)
      positivity
    linarith
  · intro heq
    let i0 : Fin n := ⟨0, by omega⟩
    let a : ℝ := Real.sqrt 2 * h i0
    refine ⟨n, fun i => EuclideanSpace.single i a, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [cap]
    have hs : ‖EuclideanSpace.single i a - EuclideanSpace.single j a‖ ^ 2 = (2 * h i0) ^ 2 := by
      rw [norm_sub_sq_real]
      simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right hij,
        PiLp.norm_single, mul_zero, Real.norm_eq_abs, sq_abs]
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [a, mul_pow, this]
      ring
    rw [dist_eq_norm]
    have := (sq_eq_sq₀ (norm_nonneg _) (by linarith [hh i0])).1 hs
    rw [this]
    simp only [cap, ite_eq_right hij]
    rw [heq i i0, heq j i0, two_mul]

/-! ### nobody-closer -/

/-- `nobody-closer`. -/
theorem nobody_closer {X : Type*} [MetricSpace X] [Finite X] (f : X → X)
    (hf : ∀ x y, dist x y ≤ dist (f x) (f y)) : ∀ x y, dist (f x) (f y) = dist x y := by
  intro x y
  have := Fintype.ofFinite X
  have inj : Function.Injective f := by
    intro a b hab
    apply dist_le_zero.1
    simpa [hab] using hf a b
  let e : X ≃ X := Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj)
  let g := e.prodCongr e
  have hsum : ∑ p : X × X, dist p.1 p.2 = ∑ p : X × X, dist (f p.1) (f p.2) :=
    (Equiv.sum_comp g fun p : X × X => dist p.1 p.2).symm
  have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun p _ => hf p.1 p.2).1 hsum (x, y)
    (Finset.mem_univ _)
  exact this.symm

/-! ### one-for-all -/

/-- `one-for-all`. The norm on `Fin n → ℝ` is the largest absolute value of a coordinate. -/
theorem one_for_all :
    (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → ∀ (p : Fin m → Fin n → ℝ) (r : Fin m → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i j, ‖p i - p j‖ ≤ r i + r j) → ∃ q : Fin n → ℝ, ∀ i, ‖q - p i‖ ≤ r i) ∧
    (∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ i j, i ≠ j → dist (p i) (p j) = 1) ∧
    (∀ p : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ i j, i ≠ j → dist (p i) (p j) = 1) →
      ¬ ∃ q, ∀ i, dist q (p i) ≤ 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hm _ p r hr hp
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine ⟨fun k => Finset.univ.sup' Finset.univ_nonempty fun i => p i k - r i, fun i => ?_⟩
    refine (pi_norm_le_iff_of_nonneg (hr i)).2 fun k => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor
    · have := Finset.le_sup' (fun i => p i k - r i) (Finset.mem_univ i)
      linarith
    · have : Finset.univ.sup' Finset.univ_nonempty (fun j => p j k - r j) ≤ p i k + r i := by
        refine Finset.sup'_le _ _ fun j _ => ?_
        have h1 : ‖(p j - p i) k‖ ≤ r j + r i := (norm_le_pi_norm _ k).trans (hp j i)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h1
        linarith [h1.2]
      linarith
  · let a : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let c : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, Real.sqrt 3 / 2]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have dab : dist a b = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [a, b]
    have dac : dist a c = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      rw [Real.sqrt_eq_one]
      simp [a, c, div_pow, h3]
      norm_num
    have dbc : dist b c = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      rw [Real.sqrt_eq_one]
      simp [b, c, div_pow, h3, Real.dist_eq]
      norm_num
    refine ⟨![a, b, c], fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [dist_comm, dab, dac, dbc] at hij ⊢
  · rintro p hp ⟨q, hq⟩
    have mid : ∀ i j : Fin 3, i ≠ j → q = midpoint ℝ (p i) (p j) := by
      intro i j hij
      have h1 := hp i j hij
      have h2 := dist_triangle (p i) q (p j)
      have h3 := hq i
      have h4 := hq j
      rw [dist_comm] at h3
      exact eq_midpoint_of_dist_eq_half (by linarith) (by linarith)
    have h1 := mid 0 1 (by decide)
    have h2 := mid 0 2 (by decide)
    have h3 : p 1 = p 2 := by
      have := congrArg (fun z => (2 : ℝ) • z) (h1.symm.trans h2)
      simp only [midpoint_eq_smul_add, smul_smul, invOf_eq_inv,
        mul_inv_cancel₀ (two_ne_zero' ℝ), one_smul] at this
      exact add_left_cancel this
    have := hp 1 2 (by decide)
    rw [h3, dist_self] at this
    exact zero_ne_one this

/-! ### odd-distances -/

/-- `odd-distances`. -/
theorem odd_distances :
    ¬ ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 2),
      ∀ i j, i ≠ j → ∃ k : ℤ, Odd k ∧ dist (p i) (p j) = k := by
  rintro ⟨p, hp⟩
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i => p i.succ - p 0
  have sq : ∀ i j : Fin 4, i ≠ j → ∃ s : ℤ, (s : ZMod 8) = 1 ∧ dist (p i) (p j) ^ 2 = s := by
    intro i j hij
    obtain ⟨k, ⟨m, hm⟩, hk⟩ := hp i j hij
    refine ⟨k ^ 2, ?_, by rw [hk]; push_cast; ring⟩
    have : ∀ m : ZMod 8, (2 * m + 1) ^ 2 = 1 := by decide
    rw [hm]; push_cast; exact this _
  have entry : ∀ i j : Fin 3, ∃ t : ℤ, (t : ZMod 8) = (if i = j then 2 else 1) ∧
      (t : ℝ) = 2 * inner ℝ (v i) (v j) := by
    intro i j
    have hn : ∀ i : Fin 3, ‖v i‖ = dist (p i.succ) (p 0) := fun i => (dist_eq_norm _ _).symm
    by_cases hij : i = j
    · subst hij
      obtain ⟨s, hs, he⟩ := sq i.succ 0 (Fin.succ_ne_zero _)
      refine ⟨2 * s, by simp [hs], ?_⟩
      rw [real_inner_self_eq_norm_sq, hn, he]; push_cast; ring
    · obtain ⟨s, hs, he⟩ := sq i.succ 0 (Fin.succ_ne_zero _)
      obtain ⟨t, ht, he'⟩ := sq j.succ 0 (Fin.succ_ne_zero _)
      obtain ⟨u, hu, he''⟩ := sq i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
      refine ⟨s + t - u, by simp [hs, ht, hu, hij], ?_⟩
      have h2 := norm_sub_sq_real (v i) (v j)
      have h3 : ‖v i - v j‖ = dist (p i.succ) (p j.succ) := by
        rw [dist_eq_norm]
        exact congrArg _ (sub_sub_sub_cancel_right _ _ _)
      rw [h3, hn, hn, he, he', he''] at h2
      push_cast; linarith
  choose N hN8 hNR using entry
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i k => if h : k.val < 2 then v i ⟨k.val, h⟩ else 0
  let G : Matrix (Fin 3) (Fin 3) ℝ := M * M.transpose
  have hG : ∀ i j, G i j = inner ℝ (v i) (v j) := by
    intro i j
    show (M * M.transpose) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [M, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rfl
  have hM : M.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero 2 fun i => by simp [M]
  have hdetG : G.det = 0 := by
    simp [G, Matrix.det_mul, hM]
  let Nm : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of N
  have hcast : (Int.castRingHom ℝ).mapMatrix Nm = (2 : ℝ) • G := by
    ext i j
    simp [Nm, hNR, hG]
  have hdet : Nm.det = 0 := by
    have h1 := congrArg Matrix.det hcast
    rw [← RingHom.map_det, Matrix.det_smul, hdetG, mul_zero] at h1
    exact Int.cast_eq_zero.1 h1
  have h8 : (Int.castRingHom (ZMod 8)).mapMatrix Nm = !![2, 1, 1; 1, 2, 1; 1, 1, 2] := by
    ext i j
    have h : ((N i j : ℤ) : ZMod 8) = if i = j then 2 else 1 := hN8 i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Nm, Matrix.of_apply, eq_intCast, h]
    fin_cases i <;> fin_cases j <;> rfl
  have h1 := congrArg Matrix.det h8
  rw [← RingHom.map_det, hdet, map_zero, Matrix.det_fin_three] at h1
  revert h1
  decide

end Arche.Lessons.Claims.Near3
