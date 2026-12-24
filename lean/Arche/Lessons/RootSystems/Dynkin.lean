import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
Finite graphs with multiple edges, given by the number `m i j` of edges between `i` and `j`.
The listed graphs and the combinatorial part of the proofs for `grp.root-systems.extended.proof`
and `grp.root-systems.classification.proof`: a connected graph contains one of the extended
diagrams, or it is one of the diagrams `A`, `D`, `E`.
-/

namespace Arche.Lessons.RootSystems.Dynkin

/-- `m'` arises from `m` by omitting vertices and edges. -/
def Contains {V' V : Type*} (m' : V' → V' → ℕ) (m : V → V → ℕ) : Prop :=
  ∃ e : V' → V, Function.Injective e ∧ ∀ i j, m' i j ≤ m (e i) (e j)

/-- `m'` and `m` are isomorphic graphs. -/
def IsIso {V' V : Type*} (m' : V' → V' → ℕ) (m : V → V → ℕ) : Prop :=
  ∃ e : V' ≃ V, ∀ i j, m (e i) (e j) = m' i j

/-- Any two vertices are connected by a chain of edges. -/
def Conn {V : Type*} (m : V → V → ℕ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => m a b ≠ 0) i j

/-- The path with `n` vertices and single edges. -/
def path (n : ℕ) (i j : Fin n) : ℕ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- `j` follows `i` on the closed path with the vertices `0, …, n`. -/
def Next (n : ℕ) (i j : Fin (n+1)) : Prop := j.val = i.val + 1 ∨ (i.val = n ∧ j.val = 0)

instance (n : ℕ) (i j : Fin (n+1)) : Decidable (Next n i j) := by unfold Next; infer_instance

/-- The closed path with `n + 1` vertices; two vertices with two edges for `n = 1`. -/
def cyc (n : ℕ) (i j : Fin (n+1)) : ℕ :=
  (if Next n i j then 1 else 0) + (if Next n j i then 1 else 0)

/-- Paths with a common end `none`. The path number `i` has `l i` further vertices, numbered
beginning with the neighbour of the common end. -/
def arms {ι : Type*} [DecidableEq ι] (l : ι → ℕ) :
    Option (Σ i, Fin (l i)) → Option (Σ i, Fin (l i)) → ℕ
  | none, none => 0
  | none, some b => if b.2.val = 0 then 1 else 0
  | some a, none => if a.2.val = 0 then 1 else 0
  | some a, some b =>
      if a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val) then 1 else 0

/-- A path with the vertices `0, …, k`, two further vertices joined to `0` and two further vertices
joined to `k`. This is the extended diagram of `D_{k+4}`. -/
def dt (k : ℕ) : Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2) → Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2) → ℕ
  | .inl i, .inl j => path (k+1) i j
  | .inl i, .inr (.inl _) => if i.val = 0 then 1 else 0
  | .inr (.inl _), .inl i => if i.val = 0 then 1 else 0
  | .inl i, .inr (.inr _) => if i.val = k then 1 else 0
  | .inr (.inr _), .inl i => if i.val = k then 1 else 0
  | .inr _, .inr _ => 0

variable {V : Type*} {m : V → V → ℕ}

/-- A walk with `L` edges that never turns back. -/
def NB (m : V → V → ℕ) (f : ℕ → V) (L : ℕ) : Prop :=
  (∀ i < L, m (f i) (f (i+1)) ≠ 0) ∧ ∀ i, i + 2 ≤ L → f i ≠ f (i+2)

/-- In a graph without closed paths a walk that never turns back has different vertices. -/
lemma NB.inj (hs : ∀ i j, m i j = m j i) (hz : ∀ i, m i i = 0)
    (hA : ∀ n, 1 ≤ n → ¬ Contains (cyc n) m) {f : ℕ → V} {L : ℕ} (h : NB m f L) :
    ∀ i j, i ≤ L → j ≤ L → f i = f j → i = j := by
  induction L with
  | zero => intro i j hi hj _; omega
  | succ L ih =>
    have ih := ih ⟨fun i hi => h.1 i (by omega), fun i hi => h.2 i (by omega)⟩
    have key : ∀ k ≤ L, f k ≠ f (L+1) := by
      intro k hk e
      have hadj := h.1 L (by omega)
      rw [← e] at hadj
      rcases Nat.lt_or_ge k L with hkL | hkL
      swap
      · obtain rfl : k = L := by omega
        exact hadj (hz _)
      rcases Nat.lt_or_ge (k+1) L with h2 | h2
      swap
      · obtain rfl : L = k+1 := by omega
        exact h.2 k (by omega) e
      refine hA (L-k) (by omega) ⟨fun t => f (k+t.val), ?_, ?_⟩
      · intro s t hst
        have := ih _ _ (by omega) (by omega) hst
        exact Fin.ext (by omega)
      · have nx : ∀ i j : Fin (L-k+1), Next (L-k) i j → m (f (k+i.val)) (f (k+j.val)) ≠ 0 := by
          rintro i j (hj | ⟨hi, hj⟩)
          · rw [hj]; exact h.1 _ (by omega)
          · rw [hi, hj, Nat.add_sub_cancel' hk]; exact hadj
        intro i j
        unfold cyc
        split_ifs with h3 h4 h4
        · unfold Next at h3 h4; omega
        · exact Nat.one_le_iff_ne_zero.mpr (nx i j h3)
        · rw [hs]; exact Nat.one_le_iff_ne_zero.mpr (nx j i h4)
        · omega
    intro i j hi hj hij
    rcases Nat.lt_or_ge i (L+1) with h1 | h1 <;> rcases Nat.lt_or_ge j (L+1) with h2 | h2
    · exact ih i j (by omega) (by omega) hij
    · obtain rfl : j = L+1 := by omega
      exact absurd hij (key i (by omega))
    · obtain rfl : i = L+1 := by omega
      exact absurd hij.symm (key j (by omega))
    · omega

/-- Put a vertex in front of a walk. -/
def cons (u : V) (f : ℕ → V) : ℕ → V
  | 0 => u
  | n+1 => f n

/-- Go back along `f` from `f p` to `f 0`, and then along `g`. -/
def glue (f g : ℕ → V) (p : ℕ) (k : ℕ) : V := if k ≤ p then f (p-k) else g (k-p)

/-- Continue a walk of length `L` with the vertex `w`. -/
def snoc (f : ℕ → V) (L : ℕ) (w : V) (k : ℕ) : V := if k ≤ L then f k else w

lemma NB.cons (hs : ∀ i j, m i j = m j i) {f : ℕ → V} {L : ℕ} (h : NB m f L) {u : V}
    (hu : m (f 0) u ≠ 0) (h1 : 1 ≤ L → u ≠ f 1) : NB m (cons u f) (L+1) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i) hi
    · simpa [Dynkin.cons, hs u] using hu
    · exact h.1 i (by omega)
  · rintro (_ | i) hi
    · exact h1 (by omega)
    · exact h.2 i (by omega)

lemma NB.snoc {f : ℕ → V} {L : ℕ} (h : NB m f L) {w : V}
    (hw : m (f L) w ≠ 0) (h1 : 1 ≤ L → w ≠ f (L-1)) : NB m (snoc f L w) (L+1) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i L with h2 | h2
    · simpa [Dynkin.snoc, h2.le, Nat.succ_le_of_lt h2] using h.1 i h2
    · obtain rfl : i = L := by omega
      simpa [Dynkin.snoc] using hw
  · intro i hi
    rcases Nat.lt_or_ge (i+1) L with h2 | h2
    · have a : i ≤ L := by omega
      have b : i+2 ≤ L := by omega
      simpa [Dynkin.snoc, a, b] using h.2 i b
    · obtain rfl : L = i+1 := by omega
      simpa [Dynkin.snoc] using (h1 (by omega)).symm

lemma NB.glue (hs : ∀ i j, m i j = m j i) {f g : ℕ → V} {p q : ℕ} (hf : NB m f p)
    (hg : NB m g q) (h0 : f 0 = g 0) (h1 : 1 ≤ p → 1 ≤ q → f 1 ≠ g 1) :
    NB m (glue f g p) (p+q) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i p with h2 | h2
    · have := hf.1 (p-(i+1)) (by omega)
      rw [hs, show p-(i+1)+1 = p-i by omega] at this
      simpa [Dynkin.glue, h2.le, Nat.succ_le_of_lt h2] using this
    · have := hg.1 (i-p) (by omega)
      have e : Dynkin.glue f g p i = g (i-p) := by
        unfold Dynkin.glue
        split_ifs with h3
        · rw [show p-i = 0 by omega, show i-p = 0 by omega, h0]
        · rfl
      rw [e]
      simpa [Dynkin.glue, show ¬ i+1 ≤ p by omega, show i+1-p = i-p+1 by omega] using this
  · intro i hi
    rcases Nat.lt_or_ge (i+1) p with h2 | h2
    · have := hf.2 (p-(i+2)) (by omega)
      rw [show p-(i+2)+2 = p-i by omega] at this
      simpa [Dynkin.glue, show i ≤ p by omega, show i+2 ≤ p by omega] using this.symm
    · rcases Nat.lt_or_ge i p with h3 | h3
      · obtain rfl : p = i+1 := by omega
        simpa [Dynkin.glue] using h1 (by omega) (by omega)
      · have := hg.2 (i-p) (by omega)
        have e : Dynkin.glue f g p i = g (i-p) := by
          unfold Dynkin.glue
          split_ifs with h3
          · rw [show p-i = 0 by omega, show i-p = 0 by omega, h0]
          · rfl
        rw [e]
        simpa [Dynkin.glue, show ¬ i+2 ≤ p by omega, show i+2-p = i-p+2 by omega] using this

/-- A vertex with three different neighbours. -/
def Branch (m : V → V → ℕ) (x : V) (a : Fin 3 → V) : Prop :=
  Function.Injective a ∧ ∀ i, m x (a i) ≠ 0

/-- If the neighbours of the vertices of a part all belong to the part, and by the edges of `m'`,
then the part is the whole graph. -/
lemma iso_of_closed {V' : Type*} {m' : V' → V' → ℕ} (h1 : ∀ i j, m i j ≤ 1)
    (h1' : ∀ i j, m' i j ≤ 1) (hc : Conn m) (e : V' → V) (hi : Function.Injective e) (o : V')
    (hm : ∀ i j, m' i j ≠ 0 → m (e i) (e j) ≠ 0)
    (hn : ∀ i w, m (e i) w ≠ 0 → ∃ j, m' i j ≠ 0 ∧ w = e j) : IsIso m' m := by
  have hsur : Function.Surjective e := by
    intro w
    induction hc (e o) w with
    | refl => exact ⟨o, rfl⟩
    | tail _ h ih =>
      obtain ⟨i, rfl⟩ := ih
      obtain ⟨j, -, hj⟩ := hn i _ h
      exact ⟨j, hj.symm⟩
  refine ⟨Equiv.ofBijective e ⟨hi, hsur⟩, fun i j => ?_⟩
  change m (e i) (e j) = m' i j
  have a := h1 (e i) (e j)
  have b := h1' i j
  have c := hm i j
  by_cases h : m (e i) (e j) = 0
  · by_contra h'
    exact c (by omega) h
  · obtain ⟨k, hk, hk'⟩ := hn i _ h
    rw [← hi hk'] at hk
    omega

/-- The path between two vertices. -/
lemma exists_walk (hc : Conn m) (x y : V) :
    ∃ f L, NB m f L ∧ f 0 = x ∧ f L = y := by
  induction hc x y with
  | refl => exact ⟨fun _ => x, 0, ⟨by simp, by simp⟩, rfl, rfl⟩
  | @tail b c _ h ih =>
    obtain ⟨f, L, hf, h0, hL⟩ := ih
    by_cases h1 : 1 ≤ L ∧ c = f (L-1)
    · exact ⟨f, L-1, ⟨fun i hi => hf.1 i (by omega), fun i hi => hf.2 i (by omega)⟩, h0, h1.2.symm⟩
    · refine ⟨snoc f L c, L+1, hf.snoc (by rwa [hL]) (fun a b => h1 ⟨a, b⟩), ?_, ?_⟩
      · simp [snoc, h0]
      · simp [snoc]

section tree
variable [Fintype V] (hs : ∀ i j, m i j = m j i) (hz : ∀ i, m i i = 0)
  (hA : ∀ n, 1 ≤ n → ¬ Contains (cyc n) m)
include hs hz hA

lemma NB.le_card {f : ℕ → V} {L : ℕ} (h : NB m f L) : L < Fintype.card V := by
  have := Fintype.card_le_of_injective (fun i : Fin (L+1) => f i.val)
    (fun i j hij => Fin.ext (h.inj hs hz hA _ _ (by omega) (by omega) hij))
  simpa using this

omit [Fintype V] in
lemma single (i j : V) : m i j ≤ 1 := by
  by_contra h
  have hne : i ≠ j := by rintro rfl; rw [hz] at h; omega
  have hh := hs i j
  refine hA 1 le_rfl ⟨![i,j], ?_, ?_⟩
  · intro a b; fin_cases a <;> fin_cases b <;> simp [hne, hne.symm]
  · intro a b; fin_cases a <;> fin_cases b <;> simp [cyc, Next, hz] <;> omega

/-- A maximal path that begins with the edge from `z` to `a`. -/
lemma exists_arm (z a : V) (h : m z a ≠ 0) : ∃ f L, NB m f (L+1) ∧ f 0 = z ∧ f 1 = a ∧
    ∀ w, m (f (L+1)) w ≠ 0 → w = f L := by
  classical
  let P : ℕ → Prop := fun L => ∃ f, NB m f (L+1) ∧ f 0 = z ∧ f 1 = a
  have h0 : P 0 := ⟨fun i => if i = 0 then z else a, ⟨by
    intro i hi; obtain rfl : i = 0 := by omega
    simpa using h, fun i hi => by omega⟩, by simp, by simp⟩
  have hP := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card V)) h0
  obtain ⟨f, hf, f0, f1⟩ := hP
  refine ⟨f, _, hf, f0, f1, fun w hw => ?_⟩
  by_contra hne
  have h2 := hf.snoc hw (fun _ => by simpa using hne)
  have h3 : P (Nat.findGreatest P (Fintype.card V) + 1) :=
    ⟨_, h2, by simpa [snoc] using f0, by simpa [snoc] using f1⟩
  have := Nat.le_findGreatest (P := P) (h2.le_card hs hz hA |>.le.trans' (by omega)) h3
  omega

omit [Fintype V] in
/-- The neighbours of the vertices of an arm. -/
lemma arm_nbr {f : ℕ → V} {L : ℕ} (hf : NB m f (L+1))
    (he : ∀ w, m (f (L+1)) w ≠ 0 → w = f L)
    (hb : ∀ x, x ≠ f 0 → ∀ a, ¬ Branch m x a) (k : ℕ) (hk : k ≤ L) (w : V)
    (hw : m (f (k+1)) w ≠ 0) : w = f k ∨ (k + 1 ≤ L ∧ w = f (k+2)) := by
  rcases Nat.lt_or_ge k L with h | h
  swap
  · obtain rfl : k = L := by omega
    exact Or.inl (he w hw)
  by_contra hcon
  push Not at hcon
  have hne : f (k+1) ≠ f 0 := fun e => by
    have := hf.inj hs hz hA _ _ (by omega) (by omega) e; omega
  refine hb _ hne ![f k, f (k+2), w] ⟨?_, ?_⟩
  · have h1 := hf.2 k (by omega)
    have h2 := hcon.1
    have h3 := hcon.2 (by omega)
    intro a b; fin_cases a <;> fin_cases b <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
  · intro a
    fin_cases a
    · simpa [hs] using hf.1 k (by omega)
    · exact hf.1 (k+1) (by omega)
    · exact hw

/-- Without a vertex with three neighbours the graph is a path. -/
lemma isPath [Nonempty V] (hc : Conn m) (hb : ∀ x a, ¬ Branch m x a) :
    ∃ n, IsIso (path (n+1)) m := by
  classical
  let P : ℕ → Prop := fun L => ∃ f, NB m f L
  have h0 : P 0 := ⟨fun _ => Classical.arbitrary V, by simp, by simp⟩
  obtain ⟨f, hf⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card V)) h0
  have hmax : ∀ g, ¬ NB m g (Nat.findGreatest P (Fintype.card V) + 1) := fun g hg => by
    have := Nat.le_findGreatest (P := P) (hg.le_card hs hz hA).le ⟨g, hg⟩
    omega
  generalize Nat.findGreatest P (Fintype.card V) = L at hf hmax
  refine ⟨L, iso_of_closed (single hs hz hA) (fun i j => by unfold path; split_ifs <;> omega) hc
    (fun i : Fin (L+1) => f i.val)
    (fun i j hij => Fin.ext (hf.inj hs hz hA _ _ (by omega) (by omega) hij)) 0 ?_ ?_⟩
  · intro i j hij
    unfold path at hij
    split_ifs at hij with h
    · rcases h with h | h
      · rw [← h]; exact hf.1 _ (by omega)
      · rw [← h, hs]; exact hf.1 _ (by omega)
    · exact absurd rfl hij
  · intro i w hw
    by_contra hcon
    push Not at hcon
    have hl : 1 ≤ i.val → w ≠ f (i.val-1) := fun h =>
      hcon ⟨i.val-1, by omega⟩ (by simp [path]; omega)
    have hr : i.val + 1 ≤ L → w ≠ f (i.val+1) := fun h =>
      hcon ⟨i.val+1, by omega⟩ (by simp [path])
    by_cases hi0 : i.val = 0
    · rw [hi0] at hw hr
      exact hmax _ (hf.cons hs hw hr)
    by_cases hiL : i.val = L
    · rw [hiL] at hw hl
      exact hmax _ (hf.snoc hw hl)
    have hl := hl (by omega)
    have hr := hr (by omega)
    have h3 := hf.2 (i.val-1) (by omega)
    rw [show i.val-1+2 = i.val+1 by omega] at h3
    refine hb (f i.val) ![f (i.val-1), f (i.val+1), w] ⟨?_, ?_⟩
    · intro a b; fin_cases a <;> fin_cases b <;> simp [hl, hr, h3, hl.symm, hr.symm, h3.symm]
    · intro a
      fin_cases a
      · have := hf.1 (i.val-1) (by omega)
        rw [hs, show i.val-1+1 = i.val by omega] at this
        exact this
      · exact hf.1 i.val (by omega)
      · exact hw

/-- With exactly one vertex with three neighbours, and not more than three, the graph consists of
three paths with a common end. -/
lemma isStar (hc : Conn m) (z : V) (a : Fin 3 → V) (ha : Branch m z a)
    (hz3 : ∀ w, m z w ≠ 0 → ∃ i, w = a i) (hb : ∀ x, x ≠ z → ∀ a, ¬ Branch m x a) :
    ∃ l : Fin 3 → ℕ, IsIso (arms (fun i => l i + 1)) m := by
  choose f L hf f0 f1 he using fun i => exists_arm hs hz hA z (a i) (ha.2 i)
  have hinj : ∀ i j k l, k ≤ L i → l ≤ L j → f i (k+1) = f j (l+1) → i = j ∧ k = l := by
    intro i j k l hk hl h
    by_cases hij : i = j
    · subst hij
      have := (hf i).inj hs hz hA _ _ (by omega) (by omega) h
      exact ⟨rfl, by omega⟩
    · exfalso
      have g := (hf i).glue hs (hf j) (by rw [f0, f0])
        (fun _ _ e => hij (ha.1 (by rwa [f1, f1] at e)))
      have := g.inj hs hz hA (L i + 1 - (k+1)) (L i + 1 + (l+1)) (by omega) (by omega) (by
        simp only [glue, show L i + 1 - (k+1) ≤ L i + 1 by omega, ite_true,
          show ¬ (L i + 1 + (l+1) ≤ L i + 1) by omega, ite_false]
        rw [show L i + 1 - (L i + 1 - (k+1)) = k+1 by omega,
          show L i + 1 + (l+1) - (L i + 1) = l+1 by omega, h])
      omega
  have hz' : ∀ i k, k ≤ L i → f i (k+1) ≠ z := fun i k hk e => by
    have := (hf i).inj hs hz hA (k+1) 0 (by omega) (by omega) (by rw [e, f0])
    omega
  let e : Option (Σ i, Fin (L i + 1)) → V := fun o => o.elim z (fun p => f p.1 (p.2.val+1))
  refine ⟨L, iso_of_closed (single hs hz hA) ?_ hc e ?_ none ?_ ?_⟩
  · rintro (_ | i) (_ | j) <;> simp only [arms] <;> (try split_ifs) <;> omega
  · rintro (_ | ⟨i, k⟩) (_ | ⟨j, l⟩) h
    · rfl
    · exact absurd h.symm (hz' j l (by omega))
    · exact absurd h (hz' i k (by omega))
    · obtain ⟨rfl, h2⟩ := hinj i j k l (by omega) (by omega) h
      obtain rfl := Fin.ext h2
      rfl
  · rintro (_ | ⟨i, k⟩) (_ | ⟨j, l⟩) h
    · exact absurd rfl h
    · have h2 : l.val = 0 := by simpa [arms] using h
      change m z (f j (l.val+1)) ≠ 0
      rw [h2, f1]; exact ha.2 j
    · have h2 : k.val = 0 := by simpa [arms] using h
      change m (f i (k.val+1)) z ≠ 0
      rw [h2, f1, hs]; exact ha.2 i
    · have h2 : i = j ∧ (k.val+1 = l.val ∨ l.val+1 = k.val) := by simpa [arms, or_iff_not_imp_left] using h
      obtain ⟨rfl, h2⟩ := h2
      change m (f i (k.val+1)) (f i (l.val+1)) ≠ 0
      rcases h2 with h2 | h2
      · rw [← h2]; exact (hf i).1 _ (by omega)
      · rw [← h2, hs]; exact (hf i).1 _ (by omega)
  · rintro (_ | ⟨i, k⟩) w hw
    · obtain ⟨i, rfl⟩ := hz3 w hw
      exact ⟨some ⟨i, 0⟩, by simp [arms], (f1 i).symm⟩
    · rcases arm_nbr hs hz hA (hf i) (he i) (by rw [f0]; exact hb) k (by omega) w hw with h | h
      · rcases Nat.eq_zero_or_pos k.val with h3 | h3
        · exact ⟨none, by simp [arms, h3], by rw [h, h3, f0]; rfl⟩
        · refine ⟨some ⟨i, ⟨k.val-1, by omega⟩⟩, by simp [arms]; omega, ?_⟩
          change w = f i (k.val-1+1)
          rw [h, show k.val-1+1 = k.val by omega]
      · exact ⟨some ⟨i, ⟨k.val+1, by omega⟩⟩, by simp [arms], h.2⟩

omit [Fintype V] in
/-- Two vertices with three neighbours and the path between them. -/
lemma contains_dt (hc : Conn m) (x y : V) (hxy : x ≠ y) (a b : Fin 3 → V) (ha : Branch m x a)
    (hb : Branch m y b) : ∃ k, Contains (dt k) m := by
  obtain ⟨f, L, hf, rfl, rfl⟩ := exists_walk hc x y
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · exact absurd (by rw [h]) hxy
    · exact h
  have two : ∀ (a : Fin 3 → V) (_ : Function.Injective a) (w : V),
      ∃ s : Fin 2 → Fin 3, Function.Injective s ∧ ∀ i, a (s i) ≠ w := by
    intro a ha w
    by_cases h0 : a 0 = w
    · exact ⟨![1,2], by decide, fun i => by
        rw [← h0]; intro e; have := ha e; revert this; fin_cases i <;> decide⟩
    · by_cases h1 : a 1 = w
      · exact ⟨![0,2], by decide, fun i => by
          rw [← h1]; intro e; have := ha e; revert this; fin_cases i <;> decide⟩
      · exact ⟨![0,1], by decide, fun i => by fin_cases i <;> assumption⟩
  obtain ⟨s, hs1, hs2⟩ := two a ha.1 (f 1)
  obtain ⟨t, ht1, ht2⟩ := two b hb.1 (f (L-1))
  have N : ∀ i j, NB m (snoc (cons (a (s i)) f) (L+1) (b (t j))) (L+2) := fun i j =>
    (hf.cons hs (ha.2 _) (fun _ => hs2 i)).snoc (hb.2 _) (fun _ => by
      obtain ⟨K, rfl⟩ : ∃ K, L = K+1 := ⟨L-1, by omega⟩
      exact ht2 j)
  have e1 : ∀ i j k, k ≤ L → snoc (cons (a (s i)) f) (L+1) (b (t j)) (k+1) = f k := by
    intro i j k hk; simp [snoc, hk, cons]
  have e0 : ∀ i j, snoc (cons (a (s i)) f) (L+1) (b (t j)) 0 = a (s i) := by
    intro i j; simp [snoc, cons]
  have e2 : ∀ i j, snoc (cons (a (s i)) f) (L+1) (b (t j)) (L+2) = b (t j) := by
    intro i j; simp [snoc]
  have I := fun i j => (N i j).inj hs hz hA
  have d1 : ∀ i k, k ≤ L → a (s i) ≠ f k := fun i k hk e => by
    have := I i 0 0 (k+1) (by omega) (by omega) (by rw [e0, e1 _ _ _ hk, e]); omega
  have d2 : ∀ j k, k ≤ L → b (t j) ≠ f k := fun j k hk e => by
    have := I 0 j (L+2) (k+1) (by omega) (by omega) (by rw [e2, e1 _ _ _ hk, e]); omega
  have d3 : ∀ i j, a (s i) ≠ b (t j) := fun i j e => by
    have := I i j 0 (L+2) (by omega) (by omega) (by rw [e0, e2, e]); omega
  refine ⟨L, Sum.elim (fun k => f k.val) (Sum.elim (fun i => a (s i)) (fun i => b (t i))), ?_, ?_⟩
  · rintro (i | i | i) (j | j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [Fin.ext (hf.inj hs hz hA _ _ (by omega) (by omega) h)]
    · exact absurd h.symm (d1 _ _ (by omega))
    · exact absurd h.symm (d2 _ _ (by omega))
    · exact absurd h (d1 _ _ (by omega))
    · rw [hs1 (ha.1 h)]
    · exact absurd h (d3 _ _)
    · exact absurd h (d2 _ _ (by omega))
    · exact absurd h.symm (d3 _ _)
    · rw [ht1 (hb.1 h)]
  · have p1 : ∀ i, 1 ≤ m (f 0) (a (s i)) := fun i => Nat.one_le_iff_ne_zero.mpr (ha.2 _)
    have p2 : ∀ i, 1 ≤ m (f L) (b (t i)) := fun i => Nat.one_le_iff_ne_zero.mpr (hb.2 _)
    rintro (i | i | i) (j | j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, dt, zero_le]
    · unfold path
      split_ifs with h
      · rcases h with h | h
        · rw [← h]; exact Nat.one_le_iff_ne_zero.mpr (hf.1 _ (by omega))
        · rw [← h, hs]; exact Nat.one_le_iff_ne_zero.mpr (hf.1 _ (by omega))
      · omega
    · split_ifs with h
      · rw [h]; exact p1 _
      · omega
    · split_ifs with h
      · rw [h]; exact p2 _
      · omega
    · split_ifs with h
      · rw [h, hs]; exact p1 _
      · omega
    · split_ifs with h
      · rw [h, hs]; exact p2 _
      · omega

omit [Fintype V] hA in
/-- A vertex with four neighbours. -/
lemma contains_dt_zero (x : V) (a : Fin 4 → V) (ha : Function.Injective a)
    (h : ∀ i, m x (a i) ≠ 0) : Contains (dt 0) m := by
  have hx : ∀ i, a i ≠ x := fun i e => h i (by rw [e, hz])
  have p : ∀ i, 1 ≤ m x (a i) := fun i => Nat.one_le_iff_ne_zero.mpr (h _)
  refine ⟨Sum.elim (fun _ => x) (Sum.elim (fun i => a (i.castLE (by omega)))
    (fun i => a (i.natAdd 2))), ?_, ?_⟩
  · rintro (i | i | i) (j | j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [Fin.ext (a := i) (b := j) (by omega)]
    · exact absurd h.symm (hx _)
    · exact absurd h.symm (hx _)
    · exact absurd h (hx _)
    · have := congrArg Fin.val (ha h)
      rw [Fin.ext (a := i) (b := j) (by simpa using this)]
    · have := congrArg Fin.val (ha h)
      simp at this; omega
    · exact absurd h (hx _)
    · have := congrArg Fin.val (ha h)
      simp at this; omega
    · have := congrArg Fin.val (ha h)
      rw [Fin.ext (a := i) (b := j) (by simpa using this)]
  · rintro (i | i | i) (j | j | j) <;>
      simp only [Sum.elim_inl, Sum.elim_inr, dt, zero_le]
    · have : i = j := Fin.ext (by omega)
      simp [path, this]
    · split_ifs <;> [exact p _; omega]
    · split_ifs <;> [exact p _; omega]
    · split_ifs <;> [(rw [hs]; exact p _); omega]
    · split_ifs <;> [(rw [hs]; exact p _); omega]

end tree

end Arche.Lessons.RootSystems.Dynkin
