import Mathlib.Tactic
import TauCeti.ModelTheory.SetTheory.Rank

/-! Tools for a transitive set `M` in which the axioms of ZF are true: predicates that are given
by a formula in `M`, separation and replacement in `M`, and the stages of `M`.

The language, the theories `Theory.zf` and `Theory.zfc` and the structure of a set with the
relation `∈` are those of TauCeti. -/

namespace Arche.Lessons.ModelsOfSetTheory

open ZFSet FirstOrder Language Structure

universe u

variable {M : ZFSet.{u}} {A : Set M} {α β : Type*}

/-- The predicate `p` is given in the structure `(M, ∈)` by a formula with parameters in `A`. -/
def Dfb (A : Set M) (p : (α → M) → Prop) : Prop := A.Definable Language.set {v | p v}

/-- The function `f` with values in `M` is given by a formula with parameters in `A`. -/
abbrev DfbF (A : Set M) (f : (α → M) → M) : Prop := A.DefinableFun Language.set f

namespace Dfb

variable {p q : (α → M) → Prop} {f g h : (α → M) → M}

lemma congr (hp : Dfb A p) (e : ∀ v, q v ↔ p v) : Dfb A q := by
  have : q = p := funext fun v ↦ propext (e v)
  exact this ▸ hp

lemma mono {B : Set M} (hp : Dfb A p) (h : A ⊆ B) : Dfb B p := Set.Definable.mono hp h

lemma and (hp : Dfb A p) (hq : Dfb A q) : Dfb A fun v ↦ p v ∧ q v := Set.Definable.inter hp hq

lemma or (hp : Dfb A p) (hq : Dfb A q) : Dfb A fun v ↦ p v ∨ q v := Set.Definable.union hp hq

lemma not (hp : Dfb A p) : Dfb A fun v ↦ ¬ p v := Set.Definable.compl hp

lemma imp (hp : Dfb A p) (hq : Dfb A q) : Dfb A fun v ↦ p v → q v := Set.Definable.ofPred_imp hp hq

lemma iff (hp : Dfb A p) (hq : Dfb A q) : Dfb A fun v ↦ (p v ↔ q v) :=
  Set.Definable.ofPred_iff hp hq

lemma const (P : Prop) : Dfb A fun _ : α → M ↦ P := by
  by_cases h : P
  · exact (Set.definable_univ (A := A) (L := Language.set) (α := α)).mono subset_rfl |>
      fun k ↦ congr (p := fun _ ↦ True) k fun _ ↦ iff_true_intro h
  · exact congr (p := fun _ ↦ False) (Set.definable_empty (A := A) (L := Language.set) (α := α))
      fun _ ↦ iff_false_intro h

lemma ex {p : (α → M) → M → Prop}
    (h : Dfb A fun w : α ⊕ Unit → M ↦ p (fun i ↦ w (Sum.inl i)) (w (Sum.inr ()))) :
    Dfb A fun v ↦ ∃ x, p v x := Set.Definable.ofPred_exists h

lemma all {p : (α → M) → M → Prop}
    (h : Dfb A fun w : α ⊕ Unit → M ↦ p (fun i ↦ w (Sum.inl i)) (w (Sum.inr ()))) :
    Dfb A fun v ↦ ∀ x, p v x := Set.Definable.ofPred_forall h

/-- Definable functions may be inserted into a definable predicate. -/
lemma comp {n : ℕ} {p : (Fin n → M) → Prop} (hp : Dfb A p) (F : (α → M) → Fin n → M)
    (hF : ∀ i, DfbF A fun v ↦ F v i) : Dfb A fun v ↦ p (F v) :=
  Set.Definable.preimage_map (F := F) hF hp

lemma comp₁ {p : M → Prop} (hp : Dfb A fun v : Fin 1 → M ↦ p (v 0)) (hf : DfbF A f) :
    Dfb A fun v ↦ p (f v) :=
  hp.comp (fun v ↦ ![f v]) fun i ↦ by fin_cases i; exact hf

lemma comp₂ {p : M → M → Prop} (hp : Dfb A fun v : Fin 2 → M ↦ p (v 0) (v 1)) (hf : DfbF A f)
    (hg : DfbF A g) : Dfb A fun v ↦ p (f v) (g v) :=
  hp.comp (fun v ↦ ![f v, g v]) fun i ↦ by fin_cases i <;> assumption

lemma comp₃ {p : M → M → M → Prop} (hp : Dfb A fun v : Fin 3 → M ↦ p (v 0) (v 1) (v 2))
    (hf : DfbF A f) (hg : DfbF A g) (hh : DfbF A h) : Dfb A fun v ↦ p (f v) (g v) (h v) :=
  hp.comp (fun v ↦ ![f v, g v, h v]) fun i ↦ by fin_cases i <;> assumption

lemma mem (hf : DfbF A f) (hg : DfbF A g) : Dfb A fun v ↦ (f v).1 ∈ (g v).1 :=
  comp₂ (p := fun x y ↦ x.1 ∈ y.1) (definable_mem A 0 1) hf hg

lemma eq (hf : DfbF A f) (hg : DfbF A g) : Dfb A fun v ↦ f v = g v :=
  Set.DefinableFun.ofPred_eq hf hg

end Dfb

/-- A predicate of two places that defines a function gives a definable function. -/
lemma DfbF.of_graph {f : (α → M) → M} (h : Dfb A fun w : Option α → M ↦
    f (fun i ↦ w (some i)) = w none) : DfbF A f := h

lemma DfbF.proj (i : α) : DfbF A fun v : α → M ↦ v i := Set.DefinableFun.proj _

lemma DfbF.const {a : M} (h : a ∈ A) : DfbF A fun _ : α → M ↦ a := definableFun_const _ _ h

/-! ### Separation, replacement and pairs in `M` -/

section
variable [Fact M.IsTransitive] [M ⊨ Theory.zf]

omit [M ⊨ Theory.zf] in
lemma tr : M.IsTransitive := Fact.out

/-- An element of an element of `M`, as an element of `M`. -/
def el {x : ZFSet.{u}} {y : M} (h : x ∈ y.1) : M := ⟨x, tr.mem_trans h y.2⟩

omit [M ⊨ Theory.zf] in
lemma ext_iff' {x y : M} : x = y ↔ ∀ z : M, z.1 ∈ x.1 ↔ z.1 ∈ y.1 := by
  refine ⟨fun h z ↦ by rw [h], fun h ↦ Subtype.ext (ZFSet.ext fun z ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩)⟩
  · exact (h (el k)).1 k
  · exact (h (el k)).2 k

omit [Fact M.IsTransitive] in
/-- Separation in `M`. -/
lemma separate {p : M → Prop} (hp : Dfb Set.univ fun v : Fin 1 → M ↦ p (v 0)) (z : M) :
    ∃ s : M, ∀ x : M, x.1 ∈ s.1 ↔ x.1 ∈ z.1 ∧ p x := by
  obtain ⟨B, -, hB⟩ := Set.definable_iff_finitely_definable.1 hp
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hB
  obtain ⟨s, hs⟩ := (set.realize_separation φ).1 (set.realize_separation_of_model_zf φ)
    Subtype.val z
  refine ⟨s, fun x ↦ (hs x).trans (and_congr_right fun _ ↦ ?_)⟩
  simpa using (Set.ext_iff.1 hφ ![x]).symm

omit [Fact M.IsTransitive] in
/-- Replacement in `M`. -/
lemma replace {R : M → M → Prop} (hR : Dfb Set.univ fun v : Fin 2 → M ↦ R (v 0) (v 1)) (z : M)
    (h : ∀ x : M, x.1 ∈ z.1 → ∃! y, R x y) :
    ∃ s : M, ∀ x : M, x.1 ∈ z.1 → ∃ y : M, y.1 ∈ s.1 ∧ R x y := by
  obtain ⟨B, -, hB⟩ := Set.definable_iff_finitely_definable.1 hR
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hB
  have hφ' (x y : M) : φ.Realize (Sum.elim Subtype.val ![x, y]) ↔ R x y := by
    simpa using (Set.ext_iff.1 hφ ![x, y]).symm
  obtain ⟨s, hs⟩ := (set.realize_replacement φ).1 (set.realize_replacement_of_model_zf φ)
    Subtype.val z fun x hx ↦ by simpa only [hφ'] using h x hx
  exact ⟨s, fun x hx ↦ by simpa only [hφ', relMap_mem_coe] using! hs x hx⟩

/-- The ordered pair in `M`. -/
def pr (x y : M) : M := ⟨pair x.1 y.1, tr.pair_mem x.2 y.2⟩

@[simp] lemma pr_val (x y : M) : (pr x y).1 = pair x.1 y.1 := rfl

lemma pr_inj {x y x' y' : M} : pr x y = pr x' y' ↔ x = x' ∧ y = y' := by
  rw [Subtype.ext_iff, pr_val, pr_val, pair_inj, Subtype.ext_iff, Subtype.ext_iff]

lemma DfbF.pr {f g : (α → M) → M} (hf : DfbF A f) (hg : DfbF A g) :
    DfbF A fun v ↦ pr (f v) (g v) := by
  refine Set.DefinableFun.comp (f := fun w : Fin 2 → M ↦ ModelsOfSetTheory.pr (w 0) (w 1))
    (g := fun v ↦ ![f v, g v]) (fun i ↦ by fin_cases i <;> assumption) ?_
  refine DfbF.of_graph (Dfb.congr (tr.definable_eq_pair A (some 0) (some 1) none) fun w ↦ ?_)
  rw [eq_comm, Subtype.ext_iff]; rfl

lemma mem_of_pr {x y z : M} (h : (pr x y).1 ∈ z.1) :
    rank x.1 < rank z.1 ∧ rank y.1 < rank z.1 := by
  have h0 := rank_lt_of_mem h
  have h1 : rank ({x.1, y.1} : ZFSet) < rank (pr x y).1 := rank_lt_of_mem (by simp [pair])
  exact ⟨(rank_lt_of_mem (by simp)).trans (h1.trans h0),
    (rank_lt_of_mem (by simp)).trans (h1.trans h0)⟩

omit [M ⊨ Theory.zf] in
/-- The components of a pair that is an element of an element of `M` lie in `M`. -/
lemma comp_mem {x y : ZFSet.{u}} {z : M} (h : pair x y ∈ z.1) : x ∈ M ∧ y ∈ M := by
  have h1 : pair x y ∈ M := tr.mem_trans h z.2
  exact ⟨tr.mem_of_pair_mem_left h1, tr.mem_of_pair_mem_right h1⟩

end

/-- Prove that a predicate is given by a formula, by its form. -/
syntax "dfb" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| dfb) => `(tactic| dfb [True.intro])
  | `(tactic| dfb [$ts,*]) => `(tactic|
      repeat' first
        | with_reducible first $[| refine $ts]*
        | with_reducible exact DfbF.proj _
        | with_reducible refine DfbF.pr ?_ ?_
        | with_reducible exact DfbF.const (by simp)
        | with_reducible refine Dfb.and ?_ ?_
        | with_reducible refine Dfb.or ?_ ?_
        | with_reducible refine Dfb.not ?_
        | with_reducible refine Dfb.iff ?_ ?_
        | (with_reducible refine Dfb.ex ?_); beta_reduce
        | with_reducible refine Dfb.mem ?_ ?_
        | with_reducible refine Dfb.eq ?_ ?_
        | with_reducible refine Dfb.imp ?_ ?_
        | (with_reducible refine Dfb.all ?_); beta_reduce
        | with_reducible exact Dfb.const _)

/-! ### The stages of `M` -/

section
variable [Fact M.IsTransitive] [M ⊨ Theory.zf]

/-- The rank of `x`, as an ordinal in `M`. -/
noncomputable def rk (x : M) : M := ⟨(rank x.1).toZFSet, tr.toZFSet_rank_mem x.2⟩

lemma rk_mem {x y : M} : (rk x).1 ∈ (rk y).1 ↔ rank x.1 < rank y.1 :=
  Ordinal.toZFSet_mem_toZFSet_iff

lemma DfbF.rk {f : (α → M) → M} (hf : DfbF Set.univ f) : DfbF Set.univ fun v ↦ rk (f v) := by
  refine Set.DefinableFun.comp (f := fun w : Fin 1 → M ↦ ModelsOfSetTheory.rk (w 0))
    (g := fun v ↦ ![f v]) (fun i ↦ by fin_cases i; exact hf) ?_
  refine DfbF.of_graph (Dfb.congr (Set.Definable.preimage_comp ![some 0, none]
    (tr.definable_eq_toZFSet_rank (M := M))) fun w ↦ ?_)
  rw [eq_comm, Subtype.ext_iff]; rfl

lemma dfb_rank {f g : (α → M) → M} (hf : DfbF Set.univ f) (hg : DfbF Set.univ g) :
    Dfb Set.univ fun v ↦ rank (f v).1 < rank (g v).1 :=
  Dfb.congr (Dfb.mem hf.rk hg.rk) fun _ ↦ rk_mem.symm

omit [Fact M.IsTransitive] in
/-- Every power set in `M`. -/
lemma power (z : M) : ∃ s : M, ∀ x : M, x.1 ∈ s.1 ↔ ∀ w : M, w.1 ∈ x.1 → w.1 ∈ z.1 := by
  obtain ⟨y, hy⟩ := set.realize_powerSet.1 (set.realize_powerSet_of_model_zf (M := M)) z
  obtain ⟨s, hs⟩ := separate (p := fun x ↦ ∀ w : M, w.1 ∈ x.1 → w.1 ∈ z.1) (by dfb) y
  exact ⟨s, fun x ↦ (hs x).trans ⟨fun h ↦ h.2, fun h ↦ ⟨hy x h, h⟩⟩⟩

/-- For every `y ∈ M` the elements of `M` with a smaller rank than `y` form a set in `M`. This
uses power sets and replacement in `M`. -/
lemma stage (y : M) : ∃ s : M, ∀ x : M, x.1 ∈ s.1 ↔ rank x.1 < rank y.1 := by
  obtain ⟨y, hy⟩ := y
  induction y using ZFSet.inductionOn with
  | h y ih =>
    obtain ⟨b, hb⟩ := replace (R := fun z s : M ↦ ∀ x : M, x.1 ∈ s.1 ↔ rank x.1 < rank z.1)
      (by dfb [dfb_rank ?_ ?_]) ⟨y, hy⟩ fun z hz ↦ by
        obtain ⟨s, hs⟩ := ih z.1 hz z.2
        exact ⟨s, hs, fun t ht ↦ ext_iff'.2 fun x ↦ (ht x).trans (hs x).symm⟩
    obtain ⟨s, hs⟩ := power ⟨⋃₀ b.1, tr.sUnion_mem b.2⟩
    obtain ⟨t, ht⟩ := separate (p := fun x ↦ rank x.1 < rank (⟨y, hy⟩ : M).1)
      (by dfb [dfb_rank ?_ ?_]) s
    refine ⟨t, fun x ↦ (ht x).trans ⟨fun h ↦ h.2, fun h ↦ ⟨(hs x).2 fun w hw ↦ ?_, h⟩⟩⟩
    obtain ⟨z, hz, hxz⟩ := lt_rank_iff.1 h
    obtain ⟨c, hc, hcz⟩ := hb (el (y := ⟨y, hy⟩) hz) hz
    exact mem_sUnion.2 ⟨c.1, hc, (hcz w).2 ((rank_lt_of_mem hw).trans_le hxz)⟩

/-- A definable part of `M` whose elements have bounded rank is a set in `M`. -/
lemma collect {p : M → Prop} (hp : Dfb Set.univ fun v : Fin 1 → M ↦ p (v 0)) (y : M)
    (h : ∀ x, p x → rank x.1 < rank y.1) : ∃ s : M, ∀ x : M, x.1 ∈ s.1 ↔ p x := by
  obtain ⟨z, hz⟩ := stage y
  obtain ⟨s, hs⟩ := separate hp z
  exact ⟨s, fun x ↦ (hs x).trans ⟨fun h ↦ h.2, fun k ↦ ⟨(hz x).2 (h x k), k⟩⟩⟩

lemma rank_pr (x y : M) : rank (pr x y).1 = Order.succ (Order.succ (max (rank x.1) (rank y.1))) := by
  simp only [pr_val, pair, rank_pair, rank_singleton, ← Order.succ_max]
  rw [← max_assoc, max_self]

/-- The pairs with components in two stages have bounded rank. -/
lemma pr_rank {x y a b : M} (hx : rank x.1 ≤ rank a.1) (hy : rank y.1 ≤ rank b.1) :
    rank (pr x y).1 < rank (pr (pr a b) a).1 := by
  have h : rank (pr x y).1 ≤ rank (pr a b).1 := by
    rw [rank_pr, rank_pr]
    exact Order.succ_le_succ (Order.succ_le_succ (max_le_max hx hy))
  refine h.trans_lt ?_
  rw [rank_pr (pr a b)]
  exact (le_max_left _ _).trans_lt ((Order.lt_succ _).trans (Order.lt_succ _))

/-! ### Zero, successor and walks along the natural numbers -/

lemma exists_zero : ∃ z : M, z.1 = ∅ := by
  obtain ⟨z, hz⟩ := set.realize_emptySet.1 (Theory.realize_sentence_of_mem (M := M) Theory.zf
    (φ := set.emptySet) (by simp))
  exact ⟨z, (eq_empty _).2 fun y hy ↦ hz (el hy) hy⟩

/-- The empty set in `M`. -/
noncomputable def zero : M := exists_zero.choose

@[simp] lemma zero_val : (zero : M).1 = ∅ := exists_zero.choose_spec

/-- The set `x ∪ {x}` in `M`. -/
def suc (x : M) : M := ⟨insert x.1 x.1, tr.insert_mem x.2 x.2⟩

lemma mem_suc {t x : M} : t.1 ∈ (suc x).1 ↔ t = x ∨ t.1 ∈ x.1 := by
  rw [Subtype.ext_iff]; exact mem_insert_iff

lemma suc_inj {x y : M} (h : suc x = suc y) : x = y := by
  have h1 := mem_suc.1 (h ▸ mem_suc.2 (.inl rfl) : x.1 ∈ (suc y).1)
  have h2 := mem_suc.1 (h ▸ mem_suc.2 (.inl rfl) : y.1 ∈ (suc x).1)
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exact absurd h2 (mem_asymm h1)

lemma suc_ne_zero (x : M) : suc x ≠ zero := fun h ↦
  notMem_empty x.1 (by rw [← zero_val (M := M), ← h]; exact mem_suc.2 (.inl rfl))

lemma DfbF.suc {f : (α → M) → M} (hf : DfbF Set.univ f) : DfbF Set.univ fun v ↦ suc (f v) := by
  refine Set.DefinableFun.comp (f := fun w : Fin 1 → M ↦ ModelsOfSetTheory.suc (w 0))
    (g := fun v ↦ ![f v]) (fun i ↦ by fin_cases i; exact hf) ?_
  refine DfbF.of_graph (Dfb.congr (p := fun w ↦ ∀ t : M, t.1 ∈ (w none).1 ↔
    t = w (some 0) ∨ t.1 ∈ (w (some 0)).1) (by dfb) fun w ↦ ?_)
  rw [eq_comm, ext_iff']
  exact forall_congr' fun t ↦ by rw [mem_suc]

/-- The natural numbers in `M`. -/
noncomputable def num : ℕ → M
  | 0 => zero
  | n + 1 => suc (num n)

/-- `x` is reached from `s` by a walk with `k` steps `S`: a set in `M` of pairs of a number and a
place contains `(k, x)`, and each of its pairs is `(0, s)` or comes from another one by a step. -/
def Walk (S : M → M → Prop) (s k x : M) : Prop :=
  ∃ g : M, (pr k x).1 ∈ g.1 ∧ ∀ k x : M, (pr k x).1 ∈ g.1 → (k = zero ∧ x = s) ∨
    ∃ k' x' : M, (pr k' x').1 ∈ g.1 ∧ k = suc k' ∧ S x' x

lemma walk_iff {S : M → M → Prop} {s k x : M} (f : ℕ → M) (h0 : f 0 = s)
    (hS : ∀ n y, S (f n) y ↔ y = f (n + 1)) : Walk S s k x ↔ ∃ n, k = num n ∧ x = f n := by
  constructor
  · rintro ⟨g, hg, h⟩
    have key : ∀ o : Ordinal.{u}, ∀ k x : M, rank k.1 = o → (pr k x).1 ∈ g.1 →
        ∃ n, k = num n ∧ x = f n := by
      intro o
      induction o using WellFoundedLT.induction with
      | ind o ih =>
        rintro k x rfl hk
        obtain ⟨rfl, rfl⟩ | ⟨k', x', hk', rfl, hx⟩ := h k x hk
        · exact ⟨0, rfl, h0.symm⟩
        · obtain ⟨n, rfl, rfl⟩ := ih _ (rank_lt_of_mem (mem_suc.2 (.inl rfl))) k' x' rfl hk'
          exact ⟨n + 1, rfl, (hS n x).1 hx⟩
    exact key _ k x rfl hg
  · rintro ⟨n, rfl, rfl⟩
    induction n with
    | zero =>
      refine ⟨⟨{(pr zero s).1}, tr.singleton_mem (pr zero s).2⟩, by simp [num, h0], fun k x h ↦ ?_⟩
      exact .inl (pr_inj.1 (Subtype.ext (mem_singleton.1 h)))
    | succ n ih =>
      obtain ⟨g, hg, h⟩ := ih
      let y := pr (num (n + 1)) (f (n + 1))
      refine ⟨⟨insert y.1 g.1, tr.insert_mem y.2 g.2⟩, mem_insert _ _, fun k x h' ↦ ?_⟩
      rcases mem_insert_iff.1 h' with h' | h'
      · obtain ⟨rfl, rfl⟩ := pr_inj.1 (Subtype.ext h')
        exact .inr ⟨num n, f n, mem_insert_of_mem _ hg, rfl, (hS n _).2 rfl⟩
      · rcases h k x h' with h | ⟨k', x', h1, h2⟩
        exacts [.inl h, .inr ⟨k', x', mem_insert_of_mem _ h1, h2⟩]

lemma dfb_Walk {S : M → M → Prop} (hS : Dfb Set.univ fun v : Fin 2 → M ↦ S (v 0) (v 1))
    {f g h : (α → M) → M} (hf : DfbF Set.univ f) (hg : DfbF Set.univ g) (hh : DfbF Set.univ h) :
    Dfb Set.univ fun v ↦ Walk S (f v) (g v) (h v) := by
  refine Dfb.comp₃ (p := Walk S) ?_ hf hg hh
  unfold Walk
  dfb [hS.comp₂ ?_ ?_, DfbF.const (Set.mem_univ zero), DfbF.suc ?_]

end

/-! ### The axiom of choice -/

/-- The formula `(x_a, x_b) ∈ x_r` for three of the bound variables. -/
def pm {n : ℕ} (v : Fin 3 → Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.relabel (k := 0) (fun i ↦ Sum.inr (v i)) set.pairMemFormula

/-- The axiom of choice, "every set can be well-ordered": for every `x` there is a set `r` of pairs
that is irreflexive and transitive, and every nonempty `y ⊆ x` has a least element for `r`. -/
def wellOrdering : Language.set.Sentence :=
  ∀' ∃' ((∀' ∼(pm ![2, 2, 1])) ⊓
    (∀' ∀' ∀' (pm ![2, 3, 1] ⟹ (pm ![3, 4, 1] ⟹ pm ![2, 4, 1]))) ⊓
    ∀' ((∃' mem.boundedFormula₂ &3 &2) ⟹
      ((∀' (mem.boundedFormula₂ &3 &2 ⟹ mem.boundedFormula₂ &3 &0)) ⟹
        ∃' (mem.boundedFormula₂ &3 &2 ⊓
          ∀' (mem.boundedFormula₂ &4 &2 ⟹ (&4 =' &3 ⊔ pm ![3, 4, 1]))))))

lemma realize_wellOrdering (hM : M.IsTransitive) : M ⊨ wellOrdering ↔ ∀ x : M, ∃ r : M,
    ((∀ a : M, pair a.1 a.1 ∉ r.1) ∧
      ∀ a b c : M, pair a.1 b.1 ∈ r.1 → pair b.1 c.1 ∈ r.1 → pair a.1 c.1 ∈ r.1) ∧
    ∀ y : M, (∃ a : M, a.1 ∈ y.1) → (∀ a : M, a.1 ∈ y.1 → a.1 ∈ x.1) →
      ∃ m : M, m.1 ∈ y.1 ∧ ∀ b : M, b.1 ∈ y.1 → b = m ∨ pair m.1 b.1 ∈ r.1 := by
  have h : ∀ {n : ℕ} (v : Fin 3 → Fin n) (e : Empty → M) (xs : Fin n → M),
      (pm v).Realize e xs ↔ pair (xs (v 0)).1 (xs (v 1)).1 ∈ (xs (v 2)).1 := by
    intro n v e xs
    simp [pm, Formula.boundedFormula_realize_relabel, hM.realize_pairMemFormula]
  simp only [wellOrdering, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_sup, h]
  simp [Matrix.empty_eq (default : Fin 0 → M), Fin.snoc]

end Arche.Lessons.ModelsOfSetTheory
