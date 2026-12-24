import Arche.Lessons.ModelsOfSetTheory.Extension

/-! The order `P = Fn(κ × ω, {0, 1})` of the finite functions, for a transitive set `M` in which
the axioms of ZFC are true and `κ ∈ M`: it lies in `M`, and the countable chain condition for it is
true in `M`. -/

namespace Arche.Lessons.ModelsOfSetTheory.CohenOrder

open ZFSet FirstOrder Language Structure Order ForcingTheorem Counting Cardinals

universe u

variable {M : ZFSet.{u}} {α : Type*}

/-- The set `{0, 1}`. -/
def two : ZFSet.{u} := {∅, {∅}}

/-- The set of all triples `((ξ, n), e)` with `ξ ∈ κ`, `n ∈ ω` and `e ∈ {0, 1}`. -/
noncomputable def cells (κ : ZFSet.{u}) : ZFSet.{u} :=
  prod (prod κ Ordinal.omega0.toZFSet) two

/-- The set `Fn(κ × ω, {0, 1})` of the finite functions `p` with `dom p ⊆ κ × ω` and values in
`{0, 1}`. -/
noncomputable def cohen (κ : ZFSet.{u}) : ZFSet.{u} :=
  (powerset (cells κ)).sep fun p ↦ (p : Set ZFSet.{u}).Finite ∧
    ∀ i d e, pair i d ∈ p → pair i e ∈ p → d = e

/-- The order on the conditions: `q ≤ p` if `q` extends `p`. -/
noncomputable def cohenLe (κ : ZFSet.{u}) : ZFSet.{u} :=
  (prod (cohen κ) (cohen κ)).sep fun w ↦ ∃ q p, w = pair q p ∧ p ⊆ q

lemma mem_cohen {κ p : ZFSet.{u}} : p ∈ cohen κ ↔ p ⊆ cells κ ∧ (p : Set ZFSet.{u}).Finite ∧
    ∀ i d e, pair i d ∈ p → pair i e ∈ p → d = e := by
  rw [cohen, mem_sep, mem_powerset]

lemma mem_cohenLe {κ q p : ZFSet.{u}} :
    pair q p ∈ cohenLe κ ↔ q ∈ cohen κ ∧ p ∈ cohen κ ∧ p ⊆ q := by
  rw [cohenLe, mem_sep, pair_mem_prod, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨q, p, rfl, h⟩⟩
  rintro ⟨q', p', e, h⟩
  obtain ⟨rfl, rfl⟩ := pair_inj.1 e
  exact h

lemma mem_cells {κ w : ZFSet.{u}} : w ∈ cells κ ↔
    ∃ ξ ∈ κ, ∃ n ∈ Ordinal.omega0.toZFSet, ∃ e ∈ two, w = pair (pair ξ n) e := by
  rw [cells, mem_prod]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    obtain ⟨ξ, hξ, n, hn, rfl⟩ := mem_prod.1 hi
    exact ⟨ξ, hξ, n, hn, e, he, rfl⟩
  · rintro ⟨ξ, hξ, n, hn, e, he, rfl⟩
    exact ⟨_, pair_mem_prod.2 ⟨hξ, hn⟩, e, he, rfl⟩

/-! ### Finiteness in `M` -/

section
variable [Fact M.IsTransitive] [M ⊨ Theory.zf]

/-- Some set in `M` is a bijection of `k` onto `x`. -/
def SizeIn (x k : M) : Prop := ∃ f : M,
  (∀ y : M, y.1 ∈ x.1 → ∃ m : M, m.1 ∈ k.1 ∧ (pr m y).1 ∈ f.1) ∧
  (∀ m : M, m.1 ∈ k.1 → ∃ y : M, y.1 ∈ x.1 ∧ (pr m y).1 ∈ f.1) ∧
  (∀ m y y' : M, (pr m y).1 ∈ f.1 → (pr m y').1 ∈ f.1 → y = y') ∧
  ∀ m m' y : M, (pr m y).1 ∈ f.1 → (pr m' y).1 ∈ f.1 → m = m'

lemma dfb_SizeIn {f g : (α → M) → M} (hf : DfbF Set.univ f) (hg : DfbF Set.univ g) :
    Dfb Set.univ fun v ↦ SizeIn (f v) (g v) := by
  refine Dfb.comp₂ (M := M) (p := SizeIn) ?_ hf hg
  unfold SizeIn
  dfb

lemma mem_num {m : M} {n : ℕ} : m.1 ∈ (num n : M).1 ↔ ∃ k < n, m = num k := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [num, mem_suc, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      exacts [⟨n, by omega, rfl⟩, ⟨k, by omega, rfl⟩]
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      exacts [.inr ⟨k, h, rfl⟩, .inl rfl]

/-- "Finite" is absolute: a finite set in `M` is counted in `M`, with the right number. -/
lemma sizeIn_iff {x : M} {n : ℕ} : SizeIn x (num n) ↔
    (x.1 : Set ZFSet.{u}).Finite ∧ (x.1 : Set ZFSet.{u}).ncard = n := by
  constructor
  · rintro ⟨f, h1, h2, h3, h4⟩
    choose g hg hg' using fun m : Fin n ↦ h2 (num m) (mem_num.2 ⟨m, m.2, rfl⟩)
    have hinj : Function.Injective fun m ↦ (g m).1 := fun a b e ↦ by
      have e' : g a = g b := Subtype.ext e
      exact Fin.ext (num_inj (h4 _ _ (g a) (hg' a) (e' ▸ hg' b)))
    have hr : (x.1 : Set ZFSet.{u}) = Set.range fun m ↦ (g m).1 := by
      ext y
      constructor
      · intro hy
        obtain ⟨m, hm, h⟩ := h1 (el hy) hy
        obtain ⟨k, hk, rfl⟩ := mem_num.1 hm
        exact ⟨⟨k, hk⟩, congrArg Subtype.val (h3 _ _ _ (hg' ⟨k, hk⟩) h)⟩
      · rintro ⟨m, rfl⟩; exact hg m
    rw [hr]
    exact ⟨Set.finite_range _, by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]⟩
  · rintro ⟨hf, hn⟩
    have key : ∀ s : Set ZFSet.{u}, s.Finite → ∀ x : M, (x.1 : Set ZFSet.{u}) = s →
        SizeIn x (num s.ncard) := by
      intro s hs
      induction s, hs using Set.Finite.induction_on with
      | empty =>
        intro x hx
        have h0 : ∀ y, y ∉ x.1 := fun y hy ↦ by
          have : y ∈ (x.1 : Set ZFSet.{u}) := hy
          rw [hx] at this; exact this
        rw [Set.ncard_empty]
        refine ⟨zero, fun y hy ↦ absurd hy (h0 _), fun m hm ↦ ?_, fun m y y' h ↦ ?_,
          fun m m' y h ↦ ?_⟩
        · rw [num, zero_val] at hm; exact absurd hm (notMem_empty _)
        all_goals rw [zero_val] at h; exact absurd h (notMem_empty _)
      | @insert a s ha hs ih =>
        intro x hx
        have hx' : ∀ y, y ∈ x.1 ↔ y = a ∨ y ∈ s := fun y ↦ by
          change y ∈ (x.1 : Set ZFSet.{u}) ↔ _
          rw [hx, Set.mem_insert_iff]
        have hax : a ∈ x.1 := (hx' a).2 (.inl rfl)
        let a' : M := el hax
        obtain ⟨z, hz⟩ := separate (p := fun y ↦ y ≠ a')
          (by simp only [ne_eq]; dfb [DfbF.const (Set.mem_univ a')]) x
        have hz' : ∀ y : M, y.1 ∈ z.1 ↔ y.1 ∈ s := fun y ↦ by
          rw [hz, hx']
          constructor
          · rintro ⟨h | h, h'⟩
            exacts [absurd (Subtype.ext h) h', h]
          · exact fun h ↦ ⟨.inr h, fun e ↦ ha (by rw [e] at h; exact h)⟩
        obtain ⟨f, h1, h2, h3, h4⟩ := ih z (by
          ext y
          constructor
          · intro hy; exact (hz' (el (y := z) hy)).1 hy
          · intro hy; exact (hz' (el (y := x) ((hx' y).2 (.inr hy)))).2 hy)
        rw [Set.ncard_insert_of_notMem ha hs]
        obtain ⟨f', hf'⟩ := separate (p := fun w ↦ ∃ m y, w = pr m y ∧
          m.1 ∈ (num s.ncard : M).1 ∧ y.1 ∈ z.1) (by dfb [DfbF.const (Set.mem_univ _)]) f
        have hfp : ∀ m y : M, (pr m y).1 ∈ f'.1 ↔ (pr m y).1 ∈ f.1 ∧
            m.1 ∈ (num s.ncard : M).1 ∧ y.1 ∈ z.1 := by
          intro m y
          rw [hf']
          refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨m, y, rfl, h⟩⟩
          rintro ⟨m', y', e, h⟩; obtain ⟨rfl, rfl⟩ := pr_inj.1 e; exact h
        let c := pr (num s.ncard) a'
        let F : M := ⟨insert c.1 f'.1, tr.insert_mem c.2 f'.2⟩
        have hF : ∀ m y : M, (pr m y).1 ∈ F.1 ↔ (m = num s.ncard ∧ y = a') ∨
            (pr m y).1 ∈ f'.1 := by
          intro m y
          rw [show F.1 = insert c.1 f'.1 from rfl, mem_insert_iff, ← Subtype.ext_iff, pr_inj]
        have hnn : (num s.ncard : M).1 ∉ (num s.ncard : M).1 := mem_irrefl _
        have hza : a'.1 ∉ z.1 := fun h ↦ ha ((hz' a').1 h)
        refine ⟨F, fun y hy ↦ ?_, fun m hm ↦ ?_, fun m y y' h h' ↦ ?_, fun m m' y h h' ↦ ?_⟩
        · rcases (hx' y.1).1 hy with h | h
          · exact ⟨num s.ncard, mem_suc.2 (.inl rfl), (hF _ _).2 (.inl ⟨rfl, Subtype.ext h⟩)⟩
          · obtain ⟨m, hm, h'⟩ := h1 y ((hz' y).2 h)
            exact ⟨m, mem_suc.2 (.inr hm),
              (hF _ _).2 (.inr ((hfp _ _).2 ⟨h', hm, (hz' y).2 h⟩))⟩
        · rcases mem_suc.1 hm with rfl | hm
          · exact ⟨a', hax, (hF _ _).2 (.inl ⟨rfl, rfl⟩)⟩
          · obtain ⟨y, hy, h⟩ := h2 m hm
            exact ⟨y, ((hz y).1 hy).1, (hF _ _).2 (.inr ((hfp _ _).2 ⟨h, hm, hy⟩))⟩
        · rcases (hF _ _).1 h with ⟨rfl, rfl⟩ | h <;> rcases (hF _ _).1 h' with ⟨e, rfl⟩ | h'
          · rfl
          · exact absurd ((hfp _ _).1 h').2.1 hnn
          · exact absurd (e ▸ ((hfp _ _).1 h).2.1) hnn
          · exact h3 m y y' ((hfp _ _).1 h).1 ((hfp _ _).1 h').1
        · rcases (hF _ _).1 h with ⟨rfl, rfl⟩ | h <;> rcases (hF _ _).1 h' with ⟨rfl, e⟩ | h'
          · rfl
          · exact absurd ((hfp _ _).1 h').2.2 hza
          · exact absurd (e ▸ ((hfp _ _).1 h).2.2) hza
          · exact h4 m m' y ((hfp _ _).1 h).1 ((hfp _ _).1 h').1
    exact hn ▸ key _ hf x rfl

/-- `x` is finite. -/
def FinIn (x : M) : Prop := ∃ k : M, k.1 ∈ (om : M).1 ∧ SizeIn x k

lemma finIn_iff {x : M} : FinIn x ↔ (x.1 : Set ZFSet.{u}).Finite := by
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨n, rfl⟩ := mem_om.1 hk
    exact (sizeIn_iff.1 h).1
  · exact fun h ↦ ⟨num _, mem_om.2 ⟨_, rfl⟩, sizeIn_iff.2 ⟨h, rfl⟩⟩

/-! ### Step 1: the order lies in `M` -/

lemma two_mem : two.{u} ∈ M := by
  have h : (∅ : ZFSet.{u}) ∈ M := zero_val (M := M) ▸ (zero : M).2
  exact tr.insert_mem h (tr.singleton_mem (tr.singleton_mem h))

lemma cells_mem {κ : ZFSet.{u}} (hκ : κ ∈ M) : cells κ ∈ M :=
  prod_mem (prod_mem hκ (om : M)) ⟨two, two_mem⟩

/-- Every finite function between elements of `M` lies in `M`, and "finite" is absolute. So `P` is
a set in `M`. -/
lemma cohen_mem {κ : ZFSet.{u}} (hκ : κ ∈ M) : cohen κ ∈ M := by
  obtain ⟨X, hX⟩ := power (⟨cells κ, cells_mem hκ⟩ : M)
  obtain ⟨P, hP⟩ := separate (p := fun p ↦ FinIn p ∧ ∀ i d e : M, (pr i d).1 ∈ p.1 →
    (pr i e).1 ∈ p.1 → d = e) (by
      unfold FinIn; dfb [dfb_SizeIn ?_ ?_, DfbF.const (Set.mem_univ om)]) X
  -- finite subsets of an element of `M` lie in `M`
  have hfin : ∀ s : Set ZFSet.{u}, s.Finite → s ⊆ (cells κ : Set ZFSet.{u}) →
      ∃ x : M, (x.1 : Set ZFSet.{u}) = s := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ ↦ ⟨zero, by ext y; simp⟩
    | @insert a s _ _ ih =>
      intro h
      obtain ⟨x, hx⟩ := ih ((Set.subset_insert _ _).trans h)
      have ha : a ∈ M := tr.mem_trans (h (Set.mem_insert _ _)) (cells_mem hκ)
      refine ⟨⟨insert a x.1, tr.insert_mem ha x.2⟩, ?_⟩
      ext y
      show y ∈ insert a x.1 ↔ _
      rw [mem_insert_iff, Set.mem_insert_iff, ← hx]; rfl
  have : cohen κ = P.1 := by
    ext p
    rw [mem_cohen]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨x, hx⟩ := hfin _ h2 h1
      obtain rfl : x.1 = p := SetLike.coe_injective hx
      exact (hP x).2 ⟨(hX x).2 fun w hw ↦ h1 hw, finIn_iff.2 h2, fun i d e h h' ↦
        Subtype.ext (h3 _ _ _ h h')⟩
    · intro hp
      obtain ⟨h1, h2, h3⟩ := (hP (el hp)).1 hp
      refine ⟨fun w hw ↦ (hX (el hp)).1 h1 (el (y := el hp) hw) hw, finIn_iff.1 h2,
        fun i d e h h' ↦ ?_⟩
      obtain ⟨hi, hd⟩ := comp_mem (z := el hp) h
      exact congrArg Subtype.val (h3 ⟨i, hi⟩ ⟨d, hd⟩ ⟨e, (comp_mem (z := el hp) h').2⟩ h h')
  exact this ▸ P.2

lemma cohenLe_mem {κ : ZFSet.{u}} (hκ : κ ∈ M) : cohenLe κ ∈ M := by
  let P : M := ⟨cohen κ, cohen_mem hκ⟩
  obtain ⟨L, hL⟩ := separate (p := fun w ↦ ∃ q p : M, w = pr q p ∧
    ∀ t : M, t.1 ∈ p.1 → t.1 ∈ q.1) (by dfb) ⟨prod P.1 P.1, prod_mem P.2 P⟩
  have : cohenLe κ = L.1 := by
    ext w
    rw [cohenLe, mem_sep]
    constructor
    · rintro ⟨h, q, p, rfl, h'⟩
      obtain ⟨hq, hp⟩ := pair_mem_prod.1 h
      exact (hL (pr (el (y := P) hq) (el (y := P) hp))).2 ⟨h, _, _, rfl, fun t ht ↦ h' ht⟩
    · intro hw
      obtain ⟨h, q, p, e, h'⟩ := (hL (el hw)).1 hw
      exact ⟨h, q.1, p.1, congrArg Subtype.val e, fun t ht ↦ h' (el ht) ht⟩
  exact this ▸ L.2

/-! ### Step 1: the countable chain condition in `M` -/

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
/-- A set of pairwise conflicting finite functions with at most `n` elements is finite. By induction
on `n`: every member other than `q` contains one of the finitely many pairs that conflict with a pair
in `q`, and this pair can be removed. -/
lemma finite_of_conflict {X : Type*} [DecidableEq X] (R : X → X → Prop) (hs : ∀ x y, R x y → R y x)
    (hR : ∀ x, {y | R x y}.Finite) (n : ℕ) : ∀ F : Set (Finset X), (∀ p ∈ F, p.card ≤ n) →
      (∀ p ∈ F, ∀ x ∈ p, ∀ y ∈ p, ¬ R x y) →
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∃ x ∈ p, ∃ y ∈ q, R x y) → F.Finite := by
  induction n with
  | zero =>
    intro F h1 _ _
    exact (Set.finite_singleton ∅).subset fun p hp ↦
      Finset.card_eq_zero.1 (Nat.le_zero.1 (h1 p hp))
  | succ n ih =>
    intro F h1 h2 h3
    rcases F.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · exact Set.finite_empty
    have hpart : ∀ y, {p ∈ F | y ∈ p}.Finite := by
      intro y
      refine Set.Finite.of_finite_image (f := fun p ↦ p.erase y) (ih _ ?_ ?_ ?_) ?_
      · rintro _ ⟨p, ⟨hp, hy⟩, rfl⟩
        have := h1 p hp
        rw [Finset.card_erase_of_mem hy]; omega
      · rintro _ ⟨p, ⟨hp, hy⟩, rfl⟩ a ha b hb
        exact h2 p hp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      · rintro _ ⟨p, ⟨hp, hy⟩, rfl⟩ _ ⟨r, ⟨hr, hy'⟩, rfl⟩ hne
        obtain ⟨a, ha, b, hb, hab⟩ := h3 p hp r hr fun e ↦ hne (by rw [e])
        refine ⟨a, Finset.mem_erase.2 ⟨?_, ha⟩, b, Finset.mem_erase.2 ⟨?_, hb⟩, hab⟩
        · rintro rfl; exact h2 r hr _ hy' b hb hab
        · rintro rfl; exact h2 p hp a ha _ hy hab
      · intro p hp r hr e
        rw [← Finset.insert_erase hp.2, ← Finset.insert_erase hr.2]
        exact congrArg (insert y) e
    refine ((Set.finite_singleton q).union (Set.Finite.biUnion q.finite_toSet fun x _ ↦
      Set.Finite.biUnion (hR x) fun y _ ↦ hpart y)).subset fun p hp ↦ ?_
    by_cases e : p = q
    · exact .inl e
    · obtain ⟨x, hx, y, hy, hxy⟩ := h3 p hp q hq e
      simp only [Set.mem_union, Set.mem_iUnion]
      exact .inr ⟨y, hy, x, hs _ _ hxy, hp, hx⟩

lemma le_iff {κ : ZFSet.{u}} (hκ : κ ∈ M) {q p : M} :
    Le (⟨cohen κ, cohen_mem hκ⟩ : M) ⟨cohenLe κ, cohenLe_mem hκ⟩ q p ↔
      q.1 ∈ cohen κ ∧ p.1 ∈ cohen κ ∧ p.1 ⊆ q.1 := by
  refine ⟨fun h ↦ mem_cohenLe.1 h.2.2, fun h ↦ ⟨h.1, h.2.1, mem_cohenLe.2 h⟩⟩

/-- `P` with `≤` is an order as in the definition of forcing. -/
lemma ground {κ : ZFSet.{u}} (hκ : κ ∈ M) :
    Ground (⟨cohen κ, cohen_mem hκ⟩ : M) ⟨cohenLe κ, cohenLe_mem hκ⟩ where
  nonempty := ⟨zero, mem_cohen.2 (by simp [zero_val])⟩
  refl p hp := mem_cohenLe.2 ⟨hp, hp, fun _ h ↦ h⟩
  trans p q r hp hq hr h h' := mem_cohenLe.2 ⟨hp, hr, fun _ k ↦
    (mem_cohenLe.1 h).2.2 ((mem_cohenLe.1 h').2.2 k)⟩

/-- Two pairs with the same first and different second member. -/
def Conf (x y : ZFSet.{u}) : Prop := ∃ i d e, d ∈ two ∧ e ∈ two ∧ d ≠ e ∧ x = pair i d ∧
  y = pair i e

/-- The countable chain condition for `P` is true in `M`. An antichain has, for every number `n`,
only finitely many members with at most `n` elements. So the members can be numbered in `M`: first by
the number of the elements, and then by a linear order in `M`. -/
theorem ccc (hAC : M ⊨ wellOrdering) {κ : ZFSet.{u}} (hκ : κ ∈ M) :
    CCC (⟨cohen κ, cohen_mem hκ⟩ : M) ⟨cohenLe κ, cohenLe_mem hκ⟩ := by
  classical
  intro A hAP hA
  have hAc : ∀ q : M, q.1 ∈ A.1 → q.1 ∈ cohen κ := fun q hq ↦ hAP hq
  have hfinA : ∀ q : M, q.1 ∈ A.1 → (q.1 : Set ZFSet.{u}).Finite := fun q hq ↦
    (mem_cohen.1 (hAc q hq)).2.1
  -- different members conflict
  have hconf : ∀ q r : M, q.1 ∈ A.1 → r.1 ∈ A.1 → q ≠ r → ∃ x ∈ q.1, ∃ y ∈ r.1, Conf x y := by
    intro q r hq hr hne
    by_contra hno
    obtain ⟨h1, h2, h3⟩ := mem_cohen.1 (hAc q hq)
    obtain ⟨k1, k2, k3⟩ := mem_cohen.1 (hAc r hr)
    have hc : ∀ i d e, pair i d ∈ q.1 → pair i e ∈ r.1 → d = e := by
      intro i d e hd he
      by_contra hde
      exact hno ⟨_, hd, _, he, i, d, e, (pair_mem_prod.1 (h1 hd)).2, (pair_mem_prod.1 (k1 he)).2,
        hde, rfl, rfl⟩
    let s : M := ⟨q.1 ∪ r.1, tr.union_mem q.2 r.2⟩
    have hs : s.1 ∈ cohen κ := by
      refine mem_cohen.2 ⟨fun w hw ↦ ?_, ?_, fun i d e hd he ↦ ?_⟩
      · rcases mem_union.1 hw with h | h
        exacts [h1 h, k1 h]
      · refine (h2.union k2).subset fun w hw ↦ ?_
        exact mem_union.1 hw
      · rcases mem_union.1 hd with hd | hd <;> rcases mem_union.1 he with he | he
        exacts [h3 _ _ _ hd he, hc _ _ _ hd he, (hc _ _ _ he hd).symm, k3 _ _ _ hd he]
    exact hA q r hq hr hne ⟨s, (le_iff hκ).2 ⟨hs, hAc q hq, fun w hw ↦ mem_union.2 (.inl hw)⟩,
      (le_iff hκ).2 ⟨hs, hAc r hr, fun w hw ↦ mem_union.2 (.inr hw)⟩⟩
  -- finitely many members with at most `n` elements
  have hfew : ∀ n : ℕ, {q : M | q.1 ∈ A.1 ∧ (q.1 : Set ZFSet.{u}).ncard ≤ n}.Finite := by
    intro n
    let fs : M → Finset ZFSet.{u} := fun q ↦
      if h : (q.1 : Set ZFSet.{u}).Finite then h.toFinset else ∅
    have hfs : ∀ q : M, q.1 ∈ A.1 → ∀ w, w ∈ fs q ↔ w ∈ q.1 := by
      intro q hq w
      simp only [fs, hfinA q hq, dite_true, Set.Finite.mem_toFinset]
      rfl
    refine Set.Finite.of_finite_image (f := fs) (finite_of_conflict (Conf) ?_ ?_ n _ ?_ ?_ ?_) ?_
    · rintro x y ⟨i, d, e, h1, h2, h3, rfl, rfl⟩
      exact ⟨i, e, d, h2, h1, h3.symm, rfl, rfl⟩
    · intro x
      by_cases hx : ∃ i d, x = pair i d
      · obtain ⟨i, d, rfl⟩ := hx
        refine (Set.toFinite {pair i ∅, pair i {∅}}).subset ?_
        rintro y ⟨i', d', e, -, he, -, h, rfl⟩
        obtain ⟨rfl, rfl⟩ := pair_inj.1 h
        rcases mem_pair.1 he with rfl | rfl <;> simp
      · refine Set.finite_empty.subset ?_
        rintro y ⟨i, d, e, -, -, -, h, -⟩
        exact hx ⟨i, d, h⟩
    · rintro _ ⟨q, ⟨hq, hn⟩, rfl⟩
      have : (q.1 : Set ZFSet.{u}) = fs q := by ext w; exact (hfs q hq w).symm
      rwa [this, Set.ncard_coe_finset] at hn
    · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩ x hx y hy ⟨i, d, e, -, -, hde, rfl, rfl⟩
      exact hde ((mem_cohen.1 (hAc q hq)).2.2 _ _ _ ((hfs q hq _).1 hx) ((hfs q hq _).1 hy))
    · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩ _ ⟨r, ⟨hr, -⟩, rfl⟩ hne
      obtain ⟨x, hx, y, hy, h⟩ := hconf q r hq hr fun e ↦ hne (by rw [e])
      exact ⟨x, (hfs q hq x).2 hx, y, (hfs r hr y).2 hy, h⟩
    · rintro q ⟨hq, -⟩ r ⟨hr, -⟩ e
      exact Subtype.ext (ZFSet.ext fun w ↦ by rw [← hfs q hq, ← hfs r hr, e])
  -- the linear order on the members
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (realize_wellOrdering tr).1 hAC A
  have tri := Extension.total_of_least hr3
  let B : M → M → Prop := fun p q ↦ p.1 ∈ A.1 ∧ q.1 ∈ A.1 ∧ ∃ k l : M, SizeIn p k ∧ SizeIn q l ∧
    k.1 ∈ (om : M).1 ∧ l.1 ∈ (om : M).1 ∧ (k.1 ∈ l.1 ∨ (k = l ∧ (pr p q).1 ∈ r.1))
  have hB : Dfb Set.univ fun v : Fin 2 → M ↦ B (v 0) (v 1) := by
    dfb [dfb_SizeIn ?_ ?_, DfbF.const (Set.mem_univ _)]
  let c : M → ℕ := fun q ↦ (q.1 : Set ZFSet.{u}).ncard
  have hBc : ∀ p q : M, B p q ↔ p.1 ∈ A.1 ∧ q.1 ∈ A.1 ∧
      (c p < c q ∨ (c p = c q ∧ (pr p q).1 ∈ r.1)) := by
    intro p q
    refine and_congr_right fun hp ↦ and_congr_right fun hq ↦ ?_
    constructor
    · rintro ⟨k, l, hk, hl, hk', hl', h⟩
      obtain ⟨k, rfl⟩ := mem_om.1 hk'
      obtain ⟨l, rfl⟩ := mem_om.1 hl'
      rw [show c p = k from (sizeIn_iff.1 hk).2, show c q = l from (sizeIn_iff.1 hl).2]
      rcases h with h | ⟨h, h'⟩
      · obtain ⟨j, hj, e⟩ := mem_num.1 h
        exact .inl (num_inj e ▸ hj)
      · exact .inr ⟨num_inj h, h'⟩
    · intro h
      refine ⟨num (c p), num (c q), sizeIn_iff.2 ⟨hfinA p hp, rfl⟩, sizeIn_iff.2 ⟨hfinA q hq, rfl⟩,
        mem_om.2 ⟨_, rfl⟩, mem_om.2 ⟨_, rfl⟩, ?_⟩
      rcases h with h | ⟨h, h'⟩
      · exact .inl (mem_num.2 ⟨_, h, rfl⟩)
      · exact .inr ⟨by rw [h], h'⟩
  have hBt : ∀ p q s, B p q → B q s → B p s := by
    intro p q s h h'
    obtain ⟨h1, h2, h3⟩ := (hBc p q).1 h
    obtain ⟨-, k2, k3⟩ := (hBc q s).1 h'
    refine (hBc p s).2 ⟨h1, k2, ?_⟩
    rcases h3 with h3 | ⟨h3, h4⟩ <;> rcases k3 with k3 | ⟨k3, k4⟩
    exacts [.inl (h3.trans k3), .inl (k3 ▸ h3), .inl (h3 ▸ k3),
      .inr ⟨h3.trans k3, hr2 _ _ _ h4 k4⟩]
  have hBi : ∀ p, ¬ B p p := fun p h ↦ by
    rcases ((hBc p p).1 h).2.2 with h | h
    exacts [lt_irrefl _ h, hr1 _ h.2]
  have hBtot : ∀ p q : M, p.1 ∈ A.1 → q.1 ∈ A.1 → p ≠ q → B p q ∨ B q p := by
    intro p q hp hq hne
    rw [hBc, hBc]
    rcases lt_trichotomy (c p) (c q) with h | h | h
    · exact .inl ⟨hp, hq, .inl h⟩
    · rcases tri p q hp hq hne with h' | h'
      exacts [.inl ⟨hp, hq, .inr ⟨h, h'⟩⟩, .inr ⟨hq, hp, .inr ⟨h.symm, h'⟩⟩]
    · exact .inr ⟨hq, hp, .inl h⟩
  -- the number of a member is the number of the members before it
  let N : M → M → Prop := fun k q ↦ k.1 ∈ (om : M).1 ∧ q.1 ∈ A.1 ∧
    ∃ s : M, (∀ p : M, p.1 ∈ s.1 ↔ B p q) ∧ SizeIn s k
  obtain ⟨g, hg⟩ := collect (p := fun w ↦ ∃ k q, w = pr k q ∧ N k q)
    (by dfb [hB.comp₂ ?_ ?_, dfb_SizeIn ?_ ?_, DfbF.const (Set.mem_univ _)]) (pr (pr om A) om) (by
      rintro w ⟨k, q, rfl, h1, h2, -⟩
      exact pr_rank (rank_lt_of_mem h1).le (rank_lt_of_mem h2).le)
  have hgp : ∀ k q : M, (pr k q).1 ∈ g.1 ↔ N k q := by
    intro k q
    rw [hg]
    refine ⟨?_, fun h ↦ ⟨k, q, rfl, h⟩⟩
    rintro ⟨k', q', e, h⟩; obtain ⟨rfl, rfl⟩ := pr_inj.1 e; exact h
  refine ⟨g, fun w hw ↦ ?_, fun k q q' h h' ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨k, q, h, h1, h2, -⟩ := (hg w).1 hw
    exact ⟨k, q, h, h1, h2⟩
  · obtain ⟨hk, hq, s, hs, h1⟩ := (hgp k q).1 h
    obtain ⟨-, hq', s', hs', h1'⟩ := (hgp k q').1 h'
    obtain ⟨k, rfl⟩ := mem_om.1 hk
    obtain ⟨f1, n1⟩ := sizeIn_iff.1 h1
    obtain ⟨f2, n2⟩ := sizeIn_iff.1 h1'
    have lt : ∀ {q q' s s' : M}, (∀ p : M, p.1 ∈ s.1 ↔ B p q) → (∀ p : M, p.1 ∈ s'.1 ↔ B p q') →
        (s'.1 : Set ZFSet.{u}).Finite → B q q' →
        (s.1 : Set ZFSet.{u}).ncard < (s'.1 : Set ZFSet.{u}).ncard := by
      intro q q' s s' hs hs' hf h
      refine Set.ncard_lt_ncard ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩ hf
      · exact (hs' (el (y := s) hp)).2 (hBt _ _ _ ((hs (el (y := s) hp)).1 hp) h)
      · exact hBi q ((hs q).1 (hsub ((hs' q).2 h)))
    by_contra hne
    rcases hBtot q q' hq hq' hne with h | h
    · exact absurd (lt hs hs' f2 h) (by omega)
    · exact absurd (lt hs' hs f1 h) (by omega)
  · obtain ⟨s, hs⟩ := separate (p := fun p ↦ B p q)
      (hB.comp₂ (.proj 0) (.const (Set.mem_univ q))) A
    have hs' : ∀ p : M, p.1 ∈ s.1 ↔ B p q := fun p ↦ (hs p).trans ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
    have hf : (s.1 : Set ZFSet.{u}).Finite := by
      refine ((hfew (c q)).image Subtype.val).subset fun p hp ↦ ⟨el (y := s) hp, ?_, rfl⟩
      obtain ⟨h1, -, h2⟩ := (hBc _ _).1 ((hs' (el (y := s) hp)).1 hp)
      exact ⟨h1, h2.elim (fun h ↦ h.le) fun h ↦ h.1.le⟩
    exact ⟨num _, (hgp _ _).2 ⟨mem_om.2 ⟨_, rfl⟩, hq, s, hs', sizeIn_iff.2 ⟨hf, rfl⟩⟩⟩

end
end Arche.Lessons.ModelsOfSetTheory.CohenOrder
