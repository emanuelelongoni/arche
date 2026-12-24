import Arche.Lessons.Forcing.Dense
import Arche.Lessons.ModelsOfSetTheory.Counting
import Arche.Lessons.ModelsOfSetTheory.ForcingTheorem

/-! The countable chain condition preserves cardinal numbers. `M` is a countable transitive set in
which the axioms of ZFC are true. -/

namespace Arche.Lessons.ModelsOfSetTheory.Cardinals

open ZFSet FirstOrder Language Structure Order ForcingTheorem Counting

universe u

variable {M : ZFSet.{u}} {α : Type*}

section
variable [Fact M.IsTransitive] [M ⊨ Theory.zf] {P le : M}

/-! ### The names of the elements of `M` -/

/-- The name `x̌ = {(y̌, p) : y ∈ x, p ∈ P}`. -/
noncomputable def check (P x : ZFSet.{u}) : ZFSet.{u} := prod (range fun y : x ↦ check P y.1) P
termination_by x
decreasing_by exact y.2

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma mem_check {P x w : ZFSet.{u}} :
    w ∈ check P x ↔ ∃ y ∈ x, ∃ p ∈ P, w = pair (check P y) p := by
  rw [check, mem_prod]
  simp only [mem_range, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, p, hp, h⟩; exact ⟨y, hy, p, hp, h⟩
  · rintro ⟨y, hy, p, hp, h⟩; exact ⟨_, ⟨y, hy, rfl⟩, p, hp, h⟩

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma isName_check (P x : ZFSet.{u}) : IsName P (check P x) := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    refine .mk _ (fun w hw ↦ ?_) fun b p h ↦ ?_
    · obtain ⟨y, -, p, hp, h⟩ := mem_check.1 hw
      exact ⟨_, p, hp, h⟩
    · obtain ⟨y, hy, p', -, h'⟩ := mem_check.1 h
      exact (pair_inj.1 h').1 ▸ ih y hy

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma val_check {P G : ZFSet.{u}} (hG : ∃ p ∈ G, p ∈ P) (x : ZFSet.{u}) :
    val G (check P x) = x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    ext w
    rw [mem_val]
    constructor
    · rintro ⟨b, p, -, h, rfl⟩
      obtain ⟨y, hy, p', -, h'⟩ := mem_check.1 h
      rw [(pair_inj.1 h').1, ih y hy]; exact hy
    · intro hw
      obtain ⟨p, hp, hpP⟩ := hG
      exact ⟨check P w, p, hp, mem_check.2 ⟨w, hw, p, hpP, rfl⟩, ih w hw⟩

/-- Pairs with second member in `P`: the step of the recursion for `x̌`. -/
lemma dfb_prod (P : M) : (Set.univ : Set M).Definable Language.set
    {v : Fin 3 → M | (v 2).1 = prod (v 1).1 P.1} := by
  refine Dfb.congr (p := fun v : Fin 3 → M ↦ ∀ t : M, t.1 ∈ (v 2).1 ↔
    ∃ c p : M, c.1 ∈ (v 1).1 ∧ p.1 ∈ P.1 ∧ t = pr c p) (by dfb [DfbF.const (Set.mem_univ P)])
    fun v ↦ ?_
  constructor
  · intro h t
    rw [show (v 2).1 = prod (v 1).1 P.1 from h, mem_prod]
    constructor
    · rintro ⟨c, hc, p, hp, e⟩; exact ⟨el hc, el hp, hc, hp, Subtype.ext e⟩
    · rintro ⟨c, p, hc, hp, rfl⟩; exact ⟨c.1, hc, p.1, hp, rfl⟩
  · intro h
    show (v 2).1 = prod (v 1).1 P.1
    ext t
    rw [mem_prod]
    constructor
    · intro ht
      obtain ⟨c, p, hc, hp, e⟩ := (h (el ht)).1 ht
      exact ⟨c.1, hc, p.1, hp, congrArg Subtype.val e⟩
    · rintro ⟨c, hc, p, hp, rfl⟩
      exact (h (pr (el hc) (el hp))).2 ⟨el hc, el hp, hc, hp, rfl⟩

lemma prod_mem {C : ZFSet.{u}} (hC : C ∈ M) (P : M) : prod C P.1 ∈ M := by
  let C' : M := ⟨C, hC⟩
  obtain ⟨s, hs⟩ := collect (p := fun t ↦ ∃ c p : M, c.1 ∈ C'.1 ∧ p.1 ∈ P.1 ∧ t = pr c p)
    (by dfb [DfbF.const (Set.mem_univ _)]) (pr (pr C' P) C') (by
      rintro t ⟨c, p, hc, hp, rfl⟩
      exact pr_rank (rank_lt_of_mem hc).le (rank_lt_of_mem hp).le)
  have : prod C P.1 = s.1 := by
    ext t
    rw [mem_prod]
    constructor
    · rintro ⟨c, hc, p, hp, rfl⟩
      exact (hs (pr (el (y := C') hc) (el hp))).2 ⟨el (y := C') hc, el hp, hc, hp, rfl⟩
    · intro ht
      obtain ⟨c, p, hc, hp, e⟩ := (hs (el ht)).1 ht
      exact ⟨c.1, hc, p.1, hp, congrArg Subtype.val e⟩
  exact this ▸ s.2

lemma check_eq (P x : ZFSet.{u}) : check P x = prod (range fun y : x ↦ check P y.1) P := by
  rw [check]

/-- The name `x̌` lies in `M`, by recursion in `M`. -/
noncomputable def chk (P x : M) : M := ⟨check P.1 x.1, tr.apply_mem_of_recursion
  (H := fun _ C ↦ prod C P.1) (check_eq P.1) (dfb_prod P) (fun _ _ _ hC ↦ prod_mem hC P) x.2⟩

lemma DfbF.chk (P : M) {f : (α → M) → M} (hf : DfbF Set.univ f) :
    DfbF Set.univ fun v ↦ chk P (f v) := by
  refine Set.DefinableFun.comp (f := fun w : Fin 1 → M ↦ Cardinals.chk P (w 0))
    (g := fun v ↦ ![f v]) (fun i ↦ by fin_cases i; exact hf) ?_
  refine DfbF.of_graph (Dfb.congr (Set.Definable.preimage_comp ![some 0, none]
    (tr.definable_eq_apply_of_recursion (M := M) (H := fun _ C ↦ prod C P.1) (check_eq P.1)
      (dfb_prod P) (fun _ _ _ hC ↦ prod_mem hC P))) fun w ↦ ?_)
  rw [eq_comm, Subtype.ext_iff]; rfl

/-! ### The extension `M[G]` -/

omit [M ⊨ Theory.zf] in
lemma ext_transitive (P : M) (G : ZFSet.{u}) : (Ext P G).IsTransitive := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := mem_range.1 hx
  obtain ⟨b, p, -, h, rfl⟩ := mem_val.1 hy
  obtain ⟨_, -, ha⟩ := a.2
  exact mem_range.2 ⟨⟨⟨b, (comp_mem h).1⟩, ha b p h⟩, rfl⟩

lemma generic_meet {G : ZFSet.{u}} (hG : Generic P le G) : ∃ p ∈ G, p ∈ P.1 := by
  obtain ⟨p, hp⟩ := hG.nonempty
  exact ⟨p.1, hp, hG.subset hp⟩

lemma ground_sub {G : ZFSet.{u}} (hG : Generic P le G) : M ⊆ Ext P G := fun x hx ↦
  mem_range.2 ⟨⟨chk P ⟨x, hx⟩, isName_check _ _⟩, val_check (generic_meet hG) x⟩

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma rank_val_le (G : ZFSet.{u}) (o : Ordinal.{u}) : ∀ a, rank a = o → rank (val G a) ≤ o := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro a rfl
    refine rank_le_iff.2 fun x hx ↦ ?_
    obtain ⟨b, p, -, h, rfl⟩ := mem_val.1 hx
    exact (ih _ (rank_fst_lt h) b rfl).trans_lt (rank_fst_lt h)

/-- `M[G]` has the same ordinals as `M`. -/
lemma same_ordinals {G κ : ZFSet.{u}} (hG : Generic P le G) (hκ : κ.IsOrdinal) :
    κ ∈ Ext P G ↔ κ ∈ M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ground_sub hG h⟩
  obtain ⟨a, rfl⟩ := mem_range.1 h
  rw [← hκ.toZFSet_rank_eq, tr.toZFSet_mem_iff]
  exact (rank_val_le G _ _ rfl).trans_lt (rank_lt_of_mem a.1.2)

/-- As `M` is countable, every condition lies in a generic filter. -/
lemma exists_generic (hg : Ground P le) (hc : (M : Set ZFSet.{u}).Countable) {p : M}
    (hp : p.1 ∈ P.1) : ∃ H, Generic P le H ∧ p.1 ∈ H := by
  let C := {q : M // q.1 ∈ P.1}
  let _ : Preorder C :=
    { le := fun q r ↦ Le P le q.1 r.1
      lt := fun q r ↦ Le P le q.1 r.1 ∧ ¬ Le P le r.1 q.1
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_refl := fun q ↦ hg.le_refl q.2
      le_trans := fun _ _ _ h h' ↦ hg.le_trans h h' }
  let I := {D : M // ∀ q : M, q.1 ∈ P.1 → ∃ r : M, r.1 ∈ D.1 ∧ Le P le r q}
  have : Countable M := hc.to_subtype
  obtain ⟨F, hF, hpF, hD⟩ := Forcing.Dense.genericFilterCountable (P := C) (⟨p, hp⟩ : C)
    (fun D : I ↦ {q : C | q.1.1 ∈ D.1.1}) fun D q ↦ by
      obtain ⟨r, hr, h⟩ := D.2 q.1 q.2
      exact ⟨⟨r, h.1⟩, hr, h⟩
  let H : ZFSet.{u} := P.1.sep fun x ↦ ∃ q ∈ F, q.1.1 = x
  have hH : ∀ q : M, q.1 ∈ H ↔ ∃ h : q.1 ∈ P.1, (⟨q, h⟩ : C) ∈ F := fun q ↦ by
    rw [mem_sep]
    constructor
    · rintro ⟨h, ⟨r, hr⟩, hrF, e⟩
      obtain rfl : r = q := Subtype.ext e
      exact ⟨h, hrF⟩
    · rintro ⟨h, h'⟩; exact ⟨h, _, h', rfl⟩
  refine ⟨H, ⟨sep_subset, ⟨p, (hH p).2 ⟨hp, hpF⟩⟩, fun q r h h' ↦ ?_, fun q r h h' ↦ ?_,
    fun D _ hDd ↦ ?_⟩, (hH p).2 ⟨hp, hpF⟩⟩
  · obtain ⟨h1, h2⟩ := (hH q).1 h
    exact (hH r).2 ⟨h'.2.1, hF.up h2 h'⟩
  · obtain ⟨h1, h2⟩ := (hH q).1 h
    obtain ⟨h3, h4⟩ := (hH r).1 h'
    obtain ⟨s, hs, h5, h6⟩ := hF.down h2 h4
    exact ⟨s.1, (hH _).2 ⟨s.2, hs⟩, h5, h6⟩
  · obtain ⟨q, hq, hqD⟩ := hD ⟨D, hDd⟩
    exact ⟨q.1, (hH _).2 ⟨q.2, hq⟩, hqD⟩

/-! ### Part (a) -/

/-- "`P` satisfies the countable chain condition" is true in `M`: every antichain in `M` is
countable in `M`. -/
def CCC (P le : M) : Prop := ∀ A : M, A.1 ⊆ P.1 →
  (∀ q r : M, q.1 ∈ A.1 → r.1 ∈ A.1 → q ≠ r → ¬ ∃ s, Le P le s q ∧ Le P le s r) → CountableIn A

/-- `q ⊩ (x̌, y̌) ∈ a`. -/
def ForcesPair (P le a q x y : M) : Prop :=
  Forces P le set.pairMemFormula ![chk P x, chk P y, a] default q

lemma dfb_ForcesPair (a : M) {f g h : (α → M) → M} (hf : DfbF Set.univ f) (hg : DfbF Set.univ g)
    (hh : DfbF Set.univ h) : Dfb Set.univ fun v ↦ ForcesPair P le a (f v) (g v) (h v) := by
  refine Dfb.comp₃ (M := M) (p := ForcesPair P le a) ?_ hf hg hh
  refine Dfb.congr (dfb_Forces (P := P) (le := le) (Set.mem_univ _) (Set.mem_univ _)
    set.pairMemFormula (γ := Fin 3) ![fun w ↦ chk P (w 1), fun w ↦ chk P (w 2), fun _ ↦ a]
    (fun i _ ↦ (i.elim0 : M)) (fun w ↦ w 0) (fun i ↦ ?_) (fun i ↦ i.elim0) (.proj 0)) fun w ↦ ?_
  · fin_cases i
    exacts [DfbF.chk P (.proj 1), DfbF.chk P (.proj 2), .const (Set.mem_univ a)]
  · unfold ForcesPair
    rw [Subsingleton.elim (default : Fin 0 → M) fun i ↦ i.elim0]
    refine iff_of_eq (congrArg (fun v ↦ Forces P le _ v _ _) (funext fun i ↦ ?_))
    fin_cases i <;> rfl

/-- The name `x̌`, as an element of the type of names. -/
noncomputable def nm (P x : M) : Nm P := ⟨chk P x, isName_check _ _⟩

lemma truth_pair (hg : Ground P le) {G : ZFSet.{u}} (hG : Generic P le G) (a : Nm P) (x y : M) :
    pair x.1 y.1 ∈ val G a.1.1 ↔ ∃ q : M, q.1 ∈ G ∧ ForcesPair P le a.1 q x y := by
  have h := (forcing_theorem hg).2.2.2.2 G hG 3 set.pairMemFormula ![nm P x, nm P y, a]
  rw [(ext_transitive P G).realize_pairMemFormula] at h
  have e : (fun i ↦ (![nm P x, nm P y, a] i).1) = ![chk P x, chk P y, a.1] := by
    ext i; fin_cases i <;> rfl
  rw [e] at h
  refine Iff.trans (iff_of_eq ?_) h
  show _ = (pair (val G (check P.1 x.1)) (val G (check P.1 y.1)) ∈ val G a.1.1)
  rw [val_check (generic_meet hG), val_check (generic_meet hG)]

lemma truth_func (hg : Ground P le) {G : ZFSet.{u}} (hG : Generic P le G) (a : Nm P) (X Y : M) :
    IsFunc X.1 Y.1 (val G a.1.1) ↔ ∃ q : M, q.1 ∈ G ∧
      Forces P le set.isFuncFormula ![chk P X, chk P Y, a.1] default q := by
  have h := (forcing_theorem hg).2.2.2.2 G hG 3 set.isFuncFormula ![nm P X, nm P Y, a]
  rw [(ext_transitive P G).realize_isFuncFormula] at h
  have e : (fun i ↦ (![nm P X, nm P Y, a] i).1) = ![chk P X, chk P Y, a.1] := by
    ext i; fin_cases i <;> rfl
  rw [e] at h
  refine Iff.trans (iff_of_eq ?_) h
  show _ = IsFunc (val G (check P.1 X.1)) (val G (check P.1 Y.1)) (val G a.1.1)
  rw [val_check (generic_meet hG), val_check (generic_meet hG)]

/-- Part (a). -/
theorem part_a (hAC : M ⊨ wellOrdering) (hc : (M : Set ZFSet.{u}).Countable) (hg : Ground P le)
    (hccc : CCC P le) {G : ZFSet.{u}} (hG : Generic P le G) (X Y : M) {f : ZFSet.{u}}
    (hf : f ∈ Ext P G) (hfun : IsFunc X.1 Y.1 f) :
    ∃ F : M, (∀ w : M, w.1 ∈ F.1 → ∃ x s : M, w = pr x s ∧ x.1 ∈ X.1) ∧
      ∀ x : M, x.1 ∈ X.1 → ∃ s : M, (pr x s).1 ∈ F.1 ∧ (∀ s', (pr x s').1 ∈ F.1 → s' = s) ∧
        s.1 ⊆ Y.1 ∧ CountableIn s ∧ ∀ y, pair x.1 y ∈ f → y ∈ s.1 := by
  -- step 1
  obtain ⟨a, rfl⟩ := mem_range.1 hf
  obtain ⟨p, hp, hpf⟩ := (truth_func hg hG a X Y).1 hfun
  let Q : M → M → M → Prop := fun q x y ↦ Le P le q p ∧ ForcesPair P le a.1 q x y
  have hQ : Dfb Set.univ fun v : Fin 3 → M ↦ Q (v 0) (v 1) (v 2) := by
    dfb [dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_, dfb_ForcesPair a.1 ?_ ?_ ?_,
      DfbF.const (Set.mem_univ p)]
  let V : M → M → Prop := fun x s ↦ ∀ y : M, y.1 ∈ s.1 ↔ y.1 ∈ Y.1 ∧ ∃ q, Q q x y
  have hV : Dfb Set.univ fun v : Fin 2 → M ↦ V (v 0) (v 1) := by
    dfb [hQ.comp₃ ?_ ?_ ?_, DfbF.const (Set.mem_univ Y)]
  obtain ⟨F, hF⟩ := collect (p := fun w ↦ ∃ x s : M, w = pr x s ∧ x.1 ∈ X.1 ∧ V x s)
    (by dfb [hV.comp₂ ?_ ?_, DfbF.const (Set.mem_univ X)]) (pr (pr X Y) X) (by
      rintro w ⟨x, s, rfl, hx, hs⟩
      exact pr_rank (rank_lt_of_mem hx).le (rank_le_iff.2 fun y hy ↦
        rank_lt_of_mem ((hs (el hy)).1 hy).1))
  have hFp : ∀ x s : M, (pr x s).1 ∈ F.1 ↔ x.1 ∈ X.1 ∧ V x s := fun x s ↦ by
    rw [hF]
    constructor
    · rintro ⟨x', s', h, k⟩; obtain ⟨rfl, rfl⟩ := pr_inj.1 h; exact k
    · exact fun k ↦ ⟨x, s, rfl, k⟩
  refine ⟨F, fun w hw ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, s, h, hx, -⟩ := (hF w).1 hw
    exact ⟨x, s, h, hx⟩
  obtain ⟨s, hs'⟩ := separate (p := fun y ↦ ∃ q, Q q x y)
    (by dfb [hQ.comp₃ ?_ ?_ ?_, DfbF.const (Set.mem_univ x)]) Y
  have hs : V x s := hs'
  refine ⟨s, (hFp x s).2 ⟨hx, hs⟩, fun s' h ↦ ext_iff'.2 fun y ↦
    (((hFp x s').1 h).2 y).trans (hs y).symm, fun y hy ↦ ((hs (el hy)).1 hy).1, ?_, fun y hy ↦ ?_⟩
  swap
  · -- the value `f(x)` lies in `F(x)`
    have hyY : y ∈ Y.1 := (pair_mem_prod.1 (hfun.1 hy)).2
    obtain ⟨q', hq', h⟩ := (truth_pair hg hG a x (el hyY)).1 hy
    obtain ⟨q, -, h1, h2⟩ := hG.directed q' p hq' hp
    exact (hs (el hyY)).2 ⟨hyY, q, h2, mono hg _ _ _ h h1⟩
  -- step 2: choose conditions by a well-order of `P` in `M`
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (realize_wellOrdering tr).1 hAC P
  let L : M → M → Prop := fun y q ↦ Q q x y ∧ ∀ q', Q q' x y → q' = q ∨ (pr q q').1 ∈ r.1
  have hL : Dfb Set.univ fun v : Fin 2 → M ↦ L (v 0) (v 1) := by
    dfb [hQ.comp₃ ?_ ?_ ?_, DfbF.const (Set.mem_univ _)]
  have hLe : ∀ y : M, y.1 ∈ s.1 → ∃ q, L y q := by
    intro y hy
    obtain ⟨-, q₀, hq₀⟩ := (hs y).1 hy
    obtain ⟨Z, hZ⟩ := separate (p := fun q ↦ Q q x y)
      (by dfb [hQ.comp₃ ?_ ?_ ?_, DfbF.const (Set.mem_univ _)]) P
    obtain ⟨q, hq, h⟩ := hr3 Z ⟨q₀, (hZ _).2 ⟨hq₀.1.1, hq₀⟩⟩ fun b hb ↦ ((hZ b).1 hb).1
    exact ⟨q, ((hZ q).1 hq).2, fun q' h' ↦ h q' ((hZ q').2 ⟨h'.1.1, h'⟩)⟩
  -- different values need incompatible conditions
  have key : ∀ y y' q q' : M, Q q x y → Q q' x y' → (∃ t, Le P le t q ∧ Le P le t q') → y = y' := by
    rintro y y' q q' h h' ⟨t, ht, ht'⟩
    obtain ⟨H, hH, htH⟩ := exists_generic hg hc ht.1
    have hqH := hH.up t q htH ht
    have h1 := (truth_func hg hH a X Y).2 ⟨p, hH.up q p hqH h.1, hpf⟩
    have h2 := (truth_pair hg hH a x y).2 ⟨q, hqH, h.2⟩
    have h3 := (truth_pair hg hH a x y').2 ⟨q', hH.up t q' htH ht', h'.2⟩
    exact Subtype.ext (h1.eq_of_pair_mem h2 h3)
  obtain ⟨A, hA⟩ := separate (p := fun q ↦ ∃ y : M, y.1 ∈ s.1 ∧ L y q)
    (by dfb [hL.comp₂ ?_ ?_, DfbF.const (Set.mem_univ s)]) P
  have hLu : ∀ y q q', L y q → L y q' → q = q' := by
    intro y q q' h h'
    rcases h.2 q' h'.1 with e | h1
    · exact e.symm
    · rcases h'.2 q h.1 with e | h2
      · exact e
      · exact absurd (hr2 _ _ _ h1 h2) (hr1 q)
  obtain ⟨g, hg1, hg2, hg3⟩ := hccc A (fun q hq ↦ ((hA (el hq)).1 hq).1) (by
    intro q q' hq hq' hne ht
    obtain ⟨-, y, -, h⟩ := (hA q).1 hq
    obtain ⟨-, y', -, h'⟩ := (hA q').1 hq'
    obtain rfl := key y y' q q' h.1 h'.1 ht
    exact hne (hLu y q q' h h'))
  -- the counting of the antichain gives one of `F(x)`
  obtain ⟨g', hg'⟩ := collect (p := fun w ↦ ∃ n y : M, w = pr n y ∧ n.1 ∈ (om : M).1 ∧
      y.1 ∈ s.1 ∧ ∃ q, (pr n q).1 ∈ g.1 ∧ L y q)
    (by dfb [hL.comp₂ ?_ ?_, DfbF.const (Set.mem_univ _)]) (pr (pr om s) om) (by
      rintro w ⟨n, y, rfl, h1, h2, -⟩
      exact pr_rank (rank_lt_of_mem h1).le (rank_lt_of_mem h2).le)
  have hgp : ∀ n y : M, (pr n y).1 ∈ g'.1 → ∃ q, (pr n q).1 ∈ g.1 ∧ L y q := by
    intro n y h
    obtain ⟨n', y', e, -, -, k⟩ := (hg' _).1 h
    obtain ⟨rfl, rfl⟩ := pr_inj.1 e
    exact k
  refine ⟨g', fun w hw ↦ ?_, fun n y y' h h' ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨n, y, h, h1, h2, -⟩ := (hg' w).1 hw
    exact ⟨n, y, h, h1, h2⟩
  · obtain ⟨q, h1, h2⟩ := hgp n y h
    obtain ⟨q', h3, h4⟩ := hgp n y' h'
    obtain rfl := hg2 n q q' h1 h3
    have hqP : q.1 ∈ P.1 := h2.1.1.1
    exact key y y' q q h2.1 h4.1 ⟨q, hg.le_refl hqP, hg.le_refl hqP⟩
  · obtain ⟨q, hq⟩ := hLe y hy
    obtain ⟨n, hn⟩ := hg3 q ((hA q).2 ⟨hq.1.1.1, y, hy, hq⟩)
    obtain ⟨n', q', e, hn', -⟩ := hg1 _ hn
    exact ⟨n, (hg' _).2 ⟨n, y, rfl, (pr_inj.1 e).1 ▸ hn', hy, q, hn, hq⟩⟩

/-! ### Part (b) -/

/-- The ordinal `κ` is `ℵ_a` for the class `C` of cardinal numbers (those of `M` or of `M[G]`): it
is an infinite element of `C`, and the smaller infinite elements of `C` have the order type `a`. -/
def IsAleph (C : ZFSet.{u} → Prop) (a κ : Ordinal.{u}) : Prop :=
  C κ.toZFSet ∧ Ordinal.omega0 ≤ κ ∧
    Ordinal.type (fun x y : {m : Ordinal.{u} // m < κ ∧ Ordinal.omega0 ≤ m ∧ C m.toZFSet} ↦
      x < y) = Ordinal.lift.{u + 1} a

/-- Part (b), for the cardinal numbers. -/
theorem part_b (hAC : M ⊨ wellOrdering) (hc : (M : Set ZFSet.{u}).Countable) (hg : Ground P le)
    (hccc : CCC P le) {G : ZFSet.{u}} (hG : Generic P le G) (κ : ZFSet.{u}) :
    CardIn M κ ↔ CardIn (Ext P G) κ := by
  constructor
  swap
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(same_ordinals hG h2).1 h1, h2, fun l hl f hf ↦ h3 l hl f (ground_sub hG hf)⟩
  intro hκ
  refine ⟨ground_sub hG hκ.1, hκ.2.1, fun l hl f hf hs ↦ ?_⟩
  let K : M := ⟨κ, hκ.1⟩
  let l' : M := el (y := K) hl
  have hlo := hκ.2.1.mem hl
  rcases lt_or_ge (rank l) Ordinal.omega0 with hfin | hinf
  · -- a finite set cannot be mapped onto a larger ordinal
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hfin
    have h1 := hs.card_le
    rw [← hκ.2.1.toZFSet_rank_eq, ← hlo.toZFSet_rank_eq, Ordinal.card_toZFSet, Ordinal.card_toZFSet, hn,
      Ordinal.card_nat] at h1
    have h2 : ((n + 1 : ℕ) : Ordinal.{u}) ≤ rank κ := by
      rw [Nat.cast_succ, ← hn]; exact Order.add_one_le_of_lt (rank_lt_of_mem hl)
    have h3 := (Ordinal.card_le_card h2).trans h1
    rw [Ordinal.card_nat] at h3
    exact absurd (Nat.cast_le.1 h3) (by omega)
  · obtain ⟨F, hF, hFx⟩ := part_a hAC hc hg hccc hG l' K hf hs.1
    refine no_cover hAC (κ := K) (l := l') hκ hl ?_ (F := fun β s ↦ (pr β s).1 ∈ F.1)
      (by dfb [DfbF.const (Set.mem_univ F)]) ?_ ?_ ?_
    · rw [show l'.1 = (rank l).toZFSet from hlo.toZFSet_rank_eq.symm]
      exact Ordinal.toZFSet_subset_toZFSet_iff.2 hinf
    all_goals
      have hdom : ∀ β s : M, (pr β s).1 ∈ F.1 → β.1 ∈ l'.1 := fun β s h ↦ by
        obtain ⟨x, t, e, hx⟩ := hF _ h
        exact (pr_inj.1 e).1 ▸ hx
    · intro β s s' h h'
      obtain ⟨t, -, ht, -⟩ := hFx β (hdom β s h)
      exact (ht s h).trans (ht s' h').symm
    · intro β s h
      obtain ⟨t, -, ht, h1, h2, -⟩ := hFx β (hdom β s h)
      obtain rfl := ht s h
      exact ⟨h2, fun y hy ↦ h1 hy⟩
    · intro y hy
      obtain ⟨β, hβ⟩ := hs.2 y.1 hy
      have hβl : β ∈ l := (pair_mem_prod.1 (hs.1.1 hβ)).1
      obtain ⟨t, ht, -, -, -, h⟩ := hFx (el (y := l') hβl) hβl
      exact ⟨el (y := l') hβl, t, hβl, ht, h _ hβ⟩

/-- `logic.forcing.cardinals.proof`. Let `M` be a countable transitive set in which the axioms of
ZFC are true, `P` with `≤` an order in `M` for which the countable chain condition is true in `M`,
and `G` generic over `M`. Then (a) every function `f : X → Y` in `M[G]` with `X, Y ∈ M` has a
function `F ∈ M` on `X` with `f(x) ∈ F(x) ⊆ Y` and `F(x)` countable in `M`, and (b) `M` and `M[G]`
have the same ordinals, the same cardinal numbers and the same alephs. -/
theorem cardinals (hAC : M ⊨ wellOrdering) (hc : (M : Set ZFSet.{u}).Countable) (hg : Ground P le)
    (hccc : CCC P le) {G : ZFSet.{u}} (hG : Generic P le G) :
    (∀ (X Y : M) (f : ZFSet.{u}), f ∈ Ext P G → IsFunc X.1 Y.1 f →
      ∃ F : M, (∀ w : M, w.1 ∈ F.1 → ∃ x s : M, w = pr x s ∧ x.1 ∈ X.1) ∧
        ∀ x : M, x.1 ∈ X.1 → ∃ s : M, (pr x s).1 ∈ F.1 ∧ (∀ s', (pr x s').1 ∈ F.1 → s' = s) ∧
          s.1 ⊆ Y.1 ∧ CountableIn s ∧ ∀ y, pair x.1 y ∈ f → y ∈ s.1) ∧
    (∀ κ : ZFSet.{u}, κ.IsOrdinal → (κ ∈ Ext P G ↔ κ ∈ M)) ∧
    (∀ κ : ZFSet.{u}, CardIn M κ ↔ CardIn (Ext P G) κ) ∧
    ∀ a κ : Ordinal.{u}, IsAleph (CardIn M) a κ ↔ IsAleph (CardIn (Ext P G)) a κ := by
  have hb := part_b hAC hc hg hccc hG
  refine ⟨fun X Y f hf h ↦ part_a hAC hc hg hccc hG X Y hf h, fun κ ↦ same_ordinals hG, hb,
    fun a κ ↦ ?_⟩
  have : CardIn M = CardIn (Ext P G) := funext fun κ ↦ propext (hb κ)
  rw [this]

end
end Arche.Lessons.ModelsOfSetTheory.Cardinals
