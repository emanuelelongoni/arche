import Arche.Lessons.ModelsOfSetTheory.Cardinals

/-! The generic extension `M[G]` satisfies the axioms of ZFC. The axioms of ZF are the sentences
of TauCeti's `Theory.zf`, and choice is the sentence `wellOrdering` of `Shared.lean`. -/

namespace Arche.Lessons.ModelsOfSetTheory.Extension

open ZFSet FirstOrder Language Structure Order ForcingTheorem Counting Cardinals

universe u

variable {M : ZFSet.{u}} {α β γ : Type*}

section
variable [Fact M.IsTransitive] [M ⊨ Theory.zf] {P le : M}

/-! ### Names from definable sets of pairs, and forcing for formulas without bound variables -/

/-- A definable set of pairs `(c, p)` of a name and a condition is a name in `M`, if the ranks are
bounded. -/
lemma mkName {Q : M → M → Prop} (hQ : Dfb Set.univ fun v : Fin 2 → M ↦ Q (v 0) (v 1)) (B : M)
    (hB : ∀ c p, Q c p → rank c.1 < rank B.1 ∧ IsName P.1 c.1 ∧ p.1 ∈ P.1) :
    ∃ n : Nm P, (∀ w : M, w.1 ∈ n.1.1 ↔ ∃ c p, w = pr c p ∧ Q c p) ∧
      ∀ G x, x ∈ val G n.1.1 ↔ ∃ c p : M, p.1 ∈ G ∧ Q c p ∧ val G c.1 = x := by
  obtain ⟨n, hn⟩ := collect (p := fun w ↦ ∃ c p, w = pr c p ∧ Q c p) (by dfb [hQ.comp₂ ?_ ?_])
    (pr (pr B P) B) (by
      rintro w ⟨c, p, rfl, h⟩
      exact pr_rank (hB c p h).1.le (rank_lt_of_mem (hB c p h).2.2).le)
  have hp : ∀ c p : M, (pr c p).1 ∈ n.1 ↔ Q c p := fun c p ↦ by
    rw [hn]
    constructor
    · rintro ⟨c', p', h, k⟩; obtain ⟨rfl, rfl⟩ := pr_inj.1 h; exact k
    · exact fun k ↦ ⟨c, p, rfl, k⟩
  refine ⟨⟨n, .mk _ (fun w hw ↦ ?_) fun b p h ↦ ?_⟩, hn, fun G x ↦ ?_⟩
  · obtain ⟨c, p, h, k⟩ := (hn (el hw)).1 hw
    exact ⟨c.1, p.1, (hB c p k).2.2, congrArg Subtype.val h⟩
  · obtain ⟨hb, hpM⟩ := comp_mem h
    exact (hB _ _ ((hp ⟨b, hb⟩ ⟨p, hpM⟩).1 h)).2.1
  · rw [mem_val]
    constructor
    · rintro ⟨b, p, hpG, h, e⟩
      obtain ⟨hb, hpM⟩ := comp_mem h
      exact ⟨⟨b, hb⟩, ⟨p, hpM⟩, hpG, (hp ⟨b, hb⟩ ⟨p, hpM⟩).1 h, e⟩
    · rintro ⟨c, p, hpG, h, e⟩
      exact ⟨c.1, p.1, hpG, (hp c p).2 h, e⟩

/-- `b ∈ dom a`. -/
def Dom (a b : M) : Prop := ∃ s : M, (pr b s).1 ∈ a.1

lemma Dom.name {a : Nm P} {b : M} (h : Dom a.1 b) : IsName P.1 b.1 ∧ rank b.1 < rank a.1.1 := by
  obtain ⟨s, h⟩ := h
  obtain ⟨_, -, ha⟩ := a.2
  exact ⟨ha _ _ h, (mem_of_pr h).1⟩

lemma dfb_Dom (a : M) {f : (γ → M) → M} (hf : DfbF Set.univ f) :
    Dfb Set.univ fun v ↦ Dom a (f v) := by
  refine Dfb.comp₁ (M := M) (p := Dom a) ?_ hf
  unfold Dom
  dfb [DfbF.const (Set.mem_univ a)]

/-- Every element of `a_G` is `b_G` with `b ∈ dom a`. -/
lemma exists_dom {G x : ZFSet.{u}} {a : Nm P} (h : x ∈ val G a.1.1) :
    ∃ b : Nm P, Dom a.1 b.1 ∧ val G b.1.1 = x := by
  obtain ⟨b, p, -, h, e⟩ := mem_val.1 h
  have hd : Dom a.1 ⟨b, (comp_mem h).1⟩ := ⟨⟨p, (comp_mem h).2⟩, h⟩
  exact ⟨⟨_, hd.name.1⟩, hd, e⟩

/-- `p ⊩ φ(v)` for a formula with free variables only. -/
def Fo (P le : M) (φ : Language.set.Formula α) (v : α → M) (p : M) : Prop :=
  Forces P le φ v (fun i ↦ i.elim0) p

lemma truth_Fo (hg : Ground P le) {G : ZFSet.{u}} (hG : Generic P le G)
    (φ : Language.set.Formula α) (v : α → Nm P) : φ.Realize (fun i ↦ vl G (v i)) ↔
      ∃ p : M, p.1 ∈ G ∧ Fo P le φ (fun i ↦ (v i).1) p := by
  have := truth hg hG φ v (fun i ↦ i.elim0)
  rw [Formula.Realize, Subsingleton.elim (default : Fin 0 → Ext P G) fun i ↦ vl G i.elim0, this]
  unfold Fo
  rw [Subsingleton.elim (fun i : Fin 0 ↦ (i.elim0 : Nm P).1) fun i ↦ i.elim0]

lemma dfb_Fo {α : Type*} (φ : Language.set.Formula α) {γ : Type*} (V : α → (γ → M) → M)
    (hV : ∀ i, DfbF Set.univ (V i)) {f : (γ → M) → M} (hf : DfbF Set.univ f) :
    Dfb Set.univ fun w ↦ Fo P le φ (fun i ↦ V i w) (f w) :=
  Dfb.congr (dfb_Forces (P := P) (le := le) (Set.mem_univ _) (Set.mem_univ _) φ V
    (fun i _ ↦ (i.elim0 : M)) f hV (fun i ↦ i.elim0) hf) fun w ↦ by
      unfold Fo
      rw [Subsingleton.elim (fun i : Fin 0 ↦ (i.elim0 : M)) fun i ↦ i.elim0]

/-- The claims of the forcing theorem for `b ∈ a`. -/
lemma truth_in (hg : Ground P le) {G : ZFSet.{u}} (hG : Generic P le G) (a b : Nm P) :
    (∃ p : M, p.1 ∈ G ∧ MemF P le a.1 b.1 p) ↔ val G a.1.1 ∈ val G b.1.1 :=
  truth_mem hg hG fun c s hc ↦ by
    obtain ⟨_, -, hb⟩ := b.2
    exact truth_eq hg hG _ a.1 c rfl a.2 (hb _ _ hc)

/-! ### Step 1 -/

lemma generic_mem {G : ZFSet.{u}} (hG : Generic P le G) : G ∈ Ext P G := by
  -- the name `Γ = {(p̌, p) : p ∈ P}`
  obtain ⟨B, hB⟩ := replace (R := fun p c ↦ c = chk P p) (by dfb [DfbF.chk P ?_]) P
    fun p _ ↦ ⟨_, rfl, fun _ h ↦ h⟩
  obtain ⟨n, -, hn⟩ := mkName (P := P) (Q := fun c p ↦ c = chk P p ∧ p.1 ∈ P.1)
    (by dfb [DfbF.chk P ?_, DfbF.const (Set.mem_univ P)]) B (by
      rintro c p ⟨rfl, hp⟩
      obtain ⟨c, hc, rfl⟩ := hB p hp
      exact ⟨rank_lt_of_mem hc, isName_check _ _, hp⟩)
  have : val G n.1.1 = G := by
    ext x
    rw [hn]
    constructor
    · rintro ⟨c, p, hp, ⟨rfl, -⟩, rfl⟩
      exact (val_check (generic_meet hG) p.1).symm ▸ hp
    · intro hx
      have hxP := hG.subset hx
      exact ⟨_, el hxP, hx, ⟨rfl, hxP⟩, val_check (generic_meet hG) x⟩
  exact mem_range.2 ⟨n, this⟩

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma ext_countable (hc : (M : Set ZFSet.{u}).Countable) (G : ZFSet.{u}) :
    (Ext P G : Set ZFSet.{u}).Countable := by
  have : Countable M := hc.to_subtype
  have h : (Ext P G : Set ZFSet.{u}) = Set.range fun a : Nm P ↦ val G a.1.1 := coe_range _
  exact h ▸ Set.countable_range _

/-! ### Step 2 -/

/-- The name `{(a, p), (b, p) : p ∈ P}` exists in `M`. -/
lemma exists_upn (P a b : M) : ∃ s : M, ∀ t : M, t.1 ∈ s.1 ↔
    ∃ c p : M, t = pr c p ∧ (c = a ∨ c = b) ∧ p.1 ∈ P.1 := by
  refine collect (by dfb [DfbF.const (Set.mem_univ _)]) (pr (pr (pr a b) P) (pr a b)) ?_
  rintro t ⟨c, p, rfl, h, hp⟩
  refine pr_rank ?_ (rank_lt_of_mem hp).le
  rw [rank_pr]
  rcases h with rfl | rfl
  exacts [((le_max_left _ _).trans (le_succ _)).trans (le_succ _),
    ((le_max_right _ _).trans (le_succ _)).trans (le_succ _)]

/-- The name `{(a, p), (b, p) : p ∈ P}`. -/
noncomputable def upn (P a b : M) : M := (exists_upn P a b).choose

lemma mem_upn {P a b t : M} : t.1 ∈ (upn P a b).1 ↔
    ∃ c p : M, t = pr c p ∧ (c = a ∨ c = b) ∧ p.1 ∈ P.1 := (exists_upn P a b).choose_spec t

lemma DfbF.upn (P : M) {f g : (γ → M) → M} (hf : DfbF Set.univ f) (hg : DfbF Set.univ g) :
    DfbF Set.univ fun v ↦ upn P (f v) (g v) := by
  refine Set.DefinableFun.comp (f := fun w : Fin 2 → M ↦ Extension.upn P (w 0) (w 1))
    (g := fun v ↦ ![f v, g v]) (fun i ↦ by fin_cases i <;> assumption) ?_
  refine DfbF.of_graph (Dfb.congr (p := fun w ↦ ∀ t : M, t.1 ∈ (w none).1 ↔
    ∃ c p : M, t = ModelsOfSetTheory.pr c p ∧ (c = w (some 0) ∨ c = w (some 1)) ∧ p.1 ∈ P.1)
    (by dfb [DfbF.const (Set.mem_univ P)]) fun w ↦ ?_)
  rw [eq_comm, ext_iff']
  exact forall_congr' fun t ↦ by rw [mem_upn]

lemma isName_upn {a b : M} (ha : IsName P.1 a.1) (hb : IsName P.1 b.1) :
    IsName P.1 (upn P a b).1 := by
  refine .mk _ (fun w hw ↦ ?_) fun c p h ↦ ?_
  · obtain ⟨c, p, h, -, hp⟩ := mem_upn.1 (show (el hw).1 ∈ _ from hw)
    exact ⟨c.1, p.1, hp, congrArg Subtype.val h⟩
  · obtain ⟨c', p', h, hc, -⟩ := mem_upn.1 (show (el h).1 ∈ _ from h)
    rw [(pair_inj.1 (congrArg Subtype.val h : pair c p = pair c'.1 p'.1)).1]
    rcases hc with rfl | rfl <;> assumption

lemma val_upn {G : ZFSet.{u}} (hG : Generic P le G) (a b : M) :
    val G (upn P a b).1 = {val G a.1, val G b.1} := by
  ext x
  rw [mem_val, mem_pair]
  constructor
  · rintro ⟨c, p, -, h, rfl⟩
    obtain ⟨c', p', h, hc, -⟩ := mem_upn.1 (show (el h).1 ∈ _ from h)
    rw [(pair_inj.1 (congrArg Subtype.val h : pair c p = pair c'.1 p'.1)).1]
    rcases hc with rfl | rfl <;> simp
  · obtain ⟨p, hp⟩ := hG.nonempty
    have hpP := hG.subset hp
    rintro (rfl | rfl)
    exacts [⟨a.1, p.1, hp, mem_upn.2 ⟨a, p, rfl, .inl rfl, hpP⟩, rfl⟩,
      ⟨b.1, p.1, hp, mem_upn.2 ⟨b, p, rfl, .inr rfl, hpP⟩, rfl⟩]

/-- The name for the ordered pair of the values of `a` and `b`. -/
noncomputable def opn (P a b : M) : M := upn P (upn P a a) (upn P a b)

lemma val_opn {G : ZFSet.{u}} (hG : Generic P le G) (a b : M) :
    val G (opn P a b).1 = pair (val G a.1) (val G b.1) := by
  rw [opn, val_upn hG, val_upn hG, val_upn hG, pair_eq_singleton, pair]

section Axioms
variable (hg : Ground P le) {G : ZFSet.{u}} (hG : Generic P le G)
include hg hG

omit hg in
lemma ext_pairing (x y : Ext P G) : ∃ z : Ext P G, x.1 ∈ z.1 ∧ y.1 ∈ z.1 := by
  obtain ⟨a, ha⟩ := mem_range.1 x.2
  obtain ⟨b, hb⟩ := mem_range.1 y.2
  have h := val_upn hG a.1 b.1
  refine ⟨vl G ⟨upn P a.1 b.1, isName_upn a.2 b.2⟩, ?_, ?_⟩
  · show x.1 ∈ val G (upn P a.1 b.1).1
    rw [h, ← ha]; simp
  · show y.1 ∈ val G (upn P a.1 b.1).1
    rw [h, ← hb]; simp

omit hg in
lemma ext_union (x : Ext P G) : ∃ z : Ext P G, ∀ y, y ∈ z.1 ↔ ∃ w ∈ x.1, y ∈ w := by
  obtain ⟨a, ha⟩ := mem_range.1 x.2
  obtain ⟨n, -, hn⟩ := mkName (P := P) (Q := fun d p ↦ ∃ b q r : M, (pr b q).1 ∈ a.1.1 ∧
      (pr d r).1 ∈ b.1 ∧ Le P le p q ∧ Le P le p r)
    (by dfb [dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_, DfbF.const (Set.mem_univ _)]) a.1 (by
      rintro d p ⟨b, q, r, h1, h2, h3, -⟩
      have hb := Dom.name (a := a) ⟨q, h1⟩
      have hd := Dom.name (a := ⟨b, hb.1⟩) ⟨r, h2⟩
      exact ⟨hd.2.trans hb.2, hd.1, h3.1⟩)
  refine ⟨vl G n, fun y ↦ (hn G y).trans ?_⟩
  rw [← ha]
  constructor
  · rintro ⟨d, p, hp, ⟨b, q, r, h1, h2, h3, h4⟩, rfl⟩
    exact ⟨val G b.1, mem_val.2 ⟨_, _, hG.up p q hp h3, h1, rfl⟩,
      mem_val.2 ⟨_, _, hG.up p r hp h4, h2, rfl⟩⟩
  · rintro ⟨w, hw, hy⟩
    obtain ⟨b, q, hq, h1, rfl⟩ := mem_val.1 hw
    obtain ⟨hb, hqM⟩ := comp_mem h1
    obtain ⟨d, r, hr, h2, rfl⟩ := mem_val.1 hy
    obtain ⟨hd, hrM⟩ := comp_mem (z := ⟨b, hb⟩) h2
    obtain ⟨p, hp, h3, h4⟩ := hG.directed ⟨q, hqM⟩ ⟨r, hrM⟩ hq hr
    exact ⟨⟨d, hd⟩, p, hp, ⟨⟨b, hb⟩, ⟨q, hqM⟩, ⟨r, hrM⟩, h1, h2, h3, h4⟩, rfl⟩

/-! ### Step 3 -/

lemma ext_separation {n : ℕ} (φ : Language.set.Formula (Fin n ⊕ Fin 1)) (v : Fin n → Ext P G)
    (z : Ext P G) : ∃ y : Ext P G, ∀ x : Ext P G,
      x.1 ∈ y.1 ↔ x.1 ∈ z.1 ∧ φ.Realize (Sum.elim v ![x]) := by
  obtain ⟨a, ha⟩ := mem_range.1 z.2
  choose u hu using fun i ↦ mem_range.1 (v i).2
  have hv : v = fun i ↦ vl G (u i) := funext fun i ↦ Subtype.ext (hu i).symm
  have ht : ∀ b : Nm P, φ.Realize (Sum.elim v ![vl G b]) ↔
      ∃ p : M, p.1 ∈ G ∧ Fo P le φ (Sum.elim (fun i ↦ (u i).1) ![b.1]) p := by
    intro b
    have := truth_Fo hg hG φ (Sum.elim u ![b])
    convert this using 2
    · rw [hv]; ext i; rcases i with i | i
      · rfl
      · fin_cases i; rfl
    · ext p
      refine and_congr_right fun _ ↦ iff_of_eq (congrArg (fun w ↦ Fo P le φ w p) (funext fun i ↦ ?_))
      rcases i with i | i
      · rfl
      · fin_cases i; rfl
  obtain ⟨c, -, hc⟩ := mkName (P := P) (Q := fun b p ↦ Dom a.1 b ∧ p.1 ∈ P.1 ∧ MemF P le b a.1 p ∧
      Fo P le φ (Sum.elim (fun i ↦ (u i).1) ![b]) p) (by
      refine .and (dfb_Dom _ (.proj _)) (.and (.mem (.proj _) (.const (Set.mem_univ _))) (.and
        (dfb_MemF (Set.mem_univ _) (Set.mem_univ _) (.proj _) (.const (Set.mem_univ _)) (.proj _))
        (dfb_Fo φ (fun i w ↦ Sum.elim (fun i ↦ (u i).1) ![w 0] i) (fun i ↦ ?_) (.proj _))))
      rcases i with i | i
      · exact .const (Set.mem_univ _)
      · fin_cases i; exact .proj 0) a.1 (fun b p h ↦ ⟨h.1.name.2, h.1.name.1, h.2.1⟩)
  refine ⟨vl G c, fun x ↦ (hc G x.1).trans ?_⟩
  rw [← ha]
  constructor
  · rintro ⟨b, p, hp, ⟨h1, -, h3, h4⟩, e⟩
    obtain rfl : vl G ⟨b, h1.name.1⟩ = x := Subtype.ext e
    exact ⟨(truth_in hg hG ⟨b, h1.name.1⟩ a).1 ⟨p, hp, h3⟩, (ht ⟨b, h1.name.1⟩).2 ⟨p, hp, h4⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨b, hb, e⟩ := exists_dom h1
    obtain rfl : vl G b = x := Subtype.ext e
    obtain ⟨p, hp, h3⟩ := (truth_in hg hG b a).2 h1
    obtain ⟨q, hq, h4⟩ := (ht b).1 h2
    obtain ⟨r, hr, h5, h6⟩ := hG.directed p q hp hq
    exact ⟨b.1, r, hr, ⟨hb, h5.1, mem_mono hg h3 h5, mono hg φ _ _ h4 h6⟩, rfl⟩

/-! ### Step 4 -/

lemma ext_replacement {n : ℕ} (φ : Language.set.Formula (Fin n ⊕ Fin 2)) (v : Fin n → Ext P G)
    (z : Ext P G) (h : ∀ x : Ext P G, x.1 ∈ z.1 → ∃ y, φ.Realize (Sum.elim v ![x, y])) :
    ∃ s : Ext P G, ∀ x : Ext P G, x.1 ∈ z.1 → ∃ y : Ext P G, y.1 ∈ s.1 ∧
      φ.Realize (Sum.elim v ![x, y]) := by
  obtain ⟨a, ha⟩ := mem_range.1 z.2
  choose u hu using fun i ↦ mem_range.1 (v i).2
  have hv : v = fun i ↦ vl G (u i) := funext fun i ↦ Subtype.ext (hu i).symm
  let W : M → M → M → Prop := fun b p c ↦ IsName P.1 c.1 ∧
    Fo P le φ (Sum.elim (fun i ↦ (u i).1) ![b, c]) p
  have ht : ∀ b c : Nm P, φ.Realize (Sum.elim v ![vl G b, vl G c]) ↔
      ∃ p : M, p.1 ∈ G ∧ W b.1 p c.1 := by
    intro b c
    have := truth_Fo hg hG φ (Sum.elim u ![b, c])
    convert this using 2
    · rw [hv]; ext i; rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    · ext p
      refine and_congr_right fun _ ↦ (and_iff_right c.2).trans
        (iff_of_eq (congrArg (fun w ↦ Fo P le φ w p) (funext fun i ↦ ?_)))
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
  have hW : Dfb Set.univ fun w : Fin 3 → M ↦ W (w 0) (w 1) (w 2) := by
    refine .and (dfb_IsName (Set.mem_univ _) (.proj _))
      (dfb_Fo φ (fun i w ↦ Sum.elim (fun i ↦ (u i).1) ![w 0, w 2] i) (fun i ↦ ?_) (.proj _))
    rcases i with i | i
    · exact .const (Set.mem_univ _)
    · fin_cases i
      exacts [.proj 0, .proj 2]
  -- the pairs `(b, p)`, and for each of them the least rank of a name `c` with `p ⊩ φ(b, c, u)`
  obtain ⟨Z, hZ⟩ := collect (p := fun t ↦ ∃ b p, t = pr b p ∧ Dom a.1 b ∧ p.1 ∈ P.1)
    (by dfb [dfb_Dom a.1 ?_, DfbF.const (Set.mem_univ P)]) (pr (pr a.1 P) a.1) (by
      rintro t ⟨b, p, rfl, hb, hp⟩
      exact pr_rank hb.name.2.le (rank_lt_of_mem hp).le)
  let R : M → M → Prop := fun t o ↦ ∃ b p, t = pr b p ∧
    ((∃ c, W b p c ∧ o = rk c ∧ ∀ c', W b p c' → ¬ rank c'.1 < rank c.1) ∨
      ((¬ ∃ c, W b p c) ∧ o = zero))
  obtain ⟨B, hB⟩ := replace (R := R)
    (by dfb [hW.comp₃ ?_ ?_ ?_, dfb_rank ?_ ?_, DfbF.rk ?_, DfbF.const (Set.mem_univ zero)]) Z (by
      intro t ht
      obtain ⟨b, p, rfl, -, -⟩ := (hZ t).1 ht
      by_cases hc : ∃ c, W b p c
      · have hne : {o : Ordinal.{u} | ∃ c, W b p c ∧ rank c.1 = o}.Nonempty := by
          obtain ⟨c, hc⟩ := hc; exact ⟨_, c, hc, rfl⟩
        obtain ⟨c, hc', e⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) _ hne
        have hmin : ∀ c', W b p c' → ¬ rank c'.1 < rank c.1 := fun c' h' ↦ by
          rw [e]
          exact WellFounded.not_lt_min wellFounded_lt {o | ∃ c, W b p c ∧ rank c.1 = o} ⟨c', h', rfl⟩
        refine ⟨rk c, ⟨b, p, rfl, .inl ⟨c, hc', rfl, hmin⟩⟩, ?_⟩
        rintro o ⟨b', p', h, ⟨d, hd, rfl, hd'⟩ | ⟨hn, -⟩⟩ <;> obtain ⟨rfl, rfl⟩ := pr_inj.1 h
        · have : rank d.1 = rank c.1 := le_antisymm (not_lt.1 (hd' c hc')) (not_lt.1 (hmin d hd))
          exact Subtype.ext (congrArg Ordinal.toZFSet this)
        · exact absurd hc hn
      · refine ⟨zero, ⟨b, p, rfl, .inr ⟨hc, rfl⟩⟩, ?_⟩
        rintro o ⟨b', p', h, ⟨d, hd, -⟩ | ⟨-, e⟩⟩ <;> obtain ⟨rfl, rfl⟩ := pr_inj.1 h
        · exact absurd ⟨d, hd⟩ hc
        · exact e)
  -- the name `e = {(c, p) : c ∈ S, p ∈ P}` for the set `S` of the names below this bound
  obtain ⟨e, -, he⟩ := mkName (P := P) (Q := fun c p ↦ rank c.1 < rank B.1 ∧ IsName P.1 c.1 ∧
    p.1 ∈ P.1) (by dfb [dfb_rank ?_ ?_, dfb_IsName (Set.mem_univ _) ?_, DfbF.const (Set.mem_univ _)])
    B fun c p h ↦ h
  refine ⟨vl G e, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := h x hx
  rw [← ha] at hx
  obtain ⟨b, hb, eb⟩ := exists_dom hx
  obtain rfl : vl G b = x := Subtype.ext eb
  obtain ⟨c', hc'⟩ := mem_range.1 y.2
  obtain rfl : vl G c' = y := Subtype.ext hc'
  obtain ⟨p, hp, hW'⟩ := (ht b c').1 hy
  have hpP := hG.subset hp
  obtain ⟨o, ho, b', p', h', ⟨c, hc, rfl, -⟩ | ⟨hn, -⟩⟩ :=
    hB (pr b.1 p) ((hZ _).2 ⟨_, _, rfl, hb, hpP⟩) <;> obtain ⟨rfl, rfl⟩ := pr_inj.1 h'
  · have hr : rank c.1 < rank B.1 := by
      have := rank_lt_of_mem ho
      rwa [show (rk c).1 = (rank c.1).toZFSet from rfl, Ordinal.rank_toZFSet] at this
    exact ⟨vl G ⟨c, hc.1⟩, (he G _).2 ⟨c, p, hp, ⟨hr, hc.1, hpP⟩, rfl⟩,
      (ht b ⟨c, hc.1⟩).2 ⟨p, hp, hc⟩⟩
  · exact absurd ⟨_, hW'⟩ hn

/-! ### Step 5 -/

lemma ext_power (x : Ext P G) : ∃ y : Ext P G, ∀ z : Ext P G, z.1 ⊆ x.1 → z.1 ∈ y.1 := by
  obtain ⟨a, ha⟩ := mem_range.1 x.2
  -- `d ⊆ dom a × P`
  let S : M → Prop := fun d ↦ ∀ w : M, w.1 ∈ d.1 → ∃ b p, w = pr b p ∧ Dom a.1 b ∧ p.1 ∈ P.1
  have hS : ∀ d, S d → IsName P.1 d.1 := fun d hd ↦ .mk _ (fun w hw ↦ by
      obtain ⟨b, p, h, -, hp⟩ := hd (el hw) hw
      exact ⟨b.1, p.1, hp, congrArg Subtype.val h⟩) fun b p h ↦ by
      obtain ⟨b', p', h, hb, -⟩ := hd (el h) h
      exact (pair_inj.1 (congrArg Subtype.val h : pair b p = pair b'.1 p'.1)).1 ▸ hb.name.1
  let Y := pr (pr a.1 P) a.1
  obtain ⟨e, -, he⟩ := mkName (P := P) (Q := fun d p ↦ S d ∧ p.1 ∈ P.1)
    (by dfb [dfb_Dom a.1 ?_, DfbF.const (Set.mem_univ P)]) (suc Y) (by
      rintro d p ⟨hd, hp⟩
      refine ⟨lt_of_le_of_lt (rank_le_iff.2 fun w hw ↦ ?_)
        (rank_lt_of_mem (mem_suc (t := Y).2 (.inl rfl))), hS d hd, hp⟩
      obtain ⟨b, p, h, hb, hp⟩ := hd (el hw) hw
      rw [show w = (pr b p).1 from congrArg Subtype.val h]
      exact pr_rank hb.name.2.le (rank_lt_of_mem hp).le)
  refine ⟨vl G e, fun z hz ↦ (he G z.1).2 ?_⟩
  obtain ⟨c, hc⟩ := mem_range.1 z.2
  -- the name `d = {(b, p) : b ∈ dom a, p ⊩ b ∈ c}`
  obtain ⟨d, hd, hdv⟩ := mkName (P := P) (Q := fun b p ↦ Dom a.1 b ∧ p.1 ∈ P.1 ∧
      MemF P le b c.1 p)
      (by
        dfb [dfb_Dom a.1 ?_, DfbF.const (Set.mem_univ _),
          dfb_MemF (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ ?_]) a.1
      fun b p h ↦ ⟨h.1.name.2, h.1.name.1, h.2.1⟩
  obtain ⟨q, hq⟩ := hG.nonempty
  refine ⟨d.1, q, hq, ⟨fun w hw ↦ ?_, hG.subset hq⟩, ?_⟩
  · obtain ⟨b, p, h, h1, h2, -⟩ := (hd w).1 hw
    exact ⟨b, p, h, h1, h2⟩
  · ext y
    rw [hdv, ← hc]
    constructor
    · rintro ⟨b, p, hp, ⟨h1, -, h3⟩, rfl⟩
      exact (truth_in hg hG ⟨b, h1.name.1⟩ c).1 ⟨p, hp, h3⟩
    · intro hy
      obtain ⟨b, hb, rfl⟩ := exists_dom (a := a) (by
        have : y ∈ x.1 := hz (hc ▸ hy)
        rwa [← ha] at this)
      obtain ⟨p, hp, h⟩ := (truth_in hg hG b c).2 hy
      exact ⟨b.1, p, hp, ⟨hb, hG.subset hp, h⟩, rfl⟩

/-- The axioms of ZF are true in `M[G]`. -/
theorem ext_zf : Ext P G ⊨ Theory.zf := by
  have htr := ext_transitive P G
  have hsub := ground_sub hG
  simp only [Theory.zf_model_iff, set.realize_pairing, set.realize_union, set.realize_powerSet,
    set.realize_infinity, set.realize_separation, set.realize_replacement, relMap_mem_coe,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨htr.realize_extensionality, htr.realize_emptySet_iff.2 ?_, ext_pairing hG, fun F ↦ ?_,
    fun x ↦ ?_, ?_, realize_foundation_coe _, fun n φ v z ↦ ext_separation hg hG φ v z,
    fun n φ v z h ↦ ext_replacement hg hG φ v z fun x hx ↦ (h x hx).exists⟩
  · exact hsub (by rw [← zero_val (M := M)]; exact zero.2)
  · obtain ⟨z, hz⟩ := ext_union hG F
    exact ⟨z, fun Y x h1 h2 ↦ (hz x.1).2 ⟨Y.1, h2, h1⟩⟩
  · obtain ⟨y, hy⟩ := ext_power hg hG x
    exact ⟨y, fun z hz ↦ hy z fun w hw ↦ hz ⟨w, htr.mem_trans hw z.2⟩ hw⟩
  · -- the set `ω` of `M`
    refine ⟨⟨(om : M).1, hsub om.2⟩, ⟨⟨(zero : M).1, hsub zero.2⟩,
      (mem_om (x := (zero : M))).2 ⟨0, rfl⟩, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
    · exact notMem_empty z.1 (zero_val (M := M) ▸ hz)
    · obtain ⟨n, hn⟩ := mem_om.1 (show (el (y := (om : M)) hy).1 ∈ _ from hy)
      refine ⟨⟨(num (n + 1) : M).1, hsub (num (n + 1)).2⟩,
        (mem_om (x := (num (n + 1) : M))).2 ⟨n + 1, rfl⟩, fun z ↦ ?_⟩
      have e : y.1 = (num n : M).1 := congrArg Subtype.val hn
      show z.1 ∈ insert (num n : M).1 (num n : M).1 ↔ _
      rw [mem_insert_iff, ← e, Subtype.ext_iff, or_comm]

end Axioms

/-! ### Step 6 -/

/-- If every nonempty subset in `M` of `D` has a least element for `r`, then `r` is total on `D`. -/
lemma total_of_least {D r : M} (h : ∀ y : M, (∃ a : M, a.1 ∈ y.1) →
    (∀ a : M, a.1 ∈ y.1 → a.1 ∈ D.1) → ∃ m : M, m.1 ∈ y.1 ∧
      ∀ b : M, b.1 ∈ y.1 → b = m ∨ pair m.1 b.1 ∈ r.1) (b c : M) (hb : b.1 ∈ D.1)
    (hc : c.1 ∈ D.1) (hne : b ≠ c) : (pr b c).1 ∈ r.1 ∨ (pr c b).1 ∈ r.1 := by
  obtain ⟨m, hm, hm'⟩ := h ⟨{b.1, c.1}, tr.insert_singleton_mem b.2 c.2⟩ ⟨b, by simp⟩
    (fun a ha ↦ by rcases mem_pair.1 ha with h | h <;> rw [h] <;> assumption)
  rcases mem_pair.1 hm with h | h
  · obtain rfl : m = b := Subtype.ext h
    exact .inl ((hm' c (by simp)).resolve_left hne.symm)
  · obtain rfl : m = c := Subtype.ext h
    exact .inr ((hm' b (by simp)).resolve_left hne)

/-- From the axiom of choice in `M`: for `D ∈ M` there is a map in `M` from ordinals onto `D`. It is
given as a set `f` of pairs of an ordinal and an element of `D`. The ordinal of `b` is the set of the
ordinals of the elements before `b` in a well-order in `M`, by recursion in `M`. -/
lemma enumerate (hAC : M ⊨ wellOrdering) (D : M) : ∃ f : M,
    (∀ w : M, w.1 ∈ f.1 → ∃ y b : M, w = pr y b ∧ y.1.IsOrdinal ∧ b.1 ∈ D.1) ∧
    (∀ y b b' : M, (pr y b).1 ∈ f.1 → (pr y b').1 ∈ f.1 → b = b') ∧
    ∀ b : M, b.1 ∈ D.1 → ∃ y : M, (pr y b).1 ∈ f.1 := by
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (realize_wellOrdering tr).1 hAC D
  -- least elements of definable parts
  have least : ∀ {p : M → Prop}, Dfb Set.univ (fun v : Fin 1 → M ↦ p (v 0)) →
      (∃ b : M, b.1 ∈ D.1 ∧ p b) → ∃ m : M, m.1 ∈ D.1 ∧ p m ∧
        ∀ b : M, b.1 ∈ D.1 → (pr b m).1 ∈ r.1 → ¬ p b := by
    intro p hp ⟨b, hb, h⟩
    obtain ⟨Z, hZ⟩ := separate hp D
    obtain ⟨m, hm, hm'⟩ := hr3 Z ⟨b, (hZ b).2 ⟨hb, h⟩⟩ fun a ha ↦ ((hZ a).1 ha).1
    refine ⟨m, ((hZ m).1 hm).1, ((hZ m).1 hm).2, fun c hc hcm hpc ↦ ?_⟩
    rcases hm' c ((hZ c).2 ⟨hc, hpc⟩) with rfl | h'
    · exact hr1 _ hcm
    · exact hr1 _ (hr2 _ _ _ h' hcm)
  have tri := total_of_least hr3
  let Good : M → M → Prop := fun g b ↦ (∀ c y : M, (pr c y).1 ∈ g.1 → c.1 ∈ D.1 ∧ (pr c b).1 ∈ r.1 ∧
      ∀ t : M, t.1 ∈ y.1 ↔ ∃ c' : M, (pr c' c).1 ∈ r.1 ∧ (pr c' t).1 ∈ g.1) ∧
    ∀ c : M, c.1 ∈ D.1 → (pr c b).1 ∈ r.1 → ∃ y : M, (pr c y).1 ∈ g.1
  have hGood : Dfb Set.univ fun v : Fin 2 → M ↦ Good (v 0) (v 1) := by
    dfb [DfbF.const (Set.mem_univ _)]
  -- two partial maps agree
  have uniq : ∀ g b g' b', Good g b → Good g' b' → ∀ c y y' : M, (pr c y).1 ∈ g.1 →
      (pr c y').1 ∈ g'.1 → y = y' := by
    intro g b g' b' h h' c y y' hy hy'
    by_contra hne
    obtain ⟨m, hm, ⟨z, z', hz, hz', hzz⟩, hmin⟩ := least
      (p := fun c ↦ ∃ y y' : M, (pr c y).1 ∈ g.1 ∧ (pr c y').1 ∈ g'.1 ∧ y ≠ y')
      (by simp only [ne_eq]; dfb [DfbF.const (Set.mem_univ _)])
      ⟨c, (h.1 c y hy).1, y, y', hy, hy', hne⟩
    refine hzz (ext_iff'.2 fun t ↦ ?_)
    rw [(h.1 m z hz).2.2, (h'.1 m z' hz').2.2]
    refine exists_congr fun c' ↦ and_congr_right fun hc' ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hD := (h.1 _ _ k).1
      obtain ⟨t', ht'⟩ := h'.2 c' hD (hr2 _ _ _ hc' (h'.1 m z' hz').2.1)
      have := not_not.1 fun e ↦ hmin c' hD hc' ⟨t, t', k, ht', e⟩
      exact this ▸ ht'
    · have hD := (h'.1 _ _ k).1
      obtain ⟨t', ht'⟩ := h.2 c' hD (hr2 _ _ _ hc' (h.1 m z hz).2.1)
      have := not_not.1 fun e ↦ hmin c' hD hc' ⟨t', t, ht', k, e⟩
      exact this ▸ ht'
  -- the ordinal of `b`
  let Val : M → M → Prop := fun b y ↦ ∃ g, Good g b ∧ ∀ t : M, t.1 ∈ y.1 ↔ ∃ c, (pr c t).1 ∈ g.1
  have hVal : Dfb Set.univ fun v : Fin 2 → M ↦ Val (v 0) (v 1) := by dfb [hGood.comp₂ ?_ ?_]
  have hV1 : ∀ b, (∃ g, Good g b) → ∃! y, Val b y := by
    rintro b ⟨g, hg⟩
    obtain ⟨y, hy⟩ := collect (p := fun t ↦ ∃ c, (pr c t).1 ∈ g.1)
      (by dfb [DfbF.const (Set.mem_univ _)]) g fun t ⟨c, h⟩ ↦ (mem_of_pr h).2
    refine ⟨y, ⟨g, hg, hy⟩, fun y' ⟨g', hg', hy'⟩ ↦ ext_iff'.2 fun t ↦ ?_⟩
    rw [hy, hy']
    refine exists_congr fun c ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨h1, h2, -⟩ := hg'.1 _ _ k
      obtain ⟨t', ht'⟩ := hg.2 c h1 h2
      exact uniq _ _ _ _ hg hg' c t' t ht' k ▸ ht'
    · obtain ⟨h1, h2, -⟩ := hg.1 _ _ k
      obtain ⟨t', ht'⟩ := hg'.2 c h1 h2
      exact uniq _ _ _ _ hg' hg c t' t ht' k ▸ ht'
  -- a partial map consists of the pairs of `c` and its ordinal
  have hchar : ∀ g b, Good g b → (∀ c : M, c.1 ∈ D.1 → (pr c b).1 ∈ r.1 → ∃ g, Good g c) →
      ∀ c y : M, (pr c y).1 ∈ g.1 ↔ c.1 ∈ D.1 ∧ (pr c b).1 ∈ r.1 ∧ Val c y := by
    intro g b hg hex c y
    have fwd : ∀ y, (pr c y).1 ∈ g.1 → c.1 ∈ D.1 ∧ (pr c b).1 ∈ r.1 ∧ Val c y := by
      intro y h
      obtain ⟨h1, h2, h3⟩ := hg.1 c y h
      obtain ⟨g', hg'⟩ := hex c h1 h2
      refine ⟨h1, h2, g', hg', fun t ↦ (h3 t).trans (exists_congr fun c' ↦ ⟨fun ⟨k1, k2⟩ ↦ ?_,
        fun k ↦ ?_⟩)⟩
      · obtain ⟨t', ht'⟩ := hg'.2 c' (hg.1 _ _ k2).1 k1
        exact uniq _ _ _ _ hg' hg c' t' t ht' k2 ▸ ht'
      · obtain ⟨k1, k2, -⟩ := hg'.1 _ _ k
        obtain ⟨t', ht'⟩ := hg.2 c' k1 (hr2 _ _ _ k2 h2)
        exact ⟨k2, uniq _ _ _ _ hg hg' c' t' t ht' k ▸ ht'⟩
    refine ⟨fwd y, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
    obtain ⟨y', hy'⟩ := hg.2 c h1 h2
    exact (hV1 c (hex c h1 h2)).unique (fwd y' hy').2.2 h3 ▸ hy'
  -- there is a partial map for every `b`
  have hex : ∀ b : M, b.1 ∈ D.1 → ∃ g, Good g b := by
    by_contra hne
    simp only [not_forall] at hne
    obtain ⟨b, hb, hne⟩ := hne
    obtain ⟨m, hm, hm', hmin⟩ := least (p := fun b ↦ ¬ ∃ g, Good g b) (by dfb [hGood.comp₂ ?_ ?_])
      ⟨b, hb, hne⟩
    have hlow : ∀ c : M, c.1 ∈ D.1 → (pr c m).1 ∈ r.1 → ∃ g, Good g c :=
      fun c hc h ↦ not_not.1 (hmin c hc h)
    obtain ⟨Dm, hDm⟩ := separate (p := fun c ↦ (pr c m).1 ∈ r.1)
      (by dfb [DfbF.const (Set.mem_univ _)]) D
    obtain ⟨s, hs⟩ := replace hVal Dm fun c hc ↦ hV1 c (hlow c ((hDm c).1 hc).1 ((hDm c).1 hc).2)
    obtain ⟨g, hg⟩ := collect (p := fun w ↦ ∃ c y, w = pr c y ∧ c.1 ∈ D.1 ∧ (pr c m).1 ∈ r.1 ∧
        Val c y) (by dfb [hVal.comp₂ ?_ ?_, DfbF.const (Set.mem_univ _)]) (pr (pr D s) D) (by
          rintro w ⟨c, y, rfl, h1, h2, h3⟩
          obtain ⟨y', hy', h4⟩ := hs c ((hDm c).2 ⟨h1, h2⟩)
          obtain rfl := (hV1 c (hlow c h1 h2)).unique h3 h4
          exact pr_rank (rank_lt_of_mem h1).le (rank_lt_of_mem hy').le)
    have hgp : ∀ c y : M, (pr c y).1 ∈ g.1 ↔ c.1 ∈ D.1 ∧ (pr c m).1 ∈ r.1 ∧ Val c y := by
      intro c y
      rw [hg]
      constructor
      · rintro ⟨c', y', h, k⟩; obtain ⟨rfl, rfl⟩ := pr_inj.1 h; exact k
      · exact fun k ↦ ⟨c, y, rfl, k⟩
    refine hm' ⟨g, fun c y h ↦ ?_, fun c h1 h2 ↦ ?_⟩
    · obtain ⟨h1, h2, g', hg', h3⟩ := (hgp c y).1 h
      refine ⟨h1, h2, fun t ↦ (h3 t).trans (exists_congr fun c' ↦ ?_)⟩
      rw [hchar g' c hg' (fun c' k1 k2 ↦ hlow c' k1 (hr2 _ _ _ k2 h2)), hgp]
      exact ⟨fun ⟨k1, k2, k3⟩ ↦ ⟨k2, k1, hr2 _ _ _ k2 h2, k3⟩, fun ⟨k1, k2, _, k3⟩ ↦ ⟨k2, k1, k3⟩⟩
    · obtain ⟨y, hy, -⟩ := hV1 c (hlow c h1 h2)
      exact ⟨y, (hgp c y).2 ⟨h1, h2, hy⟩⟩
  -- the ordinal of `b` consists of the ordinals of the elements before `b`
  have hV2 : ∀ b y, b.1 ∈ D.1 → Val b y → ∀ t : M, t.1 ∈ y.1 ↔
      ∃ c : M, c.1 ∈ D.1 ∧ (pr c b).1 ∈ r.1 ∧ Val c t := by
    rintro b y hb ⟨g, hg, h⟩ t
    rw [h]
    exact exists_congr fun c ↦ hchar g b hg (fun c h _ ↦ hex c h) c t
  have hV3 : ∀ b y, b.1 ∈ D.1 → Val b y → y.1.IsTransitive := by
    intro b y hb hy t ht s hs
    obtain ⟨c, h1, h2, h3⟩ := (hV2 b y hb hy (el ht)).1 ht
    obtain ⟨d, h4, h5, h6⟩ := (hV2 c _ h1 h3 (el (y := el ht) hs)).1 hs
    exact (hV2 b y hb hy (el (y := el ht) hs)).2 ⟨d, h4, hr2 _ _ _ h5 h2, h6⟩
  obtain ⟨s, hs⟩ := replace hVal D fun c hc ↦ hV1 c (hex c hc)
  obtain ⟨f, hf⟩ := collect (p := fun w ↦ ∃ y b, w = pr y b ∧ b.1 ∈ D.1 ∧ Val b y)
    (by dfb [hVal.comp₂ ?_ ?_, DfbF.const (Set.mem_univ _)]) (pr (pr s D) s) (by
      rintro w ⟨y, b, rfl, h1, h2⟩
      obtain ⟨y', hy', h3⟩ := hs b h1
      obtain rfl := (hV1 b (hex b h1)).unique h2 h3
      exact pr_rank (rank_lt_of_mem hy').le (rank_lt_of_mem h1).le)
  have hfp : ∀ y b : M, (pr y b).1 ∈ f.1 → b.1 ∈ D.1 ∧ Val b y := by
    intro y b h
    obtain ⟨y', b', h, k⟩ := (hf _).1 h
    obtain ⟨rfl, rfl⟩ := pr_inj.1 h
    exact k
  refine ⟨f, fun w hw ↦ ?_, fun y b b' h h' ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨y, b, h, h1, h2⟩ := (hf w).1 hw
    refine ⟨y, b, h, isOrdinal_iff_forall_mem_isTransitive.2 ⟨hV3 b y h1 h2, fun t ht ↦ ?_⟩, h1⟩
    obtain ⟨c, h3, -, h4⟩ := (hV2 b y h1 h2 (el ht)).1 ht
    exact hV3 c (el ht) h3 h4
  · obtain ⟨h1, h2⟩ := hfp y b h
    obtain ⟨h3, h4⟩ := hfp y b' h'
    by_contra hne
    rcases tri b b' h1 h3 hne with k | k
    · exact mem_irrefl y.1 ((hV2 b' y h3 h4 y).2 ⟨b, h1, k, h2⟩)
    · exact mem_irrefl y.1 ((hV2 b y h1 h2 y).2 ⟨b', h3, k, h4⟩)
  · obtain ⟨y, hy, -⟩ := hV1 b (hex b hb)
    exact ⟨y, (hf _).2 ⟨y, b, rfl, hb, hy⟩⟩

/-- The axiom of choice is true in `M[G]`. -/
theorem ext_choice (hAC : M ⊨ wellOrdering) (hg : Ground P le) {G : ZFSet.{u}}
    (hG : Generic P le G) : Ext P G ⊨ wellOrdering := by
  have hE : (Ext P G).IsTransitive := ext_transitive P G
  have : Fact (Ext P G).IsTransitive := ⟨hE⟩
  have := ext_zf hg hG
  rw [realize_wellOrdering hE]
  intro x
  obtain ⟨a, ha⟩ := mem_range.1 x.2
  obtain ⟨D, hD⟩ := collect (p := Dom a.1) (dfb_Dom a.1 (.proj _)) a.1 fun b hb ↦ (mem_of_pr
    hb.choose_spec).1
  obtain ⟨f, hf1, hf2, hf3⟩ := enumerate hAC D
  -- the name for the function `β ↦ f(β)_G`
  let H : M → M → Prop := fun w c ↦ ∃ y b, w = pr y b ∧ c = opn P (chk P y) b
  have hH : Dfb Set.univ fun v : Fin 2 → M ↦ H (v 0) (v 1) := by
    simp only [H, opn]; dfb [DfbF.upn P ?_ ?_, DfbF.chk P ?_]
  obtain ⟨B, hB⟩ := replace hH f (by
    intro w hw
    obtain ⟨y, b, rfl, -, -⟩ := hf1 w hw
    refine ⟨_, ⟨y, b, rfl, rfl⟩, ?_⟩
    rintro c ⟨y', b', h, rfl⟩
    obtain ⟨rfl, rfl⟩ := pr_inj.1 h
    rfl)
  obtain ⟨n, -, hn⟩ := mkName (P := P) (Q := fun c p ↦ (∃ w : M, w.1 ∈ f.1 ∧ H w c) ∧ p.1 ∈ P.1)
    (by dfb [hH.comp₂ ?_ ?_, DfbF.const (Set.mem_univ _)]) B (by
      rintro c p ⟨⟨w, hw, h⟩, hp⟩
      obtain ⟨c', hc', h'⟩ := hB w hw
      obtain ⟨y, b, rfl, rfl⟩ := h
      obtain ⟨y', b', e, rfl⟩ := h'
      obtain ⟨rfl, rfl⟩ := pr_inj.1 e
      obtain ⟨y', b', e, -, hb⟩ := hf1 _ hw
      obtain ⟨rfl, rfl⟩ := pr_inj.1 e
      have hy : IsName P.1 (chk P y).1 := isName_check _ _
      exact ⟨rank_lt_of_mem hc',
        isName_upn (isName_upn hy hy) (isName_upn hy (Dom.name (a := a) ((hD b).1 hb)).1), hp⟩)
  let h : Ext P G := vl G n
  have hh : ∀ y z, pair y z ∈ h.1 ↔ ∃ β b : M, (pr β b).1 ∈ f.1 ∧ y = β.1 ∧ z = val G b.1 := by
    intro y z
    refine (hn G _).trans ⟨?_, ?_⟩
    · rintro ⟨c, p, -, ⟨⟨w, hw, β, b, rfl, rfl⟩, -⟩, e⟩
      rw [val_opn hG, show (chk P β).1 = check P.1 β.1 from rfl, val_check (generic_meet hG)] at e
      obtain ⟨rfl, rfl⟩ := pair_inj.1 e
      exact ⟨β, b, hw, rfl, rfl⟩
    · rintro ⟨β, b, hw, rfl, rfl⟩
      obtain ⟨p, hp⟩ := hG.nonempty
      refine ⟨_, p, hp, ⟨⟨_, hw, β, b, rfl, rfl⟩, hG.subset hp⟩, ?_⟩
      rw [val_opn hG, show (chk P β).1 = check P.1 β.1 from rfl, val_check (generic_meet hG)]
  have ho : ∀ y z, pair y z ∈ h.1 → y.IsOrdinal := by
    intro y z hy
    obtain ⟨β, b, hw, rfl, -⟩ := (hh y z).1 hy
    obtain ⟨β', b', e, h1, -⟩ := hf1 _ hw
    exact (pr_inj.1 e).1 ▸ h1
  have hu : ∀ y z z', pair y z ∈ h.1 → pair y z' ∈ h.1 → z = z' := by
    intro y z z' h1 h2
    obtain ⟨β, b, h3, rfl, rfl⟩ := (hh y z).1 h1
    obtain ⟨β', b', h4, e, rfl⟩ := (hh _ z').1 h2
    obtain rfl : β = β' := Subtype.ext e
    rw [hf2 β b b' h3 h4]
  have hs : ∀ z ∈ x.1, ∃ y, pair y z ∈ h.1 := by
    intro z hz
    rw [← ha] at hz
    obtain ⟨b, hb, rfl⟩ := exists_dom hz
    obtain ⟨β, hβ⟩ := hf3 b.1 ((hD _).2 hb)
    exact ⟨β.1, (hh _ _).2 ⟨β, b.1, hβ, rfl, rfl⟩⟩
  -- the order by the least ordinal that is mapped to an element
  let Lt : Ext P G → Ext P G → Prop := fun y z ↦ y.1 ∈ x.1 ∧ z.1 ∈ x.1 ∧
    ∃ β : Ext P G, (pr β y).1 ∈ h.1 ∧ ∀ γ : Ext P G, (pr γ z).1 ∈ h.1 → β.1 ∈ γ.1
  obtain ⟨r, hr⟩ := collect (p := fun w ↦ ∃ y z, w = pr y z ∧ Lt y z)
    (by dfb [DfbF.const (Set.mem_univ _)]) (pr (pr x x) x) (by
      rintro w ⟨y, z, rfl, h1, h2, -⟩
      exact pr_rank (rank_lt_of_mem h1).le (rank_lt_of_mem h2).le)
  have hrp : ∀ y z : Ext P G, pair y.1 z.1 ∈ r.1 ↔ Lt y z := by
    intro y z
    refine (hr (pr y z)).trans ⟨?_, fun k ↦ ⟨y, z, rfl, k⟩⟩
    rintro ⟨y', z', e, k⟩
    obtain ⟨rfl, rfl⟩ := pr_inj.1 e
    exact k
  refine ⟨r, ⟨fun y hy ↦ ?_, fun y z w h1 h2 ↦ ?_⟩, fun Y ⟨y, hy⟩ hYx ↦ ?_⟩
  · obtain ⟨-, -, β, h1, h2⟩ := (hrp y y).1 hy
    exact mem_irrefl _ (h2 β h1)
  · obtain ⟨h3, -, β, h4, h5⟩ := (hrp y z).1 h1
    obtain ⟨-, h6, γ, h7, h8⟩ := (hrp z w).1 h2
    exact (hrp y w).2 ⟨h3, h6, β, h4, fun δ hδ ↦
      (ho _ _ hδ).mem_trans (h5 γ h7) (h8 δ hδ)⟩
  · have hne : {o : Ordinal.{u} | ∃ β z, z ∈ Y.1 ∧ pair β z ∈ h.1 ∧ rank β = o}.Nonempty := by
      obtain ⟨β, hβ⟩ := hs y.1 (hYx y hy)
      exact ⟨_, β, y.1, hy, hβ, rfl⟩
    obtain ⟨β, m, hm, hβ, e⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) _ hne
    refine ⟨el hm, hm, fun z hz ↦ ?_⟩
    by_cases hzm : z = el hm
    · exact .inl hzm
    refine .inr ((hrp (el hm) z).2 ⟨hYx (el hm) hm, hYx z hz, ⟨β, (comp_mem hβ).1⟩, hβ,
      fun γ hγ ↦ ?_⟩)
    have hle : rank β ≤ rank γ.1 := by
      rw [e]; exact not_lt.1 (WellFounded.not_lt_min wellFounded_lt
        {o | ∃ β z, z ∈ Y.1 ∧ pair β z ∈ h.1 ∧ rank β = o} ⟨γ.1, z.1, hz, hγ, rfl⟩)
    rcases hle.eq_or_lt with e' | hlt
    · have : β = γ.1 := (IsOrdinal.rank_inj (ho _ _ hβ) (ho _ _ hγ)).1 e'
      exact absurd (Subtype.ext (hu β z.1 m (this ▸ hγ) hβ)) hzm
    · exact (IsOrdinal.rank_lt_iff_mem (ho _ _ hβ) (ho _ _ hγ)).1 hlt

end

/-! ### Step 7 -/

section Minimal
variable {N : ZFSet.{u}} [Fact N.IsTransitive] [N ⊨ Theory.zf]

/-- `v` is the table of the values at `G` of the elements of the closed set `D`. -/
def ValTable (G D v : N) : Prop :=
  (∀ a : N, a.1 ∈ D.1 → ∀ b p : N, (pr b p).1 ∈ a.1 → b.1 ∈ D.1) ∧
  ∀ a : N, a.1 ∈ D.1 → (∃ y : N, (pr a y).1 ∈ v.1) ∧ ∀ y : N, (pr a y).1 ∈ v.1 ↔
    ∀ t : N, t.1 ∈ y.1 ↔ ∃ b p : N, (pr b p).1 ∈ a.1 ∧ p.1 ∈ G.1 ∧ (pr b t).1 ∈ v.1

lemma valTable_correct {G D v : N} (h : ValTable G D v) (o : Ordinal.{u}) :
    ∀ a : N, rank a.1 = o → a.1 ∈ D.1 → ∀ y : N, (pr a y).1 ∈ v.1 ↔ y.1 = val G.1 a.1 := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro a rfl ha
    have key : ∀ y : N, (pr a y).1 ∈ v.1 → y.1 = val G.1 a.1 := by
      intro y hy
      have h1 := ((h.2 a ha).2 y).1 hy
      ext t
      rw [mem_val]
      constructor
      · intro ht
        obtain ⟨b, p, h2, h3, h4⟩ := (h1 (el ht)).1 ht
        exact ⟨b.1, p.1, h3, h2,
          ((ih _ (mem_of_pr h2).1 b rfl (h.1 a ha b p h2) (el ht)).1 h4).symm⟩
      · rintro ⟨b, p, h3, h2, rfl⟩
        obtain ⟨hb, hp⟩ := comp_mem h2
        have hbD := h.1 a ha ⟨b, hb⟩ ⟨p, hp⟩ h2
        obtain ⟨t, ht⟩ := (h.2 ⟨b, hb⟩ hbD).1
        have e := (ih _ (rank_fst_lt h2) ⟨b, hb⟩ rfl hbD t).1 ht
        exact e ▸ (h1 t).2 ⟨⟨b, hb⟩, ⟨p, hp⟩, h2, h3, ht⟩
    refine fun y ↦ ⟨key y, fun e ↦ ?_⟩
    obtain ⟨y', hy'⟩ := (h.2 a ha).1
    have : y = y' := Subtype.ext (e.trans (key y' hy').symm)
    exact this ▸ hy'

/-- The recursion for `a_G` can be carried out in `N`: there is a table for every stage. -/
lemma exists_valTable (G y : N) :
    ∃ D v : N, ValTable G D v ∧ ∀ x : N, x.1 ∈ D.1 ↔ rank x.1 < rank y.1 := by
  obtain ⟨y, hy⟩ := y
  induction y using ZFSet.inductionOn with
  | h y ih =>
    obtain ⟨D, hD⟩ := stage (⟨y, hy⟩ : N)
    have hcl : ∀ a : N, a.1 ∈ D.1 → ∀ b p : N, (pr b p).1 ∈ a.1 → b.1 ∈ D.1 :=
      fun a ha b p h ↦ (hD b).2 ((mem_of_pr h).1.trans ((hD a).1 ha))
    let VD : N → N → Prop := fun a z ↦ ∃ D v, ValTable G D v ∧ a.1 ∈ D.1 ∧ (pr a z).1 ∈ v.1
    have hVD : Dfb Set.univ fun w : Fin 2 → N ↦ VD (w 0) (w 1) := by
      unfold VD ValTable
      dfb [DfbF.const (Set.mem_univ _)]
    -- the value of `b ∈ dom a` lies in `N`, and `VD` describes it
    have hb : ∀ a : N, a.1 ∈ D.1 → ∀ b p : N, (pr b p).1 ∈ a.1 →
        ∃ z : N, z.1 = val G.1 b.1 ∧ ∀ t, VD b t ↔ t = z := by
      intro a ha b p h
      obtain ⟨z, hz, hle⟩ := lt_rank_iff.1 ((hD a).1 ha)
      obtain ⟨D', v', h', hD'⟩ := ih z hz (tr.mem_trans hz hy)
      have hbD := (hD' b).2 ((mem_of_pr h).1.trans_le hle)
      obtain ⟨t, ht⟩ := (h'.2 b hbD).1
      have e := (valTable_correct h' _ b rfl hbD t).1 ht
      refine ⟨t, e, fun s ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨D₁, v₁, h₁, hb₁, k⟩
        exact Subtype.ext (((valTable_correct h₁ _ b rfl hb₁ s).1 k).trans e.symm)
      · rintro rfl
        exact ⟨D', v', h', hbD, ht⟩
    let R : N → N → Prop := fun a z ↦ ∀ t : N, t.1 ∈ z.1 ↔
      ∃ b p : N, (pr b p).1 ∈ a.1 ∧ p.1 ∈ G.1 ∧ VD b t
    have hR : Dfb Set.univ fun w : Fin 2 → N ↦ R (w 0) (w 1) := by
      dfb [hVD.comp₂ ?_ ?_, DfbF.const (Set.mem_univ _)]
    have hR1 : ∀ a : N, a.1 ∈ D.1 → ∃! z, R a z := by
      intro a ha
      obtain ⟨a', ha'⟩ := separate (p := fun w ↦ ∃ b p, w = pr b p) (by dfb) a
      obtain ⟨s, hs⟩ := replace (R := fun w t ↦ ∃ b p, w = pr b p ∧ VD b t)
        (by dfb [hVD.comp₂ ?_ ?_]) a' (by
          intro w hw
          obtain ⟨hw, b, p, rfl⟩ := (ha' w).1 hw
          obtain ⟨z, -, hz⟩ := hb a ha b p hw
          refine ⟨z, ⟨b, p, rfl, (hz z).2 rfl⟩, ?_⟩
          rintro t ⟨b', p', e, k⟩
          obtain ⟨rfl, rfl⟩ := pr_inj.1 e
          exact (hz t).1 k)
      obtain ⟨z, hz⟩ := collect (p := fun t ↦ ∃ b p : N, (pr b p).1 ∈ a.1 ∧ p.1 ∈ G.1 ∧ VD b t)
        (by dfb [hVD.comp₂ ?_ ?_, DfbF.const (Set.mem_univ _)]) s (by
          rintro t ⟨b, p, h1, -, h2⟩
          obtain ⟨t', ht', b', p', e, h3⟩ := hs (pr b p) ((ha' _).2 ⟨h1, b, p, rfl⟩)
          obtain ⟨rfl, rfl⟩ := pr_inj.1 e
          obtain ⟨z, -, hz⟩ := hb a ha b p h1
          obtain rfl := ((hz t).1 h2).trans ((hz t').1 h3).symm
          exact rank_lt_of_mem ht')
      exact ⟨z, hz, fun z' hz' ↦ ext_iff'.2 fun t ↦ (hz' t).trans (hz t).symm⟩
    have hR2 : ∀ a : N, a.1 ∈ D.1 → ∀ z, R a z → z.1 = val G.1 a.1 := by
      intro a ha z hz
      ext t
      rw [mem_val]
      constructor
      · intro ht
        obtain ⟨b, p, h1, h2, h3⟩ := (hz (el ht)).1 ht
        obtain ⟨z', e, h'⟩ := hb a ha b p h1
        exact ⟨b.1, p.1, h2, h1, e.symm.trans (congrArg Subtype.val ((h' _).1 h3)).symm⟩
      · rintro ⟨b, p, h2, h1, rfl⟩
        obtain ⟨hbN, hpN⟩ := comp_mem h1
        obtain ⟨z', e, h'⟩ := hb a ha ⟨b, hbN⟩ ⟨p, hpN⟩ h1
        exact e ▸ (hz z').2 ⟨⟨b, hbN⟩, ⟨p, hpN⟩, h1, h2, (h' z').2 rfl⟩
    obtain ⟨s, hs⟩ := replace hR D hR1
    obtain ⟨v, hv⟩ := collect (p := fun w ↦ ∃ a z, w = pr a z ∧ a.1 ∈ D.1 ∧ R a z)
      (by dfb [hR.comp₂ ?_ ?_, DfbF.const (Set.mem_univ _)]) (pr (pr D s) D) (by
        rintro w ⟨a, z, rfl, h1, h2⟩
        obtain ⟨z', hz', h3⟩ := hs a h1
        obtain rfl := (hR1 a h1).unique h2 h3
        exact pr_rank (rank_lt_of_mem h1).le (rank_lt_of_mem hz').le)
    have hvp : ∀ a z : N, a.1 ∈ D.1 → ((pr a z).1 ∈ v.1 ↔ R a z) := by
      intro a z ha
      rw [hv]
      constructor
      · rintro ⟨a', z', e, -, k⟩; obtain ⟨rfl, rfl⟩ := pr_inj.1 e; exact k
      · exact fun k ↦ ⟨a, z, rfl, ha, k⟩
    refine ⟨D, v, ⟨hcl, fun a ha ↦ ⟨?_, fun z ↦ ?_⟩⟩, hD⟩
    · obtain ⟨z, hz, -⟩ := hR1 a ha
      exact ⟨z, (hvp a z ha).2 hz⟩
    · rw [hvp a z ha]
      refine forall_congr' fun t ↦ iff_congr Iff.rfl (exists_congr fun b ↦ exists_congr fun p ↦
        and_congr_right fun h1 ↦ and_congr_right fun _ ↦ ?_)
      have hbD := hcl a ha b p h1
      obtain ⟨z', e, h'⟩ := hb a ha b p h1
      rw [h', hvp b t hbD]
      obtain ⟨z₁, hz₁, hu⟩ := hR1 b hbD
      have e₁ : z₁ = z' := Subtype.ext ((hR2 b hbD z₁ hz₁).trans e.symm)
      exact ⟨fun h ↦ h ▸ e₁ ▸ hz₁, fun h ↦ (hu t h).trans e₁⟩

/-- `N` contains the value at `G` of each of its elements. -/
lemma val_mem (G a : N) : val G.1 a.1 ∈ N := by
  obtain ⟨D, v, h, hD⟩ := exists_valTable G (suc a)
  have ha := (hD a).2 (rank_lt_of_mem (mem_suc.2 (.inl rfl)))
  obtain ⟨y, hy⟩ := (h.2 a ha).1
  exact (valTable_correct h _ a rfl ha y).1 hy ▸ y.2

end Minimal

/-- `logic.forcing.extension.proof`. Let `M` be a countable transitive set in which the axioms of
ZFC are true, `P` with `≤` an order in `M`, and `G` generic over `M`. (a) `M[G]` is countable and
transitive, contains `M` and `G`, and has the same ordinals as `M`; (b) the axioms of ZFC are true
in `M[G]`; (c) `M[G]` lies in every transitive `N ⊇ M` with `G ∈ N` in which these axioms are
true. -/
theorem extension [Fact M.IsTransitive] [M ⊨ Theory.zf] {P le : M} (hAC : M ⊨ wellOrdering)
    (hc : (M : Set ZFSet.{u}).Countable) (hg : Ground P le) {G : ZFSet.{u}}
    (hG : Generic P le G) :
    ((Ext P G : Set ZFSet.{u}).Countable ∧ (Ext P G).IsTransitive ∧ M ⊆ Ext P G ∧ G ∈ Ext P G ∧
      ∀ κ : ZFSet.{u}, κ.IsOrdinal → (κ ∈ Ext P G ↔ κ ∈ M)) ∧
    (Ext P G ⊨ Theory.zf ∧ Ext P G ⊨ wellOrdering) ∧
    ∀ N : ZFSet.{u}, N.IsTransitive → N ⊨ Theory.zf → N ⊨ wellOrdering → M ⊆ N → G ∈ N →
      Ext P G ⊆ N := by
  refine ⟨⟨ext_countable hc G, ext_transitive P G, ground_sub hG, generic_mem hG,
    fun κ ↦ same_ordinals hG⟩, ⟨ext_zf hg hG, ext_choice hAC hg hG⟩, ?_⟩
  intro N hN hzf _ hMN hGN x hx
  have : Fact N.IsTransitive := ⟨hN⟩
  have := hzf
  obtain ⟨a, rfl⟩ := mem_range.1 hx
  exact val_mem (N := N) ⟨G, hGN⟩ ⟨a.1.1, hMN a.1.2⟩

end Arche.Lessons.ModelsOfSetTheory.Extension
