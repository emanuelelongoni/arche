import Arche.Lessons.TruthInStructures.FalseFinite
import Arche.Lessons.Next.N8Compact.OneSentence

namespace Arche.Lessons.Next.N8Compact.SimpleGroups

open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open Arche.Lessons.TruthInStructures.FalseFinite (Op groups groupModel)
open Equiv Equiv.Perm

section Words
variable {G : Type*} [Group G]

/-- The product of the factors `x g x⁻¹` for `(x, true)` and `x g⁻¹ x⁻¹` for `(x, false)`. -/
def word (g : G) (l : List (G × Bool)) : G :=
  (l.map fun p => p.1 * (if p.2 then g else g⁻¹) * p.1⁻¹).prod

/-- `h` is a product of at most `k` factors of the form `x g x⁻¹` or `x g⁻¹ x⁻¹`. -/
def Short (k : ℕ) (g h : G) : Prop := ∃ l : List (G × Bool), l.length ≤ k ∧ word g l = h

theorem word_append (g : G) (l l' : List (G × Bool)) : word g (l ++ l') = word g l * word g l' := by
  simp [word]

theorem word_inv (g : G) (l : List (G × Bool)) :
    ∃ l', word g l' = (word g l)⁻¹ := by
  induction l with
  | nil => exact ⟨[], by simp [word]⟩
  | cons p l ih =>
    obtain ⟨l', h⟩ := ih
    refine ⟨l' ++ [(p.1, !p.2)], ?_⟩
    rw [word_append, h]
    rcases p with ⟨x, _ | _⟩ <;> simp [word, mul_assoc]

theorem word_conj (g y : G) (l : List (G × Bool)) :
    word g (l.map fun p => (y * p.1, p.2)) = y * word g l * y⁻¹ := by
  induction l with
  | nil => simp [word]
  | cons p l ih =>
    have e (q : G × Bool) (m) : word g (q :: m) =
      q.1 * (if q.2 then g else g⁻¹) * q.1⁻¹ * word g m := by simp [word]
    rw [List.map_cons, e, ih, e]
    group

/-- Step 3: the products of conjugates of `g` and `g⁻¹` form a normal subgroup. -/
def products (g : G) : Subgroup G where
  carrier := {h | ∃ l, word g l = h}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩
    exact ⟨l ++ l', word_append g l l'⟩
  inv_mem' := by
    rintro _ ⟨l, rfl⟩
    exact word_inv g l

theorem products_normal (g : G) : (products g).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨l, rfl⟩ y
  exact ⟨_, word_conj g y l⟩

theorem mem_products (g : G) : g ∈ products g := ⟨[(1, true)], by simp [word]⟩

/-- Step 3: in a simple group each `h` is such a product, with some number of factors. -/
theorem short_of_simple [IsSimpleGroup G] {g : G} (hg : g ≠ 1) (h : G) : ∃ k, Short k g h := by
  have top : products g = ⊤ := (products_normal g).eq_bot_or_eq_top.resolve_left fun hb =>
    hg (Subgroup.mem_bot.mp (hb ▸ mem_products g))
  obtain ⟨l, hl⟩ : h ∈ products g := top ▸ Subgroup.mem_top h
  exact ⟨l.length, l, le_rfl, hl⟩

/-- "What is true": a bound `k` for all `g ≠ 1` and all `h` makes a group simple. -/
theorem simple_of_short [Nontrivial G] (k : ℕ) (h : ∀ g h : G, g ≠ 1 → Short k g h) :
    IsSimpleGroup G := by
  refine ⟨fun H hH => ?_⟩
  by_cases hb : H = ⊥
  · exact .inl hb
  obtain ⟨g, hg, g1⟩ := H.bot_or_exists_ne_one.resolve_left hb
  refine .inr (Subgroup.eq_top_iff' H |>.mpr fun x => ?_)
  obtain ⟨l, -, rfl⟩ := h g x g1
  refine Subgroup.list_prod_mem _ fun y hy => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
  refine hH.conj_mem _ ?_ p.1
  split
  · exact hg
  · exact H.inv_mem hg

end Words

section Permutations

/-- Step 2: a product of at most `k` conjugates of a `3`-cycle or its inverse moves at most `3k`
points. -/
theorem moves {n : ℕ} {g : alternatingGroup (Fin n)} (hg : g.1.IsThreeCycle)
    (l : List (alternatingGroup (Fin n) × Bool)) :
    (word g l).1.supportFinset.card ≤ 3 * l.length := by
  induction l with
  | nil => simp [word]
  | cons p l ih =>
    have e : word g (p :: l) = p.1 * (if p.2 then g else g⁻¹) * p.1⁻¹ * word g l := by simp [word]
    have three : (p.1 * (if p.2 then g else g⁻¹) * p.1⁻¹).1.supportFinset.card = 3 := by
      change (p.1.1 * (if p.2 then g else g⁻¹).1 * p.1.1⁻¹).supportFinset.card = 3
      rw [card_supportFinset_conj]
      split
      · exact hg.card_supportFinset
      · exact hg.inv.card_supportFinset
    rw [e, List.length_cons]
    refine (Finset.card_le_card (supportFinset_mul_subset _ _)).trans
      ((Finset.card_union_le _ _).trans ?_)
    omega

/-- Step 2: in the simple group `A_n` with `n = 3k + 5` there are a `3`-cycle `g` and a product `h`
of `k + 1` disjoint `3`-cycles, and `h` is no product of at most `k` conjugates of `g` and
`g⁻¹`. -/
theorem long_product (k : ℕ) : IsSimpleGroup (alternatingGroup (Fin (3 * k + 5))) ∧
    ∃ g h : alternatingGroup (Fin (3 * k + 5)), g.1.IsThreeCycle ∧
      h.1.cycleType = Multiset.replicate (k + 1) 3 ∧ g ≠ 1 ∧ ¬ Short k g h := by
  refine ⟨alternatingGroup.isSimpleGroup (by simp), ?_⟩
  have three : IsThreeCycle (swap (0 : Fin (3 * k + 5)) 1 * swap 0 2) := by
    apply isThreeCycle_swap_mul_swap_same <;> simp [Fin.ext_iff, Nat.mod_eq_of_lt]
  obtain ⟨h, hh⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin (3 * k + 5))
    (m := Multiset.replicate (k + 1) 3)).mpr
    ⟨by simp; omega, fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; norm_num⟩
  have even : h ∈ alternatingGroup (Fin (3 * k + 5)) := by
    rw [mem_alternatingGroup, sign_of_cycleType, hh, Multiset.sum_replicate,
      Multiset.card_replicate, smul_eq_mul]
    exact Even.neg_one_pow ⟨2 * (k + 1), by ring⟩
  refine ⟨⟨_, three.mem_alternatingGroup⟩, ⟨h, even⟩, three, hh, fun e => ?_, ?_⟩
  · have : (swap (0 : Fin (3 * k + 5)) 1 * swap 0 2) = 1 := congrArg Subtype.val e
    have c := three.card_supportFinset
    rw [this] at c
    simp at c
  · rintro ⟨l, hl, e⟩
    have m := moves (g := ⟨_, three.mem_alternatingGroup⟩) three l
    rw [e] at m
    change h.supportFinset.card ≤ _ at m
    rw [← sum_cycleType, hh, Multiset.sum_replicate, smul_eq_mul] at m
    omega

end Permutations

section Formulas
variable {α : Type}

def mulT (s t : groups.Term α) : groups.Term α := .func (l := 2) Op.mul ![s, t]
def invT (s : groups.Term α) : groups.Term α := .func (l := 1) Op.inv ![s]
def oneT : groups.Term α := .func (l := 0) Op.one ![]

variable (G : Type) [Group G] (v : α → G)

theorem mulT_val (s t : groups.Term α) : (mulT s t).realize v = s.realize v * t.realize v := rfl
theorem invT_val (s : groups.Term α) : (invT s).realize v = (s.realize v)⁻¹ := rfl
theorem oneT_val : (oneT : groups.Term α).realize v = 1 := rfl

/-- The product of `m` factors with the signs `ε`, in the variables `g`, `h` (numbers `0`, `1`)
and `x_1, …, x_m`. -/
def wordT (m : ℕ) (ε : Fin m → Bool) : groups.Term (Fin 2 ⊕ Fin m) :=
  ((List.finRange m).map fun i => mulT (mulT (.var (.inr i))
    (if ε i then .var (.inl 0) else invT (.var (.inl 0)))) (invT (.var (.inr i)))).foldr mulT oneT

theorem wordT_val (m : ℕ) (ε : Fin m → Bool) (v : Fin 2 → G) (x : Fin m → G) :
    (wordT m ε).realize (Sum.elim v x) = word (v 0) (List.ofFn fun i => (x i, ε i)) := by
  rw [wordT, word, List.ofFn_eq_map, List.map_map]
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, mulT_val, ih, List.map_cons, List.prod_cons, mulT_val,
      mulT_val, invT_val]
    cases h : ε i <;> simp [h, invT_val]

/-- The formula `σ_k` in `g` and `h`: for none of the finitely many choices of a number `m ≤ k` of
factors and of their signs are there `x_1, …, x_m` for which the product is `h`. -/
noncomputable def sigma (k : ℕ) : groups.Formula (Fin 2) :=
  (Formula.iSup fun c : (m : Fin (k + 1)) × (Fin m → Bool) =>
    Formula.iExs (Fin c.1) ((Term.var (.inl 1)).equal (wordT c.1 c.2))).not

theorem sigma_iff (k : ℕ) (v : Fin 2 → G) : (sigma k).Realize v ↔ ¬ Short k (v 0) (v 1) := by
  rw [sigma, Formula.realize_not, Formula.realize_iSup, not_iff_not]
  simp only [Formula.realize_iExs, Formula.realize_equal, wordT_val, Term.realize_var, Sum.elim_inl]
  constructor
  · rintro ⟨⟨m, ε⟩, x, h⟩
    exact ⟨_, by simpa using Nat.lt_succ_iff.mp m.2, h.symm⟩
  · rintro ⟨l, hl, h⟩
    refine ⟨⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => (l.get i).2⟩, fun i => (l.get i).1, ?_⟩
    rw [← h]
    exact congrArg (word (v 0)) (List.ofFn_get l).symm

/-- The formula `g ≠ 1`. -/
def nontriv : groups.Formula (Fin 2) := ((Term.var 0).equal oneT).not

theorem nontriv_iff (v : Fin 2 → G) : nontriv.Realize v ↔ v 0 ≠ 1 := by
  rw [nontriv, Formula.realize_not, Formula.realize_equal, oneT_val]; rfl

/-- "What is true": for fixed `k` one sentence says that for all `g ≠ 1` and all `h`, `h` is a
product of at most `k` conjugates of `g` and `g⁻¹`. -/
theorem fixed_bound (k : ℕ) : ∃ τ : groups.Sentence, ∀ (G : Type) [Group G],
    G ⊨ τ ↔ ∀ g h : G, g ≠ 1 → Short k g h := by
  refine ⟨Formula.iAlls (Fin 2) ((nontriv.imp (sigma k).not).relabel Sum.inr), fun G _ => ?_⟩
  unfold Sentence.Realize
  rw [Formula.realize_iAlls]
  have (x : Fin 2 → G) : ((nontriv.imp (sigma k).not).relabel Sum.inr).Realize
      (fun a => Sum.elim (default : Empty → G) x a) ↔ (x 0 ≠ 1 → Short k (x 0) (x 1)) := by
    rw [Formula.realize_relabel, Formula.realize_imp, Formula.realize_not]
    change (nontriv.Realize x → ¬ (sigma k).Realize x) ↔ _
    rw [nontriv_iff, sigma_iff, not_not]
  simp only [this]
  exact ⟨fun h g h' => h ![g, h'], fun h x => h _ _⟩

end Formulas

/-- The structure comes from a simple group. -/
def IsSimpleModel (M : Type) [S : groups.Structure M] : Prop :=
  ∃ i : Group M, S = @groupModel M i ∧ @IsSimpleGroup M i

/-- Steps 1 to 3: no set of sentences has exactly the simple groups as models. -/
theorem not_axiomatisable : ¬ ∃ T : groups.Theory,
    ∀ (M : Type) [groups.Structure M], M ⊨ T ↔ IsSimpleModel M := by
  rintro ⟨T, hT⟩
  -- Step 1: two constants, the sentence `g ≠ 1` and the sentences `σ_k`
  let T' : groups[[Fin 2]].Theory :=
    (groups.lhomWithConstants (Fin 2)).onTheory T ∪ {Formula.equivSentence nontriv}
  -- Step 2: every finite part has a model
  obtain ⟨Q⟩ := OneSentence.satisfiable_of_initial T' (fun k => Formula.equivSentence (sigma k))
    fun k => by
      obtain ⟨simple, g, h, -, -, g1, hk⟩ := long_product k
      let A := alternatingGroup (Fin (3 * k + 5))
      let : (constantsOn (Fin 2)).Structure A := constantsOn.structure ![g, h]
      have con : (fun i : Fin 2 => (groups.con i : A)) = ![g, h] := rfl
      have : A ⊨ (T' ∪ {φ | ∃ i ≤ k, Formula.equivSentence (sigma i) = φ} :
          groups[[Fin 2]].Theory) := by
        refine model_union_iff.mpr ⟨model_union_iff.mpr ⟨?_, ?_⟩, ⟨?_⟩⟩
        · exact (LHom.onTheory_model _ T).mpr ((hT A).mpr ⟨inferInstance, rfl, simple⟩)
        · rw [model_singleton_iff]
          refine (Formula.realize_equivSentence A nontriv).mpr ?_
          rw [con]
          exact (nontriv_iff A _).mpr g1
        · rintro _ ⟨i, hi, rfl⟩
          refine (Formula.realize_equivSentence A (sigma i)).mpr ?_
          rw [con]
          exact (sigma_iff A i _).mpr fun ⟨l, hl, e⟩ => hk ⟨l, hl.trans hi, e⟩
      exact Model.isSatisfiable A
  -- Step 3: a model of everything
  obtain ⟨hQ, hσ⟩ := model_union_iff.mp Q.is_model
  obtain ⟨hQT, hg⟩ := model_union_iff.mp hQ
  let S : groups.Structure Q := (groups.lhomWithConstants (Fin 2)).reduct Q
  have : (groups.lhomWithConstants (Fin 2)).IsExpansionOn Q := LHom.isExpansionOn_reduct _ _
  obtain ⟨i, hS, simple⟩ := (hT Q).mp ((LHom.onTheory_model _ T).mp hQT)
  let v : Fin 2 → Q := fun a => (groups.con a : Q)
  have g1 : nontriv.Realize v :=
    (Formula.realize_equivSentence Q nontriv).mp (model_singleton_iff.mp hg)
  have hk (k : ℕ) : (sigma k).Realize v :=
    (Formula.realize_equivSentence Q (sigma k)).mp (hσ.realize_of_mem _ ⟨k, rfl⟩)
  clear_value v S
  subst hS
  obtain ⟨k, short⟩ := short_of_simple ((nontriv_iff Q v).mp g1) (v 1)
  exact (sigma_iff Q k v).mp (hk k) short

/-- logic.compact.false-simple-groups.witness. No set of sentences in the language of groups has
exactly the simple groups as models. The other parts are the paragraph "What is true": for fixed
`k` one sentence says that each `h` is a product of at most `k` conjugates of `g` and `g⁻¹` for all
`g ≠ 1`; the groups with more than one element in which it is true are simple; and no `k` is enough
for all simple groups. -/
theorem false_simple_groups :
    (¬ ∃ T : groups.Theory, ∀ (M : Type) [groups.Structure M], M ⊨ T ↔ IsSimpleModel M) ∧
    ∀ k : ℕ, (∃ τ : groups.Sentence, ∀ (G : Type) [Group G],
        (G ⊨ τ ↔ ∀ g h : G, g ≠ 1 → Short k g h) ∧ (Nontrivial G → G ⊨ τ → IsSimpleGroup G)) ∧
      ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ ¬ ∀ g h : G, g ≠ 1 → Short k g h := by
  refine ⟨not_axiomatisable, fun k => ⟨?_, ?_⟩⟩
  · obtain ⟨τ, h⟩ := fixed_bound k
    exact ⟨τ, fun G _ => ⟨h G, fun _ hτ => simple_of_short k ((h G).mp hτ)⟩⟩
  · obtain ⟨simple, g, h, -, -, g1, hk⟩ := long_product k
    exact ⟨_, inferInstance, simple, fun hs => hk (hs g h g1)⟩

end Arche.Lessons.Next.N8Compact.SimpleGroups
