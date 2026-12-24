import Arche.Lessons.ModelsOfSetTheory.ContinuumSentences
import Arche.Lessons.ModelsOfSetTheory.Reflection
import Mathlib.SetTheory.Cardinal.Aleph

/-! Cohen's theorem: the continuum hypothesis cannot be proved. -/

namespace Arche.Lessons.ModelsOfSetTheory.NotCH

open ZFSet FirstOrder Language Structure Order ForcingTheorem Counting Cardinals CohenOrder
  ContinuumSentences

universe u

variable {M : ZFSet.{u}}

section
variable [Fact M.IsTransitive] [M ⊨ Theory.zf] {κ : ZFSet.{u}} (hκ : κ ∈ M)

/-- The order `P = Fn(κ × ω, {0, 1})` as an element of `M`. -/
noncomputable def P : M := ⟨cohen κ, cohen_mem hκ⟩

/-- The relation `≤` of `P` as an element of `M`. -/
noncomputable def le : M := ⟨cohenLe κ, cohenLe_mem hκ⟩

/-! ### Step 2 -/

/-- A condition that is not defined at a place can be extended by any value there. -/
lemma extend {p ξ n e : ZFSet.{u}} (hp : p ∈ cohen κ) (hξ : ξ ∈ κ)
    (hn : n ∈ Ordinal.omega0.toZFSet) (he : e ∈ two) (h : ∀ d, pair (pair ξ n) d ∉ p) :
    insert (pair (pair ξ n) e) p ∈ cohen κ := by
  obtain ⟨h1, h2, h3⟩ := mem_cohen.1 hp
  refine mem_cohen.2 ⟨fun w hw ↦ ?_, ?_, fun i d d' hd hd' ↦ ?_⟩
  · rcases mem_insert_iff.1 hw with rfl | hw
    exacts [mem_cells.2 ⟨ξ, hξ, n, hn, e, he, rfl⟩, h1 hw]
  · refine (h2.insert (pair (pair ξ n) e)).subset fun w hw ↦ ?_
    exact mem_insert_iff.1 hw
  · rcases mem_insert_iff.1 hd with hd | hd <;> rcases mem_insert_iff.1 hd' with hd' | hd'
    · rw [(pair_inj.1 hd).2, (pair_inj.1 hd').2]
    · exact absurd ((pair_inj.1 hd).1 ▸ hd') (h _)
    · exact absurd ((pair_inj.1 hd').1 ▸ hd) (h _)
    · exact h3 _ _ _ hd hd'

/-- For a condition there is a number that does not occur in its domain. -/
lemma fresh {p : ZFSet.{u}} (hp : (p : Set ZFSet.{u}).Finite) :
    ∃ n : ℕ, ∀ ξ e, pair (pair ξ (n : Ordinal.{u}).toZFSet) e ∉ p := by
  by_contra h
  simp only [not_exists, not_forall, not_not] at h
  choose ξ e hw using h
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦
    pair (pair (ξ n) (n : Ordinal.{u}).toZFSet) (e n)) (fun m n h ↦ ?_) hw hp
  exact Nat.cast_injective (Ordinal.toZFSet_injective (pair_inj.1 (pair_inj.1 h).1).2)

lemma nat_mem (n : ℕ) : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.{u}.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 n)

lemma zero_two : (∅ : ZFSet.{u}) ∈ two := by simp [two]

lemma one_two : ({∅} : ZFSet.{u}) ∈ two := by simp [two]

lemma zero_ne_one : (∅ : ZFSet.{u}) ≠ {∅} := fun h ↦ by
  have h0 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.2 rfl
  rw [← h] at h0
  exact notMem_empty _ h0

lemma le_of_sub {q p : ZFSet.{u}} (hq : q ∈ cohen κ) (hp : p ∈ cohen κ) (h : p ⊆ q) :
    Le (P hκ) (le hκ) (⟨q, tr.mem_trans hq (cohen_mem hκ)⟩ : M)
      ⟨p, tr.mem_trans hp (cohen_mem hκ)⟩ :=
  (le_iff hκ).2 ⟨hq, hp, h⟩

variable {G : ZFSet.{u}} (hG : Generic (P hκ) (le hκ) G)
include hG

/-- `g = ⋃ G` has at most one value at each place. -/
lemma g_unique {i d e : ZFSet.{u}} (hd : pair i d ∈ ⋃₀ G) (he : pair i e ∈ ⋃₀ G) : d = e := by
  obtain ⟨p, hp, hd⟩ := mem_sUnion.1 hd
  obtain ⟨q, hq, he⟩ := mem_sUnion.1 he
  obtain ⟨r, -, h1, h2⟩ := hG.directed (el (y := P hκ) (hG.subset hp))
    (el (y := P hκ) (hG.subset hq)) hp hq
  obtain ⟨hr, -, h1⟩ := (le_iff hκ).1 h1
  exact (mem_cohen.1 hr).2.2 _ _ _ (h1 hd) (((le_iff hκ).1 h2).2.2 he)

/-- `g = ⋃ G` is a function `κ × ω → {0, 1}`: the conditions that are defined at a place form a
dense set in `M`. -/
lemma g_func : IsFunc (prod κ Ordinal.omega0.toZFSet) two (⋃₀ G) := by
  refine ⟨fun w hw ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨p, hp, hw⟩ := mem_sUnion.1 hw
    exact (mem_cohen.1 (hG.subset hp)).1 hw
  obtain ⟨ξ, hξ, n, hn, rfl⟩ := mem_prod.1 hi
  let i : M := pr (el (y := ⟨κ, hκ⟩) hξ) (el (y := om) hn)
  obtain ⟨D, hD⟩ := separate (p := fun p ↦ ∃ e, (pr i e).1 ∈ p.1)
    (by dfb [DfbF.const (Set.mem_univ i)]) (P hκ)
  obtain ⟨q, hq, hqD⟩ := hG.meets D (fun p hp ↦ ((hD (el hp)).1 hp).1) fun p hp ↦ by
    by_cases h : ∃ e, (pr i e).1 ∈ p.1
    · exact ⟨p, (hD p).2 ⟨hp, h⟩, le_of_sub hκ hp hp fun _ h ↦ h⟩
    · have hx := extend (p := p.1) hp hξ hn zero_two fun d hd ↦
        h ⟨⟨d, (comp_mem hd).2⟩, hd⟩
      have h0 : (∅ : ZFSet.{u}) ∈ M := zero_val (M := M) ▸ (zero : M).2
      exact ⟨⟨_, tr.mem_trans hx (cohen_mem hκ)⟩, (hD _).2 ⟨hx, ⟨∅, h0⟩, mem_insert _ _⟩,
        le_of_sub hκ hx hp fun _ h ↦ mem_insert_of_mem _ h⟩
  obtain ⟨-, e, he⟩ := (hD q).1 hqD
  exact ⟨e.1, mem_sUnion.2 ⟨q.1, hq, he⟩, fun e' he' ↦
    g_unique hκ hG he' (mem_sUnion.2 ⟨q.1, hq, he⟩)⟩

/-- For `ξ ≠ η` in `κ` the rows of `g` are different: the conditions with different values in these
two rows form a dense set in `M`. -/
lemma rows_differ {ξ η : ZFSet.{u}} (hξ : ξ ∈ κ) (hη : η ∈ κ) (hne : ξ ≠ η) :
    ∃ n d e, pair (pair ξ n) d ∈ ⋃₀ G ∧ pair (pair η n) e ∈ ⋃₀ G ∧ d ≠ e := by
  let x : M := el (y := ⟨κ, hκ⟩) hξ
  let y : M := el (y := ⟨κ, hκ⟩) hη
  obtain ⟨D, hD⟩ := separate (p := fun p ↦ ∃ n d e, (pr (pr x n) d).1 ∈ p.1 ∧
    (pr (pr y n) e).1 ∈ p.1 ∧ ¬ d = e) (by dfb [DfbF.const (Set.mem_univ _)]) (P hκ)
  obtain ⟨q, hq, hqD⟩ := hG.meets D (fun p hp ↦ ((hD (el hp)).1 hp).1) fun p hp ↦ by
    obtain ⟨n, hn⟩ := fresh (mem_cohen.1 hp).2.1
    have h1 := extend (p := p.1) hp hξ (nat_mem n) zero_two fun d ↦ hn ξ d
    have h2 := extend h1 hη (nat_mem n) one_two fun d hd ↦ by
      rcases mem_insert_iff.1 hd with h | h
      · exact hne (pair_inj.1 (pair_inj.1 h).1).1.symm
      · exact hn _ _ h
    have h0 : (∅ : ZFSet.{u}) ∈ M := zero_val (M := M) ▸ (zero : M).2
    refine ⟨⟨_, tr.mem_trans h2 (cohen_mem hκ)⟩, (hD _).2 ⟨h2,
      ⟨_, tr.mem_trans (nat_mem n) (om : M).2⟩, ⟨∅, h0⟩, ⟨{∅}, tr.singleton_mem h0⟩,
      mem_insert_of_mem _ (mem_insert _ _), mem_insert _ _,
      fun e ↦ zero_ne_one (congrArg Subtype.val e)⟩,
      le_of_sub hκ h2 hp fun _ h ↦ mem_insert_of_mem _ (mem_insert_of_mem _ h)⟩
  obtain ⟨-, n, d, e, h1, h2, h3⟩ := (hD q).1 hqD
  exact ⟨n.1, d.1, e.1, mem_sUnion.2 ⟨q.1, hq, h1⟩, mem_sUnion.2 ⟨q.1, hq, h2⟩,
    fun h ↦ h3 (Subtype.ext h)⟩

/-! ### Step 3 -/

/-- `M[G]` contains the set of its functions `ω → {0, 1}`, and an injective map of `κ` into this
set. It takes `ξ` to the row `n ↦ g(ξ, n)`. -/
lemma many_sequences : ∃ S ∈ Ext (P hκ) G,
    (∀ f, f ∈ S ↔ f ∈ Ext (P hκ) G ∧ IsFunc Ordinal.omega0.toZFSet two f) ∧
    ∃ j ∈ Ext (P hκ) G, IsInjFunc κ S j ∧ ∀ ξ f, pair ξ f ∈ j →
      ∀ n e, pair n e ∈ f ↔ pair (pair ξ n) e ∈ ⋃₀ G := by
  let N := Ext (P hκ) G
  have : Fact N.IsTransitive := ⟨ext_transitive _ _⟩
  have : N ⊨ Theory.zf := Extension.ext_zf (ground hκ) hG
  have hg := g_func hκ hG
  let g : N := ⟨⋃₀ G, tr.sUnion_mem (Extension.generic_mem hG)⟩
  let K : N := ⟨κ, ground_sub hG hκ⟩
  let W : N := ⟨prod Ordinal.omega0.toZFSet two, prod_mem (om : N).2 ⟨two, two_mem⟩⟩
  -- the set of the functions
  obtain ⟨X, hX⟩ := power W
  obtain ⟨S, hS⟩ := separate (p := fun f ↦ ∀ n : N, n.1 ∈ (om : N).1 → ∃ e, (pr n e).1 ∈ f.1 ∧
    ∀ e', (pr n e').1 ∈ f.1 → e' = e) (by dfb [DfbF.const (Set.mem_univ _)]) X
  have hS' : ∀ f, f ∈ S.1 ↔ f ∈ N ∧ IsFunc Ordinal.omega0.toZFSet two f := by
    intro f
    constructor
    · intro hf
      obtain ⟨h1, h2⟩ := (hS (el hf)).1 hf
      refine ⟨(el hf).2, fun w hw ↦ (hX (el hf)).1 h1 (el (y := el hf) hw) hw, fun n hn ↦ ?_⟩
      obtain ⟨e, he, h⟩ := h2 (el (y := (om : N)) hn) hn
      exact ⟨e.1, he, fun e' he' ↦
        congrArg Subtype.val (h ⟨e', (comp_mem (z := el hf) he').2⟩ he')⟩
    · rintro ⟨hf, h⟩
      refine (hS ⟨f, hf⟩).2 ⟨(hX _).2 fun w hw ↦ h.1 hw, fun n hn ↦ ?_⟩
      obtain ⟨e, he, h'⟩ := h.2 n.1 hn
      exact ⟨⟨e, (comp_mem (z := ⟨f, hf⟩) he).2⟩, he, fun e' he' ↦ Subtype.ext (h' _ he')⟩
  -- the map to the rows
  obtain ⟨j, hj⟩ := separate (p := fun w ↦ ∃ ξ f, w = pr ξ f ∧
      ∀ n e, (pr n e).1 ∈ f.1 ↔ (pr (pr ξ n) e).1 ∈ g.1)
    (by dfb [DfbF.const (Set.mem_univ _)]) ⟨prod K.1 S.1, prod_mem K.2 S⟩
  have hjp : ∀ ξ f : N, (pr ξ f).1 ∈ j.1 ↔ (ξ.1 ∈ κ ∧ f.1 ∈ S.1) ∧
      ∀ n e, (pr n e).1 ∈ f.1 ↔ (pr (pr ξ n) e).1 ∈ g.1 := by
    intro ξ f
    refine (hj _).trans (and_congr pair_mem_prod ⟨?_, fun h ↦ ⟨ξ, f, rfl, h⟩⟩)
    rintro ⟨ξ', f', e, h⟩; obtain ⟨rfl, rfl⟩ := pr_inj.1 e; exact h
  have hrow : ∀ ξ f, pair ξ f ∈ j.1 → ∀ n e, pair n e ∈ f ↔ pair (pair ξ n) e ∈ g.1 := by
    intro ξ f h n e
    obtain ⟨hξ, hf⟩ := comp_mem h
    have h' := ((hjp ⟨ξ, hξ⟩ ⟨f, hf⟩).1 h).2
    constructor
    · intro k
      obtain ⟨hn, he⟩ := comp_mem (z := ⟨f, hf⟩) k
      exact (h' ⟨n, hn⟩ ⟨e, he⟩).1 k
    · intro k
      obtain ⟨hi, he⟩ := comp_mem (z := g) k
      exact (h' ⟨n, tr.mem_of_pair_mem_right hi⟩ ⟨e, he⟩).2 k
  refine ⟨S.1, S.2, hS', j.1, j.2, ⟨⟨fun w hw ↦ ?_, fun ξ hξ ↦ ?_⟩, fun ξ η f h1 h2 ↦ ?_⟩, hrow⟩
  · exact ((hj (el hw)).1 hw).1
  · -- the row of `ξ` lies in `M[G]`
    let x : N := el (y := K) hξ
    obtain ⟨f, hf⟩ := separate (p := fun w ↦ ∃ n e, w = pr n e ∧ (pr (pr x n) e).1 ∈ g.1)
      (by dfb [DfbF.const (Set.mem_univ _)]) W
    have hfp : ∀ n e : N, (pr n e).1 ∈ f.1 ↔ (pr (pr x n) e).1 ∈ g.1 := by
      intro n e
      refine (hf _).trans ⟨?_, fun h ↦ ⟨?_, n, e, rfl, h⟩⟩
      · rintro ⟨-, n', e', h, k⟩; obtain ⟨rfl, rfl⟩ := pr_inj.1 h; exact k
      · obtain ⟨h1, h2⟩ := pair_mem_prod.1 (hg.1 h)
        exact pair_mem_prod.2 ⟨(pair_mem_prod.1 h1).2, h2⟩
    have hfS : f.1 ∈ S.1 := by
      refine (hS' f.1).2 ⟨f.2, fun w hw ↦ ((hf (el hw)).1 hw).1, fun n hn ↦ ?_⟩
      obtain ⟨e, he, h⟩ := hg.2 (pair ξ n) (pair_mem_prod.2 ⟨hξ, hn⟩)
      let n' : N := el (y := (om : N)) hn
      refine ⟨e, (hfp n' ⟨e, (comp_mem (z := g) he).2⟩).2 he, fun e' he' ↦ h e' ?_⟩
      exact (hfp n' ⟨e', (comp_mem he').2⟩).1 he'
    refine ⟨f.1, (hjp x f).2 ⟨⟨hξ, hfS⟩, hfp⟩, fun f' hf' ↦ ?_⟩
    have hf'N := (comp_mem hf').2
    have h1 := (hS' f').1 ((hjp x ⟨f', hf'N⟩).1 hf').1.2
    have h2 := (hS' f.1).1 hfS
    ext w
    constructor
    · intro hw
      obtain ⟨n, -, e, -, rfl⟩ := mem_prod.1 (h1.2.1 hw)
      obtain ⟨hn, he⟩ := comp_mem (z := ⟨f', hf'N⟩) hw
      exact (hfp ⟨n, hn⟩ ⟨e, he⟩).2 ((hrow ξ f' hf' n e).1 hw)
    · intro hw
      obtain ⟨n, -, e, -, rfl⟩ := mem_prod.1 (h2.2.1 hw)
      obtain ⟨hn, he⟩ := comp_mem hw
      exact (hrow ξ f' hf' n e).2 ((hfp ⟨n, hn⟩ ⟨e, he⟩).1 hw)
  · by_contra hne
    have hξ := ((hj (el h1)).1 h1).1
    have hη := ((hj (el h2)).1 h2).1
    obtain ⟨n, d, e, h3, h4, h5⟩ := rows_differ hκ hG (pair_mem_prod.1 hξ).1
      (pair_mem_prod.1 hη).1 hne
    refine h5 (g_unique hκ hG h3 ((hrow ξ f h1 n e).1 ((hrow η f h2 n e).2 h4)))

/-- The values of `M[G]` that part (b) and the last claim of part (a) need: two cardinal numbers of
`M` above `ω` give `2^ℵ₀ ≥ ℵ₂` in `M[G]`. -/
lemma geAleph2_ext (hAC : M ⊨ wellOrdering) (hc : (M : Set ZFSet.{u}).Countable)
    (hκ' : CardIn M κ) {c : ZFSet.{u}} (hcM : CardIn M c) (h1 : Ordinal.omega0.toZFSet ∈ c)
    (h2 : c ∈ κ) : Ext (P hκ) G ⊨ geAleph2 := by
  have : Fact (Ext (P hκ) G).IsTransitive := ⟨ext_transitive _ _⟩
  have : Ext (P hκ) G ⊨ Theory.zf := Extension.ext_zf (ground hκ) hG
  have hcard := part_b hAC hc (ground hκ) (ccc hAC hκ) hG
  obtain ⟨S, hS, h3, j, hj, h4, -⟩ := many_sequences hκ hG
  exact realize_geAleph2.2 ⟨c, κ, h1, h2, (hcard c).1 hcM, (hcard κ).1 hκ', S, hS,
    fun f hf ↦ ((h3 f).1 hf).2, j, hj, h4⟩

end

/-! ### The alephs -/

lemma aleph_card {C : ZFSet.{u} → Prop} {κ : Ordinal.{u}} {n : ℕ}
    (h : IsAleph C n κ) :
    Cardinal.mk {m : Ordinal.{u} // m < κ ∧ Ordinal.omega0 ≤ m ∧ C m.toZFSet} = n := by
  have := congrArg Ordinal.card h.2.2
  rwa [Ordinal.card_type, Ordinal.lift_natCast, Ordinal.card_nat] at this

/-- Below `ℵ₂` there is a cardinal number above `ω`. -/
lemma aleph_two {C : ZFSet.{u} → Prop} {κ : Ordinal.{u}} (h : IsAleph C 2 κ) :
    ∃ c, C c ∧ Ordinal.omega0.toZFSet ∈ c ∧ c ∈ κ.toZFSet := by
  have h2 := aleph_card (n := 2) (by exact_mod_cast h)
  obtain ⟨a, b, hab⟩ := (Cardinal.one_lt_iff_nontrivial.1
    (by rw [h2]; exact_mod_cast Nat.one_lt_two)).exists_pair_ne
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm (lt_of_le_of_ne (not_lt.1 hlt) fun e ↦ hab (Subtype.ext e.symm))
  exact ⟨b.1.toZFSet, b.2.2.2, Ordinal.toZFSet_mem_toZFSet_iff.2 (a.2.2.1.trans_lt hlt),
    Ordinal.toZFSet_mem_toZFSet_iff.2 b.2.1⟩

lemma aleph_lt {C : ZFSet.{u} → Prop} {l κ : Ordinal.{u}} (hl : IsAleph C 1 l)
    (hκ : IsAleph C 2 κ) : l < κ := by
  by_contra h
  have h1 := aleph_card (n := 1) (by exact_mod_cast hl)
  have h2 := aleph_card (n := 2) (by exact_mod_cast hκ)
  have := Cardinal.mk_le_of_injective (f := fun x : {m : Ordinal.{u} // m < κ ∧
    Ordinal.omega0 ≤ m ∧ C m.toZFSet} ↦ (⟨x.1, x.2.1.trans_le (not_lt.1 h), x.2.2⟩ :
      {m : Ordinal.{u} // m < l ∧ Ordinal.omega0 ≤ m ∧ C m.toZFSet}))
    fun x y e ↦ Subtype.ext (congrArg (fun z ↦ z.1) e)
  rw [h1, h2] at this
  exact absurd (Nat.cast_le.1 this) (by omega)

/-! ### Part (a) -/

/-- Part (a) of `logic.forcing.not-ch`. -/
theorem part_a [Fact M.IsTransitive] [M ⊨ Theory.zf] (hAC : M ⊨ wellOrdering)
    (hc : (M : Set ZFSet.{u}).Countable) {κ : Ordinal.{u}} (hκ : CardIn M κ.toZFSet)
    {G : ZFSet.{u}} (hG : Generic (P hκ.1) (le hκ.1) G) :
    (Ext (P hκ.1) G ⊨ Theory.zf ∧ Ext (P hκ.1) G ⊨ wellOrdering) ∧
    (∀ m, CardIn M m ↔ CardIn (Ext (P hκ.1) G) m) ∧
    (∃ S ∈ Ext (P hκ.1) G,
      (∀ f, f ∈ S ↔ f ∈ Ext (P hκ.1) G ∧ IsFunc Ordinal.omega0.toZFSet two f) ∧
      (∃ j ∈ Ext (P hκ.1) G, IsInjFunc κ.toZFSet S j) ∧
      (IsAleph (CardIn M) 2 κ → ∀ l, IsAleph (CardIn (Ext (P hκ.1) G)) 1 l →
        ∀ f ∈ Ext (P hκ.1) G, ¬ IsSurjFunc l.toZFSet S f)) ∧
    (IsAleph (CardIn M) 2 κ → IsAleph (CardIn (Ext (P hκ.1) G)) 2 κ ∧
      Ext (P hκ.1) G ⊨ geAleph2 ∧ ¬ Ext (P hκ.1) G ⊨ ch) := by
  have : Fact (Ext (P hκ.1) G).IsTransitive := ⟨ext_transitive _ _⟩
  -- step 1 and the theorems on the extension and on the cardinal numbers
  have hg : Ground (P hκ.1) (le hκ.1) := ground hκ.1
  have hccc : CCC (P hκ.1) (le hκ.1) := ccc hAC hκ.1
  have hzf : Ext (P hκ.1) G ⊨ Theory.zf := Extension.ext_zf hg hG
  obtain ⟨-, -, hcard, hal⟩ := cardinals hAC hc hg hccc hG
  obtain ⟨S, hS, h1, j, hj, h2, -⟩ := many_sequences hκ.1 hG
  refine ⟨⟨hzf, Extension.ext_choice hAC hg hG⟩, hcard, ⟨S, hS, h1, ⟨j, hj, h2⟩,
    fun h l hl f hf hs ↦ ?_⟩, fun h ↦ ?_⟩
  · exact no_surj ((hcard _).1 hκ) (Ordinal.toZFSet_mem_toZFSet_iff.2
      (aleph_lt hl ((hal 2 κ).1 h))) hj hf (fun _ h ↦ h) h2 hs
  · obtain ⟨c, hcM, h3, h4⟩ := aleph_two h
    have h5 := geAleph2_ext hκ.1 hG hAC hc hκ hcM h3 h4
    exact ⟨(hal 2 κ).1 h, h5, not_ch_of_geAleph2 h5⟩

/-! ### Part (b) -/

/-- The axiom of choice in the form `wellOrdering` is true in the universe of sets. -/
lemma univ_wellOrdering : ZFSet.{u} ⊨ wellOrdering := by
  have h : ZFSet.{u} ⊨ wellOrdering ↔ ∀ x : ZFSet.{u}, ∃ r : ZFSet.{u},
      ((∀ a, pair a a ∉ r) ∧ ∀ a b c, pair a b ∈ r → pair b c ∈ r → pair a c ∈ r) ∧
      ∀ y : ZFSet.{u}, (∃ a, a ∈ y) → (∀ a ∈ y, a ∈ x) →
        ∃ m ∈ y, ∀ b ∈ y, b = m ∨ pair m b ∈ r := by
    have hp : ∀ {n : ℕ} (v : Fin 3 → Fin n) (e : Empty → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
        (pm v).Realize e xs ↔ pair (xs (v 0)) (xs (v 1)) ∈ xs (v 2) := by
      intro n v e xs
      simp [pm, Formula.boundedFormula_realize_relabel, nice_univ.pair]
    simp only [wellOrdering, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_imp, BoundedFormula.realize_sup, hp]
    simp [Fin.snoc]
  rw [h]
  intro x
  let R : ZFSet.{u} → ZFSet.{u} → Prop := WellOrderingRel
  have hwf : WellFounded R := (inferInstance : IsWellOrder ZFSet.{u} WellOrderingRel).wf
  let r : ZFSet.{u} := (prod x x).sep fun w ↦ ∃ a b, w = pair a b ∧ R a b
  have hr : ∀ a b, pair a b ∈ r ↔ (a ∈ x ∧ b ∈ x) ∧ R a b := by
    intro a b
    rw [mem_sep, pair_mem_prod]
    refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨a, b, rfl, h⟩⟩
    rintro ⟨a', b', e, h⟩; obtain ⟨rfl, rfl⟩ := pair_inj.1 e; exact h
  refine ⟨r, ⟨fun a h ↦ hwf.irrefl.irrefl a ((hr a a).1 h).2, fun a b c h h' ↦ ?_⟩,
    fun y hy hyx ↦ ?_⟩
  · obtain ⟨⟨h1, -⟩, h2⟩ := (hr a b).1 h
    obtain ⟨⟨-, h3⟩, h4⟩ := (hr b c).1 h'
    exact (hr a c).2 ⟨⟨h1, h3⟩, _root_.trans h2 h4⟩
  · obtain ⟨m, hm, hmin⟩ := hwf.has_min {a | a ∈ y} hy
    refine ⟨m, hm, fun b hb ↦ ?_⟩
    rcases trichotomous_of R b m with h | h | h
    exacts [absurd h (hmin b hb), .inl h, .inr ((hr m b).2 ⟨⟨hyx m hm, hyx b hb⟩, h⟩)]

/-- In the universe of sets there are two cardinal numbers above `ω`, namely `ℵ₁` and `ℵ₂`. -/
lemma univ_twoCardinals : ZFSet.{u} ⊨ twoCardinals := by
  have hF : ∀ a : Ordinal.{u}, cardF.Realize ![(Cardinal.aleph a).ord.toZFSet] := by
    intro a
    refine (realize_cardF nice_univ _).2 fun l hl f hf ↦ ?_
    by_contra hno
    simp only [not_exists, not_and, not_forall, not_not] at hno
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (show l ∈ (Cardinal.aleph a).ord.toZFSet
      from hl)
    choose g hg hg' using fun y : (Cardinal.aleph a).ord.toZFSet ↦ hno y.1 y.2
    have h1 : card (Cardinal.aleph a).ord.toZFSet ≤ card o.toZFSet := by
      rw [card_le_card_iff_mk_le]
      exact Cardinal.mk_le_of_injective (f := fun y ↦ (⟨g y, hg y⟩ : o.toZFSet)) fun y z e ↦
        Subtype.ext (hf (g y) y.1 z.1 (hg' y) (by
          have e' : g y = g z := congrArg Subtype.val e
          rw [e']; exact hg' z))
    rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet, Cardinal.card_ord] at h1
    exact absurd (Cardinal.lt_ord.1 ho) (not_lt.2 h1)
  have hlt : ∀ a b : Ordinal.{u}, a < b →
      (Cardinal.aleph a).ord.toZFSet ∈ (Cardinal.aleph b).ord.toZFSet := fun a b h ↦
    Ordinal.toZFSet_mem_toZFSet_iff.2 (Cardinal.ord_lt_ord.2 (Cardinal.aleph_lt_aleph.2 h))
  rw [twoCardinals, Sentence.Realize, Formula.realize_iExs]
  refine ⟨![Ordinal.omega0.toZFSet, (Cardinal.aleph 1).ord.toZFSet,
    (Cardinal.aleph 2).ord.toZFSet], ?_⟩
  rw [Formula.realize_relabel, Sum.elim_comp_inr,
    realize_towerF nice_univ realize_isOrdinalFormula]
  refine ⟨rfl, isOrdinal_toZFSet _, ?_, hlt 1 2 one_lt_two, hF 1, hF 2⟩
  have := hlt 0 1 zero_lt_one
  rwa [Cardinal.aleph_zero, Cardinal.ord_aleph0] at this

/-- There is a countable transitive set in which all axioms of ZFC and `2^ℵ₀ ≥ ℵ₂` are true, and so
the continuum hypothesis is false. The set `M` with which the construction starts is given by the
theorem of Löwenheim and Skolem and the collapse, applied to the universe of sets of Lean. -/
theorem part_b : ∃ N : ZFSet.{u}, N.IsTransitive ∧ (N : Set ZFSet.{u}).Countable ∧
    N ⊨ Theory.zf ∧ N ⊨ wellOrdering ∧ N ⊨ geAleph2 ∧ ¬ N ⊨ ch := by
  have hzf : ZFSet.{u} ⊨ Theory.zf := (model_zfc.{u}).mono (Set.subset_insert _ _)
  have : Infinite ZFSet.{u} := Infinite.of_injective (fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet)
    fun m n h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h)
  obtain ⟨M, hM, hc, -, h⟩ := Reflection.countable_transitive (A := ZFSet.{u}) id
    Function.injective_id relMap_mem
    (Theory.realize_sentence_of_mem Theory.zf (φ := set.extensionality) (by simp))
  have : Fact M.IsTransitive := ⟨hM⟩
  have hMzf : M ⊨ Theory.zf := (Theory.model_iff _).2 fun σ hσ ↦
    (h σ).2 (Theory.realize_sentence_of_mem Theory.zf hσ)
  have hAC : M ⊨ wellOrdering := (h _).2 univ_wellOrdering
  obtain ⟨c, κ, h1, h2, h3, h4⟩ := realize_twoCardinals.1 ((h _).2 univ_twoCardinals)
  have hg := ground h4.1
  obtain ⟨p, hp⟩ := hg.nonempty
  obtain ⟨G, hG, -⟩ := exists_generic hg hc hp
  have h5 := geAleph2_ext h4.1 hG hAC hc h4 h3 h1 h2
  have : Fact (Ext (P h4.1) G).IsTransitive := ⟨ext_transitive _ _⟩
  have hN : Ext (P h4.1) G ⊨ Theory.zf := Extension.ext_zf hg hG
  exact ⟨Ext (P h4.1) G, ext_transitive _ _, Extension.ext_countable hc G, hN,
    Extension.ext_choice hAC hg hG, h5, not_ch_of_geAleph2 h5⟩

/-- `logic.forcing.not-ch.proof`. (a) Let `M` be a countable transitive set in which the axioms of
ZFC are true, `κ` a cardinal number of `M`, and `G` generic over `M` for `P = Fn(κ × ω, {0, 1})`. In
`M[G]` the axioms of ZFC are true, the cardinal numbers are those of `M`, and there is an injective
map of `κ` into the set `S` of all functions `ω → {0, 1}`. For `κ = ℵ₂` of `M` this is `ℵ₂` of
`M[G]`, no function in `M[G]` maps `ℵ₁` onto `S`, the sentence `2^ℵ₀ ≥ ℵ₂` is true in `M[G]`, and
the continuum hypothesis is false there. (b) There is a countable transitive set in which the axioms
of ZFC and `2^ℵ₀ ≥ ℵ₂` are true. So `2^ℵ₀ < ℵ₂` and the continuum hypothesis do not follow from the
axioms of ZFC. -/
theorem not_ch :
    (∀ M : ZFSet.{u}, ∀ _ : Fact M.IsTransitive, ∀ _ : M ⊨ Theory.zf, M ⊨ wellOrdering →
      (M : Set ZFSet.{u}).Countable → ∀ (κ : Ordinal.{u}) (hκ : CardIn M κ.toZFSet) (G : ZFSet.{u}),
      Generic (P hκ.1) (le hκ.1) G →
      (Ext (P hκ.1) G ⊨ Theory.zf ∧ Ext (P hκ.1) G ⊨ wellOrdering) ∧
      (∀ m, CardIn M m ↔ CardIn (Ext (P hκ.1) G) m) ∧
      (∃ S ∈ Ext (P hκ.1) G,
        (∀ f, f ∈ S ↔ f ∈ Ext (P hκ.1) G ∧ IsFunc Ordinal.omega0.toZFSet two f) ∧
        (∃ j ∈ Ext (P hκ.1) G, IsInjFunc κ.toZFSet S j) ∧
        (IsAleph (CardIn M) 2 κ → ∀ l, IsAleph (CardIn (Ext (P hκ.1) G)) 1 l →
          ∀ f ∈ Ext (P hκ.1) G, ¬ IsSurjFunc l.toZFSet S f)) ∧
      (IsAleph (CardIn M) 2 κ → IsAleph (CardIn (Ext (P hκ.1) G)) 2 κ ∧
        Ext (P hκ.1) G ⊨ geAleph2 ∧ ¬ Ext (P hκ.1) G ⊨ ch)) ∧
    (∃ N : ZFSet.{u}, N.IsTransitive ∧ (N : Set ZFSet.{u}).Countable ∧
      N ⊨ Theory.zf ∧ N ⊨ wellOrdering ∧ N ⊨ geAleph2 ∧ ¬ N ⊨ ch) ∧
    ¬ insert wellOrdering Theory.zf ⊨ᵇ ∼geAleph2 ∧ ¬ insert wellOrdering Theory.zf ⊨ᵇ ch := by
  refine ⟨fun M _ _ hAC hc κ hκ G hG ↦ part_a hAC hc hκ hG, part_b, ?_⟩
  obtain ⟨N, -, -, h1, h2, h3, h4⟩ := part_b.{u}
  have hN : N ⊨ insert wellOrdering Theory.zf := (Theory.model_insert_iff).2 ⟨h2, h1⟩
  have : Nonempty N := by
    obtain ⟨x, -⟩ := set.realize_emptySet.1 (Theory.realize_sentence_of_mem (M := N) Theory.zf
      (φ := set.emptySet) (by simp))
    exact ⟨x⟩
  exact ⟨fun h ↦ (Formula.realize_not.1 (h.realize_sentence N)) h3,
    fun h ↦ h4 (h.realize_sentence N)⟩

end Arche.Lessons.ModelsOfSetTheory.NotCH
