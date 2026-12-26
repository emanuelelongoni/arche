import Arche.Lessons.Partitions.Exponential
import Arche.Lessons.Partitions.Lagrange
import Arche.Lessons.Graphs.Pitman
import Arche.Lessons.Graphs.Tree

/-!
Forests with a marked point in each tree (`x.comb.series.forests.solution`): their numbers from the
powers of one series, and the bijection with the trees that have one more point.
-/

namespace Arche.Lessons.Next.N7Series.Forests
open PowerSeries Finset SimpleGraph Partitions.Exponential
open Partitions.Lagrange (Sol byResidues)
open Graphs.Pitman (Trees)
open scoped Classical
noncomputable section

/-! ### Step 1: the series of the trees with a marked point -/

/-- The number of trees on `V` with a marked point is `n ^ (n - 1)`, also for `n = 1`. -/
lemma card_marked (V : Type) [Fintype V] [Nonempty V] :
    Nat.card (Trees V × V) = Fintype.card V ^ (Fintype.card V - 1) := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := V)]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := V))
  cases m with
  | zero => rw [Graphs.Pitman.singletonCount hm, hm]; rfl
  | succ m =>
    rw [Graphs.Pitman.cayley (n := m) hm, hm, ← pow_succ]
    rfl

/-- `n ^ (n - 1)` for `n ≥ 1`, and `0` for `n = 0`. -/
def marked (n : ℕ) : ℚ := if n = 0 then 0 else (n : ℚ) ^ (n - 1)

/-- `f = ∑ n ^ (n - 1) Xⁿ / n!`, the sum over `n ≥ 1`. -/
def f : ℚ⟦X⟧ := mk fun n => marked n / n.factorial

lemma coeff_exp_pow (n j : ℕ) : coeff j (exp ℚ ^ n) = (n : ℚ) ^ j / j.factorial := by
  rw [exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

lemma unit_exp : IsUnit (constantCoeff (exp ℚ)) := by simp

/-- `f = X e^f`: the solution of this equation has the coefficients of `f`. -/
lemma sol : Sol (exp ℚ) f := by
  obtain ⟨⟨g, hg, -⟩, co⟩ := byResidues (exp ℚ) unit_exp
  have e : f = g := by
    ext n
    rw [f, coeff_mk]
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, hg.1]; simp [marked]
    | succ n =>
      have h := co g hg (n + 1) 1 le_rfl (by omega)
      rw [pow_one, coeff_exp_pow] at h
      rw [h, marked, Nat.factorial_succ]
      simp only [Nat.add_sub_cancel, Algebra.algebraMap_self, RingHom.id_apply]
      push_cast
      have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp
  exact e ▸ hg

/-- `[Xⁿ] f ^ k = k / n * n ^ (n - k) / (n - k)!`. -/
lemma coeff_pow {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    coeff n (f ^ k) = (k : ℚ) / n * ((n : ℚ) ^ (n - k) / (n - k).factorial) := by
  rw [(byResidues (exp ℚ) unit_exp).2 f sol n k hk hn, coeff_exp_pow]
  rfl

/-! ### Forests -/

/-- A graph without cycles and a set of marked points, one in each component. -/
def Forest (V : Type) : Type :=
  {F : SimpleGraph V × Set V // F.1.IsAcyclic ∧
    ∀ C : F.1.ConnectedComponent, ∃! m, m ∈ F.2 ∧ F.1.connectedComponentMk m = C}

/-- The number of trees of a forest. -/
def parts {V : Type} (F : Forest V) : ℕ := Nat.card F.1.1.ConnectedComponent

instance {V : Type} [Finite V] : Finite (Forest V) := Subtype.finite

variable {n : ℕ}

local instance : Fintype (Setoid (Fin n)) := partType

/-- The forests whose trees have the blocks of `s` as their sets of points. -/
abbrev Over (s : Setoid (Fin n)) := {F : Forest (Fin n) // F.1.1.reachableSetoid = s}

/-- A graph has no cycle if its restrictions to the components have none. -/
lemma acyclic_of_blocks {s : Setoid (Fin n)} (G : SimpleGraph (Fin n))
    (hs : G.reachableSetoid = s)
    (h : ∀ i, (G.comap (Subtype.val : Block s i → Fin n)).IsAcyclic) : G.IsAcyclic := by
  intro v c hc
  have on : ∀ x ∈ c.support, Quotient.mk s x = Quotient.mk s v := fun x hx =>
    Quotient.sound (by rw [← hs]; exact (c.takeUntil x hx).reachable.symm)
  have hc' : ((c.induce {x | Quotient.mk s x = Quotient.mk s v} on).map
      (Embedding.induce _).toHom).IsCycle := by
    rw [Walk.map_induce]; exact hc
  exact h (Quotient.mk s v) _ ((Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp hc')

/-- A forest over `s` is a choice of a tree with a marked point on each block. -/
lemma card_over (s : Setoid (Fin n)) :
    Nat.card (Over s) = ∏ i : Quotient s, Nat.card (Trees (Block s i) × Block s i) := by
  rw [← Nat.card_pi]
  have conn (G : SimpleGraph (Fin n)) (h : G.reachableSetoid = s) (x y : Fin n) :
      G.connectedComponentMk x = G.connectedComponentMk y ↔ Quotient.mk s x = Quotient.mk s y := by
    rw [Quotient.eq, ← h]; exact ConnectedComponent.eq
  have ex (F : Over s) (i : Quotient s) : ∃! m : Block s i, m.1 ∈ F.1.1.2 := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective i
    obtain ⟨m, ⟨h₁, h₂⟩, u⟩ := F.1.2.2 (F.1.1.1.connectedComponentMk x)
    exact ⟨⟨m, (conn _ F.2 _ _).mp h₂⟩, h₁, fun y hy =>
      Subtype.ext (u y ⟨hy, (conn _ F.2 _ _).mpr y.2⟩)⟩
  let r (F : Over s) (i : Quotient s) : Trees (Block s i) × Block s i :=
    (⟨(restrictGraph s ⟨F.1.1.1, F.2⟩ i).1, (restrictGraph s ⟨F.1.1.1, F.2⟩ i).2,
      F.1.2.1.comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective⟩, (ex F i).choose)
  refine Nat.card_congr (Equiv.ofBijective r ⟨fun F H e => ?_, fun t => ?_⟩)
  · have g : F.1.1.1 = H.1.1.1 := congrArg Subtype.val ((components s).1
      (a₁ := ⟨F.1.1.1, F.2⟩) (a₂ := ⟨H.1.1.1, H.2⟩)
      (funext fun i => Subtype.ext (congrArg (fun t => (t i).1.1) e)))
    refine Subtype.ext (Subtype.ext (Prod.ext g (Set.ext fun x => ?_)))
    have mem (F : Over s) : x ∈ F.1.1.2 ↔ (r F (Quotient.mk s x)).2.1 = x := by
      have h := (ex F (Quotient.mk s x)).choose_spec
      constructor
      · intro hx
        exact congrArg Subtype.val (h.2 ⟨x, rfl⟩ hx).symm
      · intro hx
        rw [← hx]; exact h.1
    rw [mem, mem, e]
  · obtain ⟨⟨G, hG⟩, eq⟩ := (components s).2 fun i => ⟨(t i).1.1, (t i).1.2.connected⟩
    have eq' (i) : G.comap (Subtype.val : Block s i → Fin n) = (t i).1.1 :=
      congrArg Subtype.val (congrFun eq i)
    let M : Set (Fin n) := {x | (t (Quotient.mk s x)).2.1 = x}
    have mM (i : Quotient s) : (t i).2.1 ∈ M := by
      have := (t i).2.2
      change (t (Quotient.mk s (t i).2.1)).2.1 = _
      rw [this]
    let F : Over s := ⟨⟨(G, M), acyclic_of_blocks G hG fun i => by
        rw [eq']; exact (t i).1.2.isAcyclic, fun C => by
        induction C using ConnectedComponent.ind with
        | _ x =>
          refine ⟨(t (Quotient.mk s x)).2.1, ⟨mM _, (conn G hG _ _).mpr (t _).2.2⟩, ?_⟩
          rintro y ⟨hy, k⟩
          have := (conn G hG _ _).mp k
          rw [← this]; exact Eq.symm hy⟩, hG⟩
    refine ⟨F, funext fun i => Prod.ext (Subtype.ext (eq' i)) ?_⟩
    exact ((ex F i).choose_spec.2 _ (mM i)).symm

/-! ### Step 2: exactly `k` trees -/

lemma marked_block (s : Setoid (Fin n)) (i : Quotient s) :
    (Nat.card (Trees (Block s i) × Block s i) : ℚ) = marked (Fintype.card (Block s i)) := by
  have : Nonempty (Block s i) := Fintype.card_pos_iff.mp (blockPos s i)
  rw [card_marked, marked, ite_eq_right (blockPos s i).ne']
  push_cast; rfl

/-- The exponential formula counts each forest with the factor `t ^ k`, where `k` is the number of
its trees. -/
lemma total_forests (R : Type) [CommRing R] [Algebra ℚ R] (t : R) (n : ℕ) :
    total (R := R) (fun m => t * algebraMap ℚ R (marked m)) n =
      ∑ᶠ F : Forest (Fin n), t ^ parts F := by
  have := Fintype.ofFinite (Forest (Fin n))
  rw [finsum_eq_sum_of_fintype, total]
  rw [← (Equiv.sigmaFiberEquiv fun F : Forest (Fin n) => F.1.1.reachableSetoid).sum_comp,
    Fintype.sum_sigma]
  refine sum_congr rfl fun s _ => ?_
  have c (F : Over s) : t ^ parts F.1 = t ^ Fintype.card (Quotient s) := by
    obtain ⟨F, rfl⟩ := F
    rw [parts, ← Nat.card_eq_fintype_card]; rfl
  refine Eq.trans ?_ (sum_congr rfl fun F _ => (c F).symm)
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, blockWeight, prod_mul_distrib, prod_const,
    card_univ, ← map_prod, nsmul_eq_mul, mul_comm]
  congr 1
  rw [← map_natCast (algebraMap ℚ R)]
  congr 1
  rw [show Nat.card _ = _ from card_over s, Nat.cast_prod]
  exact prod_congr rfl fun i _ => (marked_block s i).symm

/-- `n! / k!` times the coefficient of `Xⁿ` in `f ^ k` is the number of forests with `k` trees. -/
lemma card_parts (n k : ℕ) :
    (Nat.card {F : Forest (Fin n) // parts F = k} : ℚ) =
      n.factorial / k.factorial * coeff n (f ^ k) := by
  have := Fintype.ofFinite (Forest (Fin n))
  let c : ℕ → Polynomial ℚ := fun m => Polynomial.X * algebraMap ℚ _ (marked m)
  -- the series with the parameter is `t f`
  have ec : egf c = PowerSeries.C (Polynomial.X : Polynomial ℚ) * PowerSeries.map Polynomial.C f := by
    ext1 m
    rw [coeff_C_mul, coeff_map, egf, coeff_mk, f, coeff_mk, invFact, mul_assoc, ← map_mul,
      mul_one_div]
    rfl
  have h := congrArg (coeff n) (exponential c (by simp [c, marked]))
  have hz : constantCoeff (egf c) = 0 := by simp [egf, c, marked]
  rw [coeff_subst' (.of_constantCoeff_zero' hz), finsum_eq_sum_of_support_subset
    (s := range (n + k + 1))] at h
  · -- compare the coefficients of `t ^ k`
    have h := congrArg (fun p : Polynomial ℚ => p.coeff k) h
    simp only [ec, mul_pow, ← map_pow, coeff_C_mul, coeff_map, smul_eq_mul, coeff_exp,
      Polynomial.finsetSum_coeff] at h
    have r (d : ℕ) : (algebraMap ℚ (Polynomial ℚ) (1 / d.factorial) *
        (Polynomial.X ^ d * Polynomial.C (coeff n (f ^ d)))).coeff k =
        if d = k then 1 / (k.factorial : ℚ) * coeff n (f ^ k) else 0 := by
      rw [show algebraMap ℚ (Polynomial ℚ) (1 / d.factorial) = Polynomial.C (1 / (d.factorial : ℚ))
        from rfl, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
      by_cases e : d = k
      · subst e; simp
      · simp [e, Ne.symm e]
    simp only [r, sum_ite_eq', mem_range, show k < n + k + 1 by omega, ite_true] at h
    rw [egf, coeff_mk, total_forests, finsum_eq_sum_of_fintype, invFact] at h
    rw [show algebraMap ℚ (Polynomial ℚ) (1 / n.factorial) = Polynomial.C (1 / (n.factorial : ℚ))
        from rfl, Polynomial.coeff_mul_C, Polynomial.finsetSum_coeff] at h
    simp only [Polynomial.coeff_X_pow] at h
    have s : (∑ F : Forest (Fin n), if k = parts F then (1 : ℚ) else 0) =
        Nat.card {F : Forest (Fin n) // parts F = k} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
      simp only [eq_comm]
    rw [s] at h
    have n0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp at h ⊢
    linarith
  · intro d hd
    by_contra hn
    simp only [coe_range, Set.mem_Iio] at hn
    exact hd (by simp [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) d) n (by omega)])

/-- Part (a). -/
lemma exactly {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    Nat.card {F : Forest (Fin n) // parts F = k} = (n - 1).choose (k - 1) * n ^ (n - k) := by
  have h := card_parts n k
  rw [coeff_pow hk hn] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : (((m + k).choose k : ℕ) : ℚ) = (m + k).factorial / (k.factorial * m.factorial) := by
    rw [Nat.cast_choose ℚ (Nat.le_add_left k m), Nat.add_sub_cancel]
  rw [← Nat.cast_inj (R := ℚ), h]
  have a₁ : m + (k + 1) - 1 = m + k := by omega
  have a₂ : m + (k + 1) - (k + 1) = m := by omega
  rw [a₁, a₂, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, e,
    show m + (k + 1) = m + k + 1 from rfl, Nat.factorial_succ (m + k), Nat.factorial_succ k]
  have := Nat.factorial_ne_zero
  push_cast
  field_simp

/-! ### Step 3: any number of trees -/

/-- `f / X = e^f`, compared at `Xⁿ`. -/
lemma all (n : ℕ) (hn : 1 ≤ n) : Nat.card (Forest (Fin n)) = (n + 1) ^ (n - 1) := by
  have := Fintype.ofFinite (Forest (Fin n))
  have h := congrArg (coeff n) (exponential (R := ℚ) marked (by simp [marked]))
  have ef : egf marked = f := by
    ext m; simp [egf, f, invFact, div_eq_mul_inv]
  have t := total_forests ℚ 1 n
  simp only [one_mul, one_pow, Algebra.algebraMap_self, RingHom.id_apply] at t
  have s := congrArg (coeff (n + 1)) sol.2
  rw [coeff_succ_X_mul] at s
  rw [ef, ← s, egf, coeff_mk, show total marked n = _ from t, finsum_eq_sum_of_fintype, f, coeff_mk,
    marked, ite_eq_right (by omega), Nat.add_sub_cancel, invFact, Nat.factorial_succ] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Algebra.algebraMap_self,
    RingHom.id_apply] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.card_eq_fintype_card, ← Nat.cast_inj (R := ℚ)]
  have n0 : ((m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (m + 1).factorial_ne_zero
  push_cast at h ⊢
  field_simp at h
  exact mul_right_cancel₀ (by positivity) (h.trans (pow_succ _ _))

/-! ### Step 4: one additional point -/

variable {V : Type}

/-- Add the point `none` and join it to all marked points. -/
def cone (G : SimpleGraph V) (M : Set V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | some x, none => x ∈ M
    | none, some y => y ∈ M
    | none, none => False
  symm := ⟨by rintro (_ | x) (_ | y) h; exacts [h, h, h, h.symm]⟩
  loopless := ⟨by rintro (_ | x) h; exacts [h, G.loopless.irrefl x h]⟩

lemma cone_reach {G : SimpleGraph V} {M : Set V} {x y : V} (h : G.Reachable x y) :
    (cone G M).Reachable (some x) (some y) :=
  h.map (⟨some, fun h => h⟩ : G →g cone G M)

/-- The new graph has the edges of the forest and one more for each marked point. -/
lemma cone_edges [Finite V] (G : SimpleGraph V) (M : Set V) :
    (cone G M).edgeSet.ncard = G.edgeSet.ncard + M.ncard := by
  have e : (cone G M).edgeSet = Sym2.map some '' G.edgeSet ∪ (fun m => s(none, some m)) '' M := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet]
      constructor
      · intro h
        rcases x with _ | x <;> rcases y with _ | y
        · exact h.elim
        · exact .inr ⟨y, h, rfl⟩
        · exact .inr ⟨x, h, Sym2.eq_swap⟩
        · exact .inl ⟨s(x, y), h, rfl⟩
      · rintro (⟨w, hw, k⟩ | ⟨m, hm, k⟩)
        · induction w using Sym2.ind with
          | _ u v =>
            rw [← mem_edgeSet, ← k]
            exact hw
        · rw [← mem_edgeSet, ← k]
          exact hm
  rw [e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective _)),
    Set.ncard_image_of_injective]
  · intro a b h
    simpa using h
  · rw [Set.disjoint_left]
    rintro _ ⟨w, -, rfl⟩ ⟨m, -, k⟩
    induction w using Sym2.ind with
    | _ u v => simp at k

/-- Each component has one marked point, so there are as many marked points as trees. -/
lemma card_marks (F : Forest V) : F.1.2.ncard = parts F := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun m => F.1.1.connectedComponentMk m.1)
    ⟨fun a b h => Subtype.ext ((F.2.2 _).unique ⟨a.2, h⟩ ⟨b.2, rfl⟩), fun C => ?_⟩)
  obtain ⟨m, ⟨h, k⟩, -⟩ := F.2.2 C
  exact ⟨⟨m, h⟩, k⟩

/-- The new graph is connected and has as many edges as the forest has points. -/
lemma cone_tree [Fintype V] (F : Forest V) : (cone F.1.1 F.1.2).IsTree := by
  refine (Graphs.Tree.equivalent _).1.mpr ⟨⟨?_⟩, ?_⟩
  · have key (x : Option V) : (cone F.1.1 F.1.2).Reachable x none := by
      rcases x with _ | x
      · rfl
      obtain ⟨m, ⟨h, k⟩, -⟩ := F.2.2 (F.1.1.connectedComponentMk x)
      refine (cone_reach (ConnectedComponent.exact k).symm).trans (Adj.reachable ?_)
      exact h
    exact fun x y => (key x).trans (key y).symm
  · have := (Graphs.Tree.count F.1.1).2.mpr F.2.1
    rw [cone_edges, card_marks, Fintype.card_option, Nat.add_sub_cancel, parts]
    unfold Graphs.Tree.c at this
    omega

/-- Remove the point `none` and mark its former neighbours. -/
def remove (T : Trees (Option V)) : Forest V :=
  ⟨(T.1.comap some, {m | T.1.Adj none (some m)}),
    T.2.isAcyclic.comap ⟨some, fun h => h⟩ (Option.some_injective _), fun C => by
    induction C using ConnectedComponent.ind with
    | _ x =>
      -- a walk to the point `none` arrives there from a marked point
      have key : ∀ (u v : Option V) (_ : T.1.Walk u v), v = none → ∀ x, u = some x →
          ∃ m, T.1.Adj none (some m) ∧ (T.1.comap some).Reachable m x := by
        intro u v p
        induction p with
        | nil => rintro rfl x h; cases h
        | @cons u w v h p ih =>
          rintro hv x rfl
          rcases w with _ | w
          · exact ⟨x, h.symm, .rfl⟩
          · obtain ⟨m, a, r⟩ := ih hv w rfl
            exact ⟨m, a, r.trans (Adj.reachable (G := T.1.comap some) h.symm)⟩
      obtain ⟨p⟩ := T.2.connected.preconnected (some x) none
      obtain ⟨m, hm, r⟩ := key _ _ p rfl x rfl
      refine ⟨m, ⟨hm, ConnectedComponent.sound r⟩, ?_⟩
      rintro y ⟨hy, k⟩
      -- two marked points in one component would lie on a cycle through `none`
      by_contra ne
      have b := isBridge_iff.mp (Graphs.Tree.bridges.mp T.2.isAcyclic hm)
      refine b (.trans (v := some y) (Adj.reachable ?_) ?_)
      · exact deleteEdges_adj.mpr ⟨hy, by simpa using ne⟩
      · exact ((ConnectedComponent.exact k).trans r.symm).map
          (⟨some, fun h => deleteEdges_adj.mpr ⟨h, by simp⟩⟩ :
            T.1.comap some →g T.1.deleteEdges {s(none, some m)})⟩

/-- The forests correspond to the trees with one more point. -/
lemma cone_bijective [Fintype V] :
    Function.Bijective fun F : Forest V => (⟨cone F.1.1 F.1.2, cone_tree F⟩ : Trees (Option V)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨remove, fun F => rfl, fun T => Subtype.ext ?_⟩
  ext x y
  rcases x with _ | x <;> rcases y with _ | y
  · exact iff_of_false id (T.1.loopless.irrefl _)
  · exact Iff.rfl
  · exact T.1.adj_comm _ _
  · exact Iff.rfl

/-- **x.comb.series.forests.solution.** `Forest (Fin n)` is the set of the graphs without cycles on
`n` points with one marked point in each component, and `parts` is the number of components.
(a) There are `(n-1 choose k-1) n ^ (n-k)` forests with exactly `k` trees. (b) There are
`(n+1) ^ (n-1)` forests, and one additional point, joined to all marked points, gives a bijection with
the trees on `n + 1` points. -/
theorem forests (n : ℕ) (hn : 1 ≤ n) :
    (∀ k, 1 ≤ k → k ≤ n →
      Nat.card {F : Forest (Fin n) // parts F = k} = (n - 1).choose (k - 1) * n ^ (n - k)) ∧
    Nat.card (Forest (Fin n)) = (n + 1) ^ (n - 1) ∧
    (∃ e : Forest (Fin n) ≃ {T : SimpleGraph (Option (Fin n)) // T.IsTree},
      ∀ F, (e F).1 = cone F.1.1 F.1.2) ∧
    Nat.card {T : SimpleGraph (Option (Fin n)) // T.IsTree} = (n + 1) ^ (n - 1) := by
  refine ⟨fun k => exactly, all n hn, ⟨Equiv.ofBijective _ cone_bijective, fun F => rfl⟩, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Graphs.Pitman.cayley (n := m) (by simp)

end

end Arche.Lessons.Next.N7Series.Forests
