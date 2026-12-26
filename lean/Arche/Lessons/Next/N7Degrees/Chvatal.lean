import Arche.Lessons.Graphs.Ore
import Arche.Lessons.Next.N7Degrees.Rounds
import Mathlib.Data.Fin.Tuple.Sort

/-! Chvátal's condition on the ordered degrees of a graph. -/
open SimpleGraph Finset
namespace Arche.Lessons.Next.N7Degrees.Chvatal
open Rounds (low high card_high pieces)

/-- `d 1 ≤ d 2 ≤ … ≤ d n` are the values of `f` in order, where `n` is the number of vertices: the
function `e` gives each vertex its place. -/
def Listed {V : Type*} [Fintype V] (f : V → ℕ) (d : ℕ → ℕ) : Prop :=
  MonotoneOn d (Set.Icc 1 (Fintype.card V)) ∧
    ∃ e : V → ℕ, Set.BijOn e Set.univ (Set.Icc 1 (Fintype.card V)) ∧ ∀ v, d (e v) = f v

section Lists
variable {V : Type*} [Fintype V] {f g : V → ℕ} {d d' : ℕ → ℕ}

/-- `d i ≤ k` says that at least `i` vertices have a value of at most `k`. -/
lemma Listed.le_iff (h : Listed f d) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ Fintype.card V) (k : ℕ) :
    d i ≤ k ↔ i ≤ #{v | f v ≤ k} := by
  obtain ⟨mono, e, bij, he⟩ := h
  constructor
  · intro hk
    have s : Set.SurjOn e ({v | f v ≤ k} : Finset V) (Icc 1 i : Finset ℕ) := by
      intro j hj
      rw [coe_Icc, Set.mem_Icc] at hj
      obtain ⟨v, -, rfl⟩ := bij.surjOn (show j ∈ Set.Icc 1 (Fintype.card V) from
        ⟨hj.1, hj.2.trans h2⟩)
      refine ⟨v, ?_, rfl⟩
      rw [coe_filter]
      exact ⟨mem_univ v, (he v) ▸ (mono ⟨hj.1, hj.2.trans h2⟩ ⟨h1, h2⟩ hj.2).trans hk⟩
    simpa using card_le_card_of_surjOn e s
  · intro hk
    by_contra lt
    have m : ∀ v ∈ ({v | f v ≤ k} : Finset V), e v ∈ Icc 1 (i - 1) := by
      intro v hv
      rw [mem_filter] at hv
      have r := bij.mapsTo (Set.mem_univ v)
      have : e v < i := by
        by_contra ge
        have := mono ⟨h1, h2⟩ r (not_lt.mp ge)
        rw [he] at this; omega
      exact mem_Icc.mpr ⟨r.1, by omega⟩
    have := card_le_card_of_injOn e m (bij.injOn.mono (Set.subset_univ _))
    rw [Nat.card_Icc] at this; omega

/-- The values can be put in order. -/
lemma exists_listed (f : V → ℕ) : ∃ d, Listed f d := by
  let E := Fintype.equivFin V
  let s := Tuple.sort (f ∘ E.symm)
  have mono : Monotone ((f ∘ E.symm) ∘ s) := Tuple.monotone_sort _
  refine ⟨fun j => if h : j - 1 < Fintype.card V then f (E.symm (s ⟨j - 1, h⟩)) else 0, ?_,
    fun v => (s.symm (E v)).1 + 1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    simp only [show a - 1 < Fintype.card V by omega, show b - 1 < Fintype.card V by omega,
      dite_true]
    exact mono (show (⟨a - 1, _⟩ : Fin _) ≤ ⟨b - 1, _⟩ from by simp only [Fin.mk_le_mk]; omega)
  · intro v _
    have := (s.symm (E v)).2
    exact ⟨Nat.le_add_left _ _, this⟩
  · intro v _ w _ h
    have h' : s.symm (E v) = s.symm (E w) := Fin.ext (by simpa using h)
    exact E.injective (s.symm.injective h')
  · intro j hj
    simp only [Set.mem_Icc] at hj
    refine ⟨E.symm (s ⟨j - 1, by omega⟩), Set.mem_univ _, ?_⟩
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]; omega
  · intro v
    simp

/-- Larger values make no number in the ordered list smaller. -/
lemma Listed.mono (h : Listed f d) (h' : Listed g d') (le : ∀ v, f v ≤ g v) {i : ℕ}
    (h1 : 1 ≤ i) (h2 : i ≤ Fintype.card V) : d i ≤ d' i := by
  rw [h.le_iff h1 h2]
  refine ((h'.le_iff h1 h2 _).mp le_rfl).trans (card_le_card fun v hv => ?_)
  rw [mem_filter] at hv ⊢
  exact ⟨hv.1, (le v).trans hv.2⟩

end Lists

/-- The condition of the theorem on a list with `n` numbers. -/
def Cond (n : ℕ) (d : ℕ → ℕ) : Prop := ∀ i, 1 ≤ i → 2 * i < n → i < d i ∨ n - i ≤ d (n - i)

section Theorem
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Step 1. A counterexample `H` in which every additional edge gives a cycle through all
vertices. -/
lemma largest (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (d : ℕ → ℕ)
    (hd : Listed (fun v => G.degree v) d) (c : Cond (Fintype.card V) d)
    (bad : ¬ G.IsHamiltonian) :
    ∃ (H : SimpleGraph V) (d' : ℕ → ℕ), Listed (fun v => H.degree v) d' ∧
      Cond (Fintype.card V) d' ∧ ¬ H.IsHamiltonian ∧ (∃ x y, x ≠ y ∧ ¬ H.Adj x y) ∧
      ∀ x y, x ≠ y → ¬ H.Adj x y → (H ⊔ edge x y).IsHamiltonian := by
  obtain ⟨H, ⟨le, no⟩, maxH⟩ := (Set.toFinite {H : SimpleGraph V | G ≤ H ∧ ¬ H.IsHamiltonian})
    |>.exists_maximal ⟨G, le_rfl, bad⟩
  obtain ⟨d', hd'⟩ := exists_listed fun v => H.degree v
  have grow {i} (h1 : 1 ≤ i) (h2 : i ≤ Fintype.card V) : d i ≤ d' i :=
    hd.mono hd' (fun v => degree_le_of_le le) h1 h2
  refine ⟨H, d', hd', fun i h1 h2 => ?_, no, ?_, fun x y ne na => ?_⟩
  · have g1 := grow h1 (by omega)
    have g2 := grow (i := Fintype.card V - i) (by omega) (by omega)
    exact (c i h1 h2).imp (fun h => by omega) fun h => by omega
  · by_contra! all
    have top : H = ⊤ := top_unique fun x y e => all x y e.ne
    exact no (top.symm ▸ isHamiltonian_top hn)
  · by_contra still
    exact (H.lt_sup_edge x y ne na).not_ge
      (maxH (y := H ⊔ edge x y) ⟨le.trans le_sup_left, still⟩ le_sup_left)

/-- The vertices different from `x` which are not neighbours of `x`. -/
lemma strangers (H : SimpleGraph V) (x : V) :
    #{z | z ≠ x ∧ ¬ H.Adj x z} = Fintype.card V - 1 - H.degree x := by
  have : ({z | z ≠ x ∧ ¬ H.Adj x z} : Finset V) = (univ.erase x) \ H.neighborFinset x := by
    ext z; simp
  rw [this, card_sdiff_of_subset, card_erase_of_mem (mem_univ x), card_univ,
    card_neighborFinset_eq_degree]
  intro z hz
  rw [mem_neighborFinset] at hz
  exact mem_erase.mpr ⟨hz.ne', mem_univ z⟩

lemma steps (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) (d : ℕ → ℕ)
    (hd : Listed (fun v => G.degree v) d) (c : Cond (Fintype.card V) d) :
    G.IsHamiltonian := by
  by_contra bad
  -- Step 1
  obtain ⟨H, d, hd, c, no, ⟨a, b, ab, nab⟩, add⟩ := largest G hn d hd c bad
  obtain ⟨x, y, ne, na, le, big⟩ : ∃ x y, x ≠ y ∧ ¬ H.Adj x y ∧ H.degree x ≤ H.degree y ∧
      ∀ u v, u ≠ v → ¬ H.Adj u v → H.degree u + H.degree v ≤ H.degree x + H.degree y := by
    obtain ⟨⟨x, y⟩, h1, h2⟩ := exists_max_image
      ({p | p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2} : Finset (V × V))
      (fun p => H.degree p.1 + H.degree p.2) ⟨(a, b), by simp [ab, nab]⟩
    simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
    rcases le_total (H.degree x) (H.degree y) with h | h
    · exact ⟨x, y, h1.1, h1.2, h, fun u v n m => h2 u v ⟨n, m⟩⟩
    · exact ⟨y, x, h1.1.symm, fun e => h1.2 e.symm, h, fun u v n m =>
        (h2 u v ⟨n, m⟩).trans (by omega)⟩
  -- Step 2
  have sum : H.degree x + H.degree y ≤ Fintype.card V - 1 := by
    by_contra gt
    obtain ⟨p, hp⟩ := Graphs.Ore.cut ne no (add x y ne na) hn
    exact no (Graphs.Ore.close p hp hn (by omega))
  set h := H.degree x with hh
  have half : 2 * h < Fintype.card V := by omega
  -- Step 3
  have pos : 1 ≤ h := by
    by_contra h0
    have x0 : H.degree x = 0 := by omega
    have d1 : d 1 ≤ 0 := (hd.le_iff le_rfl (by omega) 0).mpr
      (card_pos.mpr ⟨x, by simp [x0]⟩)
    have d2 : Fintype.card V - 1 ≤ d (Fintype.card V - 1) :=
      (c 1 le_rfl (by omega)).resolve_left (by omega)
    -- at most `n-2` vertices have a degree of at most `n-2`, so two are neighbours of all others;
    -- one of them is enough
    have few : ¬ Fintype.card V - 1 ≤ #{v | H.degree v ≤ Fintype.card V - 2} := fun hle => by
      have := (hd.le_iff (by omega) (by omega) _).mpr hle
      omega
    have split := card_filter_add_card_filter_not (s := (univ : Finset V))
      fun v => H.degree v ≤ Fintype.card V - 2
    rw [card_univ] at split
    obtain ⟨u, hu⟩ := card_pos.mp
      (show 0 < #{v | ¬ H.degree v ≤ Fintype.card V - 2} from
        lt_of_lt_of_le Nat.zero_lt_two (by omega))
    simp only [mem_filter, mem_univ, true_and] at hu
    have ux : u ≠ x := by rintro rfl; omega
    have adj : H.Adj u x := by
      by_contra nadj
      have := card_pos.mpr ⟨x, show x ∈ ({z | z ≠ u ∧ ¬ H.Adj u z} : Finset V) by
        simp [ux.symm, nadj]⟩
      rw [strangers] at this; omega
    have := (H.degree_pos_iff_exists_adj x).mpr ⟨u, adj.symm⟩
    omega
  -- Step 4
  have low : d h ≤ h := by
    rw [hd.le_iff pos (by omega)]
    refine le_trans ?_ (card_le_card (s := {z | z ≠ y ∧ ¬ H.Adj y z}) fun z hz => ?_)
    · rw [strangers]; omega
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      have := big z y hz.1 fun e => hz.2 e.symm
      omega
  -- Step 5
  have up : d (Fintype.card V - h) ≤ Fintype.card V - 1 - h := by
    rw [hd.le_iff (by omega) (by omega)]
    refine le_trans ?_ (card_le_card (s := insert x ({z | z ≠ x ∧ ¬ H.Adj x z} : Finset V)) fun z hz => ?_)
    · rw [card_insert_of_notMem (by simp), strangers]; omega
    · simp only [mem_insert, mem_filter, mem_univ, true_and] at hz ⊢
      rcases hz with rfl | hz
      · omega
      · have := big x z hz.1.symm hz.2
        omega
  rcases c h pos half with r | r <;> omega

end Theorem

/-- comb.degrees.chvatal.proof. -/
theorem chvatal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (d : ℕ → ℕ) (hd : Listed (fun v => G.degree v) d)
    (c : ∀ i, 1 ≤ i → 2 * i < Fintype.card V →
      d i > i ∨ d (Fintype.card V - i) ≥ Fintype.card V - i) :
    G.IsHamiltonian := by
  have := steps G hn d (by convert hd) c
  convert this

/-! ### The bound is sharp -/

/-- The graph on `B = {v < i}`, `C = {i ≤ v < n-i}` and `A = {n-i ≤ v}`: each vertex of `A` is
joined to all others, and any two vertices of `C` are joined. -/
def hub (n i : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ (n - i ≤ a.1 ∨ n - i ≤ b.1 ∨ i ≤ a.1 ∧ i ≤ b.1)
  symm := ⟨fun a b h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (n i : ℕ) : DecidableRel (hub n i).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (n - i ≤ a.1 ∨ n - i ≤ b.1 ∨ i ≤ a.1 ∧ i ≤ b.1)))

/-- The ordered degrees: `i` times `i`, then `n-2i` times `n-i-1`, then `i` times `n-1`. -/
def hubList (n i j : ℕ) : ℕ := if j ≤ i then i else if j ≤ n - i then n - i - 1 else n - 1

lemma hub_degree (n i : ℕ) (hi : 2 * i < n) (a : Fin n) :
    (hub n i).degree a = hubList n i (a.1 + 1) := by
  have mem (b) : b ∈ (hub n i).neighborFinset a ↔
      a ≠ b ∧ (n - i ≤ a.1 ∨ n - i ≤ b.1 ∨ i ≤ a.1 ∧ i ≤ b.1) := by
    rw [mem_neighborFinset]; rfl
  have ha := a.2
  rw [← card_neighborFinset_eq_degree, hubList]
  split_ifs with h1 h2
  · have : (hub n i).neighborFinset a = high n (n - i) := by
      ext b; rw [mem, Fin.ne_iff_vne]; simp [high]; omega
    rw [this, card_high]; omega
  · have : (hub n i).neighborFinset a = (high n i).erase a := by
      ext b; rw [mem, mem_erase, Fin.ne_iff_vne, Fin.ne_iff_vne]; simp [high]; omega
    rw [this, card_erase_of_mem (by simp [high]; omega), card_high]
  · have : (hub n i).neighborFinset a = univ.erase a := by
      ext b; rw [mem, mem_erase, Fin.ne_iff_vne, Fin.ne_iff_vne]; simp; omega
    rw [this, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]

/-- If the vertices of `Fin n` stand in the order of their degrees, the list is found by reading
them off. -/
lemma listed_fin {n : ℕ} {f : Fin n → ℕ} {d : ℕ → ℕ} (m : MonotoneOn d (Set.Icc 1 n))
    (h : ∀ a : Fin n, d (a.1 + 1) = f a) : Listed f d := by
  rw [Listed, Fintype.card_fin]
  refine ⟨m, fun a => a.1 + 1, ⟨fun a _ => ⟨Nat.le_add_left _ _, a.2⟩, fun a _ b _ e => Fin.ext (by
    simpa using e), fun j hj => ⟨⟨j - 1, ?_⟩, Set.mem_univ _, ?_⟩⟩, h⟩
  · have := hj.1; have := hj.2; omega
  · have := hj.1; simp only; omega

/-- comb.degrees.chvatal-sharp.proof. The graph is `hub n i`, and its ordered degrees are given. -/
theorem sharp (n : ℕ) (hn : 3 ≤ n) (d : ℕ → ℤ) (mono : MonotoneOn d (Set.Icc 1 n))
    (top : d n ≤ n - 1) (i : ℕ) (h1 : 1 ≤ i) (h2 : 2 * i < n) (hi : d i ≤ i)
    (hni : d (n - i) ≤ (n : ℤ) - i - 1) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (d' : ℕ → ℕ),
      Listed (fun v => G.degree v) d' ∧
      (∀ j, 1 ≤ j → j ≤ n → d' j = if j ≤ i then i else if j ≤ n - i then n - i - 1 else n - 1) ∧
      (∀ j, 1 ≤ j → j ≤ n → d j ≤ (d' j : ℤ)) ∧ ¬ G.IsHamiltonian := by
  refine ⟨hub n i, inferInstance, hubList n i, ?_, fun j _ _ => rfl, fun j j1 j2 => ?_, ?_⟩
  · -- Step 1, the ordered degrees
    refine listed_fin (fun a ha b hb hab => ?_) fun a => (hub_degree n i h2 a).symm
    unfold hubList; split_ifs <;> omega
  · -- Step 1, the comparison
    unfold hubList
    split_ifs with c1 c2
    · exact (mono ⟨j1, j2⟩ ⟨h1, by omega⟩ c1).trans hi
    · exact (mono ⟨j1, j2⟩ ⟨by omega, by omega⟩ c2).trans (by omega)
    · exact (mono ⟨j1, j2⟩ ⟨by omega, le_rfl⟩ j2).trans (by omega)
  · -- Step 2: without `A` there are the pieces `{0}, …, {i-1}` and `C`, which gets the number `i`
    intro ham
    have cA : #(high n (n - i)) = i := by rw [card_high]; omega
    have p := pieces ham (by simp; omega) (high n (n - i)) (card_pos.mp (by omega))
      (fun v => min v.1 i) (by
        rintro u v hu hv ⟨ne, e⟩
        simp only [high, mem_filter, mem_univ, true_and] at hu hv
        omega)
    have q : range (i + 1) ⊆ (univ \ high n (n - i)).image fun v => min v.1 i := by
      intro j hj
      rw [mem_range] at hj
      refine mem_image.mpr ⟨⟨j, by omega⟩, ?_, by simp only; omega⟩
      simp [high]; omega
    have := card_le_card q
    rw [card_range] at this; omega

/-! ### The list 2, 2, 2, 2, 2 -/

section Five
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Who comes along one edge can go on along exactly one other. -/
lemma go_on (deg : ∀ v, G.degree v = 2) {u v : V} (h : G.Adj u v) :
    ∃ w, w ≠ u ∧ G.Adj v w ∧ ∀ t, G.Adj v t → t = u ∨ t = w := by
  classical
  obtain ⟨a, b, ne, e⟩ := card_eq_two.mp ((card_neighborFinset_eq_degree G v).trans (deg v))
  have mem (t) : G.Adj v t ↔ t = a ∨ t = b := by rw [← mem_neighborFinset, e]; simp
  rcases (mem u).mp h.symm with rfl | rfl
  · exact ⟨b, ne.symm, (mem b).mpr (.inr rfl), fun t => (mem t).mp⟩
  · exact ⟨a, ne, (mem a).mpr (.inl rfl), fun t ht => ((mem t).mp ht).symm⟩

/-- If the vertices of a cycle have no other neighbours and there are at least three of them, no
vertex is left: one or two others would have degrees of at most `1`. -/
lemma none_left (hV : Fintype.card V = 5) (deg : ∀ v, G.degree v = 2) (C : Finset V)
    (h3 : 3 ≤ #C) (closed : ∀ c ∈ C, ∀ t, G.Adj c t → t ∈ C) : #C = 5 := by
  by_contra ne
  have : C ≠ univ := by rintro rfl; exact ne (by rw [card_univ, hV])
  obtain ⟨w, hw⟩ : ∃ w, w ∉ C := by
    by_contra! all; exact this (eq_univ_iff_forall.mpr all)
  have sub : G.neighborFinset w ⊆ Cᶜ.erase w := by
    intro t ht
    rw [mem_neighborFinset] at ht
    exact mem_erase.mpr ⟨ht.ne', mem_compl.mpr fun h => hw (closed t h w ht.symm)⟩
  have := card_le_card sub
  rw [card_neighborFinset_eq_degree, deg, card_erase_of_mem (mem_compl.mpr hw), card_compl,
    hV] at this
  omega

/-- Every graph with five vertices in which every degree is `2` has a cycle through all
vertices. -/
lemma five (hV : Fintype.card V = 5) (deg : ∀ v, G.degree v = 2) : G.IsHamiltonian := by
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨z, a0⟩ := (G.degree_pos_iff_exists_adj v0).mp (by rw [deg]; omega)
  -- begin at `v0`, coming from its neighbour `z`
  obtain ⟨v1, n1, e1, o0⟩ := go_on deg a0.symm
  obtain ⟨v2, n2, e2, o1⟩ := go_on deg e1
  obtain ⟨v3, n3, e3, o2⟩ := go_on deg e2
  have d01 := e1.ne
  have d12 := e2.ne
  have d23 := e3.ne
  -- the first vertex that comes a second time is `v0`
  by_cases c3 : v3 = v0
  · subst c3
    have z2 : z = v2 := ((o0 v2 e3.symm).resolve_right d12.symm).symm
    subst z2
    have card : #{v3, v1, z} = 3 := by
      rw [card_eq_three]; exact ⟨_, _, _, d01, n2.symm, d12, rfl⟩
    have := none_left hV deg {v3, v1, z} card.ge (by
      simp only [mem_insert, mem_singleton]; rintro c (rfl | rfl | rfl) t ht
      · have := o0 t ht; tauto
      · have := o1 t ht; tauto
      · have := o2 t ht; tauto)
    omega
  obtain ⟨v4, n4, e4, o3⟩ := go_on deg e3
  have d34 := e4.ne
  have d41 : v4 ≠ v1 := by
    rintro rfl; rcases o1 v3 e4.symm with h | h
    · exact c3 h
    · exact d23 h.symm
  by_cases c4 : v4 = v0
  · subst c4
    have z3 : z = v3 := ((o0 v3 e4.symm).resolve_right n3).symm
    subst z3
    have card : #{v4, v1, v2, z} = 4 := by
      rw [card_insert_of_notMem (by simp [d01, n2.symm, Ne.symm c3]),
        card_insert_of_notMem (by simp [d12, n3.symm]), card_pair d23]
    have := none_left hV deg {v4, v1, v2, z} (by omega) (by
      simp only [mem_insert, mem_singleton]; rintro c (rfl | rfl | rfl | rfl) t ht
      · have := o0 t ht; tauto
      · have := o1 t ht; tauto
      · have := o2 t ht; tauto
      · have := o3 t ht; tauto)
    omega
  -- five different vertices, so the next one has come before
  have nd : [v0, v1, v2, v3, v4].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
      List.nodup_nil, and_true]
    exact ⟨⟨d01, n2.symm, Ne.symm c3, Ne.symm c4⟩, ⟨d12, n3.symm, d41.symm⟩, ⟨d23, n4.symm⟩, d34⟩
  have all (v) : v ∈ [v0, v1, v2, v3, v4] := by
    have : [v0, v1, v2, v3, v4].toFinset = univ := by
      apply eq_univ_of_card; rw [List.toFinset_card_of_nodup nd, hV]; rfl
    rw [← List.mem_toFinset, this]; exact mem_univ v
  obtain ⟨v5, n5, e5, -⟩ := go_on deg e4
  have back : v5 = v0 := by
    have := all v5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | rfl | rfl | h | h
    · exact h
    · rcases o1 v4 e5.symm with h | h
      · exact (c4 h).elim
      · exact (n4 h).elim
    · rcases o2 v4 e5.symm with h | h
      · exact (d41 h).elim
      · exact (d34 h.symm).elim
    · exact (n5 h).elim
    · exact (e5.ne h.symm).elim
  let p : G.Walk v0 v4 := .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))
  have hp : p.IsHamiltonian := fun v => List.count_eq_one_of_mem nd (all v)
  exact hp.isHamiltonian_of_adj (back ▸ e5.symm) (by simp [p])

end Five

/-- The refuted claim. -/
def Claim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ → ℕ),
    3 ≤ Fintype.card V → Listed (fun v => G.degree v) d →
    (∃ i, 1 ≤ i ∧ 2 * i < Fintype.card V ∧ d i ≤ i ∧ d (Fintype.card V - i) < Fintype.card V - i) →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Fintype.card W = Fintype.card V ∧ Listed (fun v => H.degree v) d ∧ ¬ H.IsHamiltonian

/-- Two vertices, `3` and `4`, are joined to each of the three others. -/
def twoThree : SimpleGraph (Fin 5) where
  Adj a b := decide (a.1 < 3) ≠ decide (b.1 < 3)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel twoThree.Adj := fun a b =>
  inferInstanceAs (Decidable (decide (a.1 < 3) ≠ decide (b.1 < 3)))

/-- A cycle would go to and fro between the two sides, so its length `5` would be even. -/
lemma twoThree_not : ¬ twoThree.IsHamiltonian := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle 0
  let c : twoThree.Coloring Bool := Coloring.mk (fun a => decide (a.1 < 3)) fun h => h
  have := (c.even_length_iff_congr p).mpr Iff.rfl
  rw [hp.length_eq, Fintype.card_fin] at this
  exact absurd this (by decide)

/-- comb.degrees.false-chvatal-converse.witness. The claim fails for `2,2,2,2,2`; and what is
true: a list that is at least as large at every place belongs to a graph without such a cycle, by
the theorem above, and `2,2,2,3,3` is one. -/
theorem converse :
    ¬ Claim ∧
    Listed (fun v => (cycleGraph 5).degree v) (fun _ => 2) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = 5 → Listed (fun v => H.degree v) (fun _ => 2) → H.IsHamiltonian) ∧
    (∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (d' : ℕ → ℕ),
      Listed (fun v => G.degree v) d' ∧ (∀ j, 1 ≤ j → j ≤ 5 → 2 ≤ d' j) ∧ ¬ G.IsHamiltonian) ∧
    Listed (fun v => twoThree.degree v) (fun j => if j ≤ 3 then 2 else 3) ∧
    ¬ twoThree.IsHamiltonian := by
  have cyc : Listed (fun v => (cycleGraph 5).degree v) (fun _ => 2) :=
    listed_fin (fun _ _ _ _ _ => le_rfl) (by decide)
  have all (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (h5 : Fintype.card W = 5) (h : Listed (fun v => H.degree v) fun _ => 2) :
      H.IsHamiltonian := by
    obtain ⟨-, e, -, he⟩ := h
    exact five h5 fun v => (he v).symm
  refine ⟨fun claim => ?_, cyc, all, ?_, ?_, twoThree_not⟩
  · obtain ⟨W, _, _, H, _, h5, h, no⟩ := claim (Fin 5) (cycleGraph 5) (fun _ => 2) (by simp) cyc
      ⟨2, by omega, by simp, le_rfl, by simp⟩
    exact no (all W H (by simpa using h5) h)
  · obtain ⟨G, i, d', h1, -, h2, h3⟩ := sharp 5 (by omega) (fun _ => 2)
      (fun _ _ _ _ _ => le_rfl) (by omega) 2 (by omega) (by omega) le_rfl (by omega)
    exact ⟨G, i, d', h1, fun j j1 j2 => by exact_mod_cast h2 j j1 j2, h3⟩
  · refine listed_fin (fun a _ b _ h => ?_) (by decide)
    split_ifs <;> omega

end Arche.Lessons.Next.N7Degrees.Chvatal
