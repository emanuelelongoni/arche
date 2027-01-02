import Arche.Lessons.Graphs.Tree
import Arche.Lessons.Next.N7Series.Shapes

/-!
The smallest trees without a symmetry (`x.comb.series.no-symmetry.solution`): a longest path in such
a tree has at least five edges, and a further vertex hangs at an inner vertex of it.
-/

namespace Arche.Lessons.Next.N7Series.Rigid
open SimpleGraph Species.Shared Species.ParentMaps Shapes

variable {V : Type} {T : SimpleGraph V} {a b : V}

/-- The only permutation of the vertices that carries edges to edges is the identity. -/
def Bare (T : SimpleGraph V) : Prop :=
  ∀ σ : Equiv.Perm V, (∀ x y, T.Adj x y → T.Adj (σ x) (σ y)) → σ = 1

/-! ### Paths in a tree -/

/-- The piece of a path between two of its vertices. -/
lemma piece {p : T.Walk a b} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ q : T.Walk (p.getVert i) (p.getVert j), q.IsPath ∧ q.length = j - i ∧
      ∀ x ∈ q.support, x ∈ p.support := by
  have e : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert]; congr 1; omega
  refine ⟨((p.drop i).take (j - i)).copy rfl e, ?_, ?_, fun x hx => ?_⟩
  · simpa using (hp.drop i).take (j - i)
  · simp; omega
  · rw [Walk.support_copy] at hx
    obtain ⟨m, rfl, -⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [Walk.take_getVert, Walk.drop_getVert]
    exact Walk.getVert_mem_support _ _

/-- In a tree two vertices of a path are neighbours only if they follow each other. -/
lemma next (hT : T.IsTree) {p : T.Walk a b} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length)
    (hj : j ≤ p.length) : T.Adj (p.getVert i) (p.getVert j) ↔ j = i + 1 ∨ i = j + 1 := by
  have key {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) (h : T.Adj (p.getVert i) (p.getVert j)) :
      j = i + 1 := by
    obtain ⟨q, hq, l, -⟩ := piece hp hij hj
    have := Graphs.Tree.unique hT.isAcyclic q h.toWalk hq (Walk.IsPath.of_adj h)
    rw [this] at l
    simp at l
    omega
  constructor
  · intro h
    rcases le_total i j with hij | hij
    · exact .inl (key hij hj h)
    · exact .inr (key hij hi h.symm)
  · rintro (rfl | rfl)
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

/-- A vertex outside a path has at most one neighbour on it. -/
lemma one (hT : T.IsTree) {p : T.Walk a b} (hp : p.IsPath) {w : V} (hw : w ∉ p.support)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (h : T.Adj w (p.getVert i))
    (k : T.Adj w (p.getVert j)) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi k h (by omega)).symm
  by_contra ne
  obtain ⟨q, hq, -, s⟩ := piece hp hij hj
  have d : p.getVert i ≠ p.getVert j := fun e => ne (hp.getVert_injOn hi hj e)
  have := Graphs.Tree.unique hT.isAcyclic q (.cons h.symm (.cons k .nil)) hq (by
    simp [Walk.cons_isPath_iff, h.ne', k.ne, d])
  exact hw (s w (by simp [this]))

/-- `p` is a longest path. -/
def Longest (p : T.Walk a b) : Prop :=
  p.IsPath ∧ ∀ (c d : V) (q : T.Walk c d), q.IsPath → q.length ≤ p.length

lemma Longest.reverse {p : T.Walk a b} (hp : Longest p) : Longest p.reverse :=
  ⟨hp.1.reverse, fun c d q hq => by rw [Walk.length_reverse]; exact hp.2 c d q hq⟩

/-- The first vertex of a longest path has no neighbour outside the path. -/
lemma first {p : T.Walk a b} (hp : Longest p) {w : V} (hw : w ∉ p.support) :
    ¬ T.Adj w (p.getVert 0) := fun h => by
  rw [Walk.getVert_zero] at h
  have := hp.2 _ _ (.cons h p) ((Walk.cons_isPath_iff ..).mpr ⟨hp.1, hw⟩)
  simp at this

/-- Every neighbour of `v₁` outside a longest path is a leaf. -/
lemma second (hT : T.IsTree) {p : T.Walk a b} (hp : Longest p) (l : 1 ≤ p.length) {w y : V}
    (hw : w ∉ p.support) (h : T.Adj w (p.getVert 1)) (hy : T.Adj w y) : y = p.getVert 1 := by
  by_cases m : y ∈ p.support
  · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp m
    rw [one hT hp.1 hw l hj h hy]
  · have s : ∀ x ∈ (p.drop 1).support, x ∈ p.support := fun x hx => by
      obtain ⟨m, rfl, -⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      rw [Walk.drop_getVert]
      exact Walk.getVert_mem_support _ _
    have := hp.2 _ _ (.cons hy.symm (.cons h (p.drop 1))) (by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨hp.1.drop 1, fun k => hw (s _ k)⟩, ?_⟩
      rw [Walk.support_cons, List.mem_cons]
      rintro (e | e)
      · exact hy.ne e.symm
      · exact m (s _ e))
    simp at this
    omega

/-! ### Step 1 -/

/-- Two leaves with the same neighbour can be exchanged. -/
lemma leaves (hr : Bare T) {x y c : V} (hxy : x ≠ y) (hx : ∀ z, T.Adj x z ↔ z = c)
    (hy : ∀ z, T.Adj y z ↔ z = c) : False := by
  classical
  have xc := ((hx c).mpr rfl).ne
  have yc := ((hy c).mpr rfl).ne
  have key : ∀ u v, T.Adj u v → T.Adj (Equiv.swap x y u) (Equiv.swap x y v) := by
    intro u v h
    by_cases ux : u = x
    · subst ux
      obtain rfl := (hx v).mp h
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne xc.symm yc.symm]
      exact (hy v).mpr rfl
    by_cases uy : u = y
    · subst uy
      obtain rfl := (hy v).mp h
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne xc.symm yc.symm]
      exact (hx v).mpr rfl
    rw [Equiv.swap_apply_of_ne_of_ne ux uy]
    by_cases vx : v = x
    · subst vx
      obtain rfl := (hx u).mp h.symm
      rw [Equiv.swap_apply_left]
      exact ((hy u).mpr rfl).symm
    by_cases vy : v = y
    · subst vy
      obtain rfl := (hy u).mp h.symm
      rw [Equiv.swap_apply_right]
      exact ((hx u).mpr rfl).symm
    rwa [Equiv.swap_apply_of_ne_of_ne vx vy]
  have := congrArg (· x) (hr _ key)
  simp at this
  exact hxy this.symm

/-- A path with at least two vertices can be turned round. -/
lemma not_path (hT : T.IsTree) (hr : Bare T) {p : T.Walk a b} (hp : p.IsPath)
    (l : 1 ≤ p.length) : ∃ w, w ∉ p.support := by
  by_contra! all
  choose f hf hl using fun x => Walk.mem_support_iff_exists_getVert.mp (all x)
  have fv {i : ℕ} (hi : i ≤ p.length) : f (p.getVert i) = i :=
    hp.getVert_injOn (hl _) hi (hf _)
  have inv : Function.Involutive fun x => p.getVert (p.length - f x) := fun x => by
    change p.getVert (p.length - f (p.getVert (p.length - f x))) = x
    rw [fv (by omega), Nat.sub_sub_self (hl x), hf]
  have := congrArg (· (p.getVert 0)) (hr inv.toPerm fun x y h => by
    change T.Adj (p.getVert _) (p.getVert _)
    rw [← hf x, ← hf y, next hT hp (hl x) (hl y)] at h
    rw [next hT hp (by omega) (by omega)]
    have := hl x
    have := hl y
    omega)
  change p.getVert (p.length - f (p.getVert 0)) = p.getVert 0 at this
  rw [fv (Nat.zero_le _)] at this
  have := hp.getVert_injOn (by simp) (by simp) this
  omega

/-! ### Step 2 -/

/-- `v₁` has only the neighbours `v₀` and `v₂`. So a further vertex hangs at `v₂` or later. -/
lemma two_le (hT : T.IsTree) (hr : Bare T) {p : T.Walk a b} (hp : Longest p)
    (l : 1 ≤ p.length) {w : V} (hw : w ∉ p.support) {i : ℕ} (h : T.Adj w (p.getVert i)) :
    2 ≤ i := by
  by_contra! lt
  interval_cases i
  · exact first hp hw h
  · refine leaves hr (x := w) (y := p.getVert 0) (c := p.getVert 1)
      (fun e => hw (e ▸ Walk.getVert_mem_support _ _))
      (fun z => ⟨second hT hp l hw h, fun e => e ▸ h⟩) fun z => ⟨fun k => ?_, fun e => ?_⟩
    · by_cases m : z ∈ p.support
      · obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp m
        have := (next hT hp.1 (Nat.zero_le _) hj).mp k
        congr 1; omega
      · exact (first hp m k.symm).elim
    · exact e ▸ (next hT hp.1 (Nat.zero_le _) l).mpr (.inl rfl)

/-- The case of five vertices: `v₀` and `v₄`, `v₁` and `v₃` can be exchanged. -/
lemma not_four (hr : Bare T) {v₀ v₁ v₂ v₃ v₄ : V} (d : [v₀, v₁, v₂, v₃, v₄].Nodup)
    (h₀ : ∀ z, T.Adj v₀ z ↔ z = v₁) (h₁ : ∀ z, T.Adj v₁ z ↔ z = v₀ ∨ z = v₂)
    (h₃ : ∀ z, T.Adj v₃ z ↔ z = v₂ ∨ z = v₄) (h₄ : ∀ z, T.Adj v₄ z ↔ z = v₃) : False := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at d
  obtain ⟨⟨d01, d02, d03, d04⟩, ⟨d12, d13, d14⟩, ⟨d23, d24⟩, d34⟩ := d
  let s : V → V := fun x =>
    if x = v₀ then v₄ else if x = v₄ then v₀ else if x = v₁ then v₃ else if x = v₃ then v₁ else x
  have s0 : s v₀ = v₄ := by grind
  have s1 : s v₁ = v₃ := by grind
  have s2 : s v₂ = v₂ := by grind
  have s3 : s v₃ = v₁ := by grind
  have s4 : s v₄ = v₀ := by grind
  have sx (x) (a : x ≠ v₀) (b : x ≠ v₁) (c : x ≠ v₃) (e : x ≠ v₄) : s x = x := by grind
  have inv : Function.Involutive s := fun x => by grind
  have out (x y) (hx : x = v₀ ∨ x = v₁ ∨ x = v₃ ∨ x = v₄) (h : T.Adj x y) :
      T.Adj (s x) (s y) := by
    rcases hx with rfl | rfl | rfl | rfl
    · rw [(h₀ y).mp h, s0, s1]; exact (h₄ _).mpr rfl
    · rcases (h₁ y).mp h with rfl | rfl
      · rw [s0, s1]; exact (h₃ _).mpr (.inr rfl)
      · rw [s2, s1]; exact (h₃ _).mpr (.inl rfl)
    · rcases (h₃ y).mp h with rfl | rfl
      · rw [s2, s3]; exact (h₁ _).mpr (.inr rfl)
      · rw [s4, s3]; exact (h₁ _).mpr (.inl rfl)
    · rw [(h₄ y).mp h, s4, s3]; exact (h₀ _).mpr rfl
  have := congrArg (· v₀) (hr inv.toPerm fun x y h => by
    change T.Adj (s x) (s y)
    by_cases hx : x = v₀ ∨ x = v₁ ∨ x = v₃ ∨ x = v₄
    · exact out x y hx h
    by_cases hy : y = v₀ ∨ y = v₁ ∨ y = v₃ ∨ y = v₄
    · exact (out y x hy h.symm).symm
    push Not at hx hy
    rwa [sx x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2, sx y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2])
  change s v₀ = v₀ at this
  exact d04 (this.symm.trans s0)

/-- Step 2. A longest path has at least five edges, and a further vertex hangs at one of its
vertices `vᵢ` with `2 ≤ i ≤ k - 2`. -/
lemma longest [Fintype V] [Nontrivial V] (hT : T.IsTree) (hr : Bare T) :
    ∃ (a b : V) (p : T.Walk a b) (w : V) (i : ℕ), Longest p ∧ 5 ≤ p.length ∧ w ∉ p.support ∧
      2 ≤ i ∧ i + 2 ≤ p.length ∧ T.Adj w (p.getVert i) := by
  classical
  obtain ⟨a, b, p, hp, hm⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
  have L : Longest p := ⟨hp, hm⟩
  have l : 1 ≤ p.length := by
    obtain ⟨x, y, xy⟩ := exists_pair_ne V
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath x y
    refine le_trans (Nat.one_le_iff_ne_zero.mpr fun z => xy (Walk.eq_of_length_eq_zero z)) (hm _ _ q hq)
  obtain ⟨x, hx⟩ := not_path hT hr hp l
  obtain ⟨q⟩ := hT.connected.preconnected a x
  obtain ⟨d, -, h₁, h₂⟩ := q.exists_boundary_dart {z | z ∈ p.support} p.start_mem_support hx
  obtain ⟨i, hi, il⟩ := Walk.mem_support_iff_exists_getVert.mp h₁
  have h : T.Adj d.snd (p.getVert i) := hi ▸ d.adj.symm
  have i2 := two_le hT hr L l h₂ h
  have i3 := two_le hT hr L.reverse (by simpa) (w := d.snd) (i := p.length - i) (by simpa using h₂)
    (by rwa [Walk.getVert_reverse, Nat.sub_sub_self il])
  refine ⟨a, b, p, d.snd, i, L, ?_, h₂, i2, by omega, h⟩
  by_contra! lt
  have l4 : p.length = 4 := by omega
  -- the neighbours of a vertex of the path other than `v₂` lie on the path
  have on {j : ℕ} (hj : j ≤ 4) (j2 : j ≠ 2) (z : V) :
      T.Adj (p.getVert j) z ↔ ∃ m ≤ 4, z = p.getVert m ∧ (m = j + 1 ∨ j = m + 1) := by
    constructor
    · intro k
      by_cases hz : z ∈ p.support
      · obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        exact ⟨m, by omega, rfl, (next hT hp (by omega) hm).mp k⟩
      · have := two_le hT hr L l hz k.symm
        have := two_le hT hr L.reverse (by simpa) (w := z) (i := p.length - j) (by simpa using hz)
          (by rw [Walk.getVert_reverse, Nat.sub_sub_self (by omega)]; exact k.symm)
        omega
    · rintro ⟨m, hm, rfl, k⟩
      exact (next hT hp (by omega) (by omega)).mpr k
  have ne {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) (h : i ≠ j) : p.getVert i ≠ p.getVert j :=
    fun e => h (hp.getVert_injOn (by simp; omega) (by simp; omega) e)
  refine not_four hr (v₀ := p.getVert 0) (v₁ := p.getVert 1) (v₂ := p.getVert 2)
    (v₃ := p.getVert 3) (v₄ := p.getVert 4) ?_ (fun z => ?_) (fun z => ?_) (fun z => ?_) fun z => ?_
  · simp [ne, -Walk.getVert_zero]
  all_goals
    rw [on (by omega) (by omega)]
    constructor
    · rintro ⟨m, hm, rfl, k⟩
      interval_cases m <;> simp at k ⊢
  · rintro rfl; exact ⟨1, by omega, rfl, by omega⟩
  · rintro (rfl | rfl)
    exacts [⟨0, by omega, rfl, by omega⟩, ⟨2, by omega, rfl, by omega⟩]
  · rintro (rfl | rfl)
    exacts [⟨2, by omega, rfl, by omega⟩, ⟨4, by omega, rfl, by omega⟩]
  · rintro rfl; exact ⟨3, by omega, rfl, by omega⟩

/-! ### Step 3 -/

/-- The tree with the edges `01, 12, 23, 34, 45, 26`: at `2` begin three arms with one, two and
three further vertices. -/
def arms : SimpleGraph (Fin 7) := tree ![0, 0, 1, 2, 3, 4, 2]

lemma arms_adj (x y : Fin 7) : arms.Adj x y ↔
    x ≠ y ∧ ((![0, 0, 1, 2, 3, 4, 2] : Fin 7 → Fin 7) x = y ∨
      (![0, 0, 1, 2, 3, 4, 2] : Fin 7 → Fin 7) y = x) := Iff.rfl

instance : DecidableRel arms.Adj := fun x y => decidable_of_iff _ (arms_adj x y).symm

lemma arms_tree : arms.IsTree := isTree (o := 0) ⟨by
  intro P base step v
  have h₀ : P 0 := base 0 rfl
  have h₁ : P 1 := step 1 (by decide) h₀
  have h₂ : P 2 := step 2 (by decide) h₁
  have h₃ : P 3 := step 3 (by decide) h₂
  have h₄ : P 4 := step 4 (by decide) h₃
  have h₅ : P 5 := step 5 (by decide) h₄
  have h₆ : P 6 := step 6 (by decide) h₂
  fin_cases v <;> assumption, by decide⟩

/-- `2` is fixed, as the only vertex with three neighbours, and each arm goes to an arm of the same
length. -/
lemma arms_rigid : Bare arms := by
  intro σ h
  have ne {x y : Fin 7} (d : x ≠ y) : σ x ≠ σ y := σ.injective.ne d
  have centre : ∀ c x y z : Fin 7, arms.Adj c x → arms.Adj c y → arms.Adj c z →
      x ≠ y → x ≠ z → y ≠ z → c = 2 := by decide +kernel
  have h2 : σ 2 = 2 := centre _ _ _ _ (h 2 1 (by decide)) (h 2 3 (by decide)) (h 2 6 (by decide))
    (ne (by decide)) (ne (by decide)) (ne (by decide))
  have long : ∀ x y z : Fin 7, arms.Adj 2 x → arms.Adj x y → arms.Adj y z → y ≠ 2 → z ≠ x →
      x = 3 ∧ y = 4 ∧ z = 5 := by decide +kernel
  obtain ⟨h3, h4, h5⟩ := long (σ 3) (σ 4) (σ 5) (by simpa [h2] using h 2 3 (by decide))
    (h 3 4 (by decide)) (h 4 5 (by decide)) (by simpa [h2] using ne (x := 4) (y := 2) (by decide))
    (ne (by decide))
  have middle : ∀ x y : Fin 7, arms.Adj 2 x → arms.Adj x y → x ≠ 3 → y ≠ 2 → x = 1 ∧ y = 0 := by
    decide +kernel
  obtain ⟨h1, h0⟩ := middle (σ 1) (σ 0) (by simpa [h2] using h 2 1 (by decide))
    (h 1 0 (by decide)) (by simpa [h3] using ne (x := 1) (y := 3) (by decide))
    (by simpa [h2] using ne (x := 0) (y := 2) (by decide))
  have short : ∀ x : Fin 7, arms.Adj 2 x → x ≠ 1 → x ≠ 3 → x = 6 := by decide +kernel
  have h6 := short (σ 6) (by simpa [h2] using h 2 6 (by decide))
    (by simpa [h1] using ne (x := 6) (y := 1) (by decide))
    (by simpa [h3] using ne (x := 6) (y := 3) (by decide))
  ext x
  fin_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6]

/-- The vertices of a path and one more vertex. -/
def list (p : T.Walk a b) (w : V) (i : Fin (p.length + 2)) : V :=
  if i.1 ≤ p.length then p.getVert i else w

lemma list_inj {p : T.Walk a b} (hp : p.IsPath) {w : V} (hw : w ∉ p.support) :
    Function.Injective (list p w) := by
  intro i j e
  have n (m : ℕ) : p.getVert m ≠ w := fun e => hw (e ▸ Walk.getVert_mem_support _ _)
  unfold list at e
  split_ifs at e with hi hj hj
  · exact Fin.ext (hp.getVert_injOn hi hj e)
  · exact (n _ e).elim
  · exact (n _ e.symm).elim
  · exact Fin.ext (by omega)

/-- There are at least seven vertices. -/
lemma seven_le [Fintype V] [Nontrivial V] (hT : T.IsTree) (hr : Bare T) : 7 ≤ Fintype.card V := by
  obtain ⟨a, b, p, w, i, L, l, hw, -⟩ := longest hT hr
  have := Fintype.card_le_of_injective _ (list_inj L.1 hw)
  rw [Fintype.card_fin] at this
  omega

/-- A path with five edges and one more vertex at `v₂` form the tree `arms`. -/
lemma iso_of_two [Fintype V] (hc : Fintype.card V = 7) (hT : T.IsTree) {p : T.Walk a b}
    (hp : p.IsPath) (l : p.length = 5) {w : V} (hw : w ∉ p.support) (h : T.Adj w (p.getVert 2)) :
    Nonempty (arms ≃g T) := by
  let f : Fin 7 → V := fun i => list p w (i.cast (by omega))
  have fi : Function.Injective f := (list_inj hp hw).comp (Fin.cast_injective _)
  have fb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi, by simp [hc]⟩
  have f6 : f 6 = w := by simp [f, list, l]
  have fv (i : Fin 7) (hi : i ≠ 6) : f i = p.getVert i := by
    have : i.1 ≤ 5 := by omega
    simp [f, list, l, this]
  have w2 (j : Fin 7) (hj : j ≠ 6) : T.Adj w (f j) ↔ j = 2 := by
    rw [fv j hj]
    constructor
    · intro k
      exact Fin.ext (one hT hp hw (by omega) (by omega) k h)
    · rintro rfl; exact h
  have t1 : ∀ i j : Fin 7, i ≠ 6 → j ≠ 6 → (arms.Adj i j ↔ j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) := by
    decide +kernel
  have t2 : ∀ j : Fin 7, j ≠ 6 → (arms.Adj 6 j ↔ j = 2) := by decide +kernel
  refine ⟨⟨Equiv.ofBijective f fb, ?_⟩⟩
  intro i j
  change T.Adj (f i) (f j) ↔ _
  by_cases hi : i = 6 <;> by_cases hj : j = 6
  · subst hi hj; simp
  · subst hi; rw [f6, w2 j hj, t2 j hj]
  · subst hj; rw [T.adj_comm, arms.adj_comm, f6, w2 i hi, t2 i hi]
  · rw [fv i hi, fv j hj, next hT hp (by omega) (by omega), t1 i j hi hj]

/-- With seven vertices there is one shape. Reading the path in the other direction exchanges the
cases in which the seventh vertex hangs at `v₂` or at `v₃`. -/
lemma iso_arms [Fintype V] (hc : Fintype.card V = 7) (hT : T.IsTree) (hr : Bare T) :
    Nonempty (arms ≃g T) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, p, w, i, L, l, hw, i2, il, h⟩ := longest hT hr
  have := Fintype.card_le_of_injective _ (list_inj L.1 hw)
  rw [Fintype.card_fin] at this
  have l5 : p.length = 5 := by omega
  obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
  · exact iso_of_two hc hT L.1 l5 hw h
  · exact iso_of_two hc hT L.1.reverse (by simpa) (w := w) (by simpa using hw)
      (by rw [Walk.getVert_reverse, l5]; exact h)

lemma rigid_iso {W : Type} {S : SimpleGraph W} (e : S ≃g T) (hS : Bare S) : Bare T := by
  intro σ h
  have := hS ((e.toEquiv.trans σ).trans e.symm.toEquiv) fun x y k =>
    e.symm.map_rel_iff.mpr (h _ _ (e.map_rel_iff.mpr k))
  ext x
  have := congrArg (fun τ : Equiv.Perm W => e (τ (e.symm x))) this
  simpa using this

/-! ### Step 4 -/

/-- The structure `arms` of the species of trees. -/
def armsTree : trees.Str (Fin 7) := ⟨arms, arms_tree⟩

lemma same_iff (t : trees.Str (Fin 7)) : SameShape armsTree t ↔ Bare t.1 := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact rigid_iso (Iso.comap σ.symm arms).symm arms_rigid
  · intro h
    obtain ⟨e⟩ := iso_arms (by simp) t.2 h
    refine ⟨e.toEquiv, Subtype.ext (SimpleGraph.ext (funext₂ fun x y => propext ?_))⟩
    exact e.symm.map_rel_iff

lemma symmetries_arms : symmetries armsTree = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨σ, h⟩ ⟨τ, k⟩ => Subtype.ext ?_⟩, ⟨1, trees.map_id _⟩⟩
  have key (σ : Equiv.Perm (Fin 7)) (h : trees.map σ armsTree = armsTree) : σ = 1 :=
    arms_rigid σ fun x y k => by
      have : (arms.comap σ.symm).Adj (σ x) (σ y) := by simpa using k
      rwa [show arms.comap σ.symm = arms from congrArg Subtype.val h] at this
  exact (key σ h).trans (key τ k).symm

/-- **x.comb.series.no-symmetry.solution.** (a) `7` is the smallest `n ≥ 2` for which some tree with
`n` vertices has no symmetry except the identity. (b) For `n = 7` these trees are exactly those
isomorphic to `arms`, so there is one shape; `7! = 5040` of the `7⁵ = 16807` trees with the vertices
`1, …, 7` have it. -/
theorem no_symmetry :
    IsLeast {n | 2 ≤ n ∧ ∃ T : SimpleGraph (Fin n), T.IsTree ∧ Bare T} 7 ∧
    (arms.IsTree ∧ Bare arms ∧
      ∀ T : SimpleGraph (Fin 7), T.IsTree ∧ Bare T ↔ Nonempty (arms ≃g T)) ∧
    Nat.card {T : SimpleGraph (Fin 7) // T.IsTree ∧ Bare T} = 5040 ∧
    Nat.card {T : SimpleGraph (Fin 7) // T.IsTree} = 16807 := by
  refine ⟨⟨⟨by norm_num, arms, arms_tree, arms_rigid⟩, ?_⟩, ⟨arms_tree, arms_rigid, fun T => ?_⟩,
    ?_, Graphs.Pitman.cayley (V := Fin 7) (n := 5) rfl⟩
  · rintro n ⟨hn, T, hT, hr⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    simpa using seven_le hT hr
  · exact ⟨fun h => iso_arms (by simp) h.1 h.2,
      fun ⟨e⟩ => ⟨e.isTree_iff.mp arms_tree, rigid_iso e arms_rigid⟩⟩
  · have h := card_shape armsTree
    rw [symmetries_arms, mul_one] at h
    refine Eq.trans (Nat.card_congr ?_) h
    exact (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
      (Equiv.subtypeEquivRight fun t => (same_iff t).symm)

end Arche.Lessons.Next.N7Series.Rigid
