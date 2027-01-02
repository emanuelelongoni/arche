import Arche.Lessons.Next.N7Series.Shapes
import Arche.Lessons.Next.N7Series.TwinEdges

/-!
The numbers `t_n` of shapes of trees with `n` vertices of which one is marked, and the numbers
`b_n` of shapes of trees with `n` vertices: `comb.series.free-trees.proof`.
-/

namespace Arche.Lessons.Next.N7Series.FreeTrees
open Species Species.Shared Species.Shared.Joyal Species.ParentMaps Species.Markings
open Function SimpleGraph TreeShapes Kinds TwinEdges Finset PowerSeries
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false

/-! ### The numbers -/

/-- Trees on `{1, …, n}` with a marked vertex have the same shape if a bijection of the vertices
carries edges to edges and the marked vertex to the marked vertex. -/
def sameMarked (n : ℕ) : Setoid {t : SimpleGraph (Fin n) × Fin n // t.1.IsTree} where
  r a b := ∃ e : a.1.1 ≃g b.1.1, e a.1.2 = b.1.2
  iseqv := ⟨fun _ => ⟨.refl, rfl⟩,
    fun ⟨e, h⟩ => ⟨e.symm, (e.symm_apply_eq).mpr h.symm⟩,
    fun ⟨e, h⟩ ⟨f, k⟩ => ⟨e.trans f, (congrArg f h).trans k⟩⟩

/-- Trees on `{1, …, n}` have the same shape if a bijection of the vertices carries edges to
edges. -/
def sameTree (n : ℕ) : Setoid {G : SimpleGraph (Fin n) // G.IsTree} where
  r a b := Nonempty (a.1 ≃g b.1)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- `t_n`. -/
def t (n : ℕ) : ℕ := Nat.card (Quotient (sameMarked n))

/-- `b_n`. -/
def b (n : ℕ) : ℕ := Nat.card (Quotient (sameTree n))

/-- `T = ∑ t_n X^n`. -/
def T : ℚ⟦X⟧ := mk fun n => (t n : ℚ)

/-- `B = ∑ b_n X^n`. -/
def B : ℚ⟦X⟧ := mk fun n => (b n : ℚ)

lemma card_quotient {X Y : Type} (r : Setoid X) (f : X → Y) (hf : Surjective f)
    (h : ∀ x y, r x y ↔ f x = f y) : Nat.card (Quotient r) = Nat.card Y :=
  Nat.card_congr (.ofBijective (Quotient.lift f fun x y k => (h x y).mp k) ⟨fun a b => by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact fun e => Quotient.sound ((h _ _).mpr e), fun y =>
      let ⟨x, hx⟩ := hf y; ⟨Quotient.mk _ x, hx⟩⟩)

lemma card_shapes {F : Joyal} {n : ℕ} (r : Setoid (F.Str (Fin n)))
    (h : ∀ a b, r a b ↔ ∃ σ : Fin n ≃ Fin n, F.map σ a = b) : Nat.card (Quotient r) = num F n := by
  refine card_quotient r (fun a => (⟨shape a, by simp⟩ : {s : Shape F // size s = n}))
    (fun s => (exists_shape s.1 s.2).imp fun _ h => Subtype.ext h) fun a b => ?_
  rw [h, Subtype.mk.injEq, shape_eq]

lemma t_eq (n : ℕ) : t n = num rooted n := card_shapes (F := rooted) (sameMarked n) fun _ _ =>
  ⟨fun ⟨e, h⟩ => ⟨e.toEquiv, Subtype.ext (Prod.ext (comap_iso e) h)⟩, fun ⟨σ, h⟩ =>
    ⟨isoOf σ (congrArg (fun t => t.1.1) h), congrArg (fun t => t.1.2) h⟩⟩

lemma t_maps (n : ℕ) : t n = num maps n := (t_eq n).trans (num_iso mapsRooted n).symm

lemma b_eq (n : ℕ) : b n = num trees n := card_shapes (F := trees) (sameTree n) fun _ _ =>
  ⟨fun ⟨e⟩ => ⟨e.toEquiv, Subtype.ext (comap_iso e)⟩, fun ⟨σ, h⟩ =>
    ⟨isoOf σ (congrArg Subtype.val h)⟩⟩

/-! ### Step 1: the equation for `T` -/

/-- The things of size `m` are the `t_m` shapes of trees with `m` vertices and a marked one. -/
lemma exists_things : ∃ θ : Shape maps ≃ Shapes.Thing t, ∀ A, Shapes.size (θ A) = size A := by
  let α : (Σ m : ℕ, {A : Shape maps // size A = m + 1}) ≃ Shape maps :=
    .ofBijective (fun a => a.2.1) ⟨by
      rintro ⟨m, A, h⟩ ⟨k, A', h'⟩ (rfl : A = A')
      obtain rfl : m = k := Nat.succ_injective (h.symm.trans h')
      rfl, fun A => ⟨⟨size A - 1, A, (Nat.succ_pred_eq_of_ne_zero (size_maps A)).symm⟩, rfl⟩⟩
  let β : (Σ m : ℕ, {A : Shape maps // size A = m + 1}) ≃ Shapes.Thing t :=
    Equiv.sigmaCongrRight fun m => (Finite.equivFin _).trans (finCongr (t_maps (m + 1)).symm)
  refine ⟨α.symm.trans β, fun A => ?_⟩
  obtain ⟨a, rfl⟩ := α.surjective A
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact a.2.2.symm

/-- A collection as a list of multiplicities. -/
lemma total_toFinsupp (S : Multiset (Shapes.Thing t)) :
    Shapes.total (Multiset.toFinsupp S) = (S.map Shapes.size).sum := by
  induction S using Multiset.induction with
  | empty => simp [Shapes.total]
  | cons a S ih =>
    rw [← Multiset.singleton_add, map_add, Shapes.total, Finsupp.sum_add_index' (by simp)
      (fun _ _ _ => add_mul _ _ _), Multiset.map_add, Multiset.sum_add, ← ih, Shapes.total]
    simp

lemma t_zero : t 0 = 0 := by
  rw [t_maps]
  exact Nat.card_eq_zero.mpr (.inl ⟨fun A => size_maps A.1 A.2⟩)

/-- Remove the marked vertex, and mark its former neighbours. -/
lemma t_succ (n : ℕ) : t (n + 1) = Nat.card {c : Shapes.Thing t →₀ ℕ // Shapes.total c = n} := by
  obtain ⟨e, he⟩ := root_collections
  obtain ⟨θ, hθ⟩ := exists_things
  rw [t_maps]
  let μ : Multiset (Shape maps) ≃ Multiset (Shapes.Thing t) :=
    ⟨Multiset.map θ, Multiset.map θ.symm, fun S => by simp, fun S => by simp⟩
  refine Nat.card_congr (((e.trans μ).trans
    Multiset.toFinsupp.toEquiv).subtypeEquiv fun s => ?_)
  change _ ↔ Shapes.total (Multiset.toFinsupp ((e s).map θ)) = n
  rw [total_toFinsupp, Multiset.map_map, he, Nat.succ_inj]
  exact Eq.congr_left (congrArg Multiset.sum (Multiset.map_congr rfl fun A _ => (hθ A).symm))

/-- Step 1. The equation for `T`, with the product over any finite set of sizes that contains
`1, …, n`. -/
theorem T_equation (n : ℕ) (s : Finset ℕ) (hs : range n ⊆ s) :
    coeff n T = coeff n (X * ∏ m ∈ s, ((1 - X ^ (m + 1) : ℚ⟦X⟧)⁻¹) ^ t (m + 1)) := by
  cases n with
  | zero => simp [T, t_zero]
  | succ n =>
    rw [coeff_succ_X_mul, Shapes.product n s ((range_mono n.le_succ).trans hs), T, coeff_mk, t_succ]

/-! ### Step 2: add `1 = p - q + t` over all trees -/

/-- Forget the marked vertex. -/
def vbase : Hom rooted trees := ⟨fun _ _ t => ⟨t.1.1, t.2⟩, fun _ _ => rfl⟩

lemma num_fibres {F G : Joyal} (f : Hom F G) (n : ℕ) [Fintype {A : Shape G // size A = n}] :
    num F n = ∑ A : {A : Shape G // size A = n}, Nat.card {s : Shape F // f.on s = A.1} := by
  let g (s : {s : Shape F // size s = n}) : {A : Shape G // size A = n} :=
    ⟨f.on s.1, (f.size_on _).trans s.2⟩
  have (A : {A : Shape G // size A = n}) : Nat.card {s : Shape F // f.on s = A.1} =
      Nat.card {s // g s = A} :=
    Nat.card_congr ⟨fun s => ⟨⟨s.1, by rw [← f.size_on, s.2, A.2]⟩, Subtype.ext s.2⟩,
      fun s => ⟨s.1.1, congrArg Subtype.val s.2⟩, fun _ => rfl, fun _ => rfl⟩
  simp only [this]
  rw [← Nat.card_sigma]
  exact (Nat.card_congr (Equiv.sigmaFiberEquiv g)).symm

variable {U : Type} [Finite U]

/-- The kinds of vertices of a tree are the shapes that arise by marking a vertex in it. -/
lemma vertex_kinds (G : trees.Str U) :
    Nat.card (Quotient (vertexKinds G.1)) = Nat.card {s : Shape rooted // vbase.on s = shape G} := by
  refine card_quotient _ (fun x => (⟨shape (F := rooted) (U := U) ⟨(G.1, x), G.2⟩, vbase.on_shape _⟩ :
    {s : Shape rooted // vbase.on s = shape G})) (fun s => ?_) fun x y => ?_
  · obtain ⟨s, h⟩ := s
    rw [← shape_out s, Hom.on_shape] at h
    obtain ⟨σ, h⟩ := shape_eq.mp h
    refine ⟨σ (out s).1.2, Subtype.ext (Eq.trans (shape_eq.mpr ⟨σ, ?_⟩).symm (shape_out s))⟩
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h) rfl)
  · refine Iff.trans ?_ (Subtype.ext_iff.trans shape_eq).symm
    exact ⟨fun ⟨e, h⟩ => ⟨e.toEquiv, Subtype.ext (Prod.ext (comap_iso e) h)⟩, fun ⟨σ, h⟩ =>
      ⟨isoOf σ (congrArg (fun t => t.1.1) h), congrArg (fun t => t.1.2) h⟩⟩

/-- The kinds of edges of a tree are the shapes that arise by marking an edge in it. -/
lemma edge_kinds (G : trees.Str U) :
    Nat.card (Quotient (edgeKinds G.1)) = Nat.card {s : Shape edged // base.on s = shape G} := by
  refine card_quotient _ (fun e => (⟨shape (F := edged) (U := U) ⟨(G.1, e.1), G.2, e.2⟩,
    base.on_shape _⟩ : {s : Shape edged // base.on s = shape G})) (fun s => ?_) fun x y => ?_
  · obtain ⟨s, h⟩ := s
    rw [← shape_out s, Hom.on_shape] at h
    obtain ⟨σ, h⟩ := shape_eq.mp h
    have h₁ : (out s).1.1.comap σ.symm = G.1 := congrArg Subtype.val h
    have m := (edged.map σ (out s)).2.2
    change _ ∈ ((out s).1.1.comap σ.symm).edgeSet at m
    rw [h₁] at m
    refine ⟨⟨(out s).1.2.map σ, m⟩, Subtype.ext (Eq.trans (shape_eq.mpr ⟨σ, ?_⟩).symm (shape_out s))⟩
    exact Subtype.ext (Prod.ext h₁ rfl)
  · refine Iff.trans ?_ (Subtype.ext_iff.trans shape_eq).symm
    exact ⟨fun ⟨e, h⟩ => ⟨e.toEquiv, Subtype.ext (Prod.ext (comap_iso e) h)⟩, fun ⟨σ, h⟩ =>
      ⟨isoOf σ (congrArg (fun t => t.1.1) h), congrArg (fun t => t.1.2) h⟩⟩

/-- `r_n`: the number of shapes of trees with `n` vertices in which some symmetry exchanges the ends
of an edge. -/
def r (n : ℕ) : ℕ := Nat.card {A : {A : Shape trees // size A = n} // Exchange (out A.1).1}

/-- Step 2. `b_n = t_n - q_n + r_n`. -/
theorem step_two (n : ℕ) : b n + num edged n = t n + r n := by
  have : Fintype {A : Shape trees // size A = n} := Fintype.ofFinite _
  have h (A : {A : Shape trees // size A = n}) :
      1 + Nat.card {s : Shape edged // base.on s = A.1} =
        Nat.card {s : Shape rooted // vbase.on s = A.1} +
          if Exchange (out A.1).1 then 1 else 0 := by
    have k := kinds (out A.1).1 (out A.1).2
    rw [vertex_kinds, edge_kinds, shape_out] at k
    split_ifs at k ⊢ <;> omega
  have k := Finset.sum_congr rfl fun A (_ : A ∈ univ) => h A
  rw [sum_add_distrib, sum_add_distrib, ← num_fibres, ← num_fibres, ← t_eq, sum_boole] at k
  have hr : r n = #{A : {A : Shape trees // size A = n} | Exchange (out A.1).1} := by
    rw [r, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [b_eq, num, hr, Nat.card_eq_fintype_card]
  simpa only [sum_const, card_univ, smul_eq_mul, mul_one, Nat.cast_id] using k

/-! ### Step 3: the marked edges -/

/-- The number of ordered pairs of shapes with together `n` vertices: the coefficient of `T²`. -/
lemma ordered (n : ℕ) : Nat.card {p : Shape maps × Shape maps // size p.1 + size p.2 = n} =
    ∑ p ∈ antidiagonal n, t p.1 * t p.2 := by
  rw [← Finset.sum_coe_sort (antidiagonal n) fun p => t p.1 * t p.2]
  simp only [t_maps, num]
  simp only [← Nat.card_prod]
  rw [← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun p => ⟨⟨(size p.1.1, size p.1.2), mem_antidiagonal.mpr p.2⟩, ⟨p.1.1, rfl⟩,
        ⟨p.1.2, rfl⟩⟩
      invFun := fun q => ⟨(q.2.1.1, q.2.2.1), by
        rw [q.2.1.2, q.2.2.2]; exact mem_antidiagonal.mp q.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨⟨i, j⟩, h⟩, ⟨A, hA⟩, ⟨C, hC⟩⟩
        dsimp only at hA hC
        subst hA hC
        rfl }

/-- The number of pairs of two equal shapes: the coefficient of `T(X²)`. -/
lemma equal_pairs (n : ℕ) : Nat.card {A : Shape maps // 2 * size A = n} =
    if 2 ∣ n then t (n / 2) else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [t_maps, Nat.mul_div_cancel_left _ two_pos]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun A => by omega)
  · exact Nat.card_eq_zero.mpr (.inl ⟨fun A => h ⟨_, A.2.symm⟩⟩)

/-- Step 3. The ordered pairs and the pairs of equal shapes are together twice the pairs without
order. -/
theorem step_three (n : ℕ) : 2 * num edged n =
    ∑ p ∈ antidiagonal n, t p.1 * t p.2 + if 2 ∣ n then t (n / 2) else 0 := by
  let : LinearOrder (Shape maps) := linearOrderOfSTO WellOrderingRel
  obtain ⟨e, he⟩ := edge_pairs
  rw [← ordered, ← equal_pairs]
  let O : Set (Shape maps × Shape maps) := {p | size p.1 + size p.2 = n}
  let L : Set (Shape maps × Shape maps) := {p | p ∈ O ∧ p.1 ≤ p.2}
  let R : Set (Shape maps × Shape maps) := {p | p ∈ O ∧ p.2 ≤ p.1}
  have fin : O.Finite := by
    by_contra hn
    have h := ordered n
    have fin : Finite {p : Shape maps × Shape maps // size p.1 + size p.2 = n} := by
      have single (k : ℕ) : {A : Shape maps | size A = k}.Finite :=
        (inferInstance : Finite {A : Shape maps // size A = k})
      have F : {A : Shape maps | size A ≤ n}.Finite := by
        have : {A : Shape maps | size A ≤ n} = ⋃ k ∈ Set.Iic n, {A : Shape maps | size A = k} := by
          ext A; simp
        rw [this]
        exact (Set.finite_Iic n).biUnion fun k _ => single k
      refine ((F.prod F).subset fun p hp => ?_ : O.Finite).to_subtype
      have hp : size p.1 + size p.2 = n := hp
      exact ⟨show size p.1 ≤ n by omega, show size p.2 ≤ n by omega⟩
    exact hn (Set.toFinite _)
  have hL : num edged n = L.ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr (((e.trans Sym2.sortEquiv).subtypeEquiv
      (q := fun p => p.1 ∈ O) fun s => ?_).trans
      ⟨fun p => ⟨p.1.1, p.2, p.1.2⟩, fun p => ⟨⟨p.1, p.2.2⟩, p.2.1⟩, fun _ => rfl, fun _ => rfl⟩)
    obtain ⟨d, rfl⟩ := undirect_surjective s
    rw [Hom.size_on, size_cut, Equiv.trans_apply, he]
    generalize cut d = p
    obtain ⟨A, C⟩ := p
    change _ ↔ size (min A C) + size (max A C) = n
    rcases le_total A C with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have hR : R.ncard = L.ncard := by
    rw [← Set.ncard_image_of_injective L Prod.swap_injective]
    congr 1
    ext ⟨A, C⟩
    simp [L, R, O, add_comm]
  have hU : L ∪ R = O := by
    ext p
    exact ⟨fun h => h.elim And.left And.left, fun h => (le_total p.1 p.2).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have hI : (L ∩ R).ncard = Nat.card {A : Shape maps // 2 * size A = n} := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr ⟨fun p => ⟨p.1.1, by
        have h₁ : size p.1.1 + size p.1.2 = n := p.2.1.1
        have h₂ : p.1.1 = p.1.2 := le_antisymm p.2.1.2 p.2.2.2
        rw [← h₂] at h₁; omega⟩,
      fun A => ⟨(A.1, A.1), by
        have h : size A.1 + size A.1 = n := by rw [← two_mul]; exact A.2
        exact ⟨⟨h, le_rfl⟩, ⟨h, le_rfl⟩⟩⟩,
      fun p => Subtype.ext (Prod.ext rfl (le_antisymm p.2.1.2 p.2.2.2)), fun _ => rfl⟩
  have h := Set.ncard_union_add_ncard_inter L R (fin.subset fun _ h => h.1)
    (fin.subset fun _ h => h.1)
  rw [hU, hR, hI, ← hL, ← two_mul] at h
  exact h.symm

/-! ### Step 4: the trees with an exchange -/

/-- Step 4. The series of the `r_n` is `T(X²)`. -/
theorem step_four (n : ℕ) : r n = if 2 ∣ n then t (n / 2) else 0 := by
  rw [← equal_pairs, r]
  refine (Nat.card_congr (.ofBijective (fun A : {A : Shape maps // 2 * size A = n} =>
    (⟨⟨double A.1, (size_double _).trans A.2⟩, (exchange_iff _).mpr ⟨A.1, (shape_out _).symm⟩⟩ :
      {A : {A : Shape trees // size A = n} // Exchange (out A.1).1})) ⟨fun A C h => ?_, ?_⟩)).symm
  · exact Subtype.ext (double_injective (congrArg (fun a => a.1.1) h))
  · rintro ⟨⟨A, hA⟩, h⟩
    obtain ⟨C, hC⟩ := (exchange_iff _).mp h
    rw [shape_out] at hC
    exact ⟨⟨C, by rw [← size_double, hC, hA]⟩, Subtype.ext (Subtype.ext hC)⟩

/-- The coefficients of the equation for `B`. -/
lemma b_coeff (n : ℕ) : 2 * b n + ∑ p ∈ antidiagonal n, t p.1 * t p.2 =
    2 * t n + if 2 ∣ n then t (n / 2) else 0 := by
  have h₂ := step_two n
  have h₃ := step_three n
  have h₄ := step_four n
  omega

/-- The equation for `B`. -/
theorem B_equation : B = T - C (1 / 2 : ℚ) * (T ^ 2 - T.subst (X ^ 2 : ℚ⟦X⟧)) := by
  ext n
  have h := congrArg (Nat.cast : ℕ → ℚ) (b_coeff n)
  push_cast at h
  have h₂ : coeff n (T.subst (X ^ 2 : ℚ⟦X⟧)) = if 2 ∣ n then (t (n / 2) : ℚ) else 0 := by
    rw [coeff_subst_X_pow two_ne_zero]; simp [T]
  have h₁ : coeff n (T ^ 2) = ∑ p ∈ antidiagonal n, (t p.1 : ℚ) * t p.2 := by
    rw [sq, coeff_mul]; simp [T]
  rw [map_sub, coeff_C_mul, map_sub, h₁, h₂, B, T, coeff_mk, coeff_mk]
  linarith

/-! ### The numbers up to ten -/

lemma coeff_power {d : ℕ} (hd : 0 < d) (k n : ℕ) : coeff n (((1 - X ^ d : ℚ⟦X⟧)⁻¹) ^ k) =
    if d ∣ n then (Nat.multichoose k (n / d) : ℚ) else 0 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    by_cases h : n = 0
    · simp [h]
    · by_cases k : d ∣ n
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h) k) hd).ne'
        simp [h, hm]
      · simp [h, k]
  | succ k ih =>
    have e : ((1 - X ^ d : ℚ⟦X⟧)⁻¹) ^ (k + 1) =
        ((1 - X ^ d : ℚ⟦X⟧)⁻¹) ^ k + X ^ d * ((1 - X ^ d : ℚ⟦X⟧)⁻¹) ^ (k + 1) := by
      have := PowerSeries.mul_inv_cancel (1 - X ^ d : ℚ⟦X⟧) (by simp [hd.ne'])
      linear_combination ((1 - X ^ d : ℚ⟦X⟧)⁻¹) ^ k * this
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rw [e, map_add, ih, coeff_X_pow_mul']
      by_cases h : d ≤ n
      · rw [ite_eq_left h, ihn (n - d) (by omega)]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        have : d ∣ d + m - d ↔ d ∣ d + m := by simp
        simp only [this]
        split_ifs
        · rw [Nat.add_sub_cancel_left, Nat.add_div_left _ hd, Nat.multichoose_succ_succ]
          push_cast; ring
        · simp
      · rw [ite_eq_right h, add_zero]
        refine if_congr Iff.rfl ?_ rfl
        rw [Nat.div_eq_of_lt (by omega)]; simp

/-- The coefficient of `X^n` in `∏ (1 - X^m)^(-g m)` over `m = 1, …, k`. -/
def table (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ p ∈ antidiagonal n,
      if k + 1 ∣ p.2 then table g k p.1 *
        (g (k + 1) + p.2 / (k + 1) - 1).choose (p.2 / (k + 1)) else 0

lemma coeff_table (g : ℕ → ℕ) (k n : ℕ) :
    coeff n (∏ m ∈ range k, ((1 - X ^ (m + 1) : ℚ⟦X⟧)⁻¹) ^ g (m + 1)) = (table g k n : ℚ) := by
  induction k generalizing n with
  | zero => simp [table, coeff_one]
  | succ k ih =>
    rw [prod_range_succ, coeff_mul, table]
    push_cast
    refine sum_congr rfl fun p _ => ?_
    rw [ih, coeff_power k.succ_pos, mul_ite, mul_zero, Nat.multichoose_eq]

lemma table_congr {g h : ℕ → ℕ} {k : ℕ} (e : ∀ m ≤ k, g m = h m) (n : ℕ) :
    table g k n = table h k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [table, table, e (k + 1) le_rfl]
    exact sum_congr rfl fun p _ => by rw [ih fun m hm => e m (hm.trans k.le_succ)]

/-- The equation gives `t_{n+1}` from `t_1, …, t_n`. -/
lemma t_next (n : ℕ) : t (n + 1) = table t n n := by
  have h := T_equation (n + 1) (range (n + 1)) subset_rfl
  have k := (Shapes.product (g := t) n (range n) subset_rfl).symm
  rw [← t_succ, coeff_table] at k
  exact_mod_cast k

/-- The numbers `t_0, …, t_10`. -/
def list (n : ℕ) : ℕ := [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719].getD n 0

lemma t_list : ∀ n ≤ 10, t n = list n := by
  have h : ∀ n < 10, table list n n = list (n + 1) := by decide +kernel
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    cases n with
    | zero => exact t_zero
    | succ n =>
      rw [t_next, table_congr (h := list) fun m hm => ih m (by omega) (by omega)]
      exact h n (by omega)

lemma b_list (n : ℕ) (hn : n ≤ 10) :
    b n = [0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106].getD n 0 := by
  have h : ∀ n ≤ 10, 2 * [0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106].getD n 0 +
      ∑ p ∈ antidiagonal n, list p.1 * list p.2 =
        2 * list n + if 2 ∣ n then list (n / 2) else 0 := by decide +kernel
  have k := b_coeff n
  have s : ∑ p ∈ antidiagonal n, t p.1 * t p.2 = ∑ p ∈ antidiagonal n, list p.1 * list p.2 :=
    sum_congr rfl fun p hp => by
      have := mem_antidiagonal.mp hp
      rw [t_list _ (by omega), t_list _ (by omega)]
  rw [s, t_list n hn, t_list (n / 2) (by omega), ← h n hn] at k
  omega

/-- `comb.series.free-trees.proof`. The equation for `T` (a coefficient of the product no longer
changes when the factors with `m = 1, …, n` are there), the equation for `B`, and the numbers
`t_1, …, t_10` and `b_1, …, b_10`. -/
theorem free_trees :
    (∀ (n : ℕ) (s : Finset ℕ), range n ⊆ s →
      coeff n T = coeff n (X * ∏ m ∈ s, ((1 - X ^ (m + 1) : ℚ⟦X⟧)⁻¹) ^ t (m + 1))) ∧
    B = T - C (1 / 2 : ℚ) * (T ^ 2 - T.subst (X ^ 2 : ℚ⟦X⟧)) ∧
    (t 1 = 1 ∧ t 2 = 1 ∧ t 3 = 2 ∧ t 4 = 4 ∧ t 5 = 9 ∧ t 6 = 20 ∧ t 7 = 48 ∧ t 8 = 115 ∧
      t 9 = 286 ∧ t 10 = 719) ∧
    (b 1 = 1 ∧ b 2 = 1 ∧ b 3 = 1 ∧ b 4 = 2 ∧ b 5 = 3 ∧ b 6 = 6 ∧ b 7 = 11 ∧ b 8 = 23 ∧
      b 9 = 47 ∧ b 10 = 106) := by
  refine ⟨T_equation, B_equation, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact t_list _ (by norm_num)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact b_list _ (by norm_num)

end
end Arche.Lessons.Next.N7Series.FreeTrees
