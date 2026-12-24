import Mathlib.Topology.Path
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Complex.Basic
import Arche.Lessons.SecondProofs.EvenCrossings

namespace Arche.Lessons.SecondProofs.Wells
open Routes EvenCrossings Set Filter Topology

/-! Points in general position. -/

lemma continuous_det (a b : Plane) : Continuous (det a b) := by unfold det; fun_prop

lemma dense_off_line {a b : Plane} (h : a ≠ b) : Dense {z | det a b z ≠ 0} := by
  intro z
  by_cases hz : det a b z = 0
  swap
  · exact subset_closure hz
  let v : Plane := (-(b.2 - a.2), b.1 - a.1)
  have pos : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by
    intro e
    have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    exact h (Prod.ext (by linarith) (by linarith))
  have lim : Tendsto (fun t : ℝ => z + t • v) (𝓝[≠] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => z + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : det a b (z + t • v) = det a b z + t * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
    simp only [det, v, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  change det a b _ ≠ 0
  rw [e, hz, zero_add]
  exact mul_ne_zero ht pos

/-- Only finitely many lines have to be avoided, so there is a suitable point near every point. -/
lemma avoid {D : Set Plane} (fin : D.Finite) (x : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, dist z x < ε ∧ ∀ a ∈ D, ∀ b ∈ D, a ≠ b → det a b z ≠ 0 := by
  have d := dense_biInter_of_isOpen (S := {s : Plane × Plane | s ∈ D ×ˢ D ∧ s.1 ≠ s.2})
    (f := fun s => {z | det s.1 s.2 z ≠ 0})
    (fun s _ => isOpen_ne_fun (continuous_det _ _) continuous_const)
    (((fin.prod fin).subset (sep_subset _ _)).countable) (fun s h => dense_off_line h.2)
  obtain ⟨z, hz, h⟩ := d.exists_dist_lt x hε
  refine ⟨z, by rwa [dist_comm], fun a ha b hb ab => ?_⟩
  exact mem_iInter₂.1 hz (a, b) ⟨⟨ha, hb⟩, ab⟩

lemma general_insert {D : Set Plane} (gen : General D) {z : Plane}
    (h : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → det a b z ≠ 0) : General (insert z D) := by
  have c1 (a b c) : det b c a = det a b c := by unfold det; ring
  have c2 (a b c) : det c a b = det a b c := by unfold det; ring
  rintro a (rfl | ha) b (rfl | hb) c (rfl | hc) ab bc ac
  any_goals contradiction
  · rw [← c1]; exact h b hb c hc bc
  · rw [← c2]; exact h c hc a ha ac.symm
  · exact h a ha b hb ab
  · exact gen a ha b hb c hc ab bc ac

/-- Finitely many points can be moved a little, one after another, so that they are different from
each other and from given points in general position, and all are in general position. -/
lemma perturb {ι : Type*} [Finite ι] {S : Set Plane} (fin : S.Finite) (gen : General S)
    (two : S.Nontrivial) (x : ι → Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ι → Plane, (∀ i, dist (y i) (x i) < ε) ∧ Function.Injective y ∧ (∀ i, y i ∉ S) ∧
      General (S ∪ range y) := by
  classical
  have := Fintype.ofFinite ι
  have ind (T : Finset ι) : ∃ y : ι → Plane, (∀ i ∈ T, dist (y i) (x i) < ε) ∧
      InjOn y T ∧ (∀ i ∈ T, y i ∉ S) ∧ General (S ∪ y '' T) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨x, by simp, by simp, by simp, by simpa using gen⟩
    | insert i T hi ih =>
      obtain ⟨y, h1, h2, h3, h4⟩ := ih
      obtain ⟨z, near, off⟩ := avoid (fin.union (T.finite_toSet.image y)) (x i) hε
      have new : z ∉ S ∪ y '' T := by
        intro hz
        obtain ⟨p, hp, ne⟩ := two.exists_ne z
        exact off z hz p (.inl hp) ne.symm (by unfold det; ring)
      have old (j) (hj : j ∈ T) : Function.update y i z j = y j :=
        Function.update_of_ne (by rintro rfl; exact hi hj) _ _
      have im : Function.update y i z '' T = y '' T := image_congr old
      refine ⟨Function.update y i z, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simpa using near
        · rw [old j hj]; exact h1 j hj
      · rw [Finset.coe_insert, injOn_insert (by simpa using hi)]
        refine ⟨h2.congr fun j hj => (old j hj).symm, ?_⟩
        rw [im, Function.update_self]
        exact fun h => new (.inr h)
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simpa using fun h => new (.inl h)
        · rw [old j hj]; exact h3 j hj
      · rw [Finset.coe_insert, image_insert_eq, im, Function.update_self, union_insert]
        exact general_insert h4 off
  obtain ⟨y, h1, h2, h3, h4⟩ := ind Finset.univ
  exact ⟨y, fun i => h1 i (by simp), fun i j h => h2 (by simp) (by simp) h,
    fun i => h3 i (by simp), by simpa using h4⟩

/-! The hexagon with the corners `(m, m ^ 2)` for `m = 0, …, 5`, which are in this order
`A₁, B₁, A₂, B₂, A₃, B₃`. -/

def corner (m : ℤ) : Plane := (m, (m : ℝ) ^ 2)
def A (i : Fin 3) : Plane := corner (2 * (i : ℕ))
def B (j : Fin 3) : Plane := corner (2 * (j : ℕ) + 1)
/-- Twice the signed area of the triangle with the corners `a`, `b`, `c` of the hexagon. -/
def area (a b c : ℤ) : ℤ := (b - a) * (c - a) * (c - b)

lemma det_corner (a b c : ℤ) : det (corner a) (corner b) (corner c) = area a b c := by
  simp only [det, corner, area]; push_cast; ring

/-- The hexagon is convex: each corner lies to the left of the line through two earlier ones. -/
lemma convex_hexagon {a b c : ℤ} (h : a < b) (k : b < c) : 0 < det (corner a) (corner b) (corner c) := by
  rw [det_corner]
  exact_mod_cast mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 (h.trans k))) (sub_pos.2 k)

lemma corner_inj {a b : ℤ} (h : corner a = corner b) : a = b := by
  simpa [corner] using congrArg Prod.fst h

lemma hexagon : General (range corner) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ ab bc ac
  have h (a b : ℤ) (h : corner a ≠ corner b) : b - a ≠ 0 :=
    sub_ne_zero.2 fun e => h (congrArg corner e.symm)
  rw [det_corner]
  exact_mod_cast mul_ne_zero (mul_ne_zero (h _ _ ab) (h _ _ ac)) (h _ _ bc)

/-- Two segments in general position meet exactly if the ends of each one lie on different sides
of the other one. -/
lemma meet_iff {u w x y : Plane} (hx : det u w x ≠ 0) (hu : det x y u ≠ 0) :
    Meet (u, w) (x, y) ↔
      det u w x * det u w y ≤ 0 ∧ det x y u * det x y w ≤ 0 ∧ det u w x ≠ det u w y := by
  have aff (a b c d : Plane) (t : ℝ) : det a b (c + t • (d - c)) =
      (1 - t) * det a b c + t * det a b d := by
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    ring
  have own (a b : Plane) : det a b a = 0 ∧ det a b b = 0 := by constructor <;> (unfold det; ring)
  have sign {p q t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (e : (1 - t) * p + t * q = 0) (hp : p ≠ 0) :
      p * q ≤ 0 ∧ p ≠ q := by
    constructor
    · have ht : 0 < t := h0.lt_of_ne' (by rintro rfl; apply hp; linarith)
      have : t * (p * q) = -((1 - t) * p ^ 2) := by linear_combination p * e
      have : t * (p * q) ≤ 0 := by
        have := mul_nonneg (sub_nonneg.2 h1) (sq_nonneg p); linarith
      exact nonpos_of_mul_nonpos_right this ht
    · rintro rfl; apply hp; linarith
  simp only [Meet, segment_eq_image']
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, ⟨t, ht, e⟩⟩
    simp only at e
    have h1 := aff u w x y t
    rw [e, aff, (own u w).1, (own u w).2] at h1
    have h2 := aff x y u w s
    rw [← e, aff, (own x y).1, (own x y).2] at h2
    have p := sign (q := det u w y) ht.1 ht.2 (by linarith) hx
    exact ⟨p.1, (sign (q := det x y w) hs.1 hs.2 (by linarith) hu).1, p.2⟩
  · rintro ⟨h1, h2, h3⟩
    have K : det u w x - det u w y ≠ 0 := sub_ne_zero.2 h3
    have K' : det x y w - det x y u = det u w x - det u w y := by unfold det; ring
    have unit {p q : ℝ} (h : p * q ≤ 0) (hd : p - q ≠ 0) : p / (p - q) ∈ Icc (0:ℝ) 1 := by
      have sq : 0 < (p - q) ^ 2 := by positivity
      have e : p / (p - q) = (p ^ 2 - p * q) / (p - q) ^ 2 := by field_simp
      rw [e]
      exact ⟨div_nonneg (by nlinarith [sq_nonneg p]) sq.le,
        (div_le_one sq).2 (by nlinarith [sq_nonneg q])⟩
    have K2 : det x y u - det x y w ≠ 0 := by intro h; apply K; linarith
    refine ⟨_, ⟨_, unit h2 K2, rfl⟩, ⟨_, unit h1 K, ?_⟩⟩
    have K3 : det x y u - det x y w = -(det u w x - det u w y) := by linarith
    simp only [K3]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
      field_simp
      unfold det; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
      field_simp
      unfold det; ring

lemma cr_corner {a b c d : ℤ} (h : a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ b ≠ c ∧ d ≠ a) :
    cr (corner a, corner b) (corner c, corner d) =
      if area a b c * area a b d ≤ 0 ∧ area c d a * area c d b ≤ 0 ∧ area a b c ≠ area a b d
      then 1 else 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have n {a b : ℤ} (h : a ≠ b) : corner a ≠ corner b := fun e => h (corner_inj e)
  have g {a b c : ℤ} (x : a ≠ b) (y : b ≠ c) (z : a ≠ c) :=
    hexagon _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ (n x) (n y) (n z)
  have m := meet_iff (g h1 h4 h3) (g h2 h5 h3.symm)
  simp only [det_corner] at m
  norm_cast at m
  unfold cr bit
  simp only [ne_eq, n h1, n h2, not_false_eq_true, true_and, m]

/-! Drawings. -/

/-- The sum over all pairs of independent paths, each pair taken once. -/
def pairs (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ k, ∑ j, ∑ l, if i < k ∧ j ≠ l then f i j k l else 0

/-- The number of pairs of sides of independent paths that meet, modulo 2. -/
noncomputable def crossings (β : Fin 3 → Fin 3 → List (Plane × Plane)) : ZMod 2 :=
  pairs fun i j k l => count (β i j) (β k l)

/-- A drawing: the corners of the path `β i j` lie in the set `K i j`. -/
structure Drawing (a b : Fin 3 → Plane) (K : Fin 3 → Fin 3 → Set Plane)
    (β : Fin 3 → Fin 3 → List (Plane × Plane)) : Prop where
  corners : ∀ i j, ∀ s ∈ β i j, s.1 ∈ K i j ∧ s.2 ∈ K i j
  path : ∀ i j g, ends g (β i j) = g (a i) + g (b j)

/-- Step 2, the count: only the three diagonals of the hexagon remain. -/
lemma odd_drawing (a b : Fin 3 → Plane) :
    crossings (fun i j => [(a i, A i), (A i, B j), (B j, b j)]) = 1 := by
  -- middle sides
  have middle : pairs (fun i j k l => cr (A i, B j) (A k, B l)) = 1 := by
    have : ∀ i j k l : Fin 3, (i < k ∧ j ≠ l) →
        cr (A i, B j) (A k, B l) = _ := fun i j k l h =>
      cr_corner (a := 2 * (i : ℕ)) (b := 2 * (j : ℕ) + 1) (c := 2 * (k : ℕ)) (d := 2 * (l : ℕ) + 1)
        (by have := Fin.val_ne_of_ne h.1.ne; omega)
    have e : pairs (fun i j k l => cr (A i, B j) (A k, B l)) = _ :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          ite_congr rfl (this i j k l) fun _ => rfl
    rw [e]
    decide
  have two : (2 : ZMod 2) = 0 := rfl
  -- first or last sides with middle sides
  have fm (f : Fin 3 → Fin 3 → Fin 3 → ZMod 2) : pairs (fun i _ k l => f i k l) = 0 := by
    simp [pairs, Fin.sum_univ_three]; ring_nf; simp [two]
  have mf (f : Fin 3 → Fin 3 → Fin 3 → ZMod 2) : pairs (fun i j k _ => f i j k) = 0 := by
    simp [pairs, Fin.sum_univ_three]; ring_nf; simp [two]
  have ml (f : Fin 3 → Fin 3 → Fin 3 → ZMod 2) :
      pairs (fun i j k l => f i j l + f k l j) = 0 := by
    simp [pairs, Fin.sum_univ_three]; ring_nf; simp [two]
  -- first or last sides with each other
  have ll (f : Fin 3 → Fin 3 → ZMod 2) (h : ∀ j l, f j l = f l j) :
      pairs (fun _ j _ l => f j l) = 0 := by
    simp [pairs, Fin.sum_univ_three, h 1 0, h 2 0, h 2 1]; ring_nf
    simp [show (6 : ZMod 2) = 0 from rfl]
  have add (f g) : pairs (fun i j k l => f i j k l + g i j k l) = pairs f + pairs g := by
    simp only [pairs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  let F i := (a i, A i)
  let M i j := (A i, B j)
  let L j := (B j, b j)
  have split : (fun i j k l => count [F i, M i j, L j] [F k, M k l, L l]) =
      fun i j k l => cr (M i j) (M k l) + ((cr (F i) (F k) + cr (F i) (M k l)) +
        (cr (F i) (L l)) + ((cr (M i j) (F k) + cr (L j) (F k)) +
        ((cr (M i j) (L l) + cr (M k l) (L j)) + cr (L j) (L l)))) := by
    funext i j k l
    rw [cr_swap (M k l) (L j)]
    simp [count]; ring
  change pairs (fun i j k l => count [F i, M i j, L j] [F k, M k l, L l]) = 1
  rw [split, add, add, add, add, add, add, add]
  rw [fm fun i k _ => cr (F i) (F k), fm fun i k l => cr (F i) (M k l),
    fm fun i _ l => cr (F i) (L l), mf fun i j k => cr (M i j) (F k),
    mf fun _ j k => cr (L j) (F k), ml fun i j l => cr (M i j) (L l),
    ll (fun j l => cr (L j) (L l)) fun _ _ => cr_swap _ _]
  simpa using middle

section Change
variable {a b : Fin 3 → Plane} {K : Fin 3 → Fin 3 → Set Plane}
  {β β' : Fin 3 → Fin 3 → List (Plane × Plane)}

/-- The contributions of the path `i j` before and after the change. -/
lemma change_sum (i j : Fin 3) (same : ∀ k l, (k, l) ≠ (i, j) → β' k l = β k l) :
    crossings β + crossings β' = count (β i j ++ β' i j)
      (β (i + 1) (j + 1) ++ β (i + 1) (j + 2) ++ β (i + 2) (j + 1) ++ β (i + 2) (j + 2)) := by
  have two : (2 : ZMod 2) = 0 := rfl
  have sw := fun k l => count_swap (β k l) (β i j)
  have sw' := fun k l => count_swap (β k l) (β' i j)
  simp only [count_append_left, count_append_right]
  fin_cases i <;> fin_cases j <;>
  · simp [crossings, pairs, Fin.sum_univ_three] at same sw sw' ⊢
    simp [same]
    try simp only [sw, sw']
    ring_nf
    simp [two]

/-- Step 3. If two drawings differ only in one path, the numbers have the same parity. -/
lemma change {D : Set Plane} (gen : General D) (sub : ∀ i j, K i j ⊆ D)
    (disj : ∀ i j k l, i ≠ k → j ≠ l → Disjoint (K i j) (K k l))
    (hβ : Drawing a b K β) (hβ' : Drawing a b K β') (i j : Fin 3)
    (same : ∀ k l, (k, l) ≠ (i, j) → β' k l = β k l) : crossings β = crossings β' := by
  have i1 : i ≠ i + 1 := by clear same; revert i; decide
  have i2 : i ≠ i + 2 := by clear same; revert i; decide
  have j1 : j ≠ j + 1 := by clear same; revert j; decide
  have j2 : j ≠ j + 2 := by clear same; revert j; decide
  have h : count (β i j ++ β' i j)
      (β (i + 1) (j + 1) ++ β (i + 1) (j + 2) ++ β (i + 2) (j + 1) ++ β (i + 2) (j + 2)) = 0 := by
    have left : ∀ s ∈ β i j ++ β' i j, s.1 ∈ K i j ∧ s.2 ∈ K i j := by
      intro s hs
      exact (List.mem_append.1 hs).elim (hβ.corners i j s) (hβ'.corners i j s)
    have right : ∀ t ∈ β (i + 1) (j + 1) ++ β (i + 1) (j + 2) ++ β (i + 2) (j + 1) ++
        β (i + 2) (j + 2), ∃ k l, i ≠ k ∧ j ≠ l ∧ t.1 ∈ K k l ∧ t.2 ∈ K k l := by
      intro t ht
      simp only [List.mem_append] at ht
      rcases ht with ((ht | ht) | ht) | ht
      · exact ⟨_, _, i1, j1, hβ.corners _ _ t ht⟩
      · exact ⟨_, _, i1, j2, hβ.corners _ _ t ht⟩
      · exact ⟨_, _, i2, j1, hβ.corners _ _ t ht⟩
      · exact ⟨_, _, i2, j2, hβ.corners _ _ t ht⟩
    refine even_routes gen (fun s hs => ⟨sub _ _ (left s hs).1, sub _ _ (left s hs).2⟩)
      (fun t ht => ?_) (fun s hs t ht => ?_) (fun g => ?_) fun g => ?_
    · obtain ⟨k, l, -, -, h⟩ := right t ht
      exact ⟨sub _ _ h.1, sub _ _ h.2⟩
    · obtain ⟨k, l, ik, jl, h⟩ := right t ht
      have d {p q} (hp : p ∈ K i j) (hq : q ∈ K k l) : q ≠ p :=
        (disjoint_left.1 (disj i j k l ik jl) hp <| · ▸ hq)
      have m := left s hs
      exact ⟨d m.1 h.1, d m.2 h.1, d m.1 h.2, d m.2 h.2⟩
    · rw [ends_append, hβ.path, hβ'.path, twice]
    · simp only [ends_append, hβ.path]
      linear_combination twice (g (a (i + 1)) + g (a (i + 2)) + g (b (j + 1)) + g (b (j + 2)))
  rw [← change_sum i j same] at h
  linear_combination h - twice (crossings β')

/-- Replacing one path after the other. -/
lemma change_all {D : Set Plane} (gen : General D) (sub : ∀ i j, K i j ⊆ D)
    (disj : ∀ i j k l, i ≠ k → j ≠ l → Disjoint (K i j) (K k l))
    (hβ : Drawing a b K β) (hβ' : Drawing a b K β') : crossings β = crossings β' := by
  classical
  let stage (T : Finset (Fin 3 × Fin 3)) i j := if (i, j) ∈ T then β' i j else β i j
  have dr (T) : Drawing a b K (stage T) := by
    constructor <;> intro i j <;> by_cases h : (i, j) ∈ T <;> simp only [stage, h, ite_true, ite_false]
    exacts [hβ'.corners i j, hβ.corners i j, hβ'.path i j, hβ.path i j]
  have ind (T) : crossings β = crossings (stage T) := by
    induction T using Finset.induction_on with
    | empty => simp [stage]
    | insert p T hp ih =>
      rw [ih]
      refine change gen sub disj (dr _) (dr _) p.1 p.2 fun k l h => ?_
      have : (k, l) ∈ insert p T ↔ (k, l) ∈ T := by simp [Finset.mem_insert, h]
      simp only [stage, this]
  simpa [stage] using ind Finset.univ
end Change

/-! Step 1. Polygonal paths near the given paths. -/

/-- The new points: one for each house, one for each well, and `N` for each path. -/
abbrev Index (N : ℕ) := Fin 3 ⊕ Fin 3 ⊕ (Fin 3 × Fin 3 × Fin N)

/-- The `m`-th corner of the new path from the house `i` to the well `j`. -/
def index {N : ℕ} (i j : Fin 3) (m : ℕ) : Index N :=
  if m = 0 then .inl i else if h : m < N then .inr (.inr (i, j, ⟨m, h⟩)) else .inr (.inl j)

/-- The polygonal path with the corners `v 0, …, v N`. -/
def polygon (v : ℕ → Plane) (N : ℕ) : List (Plane × Plane) :=
  (List.range N).map fun m => (v m, v (m + 1))

lemma ends_polygon (g v N) : ends g (polygon v N) = g (v 0) + g (v N) := by
  induction N with
  | zero => simp [ends, polygon, twice]
  | succ N ih =>
    have : polygon v (N + 1) = polygon v N ++ [(v N, v (N + 1))] := by
      simp [polygon, List.range_succ]
    rw [this, ends_append, ih]
    simp only [ends, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linear_combination twice (g (v N))

lemma min_pos {ι : Type*} [Finite ι] [Nonempty ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ d > 0, P i d) (mono : ∀ i d d', 0 < d' → d' ≤ d → P i d → P i d') :
    ∃ d > 0, ∀ i, P i d := by
  choose d hd hP using h
  obtain ⟨i, hi⟩ := Finite.exists_min d
  exact ⟨d i, hd i, fun j => mono j _ _ (hd i) (hi j) (hP j)⟩

variable {a b : Fin 3 → Plane}

/-- Independent paths that are disjoint have a positive distance. -/
lemma distance (γ : ∀ i j, Path (a i) (b j))
    (dis : ∀ i j k l, i ≠ k → j ≠ l → ∀ s t, γ i j s ≠ γ k l t) :
    ∃ δ > 0, ∀ i j k l, i ≠ k → j ≠ l → ∀ s t, 4 * δ < dist (γ i j s) (γ k l t) := by
  obtain ⟨δ, h0, h⟩ := min_pos (ι := Fin 3 × Fin 3 × Fin 3 × Fin 3)
    (P := fun q δ => q.1 ≠ q.2.2.1 → q.2.1 ≠ q.2.2.2 →
      ∀ s t, 4 * δ < dist (γ q.1 q.2.1 s) (γ q.2.2.1 q.2.2.2 t)) (by
      rintro ⟨i, j, k, l⟩
      by_cases h : i ≠ k ∧ j ≠ l
      · have cont : Continuous fun p : unitInterval × unitInterval =>
          dist (γ i j p.1) (γ k l p.2) := by fun_prop
        obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty cont.continuousOn
        have pos := dist_pos.2 (dis i j k l h.1 h.2 p.1 p.2)
        refine ⟨dist (γ i j p.1) (γ k l p.2) / 5, by positivity, fun _ _ s t => ?_⟩
        have : dist (γ i j p.1) (γ k l p.2) ≤ dist (γ i j s) (γ k l t) := hp (mem_univ (s, t))
        linarith
      · exact ⟨1, one_pos, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩)
    (fun q d d' _ le h h1 h2 s t => by have := h h1 h2 s t; linarith)
  exact ⟨δ, h0, fun i j k l => h (i, j, k, l)⟩

/-- The parameters `m / N` that divide the interval into `N` equal parts. -/
noncomputable def time (N m : ℕ) : unitInterval := projIcc 0 1 zero_le_one ((m : ℝ) / N)

/-- A division so fine that every path moves by less than `δ` between consecutive parameters. -/
lemma division (γ : ∀ i j, Path (a i) (b j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N > 0, ∀ i j m, dist (γ i j (time N (m + 1))) (γ i j (time N m)) < δ := by
  obtain ⟨η, h0, h⟩ := min_pos (ι := Fin 3 × Fin 3)
    (P := fun q η => ∀ s t, dist s t < η → dist (γ q.1 q.2 s) (γ q.1 q.2 t) < δ)
    (fun q => by
      obtain ⟨η, h0, h⟩ := Metric.uniformContinuous_iff.1
        (CompactSpace.uniformContinuous_of_continuous (γ q.1 q.2).continuous) δ hδ
      exact ⟨η, h0, fun _ _ => @h _ _⟩)
    (fun q d d' _ le h s t st => h s t (st.trans_le le))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  refine ⟨n + 1, n.succ_pos, fun i j m => h (i, j) _ _ ?_⟩
  refine lt_of_le_of_lt ?_ hn
  have := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul
    (((m + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) ((m : ℝ) / (n + 1 : ℕ))
  refine this.trans (le_of_eq ?_)
  rw [Real.dist_eq, ← sub_div]
  push_cast
  rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  simp

/-- top.second-proofs.wells.proof. Three houses and three wells: two paths that have neither
a house nor a well in common meet. -/
theorem wells (a b : Fin 3 → ℝ × ℝ) (γ : ∀ i j, Path (a i) (b j)) :
    ∃ i j k l, i ≠ k ∧ j ≠ l ∧ ∃ s t, γ i j s = γ k l t := by
  by_contra! dis
  -- Step 1
  obtain ⟨δ, hδ, far⟩ := distance γ dis
  obtain ⟨N, hN, step⟩ := division γ hδ
  let S : Set Plane := range A ∪ range B
  have SD : S ⊆ range corner := by
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩
  have two : S.Nontrivial := ⟨A 0, .inl ⟨0, rfl⟩, B 0, .inr ⟨0, rfl⟩, fun h => by
    simpa using corner_inj h⟩
  let x : Index N → Plane := Sum.elim a (Sum.elim b fun q => γ q.1 q.2.1 (time N q.2.2))
  obtain ⟨y, near, inj, new, gen⟩ := perturb ((finite_range A).union (finite_range B))
    (fun a ha b hb c hc => hexagon a (SD ha) b (SD hb) c (SD hc)) two x hδ
  let v i j m := y (index i j m)
  have v0 i j : v i j 0 = y (.inl i) := by simp [v, index]
  have vN i j : v i j N = y (.inr (.inl j)) := by simp [v, index, hN.ne']
  have close i j m (hm : m ≤ N) : dist (v i j m) (γ i j (time N m)) < δ := by
    have e : x (index i j m) = γ i j (time N m) := by
      unfold index
      split_ifs with h1 h2
      · subst h1; simp [x, time]
      · rfl
      · obtain rfl : m = N := by omega
        simp [x, time, h1]
    rw [← e]; exact near _
  -- the corners that belong to the path with the indices `i j`
  let K i j : Set Plane := {A i, B j} ∪ y '' {q | q = .inl i ∨ q = .inr (.inl j) ∨
    ∃ m, q = .inr (.inr (i, j, m))}
  have sub i j : K i j ⊆ S ∪ range y := by
    rintro _ ((rfl | rfl) | ⟨q, -, rfl⟩)
    exacts [.inl (.inl ⟨i, rfl⟩), .inl (.inr ⟨j, rfl⟩), .inr ⟨q, rfl⟩]
  have disj i j k l (ik : i ≠ k) (jl : j ≠ l) : Disjoint (K i j) (K k l) := by
    rw [disjoint_left]
    have nA i q : A i ≠ y q := fun h => new q (.inl ⟨i, h⟩)
    have nB j q : B j ≠ y q := fun h => new q (.inr ⟨j, h⟩)
    rintro _ ((rfl | rfl) | ⟨q, hq, rfl⟩) ((h | h) | ⟨q', hq', h⟩)
    · have := corner_inj h; exact ik (Fin.ext (by omega))
    · have := corner_inj h; omega
    · exact nA _ _ h.symm
    · have := corner_inj h; omega
    · have := corner_inj h; exact jl (Fin.ext (by omega))
    · exact nB _ _ h.symm
    · exact nA _ _ h.symm
    · exact nB _ _ h.symm
    · obtain rfl := inj h
      rcases hq with rfl | rfl | ⟨m, rfl⟩ <;> rcases hq' with h | h | ⟨m', h⟩ <;>
        simp_all
  have vK i j m : v i j m ∈ K i j := by
    refine .inr ⟨_, ?_, rfl⟩
    unfold index
    split_ifs with h1 h2
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have hα : Drawing (fun i => y (.inl i)) (fun j => y (.inr (.inl j))) K
      fun i j => polygon (v i j) N := by
    refine ⟨fun i j s hs => ?_, fun i j g => by rw [ends_polygon, v0, vN]⟩
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨vK i j m, vK i j (m + 1)⟩
  -- every point of a new side is near the old path
  have tube i j s (hs : s ∈ polygon (v i j) N) : ∃ t, segment ℝ s.1 s.2 ⊆
      Metric.ball (γ i j t) (2 * δ) := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hs
    replace hm := List.mem_range.1 hm
    refine ⟨time N m, (convex_ball _ _).segment_subset ?_ ?_⟩
    · have h1 := close i j m hm.le
      exact Metric.mem_ball.2 (by linarith)
    · have h1 := close i j (m + 1) hm
      have h2 := step i j m
      exact Metric.mem_ball.2 (by
        linarith [dist_triangle (v i j (m + 1)) (γ i j (time N (m + 1))) (γ i j (time N m))])
  have zero : crossings (fun i j => polygon (v i j) N) = 0 := by
    unfold crossings pairs
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h
    swap
    · rfl
    refine List.sum_eq_zero fun c hc => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
    refine List.sum_eq_zero fun c hc => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
    refine bit_false ?_
    rintro ⟨-, -, p, hp, hq⟩
    obtain ⟨s', hs'⟩ := tube i j s hs
    obtain ⟨t', ht'⟩ := tube k l t ht
    have h1 := far i j k l h.1.ne h.2 s' t'
    have h2 := Metric.mem_ball'.1 (hs' hp)
    have h3 := Metric.mem_ball.1 (ht' hq)
    linarith [dist_triangle (γ i j s') p (γ k l t')]
  -- Step 2
  have hβ : Drawing (fun i => y (.inl i)) (fun j => y (.inr (.inl j))) K
      fun i j => [(y (.inl i), A i), (A i, B j), (B j, y (.inr (.inl j)))] := by
    refine ⟨fun i j s hs => ?_, fun i j g => ?_⟩
    · have h1 : y (.inl i) ∈ K i j := .inr ⟨_, .inl rfl, rfl⟩
      have h2 : y (.inr (.inl j)) ∈ K i j := .inr ⟨_, .inr (.inl rfl), rfl⟩
      have h3 : A i ∈ K i j := .inl (.inl rfl)
      have h4 : B j ∈ K i j := .inl (.inr rfl)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      exacts [⟨h1, h3⟩, ⟨h3, h4⟩, ⟨h4, h2⟩]
    · simp only [ends, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linear_combination twice (g (A i)) + twice (g (B j))
  -- Step 4
  have h := change_all gen sub disj hβ hα
  rw [odd_drawing, zero] at h
  exact one_ne_zero h

/-- The same statement for paths in the complex plane. -/
theorem wells_complex (a b : Fin 3 → ℂ) (γ : ∀ i j, Path (a i) (b j)) :
    ∃ i j k l, i ≠ k ∧ j ≠ l ∧ ∃ s t, γ i j s = γ k l t := by
  obtain ⟨i, j, k, l, h1, h2, s, t, h⟩ := wells _ _ fun i j =>
    (γ i j).map Complex.equivRealProdCLM.continuous
  exact ⟨i, j, k, l, h1, h2, s, t, Complex.equivRealProdCLM.injective h⟩

/-- top.second-proofs.wells.proof, with the sentence on the graph `K₃,₃`: there is no drawing in
which any two edges have at most a common house or a common well in common. -/
theorem certificate :
    (∀ (a b : Fin 3 → ℝ × ℝ) (γ : ∀ i j, Path (a i) (b j)),
      ∃ i j k l, i ≠ k ∧ j ≠ l ∧ ∃ s t, γ i j s = γ k l t) ∧
    ¬ ∃ (a b : Fin 3 → ℝ × ℝ) (γ : ∀ i j, Path (a i) (b j)), ∀ i j k l, (i, j) ≠ (k, l) →
      ∀ s t, γ i j s = γ k l t → (i = k ∧ γ i j s = a i) ∨ (j = l ∧ γ i j s = b j) := by
  refine ⟨wells, ?_⟩
  rintro ⟨a, b, γ, h⟩
  obtain ⟨i, j, k, l, ik, jl, s, t, e⟩ := wells a b γ
  rcases h i j k l (fun h => ik (congrArg Prod.fst h)) s t e with h | h
  exacts [ik h.1, jl h.1]

end Arche.Lessons.SecondProofs.Wells
