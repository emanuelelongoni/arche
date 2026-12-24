import Arche.Lessons.NetworkFlows.MaxFlow

/-!
# Shortest augmenting paths end soon (comb.flows.edmonds-karp.proof)
-/

namespace Arche.Lessons.NetworkFlows.EdmondsKarp
open Finset
open Arche.Lessons.Matchings.Flow (net Feasible)
open Arche.Lessons.NetworkFlows.Network

section Distance
variable {V : Type*} {E : V → V → Prop} {s x y : V}

/-- The smallest number of steps in the relation `E` that lead from `s` to `y`, or infinity. -/
noncomputable def dist (E : V → V → Prop) (s y : V) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ x, Walk E s y n x), (n : ℕ∞)

lemma dist_le {n : ℕ} {z : ℕ → V} (w : Walk E s y n z) : dist E s y ≤ n := iInf₂_le n ⟨z, w⟩

lemma dist_walk {n : ℕ} (h : dist E s y = n) : ∃ z, Walk E s y n z := by
  by_contra no
  have : ((n + 1 : ℕ) : ℕ∞) ≤ dist E s y := le_iInf₂ fun m hm => by
    obtain ⟨z, w⟩ := hm
    have a : (n : ℕ∞) ≤ m := h ▸ dist_le w
    have a : n ≤ m := by exact_mod_cast a
    have : m ≠ n := by rintro rfl; exact no ⟨z, w⟩
    exact_mod_cast (show n + 1 ≤ m by omega)
  rw [h] at this
  have : n + 1 ≤ n := by exact_mod_cast this
  omega

lemma dist_step (e : E x y) : dist E s y ≤ dist E s x + 1 := by
  cases h : dist E s x with
  | top => simp
  | coe n =>
    obtain ⟨z, w⟩ := dist_walk h
    exact_mod_cast dist_le (w.snoc e)

end Distance

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {c f g : V → V → ℝ}
variable {k : ℕ} {x : ℕ → V} {d : ℝ}

/-- One round of the process: a shortest augmenting path is chosen, and the largest possible amount
is sent along it. -/
structure Step (c : V → V → ℝ) (s t : V) (f g : V → V → ℝ) (k : ℕ) (x : ℕ → V) (d : ℝ) : Prop where
  path : Augmenting c f s t k x
  shortest : ∀ k' x', Augmenting c f s t k' x' → k ≤ k'
  largest : Largest c f k x d
  result : g = send f x d k

omit [Fintype V] in
/-- The points of a shortest path have the distances 0, 1, 2, …. -/
lemma Step.dist_eq (h : Step c s t f g k x d) {i : ℕ} (hi : i ≤ k) :
    dist (Open c f) s (x i) = i := by
  apply le_antisymm
  · exact dist_le ⟨h.path.1.1, rfl, fun j hj => h.path.1.2.2 j (by omega)⟩
  · refine le_iInf₂ fun m hm => ?_
    obtain ⟨z, z0, zm, hz⟩ := hm
    by_contra lt
    have lt : m < i := by
      have := not_le.mp lt
      exact_mod_cast this
    have w : Walk (Open c f) s t (m + (k - i)) fun j => if j ≤ m then z j else x (j - m + i) := by
      refine ⟨by simp [z0], ?_, fun j hj => ?_⟩
      · dsimp only
        split_ifs with a
        · have e : i = k := by omega
          rw [show m + (k - i) = m by omega, zm, e, h.path.1.2.1]
        · rw [show m + (k - i) - m + i = k by omega, h.path.1.2.1]
      · dsimp only
        rcases lt_trichotomy j m with a | rfl | a
        · rw [ite_eq_left a.le, ite_eq_left (by omega)]
          exact hz j a
        · rw [ite_eq_left le_rfl, ite_eq_right (by omega), zm,
            show j + 1 - j + i = i + 1 by omega]
          exact h.path.1.2.2 i (by omega)
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            show j + 1 - m + i = j - m + i + 1 by omega]
          exact h.path.1.2.2 _ (by omega)
    obtain ⟨m', hm', z', hz'⟩ := simple w
    have := h.shortest m' z' hz'
    omega

omit [Fintype V] in
/-- The room grows only if the path contains the opposite step. -/
lemma Step.room_grows (h : Step c s t f g k x d) (h0 : 0 ≤ d) {a b : V}
    (gr : room c f a b < room c g a b) : ∃ m < k, b = x m ∧ a = x (m + 1) := by
  by_contra no
  rw [h.result, send_room c f d h.path.2, ite_eq_right no] at gr
  split_ifs at gr <;> linarith

omit [Fintype V] in
/-- Step 1. Distances do not fall. -/
lemma Step.mono (ne : s ≠ t) (h : Step c s t f g k x d) (y : V) :
    dist (Open c f) s y ≤ dist (Open c g) s y := by
  have one : ∀ a b, Open c g a b → dist (Open c f) s b ≤ dist (Open c f) s a + 1 := by
    intro a b o
    by_cases p : 0 < room c f a b
    · exact dist_step ⟨o.1, p⟩
    · obtain ⟨m, hm, rfl, rfl⟩ := h.room_grows (h.largest.pos ne h.path).le
        (lt_of_le_of_lt (not_lt.mp p) o.2)
      rw [h.dist_eq hm.le, h.dist_eq (Nat.succ_le_of_lt hm)]
      exact_mod_cast (show m ≤ m + 1 + 1 by omega)
  refine le_iInf₂ fun n hn => ?_
  obtain ⟨z, z0, zn, hz⟩ := hn
  have along : ∀ i ≤ n, dist (Open c f) s (z i) ≤ i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [z0]
      exact dist_le (z := fun _ => s) ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ i ih =>
      intro hi
      calc _ ≤ dist (Open c f) s (z i) + 1 := one _ _ (hz i (by omega))
        _ ≤ (i : ℕ∞) + 1 := by gcongr; exact ih (by omega)
        _ = _ := by push_cast; rfl
  exact zn ▸ along n le_rfl

omit [Fintype V] in
/-- In each round some step of the path has no room afterwards. -/
lemma Step.used_up (ne : s ≠ t) (h : Step c s t f g k x d) :
    ∃ i < k, room c g (x i) (x (i + 1)) = 0 := by
  obtain ⟨i, hi, e⟩ := h.largest.attained ne h.path
  refine ⟨i, hi, ?_⟩
  rw [h.result, send_room c f d h.path.2, ite_eq_left ⟨i, hi, rfl, rfl⟩, ite_eq_right, e]
  · ring
  · rintro ⟨m, hm, a, b⟩
    have := h.path.2 (show i + 1 ∈ Set.Iic k by simp; omega) (show m ∈ Set.Iic k by simp; omega) a
    have := h.path.2 (show i ∈ Set.Iic k by simp; omega) (show m + 1 ∈ Set.Iic k by simp; omega) b
    omega

/-- A path has at most as many points as `V`. -/
lemma Step.short (h : Step c s t f g k x d) : k + 1 ≤ Fintype.card V := by
  have := card_le_card_of_injOn x (s := range (k + 1)) (t := univ) (fun _ _ => mem_univ _)
    (h.path.2.mono fun i hi => by
      have := mem_range.mp (mem_coe.mp hi)
      simp
      omega)
  simpa using this

/-- Numbers between 0 and `n - 2` that grow by at least 2 each time are at most `n / 2` many. -/
lemma few {n : ℕ} (I : Finset ℕ) (J : ℕ → ℕ) (hJ : ∀ i ∈ I, J i + 2 ≤ n)
    (grow : ∀ i ∈ I, ∀ j ∈ I, i < j → J i + 2 ≤ J j) : #I ≤ n / 2 := by
  have := card_le_card_of_injOn (s := I) (t := range (n / 2)) (fun i => J i / 2)
    (fun i hi => by
      have := hJ i hi
      simp only [coe_range, Set.mem_Iio]
      omega)
    (fun i hi j hj e => by
      dsimp only at e
      by_contra ne
      rcases lt_or_gt_of_ne ne with l | l
      · have := grow i hi j hj l
        omega
      · have := grow j hj i hi l
        omega)
  simpa using this

section Process
variable {N : ℕ} {F : ℕ → V → V → ℝ} {K : ℕ → ℕ} {X : ℕ → ℕ → V} {D : ℕ → ℝ}

omit [Fintype V] in
lemma mono_run (ne : s ≠ t) (h : ∀ i < N, Step c s t (F i) (F (i + 1)) (K i) (X i) (D i)) (y : V)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    dist (Open c (F i)) s y ≤ dist (Open c (F j)) s y := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans ((h j (by omega)).mono ne y)

/-- Every function in the process is a flow. -/
lemma feasible_run (ne : s ≠ t)
    (h : ∀ i < N, Step c s t (F i) (F (i + 1)) (K i) (X i) (D i)) (h0 : Feasible s t c (F 0))
    {i : ℕ} (hi : i ≤ N) : Feasible s t c (F i) := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    have st := h i hi
    exact st.result ▸ (send_flow ne (ih (by omega)) st.path st.largest.1.1 st.largest.1.2).1

omit [Fintype V] in
/-- Step 2, the growth: if the step from `a` to `b` is used up in round `i` and is used again in the
later round `j`, then the distance of `a` has grown by at least 2. -/
lemma grows (ne : s ≠ t) (h : ∀ i < N, Step c s t (F i) (F (i + 1)) (K i) (X i) (D i)) {a b : V}
    {i j p q : ℕ} (hij : i < j) (hj : j < N) (hp : p < K i) (hq : q < K j)
    (hb : X i (p + 1) = b) (ha' : X j q = a) (hb' : X j (q + 1) = b)
    (up : room c (F (i + 1)) a b = 0) : p + 2 ≤ q := by
  have between : ∃ l, i < l ∧ l < j ∧ ∃ m < K l, b = X l m ∧ a = X l (m + 1) := by
    by_contra no
    have zero : ∀ l, i + 1 ≤ l → l ≤ j → room c (F l) a b ≤ 0 := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => exact fun _ => up.le
      | succ l hl ih =>
        intro lj
        refine le_trans (not_lt.mp fun gr => no ⟨l, by omega, by omega, ?_⟩) (ih (by omega))
        have st := h l (by omega)
        exact st.room_grows (st.largest.pos ne st.path).le gr
    have := ((h j hj).path.1.2.2 q hq).2
    rw [ha', hb'] at this
    exact absurd (zero j hij le_rfl) (not_le.mpr this)
  obtain ⟨l, il, lj, m, hm, bm, am⟩ := between
  have hl := h l (by omega)
  have b1 : dist (Open c (F i)) s b = (p + 1 : ℕ) := hb ▸ (h i (by omega)).dist_eq hp
  have b2 : dist (Open c (F l)) s b = m := by
    rw [bm]
    exact hl.dist_eq hm.le
  have a2 : dist (Open c (F l)) s a = (m + 1 : ℕ) := by
    rw [am]
    exact hl.dist_eq hm
  have a3 : dist (Open c (F j)) s a = q := ha' ▸ (h j hj).dist_eq hq.le
  have m1 := mono_run ne h b il.le (by omega)
  have m2 := mono_run ne h a lj.le hj.le
  rw [b1, b2] at m1
  rw [a2, a3] at m2
  have m1 : p + 1 ≤ m := by exact_mod_cast m1
  have m2 : m + 1 ≤ q := by exact_mod_cast m2
  omega

/-- Steps 2 and 3: at most `n m` rounds. -/
lemma rounds (ne : s ≠ t) (h0 : Feasible s t c (F 0))
    (h : ∀ i < N, Step c s t (F i) (F (i + 1)) (K i) (X i) (D i)) :
    N ≤ Fintype.card V * #(univ.filter fun e : V × V => 0 < c e.1 e.2) := by
  have ex : ∀ i, ∃ p, i < N → p < K i ∧ room c (F (i + 1)) (X i p) (X i (p + 1)) = 0 := by
    intro i
    by_cases hi : i < N
    · obtain ⟨p, a, b⟩ := (h i hi).used_up ne
      exact ⟨p, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun a => absurd a hi⟩
  choose J hJ using ex
  let Q := univ.filter fun e : V × V => 0 < c e.1 e.2
  let P := univ.filter fun e : V × V => 0 < c e.1 e.2 + c e.2 e.1
  have hP : #P ≤ 2 * #Q := by
    let Q' : Finset (V × V) := Q.image Prod.swap
    have sub : P ⊆ Q ∪ Q' := by
      rintro ⟨a, b⟩ m
      have m := (mem_filter.mp m).2
      by_cases p : 0 < c a b
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, p⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩)
        dsimp only at m ⊢
        linarith
    calc #P ≤ #Q + #Q' := (card_le_card sub).trans (card_union_le _ _)
      _ ≤ #Q + #Q := Nat.add_le_add_left card_image_le _
      _ = _ := by ring
  -- the pair that is used up in round `i`
  let e : ℕ → V × V := fun i => (X i (J i), X i (J i + 1))
  have into : ∀ i ∈ range N, e i ∈ P := by
    intro i hi
    have hi := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [e]
    have st := h i hi
    rw [← room_add c (F i)]
    have pos := (st.path.1.2.2 _ (hJ i hi).1).2
    have := room_nonneg (feasible_run ne h h0 hi.le).1 (X i (J i + 1)) (X i (J i))
    linarith
  have fibre : ∀ b ∈ P, #{i ∈ range N | e i = b} ≤ Fintype.card V / 2 := by
    rintro ⟨a, b⟩ -
    refine few _ J (fun i hi => ?_) (fun i hi j hj hij => ?_)
    · have hi := mem_range.mp (mem_filter.mp hi).1
      have := (h i hi).short
      have := (hJ i hi).1
      omega
    · obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨hj, ej⟩ := mem_filter.mp hj
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      obtain ⟨a1, b1⟩ := Prod.mk.inj ei
      obtain ⟨a2, b2⟩ := Prod.mk.inj ej
      exact grows ne h hij hj (hJ i hi).1 (hJ j hj).1 b1 a2 b2 (a1 ▸ b1 ▸ (hJ i hi).2)
  calc N = #(range N) := (card_range N).symm
    _ ≤ Fintype.card V / 2 * #P := card_le_mul_card_image_of_maps_to (f := e) into _ fibre
    _ ≤ Fintype.card V / 2 * (2 * #Q) := by gcongr
    _ = Fintype.card V / 2 * 2 * #Q := by ring
    _ ≤ _ := by gcongr; exact Nat.div_mul_le_self _ 2

end Process

/-- A run of the process with `N` rounds that begins with the flow `f`. -/
def Run (c : V → V → ℝ) (s t : V) (f : V → V → ℝ) (N : ℕ) (F : ℕ → V → V → ℝ) :=
  F 0 = f ∧ ∀ i < N, ∃ k x d, Step c s t (F i) (F (i + 1)) k x d

/-- comb.flows.edmonds-karp.proof. Let the process begin with any flow. Each run has at most `n m`
rounds. As long as there is an augmenting path, a further round is possible; when there is none, the
flow has the largest value. So the process ends, after at most `n m` rounds, with a largest flow. -/
theorem certificate (ne : s ≠ t) (hf : Feasible s t c f) :
    let m := #(univ.filter fun e : V × V => 0 < c e.1 e.2)
    (∀ N F, Run c s t f N F → N ≤ Fintype.card V * m) ∧
    (∀ N F, Run c s t f N F → (∃ k x, Augmenting c (F N) s t k x) →
      ∃ g k x d, Step c s t (F N) g k x d) ∧
    (∀ N F, Run c s t f N F → (¬ ∃ k x, Augmenting c (F N) s t k x) →
      Feasible s t c (F N) ∧ ∀ g, Feasible s t c g → net g s ≤ net (F N) s) ∧
    ∃ N F, Run c s t f N F ∧ N ≤ Fintype.card V * m ∧
      Feasible s t c (F N) ∧ ∀ g, Feasible s t c g → net g s ≤ net (F N) s := by
  intro m
  have : Nonempty V := ⟨s⟩
  have bound : ∀ N F, Run c s t f N F → N ≤ Fintype.card V * m := by
    rintro N F ⟨h0, h⟩
    choose! K X D h using h
    exact rounds ne (h0 ▸ hf) h
  have further : ∀ g, (∃ k x, Augmenting c g s t k x) → ∃ g' k x d, Step c s t g g' k x d := by
    classical
    intro g h
    obtain ⟨x, hx⟩ := Nat.find_spec h
    obtain ⟨d, hd, -⟩ := exists_largest ne hx
    exact ⟨_, _, x, d, hx, fun k' x' h' => Nat.find_min' h ⟨x', h'⟩, hd, rfl⟩
  have finish : ∀ N F, Run c s t f N F → (¬ ∃ k x, Augmenting c (F N) s t k x) →
      Feasible s t c (F N) ∧ ∀ g, Feasible s t c g → net g s ≤ net (F N) s := by
    rintro N F ⟨h0, h⟩ no
    choose! K X D h using h
    have feas := feasible_run ne h (h0 ▸ hf) le_rfl
    exact ⟨feas, ((MaxFlow.criterion ne feas).out 2 1).mp no⟩
  refine ⟨bound, fun N F _ => further (F N), finish, ?_⟩
  by_contra no
  have long : ∀ N, ∃ F, Run c s t f N F := by
    intro N
    induction N with
    | zero => exact ⟨fun _ => f, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ N ih =>
      obtain ⟨F, r⟩ := ih
      by_cases a : ∃ k x, Augmenting c (F N) s t k x
      · obtain ⟨g, k, x, d, st⟩ := further _ a
        refine ⟨fun i => if i ≤ N then F i else g, by simp [r.1], fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with b | rfl
        · simpa [b.le, Nat.succ_le_of_lt b] using r.2 i b
        · exact ⟨k, x, d, by simpa using st⟩
      · exact absurd ⟨N, F, r, bound N F r, finish N F r a⟩ no
  obtain ⟨F, r⟩ := long (Fintype.card V * m + 1)
  have := bound _ F r
  omega

end Arche.Lessons.NetworkFlows.EdmondsKarp
