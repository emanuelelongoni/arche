import Mathlib
import Arche.Lessons.Mixing.PathCoupling
import Arche.Lessons.Positive.Balance

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.PathCoupling
noncomputable section
namespace Arche.Lessons.Mixing.Colourings
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
variable {q : ℕ}

/-- All colourings of the vertices with `q` colours, proper or not. -/
abbrev Col (V : Type) (q : ℕ) := V → Fin q

/-- Neighbours have different colours. -/
def Proper (x : Col V q) : Prop := ∀ u w, H.Adj u w → x u ≠ x w

/-- A neighbour of `u` has the colour `c`. -/
def Blocked (x : Col V q) (u : V) (c : Fin q) : Prop := ∃ w, H.Adj u w ∧ x w = c

instance (x : Col V q) : Decidable (Proper H x) := by unfold Proper; infer_instance
instance (x : Col V q) (u : V) (c : Fin q) : Decidable (Blocked H x u c) := by
  unfold Blocked; infer_instance

/-- One step for the choice `(u, c)`. -/
def recolour (x : Col V q) (p : V × Fin q) : Col V q :=
  if Blocked H x p.1 p.2 then x else Function.update x p.1 p.2

/-- The transition matrix: the part of the pairs (vertex, colour) that lead from `x` to `y`. -/
def glauber (q : ℕ) : Matrix (Col V q) (Col V q) ℝ := fun x y =>
  (#{p : V × Fin q | recolour H x p = y} : ℝ) / (Fintype.card V * q)

/-- The uniform distribution on the proper colourings. -/
def uniform (q : ℕ) : Col V q → ℝ := fun x =>
  if Proper H x then 1 / (#{y : Col V q | Proper H y} : ℝ) else 0

variable {H}

/-! ### Step 1 -/

/-- Colour the vertices one after the other. -/
lemma exists_proper {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) (hq : Δ < q) :
    ∃ x : Col V q, Proper H x := by
  have part (s : Finset V) : ∃ x : Col V q, ∀ u ∈ s, ∀ w ∈ s, H.Adj u w → x u ≠ x w := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | insert a s ha ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨c, hc⟩ : ∃ c, c ∉ (H.neighborFinset a).image x := by
        by_contra! h
        have h1 := card_le_card fun c (_ : c ∈ univ) => h c
        have h2 := (card_image_le (s := H.neighborFinset a) (f := x)).trans
          ((H.card_neighborFinset_eq_degree a).trans_le (hΔ a))
        rw [card_univ, Fintype.card_fin] at h1
        omega
      have free (w : V) (h : H.Adj a w) : x w ≠ c := fun e =>
        hc (mem_image.mpr ⟨w, by simpa using h, e⟩)
      refine ⟨Function.update x a c, fun u hu w hw h => ?_⟩
      by_cases eu : u = a
      · subst eu
        rw [Function.update_self, Function.update_of_ne h.ne']
        exact (free w h).symm
      · by_cases ew : w = a
        · subst ew
          rw [Function.update_self, Function.update_of_ne eu]
          exact free u h.symm
        · rw [Function.update_of_ne eu, Function.update_of_ne ew]
          exact hx u ((mem_insert.mp hu).resolve_left eu) w ((mem_insert.mp hw).resolve_left ew) h
  obtain ⟨x, hx⟩ := part univ
  exact ⟨x, fun u w => hx u (mem_univ u) w (mem_univ w)⟩

lemma recolour_off (x : Col V q) (p : V × Fin q) {w : V} (h : w ≠ p.1) :
    recolour H x p w = x w := by
  unfold recolour; split_ifs
  · rfl
  · exact Function.update_of_ne h _ _

/-- A step from a proper colouring leads to a proper colouring. -/
lemma recolour_proper {x : Col V q} (hx : Proper H x) (p : V × Fin q) :
    Proper H (recolour H x p) := by
  unfold recolour
  split_ifs with b
  · exact hx
  · intro u w h
    by_cases eu : u = p.1
    · subst eu
      rw [Function.update_self, Function.update_of_ne h.ne']
      exact fun e => b ⟨w, h, e.symm⟩
    · by_cases ew : w = p.1
      · subst ew
        rw [Function.update_self, Function.update_of_ne eu]
        exact fun e => b ⟨u, h.symm, e⟩
      · rw [Function.update_of_ne eu, Function.update_of_ne ew]
        exact hx u w h

/-- Between proper colourings that differ only at `v` there is exactly one choice. -/
lemma count_one {x y : Col V q} (hy : Proper H y) (ne : x ≠ y) {v : V}
    (off : ∀ w, w ≠ v → x w = y w) : #{p : V × Fin q | recolour H x p = y} = 1 := by
  rw [card_eq_one]
  refine ⟨(v, y v), ?_⟩
  ext ⟨u, c⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
  constructor
  · intro h
    have huv : u = v := by
      by_contra huv
      apply ne
      funext w
      by_cases hw : w = v
      · rw [← h, recolour_off x (u, c) (w := w) (by rintro rfl; exact huv hw)]
      · exact off w hw
    subst huv
    refine ⟨rfl, ?_⟩
    unfold recolour at h
    split_ifs at h
    · exact absurd h ne
    · rw [← h]; simp
  · rintro ⟨rfl, rfl⟩
    have b : ¬Blocked H x u (y u) := by
      rintro ⟨w, hw, e⟩
      rw [off w hw.ne'] at e
      exact hy u w hw e.symm
    rw [recolour, ite_eq_right b]
    funext w
    by_cases hw : w = u
    · subst hw; simp
    · rw [Function.update_of_ne hw, off w hw]

/-- If they differ at more vertices, no choice leads from one to the other. -/
lemma count_zero {x y : Col V q} (h : ¬∃ v, ∀ w, w ≠ v → x w = y w) :
    #{p : V × Fin q | recolour H x p = y} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro p _ rfl
  exact h ⟨p.1, fun w hw => (recolour_off x p hw).symm⟩

lemma glauber_symm {x y : Col V q} (hx : Proper H x) (hy : Proper H y) :
    glauber H q x y = glauber H q y x := by
  by_cases ne : x = y
  · rw [ne]
  unfold glauber
  by_cases h : ∃ v, ∀ w, w ≠ v → x w = y w
  · obtain ⟨v, off⟩ := h
    rw [count_one hy ne off, count_one hx (Ne.symm ne) fun w hw => (off w hw).symm]
  · rw [count_zero h, count_zero fun ⟨v, off⟩ => h ⟨v, fun w hw => (off w hw).symm⟩]

lemma glauber_leave {x y : Col V q} (hx : Proper H x) (hy : ¬Proper H y) :
    glauber H q x y = 0 := by
  have : #{p : V × Fin q | recolour H x p = y} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro p _ rfl
    exact hy (recolour_proper hx p)
  rw [glauber, this]; simp

lemma glauber_balance (x y : Col V q) :
    uniform H q x * glauber H q x y = uniform H q y * glauber H q y x := by
  by_cases hx : Proper H x <;> by_cases hy : Proper H y
  · simp only [uniform, hx, hy, ite_true, glauber_symm hx hy]
  · simp [uniform, hx, hy, glauber_leave hx hy]
  · simp [uniform, hx, hy, glauber_leave hy hx]
  · simp [uniform, hx, hy]

lemma uniform_mem (ex : ∃ x : Col V q, Proper H x) : uniform H q ∈ simplex (Col V q) := by
  have pos : 0 < #{y : Col V q | Proper H y} :=
    card_pos.mpr (ex.imp fun x h => by simpa using h)
  refine ⟨fun x => by unfold uniform; split_ifs <;> positivity, ?_⟩
  unfold uniform
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div_cancel]
  exact_mod_cast pos.ne'

lemma glauber_chain [Nonempty V] [NeZero q] : Chain (glauber H q) := by
  refine ⟨fun x y => by unfold glauber; positivity, fun x => ?_⟩
  simp only [glauber]
  rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _),
    card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  exact div_self (mul_ne_zero (by simp) this)

/-! ### Step 2 -/

/-- Two functions on the same finite set of choices give a joint distribution. -/
def common {Ω S : Type} [Fintype Ω] [DecidableEq S] (f g : Ω → S) (N : ℝ) (a b : S) : ℝ :=
  (#{o | f o = a ∧ g o = b} : ℝ) / N

lemma common_joint {Ω S : Type} [Fintype Ω] [Fintype S] [DecidableEq S] (f g : Ω → S) {N : ℝ}
    (hN : 0 ≤ N) : Joint (common f g N) (fun a => (#{o | f o = a} : ℝ) / N)
      (fun b => (#{o | g o = b} : ℝ) / N) := by
  refine ⟨fun a b => div_nonneg (Nat.cast_nonneg _) hN, fun a => ?_, fun b => ?_⟩
  · simp only [common]
    rw [← sum_div, ← Nat.cast_sum, card_eq_sum_card_fiberwise (f := g) (t := univ)
      fun _ _ => mem_coe.mpr (mem_univ _)]
    simp_rw [filter_filter]
  · simp only [common]
    rw [← sum_div, ← Nat.cast_sum, card_eq_sum_card_fiberwise (f := f) (t := univ)
      fun _ _ => mem_coe.mpr (mem_univ _)]
    simp_rw [filter_filter, and_comm]

lemma common_mean {Ω S : Type} [Fintype Ω] [Fintype S] [DecidableEq S] (f g : Ω → S) (N : ℝ)
    (ρ : S → S → ℝ) :
    ∑ a, ∑ b, common f g N a b * ρ a b = (∑ o, ρ (f o) (g o)) / N := by
  simp only [common, card_filter, Nat.cast_sum, sum_div, sum_mul]
  rw [(sum_congr rfl fun a _ => sum_comm).trans sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_eq_single (f o), sum_eq_single (g o)]
  · simp; ring
  · intro b _ hb; simp [hb.symm]
  · simp
  · intro a _ ha; simp [ha.symm]
  · simp

/-- The choice for `y`: at a neighbour of `v` the colours `x v` and `y v` are exchanged. -/
def twist (H : SimpleGraph V) [DecidableRel H.Adj] (x y : Col V q) (v : V) (p : V × Fin q) :
    V × Fin q := (p.1, if H.Adj p.1 v then Equiv.swap (x v) (y v) p.2 else p.2)

omit [Fintype V] [DecidableEq V] in
/-- The pair `(u, c')` is uniform too. -/
lemma twist_bijective (x y : Col V q) (v : V) : Function.Bijective (twist H x y v) := by
  apply Function.Involutive.bijective
  rintro ⟨u, c⟩
  by_cases h : H.Adj u v <;> simp [twist, h]

omit [DecidableEq V] in
lemma ham_le {a b : Col V q} (s : Finset V) (h : ∀ w, w ∉ s → a w = b w) :
    hammingDist a b ≤ #s :=
  card_le_card fun w hw => by
    by_contra hs
    exact (mem_filter.mp hw).2 (h w hs)

/-- The cases of step 2: the difference disappears for the free colours at `v`, and it can grow
only for the colour `y v` at a neighbour of `v`. -/
lemma cases_bound {x y : Col V q} {v : V} (off : ∀ w, w ≠ v → x w = y w) (p : V × Fin q) :
    hammingDist (recolour H x p) (recolour H y (twist H x y v p)) +
      (if p.1 = v ∧ ¬Blocked H x v p.2 then 1 else 0) ≤
    1 + if H.Adj p.1 v ∧ p.2 = y v then 1 else 0 := by
  obtain ⟨u, c⟩ := p
  have same (h : ∀ w, w ≠ v → recolour H x (u, c) w = recolour H y (twist H x y v (u, c)) w) :
      hammingDist (recolour H x (u, c)) (recolour H y (twist H x y v (u, c))) ≤ 1 := by
    simpa using ham_le {v} fun w hw => h w (by simpa using hw)
  by_cases huv : u = v
  · subst huv
    have tw : twist H x y u (u, c) = (u, c) := by simp [twist]
    have bl : Blocked H x u c ↔ Blocked H y u c :=
      exists_congr fun w => and_congr_right fun h => by rw [off w h.ne']
    by_cases b : Blocked H x u c
    · have := same fun w hw => by
        rw [tw, recolour_off x (u, c) hw, recolour_off y (u, c) hw, off w hw]
      simpa [b] using this
    · have e : recolour H x (u, c) = recolour H y (u, c) := by
        rw [recolour, recolour, ite_eq_right b, ite_eq_right (mt bl.mpr b)]
        funext w
        by_cases hw : w = u
        · subst hw; simp
        · rw [Function.update_of_ne hw, Function.update_of_ne hw, off w hw]
      rw [tw, e]
      simp [b]
  -- the same decision with the same colour at a vertex other than `v`
  have equalMove (tw : twist H x y v (u, c) = (u, c))
      (bl : Blocked H x u c ↔ Blocked H y u c) :
      hammingDist (recolour H x (u, c)) (recolour H y (twist H x y v (u, c))) ≤ 1 := by
    refine same fun w hw => ?_
    rw [tw]
    by_cases b : Blocked H x u c
    · rw [recolour, recolour, ite_eq_left b, ite_eq_left (bl.mp b), off w hw]
    · rw [recolour, recolour, ite_eq_right b, ite_eq_right (mt bl.mpr b)]
      by_cases hwu : w = u
      · subst hwu; simp
      · rw [Function.update_of_ne hwu, Function.update_of_ne hwu, off w hw]
  by_cases a : H.Adj u v
  · by_cases cy : c = y v
    · have : hammingDist (recolour H x (u, c)) (recolour H y (twist H x y v (u, c))) ≤ 2 := by
        refine (ham_le {v, u} fun w hw => ?_).trans card_le_two
        simp only [mem_insert, mem_singleton, not_or] at hw
        rw [recolour_off x (u, c) hw.2, recolour_off y (twist H x y v (u, c)) hw.2, off w hw.1]
      simpa [huv, a, cy] using this
    · by_cases cx : c = x v
      · have b1 : Blocked H x u c := ⟨v, a, cx.symm⟩
        have b2 : Blocked H y u (twist H x y v (u, c)).2 := ⟨v, a, by simp [twist, a, cx]⟩
        have := same fun w hw => by
          rw [recolour, recolour, ite_eq_left b1]
          change x w = (if Blocked H y u (twist H x y v (u, c)).2 then y else _) w
          rw [ite_eq_left b2, off w hw]
        simpa [huv, a, cy] using this
      · have := equalMove (by simp [twist, Equiv.swap_apply_of_ne_of_ne cx cy])
          (exists_congr fun w => and_congr_right fun _ => by
            by_cases hw : w = v
            · subst hw; exact iff_of_false (Ne.symm cx) (Ne.symm cy)
            · rw [off w hw])
        simpa [huv, a, cy] using this
  · have := equalMove (by simp [twist, a])
      (exists_congr fun w => and_congr_right fun h => by
        rw [off w (by rintro rfl; exact a h)])
    simpa [huv, a] using this

/-- The sum over all choices. -/
lemma total_bound {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) {x y : Col V q} {v : V}
    (off : ∀ w, w ≠ v → x w = y w) :
    ∑ p, hammingDist (recolour H x p) (recolour H y (twist H x y v p)) + q ≤
      Fintype.card V * q + 2 * Δ := by
  have h := sum_le_sum fun p (_ : p ∈ (univ : Finset (V × Fin q))) => cases_bound (H := H) off p
  rw [sum_add_distrib, sum_add_distrib] at h
  have one : ∑ _p : V × Fin q, 1 = Fintype.card V * q := by simp
  have gain : ∑ p : V × Fin q, (if p.1 = v ∧ ¬Blocked H x v p.2 then 1 else 0) =
      #{c | ¬Blocked H x v c} := by
    rw [Fintype.sum_prod_type, sum_eq_single v]
    · simp [card_filter]
    · intro u _ hu; simp [hu]
    · simp
  have loss : ∑ p : V × Fin q, (if H.Adj p.1 v ∧ p.2 = y v then 1 else 0) = H.degree v := by
    rw [Fintype.sum_prod_type, ← H.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, card_filter]
    exact sum_congr rfl fun u _ => by by_cases a : H.Adj u v <;> simp [a, H.adj_comm v u]
  have few : #{c | Blocked H x v c} ≤ Δ := by
    refine le_trans (card_le_card (t := (H.neighborFinset v).image x) fun c hc => ?_)
      (card_image_le.trans ((H.card_neighborFinset_eq_degree v).trans_le (hΔ v)))
    obtain ⟨w, hw, e⟩ := (mem_filter.mp hc).2
    exact mem_image.mpr ⟨w, by simpa using hw, e⟩
  have all := card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
    (fun c => Blocked H x v c)
  rw [card_univ, Fintype.card_fin] at all
  rw [one, gain, loss] at h
  have := hΔ v
  omega

/-- Step 2: colourings that differ at one vertex have a joint distribution with the mean
number of differences at most `1 - (q - 2Δ)/(nq)`. -/
lemma oneVertex [Nonempty V] [NeZero q] {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ) {x y : Col V q}
    {v : V} (off : ∀ w, w ≠ v → x w = y w) :
    ∃ w, Joint w (glauber H q x) (glauber H q y) ∧
      ∑ a, ∑ b, w a b * hammingDist a b ≤
        1 - ((q : ℝ) - 2 * Δ) / (Fintype.card V * q) := by
  have pos : (0 : ℝ) < Fintype.card V * q :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos q))
  have joint := common_joint (recolour H x) (fun p => recolour H y (twist H x y v p)) pos.le
  have second (b : Col V q) : #{p | recolour H y (twist H x y v p) = b} =
      #{p | recolour H y p = b} :=
    card_bijective _ (twist_bijective (H := H) x y v) fun p => by
      rw [mem_filter, mem_filter]; simp only [mem_univ, true_and]
  simp only [second] at joint
  refine ⟨_, joint, ?_⟩
  rw [common_mean, div_le_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', one_mul]
  have : ((∑ p, hammingDist (recolour H x p) (recolour H y (twist H x y v p)) + q : ℕ) : ℝ) ≤
      ((Fintype.card V * q + 2 * Δ : ℕ) : ℝ) := Nat.cast_le.mpr (total_bound hΔ off)
  push_cast at this
  linarith

/-! ### Step 3 -/

/-- Colourings are joined if they differ at exactly one vertex. -/
def single (V : Type) [Fintype V] (q : ℕ) : SimpleGraph (Col V q) where
  Adj a b := hammingDist a b = 1
  symm := ⟨fun a b h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun a h => by simp at h⟩

/-- The colours can be changed one after the other. -/
lemma exists_walk (k : ℕ) (a b : Col V q) (h : hammingDist a b = k) :
    ∃ p : (single V q).Walk a b, p.length = k := by
  induction k generalizing a with
  | zero =>
    obtain rfl := hammingDist_eq_zero.mp h
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ : ∃ v, a v ≠ b v := by
      by_contra! e
      rw [funext e, hammingDist_self] at h
      omega
    have first : hammingDist a (Function.update a v (b v)) = 1 := by
      rw [hammingDist, card_eq_one]
      refine ⟨v, ?_⟩
      ext w
      by_cases hw : w = v
      · subst hw; simp [hv]
      · simp [hw]
    have rest : hammingDist (Function.update a v (b v)) b = k := by
      have e : univ.filter (fun w => a w ≠ b w) =
          insert v (univ.filter fun w => Function.update a v (b v) w ≠ b w) := by
        ext w
        by_cases hw : w = v
        · subst hw; simp [hv]
        · simp [hw]
      rw [hammingDist, e, card_insert_of_notMem (by simp)] at h
      exact Nat.succ_injective h
    obtain ⟨p, hp⟩ := ih _ rest
    have adj : (single V q).Adj a (Function.update a v (b v)) := first
    exact ⟨.cons adj p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

omit [DecidableEq V] in
lemma ham_le_length {a b : Col V q} (p : (single V q).Walk a b) : hammingDist a b ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a c b h p ih =>
    have h' : hammingDist a c = 1 := h
    have := hammingDist_triangle a c b
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma single_connected [NeZero q] : (single V q).Connected :=
  { preconnected := fun a b => ⟨(exists_walk _ a b rfl).choose⟩
    nonempty := ⟨fun _ => 0⟩ }

/-- `ρ(x, y)` is the number of vertices at which `x` and `y` differ. -/
lemma single_dist [NeZero q] (a b : Col V q) : (single V q).dist a b = hammingDist a b := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk _ a b rfl
    exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := single_connected.exists_walk_length_eq_dist a b
    exact hp ▸ ham_le_length p

/-- prob.mixing.colourings.proof -/
theorem colourings [Nonempty V] [NeZero q] {Δ : ℕ} (hΔ : ∀ v, H.degree v ≤ Δ)
    (hq : 2 * Δ < q) :
    ((∃ x : Col V q, Proper H x) ∧ Chain (glauber H q) ∧
      uniform H q ∈ simplex (Col V q) ∧ uniform H q ᵥ* glauber H q = uniform H q) ∧
    (∀ t : ℕ,
      d (glauber H q) (uniform H q) t ≤
        Fintype.card V * (1 - ((q : ℝ) - 2 * Δ) / (Fintype.card V * q)) ^ t ∧
      (Fintype.card V : ℝ) * (1 - ((q : ℝ) - 2 * Δ) / (Fintype.card V * q)) ^ t ≤
        Fintype.card V * Real.exp (-(t * ((q : ℝ) - 2 * Δ) / (Fintype.card V * q)))) ∧
    ∀ (ε : ℝ) (t : ℕ), 0 < ε →
      (q : ℝ) / (q - 2 * Δ) * Fintype.card V * Real.log (Fintype.card V / ε) ≤ t →
      d (glauber H q) (uniform H q) t ≤ ε := by
  have ex := exists_proper (q := q) hΔ (by omega)
  have ch := glauber_chain (H := H) (q := q)
  have um := uniform_mem ex
  have st := Positive.Balance.detailed _ ch.1 ch.2 _ um.1 um.2 (glauber_balance (H := H) (q := q))
  have n1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have q0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have gap : (0 : ℝ) < q - 2 * Δ := by
    have : ((2 * Δ : ℕ) : ℝ) < q := Nat.cast_lt.mpr hq
    push_cast at this; linarith
  have pos : (0 : ℝ) < Fintype.card V * q := by positivity
  set s : ℝ := ((q : ℝ) - 2 * Δ) / (Fintype.card V * q) with hs
  have r0 : 0 ≤ 1 - s := by
    have : s ≤ 1 := by
      rw [hs, div_le_one pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) Δ]
    linarith
  have near (x y : Col V q) (h : (single V q).Adj x y) :
      ∃ w, Joint w (glauber H q x) (glauber H q y) ∧ cost (single V q) w ≤ 1 - s := by
    obtain ⟨v, hv⟩ := card_eq_one.mp (show hammingDist x y = 1 from h)
    have off (w : V) (hw : w ≠ v) : x w = y w := by
      by_contra e
      have : w ∈ univ.filter fun i => x i ≠ y i := by simpa using e
      rw [hv, mem_singleton] at this
      exact hw this
    simpa only [cost, single_dist] using oneVertex hΔ off
  have b1 (t : ℕ) : d (glauber H q) (uniform H q) t ≤ Fintype.card V * (1 - s) ^ t := by
    refine ((pathCoupling single_connected ch r0 near).2.2 _ um st t).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg r0 t)
    exact_mod_cast Finset.sup_le fun p _ => by
      rw [single_dist]; exact hammingDist_le_card_fintype
  have b2 (t : ℕ) : (Fintype.card V : ℝ) * (1 - s) ^ t ≤
      Fintype.card V * Real.exp (-(t * ((q : ℝ) - 2 * Δ) / (Fintype.card V * q))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [mul_div_assoc, ← hs, ← mul_neg, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ r0 (Real.one_sub_le_exp_neg s) t
  refine ⟨⟨ex, ch, um, st⟩, fun t => ⟨b1 t, b2 t⟩, fun ε t hε ht => ?_⟩
  refine ((b1 t).trans (b2 t)).trans ?_
  have key : Real.log (Fintype.card V / ε) ≤ t * ((q : ℝ) - 2 * Δ) / (Fintype.card V * q) := by
    rw [le_div_iff₀ pos]
    have := mul_le_mul_of_nonneg_right ht gap.le
    calc
      _ = q / (q - 2 * Δ) * Fintype.card V * Real.log (Fintype.card V / ε) * (q - 2 * Δ) := by
        field_simp
      _ ≤ _ := this
  calc
    _ ≤ Fintype.card V * Real.exp (-Real.log (Fintype.card V / ε)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg key)) (by linarith)
    _ = ε := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

end Arche.Lessons.Mixing.Colourings
