import Mathlib

/-!
# Claims of the inquiry "A map from a table" (nearness), batch Near2

Flat tables, trees, the cube, random corners, newcomers and completion.
-/

namespace Arche.Lessons.Claims.Near2

/-- A distance on a set, as in the law "A distance". -/
structure IsDist {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

lemma IsDist.self {X : Type*} {d : X → X → ℝ} (h : IsDist d) (x : X) : d x x = 0 :=
  (h.eq_zero x x).2 rfl

/-! ## Flat tables -/

section Flat
variable {X : Type*} [Fintype X]

/-- `flat-table`: a finite table with a chosen place `o` lies in a Euclidean space of finite
dimension exactly if all the double sums are non-negative. -/
theorem flat_table (d : X → X → ℝ) (hd : IsDist d) (o : X) :
    (∃ (n : ℕ) (f : X → EuclideanSpace ℝ (Fin n)), ∀ x y, ‖f x - f y‖ = d x y) ↔
      ∀ c : X → ℝ, 0 ≤ ∑ x, ∑ y, c x * c y * (d o x ^ 2 + d o y ^ 2 - d x y ^ 2) := by
  classical
  constructor
  · rintro ⟨n, f, hf⟩ c
    have key : ∀ x y, d o x ^ 2 + d o y ^ 2 - d x y ^ 2
        = 2 * inner ℝ (f x - f o) (f y - f o) := by
      intro x y
      have h1 := norm_sub_sq_real (f x - f o) (f y - f o)
      rw [sub_sub_sub_cancel_right] at h1
      have h2 : d o x = ‖f x - f o‖ := by rw [hd.symm, hf]
      have h3 : d o y = ‖f y - f o‖ := by rw [hd.symm, hf]
      rw [h2, h3, ← hf x y, h1]; ring
    have : ∑ x, ∑ y, c x * c y * (d o x ^ 2 + d o y ^ 2 - d x y ^ 2)
        = 2 * inner ℝ (∑ x, c x • (f x - f o)) (∑ y, c y • (f y - f o)) := by
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, key]; ring
    rw [this]
    exact mul_nonneg (by norm_num) real_inner_self_nonneg
  · intro h
    let M : Matrix X X ℝ := fun x y => (d o x ^ 2 + d o y ^ 2 - d x y ^ 2) / 2
    have hM : M.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun c => ?_⟩
      · refine Matrix.IsHermitian.ext fun x y => ?_
        show (d o y ^ 2 + d o x ^ 2 - d y x ^ 2) / 2 = (d o x ^ 2 + d o y ^ 2 - d x y ^ 2) / 2
        rw [hd.symm y x]; ring
      · have : star c ⬝ᵥ M.mulVec c
            = (∑ x, ∑ y, c x * c y * (d o x ^ 2 + d o y ^ 2 - d x y ^ 2)) / 2 := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Finset.sum_div, M]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          ring
        rw [this]
        exact div_nonneg (h c) (by norm_num)
    obtain ⟨B, hB⟩ : ∃ B : Matrix X X ℝ, M = B.conjTranspose * B := by
      open scoped MatrixOrder Matrix.Norms.L2Operator in
      exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
    let v : X → EuclideanSpace ℝ X := fun x => WithLp.toLp 2 (fun z => B z x)
    have hv : ∀ x y, inner ℝ (v x) (v y) = M x y := by
      intro x y
      rw [hB]
      simp only [v, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [mul_comm]
    have hdist : ∀ x y, ‖v x - v y‖ = d x y := by
      intro x y
      have h2 : ‖v x - v y‖ ^ 2 = d x y ^ 2 := by
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          hv, hv, hv]
        simp only [M, hd.self]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (hd.nonneg _ _) two_ne_zero).1 h2
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin X)
    refine ⟨Fintype.card X, fun x => e (v x), fun x y => ?_⟩
    rw [← map_sub, e.norm_map, hdist]

end Flat

/-! ## Trees -/

section Tree
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Which side of the edge `s(a, b)` a vertex is on. -/
def Side (G : SimpleGraph V) (a b v : V) : Prop := (G.deleteEdges {s(a, b)}).Reachable a v

lemma side_parity [DecidableEq V] (hG : G.IsTree) {a b : V} (hab : G.Adj a b) {u v : V}
    (p : G.Walk u v) : (Side G a b u ↔ Side G a b v) ↔ Even (p.edges.count s(a, b)) := by
  have hbr : ¬ Side G a b b :=
    isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG.isAcyclic hab)
  have ha : Side G a b a := Reachable.refl _
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [Walk.edges_cons, List.count_cons]
    by_cases he : s(u, w) = s(a, b)
    · have hx : ¬ (Side G a b u ↔ Side G a b w) := by
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · tauto
        · tauto
      simp only [he, beq_self_eq_true, ite_true, Nat.even_add_one]
      tauto
    · have hadj : (G.deleteEdges {s(a, b)}).Adj u w := by
        rw [deleteEdges_adj]; exact ⟨h, by simpa using he⟩
      have hx : Side G a b u ↔ Side G a b w :=
        ⟨fun r => r.trans hadj.reachable, fun r => r.trans hadj.symm.reachable⟩
      have hb : (s(u, w) == s(a, b)) = false := by simpa using he
      simp only [hb, Bool.false_eq_true, ite_false, add_zero]
      rw [hx]; exact ih

lemma mem_path_iff [DecidableEq V] (hG : G.IsTree) {a b : V} (hab : G.Adj a b) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) :
    s(a, b) ∈ p.edges ↔ ¬ (Side G a b u ↔ Side G a b v) := by
  rw [side_parity hG hab p]
  have hn : p.edges.Nodup := hp.isTrail.edges_nodup
  by_cases h : s(a, b) ∈ p.edges
  · rw [List.count_eq_one_of_mem hn h]; simp [h]
  · rw [List.count_eq_zero_of_not_mem h]; simp [h]

/-- `root-of-tree`: if the distances of a finite table are the lengths of the ways between the
images of its places in a finite tree with positive edge lengths, then the table with the square
roots of the distances lies in a Euclidean space of finite dimension. -/
theorem root_of_tree {X V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.IsTree)
    (l : Sym2 V → ℝ) (hl : ∀ e ∈ G.edgeSet, 0 < l e) (φ : X → V) (d : X → X → ℝ)
    (hd : ∀ x y, ∀ p : G.Walk (φ x) (φ y), p.IsPath → d x y = (p.edges.map l).sum) :
    ∃ (n : ℕ) (f : X → EuclideanSpace ℝ (Fin n)), ∀ x y, ‖f x - f y‖ ^ 2 = d x y := by
  classical
  have := Fintype.ofFinite V
  have : Nonempty V := hG.connected.nonempty
  obtain ⟨o⟩ := this
  have hpath : ∀ u v : V, ∃ p : G.Walk u v, p.IsPath := by
    intro u v
    obtain ⟨w⟩ := hG.connected.preconnected u v
    exact ⟨w.toPath.1, w.toPath.2⟩
  choose P hP using hpath
  let w : X → EuclideanSpace ℝ (Sym2 V) := fun x =>
    WithLp.toLp 2 (fun e => if e ∈ (P o (φ x)).edges then Real.sqrt (l e) else 0)
  have hw : ∀ x y, ‖w x - w y‖ ^ 2 = d x y := by
    intro x y
    have hn : (P (φ x) (φ y)).edges.Nodup := (hP _ _).isTrail.edges_nodup
    rw [hd x y _ (hP _ _), ← List.sum_toFinset l hn, EuclideanSpace.real_norm_sq_eq]
    have : ∀ e : Sym2 V, (w x - w y).ofLp e ^ 2
        = if e ∈ (P (φ x) (φ y)).edges.toFinset then l e else 0 := by
      intro e
      simp only [w, PiLp.sub_apply, List.mem_toFinset]
      by_cases he : e ∈ G.edgeSet
      · induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := he
          have h1 := mem_path_iff hG hab _ (hP o (φ x))
          have h2 := mem_path_iff hG hab _ (hP o (φ y))
          have h3 := mem_path_iff hG hab _ (hP (φ x) (φ y))
          have hs : Real.sqrt (l s(a, b)) ^ 2 = l s(a, b) := Real.sq_sqrt (hl _ he).le
          by_cases c1 : s(a, b) ∈ (P o (φ x)).edges <;>
          by_cases c2 : s(a, b) ∈ (P o (φ y)).edges
          · have c3 : s(a, b) ∉ (P (φ x) (φ y)).edges := by
              rw [h3]; rw [h1] at c1; rw [h2] at c2; tauto
            simp [c1, c2, c3]
          · have c3 : s(a, b) ∈ (P (φ x) (φ y)).edges := by
              rw [h3]; rw [h1] at c1; rw [h2] at c2; tauto
            simp [c1, c2, c3, hs]
          · have c3 : s(a, b) ∈ (P (φ x) (φ y)).edges := by
              rw [h3]; rw [h1] at c1; rw [h2] at c2; tauto
            simp [c1, c2, c3, hs]
          · have c3 : s(a, b) ∉ (P (φ x) (φ y)).edges := by
              rw [h3]; rw [h1] at c1; rw [h2] at c2; tauto
            simp [c1, c2, c3]
      · have h : ∀ u v, e ∉ (P u v).edges := fun u v c => he ((P u v).edges_subset_edgeSet c)
        simp [h]
    rw [Finset.sum_congr rfl (fun e _ => this e), Finset.sum_ite_mem, Finset.univ_inter]
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (Sym2 V))
  refine ⟨Fintype.card (Sym2 V), fun x => e (w x), fun x y => ?_⟩
  rw [← map_sub, e.norm_map, hw]

end Tree

/-! ## The cube -/

section Cube

lemma quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c d : E) :
    ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 ≤ ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - d‖ ^ 2 + ‖d - a‖ ^ 2 := by
  have key : ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - d‖ ^ 2 + ‖d - a‖ ^ 2
      - (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2) = ‖a - b + c - d‖ ^ 2 := by
    have e : a - b + c - d = (a - b) + (c - d) := by abel
    rw [e]
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right]
    simp only [real_inner_comm a b, real_inner_comm a c, real_inner_comm a d,
      real_inner_comm b c, real_inner_comm b d, real_inner_comm c d]
    ring
  nlinarith [sq_nonneg ‖a - b + c - d‖]

def opp {n : ℕ} (x : Fin n → Bool) : Fin n → Bool := fun i => !(x i)

def flp {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!(x i))

lemma sum_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, g x = ∑ y : Fin n → Bool, (g (Fin.cons false y) + g (Fin.cons true y)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_add_distrib, add_comm]
  rfl

lemma opp_cons {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    opp (Fin.cons b y : Fin (n + 1) → Bool) = Fin.cons (!b) (opp y) := by
  funext i; induction i using Fin.cases <;> simp [opp]

lemma flp_zero {n : ℕ} (b : Bool) (y : Fin n → Bool) :
    flp 0 (Fin.cons b y : Fin (n + 1) → Bool) = Fin.cons (!b) y := by
  simp [flp, Fin.update_cons_zero]

lemma flp_succ {n : ℕ} (i : Fin n) (b : Bool) (y : Fin n → Bool) :
    flp i.succ (Fin.cons b y : Fin (n + 1) → Bool) = Fin.cons b (flp i y) := by
  simp [flp, Fin.cons_update]

lemma opp_invol {n : ℕ} : Function.Involutive (opp (n := n)) := by
  intro x; funext i; simp [opp]

/-- The squares of the distances of opposite corners add up to at most those of the edges
(both sides counted twice). -/
lemma enflo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ (n : ℕ), 1 ≤ n → ∀ f : (Fin n → Bool) → E,
      ∑ x, ‖f x - f (opp x)‖ ^ 2 ≤ ∑ x, ∑ i, ‖f x - f (flp i x)‖ ^ 2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro f
    refine Finset.sum_le_sum fun x _ => ?_
    have : flp 0 x = opp x := by
      funext i; rw [Subsingleton.elim i 0]; simp [flp, opp]
    simp [this]
  | succ n hn ih =>
    intro f
    have h0 := ih (fun y => f (Fin.cons false y))
    have h1 := ih (fun y => f (Fin.cons true y))
    have re : ∀ g : (Fin n → Bool) → ℝ, ∑ y, g (opp y) = ∑ y, g y := fun g =>
      Equiv.sum_comp (Function.Involutive.toPerm _ opp_invol) g
    have L : ∑ x : Fin (n+1) → Bool, ‖f x - f (opp x)‖ ^ 2
        = ∑ y : Fin n → Bool, (‖f (Fin.cons false y) - f (Fin.cons true (opp y))‖ ^ 2
          + ‖f (Fin.cons false (opp y)) - f (Fin.cons true y)‖ ^ 2) := by
      rw [sum_cons]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [opp_cons, opp_cons, norm_sub_rev (f (Fin.cons true y))]
      rfl
    have R : ∑ x : Fin (n+1) → Bool, ∑ i, ‖f x - f (flp i x)‖ ^ 2
        = (∑ y : Fin n → Bool, ∑ i, ‖f (Fin.cons false y) - f (Fin.cons false (flp i y))‖ ^ 2)
          + (∑ y : Fin n → Bool, ∑ i, ‖f (Fin.cons true y) - f (Fin.cons true (flp i y))‖ ^ 2)
          + ∑ y : Fin n → Bool, (‖f (Fin.cons true y) - f (Fin.cons false y)‖ ^ 2
              + ‖f (Fin.cons false (opp y)) - f (Fin.cons true (opp y))‖ ^ 2) := by
      rw [sum_cons]
      have e2 : ∑ y : Fin n → Bool, ‖f (Fin.cons false (opp y)) - f (Fin.cons true (opp y))‖ ^ 2
          = ∑ y : Fin n → Bool, ‖f (Fin.cons false y) - f (Fin.cons true y)‖ ^ 2 :=
        re (fun y => ‖f (Fin.cons false y) - f (Fin.cons true y)‖ ^ 2)
      conv_rhs => arg 2; rw [Finset.sum_add_distrib, e2, ← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [flp_zero, flp_succ, Bool.not_false, Bool.not_true]
      rw [norm_sub_rev (f (Fin.cons true y)) (f (Fin.cons false y))]
      ring
    have key : ∑ y : Fin n → Bool, (‖f (Fin.cons false y) - f (Fin.cons true (opp y))‖ ^ 2
          + ‖f (Fin.cons false (opp y)) - f (Fin.cons true y)‖ ^ 2)
        ≤ ∑ y : Fin n → Bool, (‖f (Fin.cons false y) - f (Fin.cons false (opp y))‖ ^ 2
          + ‖f (Fin.cons true (opp y)) - f (Fin.cons true (opp (opp y)))‖ ^ 2
          + (‖f (Fin.cons true y) - f (Fin.cons false y)‖ ^ 2
            + ‖f (Fin.cons false (opp y)) - f (Fin.cons true (opp y))‖ ^ 2)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have := quad (f (Fin.cons false y)) (f (Fin.cons false (opp y)))
        (f (Fin.cons true (opp y))) (f (Fin.cons true y))
      rw [opp_invol y]
      linarith
    have e1 : ∑ y : Fin n → Bool, ‖f (Fin.cons true (opp y)) - f (Fin.cons true (opp (opp y)))‖ ^ 2
        = ∑ y : Fin n → Bool, ‖f (Fin.cons true y) - f (Fin.cons true (opp y))‖ ^ 2 :=
      re (fun y => ‖f (Fin.cons true y) - f (Fin.cons true (opp y))‖ ^ 2)
    rw [L, R]
    refine key.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1]
    linarith

/-- `cube`, lower bound: a map of the cube into a Euclidean space (any real inner product space)
that shrinks no distance and stretches none by more than `D` has `√n ≤ D`. -/
theorem cube_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (hn : 1 ≤ n)
    (D : ℝ) (f : (Fin n → Bool) → E)
    (h : ∀ x y, (hammingDist x y : ℝ) ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ D * hammingDist x y) :
    Real.sqrt n ≤ D := by
  have h1 : ∀ (i : Fin n) (x : Fin n → Bool), hammingDist x (flp i x) = 1 := by
    intro i x
    have : ({j | x j ≠ flp i x j} : Finset (Fin n)) = {i} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      by_cases hj : j = i
      · subst hj; simp [flp]
      · simp [flp, hj]
    unfold hammingDist; rw [this]; simp
  have h2 : ∀ x : Fin n → Bool, hammingDist x (opp x) = n := by
    intro x
    have : ({j | x j ≠ opp x j} : Finset (Fin n)) = Finset.univ := by
      ext j; simp [opp]
    unfold hammingDist; rw [this]; simp
  have hD : 0 ≤ D := by
    have := h (fun _ => false) (flp ⟨0, hn⟩ (fun _ => false))
    rw [h1] at this
    push_cast at this
    linarith [this.1, this.2]
  have low : ∑ _x : Fin n → Bool, (n : ℝ) ^ 2 ≤ ∑ x, ‖f x - f (opp x)‖ ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    have := (h x (opp x)).1
    rw [h2] at this
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  have up : ∑ x, ∑ i, ‖f x - f (flp i x)‖ ^ 2 ≤ ∑ _x : Fin n → Bool, ∑ _i : Fin n, D ^ 2 := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
    have := (h x (flp i x)).2
    rw [h1, Nat.cast_one, mul_one] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have all := low.trans ((enflo n hn f).trans up)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  have hc : (0:ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h3 : (n:ℝ) ^ 2 ≤ n * D ^ 2 := le_of_mul_le_mul_left all hc
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 : (n:ℝ) ≤ D ^ 2 := le_of_mul_le_mul_left (by nlinarith) hn'
  exact Real.sqrt_le_iff.2 ⟨hD, h4⟩

/-- `cube`, existence: with `D = √n` there is such a map. -/
theorem cube_exists (n : ℕ) :
    ∃ f : (Fin n → Bool) → EuclideanSpace ℝ (Fin n), ∀ x y,
      (hammingDist x y : ℝ) ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ Real.sqrt n * hammingDist x y := by
  refine ⟨fun x => WithLp.toLp 2 (fun i => Real.sqrt n * (if x i then 1 else 0)), fun x y => ?_⟩
  set k := hammingDist x y with hk
  have hkn : k ≤ n := by
    have := hammingDist_le_card_fintype (x := x) (y := y)
    simpa [← hk] using this
  have hsq : ‖(WithLp.toLp 2 (fun i => Real.sqrt n * (if x i then 1 else 0)) :
        EuclideanSpace ℝ (Fin n))
      - WithLp.toLp 2 (fun i => Real.sqrt n * (if y i then 1 else 0))‖ ^ 2 = n * k := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have : ∀ i, (Real.sqrt n * (if x i then (1:ℝ) else 0)
          - Real.sqrt n * (if y i then 1 else 0)) ^ 2
        = if x i ≠ y i then (n:ℝ) else 0 := by
      intro i
      have hs : Real.sqrt n ^ 2 = (n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      cases x i <;> cases y i <;> simp [hs]
    simp only [PiLp.sub_apply]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm, hk]
    rfl
  have hnorm : ‖(WithLp.toLp 2 (fun i => Real.sqrt n * (if x i then 1 else 0)) :
        EuclideanSpace ℝ (Fin n))
      - WithLp.toLp 2 (fun i => Real.sqrt n * (if y i then 1 else 0))‖
      = Real.sqrt n * Real.sqrt k := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have s1 : Real.sqrt k ≤ Real.sqrt n := Real.sqrt_le_sqrt hkn'
  have s2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have s3 : Real.sqrt k ≤ k := by
    rw [Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    · have : (1:ℝ) ≤ k := by exact_mod_cast h0
      nlinarith
  refine ⟨?_, mul_le_mul_of_nonneg_left s3 (Real.sqrt_nonneg _)⟩
  calc (k:ℝ) = Real.sqrt k * Real.sqrt k := s2.symm
    _ ≤ Real.sqrt n * Real.sqrt k := mul_le_mul_of_nonneg_right s1 (Real.sqrt_nonneg _)

/-- `cube`: both halves of the law "The cube does not lie flat". -/
theorem cube (n : ℕ) (hn : 1 ≤ n) :
    (∀ (m : ℕ) (D : ℝ) (f : (Fin n → Bool) → EuclideanSpace ℝ (Fin m)),
      (∀ x y, (hammingDist x y : ℝ) ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ D * hammingDist x y) →
        Real.sqrt n ≤ D) ∧
    ∃ f : (Fin n → Bool) → EuclideanSpace ℝ (Fin n), ∀ x y,
      (hammingDist x y : ℝ) ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ Real.sqrt n * hammingDist x y :=
  ⟨fun _ D f h => cube_lower n hn D f h, cube_exists n⟩

end Cube

/-! ## Random corners -/

section Random
open Finset

/-- A corner of the cube. -/
abbrev Corner (n : ℕ) := Fin n → Bool

def xr {n : ℕ} (a b : Corner n) : Corner n := fun m => xor (a m) (b m)

/-- The number of ones. -/
def wt {n : ℕ} (v : Corner n) : ℕ := #{m | v m = true}

lemma ham_eq {n : ℕ} (a b : Corner n) : hammingDist a b = wt (xr a b) := by
  unfold hammingDist wt
  congr 1

lemma card_fiber {k n : ℕ} (j : Fin k) (S : Finset (Corner n)) :
    #{x : Fin k → Corner n | x j ∈ S} * Fintype.card (Corner n)
      = #S * Fintype.card (Fin k → Corner n) := by
  classical
  have hc : Fintype.card (Fin k → Corner n) = Fintype.card (Corner n) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have h : ({x : Fin k → Corner n | x j ∈ S} : Finset _)
      = Fintype.piFinset (Function.update (fun _ => (univ : Finset (Corner n))) j S) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h
      · simp [hi]
    · intro h; simpa using h j
  rw [h, Fintype.card_piFinset]
  have : ∀ i, #(Function.update (fun _ => (univ : Finset (Corner n))) j S i)
      = Function.update (fun _ => Fintype.card (Corner n)) j (#S) i := by
    intro i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [prod_congr rfl (fun i _ => this i), prod_update_of_mem (mem_univ _), Fintype.card_fun,
    Fintype.card_fin, prod_const]
  have hk : #((univ : Finset (Fin k)) \ {j}) = k - 1 := by
    rw [card_sdiff_of_subset (subset_univ _)]; simp
  rw [hk]
  have hk1 : k - 1 + 1 = k := by have := j.2; omega
  rw [mul_assoc, ← pow_succ, hk1, hc]
  simp

/-- The xor of two independent uniform corners is uniform. -/
lemma sum_pair {k n : ℕ} {i j : Fin k} (hij : i ≠ j) (g : Corner n → ℝ) :
    (∑ x : Fin k → Corner n, g (xr (x i) (x j))) * Fintype.card (Corner n)
      = Fintype.card (Fin k → Corner n) * ∑ v, g v := by
  classical
  let e : (Fin k → Corner n) → (Fin k → Corner n) := fun x => Function.update x j (xr (x i) (x j))
  have he : Function.Involutive e := by
    intro x
    have h1 : e x i = x i := by simp [e, hij]
    have h2 : e x j = xr (x i) (x j) := by simp [e]
    have h3 : xr (x i) (xr (x i) (x j)) = x j := by
      funext m; simp [xr]
    show Function.update (e x) j (xr (e x i) (e x j)) = x
    rw [h1, h2, h3]
    simp [e]
  have h1 : ∑ x : Fin k → Corner n, g (xr (x i) (x j)) = ∑ x : Fin k → Corner n, g (x j) := by
    have := Equiv.sum_comp (Function.Involutive.toPerm e he)
      (fun x : Fin k → Corner n => g (x j))
    rw [← this]
    exact sum_congr rfl (fun x _ => by simp [e, Function.Involutive.coe_toPerm])
  rw [h1]
  have h2 : ∑ x : Fin k → Corner n, g (x j)
      = ∑ v, g v * (#{x : Fin k → Corner n | x j ∈ ({v} : Finset _)} : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g := fun x : Fin k → Corner n => x j) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_congr rfl (g := fun _ => g v) (fun x hx => by rw [(mem_filter.1 hx).2]),
      sum_const, nsmul_eq_mul, mul_comm]
    simp only [mem_singleton]
  rw [h2, sum_mul, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have := card_fiber (k := k) (n := n) j {v}
  rw [card_singleton, one_mul] at this
  rw [mul_assoc, ← Nat.cast_mul, this, mul_comm]

/-- The second moment of the number of ones. -/
lemma variance (n : ℕ) :
    ∑ v : Corner n, ((wt v : ℝ) - n / 2) ^ 2 = (Fintype.card (Corner n) : ℝ) * (n / 4) := by
  let s : Bool → ℝ := fun b => if b then 1 / 2 else -(1 / 2)
  have h1 : ∀ v : Corner n, (wt v : ℝ) - n / 2 = ∑ m, s (v m) := by
    intro v
    have : ∀ m, s (v m) = (if v m = true then (1:ℝ) else 0) - 1 / 2 := by
      intro m; cases h : v m <;> norm_num [s, h]
    rw [sum_congr rfl (fun m _ => this m), sum_sub_distrib, sum_boole, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, wt]
    ring
  have h2 : ∀ m m' : Fin n, ∑ v : Corner n, s (v m) * s (v m')
      = if m = m' then (Fintype.card (Corner n) : ℝ) / 4 else 0 := by
    intro m m'
    split_ifs with h
    · subst h
      have : ∀ v : Corner n, s (v m) * s (v m) = 1 / 4 := by
        intro v; cases h : v m <;> norm_num [s, h]
      rw [sum_congr rfl (fun v _ => this v), sum_const, card_univ, nsmul_eq_mul]
      ring
    · have hf : Function.Involutive (flp (n := n) m) := by
        intro x; funext i
        by_cases hi : i = m
        · subst hi; simp [flp]
        · simp [flp, hi]
      have := Equiv.sum_comp (Function.Involutive.toPerm _ hf)
        (fun v : Corner n => s (v m) * s (v m'))
      have e : ∀ v : Corner n, s (flp m v m) * s (flp m v m') = -(s (v m) * s (v m')) := by
        intro v
        have a : flp m v m = !(v m) := by simp [flp]
        have b : flp m v m' = v m' := by simp [flp, Ne.symm h]
        rw [a, b]
        cases v m <;> cases v m' <;> norm_num [s]
      simp only [Function.Involutive.coe_toPerm, e, sum_neg_distrib] at this
      linarith
  have h3 : ∀ v : Corner n, ((wt v : ℝ) - n / 2) ^ 2 = ∑ m, ∑ m', s (v m) * s (v m') := by
    intro v; rw [h1, sq, sum_mul_sum]
  simp_rw [h3]
  rw [sum_comm]
  have h4 : ∀ m : Fin n, ∑ v : Corner n, ∑ m', s (v m) * s (v m')
      = (Fintype.card (Corner n) : ℝ) / 4 := by
    intro m
    rw [sum_comm, sum_congr rfl (fun m' _ => h2 m m'), sum_ite_eq]
    simp
  rw [sum_congr rfl (fun m _ => h4 m), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Union bound over the pairs `i < j`. -/
lemma union_pairs {k n : ℕ} (P : Corner n → Prop) [DecidablePred P] (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i j : Fin k, i ≠ j →
      (#{x : Fin k → Corner n | P (xr (x i) (x j))} : ℝ) ≤ B) :
    (#{x : Fin k → Corner n | ∃ i j : Fin k, i < j ∧ P (xr (x i) (x j))} : ℝ)
      ≤ (k : ℝ) ^ 2 / 2 * B := by
  classical
  let I : Finset (Fin k × Fin k) := {p | p.1 < p.2}
  have hsub : ({x : Fin k → Corner n | ∃ i j : Fin k, i < j ∧ P (xr (x i) (x j))} : Finset _)
      ⊆ I.biUnion (fun p => {x : Fin k → Corner n | P (xr (x p.1) (x p.2))}) := by
    intro x hx
    obtain ⟨i, j, hij, hP⟩ := (mem_filter.1 hx).2
    exact mem_biUnion.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, hij⟩,
      mem_filter.2 ⟨mem_univ _, hP⟩⟩
  have hI : (#I : ℝ) ≤ (k:ℝ) ^ 2 / 2 := by
    let J : Finset (Fin k × Fin k) := I.image Prod.swap
    have hJ : #J = #I := card_image_of_injective _ Prod.swap_injective
    have hd : Disjoint I J := by
      rw [disjoint_left]
      intro p hp hq
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hq
      have a := (mem_filter.1 hp).2
      have b := (mem_filter.1 hr).2
      exact lt_asymm a b
    have := card_le_univ (I ∪ J)
    rw [card_union_of_disjoint hd, hJ, Fintype.card_prod, Fintype.card_fin] at this
    have : (#I : ℝ) + #I ≤ k * k := by exact_mod_cast this
    nlinarith
  calc (#{x : Fin k → Corner n | ∃ i j : Fin k, i < j ∧ P (xr (x i) (x j))} : ℝ)
      ≤ (#(I.biUnion (fun p => {x : Fin k → Corner n | P (xr (x p.1) (x p.2))})) : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ I, (#{x : Fin k → Corner n | P (xr (x p.1) (x p.2))} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _p ∈ I, B := sum_le_sum fun p hp => h _ _ (ne_of_lt (mem_filter.1 hp).2)
    _ ≤ (k : ℝ) ^ 2 / 2 * B := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hI hB

/-- `equally-far`: among all choices of `k` corners, the share of those in which some two differ
in a number of places at least `t n` away from `n / 2` is at most `k² / (8 t² n)`. -/
theorem equally_far (k n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) :
    (#{x : Fin k → Corner n | ∃ i j : Fin k, i < j ∧
          t * n ≤ |(hammingDist (x i) (x j) : ℝ) - n / 2|} : ℝ)
        / Fintype.card (Fin k → Corner n)
      ≤ (k : ℝ) ^ 2 / (8 * t ^ 2 * n) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < Fintype.card (Fin k → Corner n) := by exact_mod_cast Fintype.card_pos
  have hC : (0:ℝ) < Fintype.card (Corner n) := by exact_mod_cast Fintype.card_pos
  simp only [ham_eq]
  have hpair : ∀ i j : Fin k, i ≠ j →
      (#{x : Fin k → Corner n | t * n ≤ |(wt (xr (x i) (x j)) : ℝ) - n / 2|} : ℝ)
        ≤ Fintype.card (Fin k → Corner n) / (4 * t ^ 2 * n) := by
    intro i j hij
    have h1 : (#{x : Fin k → Corner n | t * n ≤ |(wt (xr (x i) (x j)) : ℝ) - n / 2|} : ℝ)
        * (t * n) ^ 2 ≤ ∑ x : Fin k → Corner n, ((wt (xr (x i) (x j)) : ℝ) - n / 2) ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine le_trans (sum_le_sum fun x hx => ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      have := (mem_filter.1 hx).2
      calc (t * n) ^ 2 ≤ |(wt (xr (x i) (x j)) : ℝ) - n / 2| ^ 2 :=
            pow_le_pow_left₀ (by positivity) this 2
        _ = _ := sq_abs _
    have h2 := sum_pair hij (fun v : Corner n => ((wt v : ℝ) - n / 2) ^ 2)
    rw [variance] at h2
    have h3 : ∑ x : Fin k → Corner n, ((wt (xr (x i) (x j)) : ℝ) - n / 2) ^ 2
        = (Fintype.card (Fin k → Corner n) : ℝ) * (n / 4) := by
      apply mul_right_cancel₀ hC.ne'
      rw [h2]; ring
    rw [h3] at h1
    rw [le_div_iff₀ (by positivity)]
    have : (#{x : Fin k → Corner n | t * n ≤ |(wt (xr (x i) (x j)) : ℝ) - n / 2|} : ℝ)
        * (4 * t ^ 2 * n) * (n / 4) ≤ Fintype.card (Fin k → Corner n) * (n / 4) := by
      refine le_trans (le_of_eq ?_) h1
      ring
    exact le_of_mul_le_mul_right this (by positivity)
  have := union_pairs (k := k) (n := n) (fun v => t * n ≤ |(wt v : ℝ) - n / 2|)
    (Fintype.card (Fin k → Corner n) / (4 * t ^ 2 * n)) (by positivity) hpair
  rw [div_le_iff₀ hN]
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

/-! ### Many corners that are nearly equally far -/

/-- The exponential moment of the number of ones. -/
lemma mgf (n : ℕ) (l : ℝ) :
    ∑ v : Corner n, Real.exp (l * ∑ m, if v m then (1:ℝ) else 0) = (1 + Real.exp l) ^ n := by
  have h : ∀ v : Corner n, Real.exp (l * ∑ m, if v m then (1:ℝ) else 0)
      = ∏ m, if v m then Real.exp l else 1 := by
    intro v
    rw [mul_sum, Real.exp_sum]
    exact prod_congr rfl fun m _ => by cases v m <;> simp
  rw [sum_congr rfl (fun v _ => h v),
    ← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then Real.exp l else 1)]
  simp [add_comm]

lemma wt_cast {n : ℕ} (v : Corner n) : (wt v : ℝ) = ∑ m, if v m then (1:ℝ) else 0 := by
  rw [sum_boole]; rfl

lemma tail (n : ℕ) (l a : ℝ) (S : Finset (Corner n))
    (h : ∀ v ∈ S, l * ((n:ℝ) / 2) + a ≤ l * (wt v : ℝ)) :
    (#S : ℝ) ≤ (Fintype.card (Corner n) : ℝ) * Real.exp (n * l ^ 2 / 8 - a) := by
  have h1 : (#S : ℝ) * Real.exp (l * ((n:ℝ) / 2) + a) ≤ (1 + Real.exp l) ^ n := by
    rw [← mgf, ← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun v hv => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => (Real.exp_pos _).le))
    rw [← wt_cast]
    exact Real.exp_le_exp.2 (h v hv)
  have h2 : 1 + Real.exp l = 2 * Real.exp (l / 2) * Real.cosh (l / 2) := by
    rw [Real.cosh_eq]
    have e1 : Real.exp (l/2) * Real.exp (l/2) = Real.exp l := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (l/2) * Real.exp (-(l/2)) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (-1 : ℝ) * e1 - e2
  have h3 : (1 + Real.exp l) ^ n ≤ (2:ℝ) ^ n * Real.exp (n * (l/2) + n * ((l/2)^2/2)) := by
    rw [h2, mul_pow, mul_pow, Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n
  have hc : (Fintype.card (Corner n) : ℝ) = (2:ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hc]
  have hE := Real.exp_pos (l * ((n:ℝ) / 2) + a)
  refine le_of_mul_le_mul_right (le_trans (h1.trans h3) (le_of_eq ?_)) hE
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- There are `k` corners of the cube with `n` dimensions any two of which differ in more than
`n/2 - s` and fewer than `n/2 + s` places, if `k² e^(-2s²/n) < 1`. -/
lemma exists_far (k n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s)
    (hk : (k:ℝ) ^ 2 * Real.exp (-(2 * s ^ 2 / n)) < 1) :
    ∃ x : Fin k → Corner n, ∀ i j : Fin k, i < j →
      (n:ℝ) / 2 - s < hammingDist (x i) (x j) ∧ (hammingDist (x i) (x j) : ℝ) < n / 2 + s := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN : (0:ℝ) < Fintype.card (Fin k → Corner n) := by exact_mod_cast Fintype.card_pos
  have hC : (0:ℝ) < Fintype.card (Corner n) := by exact_mod_cast Fintype.card_pos
  set q := Real.exp (-(2 * s ^ 2 / n)) with hq
  let P : Corner n → Prop := fun v => (wt v : ℝ) ≤ n / 2 - s ∨ n / 2 + s ≤ (wt v : ℝ)
  have hbad : (#{v : Corner n | P v} : ℝ) ≤ 2 * (Fintype.card (Corner n) * q) := by
    have hex : ∀ l : ℝ, l ^ 2 = (4 * s / n) ^ 2 →
        (n:ℝ) * l ^ 2 / 8 - 4 * s / n * s = -(2 * s ^ 2 / n) := by
      intro l hl; rw [hl]; field_simp; ring
    have up : (#{v : Corner n | n / 2 + s ≤ (wt v : ℝ)} : ℝ)
        ≤ Fintype.card (Corner n) * q := by
      have := tail n (4 * s / n) (4 * s / n * s) {v : Corner n | n / 2 + s ≤ (wt v : ℝ)}
        (fun v hv => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (mem_filter.1 hv).2 (by positivity))
      rwa [hex _ rfl] at this
    have dn : (#{v : Corner n | (wt v : ℝ) ≤ n / 2 - s} : ℝ)
        ≤ Fintype.card (Corner n) * q := by
      have := tail n (-(4 * s / n)) (4 * s / n * s) {v : Corner n | (wt v : ℝ) ≤ n / 2 - s}
        (fun v hv => by
          have h0 : (0:ℝ) ≤ 4 * s / n := by positivity
          have := mul_le_mul_of_nonneg_left (mem_filter.1 hv).2 h0
          rw [neg_mul, neg_mul]
          rw [mul_sub] at this
          linarith)
      rwa [hex _ (neg_sq _)] at this
    have : #{v : Corner n | P v} ≤ #{v : Corner n | (wt v : ℝ) ≤ n / 2 - s}
        + #{v : Corner n | n / 2 + s ≤ (wt v : ℝ)} := by
      simp only [P, filter_or]; exact card_union_le _ _
    have : (#{v : Corner n | P v} : ℝ) ≤ #{v : Corner n | (wt v : ℝ) ≤ n / 2 - s}
        + #{v : Corner n | n / 2 + s ≤ (wt v : ℝ)} := by exact_mod_cast this
    linarith
  have hpair : ∀ i j : Fin k, i ≠ j →
      (#{x : Fin k → Corner n | P (xr (x i) (x j))} : ℝ)
        ≤ Fintype.card (Fin k → Corner n) * (2 * q) := by
    intro i j hij
    have h2 := sum_pair hij (fun v : Corner n => if P v then (1:ℝ) else 0)
    rw [sum_boole, sum_boole] at h2
    refine le_of_mul_le_mul_right ?_ hC
    rw [h2]
    calc (Fintype.card (Fin k → Corner n) : ℝ) * (#{v : Corner n | P v} : ℝ)
        ≤ Fintype.card (Fin k → Corner n) * (2 * (Fintype.card (Corner n) * q)) :=
          mul_le_mul_of_nonneg_left hbad hN.le
      _ = _ := by ring
  have hu := union_pairs (k := k) (n := n) P (Fintype.card (Fin k → Corner n) * (2 * q))
    (by positivity) hpair
  have hlt : (#{x : Fin k → Corner n | ∃ i j : Fin k, i < j ∧ P (xr (x i) (x j))} : ℝ)
      < Fintype.card (Fin k → Corner n) := by
    refine lt_of_le_of_lt hu ?_
    have e : (k:ℝ) ^ 2 / 2 * (Fintype.card (Fin k → Corner n) * (2 * q))
        = Fintype.card (Fin k → Corner n) * ((k:ℝ) ^ 2 * q) := by ring
    rw [e]
    calc _ < (Fintype.card (Fin k → Corner n) : ℝ) * 1 := mul_lt_mul_of_pos_left hk hN
      _ = _ := mul_one _
  have hne : ∃ x : Fin k → Corner n, ¬ ∃ i j : Fin k, i < j ∧ P (xr (x i) (x j)) := by
    by_contra h
    push Not at h
    have : ({x : Fin k → Corner n | ∃ i j : Fin k, i < j ∧ P (xr (x i) (x j))} : Finset _)
        = univ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, iff_true]
      exact h x
    rw [this, card_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, fun i j hij => ?_⟩
  have h : ¬ P (xr (x i) (x j)) := fun h => hx ⟨i, j, hij, h⟩
  simp only [P, not_or, not_le] at h
  rw [ham_eq]; exact h

/-- `nearly-equal`: there are `10^10` different corners of the cube with `10000` dimensions any
two of which differ in more than `4500` and in fewer than `5500` places. -/
theorem nearly_equal :
    ∃ x : Fin (10 ^ 10) → (Fin 10000 → Bool), Function.Injective x ∧
      ∀ i j, i ≠ j → 4500 < hammingDist (x i) (x j) ∧ hammingDist (x i) (x j) < 5500 := by
  have key : ∀ k n : ℕ, k = 10 ^ 10 → n = 10000 → ∃ x : Fin k → Corner n,
      ∀ i j : Fin k, i < j →
        (n:ℝ) / 2 - 500 < hammingDist (x i) (x j) ∧ (hammingDist (x i) (x j) : ℝ) < n / 2 + 500 := by
    intro k n hk hn
    apply exists_far k n (by omega) 500 (by norm_num)
    have e : -(2 * (500:ℝ) ^ 2 / (n:ℝ)) = -((50:ℕ) * 1) := by
      rw [hn]; push_cast; norm_num
    have hk' : (k:ℝ) = 10 ^ 10 := by rw [hk]; push_cast; ring
    rw [e, hk', Real.exp_neg, Real.exp_natCast_mul, ← div_eq_mul_inv,
      div_lt_one (pow_pos (Real.exp_pos 1) 50)]
    have h1 : (2.7:ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      norm_num at this ⊢
      linarith
    calc ((10:ℝ) ^ 10) ^ 2 < (2.7:ℝ) ^ 50 := by norm_num
      _ ≤ Real.exp 1 ^ 50 := pow_le_pow_left₀ (by norm_num) h1 50
  obtain ⟨x, hx⟩ := key _ _ rfl rfl
  have main : ∀ i j, i ≠ j → 4500 < hammingDist (x i) (x j) ∧ hammingDist (x i) (x j) < 5500 := by
    intro i j hij
    have H : ∀ i j, i < j → 4500 < hammingDist (x i) (x j) ∧ hammingDist (x i) (x j) < 5500 := by
      intro i j h
      obtain ⟨a, b⟩ := hx i j h
      have e1 : ((10000:ℕ):ℝ) / 2 - 500 = ((4500:ℕ):ℝ) := by norm_num
      have e2 : ((10000:ℕ):ℝ) / 2 + 500 = ((5500:ℕ):ℝ) := by norm_num
      rw [e1] at a
      rw [e2] at b
      exact ⟨Nat.cast_lt.1 a, Nat.cast_lt.1 b⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact H i j h
    · rw [hammingDist_comm]; exact H j i h
  refine ⟨x, fun i j h => ?_, main⟩
  by_contra hij
  have := (main i j hij).1
  rw [h, hammingDist_self] at this
  omega

end Random

/-! ## Exactly equal -/

/-- `exactly-equal`: in `ℝⁿ` there are at most `n + 1` points at distance `1` from each other. -/
theorem exactly_equal (n m : ℕ) (p : Fin m → EuclideanSpace ℝ (Fin n))
    (h : ∀ i j, i ≠ j → ‖p i - p j‖ = 1) : m ≤ n + 1 := by
  cases m with
  | zero => omega
  | succ m =>
    let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i => p i.succ - p 0
    have hself : ∀ i, inner ℝ (v i) (v i) = (1:ℝ) := by
      intro i
      rw [real_inner_self_eq_norm_sq]
      simp [v, h _ _ (Fin.succ_ne_zero i)]
    have hoth : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = (1/2 : ℝ) := by
      intro i j hij
      have h1 := norm_sub_sq_real (v i) (v j)
      rw [← real_inner_self_eq_norm_sq (v i), ← real_inner_self_eq_norm_sq (v j), hself,
        hself] at h1
      have h2 : ‖v i - v j‖ = 1 := by
        simp only [v, sub_sub_sub_cancel_right]
        exact h _ _ (fun e => hij (Fin.succ_injective _ e))
      rw [h2] at h1; linarith
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have key : inner ℝ (∑ i, c i • v i) (∑ j, c j • v j)
          = (1/2) * ∑ i, c i ^ 2 + (1/2) * (∑ i, c i) ^ 2 := by
        have e : ∀ i j, inner ℝ (c i • v i) (c j • v j)
            = (1/2) * (c i * c j) + (if i = j then (1/2) * c i ^ 2 else 0) := by
          intro i j
          rw [real_inner_smul_left, real_inner_smul_right]
          split_ifs with hij
          · subst hij; rw [hself]; ring
          · rw [hoth i j hij]; ring
        rw [sum_inner]
        simp only [inner_sum, e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        rw [sq (∑ i, c i), Finset.sum_mul_sum]
        simp only [← Finset.mul_sum]
        ring
      rw [hc, inner_zero_left] at key
      have h0 : ∑ i, c i ^ 2 = 0 := by
        have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (c i))
        nlinarith [sq_nonneg (∑ i, c i)]
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).1 h0 i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at this
    omega

/-! ## Newcomers -/

/-- `newcomer`: a new place with the distances `f` exists exactly if both inequalities hold. -/
theorem newcomer.{u} {X : Type u} (d : X → X → ℝ) (hd : IsDist d) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∃ (Y : Type u) (e : Y → Y → ℝ) (ι : X → Y) (p : Y), IsDist e ∧ Function.Injective ι ∧
        (∀ x y, e (ι x) (ι y) = d x y) ∧ ∀ x, e p (ι x) = f x) ↔
      ∀ x y, f x - f y ≤ d x y ∧ d x y ≤ f x + f y := by
  constructor
  · rintro ⟨Y, e, ι, p, he, _, hde, hp⟩ x y
    have h1 := he.tri p (ι y) (ι x)
    have h2 := he.tri (ι x) p (ι y)
    rw [hp, hp, hde] at h1
    rw [hde, he.symm (ι x) p, hp, hp] at h2
    rw [hd.symm y x] at h1
    exact ⟨by linarith, h2⟩
  · intro h
    by_cases h0 : ∃ x, f x = 0
    · obtain ⟨x, hx⟩ := h0
      refine ⟨X, d, id, x, hd, fun _ _ a => a, fun _ _ => rfl, fun y => ?_⟩
      have a := (h y x).1
      have b := (h x y).2
      show d x y = f y
      rw [hx] at a b
      rw [hd.symm y x] at a
      linarith
    · push Not at h0
      have hpos : ∀ x, 0 < f x := fun x => lt_of_le_of_ne (hf x) (Ne.symm (h0 x))
      let e : Option X → Option X → ℝ := fun a b => match a, b with
        | some x, some y => d x y
        | some x, none => f x
        | none, some y => f y
        | none, none => 0
      refine ⟨Option X, e, some, none, ⟨?_, ?_, ?_, ?_⟩, Option.some_injective _,
        fun _ _ => rfl, fun _ => rfl⟩
      · rintro (_ | x) (_ | y)
        exacts [le_rfl, hf _, hf _, hd.nonneg _ _]
      · rintro (_ | x) (_ | y)
        · simp [e]
        · simp [e, (hpos y).ne']
        · simp [e, (hpos x).ne']
        · simp [e, hd.eq_zero]
      · rintro (_ | x) (_ | y)
        exacts [rfl, rfl, rfl, hd.symm _ _]
      · rintro (_ | x) (_ | y) (_ | z)
        · show (0:ℝ) ≤ 0 + 0; norm_num
        · show f z ≤ 0 + f z; linarith
        · show (0:ℝ) ≤ f y + f y; linarith [hf y]
        · show f z ≤ f y + d y z
          have := (h z y).1; rw [hd.symm z y] at this; linarith
        · show f x ≤ f x + 0; linarith
        · show d x z ≤ f x + f z
          exact (h x z).2
        · show f x ≤ d x y + f y
          have := (h x y).1; linarith
        · exact hd.tri _ _ _

/-- `carried-on`: a newcomer to a finite non-empty part extends to the whole set. -/
theorem carried_on {X : Type*} (d : X → X → ℝ) (hd : IsDist d) (A : Finset X) (hA : A.Nonempty)
    (f : X → ℝ) (hf : ∀ a ∈ A, 0 ≤ f a)
    (h : ∀ a ∈ A, ∀ b ∈ A, f a - f b ≤ d a b ∧ d a b ≤ f a + f b) :
    let g : X → ℝ := fun y => A.inf' hA (fun a => f a + d a y);
    (∀ y, 0 ≤ g y) ∧ (∀ x y, g x - g y ≤ d x y ∧ d x y ≤ g x + g y) ∧ ∀ a ∈ A, g a = f a := by
  intro g
  have att : ∀ y, ∃ a ∈ A, g y = f a + d a y := fun y => A.exists_mem_eq_inf' hA _
  have le : ∀ y, ∀ a ∈ A, g y ≤ f a + d a y := fun y a ha =>
    A.inf'_le (fun a => f a + d a y) ha
  refine ⟨fun y => ?_, fun x y => ⟨?_, ?_⟩, fun a ha => ?_⟩
  · obtain ⟨a, ha, e⟩ := att y
    rw [e]; exact add_nonneg (hf a ha) (hd.nonneg _ _)
  · obtain ⟨a, ha, e⟩ := att y
    have h1 := le x a ha
    have h2 := hd.tri a y x
    rw [hd.symm y x] at h2
    linarith
  · obtain ⟨a, ha, e⟩ := att x
    obtain ⟨b, hb, e'⟩ := att y
    have h1 := hd.tri x a y
    have h2 := hd.tri a b y
    have h3 := (h a ha b hb).2
    rw [hd.symm x a] at h1
    linarith
  · obtain ⟨b, hb, e⟩ := att a
    have h1 := le a a ha
    rw [hd.self, add_zero] at h1
    have h2 := (h a ha b hb).1
    rw [hd.symm a b] at h2
    linarith

/-! ## Nobody is missing -/

section Completion
variable {X : Type*} (d : X → X → ℝ)

/-- The newcomers that take values as near to `0` as one likes. -/
def Hat : Type _ :=
  {f : X → ℝ // (∀ x, 0 ≤ f x) ∧ (∀ x y, f x - f y ≤ d x y ∧ d x y ≤ f x + f y) ∧
    IsGLB (Set.range f) 0}

/-- The least upper bound of `|f x - g x|`. -/
noncomputable def D (f g : Hat d) : ℝ := ⨆ x, |f.1 x - g.1 x|

variable {d}

lemma bdd [Nonempty X] (f g : Hat d) : BddAbove (Set.range fun x => |f.1 x - g.1 x|) := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  refine ⟨f.1 x0 + g.1 x0, ?_⟩
  rintro _ ⟨x, rfl⟩
  have a := f.2.2.1 x x0
  have b := g.2.2.1 x x0
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma le_D [Nonempty X] (f g : Hat d) (x : X) : |f.1 x - g.1 x| ≤ D d f g :=
  le_ciSup (bdd f g) x

lemma D_isDist [Nonempty X] : IsDist (D d) := by
  obtain ⟨x0⟩ := ‹Nonempty X›
  have hnon : ∀ f g : Hat d, 0 ≤ D d f g := fun f g => (abs_nonneg _).trans (le_D f g x0)
  refine ⟨hnon, fun f g => ⟨fun h => ?_, fun h => ?_⟩, fun f g => ?_, fun f g k => ?_⟩
  · refine Subtype.ext (funext fun x => ?_)
    have := le_D f g x
    rw [h] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · subst h
    simp [D]
  · unfold D; simp only [abs_sub_comm]
  · refine ciSup_le fun x => ?_
    exact (abs_sub_le (f.1 x) (g.1 x) (k.1 x)).trans (add_le_add (le_D f g x) (le_D g k x))

/-- The copy of a place. -/
def copy (hd : IsDist d) (x : X) : Hat d :=
  ⟨d x, fun y => hd.nonneg _ _, fun y z => by
    constructor
    · have := hd.tri x z y
      rw [hd.symm z y] at this; linarith
    · have := hd.tri y x z
      rw [hd.symm y x] at this; exact this,
   ⟨by rintro _ ⟨y, rfl⟩; exact hd.nonneg _ _, fun b hb => by
      have := hb ⟨x, rfl⟩
      rwa [hd.self] at this⟩⟩

lemma D_copy [Nonempty X] (hd : IsDist d) (f : Hat d) (x : X) : D d f (copy hd x) = f.1 x := by
  refine le_antisymm (ciSup_le fun y => ?_) ?_
  · have a := f.2.2.1 y x
    have b := f.2.2.1 x y
    show |f.1 y - d x y| ≤ f.1 x
    rw [hd.symm y x] at a
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have := le_D f (copy hd x) x
    have e : (copy hd x).1 x = 0 := hd.self x
    rw [e, sub_zero, abs_of_nonneg (f.2.1 x)] at this
    exact this

/-- `nobody-missing`: the least upper bound of the differences is a distance on the newcomers with
infimum `0`; the copies of the places keep the distances, are dense, and lie at distance `f x` from
`f`; and every Cauchy sequence has a limit. -/
theorem nobody_missing [Nonempty X] (hd : IsDist d) :
    IsDist (D d) ∧
    (∀ f g : Hat d, BddAbove (Set.range fun x => |f.1 x - g.1 x|)) ∧
    (∀ F : ℕ → Hat d, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, D d (F m) (F n) < ε) →
      ∃ f : Hat d, ∀ ε > 0, ∃ N, ∀ n ≥ N, D d (F n) f < ε) ∧
    ∃ c : X → Hat d, (∀ x, (c x).1 = d x) ∧ (∀ x y, D d (c x) (c y) = d x y) ∧
      (∀ f : Hat d, ∀ ε > 0, ∃ x, D d f (c x) < ε) ∧
      ∀ (f : Hat d) (x : X), D d f (c x) = f.1 x := by
  refine ⟨D_isDist, bdd, fun F hF => ?_, copy hd, fun _ => rfl, fun x y => ?_,
    fun f ε hε => ?_, D_copy hd⟩
  · have hcau : ∀ x, CauchySeq (fun n => (F n).1 x) := by
      intro x
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hF ε hε
      exact ⟨N, fun m hm n hn => lt_of_le_of_lt (le_D (F m) (F n) x) (hN m hm n hn)⟩
    choose g hg using fun x => cauchySeq_tendsto_of_complete (hcau x)
    have unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, |(F n).1 x - g x| ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hF ε hε
      refine ⟨N, fun n hn x => ?_⟩
      have t : Filter.Tendsto (fun m => |(F n).1 x - (F m).1 x|) Filter.atTop
          (nhds |(F n).1 x - g x|) := (tendsto_const_nhds.sub (hg x)).abs
      refine le_of_tendsto t (Filter.eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
      exact ((le_D (F n) (F m) x).trans_lt (hN n hn m hm)).le
    have hnon : ∀ x, 0 ≤ g x := fun x => ge_of_tendsto' (hg x) (fun n => (F n).2.1 x)
    have hineq : ∀ x y, g x - g y ≤ d x y ∧ d x y ≤ g x + g y := fun x y =>
      ⟨le_of_tendsto' ((hg x).sub (hg y)) (fun n => ((F n).2.2.1 x y).1),
        ge_of_tendsto' ((hg x).add (hg y)) (fun n => ((F n).2.2.1 x y).2)⟩
    have hglb : IsGLB (Set.range g) 0 := by
      refine ⟨by rintro _ ⟨x, rfl⟩; exact hnon x, fun b hb => ?_⟩
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨N, hN⟩ := unif (ε/2) (by linarith)
      obtain ⟨_, ⟨x, rfl⟩, _, hx⟩ := (F N).2.2.2.exists_between (show (0:ℝ) < ε/2 by linarith)
      have h1 := abs_le.1 (hN N le_rfl x)
      have h2 := hb ⟨x, rfl⟩
      linarith [h1.1]
    refine ⟨⟨g, hnon, hineq, hglb⟩, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := unif (ε/2) (by linarith)
    refine ⟨N, fun n hn => lt_of_le_of_lt (ciSup_le fun x => hN n hn x) (by linarith)⟩
  · rw [D_copy hd]
    show d x y = d x y
    rfl
  · obtain ⟨_, ⟨x, rfl⟩, _, hx⟩ := f.2.2.2.exists_between hε
    exact ⟨x, by rw [D_copy hd]; exact hx⟩

end Completion

end Arche.Lessons.Claims.Near2
