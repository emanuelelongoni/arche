import Arche.Lessons.Next.N4Sheets.SharedGraph

/-!
`x.top.sheets.cube-walks`: the walks on the edges of a cube. A spanning tree has seven of the twelve
edges, the loops of the five others are a free basis, and for a good tree the five faces show them one
after the other.
-/

namespace Arche.Lessons.Next.N4Sheets.CubeWalks
open Set _root_.Topology unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.SideGraph
open Arche.Lessons.SurfaceWords.SidePaths Arche.Lessons.SurfaceWords.GraphGroup

noncomputable section

/-! ### The wire -/

/-- The edges of the cube `[0,1]³`: all coordinates except at most one are `0` or `1`. -/
def Wire : Set (Fin 3 → I) := {y | ∃ i, ∀ n, n ≠ i → IsEnd (y n)}

/-- A corner is given by three bits. -/
abbrev Bits := Fin 3 → Bool
/-- The other end of the edge from `x` in the direction `i`. -/
def flip (x : Bits) (i : Fin 3) : Bits := Function.update x i (!x i)

lemma tip_end (b : Bool) : IsEnd (tip b) := by cases b <;> simp [tip, IsEnd]
lemma tip_inj {a b : Bool} (h : tip a = tip b) : a = b := by
  cases a <;> cases b <;> simp_all [tip]

/-- The points of the edge from `x` in the direction `i`, with `t` as this coordinate. -/
def on (x : Bits) (i : Fin 3) (t : I) : Wire :=
  ⟨Function.update (fun n => tip (x n)) i t, i, fun n hn => by
    rw [Function.update_of_ne hn]; exact tip_end _⟩

def corner (x : Bits) : Wire := ⟨fun n => tip (x n), 0, fun _ _ => tip_end _⟩

lemma on_cont (x : Bits) (i : Fin 3) : Continuous (on x i) :=
  Continuous.subtype_mk
    ((continuous_const (y := fun n => tip (x n))).update i continuous_id) _

lemma corner_inj : Function.Injective corner := fun _ _ h =>
  funext fun n => tip_inj (congrFun (congrArg Subtype.val h) n)

lemma on_corner (x : Bits) (i : Fin 3) (b : Bool) : on x i (tip b) = corner (Function.update x i b) := by
  refine Subtype.ext (funext fun n => ?_)
  by_cases h : n = i
  · subst h; simp [on, corner]
  · simp [on, corner, h]

lemma on_self (x : Bits) (i : Fin 3) : on x i (tip (x i)) = corner x := by
  rw [on_corner, Function.update_eq_self]

/-- The edge from the corner `x` in the direction `i`, as a walk. -/
def E (x : Bits) (i : Fin 3) : Path (corner x) (corner (flip x i)) where
  toFun t := on x i (if x i then σ t else t)
  continuous_toFun := (on_cont x i).comp (by split <;> fun_prop)
  source' := by
    rw [← on_self x i]; cases x i <;> simp [tip]
  target' := by
    rw [flip, ← on_corner]; cases x i <;> simp [tip]

/-- The twelve edges, each named by its end with the coordinate `0`. -/
abbrev L := {p : Bits × Fin 3 // p.1 p.2 = false}

lemma twelve : Fintype.card L = 12 ∧ Fintype.card Bits = 8 := by decide

instance : TopologicalSpace L := ⊥
instance : DiscreteTopology L := ⟨rfl⟩

def κ (p : L × I) : Wire := on p.1.1.1 p.1.1.2 p.2

/-- The wire is the space of the graph with the twelve edges. -/
lemma graph : Edges κ where
  quot := by
    have c : Continuous κ := continuous_prod_of_discrete_left.mpr fun a => on_cont a.1.1 a.1.2
    refine c.isClosedMap.isQuotientMap c ?_
    rintro ⟨y, i, hy⟩
    classical
    refine ⟨(⟨(fun n => if n = i then false else decide (y n = 1), i), by simp⟩, y i),
      Subtype.ext (funext fun n => ?_)⟩
    by_cases h : n = i
    · subst h; simp [κ, on]
    · rcases hy n h with e | e <;> simp [κ, on, h, e, tip]
  meet := by
    rintro ⟨⟨x, i⟩, hx⟩ ⟨⟨y, j⟩, hy⟩ t u h
    dsimp only at hx hy
    have h (n) := congrFun (congrArg Subtype.val h) n
    simp only [κ, on] at h
    by_cases e : i = j
    · subst e
      have tu := h i
      rw [Function.update_self, Function.update_self] at tu
      refine Or.inl ⟨Subtype.ext (Prod.ext (funext fun n => ?_) rfl), tu⟩
      by_cases hn : n = i
      · subst hn; exact hx.trans hy.symm
      · have := h n
        rw [Function.update_of_ne hn, Function.update_of_ne hn] at this
        exact tip_inj this
    · have a := h i
      have b := h j
      rw [Function.update_self, Function.update_of_ne e] at a
      rw [Function.update_self, Function.update_of_ne (Ne.symm e)] at b
      exact Or.inr ⟨a ▸ tip_end _, b ▸ tip_end _⟩

lemma corner_vert (x : Bits) : corner x ∈ verts κ := by
  by_cases h : x 0 = false
  · exact ⟨(⟨(x, 0), h⟩, x 0), on_self x 0⟩
  · refine ⟨(⟨(flip x 0, 0), by simp [flip, h]⟩, x 0), ?_⟩
    change on _ _ _ = _
    rw [on_corner]; simp [flip]

lemma flip_flip (x : Bits) (i : Fin 3) : flip (flip x i) i = x := by simp [flip]

/-- The edge backwards. -/
lemma E_back {G : Type*} [Group G] (W : Val Wire G) (x : Bits) (i : Fin 3) :
    W.val (E (flip x i) i) = (W.val (E x i))⁻¹ := by
  rw [← W.symm]
  refine W.congr fun t => ?_
  change on _ _ _ = on _ _ _
  refine Subtype.ext ?_
  simp only [on]
  funext n
  by_cases hn : n = i
  · subst hn; cases h : x n <;> simp [flip, h]
  · simp [flip, hn]

lemma E_back' {G : Type*} [Group G] (W : Val Wire G) {x y : Bits} {n : Fin 3} (h : flip x n = y) :
    W.val (E y n) = (W.val (E x n))⁻¹ := by subst h; exact E_back W x n

/-! ### The tree, relative to the face that is not chosen

The face that was not chosen consists of the corners with the coordinate `i` equal to `ε`. We call it the
top. The corner `q a b c` is at the top for `a = true`, and `b`, `c` are its two other coordinates. -/

section Tree
variable (i : Fin 3) (ε : Bool)

def q (a b c : Bool) : Bits := fun n => if n = i then (a == ε) else if n = i + 1 then b else c

lemma q_all : ∀ (i : Fin 3) (ε : Bool) (x : Bits), ∃ a b c, q i ε a b c = x := by decide
lemma dirs : ∀ i n : Fin 3, n = i ∨ n = i + 1 ∨ n = i + 2 := by decide
lemma q_i : ∀ (i : Fin 3) (ε a b c : Bool), flip (q i ε a b c) i = q i ε (!a) b c := by decide
lemma q_j : ∀ (i : Fin 3) (ε a b c : Bool), flip (q i ε a b c) (i + 1) = q i ε a (!b) c := by decide
lemma q_k : ∀ (i : Fin 3) (ε a b c : Bool), flip (q i ε a b c) (i + 2) = q i ε a b (!c) := by decide

/-- A vertical edge, and the two kinds of edges in the top and the bottom. -/
def Ei (a b c : Bool) : Path (corner (q i ε a b c)) (corner (q i ε (!a) b c)) :=
  (E (q i ε a b c) i).cast rfl (by rw [q_i])
def Ej (a b c : Bool) : Path (corner (q i ε a b c)) (corner (q i ε a (!b) c)) :=
  (E (q i ε a b c) (i + 1)).cast rfl (by rw [q_j])
def Ek (a b c : Bool) : Path (corner (q i ε a b c)) (corner (q i ε a b (!c))) :=
  (E (q i ε a b c) (i + 2)).cast rfl (by rw [q_k])

/-- The way in the tree to a corner: along three edges of the bottom, and then up. -/
def low : ∀ b c : Bool, Path (corner (q i ε false false false)) (corner (q i ε false b c))
  | false, false => .refl _
  | true, false => Ej i ε false false false
  | true, true => (Ej i ε false false false).trans (Ek i ε false true false)
  | false, true => ((Ej i ε false false false).trans (Ek i ε false true false)).trans
      (Ej i ε false true true)
def way : ∀ a b c : Bool, Path (corner (q i ε false false false)) (corner (q i ε a b c))
  | false, b, c => low i ε b c
  | true, b, c => (low i ε b c).trans (Ei i ε false b c)

variable {i ε} {G : Type*} [Group G] (W : Val Wire G)

/-- The value of an edge together with the ways in the tree to its ends. -/
def m (W : Val Wire G) (u : Bits → G) (x : Bits) (n : Fin 3) : G := u x * W.val (E x n) * (u (flip x n))⁻¹

lemma m_eq (u : Bits → G) {x y : Bits} {n : Fin 3} (h : flip x n = y) :
    m W u x n = u x * W.val (E x n) * (u y)⁻¹ := by subst h; rfl

lemma val_i (a b c) : W.val (E (q i ε a b c) i) = W.val (Ei i ε a b c) := W.congr fun _ => rfl
lemma val_j (a b c) : W.val (E (q i ε a b c) (i + 1)) = W.val (Ej i ε a b c) :=
  W.congr fun _ => rfl
lemma val_k (a b c) : W.val (E (q i ε a b c) (i + 2)) = W.val (Ek i ε a b c) :=
  W.congr fun _ => rfl

lemma m_back (u : Bits → G) (x : Bits) (n : Fin 3) : m W u (flip x n) n = (m W u x n)⁻¹ := by
  simp only [m, E_back, flip_flip, mul_inv_rev, inv_inv, mul_assoc]

/-- The seven edges of the tree have the value `1`. -/
lemma tree (u : Bits → G) (g : G) (hu : ∀ a b c, u (q i ε a b c) = g * W.val (way i ε a b c)) :
    (∀ a b c, m W u (q i ε a b c) i = 1) ∧ (∀ b c, m W u (q i ε false b c) (i + 1) = 1) ∧
      ∀ c, m W u (q i ε false true c) (i + 2) = 1 := by
  have up (b c) : W.val (way i ε true b c) = W.val (way i ε false b c) * W.val (Ei i ε false b c) :=
    W.trans _ _
  have w0 : W.val (way i ε false false false) = 1 := W.refl _
  have w1 : W.val (way i ε false true false) = W.val (Ej i ε false false false) := rfl
  have w2 : W.val (way i ε false true true) =
      W.val (Ej i ε false false false) * W.val (Ek i ε false true false) := W.trans _ _
  have w3 : W.val (way i ε false false true) = W.val (Ej i ε false false false) *
      W.val (Ek i ε false true false) * W.val (Ej i ε false true true) :=
    (W.trans _ _).trans (congrArg (· * _) (W.trans _ _))
  have I0 (b c) : m W u (q i ε false b c) i = 1 := by
    rw [m_eq W u (y := q i ε true b c) (q_i ..), hu, hu, val_i, up]; group
  have J0 (c) : m W u (q i ε false false c) (i + 1) = 1 := by
    rw [m_eq W u (y := q i ε false true c) (q_j ..), hu, hu, val_j]
    cases c
    · rw [w0, w1]; group
    · have := E_back' W (x := q i ε false true true) (y := q i ε false false true) (n := i + 1)
        (q_j ..)
      rw [val_j, val_j] at this
      rw [w3, w2, this]; group
  have K0 : m W u (q i ε false true false) (i + 2) = 1 := by
    rw [m_eq W u (y := q i ε false true true) (q_k ..), hu, hu, val_k, w1, w2]; group
  refine ⟨fun a b c => ?_, fun b c => ?_, fun c => ?_⟩
  · cases a
    · exact I0 b c
    · have := m_back W u (q i ε false b c) i
      rwa [q_i, I0, inv_one] at this
  · cases b
    · exact J0 c
    · have := m_back W u (q i ε false false c) (i + 1)
      rwa [q_j, J0, inv_one] at this
  · cases c
    · exact K0
    · have := m_back W u (q i ε false true false) (i + 2)
      rwa [q_k, K0, inv_one] at this

end Tree

/-! ### Rules for walks and the group at a corner -/

/-- Change the values of the walks by a function on the points. -/
def gauge {X G : Type*} [TopologicalSpace X] [Group G] (h : X → G) (W : Val X G) : Val X G where
  val {y z} p := h y * W.val p * (h z)⁻¹
  homotopic k := by rw [W.homotopic k]
  trans p r := by rw [W.trans]; group

/-- Every walk on the wire is a product of edges: two rules that agree on the edges agree. -/
lemma same {G : Type*} [Group G] {W W' : Val Wire G}
    (h : ∀ x n, x n = false → W.val (E x n) = W'.val (E x n)) {x y : Bits}
    (p : Path (corner x) (corner y)) : W.val p = W'.val p := by
  refine val_unique graph (fun a => ?_) (corner_vert x) (corner_vert y) p
  have e (V : Val Wire G) : V.val (edge graph.quot.continuous a) = V.val (E a.1.1 a.1.2) :=
    V.congr fun t => by
      change on _ _ _ = on _ _ _
      rw [a.2]; rfl
  rw [e, e]; exact h _ _ a.2

/-- There is a rule with any given values on the edges. -/
lemma rule {G : Type*} [Group G] (φ : L → G) :
    ∃ W : Val Wire G, ∀ x n (h : x n = false), W.val (E x n) = φ ⟨(x, n), h⟩ := by
  obtain ⟨W, hW⟩ := exists_val graph φ
  refine ⟨W, fun x n h => ?_⟩
  rw [← hW]
  refine W.congr fun t => ?_
  change on _ _ _ = on _ _ _
  rw [h]; rfl

instance : PathConnectedSpace Wire := by
  have a (x : Bits) : Joined (corner (q 0 false false false false)) (corner x) := by
    obtain ⟨a, b, c, rfl⟩ := q_all 0 false x
    exact ⟨way 0 false a b c⟩
  have b (y : Wire) : ∃ x, Joined (corner x) y := by
    obtain ⟨⟨⟨⟨x, i⟩, hx⟩, t⟩, rfl⟩ := graph.quot.surjective y
    dsimp only at hx
    refine ⟨x, ⟨⟨⟨fun s => on x i (s * t), (on_cont x i).comp (by fun_prop)⟩, ?_, ?_⟩⟩⟩
    · have := on_self x i
      rw [hx] at this
      simpa [tip] using this
    · simp; rfl
  refine ⟨⟨corner fun _ => false⟩, fun y z => ?_⟩
  obtain ⟨x, hx⟩ := b y
  obtain ⟨x', hx'⟩ := b z
  exact (hx.symm.trans ((a x).symm.trans (a x'))).trans hx'

/-- The group of the classes of the loops at `v`; `ab` is first `a` and then `b`. -/
abbrev P (v : Bits) := (FundamentalGroup Wire (corner v))ᵐᵒᵖ
/-- The class of a loop. -/
abbrev cl {v : Bits} (p : Path (corner v) (corner v)) : P v := op (cls p)

section Group
variable (i : Fin 3) (ε : Bool) (v : Bits)

/-- The way in the tree from the corner `v` to the corner `x`. -/
lemma ways : ∃ w : ∀ x, Path (corner v) (corner x),
    ∀ {G : Type} [Group G] (W : Val Wire G),
      W.val (w v) = 1 ∧ ∃ g, ∀ a b c, W.val (w (q i ε a b c)) = g * W.val (way i ε a b c) := by
  have d (x : Bits) : ∃ p : Path (corner (q i ε false false false)) (corner x),
      ∀ a b c, q i ε a b c = x → ∀ {G : Type} [Group G] (W : Val Wire G),
        W.val p = W.val (way i ε a b c) := by
    obtain ⟨a, b, c, rfl⟩ := q_all i ε x
    refine ⟨way i ε a b c, fun a' b' c' h G _ W => ?_⟩
    have inj : ∀ (i : Fin 3) (ε a b c a' b' c' : Bool), q i ε a' b' c' = q i ε a b c →
        a' = a ∧ b' = b ∧ c' = c := by decide
    obtain ⟨rfl, rfl, rfl⟩ := inj _ _ _ _ _ _ _ _ h
    rfl
  choose d hd using d
  refine ⟨fun x => (d v).symm.trans (d x), fun W => ⟨?_, (W.val (d v))⁻¹, fun a b c => ?_⟩⟩
  · rw [W.trans, W.symm, inv_mul_cancel]
  · rw [W.trans, W.symm, hd _ a b c rfl]

/-- The rule for the classes of loops at `v`: go in the tree to the start of the walk, and go back in the
tree from its end. -/
lemma classes (w : ∀ x, Path (corner v) (corner x)) :
    ∃ V : Val Wire (P v), (∀ p : Path (corner v) (corner v), V.val p = cl p) ∧
      ∀ x y (p : Path (corner x) (corner y)), V.val (w x) * V.val p * (V.val (w y))⁻¹ =
        cl ((w x).trans (p.trans (w y).symm)) := by
  obtain ⟨c, hc⟩ := exists_ways (corner v)
  have l (p : Path (corner v) (corner v)) : (loops c).val p = cl p := loops_loop c hc p
  refine ⟨loops c, l, fun x y p => ?_⟩
  rw [← l, Val.trans, Val.trans, Val.symm, mul_assoc]

/-- If the values of all edges, with the ways in the tree, lie in a subgroup, then all classes do. -/
lemma all_in (V : Val Wire (P v)) (hV : ∀ p : Path (corner v) (corner v), V.val p = cl p)
    (u : Bits → P v) (hv : u v = 1) (K : Subgroup (P v)) (h : ∀ x n, m V u x n ∈ K) : K = ⊤ := by
  let g : Wire → P v := Function.extend corner u 1
  have hg (x) : g (corner x) = u x := corner_inj.extend_apply _ _ _
  obtain ⟨W, hW⟩ := rule fun l : L => (⟨m V u l.1.1 l.1.2, h _ _⟩ : K)
  refine eq_top_iff.mpr fun a _ => ?_
  obtain ⟨p, hp⟩ := cls_surj a.unop
  obtain rfl : a = cl p := by rw [cl, hp]; rfl
  have := same (W := gauge g V) (W' := mapVal K.subtype W) (fun x n hx => by
    change g _ * _ * (g _)⁻¹ = K.subtype (W.val _)
    rw [hW x n hx, hg, hg]; rfl) p
  change g _ * _ * (g _)⁻¹ = K.subtype (W.val _) at this
  rw [hg, hv, one_mul, inv_one, mul_one, hV] at this
  rw [this]
  exact (W.val p).2

end Group

/-! ### Steps 1 and 2 -/

/-- The edges outside the tree, for the top `x 0 = true`: four edges of the top and one of the bottom. -/
def Out (l : L) : Prop :=
  l.1.2 ≠ 0 ∧ (l.1.1 0 = true ∨ (l.1.2 = 2 ∧ l.1.1 1 = false))
instance : DecidablePred Out := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Seven edges in the tree, and five outside. -/
lemma five : Fintype.card {l // ¬ Out l} = 7 ∧ Fintype.card {l // Out l} = 5 := by decide

lemma in_tree : ∀ (l : L), ¬ Out l → l.1.2 = 0 ∨
    (∃ b c, q 0 true false b c = l.1.1 ∧ l.1.2 = 0 + 1) ∨
      ∃ c, q 0 true false true c = l.1.1 ∧ l.1.2 = 0 + 2 := by decide

/-- The loops of the five edges are a free basis, by `top.coverings.graph-free`. -/
theorem basis (v : Bits) : ∃ (γ : {l // Out l} → Path (corner v) (corner v))
    (ψ : P v ≃* FreeGroup {l // Out l}), ∀ s, ψ (cl (γ s)) = .of s := by
  obtain ⟨w, hw⟩ := ways 0 true v
  refine ⟨fun l => (w l.1.1.1).trans ((E l.1.1.1 l.1.1.2).trans (w (flip l.1.1.1 l.1.1.2)).symm),
    SharedGraph.free graph corner corner_inj corner_vert (fun l => l.1.1) (fun l => flip l.1.1 l.1.2)
      (fun l => E l.1.1 l.1.2) (fun l t => ?_) v Out w (fun W => (hw W).1) (fun W l hl => ?_)
      (fun Φ hΦ x => ?_)⟩
  · change on _ _ _ = on _ _ _
    rw [l.2]; rfl
  · -- the edges of the tree have the value `1`
    change m W (fun x => W.val (w x)) l.1.1 l.1.2 = 1
    obtain ⟨g, hg⟩ := (hw W).2
    obtain ⟨t1, t2, t3⟩ := tree W (fun x => W.val (w x)) g hg
    rcases in_tree l hl with h | ⟨b, c, h, h'⟩ | ⟨c, h, h'⟩
    · obtain ⟨a, b, c, e⟩ := q_all 0 true l.1.1
      rw [h, ← e]; exact t1 a b c
    · rw [← h, h']; exact t2 b c
    · rw [← h, h']; exact t3 c
  · -- the ways in the tree have the empty word
    obtain ⟨g, hg⟩ := (hw Φ).2
    have E0 (x n) (h : ∀ l : L, l.1.2 = n → (l.1.1 = x ∨ l.1.1 = flip x n) → ¬ Out l) :
        Φ.val (E x n) = 1 := by
      by_cases hx : x n = false
      · exact hΦ ⟨(x, n), hx⟩ (h _ rfl (Or.inl rfl))
      · have hx' : flip x n n = false := by simp [flip, hx]
        have := E_back Φ x n
        rw [hΦ ⟨(flip x n, n), hx'⟩ (h _ rfl (Or.inr rfl))] at this
        exact inv_eq_one.mp this.symm
    have low1 (b c) : Φ.val (low 0 true b c) = 1 := by
      have j (b c) : Φ.val (Ej 0 true false b c) = 1 :=
        (val_j Φ ..).symm.trans (E0 (q 0 true false b c) (0 + 1) (by revert b c; decide))
      have k (c) : Φ.val (Ek 0 true false true c) = 1 :=
        (val_k Φ ..).symm.trans (E0 (q 0 true false true c) (0 + 2) (by revert c; decide))
      cases b <;> cases c <;> simp only [low, Φ.refl, Φ.trans, j, k, mul_one]
    have way1 (a b c) : Φ.val (way 0 true a b c) = 1 := by
      have k : Φ.val (Ei 0 true false b c) = 1 :=
        (val_i Φ ..).symm.trans (E0 (q 0 true false b c) 0 (by revert b c; decide))
      cases a <;> simp only [way, low1, Φ.trans, k, mul_one]
    have all (x) : Φ.val (w x) = g := by
      obtain ⟨a, b, c, rfl⟩ := q_all 0 true x
      rw [hg, way1, mul_one]
    rw [all, ← all v, (hw Φ).1]

/-- A free group with a basis of five elements is not generated by four: count the letters modulo 2. -/
theorem not_four {S : Type} [Fintype S] (hS : Fintype.card S = 5) (a : Fin 4 → FreeGroup S) :
    Subgroup.closure (range a) ≠ ⊤ := by
  classical
  intro h
  let f : FreeGroup S →* Multiplicative (S → ZMod 2) :=
    FreeGroup.lift fun s => .ofAdd (Pi.single s 1)
  let U : Submodule (ZMod 2) (S → ZMod 2) := Submodule.span _ (range fun i => (f (a i)).toAdd)
  have inU (x : FreeGroup S) : (f x).toAdd ∈ U := by
    have hx : x ∈ Subgroup.closure (range a) := h ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
    | one => rw [map_one]; exact U.zero_mem
    | mul x y _ _ hx hy => rw [map_mul]; exact U.add_mem hx hy
    | inv x _ hx => rw [map_inv]; exact U.neg_mem hx
  have top : U = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) S).span_eq, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have := inU (.of s)
    simpa [f] using this
  have le := finrank_range_le_card (R := ZMod 2) fun i => (f (a i)).toAdd
  change Module.finrank (ZMod 2) U ≤ _ at le
  rw [top, finrank_top, Module.finrank_fintype_fun_eq_card, hS, Fintype.card_fin] at le
  omega

/-! ### Step 3 -/

lemma around_eq (x : Bits) {j k : Fin 3} (h : j ≠ k) :
    flip (flip (flip (flip x j) k) j) k = x := by
  revert x j k; decide

/-- Once around the face with the corner `x` and the directions `j` and `k`. -/
def round (x : Bits) {j k : Fin 3} (h : j ≠ k) : Path (corner x) (corner x) :=
  ((E x j).trans ((E _ k).trans ((E _ j).trans (E _ k)))).cast rfl (by rw [around_eq x h])

/-- Once around each of five faces, with a way in the tree to the face and back, generate all loops. -/
theorem faces (v : Bits) (f : Fin 3 × Bool) :
    ∃ (s : Fin 3 × Bool → Bits) (j k : Fin 3 × Bool → Fin 3) (h : ∀ g, j g ≠ k g)
      (w : ∀ g, Path (corner v) (corner (s g))),
      (∀ g ≠ f, s g g.1 = g.2 ∧ j g ≠ g.1 ∧ k g ≠ g.1) ∧
      Subgroup.closure {y : P v | ∃ g ≠ f,
        y = cl ((w g).trans ((round (s g) (h g)).trans (w g).symm))} = ⊤ := by
  obtain ⟨i, ε⟩ := f
  obtain ⟨w, hw⟩ := ways i ε v
  obtain ⟨V, hV, hV'⟩ := classes v w
  -- the corner where the loop around a face begins, and its two directions
  let s (g : Fin 3 × Bool) : Bits :=
    if g.1 = i then q i ε false false false else
      if g.1 = i + 1 then q i ε true g.2 false else q i ε true false g.2
  let j (g : Fin 3 × Bool) : Fin 3 := if g.1 = i then i + 1 else if g.1 = i + 1 then i + 2 else i + 1
  let k (g : Fin 3 × Bool) : Fin 3 := if g.1 = i then i + 2 else i
  have hjk (g) : j g ≠ k g := by
    revert g; simp only [j, k]; clear * -; revert i; decide
  refine ⟨s, j, k, hjk, fun g => w (s g), ?_, ?_⟩
  · simp only [s, j, k]; clear * -; revert i ε; decide
  let u : Bits → P v := fun x => V.val (w x)
  refine all_in v V hV u (hw V).1 _ ?_
  set K := Subgroup.closure {y : P v | ∃ g ≠ (i, ε),
    y = cl ((w (s g)).trans ((round (s g) (hjk g)).trans (w (s g)).symm))} with hK
  -- the class of the loop around a face is the product of the values of its four edges
  have face (g) (hg : g ≠ (i, ε)) (x : Bits) (a b : Fin 3) (hx : s g = x) (ha : j g = a) (hb : k g = b) :
      m V u x a * m V u (flip x a) b * m V u (flip (flip x a) b) a *
        m V u (flip (flip (flip x a) b) a) b ∈ K := by
    subst hx ha hb
    refine Subgroup.subset_closure ⟨g, hg, ?_⟩
    rw [← hV', round, V.congr (p := Path.cast _ _ _) (q := (E (s g) (j g)).trans ((E _ (k g)).trans
      ((E _ (j g)).trans (E _ (k g))))) fun _ => rfl, V.trans, V.trans, V.trans]
    rw [m_eq V u (around_eq (s g) (hjk g))]
    change _ = u (s g) * _ * (u (s g))⁻¹
    simp only [m]
    group
  obtain ⟨g, hg⟩ := (hw V).2
  obtain ⟨t1, t2, t3⟩ := tree V u g hg
  have ne1 : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide
  obtain ⟨n1, n2, n3⟩ := ne1 i
  have back1 (a b c) : m V u (q i ε a (!b) c) (i + 1) = (m V u (q i ε a b c) (i + 1))⁻¹ := by
    rw [← q_j]; exact m_back ..
  have back2 (a b c) : m V u (q i ε a b (!c)) (i + 2) = (m V u (q i ε a b c) (i + 2))⁻¹ := by
    rw [← q_k]; exact m_back ..
  -- the bottom shows the fourth edge of the bottom
  have bottom (b c) : m V u (q i ε false b c) (i + 2) ∈ K := by
    cases b
    · have F := face (i, !ε) (by simp) (q i ε false false false) (i + 1) (i + 2) (by simp [s])
        (by simp [j]) (by simp [k])
      rw [q_j, q_k, q_j] at F
      simp only [Bool.not_false, Bool.not_true] at F
      rw [t2, t3, t2, one_mul, one_mul, one_mul] at F
      cases c
      · have := back2 false false false
        rw [Bool.not_false] at this
        rw [this] at F
        exact K.inv_mem_iff.mp F
      · exact F
    · rw [t3]; exact K.one_mem
  -- a side face shows the edge of the top, and perhaps the one of the bottom
  have top1 (b c) : m V u (q i ε true b c) (i + 1) ∈ K := by
    have F := face (i + 2, c) (by simp [n2]) (q i ε true false c) (i + 1) i (by simp [s, n2, n3])
      (by simp [j, n2, n3]) (by simp [k, n2])
    rw [q_j, q_i, q_j, t1, t1, mul_one, mul_one] at F
    simp only [Bool.not_true] at F
    rw [t2, mul_one] at F
    cases b
    · exact F
    · have := back1 true false c
      rw [Bool.not_false] at this
      rw [this]; exact K.inv_mem F
  have top2 (b c) : m V u (q i ε true b c) (i + 2) ∈ K := by
    have F := face (i + 1, b) (by simp [n1]) (q i ε true b false) (i + 2) i (by simp [s, n1])
      (by simp [j, n1]) (by simp [k, n1])
    rw [q_k, q_i, q_k, t1, t1, mul_one, mul_one] at F
    have F := (K.mul_mem_cancel_right (bottom b _)).mp F
    cases c
    · exact F
    · have := back2 true b false
      rw [Bool.not_false] at this
      rw [this]; exact K.inv_mem F
  intro x n
  obtain ⟨a, b, c, rfl⟩ := q_all i ε x
  rcases dirs i n with rfl | rfl | rfl
  · rw [t1]; exact K.one_mem
  · cases a
    · rw [t2]; exact K.one_mem
    · exact top1 b c
  · cases a
    · exact bottom b c
    · exact top2 b c

lemma letters {S : Type*} (l : List (S × Bool)) :
    FreeGroup.mk l = (l.map fun x => cond x.2 (.of x.1) (.of x.1)⁻¹).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    obtain ⟨a, _ | _⟩ := x <;> rfl

/-- Certifies `x.top.sheets.cube-walks.solution`, parts (a), (b) and (c). -/
theorem cubeWalks (v : Bits) :
    -- (a) five loops that generate, and no reduced product of them is trivial except the empty one
    (∃ γ : Fin 5 → Path (corner v) (corner v),
      Subgroup.closure (range fun s => cl (γ s)) = ⊤ ∧
      ∀ l : List (Fin 5 × Bool), FreeGroup.IsReduced l →
        (l.map fun x => cond x.2 (cl (γ x.1)) (cl (γ x.1).symm)).prod = 1 → l = []) ∧
    -- (b)
    (∀ γ : Fin 4 → Path (corner v) (corner v), Subgroup.closure (range fun s => cl (γ s)) ≠ ⊤) ∧
    -- (c) for each face `f` that is not chosen
    ∀ f : Fin 3 × Bool, ∃ (s : Fin 3 × Bool → Bits) (j k : Fin 3 × Bool → Fin 3) (h : ∀ g, j g ≠ k g)
      (w : ∀ g, Path (corner v) (corner (s g))),
      (∀ g ≠ f, s g g.1 = g.2 ∧ j g ≠ g.1 ∧ k g ≠ g.1) ∧
      Subgroup.closure {y : P v | ∃ g ≠ f,
        y = cl ((w g).trans ((round (s g) (h g)).trans (w g).symm))} = ⊤ := by
  obtain ⟨γ, ψ, hψ⟩ := basis v
  refine ⟨?_, fun δ h => ?_, faces v⟩
  · let e : Fin 5 ≃ {l // Out l} := (Fintype.equivFinOfCardEq five.2).symm
    let χ : P v ≃* FreeGroup (Fin 5) := ψ.trans (FreeGroup.freeGroupCongr e.symm)
    have hχ (s) : χ (cl (γ (e s))) = .of s := by simp [χ, hψ]
    have inv (p : Path (corner v) (corner v)) : cl p.symm = (cl p)⁻¹ := rfl
    refine ⟨fun s => γ (e s), ?_, fun l hl h => ?_⟩
    · refine Subgroup.map_injective (f := χ.toMonoidHom) χ.injective ?_
      rw [MonoidHom.map_closure, ← range_comp, Subgroup.map_top_of_surjective _ χ.surjective,
        ← FreeGroup.closure_range_of]
      exact congrArg _ (congrArg _ (funext hχ))
    · have h := congrArg χ h
      rw [map_list_prod, map_one, List.map_map] at h
      have : FreeGroup.mk l = 1 := by
        rw [← h, letters]
        congr 2
        funext ⟨a, b⟩
        cases b
        · change (FreeGroup.of a)⁻¹ = χ (cl (γ (e a)).symm)
          rw [inv, map_inv, hχ]
        · exact (hχ a).symm
      rw [← hl.reduce_eq, ← FreeGroup.toWord_mk, this, FreeGroup.toWord_one]
  · refine not_four five.2 (fun s => ψ (cl (δ s))) ?_
    have := congrArg (Subgroup.map ψ.toMonoidHom) h
    rw [MonoidHom.map_closure, ← range_comp, Subgroup.map_top_of_surjective _ ψ.surjective] at this
    exact this

end

end Arche.Lessons.Next.N4Sheets.CubeWalks
