import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-! Cell complexes as in `top.cells.complex`: skeletons, the closed test, subcomplexes, and the
construction of a map cell by cell. The space `X^n` of the atom is `C.sk (n+1)`. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Complex

open Set Metric Topology
universe u v w

noncomputable abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-- The closed unit ball. -/
noncomputable abbrev D (n : ℕ) := closedBall (0 : E n) 1

/-- The border of the ball. -/
abbrev S (n : ℕ) := {z : D n // ‖z.1‖ = 1}

lemma D_le {n : ℕ} (z : D n) : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2

/-- `top.cells.complex`. A space with characteristic maps `Φ e : D^n → X`. Every point lies in exactly
one open cell, borders go to cells of smaller dimension, the union of the cells of dimension `< n`
carries the topology of the attachments, and `X` that of the union of its skeletons. -/
structure CW (X : Type u) [TopologicalSpace X] where
  Cell : ℕ → Type v
  Φ : ∀ {n}, Cell n → C(D n, X)
  cover : ∀ x, ∃ c : (Σ n, Cell n), ∃ z : D c.1, ‖z.1‖ < 1 ∧ Φ c.2 z = x
  inj : ∀ (c c' : Σ n, Cell n) (z : D c.1) (z' : D c'.1), ‖z.1‖ < 1 → ‖z'.1‖ < 1 →
    Φ c.2 z = Φ c'.2 z' → (⟨c, z⟩ : Σ c : (Σ n, Cell n), D c.1) = ⟨c', z'⟩
  border : ∀ {n} (e : Cell n) (z : D n), ‖z.1‖ = 1 →
    ∃ c : (Σ n, Cell n), c.1 < n ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ Φ c.2 w = Φ e z
  closed_attach : ∀ n (A : Set X),
    (∀ x ∈ A, ∃ c : (Σ n, Cell n), c.1 < n ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ Φ c.2 w = x) →
    (∀ m < n, ∀ e : Cell m, IsClosed (Φ e ⁻¹' A)) → IsClosed A
  closed_union : ∀ A : Set X, (∀ n, IsClosed (A ∩
    {x | ∃ c : (Σ n, Cell n), c.1 < n ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ Φ c.2 w = x})) → IsClosed A

namespace CW
variable {X : Type u} [TopologicalSpace X] (C : CW.{u, v} X)

/-- The union of the open cells of dimension `< n`: the skeleton `X^(n-1)`. -/
def sk (n : ℕ) : Set X :=
  {x | ∃ c : (Σ n, C.Cell n), c.1 < n ∧ ∃ w : D c.1, ‖w.1‖ < 1 ∧ C.Φ c.2 w = x}

noncomputable def cell (x : X) : Σ n, C.Cell n := (C.cover x).choose
noncomputable def coord (x : X) : D (C.cell x).1 := (C.cover x).choose_spec.choose
lemma coord_lt (x : X) : ‖(C.coord x).1‖ < 1 := (C.cover x).choose_spec.choose_spec.1
lemma Φ_coord (x : X) : C.Φ (C.cell x).2 (C.coord x) = x := (C.cover x).choose_spec.choose_spec.2

lemma pos_eq {n} (e : C.Cell n) (z : D n) (hz : ‖z.1‖ < 1) :
    (⟨C.cell (C.Φ e z), C.coord (C.Φ e z)⟩ : Σ c : (Σ n, C.Cell n), D c.1) = ⟨⟨n, e⟩, z⟩ :=
  C.inj _ ⟨n, e⟩ _ z (C.coord_lt _) hz (C.Φ_coord _)

lemma cell_eq {n} (e : C.Cell n) (z : D n) (hz : ‖z.1‖ < 1) : C.cell (C.Φ e z) = ⟨n, e⟩ :=
  congrArg Sigma.fst (C.pos_eq e z hz)

lemma mem_sk {n : ℕ} {x : X} : x ∈ C.sk n ↔ (C.cell x).1 < n := by
  constructor
  · rintro ⟨c, hc, w, hw, rfl⟩
    rwa [C.cell_eq c.2 w hw]
  · exact fun h => ⟨_, h, _, C.coord_lt x, C.Φ_coord x⟩

lemma sk_mono {m n : ℕ} (h : m ≤ n) : C.sk m ⊆ C.sk n :=
  fun _ hx => C.mem_sk.mpr ((C.mem_sk.mp hx).trans_le h)

lemma border_sk {n} (e : C.Cell n) (z : D n) (hz : ‖z.1‖ = 1) : C.Φ e z ∈ C.sk n := C.border e z hz

lemma Φ_sk {n} (e : C.Cell n) (z : D n) : C.Φ e z ∈ C.sk (n + 1) := by
  rcases (D_le z).lt_or_eq with h | h
  · exact ⟨⟨n, e⟩, n.lt_succ_self, z, h, rfl⟩
  · exact C.sk_mono n.le_succ (C.border_sk e z h)

/-- A set is closed if its preimages in all balls are closed. -/
lemma closed_iff (A : Set X) : IsClosed A ↔ ∀ n (e : C.Cell n), IsClosed (C.Φ e ⁻¹' A) := by
  refine ⟨fun h n e => h.preimage (C.Φ e).continuous, fun h => C.closed_union A fun n => ?_⟩
  refine C.closed_attach n _ (fun x hx => hx.2) fun m hm e => ?_
  convert h m e using 1
  ext z
  exact and_iff_left (C.sk_mono hm (C.Φ_sk e z))

lemma closed_sk (n : ℕ) : IsClosed (C.sk n) := by
  refine C.closed_attach n _ (fun x hx => hx) fun m hm e => ?_
  convert isClosed_univ
  exact eq_univ_of_forall fun z => C.sk_mono hm (C.Φ_sk e z)

/-- `X^0` is discrete. -/
lemma discrete (A : Set X) (hA : A ⊆ C.sk 1) : IsClosed A := by
  refine C.closed_attach 1 A (fun x hx => hA hx) fun m hm e => ?_
  obtain rfl : m = 0 := by omega
  have : Subsingleton (D 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact (Set.subsingleton_of_subsingleton).isClosed

/-- `X^n` carries the topology of the attachment of the `n`-cells to `X^(n-1)`. -/
lemma attach_iff (n : ℕ) (A : Set X) (hA : A ⊆ C.sk (n + 1)) :
    IsClosed A ↔ IsClosed (A ∩ C.sk n) ∧ ∀ e : C.Cell n, IsClosed (C.Φ e ⁻¹' A) := by
  refine ⟨fun h => ⟨h.inter (C.closed_sk n), fun e => h.preimage (C.Φ e).continuous⟩, fun h => ?_⟩
  refine C.closed_attach (n + 1) A (fun x hx => hA hx) fun m hm e => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
  · convert h.1.preimage (C.Φ e).continuous using 1
    ext z
    exact (and_iff_left (C.sk_mono hm (C.Φ_sk e z))).symm
  · exact h.2 e

lemma continuous_iff {Y : Type w} [TopologicalSpace Y] (f : X → Y) :
    Continuous f ↔ ∀ n (e : C.Cell n), Continuous (f ∘ C.Φ e) := by
  refine ⟨fun h n e => h.comp (C.Φ e).continuous, fun h => ?_⟩
  exact continuous_iff_isClosed.mpr fun V hV => (C.closed_iff _).mpr fun n e => hV.preimage (h n e)

/-- Closed sets by induction on the dimension: it is enough that in each ball the part on the
sphere decides. -/
lemma closed_of_step (A : Set X) (h : ∀ n (e : C.Cell n),
    IsClosed {z : D n | ‖z.1‖ = 1 ∧ C.Φ e z ∈ A} → IsClosed (C.Φ e ⁻¹' A)) : IsClosed A := by
  have key : ∀ n, IsClosed (A ∩ C.sk n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine C.closed_attach n _ (fun x hx => hx.2) fun m hm e => ?_
      have hs : IsClosed {z : D m | ‖z.1‖ = 1 ∧ C.Φ e z ∈ A} := by
        have h1 := (ih m hm).preimage (C.Φ e).continuous
        have h2 : IsClosed {z : D m | ‖z.1‖ = 1} :=
          isClosed_eq (by fun_prop) continuous_const
        convert h1.inter h2 using 1
        ext z
        constructor
        · exact fun hz => ⟨⟨hz.2, C.border_sk e z hz.1⟩, hz.1⟩
        · exact fun hz => ⟨hz.2, hz.1.1⟩
      convert h m e hs using 1
      ext z
      exact and_iff_left (C.sk_mono hm (C.Φ_sk e z))
  exact C.closed_union A key

/-- A subcomplex: a set of cells whose closed cells stay inside their union. -/
structure Sub where
  cells : Set (Σ n, C.Cell n)
  closure : ∀ c ∈ cells, ∀ z, C.cell (C.Φ c.2 z) ∈ cells

variable {C}
/-- The union of the open cells of a subcomplex. -/
def Sub.carrier (A : C.Sub) : Set X := {x | C.cell x ∈ A.cells}

lemma Sub.isClosed (A : C.Sub) : IsClosed A.carrier := by
  refine C.closed_of_step _ fun n e hs => ?_
  by_cases he : (⟨n, e⟩ : Σ n, C.Cell n) ∈ A.cells
  · convert isClosed_univ
    exact eq_univ_of_forall fun z => A.closure _ he z
  · convert hs using 1
    ext z
    refine ⟨fun hz => ⟨(D_le z).lt_or_eq.resolve_left fun h => he ?_, hz⟩, fun hz => hz.2⟩
    have : C.cell (C.Φ e z) ∈ A.cells := hz
    rwa [C.cell_eq e z h] at this

variable (C) in
/-- The empty subcomplex. -/
def Sub.empty : C.Sub := ⟨∅, fun _ h => h.elim⟩

/-- The subcomplex `A ∪ X^(n-1)`. -/
def Sub.join (A : C.Sub) (n : ℕ) : C.Sub where
  cells := A.cells ∪ {c | c.1 < n}
  closure := by
    rintro c (hc | hc) z
    · exact Or.inl (A.closure c hc z)
    · exact Or.inr (C.mem_sk.mp (C.sk_mono hc (C.Φ_sk c.2 z)))

lemma Sub.mem_join {A : C.Sub} {n : ℕ} {x : X} :
    x ∈ (A.join n).carrier ↔ x ∈ A.carrier ∨ x ∈ C.sk n := by
  rw [C.mem_sk]; rfl

section cellwise
variable {T : Type w} [TopologicalSpace T] (K : X → Set T) (A : C.Sub) (u : X → T)

/-- What a filling of one cell has to do. -/
def Fills (F : X → T) (c : Σ n, C.Cell n) (G : C(D c.1, T)) : Prop :=
  (∀ z, ‖z.1‖ = 1 → G z = F (C.Φ c.2 z)) ∧ ∀ z, G z ∈ K (C.Φ c.2 z)

open Classical in
noncomputable def stage : ℕ → X → T
  | 0 => u
  | N + 1 => fun x => if x ∈ (A.join N).carrier then stage N x else
      if h : ∃ G, Fills K (stage N) (C.cell x) G then h.choose (C.coord x) else stage N x

variable {K A u} in
/-- Construct a continuous map cell by cell, by induction on the dimension, from a map on a subcomplex:
each cell needs a filling of its border that keeps the condition `K`. -/
theorem cellwise (hu : ContinuousOn u A.carrier) (hK : ∀ x ∈ A.carrier, u x ∈ K x)
    (fill : ∀ n (e : C.Cell n), (⟨n, e⟩ : Σ n, C.Cell n) ∉ A.cells →
      ∀ b : C(S n, T), (∀ z, b z ∈ K (C.Φ e z.1)) →
      ∃ G : C(D n, T), (∀ z, G z.1 = b z) ∧ ∀ z, G z ∈ K (C.Φ e z)) :
    ∃ F : C(X, T), (∀ x ∈ A.carrier, F x = u x) ∧ ∀ x, F x ∈ K x := by
  classical
  set F := stage K A u with hF
  have old : ∀ N x, x ∈ (A.join N).carrier → F (N + 1) x = F N x := fun N x hx => ite_eq_left hx
  have good : ∀ N, (∀ x ∈ A.carrier, F N x = u x) ∧ (∀ x ∈ (A.join N).carrier, F N x ∈ K x) ∧
      ∀ c : (Σ n, C.Cell n), c.1 < N → Continuous (F N ∘ C.Φ c.2) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun _ _ => rfl, fun x hx => hK x ?_, fun c hc => absurd hc c.1.not_lt_zero⟩
      exact (Sub.mem_join.mp hx).resolve_right fun h => absurd (C.mem_sk.mp h) (Nat.not_lt_zero _)
    | succ N ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have onA : ∀ x ∈ A.carrier, F (N + 1) x = u x := fun x hx =>
        (old N x (Sub.mem_join.mpr (.inl hx))).trans (h1 x hx)
      have cont : ContinuousOn (F N) (C.sk N) := by
        rw [continuousOn_iff_isClosed]
        intro V hV
        refine ⟨F N ⁻¹' V ∩ C.sk N, C.closed_attach N _ (fun x hx => hx.2) fun m hm e => ?_, ?_⟩
        · convert hV.preimage (h3 ⟨m, e⟩ hm) using 1
          ext z
          exact and_iff_left (C.sk_mono hm (C.Φ_sk e z))
        · rw [inter_assoc, inter_self]
      -- the filling of a new cell
      have new : ∀ e : C.Cell N, (⟨N, e⟩ : Σ n, C.Cell n) ∉ A.cells →
          ∃ G : C(D N, T), Fills K (F N) ⟨N, e⟩ G ∧ ∀ z, F (N + 1) (C.Φ e z) = G z := by
        intro e he
        have ex : ∃ G, Fills K (F N) (⟨N, e⟩ : Σ n, C.Cell n) G := by
          obtain ⟨G, g1, g2⟩ := fill N e he
            ⟨fun z => F N (C.Φ e z.1), cont.comp_continuous (by fun_prop)
              fun z => C.border_sk e _ z.2⟩
            (fun z => h2 _ (Sub.mem_join.mpr (.inr (C.border_sk e _ z.2))))
          exact ⟨G, fun z hz => g1 ⟨z, hz⟩, g2⟩
        refine ⟨ex.choose, ex.choose_spec, fun z => ?_⟩
        rcases (D_le z).lt_or_eq with hz | hz
        · have p := C.pos_eq e z hz
          have n1 : C.Φ e z ∉ (A.join N).carrier := by
            change ¬ (C.cell (C.Φ e z) ∈ A.cells ∨ (C.cell (C.Φ e z)).1 < N)
            rw [C.cell_eq e z hz]
            exact not_or.mpr ⟨he, lt_irrefl N⟩
          have := congrArg (fun p : (Σ c : (Σ n, C.Cell n), D c.1) =>
            if h : ∃ G, Fills K (F N) p.1 G then h.choose p.2 else F N (C.Φ e z)) p
          exact (ite_eq_right n1).trans (this.trans (dite_eq_left ex))
        · rw [old N _ (Sub.mem_join.mpr (.inr (C.border_sk e z hz)))]
          exact (ex.choose_spec.1 z hz).symm
      refine ⟨onA, fun x hx => ?_, ?_⟩
      · by_cases hx' : x ∈ (A.join N).carrier
        · rw [old N x hx']; exact h2 x hx'
        · obtain ⟨a, b⟩ := not_or.mp (fun h => hx' (Sub.mem_join.mpr h))
          have hs := (Sub.mem_join.mp hx).resolve_left a
          obtain ⟨⟨n, e⟩, hn, z, hz, rfl⟩ := hs
          have hnN : n = N := by
            have : ¬ n < N := fun h => b ⟨⟨n, e⟩, h, z, hz, rfl⟩
            have : n < N + 1 := hn
            omega
          subst hnN
          have he : (⟨n, e⟩ : Σ n, C.Cell n) ∉ A.cells := by
            rw [← C.cell_eq e z hz]; exact a
          obtain ⟨G, hG, eq⟩ := new e he
          change F (n + 1) (C.Φ e z) ∈ _
          rw [eq]; exact hG.2 z
      · rintro ⟨n, e⟩ hn
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | hn
        · have : F (N + 1) ∘ C.Φ e = F N ∘ C.Φ e := funext fun z =>
            old N _ (Sub.mem_join.mpr (.inr (C.sk_mono hn (C.Φ_sk e z))))
          change Continuous (F (N + 1) ∘ C.Φ e)
          rw [this]; exact h3 ⟨n, e⟩ hn
        · obtain rfl : n = N := hn
          by_cases he : (⟨n, e⟩ : Σ n, C.Cell n) ∈ A.cells
          · have : F (n + 1) ∘ C.Φ e = u ∘ C.Φ e := funext fun z => onA _ (A.closure _ he z)
            change Continuous (F (n + 1) ∘ C.Φ e)
            rw [this]
            exact hu.comp_continuous (C.Φ e).continuous fun z => A.closure _ he z
          · obtain ⟨G, _, eq⟩ := new e he
            exact G.continuous.congr fun z => (eq z).symm
  have up : ∀ N M x, x ∈ C.sk N → N ≤ M → F M x = F N x := by
    intro N M x hx h
    induction M, h using Nat.le_induction with
    | base => rfl
    | succ M h ih => exact (old M x (Sub.mem_join.mpr (.inr (C.sk_mono h hx)))).trans ih
  have lim : ∀ N x, x ∈ C.sk N → F ((C.cell x).1 + 1) x = F N x := fun N x hx =>
    (up _ N x (C.mem_sk.mpr (Nat.lt_succ_self _)) (C.mem_sk.mp hx)).symm
  refine ⟨⟨fun x => F ((C.cell x).1 + 1) x, (C.continuous_iff _).mpr fun n e => ?_⟩, ?_, ?_⟩
  · exact ((good (n + 1)).2.2 ⟨n, e⟩ n.lt_succ_self).congr fun z => (lim _ _ (C.Φ_sk e z)).symm
  · exact fun x hx => (good _).1 x hx
  · exact fun x => (good _).2.1 x (Sub.mem_join.mpr (.inr (C.mem_sk.mpr (Nat.lt_succ_self _))))
end cellwise

end CW
end Arche.Lessons.Cells.Complex
