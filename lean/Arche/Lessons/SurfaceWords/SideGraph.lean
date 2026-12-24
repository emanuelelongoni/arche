import Arche.Lessons.SurfaceWords.AttachedGroup
import Arche.Lessons.SurfaceWords.Points

/-! The group of a finite graph, for top.surfaces.classification.proof (top.coverings.graph).

`Edges κ` says that the space `Y` is a graph with the edges `κ a : [0,1] → Y`: it has the quotient topology,
and different edges meet only in ends. `exists_val`: for each choice of a value for each edge there is a
rule (`Val`) that gives the edges these values. `val_unique`: it is determined by them on all paths between
vertices. Together this says that the paths between the vertices form the free groupoid on the edges. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.DiscLoop Arche.Lessons.SurfaceWords.Points
namespace Arche.Lessons.SurfaceWords.SideGraph
noncomputable section

/-! ### Values along a line -/

section Line
variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- The path `s ↦ τ(a + s(b - a))`. -/
def along (τ : C(ℝ, X)) (a b : ℝ) : Path (τ a) (τ b) :=
  ⟨seg τ a b, by simp [seg], by simp [seg]⟩

lemma along_apply (τ : C(ℝ, X)) (a b : ℝ) (t : I) : along τ a b t = τ (a + t * (b - a)) := rfl

lemma along_seg (Φ : Val X G) (τ : C(ℝ, X)) (a b : ℝ) :
    Φ.val (along τ a b) = Φ.val (⟨seg τ a b, rfl, rfl⟩ : Path (seg τ a b 0) (seg τ a b 1)) :=
  Φ.congr fun _ => rfl

/-- The values along a line are additive. -/
lemma along_add (Φ : Val X G) (τ : C(ℝ, X)) (a b c : ℝ) :
    Φ.val (along τ a b) * Φ.val (along τ b c) = Φ.val (along τ a c) := by
  let Φ' : ∀ _ : Unit, Val (univ : Set X) G := fun _ => Φ.comap ⟨Subtype.val, continuous_subtypeVal⟩
  have ag : Agree Φ' := fun _ _ _ _ _ => rfl
  have e (a b : ℝ) : loc Φ' (seg τ a b) = Φ.val (along τ a b) := by
    rw [loc_eq ag (i := ()) fun _ => mem_univ _]; exact Φ.congr fun t => rfl
  have := tri ag τ convex_univ (i := ()) (fun _ _ => mem_univ _) (mem_univ a) (mem_univ b) (mem_univ c)
  rwa [e, e, e] at this

lemma along_self (Φ : Val X G) (τ : C(ℝ, X)) (a : ℝ) : Φ.val (along τ a a) = 1 :=
  Φ.const _ (τ a) fun t => by rw [along_apply]; simp

lemma along_symm (Φ : Val X G) (τ : C(ℝ, X)) (a b : ℝ) :
    Φ.val (along τ b a) = (Φ.val (along τ a b))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, along_add, along_self]

/-- The value of a path is its value along the line. -/
lemma along_path (Φ : Val X G) {y z : X} (p : Path y z) : Φ.val p = Φ.val (along p.extend 0 1) := by
  refine Φ.congr fun t => ?_
  rw [along_apply, sub_zero, mul_one, zero_add, p.extend_apply t.2]

/-- The products of the values of `n` pieces. -/
lemma along_prod (Φ : Val X G) (τ : C(ℝ, X)) (n : ℕ) :
    Φ.val (along τ 0 n) = ((List.range n).map fun i : ℕ => Φ.val (along τ i (i + 1))).prod := by
  induction n with
  | zero => rw [Nat.cast_zero, along_self]; rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ← ih, Nat.cast_succ]; simp [along_add]

/-- If the values of a rule depend only on the two ends, by a function that is locally constant along
each path, then they are 1. -/
lemma constant_along {T : Type*} (g : X → T) {U : Set X} (h : ∀ c, IsOpen {x | x ∈ U ∧ g x = c})
    (f : C(I, X)) (hf : ∀ t, f t ∈ U) (t s : I) : g (f t) = g (f s) := by
  have : IsLocallyConstant fun t => g (f t) := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro c
    convert (h c).preimage f.continuous using 1
    ext t; exact ⟨fun e => ⟨hf t, e⟩, fun e => e.2⟩
  exact this.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ s)

end Line

/-! ### Graphs -/

variable {L Y : Type*} [TopologicalSpace Y]

/-- The space `Y` is a graph with the edges `κ a`. -/
structure Edges [TopologicalSpace L] (κ : L × I → Y) : Prop where
  quot : IsQuotientMap κ
  meet : ∀ a b t u, κ (a, t) = κ (b, u) → (a = b ∧ t = u) ∨ (IsEnd t ∧ IsEnd u)

/-- The vertices. -/
def verts (κ : L × I → Y) : Set Y := range fun e : L × Bool => κ (e.1, tip e.2)

variable [TopologicalSpace L] {κ : L × I → Y} (h : Edges κ)

/-- The edge `a` as a path, extended by constants. -/
def line (hκ : Continuous κ) (a : L) : C(ℝ, Y) := ⟨fun x => κ (a, projIcc 0 1 zero_le_one x), by fun_prop⟩

/-- The edge `a`. -/
def edge (hκ : Continuous κ) (a : L) : Path (κ (a, 0)) (κ (a, 1)) := ⟨⟨fun t => κ (a, t), by fun_prop⟩, rfl, rfl⟩

lemma line_apply (hκ : Continuous κ) (a : L) (t : I) : line hκ a t = κ (a, t) := by
  change κ (a, projIcc 0 1 zero_le_one (t : ℝ)) = _
  rw [projIcc_val]

lemma val_edge {G : Type*} [Group G] (Φ : Val Y G) (hκ : Continuous κ) (a : L) :
    Φ.val (edge hκ a) = Φ.val (along (line hκ a) 0 1) := by
  refine Φ.congr fun t => ?_
  rw [along_apply, sub_zero, mul_one, zero_add, line_apply]; rfl

include h

lemma edge_cases (y : Y) : (∃ a b, y = κ (a, tip b)) ∨ ∃ a t, ¬ IsEnd t ∧ y = κ (a, t) := by
  obtain ⟨⟨a, t⟩, rfl⟩ := h.quot.surjective y
  by_cases e : IsEnd t
  · obtain ⟨b, rfl⟩ := e.eq_tip; exact Or.inl ⟨a, b, rfl⟩
  · exact Or.inr ⟨a, t, e, rfl⟩

omit [TopologicalSpace Y] [TopologicalSpace L] h in
lemma isEnd_closed : IsClosed {t : I | IsEnd t} := by
  have : {t : I | IsEnd t} = {0, 1} := by ext; simp [IsEnd]
  rw [this]; exact (toFinite _).isClosed

variable [DiscreteTopology L]

/-- A set is open if its preimage on each edge is open. -/
lemma isOpen_of {S : Set Y} (hS : ∀ a, IsOpen {t | κ (a, t) ∈ S}) : IsOpen S := by
  rw [← h.quot.isOpen_preimage]
  have : κ ⁻¹' S = ⋃ a, {a} ×ˢ {t | κ (a, t) ∈ S} := by ext ⟨a, t⟩; simp
  rw [this]
  exact isOpen_iUnion fun a => (isOpen_discrete _).prod (hS a)

/-- The union of the open edges. -/
def inside (κ : L × I → Y) : Set Y := {y | ∃ a t, ¬ IsEnd t ∧ y = κ (a, t)}
/-- The space without the middle points of the edges. -/
def stars (κ : L × I → Y) : Set Y := {y | ¬ ∃ a, y = κ (a, ⟨1 / 2, by norm_num, by norm_num⟩)}

omit [DiscreteTopology L] in
lemma mem_inside {a : L} {t : I} : κ (a, t) ∈ inside κ ↔ ¬ IsEnd t := by
  refine ⟨?_, fun e => ⟨a, t, e, rfl⟩⟩
  rintro ⟨b, u, hu, e⟩ ht
  rcases h.meet _ _ _ _ e with ⟨-, rfl⟩ | ⟨-, k⟩
  exacts [hu ht, hu k]

omit [DiscreteTopology L] in
lemma mem_stars {a : L} {t : I} : κ (a, t) ∈ stars κ ↔ (t : ℝ) ≠ 1 / 2 := by
  refine not_congr ⟨?_, fun e => ⟨a, congrArg _ (Prod.ext rfl (Subtype.ext e))⟩⟩
  rintro ⟨b, e⟩
  rcases h.meet _ _ _ _ e with ⟨-, rfl⟩ | ⟨-, k⟩
  · rfl
  · rcases k with k | k <;> exact absurd (congrArg Subtype.val k) (by norm_num)

lemma open_inside : IsOpen (inside κ) := by
  refine isOpen_of h fun a => ?_
  simp only [mem_inside h]
  exact isEnd_closed.isOpen_compl

lemma open_stars : IsOpen (stars κ) := by
  refine isOpen_of h fun a => ?_
  simp only [mem_stars h]
  exact isOpen_ne_fun continuous_subtypeVal continuous_const

omit [DiscreteTopology L] in
lemma cover (y : Y) : y ∈ inside κ ∨ y ∈ stars κ := by
  rcases edge_cases h y with ⟨a, b, rfl⟩ | ⟨a, t, e, rfl⟩
  · refine Or.inr ((mem_stars h).mpr ?_)
    cases b <;> norm_num [tip]
  · exact Or.inl ((mem_inside h).mpr e)

/-- An open piece of an open edge is open. -/
lemma open_piece (a : L) {O : Set I} (o : IsOpen O) (hO : ∀ t ∈ O, ¬ IsEnd t) :
    IsOpen ((fun t => κ (a, t)) '' O) := by
  classical
  refine isOpen_of h fun b => ?_
  by_cases e : b = a
  · subst e
    convert o using 1
    ext t
    refine ⟨?_, fun ht => ⟨t, ht, rfl⟩⟩
    rintro ⟨u, hu, k⟩
    rcases h.meet _ _ _ _ k with ⟨-, rfl⟩ | ⟨k, -⟩
    exacts [hu, absurd k (hO u hu)]
  · convert isOpen_empty using 1
    refine eq_empty_of_forall_notMem fun t => ?_
    rintro ⟨u, hu, k⟩
    rcases h.meet _ _ _ _ k with ⟨k, -⟩ | ⟨k, -⟩
    exacts [e k.symm, hO u hu k]

omit h [DiscreteTopology L] [TopologicalSpace L] [TopologicalSpace Y] in
open Classical in
/-- The function that is `F a t` inside the edge `a`, and `d` at the vertices. -/
def fn {T : Type*} (κ : L × I → Y) (F : L → I → T) (d : T) (y : Y) : T :=
  if e : ∃ p : L × I, ¬ IsEnd p.2 ∧ y = κ p then F e.choose.1 e.choose.2 else d

omit [DiscreteTopology L] in
lemma fn_in {T : Type*} {F : L → I → T} {d : T} {a : L} {t : I} (ht : ¬ IsEnd t) :
    fn κ F d (κ (a, t)) = F a t := by
  have e : ∃ p : L × I, ¬ IsEnd p.2 ∧ κ (a, t) = κ p := ⟨(a, t), ht, rfl⟩
  rw [fn, dite_eq_left e]
  rcases h.meet _ _ _ _ e.choose_spec.2 with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact congrArg₂ F h1.symm h2.symm
  · exact absurd h1 ht

omit [DiscreteTopology L] in
lemma fn_end {T : Type*} {F : L → I → T} {d : T} {a : L} {t : I} (ht : IsEnd t) :
    fn κ F d (κ (a, t)) = d := by
  refine dite_eq_right ?_
  rintro ⟨p, hp, e⟩
  rcases h.meet _ _ _ _ e with ⟨-, h2⟩ | ⟨-, k⟩
  exacts [hp (h2 ▸ ht), hp k]

/-! ### Each choice of values for the edges is possible -/

omit h [DiscreteTopology L] [TopologicalSpace L] in
/-- The rule `ψ(y)⁻¹ψ(z)`. -/
def cob {G : Type*} [Group G] (ψ : Y → G) : Val Y G where
  val {y z} _ := (ψ y)⁻¹ * ψ z
  homotopic _ := rfl
  trans _ _ := by group

/-- For each choice of a value for each edge there is a rule that gives the edges these values. -/
theorem exists_val {G : Type*} [Group G] (φ : L → G) :
    ∃ Φ : Val Y G, ∀ a, Φ.val (edge h.quot.continuous a) = φ a := by
  classical
  let ψ : Y → G := fn κ (fun a t => if (1 / 2 : ℝ) < t then φ a else 1) 1
  let S : Bool → Set Y := fun b => if b then inside κ else stars κ
  let Φ : ∀ b, Val (S b) G := fun b => cob fun y => if b then ψ y else 1
  have both (f : C(I, Y)) (h1 : ∀ t, f t ∈ inside κ) (h2 : ∀ t, f t ∈ stars κ) : ψ (f 0) = ψ (f 1) := by
    refine constant_along ψ (U := inside κ ∩ stars κ) (fun c => ?_) f (fun t => ⟨h1 t, h2 t⟩) 0 1
    refine isOpen_of h fun a => ?_
    have : {t : I | κ (a, t) ∈ {x | x ∈ inside κ ∩ stars κ ∧ ψ x = c}} =
        {t | IsEnd t}ᶜ ∩ (({t : I | (1 / 2 : ℝ) < t} ∩ {_t | φ a = c}) ∪ ({t : I | (t : ℝ) < 1 / 2} ∩ {_t | 1 = c})) := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_inside h, mem_stars h, mem_compl_iff, mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, e⟩
        rw [show ψ (κ (a, t)) = _ from fn_in h h1] at e
        rcases lt_or_gt_of_ne h2 with l | l
        · rw [ite_eq_right l.not_gt] at e; exact ⟨h1, Or.inr ⟨l, e⟩⟩
        · rw [ite_eq_left l] at e; exact ⟨h1, Or.inl ⟨l, e⟩⟩
      · rintro ⟨h1, ⟨l, e⟩ | ⟨l, e⟩⟩
        · refine ⟨⟨h1, l.ne'⟩, (fn_in h h1).trans ?_⟩
          rw [ite_eq_left l]; exact e
        · refine ⟨⟨h1, l.ne⟩, (fn_in h h1).trans ?_⟩
          rw [ite_eq_right l.not_gt]; exact e
    rw [this]
    exact isEnd_closed.isOpen_compl.inter
      (((isOpen_lt continuous_const continuous_subtypeVal).inter isOpen_const).union
        ((isOpen_lt continuous_subtypeVal continuous_const).inter isOpen_const))
  have ag : Agree Φ := by
    rintro (_ | _) (_ | _) f hi hj
    · rfl
    · change (1 : G)⁻¹ * 1 = (ψ (f 0))⁻¹ * ψ (f 1)
      rw [both f hj hi]; simp
    · change (ψ (f 0))⁻¹ * ψ (f 1) = (1 : G)⁻¹ * 1
      rw [both f hi hj]; simp
    · rfl
  obtain ⟨Ψ, hΨ⟩ := glue (by rintro (_ | _); exacts [open_stars h, open_inside h])
    (fun y => (cover h y).elim (fun k => ⟨true, k⟩) fun k => ⟨false, k⟩) ag
  refine ⟨Ψ, fun a => ?_⟩
  -- the first and the last quarter lie in a star, and the rest is inside the edge
  let l := line h.quot.continuous a
  have at' (x : ℝ) (hx : x ∈ I) : l x = κ (a, ⟨x, hx⟩) := line_apply _ a ⟨x, hx⟩
  have mem {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (t : I) : x + t * (y - x) ∈ I :=
    line_mem (convex_Icc (0 : ℝ) 1) hx hy t
  have star {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hs : ∀ t : I, x + t * (y - x) ≠ 1 / 2) :
      Ψ.val (along l x y) = 1 := by
    have m (t : I) : along l x y t ∈ stars κ := by
      rw [along_apply, at' _ (mem hx hy t)]; exact (mem_stars h).mpr (hs t)
    refine (along_seg Ψ l _ _).trans ((hΨ false (seg l x y) m).trans ?_)
    change (1 : G)⁻¹ * 1 = 1
    simp
  have q0 : (0 : ℝ) ∈ I := by simp
  have q1 : (1 : ℝ) ∈ I := by simp
  have q2 : (1 / 4 : ℝ) ∈ I := by constructor <;> norm_num
  have q3 : (3 / 4 : ℝ) ∈ I := by constructor <;> norm_num
  have s1 := star q0 q2 fun t => by have := t.2.2; linarith
  have s2 := star q3 q1 fun t => by have := t.2.1; linarith
  have ne (t : I) : ¬ IsEnd (⟨1 / 4 + t * (3 / 4 - 1 / 4), mem q2 q3 t⟩ : I) := by
    have := t.2.1; have := t.2.2
    rintro (e | e)
    · have := congrArg Subtype.val e
      change (1 / 4 : ℝ) + t * (3 / 4 - 1 / 4) = 0 at this; linarith
    · have := congrArg Subtype.val e
      change (1 / 4 : ℝ) + t * (3 / 4 - 1 / 4) = 1 at this; linarith
  have s3 : Ψ.val (along l (1 / 4) (3 / 4)) = φ a := by
    have m (t : I) : along l (1 / 4) (3 / 4) t ∈ inside κ := by
      rw [along_apply, at' _ (mem q2 q3 t)]; exact (mem_inside h).mpr (ne t)
    refine (along_seg Ψ l _ _).trans ((hΨ true (seg l (1 / 4) (3 / 4)) m).trans ?_)
    change (ψ (l (1 / 4 + ((0 : I) : ℝ) * (3 / 4 - 1 / 4))))⁻¹ * ψ (l (1 / 4 + ((1 : I) : ℝ) * (3 / 4 - 1 / 4))) = _
    rw [at' _ (mem q2 q3 0), at' _ (mem q2 q3 1)]
    rw [show ψ (κ (a, _)) = _ from fn_in h (ne 0), show ψ (κ (a, _)) = _ from fn_in h (ne 1)]
    norm_num
  rw [val_edge, ← along_add Ψ _ 0 (3 / 4) 1, ← along_add Ψ _ 0 (1 / 4) (3 / 4)]
  change Ψ.val (along l _ _) * Ψ.val (along l _ _) * Ψ.val (along l _ _) = _
  rw [s1, s2, s3, one_mul, mul_one]

end
end Arche.Lessons.SurfaceWords.SideGraph
