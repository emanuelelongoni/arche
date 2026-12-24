import Arche.Lessons.First.W2Sequences.Graph
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.ZMod.Basic

/-! # Complexes, their homology, and small networks -/

namespace Arche.Lessons.First.W2Sequences.Networks

/-! ## Complexes and homology -/

section Complexes

universe u v

/-- A complex of left `R`-modules, with indices running over all integers. The map that leaves
`C (n + 1)` is `d n`. Every integer has the form `n + 1`, so every place is covered. -/
structure Cplx (R : Type v) [Ring R] where
  C : ℤ → Type u
  [grp : ∀ n, AddCommGroup (C n)]
  [mod : ∀ n, Module R (C n)]
  d : ∀ n, C (n + 1) →ₗ[R] C n
  d_d : ∀ n x, d n (d (n + 1) x) = 0

attribute [instance] Cplx.grp Cplx.mod

variable {R : Type v} [Ring R] (K : Cplx.{u} R) (n : ℤ)

/-- The cycles in `C (n + 1)`. -/
def Cplx.Z : Submodule R (K.C (n + 1)) := LinearMap.ker (K.d n)

/-- The boundaries in `C (n + 1)`. -/
def Cplx.B : Submodule R (K.C (n + 1)) := LinearMap.range (K.d (n + 1))

/-- The homology at `C (n + 1)`: the cycles modulo the boundaries. -/
abbrev Cplx.H : Type u := K.Z n ⧸ (K.B n).submoduleOf (K.Z n)

theorem Cplx.B_le_Z : K.B n ≤ K.Z n := by
  rintro _ ⟨x, rfl⟩; exact K.d_d n x

/-- The condition `d d = 0` says that the boundaries are cycles. -/
theorem comp_zero_iff {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    g ∘ₗ f = 0 ↔ LinearMap.range f ≤ LinearMap.ker g := by
  constructor
  · rintro h _ ⟨x, rfl⟩; exact LinearMap.congr_fun h x
  · intro h; ext x; exact h ⟨x, rfl⟩

/-- Two cycles are in the same class if and only if their difference is a boundary. -/
theorem Cplx.same_class (x y : K.Z n) :
    (Submodule.Quotient.mk x : K.H n) = Submodule.Quotient.mk y ↔ (x - y : K.C (n + 1)) ∈ K.B n :=
  Submodule.Quotient.eq _

/-- The complex is exact at a place if and only if the homology there is `0`. -/
theorem Cplx.exact_iff : Function.Exact (K.d (n + 1)) (K.d n) ↔ Subsingleton (K.H n) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (K.same_class n x y).2 ((h _).1 (sub_mem x.2 y.2))
  · intro h x
    refine ⟨fun hx => ?_, fun hx => K.B_le_Z n hx⟩
    have := (K.same_class n ⟨x, hx⟩ 0).1 (Subsingleton.elim _ _)
    exact sub_zero x ▸ this

/-- First example: `ℤ/8` at every place, and every map is multiplication by `4`. -/
abbrev mulFour : Cplx (ZMod 8) where
  C _ := ZMod 8
  d _ := LinearMap.mulLeft (ZMod 8) 4
  d_d _ x := by
    change (4 : ZMod 8) * (4 * x) = 0
    revert x; decide

/-- The cycles are `0, 2, 4, 6`, the boundaries `0, 4`, and each homology has two elements. -/
theorem mulFour_homology (n : ℤ) :
    ((mulFour.Z n : Set (ZMod 8)) = {0, 2, 4, 6}) ∧ ((mulFour.B n : Set (ZMod 8)) = {0, 4}) ∧
      Nat.card (mulFour.H n) = 2 := by
  have hZ (x : ZMod 8) : x ∈ (mulFour.Z n : Set (ZMod 8)) ↔ x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
    change (4 : ZMod 8) * x = 0 ↔ _
    revert x; decide
  have hB (x : ZMod 8) : x ∈ (mulFour.B n : Set (ZMod 8)) ↔ x = 0 ∨ x = 4 := by
    change (∃ y : ZMod 8, (4 : ZMod 8) * y = x) ↔ _
    revert x; decide
  refine ⟨Set.ext hZ, Set.ext hB, ?_⟩
  let z : mulFour.Z n := ⟨(0 : ZMod 8), (hZ 0).2 (by decide)⟩
  let w : mulFour.Z n := ⟨(2 : ZMod 8), (hZ 2).2 (by decide)⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨Submodule.Quotient.mk z, Submodule.Quotient.mk w, fun h => ?_, ?_⟩
  · have := (hB ((0 : ZMod 8) - 2)).1 ((mulFour.same_class n z w).1 h)
    revert this; decide
  · refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have key : ∀ x : ZMod 8, (x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6) →
        (x - 0 = 0 ∨ x - 0 = 4) ∨ (x - 2 = 0 ∨ x - 2 = 4) := by decide
    rcases key x ((hZ x).1 hx) with h | h
    · exact Or.inl ((mulFour.same_class n _ z).2 ((hB _).2 h))
    · exact Or.inr ((mulFour.same_class n _ w).2 ((hB _).2 h))

variable {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- The modules of `0 → M → N → 0`, with `M` at `1` and `N` at `0`. -/
def Two (M N : Type u) : ℤ → Type u
  | .ofNat 0 => N
  | .ofNat 1 => M
  | .ofNat (_ + 2) => PUnit
  | .negSucc _ => PUnit

instance : ∀ n, AddCommGroup (Two M N n)
  | .ofNat 0 => inferInstanceAs (AddCommGroup N)
  | .ofNat 1 => inferInstanceAs (AddCommGroup M)
  | .ofNat (_ + 2) => inferInstanceAs (AddCommGroup PUnit)
  | .negSucc _ => inferInstanceAs (AddCommGroup PUnit)

instance : ∀ n, Module R (Two M N n)
  | .ofNat 0 => inferInstanceAs (Module R N)
  | .ofNat 1 => inferInstanceAs (Module R M)
  | .ofNat (_ + 2) => inferInstanceAs (Module R PUnit)
  | .negSucc _ => inferInstanceAs (Module R PUnit)

/-- Second example: one linear map `f : M → N`, continued by zeros on both sides. -/
abbrev twoTerm (f : M →ₗ[R] N) : Cplx.{u} R where
  C := Two M N
  d
    | .ofNat 0 => f
    | .ofNat (_ + 1) => 0
    | .negSucc _ => 0
  d_d
    | .ofNat 0, _ => map_zero f
    | .ofNat (_ + 1), _ => rfl
    | .negSucc _, _ => rfl

/-- `H₁ = ker f`: the class of a cycle corresponds to the cycle. -/
theorem twoTerm_H1 (f : M →ₗ[R] N) :
    ∃ e : LinearMap.ker f ≃ₗ[R] (twoTerm f).H 0, ∀ x, e x = Submodule.Quotient.mk x := by
  have hB : ((twoTerm f).B 0).submoduleOf ((twoTerm f).Z 0) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    exact Subtype.ext hy.symm
  exact ⟨(Submodule.quotEquivOfEqBot _ hB).symm, fun _ => rfl⟩

/-- `H₀ = coker f`: the class of an element of `N` corresponds to its class modulo `f(M)`. -/
theorem twoTerm_H0 (f : M →ₗ[R] N) :
    ∃ e : (twoTerm f).H (-1) ≃ₗ[R] (N ⧸ LinearMap.range f),
      ∀ x : (twoTerm f).Z (-1), e (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (show N from x.1) := by
  have hZ : (twoTerm f).Z (-1) = ⊤ := eq_top_iff.2 fun x _ => rfl
  let e₀ : (twoTerm f).Z (-1) ≃ₗ[R] N := (LinearEquiv.ofEq _ _ hZ).trans Submodule.topEquiv
  refine ⟨Submodule.Quotient.equiv _ (LinearMap.range f) e₀ ?_, fun _ => rfl⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hZ ▸ Submodule.mem_top⟩, hx, rfl⟩

/-- `mod.sequences.complex`: boundaries are cycles, classes, exactness, and the two examples. -/
theorem complex_and_homology :
    (∀ K : Cplx.{u} R, ∀ n, K.B n ≤ K.Z n ∧
      (∀ x y : K.Z n, (Submodule.Quotient.mk x : K.H n) = Submodule.Quotient.mk y ↔
        (x - y : K.C (n + 1)) ∈ K.B n) ∧
      (Function.Exact (K.d (n + 1)) (K.d n) ↔ Subsingleton (K.H n))) ∧
    (∀ n, ((mulFour.Z n : Set (ZMod 8)) = {0, 2, 4, 6}) ∧
      ((mulFour.B n : Set (ZMod 8)) = {0, 4}) ∧ Nat.card (mulFour.H n) = 2) ∧
    (∀ f : M →ₗ[R] N,
      (∃ e : LinearMap.ker f ≃ₗ[R] (twoTerm f).H 0, ∀ x, e x = Submodule.Quotient.mk x) ∧
      ∃ e : (twoTerm f).H (-1) ≃ₗ[R] (N ⧸ LinearMap.range f),
        ∀ x : (twoTerm f).Z (-1), e (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (show N from x.1)) :=
  ⟨fun K n => ⟨K.B_le_Z n, K.same_class n, K.exact_iff n⟩, mulFour_homology,
    fun f => ⟨twoTerm_H1 f, twoTerm_H0 f⟩⟩

end Complexes

/-! ## Networks -/

open Finsupp Graph

variable (k : Type*) [Field k]

/-- Counting components: a surjective labelling that is constant along edges, and whose fibres are
connected, has as many values as there are components. -/
theorem card_comp {V E ι : Type*} {s t : E → V} (p : V → ι) (hp : p.Surjective)
    (he : ∀ e, p (s e) = p (t e)) (hc : ∀ v w, p v = p w → ∃ l, IsWalk s t v l w) :
    Nat.card (Comp s t) = Nat.card ι := by
  have hle : comp s t ≤ Setoid.ker p := by
    intro v w h
    induction h with
    | rel v w h => obtain ⟨e, rfl, rfl⟩ := h; exact he e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift p fun _ _ h => hle h) ⟨?_, ?_⟩)
  · rintro ⟨v⟩ ⟨w⟩ h; exact same_component.2 (hc v w h)
  · intro i; obtain ⟨v, rfl⟩ := hp i; exact ⟨Quotient.mk _ v, rfl⟩

/-- If every vertex can be reached from the vertex with the same label in a list of base points,
the fibres are connected. -/
theorem joined {V E ι : Type*} {s t : E → V} (p : V → ι) (b : ι → V)
    (h : ∀ v, ∃ l, IsWalk s t (b (p v)) l v) (v w : V) (hvw : p v = p w) :
    ∃ l, IsWalk s t v l w := by
  obtain ⟨l, hl⟩ := h v
  obtain ⟨l', hl'⟩ := h w
  obtain ⟨m, hm⟩ := hl.reverse
  exact ⟨m ++ l', hm.append (hvw ▸ hl')⟩

/-! ### A triangle: `a : 1 → 2`, `b : 2 → 3`, `c : 1 → 3`, vertices and edges numbered from `0` -/

abbrev ts : Fin 3 → Fin 3 := ![0, 1, 0]
abbrev tt : Fin 3 → Fin 3 := ![1, 2, 2]

theorem triangle_d (x y z : k) :
    d ts tt k (single 0 x + single 1 y + single 2 z) =
      single 0 (-(x + z)) + single 1 (x - y) + single 2 (y + z) := by
  ext v
  rw [d_apply]
  fin_cases v <;> simp [Fin.sum_univ_three, Finsupp.single_apply] <;> ring

theorem triangle_ker (x y z : k) :
    single 0 x + single 1 y + single 2 z ∈ H1 ts tt k ↔ y = x ∧ z = -x := by
  rw [LinearMap.mem_ker, triangle_d]
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨by linear_combination -h1, by linear_combination -h0⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem triangle_span :
    H1 ts tt k = Submodule.span k {single 0 1 + single 1 1 - single 2 (1 : k)} := by
  ext z
  have hz : z = single 0 (z 0) + single 1 (z 1) + single 2 (z 2) := by
    ext i; fin_cases i <;> simp
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    rw [hz, triangle_ker] at h
    refine ⟨z 0, ?_⟩
    ext i; fin_cases i <;> simp [h.1, h.2]
  · rintro ⟨a, rfl⟩
    have := (triangle_ker k a a (-a)).2 ⟨rfl, rfl⟩
    convert this using 1
    ext i; fin_cases i <;> simp

/-- The spanning element belongs to the walk along `a` and `b` and back along `c`. -/
theorem triangle_walk : IsLoop ts tt [(0, true), (1, true), (2, false)] ∧
    walkSum k [((0 : Fin 3), true), (1, true), (2, false)] =
      single 0 1 + single 1 1 - single 2 1 := by
  refine ⟨⟨by simp, ⟨0, by simp [IsWalk, src, tgt]⟩, by decide⟩, ?_⟩
  simp [walkSum]; abel

theorem triangle_comp : Nat.card (Comp ts tt) = 1 := by
  rw [card_comp (fun _ => (0 : Fin 1)) (fun i => ⟨0, Subsingleton.elim _ _⟩) (fun _ => rfl)
    (joined _ (fun _ => 0) fun v => ?_)]
  · simp
  · fin_cases v
    exacts [⟨[], rfl⟩, ⟨[(0, true)], by simp [IsWalk, src, tgt]⟩,
      ⟨[(2, true)], by simp [IsWalk, src, tgt]⟩]

theorem triangle_dim : Module.finrank k (H1 ts tt k) = 1 := by
  have := finrank_H1 (s := ts) (t := tt) k
  rw [triangle_comp] at this; simpa using this

/-! ### A square `0, 1, 2, 3` with its four sides `0 → 1 → 2 → 3 → 0` and the diagonal `0 → 2` -/

abbrev qs : Fin 5 → Fin 4 := ![0, 1, 2, 3, 0]
abbrev qt : Fin 5 → Fin 4 := ![1, 2, 3, 0, 2]

/-- The first triangle passes the diagonal backwards. -/
abbrev tri₁ : List (Fin 5 × Bool) := [(0, true), (1, true), (4, false)]
/-- The second triangle passes the diagonal forwards. -/
abbrev tri₂ : List (Fin 5 × Bool) := [(4, true), (2, true), (3, true)]
/-- The walk round the square. -/
abbrev round : List (Fin 5 × Bool) := [(0, true), (1, true), (2, true), (3, true)]

theorem square_loops : IsLoop qs qt tri₁ ∧ IsLoop qs qt tri₂ ∧ IsLoop qs qt round := by
  refine ⟨⟨by simp, ⟨0, ?_⟩, by decide⟩, ⟨by simp, ⟨0, ?_⟩, by decide⟩,
    ⟨by simp, ⟨0, ?_⟩, by decide⟩⟩ <;> simp [IsWalk, src, tgt]

theorem square_dim : Module.finrank k (H1 qs qt k) = 2 := by
  have hc : Nat.card (Comp qs qt) = 1 := by
    rw [card_comp (fun _ => (0 : Fin 1)) (fun i => ⟨0, Subsingleton.elim _ _⟩) (fun _ => rfl)
      (joined _ (fun _ => 0) fun v => ?_)]
    · simp
    · fin_cases v
      exacts [⟨[], rfl⟩, ⟨[(0, true)], by simp [IsWalk, src, tgt]⟩,
        ⟨[(4, true)], by simp [IsWalk, src, tgt]⟩, ⟨[(3, false)], by simp [IsWalk, src, tgt]⟩]
  have := finrank_H1 (s := qs) (t := qt) k
  rw [hc] at this
  simp at this; omega

/-- In a subspace of dimension `2` two linearly independent vectors form a basis. -/
theorem pair_basis {U : Type*} [AddCommGroup U] [Module k U] {W : Submodule k U} {x y : U}
    (hx : x ∈ W) (hy : y ∈ W) (hd : Module.finrank k W = 2)
    (h : ∀ a b : k, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ b : Module.Basis (Fin 2) k W, (b 0 : U) = x ∧ (b 1 : U) = y := by
  have li : LinearIndependent k ![(⟨x, hx⟩ : W), ⟨y, hy⟩] :=
    LinearIndependent.pair_iff.2 fun a b e => h a b (congrArg Subtype.val e)
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp [hd]), by simp, by simp⟩

/-- The two triangles give a basis of `H₁`. -/
theorem square_basis : ∃ b : Module.Basis (Fin 2) k (H1 qs qt k),
    (b 0 : Fin 5 →₀ k) = walkSum k tri₁ ∧ (b 1 : Fin 5 →₀ k) = walkSum k tri₂ := by
  refine pair_basis k (square_loops.1.2.1.elim fun _ => walkSum_mem_H1 k)
    (square_loops.2.1.2.1.elim fun _ => walkSum_mem_H1 k) (square_dim k) fun a b h => ?_
  have e0 := DFunLike.congr_fun h 0
  have e2 := DFunLike.congr_fun h 2
  simp [walkSum] at e0 e2
  exact ⟨e0, e2⟩

/-- The walk round the square is the sum of the walks round the two triangles. -/
theorem square_sum : walkSum k round = walkSum k tri₁ + walkSum k tri₂ := by
  simp [walkSum]; abel

/-! ### The triangle, and beside it two vertices `3, 4` joined by the edge `3` -/

abbrev bs : Fin 4 → Fin 5 := ![0, 1, 0, 3]
abbrev bt : Fin 4 → Fin 5 := ![1, 2, 2, 4]

theorem islands_comp : Nat.card (Comp bs bt) = 2 := by
  rw [card_comp (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) (by decide) (by decide)
    (joined _ ![0, 3] fun v => ?_)]
  · simp
  · fin_cases v
    exacts [⟨[], rfl⟩, ⟨[(0, true)], by simp [IsWalk, src, tgt]⟩,
      ⟨[(2, true)], by simp [IsWalk, src, tgt]⟩, ⟨[], rfl⟩,
      ⟨[(3, true)], by simp [IsWalk, src, tgt]⟩]

theorem islands_dim : Module.finrank k (H1 bs bt k) = 1 := by
  have := finrank_H1 (s := bs) (t := bt) k
  rw [islands_comp] at this
  simp at this; omega

/-- The bridge has the coefficient `0` in every element of the kernel. -/
theorem bridge_coeff (z : Fin 4 →₀ k) (hz : z ∈ H1 bs bt k) : z 3 = 0 := by
  have h := d_apply (s := bs) (t := bt) k z 4
  rw [LinearMap.mem_ker.1 hz] at h
  simpa [Fin.sum_univ_four, eq_comm] using h

/-- The bridge takes part in no loop. -/
theorem bridge_no_loop (l : List (Fin 4 × Bool)) (h : IsLoop bs bt l) : 3 ∉ l.map Prod.fst := by
  intro h3
  obtain ⟨x, hx, hx3⟩ := List.mem_map.1 h3
  obtain ⟨-, ⟨v, hv⟩, hn⟩ := h
  exact walkSum_ne_zero_of_mem ℚ hn hx (hx3 ▸ bridge_coeff ℚ _ (walkSum_mem_H1 ℚ hv))

/-! ### Electric networks -/

/-- Among finitely many coordinates that determine the vectors of `W` there are `dim W` that
determine them and can be prescribed at will. -/
theorem free_coordinates {E W : Type*} [Finite E] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (f : E → Module.Dual k W) (hf : ∀ z, (∀ e, f e z = 0) → z = 0) :
    ∃ S : Finset E, S.card = Module.finrank k W ∧ ∀ c : E → k, ∃! z, ∀ e ∈ S, f e z = c e := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' k f
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let ρ : W →ₗ[k] (κ → k) := LinearMap.pi fun i => f (a i)
  have inj : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero ρ).2 fun z hz => hf z fun e => ?_
    have hle : Submodule.span k (Set.range (f ∘ a)) ≤
        LinearMap.ker (Module.Dual.eval k W z) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact congrFun hz i
    exact hle (hsp ▸ Submodule.subset_span ⟨e, rfl⟩)
  have card : Module.finrank k W = Fintype.card κ := by
    apply le_antisymm
    · simpa using LinearMap.finrank_le_finrank_of_injective inj
    · exact hli.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq
  have surj : Function.Surjective ρ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using card)).1 inj
  refine ⟨Finset.univ.map ⟨a, ha⟩, by simpa using card.symm, fun c => ?_⟩
  obtain ⟨z, hz⟩ := surj (c ∘ a)
  refine ⟨z, fun e he => ?_, fun y hy => inj (hz ▸ funext fun i => ?_)⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 he
    exact congrFun hz i
  · exact hy (a i) (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)

section Electric

variable {V E : Type*} [Fintype E] [DecidableEq V] (s t : E → V)

/-- `H₁` is the space of currents without a source: at each vertex as much flows in as out. -/
theorem current_iff (z : E →₀ k) : z ∈ H1 s t k ↔
    ∀ v, ∑ e with t e = v, z e = ∑ e with s e = v, z e := by
  rw [LinearMap.mem_ker, Finsupp.ext_iff]
  refine forall_congr' fun v => ?_
  rw [d_apply]
  simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, sub_eq_zero]

omit [DecidableEq V] in
/-- There are `dim H₁` edges on which the currents can be prescribed at will, and these determine
the current without a source. -/
theorem free_currents : ∃ S : Finset E, S.card = Module.finrank k (H1 s t k) ∧
    ∀ c : E → k, ∃! z, z ∈ H1 s t k ∧ ∀ e ∈ S, z e = c e := by
  obtain ⟨S, hS, h⟩ := free_coordinates k (W := H1 s t k)
    (fun e => { toFun := fun z => z.1 e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    (fun z hz => Subtype.ext (Finsupp.ext hz))
  refine ⟨S, hS, fun c => ?_⟩
  obtain ⟨z, hz, hu⟩ := h c
  exact ⟨z.1, ⟨z.2, hz⟩, fun y hy => congrArg Subtype.val (hu ⟨y, hy.1⟩ hy.2)⟩

end Electric

/-! ### The grid with nine vertices, three by three

The vertex `(i, j)` lies in row `i` and column `j`. The edges `0, …, 5` go to the right, row after
row, and the edges `6, …, 11` go down, row after row. -/

abbrev gs : Fin 12 → Fin 3 × Fin 3 :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
abbrev gt : Fin 12 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- The edges are the steps to the next column and to the next row, each of them once. -/
theorem grid_edges : (∀ v w, (∃ e, gs e = v ∧ gt e = w) ↔
      (w.1 = v.1 ∧ w.2.val = v.2.val + 1) ∨ (w.2 = v.2 ∧ w.1.val = v.1.val + 1)) ∧
    Function.Injective fun e => (gs e, gt e) := by
  unfold Function.Injective
  decide

/-- The walks round the four small squares: right, down, left, up. -/
abbrev small : Fin 4 → List (Fin 12 × Bool) :=
  ![[(0, true), (7, true), (2, false), (6, false)], [(1, true), (8, true), (3, false), (7, false)],
    [(2, true), (10, true), (4, false), (9, false)], [(3, true), (11, true), (5, false),
      (10, false)]]

theorem small_walk (i : Fin 4) : IsWalk gs gt (![(0, 0), (0, 1), (1, 0), (1, 1)] i) (small i)
    (![(0, 0), (0, 1), (1, 0), (1, 1)] i) := by
  fin_cases i <;> simp [IsWalk, src, tgt]

theorem small_loop (i : Fin 4) : IsLoop gs gt (small i) :=
  ⟨by fin_cases i <;> simp, ⟨_, small_walk i⟩, by fin_cases i <;> decide⟩

theorem grid_comp : Nat.card (Comp gs gt) = 1 := by
  rw [card_comp (fun _ => (0 : Fin 1)) (fun i => ⟨(0, 0), Subsingleton.elim _ _⟩) (fun _ => rfl)
    (joined _ (fun _ => (0, 0)) fun v => ?_)]
  · simp
  · -- along the first row, then down
    have row : ∀ j : Fin 3, ∃ l, IsWalk gs gt (0, 0) l (0, j) := by
      intro j; fin_cases j
      exacts [⟨[], rfl⟩, ⟨[(0, true)], by simp [IsWalk, src, tgt]⟩,
        ⟨[(0, true), (1, true)], by simp [IsWalk, src, tgt]⟩]
    have col : ∀ i j : Fin 3, ∃ l, IsWalk gs gt (0, j) l (i, j) := by
      intro i j; fin_cases i
      · exact ⟨[], rfl⟩
      · fin_cases j
        exacts [⟨[(6, true)], by simp [IsWalk, src, tgt]⟩,
          ⟨[(7, true)], by simp [IsWalk, src, tgt]⟩, ⟨[(8, true)], by simp [IsWalk, src, tgt]⟩]
      · fin_cases j
        exacts [⟨[(6, true), (9, true)], by simp [IsWalk, src, tgt]⟩,
          ⟨[(7, true), (10, true)], by simp [IsWalk, src, tgt]⟩,
          ⟨[(8, true), (11, true)], by simp [IsWalk, src, tgt]⟩]
    obtain ⟨l, hl⟩ := row v.2
    obtain ⟨l', hl'⟩ := col v.1 v.2
    exact ⟨l ++ l', hl.append hl'⟩

/-- `12 - 9 + 1 = 4`. -/
theorem grid_dim : Module.finrank k (H1 gs gt k) = 4 := by
  have := finrank_H1 (s := gs) (t := gt) k
  rw [grid_comp] at this
  simp at this; omega

/-- In a subspace of dimension `n` a family of `n` linearly independent vectors is a basis. -/
theorem family_basis {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    {W : Submodule k U} {n : ℕ} {x : Fin n → U} (hx : ∀ i, x i ∈ W) (hd : Module.finrank k W = n)
    (h : ∀ a : Fin n → k, ∑ i, a i • x i = 0 → ∀ i, a i = 0) :
    ∃ b : Module.Basis (Fin n) k W, ∀ i, (b i : U) = x i := by
  have li : LinearIndependent k x := Fintype.linearIndependent_iff.2 h
  have li' : LinearIndependent k fun i => (⟨x i, hx i⟩ : W) :=
    LinearIndependent.of_comp W.subtype li
  exact ⟨Module.Basis.mk li' (li'.span_eq_top_of_card_eq_finrank' (by simp [hd])).ge,
    fun i => by simp⟩

/-- The walks round the four small squares form a basis: each contains an outer side that the
others do not. -/
theorem grid_basis : ∃ b : Module.Basis (Fin 4) k (H1 gs gt k),
    ∀ i, (b i : Fin 12 →₀ k) = walkSum k (small i) := by
  refine family_basis k (fun i => walkSum_mem_H1 k (small_walk i)) (grid_dim k) fun a h => ?_
  rw [Fin.sum_univ_four] at h
  have e0 := DFunLike.congr_fun h 0
  have e1 := DFunLike.congr_fun h 1
  have e2 := DFunLike.congr_fun h 4
  have e3 := DFunLike.congr_fun h 5
  simp [walkSum] at e0 e1 e2 e3
  intro i; fin_cases i
  exacts [e0, e1, e2, e3]

/-- `mod.sequences.eg-networks`, all four parts. -/
theorem networks :
    ((∀ x y z : k, d ts tt k (single 0 x + single 1 y + single 2 z) =
        single 0 (-(x + z)) + single 1 (x - y) + single 2 (y + z)) ∧
      (∀ x y z : k, single 0 x + single 1 y + single 2 z ∈ H1 ts tt k ↔ y = x ∧ z = -x) ∧
      H1 ts tt k = Submodule.span k {single 0 1 + single 1 1 - single 2 (1 : k)} ∧
      Nat.card (Comp ts tt) = 1 ∧ Module.finrank k (H1 ts tt k) = 1) ∧
    (Module.finrank k (H1 qs qt k) = 2 ∧
      (∃ b : Module.Basis (Fin 2) k (H1 qs qt k),
        (b 0 : Fin 5 →₀ k) = walkSum k tri₁ ∧ (b 1 : Fin 5 →₀ k) = walkSum k tri₂) ∧
      (IsLoop qs qt tri₁ ∧ IsLoop qs qt tri₂ ∧ IsLoop qs qt round) ∧
      walkSum k round = walkSum k tri₁ + walkSum k tri₂) ∧
    (Nat.card (Comp bs bt) = 2 ∧ Module.finrank k (H1 bs bt k) = 1 ∧
      (∀ l, IsLoop bs bt l → 3 ∉ l.map Prod.fst) ∧ ∀ z ∈ H1 bs bt k, z 3 = 0) ∧
    (∀ (V E : Type) [Fintype E] [DecidableEq V] (s t : E → V),
      (∀ z, z ∈ H1 s t k ↔ ∀ v, ∑ e with t e = v, z e = ∑ e with s e = v, z e) ∧
      ∃ S : Finset E, S.card = Module.finrank k (H1 s t k) ∧
        ∀ c : E → k, ∃! z, z ∈ H1 s t k ∧ ∀ e ∈ S, z e = c e) ∧
    -- the grid
    (((∀ v w, (∃ e, gs e = v ∧ gt e = w) ↔
          (w.1 = v.1 ∧ w.2.val = v.2.val + 1) ∨ (w.2 = v.2 ∧ w.1.val = v.1.val + 1)) ∧
        Function.Injective fun e => (gs e, gt e)) ∧
      Fintype.card (Fin 3 × Fin 3) = 9 ∧ Nat.card (Comp gs gt) = 1 ∧
      Module.finrank k (H1 gs gt k) = 4 ∧ (∀ i, IsLoop gs gt (small i)) ∧
      ∃ b : Module.Basis (Fin 4) k (H1 gs gt k),
        ∀ i, (b i : Fin 12 →₀ k) = walkSum k (small i)) :=
  ⟨⟨triangle_d k, triangle_ker k, triangle_span k, triangle_comp, triangle_dim k⟩,
    ⟨square_dim k, square_basis k, square_loops, square_sum k⟩,
    ⟨islands_comp, islands_dim k, bridge_no_loop, bridge_coeff k⟩,
    fun _ _ _ _ s t => ⟨current_iff k s t, free_currents k s t⟩,
    ⟨grid_edges, by simp, grid_comp, grid_dim k, small_loop, grid_basis k⟩⟩

end Arche.Lessons.First.W2Sequences.Networks
