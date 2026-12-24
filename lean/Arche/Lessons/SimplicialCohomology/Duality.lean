import Arche.Lessons.SimplicialCohomology.DualCycles
import Arche.Lessons.SimplicialCohomology.Cup
import Arche.Lessons.SimplicialCohomology.Universal
import Arche.Lessons.Forms.Alternating

/-! On a closed surface with an orientation the product of classes of degree 1 is a form without
degenerate directions. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Duality
open Finset Module Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared Subdivision
open CupFormula Cup DualEdges DualCycles Universal
open Arche.Lessons.Morse.HeightsSurface (IsSurface)

section step3
variable {R : Type} [CommRing R] {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

/-- The increasing list of the vertices gives the basis element. -/
lemma bs_sx {n : ℕ} {s : Face K (n+1)} (l : List V) (hl : l.length = n+1)
    (hK : l.toFinset ∈ K.faces) (h : l.Pairwise (· < ·)) (e : s.val = l.toFinset) :
    bs R s = sx R l hl hK :=
  Subtype.ext ((bs_val _).trans (by rw [e]; exact ReducedChains.basis_word h))

/-- A triangle has three vertices `v₀ < v₁ < v₂`. -/
lemma sorted (t : Face K 3) : ∃ v₀ v₁ v₂ : V, v₀ < v₁ ∧ v₁ < v₂ ∧ t.val = [v₀, v₁, v₂].toFinset := by
  have h := ReducedChains.ordered_sorted t.val
  have l : (ordered t.val).length = 3 := by simp [ordered, t.property.2]
  have e := ordered_set t.val
  obtain ⟨a, b, c, g⟩ := List.length_eq_three.mp l
  rw [g] at h e
  have h' : (a < b ∧ a < c) ∧ b < c := by simpa using h
  exact ⟨a, b, c, h'.1.1, h'.2, e.symm⟩

/-- The value of a cochain of degree 1, extended by 0 to chains of other degrees. -/
def ext1 (b : (chains R K).Co 1) : E R V →ₗ[R] R := b.comp (proj R K 1)
lemma ext1_val (b : (chains R K).Co 1) (x : (chains R K).X 1) : ext1 b x.val = b x :=
  congrArg b (proj_val x)

omit [Finite V] in
lemma max_eq {s : Finset V} (h : s.Nonempty) {a : V} (ha : a ∈ s) (g : ∀ x ∈ s, x ≤ a) :
    s.max' h = a := le_antisymm (max'_le _ _ _ g) (le_max' _ _ ha)

/-- Only the edge `{v₀,v₁}` of `t` contributes, since `λ` sends the other two edges and `t` to `v₂`. -/
lemma contribution (a b : (chains R K).Co 1) (t : Face K 3) :
    ∑ e : Face K 2, inc R t.val e.val * a (bs R e) *
      ext1 b (word R [last K (pt e), last K (pt t)]) =
    cup (ofOrder K) (show 1 + 1 = 2 from rfl) a b (bs R t) := by
  obtain ⟨v₀, v₁, v₂, h₁, h₂, e⟩ := sorted t
  have hK : [v₀, v₁, v₂].toFinset ∈ K.faces := e ▸ t.property.1
  have h₀ := h₁.trans h₂
  let G : (chains R K).X 1 →ₗ[R] R := (faceBasis R K 2).constr R fun e =>
    a (bs R e) * ext1 b (word R [last K (pt e), last K (pt t)])
  have hG : ∀ e, G (bs R e) = a (bs R e) * ext1 b (word R [last K (pt e), last K (pt t)]) :=
    fun e => (faceBasis R K 2).constr_basis _ _ _
  have lt : last K (pt t) = v₂ := max_eq _ (by change v₂ ∈ t.val; rw [e]; simp) (by
    intro x hx
    change x ∈ t.val at hx
    rw [e] at hx
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert,
      mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h₀.le
    · exact h₂.le
    · exact le_rfl)
  have pair : ∀ x y : V, x < y → ∀ h : [x, y].toFinset ∈ K.faces,
      G (sx R [x, y] rfl h) = a (sx R [x, y] rfl h) * ext1 b (word R [y, v₂]) := by
    intro x y l h
    let s : Face K 2 := ⟨[x, y].toFinset, h, by simp [card_pair l.ne]⟩
    have q := bs_sx (R := R) (s := s) [x, y] rfl h (by simpa using l) rfl
    have ls : last K (pt s) = y := max_eq _ (by simp [pt, s]) (by simp [pt, s, l.le])
    rw [← q, hG, ls, lt]
  have lhs : ∑ e : Face K 2, inc R t.val e.val * a (bs R e) *
      ext1 b (word R [last K (pt e), last K (pt t)]) = G ((chains R K).bd 1 (bs R t)) := by
    rw [bd_bs, map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [map_smul, hG, smul_eq_mul, mul_assoc]
  have p : [v₀, v₁, v₂].Pairwise (· < ·) := by simp [h₁, h₂, h₀]
  rw [lhs, bs_sx [v₀, v₁, v₂] rfl hK p e, bd_triangle, map_add, map_sub, pair _ _ h₂, pair _ _ h₀,
    pair _ _ h₁, word_zero R (by simp : ¬ [v₂, v₂].Nodup), map_zero, mul_zero, mul_zero, sub_zero,
    zero_add, cup_triangle (ofOrder K) a b v₀ v₁ v₂ hK p]
  congr 1
  exact ext1_val b (sx R [v₁, v₂] rfl (sub_face (by simp) hK))

/-- Step 3. `(a ∪ b)[K] = (λ*b)(Θ(a))`. -/
theorem step3 (ε : Face K 3 → R) (a b : (chains R K).Co 1) :
    cup (ofOrder K) (show 1 + 1 = 2 from rfl) a b (whole ε) =
      b ((pushHom last_map).f 1 (Θ ε a)) := by
  rw [← ext1_val, push_val, whole, map_sum]
  change _ = ext1 b (push R (last K) (flag (coeff ε a)))
  simp only [flag, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_smul, ← contribution, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  split
  · rw [map_smul, map_smul, Boundary.onWord, smul_eq_mul, coeff]
    simp only [List.map_cons, List.map_nil]
    ring
  · next h => rw [inc_zero h]; simp

/-- In the characteristic 2 the sum of all triangles is a cycle, since each edge lies in two
triangles. -/
theorem char_two (hK : IsSurface K) [CharP R 2] :
    (chains R K).bd 1 (whole fun _ => 1) = 0 := by
  refine (whole_cycle _).mpr fun e => ?_
  have two0 : (1 : R) + 1 = 0 := CharTwo.add_self_eq_zero 1
  obtain ⟨t, t', n, h, h', only⟩ := two hK e
  have := sum_two n h h' only fun s : Face K 3 => inc R s.val e.val
  have unit : ∀ s : Face K 3, e.val ⊆ s.val → inc R s.val e.val = 1 := fun s g => by
    rcases inc_unit (R := R) g (by rw [s.property.2, e.property.2]) with a | a
    · exact a
    · rw [a, CharTwo.neg_eq]
  rw [unit t h, unit t' h', two0] at this
  rw [← this]
  refine sum_congr rfl fun s _ => ?_
  split
  · rw [one_mul]
  · next g => rw [inc_zero g, mul_zero]
end step3

section step4
variable {R : Type} [Field R] {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

/-- The form `⟨x,y⟩ = (x ∪ y)[K]` for a cycle `[K]`. -/
def form (o : Directions K) (z : (chains R K).Z 2) : LinearMap.BilinForm R ((chains R K).HC 1) :=
  (prod o (show 1 + 1 = 2 from rfl)).compr₂ ((pairing (chains R K) 2).flip (Cx.hcl z))

lemma form_apply (o : Directions K) (z : (chains R K).Z 2) (x y : (chains R K).HC 1) :
    form o z x y = pairing (chains R K) 2 (prod o (show 1 + 1 = 2 from rfl) x y) (Cx.hcl z) := rfl

variable {ε : Face K 3 → R} (hε : (chains R K).bd 1 (whole ε) = 0)

/-- `Θ` as a map from cocycles to classes. -/
def Θcl : (chains R K).ZC 1 →ₗ[R] (chains R (bary K)).H 1 where
  toFun a := Cx.hcl ⟨Θ ε a.val, step1 hε a.property⟩
  map_add' a a' := congrArg Cx.hcl (Subtype.ext (Subtype.ext (by
    change flag (coeff ε (a.val + a'.val)) = flag (coeff ε a.val) + flag (coeff ε a'.val)
    rw [flag_add]; congr 1; funext e t
    simp only [coeff, LinearMap.add_apply, mul_add])))
  map_smul' r a := congrArg Cx.hcl (Subtype.ext (Subtype.ext (by
    change flag (coeff ε (r • a.val)) = r • flag (coeff ε a.val)
    rw [flag_smul]; congr 1; funext e t
    simp only [coeff, LinearMap.smul_apply, smul_eq_mul, mul_left_comm])))

/-- Step 3 for classes. -/
lemma evaluation (a b : (chains R K).ZC 1) :
    pairing (chains R (bary K)) 1 ((pushHom last_map).onHC 1 (Cx.ccl b)) (Θcl hε a) =
      form (ofOrder K) ⟨whole ε, hε⟩ (Cx.ccl a) (Cx.ccl b) :=
  (step3 ε a.val b.val).symm

/-- By top.cohomology.subdivision and top.cohomology.universal the `λ*b` give all linear functions on
`H₁(K')`. -/
lemma all_functions (F : (chains R (bary K)).H 1 →ₗ[R] R) :
    ∃ b : (chains R K).ZC 1, pairing _ 1 ((pushHom last_map).onHC 1 (Cx.ccl b)) = F := by
  obtain ⟨y, rfl⟩ := (dual (chains R (bary K)) 1).surjective F
  obtain ⟨_, h⟩ := subdivision K
  obtain ⟨x, rfl⟩ := (h R 1).2.2 y
  obtain ⟨b, rfl⟩ := Cx.ccl_onto x
  exact ⟨b, rfl⟩

/-- `Θ` is well defined on classes. -/
lemma well_defined (a : (chains R K).ZC 1) (h : Cx.ccl a = 0) : Θcl hε a = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff R _).mp fun F => ?_
  obtain ⟨b, rfl⟩ := all_functions F
  rw [evaluation, h, map_zero, LinearMap.zero_apply]

/-- The map `H¹(K) → H₁(K')`. -/
def Θbar : (chains R K).HC 1 →ₗ[R] (chains R (bary K)).H 1 :=
  Submodule.liftQ _ (Θcl hε) fun a ha =>
    LinearMap.mem_ker.mpr (well_defined hε a ((Cx.ccl_zero a).mpr ha))
lemma Θbar_cl (a : (chains R K).ZC 1) : Θbar hε (Cx.ccl a) = Θcl hε a := rfl

/-- Both spaces have the same dimension, so `Θ` is bijective on classes. -/
lemma injective (hK : IsSurface K) (h : ∀ t, ε t = 1 ∨ ε t = -1) :
    Function.Injective (Θbar hε) := by
  have onto : Function.Surjective (Θbar hε) := by
    intro y
    obtain ⟨z, rfl⟩ := Cx.hcl_onto y
    obtain ⟨a, ha, b⟩ := step2 hK h hε z
    exact ⟨Cx.ccl ⟨a, ha⟩, ((Cx.hcl_eq _ _).mpr b).symm⟩
  obtain ⟨_, g⟩ := subdivision K
  have dims : finrank R ((chains R K).HC 1) = finrank R ((chains R (bary K)).H 1) :=
    ((LinearEquiv.ofBijective _ (g R 1).2).finrank_eq.trans
      (dual (chains R (bary K)) 1).finrank_eq).trans Subspace.dual_finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto

/-- The form for the directions of the order has no degenerate directions. -/
lemma nondegenerate (hK : IsSurface K) (h : ∀ t, ε t = 1 ∨ ε t = -1) (x : (chains R K).HC 1)
    (hx : x ≠ 0) : ∃ y, form (ofOrder K) ⟨whole ε, hε⟩ x y ≠ 0 := by
  obtain ⟨a, rfl⟩ := Cx.ccl_onto x
  by_contra! all
  refine hx (injective hε hK h ?_)
  rw [map_zero]
  refine (Module.forall_dual_apply_eq_zero_iff R _).mp fun F => ?_
  obtain ⟨b, rfl⟩ := all_functions F
  exact (evaluation hε a b).trans (all _)

/-- top.cohomology.duality.proof. `K` is a finite complex in which the neighbours of each vertex form
a cycle, and `R` is a field. In the characteristic 2 the sum of all triangles is a cycle. For each
cycle `[K] = ∑ ε_t t` with all `ε_t = ±1` the form `⟨x,y⟩ = (x ∪ y)[K]` on `H¹(K;R)` is bilinear, and
for each `x ≠ 0` there is `y` with `⟨x,y⟩ ≠ 0`. If the characteristic is not 2, `dim H¹(K;R)` is
even. The product may be formed with any directions of the edges. -/
theorem duality (K : Complex V) (hK : IsSurface K) (R : Type) [Field R] :
    (CharP R 2 → (chains R K).bd 1 (whole fun _ => 1) = 0) ∧
    ∀ (ε : Face K 3 → R) (_ : ∀ t, ε t = 1 ∨ ε t = -1) (hε : (chains R K).bd 1 (whole ε) = 0),
      (∀ o : Directions K, ∃ B : LinearMap.BilinForm R ((chains R K).HC 1),
        (∀ x y, B x y = pairing (chains R K) 2 (prod o (show 1 + 1 = 2 from rfl) x y)
          (Cx.hcl ⟨whole ε, hε⟩)) ∧
        ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) ∧
      (¬ CharP R 2 → Even (finrank R ((chains R K).HC 1))) := by
  refine ⟨fun _ => char_two hK, fun ε h hε => ⟨fun o => ⟨form o ⟨whole ε, hε⟩, fun _ _ => rfl, ?_⟩,
    fun char => ?_⟩⟩
  · intro x hx
    obtain ⟨y, hy⟩ := nondegenerate hε hK h x hx
    refine ⟨y, ?_⟩
    rwa [form_apply, independent o (ofOrder K)]
  · have two0 : (2 : R) ≠ 0 := fun e => char (CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero e)
    let B := form (ofOrder K) (⟨whole ε, hε⟩ : (chains R K).Z 2)
    have alt : ∀ x, B x x = 0 := by
      intro x
      have e := exchange (R := R) (ofOrder K) (show 1 + 1 = 2 from rfl) rfl x x
      rw [mul_one, pow_one, neg_one_smul] at e
      have : B x x = -B x x := by
        change pairing _ 2 _ _ = -pairing _ 2 _ _
        nth_rewrite 1 [e]
        rw [map_neg, LinearMap.neg_apply]
      have : (2 : R) * B x x = 0 := by linear_combination this
      exact (mul_eq_zero.mp this).resolve_left two0
    refine (Arche.Lessons.Forms.Alternating.alternating B alt fun x _ hx => ?_).2
    by_contra n
    obtain ⟨y, hy⟩ := nondegenerate hε hK h x n
    exact hy (hx y trivial)
end step4
end Arche.Lessons.SimplicialCohomology.Duality
