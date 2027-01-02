import Arche.Lessons.Next.N4Sheets.Cubic
import Arche.Lessons.Next.N4Sheets.Roots
import Arche.Lessons.Next.N4Turns.TwoNails
import Arche.Lessons.Coverings.HomotopyLifting

set_option autoImplicit false

/-! `x.top.sheets.cardano.solution`: one layer of roots is not enough for a cubic. -/

open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Next.N4Sheets.Cardano
open Set Topology
open Arche.Lessons.Coverings Arche.Lessons.Loops
open Arche.Lessons.Next.N4Turns
open TwoNails (O a b γ Leads along_a leads_b leads_γ roots_zero)
open FollowRoots (X)

/-! ### Step 1 -/

/-- Cardano's formula, for each value `s` of the square root. -/
theorem partA {w s : ℂ} (hw : w ∈ Cubic.B) (hs : s ^ 2 = w ^ 2 - 4) :
    {z : ℂ | z ^ 3 - 3 * z = w} = (fun u => u + 1 / u) '' {u | u ^ 3 = (w + s) / 2} ∧
    InjOn (fun u : ℂ => u + 1 / u) {u | u ^ 3 = (w + s) / 2} ∧
    {u : ℂ | u ^ 3 = (w + s) / 2}.ncard = 3 := by
  set v := (w + s) / 2 with hv
  have e : v ^ 2 - w * v + 1 = 0 := by rw [hv]; linear_combination hs / 4
  have v0 : v ≠ 0 := by intro h; rw [h] at e; norm_num at e
  have vw : v + 1 / v = w := by field_simp; linear_combination e
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq v (n := 3) (by norm_num)
  have u0 : u₀ ≠ 0 := by rintro rfl; exact v0 (by rw [← hu₀]; norm_num)
  have g0 : Cubic.g u₀ = w := by rw [Cubic.g_eq, hu₀]; exact vw
  have mem : u₀ ∈ Cubic.Ehat := ⟨u0, (Cubic.g_mem u0).1 (g0 ▸ hw)⟩
  have cubes : {u : ℂ | u ^ 3 = v} = range fun k => Cubic.w k * u₀ := by
    ext u
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := Cubic.cube_roots u0 (h.trans hu₀.symm)
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      change (Cubic.w k * u₀) ^ 3 = v
      rw [mul_pow, Cubic.w_cube, one_mul, hu₀]
  have roots := Cubic.partB mem
  rw [g0] at roots
  refine ⟨?_, ?_, ?_⟩
  · rw [cubes, ← range_comp]; exact roots
  · rw [cubes]
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
    exact congrArg (Cubic.w · * u₀) (Cubic.roots_ne mem h)
  · rw [cubes, ← image_univ, ncard_image_of_injective _ fun j k h =>
      Cubic.w_inj (mul_right_cancel₀ u0 h), ncard_univ, Nat.card_zmod]

/-! ### Step 2 -/

theorem partB : Leads γ TwoNails.r (-TwoNails.r) ∧ Leads γ (-TwoNails.r) 0 ∧
    Leads γ 0 TwoNails.r :=
  ⟨((along_a.1.trans leads_b.2.2).trans along_a.2.2.symm).trans leads_b.1.symm,
    ((along_a.2.2.trans leads_b.2.1).trans along_a.1.symm).trans leads_b.2.1.symm,
    ((along_a.2.1.trans leads_b.1).trans along_a.2.1.symm).trans leads_b.2.2.symm⟩

/-- No root comes back. -/
theorem moves (z : C(I, ℂ)) (h : ∀ s, z s ^ 3 - 3 * z s = γ s) : z 1 ≠ z 0 := by
  have l : Leads γ (z 0) (z 1) := ⟨z, rfl, rfl, h⟩
  have r0 := TwoNails.r_ne
  intro e
  rw [e] at l
  have h0 : FollowRoots.cub (z 0) = 0 := (h 0).trans (congrArg Subtype.val γ.source)
  rcases roots_zero.1 h0 with k | k | k <;> rw [k] at l
  · exact r0 (partB.2.2.unique l)
  · exact r0 (neg_eq_self.1 (partB.1.unique l))
  · exact r0 (neg_eq_zero.1 (partB.2.1.unique l).symm)

/-! ### Step 3 -/

lemma deg_symm {c : Circle} (α : Path c c) :
    CircleIntegers.deg α.symm = -CircleIntegers.deg α := by
  have h := CircleIntegers.deg_eq α.symm (a := fun s => CircleIntegers.lift α (σ s))
    (by fun_prop) (fun s => CircleIntegers.e_lift α _)
  have h1 := CircleIntegers.lift_one α
  have h0 := CircleIntegers.lift_zero α
  simp only [unitInterval.symm_one, unitInterval.symm_zero, h1, h0] at h
  have : ((-CircleIntegers.deg α : ℤ) : ℝ) = CircleIntegers.deg α.symm := by
    push_cast; linarith
  exact_mod_cast this.symm

variable (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0)

/-- Along `γ` a function without zeros makes no turns. -/
lemma no_turns : Roots.W f hf γ = 0 := by
  have t (α β : Path O O) : Roots.W f hf (α.trans β) = Roots.W f hf α + Roots.W f hf β := by
    unfold Roots.W
    rw [← CircleIntegers.step2]
    congr 1
    ext s
    simp only [Roots.circ, Path.coe_mk_mk, Path.trans_apply]
    split_ifs <;> rfl
  have m (α : Path O O) : Roots.W f hf α.symm = -Roots.W f hf α := deg_symm (Roots.circ f hf α)
  rw [γ, t, t, t, m, m]
  ring

include hf in
/-- Every root of a function without zeros comes back along `γ`. -/
lemma comes_back {n : ℕ} (hn : 1 ≤ n) {ρ : I → ℂ} (cρ : Continuous ρ)
    (h : ∀ s, ρ s ^ n = f (γ s)) : ρ 1 = ρ 0 :=
  (Roots.closed_pow f hf γ hn cρ h).2 (by rw [no_turns]; exact dvd_zero _)

omit f in
/-- Roots can be followed along a path in the plane without `0`. -/
lemma follow {n : ℕ} (hn : 1 ≤ n) (δ : C(I, ℂ)) (h0 : ∀ s, δ s ≠ 0) :
    ∃ ρ : C(I, ℂ), ∀ s, ρ s ^ n = δ s := by
  let δ' : C(I, Roots.P) := ⟨fun s => ⟨δ s, h0 s⟩, δ.continuous.subtype_mk _⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (δ 0) hn
  have c0 : c ≠ 0 := by rintro rfl; exact h0 0 (by rw [← hc, zero_pow (by omega)])
  obtain ⟨ρ, ⟨hρ, -⟩, -⟩ := HomotopyLifting.path (Roots.pow_covering hn) δ' ⟨c, c0⟩
    (Subtype.ext hc)
  exact ⟨⟨fun s => ρ s, by fun_prop⟩, fun s => congrArg Subtype.val (congrFun hρ s)⟩

include hf in
theorem partC {n : ℕ} (hn : 1 ≤ n) (h : C(X × ℂ, ℂ)) :
    ¬ ∀ (w : X) (ρ : ℂ), ρ ^ n = f w → h (w, ρ) ^ 3 - 3 * h (w, ρ) = w := by
  intro H
  obtain ⟨ρ, hρ⟩ := follow hn (f.comp γ.toContinuousMap) (fun s => hf _)
  have back := comes_back f hf hn ρ.continuous hρ
  refine moves ⟨fun s => h (γ s, ρ s), by fun_prop⟩ (fun s => H _ _ (hρ s)) ?_
  change h (γ 1, ρ 1) = h (γ 0, ρ 0)
  rw [back, γ.source, γ.target]

/-! ### Step 4 -/

/-- The function `w² - 4`. -/
def disc : C(X, ℂ) := ⟨fun w => w.1 ^ 2 - 4, by fun_prop⟩
lemma disc_ne (x : X) : disc x ≠ 0 := by
  intro h
  have h : x.1 ^ 2 - 4 = 0 := h
  have : (x.1 - 2) * (x.1 + 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact x.2.1 (sub_eq_zero.1 h)
  · exact x.2.2 (eq_neg_of_add_eq_zero_left h)

/-- `(w + s)/2` is not `0`, and `u + 1/u` is a root. -/
lemma cardano_root {w s u : ℂ} (hs : s ^ 2 = w ^ 2 - 4) (hu : u ^ 3 = (w + s) / 2) :
    u ≠ 0 ∧ (u + 1 / u) ^ 3 - 3 * (u + 1 / u) = w := by
  have e : (u ^ 3) ^ 2 - w * u ^ 3 + 1 = 0 := by rw [hu]; linear_combination hs / 4
  have u0 : u ≠ 0 := by rintro rfl; norm_num at e
  refine ⟨u0, (Cubic.f_r u0).trans ?_⟩
  unfold Cubic.g
  field_simp
  linear_combination e

theorem partD : (∃ s u : C(I, ℂ), (∀ t, s t ^ 2 = (γ t).1 ^ 2 - 4) ∧
      ∀ t, u t ^ 3 = ((γ t).1 + s t) / 2) ∧
    ∀ s u : C(I, ℂ), (∀ t, s t ^ 2 = (γ t).1 ^ 2 - 4) → (∀ t, u t ^ 3 = ((γ t).1 + s t) / 2) →
      s 1 = s 0 ∧ u 1 ≠ u 0 := by
  constructor
  · obtain ⟨s, hs⟩ := follow (n := 2) (by norm_num) (disc.comp γ.toContinuousMap)
      (fun s => disc_ne _)
    obtain ⟨u, hu⟩ := follow (n := 3) (by norm_num)
      ⟨fun t => ((γ t).1 + s t) / 2, by fun_prop⟩ (fun t h => by
        have hs : s t ^ 2 = (γ t).1 ^ 2 - 4 := hs t
        have h : ((γ t).1 + s t) / 2 = 0 := h
        exact (cardano_root hs (u := 0) (by rw [h]; norm_num)).1 rfl)
    exact ⟨s, u, hs, hu⟩
  · intro s u hs hu
    refine ⟨comes_back disc disc_ne (n := 2) (by norm_num) s.continuous hs, fun e => ?_⟩
    have nz (t) : u t ≠ 0 := (cardano_root (hs t) (hu t)).1
    refine moves ⟨fun t => u t + 1 / u t,
      u.continuous.add (continuous_const.div₀ u.continuous nz)⟩
      (fun t => (cardano_root (hs t) (hu t)).2) ?_
    change u 1 + 1 / u 1 = u 0 + 1 / u 0
    rw [e]

/-- `x.top.sheets.cardano.solution`. The space `X` is the plane without `2` and `-2`, `γ` is the loop
`a · b · ā · b̄`, and `Leads γ z z'` says that the root that begins at `z` ends at `z'`. -/
theorem cardano :
    ((∀ s : I, (a s).1 = 2 - 2 * Complex.exp (2 * Real.pi * Complex.I * s)) ∧
      (∀ s : I, (b s).1 = -2 + 2 * Complex.exp (2 * Real.pi * Complex.I * s)) ∧
      γ = ((a.trans b).trans a.symm).trans b.symm) ∧
    -- (a)
    (∀ w : ℂ, w ≠ 2 → w ≠ -2 → (∃ s : ℂ, s ^ 2 = w ^ 2 - 4) ∧ ∀ s : ℂ, s ^ 2 = w ^ 2 - 4 →
      {z : ℂ | z ^ 3 - 3 * z = w} = (fun u => u + 1 / u) '' {u | u ^ 3 = (w + s) / 2} ∧
      InjOn (fun u : ℂ => u + 1 / u) {u | u ^ 3 = (w + s) / 2} ∧
      {u : ℂ | u ^ 3 = (w + s) / 2}.ncard = 3) ∧
    -- (b)
    (Leads γ (√3 : ℝ) (-(√3 : ℝ)) ∧ Leads γ (-(√3 : ℝ)) 0 ∧ Leads γ 0 (√3 : ℝ)) ∧
    -- (c)
    (∀ n : ℕ, 1 ≤ n → ∀ g : C(X, ℂ), (∀ w, g w ≠ 0) → ∀ h : C(X × ℂ, ℂ),
      ¬ ∀ (w : X) (ρ : ℂ), ρ ^ n = g w → h (w, ρ) ^ 3 - 3 * h (w, ρ) = w) ∧
    -- (d)
    (∃ s u : C(I, ℂ), (∀ t, s t ^ 2 = (γ t).1 ^ 2 - 4) ∧
      ∀ t, u t ^ 3 = ((γ t).1 + s t) / 2) ∧
    ∀ s u : C(I, ℂ), (∀ t, s t ^ 2 = (γ t).1 ^ 2 - 4) → (∀ t, u t ^ 3 = ((γ t).1 + s t) / 2) →
      s 1 = s 0 ∧ u 1 ≠ u 0 :=
  ⟨⟨fun s => by rw [TwoNails.a_apply, Roots.e_coe], fun s => by rw [TwoNails.b_apply, Roots.e_coe],
    rfl⟩,
    fun w h2 h2' => ⟨IsAlgClosed.exists_pow_nat_eq _ (by norm_num), fun s hs =>
      partA (by simp [h2, h2']) hs⟩,
    partB, fun n hn g hg h => partC g hg hn h, partD⟩

end Arche.Lessons.Next.N4Sheets.Cardano
