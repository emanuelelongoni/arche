import Arche.Lessons.CombExpanders.Base
import Arche.Lessons.CombExpanders.Boundary
import Arche.Lessons.CombExpanders.ZigZag

/-! The family of Reingold, Vadhan and Wigderson (comb.expanders.family). -/

open Finset
namespace Arche.Lessons.CombExpanders.Family
open Base ZigZag Boundary

section square
variable {V I : Type*}

/-- The square: its edges are the walks of two steps. -/
def square (G : LGraph V I) : LGraph V (I × I) where
  rho p :=
    let s1 := G.rho (p.1, p.2.1)
    let s2 := G.rho (s1.1, p.2.2)
    (s2.1, (s2.2, s1.2))
  inv p := by simp [G.inv]

variable [Fintype V] [Fintype I] (G : LGraph V I)

omit [Fintype V] in
/-- The mean over the walks of two steps is `M²`. -/
lemma square_M (f : V → ℝ) : (square G).M f = G.M (G.M f) := by
  ext v
  simp only [LGraph.M, square, LinearMap.coe_mk, AddHom.coe_mk, Fintype.card_prod,
    Fintype.sum_prod_type, ← mul_sum]
  push_cast
  rw [mul_inv, mul_assoc]

/-- Step 1: `λ(G²) = λ(G)²`, by comparing the eigenvalues of `M²` and of `M`. -/
lemma square_lam [Nonempty I] [Nontrivial V] : (square G).lam = G.lam ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨ν, f, h0, hf, e, h⟩, -⟩ := lam_eigen (square G)
    have pos : 0 < nrm f := (nrm_nonneg f).lt_of_ne' fun h => hf
      (eq_zero_of_dot (by rw [← nrm_sq, h]; ring))
    have a := nrm_M_le_lam G (f := G.M f) (by rw [M_sum, h0])
    rw [← square_M, e, nrm_smul, h] at a
    refine le_of_mul_le_mul_right (a.trans ?_) pos
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (nrm_M_le_lam G h0) (lam_nonneg G)
  · obtain ⟨⟨μ, f, h0, hf, e, h⟩, -⟩ := lam_eigen G
    have := (lam_eigen (square G)).2 (μ ^ 2) f h0 hf (by
      rw [square_M, e, map_smul, e, smul_smul, sq])
    rwa [abs_pow, h] at this

end square

/-- The labels of `H = H_{q,7}`: there are `d = q²` of them. -/
abbrev Lab (q : ℕ) : Type := ZMod q × ZMod q
/-- The vertices of `H`: there are `q ^ 8 = d ^ 4` of them. -/
abbrev Ver (q : ℕ) : Type := Fin (7 + 1) → ZMod q

/-- The vertices of `G_{t+1}`. -/
def Vt (q : ℕ) : ℕ → Type
  | 0 => Ver q
  | t + 1 => Vt q t × Ver q

variable {q : ℕ} [Fact q.Prime]

noncomputable instance instVt : ∀ t, Fintype (Vt q t)
  | 0 => inferInstanceAs (Fintype (Ver q))
  | t + 1 => letI := instVt t; inferInstanceAs (Fintype (Vt q t × Ver q))

instance nonVt : ∀ t, Nontrivial (Vt q t)
  | 0 => inferInstanceAs (Nontrivial (Ver q))
  | t + 1 => letI := nonVt t; inferInstanceAs (Nontrivial (Vt q t × Ver q))

/-- `tower e t` is the graph `G_{t+1}` of the atom: `G_1 = H²` and `G_{t+1} = G_t² ⋄ H`, where the
labels of `G_t²` are numbered by the vertices of `H` through any bijection `e t`. -/
def tower (e : ℕ → (Lab q × Lab q) × (Lab q × Lab q) ≃ Ver q) :
    (t : ℕ) → LGraph (Vt q t) (Lab q × Lab q)
  | 0 => square (base q 7)
  | t + 1 => zigzag ((square (tower e t)).relabel (e t)) (base q 7)

/-- Step 2: the number of the vertices, with `d = q²`. -/
lemma card_Vt (t : ℕ) : Fintype.card (Vt q t) = (q ^ 2) ^ (4 * (t + 1)) := by
  have h : Fintype.card (Ver q) = (q ^ 2) ^ 4 := by simp [ZMod.card]; ring
  induction t with
  | zero => exact h
  | succ t ih =>
    have : Fintype.card (Vt q (t + 1)) = Fintype.card (Vt q t) * Fintype.card (Ver q) :=
      Fintype.card_prod _ _
    rw [this, ih, h, ← pow_add]; ring

/-- Step 2: the labels of `G_t²` are as many as the vertices of `H`, so the product is defined. -/
lemma card_labels : Fintype.card ((Lab q × Lab q) × (Lab q × Lab q)) = Fintype.card (Ver q) := by
  simp [ZMod.card]; ring

/-- Step 3. -/
lemma gap (hq : 37 ≤ q) (e : ℕ → (Lab q × Lab q) × (Lab q × Lab q) ≃ Ver q) (t : ℕ) :
    (tower e t).lam ≤ 2 / 5 := by
  have hH : (base q 7).lam ≤ 1 / 5 := by
    refine (base_gap (q := q) (k := 7)).2.2.2.2.trans ?_
    have : (37 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    push_cast; linarith
  have h0 := lam_nonneg (base q 7)
  induction t with
  | zero =>
    have : (tower e 0).lam = (base q 7).lam ^ 2 := square_lam (base q 7)
    rw [this]; nlinarith
  | succ t ih =>
    have z : (tower e (t + 1)).lam ≤ ((square (tower e t)).relabel (e t)).lam + (base q 7).lam +
      (base q 7).lam ^ 2 := (zig_zag _ (base q 7)).2.2.2.2
    rw [relabel_lam, square_lam] at z
    have := lam_nonneg (tower e t)
    calc _ ≤ (2 / 5 : ℝ) ^ 2 + 1 / 5 + (1 / 5) ^ 2 := z.trans (by gcongr)
      _ = 2 / 5 := by norm_num

/-- comb.expanders.family.proof -/
theorem family :
    (∀ (V I : Type) [Fintype V] [Fintype I] [Nonempty I] [Nontrivial V] (G : LGraph V I),
      (∀ v i u i' j w j', G.rho (v, i) = (u, i') → G.rho (u, j) = (w, j') →
        (square G).rho (v, (i, j)) = (w, (j', i'))) ∧
      Fintype.card (I × I) = Fintype.card I ^ 2 ∧ (square G).lam = G.lam ^ 2) ∧
    (37 ≤ q → Nonempty ((Lab q × Lab q) × (Lab q × Lab q) ≃ Ver q) ∧
      ∀ e : ℕ → (Lab q × Lab q) × (Lab q × Lab q) ≃ Ver q,
        (∀ t, Fintype.card (Vt q t) = (q ^ 2) ^ (4 * (t + 1)) ∧
          Fintype.card (Lab q × Lab q) = (q ^ 2) ^ 2 ∧ (tower e t).lam ≤ 2 / 5) ∧
        IsExpanderFamily (fun t => Fintype.card (Vt q t)) (fun t => (tower e t).lam) ∧
        ∀ t [DecidableEq (Vt q t)] (S : Finset (Vt q t)), 0 < #S →
          (#S : ℝ) ≤ Fintype.card (Vt q t) / 2 →
          3 / 10 * ((q : ℝ) ^ 2) ^ 2 * #S ≤
            #{p : Vt q t × (Lab q × Lab q) | p.1 ∈ S ∧ ((tower e t).rho p).1 ∉ S}) := by
  refine ⟨fun V I _ _ _ _ G => ⟨fun v i u i' j w j' h1 h2 => by simp [square, h1, h2],
    by rw [Fintype.card_prod, sq], square_lam G⟩, fun hq => ⟨Fintype.card_eq.1 card_labels,
    fun e => ⟨fun t => ⟨card_Vt t, by simp [ZMod.card]; ring, gap hq e t⟩, ⟨?_, 2 / 5, by norm_num,
      gap hq e⟩, fun t _ S h0 h2 => ?_⟩⟩⟩
  · simp only [card_Vt]
    refine (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_pow two_ne_zero (by omega))).comp ?_
    exact Filter.tendsto_atTop_mono (fun t => by omega : ∀ t, t ≤ 4 * (t + 1)) Filter.tendsto_id
  · refine le_trans ?_ ((boundary (tower e t)).1 S h0 h2)
    have c : (Fintype.card (Lab q × Lab q) : ℝ) = ((q : ℝ) ^ 2) ^ 2 := by simp [ZMod.card]; ring
    rw [c]
    have := gap hq e t
    have : (3 / 10 : ℝ) ≤ (1 - (tower e t).lam) / 2 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity))
      (by positivity)

end Arche.Lessons.CombExpanders.Family
