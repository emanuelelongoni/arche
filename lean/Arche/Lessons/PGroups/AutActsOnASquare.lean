import Arche.Lessons.PGroups.InnerAutomorphismsOfOrderFour
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-! # `Aut(C₄ × C₂)` and `Aut(D₄)` act on the corners of a square

The corners are numbered by `ℤ/4` in cyclic order, so the diagonals are the pairs `{i, i + 2}`. The
dihedral group of order eight is `DihedralGroup 4`, with elements `r i = rⁱ` and `sr i = s rⁱ`. -/

namespace Arche.Lessons.PGroups.AutActsOnASquare

open Subgroup DihedralGroup
open Arche.Lessons.PGroups.InnerAutomorphismsOfOrderFour

section Square

/-- The permutations of the corners that carry diagonals to diagonals. -/
def Sq : Subgroup (Equiv.Perm (ZMod 4)) where
  carrier := {σ | ∀ i, σ (i + 2) = σ i + 2}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ i := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ, hσ]
  inv_mem' {σ} hσ i := by
    rw [Equiv.Perm.inv_eq_iff_eq, hσ]
    exact congrArg (· + 2) (σ.apply_symm_apply i).symm

/-- Such a permutation is determined by the images of the corners `0` and `1`, and the image of `1`
is not on the diagonal of the image of `0`; so there are at most `4 · 2` of them. -/
theorem card_Sq_le : Nat.card Sq ≤ 8 := by
  let F : Sq → {x : ZMod 4 × ZMod 4 // x.2 ≠ x.1 ∧ x.2 ≠ x.1 + 2} := fun σ =>
    ⟨(σ.1 0, σ.1 1), fun h => absurd (σ.1.injective h) (by decide), fun h => by
      rw [← σ.2 0] at h
      exact absurd (σ.1.injective h) (by decide)⟩
  have hF : Function.Injective F := fun σ τ h => by
    have h0 : σ.1 0 = τ.1 0 := congrArg (fun x => x.1.1) h
    have h1 : σ.1 1 = τ.1 1 := congrArg (fun x => x.1.2) h
    refine Subtype.ext (Equiv.ext fun i => ?_)
    have h2 := (σ.2 0).trans ((congrArg (· + 2) h0).trans (τ.2 0).symm)
    have h3 := (σ.2 1).trans ((congrArg (· + 2) h1).trans (τ.2 1).symm)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  refine (Nat.card_le_card_of_injective F hF).trans_eq ?_
  rw [Nat.card_eq_fintype_card]
  decide

/-- The symmetries of the square: `r` turns it and `s` reflects it. -/
def symmetry : DihedralGroup 4 →* Equiv.Perm (ZMod 4) where
  toFun
    | r i => ⟨fun x => x + i, fun x => x - i, fun _ => add_sub_cancel_right _ _,
        fun _ => sub_add_cancel _ _⟩
    | sr i => ⟨fun x => -(x + i), fun x => -x - i, fun _ => by simp, fun _ => by simp⟩
  map_one' := Equiv.ext fun x => add_zero x
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> refine Equiv.ext fun x => ?_
    · change x + (i + j) = x + j + i; ring
    · change -(x + (j - i)) = -(x + j) + i; ring
    · change -(x + (i + j)) = -(x + j + i); ring
    · change x + (j - i) = -(-(x + j) + i); ring

theorem symmetry_mem (g : DihedralGroup 4) : symmetry g ∈ Sq := by
  rcases g with i | i <;> intro x
  · change x + 2 + i = x + i + 2; ring
  · change -(x + 2 + i) = -(x + i) + 2
    have h4 : (4 : ZMod 4) = 0 := by decide
    linear_combination (-1 : ZMod 4) * h4

theorem symmetry_injective : Function.Injective symmetry := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  have key : ∀ g, symmetry g 0 = 0 → symmetry g 1 = 1 → g = 1 := by decide
  exact key g (by rw [hg]; rfl) (by rw [hg]; rfl)

/-- The eight symmetries of the square are all the permutations in `Sq`: it is a copy of `D₄`. -/
theorem Sq_dihedral : Nat.card Sq = 8 ∧ Nonempty (Sq ≃* DihedralGroup 4) := by
  let F : DihedralGroup 4 →* Sq := symmetry.codRestrict Sq symmetry_mem
  have hF : Function.Injective F := fun x y h => symmetry_injective (congrArg Subtype.val h)
  have h8 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have hc : Nat.card Sq = 8 :=
    card_Sq_le.antisymm (h8 ▸ Nat.card_le_card_of_injective F hF)
  exact ⟨hc, ⟨(MulEquiv.ofBijective F
    ((Nat.bijective_iff_injective_and_card F).2 ⟨hF, h8.trans hc.symm⟩)).symm⟩⟩

/-- Let `c 0, c 1, c 2, c 3` be four different elements that generate `G`, permuted by every
automorphism, with `c (i + 2) = ν (c i)` for a map `ν` that commutes with every automorphism. Then
`Aut(G)` acts faithfully on the square with these corners; if it has eight elements it is `D₄`. -/
theorem dihedral_of_square {G : Type*} [Group G] (c : ZMod 4 → G) (hc : Function.Injective c)
    (ν : G → G) (hν : ∀ (α : MulAut G) g, α (ν g) = ν (α g)) (hd : ∀ i, c (i + 2) = ν (c i))
    (hr : ∀ (α : MulAut G) i, ∃ j, α (c i) = c j) (hg : closure (Set.range c) = ⊤)
    (h8 : Nat.card (MulAut G) = 8) : Nonempty (MulAut G ≃* DihedralGroup 4) := by
  choose f hf using hr
  let F₀ : MulAut G →* Function.End (ZMod 4) :=
    { toFun := f
      map_one' := funext fun i => hc (hf 1 i).symm
      map_mul' := fun α β => funext fun i => hc (by
        change c (f (α * β) i) = c (f α (f β i))
        rw [← hf, ← hf, ← hf]; rfl) }
  let F₁ : MulAut G →* Equiv.Perm (ZMod 4) := F₀.toHomPerm
  have hF₁ (α : MulAut G) (i : ZMod 4) : c (F₁ α i) = α (c i) := (hf α i).symm
  let F : MulAut G →* Sq := F₁.codRestrict Sq fun α i => hc (by
    rw [hF₁, hd, hν, ← hF₁, ← hd])
  have hF : Function.Injective F := fun α β h => by
    refine MulEquiv.toMonoidHom_injective (MonoidHom.eq_of_eqOn_dense hg ?_)
    rintro _ ⟨i, rfl⟩
    have : F₁ α = F₁ β := congrArg Subtype.val h
    change α (c i) = β (c i)
    rw [← hF₁, ← hF₁, this]
  obtain ⟨h, ⟨e⟩⟩ := Sq_dihedral
  exact ⟨(MulEquiv.ofBijective F
    ((Nat.bijective_iff_injective_and_card F).2 ⟨hF, h8.trans h.symm⟩)).trans e⟩

end Square

section C4C2

/-- The group `C₄ × C₂`. -/
abbrev A := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)

/-- The generators `x = (1, 0)` and `y = (0, 1)`. -/
def x : A := (.ofAdd 1, 1)
@[inherit_doc x] def y : A := (1, .ofAdd 1)

/-- The pairs `(u, v)` with `u` of order `4` and `v` of order `2` outside `⟨u⟩`. -/
abbrev Good (w : A × A) : Prop := w.1 ^ 2 ≠ 1 ∧ w.2 ^ 2 = 1 ∧ w.2 ≠ 1 ∧ w.2 ≠ w.1 ^ 2

theorem normal_form : ∀ g : A, x ^ g.1.toAdd.val * y ^ g.2.toAdd.val = g := by decide

/-- For a good pair, `(a, b) ↦ u^a v^b` is an automorphism. -/
theorem exists_aut (w : A × A) (hw : Good w) : ∃ α : MulAut A, α x = w.1 ∧ α y = w.2 := by
  have h1 : ∀ (u : A) (i j : ZMod 4), u ^ (i + j).val = u ^ i.val * u ^ j.val := by decide
  have h2 : ∀ (v : A), v ^ 2 = 1 → ∀ i j : ZMod 2, v ^ (i + j).val = v ^ i.val * v ^ j.val := by
    decide
  -- `⟨u⟩ ∩ ⟨v⟩` is trivial
  have h3 : ∀ (u v : A), Good (u, v) → ∀ (i : ZMod 4) (j : ZMod 2),
      u ^ i.val * v ^ j.val = 1 → i = 0 ∧ j = 0 := by decide
  let F : A →* A :=
    { toFun := fun g => w.1 ^ g.1.toAdd.val * w.2 ^ g.2.toAdd.val
      map_one' := by simp
      map_mul' := fun g h => by
        rw [Prod.fst_mul, Prod.snd_mul, toAdd_mul, toAdd_mul, h1, h2 _ hw.2.1]
        exact mul_mul_mul_comm _ _ _ _ }
  have hF : Function.Injective F := (injective_iff_map_eq_one F).2 fun g hg => by
    obtain ⟨h, h'⟩ := h3 w.1 w.2 hw _ _ hg
    exact Prod.ext h h'
  refine ⟨MulEquiv.ofBijective F (Finite.injective_iff_bijective.1 hF), ?_, ?_⟩
  · change w.1 ^ 1 * w.2 ^ 0 = _
    simp
  · change w.1 ^ 0 * w.2 ^ 1 = _
    simp

theorem card_aut_C4C2 : Nat.card (MulAut A) = 8 := by
  let E : MulAut A → {w : A × A // Good w} := fun α => ⟨(α x, α y), by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← map_pow]; exact (map_ne_one_iff α α.injective).2 (by decide)
    · rw [← map_pow, show y ^ 2 = 1 by decide, map_one]
    · exact (map_ne_one_iff α α.injective).2 (by decide)
    · rw [← map_pow]; exact α.injective.ne (by decide)⟩
  have hE : Function.Bijective E := by
    refine ⟨fun α β h => MulEquiv.ext fun g => ?_, fun w => ?_⟩
    · have hx : α x = β x := congrArg (fun w => w.1.1) h
      have hy : α y = β y := congrArg (fun w => w.1.2) h
      rw [← normal_form g, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hx, hy]
    · obtain ⟨α, h1, h2⟩ := exists_aut w.1 w.2
      exact ⟨α, Subtype.ext (Prod.ext h1 h2)⟩
  rw [Nat.card_congr (Equiv.ofBijective E hE), Nat.card_eq_fintype_card]
  decide

/-- The corners `x, x + y, 3x, 3x + y`. -/
def cornerA (i : ZMod 4) : A := (.ofAdd (![1, 1, 3, 3] i), .ofAdd (![0, 1, 0, 1] i))

/-- `grp.pgroups.aut-of-small-p-groups.proof-c4-times-c2-acts-on-a-square`: the group `Aut(C₄ × C₂)`
is isomorphic to `D₄`. -/
theorem c4_times_c2_acts_on_a_square :
    Nonempty (MulAut (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ≃* DihedralGroup 4) := by
  refine dihedral_of_square cornerA (by decide) (·⁻¹) (fun α g => map_inv α g) (by decide)
    (fun α i => ?_) ?_ card_aut_C4C2
  · -- the corners are the elements of order `4`
    have h : ∀ g : A, g ^ 2 ≠ 1 ↔ ∃ j, g = cornerA j := by decide
    refine (h _).1 ?_
    rw [← map_pow]
    exact (map_ne_one_iff α α.injective).2 ((h _).2 ⟨i, rfl⟩)
  · refine eq_top_iff.2 fun g _ => ?_
    have h (i) : cornerA i ∈ closure (Set.range cornerA) := subset_closure ⟨i, rfl⟩
    have hx : x ∈ closure (Set.range cornerA) := h 0
    have hy : y ∈ closure (Set.range cornerA) := by
      have : y = cornerA 1 * (cornerA 0)⁻¹ := by decide
      rw [this]; exact mul_mem (h 1) (inv_mem (h 0))
    rw [← normal_form g]
    exact mul_mem (pow_mem hx _) (pow_mem hy _)

end C4C2

section D4

/-- An automorphism of `D₄` sends `r` to `r` or `r³`, and each reflection to a reflection. -/
theorem image_r (α : MulAut (DihedralGroup 4)) : α (r 1) = r 1 ∨ α (r 1) = r 3 := by
  have h : ∀ g : DihedralGroup 4, g ^ 2 ≠ 1 → g = r 1 ∨ g = r 3 := by decide
  refine h _ ?_
  rw [← map_pow]
  exact (map_ne_one_iff α α.injective).2 (by decide)

theorem image_sr (α : MulAut (DihedralGroup 4)) (i : ZMod 4) : ∃ j, α (sr i) = sr j := by
  rcases h : α (sr i) with k | k
  · -- `α` maps `⟨r⟩` onto itself, so a reflection cannot go to a power of `r`
    have h1 : ∀ k : ZMod 4, r k = (r 1 : DihedralGroup 4) ^ k.val ∧ r k = r 3 ^ (3 * k.val) := by
      decide
    have h2 : ∃ n : ℕ, r k = α (r 1) ^ n := by
      rcases image_r α with h' | h' <;> rw [h']
      · exact ⟨_, (h1 k).1⟩
      · exact ⟨_, (h1 k).2⟩
    obtain ⟨n, hn⟩ := h2
    rw [hn, ← map_pow, r_one_pow] at h
    exact absurd (α.injective h) (by simp)
  · exact ⟨k, rfl⟩

theorem ext_D4 {α β : MulAut (DihedralGroup 4)} (hr : α (r 1) = β (r 1))
    (hs : α (sr 0) = β (sr 0)) : α = β := by
  have h1 : ∀ g : DihedralGroup 4, (∃ n < 4, g = r 1 ^ n) ∨ ∃ n < 4, g = sr 0 * r 1 ^ n := by decide
  ext1 g
  rcases h1 g with ⟨n, -, rfl⟩ | ⟨n, -, rfl⟩
  · rw [map_pow, map_pow, hr]
  · rw [map_mul, map_mul, map_pow, map_pow, hr, hs]

/-- The automorphism `rⁱ ↦ r^{ui}`, `s rⁱ ↦ s r^{ui+b}`, for a unit `u` modulo `4`. -/
def affine (u : (ZMod 4)ˣ) (b : ZMod 4) : MulAut (DihedralGroup 4) where
  toFun
    | r i => r (u * i)
    | sr i => sr (u * i + b)
  invFun
    | r i => r (↑u⁻¹ * i)
    | sr i => sr (↑u⁻¹ * (i - b))
  left_inv g := by rcases g with i | i <;> simp
  right_inv g := by rcases g with i | i <;> simp
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> congr 1 <;> ring

/-- `D₄` has exactly eight automorphisms (`grp.homs.eg-aut-of-d4`). -/
theorem card_aut_D4 : Nat.card (MulAut (DihedralGroup 4)) = 8 := by
  let F : (ZMod 4)ˣ × ZMod 4 → MulAut (DihedralGroup 4) := fun w => affine w.1 w.2
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨u, b⟩ ⟨u', b'⟩ h
      have h1 : r ((u : ZMod 4) * 1) = r ((u' : ZMod 4) * 1) := DFunLike.congr_fun h (r 1)
      have h2 : sr ((u : ZMod 4) * 0 + b) = sr ((u' : ZMod 4) * 0 + b') :=
        DFunLike.congr_fun h (sr 0)
      rw [r.injEq, mul_one, mul_one] at h1
      rw [sr.injEq, mul_zero, zero_add, mul_zero, zero_add] at h2
      exact Prod.ext (Units.ext h1) h2
    · intro α
      obtain ⟨b, hb⟩ := image_sr α 0
      have hu : ∃ u : (ZMod 4)ˣ, α (r 1) = r (u : ZMod 4) := by
        rcases image_r α with h | h
        · exact ⟨1, h⟩
        · exact ⟨-1, h⟩
      obtain ⟨u, hu⟩ := hu
      refine ⟨(u, b), ext_D4 ?_ ?_⟩
      · rw [hu]; exact congrArg r (mul_one _)
      · rw [hb]; exact congrArg sr (by rw [mul_zero, zero_add])
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card]
  decide

/-- The inner automorphisms of `D₄`: the centre is `{1, r²}` and contains every square. -/
theorem inner_D4 (h8 : Nat.card (MulAut (DihedralGroup 4)) = 8) :
    Nonempty (Inn (DihedralGroup 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    (Inn (DihedralGroup 4)).index = 2 ∧
    Nat.card (MulAut (DihedralGroup 4) ⧸ Inn (DihedralGroup 4)) = 2 := by
  have hz : Nat.card (center (DihedralGroup 4)) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h4 : (center (DihedralGroup 4)).index = 4 := by
    have := (center (DihedralGroup 4)).card_mul_index
    rw [hz, DihedralGroup.nat_card] at this
    omega
  have hi : (Inn (DihedralGroup 4)).index = 2 := by
    have := (Inn (DihedralGroup 4)).card_mul_index
    rw [card_inn, h4, h8] at this
    omega
  exact ⟨inn_klein_four (by simp only [mem_center_iff]; decide) h4, hi, hi⟩

/-- `grp.pgroups.aut-of-small-p-groups.proof-d4-acts-on-the-square-of-reflections`: `Aut(D₄) ≅ D₄`,
`Inn(D₄)` is a normal subgroup of index two isomorphic to `V₄`, and `Out(D₄)` has order two. -/
theorem d4_acts_on_the_square_of_reflections :
    Nonempty (MulAut (DihedralGroup 4) ≃* DihedralGroup 4) ∧ (Inn (DihedralGroup 4)).Normal ∧
    Nonempty (Inn (DihedralGroup 4) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    (Inn (DihedralGroup 4)).index = 2 ∧
    Nat.card (MulAut (DihedralGroup 4) ⧸ Inn (DihedralGroup 4)) = 2 := by
  refine ⟨?_, inferInstance, inner_D4 card_aut_D4⟩
  -- the corners `rⁱ s`, with diagonals `{x, r² x}`
  refine dihedral_of_square (fun i => r i * sr 0) (by decide) (r 2 * ·) (fun α g => ?_) (by decide)
    (fun α i => ?_) ?_ card_aut_D4
  · -- `α` fixes `r²`, the square of both elements of order `4`
    have : α (r 2) = r 2 := by
      have h : (r 2 : DihedralGroup 4) = r 1 ^ 2 := by decide
      rw [h, map_pow]
      rcases image_r α with h' | h'
      · rw [h']
      · rw [h']; decide
    rw [map_mul, this]
  · obtain ⟨j, hj⟩ := image_sr α (0 - i)
    refine ⟨-j, ?_⟩
    change α (sr (0 - i)) = sr (0 - -j)
    rw [hj, zero_sub, neg_neg]
  · refine eq_top_iff.2 fun g _ => ?_
    have h (i : ZMod 4) : (r i * sr 0 : DihedralGroup 4) ∈
        closure (Set.range fun i : ZMod 4 => (r i * sr 0 : DihedralGroup 4)) :=
      subset_closure ⟨i, rfl⟩
    -- `rs · s = r`
    have hr : ∀ i : ZMod 4, (r i : DihedralGroup 4) = r i * sr 0 * (r 0 * sr 0) := by decide
    rcases g with i | i
    · rw [hr i]; exact mul_mem (h i) (h 0)
    · have : (sr i : DihedralGroup 4) = r (-i) * sr 0 := by simp
      rw [this]; exact h (-i)

end D4

end Arche.Lessons.PGroups.AutActsOnASquare
