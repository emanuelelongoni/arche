import Mathlib
import Arche.Lessons.Astra.ZooDihedralGroups1.Presentation
import Arche.Lessons.Astra.ZooDihedralGroups1.Generators
import Arche.Lessons.Astra.ZooDihedralGroups1.Vertices

/-!
Solutions of exercises 6 to 13 on dihedral groups (zoo cluster).
-/

namespace Arche.Lessons.Sol.L8.B18

open Subgroup DihedralGroup Equiv
open Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners
open Arche.Lessons.Astra.ZooDihedralGroups1

/-! ### Exercise 6 -/

/-- Two sums of two points of the unit circle agree and are not zero: the pairs agree. -/
lemma pair_of_sum {a b c d : ℂ} (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1)
    (hc : Complex.normSq c = 1) (hd : Complex.normSq d = 1) (h : a + b = c + d)
    (ne : c + d ≠ 0) : a = c ∨ a = d := by
  have inv {z : ℂ} (hz : Complex.normSq z = 1) : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, hz, Complex.ofReal_one]
  have conj := congrArg (starRingEnd ℂ) h
  rw [map_add, map_add] at conj
  have prod : a * b = c * d := by
    apply mul_right_cancel₀ ne
    have l : a * b * ((starRingEnd ℂ) a + (starRingEnd ℂ) b) = a + b := by
      linear_combination b * inv ha + a * inv hb
    have r : c * d * ((starRingEnd ℂ) c + (starRingEnd ℂ) d) = c + d := by
      linear_combination d * inv hc + c * inv hd
    have key : (a * b - c * d) * ((starRingEnd ℂ) c + (starRingEnd ℂ) d) = 0 := by
      linear_combination l - r + h - a * b * conj
    have ne' : (starRingEnd ℂ) c + (starRingEnd ℂ) d ≠ 0 := by
      rw [← map_add]
      exact (map_ne_zero _).mpr ne
    have e := (mul_eq_zero.mp key).resolve_right ne'
    linear_combination (c + d) * e
  have q : (a - c) * (a - d) = 0 := by linear_combination a * h - prod
  rcases mul_eq_zero.mp q with q | q
  · exact Or.inl (sub_eq_zero.mp q)
  · exact Or.inr (sub_eq_zero.mp q)

lemma corner_normSq {n : ℕ} (k : ZMod n) : Complex.normSq (corner n k) = 1 := by
  rw [Complex.normSq_apply]
  have := corner_on_circle k
  linear_combination this

/-- `x.grp.zoo.dihedral-groups.06.solution` -/
theorem two_pairs (m : ℕ) (hm : 2 ≤ m) [NeZero (2 * m)] :
    let ρ := rot (2 * m)
    let v := corner (2 * m)
    let mid (x : ZMod (2 * m)) := midpoint ℝ (v x) (v (x + 1))
    let Sa (α : Dih (2 * m)) := α ≠ 1 ∧ (α : ℂ ≃ᵢ ℂ) (v 0) = v 0 ∧
      (α : ℂ ≃ᵢ ℂ) (v m) = v m
    let Sb (β : Dih (2 * m)) := β ≠ 1 ∧ (β : ℂ ≃ᵢ ℂ) (mid 0) = mid 0 ∧
      (β : ℂ ≃ᵢ ℂ) (mid m) = mid m
    (∀ x, cornerMap (2 * m) ρ x = x + 1) ∧
    (∃ α, Sa α) ∧ (∃ β, Sb β) ∧
    ∀ α β, Sa α → Sb β →
      (∀ x, cornerMap (2 * m) α x = -x) ∧ (∀ x, cornerMap (2 * m) β x = 1 - x) ∧
      cornerMap (2 * m) α m = m ∧ cornerMap (2 * m) β m = m + 1 ∧
      cornerMap (2 * m) β (m + 1) = m ∧
      β = ρ * α ∧ α = ρ⁻¹ * β ∧
      Subgroup.closure {ρ, α} = Subgroup.closure {ρ, β} ∧ Subgroup.closure {ρ, α} = ⊤ ∧ α = Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl (2 * m) ∧
      α * ρ * α = ρ⁻¹ ∧ β * ρ * β = ρ⁻¹ := by
  intro ρ v mid Sa Sb
  have hn : 3 ≤ 2 * m := by omega
  obtain ⟨n1, n2⟩ := small_ne hn
  have mm : (m : ZMod (2 * m)) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have negm : -(m : ZMod (2 * m)) = m := by linear_combination -mm
  have inj := cornerMap_injective hn
  have refl0 : (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl (2 * m) : ℂ ≃ᵢ ℂ) = reflPlane := rfl
  have rb : ∀ x, cornerMap (2 * m) (ρ * Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl (2 * m)) x = 1 - x := by
    intro x
    rw [map_mul, Perm.mul_apply, Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.cornerMap_refl, cornerMap_rot]
    ring
  have act (g : Dih (2 * m)) (x : ZMod (2 * m)) :
      (g : ℂ ≃ᵢ ℂ) (v x) = v (cornerMap (2 * m) g x) := (cornerMap_spec g x).symm
  have midact (g : Dih (2 * m)) (x : ZMod (2 * m)) : (g : ℂ ≃ᵢ ℂ) (mid x) =
      midpoint ℝ (v (cornerMap (2 * m) g x)) (v (cornerMap (2 * m) g (x + 1))) := by
    unfold mid
    rw [IsometryEquiv.map_midpoint, act, act]
  have exa : Sa (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl (2 * m)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.cornerMap_refl (n := 2 * m) 1
      rw [h, map_one (cornerMap (2 * m)), Perm.one_apply] at this
      exact n2 (by linear_combination this)
    · rw [act, Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.cornerMap_refl, neg_zero]
    · rw [act, Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.cornerMap_refl, negm]
  have exb : Sb (ρ * Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl (2 * m)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := rb 0
      rw [h, map_one (cornerMap (2 * m)), Perm.one_apply, sub_zero] at this
      exact n1 this.symm
    · rw [midact, rb, rb]
      change midpoint ℝ (v (1 - 0)) (v (1 - (0 + 1))) = midpoint ℝ (v 0) (v (0 + 1))
      rw [zero_add, sub_zero, sub_self]
      exact midpoint_comm _ _
    · rw [midact, rb, rb]
      have a : (1 : ZMod (2 * m)) - m = m + 1 := by linear_combination -mm
      have b : (1 : ZMod (2 * m)) - (m + 1) = m := by linear_combination -mm
      change midpoint ℝ (v (1 - m)) (v (1 - (m + 1))) = midpoint ℝ (v m) (v (m + 1))
      rw [a, b]
      exact midpoint_comm _ _
  refine ⟨cornerMap_rot, ⟨_, exa⟩, ⟨_, exb⟩, ?_⟩
  intro α β ha hb
  have aff := Vertices.affine hn
  have pa : ∀ x, cornerMap (2 * m) α x = -x := by
    have h0 : cornerMap (2 * m) α 0 = 0 := cornerMap_eq ha.2.1
    have f : ∀ x, cornerMap (2 * m) α x = cornerMap (2 * m) α 1 * x := by
      intro x
      rw [aff α x, h0, sub_zero, add_zero]
    rcases cornerMap_succ α 0 with h | h <;> rw [zero_add, h0] at h
    · rw [zero_add] at h
      exfalso
      apply ha.1
      apply inj
      ext x
      rw [f, h, one_mul, map_one, Perm.one_apply]
    · rw [zero_sub] at h
      intro x
      rw [f, h, neg_one_mul]
  have pb : ∀ x, cornerMap (2 * m) β x = 1 - x := by
    let a := cornerMap (2 * m) β 0
    let b := cornerMap (2 * m) β 1
    have sum : v a + v b = v 0 + v 1 := by
      have h := hb.2.1
      rw [midact, zero_add] at h
      unfold mid at h
      rw [zero_add, midpoint_eq_smul_add, midpoint_eq_smul_add] at h
      exact smul_right_injective ℂ (show (⅟2 : ℝ) ≠ 0 by norm_num) h
    have ne : v 0 + v 1 ≠ 0 := by
      intro h
      have e : v 1 = -v 0 := by linear_combination h
      unfold v at e
      rw [corner_eq, corner_eq, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one] at e
      have c : (ZMod.toCircle (-1 : ZMod (2 * m)) : ℂ) = -1 :=
        mul_left_cancel₀ Complex.I_ne_zero (by rw [e, mul_neg_one])
      have c2 : ZMod.toCircle (-2 : ZMod (2 * m)) = ZMod.toCircle (0 : ZMod (2 * m)) := by
        rw [show (-2 : ZMod (2 * m)) = -1 + -1 by ring, AddChar.map_add_eq_mul,
          AddChar.map_zero_eq_one]
        apply Circle.ext
        rw [Circle.coe_mul, c, Circle.coe_one]
        ring
      exact n2 (neg_eq_zero.mp (ZMod.injective_toCircle c2))
    have ab : a ≠ b := fun h => n1 ((cornerMap (2 * m) β).injective h).symm
    have ha0 := pair_of_sum (corner_normSq a) (corner_normSq b) (corner_normSq 0)
      (corner_normSq 1) sum ne
    have cases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
      rcases ha0 with h | h
      · have e := corner_injective h
        refine Or.inl ⟨e, corner_injective ?_⟩
        rw [e] at sum
        exact add_left_cancel sum
      · have e := corner_injective h
        refine Or.inr ⟨e, corner_injective ?_⟩
        rw [e, add_comm (v 0)] at sum
        exact add_left_cancel sum
    rcases cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exfalso
      apply hb.1
      apply inj
      ext x
      rw [aff β x, show cornerMap (2 * m) β 0 = 0 from h0,
        show cornerMap (2 * m) β 1 = 1 from h1, map_one, Perm.one_apply]
      ring_nf
    · intro x
      rw [aff β x, show cornerMap (2 * m) β 0 = 1 from h0,
        show cornerMap (2 * m) β 1 = 0 from h1]
      ring
  have ea : α = Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl (2 * m) := inj (by ext x; rw [pa, Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.cornerMap_refl])
  have eb : β = ρ * Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl (2 * m) := inj (by ext x; rw [pb, rb])
  have ba : β = ρ * α := by rw [eb, ea]
  have ab : α = ρ⁻¹ * β := by rw [ba, inv_mul_cancel_left]
  have top : Subgroup.closure {ρ, α} = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨p, rfl⟩ := (normal_form_bijective hn).surjective g
    rw [ea]
    exact mul_mem (pow_mem (subset_closure (by simp)) _)
      (pow_mem (subset_closure (by simp [ρ])) _)
  have eq : Subgroup.closure {ρ, α} = Subgroup.closure {ρ, β} := by
    apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact subset_closure (by simp)
      · rw [SetLike.mem_coe, ab]
        exact mul_mem (inv_mem (subset_closure (by simp))) (subset_closure (by simp))
    · rw [top]
      exact le_top
  have conj (g : Dih (2 * m)) (c : ZMod (2 * m)) (hg : ∀ x, cornerMap (2 * m) g x = c - x) :
      g * ρ * g = ρ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply inj
    ext x
    simp only [map_mul, map_one, Perm.mul_apply, Perm.one_apply, hg, ρ, cornerMap_rot]
    ring
  refine ⟨pa, pb, by rw [pa, negm], by rw [pb]; linear_combination -mm,
    by rw [pb]; linear_combination -mm, ba, ab, eq, top, ea,
    conj α 0 (fun x => by rw [pa, zero_sub]), conj β 1 pb⟩

/-! ### Exercise 7 -/

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

/-- `x.grp.zoo.dihedral-groups.07.solution` -/
theorem small_orders :
    Nat.card V4 = 4 ∧ (∃ r s : V4, orderOf r = 2 ∧ orderOf s = 2 ∧ r ≠ s) ∧
    (∀ r s : V4, orderOf r = 2 → orderOf s = 2 → r ≠ s →
      r ^ 6 = 1 ∧ s ^ 2 = 1 ∧ s * r * s = r⁻¹ ∧ Subgroup.closure {r, s} = ⊤ ∧
      ∃ f : DihedralGroup 6 →* V4, f (.r 1) = r ∧ f (.sr 0) = s ∧ Function.Surjective f ∧
        f.ker = zpowers (.r 2)) ∧
    ∀ (G : Type*) [Group G], Nat.card G = 3 → ¬ ∃ r s : G,
      Subgroup.closure {r, s} = ⊤ ∧ r ^ 6 = 1 ∧ s ^ 2 = 1 ∧ s * r * s = r⁻¹ := by
  have sq : ∀ x : V4, x ^ 2 = 1 := by decide
  have ord : ∀ x : V4, x ≠ 1 → orderOf x = 2 := fun x hx => orderOf_eq_prime (sq x) hx
  refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, ?_, ?_, ?_⟩
  · exact ⟨.ofAdd (1, 0), .ofAdd (0, 1), ord _ (by decide), ord _ (by decide), by decide⟩
  · intro r s hr hs ne
    have r1 : r ≠ 1 := fun h => by rw [h, orderOf_one] at hr; omega
    have s1 : s ≠ 1 := fun h => by rw [h, orderOf_one] at hs; omega
    have rels : ∀ r s : V4, s * r * s = r⁻¹ := by decide
    have els : ∀ r s g : V4, r ≠ 1 → s ≠ 1 → r ≠ s → g = 1 ∨ g = r ∨ g = s ∨ g = r * s := by
      unfold V4; decide
    have rel := rels r s
    have el := fun g => els r s g r1 s1 ne
    have r6 : r ^ 6 = 1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, sq, one_pow]
    have gen : Subgroup.closure {r, s} = ⊤ := by
      apply top_unique
      intro g _
      have mr : r ∈ Subgroup.closure {r, s} := subset_closure (by simp)
      have ms : s ∈ Subgroup.closure {r, s} := subset_closure (by simp)
      rcases el g with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact mr
      · exact ms
      · exact mul_mem mr ms
    refine ⟨r6, sq s, rel, gen, ?_⟩
    have laws : Presentation.Laws 6 r s := ⟨r6, sq s, rel⟩
    obtain ⟨_, _, _, _, _, ⟨f, hf, _, sur, _, size, _⟩, _⟩ :=
      Presentation.direct_result (n := 6) gen laws
    refine ⟨f, hf.1, hf.2, sur, ?_⟩
    have c4 : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
    have ker : Nat.card f.ker = 3 := by rw [c4] at size; omega
    have two : (.r 2 : DihedralGroup 6) = (.r 1) ^ 2 := by rw [r_one_pow]; rfl
    have mem : (.r 2 : DihedralGroup 6) ∈ f.ker := by
      rw [MonoidHom.mem_ker, two, map_pow, hf.1, sq]
    have o : orderOf (.r 2 : DihedralGroup 6) = 3 := by
      apply orderOf_eq_prime
      · decide
      · decide
    symm
    apply eq_of_le_of_card_ge (zpowers_le.mpr mem)
    rw [ker, Nat.card_zpowers, o]
  · intro G _ card
    rintro ⟨r, s, gen, r6, s2, rel⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have cop (x : G) (k : ℕ) (hk : x ^ k = 1) (c : Nat.Coprime k 3) : x = 1 := by
      have a := orderOf_dvd_of_pow_eq_one hk
      have b := orderOf_dvd_natCard x
      rw [card] at b
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes c a b)
    have s1 : s = 1 := cop s 2 s2 (by decide)
    rw [s1, one_mul, mul_one] at rel
    have r2 : r ^ 2 = 1 := by
      rw [pow_two]
      nth_rewrite 1 [rel]
      exact inv_mul_cancel r
    have r1 : r = 1 := cop r 2 r2 (by decide)
    rw [r1, s1] at gen
    have : (⊥ : Subgroup G) = ⊤ := by
      rw [← gen]
      exact (closure_eq_bot_iff.mpr (by rintro x (rfl | rfl) <;> rfl)).symm
    have h := congrArg (fun H : Subgroup G => Nat.card H) this
    simp [card] at h

/-! ### Exercise 8 -/

lemma forms_and_count {G : Type*} [Group G] {r s : G} (gen : Subgroup.closure {r, s} = ⊤)
    (s2 : s ^ 2 = 1) (rel : s * r * s = r⁻¹) :
    (∀ g : G, g ∈ zpowers r ∨ ∃ h ∈ zpowers r, g = s * h) ∧
    (s ∉ zpowers r → (∀ a ∈ zpowers r, ∀ b ∈ zpowers r, a ≠ s * b) ∧
      Nat.card ((fun h => s * h) '' (zpowers r : Set G)) = Nat.card (zpowers r) ∧
      Nat.card G = 2 * orderOf r) := by
  have ss : s * s = 1 := by rw [← pow_two, s2]
  have si : s⁻¹ = s := inv_eq_of_mul_eq_one_left ss
  have slide (k : ℤ) : r ^ k * s = s * r ^ (-k) := by
    have e : s * r ^ (-k) * s⁻¹ = r ^ k := by
      rw [← conj_zpow, si, rel, inv_zpow, zpow_neg, inv_inv]
    rw [← e, inv_mul_cancel_right]
  let N : Subgroup G := {
    carrier := {g | ∃ k : ℤ, g = r ^ k ∨ g = s * r ^ k}
    one_mem' := ⟨0, Or.inl (by simp)⟩
    mul_mem' := by
      rintro _ _ ⟨k, rfl | rfl⟩ ⟨l, rfl | rfl⟩
      · exact ⟨k + l, Or.inl (zpow_add _ _ _).symm⟩
      · exact ⟨-k + l, Or.inr (by rw [← mul_assoc, slide, mul_assoc, ← zpow_add])⟩
      · exact ⟨k + l, Or.inr (by rw [mul_assoc, ← zpow_add])⟩
      · refine ⟨-k + l, Or.inl ?_⟩
        rw [mul_assoc, ← mul_assoc (r ^ k), slide, mul_assoc, ← mul_assoc s, ss, one_mul,
          ← zpow_add]
    inv_mem' := by
      rintro _ ⟨k, rfl | rfl⟩
      · exact ⟨-k, Or.inl (zpow_neg _ _).symm⟩
      · refine ⟨k, Or.inr ?_⟩
        rw [mul_inv_rev, si, ← zpow_neg, slide, neg_neg] }
  have full : N = ⊤ := by
    apply top_unique
    rw [← gen, closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨1, Or.inl (by simp)⟩
    · exact ⟨0, Or.inr (by simp)⟩
  have forms : ∀ g : G, g ∈ zpowers r ∨ ∃ h ∈ zpowers r, g = s * h := by
    intro g
    obtain ⟨k, h | h⟩ := (show g ∈ N by rw [full]; exact mem_top g)
    · exact Or.inl ⟨k, h.symm⟩
    · exact Or.inr ⟨_, ⟨k, rfl⟩, h⟩
  refine ⟨forms, fun out => ?_⟩
  have disj : ∀ a ∈ zpowers r, ∀ b ∈ zpowers r, a ≠ s * b := by
    intro a ha b hb e
    apply out
    have : s = a * b⁻¹ := by rw [e, mul_inv_cancel_right]
    rw [this]
    exact mul_mem ha (inv_mem hb)
  refine ⟨disj, Nat.card_image_of_injective (mul_right_injective s) _, ?_⟩
  have idx : (zpowers r).index = 2 := by
    rw [index_eq_two_iff]
    refine ⟨s, fun b => ?_⟩
    rcases forms b with h | ⟨h, hh, rfl⟩
    · refine Or.inr ⟨h, fun c => out ?_⟩
      have := mul_mem (inv_mem h) c
      rwa [inv_mul_cancel_left] at this
    · refine Or.inl ⟨?_, fun c => disj _ c h hh rfl⟩
      have e : s * h * s = h⁻¹ := by
        obtain ⟨k, rfl⟩ := hh
        change s * r ^ k * s = (r ^ k)⁻¹
        rw [mul_assoc, slide, ← mul_assoc, ss, one_mul, zpow_neg]
      rw [e]
      exact inv_mem hh
  have c := (zpowers r).index_mul_card
  rw [idx, Nat.card_zpowers] at c
  exact c.symm

/-- `x.grp.zoo.dihedral-groups.08.solution` -/
theorem wrong_step :
    (∀ (G : Type*) [Group G] (n : ℕ) (r s : G), Subgroup.closure {r, s} = ⊤ → r ^ n = 1 → s ^ 2 = 1 →
      s * r * s = r⁻¹ → s ∉ zpowers r →
      (∀ g : G, g ∈ zpowers r ∨ ∃ h ∈ zpowers r, g = s * h) ∧
      (∀ a ∈ zpowers r, ∀ b ∈ zpowers r, a ≠ s * b) ∧
      Nat.card ((fun h => s * h) '' (zpowers r : Set G)) = Nat.card (zpowers r) ∧
      orderOf r ∣ n ∧ Nat.card (zpowers r) = orderOf r ∧ Nat.card G = 2 * orderOf r ∧
      (orderOf r = n → Nat.card G = 2 * n)) ∧
    (Subgroup.closure {(r 1 : DihedralGroup 3), sr 0} = ⊤ ∧ (r 1 : DihedralGroup 3) ^ 6 = 1 ∧
      (sr 0 : DihedralGroup 3) ^ 2 = 1 ∧
      (sr 0 : DihedralGroup 3) * r 1 * sr 0 = (r 1)⁻¹ ∧
      (sr 0 : DihedralGroup 3) ∉ zpowers (r 1) ∧
      Nat.card (zpowers (r 1 : DihedralGroup 3)) ≠ 6 ∧
      Nat.card (DihedralGroup 3) = 6 ∧ Nat.card (DihedralGroup 3) ≠ 2 * 6) := by
  constructor
  · intro G _ n r s gen rn s2 rel out
    obtain ⟨forms, rest⟩ := forms_and_count gen s2 rel
    obtain ⟨d, e, c⟩ := rest out
    exact ⟨forms, d, e, orderOf_dvd_of_pow_eq_one rn, Nat.card_zpowers r, c,
      fun h => by rw [c, h]⟩
  · refine ⟨(Presentation.polygon 3).1, by decide, by decide, by decide, ?_, ?_,
      by rw [DihedralGroup.nat_card], by rw [DihedralGroup.nat_card]; decide⟩
    · rintro ⟨k, h⟩
      simp at h
    · rw [Nat.card_zpowers, orderOf_r_one]
      decide

/-! ### Exercise 9 -/

/-- `x.grp.zoo.dihedral-groups.09.solution` -/
theorem ordered_proof :
    (∀ (G : Type*) [Group G] (x y : G), orderOf x = 2 → orderOf y = 2 →
      (x ∈ zpowers (x * y) →
        x * (x * y) * x = x * y ∧
        x * (x * y) * x = y * x ∧ y * x = y⁻¹ * x⁻¹ ∧ y⁻¹ * x⁻¹ = (x * y)⁻¹ ∧
        x * y = (x * y)⁻¹ ∧
        (x * y) ^ 2 = 1 ∧ (zpowers (x * y) : Set G) = {1, x * y} ∧
        (x = 1 ∨ x = x * y ∧ y = 1) ∧ False) ∧
      x ∉ zpowers (x * y)) ∧
    (∃ x y : DihedralGroup 3, orderOf x = 2 ∧ orderOf y = 2 ∧ orderOf (x * y) = 3 ∧
      ¬ 2 ∣ orderOf (x * y) ∧ x * y ≠ y * x) := by
  constructor
  · intro G _ x y hx hy
    have xx : x * x = 1 := by rw [← pow_two, ← hx, pow_orderOf_eq_one]
    have yy : y * y = 1 := by rw [← pow_two, ← hy, pow_orderOf_eq_one]
    have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_left xx
    have yi : y⁻¹ = y := inv_eq_of_mul_eq_one_left yy
    have main : x ∈ zpowers (x * y) →
        x * (x * y) * x = x * y ∧
        x * (x * y) * x = y * x ∧ y * x = y⁻¹ * x⁻¹ ∧ y⁻¹ * x⁻¹ = (x * y)⁻¹ ∧
        x * y = (x * y)⁻¹ ∧
        (x * y) ^ 2 = 1 ∧ (zpowers (x * y) : Set G) = {1, x * y} ∧
        (x = 1 ∨ x = x * y ∧ y = 1) ∧ False := by
      intro mem
      have F : x * (x * y) * x = x * y := by
        have comm : Commute x (x * y) := by
          obtain ⟨k, hk⟩ := mem
          change (x * y) ^ k = x at hk
          have := (Commute.refl (x * y)).zpow_left k
          rwa [hk] at this
        rw [comm.eq, mul_assoc, xx, mul_one]
      have B : x * (x * y) * x = y * x := by rw [← mul_assoc x, xx, one_mul]
      have B' : y * x = y⁻¹ * x⁻¹ := by rw [xi, yi]
      have B'' : y⁻¹ * x⁻¹ = (x * y)⁻¹ := (mul_inv_rev _ _).symm
      have I : x * y = (x * y)⁻¹ := F.symm.trans (B.trans (B'.trans B''))
      have A : (x * y) ^ 2 = 1 := by
        rw [pow_two]
        nth_rewrite 2 [I]
        exact mul_inv_cancel _
      have A' : (zpowers (x * y) : Set G) = {1, x * y} := by
        ext z
        constructor
        · rintro ⟨k, rfl⟩
          change (x * y) ^ k ∈ ({1, x * y} : Set G)
          have two : (x * y) ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, A]
          rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
          · rw [zpow_mul, two, one_zpow]; simp
          · rw [zpow_add, zpow_mul, two, one_zpow, one_mul, zpow_one]; simp
        · rintro (rfl | rfl)
          · exact one_mem _
          · exact mem_zpowers _
      have E : x = 1 ∨ x = x * y ∧ y = 1 := by
        have : x ∈ ({1, x * y} : Set G) := by rw [← A']; exact mem
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, mul_left_cancel (a := x) (by rw [mul_one]; exact h.symm)⟩
      have H : False := by
        rcases E with h | ⟨-, h⟩
        · rw [h, orderOf_one] at hx; omega
        · rw [h, orderOf_one] at hy; omega
      exact ⟨F, B, B', B'', I, A, A', E, H⟩
    exact ⟨main, fun h => (main h).2.2.2.2.2.2.2.2⟩
  · have o : (sr 0 : DihedralGroup 3) * sr 1 = r 1 := by decide
    refine ⟨sr 0, sr 1, orderOf_sr _, orderOf_sr _, ?_, ?_, by decide⟩
    · rw [o, orderOf_r_one]
    · rw [o, orderOf_r_one]
      decide

/-! ### Exercise 10 -/

lemma sign_rot (n : ℕ) [NeZero n] :
    Perm.sign (cornerMap n (rot n)) = (-1) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  have e : cornerMap (k + 1) (rot (k + 1)) = (finRotate (k + 1) : Perm (ZMod (k + 1))) := by
    ext x
    rw [cornerMap_rot]
    exact (finRotate_apply (n := k + 1) x).symm
  rw [e]
  exact sign_finRotate (k + 1)

lemma sign_refl (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Perm.sign (cornerMap n (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n)) = (-1) ^ ((n - 1) / 2) := by
  have sq : (cornerMap n (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n)) ^ 2 = 1 := by
    ext x
    rw [pow_two, Perm.mul_apply, Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.cornerMap_refl, Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.cornerMap_refl, neg_neg, Perm.one_apply]
  rw [Perm.sign_of_pow_two_eq_one sq]
  congr 1
  have fixed := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n)))
    (fun x => -x = x)
  have fp : Fintype.card (Function.fixedPoints (cornerMap n (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n))) =
      ((Finset.univ : Finset (ZMod n)).filter (fun x => -x = x)).card := by
    apply Fintype.card_of_subtype
    intro x
    rw [Finset.mem_filter]
    change _ ↔ cornerMap n (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n) x = x
    rw [Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.cornerMap_refl]
    simp
  rw [fp, ZMod.card]
  rw [Finset.card_univ, ZMod.card] at fixed
  change _ + ((Finset.univ : Finset (ZMod n)).filter (fun x => -x ≠ x)).card = n at fixed
  rcases Nat.even_or_odd n with he | ho
  · have two : ((Finset.univ : Finset (ZMod n)).filter (fun x => -x = x)) =
        {0, ((n / 2 : ℕ) : ZMod n)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [ZMod.neg_eq_self_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · refine Or.inr ?_
          rw [show n / 2 = x.val by omega, ZMod.natCast_zmod_val]
      · rintro (h | h)
        · exact Or.inl h
        · refine Or.inr ?_
          rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          obtain ⟨t, ht⟩ := he
          omega
    have ne : (0 : ZMod n) ≠ ((n / 2 : ℕ) : ZMod n) := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
      omega
    rw [two, Finset.card_pair ne] at fixed ⊢
    obtain ⟨t, ht⟩ := he
    omega
  · have one : ((Finset.univ : Finset (ZMod n)).filter (fun x => -x = x)) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [ZMod.neg_eq_self_iff]
      constructor
      · rintro (h | h)
        · exact h
        · obtain ⟨t, ht⟩ := ho
          omega
      · exact Or.inl
    rw [one, Finset.card_singleton] at fixed ⊢

/-- `x.grp.zoo.dihedral-groups.10.solution` -/
theorem even_elements (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ((∀ g : Dih n, Perm.sign (cornerMap n g) = 1) ↔ n % 4 = 1) ∧
    (n % 4 ≠ 1 → Nat.card {g : Dih n // Perm.sign (cornerMap n g) = 1} = n) := by
  let f : Dih n →* ℤˣ := Perm.sign.comp (cornerMap n)
  have gen : ∀ g : Dih n, f (rot n) = 1 → f (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n) = 1 → f g = 1 := by
    intro g a b
    obtain ⟨p, rfl⟩ := (normal_form_bijective hn).surjective g
    rw [map_mul, map_pow, map_pow, a, b, one_pow, one_pow, one_mul]
  have pw (k : ℕ) : ((-1 : ℤˣ) ^ k = 1) ↔ k % 2 = 0 := by
    rw [neg_one_pow_eq_one_iff_even (by decide), Nat.even_iff]
  have both : (f (rot n) = 1 ∧ f (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n) = 1) ↔ n % 4 = 1 := by
    have a : f (rot n) = 1 ↔ (n - 1) % 2 = 0 := by
      change Perm.sign (cornerMap n (rot n)) = 1 ↔ _
      rw [sign_rot, pw]
    have b : f (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n) = 1 ↔ ((n - 1) / 2) % 2 = 0 := by
      change Perm.sign (cornerMap n (Arche.Lessons.GroupProofs.Homomorphisms.PolygonCorners.refl n)) = 1 ↔ _
      rw [sign_refl n hn, pw]
    rw [a, b]
    omega
  have all : (∀ g, f g = 1) ↔ n % 4 = 1 := by
    rw [← both]
    exact ⟨fun h => ⟨h _, h _⟩, fun h g => gen g h.1 h.2⟩
  refine ⟨all, fun h => ?_⟩
  have sur : Function.Surjective f := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one f⟩
    · have : ¬ ∀ g, f g = 1 := fun c => h (all.mp c)
      push Not at this
      obtain ⟨g, hg⟩ := this
      exact ⟨g, (Int.units_eq_one_or (f g)).resolve_left hg⟩
  have c := f.ker.index_mul_card
  rw [index_ker, f.range_eq_top_of_surjective sur, card_top, card_Dih hn,
    Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at c
  change Nat.card f.ker = n
  omega

/-! ### Exercise 11 -/

/-- `x.grp.zoo.dihedral-groups.11.solution` -/
theorem order_pins_down (n : ℕ) [NeZero n] (G : Type*) [Group G] (w z : G)
    (card : Nat.card G = 2 * n) (gen : Subgroup.closure {w, z} = ⊤) (w2 : w ^ 2 = 1) (zn : z ^ n = 1)
    (wz : (w * z) ^ 2 = 1) :
    (∀ g : G, ∃ k : ℕ, k < n ∧ (g = z ^ k ∨ g = w * z ^ k)) ∧
    orderOf z = n ∧ w ∉ zpowers z ∧ orderOf w = 2 ∧ orderOf (w * z) = 2 ∧
    w * (w * z) = z ∧ orderOf (w * (w * z)) = n ∧ Subgroup.closure {w, w * z} = ⊤ ∧
    ∃ e : DihedralGroup n ≃* G, e (.sr 0) = w ∧ e (.r 1) = z := by
  have ww : w * w = 1 := by rw [← pow_two, w2]
  have wi : w⁻¹ = w := inv_eq_of_mul_eq_one_left ww
  have rel : w * z * w = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← wz, pow_two, mul_assoc (w * z)]
  have g' : Presentation.Gen z w := by
    unfold Presentation.Gen
    rw [Set.pair_comm]
    exact gen
  obtain ⟨rep, _, _, _, _, ⟨f, hf, _, _, _, _, size, bij⟩, _⟩ :=
    Presentation.direct_result (n := n) g' ⟨zn, w2, rel⟩
  have good := size.mp card
  obtain ⟨oz, out⟩ := bij.mp good
  have w1 : w ≠ 1 := fun h => out (h ▸ one_mem _)
  have wz1 : w * z ≠ 1 := by
    intro h
    apply out
    have : w = z⁻¹ := eq_inv_of_mul_eq_one_left h
    rw [this]
    exact inv_mem (mem_zpowers z)
  have c : w * (w * z) = z := by rw [← mul_assoc, ww, one_mul]
  refine ⟨rep, oz, out, orderOf_eq_prime w2 w1, orderOf_eq_prime wz wz1, c, by rw [c, oz], ?_,
    MulEquiv.ofBijective f good, hf.2, hf.1⟩
  apply top_unique
  rw [← gen, closure_le]
  intro x hx
  rcases hx with hx | hx
  · rw [hx]
    exact subset_closure (by simp)
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have m : w * (w * z) ∈ Subgroup.closure {w, w * z} :=
      mul_mem (subset_closure (by simp)) (subset_closure (by simp))
    rwa [c] at m

/-! ### Exercise 12 -/

abbrev C2 := Multiplicative (ZMod 2)

lemma card_C2 : Nat.card C2 = 2 := by rw [Nat.card_eq_fintype_card]; rfl

lemma odd_split (m : ℕ) [NeZero m] (hm : Odd m) :
    let H : Subgroup (DihedralGroup (2 * m)) := Subgroup.closure {r 2, sr 0}
    let Z : Subgroup (DihedralGroup (2 * m)) := zpowers (r (m : ZMod (2 * m)))
    Nonempty (DihedralGroup m ≃* H) ∧ Nat.card H = 2 * m ∧
    (∀ h, h ∈ H ↔ ∃ k : ℕ, h = r 2 ^ k ∨ h = sr 0 * r 2 ^ k) ∧
    H.Normal ∧ Z.Normal ∧ (Z : Set (DihedralGroup (2 * m))) = {1, r (m : ZMod (2 * m))} ∧
    H ⊓ Z = ⊥ ∧ H ⊔ Z = ⊤ ∧
    Nonempty (DihedralGroup (2 * m) ≃* H × Z) ∧
    Nonempty (DihedralGroup (2 * m) ≃* DihedralGroup m × C2) := by
  intro H Z
  have m0 : m ≠ 0 := NeZero.ne m
  have : NeZero (2 * m) := ⟨by omega⟩
  let a : H := ⟨r 2, subset_closure (by simp)⟩
  let b : H := ⟨sr 0, subset_closure (by simp)⟩
  have gen : Presentation.Gen a b := by
    unfold Presentation.Gen
    have e : ({a, b} : Set H) = H.subtype ⁻¹' ({r 2, sr 0} : Set (DihedralGroup (2 * m))) := by
      ext z
      simp [Subtype.ext_iff, a, b]
    rw [e]
    exact closure_preimage_eq_top _
  have two : (r 2 : DihedralGroup (2 * m)) = r 1 ^ 2 := by rw [r_one_pow]; rfl
  have o2 : orderOf (r 2 : DihedralGroup (2 * m)) = m := by
    rw [two, orderOf_pow, orderOf_r_one, Nat.gcd_eq_right (dvd_mul_right 2 m)]
    omega
  have oa : orderOf a = m := (orderOf_injective H.subtype Subtype.coe_injective a).symm.trans o2
  have laws : Presentation.Laws m a b := by
    refine ⟨by have := pow_orderOf_eq_one a; rwa [oa] at this, ?_, ?_⟩
    · apply Subtype.ext
      change (sr 0 : DihedralGroup (2 * m)) ^ 2 = 1
      rw [pow_two, sr_mul_self]
    · apply Subtype.ext
      change (sr 0 : DihedralGroup (2 * m)) * r 2 * sr 0 = (r 2)⁻¹
      rw [sr_mul_r, sr_mul_sr, inv_r, zero_add, zero_sub]
  have out : b ∉ zpowers a := by
    rintro ⟨k, h⟩
    have h' := congrArg H.subtype h
    rw [map_zpow] at h'
    change (r 2 : DihedralGroup (2 * m)) ^ k = sr 0 at h'
    rw [two, ← zpow_natCast, ← zpow_mul, r_one_zpow] at h'
    cases h'
  obtain ⟨rep, _, _, _, _, ⟨f, hf, _, _, _, _, size, bij⟩, _⟩ :=
    Presentation.direct_result (n := m) gen laws
  have good : Function.Bijective f := bij.mpr ⟨oa, out⟩
  have cardH : Nat.card H = 2 * m := size.mpr good
  have elems : ∀ h, h ∈ H ↔ ∃ k : ℕ, h = r 2 ^ k ∨ h = sr 0 * r 2 ^ k := by
    intro h
    constructor
    · intro hh
      obtain ⟨k, _, e | e⟩ := rep ⟨h, hh⟩
      · exact ⟨k, Or.inl (congrArg H.subtype e)⟩
      · exact ⟨k, Or.inr (congrArg H.subtype e)⟩
    · rintro ⟨k, rfl | rfl⟩
      · exact pow_mem (subset_closure (by simp)) _
      · exact mul_mem (subset_closure (by simp)) (pow_mem (subset_closure (by simp)) _)
  have normalH : H.Normal := by
    apply normal_of_index_eq_two
    have c := H.index_mul_card
    rw [cardH, DihedralGroup.nat_card] at c
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * m) c
  have mm : (m : ZMod (2 * m)) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have negm : -(m : ZMod (2 * m)) = m := by linear_combination -mm
  have mne : (m : ZMod (2 * m)) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have central : ∀ g : DihedralGroup (2 * m), Commute g (r (m : ZMod (2 * m))) := by
    rintro (i | i)
    · change r i * r _ = r _ * r i
      rw [r_mul_r, r_mul_r, add_comm]
    · change sr i * r _ = r _ * sr i
      rw [sr_mul_r, r_mul_sr, sub_eq_add_neg, negm]
  have centralZ : ∀ g : DihedralGroup (2 * m), ∀ z ∈ Z, Commute g z := by
    intro g z ⟨k, hk⟩
    rw [← hk]
    exact (central g).zpow_right k
  have normalZ : Z.Normal := ⟨fun z hz g => by
    rw [(centralZ g z hz).eq, mul_inv_cancel_right]
    exact hz⟩
  have mm' : (r (m : ZMod (2 * m))) * r (m : ZMod (2 * m)) = 1 := by
    rw [r_mul_r, mm, r_zero]
  have ne1 : (r (m : ZMod (2 * m))) ≠ 1 := by
    rw [← r_zero]
    exact fun h => mne (r.inj h)
  have oZ : orderOf (r (m : ZMod (2 * m))) = 2 := orderOf_eq_prime (by rw [pow_two, mm']) ne1
  have setZ : (Z : Set (DihedralGroup (2 * m))) = {1, r (m : ZMod (2 * m))} := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      have t : (r (m : ZMod (2 * m))) ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, pow_two, mm']
      change r (m : ZMod (2 * m)) ^ k ∈ ({1, r (m : ZMod (2 * m))} : Set _)
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [zpow_mul, t, one_zpow]; simp
      · rw [zpow_add, zpow_mul, t, one_zpow, one_mul, zpow_one]; simp
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have notmem : r (m : ZMod (2 * m)) ∉ H := by
    intro h
    obtain ⟨k, e | e⟩ := (elems _).mp h
    · rw [two, ← pow_mul, r_one_pow] at e
      have e' := congrArg (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) (r.inj e)
      rw [map_natCast, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul] at e'
      rw [ZMod.natCast_eq_zero_iff_even] at e'
      exact Nat.not_even_iff_odd.mpr hm e'
    · rw [two, ← pow_mul, r_one_pow, sr_mul_r] at e
      cases e
  have inter : H ⊓ Z = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hH, hZ⟩
    have : g ∈ ({1, r (m : ZMod (2 * m))} : Set _) := by rw [← setZ]; exact hZ
    rcases this with rfl | rfl
    · exact one_mem _
    · exact absurd hH notmem
  have cardZ : Nat.card Z = 2 := (Nat.card_zpowers _).trans oZ
  have comp : IsComplement' H Z := by
    apply isComplement'_of_card_mul_and_disjoint
    · rw [cardH, cardZ, DihedralGroup.nat_card, mul_comm]
    · rw [disjoint_iff, inter]
  let μ : H × Z →* DihedralGroup (2 * m) := MonoidHom.mk' (fun p => p.1.1 * p.2.1) (by
    rintro ⟨h, z⟩ ⟨k, w⟩
    change h.1 * k.1 * (z.1 * w.1) = h.1 * z.1 * (k.1 * w.1)
    rw [mul_assoc, ← mul_assoc k.1, (centralZ k.1 z.1 z.2).eq]
    simp only [mul_assoc])
  have μb : Function.Bijective μ := comp
  let ε := MulEquiv.ofBijective μ μb
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ζ : Z ≃* C2 := mulEquivOfPrimeCardEq (p := 2) cardZ card_C2
  let η : DihedralGroup m ≃* H := MulEquiv.ofBijective f good
  refine ⟨⟨η⟩, cardH, elems, normalH, normalZ, setZ, inter, comp.sup_eq_top, ⟨ε.symm⟩,
    ⟨ε.symm.trans (MulEquiv.prodCongr η.symm ζ)⟩⟩

lemma even_distinct (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    ¬ Nonempty (DihedralGroup (2 * m) ≃* DihedralGroup m × C2) := by
  rintro ⟨e⟩
  obtain ⟨t, ht⟩ := he
  have all : ∀ x : DihedralGroup m × C2, x ^ m = 1 := by
    rintro ⟨g, c⟩
    have even (G : Type) [Group G] (x : G) (h : x ^ 2 = 1) : x ^ m = 1 := by
      rw [show m = 2 * t by omega, pow_mul, h, one_pow]
    have c2 : c ^ 2 = 1 := by
      have : ∀ c : C2, c ^ 2 = 1 := by decide
      exact this c
    have gm : g ^ m = 1 := by
      rcases g with i | i
      · rw [r_pow, mul_comm, ZMod.natCast_self, zero_mul, r_zero]
      · exact even _ _ (by rw [pow_two, sr_mul_self])
    exact Prod.ext gm (even _ _ c2)
  have h : (r 1 : DihedralGroup (2 * m)) ^ m = 1 := by
    apply e.injective
    rw [map_pow, map_one, all]
  have d := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_r_one] at d
  have := Nat.le_of_dvd (by omega) d
  omega

/-- `x.grp.zoo.dihedral-groups.12.solution` -/
theorem split_or_not :
    (∀ m : ℕ, Odd m →
      let H : Subgroup (DihedralGroup (2 * m)) := Subgroup.closure {r 2, sr 0}
      let Z : Subgroup (DihedralGroup (2 * m)) := zpowers (r (m : ZMod (2 * m)))
      Nonempty (DihedralGroup m ≃* H) ∧ Nat.card H = 2 * m ∧
      (∀ h, h ∈ H ↔ ∃ k : ℕ, h = r 2 ^ k ∨ h = sr 0 * r 2 ^ k) ∧
      H.Normal ∧ Z.Normal ∧ (Z : Set (DihedralGroup (2 * m))) = {1, r (m : ZMod (2 * m))} ∧
      H ⊓ Z = ⊥ ∧ H ⊔ Z = ⊤ ∧
      Nonempty (DihedralGroup (2 * m) ≃* H × Z) ∧
      Nonempty (DihedralGroup (2 * m) ≃* DihedralGroup m × C2)) ∧
    (∀ m : ℕ, 2 ≤ m → Even m → ¬ Nonempty (DihedralGroup (2 * m) ≃* DihedralGroup m × C2)) ∧
    Nonempty (DihedralGroup 2 ≃* C2 × C2) ∧
    Nonempty (DihedralGroup 6 ≃* Perm (Fin 3) × C2) := by
  have split : ∀ m : ℕ, Odd m → _ := fun m hm =>
    have : NeZero m := ⟨by obtain ⟨t, ht⟩ := hm; omega⟩
    odd_split m hm
  refine ⟨split, even_distinct, ?_, ?_⟩
  · obtain ⟨e⟩ := (odd_split 1 odd_one).2.2.2.2.2.2.2.2.2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have c : Nat.card (DihedralGroup 1) = 2 := by rw [DihedralGroup.nat_card]
    exact ⟨e.trans (MulEquiv.prodCongr (mulEquivOfPrimeCardEq (p := 2) c card_C2)
      (MulEquiv.refl _))⟩
  · obtain ⟨e⟩ := (odd_split 3 (by decide)).2.2.2.2.2.2.2.2.2
    let u : Perm (Fin 3) := finRotate 3
    let v : Perm (Fin 3) := swap 1 2
    have laws : Presentation.Laws 3 u v := by
      refine ⟨?_, ?_, ?_⟩ <;> decide
    let f : DihedralGroup 3 →* Perm (Fin 3) := Presentation.direct laws
    have inj : Function.Injective f := by
      have hv := Presentation.direct_values laws
      have key : ∀ g : DihedralGroup 3, f g = 1 → g = 1 := by
        have form : ∀ g : DihedralGroup 3, ∃ a : Fin 2, ∃ k : Fin 3,
            g = sr 0 ^ (a : ℕ) * r 1 ^ (k : ℕ) := by decide
        intro g hg
        obtain ⟨a, k, rfl⟩ := form g
        have hr : f (r 1) = u := hv.1
        have hs : f (sr 0) = v := hv.2
        rw [map_mul, map_pow, map_pow, hr, hs] at hg
        have : ∀ a : Fin 2, ∀ k : Fin 3, (swap 1 2 : Perm (Fin 3)) ^ (a : ℕ) *
            finRotate 3 ^ (k : ℕ) = 1 → a = 0 ∧ k = 0 := by decide
        obtain ⟨rfl, rfl⟩ := this a k hg
        simp
      exact (injective_iff_map_eq_one f).mpr key
    have bij : Function.Bijective f := by
      refine (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
      rw [DihedralGroup.nat_card, Nat.card_perm, Nat.card_fin]
      rfl
    exact ⟨e.trans (MulEquiv.prodCongr (MulEquiv.ofBijective f bij) (MulEquiv.refl _))⟩

/-! ### Exercise 13 -/

section Thirteen

variable {n : ℕ} [NeZero n]

lemma two_reflections (i j : ZMod n) (hn : 1 ≤ n) :
    let d := Nat.gcd (j - i).val n
    let H := Subgroup.closure ({sr i, sr j} : Set (DihedralGroup n))
    Nat.card H = 2 * n / d ∧ Nonempty (H ≃* DihedralGroup (n / d)) ∧ (H = ⊤ ↔ d = 1) := by
  intro d H
  have h := (Generators.certificate n hn).2.2.2.2 i.val (i.val + (j - i).val)
  have e1 : (sr 0 * r 1 ^ (i.val : ℤ) : DihedralGroup n) = sr i := by
    rw [r_one_zpow, sr_mul_r, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  have e2 : (sr 0 * r 1 ^ ((i.val : ℤ) + ((j - i).val : ℤ)) : DihedralGroup n) = sr j := by
    rw [r_one_zpow, sr_mul_r, zero_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel]
  have e3 : ((i.val : ℤ) + ((j - i).val : ℤ) - (i.val : ℤ)).natAbs = (j - i).val := by
    rw [add_sub_cancel_left, Int.natAbs_natCast]
  dsimp only at h
  rw [e1, e2, e3] at h
  exact h

lemma mixed (a i : ZMod n) :
    Subgroup.closure ({r a, sr i} : Set (DihedralGroup n)) = ⊤ ↔ a.val.Coprime n := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have e : Subgroup.closure ({r a, sr i} : Set (DihedralGroup n)) = Subgroup.closure {sr i, sr (i + a)} := by
    apply le_antisymm <;> rw [closure_le] <;> rintro _ (rfl | rfl)
    · have : sr i * sr (i + a) = r a := by rw [sr_mul_sr, add_sub_cancel_left]
      rw [SetLike.mem_coe, ← this]
      exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · have : sr i * r a = sr (i + a) := sr_mul_r _ _
      rw [SetLike.mem_coe, ← this]
      exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))
  rw [e, (two_reflections i (i + a) hn).2.2, add_sub_cancel_left]

/-- The set `K` of the atom. -/
def K (d : ℕ) (i : ZMod n) : Set (DihedralGroup n) :=
  {x | ∃ u : ℤ, x = r ((d : ZMod n) * (u : ZMod n)) ∨ x = sr (i + (d : ZMod n) * (u : ZMod n))}

lemma K_eq (d : ℕ) (hd : d ∣ n) (i : ZMod n) :
    ∃ H : Subgroup (DihedralGroup n), (H : Set (DihedralGroup n)) = K d i ∧
      Nat.card H = 2 * n / d ∧ Nonempty (H ≃* DihedralGroup (n / d)) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  let H := Subgroup.closure ({sr i, sr (i + (d : ZMod n))} : Set (DihedralGroup n))
  have g : Nat.gcd ((i + (d : ZMod n)) - i : ZMod n).val n = d := by
    rw [add_sub_cancel_left, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
    exact Nat.gcd_eq_left hd
  have h := two_reflections i (i + (d : ZMod n)) hn
  simp only [g] at h
  refine ⟨H, ?_, h.1, by have t := h.2.1; rwa [g] at t⟩
  let L : Subgroup (DihedralGroup n) := {
    carrier := K d i
    one_mem' := ⟨0, Or.inl (by simp)⟩
    mul_mem' := by
      rintro _ _ ⟨u, rfl | rfl⟩ ⟨v, rfl | rfl⟩
      · exact ⟨u + v, Or.inl (by rw [r_mul_r, Int.cast_add, mul_add])⟩
      · refine ⟨v - u, Or.inr ?_⟩
        rw [r_mul_sr, Int.cast_sub]
        congr 1
        ring
      · refine ⟨u + v, Or.inr ?_⟩
        rw [sr_mul_r, Int.cast_add]
        congr 1
        ring
      · refine ⟨v - u, Or.inl ?_⟩
        rw [sr_mul_sr, Int.cast_sub]
        congr 1
        ring
    inv_mem' := by
      rintro _ ⟨u, rfl | rfl⟩
      · exact ⟨-u, Or.inl (by rw [inv_r, Int.cast_neg, mul_neg])⟩
      · exact ⟨u, Or.inr (inv_sr _)⟩ }
  change (H : Set (DihedralGroup n)) = (L : Set (DihedralGroup n))
  congr 1
  apply le_antisymm
  · rw [closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨0, Or.inr (by simp)⟩
    · exact ⟨1, Or.inr (by simp)⟩
  · have m1 : sr i ∈ H := subset_closure (by simp)
    have m2 : sr (i + (d : ZMod n)) ∈ H := subset_closure (by simp)
    have rd : r (d : ZMod n) ∈ H := by
      have : sr i * sr (i + (d : ZMod n)) = r (d : ZMod n) := by rw [sr_mul_sr, add_sub_cancel_left]
      rw [← this]
      exact mul_mem m1 m2
    have ru (u : ℤ) : r ((d : ZMod n) * (u : ZMod n)) ∈ H := by
      rw [← r_zpow]
      exact zpow_mem rd u
    rintro x ⟨u, rfl | rfl⟩
    · exact ru u
    · rw [← sr_mul_r]
      exact mul_mem m1 (ru u)

lemma card_pairs (hn : 3 ≤ n) :
    2 * Nat.card {s : Finset (DihedralGroup n) // s.card = 2 ∧ Subgroup.closure (SetLike.coe s) = ⊤} =
      3 * n * n.totient := by
  classical
  have h1 : 1 ≤ n := by omega
  have two : (2 : ZMod n) ≠ 0 := (small_ne hn).2
  have : Fact (1 < n) := ⟨by omega⟩
  have cop (a : ZMod n) : a.val.Coprime n ↔ IsUnit a := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  have notrot (a b : ZMod n) : Subgroup.closure ({r a, r b} : Set (DihedralGroup n)) ≠ ⊤ := by
    intro h
    have le : Subgroup.closure ({r a, r b} : Set (DihedralGroup n)) ≤ zpowers (r 1) := by
      rw [closure_le]
      have m (c : ZMod n) : r c ∈ zpowers (r 1 : DihedralGroup n) := by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
        exact ⟨k, r_one_zpow k⟩
      rintro _ (rfl | rfl) <;> exact m _
    rw [h] at le
    obtain ⟨k, hk⟩ := le (mem_top (sr 0))
    simp at hk
  let f : (ZMod n)ˣ × ZMod n → Finset (DihedralGroup n) := fun p => {r (p.1 : ZMod n), sr p.2}
  let g : (ZMod n)ˣ × ZMod n → Finset (DihedralGroup n) := fun p => {sr p.2, sr (p.2 + (p.1 : ZMod n))}
  let M := Finset.univ.image f
  let R := Finset.univ.image g
  have domain : Fintype.card ((ZMod n)ˣ × ZMod n) = n.totient * n := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card]
  have finj : Function.Injective f := by
    rintro ⟨u, i⟩ ⟨v, j⟩ h
    have a : r (u : ZMod n) ∈ f (v, j) := by rw [← h]; simp [f]
    have b : sr i ∈ f (v, j) := by rw [← h]; simp [f]
    simp [f] at a b
    exact Prod.ext (Units.ext a) b
  have cM : M.card = n.totient * n := by
    rw [Finset.card_image_of_injective _ finj, Finset.card_univ, domain]
  have ne (u : (ZMod n)ˣ) (i : ZMod n) : sr i ≠ sr (i + (u : ZMod n)) := by
    intro h
    have h' := sr.inj h
    have u0 : (u : ZMod n) = 0 := by linear_combination -h'
    exact u.ne_zero u0
  have fiber : ∀ s ∈ R, (Finset.univ.filter (fun p => g p = s)).card = 2 := by
    intro s hs
    obtain ⟨⟨u, i⟩, _, rfl⟩ := Finset.mem_image.mp hs
    have e : Finset.univ.filter (fun p => g p = g (u, i)) = {(u, i), (-u, i + (u : ZMod n))} := by
      ext ⟨v, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have a : sr j ∈ g (u, i) := by rw [← h]; simp [g]
        have b : sr (j + (v : ZMod n)) ∈ g (u, i) := by rw [← h]; simp [g]
        simp only [g, Finset.mem_insert, Finset.mem_singleton, sr.injEq] at a b
        rcases a with rfl | rfl
        · rcases b with b | b
          · exact absurd (b.symm ▸ rfl : sr j = sr (j + (v : ZMod n))) (ne v j)
          · exact Or.inl ⟨Units.ext (add_left_cancel b), rfl⟩
        · rcases b with b | b
          · refine Or.inr ⟨Units.ext ?_, rfl⟩
            rw [Units.val_neg]
            linear_combination b
          · exact absurd (b.symm ▸ rfl : sr (i + (u : ZMod n)) = sr (i + (u : ZMod n) + (v : ZMod n))) (ne v _)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · simp only [g, Units.val_neg, add_neg_cancel_right]
          exact Finset.pair_comm _ _
    rw [e, Finset.card_pair]
    intro h
    have h' := congrArg Prod.snd h
    have u0 : (u : ZMod n) = 0 := by
      change i = i + (u : ZMod n) at h'
      linear_combination -h'
    exact u.ne_zero u0
  have cR : 2 * R.card = n.totient * n := by
    have c := Finset.card_eq_sum_card_image g Finset.univ
    rw [Finset.card_univ, domain] at c
    change n.totient * n = ∑ s ∈ R, (Finset.univ.filter (fun p => g p = s)).card at c
    rw [Finset.sum_congr rfl fiber, Finset.sum_const, smul_eq_mul] at c
    omega
  have disj : Disjoint M R := by
    rw [Finset.disjoint_left]
    intro s hs ht
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, _, h⟩ := Finset.mem_image.mp ht
    have a : r (p.1 : ZMod n) ∈ g q := by rw [h]; simp [f]
    simp [g] at a
  have genR (p : (ZMod n)ˣ × ZMod n) : Subgroup.closure (g p : Set (DihedralGroup n)) = ⊤ := by
    simp only [g, Finset.coe_insert, Finset.coe_singleton]
    rw [(two_reflections _ _ h1).2.2, add_sub_cancel_left]
    exact (cop _).mpr p.1.isUnit
  have genM (p : (ZMod n)ˣ × ZMod n) : Subgroup.closure (f p : Set (DihedralGroup n)) = ⊤ := by
    simp only [f, Finset.coe_insert, Finset.coe_singleton]
    exact (mixed _ _).mpr ((cop _).mpr p.1.isUnit)
  have mixedmem (a i : ZMod n) (h : Subgroup.closure ({r a, sr i} : Set (DihedralGroup n)) = ⊤) :
      ({r a, sr i} : Finset (DihedralGroup n)) ∈ M := by
    have u := (cop _).mp ((mixed a i).mp h)
    exact Finset.mem_image.mpr ⟨(u.unit, i), Finset.mem_univ _, by simp [f]⟩
  have all : ∀ s : Finset (DihedralGroup n),
      (s.card = 2 ∧ Subgroup.closure (SetLike.coe s) = ⊤) ↔ s ∈ M ∪ R := by
    intro s
    rw [Finset.mem_union]
    constructor
    · rintro ⟨c, h⟩
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp c
      rw [Finset.coe_insert, Finset.coe_singleton] at h
      rcases x with a | a <;> rcases y with b | b
      · exact absurd h (notrot a b)
      · exact Or.inl (mixedmem a b h)
      · rw [Finset.pair_comm]
        rw [Set.pair_comm] at h
        exact Or.inl (mixedmem b a h)
      · have u := (cop _).mp ((two_reflections a b h1).2.2.mp h)
        exact Or.inr (Finset.mem_image.mpr ⟨(u.unit, a), Finset.mem_univ _, by simp [g]⟩)
    · rintro (h | h)
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
        exact ⟨Finset.card_pair (fun h => by cases h), genM p⟩
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
        exact ⟨Finset.card_pair (ne _ _), genR p⟩
  have count : Nat.card {s : Finset (DihedralGroup n) // s.card = 2 ∧ Subgroup.closure (SetLike.coe s) = ⊤} =
      (M ∪ R).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight all), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  rw [count, Finset.card_union_of_disjoint disj, mul_add, cM, cR]
  ring

end Thirteen

/-- `x.grp.zoo.dihedral-groups.13.solution` -/
theorem generating_pairs :
    (∀ (n : ℕ), 3 ≤ n →
      (∀ a b : ZMod n, Subgroup.closure ({r a, r b} : Set (DihedralGroup n)) ≠ ⊤) ∧
      (∀ i j : ZMod n, Subgroup.closure ({sr i, sr j} : Set (DihedralGroup n)) = ⊤ ↔
        Nat.gcd (j - i).val n = 1) ∧
      (∀ a i : ZMod n, Subgroup.closure ({r a, sr i} : Set (DihedralGroup n)) = ⊤ ↔
        Nat.gcd a.val n = 1) ∧
      (∀ a i : ZMod n, 1 < Nat.gcd a.val n →
        ∃ H : Subgroup (DihedralGroup n),
          (H : Set (DihedralGroup n)) = {x | ∃ u : ℤ,
            x = r ((Nat.gcd a.val n : ZMod n) * (u : ZMod n)) ∨
            x = sr (i + (Nat.gcd a.val n : ZMod n) * (u : ZMod n))} ∧
          Nat.card H = 2 * n / Nat.gcd a.val n ∧ Nat.card H < 2 * n ∧
          Nonempty (H ≃* DihedralGroup (n / Nat.gcd a.val n)) ∧ r a ∈ H ∧ sr i ∈ H) ∧
      2 * Nat.card {s : Finset (DihedralGroup n) // s.card = 2 ∧ Subgroup.closure (SetLike.coe s) = ⊤} =
        3 * n * n.totient) ∧
    Nat.card {s : Finset (DihedralGroup 3) // s.card = 2 ∧ Subgroup.closure (SetLike.coe s) = ⊤} = 9 ∧
    Nat.card {s : Finset (DihedralGroup 4) // s.card = 2 ∧ Subgroup.closure (SetLike.coe s) = ⊤} = 12 ∧
    Nat.card {s : Finset (DihedralGroup 5) // s.card = 2 ∧ Subgroup.closure (SetLike.coe s) = ⊤} = 30 ∧
    Nat.card {s : Finset (DihedralGroup 6) // s.card = 2 ∧ Subgroup.closure (SetLike.coe s) = ⊤} = 18 := by
  constructor
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    refine ⟨?_, fun i j => (two_reflections i j (by omega)).2.2, mixed, ?_, card_pairs hn⟩
    · intro a b h
      have le : Subgroup.closure ({r a, r b} : Set (DihedralGroup n)) ≤ zpowers (r 1) := by
        rw [closure_le]
        have m (c : ZMod n) : r c ∈ zpowers (r 1 : DihedralGroup n) := by
          obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
          exact ⟨k, r_one_zpow k⟩
        rintro _ (rfl | rfl) <;> exact m _
      rw [h] at le
      obtain ⟨k, hk⟩ := le (mem_top (sr 0))
      simp at hk
    · intro a i hd
      have dn := Nat.gcd_dvd_right a.val n
      obtain ⟨H, hH, card, iso⟩ := K_eq (Nat.gcd a.val n) dn i
      refine ⟨H, hH, card, ?_, iso, ?_, ?_⟩
      · rw [card]
        exact Nat.div_lt_self (by omega) hd
      · obtain ⟨t, ht⟩ := Nat.gcd_dvd_left a.val n
        rw [← SetLike.mem_coe, hH]
        refine ⟨t, Or.inl ?_⟩
        rw [Int.cast_natCast, ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
      · rw [← SetLike.mem_coe, hH]
        exact ⟨0, Or.inr (by simp)⟩
  · have a := card_pairs (n := 3) (by omega)
    have b := card_pairs (n := 4) (by omega)
    have c := card_pairs (n := 5) (by omega)
    have d := card_pairs (n := 6) (by omega)
    have t3 : Nat.totient 3 = 2 := by decide
    have t4 : Nat.totient 4 = 2 := by decide
    have t5 : Nat.totient 5 = 4 := by decide
    have t6 : Nat.totient 6 = 2 := by decide
    rw [t3] at a
    rw [t4] at b
    rw [t5] at c
    rw [t6] at d
    omega

end Arche.Lessons.Sol.L8.B18
