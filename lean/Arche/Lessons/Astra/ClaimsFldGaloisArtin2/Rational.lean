import Arche.Lessons.Galois.SixFunctions

namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Rational

noncomputable section

open IntermediateField Set

abbrev L := RatFunc ℝ
abbrev X : L := RatFunc.X
abbrev Aut := L ≃ₐ[ℝ] L

lemma ext_X {φ ψ : L →ₐ[ℝ] L} (h : φ X = ψ X) : φ = ψ := by
  ext1 x
  have hx : x ∈ ℝ⟮X⟯ := RatFunc.adjoin_X (K := ℝ) ▸ mem_top
  induction hx using adjoin_induction with
  | mem x hx => rw [mem_singleton_iff.mp hx]; exact h
  | algebraMap x => rw [φ.commutes, ψ.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

lemma auto_ext {φ ψ : Aut} (h : φ X = ψ X) : φ = ψ :=
  AlgEquiv.ext fun x => DFunLike.congr_fun (ext_X (φ := φ.toAlgHom) (ψ := ψ.toAlgHom) h) x

lemma involution (y : L) (hy : Transcendental ℝ y)
    (h : ∀ φ : L →ₐ[ℝ] L, φ X = y → φ y = X) :
    ∃ σ : Aut, σ X = y ∧ σ⁻¹ = σ := by
  let φ := RatFunc.liftAlgHom (Polynomial.aeval y)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (transcendental_iff_injective.mp hy))
  have he : φ X = y := by
    have := RatFunc.liftAlgHom_apply_div (Polynomial.aeval y)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (transcendental_iff_injective.mp hy)) Polynomial.X 1
    simpa [φ, RatFunc.algebraMap_X] using this
  have hh : φ.comp φ = AlgHom.id ℝ L := ext_X (by rw [AlgHom.comp_apply, he, h φ he]; rfl)
  exact ⟨AlgEquiv.ofAlgHom φ φ hh hh, he, rfl⟩

abbrev E := ℝ⟮X^2⟯

lemma fixes {σ : Aut} (hs : σ X = -X) {x : L} (hx : x ∈ E) : σ x = x := by
  induction hx using adjoin_induction with
  | mem x hx => rw [mem_singleton_iff.mp hx, map_pow, hs, neg_sq]
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

lemma decompose (x : L) : ∃ p q : L, p ∈ E ∧ q ∈ E ∧ x = p + q * X := by
  have hx : x ∈ ℝ⟮X⟯ := RatFunc.adjoin_X (K := ℝ) ▸ mem_top
  have h2 : X^2 ∈ E := mem_adjoin_simple_self _ _
  induction hx using adjoin_induction with
  | mem x hx =>
    exact ⟨0, 1, E.zero_mem, E.one_mem, by simp [mem_singleton_iff.mp hx]⟩
  | algebraMap x => exact ⟨_, 0, E.algebraMap_mem x, E.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    obtain ⟨c,d,hc,hd,rfl⟩ := hy
    exact ⟨_, _, E.add_mem ha hc, E.add_mem hb hd, by ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    obtain ⟨c,d,hc,hd,rfl⟩ := hy
    exact ⟨_, _, E.add_mem (E.mul_mem ha hc) (E.mul_mem (E.mul_mem hb hd) h2),
      E.add_mem (E.mul_mem ha hd) (E.mul_mem hb hc), by ring⟩
  | inv x _ hx =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hx
    by_cases hz : a + b * X = 0
    · exact ⟨0,0,E.zero_mem,E.zero_mem,by simp [hz]⟩
    obtain ⟨σ,hs,_⟩ := involution (-X) (fun h => RatFunc.transcendental_X
      (by simpa using h.neg)) (by intro φ h; rw [map_neg, h, neg_neg])
    have hn : a - b * X ≠ 0 := by
      simpa [map_add, map_mul, fixes hs ha, fixes hs hb, hs, sub_eq_add_neg] using
        (map_ne_zero σ).mpr hz
    have hd := E.sub_mem (E.pow_mem ha 2) (E.mul_mem (E.pow_mem hb 2) h2)
    refine ⟨_, _, E.div_mem ha hd, E.div_mem (E.neg_mem hb) hd, ?_⟩
    erw [show a^2-b^2*X^2 = (a+b*X)*(a-b*X) by ring]
    field_simp
    ring


lemma separate {σ : Aut} (hs : σ X = -X) {a b c d : L}
    (ha : σ a = a) (hb : σ b = b) (hc : σ c = c) (hd : σ d = d)
    (h : a+b*X = c+d*X) : a = c ∧ b = d := by
  have h' := congrArg σ h
  rw [map_add, map_add, map_mul, map_mul, hs, ha, hb, hc, hd] at h'
  constructor
  · linear_combination h/2 + h'/2
  · apply mul_right_cancel₀ (show X ≠ 0 from RatFunc.X_ne_zero)
    linear_combination h/2 - h'/2

theorem even :
    ∃ σ : Aut, σ X = -X ∧
      (∀ x : L, ∃! p : L × L, σ p.1 = p.1 ∧ σ p.2 = p.2 ∧ x = p.1 + p.2 * X) ∧
      {x : L | σ x = x} = (ℝ⟮X^2⟯ : Set L) := by
  obtain ⟨σ,hs,_⟩ := involution (-X) (fun h => RatFunc.transcendental_X
    (by simpa using h.neg)) (by intro φ h; rw [map_neg, h, neg_neg])
  refine ⟨σ, hs, ?_, ?_⟩
  · intro x
    obtain ⟨a,b,ha,hb,h⟩ := decompose x
    refine ⟨(a,b), ⟨fixes hs ha, fixes hs hb, h⟩, ?_⟩
    rintro ⟨c,d⟩ ⟨hc,hd,he⟩
    obtain ⟨rfl,rfl⟩ := separate hs (fixes hs ha) (fixes hs hb) hc hd (h.symm.trans he)
    rfl
  · ext x
    refine ⟨fun hx => ?_, fixes hs⟩
    obtain ⟨a,b,ha,hb,h⟩ := decompose x
    have e : x = a := (separate hs hx (map_zero σ) (fixes hs ha) (fixes hs hb)
      (by simpa using h)).1
    exact e.symm ▸ ha

open Galois.SixFunctions

def images : Set L := {X, 1-X, 1/X, 1/(1-X), (X-1)/X, X/(X-1)}

lemma x0 : X ≠ 0 := RatFunc.X_ne_zero
lemma xm : X-1 ≠ 0 := sub_ne_zero.mpr fun e =>
  RatFunc.transcendental_X (e.symm ▸ (isAlgebraic_one : IsAlgebraic ℝ (1:L)))

lemma stable (y : L) (hy : y ∈ images) : 1-y ∈ images ∧ 1/y ∈ images := by
  have h := x0
  have h' := xm
  have hz : 1-X ≠ 0 := by rw [← neg_sub X]; exact neg_ne_zero.mpr h'
  simp only [images, mem_insert_iff, mem_singleton_iff] at *
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.inr (.inl rfl), .inr (.inr (.inl rfl))⟩
  · exact ⟨.inl (by ring), .inr (.inr (.inr (.inl rfl)))⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inl (by field_simp))))), .inl (by simp)⟩
  · exact ⟨.inr (.inr (.inr (.inr (.inr (by field_simp; ring))))),
      .inr (.inl (by simp))⟩
  · exact ⟨.inr (.inr (.inl (by field_simp; ring))), .inr (.inr (.inr (.inr (.inr (by simp)))))⟩
  · exact ⟨.inr (.inr (.inr (.inl (by field_simp; ring)))), .inr (.inr (.inr (.inr (.inl (by simp)))))⟩

lemma generators : ∃ a b : Aut, a X = 1-X ∧ b X = 1/X ∧ a⁻¹ = a ∧ b⁻¹ = b := by
  obtain ⟨a,ha,ia⟩ := involution (1-X) (fun h => RatFunc.transcendental_X
    (by simpa using (isAlgebraic_one : IsAlgebraic ℝ (1:L)).sub h))
    (by intro φ h; rw [map_sub, map_one, h, sub_sub_cancel])
  obtain ⟨b,hb,ib⟩ := involution (1/X) (fun h => RatFunc.transcendental_X
    (by simpa using h.inv))
    (by intro φ h; rw [map_div₀, map_one, h]; simp)
  exact ⟨a,b,ha,hb,ia,ib⟩

lemma elements {a b : Aut} (ha : a X = 1-X) (hb : b X = 1/X)
    (ia : a⁻¹ = a) (ib : b⁻¹ = b) :
    (fun σ : Aut => σ X) '' (Subgroup.closure {a,b} : Set Aut) = images := by
  let G := Subgroup.closure ({a,b} : Set Aut)
  have ma : a ∈ G := Subgroup.subset_closure (by simp)
  have mb : b ∈ G := Subgroup.subset_closure (by simp)
  apply Set.Subset.antisymm
  · rintro _ ⟨σ,hσ,rfl⟩
    change σ X ∈ images
    have act (τ : Aut) (hτ : τ X ∈ images) (ρ : Aut) (hρ : ρ ∈ ({a,b} : Set Aut)) :
        (τ * ρ) X ∈ images := by
      change τ (ρ X) ∈ images
      rcases hρ with rfl | h
      · rw [ha, map_sub, map_one]; exact (stable _ hτ).1
      · rw [mem_singleton_iff.mp h, hb, map_div₀, map_one]; exact (stable _ hτ).2
    induction hσ using Subgroup.closure_induction_right with
    | one => exact .inl rfl
    | mul_right x _ y hy ih => exact act x ih y hy
    | mul_inv_cancel x _ y hy ih =>
      have hy' : y⁻¹ = y := by
        simp only [mem_insert_iff, mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        exacts [ia, ib]
      rw [hy']; exact act x ih y hy
  · intro y hy
    simp only [images, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, G.one_mem, rfl⟩
    · exact ⟨a,ma,ha⟩
    · exact ⟨b,mb,hb⟩
    · refine ⟨a*b,G.mul_mem ma mb, ?_⟩
      change a (b X) = _
      rw [hb, map_div₀, map_one, ha]
    · refine ⟨b*a,G.mul_mem mb ma, ?_⟩
      change b (a X) = _
      rw [ha, map_sub, map_one, hb]
      field_simp [x0]
    · refine ⟨(b*a)*b,G.mul_mem (G.mul_mem mb ma) mb, ?_⟩
      change b (a (b X)) = _
      rw [hb, map_div₀, map_one, ha, map_div₀, map_one, map_sub, map_one, hb]
      rw [show 1-1/X = (X-1)/X by field_simp [x0]]
      simp

lemma count {a b : Aut} (ha : a X = 1-X) (hb : b X = 1/X)
    (ia : a⁻¹ = a) (ib : b⁻¹ = b) : Nat.card (Subgroup.closure ({a,b} : Set Aut)) = 6 := by
  let G := Subgroup.closure ({a,b} : Set Aut)
  have ma : a ∈ G := Subgroup.subset_closure (by simp)
  have mb : b ∈ G := Subgroup.subset_closure (by simp)
  have inj : Function.Injective (fun σ : Aut => σ X) := fun _ _ h => auto_ext h
  have he : Nat.card G = images.ncard := by
    change Nat.card (G : Set Aut) = _
    rw [Nat.card_coe_set_eq, ← elements ha hb ia ib, ncard_image_of_injective _ inj]
  have upper : Nat.card G ≤ 6 := by
    rw [he]
    unfold images
    iterate 5
      refine (ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    simp
  have pos : 0 < Nat.card G := by
    rw [he]
    exact (ncard_pos (by unfold images; toFinite_tac)).mpr ⟨X,.inl rfl⟩
  obtain ⟨σ,hs,_⟩ := even
  have h2 : orderOf a = 2 := by
    apply orderOf_eq_prime
    · rw [sq]
      simpa only [ia] using inv_mul_cancel a
    · intro h
      have e : X = 1-X := by rw [← ha, h]; rfl
      have e' := congrArg σ e
      rw [map_sub, map_one, hs] at e'
      have : (1:L) = 0 := by linear_combination -(e+e')/2
      exact one_ne_zero this
  have h3 : orderOf (a*b) = 3 := by
    apply orderOf_eq_prime
    · have h : (a*b)^2 = b*a := by
        apply auto_ext
        rw [sq]
        change a (b (a (b X))) = b (a X)
        have eq : a (b X) = 1/(1-X) := by rw [hb, map_div₀, map_one, ha]
        rw [eq, map_div₀, map_one, map_sub, map_one, hb, map_div₀, map_one,
          map_sub, map_one, map_div₀, map_one, ha, map_sub, map_one, hb]
        rw [show 1-1/(1-X) = X/(X-1) by
          have h : 1-X ≠ 0 := by rw [← neg_sub X]; exact neg_ne_zero.mpr xm
          field_simp [xm]; ring]
        simp only [one_div, inv_div]
        field_simp [x0]
      rw [pow_succ, h]
      simpa only [mul_inv_rev, ia, ib] using inv_mul_cancel (a*b)
    · intro h
      have e : a = b := by rw [← mul_inv_eq_one, ib]; exact h
      have t := ha.symm.trans ((congrArg (fun τ : Aut => τ X) e).trans hb)
      have t' := congrArg σ t
      rw [map_sub, map_one, map_div₀, map_one, hs, div_neg] at t'
      have : (1:L) = 0 := by linear_combination (t+t')/2
      exact one_ne_zero this
  have d₂ := G.orderOf_dvd_natCard ma
  have d₃ := G.orderOf_dvd_natCard (G.mul_mem ma mb)
  rw [h2] at d₂
  rw [h3] at d₃
  change Nat.card G = 6
  omega

/-- The two generators produce exactly the six displayed substitutions.
The fixed-field theorem now applies to this actual subgroup. -/
theorem six :
    ∃ a b : Aut, a X = 1-X ∧ b X = 1/X ∧
      let G := Subgroup.closure ({a,b} : Set Aut)
      Nat.card G = 6 ∧
      (fun σ : Aut => σ X) '' (G : Set Aut) =
        {X, 1-X, 1/X, 1/(1-X), (X-1)/X, X/(X-1)} ∧
      ∀ σ ∈ G, σ ((X^2-X+1)^3 / (X^2*(X-1)^2)) = (X^2-X+1)^3 / (X^2*(X-1)^2) := by
  obtain ⟨a,b,ha,hb,ia,ib⟩ := generators
  have he := elements ha hb ia ib
  have hc := count ha hb ia ib
  refine ⟨a, b, ha, hb, hc, he, ?_⟩
  let G := Subgroup.closure ({a,b} : Set Aut)
  have hf : fixedField G = ℝ⟮j X⟯ := by
    apply Galois.SixFunctions.fixed G hc
    intro σ hσ
    change σ X ∈ images
    rw [← he]
    exact ⟨σ, hσ, rfl⟩
  exact (mem_fixedField_iff G (j X)).mp (by rw [hf]; exact mem_adjoin_simple_self _ _)

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Rational
