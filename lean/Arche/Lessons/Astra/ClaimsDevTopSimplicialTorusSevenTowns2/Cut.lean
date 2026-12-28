import Arche.Lessons.Simplicial.Torus

open Arche.Lessons.Simplicial.Torus

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Cut

noncomputable section

abbrev I := Fin 7 ⊕ Fin 7
abbrev Cycles := LinearMap.ker d₁
abbrev Z2 := ℤ × ℤ

/-- Orient the two types of triangles oppositely, so the full surface
has coefficient one everywhere. -/
def coeff : I → Triangles →ₗ[ℤ] ℤ
  | .inl i => (LinearMap.proj i).comp (LinearMap.fst ℤ V V)
  | .inr i => -((LinearMap.proj i).comp (LinearMap.snd ℤ V V))

def whole (r : ℤ) : Triangles := (fun _ => r, fun _ => -r)

lemma coeff_whole (i : I) (r : ℤ) : coeff i (whole r) = r := by
  cases i <;> simp [coeff,whole]

lemma zero_whole (r : ℤ) : d₂ (whole r) = 0 := by
  apply Subtype.ext
  change faces (whole r) = 0
  ext i <;> simp [faces,whole,S]

lemma relation (x : Triangles) (h : d₂ x = 0) : ∀ i j, coeff i x = coeff j x := by
  have he : faces x = 0 := congrArg Subtype.val h
  have hz : -x.1 - x.2 = 0 := congrArg (fun z : Edges => z.2.2) he
  have hy : S x.1 + x.2 = 0 := congrArg (fun z : Edges => z.2.1) he
  have hb := (sub_eq_zero.mp hz).symm
  rw [hb, ← sub_eq_add_neg] at hy
  have ha := (constant _).mp (sub_eq_zero.mp hy)
  intro i j
  have h' (k : I) : coeff k x = x.1 0 := by
    cases k with
    | inl k => exact congrFun ha k
    | inr k =>
      change -x.2 k = _
      rw [hb,Pi.neg_apply,neg_neg]
      exact congrFun ha k
  exact (h' i).trans (h' j).symm

/-- Restrict the triangle chains by deleting precisely three coordinates. -/
def remaining (i j k : I) : Submodule ℤ Triangles :=
  LinearMap.ker (coeff i) ⊓ LinearMap.ker (coeff j) ⊓ LinearMap.ker (coeff k)

def boundary (i j k : I) := d₂.comp (remaining i j k).subtype

lemma no_two_cycles (i j k : I) : LinearMap.ker (boundary i j k) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have h : ∀ t, coeff t x.val = 0 := fun t =>
    (relation x.val hx t i).trans x.property.1.1
  apply Subtype.ext
  apply Prod.ext
  · funext t; exact h (.inl t)
  · funext t; exact neg_eq_zero.mp (h (.inr t))

def idx (i : I) : Triangles :=
  (fun k => if Sum.inl k = i then 1 else 0, fun k => if Sum.inr k = i then -1 else 0)

lemma at_idx (i j : I) : coeff i (idx j) = if i = j then 1 else 0 := by
  cases i <;> simp [coeff,idx]
  split <;> simp

private lemma split :
    ∃ (p : Cycles →ₗ[ℤ] Z2) (s : Z2 →ₗ[ℤ] Cycles),
      (∀ z, p (s z) = z) ∧ (∀ x, p x = 0 ↔ ∃ t, d₂ t = x) := by
  obtain ⟨e⟩ := homology.2.2.2.2.1
  let p := e.toLinearMap.comp (LinearMap.range d₂).mkQ
  have hp : Function.Surjective p := e.surjective.comp (LinearMap.range d₂).mkQ_surjective
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  refine ⟨p,s,fun z => LinearMap.congr_fun hs z, fun x => ?_⟩
  change e (Submodule.Quotient.mk x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The old two generators and the rims of two deleted triangles give all cycles
modulo the remaining boundaries. The third rim is eliminated by the surface relation. -/
theorem cut (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nonempty ((Cycles ⧸ LinearMap.range (boundary i j k)) ≃ₗ[ℤ] Z2 × Z2) := by
  obtain ⟨p,s,hs,hp⟩ := split
  let rim : Z2 →ₗ[ℤ] Triangles := (LinearMap.fst ℤ ℤ ℤ).smulRight (idx j) +
    (LinearMap.snd ℤ ℤ ℤ).smulRight (idx k)
  have hc (z : Z2) : coeff i (rim z) = 0 ∧ coeff j (rim z) = z.1 ∧ coeff k (rim z) = z.2 := by
    have hr : rim z = z.1 • idx j + z.2 • idx k := rfl
    simp only [hr,map_add,map_smul,at_idx]
    simp [hij,hik,hjk,hjk.symm]
  let Q := LinearMap.range (boundary i j k)
  let g : Z2 × Z2 →ₗ[ℤ] Cycles := s.coprod (d₂.comp rim)
  have he (u v : Z2) : g (u,v) = s u + d₂ (rim v) := rfl
  have hinj : Function.Injective (Q.mkQ.comp g) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u,v⟩ h
    change (Submodule.Quotient.mk (g (u,v)) : Cycles ⧸ Q) = 0 at h
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero Q).mp h
    change d₂ x.val = g (u,v) at hx
    rw [he] at hx
    have hu := congrArg p hx
    rw [map_add,hs,(hp _).mpr ⟨_,rfl⟩,(hp _).mpr ⟨_,rfl⟩,add_zero] at hu
    subst u
    rw [map_zero,zero_add] at hx
    have hz := relation (x.val - rim v) (by rw [map_sub,hx,sub_self])
    have hj := hz j i
    have hk := hz k i
    obtain ⟨⟨hi,hj'⟩,hk'⟩ := x.property
    change coeff i x.val = 0 at hi
    change coeff j x.val = 0 at hj'
    change coeff k x.val = 0 at hk'
    rw [map_sub,map_sub,hj',hi,(hc v).1,(hc v).2.1] at hj
    rw [map_sub,map_sub,hk',hi,(hc v).1,(hc v).2.2] at hk
    exact Prod.ext rfl (Prod.ext (by simpa using hj) (by simpa using hk))
  have hsurj : Function.Surjective (Q.mkQ.comp g) := by
    intro q
    obtain ⟨x,rfl⟩ := Q.mkQ_surjective q
    obtain ⟨t,ht⟩ := (hp (x - s (p x))).mp (by rw [map_sub,hs,sub_self])
    let v : Z2 := (coeff j t - coeff i t, coeff k t - coeff i t)
    refine ⟨(p x,v),?_⟩
    symm
    apply sub_eq_zero.mp
    change Q.mkQ x - Q.mkQ (g _) = 0
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero Q).mpr
    have hr : t - whole (coeff i t) - rim v ∈ remaining i j k := by
      simp only [remaining,Submodule.mem_inf,LinearMap.mem_ker,map_sub,coeff_whole,
        (hc v).1,(hc v).2.1,(hc v).2.2]
      simp [v]
    refine ⟨⟨_,hr⟩,?_⟩
    change d₂ (t - whole (coeff i t) - rim v) = x - g (p x,v)
    rw [map_sub,map_sub,zero_whole,sub_zero,ht,he,sub_add_eq_sub_sub]
  exact ⟨(LinearEquiv.ofBijective _ ⟨hinj,hsurj⟩).symm⟩

theorem three_triangles_out (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nonempty ((Cycles ⧸ LinearMap.range (boundary i j k)) ≃ₗ[ℤ] Z2 × Z2) ∧
    LinearMap.ker (boundary i j k) = ⊥ ∧
    Module.finrank ℤ (Cycles ⧸ LinearMap.range (boundary i j k)) = 4 ∧
    Module.finrank ℤ (LinearMap.ker (boundary i j k)) = 0 := by
  obtain ⟨e⟩ := cut i j k hij hik hjk
  refine ⟨⟨e⟩, no_two_cycles i j k, ?_, ?_⟩
  · rw [e.finrank_eq]
    simp [Z2,Module.finrank_prod]
  · rw [no_two_cycles]
    simp

end

end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Cut
