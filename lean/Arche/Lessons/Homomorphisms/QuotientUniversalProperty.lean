import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Lessons.Homomorphisms.QuotientUniversalProperty

open scoped Pointwise

/-- grp.homs.quotient-universal-property.proof-constant-on-cosets -/
theorem by_constancy {G H : Type*} [Group G] [Group H] (N : Subgroup G) [N.Normal]
    (f : G →* H) :
    (N ≤ f.ker ↔ ∀ a b : G, (a : G ⧸ N) = b → f a = f b) ∧
    (N ≤ f.ker ↔ ∃ g : G ⧸ N → H, ∀ a : G, g a = f a) ∧
    (N ≤ f.ker → ∀ g : G ⧸ N → H, (∀ a : G, g a = f a) →
      (∀ u : G ⧸ N → H, (∀ a : G, u a = f a) → u = g) ∧
      ∃ φ : G ⧸ N →* H, ⇑φ = g ∧ φ.range = f.range ∧
        φ.ker = f.ker.map (QuotientGroup.mk' N) ∧
        (∀ a : G, (a : G ⧸ N) ∈ φ.ker ↔ a • (N : Set G) ⊆ f.ker) ∧
        (Function.Injective g ↔ N = f.ker)) ∧
    ∃ E : (G ⧸ N →* H) ≃ {p : G →* H // N ≤ p.ker},
      ∀ u, (E u).val = u.comp (QuotientGroup.mk' N) := by
  have s1 (p : G →* H) (h : N ≤ p.ker) (a b : G) (e : (a : G ⧸ N) = b) :
      p a = p b := by
    have hn : p (a⁻¹ * b) = 1 := h (QuotientGroup.eq.mp e)
    calc
      p a = p a * p (a⁻¹ * b) := by rw [hn, mul_one]
      _ = p (a * (a⁻¹ * b)) := (map_mul p _ _).symm
      _ = p b := by rw [mul_inv_cancel_left]
  let s2 (p : G →* H) (hc : ∀ a b : G, (a : G ⧸ N) = b → p a = p b) :
      G ⧸ N → H := Quotient.lift p fun a b e => hc a b (Quotient.sound e)
  have s3 (hex : ∃ g : G ⧸ N → H, ∀ a : G, g a = f a) : N ≤ f.ker := by
    obtain ⟨g, hg⟩ := hex
    intro n hn
    have e : (n : G ⧸ N) = ↑(1 : G) := (QuotientGroup.eq_one_iff n).mpr hn
    change f n = 1
    rw [← hg n, e, hg, map_one]
  have s4 (p : G →* H) (g u : G ⧸ N → H) (hg : ∀ a : G, g a = p a)
      (hu : ∀ a : G, u a = p a) : u = g :=
    funext fun x => Quotient.inductionOn x fun a => (hu a).trans (hg a).symm
  let s5 (p : G →* H) (g : G ⧸ N → H) (hg : ∀ a : G, g a = p a) : G ⧸ N →* H :=
    { toFun := g
      map_one' := (hg 1).trans (map_one p)
      map_mul' := fun x y => Quotient.inductionOn₂ x y fun a b => by
        change g (↑(a * b) : G ⧸ N) = g a * g b
        rw [hg, hg, hg, map_mul] }
  refine ⟨⟨s1 f, fun hc => s3 ⟨s2 f hc, fun _ => rfl⟩⟩,
    ⟨fun h => ⟨s2 f (s1 f h), fun _ => rfl⟩, s3⟩, ?_, ?_⟩
  · intro h g hg
    let φ := s5 f g hg
    have value (a : G) : φ a = f a := hg a
    have s6 : φ.range = f.range := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact Quotient.inductionOn x fun a => ⟨a, (value a).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, value a⟩
    have s7 (a : G) : (a : G ⧸ N) ∈ φ.ker ↔ a ∈ f.ker := by
      change φ a = 1 ↔ f a = 1
      rw [value]
    have kernel : φ.ker = f.ker.map (QuotientGroup.mk' N) := by
      ext x
      constructor
      · obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
        exact fun hx => ⟨a, (s7 a).mp hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact (s7 a).mpr ha
    have inside (a : G) : (a : G ⧸ N) ∈ φ.ker ↔ a • (N : Set G) ⊆ f.ker := by
      rw [s7]
      constructor
      · rintro ha _ ⟨n, hn, rfl⟩
        exact f.ker.mul_mem ha (h hn)
      · exact fun sub => sub ⟨1, N.one_mem, mul_one a⟩
    have s8 : Function.Injective g ↔ N = f.ker := by
      constructor
      · intro inj
        refine le_antisymm h ?_
        intro k hk
        apply (QuotientGroup.eq_one_iff k).mp
        apply inj
        change g k = g (↑(1 : G) : G ⧸ N)
        rw [hg, hg, map_one]
        exact hk
      · intro e x y
        exact Quotient.inductionOn₂ x y fun a b he => by
          rw [hg, hg] at he
          apply QuotientGroup.eq.mpr
          rw [e]
          change f (a⁻¹ * b) = 1
          rw [map_mul, map_inv, he, inv_mul_cancel]
    exact ⟨fun u => s4 f g u hg, φ, rfl, s6, kernel, inside, s8⟩
  · -- s9. Precomposition lands in the subtype and descent gives its inverse.
    let pre (u : G ⧸ N →* H) : {p : G →* H // N ≤ p.ker} :=
      ⟨u.comp (QuotientGroup.mk' N), fun n hn => by
        change u (n : G ⧸ N) = 1
        rw [(QuotientGroup.eq_one_iff n).mpr hn, map_one]⟩
    let down (p : {p : G →* H // N ≤ p.ker}) :=
      s5 p.val (s2 p.val (s1 p.val p.property)) (fun _ => rfl)
    have left : Function.LeftInverse down pre := by
      intro u
      have eq := s4 (pre u).val u (down (pre u)) (fun _ => rfl) (fun _ => rfl)
      exact MonoidHom.ext (congrFun eq)
    have right : Function.RightInverse down pre :=
      fun _ => Subtype.ext (MonoidHom.ext fun _ => rfl)
    exact ⟨⟨pre, down, left, right⟩, fun _ => rfl⟩

end Arche.Lessons.Homomorphisms.QuotientUniversalProperty
