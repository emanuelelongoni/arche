import Arche.Lessons.First.W7Embeddings.EgCount
import Arche.Lessons.First.W7Symmetry.HowMany

set_option autoImplicit false

namespace Arche.Developments.AsManyAsDegree.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.symmetry.torsor.as-many-as-the-degree`, stated in the
section "Embeddings, symmetries, places".

The embeddings of `L` into `Ω` over `K` are the elements of `L →ₐ[K] Ω`, and `x.fieldRange` is the
image of `x`. The different images are the elements of `Set.range` of the map `x ↦ x.fieldRange`.
-/

open IntermediateField Module Arche.Lessons.First

section
variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]

/-- The embedding `x ∘ g⁻¹`: first `g⁻¹`, then `x`. -/
def move (g : L ≃ₐ[K] L) (x : L →ₐ[K] Ω) : L →ₐ[K] Ω := x.comp (g⁻¹ : L ≃ₐ[K] L).toAlgHom

/-- Two embeddings are carried into each other exactly if they have the same image. -/
theorem same_image (x y : L →ₐ[K] Ω) :
    (∃ g : L ≃ₐ[K] L, y = move g x) ↔ x.fieldRange = y.fieldRange := by
  rw [← W7Symmetry.Torsor.same_image (x : W7Symmetry.Torsor.Emb K L Ω) y]
  exact exists_congr fun g => eq_comm

/-- As `x` is injective, `x ∘ g⁻¹` determines `g`. -/
theorem unique {x : L →ₐ[K] Ω} {g h : L ≃ₐ[K] L} (e : move g x = move h x) : g = h :=
  W7Symmetry.Torsor.orbit_injective (x : W7Symmetry.Torsor.Emb K L Ω) e

/-- An embedding is an automorphism and a place: choose one embedding with each image. -/
theorem count : Nat.card (L →ₐ[K] Ω) =
    Nat.card (L ≃ₐ[K] L) * Nat.card (Set.range fun x : L →ₐ[K] Ω => x.fieldRange) := by
  rw [← Nat.card_prod]
  choose pick hpick using fun P : Set.range fun x : L →ₐ[K] Ω => x.fieldRange => P.2
  have img (g : L ≃ₐ[K] L) (x : L →ₐ[K] Ω) : (move g x).fieldRange = x.fieldRange :=
    ((same_image x _).mp ⟨g, rfl⟩).symm
  refine (Nat.card_congr (Equiv.ofBijective (fun q => move q.1 (pick q.2)) ⟨?_, fun y => ?_⟩)).symm
  · rintro ⟨g, P⟩ ⟨h, Q⟩ e
    have hPQ : P = Q := Subtype.ext (by
      rw [← hpick P, ← hpick Q]
      exact (img g _).symm.trans ((congrArg AlgHom.fieldRange e).trans (img h _)))
    subst hPQ
    exact Prod.ext (unique e) rfl
  · obtain ⟨g, hg⟩ := (same_image (pick ⟨_, y, rfl⟩) y).mpr (hpick ⟨_, y, rfl⟩)
    exact ⟨(g, _), hg.symm⟩

end

/-- A field of finite degree over `ℚ` has as many embeddings into `ℂ` as its degree. -/
theorem complex (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] :
    Nat.card (L →ₐ[ℚ] ℂ) = finrank ℚ L := by
  rw [← Nat.card_congr (RingHom.equivRatAlgHom _ _), W7Embeddings.Count.complex L]

/-- The claim `m2`. -/
theorem certificate :
    -- let `L/K` be a finite extension and `Ω` any field that contains `K`
    (∀ (K L Ω : Type*) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
      [FiniteDimensional K L],
      -- `y = x ∘ g⁻¹` for some `g` exactly if `x` and `y` have the same image, and then for one `g`
      (∀ x y : L →ₐ[K] Ω,
        ((∃ g : L ≃ₐ[K] L, ∀ l, y l = x (g⁻¹ l)) ↔ x.fieldRange = y.fieldRange) ∧
        (x.fieldRange = y.fieldRange → ∃! g : L ≃ₐ[K] L, ∀ l, y l = x (g⁻¹ l))) ∧
      -- the numbers are finite, and embeddings = automorphisms × images
      Finite (L →ₐ[K] Ω) ∧ Finite (L ≃ₐ[K] L) ∧
      Nat.card (L →ₐ[K] Ω) =
        Nat.card (L ≃ₐ[K] L) * Nat.card (Set.range fun x : L →ₐ[K] Ω => x.fieldRange)) ∧
    -- `ℚ(√2, √3)`: 4 = 4 · 1
    (∀ L : IntermediateField ℚ ℝ, L = adjoin ℚ {√2, √3} →
      Nat.card (L →ₐ[ℚ] ℂ) = 4 ∧ Nat.card (L ≃ₐ[ℚ] L) = 4 ∧
      Nat.card (Set.range fun x : L →ₐ[ℚ] ℂ => x.fieldRange) = 1) ∧
    -- `ℚ(∜2)`: 4 = 2 · 2
    (∀ c : ℝ, 0 < c → c ^ 4 = 2 →
      Nat.card (ℚ⟮c⟯ →ₐ[ℚ] ℂ) = 4 ∧ Nat.card (ℚ⟮c⟯ ≃ₐ[ℚ] ℚ⟮c⟯) = 2 ∧
      Nat.card (Set.range fun x : ℚ⟮c⟯ →ₐ[ℚ] ℂ => x.fieldRange) = 2) ∧
    -- `ℚ(∛2)`: 3 = 1 · 3
    (∀ r : ℝ, r ^ 3 = 2 →
      Nat.card (ℚ⟮r⟯ →ₐ[ℚ] ℂ) = 3 ∧ Nat.card (ℚ⟮r⟯ ≃ₐ[ℚ] ℚ⟮r⟯) = 1 ∧
      Nat.card (Set.range fun x : ℚ⟮r⟯ →ₐ[ℚ] ℂ => x.fieldRange) = 3) := by
  refine ⟨fun K L Ω _ _ _ _ _ _ => ⟨fun x y => ?_, W7Symmetry.Torsor.card_emb.1,
    (W7Symmetry.Torsor.card_aut_le K L).1, count⟩, ?_, fun c _ hc => ?_, fun r hr => ?_⟩
  · have e (g : L ≃ₐ[K] L) : (∀ l, y l = x (g⁻¹ l)) ↔ y = move g x :=
      ⟨fun h => AlgHom.ext h, fun h l => DFunLike.congr_fun h l⟩
    simp only [e]
    refine ⟨same_image x y, fun h => ?_⟩
    obtain ⟨g, hg⟩ := (same_image x y).mpr h
    exact ⟨g, hg, fun g' hg' => unique (hg'.symm.trans hg)⟩
  · rintro _ rfl
    have h1 : Nat.card (W7Embeddings.EgCount.L →ₐ[ℚ] ℂ) = 4 := W7Embeddings.EgCount.card_L
    have h2 : Nat.card (W7Embeddings.EgCount.L ≃ₐ[ℚ] W7Embeddings.EgCount.L) = 4 := by
      rw [Nat.card_congr (Equiv.ofBijective _ W7Embeddings.EgCount.automorphisms), h1]
    have h3 := count (K := ℚ) (L := W7Embeddings.EgCount.L) (Ω := ℂ)
    rw [h1, h2] at h3
    exact ⟨h1, h2, Nat.eq_of_mul_eq_mul_left (show 0 < 4 by norm_num) h3.symm⟩
  · obtain ⟨d, h2⟩ := W7Symmetry.HowMany.step3 hc
    have : FiniteDimensional ℚ ℚ⟮c⟯ := FiniteDimensional.of_finrank_pos (by rw [d]; norm_num)
    have h1 := (complex ℚ⟮c⟯).trans d
    have h3 := count (K := ℚ) (L := ℚ⟮c⟯) (Ω := ℂ)
    rw [h1, h2] at h3
    exact ⟨h1, h2, by omega⟩
  · obtain rfl : r = W7Symmetry.HowMany.r := (Odd.strictMono_pow (by decide : Odd 3)).injective
      (hr.trans W7Extensions.CubeRoots.root_cube.symm)
    obtain ⟨d, h2⟩ := W7Symmetry.HowMany.step2_one
    have : FiniteDimensional ℚ ℚ⟮W7Symmetry.HowMany.r⟯ :=
      FiniteDimensional.of_finrank_pos (by rw [d]; norm_num)
    have h1 := (complex ℚ⟮W7Symmetry.HowMany.r⟯).trans d
    have h3 := count (K := ℚ) (L := ℚ⟮W7Symmetry.HowMany.r⟯) (Ω := ℂ)
    rw [h1, h2] at h3
    exact ⟨h1, h2, by omega⟩

end Arche.Developments.AsManyAsDegree.Claim2
