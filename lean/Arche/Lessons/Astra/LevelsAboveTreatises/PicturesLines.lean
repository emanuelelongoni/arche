import Arche.Lessons.Quivers.FourLines
import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLines
open Arche.Lessons.Quivers.FourLines
noncomputable section
variable {K : Type*} [Field K]

abbrev Plane (K : Type*) := K × K
abbrev Change (K : Type*) [Field K] := Plane K ≃ₗ[K] Plane K
def line (v : Plane K) := K ∙ v
abbrev X (K : Type*) [Field K] : Plane K := (1,0)
abbrev Y (K : Type*) [Field K] : Plane K := (0,1)
abbrev D (K : Type*) [Field K] : Plane K := (1,1)

theorem scalar {u v : Plane K} : line u = line v ↔ ∃ z : Kˣ, (z : K) • u = v :=
  Submodule.span_singleton_eq_span_singleton

theorem transport (g : Change K) {u v : Plane K} :
    line (g u) = line (g v) ↔ line u = line v := by
  simp only [scalar, ← map_smul, g.injective.eq_iff]

@[simp] theorem lineZero {v : Plane K} : line v = ⊥ ↔ v = 0 := Submodule.span_singleton_eq_bot

theorem scaled {a : K} (ha : a ≠ 0) (v : Plane K) : line (a • v) = line v :=
  Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha) v

private lemma axes {a b : Plane K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : line a ≠ line b) :
    ∃ g : Change K, ∀ v, g v = v.1 • a + v.2 • b := by
  let f : Plane K →ₗ[K] Plane K :=
    (LinearMap.fst K K K).smulRight a + (LinearMap.snd K K K).smulRight b
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x,y⟩ h
    change x • a + y • b = 0 at h
    by_cases hx : x = 0
    · subst x
      simp [hb] at h
      rw [h]; rfl
    by_cases hy : y = 0
    · simp [hy, hx, ha] at h
    have e : x • a = (-y) • b := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
    exact (hab (by rw [← scaled hx a, e, scaled (neg_ne_zero.mpr hy)])).elim
  exact ⟨LinearEquiv.ofBijective f ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, fun _ => rfl⟩

/-- Straighten three different lines by choosing the units on the first two axes. -/
theorem three {a b c : Plane K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : line a ≠ line b) (hac : line a ≠ line c) (hbc : line b ≠ line c) :
    ∃ g : Change K, line (g a) = line (X K) ∧ line (g b) = line (Y K) ∧
      line (g c) = line (D K) := by
  obtain ⟨f, hf⟩ := axes ha hb hab
  obtain ⟨⟨x,y⟩, he⟩ := f.surjective c
  rw [hf] at he
  change x • a + y • b = c at he
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [zero_smul, zero_add] at he
    have hy : y ≠ 0 := by intro h; rw [h, zero_smul] at he; exact hc he.symm
    exact hbc (by rw [← he, scaled hy])
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [zero_smul, add_zero] at he
    exact hac (by rw [← he, scaled hx])
  obtain ⟨g, hg⟩ := axes (smul_ne_zero hx ha) (smul_ne_zero hy hb)
    (by rw [scaled hx, scaled hy]; exact hab)
  refine ⟨g.symm, ?_, ?_, ?_⟩
  · rw [← transport g, g.apply_symm_apply, hg]
    simp [X, scaled hx]
  · rw [← transport g, g.apply_symm_apply, hg]
    simp [Y, scaled hy]
  · rw [← transport g, g.apply_symm_apply, hg]
    simp [D, he]

def Different {n : ℕ} (p : Fin n → Plane K) : Prop :=
  (∀ i, p i ≠ 0) ∧ Function.Injective (fun i => line (p i))

def Same {n : ℕ} (p q : Fin n → Plane K) : Prop :=
  ∃ g : Change K, ∀ i, line (g (p i)) = line (q i)

theorem trans {n : ℕ} {a b c : Fin n → Plane K} (h : Same a b) (k : Same b c) :
    Same a c := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨g.trans f, fun i => ((transport f).mpr (hg i)).trans (hf i)⟩

theorem symm {n : ℕ} {a b : Fin n → Plane K} (h : Same a b) : Same b a := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g.symm, fun i => (transport g).mp ?_⟩
  rw [g.apply_symm_apply, hg]

theorem uniqueSlope {l m : K} (h : Same (gen l) (gen m)) : l = m := by
  obtain ⟨g,hg⟩ := h
  apply eq_of_lines g
  intro i
  change g (gen l i) ∈ line (gen m i)
  rw [← hg]
  exact Submodule.mem_span_singleton_self _

theorem four (p : Fin 4 → Plane K) (hp : Different p) :
    ∃! l : K, l ≠ 0 ∧ l ≠ 1 ∧ Same p (gen l) := by
  obtain ⟨g, hx, hy, hd⟩ := three (hp.1 0) (hp.1 1) (hp.1 2)
    (hp.2.ne (by decide)) (hp.2.ne (by decide)) (hp.2.ne (by decide))
  obtain ⟨x, y, he⟩ : ∃ x y, g (p 3) = (x,y) := ⟨_,_,rfl⟩
  have nz : (x,y) ≠ (0:Plane K) := by rw [← he, ne_eq, g.map_eq_zero_iff]; exact hp.1 3
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hy0 : y ≠ 0 := by exact fun e => nz (by rw [e]; rfl)
    apply hp.2.ne (show (3:Fin 4) ≠ 1 by decide)
    apply (transport g).mp
    rw [he, hy, ← scaled hy0 (Y K)]
    simp [Y]
  have hs : line (g (p 3)) = line (1, y/x) := by
    rw [he, ← scaled hx0 (1, y/x)]
    simp [hx0]
  have h0 : y/x ≠ 0 := by
    intro e
    apply hp.2.ne (show (3:Fin 4) ≠ 0 by decide)
    apply (transport g).mp
    rw [hs, e, hx]; rfl
  have h1 : y/x ≠ 1 := by
    intro e
    apply hp.2.ne (show (3:Fin 4) ≠ 2 by decide)
    apply (transport g).mp
    rw [hs, e, hd]; rfl
  have hk : Same p (gen (y/x)) := by
    refine ⟨g, ?_⟩
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hd
    · exact hs
  exact ⟨_, ⟨h0,h1,hk⟩, fun m hm => uniqueSlope (trans (symm hm.2.2) hk)⟩

end
end Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLines
