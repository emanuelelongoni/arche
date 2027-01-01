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
    simp [scaled hx]
  · rw [← transport g, g.apply_symm_apply, hg]
    simp [scaled hy]
  · rw [← transport g, g.apply_symm_apply, hg]
    simp [he]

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
    simp [mul_div_cancel₀ _ hx0]
  have h0 : y/x ≠ 0 := by
    intro e
    apply hp.2.ne (show (3:Fin 4) ≠ 0 by decide)
    apply (transport g).mp
    rw [hs, e, hx]
  have h1 : y/x ≠ 1 := by
    intro e
    apply hp.2.ne (show (3:Fin 4) ≠ 2 by decide)
    apply (transport g).mp
    rw [hs, e, hd]
  have hk : Same p (gen (y/x)) := by
    refine ⟨g, ?_⟩
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hd
    · exact hs
  exact ⟨_, ⟨h0,h1,hk⟩, fun m hm => uniqueSlope (trans (symm hm.2.2) hk)⟩

theorem nonzero {n : ℕ} {a b : Fin n → Plane K} (h : Same a b) (i : Fin n) :
    a i = 0 ↔ b i = 0 := by
  obtain ⟨g,hg⟩ := h
  rw [← g.map_eq_zero_iff, ← lineZero, hg, lineZero]

theorem matching {n : ℕ} {a b : Fin n → Plane K} (h : Same a b) (i j : Fin n) :
    line (a i) = line (a j) ↔ line (b i) = line (b j) := by
  obtain ⟨g,hg⟩ := h
  rw [← transport g, hg, hg]

theorem preserves {n : ℕ} {a b : Fin n → Plane K} (h : Same a b) (ha : Different a) :
    Different b :=
  ⟨fun i e => ha.1 i ((nonzero h i).mpr e), fun i j he => ha.2 ((matching h i j).mpr he)⟩

theorem affine (x y : K) : line (1,x) = line (1,y) ↔ x = y := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  obtain ⟨a, ha⟩ := scalar.mp h
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at ha
  simpa [ha.1] using ha.2

theorem vertical (x : K) : line (1,x) ≠ line (Y K) := by
  intro h
  obtain ⟨a, ha⟩ := scalar.mp h
  simp [Y, a.ne_zero] at ha

def triple (K : Type*) [Field K] : Fin 3 → Plane K := ![X K, Y K, D K]

theorem firstThree (K : Type*) [Field K] : Different (triple K) := by
  have h : line (X K) ≠ line (D K) := fun h => zero_ne_one ((affine 0 1).mp h)
  constructor
  · intro i
    fin_cases i <;> simp [triple, X, Y, D, Prod.mk_eq_zero]
  · intro i j
    fin_cases i <;> fin_cases j <;> intro e <;> first
      | rfl
      | exact (h e).elim
      | exact (h e.symm).elim
      | exact (vertical (0:K) e).elim
      | exact (vertical (0:K) e.symm).elim
      | exact (vertical (1:K) e).elim
      | exact (vertical (1:K) e.symm).elim

theorem normalized {p : Fin 3 → Plane K} (h : Different p) : Same p (triple K) := by
  obtain ⟨g, hx, hy, hd⟩ := three (h.1 0) (h.1 1) (h.1 2)
    (h.2.ne (by decide)) (h.2.ne (by decide)) (h.2.ne (by decide))
  refine ⟨g, ?_⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hd

theorem allowed (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) : Different (gen l) := by
  have h (i : Fin 3) : gen l i.castSucc = triple K i := by fin_cases i <;> rfl
  have hne (i : Fin 3) : line (gen l 3) ≠ line (gen l i.castSucc) := by
    fin_cases i
    · exact fun e => h0 ((affine l 0).mp e)
    · exact vertical l
    · exact fun e => h1 ((affine l 1).mp e)
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => change ((1,l) : Plane K) ≠ 0; simp [Prod.mk_eq_zero]
    | cast j => rw [h]; exact (firstThree K).1 j
  · intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact fun _ => rfl
    · exact fun e => False.elim (hne _ e)
    · exact fun e => False.elim (hne _ e.symm)
    · simp only [h]
      exact fun e => congrArg Fin.castSucc ((firstThree K).2 e)

end
end Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLines
