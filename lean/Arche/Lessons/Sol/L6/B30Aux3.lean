import Arche.Lessons.Sol.L6.B30Aux2

/-! Helpers for `B30`: a model of order 32. -/

namespace Arche.Lessons.Sol.L6.B30

open Subgroup Group
open scoped commutatorElement

/-- `(s, a, b, c, d)` stands for `(-1)^s X^a Z^b ⊗ X^c Z^d`. -/
@[ext] structure Ex where
  s : ZMod 2
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  d : ZMod 2
  deriving DecidableEq

namespace Ex
def equiv : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ≃ Ex :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩, fun g => (g.s, g.a, g.b, g.c, g.d),
    fun _ => rfl, fun _ => rfl⟩
instance : Fintype Ex := Fintype.ofEquiv _ equiv
instance : Mul Ex := ⟨fun g h => ⟨g.s + h.s + g.b * h.a + g.d * h.c, g.a + h.a, g.b + h.b,
  g.c + h.c, g.d + h.d⟩⟩
instance : One Ex := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Inv Ex := ⟨fun g => ⟨g.s + g.b * g.a + g.d * g.c, g.a, g.b, g.c, g.d⟩⟩
lemma mul_def (g h : Ex) : g * h = ⟨g.s + h.s + g.b * h.a + g.d * h.c, g.a + h.a, g.b + h.b,
    g.c + h.c, g.d + h.d⟩ := rfl
instance : Group Ex := Group.ofLeftAxioms
  (fun x y w => by ext <;> simp only [mul_def] <;> ring)
  (fun x => by
    have e : (1 : Ex) = ⟨0, 0, 0, 0, 0⟩ := rfl
    ext <;> simp [mul_def, e])
  (fun x => by
    have e : (1 : Ex) = ⟨0, 0, 0, 0, 0⟩ := rfl
    have i : x⁻¹ = ⟨x.s + x.b * x.a + x.d * x.c, x.a, x.b, x.c, x.d⟩ := rfl
    have two : ∀ t : ZMod 2, t + t = 0 := by decide
    rw [i, e, mul_def]
    ext <;> dsimp only <;> try exact two _
    have : x.s + x.b * x.a + x.d * x.c + x.s + x.b * x.a + x.d * x.c
        = (x.s + x.s) + (x.b * x.a + x.b * x.a) + (x.d * x.c + x.d * x.c) := by ring
    simp only [this, two]; try decide)
lemma card : Nat.card Ex = 32 := by
  rw [← Nat.card_congr equiv]; simp
end Ex

def sg (t : ZMod 2) : ℝ := (-1) ^ t.val

lemma sg_add (s t : ZMod 2) : sg (s + t) = sg s * sg t :=
  pw_add (r := (-1 : ℝ)) (n := 2) (by norm_num) s t

lemma sg_mul (b a : ZMod 2) : sg (b * a) = (-1) ^ (b.val * a.val) := by
  rw [sg, ZMod.val_mul]
  exact (pow_eq_pow_mod _ (by norm_num : (-1 : ℝ) ^ 2 = 1)).symm

open Matrix in
def exMat : Ex →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ where
  toFun g := sg g.s • kroneckerMap (· * ·) (PP g.a g.b) (PP g.c g.d)
  map_one' := by
    change sg 0 • kroneckerMap (· * ·) (PP 0 0) (PP 0 0) = 1
    simp [sg, PP, one_kronecker_one]
  map_mul' g h := by
    change sg (g.s + h.s + g.b * h.a + g.d * h.c) •
      kroneckerMap (· * ·) (PP (g.a + h.a) (g.b + h.b)) (PP (g.c + h.c) (g.d + h.d)) =
      (sg g.s • kroneckerMap (· * ·) (PP g.a g.b) (PP g.c g.d)) *
        (sg h.s • kroneckerMap (· * ·) (PP h.a h.b) (PP h.c h.d))
    rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, PP_mul, PP_mul, smul_kronecker,
      kronecker_smul]
    simp only [sg_add, sg_mul, mul_smul]

lemma exMat_inj : Function.Injective exMat := by
  rw [injective_iff_map_eq_one]
  rintro ⟨s, a, b, c, d⟩ h
  change sg s • Matrix.kroneckerMap (· * ·) (PP a b) (PP c d) = 1 at h
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have h00 := congrFun (congrFun h (0, 0)) (0, 0)
  have h01 := congrFun (congrFun h (0, 1)) (0, 1)
  have h10 := congrFun (congrFun h (1, 0)) (1, 0)
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
    rcases two c with rfl | rfl <;> rcases two d with rfl | rfl <;>
    rcases two s with rfl | rfl <;>
    first
    | rfl
    | (exfalso
       simp [sg, PP_entries, ZMod.val_one] at h00 h01 h10 <;>
       first
         | (norm_num at h00; done)
         | (norm_num at h01; done)
         | (norm_num at h10; done))

lemma ex_gen : closure ({⟨0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 1⟩} : Set Ex)
    = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have : ∀ g : Ex, ∃ s a b c d : Fin 2, g =
      ((⟨0, 1, 0, 0, 0⟩ : Ex) * ⟨0, 0, 1, 0, 0⟩ * ⟨0, 1, 0, 0, 0⟩ * ⟨0, 0, 1, 0, 0⟩) ^ (s : ℕ) *
      (⟨0, 1, 0, 0, 0⟩ : Ex) ^ (a : ℕ) * (⟨0, 0, 1, 0, 0⟩ : Ex) ^ (b : ℕ) *
      (⟨0, 0, 0, 1, 0⟩ : Ex) ^ (c : ℕ) * (⟨0, 0, 0, 0, 1⟩ : Ex) ^ (d : ℕ) := by
    decide +kernel
  obtain ⟨s, a, b, c, d, e⟩ := this g
  rw [e]
  refine mul_mem (mul_mem (mul_mem (mul_mem (pow_mem (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_) _)
    (pow_mem ?_ _)) (pow_mem ?_ _)) (pow_mem ?_ _)) (pow_mem ?_ _)
  all_goals exact subset_closure (by simp)

end Arche.Lessons.Sol.L6.B30
