import Arche.Lessons.Astra.GrpCrystalPatterns2.Integral

/-! For a point group of order N, a word of length n modulo N records one
coset of the integer lattice in (1/N)ℤⁿ, including the case N=1. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Codes

open Shared RoundBase Matrix
open scoped Classical
noncomputable section

variable {n N : ℕ}

def word (N : ℕ) (z : ZVec n) : Fin n → ZMod N := fun i => (z i : ZMod N)

def sameCoset (x y : Vec n) := ∃ u : ZVec n, x - y = embedZ u

lemma equal_words {x y : Vec n} {a b : ZVec n} (hn : N ≠ 0)
    (hx : N • x = embedZ a) (hy : N • y = embedZ b) :
    word N a = word N b ↔ sameCoset x y := by
  constructor
  · intro e
    have each (i : Fin n) : ∃ k : ℤ, a i - b i = N * k := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
      rw [Int.cast_sub, sub_eq_zero]
      exact congrFun e i
    choose u hu using each
    refine ⟨u, ?_⟩
    have h : N • (x - y) = N • embedZ u := by
      rw [smul_sub,hx,hy]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, embedZ, nsmul_eq_mul]
      exact_mod_cast hu i
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h
    exact smul_right_injective (Vec n) (Nat.cast_ne_zero (R := ℝ).mpr hn) h
  · rintro ⟨u,h⟩
    have w : embedZ a - embedZ b = N • embedZ u := by rw [← hx,← hy,← smul_sub,h]
    funext i
    have hi := congrFun w i
    simp only [Pi.sub_apply, Pi.smul_apply, embedZ, nsmul_eq_mul] at hi
    change (a i : ZMod N) = (b i : ZMod N)
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨u i, by exact_mod_cast hi⟩

lemma word_shift {x y : Vec n} {b : ZVec n} (hn : N ≠ 0)
    (hy : N • y = embedZ b) (h : sameCoset x y) :
    ∃ a : ZVec n, N • x = embedZ a ∧ word N a = word N b := by
  obtain ⟨u,hu⟩ := h
  have ha : N • x = embedZ (b + N • u) := by
    rw [show x = y + embedZ u by rw [← hu]; abel, smul_add, hy]
    funext i
    simp [embedZ, nsmul_eq_mul]
  exact ⟨_,ha,(equal_words hn ha hy).mpr ⟨u,hu⟩⟩

def action (g : IntGL n) (a : Vec n) (x : Vec n) := linAct g x + a

lemma unique {g h : IntGL n} {a b : Vec n} (e : action g a = action h b) : g = h ∧ a = b := by
  have v : a = b := by simpa [action,linAct] using congrFun e 0
  subst b
  exact ⟨Integral.faithful (fun x => add_right_cancel (congrFun e x)),rfl⟩

abbrev Code (H : Subgroup (IntGL n)) := H → Fin n → ZMod (Nat.card H)

def decode (H : Subgroup (IntGL n)) (c : Code H) : Set (Vec n → Vec n) :=
  {f | ∃ (g : H) (a : Vec n) (z : ZVec n), f = action g a ∧
    Nat.card H • a = embedZ z ∧ word (Nat.card H) z = c g}

lemma mem_decode {H : Subgroup (IntGL n)} {c : Code H} {g : IntGL n} {a : Vec n} :
    action g a ∈ decode H c ↔
      ∃ (h : g ∈ H) (z : ZVec n), Nat.card H • a = embedZ z ∧ word (Nat.card H) z = c ⟨g,h⟩ := by
  constructor
  · rintro ⟨k,b,z,e,hb,hz⟩
    obtain ⟨rfl,rfl⟩ := unique e
    exact ⟨k.property,z,hb,hz⟩
  · rintro ⟨h,z,ha,hz⟩
    exact ⟨⟨g,h⟩,a,z,rfl,ha,hz⟩

theorem sizes (H : Subgroup (IntGL n)) (h : Finite H) :
    Finite (Code H) ∧ Nat.card (Fin n → ZMod (Nat.card H)) = Nat.card H ^ n ∧
    Nat.card (Code H) = (Nat.card H ^ n) ^ Nat.card H := by
  let : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have count : Nat.card (Fin n → ZMod (Nat.card H)) = Nat.card H ^ n := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨inferInstance, count, by rw [Code,Nat.card_fun,count]⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Codes
