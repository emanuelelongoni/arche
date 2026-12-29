import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Twins

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Two

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Cones Fans Parts AddPieces Twins

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable (T : Chart (n+1)) (j : Fin (n+3))

def ordered {G : Type*} [Mul G] (rev : Bool) (a b : G) :=
  if rev then b * a else a * b

lemma two (a b : Fin (n+3)) (u : a ≠ j) (v : b ≠ j) (l : a ≠ b) :
    ∃ rev : Bool, ∀ f : Fin (n+3) → Disk x (n+2),
      piClass T (part j f {a,b}) = ordered rev (piClass T (single j a (f a))) (piClass T (single j b (f b))) := by
  have w : ({a,b} : Finset _).card = 2 := by simp [l]
  obtain ⟨U,L,h,k,d,e,t⟩ := Parts.split_all (x := x) T j {a,b} (by simp [Ne.symm u,Ne.symm v]) (by omega)
  have size := Finset.card_union_of_disjoint d
  rw [e,w] at size
  have := Finset.card_pos.mpr h
  have := Finset.card_pos.mpr k
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
  obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp (show L.card = 1 by omega)
  simp only [alone] at t
  have r : p = a ∨ p = b := by
    have m : p ∈ ({a,b} : Finset _) := e ▸ Finset.mem_union.mpr (.inl (Finset.mem_singleton_self p))
    simpa using m
  have s : q = a ∨ q = b := by
    have m : q ∈ ({a,b} : Finset _) := e ▸ Finset.mem_union.mpr (.inr (Finset.mem_singleton_self q))
    simpa using m
  rcases r with rfl | rfl <;> rcases s with rfl | rfl
  · simp at d
  · exact ⟨false,t⟩
  · exact ⟨true,t⟩
  · simp at d

abbrev i₀ (n : ℕ) : Fin (n+3) := 0
abbrev i₁ (n : ℕ) : Fin (n+3) := (0 : Fin (n+2)).succ
abbrev i₂ (n : ℕ) : Fin (n+3) := (0 : Fin (n+1)).succ.succ

lemma ne01 : i₀ n ≠ i₁ n := (Fin.succ_ne_zero _).symm
lemma ne02 : i₀ n ≠ i₂ n := (Fin.succ_ne_zero _).symm
lemma ne12 : i₁ n ≠ i₂ n := fun m => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ m)

/-- Coning from the middle face has two positive pieces. They yield
the product in a uniform order fixed by the chart, even for the fundamental group. -/
theorem binary : ∃ rev : Bool, ∀ (f : Fin (n+3) → Disk x (n+2)) (τ : C(Δ (n+3),X)),
    (∀ i, τ.comp (face i) = (f i).1) →
    (∀ i, i ≠ i₀ n → i ≠ i₁ n → i ≠ i₂ n → f i = emptyDisk x _) →
    piClass T (f (i₁ n)) = ordered rev (piClass T (f (i₀ n))) (piClass T (f (i₂ n))) := by
  obtain ⟨rev,r⟩ := two (x := x) T (i₁ n) (i₀ n) (i₂ n) ne01 ne12.symm ne02
  refine ⟨rev,fun f τ faces w => ?_⟩
  have a : piClass T (single (i₁ n) (i₀ n) (f (i₀ n))) = piClass T (f (i₀ n)) :=
    second T _ 0
  have b : piClass T (single (i₁ n) (i₂ n) (f (i₂ n))) = piClass T (f (i₂ n)) :=
    first T _ (0 : Fin (n+1)).succ
  have t := r f
  rw [a,b,sparse _ _ _ (by
    intro i m k
    simp at k
    exact w i k.1 m k.2)] at t
  rw [(class_iff _ _ _).mpr (coning (i₁ n) f τ faces)]
  exact t

/-- Take the two prescribed faces, fill the horn and read off the missing
one. Its boundary is constant as every edge of the horn lies in a given face. -/
theorem join (a b : Disk x (n+2)) :
    ∃ (τ : C(Δ (n+3),X)) (f : Fin (n+3) → Disk x (n+2)),
      (∀ i, τ.comp (face i) = (f i).1) ∧ f (i₀ n) = a ∧ f (i₂ n) = b ∧
      (∀ i, i ≠ i₀ n → i ≠ i₁ n → i ≠ i₂ n → f i = emptyDisk x _) := by
  let g (i) := if i = i₀ n then a else if i = i₂ n then b else emptyDisk x _
  obtain ⟨τ,h⟩ := fill_horn (i₁ n) g
  have based (i) : Based x (τ.comp (face i)) := by
    by_cases q : i = i₁ n
    · subst i
      rintro y ⟨l,e⟩
      let z := face (i₁ n) y
      let j := (i₁ n).succAbove l
      have m : j ≠ i₁ n := Fin.succAbove_ne _ _
      have w : z.1 j = 0 := (at_left _ y l).trans e
      have v : erase j z w ∈ rim _ := erase_mem m.symm z w (at_miss _ _)
      change τ z = x
      calc
        τ z = τ (face j (erase j z w)) := congrArg τ (restore _ _ _).symm
        _ = (g j).1 (erase j z w) := DFunLike.congr_fun (h j m) _
        _ = x := (g j).2 _ v
    · rw [h _ q]
      exact (g i).2
  let f (i) : Disk x (n+2) := ⟨_,based i⟩
  have e (i) (m : i ≠ i₁ n) : f i = g i := Subtype.ext (h _ m)
  have ha : f (i₀ n) = a := (e _ ne01).trans (ite_eq_left rfl)
  have hb : f (i₂ n) = b := by rw [e _ ne12.symm]; simp [g,ne02.symm]
  have zero (i) (r : i ≠ i₀ n) (s : i ≠ i₁ n) (t : i ≠ i₂ n) : f i = emptyDisk x _ :=
    by rw [e i s]; simp [g,r,t]
  exact ⟨τ,f,fun _ => rfl,ha,hb,zero⟩
