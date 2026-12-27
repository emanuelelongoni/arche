import Arche.Lessons.Astra.LinearBorelAndBruhat1.Cells
namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal
open Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Cosets.DoubleCosetFibres
open Arche.Lessons.CertFour.PermSign.Shared
open Arche.Lessons.Astra.LinearBorelAndBruhat1
open Matrix Equiv Bruhat
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

def lower (F : Type*) [Field F] (n : ℕ) :=
  (U F n).comap ((MulAut.conj (P F (Fin.revPerm (n := n)))).symm.toMonoidHom)

def allowed (F : Type*) [Field F] (w : Perm (Fin n)) :=
  overlap (U F n) (lower F n) (P F w)

lemma entry (w : Perm (Fin n)) (g : GL (Fin n) F) (i j : Fin n) :
    ((P F w)⁻¹ * g * P F w).val (w⁻¹ i) (w⁻¹ j) = g.val i j := by
  have h := Shared.entry w⁻¹ g.val i j
  rw [inv_inv] at h
  exact h

lemma low (g : GL (Fin n) F) : g ∈ lower F n ↔
    (∀ i j, i < j → g.val i j = 0) ∧ ∀ i, g.val i i = 1 := by
  let r : Perm (Fin n) := Fin.revPerm
  change (P F r)⁻¹ * g * P F r ∈ U F n ↔ _
  have rev (i j : Fin n) : r⁻¹ j < r⁻¹ i ↔ i < j := Fin.rev_lt_rev
  constructor
  · intro h
    exact ⟨fun i j e => (entry r g i j).symm.trans (h.1 _ _ ((rev i j).mpr e)),
      fun i => (entry r g i i).symm.trans (h.2 _)⟩
  · rintro ⟨h,d⟩
    constructor
    · intro i j
      obtain ⟨i,rfl⟩ := (r⁻¹).surjective i
      obtain ⟨j,rfl⟩ := (r⁻¹).surjective j
      rw [entry, rev]
      exact h i j
    · intro i
      obtain ⟨i,rfl⟩ := (r⁻¹).surjective i
      rw [entry, d]

lemma criterion (w : Perm (Fin n)) (g : GL (Fin n) F) :
    g ∈ allowed F w ↔ g ∈ U F n ∧ ∀ i j, w⁻¹ i < w⁻¹ j → g.val i j = 0 := by
  change g ∈ U F n ∧ (P F w)⁻¹ * g * P F w ∈ lower F n ↔ _
  rw [low]
  constructor
  · exact fun h => ⟨h.1,fun i j e => (entry w g i j).symm.trans (h.2.1 _ _ e)⟩
  · rintro ⟨hu,h⟩
    refine ⟨hu, ?_, ?_⟩
    · intro i j
      obtain ⟨i,rfl⟩ := (w⁻¹).surjective i
      obtain ⟨j,rfl⟩ := (w⁻¹).surjective j
      rw [entry]
      exact h i j
    · intro i
      obtain ⟨i,rfl⟩ := (w⁻¹).surjective i
      rw [entry, hu.2]

lemma trivial_inter {g : GL (Fin n) F} (h : g ∈ lower F n) (b : g ∈ B F n) : g = 1 := by
  obtain ⟨l,d⟩ := (low g).mp h
  apply Units.ext
  ext i j
  change g.val i j = (1 : Matrix (Fin n) (Fin n) F) i j
  rcases lt_trichotomy i j with e|rfl|e
  · simp [l i j e, e.ne]
  · simp [d]
  · simp [b i j e, e.ne']

lemma extremes (F : Type*) [Field F] (n : ℕ) :
    allowed F (1 : Perm (Fin n)) = ⊥ ∧ allowed F (Fin.revPerm (n := n)) = U F n := by
  constructor
  · apply le_bot_iff.mp
    intro g h
    obtain ⟨u,z⟩ := (criterion _ _).mp h
    exact Subgroup.mem_bot.mpr (trivial_inter ((low g).mpr ⟨z,u.2⟩) (U_le_B u))
  · refine le_antisymm (fun _ h => h.1) ?_
    intro g h
    exact (criterion _ _).mpr ⟨h,fun i j e => h.1 i j (Fin.rev_lt_rev.mp e)⟩

def read (w : Perm (Fin n)) (g : allowed F w) (p : ↥(inversions w⁻¹)) :=
  g.val.val p.val.1 p.val.2

lemma entries (w : Perm (Fin n)) : Function.Bijective (read (F := F) w) := by
  classical
  constructor
  · intro x y e
    apply Subtype.ext
    apply Units.ext
    ext i j
    obtain ⟨u,h⟩ := (criterion _ _).mp x.property
    obtain ⟨v,k⟩ := (criterion _ _).mp y.property
    change x.val.val i j = y.val.val i j
    rcases lt_trichotomy i j with a|rfl|a
    · rcases lt_or_gt_of_ne ((w⁻¹).injective.ne a.ne) with b|b
      · rw [h _ _ b,k _ _ b]
      · exact congrFun e ⟨(i,j),mem_inversions.mpr ⟨a,b⟩⟩
    · rw [u.2,v.2]
    · rw [u.1 _ _ a,v.1 _ _ a]
  intro f
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun i j =>
    if h : (i,j) ∈ inversions w⁻¹ then f ⟨(i,j),h⟩ else if i = j then 1 else 0
  have d (i : Fin n) : A i i = 1 := by simp [A,mem_inversions]
  have u (i j : Fin n) (h : j < i) : A i j = 0 := by
    simp [A,mem_inversions,h.not_gt,h.ne']
  have det : A.det ≠ 0 := by
    rw [det_of_isUpperTriangular (fun i j h => u i j h)]
    simp [d]
  refine ⟨⟨GeneralLinearGroup.mkOfDetNeZero A det,(criterion _ _).mpr ⟨⟨u,d⟩,?_⟩⟩,?_⟩
  · intro i j h
    change A i j = 0
    have ne : i ≠ j := fun e => h.ne (congrArg _ e)
    have out : (i,j) ∉ inversions w⁻¹ := fun m => h.not_gt (mem_inversions.mp m).2
    simp [A,out,ne]
  · funext p
    change A p.val.1 p.val.2 = _
    simp [A,p.property]

lemma count [Finite F] (w : Perm (Fin n)) :
    Nat.card (allowed F w) = Nat.card F ^ inv w := by
  classical
  letI := Fintype.ofFinite F
  rw [Nat.card_congr (Equiv.ofBijective _ (entries (F := F) w)), ← Shared.inv_inverse w]
  simp [Nat.card_eq_fintype_card,Fintype.card_fun,Arche.Lessons.CertFour.PermSign.Shared.inv]

def expand (w : Perm (Fin n)) (p : allowed F w × B F n) : ↥(cell F w) :=
  ⟨p.1.val * P F w * p.2.val, p.1.val, U_le_B p.1.property.1, p.2.val, p.2.property, rfl⟩

lemma unique (w : Perm (Fin n)) : Function.Injective (expand (F := F) w) := by
  rintro ⟨u,b⟩ ⟨v,c⟩ eq
  have e : u.val * P F w * b.val = v.val * P F w * c.val := congrArg Subtype.val eq
  have a : v.val⁻¹ * u.val ∈ allowed F w :=
    (allowed F w).inv_mul_mem v.property u.property
  have l : (P F w)⁻¹ * (v.val⁻¹ * u.val) * P F w ∈ lower F n := a.2
  have r : (P F w)⁻¹ * (v.val⁻¹ * u.val) * P F w = c.val * b.val⁻¹ := by
    calc
      _ = (P F w)⁻¹ * v.val⁻¹ * (u.val * P F w * b.val) * b.val⁻¹ := by group
      _ = _ := by rw [e]; group
  have t := trivial_inter l (r.symm ▸ (B F n).mul_mem c.property ((B F n).inv_mem b.property))
  have cb : c = b := Subtype.ext (mul_inv_eq_one.mp (r.symm.trans t))
  subst c
  exact Prod.ext (Subtype.ext (mul_right_cancel (mul_right_cancel e))) rfl
end
end Arche.Lessons.Astra.LinearBorelAndBruhat2.Normal
