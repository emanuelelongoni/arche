import Arche.Lessons.SurfaceWords.StarDisc
import Arche.Lessons.SurfaceWords.Characteristic

/-! top.surfaces.words.proof, Step 1: the ends of the sides of a word.

`mate` is the other side with the same letter. An end `(i, b)` of a side lies at the corner `corner W (i, b)`;
`across` is the other end at this corner. "Cross one of its sides to the glued side, enter the sector there" is
the permutation `turn = glued * across` of the ends. `at_end` describes the points near a corner. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing Arche.Lessons.SurfaceWords.Points
namespace Arche.Lessons.SurfaceWords.SideEnds
noncomputable section

variable {α : Type*} [DecidableEq α] {W : Word α}

/-- Each letter occurs on exactly two sides. -/
lemma exists_mate (hW : IsWord W) (i : Fin W.length) :
    ∃ j, j ≠ i ∧ ∀ l : Fin W.length, W[l].1 = W[i].1 ↔ l = i ∨ l = j := by
  classical
  have c : (Finset.univ.filter fun l : Fin W.length => W[l].1 = W[i].1).card = 2 := by
    rw [← hW.2 W[i].1 (List.mem_map_of_mem (List.getElem_mem _))]
    let v : List.Vector α W.length := ⟨names W, List.length_map _⟩
    have := List.Vector.count_toList (a := W[i].1) (v := v)
    rw [show (names W).count W[i].1 = v.toList.count W[i].1 from rfl, this]
    congr 1
    ext l
    have : v.get l = W[l].1 := by simp [v, List.Vector.get, names]
    rw [Finset.mem_filter, Finset.mem_filter, this]
  obtain ⟨a, b, ab, h⟩ := Finset.card_eq_two.mp c
  have mem (l : Fin W.length) : W[l].1 = W[i].1 ↔ l = a ∨ l = b := by
    have := Finset.ext_iff.mp h l
    simpa using this
  rcases (mem i).mp rfl with rfl | rfl
  · exact ⟨b, ab.symm, mem⟩
  · exact ⟨a, ab, fun l => (mem l).trans or_comm⟩

/-- The other side with the same letter. -/
def mate (hW : IsWord W) (i : Fin W.length) : Fin W.length := (exists_mate hW i).choose
lemma mate_ne (hW : IsWord W) (i) : mate hW i ≠ i := (exists_mate hW i).choose_spec.1
lemma letter_iff (hW : IsWord W) (i l) : W[l].1 = W[i].1 ↔ l = i ∨ l = mate hW i :=
  (exists_mate hW i).choose_spec.2 l
lemma mate_letter (hW : IsWord W) (i) : W[mate hW i].1 = W[i].1 := (letter_iff hW i _).mpr (Or.inr rfl)
lemma mate_mate (hW : IsWord W) (i) : mate hW (mate hW i) = i :=
  (((letter_iff hW (mate hW i) i).mp (mate_letter hW i).symm).resolve_left (mate_ne hW i).symm).symm

/-- A point inside a side is glued only to the point of the other side with the same letter. -/
lemma inside_eq (hW : IsWord W) {i : Fin W.length} {t : I} (ht : ¬ IsEnd t) {q : Disc}
    (h : (poly W).pt ((poly W).path i t) = (poly W).pt q) :
    q = (poly W).path i t ∨ q = (poly W).path (mate hW i) t := by
  have r := regular_poly W
  rcases (pt_eq r).mp h with h | ⟨a, b, u, l, h1, h2⟩ | ⟨⟨a, u, hu, h1⟩, -⟩
  · exact Or.inl h.symm
  · rcases r.meet _ _ _ _ h1 with ⟨rfl, rfl⟩ | ⟨k, -⟩
    · rcases (letter_iff hW i b).mp l.symm with rfl | rfl
      exacts [Or.inl h2, Or.inr h2]
    · exact absurd k ht
  · rcases r.meet _ _ _ _ h1 with ⟨-, rfl⟩ | ⟨k, -⟩
    exacts [absurd hu ht, absurd k ht]

/-! ### The ends of sides -/

/-- The end `b` of the side `i`. -/
abbrev End (W : Word α) := Fin W.length × Bool

/-- The end is the start of its side in the positive direction of the border. -/
def First (d : End W) : Prop := d.2 ≠ W[d.1].2

instance (d : End W) : Decidable (First d) := by unfold First; infer_instance

/-- The direction from the corner into the side. -/
def dirn (d : End W) : ℝ := if First d then 1 else -1

omit [DecidableEq α] in
lemma corner_first {d : End W} (h : First d) : corner W d = d.1 := ite_eq_right h
omit [DecidableEq α] in
lemma corner_last {d : End W} (h : ¬ First d) : corner W d = d.1 + 1 := ite_eq_left (not_not.mp h)

/-- The parameter of the point with the distance `ρ` from the end `b`. -/
def near (b : Bool) (ρ : I) : I := if b then σ ρ else ρ

omit [DecidableEq α] in
/-- The points of a side near its end. -/
lemma at_end (d : End W) (ρ : I) : (poly W).path d.1 (near d.2 ρ) = circ W.length (corner W d + dirn d * ρ) := by
  obtain ⟨i, b⟩ := d
  change circ _ (_ + dir W[i].2 (near b ρ)) = _
  congr 1
  by_cases h : First (i, b)
  · rw [corner_first h, dirn, ite_eq_left h]
    change b ≠ W[i].2 at h
    cases b <;> cases k : W[i].2 <;> simp_all [dir, near]
  · rw [corner_last h, dirn, ite_eq_right h]
    replace h : b = W[i].2 := not_not.mp h
    cases b <;> cases k : W[i].2 <;> simp_all [dir, near] <;> ring

/-- The following side. -/
def next (i : Fin W.length) : Fin W.length := ⟨(i + 1) % W.length, Nat.mod_lt _ i.pos⟩
/-- The side before. -/
def prev (i : Fin W.length) : Fin W.length := ⟨(i + (W.length - 1)) % W.length, Nat.mod_lt _ i.pos⟩

omit [DecidableEq α] in
lemma next_eq {i j : Fin W.length} : (i : ℕ) = (j + 1) % W.length ↔ j = prev i := by
  have hi := i.2
  have hj := j.2
  rw [Fin.ext_iff]
  change _ ↔ (j : ℕ) = (i + (W.length - 1)) % W.length
  have a : ((j : ℕ) + 1) % W.length = if (j : ℕ) + 1 = W.length then 0 else (j : ℕ) + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have b : ((i : ℕ) + (W.length - 1)) % W.length = if (i : ℕ) = 0 then W.length - 1 else (i : ℕ) - 1 := by
    split_ifs with h
    · rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show (i : ℕ) + (W.length - 1) = (i - 1) + W.length by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  rw [a, b]
  split_ifs <;> omega

omit [DecidableEq α] in
lemma prev_next (i : Fin W.length) : prev (next i) = i := (next_eq.mp rfl).symm
omit [DecidableEq α] in
lemma next_prev (i : Fin W.length) : next (prev i) = i := Fin.ext (next_eq.mpr rfl).symm

/-- The other end of a side at the same corner. -/
def across (d : End W) : End W := if First d then (prev d.1, W[prev d.1].2) else (next d.1, !W[next d.1].2)

omit [DecidableEq α] in
lemma across_first {d : End W} (h : First d) : across d = (prev d.1, W[prev d.1].2) ∧ ¬ First (across d) := by
  have e : across d = _ := ite_eq_left h
  exact ⟨e, by rw [e]; exact fun k => k rfl⟩
omit [DecidableEq α] in
lemma across_last {d : End W} (h : ¬ First d) : across d = (next d.1, !W[next d.1].2) ∧ First (across d) := by
  have e : across d = _ := ite_eq_right h
  exact ⟨e, by rw [e]; exact Bool.not_ne_self _⟩

omit [DecidableEq α] in
lemma dirn_across (d : End W) : dirn (across d) = -dirn d := by
  by_cases h : First d
  · rw [dirn, dirn, ite_eq_left h, ite_eq_right (across_first h).2]
  · rw [dirn, dirn, ite_eq_right h, ite_eq_left (across_last h).2, neg_neg]

omit [DecidableEq α] in
lemma across_ne (d : End W) : across d ≠ d := fun e => by
  have := dirn_across d
  rw [e] at this
  unfold dirn at this; split at this <;> norm_num at this

omit [DecidableEq α] in
/-- At each corner there are two ends. -/
lemma corner_iff (d d' : End W) : corner W d % W.length = corner W d' % W.length ↔ d' = d ∨ d' = across d := by
  obtain ⟨i, b⟩ := d
  obtain ⟨j, c⟩ := d'
  have mi : (i : ℕ) % W.length = i := Nat.mod_eq_of_lt i.2
  have mj : (j : ℕ) % W.length = j := Nat.mod_eq_of_lt j.2
  have flip {x y z : Bool} (h : x ≠ z) (k : y ≠ z) : x = y := by cases x <;> cases y <;> cases z <;> simp_all
  by_cases h : First (i, b) <;> by_cases k : First (j, c)
  · have no : (j, c) ≠ across (i, b) := fun e => (across_first h).2 (e ▸ k)
    rw [corner_first h, corner_first k, mi, mj, or_iff_left no]
    constructor
    · intro e
      obtain rfl : i = j := Fin.ext e
      exact Prod.ext rfl (flip k h)
    · intro e; cases e; rfl
  · have no : (j, c) ≠ (i, b) := fun e => k (e ▸ h)
    rw [corner_first h, corner_last k, mi, or_iff_right no, (across_first h).1]
    refine next_eq.trans ⟨fun e => ?_, fun e => congrArg Prod.fst e⟩
    subst e
    exact Prod.ext rfl (not_not.mp k)
  · have no : (j, c) ≠ (i, b) := fun e => h (e ▸ k)
    rw [corner_last h, corner_first k, mj, or_iff_right no, (across_last h).1]
    constructor
    · intro e
      obtain rfl : j = next i := Fin.ext e.symm
      exact Prod.ext rfl (flip k (Bool.not_ne_self _))
    · intro e
      rw [show j = next i from congrArg Prod.fst e]; rfl
  · have no : (j, c) ≠ across (i, b) := fun e => k (e ▸ (across_last h).2)
    rw [corner_last h, corner_last k, or_iff_left no]
    constructor
    · intro e
      obtain rfl : i = j := by
        rw [← prev_next i, ← prev_next j]; exact congrArg prev (Fin.ext e)
      exact Prod.ext rfl ((not_not.mp k).trans (not_not.mp h).symm)
    · intro e; cases e; rfl

omit [DecidableEq α] in
lemma across_across (d : End W) : across (across d) = d := by
  have h := (corner_iff d (across d)).mpr (Or.inr rfl)
  exact (((corner_iff (across d) d).mp h.symm).resolve_left (across_ne d).symm).symm

omit [DecidableEq α] in
/-- The points of the other side at the same corner. -/
lemma at_across (d : End W) (ρ : I) :
    (poly W).path (across d).1 (near (across d).2 ρ) = circ W.length (corner W d - dirn d * ρ) := by
  rw [at_end, dirn_across]
  have h := (corner_iff d (across d)).mpr (Or.inr rfl)
  obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.mp h
  refine (SectorDisc.circ_iff d.1.pos).mpr ⟨c, ?_⟩
  have : (corner W (across d) : ℝ) - corner W d = W.length * c := by exact_mod_cast hc
  linarith

/-- The end that is glued to the given one. -/
def glued (hW : IsWord W) (d : End W) : End W := (mate hW d.1, d.2)

lemma glued_glued (hW : IsWord W) (d) : glued hW (glued hW d) = d := Prod.ext (mate_mate hW d.1) rfl
lemma glued_ne (hW : IsWord W) (d) : glued hW d ≠ d := fun e => mate_ne hW d.1 (congrArg Prod.fst e)

/-- go over the corner to the other end there, and then to the glued one. -/
def turn (hW : IsWord W) : Equiv.Perm (End W) :=
  (Function.Involutive.toPerm _ (glued_glued hW)) * (Function.Involutive.toPerm _ across_across)

lemma turn_apply (hW : IsWord W) (d) : turn hW d = glued hW (across d) := rfl

/-- One does not come back to the other end at the corner. -/
lemma turn_ne (hW : IsWord W) (d : End W) (m m' : ℕ) : (turn hW)^[m] d ≠ across ((turn hW)^[m'] d) := by
  intro e
  refine Characteristic.not_same (a := Function.Involutive.toPerm _ (glued_glued hW))
    (b := Function.Involutive.toPerm _ across_across) (glued_glued hW) across_across (glued_ne hW) across_ne
    ((turn hW)^[m'] d) ?_
  change (turn hW).SameCycle _ (across _)
  rw [← e]
  have h (m : ℕ) : (turn hW).SameCycle d ((turn hW)^[m] d) := ⟨m, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
  exact (h m').symm.trans (h m)

end
end Arche.Lessons.SurfaceWords.SideEnds
