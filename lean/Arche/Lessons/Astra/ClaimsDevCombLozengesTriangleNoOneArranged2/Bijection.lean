import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Pairs

/-! Reading the actual strips recovers the step table, and conversely. -/

/- Adapted from #3175, commit 48db35bdc2, to keep the drill proofs independent
of the as-yet unattached counting and variance lemmas on that branch. -/
namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Bijection

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared
open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri Finset
open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1
open scoped Classical

noncomputable section

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Pairs

variable {a b c : ℕ}

def track (T : Tiling a b c) (t : ℕ) (i : Fin c) : ℤ := t + sb b T.val i.val t

def code (T : Tiling a b c) : Table c (a+b) :=
  fun k i => decide (lozC (-(b : ℤ)+k.val) (b + sb b T.val i.val k.val) ∈ T.val)

theorem read_code (T : Tiling a b c) (t : ℕ) (ht : t ≤ a+b) (i : Fin c) :
    walk (packed 0 c) (code T) t i = track T t i := by
  induction t with
  | zero => simp [track,packed,sb,strip]
  | succ t ih =>
    rw [walk_step _ _ _ ht, ih (by omega)]
    by_cases h : lozC (-(b : ℤ)+t) (b + sb b T.val i.val t) ∈ T.val <;>
      simp only [sb] at h <;> simp [code,rise,track,sb,strip,h]
    omega

/-- The order also holds at the very last line, where there are no outgoing steps. -/
theorem ordered (ha : 0 < a) (T : Tiling a b c) (t : ℕ) (ht : t ≤ a+b) :
    StrictMono (track T t) := by
  have H := T.property.stripsB ha
  intro i j hij
  simp only [track,add_lt_add_iff_left]
  induction t with
  | zero => simpa [sb,strip] using hij
  | succ t ih =>
    have prev := ih (by omega)
    have hj := H.goes_on j.isLt t ht
    change lozC (-(b : ℤ)+t) (b + sb b T.val j.val t) ∈ T.val ∨
      lozA (-(b : ℤ)+t) (b + sb b T.val j.val t) ∈ T.val at hj
    simp only [sb,strip] at prev ⊢
    split_ifs with hi hj'
    · omega
    · have hmove := hj.resolve_left hj'
      by_contra hf
      have e : sb b T.val j.val t = sb b T.val i.val t + 1 := by unfold sb; omega
      rw [e] at hmove
      exact H.one_entry _ _ hi hmove
    · omega
    · omega

theorem endpoint (ha : 0 < a) (hc : 0 < c) (T : Tiling a b c) :
    track T (a+b) = packed a c := by
  have bounds (i : Fin c) : 0 ≤ track T (a+b) i - a ∧ track T (a+b) i - a < c := by
    have := (T.property.ends hc ha).2 _ i.isLt
    unfold track
    omega
  let f : Fin c → Fin c := fun i =>
    ⟨(track T (a+b) i - a).toNat,by have := bounds i; omega⟩
  have h : StrictMono f := by
    intro i j h
    have := ordered ha T (a+b) le_rfl h
    have := (bounds i).1
    simp only [Fin.lt_def, f]
    omega
  funext i
  have e := congrFun (mono_id h) i
  have := bounds i
  simp only [f,id_eq,Fin.ext_iff] at e
  unfold packed
  omega

def follow (ha : 0 < a) (hc : 0 < c) (T : Tiling a b c) : Family a b c :=
  ⟨code T, fun t ht => by rw [show walk (packed 0 c) (code T) t = track T t from
    funext (read_code T t ht)]; exact ordered ha T t ht,
    (funext (read_code T _ le_rfl)).trans (endpoint ha hc T)⟩

theorem at_point (ha : 0 < a) (hc : 0 < c) (T : Tiling a b c) (t : ℕ) (ht : t ≤ a+b)
    (i : Fin c) :
    point (follow ha hc T) t i = (t,track T t i) :=
  Prod.ext rfl (read_code T t ht i)

theorem pair_in (ha : 0 < a) (hc : 0 < c) (T : Tiling a b c) {p q : Site}
    (h : Pairing (follow ha hc T) p q) : tile b p q ∈ T.val := by
  have H := T.property.stripsB ha
  cases h with
  | step t ht i =>
    rw [tile_step _ _ ht]
    have hg := H.goes_on i.isLt t ht
    change lozC (-(b : ℤ)+t) (b + sb b T.val i.val t) ∈ T.val ∨
      lozA (-(b : ℤ)+t) (b + sb b T.val i.val t) ∈ T.val at hg
    dsimp only [follow]
    rw [read_code T t ht.le, track, show (t : ℤ)-b = -b+t by ring,
      show (t : ℤ)+sb b T.val i.val t-t+b = b+sb b T.val i.val t by ring]
    simp only [code,decide_eq_true_eq]
    split
    · assumption
    · exact hg.resolve_left (by assumption)
  | hole p hp he =>
    have hi := (Pairing.hole (r := follow ha hc T) p hp he).inside.1
    have ht := ((right_inside _).mp hi).2
    have no : ¬ (lozC ((p.1 : ℤ)-b) (p.2-p.1+b) ∈ T.val ∨
        lozA ((p.1 : ℤ)-b) (p.2-p.1+b) ∈ T.val) := by
      intro hm
      rw [show (p.1 : ℤ)-b = -b+p.1 by ring, show p.2-p.1+b = b+(p.2-p.1) by ring] at hm
      obtain ⟨i,hi,e⟩ := H.reached p.1 ht (p.2-p.1) hm
      change sb b T.val i p.1 = p.2-p.1 at e
      apply he ⟨i,hi⟩
      rw [at_point _ _ _ _ ht.le]
      exact Prod.ext rfl (by dsimp [track]; omega)
    rw [tile_hole]
    unfold right at hi
    have := T.property.at_up hi
    tauto

theorem place_follow (ha : 0 < a) (hc : 0 < c) (T : Tiling a b c) :
    place (follow ha hc T) = T := by
  have sub : tiles (follow ha hc T) ⊆ T.val := by
    intro d hd
    obtain ⟨p,q,h,rfl⟩ := mem_tiles.mp hd
    exact pair_in _ _ T h
  apply Subtype.ext
  apply Finset.Subset.antisymm sub
  intro d hd
  have ex : ∃ z, z ∈ d := by
    rcases T.property.lozenge d hd with h | h | h <;> obtain ⟨u,v,_,rfl,_⟩ := h <;>
      exact ⟨u,by simp⟩
  obtain ⟨z,hz⟩ := ex
  obtain ⟨d',⟨hd',hm⟩,_⟩ := (covers (follow ha hc T)).cover z (T.property.inside _ hd _ hz)
  rw [T.property.same hd (sub hd') z hz hm]
  exact hd'

theorem place_inj : Function.Injective (place (a := a) (b := b) (c := c)) := by
  intro r s e
  have eq : tiles r = tiles s := congrArg Subtype.val e
  have ep (i : Fin c) (t : ℕ) (ht : t ≤ a+b) : point r t i = point s t i := by
    induction t with
    | zero => simp [point]
    | succ t ih =>
      have h := ih (by omega)
      have hr := mem_tiles.mpr ⟨_,_,Pairing.step (r := r) t ht i,rfl⟩
      have hs := mem_tiles.mpr ⟨_,_,Pairing.step (r := s) t ht i,rfl⟩
      rw [← eq] at hs
      have same := (covers r).same hr hs (right b (point r t i))
        (right_mem.mpr rfl) (right_mem.mpr h)
      apply (left_mem (p := point s t i) (b := b)).mp
      rw [← same]
      exact left_mem.mpr rfl
  apply Subtype.ext
  funext k i
  have ew (t : ℕ) (ht : t ≤ a+b) :
      walk (packed 0 c) r.val t i = walk (packed 0 c) s.val t i :=
    congrArg Prod.snd (ep i t ht)
  have he := ew (k.val+1) k.isLt
  rw [walk_step _ _ _ k.isLt,walk_step _ _ _ k.isLt,ew k.val k.isLt.le] at he
  have h := add_left_cancel he
  change rise (r.val k i) = rise (s.val k i) at h
  cases hr : r.val k i <;> cases hs : s.val k i <;> simp_all only [rise,
    Bool.false_eq_true, ite_false, ite_true, zero_ne_one, one_ne_zero]

/-- Every tiling contributes once, and the forward map is literally the strip
construction used for the walker counts. -/
def equiv (a b c : ℕ) (ha : 0 < a) (hc : 0 < c) : Tiling a b c ≃ Family a b c where
  toFun := follow ha hc
  invFun := place
  left_inv := place_follow ha hc
  right_inv r := place_inj (place_follow ha hc (place r))

theorem walker_id (n t : ℕ) (hn : 0 < n) (ht : t ≤ n+n) (T : Tiling n n n) :
    Columns.walker_positions n t T.val =
      univ.image (walk (packed 0 n) (equiv n n n hn hn T).val t) := by
  change univ.image (track T t) = univ.image (walk (packed 0 n) (code T) t)
  rw [funext (read_code T t ht)]

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Bijection
