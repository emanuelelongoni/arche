import Arche.Lessons.Ramsey.Six

namespace Arche.Lessons.Astra.ClaimsRamsey1.Triangles

open Arche.Lessons.Ramsey.Six Finset

/-- Distinct increasing triples, each monochromatic. The two colours need not agree. -/
theorem two_triangles (c : Fin 6 → Fin 6 → Bool) :
    ∃ s t : Triple 6, s ≠ t ∧ s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ mono c s = true ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ mono c t = true := by
  obtain ⟨_,hd,hn⟩ := byAngles.1 c
  have hd' := hd.filter (mono c)
  have inc : ∀ t ∈ triples6, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by simp [triples6]
  generalize h : triples6.filter (mono c) = l at hn hd'
  match l with
  | [] => simp at hn
  | [_] => simp at hn
  | s :: t :: r =>
    have hs := List.mem_filter.mp (show s ∈ triples6.filter (mono c) by rw [h]; simp)
    have ht := List.mem_filter.mp (show t ∈ triples6.filter (mono c) by rw [h]; simp)
    exact ⟨s,t,fun e => (List.nodup_cons.mp hd').1 (by simp [e]),
      (inc _ hs.1).1,(inc _ hs.1).2,hs.2,(inc _ ht.1).1,(inc _ ht.1).2,ht.2⟩

abbrev V := Fin 5

/-- The five consecutive edges have colour k and all five diagonals have the other colour. -/
def Ring (c : V → V → Bool) (k : Bool) : Prop :=
  ∃ a b d e f : V, ({a,b,d,e,f} : Finset V) = univ ∧
    c a b = k ∧ c b d = k ∧ c d e = k ∧ c e f = k ∧ c f a = k ∧
    c a d ≠ k ∧ c a e ≠ k ∧ c b e ≠ k ∧ c b f ≠ k ∧ c d f ≠ k

private def mix (a b : Bool) : ℕ := if a = b then 0 else 1

private def star (a b d e : Bool) : ℕ :=
  mix a b + mix a d + mix a e + mix b d + mix b e + mix d e

private def corners (c : V → V → Bool) (t : Triple 5) :=
  let (i,j,k) := t
  mix (c i j) (c i k) + mix (c i j) (c j k) + mix (c i k) (c j k)

private def total (c : V → V → Bool) :=
  star (c 0 1) (c 0 2) (c 0 3) (c 0 4) +
  star (c 0 1) (c 1 2) (c 1 3) (c 1 4) +
  star (c 0 2) (c 1 2) (c 2 3) (c 2 4) +
  star (c 0 3) (c 1 3) (c 2 3) (c 3 4) +
  star (c 0 4) (c 1 4) (c 2 4) (c 3 4)

set_option maxHeartbeats 800000 in
private lemma regroup (c : V → V → Bool) :
    (triples5.map (corners c)).sum = total c := by
  simp only [triples5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,corners,total,star]
  ac_rfl

private lemma cap : ∀ a b d e : Bool, star a b d e ≤ 4 := by decide

private lemma full (c : V → V → Bool) (free : ¬ Triangle c) :
    star (c 0 1) (c 0 2) (c 0 3) (c 0 4) = 4 := by
  have two : ∀ t ∈ triples5, corners c t = 2 := by
    rintro ⟨a,b,d⟩ ht
    have inc : ∀ t ∈ triples5, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by simp [triples5]
    have h : mono c (a,b,d) ≠ true := fun e =>
      free ⟨a,b,d,(inc _ ht).1,(inc _ ht).2,e⟩
    exact (by decide : ∀ i j k : Bool, (i == j && i == k) ≠ true →
      mix i j + mix i k + mix j k = 2) (c a b) (c a d) (c b d) h
  have eq : total c = 20 := by
    rw [← regroup,List.map_congr_left two]
    rfl
  unfold total at eq
  have := cap (c 0 1) (c 0 2) (c 0 3) (c 0 4)
  have := cap (c 0 1) (c 1 2) (c 1 3) (c 1 4)
  have := cap (c 0 2) (c 1 2) (c 2 3) (c 2 4)
  have := cap (c 0 3) (c 1 3) (c 2 3) (c 3 4)
  have := cap (c 0 4) (c 1 4) (c 2 4) (c 3 4)
  omega

private lemma degree (c : V → V → Bool) (free : ¬ Triangle c) (k : Bool) :
    #((univ.erase (0:V)).filter (fun a => c 0 a = k)) = 2 := by
  have calc4 : ∀ a b d e k : Bool, star a b d e = 4 →
      (if a = k then 1 else 0) + (if b = k then 1 else 0) +
      (if d = k then 1 else 0) + (if e = k then 1 else 0) = (2:ℕ) := by decide
  rw [show univ.erase (0:V) = {1,2,3,4} by decide,card_filter]
  simp only [sum_insert (by decide : (1:V) ∉ ({2,3,4} : Finset V)),
    sum_insert (by decide : (2:V) ∉ ({3,4} : Finset V)),
    sum_insert (by decide : (3:V) ∉ ({4} : Finset V)),sum_singleton,← add_assoc]
  exact calc4 _ _ _ _ _ (full c free)

private lemma avoid (c : V → V → Bool) (sym : ∀ x y, c x y = c y x)
    (free : ¬ Triangle c) (x y z : V) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬(c x y = c x z ∧ c x y = c y z) := by
  intro h
  apply free
  have order : (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by grind
  rcases order with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) <;>
    refine ⟨_,_,_,a,b,?_⟩ <;>
    simp only [mono,Bool.and_eq_true,beq_iff_eq] <;> grind

private lemma cycle (c : V → V → Bool) (sym : ∀ x y, c x y = c y x)
    (free : ¬ Triangle c) (k : Bool) : Ring c k := by
  obtain ⟨a,b,ab,h⟩ := card_eq_two.mp (degree c free k)
  obtain ⟨d,e,de,g⟩ := card_eq_two.mp (degree c free (!k))
  have H (x : V) : x ≠ 0 ∧ c 0 x = k ↔ x = a ∨ x = b := by
    simpa using (show x ∈ ((univ.erase (0:V)).filter fun a => c 0 a = k) ↔
      x ∈ ({a,b} : Finset V) by rw [h])
  have G (x : V) : x ≠ 0 ∧ c 0 x = (!k) ↔ x = d ∨ x = e := by
    simpa using (show x ∈ ((univ.erase (0:V)).filter fun a => c 0 a = (!k)) ↔
      x ∈ ({d,e} : Finset V) by rw [g])
  obtain ⟨ha,ca⟩ := (H a).mpr (Or.inl rfl)
  obtain ⟨hb,cb⟩ := (H b).mpr (Or.inr rfl)
  obtain ⟨hd,cd⟩ := (G d).mpr (Or.inl rfl)
  obtain ⟨he,ce⟩ := (G e).mpr (Or.inr rfl)
  have all : ({0,a,d,e,b} : Finset V) = univ := by
    ext x
    simp only [mem_insert,mem_singleton,mem_univ,iff_true]
    have := H x
    have := G x
    grind
  have ad : a ≠ d := by grind
  have ae : a ≠ e := by grind
  have bd : b ≠ d := by grind
  have be : b ≠ e := by grind
  -- The edge joining the two k-neighbours is forced, as is the opposite edge.
  have t₁ := avoid c sym free 0 a b ha.symm hb.symm ab
  have t₂ := avoid c sym free 0 d e hd.symm he.symm de
  -- Neither k-neighbour can connect in colour k to both remaining points.
  -- Each remaining point must connect in colour k to at least one k-neighbour.
  have t₃ := avoid c sym free a d e ad ae de
  have t₄ := avoid c sym free b d e bd be de
  have t₅ := avoid c sym free a b d ab ad bd
  have t₆ := avoid c sym free a b e ab ae be
  have Hm : (c a d = k ∧ c b e = k ∧ c a e ≠ k ∧ c b d ≠ k ∨
      c a e = k ∧ c b d = k ∧ c a d ≠ k ∧ c b e ≠ k) ∧ c d e = k ∧ c a b ≠ k := by
    revert t₁ t₂ t₃ t₄ t₅ t₆
    rw [ca,cb,cd,ce]
    exact (by intro k p q; cases k <;> cases p <;> cases q <;> decide : ∀ k p q u v w z : Bool,
      ¬(k = k ∧ k = p) → ¬((!k) = (!k) ∧ (!k) = q) →
      ¬(u = v ∧ u = q) → ¬(w = z ∧ w = q) →
      ¬(p = u ∧ p = w) → ¬(p = v ∧ p = z) →
      ((u = k ∧ z = k ∧ v ≠ k ∧ w ≠ k) ∨ (v = k ∧ w = k ∧ u ≠ k ∧ z ≠ k)) ∧
        q = k ∧ p ≠ k) _ _ _ _ _ _ _
  have := sym b 0
  have := sym b e
  have := sym b d
  have := sym d e
  by_cases l : c a d = k
  · refine ⟨0,a,d,e,b,all,?_⟩
    grind
  · refine ⟨0,a,e,d,b,?_,?_⟩
    · rw [insert_comm e d]
      exact all
    · grind

theorem one_draw (c : V → V → Bool) (sym : ∀ x y, c x y = c y x)
    (free : ¬ Triangle c) : Ring c true ∧ Ring c false :=
  ⟨cycle c sym free true,cycle c sym free false⟩

end Arche.Lessons.Astra.ClaimsRamsey1.Triangles
