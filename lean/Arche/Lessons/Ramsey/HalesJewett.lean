import Mathlib

namespace Arche.Lessons.Ramsey.HalesJewett
open Combinatorics
variable {k : ℕ} {I C : Type}

def Wins (k : ℕ) (C : Type) :=
  ∃ I : Type, Nonempty (Fintype I) ∧ ∀ χ : (I → Fin k) → C, ∃ L : Line (Fin k) I, L.IsMono χ

def AtFocus (χ : (I → Fin (k+1)) → C) (f : I → Fin (k+1)) (c : C) :=
  ∃ L : Line (Fin (k+1)) I, L (Fin.last k) = f ∧ ∀ j : Fin k, χ (L j.castSucc) = c

lemma finish {χ : (I → Fin (k+1)) → C} {f} (h : AtFocus χ f (χ f)) :
    ∃ L : Line (Fin (k+1)) I, L.IsMono χ := by
  obtain ⟨L, e, a⟩ := h
  exact ⟨L, χ f, Fin.lastCases (by rw [e]) a⟩

lemma collect (hk : 0 < k) (ih : ∀ D : Type, [Fintype D] → Wins k D)
    (C : Type) [Fintype C] (s : ℕ) :
    ∃ I : Type, Nonempty (Fintype I) ∧ ∀ χ : (I → Fin (k+1)) → C,
      (∃ L : Line (Fin (k+1)) I, L.IsMono χ) ∨
      ∃ f S, Finset.card S = s+1 ∧ ∀ c ∈ S, AtFocus χ f c := by
  classical
  induction s with
  | zero =>
    obtain ⟨J, hJ, H⟩ := ih C
    refine ⟨J, hJ, fun χ => ?_⟩
    obtain ⟨L, c, hc⟩ := H (fun w => χ (Fin.castSucc ∘ w))
    refine .inr ⟨L.map Fin.castSucc (Fin.last k), {c}, by simp, ?_⟩
    intro b hb
    obtain rfl := Finset.mem_singleton.mp hb
    exact ⟨L.map Fin.castSucc, rfl, fun j => by rw [Line.map_apply]; exact hc j⟩
  | succ s prev =>
    obtain ⟨J, ⟨inst⟩, H⟩ := prev
    obtain ⟨K, ⟨inst'⟩, G⟩ := ih ((J → Fin (k+1)) → C)
    refine ⟨J ⊕ K, ⟨inferInstance⟩, fun χ => ?_⟩
    obtain ⟨m, γ, hm⟩ := G (fun w u => χ (Sum.elim u (Fin.castSucc ∘ w)))
    let M := m.map Fin.castSucc
    have eq (u) (j : Fin k) : χ (Sum.elim u (M j.castSucc)) = γ u := by
      unfold M
      rw [Line.map_apply]
      exact congrFun (hm j) u
    have lift : (∃ L : Line (Fin (k+1)) J, L.IsMono γ) →
        ∃ L : Line (Fin (k+1)) (J ⊕ K), L.IsMono χ := by
      rintro ⟨L,c,hc⟩
      exact ⟨L.horizontal (M (Fin.castSucc ⟨0,hk⟩)), c, fun x => by
        rw [Line.horizontal_apply, eq, hc]⟩
    rcases H γ with mono | ⟨f,S,hS,h⟩
    · exact .inl (lift mono)
    by_cases b : γ f ∈ S
    · exact .inl (lift (finish (h _ b)))
    refine .inr ⟨Sum.elim f (M (Fin.last k)), insert (γ f) S, by
      rw [Finset.card_insert_of_notMem b, hS], ?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | old
    · exact ⟨M.vertical f, Line.vertical_apply .., fun j => by rw [Line.vertical_apply, eq]⟩
    obtain ⟨L,e,a⟩ := h c old
    exact ⟨L.prod M, by rw [Line.prod_apply,e], fun j => by rw [Line.prod_apply,eq,a]⟩

/-- comb.ramsey.hales-jewett.proof. Finite coordinate types encode word lengths. -/
theorem halesJewett (k : ℕ) (hk : 0 < k) (C : Type) [Fintype C] : Wins k C := by
  classical
  induction k, hk using Nat.le_induction generalizing C with
  | base =>
    let L := Line.diagonal (Fin 1) Unit
    exact ⟨Unit, ⟨inferInstance⟩, fun χ => ⟨L, χ (L 0), fun j => by rw [Subsingleton.elim j 0]⟩⟩
  | succ k hk ih =>
    cases h : Fintype.card C with
    | zero =>
      have := Fintype.card_eq_zero_iff.mp h
      exact ⟨Unit, ⟨inferInstance⟩, fun χ => isEmptyElim (χ (fun _ => Fin.last k))⟩
    | succ s =>
      obtain ⟨J, t, H⟩ := collect hk ih C s
      refine ⟨J,t,fun χ => ?_⟩
      rcases H χ with mono | ⟨f,S,hS,a⟩
      · exact mono
      have e : S = Finset.univ := Finset.eq_univ_of_card S (hS.trans h.symm)
      exact finish (a _ (by simp [e]))

/-- comb.ramsey.van-der-waerden.proof. The interval colouring is extended arbitrarily. -/
theorem progression (k : ℕ) (hk : 0 < k) (C : Type) [Fintype C] :
    ∃ N : ℕ, ∀ χ : ℕ → C, ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
      ∀ j < k, a+j*d ≤ N ∧ χ (a+j*d) = χ a := by
  classical
  obtain ⟨J,⟨inst⟩,H⟩ := halesJewett k hk C
  let total (w : J → Fin k) := ∑ i, ((w i).val + 1)
  refine ⟨Fintype.card J * k, fun χ => ?_⟩
  obtain ⟨L,c,h⟩ := H (χ ∘ total)
  let z : Fin k := ⟨0,hk⟩
  let S := Finset.univ.filter (fun i => L.idxFun i = none)
  obtain ⟨i,hi⟩ := L.proper
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨i, by simp [S,hi]⟩
  have bounds (w : J → Fin k) : Fintype.card J ≤ total w ∧ total w ≤ Fintype.card J*k := by
    constructor
    · simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => Nat.le_add_left 1 (w i).val))
    · simpa using (Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => Nat.succ_le_of_lt (w i).isLt))
  have p : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨total (L z), S.card, p.trans_le (bounds _).1, pos, fun j hj => ?_⟩
  have e : total (L ⟨j,hj⟩) = total (L z) + j*S.card := by
    have diff (t : J) : (L ⟨j,hj⟩ t).val + 1 =
        (L z t).val + 1 + if L.idxFun t = none then j else 0 := by
      cases ht : L.idxFun t <;> simp [ht,z,Nat.add_comm]
    unfold total
    simp_rw [diff, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [S,mul_comm]
  rw [← e]
  exact ⟨(bounds _).2, (h _).trans (h z).symm⟩

/-- comb.ramsey.van-der-waerden.proof, the lattice remark, including the empty figure. -/
theorem lattice {m : ℕ} (S : Finset (Fin m → ℤ)) {C : Type} [Fintype C]
    (χ : (Fin m → ℤ) → C) :
    ∃ a : Fin m → ℤ, ∃ d : ℕ, 0 < d ∧ ∃ c, ∀ x ∈ S, χ (a + d • x) = c := by
  classical
  by_cases b : S.Nonempty
  · have p : 0 < Fintype.card S := Fintype.card_pos_iff.mpr (by simpa)
    let e := (Fintype.equivFin S).symm
    obtain ⟨J,⟨inst⟩,H⟩ := halesJewett _ p C
    obtain ⟨L,c,h⟩ := H (fun w => χ (∑ i, (e (w i)).val))
    let fixed (i : J) : Fin m → ℤ := (L.idxFun i).elim 0 (fun j => (e j).val)
    let T := Finset.univ.filter (fun i => L.idxFun i = none)
    obtain ⟨i,hi⟩ := L.proper
    refine ⟨∑ t, fixed t, T.card, Finset.card_pos.mpr ⟨i, by simp [T,hi]⟩, c, fun x hx => ?_⟩
    obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
    have diff (t : J) : (e (L j t)).val =
        fixed t + if L.idxFun t = none then x else 0 := by
      cases ht : L.idxFun t <;> simp [fixed,ht,hj]
    have eq := h j
    simp only [diff, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const] at eq
    exact eq
  · exact ⟨0,1,by decide,χ 0,fun x hx => (b ⟨x,hx⟩).elim⟩

end Arche.Lessons.Ramsey.HalesJewett
