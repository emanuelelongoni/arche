import Mathlib

namespace Arche.Lessons.Geometric.Ray

variable {G I : Type} [Group G]
def ball (S : Group.Generators G I) (n : ℕ) := {g | S.wordLength g ≤ n}

lemma finiteBall (S : Group.Generators G I) [Finite I] (n : ℕ) : (ball S n).Finite := by
  apply ((List.finite_length_le (I × Bool) n).image S.wordProd).subset
  intro g hg
  exact (S.wordLength_le_iff g).mp hg

variable (S : Group.Generators G I)

-- An initial path of length n ending at g admits arbitrarily long geodesic extensions.
def Good (n : ℕ) (g : G) := ∀ m : ℕ, ∃ w : List (I × Bool),
  m ≤ w.length ∧ S.wordLength (g * S.wordProd w) = n + w.length

-- Cutting a geodesic after i letters cannot introduce a shortcut.
lemma initial {w : List (I × Bool)} (hw : S.IsGeodesic w)
    (i : ℕ) (hi : i ≤ w.length) : S.wordLength (S.wordProd (w.take i)) = i := by
  have t := S.wordLength_mul_le (S.wordProd (w.take i)) (S.wordProd (w.drop i))
  rw [← S.wordProd_append,List.take_append_drop,hw.eq] at t
  have a := S.wordLength_wordProd_le (w.take i)
  have b := S.wordLength_wordProd_le (w.drop i)
  rw [List.length_take,min_eq_left hi] at a
  rw [List.length_drop] at b
  omega

lemma start [Finite I] [Infinite G] : Good S 0 1 := by
  intro m
  obtain ⟨g,hg⟩ := (finiteBall S m).exists_notMem
  obtain ⟨w,hw,rfl⟩ := S.exists_isGeodesic g
  change ¬ S.wordLength (S.wordProd w) ≤ m at hg
  rw [hw.eq] at hg
  have hi : m ≤ w.length := by omega
  exact ⟨w.take m,by simp [hi],by simp [initial S hw m hi,hi]⟩

lemma advance [Finite I] {n : ℕ} {g : G} (h : Good S n g) :
    ∃ x, Good S (n+1) x ∧ S.wordLength (g⁻¹*x) ≤ 1 := by
  have next : ∃ a : I × Bool, Good S (n+1) (g * S.wordProd [a]) := by
    by_contra! bad
    unfold Good at bad
    push Not at bad
    choose bound hb using bad
    obtain ⟨M,hM⟩ := (Set.finite_range bound).bddAbove
    obtain ⟨w,hl,hw⟩ := h (M+1)
    cases w with
    | nil => simp at hl
    | cons a w =>
      rw [List.length_cons] at hl hw
      have ha : bound a ≤ M := hM ⟨a,rfl⟩
      apply hb a w (by omega)
      rw [mul_assoc,← S.wordProd_append,List.singleton_append,hw]
      omega
  obtain ⟨a,ha⟩ := next
  exact ⟨_,ha,by rw [inv_mul_cancel_left]; exact S.wordLength_wordProd_le [a]⟩

/-- x.grp.geometric.ray.solution -/
theorem ray [Finite I] [Infinite G] : ∃ f : ℕ → G, f 0 = 1 ∧
    ∀ i j, S.wordLength ((f i)⁻¹*f j) = Nat.dist i j := by
  let A (n : ℕ) := {g // Good S n g}
  have step (n : ℕ) (g : A n) : ∃ x : A (n+1), S.wordLength (g.val⁻¹*x.val) ≤ 1 := by
    obtain ⟨x,hx,d⟩ := advance S g.property
    exact ⟨⟨x,hx⟩,d⟩
  let p : (n : ℕ) → A n := Nat.rec (motive := A) ⟨1,start S⟩
    (fun n g => (step n g).choose)
  let f (n : ℕ) := (p n).val
  have edge (n : ℕ) : S.wordLength ((f n)⁻¹*f (n+1)) ≤ 1 := (step n (p n)).choose_spec
  have path (i j : ℕ) (h : i ≤ j) : S.wordLength ((f i)⁻¹*f j) ≤ j-i := by
    induction j, h using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      have t := S.wordLength_mul_le ((f i)⁻¹*f j) ((f j)⁻¹*f (j+1))
      rw [mul_assoc,mul_inv_cancel_left] at t
      have := edge j
      omega
  have rad (i : ℕ) : S.wordLength (f i) = i := by
    have a := path 0 i (Nat.zero_le _)
    rw [show f 0 = 1 from rfl,inv_one,one_mul,Nat.sub_zero] at a
    obtain ⟨w,_,hw⟩ := (p i).property 0
    change S.wordLength (f i * S.wordProd w) = _ at hw
    have b := S.wordLength_mul_le (f i) (S.wordProd w)
    have c := S.wordLength_wordProd_le w
    omega
  have segment (i j : ℕ) (h : i ≤ j) : S.wordLength ((f i)⁻¹*f j) = Nat.dist i j := by
    have t := S.wordLength_mul_le (f i) ((f i)⁻¹*f j)
    rw [mul_inv_cancel_left,rad,rad] at t
    have := path i j h
    unfold Nat.dist
    omega
  refine ⟨f,rfl,fun i j => ?_⟩
  rcases le_total i j with h|h
  · exact segment i j h
  · rw [← S.wordLength_inv, mul_inv_rev, inv_inv,Nat.dist_comm]
    exact segment j i h

end Arche.Lessons.Geometric.Ray
