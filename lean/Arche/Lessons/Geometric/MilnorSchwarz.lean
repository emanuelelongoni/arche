import Mathlib

namespace Arche.Lessons.Geometric.MilnorSchwarz

variable {G I J : Type} [Group G]

lemma compareWords (S : Group.Generators G I) (T : Group.Generators G J)
    [Finite J] : ∃ C : ℕ, ∀ g, S.wordLength g ≤ C * T.wordLength g := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => S.wordLength (T.val j)).bddAbove
  refine ⟨C, fun g => ?_⟩
  obtain ⟨w, hw, rfl⟩ := T.exists_isGeodesic g
  rw [hw.eq]
  clear hw
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    have hj : S.wordLength (T.val j) ≤ C := hC ⟨j,rfl⟩
    rw [T.wordProd_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    apply (S.wordLength_mul_le _ _).trans
    exact Nat.add_le_add (by cases b <;> simpa using hj) ih

lemma both (S : Group.Generators G I) (T : Group.Generators G J)
    [Finite I] [Finite J] : ∃ C : ℕ, 1 ≤ C ∧ ∀ g,
    S.wordLength g ≤ C * T.wordLength g ∧ T.wordLength g ≤ C * S.wordLength g := by
  obtain ⟨a,ha⟩ := compareWords S T
  obtain ⟨b,hb⟩ := compareWords T S
  exact ⟨a+b+1, by omega, fun g =>
    ⟨(ha g).trans (Nat.mul_le_mul_right _ (by omega)),
     (hb g).trans (Nat.mul_le_mul_right _ (by omega))⟩⟩

def Chains {X : Type} [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ (n : ℕ) (p : ℕ → X), p 0 = x ∧ p n = y ∧
    (∀ i < n, dist (p i) (p (i+1)) ≤ 1) ∧ (n : ℝ) ≤ dist x y + 1

def QI {X : Type} [MetricSpace X] (T : Group.Generators G I) (f : G → X) :=
  ∃ C : ℝ, 1 ≤ C ∧ (∀ g h, (T.wordLength (g⁻¹*h) : ℝ) / C - C ≤ dist (f g) (f h) ∧
    dist (f g) (f h) ≤ C * T.wordLength (g⁻¹*h) + C) ∧
    ∀ x, ∃ g, dist x (f g) ≤ C

/-- grp.geometric.milnor-schwarz.proof -/
theorem orbitQI {X : Type} [MetricSpace X] [MulAction G X] (o : X)
    (iso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y)
    (chains : Chains (X := X)) (R : ℝ) (hr : 0 ≤ R)
    (dense : ∀ x : X, ∃ g : G, dist x (g • o) ≤ R)
    (proper : ∀ r : ℝ, {g : G | dist o (g • o) ≤ r}.Finite) :
    Group.FG G ∧ ∀ {J : Type} [Finite J] (T : Group.Generators G J),
      QI T (fun g => g • o) := by
  let S := {g : G | dist o (g • o) ≤ 2*R+1}
  have : Finite S := (proper _).to_subtype
  have shift (g h : G) : dist o ((g⁻¹*h) • o) = dist (g • o) (h • o) := by
    rw [← iso g o, ← mul_smul, mul_inv_cancel_left]
  have symmS (s : G) (hs : s ∈ S) : s⁻¹ ∈ S := by
    change dist o (s⁻¹ • o) ≤ _
    simpa [dist_comm] using (shift s 1).le.trans (by simpa [dist_comm] using
      (show dist o (s • o) ≤ 2*R+1 from hs) : dist (s • o) ((1:G) • o) ≤ 2*R+1)
  -- Lift the intermediate points, fixing both endpoints.
  have walk (g : G) : ∃ w : List S, (w.map Subtype.val).prod = g ∧
      (w.length : ℝ) ≤ dist o (g • o) + 1 := by
    obtain ⟨n,p,h0,hn,step,bound⟩ := chains o (g • o)
    by_cases hz : n = 0
    · subst n
      have hg : g ∈ S := by
        change dist o (g • o) ≤ _
        rw [← hn,h0,dist_self]
        linarith
      exact ⟨[⟨g,hg⟩],by simp,by simp [dist_nonneg]⟩
    choose u hu using dense
    let a (i : ℕ) := if i = 0 then (1:G) else if i = n then g else u (p i)
    have near (i : ℕ) : dist (p i) (a i • o) ≤ R := by
      unfold a
      split
      · subst i
        simpa [h0] using hr
      split
      · subst i
        simpa [hn] using hr
      exact hu _
    have prefixWalk (i : ℕ) (hi : i ≤ n) : ∃ w : List S,
        (w.map Subtype.val).prod = a i ∧ w.length = i := by
      induction i with
      | zero => exact ⟨[],by simp [a],rfl⟩
      | succ i ih =>
        obtain ⟨w,hw,hl⟩ := ih (by omega)
        have small : (a i)⁻¹ * a (i+1) ∈ S := by
          change dist o (_ • o) ≤ 2*R+1
          rw [shift]
          linarith [dist_triangle (a i • o) (p i) (a (i+1) • o),
            dist_triangle (p i) (p (i+1)) (a (i+1) • o), step i hi,
            near i, near (i+1), dist_comm (p i) (a i • o)]
        exact ⟨w ++ [⟨_,small⟩],by rw [List.map_append,List.prod_append,hw]; simp,by simp [hl]⟩
    obtain ⟨w,hw,hl⟩ := prefixWalk n le_rfl
    exact ⟨w,by simpa [a,hz] using hw,by rwa [hl]⟩
  have generates : Subgroup.closure S = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨w,hw,_⟩ := walk g
    rw [← hw]
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    exact Subgroup.subset_closure s.property
  let P := Group.Generators.ofSet generates
  have lower (g : G) : (P.wordLength g : ℝ) ≤ dist o (g • o) + 1 := by
    obtain ⟨w,hw,hl⟩ := walk g
    have eq : P.wordProd (w.map fun s => (s,true)) = (w.map Subtype.val).prod := by
      clear hw hl
      induction w with
      | nil => simp
      | cons s w ih => rw [List.map_cons,P.wordProd_cons,ih,List.map_cons,List.prod_cons]; rfl
    have h := P.wordLength_wordProd_le (w.map fun s => (s,true))
    rw [eq,hw,List.length_map] at h
    exact (Nat.cast_le.mpr h).trans hl
  have upper (g : G) : dist o (g • o) ≤ (2*R+1) * P.wordLength g := by
    obtain ⟨w,hw,rfl⟩ := P.exists_isGeodesic g
    rw [hw.eq]
    clear hw
    induction w with
    | nil => simp
    | cons a w ih =>
      obtain ⟨s,b⟩ := a
      let t := cond b (P.val s) (P.val s)⁻¹
      have ht : dist o (t • o) ≤ 2*R+1 := by
        cases b
        · exact symmS _ s.property
        · exact s.property
      rw [P.wordProd_cons,mul_smul,List.length_cons,Nat.cast_succ,mul_add,mul_one]
      apply (dist_triangle _ (t • o) _).trans
      rw [iso t,add_comm]
      exact add_le_add ih ht
  refine ⟨Group.fg_iff.mpr ⟨S,generates,proper _⟩, ?_⟩
  intro J inst T
  obtain ⟨k,hk,h⟩ := both P T
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let C := (2*R+1)*k
  have kc : (k:ℝ) ≤ C := by unfold C; nlinarith
  have rc : R ≤ C := by unfold C; nlinarith
  refine ⟨C,hk'.trans kc,?_,fun x => (dense x).imp fun _ hx => hx.trans rc⟩
  intro g j
  rw [← shift]
  generalize g⁻¹*j = x
  have a : (P.wordLength x : ℝ) ≤ k * (T.wordLength x : ℝ) := by exact_mod_cast (h x).1
  have b : (T.wordLength x : ℝ) ≤ k * (P.wordLength x : ℝ) := by exact_mod_cast (h x).2
  constructor
  · rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < C),mul_comm]
    exact b.trans (mul_le_mul kc (by linarith [lower x]) (by positivity) (by linarith))
  · have u := (upper x).trans (mul_le_mul_of_nonneg_left a (by linarith))
    rw [← mul_assoc] at u
    exact u.trans (le_add_of_nonneg_right (by linarith))

end Arche.Lessons.Geometric.MilnorSchwarz
