import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet2.Conclusions

abbrev V := Fin 6
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev PointSet := V → E
abbrev Axis := Fin 3 × Bool

def Symm (P : PointSet) (σ : Equiv.Perm V) : Prop :=
  ∀ i j, dist (P (σ i)) (P (σ j)) = dist (P i) (P j)

def Transitive (P : PointSet) : Prop :=
  ∀ i j, ∃ σ : Equiv.Perm V, Symm P σ ∧ σ i = j

def Same (P : PointSet) (i j k l : V) : Prop :=
  ∃ σ : Equiv.Perm V, Symm P σ ∧ ((σ i = k ∧ σ j = l) ∨ (σ i = l ∧ σ j = k))

def ExactlyTwo (P : PointSet) : Prop :=
  ∃ c : V → V → Bool, (∀ i, c i i = false) ∧ (∀ i j, c i j = c j i) ∧
    (∀ b, ∃ i j, i ≠ j ∧ c i j = b) ∧
    ∀ i j k l, i ≠ j → k ≠ l → (c i j = c k l ↔ Same P i j k l)

def Octahedron (P : PointSet) : Prop :=
  ∃ (r : ℝ) (e : Axis ≃ V), 0 < r ∧ ∀ i j : Axis, i ≠ j →
    dist (P (e i)) (P (e j)) ^ 2 = if i.1 = j.1 then 4*r^2 else 2*r^2
open Finset

private lemma matchBlocks {B C : Type} [Fintype B] [Fintype C] [DecidableEq B]
    [DecidableEq C] (f : V → B) (g : V → C) (n : ℕ) (hn : 0 < n)
    (hf : ∀ b, #{i | f i = b} = n) (hg : ∀ b, #{i | g i = b} = n) :
    ∃ e : Equiv.Perm V, ∀ i j, g (e i) = g (e j) ↔ f i = f j := by
  have hb := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv g)
  simp only [Fintype.card_sigma, Fintype.card_subtype, hf, hg, sum_const, card_univ,
    smul_eq_mul] at hb hc
  let k := Fintype.equivOfCardEq (Nat.eq_of_mul_eq_mul_right hn (hb.trans hc.symm))
  let u (b : B) : {i // f i = b} ≃ {i // g i = k b} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hf, hg])
  let e := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongr k u).trans
    (Equiv.sigmaFiberEquiv g))
  have he (i : V) : g (e i) = k (f i) := (u (f i) ⟨i,rfl⟩).property
  exact ⟨e, fun i j => by rw [he, he, k.injective.eq_iff]⟩

/-- In degree at most two, at most five vertices can be reached in zero,
one or two steps. Thus the non-edges cannot all have a common neighbour.
In particular this excludes the six-cycle, whose pairs at ring distance
two share a neighbour, while its opposite pairs do not. -/
private lemma far (N : V → Finset V) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (small : ∀ i, #(N i) ≤ 2) : ∃ i j, i ≠ j ∧ j ∉ N i ∧ ¬ ∃ x, x ∈ N i ∧ x ∈ N j := by
  let T := (N 0).biUnion fun x => (N x).erase 0
  have ht : #T ≤ 2 := calc
    #T ≤ ∑ x ∈ N 0, #((N x).erase 0) := card_biUnion_le
    _ ≤ ∑ _x ∈ N 0, 1 := by
      refine sum_le_sum fun x hx => ?_
      rw [card_erase_of_mem ((sym _ _).mp hx)]
      have := small x
      omega
    _ ≤ 2 := by simpa using small 0
  have h : #(insert 0 (N 0 ∪ T)) ≤ 5 := by
    have := card_insert_le (0 : V) (N 0 ∪ T)
    have := card_union_le (N 0) T
    have := small 0
    omega
  obtain ⟨j,hj⟩ : ∃ j : V, j ∉ insert 0 (N 0 ∪ T) := by
    by_contra! hall
    rw [eq_univ_of_forall hall] at h
    simp [V] at h
  simp only [mem_insert, mem_union, not_or] at hj
  refine ⟨0,j,Ne.symm hj.1,hj.2.1,?_⟩
  rintro ⟨x,hx,hx'⟩
  exact hj.2.2 (mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨hj.1,(sym _ _).mp hx'⟩⟩)

private lemma blocks {B : Type} [Fintype B] [DecidableEq B] (f : V → B)
    (N : V → Finset V) (sym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (loop : ∀ i, i ∉ N i)
    (tr : ∀ i j k, i ≠ k → j ∈ N i → j ∈ N k → k ∈ N i)
    (d : ℕ) (reg : ∀ i, #(N i) = d) (hf : ∀ b, #{i | f i = b} = d+1) :
    ∃ e : Equiv.Perm V, ∀ i j, i ≠ j → (e j ∈ N (e i) ↔ f i = f j) := by
  classical
  let S (i : V) := insert i (N i)
  have sub (i j : V) (h : j ∈ N i) : S i ⊆ S j := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_insert_of_mem ((sym _ _).mp h)
    by_cases hk' : j = k
    · exact mem_insert.mpr (Or.inl hk'.symm)
    exact mem_insert_of_mem (tr j i k hk' ((sym _ _).mp h) ((sym _ _).mp hk))
  let g : V → Set.range S := Set.rangeFactorization S
  have key (i j : V) : g i = g j ↔ j ∈ S i := by
    change (⟨S i,_⟩ : Set.range S) = ⟨S j,_⟩ ↔ _
    rw [Subtype.mk.injEq]
    constructor
    · intro h
      rw [h]
      exact mem_insert_self _ _
    intro h
    rcases mem_insert.mp h with rfl | h
    · rfl
    exact Subset.antisymm (sub i j h) (sub j i ((sym _ _).mp h))
  have hg (b : Set.range S) : #{i | g i = b} = d+1 := by
    obtain ⟨j,rfl⟩ := Set.rangeFactorization_surjective b
    have h : univ.filter (fun i : V => g i = g j) = S j := by
      ext i
      simp only [mem_filter, mem_univ, true_and, ← key j i, eq_comm]
    change #{i | g i = g j} = d + 1
    rw [h, show S j = insert j (N j) from rfl, card_insert_of_notMem (loop _), reg]
  obtain ⟨e,he⟩ := matchBlocks f g _ (by omega) hf hg
  refine ⟨e, fun i j hij => ?_⟩
  rw [← he, key]
  simp [S, hij.symm]

theorem classify (P : PointSet) (ht : Transitive P) (htwo : ExactlyTwo P) :
    ∃ (e : Equiv.Perm (Fin 6)) (r s : ℝ),
      (∀ i j : Fin 6, i ≠ j → dist (P (e i)) (P (e j)) =
        if i.val % 3 = j.val % 3 then r else s) ∨
      (∀ i j : Fin 6, i ≠ j → dist (P (e i)) (P (e j)) =
        if i.val / 3 = j.val / 3 then r else s) := by
  obtain ⟨c,_,cs,onto,orbits⟩ := htwo
  have same (i j k l : V) (ij : i ≠ j) (kl : k ≠ l) (eq : c i j = c k l) :
      dist (P i) (P j) = dist (P k) (P l) := by
    obtain ⟨σ,hσ,h⟩ := (orbits i j k l ij kl).mp eq
    rw [← hσ]
    rcases h with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f]
    · rw [e,f,dist_comm]
  let N (b : Bool) (i : V) := (univ.erase i).filter fun j => c i j = b
  have mem (b : Bool) (i j : V) : j ∈ N b i ↔ j ≠ i ∧ c i j = b := by simp [N]
  have inv (σ : Equiv.Perm V) (hσ : Symm P σ) (b : Bool) (i j : V) :
      σ j ∈ N b (σ i) ↔ j ∈ N b i := by
    by_cases h : i = j
    · subst j; simp [mem]
    have eq := (orbits i j _ _ h (σ.injective.ne h)).mpr ⟨σ,hσ,Or.inl ⟨rfl,rfl⟩⟩
    rw [mem, mem, ← eq, ne_eq, σ.injective.eq_iff]
  have reg (b : Bool) (i : V) : #(N b i) = #(N b 0) := by
    obtain ⟨σ,hσ,he⟩ := ht i 0
    rw [← he]
    refine card_bij (fun j _ => σ j) (fun j hj => (inv σ hσ b i j).mpr hj)
      (fun _ _ _ _ h => σ.injective h) ?_
    intro y hy
    obtain ⟨j,rfl⟩ := σ.surjective y
    exact ⟨j,(inv σ hσ b i j).mp hy,rfl⟩
  have pos (b : Bool) : 0 < #(N b 0) := by
    obtain ⟨i,j,h,hc⟩ := onto b
    rw [← reg b i]
    exact card_pos.mpr ⟨j, (mem b i j).mpr ⟨h.symm,hc⟩⟩
  have sum : #(N true 0) + #(N false 0) = 5 := by
    unfold N
    simpa [V] using card_filter_add_card_filter_not (s := univ.erase (0 : V))
      (fun j => c 0 j = true)
  obtain ⟨b,small⟩ : ∃ b, #(N b 0) ≤ 2 := by
    by_cases h : #(N true 0) ≤ 2
    · exact ⟨true,h⟩
    exact ⟨false,by omega⟩
  have sym (i j : V) : j ∈ N b i ↔ i ∈ N b j := by rw [mem,mem,cs i j,ne_comm]
  have loop (i : V) : i ∉ N b i := by simp [mem]
  obtain ⟨u,v,uv,farUV,no⟩ := far (N b) sym fun i => (reg b i).le.trans small
  have other (i j : V) (ij : i ≠ j) (h : j ∉ N b i) : c i j = !b := by
    have hn : c i j ≠ b := fun eq => h ((mem b i j).mpr ⟨ij.symm,eq⟩)
    cases b <;> simp_all only [Bool.not_true, Bool.not_false, Bool.not_eq_true,
      Bool.not_eq_false]
  have tr (i j k : V) (ik : i ≠ k) (h : j ∈ N b i) (h' : j ∈ N b k) : k ∈ N b i := by
    by_contra hn
    obtain ⟨σ,hσ,eq⟩ := (orbits i k u v ik uv).mp
      ((other i k ik hn).trans (other u v uv farUV).symm)
    have x := (inv σ hσ b i j).mpr h
    have y := (inv σ hσ b k j).mpr h'
    apply no
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,x,y⟩
    · exact ⟨_,y,x⟩
  obtain ⟨x,y,xy,hxy⟩ := onto b
  have lengths (i j : V) (ij : i ≠ j) :
      dist (P i) (P j) = if j ∈ N b i then dist (P x) (P y) else dist (P u) (P v) := by
    split_ifs with h
    · exact same _ _ _ _ ij xy (((mem _ _ _).mp h).2.trans hxy.symm)
    exact same _ _ _ _ ij uv ((other i j ij h).trans (other u v uv farUV).symm)
  have p := pos b
  rcases show #(N b 0) = 1 ∨ #(N b 0) = 2 by omega with d | d
  · let f (i : V) : Fin 3 := ⟨i.val % 3,Nat.mod_lt _ (by decide)⟩
    obtain ⟨e,he⟩ := blocks f (N b) sym loop tr 1 (fun i => (reg b i).trans d)
      (by unfold f; decide)
    refine ⟨e,dist (P x) (P y),dist (P u) (P v),Or.inl ?_⟩
    intro i j h
    rw [lengths _ _ (e.injective.ne h)]
    simp only [he i j h, Fin.ext_iff, f]
  · let f (i : V) : Fin 2 := ⟨i.val / 3,(Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr i.isLt⟩
    obtain ⟨e,he⟩ := blocks f (N b) sym loop tr 2 (fun i => (reg b i).trans d)
      (by unfold f; decide)
    refine ⟨e,dist (P x) (P y),dist (P u) (P v),Or.inr ?_⟩
    intro i j h
    rw [lengths _ _ (e.injective.ne h)]
    simp only [he i j h, Fin.ext_iff, f]


open scoped RealInnerProductSpace

private lemma fourthZero (a b c d : E)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ⟪a,b⟫ = 0) (hac : ⟪a,c⟫ = 0) (had : ⟪a,d⟫ = 0)
    (hbc : ⟪b,c⟫ = 0) (hbd : ⟪b,d⟫ = 0) (hcd : ⟪c,d⟫ = 0) : d = 0 := by
  by_contra hd
  let v : Fin 4 → E := ![a,b,c,d]
  have hz : ∀ i, v i ≠ 0 := by intro i; fin_cases i <;> simp [v,ha,hb,hc,hd]
  have ho : Pairwise (fun i j => ⟪v i,v j⟫ = 0) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v, real_inner_comm b a, real_inner_comm c a,
      real_inner_comm d a, real_inner_comm c b, real_inner_comm d b, real_inner_comm d c]
  have H := (linearIndependent_of_ne_zero_of_inner_eq_zero hz ho).fintype_card_le_finrank
  simp [E] at H

private lemma fourDist (a b c d : E) :
    ⟪a-b,c-d⟫ = (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2 := by
  simp only [inner_sub_left, inner_sub_right, dist_eq_norm, norm_sub_sq_real]
  ring

private lemma impossibleTriangles (p : PointSet) (hi : Function.Injective p) (r s : ℝ)
    (h : ∀ i j : V, i ≠ j → dist (p i) (p j) = if i.val / 3 = j.val / 3 then r else s) :
    False := by
  have D (i j : V) : dist (p i) (p j) =
      if i = j then 0 else if i.val / 3 = j.val / 3 then r else s := by
    split
    · subst j; simp
    · exact h i j ‹_›
  have hr : 0 < r := by
    have H := dist_pos.mpr (hi.ne (show (0 : V) ≠ 1 by decide))
    rw [h _ _ (by decide), ite_eq_left (by decide)] at H
    exact H
  let a := p 0 - p 1
  let b := (p 0 - p 2) + (p 1 - p 2)
  let c := p 3 - p 4
  let d := (p 3 - p 5) + (p 4 - p 5)
  have hb : ⟪b,b⟫ = 3*r^2 := by
    simp only [b,inner_add_left,inner_add_right,fourDist,D]
    norm_num [V]; ring
  have hd : ⟪d,d⟫ = 3*r^2 := by
    simp only [d,inner_add_left,inner_add_right,fourDist,D]
    norm_num [V]; ring
  have hn : b ≠ 0 := real_inner_self_pos.mp (by rw [hb]; positivity)
  have hn' : d ≠ 0 := real_inner_self_pos.mp (by rw [hd]; positivity)
  apply hn'
  apply fourthZero a b c d (sub_ne_zero.mpr (hi.ne (by decide))) hn (sub_ne_zero.mpr (hi.ne (by decide)))
  all_goals
    simp only [a,b,c,d,inner_add_left,inner_add_right,fourDist,D]
    norm_num [V]
  all_goals ring

private def axesMap : Axis ≃ V where
  toFun a := if a.2 then ⟨a.1.val + 3, by omega⟩ else ⟨a.1.val,by omega⟩
  invFun i := (⟨i.val % 3, by omega⟩, decide (3 ≤ i.val))
  left_inv := by decide
  right_inv := by decide

private lemma oppositeMetric (p : PointSet) (hi : Function.Injective p) (r s : ℝ)
    (h : ∀ i j : V, i ≠ j → dist (p i) (p j) = if i.val % 3 = j.val % 3 then r else s) :
    Octahedron p := by
  have D (i j : V) : dist (p i) (p j) =
      if i = j then 0 else if i.val % 3 = j.val % 3 then r else s := by
    split
    · subst j; simp
    · exact h i j ‹_›
  have hr : 0 < r := by
    have H := dist_pos.mpr (hi.ne (show (0 : V) ≠ 3 by decide))
    rw [h _ _ (by decide), ite_eq_left (by decide)] at H
    exact H
  let a := p 0 - p 3
  let b := p 1 - p 4
  let c := p 2 - p 5
  -- Twice the difference of two midpoints is orthogonal to all three axes.
  let d := (p 0 - p 1) + (p 3 - p 4)
  have hd : ⟪d,d⟫ = 4*s^2 - 2*r^2 := by
    simp only [d,inner_add_left,inner_add_right,fourDist,D]
    norm_num [V]; ring
  have hz : d = 0 := by
    apply fourthZero a b c d (sub_ne_zero.mpr (hi.ne (by decide)))
      (sub_ne_zero.mpr (hi.ne (by decide))) (sub_ne_zero.mpr (hi.ne (by decide)))
    all_goals
      simp only [a,b,c,d,inner_add_right,fourDist,D]
      norm_num [V]
    all_goals ring
  rw [hz, inner_zero_left] at hd
  have axes : ∀ i j : Axis, (axesMap i).val % 3 = (axesMap j).val % 3 ↔ i.1 = j.1 := by decide
  refine ⟨r/2, axesMap, by positivity, ?_⟩
  intro i j hij
  simp only [h _ _ (axesMap.injective.ne hij), axes i j]
  split <;> nlinarith

theorem forceOct (P : PointSet) (hi : Function.Injective P) (ht : Transitive P)
    (hp : ExactlyTwo P) : Octahedron P := by
  obtain ⟨e, r, s, ha | hb⟩ := classify P ht hp
  · obtain ⟨q, a, hq, hm⟩ := oppositeMetric (P ∘ e) (hi.comp e.injective) r s ha
    exact ⟨q, a.trans e, hq, hm⟩
  · exact (impossibleTriangles (P ∘ e) (hi.comp e.injective) r s hb).elim

/-- The observation of two (respectively three) different forms records a
lower bound, not an exhaustive list. -/
def TwoFound (P : PointSet) := ∃ i j k l, i ≠ j ∧ k ≠ l ∧ ¬ Same P i j k l

def ThreeFound (P : PointSet) := ∃ i j k l u v, i ≠ j ∧ k ≠ l ∧ u ≠ v ∧
  ¬ Same P i j k l ∧ ¬ Same P i j u v ∧ ¬ Same P k l u v

lemma sameDist {P : PointSet} {i j k l : V} (h : Same P i j k l) :
    dist (P i) (P j) = dist (P k) (P l) := by
  obtain ⟨σ, hs, h⟩ := h
  rw [← hs i j]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact dist_comm _ _

open scoped RealInnerProductSpace

private lemma polar (a b c d : E) :
    2 * ⟪a - b, c - d⟫ =
      dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2 := by
  rw [fourDist]
  ring

/-- If all pair distances coincide then each of four vectors based at
site 4 has a dual vector based at site 5, impossible in dimension 3. -/
lemma twoFound (P : PointSet) (hi : Function.Injective P) : TwoFound P := by
  by_contra hn
  have h (i j : V) (hij : i ≠ j) :
      dist (P i) (P j) = dist (P 4) (P 5) :=
    sameDist (by by_contra g; exact hn ⟨i,j,4,5,hij,by decide,g⟩)
  let e (i : Fin 4) := (⟨i.val, by omega⟩ : V)
  have inj : Function.Injective e := by
    intro i j h
    exact Fin.ext (show (e i).val = (e j).val from congrArg Fin.val h)
  have h4 (i : Fin 4) : (4 : V) ≠ e i := by revert i; decide
  have h5 (i : Fin 4) : e i ≠ (5 : V) := by revert i; decide
  let v (i : Fin 4) := P (e i) - P 4
  let u (i : Fin 4) := P (e i) - P 5
  have off (i j : Fin 4) (hne : i ≠ j) : ⟪v i, u j⟫ = 0 := by
    have k := polar (P (e i)) (P 4) (P (e j)) (P 5)
    rw [h _ _ (h5 i), h _ _ (h4 j), h _ _ (inj.ne hne)] at k
    unfold v u
    linarith
  have diag (i : Fin 4) : ⟪v i, u i⟫ ≠ 0 := by
    have k := polar (P (e i)) (P 4) (P (e i)) (P 5)
    rw [h _ _ (h5 i), h _ _ (h4 i), dist_self] at k
    have hp := sq_pos_of_pos (dist_pos.mpr (hi.ne (show (4:V) ≠ 5 by decide)))
    unfold v u
    linarith
  have lin : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have h' := congrArg (fun z : E => ⟪z, u i⟫) h
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h'
    rw [Finset.sum_eq_single i] at h'
    · exact (mul_eq_zero.mp h').resolve_right (diag i)
    · intro j _ hji
      rw [off j i hji, mul_zero]
    · simp
  have q := lin.fintype_card_le_finrank
  simp [E] at q

private lemma octPair {P : PointSet} {e : Axis ≃ V} {r : ℝ}
    (hd : ∀ i j : Axis, i ≠ j →
      dist (P (e i)) (P (e j)) ^ 2 = if i.1 = j.1 then 4*r^2 else 2*r^2)
    (i j k l : Axis) (ij : i ≠ j) (kl : k ≠ l) (h : i.1 = j.1 ↔ k.1 = l.1) :
    Same P (e i) (e j) (e k) (e l) := by
  let f := Equiv.swap i.1 k.1
  let g := f.trans (Equiv.swap (f j.1) l.1)
  have gi : g i.1 = k.1 := by
    by_cases eq : i.1 = j.1
    · simp [g, f, ← eq, ← h.mp eq]
    have ne : k.1 ≠ f j.1 := by
      have key : f i.1 = k.1 := Equiv.swap_apply_left _ _
      exact key ▸ f.injective.ne eq
    change Equiv.swap (f j.1) l.1 (f i.1) = k.1
    rw [show f i.1 = k.1 from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_of_ne_of_ne ne (mt h.mpr eq)
  have gj : g j.1 = l.1 := Equiv.swap_apply_left _ _
  let sign (x : Fin 3) := if x = i.1 then Equiv.swap i.2 k.2 else Equiv.swap j.2 l.2
  let t : Axis ≃ Axis :=
    { toFun := fun x => (g x.1, sign x.1 x.2)
      invFun := fun y => (g.symm y.1, (sign (g.symm y.1)).symm y.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  have ti : t i = k := Prod.ext gi (by simp [t,sign])
  have tj : t j = l := by
    refine Prod.ext gj ?_
    by_cases eq : j.1 = i.1
    · have ne₁ : i.2 ≠ j.2 := fun a => ij (Prod.ext eq.symm a)
      have ne₂ : k.2 ≠ l.2 := fun a => kl (Prod.ext (h.mp eq.symm) a)
      have aux : ∀ a b c d : Bool, a ≠ b → c ≠ d → Equiv.swap a c b = d := by decide
      exact (show sign j.1 j.2 = l.2 by simp [sign, eq, aux _ _ _ _ ne₁ ne₂])
    · simp [t,sign,eq]
  refine ⟨e.symm.trans (t.trans e), ?_, Or.inl ⟨by simp [ti], by simp [tj]⟩⟩
  intro x y
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨b,rfl⟩ := e.surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  by_cases eq : a = b
  · simp [eq]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [hd _ _ (t.injective.ne eq), hd _ _ eq]
  simp [t]

lemma notOct {P : PointSet} (h : ThreeFound P) : ¬ Octahedron P := by
  obtain ⟨i,j,k,l,u,v,ij,kl,uv,h₁,h₂,h₃⟩ := h
  rintro ⟨r,e,_,hd⟩
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  obtain ⟨c,rfl⟩ := e.surjective k
  obtain ⟨d,rfl⟩ := e.surjective l
  obtain ⟨f,rfl⟩ := e.surjective u
  obtain ⟨g,rfl⟩ := e.surjective v
  simp only [ne_eq, e.injective.eq_iff] at ij kl uv
  have h₄ := mt (octPair hd a b c d ij kl) h₁
  have h₅ := mt (octPair hd a b f g ij uv) h₂
  have h₆ := mt (octPair hd c d f g kl uv) h₃
  tauto

/-- Coordinates in units 1, √3, 1 for the three perpendicular axes. -/
abbrev Coord := ℤ × ℤ × ℤ

noncomputable def xyz (c : Coord) : E := !₂[(c.1:ℝ), √3 * c.2.1, (c.2.2:ℝ)]

def separation (p q : Coord) : ℤ :=
  (p.1-q.1)^2 + 3*(p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2

private lemma distance_formula (p q : Coord) : dist (xyz p) (xyz q)^2 = separation p q := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [xyz, Real.dist_eq, sq_abs, separation]
  rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- A regular plane hexagon of radius 2. -/
def flat : V → Coord := ![(2,0,0), (1,1,0), (-1,1,0), (-2,0,0), (-1,-1,0), (1,-1,0)]

/-- Equilateral triangles at z = 1 and z = -1, opposite indices
differing by three along the upright edges. -/
def column : V → Coord := ![(2,0,1), (-1,-1,-1), (-1,1,1), (2,0,-1), (-1,-1,1), (-1,1,-1)]

noncomputable def hexagon : PointSet := xyz ∘ flat
noncomputable def prism : PointSet := xyz ∘ column

private lemma example_test (p : V → Coord)
    (hd : ∀ i j, i ≠ j → separation (p i) (p j) ≠ 0)
    (ht : ∀ i j k, separation (p (i+k)) (p (j+k)) = separation (p i) (p j))
    (hdiff : ∀ i j : V, i ≠ 0 → j ≠ 0 → i ≤ 3 → j ≤ 3 → i ≠ j →
      separation (p 0) (p i) ≠ separation (p 0) (p j)) :
    Function.Injective (xyz ∘ p) ∧ Transitive (xyz ∘ p) ∧ ThreeFound (xyz ∘ p) := by
  have diff (i j : V) (hi : i ≠ 0) (hj : j ≠ 0) (hi' : i ≤ 3) (hj' : j ≤ 3) (hne : i ≠ j) :
      ¬ Same (xyz ∘ p) 0 i 0 j := by
    intro h
    have e := congrArg (fun d : ℝ => d^2) (sameDist h)
    simp only [Function.comp_apply, distance_formula] at e
    exact hdiff i j hi hj hi' hj' hne (by exact_mod_cast e)
  refine ⟨?_, ?_, 0,1,0,2,0,3,by decide,by decide,by decide,
    diff 1 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    diff 1 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    diff 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · intro i j he
    by_contra hn
    have h := distance_formula (p i) (p j)
    change xyz (p i) = xyz (p j) at he
    rw [he,dist_self,zero_pow (by decide : 2 ≠ 0)] at h
    exact hd _ _ hn (by exact_mod_cast h.symm)
  · intro i j
    refine ⟨Equiv.addRight (j-i), ?_, by simp⟩
    intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    change dist (xyz (p (x+(j-i)))) (xyz (p (y+(j-i))))^2 = dist (xyz (p x)) (xyz (p y))^2
    rw [distance_formula, distance_formula, ht]

private lemma witnesses :
    (Function.Injective hexagon ∧ Transitive hexagon ∧ ThreeFound hexagon) ∧
    (Function.Injective prism ∧ Transitive prism ∧ ThreeFound prism) := by
  constructor
  · apply example_test flat <;> decide +kernel
  · apply example_test column <;> decide +kernel

/-- Each observation names just two inequivalent forms. Repeating this
in twelve cases does not assert that all possible forms were observed. -/
def TwelveCases (P : PointSet) : Prop :=
  ∃ report : Fin 12 → Fin 2 → V × V, ∀ n,
    (∀ a, (report n a).1 ≠ (report n a).2) ∧
    ¬ Same P (report n 0).1 (report n 0).2 (report n 1).1 (report n 1).2

private lemma reports {P : PointSet} (h : ThreeFound P) : TwoFound P ∧ TwelveCases P := by
  obtain ⟨i,j,k,l,_,_,hij,hkl,_,h₁,_,_⟩ := h
  refine ⟨⟨i,j,k,l,hij,hkl,h₁⟩, fun _ => ![(i,j),(k,l)], fun _ => ⟨?_, h₁⟩⟩
  intro a
  fin_cases a
  · exact hij
  · exact hkl

theorem conclusions :
    (∀ P : PointSet, ThreeFound P → ¬ Octahedron P) ∧
    (Function.Injective hexagon ∧ Transitive hexagon ∧ TwelveCases hexagon ∧
      ThreeFound hexagon ∧ ¬ Octahedron hexagon) ∧
    (∀ P : PointSet, Function.Injective P → TwoFound P) ∧
    (∀ P : PointSet, Function.Injective P → Transitive P → ExactlyTwo P → Octahedron P) ∧
    (Function.Injective prism ∧ Transitive prism ∧ TwoFound prism ∧ ThreeFound prism) := by
  obtain ⟨⟨hi,ht,hf⟩, pi',pt,pf⟩ := witnesses
  exact ⟨fun _ => notOct, ⟨hi,ht,(reports hf).2,hf,notOct hf⟩, twoFound, forceOct,
    pi',pt,(reports pf).1,pf⟩


end Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet2.Conclusions
