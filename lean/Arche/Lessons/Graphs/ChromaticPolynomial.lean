import Mathlib
import Arche.Lessons.Graphs.Basic

open SimpleGraph Finset
namespace Arche.Lessons.Graphs.ChromaticPolynomial
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)
def colours (q : ℕ) := univ.filter (fun c : V → Fin q => ∀ x y, G.Adj x y → c x ≠ c y)
def P (q : ℕ) := #(colours G q)
lemma proper {q} {c : V → Fin q} :
    c ∈ colours G q ↔ ∀ x y, G.Adj x y → c x ≠ c y := by simp [colours]

lemma emptyCount (h : G.edgeSet.ncard = 0) (q : ℕ) : P G q = q ^ Fintype.card V := by
  have no : ∀ x y, ¬ G.Adj x y := by
    intro x y a
    exact ((Set.ncard_pos (s := G.edgeSet) (Set.toFinite _)).mpr ⟨s(x,y),a⟩).ne' h
  simp [P,colours,no]

abbrev Rest (x : V) := ↥({x}ᶜ : Set V)
def merge (x y : V) (ne : y ≠ x) (v : V) : Rest x :=
  if h : v = x then ⟨y,ne⟩ else ⟨v,h⟩
omit [Fintype V] in
lemma fixed {x y : V} (ne : y ≠ x) (v : Rest x) : merge x y ne v = v := by
  have a : v.val ≠ x := v.property
  simp [merge,a]

lemma imageBound {W : Type} [Fintype W] (f : V → W) :
    (G.map f).edgeSet.ncard ≤ G.edgeSet.ncard := by
  apply le_trans _ (Set.ncard_image_le (s := G.edgeSet) (f := Sym2.map f))
  refine Set.ncard_le_ncard ?_
  rintro e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet,map_adj']
    rintro ⟨_,i,j,a,rfl,rfl⟩
    exact ⟨s(i,j),a,rfl⟩

lemma equalCount {x y : V} (ne : y ≠ x) (na : ¬G.Adj x y) (q : ℕ) :
    P (G.map (merge x y ne)) q = #{c ∈ colours G q | c x = c y} := by
  let f := merge x y ne
  have fx : f x = f y := by simp [f,merge,ne]
  have sep (u v) (a : G.Adj u v) : f u ≠ f v := by
    have b := a.ne
    have nb : ¬G.Adj y x := fun e => na e.symm
    intro e
    have eq := congrArg Subtype.val e
    unfold f merge at eq
    split_ifs at eq <;> simp only at eq <;> grind
  unfold P
  apply card_bij (fun c _ => c ∘ f)
  · intro c hc
    exact mem_filter.mpr ⟨(proper _).mpr fun i j a =>
      (proper _).mp hc _ _ (map_adj_apply' a (sep i j a)),congrArg c fx⟩
  · intro c _ d _ e
    funext v
    simpa [f,fixed] using congrFun e v.val
  · intro c hc
    obtain ⟨hc,eq⟩ := mem_filter.mp hc
    have back : (fun v : Rest x => c v.val) ∘ f = c := by
      funext i
      by_cases a : i = x <;> simp [f,merge,a,eq]
    refine ⟨fun v => c v.val,(proper _).mpr ?_,back⟩
    rintro _ _ ⟨_,i,j,a,rfl,rfl⟩
    change ((fun v : Rest x => c v.val) ∘ f) i ≠ ((fun v : Rest x => c v.val) ∘ f) j
    rw [back]
    exact (proper _).mp hc i j a

lemma deletion {x y : V} (a : G.Adj x y) :
    ∃ (H : SimpleGraph V) (K : SimpleGraph (Rest x)),
      H.edgeSet.ncard + 1 = G.edgeSet.ncard ∧ K.edgeSet.ncard ≤ H.edgeSet.ncard ∧
      ∀ q, P G q + P K q = P H q := by
  let H := G.deleteEdges {s(x,y)}
  have size : H.edgeSet.ncard + 1 = G.edgeSet.ncard := by
    rw [show H.edgeSet = G.edgeSet \ {s(x,y)} by simp [H,edgeSet_deleteEdges]]
    exact Set.ncard_sdiff_singleton_add_one (show s(x,y) ∈ G.edgeSet from a)
  refine ⟨H,H.map (merge x y a.ne.symm),size,imageBound H _,fun q => ?_⟩
  rw [equalCount H _ (by simp [H])]
  have diff : colours G q = (colours H q).filter (fun c => ¬c x = c y) := by
    ext c
    rw [mem_filter,proper,proper]
    constructor
    · exact fun h => ⟨fun i j e => h i j e.1,h x y a⟩
    rintro ⟨h,ne⟩ i j e
    by_cases b : s(i,j) = s(x,y)
    · rw [Sym2.eq_iff] at b
      grind
    exact h i j (by simp [H,e,b])
  unfold P
  rw [diff,add_comm,card_filter_add_card_filter_not]

def value (n : ℕ) (a : ℕ → ℕ) (q : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), (-1:ℤ)^i * a i * (q:ℤ)^(n-i)

lemma combine (n q : ℕ) (a b : ℕ → ℕ) :
    value (n+1) (fun i => a i + Nat.casesOn i 0 b) q =
      value (n+1) a q - value n b q := by
  unfold value
  rw [sum_range_succ',sum_range_succ' (fun i => (-1:ℤ)^i * a i * (q:ℤ)^(n+1-i))]
  simp only [Nat.cast_add,Nat.add_sub_add_right]
  rw [add_sub_right_comm,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [pow_succ]
  ring

/-- comb.graphs.chromatic-polynomial.proof (a), by edge induction. -/
theorem alternating : ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = G.edgeSet.ncard ∧
    ∀ q, (P G q : ℤ) = value (Fintype.card V) a q := by
  generalize he : G.edgeSet.ncard = m
  induction m using Nat.strong_induction_on generalizing V with
  | ind m ih =>
    by_cases hz : m = 0
    · subst m
      refine ⟨fun i => if i = 0 then 1 else 0,rfl,by simp [hz],fun q => ?_⟩
      rw [emptyCount G hz]
      simp [value]
    obtain ⟨e,he'⟩ := (Set.ncard_pos (s := G.edgeSet) (Set.toFinite _)).mp (show 0 < G.edgeSet.ncard by omega)
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨H,K,sz,le,recP⟩ := deletion G (show G.Adj x y from he')
      obtain ⟨a,a0,a1,ha⟩ := ih _ (by omega : H.edgeSet.ncard < m) H rfl
      obtain ⟨b,b0,_,hb⟩ := ih _ (by omega : K.edgeSet.ncard < m) K rfl
      refine ⟨fun i => a i + Nat.casesOn i 0 b,a0,?_,fun q => ?_⟩
      · change a 1 + b 0 = m
        omega
      have nv : Fintype.card V = Fintype.card (Rest x) + 1 := by
        have pos := Fintype.card_pos_iff.mpr ⟨x⟩
        rw [Fintype.card_compl_set,@Fintype.card_unique (↥({x} : Set V)) _ _]
        omega
      rw [nv,combine,← nv,← ha,← hb,eq_sub_iff_add_eq]
      exact_mod_cast recP q

set_option maxHeartbeats 600000 in
lemma leafCount (x : V) (leaf : G.degree x = 1) (q : ℕ) :
    P G q = P (G.induce {x}ᶜ) q * (q-1) := by
  obtain ⟨y,a,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
  let H := G.induce {x}ᶜ
  let z : Rest x := ⟨y,a.ne.symm⟩
  let res (c : V → Fin q) (i : Rest x) := c i.val
  have maps : ∀ c ∈ colours G q, res c ∈ colours H q :=
    fun c hc => (proper _).mpr fun i j e => (proper _).mp hc _ _ e
  have fiber (d) (hd : d ∈ colours H q) :
      #{c ∈ colours G q | res c = d} = q-1 := by
    have size : #((univ : Finset (Fin q)).erase (d z)) = q-1 := by simp
    rw [← size]
    apply card_bij (fun c _ => c x)
    · intro c hc
      have he : res c = d := (mem_filter.mp hc).2
      rw [← he]
      have ne : c x ≠ c y := (proper G).mp (mem_filter.mp hc).1 x y a
      exact mem_erase.mpr ⟨ne,mem_univ _⟩
    · intro c hc b hb e
      have eq := (mem_filter.mp hc).2.trans (mem_filter.mp hb).2.symm
      funext i
      by_cases h : i = x
      · subst i; exact e
      exact congrFun eq ⟨i,h⟩
    intro t ht
    let c (v : V) := if h : v = x then t else d ⟨v,h⟩
    have old (v : Rest x) : c v = d v := by
      have ne : v.val ≠ x := v.property
      simp [c,ne]
    have cx : c x = t := by simp [c]
    have fresh (i) (e : G.Adj x i) : c x ≠ c i := by
      rw [uniq i e,cx,show c y = d z from old z]
      exact (mem_erase.mp ht).1
    refine ⟨c,mem_filter.mpr ⟨(proper _).mpr ?_,funext old⟩,cx⟩
    intro i j e
    by_cases hi : i = x
    · subst i; exact fresh j e
    by_cases hj : j = x
    · subst j; exact (fresh i e.symm).symm
    rw [show c i = d ⟨i,hi⟩ from old ⟨i,hi⟩,show c j = d ⟨j,hj⟩ from old ⟨j,hj⟩]
    exact (proper _).mp hd _ _ e
  unfold P
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl fiber,sum_const,smul_eq_mul]

/-- comb.graphs.chromatic-polynomial.proof (b), extending across one leaf. -/
theorem tree (h : G.IsTree) (q : ℕ) :
    P G q = q * (q-1)^(Fintype.card V - 1) := by
  generalize he : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    have size := h.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card,he] at size
    by_cases one : n ≤ 1
    · rw [emptyCount G (by omega),he,show n = 1 by omega]
      simp
    have nt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,leaf⟩ := h.exists_vert_degree_one_of_nontrivial
    let H := G.induce {x}ᶜ
    have nv : Fintype.card (Rest x) = n-1 := by
      rw [Fintype.card_compl_set,@Fintype.card_unique (↥({x} : Set V)) _ _,he]
    have edges : H.edgeSet.ncard = G.edgeSet.ncard - 1 := by
      have e := G.card_edgeFinset_induce_compl_singleton x
      rw [card_edgeFinset_deleteIncidenceSet,leaf] at e
      simpa only [← Set.ncard_coe_finset,coe_edgeFinset] using e
    have ht : H.IsTree := by
      apply isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
      refine ⟨h.isAcyclic.induce _,?_⟩
      rw [Nat.card_eq_fintype_card,nv,edges]
      omega
    rw [leafCount G x leaf,ih (n-1) (by omega) H ht nv,mul_assoc,← pow_succ]
    congr 2
    omega
/-- comb.graphs.chromatic-polynomial.proof, the coefficients and tree evaluation. -/
theorem counts :
    (∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = G.edgeSet.ncard ∧
      ∀ q, (P G q : ℤ) = value (Fintype.card V) a q) ∧
    (G.IsTree → ∀ q, P G q = q * (q-1)^(Fintype.card V - 1)) :=
  ⟨alternating G,tree G⟩
end
end Arche.Lessons.Graphs.ChromaticPolynomial
