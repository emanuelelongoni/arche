import Mathlib

namespace Arche.Lessons.TableauxAndPaths.Tableaux
open YoungDiagram Finset
abbrev Y := YoungDiagram
abbrev sz (a : Y) := a.cells.card
def Edge (a b : Y) := a ≤ b ∧ sz b ≤ sz a + 1
def AddRow (a b : Y) (i : ℕ) := b.cells = insert (i,a.rowLen i) a.cells

variable {a b c d : Y} {i j : ℕ}
lemma monoSz (h : a ≤ b) : sz a ≤ sz b := card_le_card (cells_subset_iff.mpr h)
lemma eqSz (h : a ≤ b) (e : sz b ≤ sz a) : a = b :=
  YoungDiagram.ext (eq_of_subset_of_card_le (cells_subset_iff.mpr h) e)

lemma lenEq {u v : ℕ} (h : ∀ l, l < u ↔ l < v) : u = v := by
  have := h u
  have := h v
  omega

lemma addFacts (h : AddRow a b i) :
    a ≤ b ∧ sz b = sz a + 1 ∧ ∀ k, b.rowLen k = a.rowLen k + if k = i then 1 else 0 := by
  unfold AddRow at h
  refine ⟨cells_subset_iff.mp (h ▸ subset_insert _ _ : a.cells ⊆ b.cells), ?_, ?_⟩
  · rw [sz,h,card_insert_of_notMem]
    simp [mem_cells,mem_iff_lt_rowLen]
  · intro k
    apply lenEq
    intro l
    rw [← mem_iff_lt_rowLen, ← mem_cells,h,mem_insert,mem_cells,mem_iff_lt_rowLen]
    simp only [Prod.mk.injEq]
    split
    · subst k; omega
    · omega

lemma strictRow (h : Edge a b) (ne : a ≠ b) : ∃ k, AddRow a b k := by
  obtain ⟨⟨k,l⟩,hb,ha⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne h.1 ne)
  have hl := mem_iff_lt_rowLen.mp hb
  have he : a.rowLen k ≤ l := le_of_not_gt (mt mem_iff_lt_rowLen.mpr ha)
  refine ⟨k, Eq.symm (eq_of_subset_of_card_le (insert_subset ?_ (cells_subset_iff.mpr h.1)) ?_)⟩
  · exact mem_iff_lt_rowLen.mpr (he.trans_lt hl)
  · rw [card_insert_of_notMem]
    · exact h.2
    simp [mem_cells,mem_iff_lt_rowLen]

lemma grow (a : Y) (i : ℕ) (ok : ∀ k, k < i → a.rowLen i < a.rowLen k) :
    ∃ b, AddRow a b i := by
  refine ⟨⟨insert (i,a.rowLen i) a.cells, ?_⟩, rfl⟩
  rintro ⟨u,v⟩ ⟨k,l⟩ ⟨hk,hl⟩ h
  simp only [Finset.mem_coe,mem_insert,mem_cells,mem_iff_lt_rowLen,Prod.mk.injEq] at h ⊢
  change k ≤ u at hk
  change l ≤ v at hl
  rcases h with ⟨rfl,rfl⟩ | h
  · rcases hk.eq_or_lt with rfl | lt
    · omega
    · exact Or.inr (hl.trans_lt (ok k lt))
  · exact Or.inr (hl.trans_lt (h.trans_le (a.rowLen_anti _ _ hk)))

lemma shrink (a : Y) (i : ℕ) (ok : a.rowLen (i+1) < a.rowLen i) :
    ∃ b, AddRow b a i := by
  let p := (i,a.rowLen i - 1)
  have hp : p ∈ a.cells := mem_iff_lt_rowLen.mpr (by omega)
  have low : IsLowerSet (↑(a.cells.erase p) : Set (ℕ × ℕ)) := by
    rintro ⟨u,v⟩ ⟨k,l⟩ ⟨hk,hl⟩ h
    simp only [Finset.mem_coe,mem_erase,mem_cells,mem_iff_lt_rowLen,p] at h ⊢
    change k ≤ u at hk
    change l ≤ v at hl
    refine ⟨?_, hl.trans_lt (h.2.trans_le (a.rowLen_anti _ _ hk))⟩
    rintro ⟨rfl,rfl⟩
    rcases hk.eq_or_lt with rfl | lt
    · exact h.1 (Prod.ext rfl (show v = a.rowLen i - 1 by omega))
    · have : a.rowLen u ≤ a.rowLen (i+1) := a.rowLen_anti _ _ lt
      omega
  let b : Y := ⟨_,low⟩
  have len : b.rowLen i = a.rowLen i - 1 := by
    apply lenEq
    intro l
    rw [← mem_iff_lt_rowLen, ← mem_cells]
    change (i,l) ∈ a.cells.erase p ↔ _
    rw [mem_erase,mem_cells,mem_iff_lt_rowLen]
    simp [p]
    omega
  exact ⟨b, by unfold AddRow; rw [len]; exact (insert_erase hp).symm⟩


lemma byRows (h : ∀ k, a.rowLen k = b.rowLen k) : a = b := by
  apply SetLike.ext
  rintro ⟨k,l⟩
  simp [mem_iff_lt_rowLen,h]

lemma rowUnique (h : AddRow a b i) (g : AddRow a b j) : i = j := by
  by_contra ne
  have := (addFacts h).2.2 i
  have := (addFacts g).2.2 i
  simp [ne] at *
  omega

lemma prevUnique (h : AddRow a c i) (g : AddRow b c i) : a = b := by
  apply byRows
  intro k
  exact Nat.add_right_cancel (((addFacts h).2.2 k).symm.trans ((addFacts g).2.2 k))

lemma nextUnique (h : AddRow a b i) (g : AddRow a c i) : b = c :=
  YoungDiagram.ext (h.trans g.symm)

lemma valuation (b c : Y) : sz (b ⊔ c) + sz (b ⊓ c) = sz b + sz c :=
  card_union_add_card_inter _ _

lemma diamond (h : Edge a b) (g : Edge a c) (ne : b ≠ c) :
    a = b ⊓ c ∧ Edge b (b ⊔ c) ∧ Edge c (b ⊔ c) := by
  have l := le_inf h.1 g.1
  have u : sz (b ⊓ c) ≤ sz a := by
    by_contra! e
    exact ne ((eqSz inf_le_left (h.2.trans e)).symm.trans (eqSz inf_le_right (g.2.trans e)))
  have v := valuation b c
  have := monoSz l
  obtain ⟨_,hb⟩ := h
  obtain ⟨_,hc⟩ := g
  exact ⟨eqSz l u, ⟨le_sup_left,by omega⟩,le_sup_right,by omega⟩

lemma diamondRev (h : Edge b d) (g : Edge c d) (ne : b ≠ c) :
    d = b ⊔ c ∧ Edge (b ⊓ c) b ∧ Edge (b ⊓ c) c := by
  have l := sup_le h.1 g.1
  have u : sz d ≤ sz (b ⊔ c) := by
    by_contra! e
    exact ne ((eqSz le_sup_left (by have := h.2; omega)).trans
      (eqSz le_sup_right (by have := g.2; omega)).symm)
  have v := valuation b c
  have := monoSz l
  have hb := h.2
  have hc := g.2
  exact ⟨(eqSz l u).symm, ⟨inf_le_left,by omega⟩,inf_le_right,by omega⟩

inductive Cell : Y → Y → Y → Y → ℕ → Prop
| join {a b c d : Y} (ne : b ≠ c) (lo : a = b ⊓ c) (hi : d = b ⊔ c) : Cell a b c d 0
| bump {a b d : Y} {k : ℕ} (h : AddRow a b k) (g : AddRow b d (k+1)) : Cell a b b d 0
| idle (a : Y) : Cell a a a a 0
| mark {a d : Y} (h : AddRow a d 0) : Cell a a a d 1

lemma addEdge (h : AddRow a b i) : Edge a b := ⟨(addFacts h).1,(addFacts h).2.1.le⟩
lemma same (a : Y) : Edge a a := ⟨le_rfl,by omega⟩

lemma forward (h : Edge a b) (g : Edge a c) (m : ℕ) (hm : m ≤ 1)
    (free : m = 1 → a = b ∧ a = c) : ∃ d, Cell a b c d m ∧ Edge b d ∧ Edge c d := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · by_cases ne : b ≠ c
    · obtain ⟨e,q⟩ := diamond h g ne
      exact ⟨_,Cell.join ne e rfl,q⟩
    obtain rfl := not_ne_iff.mp ne
    by_cases e : a = b
    · subst b
      exact ⟨_,.idle _,same _,same _⟩
    obtain ⟨k,t⟩ := strictRow h e
    obtain ⟨d,r⟩ := grow b (k+1) (by
      intro l hl
      apply lt_of_lt_of_le _ (b.rowLen_anti l k (by omega))
      have u := (addFacts t).2.2 k
      have v := (addFacts t).2.2 (k+1)
      simp at u v
      have := a.rowLen_anti k (k+1) (by omega)
      omega)
    exact ⟨_,.bump t r,addEdge r,addEdge r⟩
  · have e : m = 1 := by omega
    obtain ⟨rfl,rfl⟩ := free e
    obtain ⟨d,r⟩ := grow a 0 (by omega)
    exact ⟨_,e.symm ▸ Cell.mark r,addEdge r,addEdge r⟩

lemma backward (h : Edge b d) (g : Edge c d) :
    ∃ a m, Cell a b c d m ∧ Edge a b ∧ Edge a c := by
  by_cases ne : b ≠ c
  · obtain ⟨e,q⟩ := diamondRev h g ne
    exact ⟨_,_,Cell.join ne rfl e,q⟩
  obtain rfl := not_ne_iff.mp ne
  by_cases e : b = d
  · subst d
    exact ⟨_,_,.idle _,same _,same _⟩
  obtain ⟨k,t⟩ := strictRow h e
  cases k with
  | zero => exact ⟨_,_,.mark t,same _,same _⟩
  | succ k =>
    have u := (addFacts t).2.2 k
    have v := (addFacts t).2.2 (k+1)
    simp at u v
    have := d.rowLen_anti k (k+1) (by omega)
    obtain ⟨a,r⟩ := shrink b k (by omega)
    exact ⟨_,_,.bump r t,addEdge r,addEdge r⟩


variable {m : ℕ}
lemma balance (h : Cell a b c d m) : sz d + sz a = sz b + sz c + m := by
  cases h with
  | join ne lo hi => rw [lo,hi]; exact valuation _ _
  | idle => rfl
  | bump t r => have := (addFacts t).2.1; have := (addFacts r).2.1; omega
  | mark t => have := (addFacts t).2.1; omega

lemma det {e : Y} (h : Cell a b c d m) (g : Cell a b c e m) : d = e := by
  cases h <;> cases g <;> try contradiction
  all_goals try grind only
  all_goals try
    rename_i k t r l u v
    obtain rfl := rowUnique t u
    exact nextUnique r v
  all_goals try exact nextUnique (by assumption) (by assumption)
  all_goals
    rename_i t r
    have := (addFacts t).2.1
    omega

lemma revDet {e : Y} {l : ℕ} (h : Cell a b c d m) (g : Cell e b c d l) :
    a = e ∧ m = l := by
  cases h <;> cases g <;> try contradiction
  all_goals try grind only
  all_goals try
    rename_i k t r l u v
    have := Nat.succ.inj (rowUnique r v)
    subst_vars
    exact ⟨prevUnique t u,rfl⟩
  all_goals try
    rename_i t r u
    have := rowUnique r u; omega
  all_goals try
      rename_i t k u v
      have := rowUnique t v
      omega
  all_goals
    rename_i r
    have := (addFacts r).2.1
    omega

abbrev Grid := ℕ → ℕ → Y
abbrev Marks := ℕ → ℕ → ℕ
def fill (x y : ℕ → Y) (step : ℕ → ℕ → Y → Y → Y → Y) : Grid :=
  Nat.rec y (fun i prev => Nat.rec (x (i+1)) (fun j b => step i j (prev j) b (prev (j+1))))

lemma gridInd {n : ℕ} (P : ℕ → ℕ → Prop) (x : ∀ i ≤ n, P i 0) (y : ∀ j ≤ n, P 0 j)
    (step : ∀ i < n, ∀ j < n, P i j → P (i+1) j → P i (j+1) → P (i+1) (j+1)) :
    ∀ i ≤ n, ∀ j ≤ n, P i j := by
  intro i hi
  induction i with
  | zero => exact y
  | succ i ih =>
    intro j hj
    induction j with
    | zero => exact x _ hi
    | succ j ihj => exact step i hi j hj (ih (by omega) j (by omega)) (ihj (by omega)) (ih (by omega) _ hj)

/-- Iteration of a reversible update on chains indexed by value cuts.
Horizontal edges compare successive prefixes, vertical edges successive cuts. -/
structure Process where
  rel : Y → Y → Y → Y → ℕ → Prop
  push : ∀ {a b c}, Edge a b → Edge a c → ∀ m : ℕ, m ≤ 1 →
    (m = 1 → a = b ∧ a = c) → ∃ d, rel a b c d m ∧ Edge b d ∧ Edge c d
  pop : ∀ {b c d}, Edge b d → Edge c d → ∃ a m, rel a b c d m ∧ Edge a b ∧ Edge a c
  size : ∀ {a b c d m}, rel a b c d m → sz d + sz a = sz b + sz c + m
  unique : ∀ {a b c d e m}, rel a b c d m → rel a b c e m → d = e
  reverse : ∀ {a b c d e m l}, rel a b c d m → rel e b c d l → a = e ∧ m = l

def growthRule : Process := ⟨Cell,forward,backward,balance,det,revDet⟩
variable (S : Process)

namespace Process
def Valid (n : ℕ) (M : Marks) (F : Grid) :=
  (∀ i ≤ n, F i 0 = ⊥) ∧ (∀ j ≤ n, F 0 j = ⊥) ∧
  ∀ i < n, ∀ j < n, S.rel (F i j) (F (i+1) j) (F i (j+1)) (F (i+1) (j+1)) (M i j)

end Process

def UnitSums (n : ℕ) (M : Marks) :=
  (∀ i < n, ∑ j ∈ range n, M i j = 1) ∧ (∀ j < n, ∑ i ∈ range n, M i j = 1)

namespace Process
lemma uniqueGrid {n : ℕ} {M : Marks} {F G : Grid} (h : Valid S n M F) (g : Valid S n M G) :
    ∀ i ≤ n, ∀ j ≤ n, F i j = G i j := by
  apply gridInd (fun i j => F i j = G i j)
  · intro i hi; rw [h.1 i hi,g.1 i hi]
  · intro j hj; rw [h.2.1 j hj,g.2.1 j hj]
  intro i hi j hj a b c
  have t := h.2.2 i hi j hj
  rw [a,b,c] at t
  exact S.unique t (g.2.2 i hi j hj)


end Process

variable {n : ℕ}
lemma sweep (x y : ℕ → Y) (zero : x 0 = y 0)
    (H V : ℕ → ℕ → Y → Y → Prop) (R : ℕ → ℕ → Y → Y → Y → Y → Prop)
    (hx : ∀ i < n, H i 0 (x i) (x (i+1))) (hy : ∀ j < n, V 0 j (y j) (y (j+1)))
    (step : ∀ i < n, ∀ j < n, ∀ a b c, H i j a b → V i j a c →
      ∃ d, R i j a b c d ∧ H i (j+1) c d ∧ V (i+1) j b d) :
    ∃ F : Grid, (∀ i, F i 0 = x i) ∧ (∀ j, F 0 j = y j) ∧
      (∀ i < n, ∀ j ≤ n, H i j (F i j) (F (i+1) j)) ∧
      (∀ i ≤ n, ∀ j < n, V i j (F i j) (F i (j+1))) ∧
      ∀ i < n, ∀ j < n, R i j (F i j) (F (i+1) j) (F i (j+1)) (F (i+1) (j+1)) := by
  choose! f hf using step
  let F := fill x y f
  have x0 : ∀ i, F i 0 = x i := by rintro (_|i); exact zero.symm; rfl
  have y0 : ∀ j, F 0 j = y j := fun _ => rfl
  let P := fun i j => (∀ k, i = k+1 → H k j (F k j) (F i j)) ∧
    (∀ l, j = l+1 → V i l (F i l) (F i j))
  have ok : ∀ i ≤ n, ∀ j ≤ n, P i j := by
    apply gridInd
    · intro i hi
      refine ⟨?_,by omega⟩
      rintro k rfl
      rw [x0,x0]
      exact hx k hi
    · intro j hj
      refine ⟨by omega,?_⟩
      rintro l rfl
      exact hy l hj
    intro i hi j hj _ b c
    have q := (hf i hi j hj _ _ _ (b.1 i rfl) (c.2 j rfl)).2
    exact ⟨fun k e => Nat.succ.inj e ▸ q.1,fun l e => Nat.succ.inj e ▸ q.2⟩
  have h := fun i (hi : i < n) j hj => (ok _ hi j hj).1 i rfl
  have v := fun i hi j (hj : j < n) => (ok i hi _ hj).2 j rfl
  exact ⟨F,x0,y0,h,v,fun i hi j hj =>
    (hf i hi j hj _ _ _ (h i hi j hj.le) (v i hi.le j hj)).1⟩

def Inc (k : ℕ) (a b : Y) := Edge a b ∧ sz b = sz a + k

lemma partialSum (f : ℕ → ℕ) (e : ∑ k ∈ range n, f k = 1) (hi : i < n) :
    (∑ k ∈ range i, f k) + f i ≤ 1 := by
  rw [← sum_range_succ]
  apply le_trans _ e.le
  exact sum_le_sum_of_subset (range_mono hi)

namespace Process
lemma buildGrid {M : Marks} (s : UnitSums n M) :
    ∃ F, Valid S n M F ∧ (∀ i < n, Inc 1 (F i n) (F (i+1) n)) ∧
      (∀ j < n, Inc 1 (F n j) (F n (j+1))) := by
  let H := fun i j => Inc (∑ k ∈ range j, M i k)
  let V := fun i j => Inc (∑ k ∈ range i, M k j)
  let R := fun i j a b c d => S.rel a b c d (M i j)
  have step : ∀ i < n, ∀ j < n, ∀ a b c, H i j a b → V i j a c →
      ∃ d, R i j a b c d ∧ H i (j+1) c d ∧ V (i+1) j b d := by
    rintro i hi j hj a b c ⟨h,u⟩ ⟨g,v⟩
    have p := partialSum _ (s.1 i hi) hj
    have q := partialSum _ (s.2 j hj) hi
    obtain ⟨d,t,r,l⟩ := S.push h g (M i j) (by omega)
      (fun _ => ⟨eqSz h.1 (by omega),eqSz g.1 (by omega)⟩)
    have := S.size t
    refine ⟨d,t,⟨l,?_⟩,r,?_⟩ <;> rw [sum_range_succ] <;> omega
  obtain ⟨F,x,y,h,v,t⟩ := sweep (fun _ => ⊥) (fun _ => ⊥) rfl H V R
    (fun _ _ => ⟨same _,by simp⟩) (fun _ _ => ⟨same _,by simp⟩) step
  exact ⟨F,⟨fun i _ => x i,fun j _ => y j,t⟩,
    fun i hi => by simpa only [H,s.1 i hi] using h i hi n le_rfl,
    fun j hj => by simpa only [V,s.2 j hj] using v n le_rfl j hj⟩


end Process

def Chain (n : ℕ) (x : ℕ → Y) := x 0 = ⊥ ∧ ∀ i < n, Inc 1 (x i) (x (i+1))

lemma telescope (x y : ℕ → Y) (f : ℕ → ℕ) (e : x 0 = y 0)
    (last : Inc 1 (x n) (y n))
    (h : ∀ j < n, sz (y (j+1)) + sz (x j) = sz (y j) + sz (x (j+1)) + f j) :
    ∑ j ∈ range n, f j = 1 := by
  have p : ∀ k ≤ n, sz (y k) = sz (x k) + ∑ j ∈ range k, f j := by
    intro k hk
    induction k with
    | zero => simp [e]
    | succ k ih =>
      rw [sum_range_succ]
      have := ih (by omega)
      have := h k hk
      omega
  exact Nat.add_left_cancel ((p n le_rfl).symm.trans last.2)

namespace Process
lemma backGrid {x y : ℕ → Y} (hx : Chain n x) (hy : Chain n y) (endEq : x n = y n) :
    ∃ M F, UnitSums n M ∧ Valid S n M F ∧ (∀ i ≤ n, F i n = x i) ∧ (∀ j ≤ n, F n j = y j) := by
  let E := fun (_ _ : ℕ) (a b : Y) => Edge b a
  let R := fun (_ _ : ℕ) (d c b a : Y) => ∃ m, S.rel a b c d m
  have rev : ∀ z, Chain n z → ∀ i < n, Edge (z (n-(i+1))) (z (n-i)) := by
    intro z hz i hi
    rw [show n-i = n-(i+1)+1 by omega]
    exact (hz.2 _ (by omega)).1
  obtain ⟨G,u,v,h,g,t⟩ := sweep (fun i => x (n-i)) (fun j => y (n-j)) endEq E E R
    (rev x hx) (rev y hy) (by
      intro i _ j _ d c b hc hb
      obtain ⟨a,m,r,l,q⟩ := S.pop hb hc
      exact ⟨a,⟨m,r⟩,l,q⟩)
  let F := fun i j => G (n-i) (n-j)
  have top : ∀ i ≤ n, F i n = x i := by
    intro i hi; simp [F,u,Nat.sub_sub_self hi]
  have right : ∀ j ≤ n, F n j = y j := by
    intro j hj; simp [F,v,Nat.sub_sub_self hj]
  have bot : ∀ i ≤ n, F i 0 = ⊥ := by
    intro i hi
    apply eq_bot_mono _ ((right 0 (by omega)).trans hy.1)
    change G (n-i) n ≤ G (n-n) n
    rw [Nat.sub_self]
    have dec : ∀ l ≤ n, G l n ≤ G 0 n := by
      intro l hl
      induction l with
      | zero => exact le_rfl
      | succ l il => exact (h l hl n le_rfl).1.trans (il (by omega))
    exact dec _ (by omega)
  have left : ∀ j ≤ n, F 0 j = ⊥ := by
    intro j hj
    have dec : ∀ l ≤ n, G n l ≤ G n 0 := by
      intro l hl
      induction l with
      | zero => exact le_rfl
      | succ l il => exact (g n le_rfl l hl).1.trans (il (by omega))
    apply eq_bot_mono _ ((top 0 (by omega)).trans hx.1)
    simp only [F,Nat.sub_zero,Nat.sub_self]
    exact dec _ (by omega)
  have cells : ∀ i < n, ∀ j < n, ∃ m,
      S.rel (F i j) (F (i+1) j) (F i (j+1)) (F (i+1) (j+1)) m := by
    intro i hi j hj
    unfold F
    rw [show n-i = n-(i+1)+1 by omega,show n-j = n-(j+1)+1 by omega]
    exact t _ (by omega) _ (by omega)
  choose! M hm using cells
  refine ⟨M,F,⟨?_,?_⟩,⟨bot,left,hm⟩,top,right⟩
  · intro i hi
    apply telescope (F i) (F (i+1)) _ ((bot i hi.le).trans (bot _ hi).symm)
    · rw [top i hi.le,top _ hi]; exact hx.2 i hi
    exact fun j hj => S.size (hm i hi j hj)
  · intro j hj
    apply telescope (fun i => F i j) (fun i => F i (j+1)) _ ((left j hj.le).trans (left _ hj).symm)
    · rw [right j hj.le,right _ hj]; exact hy.2 j hj
    intro i hi
    rw [add_comm (sz (F i (j+1)))]
    exact S.size (hm i hi j hj)



lemma reverseUnique {F G : Grid} {M N : Marks} (h : Valid S n M F) (g : Valid S n N G)
    (top : ∀ i ≤ n, F i n = G i n) (right : ∀ j ≤ n, F n j = G n j) :
    ∀ i < n, ∀ j < n, M i j = N i j := by
  have step : ∀ i < n, ∀ j < n, F i (j+1) = G i (j+1) → F (i+1) j = G (i+1) j →
      F (i+1) (j+1) = G (i+1) (j+1) → F i j = G i j ∧ M i j = N i j := by
    intro i hi j hj c b d
    have q := h.2.2 i hi j hj
    rw [c,b,d] at q
    exact S.reverse q (g.2.2 i hi j hj)
  have eq : ∀ i ≤ n, ∀ j ≤ n, F (n-i) (n-j) = G (n-i) (n-j) := by
    apply gridInd (fun i j => F (n-i) (n-j) = G (n-i) (n-j))
    · exact fun _ _ => top _ (by omega)
    · exact fun _ _ => right _ (by omega)
    intro i hi j hj d c b
    rw [show n-i = n-(i+1)+1 by omega] at d b
    rw [show n-j = n-(j+1)+1 by omega] at d c
    exact (step _ (by omega) _ (by omega) c b d).1
  have allEq : ∀ i ≤ n, ∀ j ≤ n, F i j = G i j := by
    intro i hi j hj
    simpa [Nat.sub_sub_self hi,Nat.sub_sub_self hj] using eq (n-i) (by omega) (n-j) (by omega)
  exact fun i hi j hj => (step i hi j hj (allEq i hi.le _ hj) (allEq _ hi j hj.le)
    (allEq _ hi _ hj)).2

end Process

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def marks (w : Perm n) (i j : ℕ) : ℕ :=
  if hi : i < n then if (w ⟨i,hi⟩).val = j then 1 else 0 else 0

lemma markOne (w : Perm n) (hi : i < n) : marks w i j = 1 ↔ (w ⟨i,hi⟩).val = j := by
  simp [marks,hi]

lemma transpose (w : Perm n) (hi : i < n) (hj : j < n) :
    marks w.symm i j = marks w j i := by
  have e : (w.symm ⟨i,hi⟩).val = j ↔ (w ⟨j,hj⟩).val = i := by
    change (w.symm ⟨i,hi⟩).val = (⟨j,hj⟩ : Fin n).val ↔
      (w ⟨j,hj⟩).val = (⟨i,hi⟩ : Fin n).val
    rw [Fin.val_inj,Fin.val_inj,Equiv.symm_apply_eq,eq_comm]
  simp [marks,hi,hj,e]

lemma units (w : Perm n) : UnitSums n (marks w) := by
  have rows : ∀ (v : Perm n) i, i < n → ∑ j ∈ range n, marks v i j = 1 := by
    intro v i hi
    simp [marks,hi,(v ⟨i,hi⟩).isLt]
  refine ⟨rows w,?_⟩
  intro j hj
  rw [← rows w.symm j hj]
  exact sum_congr rfl fun i hi => (transpose w hj (mem_range.mp hi)).symm


lemma single (f : ℕ → ℕ) (s : ∑ i ∈ range n, f i = 1) :
    ∃ k : Fin n, ∀ i < n, f i = if k.val = i then 1 else 0 := by
  obtain ⟨k,hk,h⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ range n, f i ≠ 0 by omega)
  have e := sum_erase_add (range n) f hk
  refine ⟨⟨k,mem_range.mp hk⟩,?_⟩
  intro i hi
  change f i = if k = i then 1 else 0
  split
  · subst i; omega
  · next ne =>
    have : f i ≤ ∑ j ∈ (range n).erase k, f j :=
      single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm ne,mem_range.mpr hi⟩)
    omega

lemma toPerm {M : Marks} (s : UnitSums n M) :
    ∃ w : Perm n, ∀ i < n, ∀ j < n, M i j = marks w i j := by
  have p := fun i : Fin n => single _ (s.1 i i.isLt)
  choose f hf using p
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨k,hk⟩ := single _ (s.2 (f j) (f j).isLt)
    have q (l : Fin n) (hl : f l = f j) : k = l := by
      have := hk l l.isLt
      rw [hf l _ (f j).isLt,hl,ite_eq_left rfl] at this
      split at this
      · exact Fin.ext (by assumption)
      · contradiction
    exact (q i e).symm.trans (q j rfl)
  let w := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨w,fun i hi j hj => ?_⟩
  rw [marks,dite_eq_left hi]
  exact hf ⟨i,hi⟩ j hj

lemma sizeChain {x : ℕ → Y} (h : Chain n x) : ∀ i ≤ n, sz (x i) = i := by
  intro i hi
  induction i with
  | zero => rw [h.1]; rfl
  | succ i ih => rw [(h.2 i hi).2,ih (by omega)]

abbrev Shape (n : ℕ) := {a : Y // sz a = n}
def Tab (a : Shape n) := {x : ℕ → Y // Chain n x ∧ ∀ i, n ≤ i → x i = a.val}
abbrev Pairs (n : ℕ) := Σ a : Shape n, Tab a × Tab a

lemma bounded (a : Y) (h : sz a ≤ n) : a.cells ⊆ range n ×ˢ range n := by
  rintro ⟨i,j⟩ hij
  have r : a.rowLen i ≤ n := by
    rw [rowLen_eq_card]; exact (card_le_card (filter_subset _ _)).trans h
  have c : a.colLen j ≤ n := by
    rw [colLen_eq_card]; exact (card_le_card (filter_subset _ _)).trans h
  exact mem_product.mpr ⟨mem_range.mpr ((mem_iff_lt_colLen.mp hij).trans_le c),
    mem_range.mpr ((mem_iff_lt_rowLen.mp hij).trans_le r)⟩

instance finiteShape : Finite (Shape n) := by
  apply Finite.of_injective (fun a : Shape n =>
    (⟨a.val.cells,mem_powerset.mpr (bounded _ a.property.le)⟩ : ↥(range n ×ˢ range n).powerset))
  exact fun _ _ e => Subtype.ext (YoungDiagram.ext (congrArg Subtype.val e))

instance finiteTab (a : Shape n) : Finite (Tab a) := by
  let f : Tab a → Fin (n+1) → ↥(range n ×ˢ range n).powerset := fun t i =>
    ⟨(t.val i).cells,mem_powerset.mpr (bounded _ ((sizeChain t.property.1 i (by omega)).le.trans
      (by omega)))⟩
  apply Finite.of_injective f
  intro t u e
  apply Subtype.ext
  funext i
  by_cases hi : i ≤ n
  · exact YoungDiagram.ext (congrArg Subtype.val (congrFun e ⟨i,by omega⟩))
  exact (t.property.2 i (by omega)).trans (u.property.2 i (by omega)).symm


def Boundary (F : Grid) (p : Pairs n) :=
  (∀ j ≤ n, F n j = p.2.1.val j) ∧ (∀ i ≤ n, F i n = p.2.2.val i)

namespace Process
def records (w : Perm n) (p : Pairs n) := ∃ F, Valid S n (marks w) F ∧ Boundary F p

end Process

def closeChain {a : Shape n} (x : ℕ → Y) (h : Chain n x) (e : x n = a.val) : Tab a :=
  ⟨fun i => x (min i n),⟨by simp [h.1],fun i hi => by
    simpa only [min_eq_left hi.le,min_eq_left (show i+1 ≤ n from hi)] using h.2 i hi⟩,
    fun i hi => by simpa only [min_eq_right hi] using e⟩

namespace Process
lemma existsPair (w : Perm n) : ∃ p, records S w p := by
  obtain ⟨F,h,x,y⟩ := buildGrid S (units w)
  have p : Chain n (F n) := ⟨h.1 n le_rfl,y⟩
  have q : Chain n (fun i => F i n) := ⟨h.2.1 n le_rfl,x⟩
  let a : Shape n := ⟨F n n,sizeChain p n le_rfl⟩
  exact ⟨⟨a,closeChain _ p rfl,closeChain _ q rfl⟩,F,h,
    fun j hj => congrArg (F n) (min_eq_left hj).symm,
    fun i hi => congrArg (fun k => F k n) (min_eq_left hi).symm⟩

end Process

lemma tabExt {a : Shape n} {t u : Tab a} (e : ∀ i ≤ n, t.val i = u.val i) : t = u := by
  apply Subtype.ext
  funext i
  rcases le_total i n with h|h
  · exact e i h
  exact (t.property.2 i h).trans (u.property.2 i h).symm

namespace Process
lemma pairUnique {w : Perm n} {p q : Pairs n} (h : records S w p) (g : records S w q) : p = q := by
  obtain ⟨F,h,r,t⟩ := h
  obtain ⟨G,g,s,u⟩ := g
  have eq := uniqueGrid S h g
  have e : ∀ i ≤ n, p.2.1.val i = q.2.1.val i :=
    fun i hi => (r i hi).symm.trans ((eq n le_rfl i hi).trans (s i hi))
  have l : ∀ i ≤ n, p.2.2.val i = q.2.2.val i :=
    fun i hi => (t i hi).symm.trans ((eq i hi n le_rfl).trans (u i hi))
  have a : p.1 = q.1 := Subtype.ext ((p.2.1.property.2 n le_rfl).symm.trans
    ((e n le_rfl).trans (q.2.1.property.2 n le_rfl)))
  cases p; cases q
  cases a
  exact congrArg (Sigma.mk _) (Prod.ext (tabExt e) (tabExt l))

noncomputable def pair (w : Perm n) := (existsPair S w).choose
lemma diagram (w : Perm n) : records S w (pair S w) := (existsPair S w).choose_spec

lemma onto : Function.Surjective (pair S (n := n)) := by
  intro p
  obtain ⟨M,F,s,h,x,y⟩ := backGrid S p.2.2.property.1 p.2.1.property.1
    ((p.2.2.property.2 n le_rfl).trans (p.2.1.property.2 n le_rfl).symm)
  obtain ⟨w,e⟩ := toPerm s
  refine ⟨w,pairUnique S (diagram S w) ⟨F,⟨h.1,h.2.1,?_⟩,y,x⟩⟩
  intro i hi j hj
  rw [← e i hi j hj]
  exact h.2.2 i hi j hj

lemma oneToOne : Function.Injective (pair S (n := n)) := by
  intro w v eq
  obtain ⟨F,h,r,t⟩ := diagram S w
  rw [eq] at r t
  obtain ⟨G,g,s,u⟩ := diagram S v
  have e := reverseUnique S h g (fun i hi => (t i hi).trans (u i hi).symm)
    (fun j hj => (r j hj).trans (s j hj).symm)
  ext i
  apply (markOne w i.isLt).mp
  rw [e i i.isLt _ (v i).isLt]
  exact (markOne v i.isLt).mpr rfl

noncomputable def correspondence (n : ℕ) : Perm n ≃ Pairs n :=
  Equiv.ofBijective (pair S) ⟨oneToOne S,onto S⟩

end Process

abbrev Valid := Process.Valid growthRule
abbrev records {n : ℕ} := @Process.records growthRule n
noncomputable abbrev pair {n : ℕ} := @Process.pair growthRule n
noncomputable abbrev correspondence := Process.correspondence growthRule
lemma diagram (w : Perm n) : records w (pair w) := growthRule.diagram w
lemma pairUnique {w : Perm n} {p q : Pairs n} (h : records w p) (g : records w q) : p = q :=
  growthRule.pairUnique h g
lemma oneToOne : Function.Injective (pair (n := n)) := growthRule.oneToOne
lemma onto : Function.Surjective (pair (n := n)) := growthRule.onto
lemma uniqueGrid {M : Marks} {F G : Grid} (h : Valid n M F) (g : Valid n M G) :
    ∀ i ≤ n, ∀ j ≤ n, F i j = G i j := growthRule.uniqueGrid h g

noncomputable instance shapeType (n : ℕ) : Fintype (Shape n) := Fintype.ofFinite _
noncomputable instance tabType (a : Shape n) : Fintype (Tab a) := Fintype.ofFinite _
noncomputable def f (a : Shape n) := Fintype.card (Tab a)

end Arche.Lessons.TableauxAndPaths.Tableaux

