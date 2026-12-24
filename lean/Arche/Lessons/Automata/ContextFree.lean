import Mathlib

namespace Arche.Lessons.Automata.ContextFree

variable {T V : Type}
abbrev Rules (T V : Type) := Finset (V × List (T ⊕ V))

-- An ordered forest, indexed by its roots, yield, node count and maximum
-- number of variables on a branch. An empty production still costs one node.
inductive Forest (G : Rules T V) : List (T ⊕ V) → List T → ℕ → ℕ → Prop where
  | nil : Forest G [] [] 0 0
  | term {a l w n h} : Forest G l w n h →
      Forest G (.inl a :: l) (a :: w) (n+1) h
  | node {X r l w z n m h k} : (X,r) ∈ G → Forest G r w n h → Forest G l z m k →
      Forest G (.inr X :: l) (w ++ z) (n+1+m) (max (h+1) k)

variable {G : Rules T V}

def Tree (G : Rules T V) (X : V) (w : List T) (n h : ℕ) :=
  ∃ r d e, (X,r) ∈ G ∧ Forest G r w d e ∧ n = d+1 ∧ h = e+1

def generates (G : Rules T V) (X : V) : Language T :=
  {w | ∃ n h, Tree G X w n h}

def CF (L : Language T) := ∃ (V : Type) (_ : Fintype V) (G : Rules T V) (S : V),
  generates G S = L

lemma bound {b : ℕ} (hb : 2 ≤ b) (br : ∀ p ∈ G, p.2.length ≤ b)
    {l w n h} (f : Forest G l w n h) : w.length ≤ l.length * b^h := by
  induction f with
  | nil => simp
  | @term a l w n h _ ih =>
    rw [List.length_cons,List.length_cons,Nat.succ_mul]
    have : 0 < b^h := by positivity
    omega
  | @node X r l w z n m h k mem _ _ ih it =>
    have hr : r.length ≤ b := br _ mem
    have left : w.length ≤ b^(max (h+1) k) := by
      apply le_trans (ih.trans (Nat.mul_le_mul_right _ hr))
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have right := it.trans (Nat.mul_le_mul_left l.length
      (Nat.pow_le_pow_right (n := b) (by omega) (le_max_right (h+1) k)))
    rw [List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add right left

structure Point (T V : Type) where
  X : V
  word : List T
  cost : ℕ

abbrev Valid (G : Rules T V) (p : Point T V) (h : ℕ) := Tree G p.X p.word p.cost h

-- A context with a single hole. The fixed nodes cost d.
def Frame (G : Rules T V) (w : List T) (n : ℕ)
    (P : List T → ℕ → Prop) (q : Point T V) :=
  ∃ u z d, w = u ++ q.word ++ z ∧ n = q.cost + d ∧
    ∀ x c h, Tree G q.X x c h → P (u ++ x ++ z) (c+d)

def Over (G : Rules T V) (p q : Point T V) :=
  Frame G p.word p.cost (fun w c => ∃ h, Tree G p.X w c h) q

lemma compose {p q r} (a : Over G p q) (b : Over G q r) : Over G p r := by
  obtain ⟨u,z,d,ew,en,f⟩ := a
  obtain ⟨v,y,e,eq,ec,g⟩ := b
  refine ⟨u ++ v,y ++ z,e+d,by simp [ew,eq],by omega,?_⟩
  intro x c h t
  obtain ⟨k,hk⟩ := g x c h t
  simpa [add_assoc] using f _ _ k hk

lemma deepest {l w n h} (f : Forest G l w n h) (pos : 0 < h) :
    ∃ q, Valid G q h ∧ Frame G w n (fun x c => ∃ k, Forest G l x c k) q := by
  induction f with
  | nil => omega
  | @term a l w n h _ ih =>
    obtain ⟨q,t,u,z,d,e,en,g⟩ := ih pos
    refine ⟨q,t,a::u,z,d+1,by simp [e],by omega,?_⟩
    intro x c k tx
    obtain ⟨j,hj⟩ := g _ _ k tx
    exact ⟨j,by simpa [add_assoc] using Forest.term (a := a) hj⟩
  | @node X r l w z n m h k mem fw fz _ ih =>
    by_cases le : k ≤ h+1
    · rw [max_eq_left le]
      refine ⟨⟨X,w,n+1⟩,⟨r,n,h,mem,fw,rfl,rfl⟩,[],z,m,rfl,rfl,?_⟩
      rintro x c j ⟨s,a,b,hs,fx,rfl,rfl⟩
      exact ⟨_,.node hs fx fz⟩
    rw [max_eq_right (by omega : h+1 ≤ k)]
    obtain ⟨q,t,u,y,d,e,en,g⟩ := ih (by omega)
    refine ⟨q,t,w ++ u,y,n+1+d,by simp [e],by omega,?_⟩
    intro x c j tx
    obtain ⟨i,hi⟩ := g _ _ j tx
    refine ⟨max (h+1) i,?_⟩
    simpa [add_assoc,add_left_comm,add_comm] using Forest.node mem fw hi

lemma child {p h} (t : Valid G p (h+1)) (pos : 0 < h) :
    ∃ q, Valid G q h ∧ Over G p q ∧ q.cost < p.cost := by
  obtain ⟨r,n,k,mem,f,en,eh⟩ := t
  obtain rfl : h = k := by omega
  obtain ⟨q,t,u,z,d,e,ec,g⟩ := deepest f pos
  refine ⟨q,t,⟨u,z,d+1,e,by omega,?_⟩,by omega⟩
  intro x c j tx
  obtain ⟨i,hi⟩ := g _ _ j tx
  exact ⟨i+1,r,c+d,i,mem,hi,by omega,rfl⟩

lemma path {p h} (t : Valid G p (h+1)) :
    ∃ f : ℕ → Point T V, f h = p ∧ (∀ i ≤ h, Valid G (f i) (i+1)) ∧
      ∀ i j, i < j → j ≤ h → Over G (f j) (f i) ∧ (f i).cost < (f j).cost := by
  induction h generalizing p with
  | zero =>
    refine ⟨fun _ => p,rfl,?_,by intros; omega⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact t
  | succ h ih =>
    obtain ⟨q,tq,ctx,lt⟩ := child t (by omega)
    obtain ⟨f,rfl,v,o⟩ := ih tq
    refine ⟨fun i => if i ≤ h then f i else p,by simp,?_,?_⟩
    · intro i hi
      dsimp only; split
      · exact v i ‹_›
      · obtain rfl : i = h+1 := by omega
        exact t
    intro i j ij hj
    simp only [ite_eq_left (show i ≤ h by omega)]
    split
    · exact o i j ij ‹_›
    by_cases e : i = h
    · subst i; exact ⟨ctx,lt⟩
    obtain ⟨a,b⟩ := o i h (by omega) le_rfl
    exact ⟨compose ctx a,b.trans lt⟩


lemma size {b : ℕ} (hb : 2 ≤ b) (br : ∀ p ∈ G, p.2.length ≤ b)
    {X w n h} (t : Tree G X w n h) : w.length ≤ b^h := by
  obtain ⟨r,d,e,mem,f,rfl,rfl⟩ := t
  rw [pow_succ']
  exact (bound hb br f).trans (Nat.mul_le_mul_right _ (br _ mem))

def copies (w : List T) (k : ℕ) := (List.replicate k w).flatten

def Pumps (L : Language T) (n : ℕ) :=
  ∀ w ∈ L, n ≤ w.length → ∃ u v x y z : List T,
    w = u ++ v ++ x ++ y ++ z ∧ (v ++ x ++ y).length ≤ n ∧ v ++ y ≠ [] ∧
    ∀ k, u ++ copies v k ++ x ++ copies y k ++ z ∈ L

/-- logic.automata.context-free-pumping.proof -/
theorem pumping {L : Language T} (cf : CF L) : ∃ n ≥ 1, Pumps L n := by
  classical
  obtain ⟨V,hV,G,S,rfl⟩ := cf
  let m := Fintype.card V
  let b := max 2 (G.sup fun p => p.2.length)
  have hb : 2 ≤ b := le_max_left _ _
  have br : ∀ p ∈ G, p.2.length ≤ b := fun p hp =>
    (Finset.le_sup (f := fun p : V × List (T ⊕ V) => p.2.length) hp).trans (le_max_right _ _)
  refine ⟨b^(m+1),by exact Nat.one_le_pow _ _ (by omega),?_⟩
  intro w hw long
  change ∃ n h, Tree G S w n h at hw
  obtain ⟨h,t⟩ := Nat.find_spec hw
  have large : m < h := by
    by_contra! le
    have := long.trans ((size hb br t).trans (Nat.pow_le_pow_right (by omega) le))
    exact (Nat.pow_lt_pow_right (by omega : 1 < b) (Nat.lt_succ_self m)).not_ge this
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  rw [hl] at t
  let root : Point T V := ⟨S,w,Nat.find hw⟩
  obtain ⟨f,top,valid,chain⟩ := path (p := root) t
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (m+1) => (f i.val).X) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self m)
  have pair : ∃ i j : ℕ, i < j ∧ j ≤ m ∧ (f i).X = (f j).X := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨i,j,a,by omega,eq⟩
    · exact ⟨j,i,a,by omega,eq.symm⟩
  obtain ⟨i,j,ij,jm,same⟩ := pair
  have outer : Over G root (f j) := by
    rw [← top]
    by_cases e : j = l
    · subst j
      exact ⟨[],[],0,by simp,rfl,fun x c k a => ⟨k,by simpa using a⟩⟩
    exact (chain j l (by omega) le_rfl).1
  obtain ⟨u,z,d,ew,en,put⟩ := outer
  change w = u ++ (f j).word ++ z at ew
  change Nat.find hw = (f j).cost + d at en
  obtain ⟨⟨v,y,e,mid,_,wrap⟩,smaller⟩ := chain i j ij (by omega)
  let x := (f i).word
  have iterate (k : ℕ) : ∃ c a, Tree G (f j).X (copies v k ++ x ++ copies y k) c a := by
    induction k with
    | zero =>
      rw [← same]
      exact ⟨_,i+1,by simpa [copies,x] using valid i (by omega)⟩
    | succ k ih =>
      obtain ⟨c,a,ta⟩ := ih
      rw [← same] at ta
      obtain ⟨b,tb⟩ := wrap _ _ a ta
      have right : copies y (k+1) = copies y k ++ y := by
        simp [copies,List.replicate_add]
      refine ⟨c+e,b,?_⟩
      rw [right]
      simpa [copies,List.replicate_succ] using tb
  have all (k : ℕ) : u ++ copies v k ++ x ++ copies y k ++ z ∈ generates G S := by
    obtain ⟨c,a,ta⟩ := iterate k
    obtain ⟨b,tb⟩ := put _ _ a ta
    exact ⟨c+d,b,by simpa [root] using tb⟩
  refine ⟨u,v,x,y,z,by simp [ew,mid,x],?_,?_,all⟩
  · unfold x
    rw [← mid]
    exact (size hb br (valid j (by omega))).trans (Nat.pow_le_pow_right (by omega) (by omega))
  intro empty
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
  have tx := valid i (by omega)
  unfold Valid at tx
  rw [same] at tx
  obtain ⟨k,tk⟩ := put _ _ _ tx
  have short : ∃ h, Tree G S w ((f i).cost+d) h := by
    rw [ew,mid]
    exact ⟨k,by simpa [root] using tk⟩
  have := Nat.find_min' hw short
  omega


-- The two grammars share S → X₀ X₁ and Xᵢ → ε | aᵢ Xᵢ rᵢ.
abbrev A := Fin 3
abbrev W := List A
abbrev N := Option Bool
abbrev sym (i : Bool) : A ⊕ N := .inr (some i)
variable (a : Bool → A) (r : Bool → W)

def rhs (i : Bool) : List (A ⊕ N) :=
  .inl (a i) :: sym i :: (r i).map Sum.inl

def grammar : Rules A N :=
  {(none,[sym false,sym true])} ∪
  Finset.univ.image (fun i => (some i, [])) ∪
  Finset.univ.image (fun i => (some i, rhs a r i))

lemma rule (i : Bool) (l : List (A ⊕ N)) :
    (some i,l) ∈ grammar a r ↔ l = [] ∨ l = rhs a r i := by
  cases i <;> simp [grammar]; tauto

def loop (i : Bool) : ℕ → W
  | 0 => []
  | k+1 => a i :: (loop i k ++ r i)

lemma terminals {G : Rules A N} (s : W) :
    ∃ c h, Forest G (s.map Sum.inl) s c h := by
  induction s with
  | nil => exact ⟨_,_,.nil⟩
  | cons b s ih =>
    obtain ⟨_,_,t⟩ := ih
    exact ⟨_,_,.term t⟩

lemma onlyTerm {G : Rules A N} {s w : W} {c h}
    (t : Forest G (s.map Sum.inl) w c h) : w = s := by
  induction s generalizing w c h with
  | nil => cases t; rfl
  | cons b s ih => cases t with | term f => rw [ih f]

lemma buildLoop (i : Bool) (k : ℕ) :
    loop a r i k ∈ generates (grammar a r) (some i) := by
  induction k with
  | zero => exact ⟨1,1,[],0,0,(rule a r i _).mpr (.inl rfl),.nil,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨_,_,s,c,h,mem,t,_,_⟩ := ih
    obtain ⟨d,l,f⟩ := terminals (G := grammar a r) (r i)
    have g : Forest (grammar a r) (rhs a r i) (loop a r i (k+1)) (c+1+d+1)
        (max (h+1) l) := .term (.node mem t f)
    exact ⟨_,_,_,_,_,(rule a r i _).mpr (.inr rfl),g,rfl,rfl⟩

lemma readLoop (i : Bool) {w c h} (t : Tree (grammar a r) (some i) w c h) :
    ∃ k, w = loop a r i k := by
  induction c using Nat.strong_induction_on generalizing w h with
  | ind c ih =>
    obtain ⟨s,n,j,mem,f,rfl,rfl⟩ := t
    rcases (rule a r i s).mp mem with rfl|rfl
    · cases f; exact ⟨0,rfl⟩
    unfold rhs at f
    cases f with
    | term g =>
      cases g with
      | @node _ s _ w z d m l _ e fw fz =>
        obtain ⟨k,rfl⟩ := ih (d+1) (by omega) (h := l+1) ⟨s,d,l,e,fw,rfl,rfl⟩
        rw [onlyTerm fz]
        exact ⟨k+1,rfl⟩

lemma pairCF : CF {w | ∃ i j, w = loop a r false i ++ loop a r true j} := by
  refine ⟨N,inferInstance,grammar a r,none,?_⟩
  ext w
  constructor
  · rintro ⟨_,_,s,n,h,mem,f,_,_⟩
    simp [grammar] at mem
    subst s
    cases f with
    | @node _ s _ x _ d _ l _ e fx tail =>
      cases tail with
      | @node _ t _ y _ m _ b _ g fy emptyForest =>
        cases emptyForest
        obtain ⟨i,rfl⟩ := readLoop a r false (c := d+1) (h := l+1) ⟨s,d,l,e,fx,rfl,rfl⟩
        obtain ⟨j,rfl⟩ := readLoop a r true (c := m+1) (h := b+1) ⟨t,m,b,g,fy,rfl,rfl⟩
        exact ⟨i,j,by simp⟩
  · rintro ⟨i,j,rfl⟩
    obtain ⟨_,_,s,_,_,e,f,_,_⟩ := buildLoop a r false i
    obtain ⟨_,_,t,_,_,g,h,_,_⟩ := buildLoop a r true j
    have d := Forest.node e f (Forest.node g h .nil)
    rw [List.append_nil] at d
    exact ⟨_,_,[sym false,sym true],_,_,by simp [grammar,sym],d,rfl,rfl⟩


def block (i j k : ℕ) : W :=
  List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2

def K : Language A := {w | ∃ i j, w = block i i j}
def L : Language A := {w | ∃ i j, w = block i j j}
def triple : Language A := {w | ∃ i, w = block i i i}

lemma loopPair (i : Bool) (x y : A) (hx : a i = x) (hy : r i = [y]) (n : ℕ) :
    loop a r i n = List.replicate n x ++ List.replicate n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,hx,hy,List.replicate_succ,List.replicate_succ' (a := y)]
    simp

lemma loopSingle (i : Bool) (x : A) (hx : a i = x) (hy : r i = []) (n : ℕ) :
    loop a r i n = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loop,ih,hx,hy,List.replicate_succ]

lemma both : CF K ∧ CF L := by
  constructor
  · let f : Bool → A := fun b => if b then 2 else 0
    let g : Bool → W := fun b => if b then [] else [1]
    have h := pairCF f g
    simp only [loopPair f g false 0 1 rfl rfl,loopSingle f g true 2 rfl rfl] at h
    exact h
  · let f : Bool → A := fun b => if b then 1 else 0
    let g : Bool → W := fun b => if b then [2] else []
    have h := pairCF f g
    simp only [loopSingle f g false 0 rfl rfl,loopPair f g true 1 2 rfl rfl] at h
    simpa only [L,block,List.append_assoc] using h

lemma intersection : K ⊓ L = triple := by
  ext w
  constructor
  · rintro ⟨⟨i,j,rfl⟩,k,l,e⟩
    have b := congrArg (List.count (1:A)) e
    have c := congrArg (List.count (2:A)) e
    norm_num [block,List.count_replicate] at b c
    exact ⟨i,by rw [show j = i by omega]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,i,rfl⟩,i,i,rfl⟩

lemma window {u t z : W} {n : ℕ} (e : block n n n = u ++ t ++ z) (le : t.length ≤ n) :
    (0:A) ∉ t ∨ (2:A) ∉ t := by
  unfold block at e
  by_cases h : n ≤ u.length
  · left
    have d := congrArg (List.drop n) e
    simp only [List.append_assoc,List.drop_append,List.length_replicate,
      Nat.sub_zero,Nat.zero_sub,Nat.sub_self,List.drop_zero,List.drop_replicate,List.replicate_zero,List.nil_append,
      Nat.sub_eq_zero_of_le h] at d
    intro ht
    have bad : (0:A) ∈ List.replicate n 1 ++ List.replicate n 2 := by
      rw [d]; simp [ht]
    norm_num at bad
  right
  have d := congrArg (List.take (u ++ t).length) e
  rw [List.take_left,List.take_append_of_le_length (by simp; omega)] at d
  intro ht
  have mem : (2:A) ∈ List.replicate n 0 ++ List.replicate n 1 := by
    apply (List.take_sublist (u ++ t).length _).subset
    rw [d]; simp [ht]
  norm_num at mem

/-- logic.automata.false-intersection.witness -/
theorem witness : CF K ∧ CF L ∧ K ⊓ L = triple ∧ ¬ CF (K ⊓ L) := by
  refine ⟨both.1,both.2,intersection,?_⟩
  rw [intersection]
  intro cf
  obtain ⟨n,_,pump⟩ := pumping cf
  obtain ⟨u,v,x,y,z,e,le,ne,all⟩ := pump (block n n n) ⟨n,rfl⟩ (by simp [block])
  have short := List.length_pos_of_ne_nil ne
  have len := congrArg List.length e
  obtain ⟨k,ek⟩ := all 0
  simp [copies] at ek
  have lk := congrArg List.length ek
  simp [block] at short len lk
  have win := window (n := n) (t := v ++ x ++ y) (u := u) (z := z) (by simpa [List.append_assoc] using e) le
  rcases win with h|h
  · simp at h
    have c := congrArg (List.count (0:A)) e
    have d := congrArg (List.count (0:A)) ek
    norm_num [block,List.count_replicate,List.count_eq_zero.mpr h.1,
      List.count_eq_zero.mpr h.2.2] at c d
    omega
  · simp at h
    have c := congrArg (List.count (2:A)) e
    have d := congrArg (List.count (2:A)) ek
    norm_num [block,List.count_replicate,List.count_eq_zero.mpr h.1,
      List.count_eq_zero.mpr h.2.2] at c d
    omega


-- The positive comparison in the witness. Label each variable by the
-- initial and final states of the run on its yield.
section Product
variable {Q : Type} (M : DFA T Q)
abbrev Label (V Q : Type) := Option (Q × V × Q)

inductive Mark : Q → List (T ⊕ V) → List (T ⊕ Label V Q) → Q → Prop where
  | nil (p) : Mark p [] [] p
  | term {p a l s q} : Mark (M.step p a) l s q → Mark p (.inl a :: l) (.inl a :: s) q
  | node {p X r l s q} : Mark r l s q →
      Mark p (.inr X :: l) (.inr (some (p,X,r)) :: s) q

def allowed (G : Rules T V) (S : V) : Label V Q → List (T ⊕ Label V Q) → Prop
  | none,s => ∃ q ∈ M.accept, s = [.inr (some (M.start,S,q))]
  | some (p,X,q),s => ∃ l, (X,l) ∈ G ∧ Mark M p l s q

lemma finiteRules [Fintype V] [Fintype Q] [Fintype T] (G : Rules T V) (S : V) :
    ∃ H : Rules T (Label V Q), ∀ X s, (X,s) ∈ H ↔ allowed M G S X s := by
  classical
  let d := 1 + G.sup (fun p => p.2.length)
  let B := T ⊕ Label V Q
  have fin : {s : List B | s.length ≤ d}.Finite := by
    have single (n : ℕ) : {s : List B | s.length = n}.Finite := by
      let := Fintype.ofEquiv (Fin n → B) (Equiv.vectorEquivFin B n).symm
      exact (Set.finite_range (fun v : List.Vector B n => v.val)).subset
        (fun s hs => ⟨⟨s,hs⟩,rfl⟩)
    exact ((Finset.range (d+1)).finite_toSet.biUnion (fun n _ => single n)).subset
      (fun s hs => Set.mem_iUnion₂.mpr ⟨s.length,Finset.mem_range.mpr (Nat.lt_succ_of_le hs),rfl⟩)
  have f : {p : Label V Q × List B | allowed M G S p.1 p.2}.Finite := by
    apply (Set.finite_univ.prod fin).subset
    rintro ⟨_|⟨p,X,q⟩,s⟩ h
    · obtain ⟨q,_,rfl⟩ := h
      exact ⟨trivial,by change 1 ≤ d; unfold d; omega⟩
    obtain ⟨l,mem,t⟩ := h
    have lengthEq {p q : Q} {l : List (T ⊕ V)} {s : List (T ⊕ Label V Q)}
        (a : Mark M p l s q) : s.length = l.length := by
      induction a <;> simp_all
    have e : s.length = l.length := lengthEq t
    have le : l.length ≤ G.sup (fun p => p.2.length) :=
      Finset.le_sup (f := fun p : V × List (T ⊕ V) => p.2.length) mem
    exact ⟨trivial,by change s.length ≤ d; rw [e]; exact le.trans (Nat.le_add_left _ _)⟩
  exact ⟨f.toFinset,fun _ _ => f.mem_toFinset⟩

variable {M} {S : V} {H : Rules T (Label V Q)}
    (rules : ∀ X s, (X,s) ∈ H ↔ allowed M G S X s)
include rules

lemma decorate {l w c h} (f : Forest G l w c h) (p : Q) :
    ∃ s, Mark M p l s (M.evalFrom p w) ∧ Forest H s w c h := by
  induction f generalizing p with
  | nil => exact ⟨[],.nil _,.nil⟩
  | @term a _ _ _ _ _ ih =>
    obtain ⟨_,m,t⟩ := ih (M.step p a)
    exact ⟨_,.term m,.term t⟩
  | @node X l _ w z _ _ _ _ mem _ _ ih it =>
    obtain ⟨s,m,t⟩ := ih p
    obtain ⟨r,n,u⟩ := it (M.evalFrom p w)
    rw [DFA.evalFrom_of_append]
    exact ⟨_,.node n,.node ((rules (some (p,X,M.evalFrom p w)) s).mpr ⟨l,mem,m⟩) t u⟩

lemma erase {s w c h} (f : Forest H s w c h) {p l q} (m : Mark M p l s q) :
    Forest G l w c h ∧ M.evalFrom p w = q := by
  induction f generalizing p l q with
  | nil => cases m; exact ⟨.nil,rfl⟩
  | term _ ih =>
    cases m with
    | term t =>
      obtain ⟨f,e⟩ := ih t
      exact ⟨.term f,e⟩
  | node mem _ _ ih it =>
    cases m with
    | node t =>
      obtain ⟨_,a,b⟩ := (rules _ _).mp mem
      obtain ⟨f,e⟩ := ih b
      obtain ⟨g,d⟩ := it t
      exact ⟨.node a f g,by rw [DFA.evalFrom_of_append,e,d]⟩

omit rules in
/-- logic.automata.false-intersection.witness, the closing comparison. -/
theorem regularIntersection [Fintype T] {C R : Language T}
    (cf : CF C) (reg : R.IsRegular) : CF (C ⊓ R) := by
  obtain ⟨V,v,G,S,rfl⟩ := cf
  obtain ⟨Q,q,M,rfl⟩ := reg
  obtain ⟨H,h⟩ := finiteRules M G S
  refine ⟨Label V Q,inferInstance,H,none,?_⟩
  ext w
  constructor
  · rintro ⟨_,_,s,_,_,mem,t,_,_⟩
    obtain ⟨r,acc,rfl⟩ := (h none s).mp mem
    cases t with
    | @node _ s _ w _ c _ j _ mem f z =>
      cases z
      obtain ⟨l,a,b⟩ := (h _ _).mp mem
      obtain ⟨g,e⟩ := erase h f b
      rw [List.append_nil]
      exact ⟨⟨c+1,j+1,l,c,j,a,g,rfl,rfl⟩,by change M.evalFrom M.start w ∈ M.accept; rw [e]; exact acc⟩
  · rintro ⟨⟨_,_,l,_,_,mem,f,_,_⟩,acc⟩
    obtain ⟨s,m,t⟩ := decorate h f M.start
    have a := (h (some (M.start,S,M.eval w)) s).mpr ⟨l,mem,m⟩
    have g := Forest.node a t .nil
    rw [List.append_nil] at g
    exact ⟨_,_,_,_,_,(h none _).mpr ⟨M.eval w,acc,rfl⟩,g,rfl,rfl⟩

end Product

end Arche.Lessons.Automata.ContextFree
