import Mathlib

namespace Arche.Lessons.Colourings.Brooks

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] {D : ℕ}

def good (s : Finset V) (f : V → Fin D) :=
  ∀ x ∉ s, ∀ y ∉ s, G.Adj x y → f x ≠ f y

/-- comb.chromatic.brooks.proof, greedy argument of steps 1, 3 and 4.
The rank decreases towards the last vertex. Two already coloured
neighbours of the same colour can substitute for a later neighbour. -/
theorem finish (deg : ∀ x, G.degree x ≤ D) (rank : V → ℕ)
    (s : Finset V) (f : V → Fin D) (hf : good G s f)
    (order : ∀ x ∈ s, G.degree x < D ∨
      (∃ y ∈ s, G.Adj x y ∧ rank y < rank x) ∨
      ∃ a ∉ s, ∃ b ∉ s, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ f a = f b) :
    ∃ g : V → Fin D, ∀ x y, G.Adj x y → g x ≠ g y := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨f, fun x y => hf x (by simp) y (by simp)⟩
    obtain ⟨x, hx, first⟩ := exists_max_image s rank hs
    let N := G.neighborFinset x
    have size : N.card ≤ D := by simpa [N] using deg x
    have few : ((N \ s).image f).card < D := by
      rcases order x hx with low | ⟨y,hy,xy,_⟩ | ⟨a,ha,b,hb,ab,xa,xb,e⟩
      · exact lt_of_le_of_lt (card_image_le.trans (card_le_card sdiff_subset))
          (by simpa [N] using low)
      · have sub : N \ s ⊆ N.erase y := by
          intro z hz
          obtain ⟨hz, out⟩ := mem_sdiff.mp hz
          exact mem_erase.mpr ⟨fun h => out (h.symm ▸ hy), hz⟩
        exact lt_of_le_of_lt (card_image_le.trans (card_le_card sub))
          (lt_of_lt_of_le (card_erase_lt_of_mem (by simpa [N] using xy : y ∈ N)) size)
      · have strict : ((N \ s).image f).card < (N \ s).card := by
          refine lt_of_le_of_ne card_image_le (fun eq => ?_)
          have inj := card_image_iff.mp eq
          exact ab (inj (show a ∈ N \ s by simp [N,xa,ha])
            (show b ∈ N \ s by simp [N,xb,hb]) e)
        exact strict.trans_le ((card_le_card sdiff_subset).trans size)
    obtain ⟨c, _, free⟩ := exists_mem_notMem_of_card_lt_card
      (show ((N \ s).image f).card < (univ : Finset (Fin D)).card by simpa using few)
    let g := Function.update f x c
    have old (y) (hy : y ∉ s) : g y = f y :=
      Function.update_of_ne (show y ≠ x from fun h => hy (h.symm ▸ hx)) _ _
    have safe (y) (hy : y ∉ s) (xy : G.Adj x y) : g x ≠ g y := by
      rw [old y hy, show g x = c by simp [g]]
      exact fun h => free (mem_image.mpr ⟨y, by simp [N,xy,hy], h.symm⟩)
    apply ih (s.erase x) (erase_ssubset hx) g
    · intro a ha b hb ab
      simp only [mem_erase, not_and] at ha hb
      by_cases ax : a = x
      · subst a
        exact safe b (hb ab.ne.symm) ab
      by_cases bx : b = x
      · subst b
        exact (safe a (ha ax) ab.symm).symm
      rw [old a (ha ax), old b (hb bx)]
      exact hf a (ha ax) b (hb bx) ab
    · intro z hz
      have zs := mem_of_mem_erase hz
      rcases order z zs with low | ⟨y,hy,zy,lt⟩ | ⟨a,ha,b,hb,ab,za,zb,e⟩
      · exact Or.inl low
      · have ne : y ≠ x := fun h => (not_lt_of_ge (first z zs)) (h ▸ lt)
        exact Or.inr (Or.inl ⟨y,mem_erase.mpr ⟨ne,hy⟩,zy,lt⟩)
      · exact Or.inr (Or.inr ⟨a, by simp [ha], b, by simp [hb], ab, za, zb,
          (old a ha).trans (e.trans (old b hb).symm)⟩)

/-- comb.chromatic.brooks.proof, step 1. -/
theorem lowDegree (conn : G.Connected) (deg : ∀ x, G.degree x ≤ D)
    (x : V) (low : G.degree x < D) :
    ∃ g : V → Fin D, ∀ a b, G.Adj a b → g a ≠ g b := by
  apply finish G deg (fun y => G.dist y x) univ
    (fun _ => ⟨0, Nat.zero_le _ |>.trans_lt low⟩) (by simp [good])
  intro y _
  by_cases e : y = x
  · exact Or.inl (e.symm ▸ low)
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist y x
  right
  left
  cases p with
  | nil => exact False.elim (e rfl)
  | @cons _ z _ yz q =>
    refine ⟨z, mem_univ _, yz, ?_⟩
    rw [← hp, Walk.length_cons]
    exact Nat.lt_succ_of_le (dist_le q)

open scoped Classical

structure Chain (v : ℕ → V) (k : ℕ) : Prop where
  len : 2 ≤ k
  inj : ∀ i ≤ k, ∀ j ≤ k, v i = v j → i = j
  step : ∀ i < k, G.Adj (v i) (v (i+1))
  gap : ¬ G.Adj (v 0) (v 2)

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma maximal (a b c : V) (ab : G.Adj a b) (bc : G.Adj b c)
    (ac : a ≠ c) (gap : ¬ G.Adj a c) :
    ∃ k v, Chain G v k ∧ ∀ y, G.Adj (v k) y → ∃ i ≤ k, v i = y := by
  let P (k : ℕ) := ∃ v, Chain G v k
  have seed : P 2 := by
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, le_rfl,?_,?_,gap⟩
    · intro i hi j hj
      interval_cases i <;> interval_cases j <;> simp [ab.ne,bc.ne,ac,ab.ne.symm,bc.ne.symm,ac.symm]
    · intro i hi
      interval_cases i
      · exact ab
      · exact bc
  obtain ⟨v,h⟩ := Nat.findGreatest_spec (P := P) (n := Fintype.card V)
    (show 2 ≤ Fintype.card V by
      obtain ⟨v,h⟩ := seed
      have le := Fintype.card_le_of_injective (fun i : Fin (2+1) => v i)
        (fun i j e => Fin.ext (h.inj _ (by omega) _ (by omega) e))
      simp at le
      omega) seed
  let k := Nat.findGreatest P (Fintype.card V)
  change Chain G v k at h
  refine ⟨k,v,h,?_⟩
  intro y edge
  by_contra new
  push Not at new
  let w := Function.update v (k+1) y
  have old (i) (hi : i ≤ k) : w i = v i := Function.update_of_ne (by omega) _ _
  have last : w (k+1) = y := by simp [w]
  have len := h.len
  have ext : Chain G w (k+1) := by
    refine ⟨by omega,?_,?_,by rw [old 0 (by omega),old 2 len]; exact h.gap⟩
    · intro i hi j hj e
      by_cases ik : i = k+1 <;> by_cases jk : j = k+1
      · omega
      · rw [ik,last,old j (by omega)] at e
        exact (new j (by omega) e.symm).elim
      · rw [jk,last,old i (by omega)] at e
        exact (new i (by omega) e).elim
      · rw [old i (by omega),old j (by omega)] at e
        exact h.inj _ (by omega) _ (by omega) e
    · intro i hi
      rw [old i (by omega)]
      by_cases ik : i = k
      · rw [ik,last]; exact edge
      rw [old _ (by omega)]
      exact h.step _ (by omega)
  have le := Fintype.card_le_of_injective (fun i : Fin (k+2) => w i)
    (fun i j e => Fin.ext (ext.inj _ (by omega) _ (by omega) e))
  simp at le
  exact Nat.not_succ_le_self k (Nat.le_findGreatest (P := P) (by omega) ⟨w,ext⟩)

def Paint (D : ℕ) := ∃ g : V → Fin D, ∀ a b, G.Adj a b → g a ≠ g b

variable {v : ℕ → V} {k : ℕ}

noncomputable def index (v : ℕ → V) (x : V) :=
  if h : ∃ i, v i = x then Nat.find h else 0

omit [Fintype V] [DecidableRel G.Adj] in
lemma atIndex (h : Chain G v k) (i : ℕ) (hi : i ≤ k) : index v (v i) = i := by
  have ex : ∃ j, v j = v i := ⟨i,rfl⟩
  unfold index
  simp only [ex,dite_true]
  exact h.inj _ ((Nat.find_min' ex (show v i = v i from rfl)).trans hi) _ hi (Nat.find_spec ex)

lemma third (reg : ∀ a, G.degree a = D) (big : 3 ≤ D) (x a b : V) :
    ∃ y, G.Adj x y ∧ y ≠ a ∧ y ≠ b := by
  have lt : ({a,b} : Finset V).card < (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree,reg]
    exact lt_of_le_of_lt (card_insert_le _ _) (by simp; omega)
  simpa using exists_mem_notMem_of_card_lt_card lt

/-- comb.chromatic.brooks.proof, step 4. Indices start at zero.
After the equal pair, visit 3 through i-1, then k down to i, then 1. -/
lemma spanning (reg : ∀ a, G.degree a = D) (big : 3 ≤ D)
    (h : Chain G v k) (span : ∀ x, ∃ l ≤ k, v l = x) : Paint G D := by
  obtain ⟨y,e,ne0,ne2⟩ := third G reg big (v 1) (v 0) (v 2)
  obtain ⟨i,ik,rfl⟩ := span y
  have far : 3 ≤ i := by
    have ne1 := e.ne.symm
    by_contra! hi
    interval_cases i <;> contradiction
  let r := fun l : ℕ => if l = 1 then 0 else if l < i then 2*k+1-l else l
  let s := univ \ ({v 0,v 2} : Finset V)
  have mem (l) (lk : l ≤ k) : v l ∈ s ↔ l ≠ 0 ∧ l ≠ 2 := by
    simp only [s,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton,not_or]
    exact ⟨fun p => ⟨fun eq => p.1 (by rw [eq]),fun eq => p.2 (by rw [eq])⟩,
      fun p => ⟨fun eq => p.1 (h.inj _ lk _ (by omega) eq),
        fun eq => p.2 (h.inj _ lk _ (by omega) eq)⟩⟩
  apply finish G (fun a => (reg a).le) (fun x => r (index v x)) s
    (fun _ => ⟨0,by omega⟩)
  · intro a ha b hb ab
    simp only [s,mem_sdiff,mem_univ,true_and,not_not,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      exact False.elim (by first | exact ab.ne rfl | exact h.gap ab | exact h.gap ab.symm)
  intro x hx
  obtain ⟨l,lk,rfl⟩ := span x
  obtain ⟨n0,n2⟩ := (mem l lk).mp hx
  right
  by_cases one : l = 1
  · subst l
    exact .inr ⟨v 0,by simp [s],v 2,by simp [s],fun eq =>
      absurd (h.inj 0 (by omega) 2 (by omega) eq) (by decide),
      (h.step 0 (by omega)).symm,h.step 1 (by omega),rfl⟩
  left
  rw [atIndex G h l lk]
  by_cases li : l < i
  · refine ⟨v (l+1),(mem _ (by omega)).mpr (by omega),h.step _ (by omega),?_⟩
    rw [atIndex G h _ (by omega)]
    unfold r
    split_ifs <;> omega
  by_cases eq : l = i
  · subst l
    refine ⟨v 1,(mem _ (by omega)).mpr (by omega),e.symm,?_⟩
    rw [atIndex G h _ (by omega)]
    unfold r
    split_ifs <;> omega
  refine ⟨v (l-1),(mem _ (by omega)).mpr (by omega),?_,?_⟩
  · simpa [Nat.sub_add_cancel (show 1 ≤ l by omega)] using (h.step (l-1) (by omega)).symm
  rw [atIndex G h _ (by omega)]
  unfold r
  split_ifs <;> omega

/-- comb.chromatic.brooks.proof, step 3. Choose the last contact i with
the exterior. Copy its outside neighbour's colour onto i+1, then wrap. -/
lemma around (deg : ∀ a, G.degree a ≤ D) (h : Chain G v k)
    (j : ℕ) (close : G.Adj (v k) (v j))
    (C : Finset V) (cycle : ∀ x, x ∈ C ↔ ∃ l, j ≤ l ∧ l ≤ k ∧ v l = x)
    (endIn : ∀ x, G.Adj (v k) x → x ∈ C)
    (contact : ∃ a ∈ C, ∃ b ∉ C, G.Adj a b)
    (outside : ∃ f : V → Fin D, good G C f) : Paint G D := by
  obtain ⟨f,hf⟩ := outside
  let T := (Icc j k).filter (fun l => ∃ b ∉ C, G.Adj (v l) b)
  obtain ⟨a,ha,ext⟩ := contact
  obtain ⟨l,jl,lk,rfl⟩ := (cycle a).mp ha
  obtain ⟨i,hi,last⟩ := exists_max_image T id
    ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨jl,lk⟩,ext⟩⟩
  obtain ⟨hi,b,hb,edge⟩ := mem_filter.mp hi
  obtain ⟨ji,ik⟩ := mem_Icc.mp hi
  have lt : i < k := lt_of_le_of_ne ik (by rintro rfl; exact hb (endIn _ edge))
  let w := v (i+1)
  have inside (m) (jm : j ≤ m) (mk : m ≤ k) : v m ∈ C :=
    (cycle _).mpr ⟨m,jm,mk,rfl⟩
  have hw : w ∈ C := inside _ (by omega) lt
  have safe (x) (wx : G.Adj w x) : x ∈ C := by
    by_contra out
    exact Nat.not_succ_le_self i (last (i+1)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,lt⟩,x,out,wx⟩))
  let g := Function.update f w (f b)
  have old (x) (ne : x ≠ w) : g x = f x := Function.update_of_ne ne _ _
  let r := fun m : ℕ => if m ≤ i then i-m else k-m+1+(i-j)
  have mem (m) (jm : j ≤ m) (mk : m ≤ k) (ne : m ≠ i+1) : v m ∈ C.erase w :=
    mem_erase.mpr ⟨fun eq => ne (h.inj m mk _ lt eq),inside m jm mk⟩
  apply finish G deg (fun x => r (index v x)) (C.erase w) g
  · intro x hx y hy xy
    simp only [mem_erase,not_and] at hx hy
    by_cases xw : x = w
    · subst x
      exact (hy xy.ne.symm (safe y xy)).elim
    by_cases yw : y = w
    · subst y
      exact (hx xy.ne (safe x xy.symm)).elim
    rw [old x xw,old y yw]
    exact hf _ (hx xw) _ (hy yw) xy
  intro x hx
  obtain ⟨m,jm,mk,rfl⟩ := (cycle x).mp (mem_of_mem_erase hx)
  have mw : m ≠ i+1 := fun e => (mem_erase.mp hx).1 (congrArg v e)
  right
  by_cases mi : m = i
  · subst m
    have bw : b ≠ w := fun e => hb (e.symm ▸ hw)
    exact .inr ⟨b,by simp [hb],w,by simp,bw,edge,h.step i lt,by simp [g,bw]⟩
  left
  rw [atIndex G h m mk]
  by_cases lastM : m = k
  · subst m
    refine ⟨v j,mem j le_rfl (by omega) (by omega),close,?_⟩
    rw [atIndex G h _ (by omega)]
    unfold r
    split_ifs <;> omega
  refine ⟨v (m+1),mem _ (by omega) (by omega) (by omega),h.step _ (by omega),?_⟩
  rw [atIndex G h _ (by omega)]
  unfold r
  split_ifs <;> omega

def NoClique (D : ℕ) := ∀ S : Finset V, S.card = D+1 →
  ¬ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma propagate (P : V → Prop) (step : ∀ a b, P a → G.Adj a b → P b)
    {a b} (r : G.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact ha
  | cons e _ ih => exact ih (step _ _ ha e)

/-- comb.chromatic.brooks.proof, step 2. Local completeness would
propagate along walks and give a forbidden closed neighbourhood. -/
lemma seedPath (conn : G.Connected) (reg : ∀ a, G.degree a = D) (nc : NoClique G D) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c := by
  by_contra! no
  have complete (a b : V) (ne : a ≠ b) : G.Adj a b := by
    have r := propagate G (fun x => a = x ∨ G.Adj a x) (by
      intro x y hx xy
      rcases hx with rfl | ax
      · exact .inr xy
      by_cases e : a = y
      · exact .inl e
      exact .inr (no a x y ax xy e)) (conn a b) (.inl rfl)
    exact r.resolve_left ne
  obtain ⟨x⟩ := conn.nonempty
  exact nc (insert x (G.neighborFinset x)) (by simp [reg])
    (fun a _ b _ => complete a b)

def Smaller (D : ℕ) := ∀ S : Finset V, S.Nonempty → ∃ f : V → Fin D, good G S f

lemma regularCase (conn : G.Connected) (reg : ∀ a, G.degree a = D)
    (big : 3 ≤ D) (nc : NoClique G D) (ih : Smaller G D) : Paint G D := by
  obtain ⟨a,b,c,ab,bc,ac,gap⟩ := seedPath G conn reg nc
  obtain ⟨k,v,h,stop⟩ := maximal G a b c ab bc ac gap
  obtain ⟨y,ey,ny,nz⟩ := third G reg big (v k) (v k) (v (k-1))
  obtain ⟨m,mk,em⟩ := stop y ey
  have ex : ∃ i, i ≤ k ∧ G.Adj (v k) (v i) := ⟨m,mk,em.symm ▸ ey⟩
  let j := Nat.find ex
  have jk : j ≤ k := (Nat.find_spec ex).1
  have close : G.Adj (v k) (v j) := (Nat.find_spec ex).2
  have short : j+2 ≤ k := by
    have jm : j ≤ m := Nat.find_min' ex ⟨mk,em.symm ▸ ey⟩
    have n1 : m ≠ k := fun e => ny (em.symm.trans (congrArg v e))
    have n2 : m ≠ k-1 := fun e => nz (em.symm.trans (congrArg v e))
    omega
  let C := (Icc j k).image v
  have cycle (x) : x ∈ C ↔ ∃ l, j ≤ l ∧ l ≤ k ∧ v l = x := by
    simp [C,and_assoc]
  have endIn (x) (e : G.Adj (v k) x) : x ∈ C := by
    obtain ⟨l,lk,rfl⟩ := stop x e
    exact (cycle _).mpr ⟨l,Nat.find_min' ex ⟨lk,e⟩,lk,rfl⟩
  have last : v k ∈ C := (cycle _).mpr ⟨k,jk,le_rfl,rfl⟩
  by_cases all : ∀ x, x ∈ C
  · have zero : j = 0 := by
      obtain ⟨l,jl,lk,eq⟩ := (cycle _).mp (all (v 0))
      have := h.inj l lk 0 (by omega) eq
      omega
    apply spanning G reg big h
    intro x
    simpa [zero] using (cycle _).mp (all x)
  have contact : ∃ x ∈ C, ∃ z ∉ C, G.Adj x z := by
    by_contra no
    apply all
    intro x
    exact propagate G (· ∈ C) (fun a b ha e => Classical.byContradiction
      (fun out => no ⟨a,ha,b,out,e⟩)) (conn (v k) x) last
  exact around G (fun x => (reg x).le) h j close C cycle endIn contact (ih C ⟨_,last⟩)

lemma reduceComponents (big : 3 ≤ D) (deg : ∀ a, G.degree a ≤ D)
    (nc : NoClique G D) (ih : Smaller G D) : Paint G D := by
  by_cases empty : IsEmpty V
  · exact ⟨fun _ => ⟨0,by omega⟩,fun a => isEmptyElim a⟩
  have inhabited := not_isEmpty_iff.mp empty
  by_cases pre : G.Preconnected
  · have conn : G.Connected := ⟨pre⟩
    by_cases low : ∃ a, G.degree a < D
    · obtain ⟨a,ha⟩ := low
      exact lowDegree G conn deg a ha
    push Not at low
    exact regularCase G conn (fun a => le_antisymm (deg a) (low a)) big nc ih
  unfold Preconnected at pre
  push Not at pre
  obtain ⟨a,b,no⟩ := pre
  let S := univ.filter (G.Reachable a)
  have mem (x) : x ∈ S ↔ G.Reachable a x := by simp [S]
  obtain ⟨f,hf⟩ := ih S ⟨a,(mem _).mpr .rfl⟩
  obtain ⟨g,hg⟩ := ih Sᶜ ⟨b,by simp [mem,no]⟩
  refine ⟨fun x => if x ∈ S then g x else f x,?_⟩
  intro x y e
  have same : x ∈ S ↔ y ∈ S := by
    rw [mem,mem]
    exact ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
  by_cases hy : y ∈ S
  · simpa [same,hy] using hg x (by simp [same,hy]) y (by simp [hy]) e
  · simpa [same,hy] using hf x (by simp [same,hy]) y hy e

/-- comb.chromatic.brooks.proof. Induction on the number of vertices
with the same degree bound and clique exclusion on each induced graph. -/
theorem brooks (big : 3 ≤ D) (deg : ∀ a, G.degree a ≤ D)
    (nc : NoClique G D) : Paint G D := by
  generalize size : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    apply reduceComponents G big deg nc
    intro S nonempty
    obtain ⟨x,hx⟩ := nonempty
    let T : Set V := {a | a ∉ S}
    let H := G.induce T
    have lt : Fintype.card T < n := by
      rw [← size]
      exact Fintype.card_subtype_lt (p := fun a => a ∉ S) (x := x) (by simpa)
    have bound (a : T) : H.degree a ≤ D := by
      apply le_trans _ (deg a)
      rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
      exact Fintype.card_le_of_injective
        (fun b : H.neighborSet a => (⟨b.val.val,b.property⟩ : G.neighborSet a.val))
        (fun b c e => Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet a.val => z.val) e)))
    have inheritNC : NoClique H D := by
      intro A count clique
      apply nc (A.image Subtype.val) (by rw [card_image_of_injective _ Subtype.val_injective,count])
      intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact clique i hi j hj (fun e => ne (congrArg Subtype.val e))
    obtain ⟨g,hg⟩ := ih _ lt H bound inheritNC rfl
    refine ⟨fun a => if ha : a ∉ S then g ⟨a,ha⟩ else ⟨0,by omega⟩,?_⟩
    intro a ha b hb e
    simpa [ha,hb] using hg ⟨a,ha⟩ ⟨b,hb⟩ e

-- Local proof of the cited comb.graphs.bipartite implication, adapted
-- from Arche.Lessons.Graphs.Bipartite to keep this file standalone.
namespace Parity
open Walk
variable {U : Type*} {H : SimpleGraph U} {a b : U}
-- Split off a positive closed subwalk at a repeated vertex.
lemma splitWalk (p : H.Walk a b) (bad : ¬ p.IsPath) :
    ∃ (x : U) (q : H.Walk x x) (r : H.Walk a b),
      0 < q.length ∧ p.length = q.length + r.length := by
  induction p with
  | nil => simp at bad
  | @cons x y z h p ih =>
    rw [cons_isPath_iff] at bad
    by_cases hp : p.IsPath
    · obtain ⟨q,r,rfl⟩ := mem_support_iff_exists_append.mp
        (show x ∈ p.support from by by_contra hn; exact bad ⟨hp,hn⟩)
      exact ⟨x,.cons h q,r,by simp,by simp; omega⟩
    obtain ⟨v,q,r,pos,e⟩ := ih hp
    exact ⟨v,q,.cons h r,pos,by simp; omega⟩

lemma closedEven (h : ∀ (x : U) (p : H.Walk x x), p.IsCycle → Even p.length)
    (a : U) (p : H.Walk a a) : Even p.length := by
  by_contra odd
  let P (n : ℕ) := ∃ (x : U) (q : H.Walk x x), q.length = n ∧ ¬ Even n
  classical
  have ex : ∃ n, P n := ⟨_,a,p,rfl,odd⟩
  obtain ⟨x,q,eq,no⟩ := Nat.find_spec ex
  have shorter (y : U) (r : H.Walk y y) (lt : r.length < q.length) : Even r.length := by
    by_contra ho
    exact (Nat.find_min ex (lt.trans_eq eq)) ⟨y,r,rfl,ho⟩
  rw [← eq] at no
  have three : 3 ≤ q.length := by
    have := q.length_ne_one
    rw [Nat.even_iff] at no
    omega
  apply no
  apply h
  refine isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,three⟩
  cases q with
  | nil => simp at three
  | cons e t =>
    rw [tail_cons]
    apply (t.isPath_copy _ _).mpr
    by_contra bad
    obtain ⟨y,w,r,pos,eqr⟩ := splitWalk t bad
    have hw := shorter y w (by simp; omega)
    have hr := shorter _ (.cons e r) (by simp; omega)
    apply no
    rw [length_cons] at hr ⊢
    rw [eqr,add_assoc]
    exact hw.add hr


lemma parity (h : ∀ (x : U) (p : H.Walk x x), p.IsCycle → Even p.length) :
    ∃ c : U → Bool, ∀ x y, H.Adj x y → c x ≠ c y := by
  classical
  let root (x : U) := (H.connectedComponentMk x).out
  have reach (x) : H.Reachable (root x) x := ConnectedComponent.exact
    (H.connectedComponentMk x).out_eq
  let path (x) := (reach x).some
  let c (x) := decide (Even (path x).length)
  have unique (x) (w : H.Walk (root x) x) : c x = true ↔ Even w.length := by
    have ev := closedEven h _ (w.append (path x).reverse)
    simp only [length_append,length_reverse,Nat.even_add] at ev
    simpa [c] using ev.symm
  refine ⟨c,fun x y e same => ?_⟩
  have er : root x = root y := congrArg (fun z : H.ConnectedComponent => z.out) (ConnectedComponent.sound e.reachable)
  have u := unique y (((path x).copy er rfl).concat e)
  rw [← same,unique x (path x)] at u
  simp only [length_concat,length_copy,Nat.even_add_one] at u
  tauto
end Parity

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- comb.chromatic.brooks.proof, two colours by the cited bipartite criterion. -/
theorem two (even : ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even p.length) :
    Paint G 2 := by
  obtain ⟨c,hc⟩ := Parity.parity even
  refine ⟨fun x => if c x then 1 else 0,?_⟩
  intro a b e
  have ne := hc a b e
  cases ha : c a <;> cases hb : c b <;> simp_all

/-- comb.chromatic.brooks.proof, both stated ranges of the degree bound. -/
theorem colouring (deg : ∀ a, G.degree a ≤ D) (nc : NoClique G D)
    (casesD : 3 ≤ D ∨ (D = 2 ∧ ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even p.length)) :
    Paint G D := by
  rcases casesD with big | ⟨rfl,even⟩
  · exact brooks G big deg nc
  · exact two G even
end Arche.Lessons.Colourings.Brooks
