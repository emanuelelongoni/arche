import Arche.Lessons.CombWqo.Trees

/-! Two forks at a growing distance (comb.wqo.false-subgraphs). -/

open SimpleGraph Relation
namespace Arche.Lessons.CombWqo.FalseSubgraphs
open GraphMinors

/-- The path `v 0, …, v n` and four more vertices; `(e, s)` is joined to `v 0` if `e = false`, and
to `v n` if `e = true`. -/
abbrev Vert (n : ℕ) : Type := Fin (n + 1) ⊕ (Bool × Bool)

/-- The place on the path at which the leaf `(e, s)` is fixed. -/
def foot (n : ℕ) (e : Bool) : ℕ := if e then n else 0

/-- The tree `T n`. -/
def T (n : ℕ) : SimpleGraph (Vert n) where
  Adj
    | .inl i, .inl j => i.val + 1 = j ∨ j.val + 1 = i
    | .inl i, .inr l => i.val = foot n l.1
    | .inr l, .inl i => i.val = foot n l.1
    | .inr _, .inr _ => False
  symm := ⟨by rintro (i | l) (j | k) h <;> simp_all; tauto⟩
  loopless := ⟨by rintro (i | l) h <;> simp at h⟩

variable {n : ℕ}

@[simp] lemma adj_ll (i j : Fin (n + 1)) :
    (T n).Adj (.inl i) (.inl j) ↔ i.val + 1 = j ∨ j.val + 1 = i := Iff.rfl
@[simp] lemma adj_lr (i : Fin (n + 1)) (l) :
    (T n).Adj (.inl i) (.inr l) ↔ i.val = foot n l.1 := Iff.rfl
@[simp] lemma adj_rl (i : Fin (n + 1)) (l) :
    (T n).Adj (.inr l) (.inl i) ↔ i.val = foot n l.1 := Iff.rfl
@[simp] lemma adj_rr (l k) : ¬ (T n).Adj (.inr l) (.inr k) := fun h => h

lemma foot_lt (n : ℕ) (e : Bool) : foot n e < n + 1 := by unfold foot; split <;> omega

/-- The path from `v 0` to `v k`. -/
lemma path (k : ℕ) (hk : k < n + 1) : ∃ p : (T n).Walk (.inl 0) (.inl ⟨k, hk⟩), p.IsPath ∧
    p.length = k ∧ ∀ x ∈ p.support, ∃ j : Fin (n + 1), j.val ≤ k ∧ x = .inl j := by
  induction k with
  | zero => exact ⟨.nil, by simp, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, len, sup⟩ := ih (by omega)
    have e : (T n).Adj (.inl ⟨k, by omega⟩) (.inl ⟨k + 1, hk⟩) := by simp
    refine ⟨p.concat e, hp.concat (fun h => ?_) e, by simp [len], fun x hx => ?_⟩
    · obtain ⟨j, hj, q⟩ := sup _ h
      have := congrArg Fin.val (Sum.inl_injective q)
      simp at this; omega
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨j, hj, q⟩ := sup _ hx
        exact ⟨j, by omega, q⟩
      · exact ⟨_, le_rfl, rfl⟩

/-- `T n` is a tree: it is connected and has `n + 4` edges and `n + 5` vertices. -/
lemma tree (n : ℕ) : (T n).IsTree := by
  have con (x : Vert n) : (T n).Reachable (.inl 0) x := by
    rcases x with i | l
    · exact (path i.val i.2).choose.reachable
    · have : (T n).Adj (.inl ⟨foot n l.1, foot_lt n l.1⟩) (.inr l) := by simp
      exact (path (foot n l.1) (foot_lt n l.1)).choose.reachable.trans this.reachable
  rw [isTree_iff_connected_and_card]
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun x y => (con x).symm.trans (con y), ⟨.inl 0⟩⟩, ?_⟩
  let f : Fin n ⊕ (Bool × Bool) → Sym2 (Vert n)
    | .inl i => s(.inl i.castSucc, .inl i.succ)
    | .inr l => s(.inl ⟨foot n l.1, foot_lt n l.1⟩, .inr l)
  have inj : Function.Injective f := by
    rintro (i | l) (j | k) h
    · simp only [f, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
      congr 1; ext; omega
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq, false_and, or_false] at h
      rw [h.2]
  have ran : (T n).edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet]
      constructor
      · rcases x with i | l <;> rcases y with j | k <;> intro h
        · rcases (adj_ll i j).1 h with h | h
          · exact ⟨.inl ⟨i, by omega⟩, by
              simp only [f]; congr 2; ext; simpa using h⟩
          · refine ⟨.inl ⟨j, by omega⟩, ?_⟩
            rw [Sym2.eq_swap]; simp only [f]; congr 2; ext; simpa using h
        · refine ⟨.inr k, ?_⟩
          simp only [f]; congr 2; ext; exact ((adj_lr i k).1 h).symm
        · refine ⟨.inr l, ?_⟩
          rw [Sym2.eq_swap]; simp only [f]; congr 2; ext; exact ((adj_rl j l).1 h).symm
        · exact (adj_rr l k h).elim
      · rintro ⟨i | l, h⟩ <;> rw [← mem_edgeSet, ← h] <;> simp [f]
  have c : Nat.card (T n).edgeSet = n + 4 := by
    rw [ran, Nat.card_range_of_injective inj]; simp
  rw [c]; simp

/-- Only `v 0` and `v n` have three neighbours. -/
lemma three {x a b c : Vert n} (ha : (T n).Adj x a) (hb : (T n).Adj x b) (hc : (T n).Adj x c)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : x = .inl 0 ∨ x = .inl (Fin.last n) := by
  rcases x with i | l
  · by_contra! h
    have i0 : i.val ≠ 0 := fun q => h.1 (congrArg _ (Fin.ext q))
    have i1 : i.val ≠ n := fun q => h.2 (congrArg _ (Fin.ext q))
    have nl {y} (hy : (T n).Adj (.inl i) y) :
        ∃ j : Fin (n + 1), y = .inl j ∧ (i.val + 1 = j ∨ j.val + 1 = i) := by
      rcases y with j | ⟨e, s⟩
      · exact ⟨j, rfl, hy⟩
      · have : i.val = foot n e := hy
        cases e
        · exact (i0 this).elim
        · exact (i1 this).elim
    obtain ⟨p, rfl, hp⟩ := nl ha
    obtain ⟨q, rfl, hq⟩ := nl hb
    obtain ⟨r, rfl, hr⟩ := nl hc
    have h1 : p.val ≠ q := fun h => h1 (congrArg _ (Fin.ext h))
    have h2 : p.val ≠ r := fun h => h2 (congrArg _ (Fin.ext h))
    have h3 : q.val ≠ r := fun h => h3 (congrArg _ (Fin.ext h))
    omega
  · rcases a with i | k
    · rcases b with j | k
      · exact (h1 (congrArg _ (Fin.ext (((adj_rl i l).1 ha).trans ((adj_rl j l).1 hb).symm)))).elim
      · exact (adj_rr _ _ hb).elim
    · exact (adj_rr _ _ ha).elim

/-- If `T m` is isomorphic to a subgraph of `T n`, then `m = n`: the two vertices with three
neighbours go to such vertices, and the path between them goes to the only path between these. -/
lemma equal {m : ℕ} (hm : 1 ≤ m) (h : T m ⊑ T n) : m = n := by
  obtain ⟨f⟩ := h
  have fa {x y} (e : (T m).Adj x y) : (T n).Adj (f x) (f y) := f.toHom.map_adj e
  have fi := f.injective
  have at0 : f (.inl 0) = .inl 0 ∨ f (.inl 0) = .inl (Fin.last n) := by
    refine three (a := f (.inl ⟨1, by omega⟩)) (b := f (.inr (false, false)))
      (c := f (.inr (false, true))) (fa (by simp)) (fa (by simp [foot])) (fa (by simp [foot]))
      (fi.ne (by simp)) (fi.ne (by simp)) (fi.ne (by simp))
  have atm : f (.inl (Fin.last m)) = .inl 0 ∨ f (.inl (Fin.last m)) = .inl (Fin.last n) := by
    refine three (a := f (.inl ⟨m - 1, by omega⟩)) (b := f (.inr (true, false)))
      (c := f (.inr (true, true))) (fa (by simp; omega)) (fa (by simp [foot]))
      (fa (by simp [foot])) (fi.ne (by simp)) (fi.ne (by simp)) (fi.ne (by simp))
  have ne : f (.inl 0) ≠ f (.inl (Fin.last m)) := fi.ne fun h => by
    have := congrArg Fin.val (Sum.inl_injective h)
    simp at this; omega
  obtain ⟨p, hp, lp, -⟩ := path (n := m) m (by omega)
  obtain ⟨q, hq, lq, -⟩ := path (n := n) n (by omega)
  -- the image of the first path
  have hP : (p.map f.toHom).IsPath := hp.map fi
  have lP : (p.map f.toHom).length = m := by rw [Walk.length_map, lp]
  have uniq {x y : Vert n} (r s : (T n).Walk x y) (hr : r.IsPath) (hs : s.IsPath) :
      r.length = s.length :=
    congrArg (fun t : (T n).Path x y => t.1.length)
      (((tree n).2.subsingleton_path x y).elim ⟨r, hr⟩ ⟨s, hs⟩)
  have e0 : f.toHom (.inl 0) = f (.inl 0) := rfl
  have em : f.toHom (.inl ⟨m, by omega⟩) = f (.inl (Fin.last m)) := rfl
  rcases at0 with a | a <;> rcases atm with b | b
  · exact (ne (a.trans b.symm)).elim
  · have := uniq ((p.map f.toHom).copy (e0.trans a) (em.trans b)) q (by simpa using hP) hq
    rw [Walk.length_copy, lP, lq] at this
    exact this
  · have := uniq ((p.map f.toHom).copy (e0.trans a) (em.trans b)).reverse q
      (by rw [Walk.isPath_reverse_iff, Walk.isPath_copy]; exact hP) hq
    rw [Walk.length_reverse, Walk.length_copy, lP, lq] at this
    exact this
  · exact (ne (a.trans b.symm)).elim

/-! ### What is true -/

/-- The vertex `v k` of `T n`, for `k ≤ n`. -/
def v (n k : ℕ) : Vert n := .inl ⟨min k n, by omega⟩

/-- For `m ≤ n` the edge from `v (m-1)` to `v m` is replaced by the longer path
`v (m-1), v m, …, v n`. -/
lemma subdivision {m : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : HasSubdiv (T m) (T n) := by
  let M : List (Vert n) := (List.range' m (n - m)).map (v n)
  let idx (i : ℕ) : ℕ := if i < m then i else n
  have idx1 {i} (hi : i < m) : idx i = i := ite_eq_left hi
  have idx2 : idx m = n := ite_eq_right (lt_irrefl m)
  have idx_le (i) : idx i ≤ n := by
    by_cases hi : i < m
    · rw [idx1 hi]; omega
    · exact (ite_eq_right hi).le
  have idx_foot (e) : idx (foot m e) = foot n e := by
    cases e
    · exact idx1 hm
    · exact idx2
  let b : Vert m → Vert n
    | .inl i => v n (idx i)
    | .inr l => .inr l
  let L : Vert m → Vert m → List (Vert n)
    | .inl i, .inl j => if i.val + 1 = m ∧ j.val = m then M else
        if j.val + 1 = m ∧ i.val = m then M.reverse else []
    | _, _ => []
  have vi {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (q : v n i = v n j) : i = j := by
    have := congrArg Fin.val (Sum.inl_injective q)
    simpa [Nat.min_eq_left hi, Nat.min_eq_left hj] using this
  have va {i : ℕ} (hi : i + 1 ≤ n) : (T n).Adj (v n i) (v n (i + 1)) := by
    simp only [v, adj_ll]; omega
  have memM {x} (hx : x ∈ M) : ∃ i, m ≤ i ∧ i < n ∧ x = v n i := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range'_1] at hi
    exact ⟨i, hi.1, by omega, rfl⟩
  have ndM : M.Nodup := by
    refine List.Nodup.map_on (fun i hi j hj q => ?_) (List.nodup_range' ..)
    rw [List.mem_range'_1] at hi hj
    exact vi (by omega) (by omega) q
  have chM : (v n (m - 1) :: (M ++ [v n n])).IsChain (T n).Adj := by
    have e : List.range' (m - 1) (n - m + 2) = (m - 1) :: (List.range' m (n - m) ++ [n]) := by
      rw [List.range'_succ, Nat.sub_add_cancel hm, List.range'_concat]
      simp [Nat.add_sub_cancel' h]
    have c : ((List.range' (m - 1) (n - m + 2)).map (v n)).IsChain (T n).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range'] at hi
      simp only [List.getElem_map, List.getElem_range', one_mul, ← add_assoc]
      exact va (by omega)
    rw [e] at c
    simpa [M] using c
  have chM' : (v n n :: (M.reverse ++ [v n (m - 1)])).IsChain (T n).Adj := by
    have := List.isChain_reverse.2 (chM.imp fun _ _ h => ((T n).adj_comm _ _).1 h)
    simpa using this
  -- the edges that are not replaced
  have L0 {x y} (q : ¬ (x = .inl ⟨m - 1, by omega⟩ ∧ y = .inl (Fin.last m)))
      (q' : ¬ (y = .inl ⟨m - 1, by omega⟩ ∧ x = .inl (Fin.last m))) : L x y = [] := by
    rcases x with i | l <;> rcases y with j | k <;> simp only [L]
    simp only [Sum.inl.injEq, Fin.ext_iff, Fin.val_last] at q q'
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have L1 : L (.inl ⟨m - 1, by omega⟩) (.inl (Fin.last m)) = M := by
    exact ite_eq_left (show m - 1 + 1 = m ∧ m = m by omega)
  have L2 : L (.inl (Fin.last m)) (.inl ⟨m - 1, by omega⟩) = M.reverse := by
    
    exact (ite_eq_right (show ¬ (m + 1 = m ∧ m - 1 = m) by omega)).trans
      (ite_eq_left (show m - 1 + 1 = m ∧ m = m by omega))
  have cases (x y) : (x = .inl ⟨m - 1, by omega⟩ ∧ y = .inl (Fin.last m)) ∨
      (y = .inl ⟨m - 1, by omega⟩ ∧ x = .inl (Fin.last m)) ∨ L x y = [] := by
    by_cases q : x = .inl ⟨m - 1, by omega⟩ ∧ y = .inl (Fin.last m)
    · exact Or.inl q
    by_cases q' : y = .inl ⟨m - 1, by omega⟩ ∧ x = .inl (Fin.last m)
    · exact Or.inr (Or.inl q')
    exact Or.inr (Or.inr (L0 q q'))
  have b1 : b (.inl ⟨m - 1, by omega⟩) = v n (m - 1) := by
    exact congrArg (v n) (idx1 (by omega : m - 1 < m))
  have b2 : b (.inl (Fin.last m)) = v n n := congrArg (v n) idx2
  have bM (x) : b x ∉ M := by
    intro hx
    obtain ⟨i, h1, h2, q⟩ := memM hx
    rcases x with j | l
    · have := vi (idx_le j) h2.le q
      by_cases hj : j.val < m
      · rw [idx1 hj] at this; omega
      · rw [(by omega : j.val = m), idx2] at this; omega
    · simp [b, v] at q
  refine ⟨b, L, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (i | l) (j | k) q
    · have q := vi (idx_le i) (idx_le j) q
      congr 1; ext
      simp only [idx] at q
      split at q <;> split at q <;> omega
    · simp [b, v] at q
    · simp [b, v] at q
    · simpa [b] using q
  · intro x y _
    rcases cases x y with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | q
    · rw [L1, L2]
    · rw [L1, L2, List.reverse_reverse]
    · rcases cases y x with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | q'
      · rw [L1, L2, List.reverse_reverse]
      · rw [L1, L2]
      · rw [q, q']; rfl
  · intro x y e
    by_cases q : x = .inl ⟨m - 1, by omega⟩ ∧ y = .inl (Fin.last m)
    · obtain ⟨rfl, rfl⟩ := q
      rw [full, L1, b1, b2]; exact chM
    by_cases q' : y = .inl ⟨m - 1, by omega⟩ ∧ x = .inl (Fin.last m)
    · obtain ⟨rfl, rfl⟩ := q'
      rw [full, L2, b1, b2]; exact chM'
    rw [full, L0 q q']
    simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    rcases x with i | l <;> rcases y with j | k
    · simp only [Sum.inl.injEq, Fin.ext_iff, Fin.val_last, adj_ll] at q q' e
      have h1 : i.val < m := by omega
      have h2 : j.val < m := by omega
      change (T n).Adj (v n (idx i)) (v n (idx j))
      rw [idx1 h1, idx1 h2]
      rcases e with e | e
      · rw [← e]; exact va (by omega)
      · rw [← e]; exact (va (by omega)).symm
    · change (T n).Adj (v n (idx i)) (.inr k)
      rw [(adj_lr i k).1 e, idx_foot]
      exact Nat.min_eq_left (Nat.lt_succ_iff.1 (foot_lt n k.1))
    · change (T n).Adj (.inr l) (v n (idx j))
      rw [(adj_rl j l).1 e, idx_foot]
      exact Nat.min_eq_left (Nat.lt_succ_iff.1 (foot_lt n l.1))
    · exact (adj_rr _ _ e).elim
  · intro x y _
    rcases cases x y with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | q
    · rwa [L1]
    · rwa [L2, List.nodup_reverse]
    · rw [q]; exact List.nodup_nil
  · intro x y _ j
    rcases cases x y with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | q
    · rw [L1]; exact bM j
    · rw [L2, List.mem_reverse]; exact bM j
    · rw [q]; simp
  · intro x y x' y' _ _ ne
    rcases cases x y with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | q
    · rcases cases x' y' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | q
      · exact (ne rfl).elim
      · exact (ne Sym2.eq_swap).elim
      · rw [q]; simp
    · rcases cases x' y' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | q
      · exact (ne Sym2.eq_swap).elim
      · exact (ne rfl).elim
      · rw [q]; simp
    · rw [q]; simp

/-- comb.wqo.false-subgraphs.witness -/
theorem witness :
    (∀ n, 1 ≤ n → (T n).IsTree) ∧ (∀ m n, 1 ≤ m → 1 ≤ n → T m ⊑ T n → m = n) ∧
    (¬ ∀ (V : ℕ → Type) [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i)), (∀ i, (G i).IsTree) →
      ∃ i j, i < j ∧ G i ⊑ G j) ∧
    -- what is true
    (∀ m n, 1 ≤ m → m ≤ n → HasSubdiv (T m) (T n)) ∧
    (∀ (V : ℕ → Type) [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i)), (∀ i, (G i).IsTree) →
      ∃ i j, i < j ∧ HasSubdiv (G i) (G j)) := by
  refine ⟨fun n _ => tree n, fun m n hm _ h => equal hm h, fun claim => ?_,
    fun m n hm h => subdivision hm h, fun V _ G hG => ?_⟩
  · obtain ⟨i, j, hij, h⟩ := claim (fun i => Vert (i + 1)) (fun i => T (i + 1)) fun i => tree _
    have := equal (by omega) h
    omega
  · obtain ⟨i, j, hij, h, -⟩ := Trees.trees V G hG
    exact ⟨i, j, hij, h⟩

end Arche.Lessons.CombWqo.FalseSubgraphs
