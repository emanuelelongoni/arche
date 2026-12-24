import Arche.Lessons.RootSystems.Dynkin

/-!
The two lists of graphs: the extended diagrams with their vectors `δ`, and the diagrams with
single edges `A`, `D`, `E`. A connected graph contains one of the first list or is one of the
second list (`dichotomy`).
-/

namespace Arche.Lessons.RootSystems.Dynkin

/-- The extended diagrams: `A k` is the closed path with `k + 2` vertices, usually called
`Ã_{k+1}`; `D k` is `D̃_{k+4}`. -/
inductive Ext | A (k : ℕ) | D (k : ℕ) | E6 | E7 | E8

/-- The diagrams with single edges: `A k` is `A_{k+1}` and `D k` is `D_{k+4}`. -/
inductive Dyn | A (k : ℕ) | D (k : ℕ) | E6 | E7 | E8

abbrev S (l : Fin 3 → ℕ) := Option (Σ i, Fin (l i))

namespace Ext

abbrev V : Ext → Type
  | A k => Fin (k+1+1)
  | D k => Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2)
  | E6 => S ![2,2,2]
  | E7 => S ![1,3,3]
  | E8 => S ![1,2,5]

instance : ∀ g : Ext, Fintype g.V
  | A _ | D _ | E6 | E7 | E8 => by unfold V; infer_instance
instance : ∀ g : Ext, DecidableEq g.V
  | A _ | D _ | E6 | E7 | E8 => by unfold V; infer_instance

/-- The number of edges. -/
def m : (g : Ext) → g.V → g.V → ℕ
  | A k => cyc (k+1)
  | D k => dt k
  | E6 => arms ![2,2,2]
  | E7 => arms ![1,3,3]
  | E8 => arms ![1,2,5]

/-- The value `c` at the common end, and the values `w, 2w, 3w, …` on a path from its free end. -/
def armsδ (l : Fin 3 → ℕ) (c : ℕ) (w : Fin 3 → ℕ) : S l → ℕ
  | none => c
  | some p => (l p.1 - p.2.val) * w p.1

/-- The vector `δ`. -/
def δ : (g : Ext) → g.V → ℕ
  | A _ => fun _ => 1
  | D _ => Sum.elim (fun _ => 2) (fun _ => 1)
  | E6 => armsδ _ 3 ![1,1,1]
  | E7 => armsδ _ 4 ![2,1,1]
  | E8 => armsδ _ 6 ![3,2,1]

end Ext

namespace Dyn

abbrev V : Dyn → Type
  | A k => Fin (k+1)
  | D k => S ![1,1,k+1]
  | E6 => S ![1,2,2]
  | E7 => S ![1,2,3]
  | E8 => S ![1,2,4]

instance : ∀ g : Dyn, Fintype g.V
  | A _ | D _ | E6 | E7 | E8 => by unfold V; infer_instance
instance : ∀ g : Dyn, DecidableEq g.V
  | A _ | D _ | E6 | E7 | E8 => by unfold V; infer_instance

def m : (g : Dyn) → g.V → g.V → ℕ
  | A k => path (k+1)
  | D k => arms ![1,1,k+1]
  | E6 => arms ![1,2,2]
  | E7 => arms ![1,2,3]
  | E8 => arms ![1,2,4]

end Dyn

lemma path_symm {n : ℕ} (i j : Fin n) : path n i j = path n j i := by
  unfold path; simp only [or_comm]
lemma star_symm {ι : Type*} [DecidableEq ι] (l : ι → ℕ) (i j) : arms l i j = arms l j i := by
  rcases i with _ | ⟨i, k⟩ <;> rcases j with _ | ⟨j, n⟩ <;> simp only [arms]
  have : (i = j) = (j = i) := propext eq_comm
  simp only [this, or_comm]

lemma path_sum {k : ℕ} (i : Fin (k+1)) (f : ℕ → ℝ) :
    ∑ j : Fin (k+1), (path (k+1) i j : ℝ) * f j =
      (if i.val + 1 ≤ k then f (i.val+1) else 0) + (if 1 ≤ i.val then f (i.val-1) else 0) := by
  have h : ∀ j : Fin (k+1), (path (k+1) i j : ℝ) * f j =
      (if j.val = i.val+1 then f (i.val+1) else 0) +
        (if j.val + 1 = i.val then f (i.val-1) else 0) := by
    intro j
    unfold path
    by_cases h1 : j.val = i.val+1
    · simp [h1]; omega
    · by_cases h2 : j.val+1 = i.val
      · have : j.val = i.val-1 := by omega
        rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, this]; simp
      · simp [h1, h2, Ne.symm h1]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib]
  congr 1
  · split_ifs with h1
    · rw [Finset.sum_eq_single ⟨i.val+1, by omega⟩] <;> simp [Fin.ext_iff]
      intro b h2 h3; omega
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  · split_ifs with h1
    · rw [Finset.sum_eq_single ⟨i.val-1, by omega⟩]
      · exact ite_eq_left (by simp; omega)
      · intro b _ h3
        exact ite_eq_right fun h4 => h3 (Fin.ext (by simp; omega))
      · simp
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

namespace Ext

lemma symm : ∀ (g : Ext) i j, g.m i j = g.m j i
  | A k, i, j => by simp only [m, cyc]; omega
  | D k, i, j => by
      rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [m, dt]
      exact path_symm _ _
  | E6, i, j | E7, i, j | E8, i, j => star_symm _ i j

lemma diag : ∀ (g : Ext) i, g.m i i = 0
  | A k, i => by simp only [m, cyc, Next]; split_ifs <;> omega
  | D k, i => by rcases i with i | i | i <;> simp [m, dt, path]
  | E6, i | E7, i | E8, i => by rcases i with _ | i <;> simp [m, arms]

lemma δ_pos : ∀ (g : Ext) i, 0 < g.δ i
  | A k, i => by simp [δ]
  | D k, i => by rcases i with i | i <;> simp [δ]
  | E6, i => by revert i; decide
  | E7, i => by revert i; decide
  | E8, i => by revert i; decide

lemma exists_one : ∀ g : Ext, ∃ i, g.δ i = 1
  | A k => ⟨(0 : Fin (k+2)), rfl⟩
  | D k => ⟨.inr (.inl 0), rfl⟩
  | E6 => by decide
  | E7 => by decide
  | E8 => by decide

/-- Twice the value of `δ` is the sum of the values at the neighbours. -/
lemma balance : ∀ (g : Ext) i, 2 * g.δ i = ∑ j, g.m i j * g.δ j
  | A k, i => by
      change 2 * 1 = ∑ j : Fin (k+1+1), cyc (k+1) i j * 1
      simp only [mul_one, cyc, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin (k+1+1), (if Next (k+1) i j then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (if h : i.val = k+1 then 0 else ⟨i.val+1, by omega⟩)]
        · rw [ite_eq_left]; unfold Next; split_ifs with h <;> simp [h]
        · intro b _ hb
          rw [ite_eq_right]; intro hn; apply hb
          unfold Next at hn
          split_ifs with h <;> apply Fin.ext <;> simp only [Fin.val_zero] <;> omega
        · simp
      have h2 : ∑ j : Fin (k+1+1), (if Next (k+1) j i then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single (if h : i.val = 0 then Fin.last (k+1) else ⟨i.val-1, by omega⟩)]
        · rw [ite_eq_left]; unfold Next; split_ifs with h
          · exact .inr ⟨Fin.val_last _, h⟩
          · left; change i.val = i.val-1+1; omega
        · intro b _ hb
          rw [ite_eq_right]; intro hn; apply hb
          unfold Next at hn
          split_ifs with h <;> apply Fin.ext <;> simp only [Fin.val_last] <;> omega
        · simp
      omega
  | D k, i => by
      change 2 * Sum.elim (fun _ => 2) (fun _ => 1) i =
        ∑ j : Fin (k+1) ⊕ (Fin 2 ⊕ Fin 2), dt k i j * Sum.elim (fun _ => 2) (fun _ => 1) j
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      rcases i with i | i | i
      · have h := path_sum i (fun _ => 2)
        have h' : ∑ j : Fin (k+1), path (k+1) i j * 2 =
            (if i.val+1 ≤ k then 2 else 0) + (if 1 ≤ i.val then 2 else 0) := by
          exact_mod_cast h
        simp only [Sum.elim_inl, Sum.elim_inr, dt, h', Fin.sum_univ_two]
        split_ifs <;> first | rfl | omega
      · simp only [Sum.elim_inl, Sum.elim_inr, dt, Fin.sum_univ_two]
        rw [Finset.sum_eq_single 0] <;> simp
      · simp only [Sum.elim_inl, Sum.elim_inr, dt, Fin.sum_univ_two]
        rw [Finset.sum_eq_single (Fin.last k)] <;> simp
        intro b h h'; exact absurd (Fin.ext h') h
  | E6, i => by revert i; decide +kernel
  | E7, i => by revert i; decide +kernel
  | E8, i => by revert i; decide +kernel

lemma conn_of_root {V : Type*} {m : V → V → ℕ} (hs : ∀ i j, m i j = m j i) (o : V)
    (h : ∀ i, Relation.ReflTransGen (fun a b => m a b ≠ 0) o i) : Conn m := by
  intro i j
  refine Relation.ReflTransGen.trans ?_ (h j)
  exact Relation.ReflTransGen.mono (r := Function.swap fun a b => m a b ≠ 0)
    (fun a b hab => by rw [hs]; exact hab) _ _ (h i).swap

lemma path_reach {k : ℕ} : ∀ (i : ℕ) (hi : i < k+1), Relation.ReflTransGen
    (fun a b => path (k+1) a b ≠ 0) 0 ⟨i, hi⟩
  | 0, _ => .refl
  | i+1, hi => (path_reach i (by omega)).tail (by simp [path])

lemma star_conn {ι : Type*} [DecidableEq ι] (l : ι → ℕ) : Conn (arms l) := by
  refine conn_of_root (star_symm l) none ?_
  rintro (_ | ⟨i, k, hk⟩)
  · exact .refl
  · induction k with
    | zero => exact .single (by simp [arms])
    | succ k ih => exact (ih (by omega)).tail (by simp [arms])

lemma conn : ∀ g : Ext, Conn g.m
  | A k => by
      refine conn_of_root (symm (A k)) (0 : Fin (k+2)) ?_
      rintro ⟨i, hi⟩
      induction i with
      | zero => exact .refl
      | succ i ih => exact (ih (by omega)).tail (by simp [m, cyc, Next])
  | D k => by
      refine conn_of_root (symm (D k)) (.inl 0) ?_
      have h : ∀ i : Fin (k+1), Relation.ReflTransGen (fun a b => dt k a b ≠ 0) (.inl 0) (.inl i) :=
        fun i => Relation.ReflTransGen.lift (r := fun a b => path (k+1) a b ≠ 0)
          (p := fun a b => dt k a b ≠ 0) Sum.inl (fun _ _ h => h) _ _ (path_reach i.val i.2)
      rintro (i | i | i)
      · exact h i
      · exact (h 0).tail (by simp [dt])
      · exact (h (Fin.last k)).tail (by simp [dt])
  | E6 | E7 | E8 => star_conn _

/-- Each graph of the list has at least two vertices. -/
lemma nontrivial : ∀ g : Ext, Nontrivial g.V
  | A k => (inferInstance : Nontrivial (Fin (k+2)))
  | D k => ⟨.inl 0, .inr (.inl 0), by simp⟩
  | E6 | E7 | E8 => ⟨none, some ⟨0, ⟨0, by decide⟩⟩, by simp⟩

end Ext

lemma star_mono {ι : Type*} [DecidableEq ι] {l l' : ι → ℕ} (h : ∀ i, l i ≤ l' i) :
    Contains (arms l) (arms l') := by
  refine ⟨Option.map (fun p => ⟨p.1, p.2.castLE (h p.1)⟩), ?_, ?_⟩
  · apply Option.map_injective
    rintro ⟨i, k⟩ ⟨j, n⟩ e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp e
    simpa [Fin.ext_iff] using e
  · rintro (_ | i) (_ | j) <;> simp [arms]

lemma star_perm {ι : Type*} [DecidableEq ι] (l : ι → ℕ) (σ : Equiv.Perm ι) :
    IsIso (arms (l ∘ σ)) (arms l) := by
  refine ⟨Equiv.optionCongr (Equiv.sigmaCongrLeft (β := fun i => Fin (l i)) σ), ?_⟩
  rintro (_ | ⟨i, k⟩) (_ | ⟨j, n⟩) <;> simp [arms, Equiv.sigmaCongrLeft]

lemma IsIso.trans {A B C : Type*} {a : A → A → ℕ} {b : B → B → ℕ} {c : C → C → ℕ}
    (h : IsIso a b) (h' : IsIso b c) : IsIso a c := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun i j => by simp [hf, he]⟩

lemma Contains.iso {A B C : Type*} {a : A → A → ℕ} {b : B → B → ℕ} {c : C → C → ℕ}
    (h : Contains a b) (h' : IsIso b c) : Contains a c := by
  obtain ⟨e, he, he'⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨f ∘ e, f.injective.comp he, fun i j => by simp [hf, he']⟩

/-- A connected graph contains an extended diagram, or it is `A_n`, `D_n`, `E_6`, `E_7`, `E_8`. -/
theorem dichotomy {V : Type*} [Fintype V] [Nonempty V] {m : V → V → ℕ}
    (hs : ∀ i j, m i j = m j i) (hz : ∀ i, m i i = 0) (hc : Conn m) :
    (∃ g : Ext, Contains g.m m) ∨ ∃ g : Dyn, IsIso g.m m := by
  -- a closed path or a multiple edge
  by_cases hA : ∃ n, 1 ≤ n ∧ Contains (cyc n) m
  · obtain ⟨n, hn, h⟩ := hA
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    exact .inl ⟨.A k, h⟩
  have hA : ∀ n, 1 ≤ n → ¬ Contains (cyc n) m := fun n hn h => hA ⟨n, hn, h⟩
  -- four neighbours
  by_cases h4 : ∃ (x : V) (a : Fin 4 → V), Function.Injective a ∧ ∀ i, m x (a i) ≠ 0
  · obtain ⟨x, a, ha, h⟩ := h4
    exact .inl ⟨.D 0, contains_dt_zero hs hz x a ha h⟩
  -- two vertices with three neighbours
  by_cases h2 : ∃ x y a b, x ≠ y ∧ Branch m x a ∧ Branch m y b
  · obtain ⟨x, y, a, b, hxy, ha, hb⟩ := h2
    obtain ⟨k, h⟩ := contains_dt hs hz hA hc x y hxy a b ha hb
    exact .inl ⟨.D k, h⟩
  -- no vertex with three neighbours
  by_cases h1 : ∃ z a, Branch m z a
  swap
  · push Not at h1
    obtain ⟨n, h⟩ := isPath hs hz hA hc h1
    exact .inr ⟨.A n, h⟩
  -- three paths with a common end
  obtain ⟨z, a, ha⟩ := h1
  obtain ⟨l, hl⟩ := isStar hs hz hA hc z a ha (by
    intro w hw
    by_contra hcon
    push Not at hcon
    refine h4 ⟨z, Fin.cons w a, Fin.cons_injective_iff.mpr ⟨?_, ha.1⟩, ?_⟩
    · rintro ⟨i, hi⟩; exact hcon i hi.symm
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hw
      · exact ha.2) (fun x hx b hb => h2 ⟨x, z, b, a, hx, hb, ha⟩)
  have hm := Tuple.monotone_sort l
  have h' := (star_perm (fun i => l i + 1) (Tuple.sort l)).trans hl
  have e : ((fun i => l i + 1) ∘ Tuple.sort l) = fun i => (l ∘ Tuple.sort l) i + 1 := rfl
  rw [e] at h'
  generalize l ∘ Tuple.sort l = p at hm h'
  have h01 : p 0 ≤ p 1 := hm (by decide)
  have h12 : p 1 ≤ p 2 := hm (by decide)
  have mono : ∀ q : Fin 3 → ℕ, q 0 ≤ p 0 + 1 → q 1 ≤ p 1 + 1 → q 2 ≤ p 2 + 1 →
      Contains (arms q) m := fun q a b c =>
    (star_mono (l := q) (fun i => by fin_cases i <;> assumption)).iso h'
  have eqs : ∀ q : Fin 3 → ℕ, q 0 = p 0 + 1 → q 1 = p 1 + 1 → q 2 = p 2 + 1 →
      IsIso (arms q) m := fun q a b c => by
    have : q = fun i => p i + 1 := by funext i; fin_cases i <;> assumption
    rw [this]; exact h'
  by_cases c1 : 1 ≤ p 0
  · exact .inl ⟨.E6, mono ![2,2,2] (by simp; omega) (by simp; omega) (by simp; omega)⟩
  by_cases c2 : 2 ≤ p 1
  · exact .inl ⟨.E7, mono ![1,3,3] (by simp) (by simp; omega) (by simp; omega)⟩
  by_cases c3 : p 1 = 0
  · refine .inr ⟨.D (p 2), eqs ![1,1,p 2+1] ?_ ?_ ?_⟩ <;> simp <;> omega
  by_cases c4 : 4 ≤ p 2
  · exact .inl ⟨.E8, mono ![1,2,5] (by simp) (by simp; omega) (by simp; omega)⟩
  have c5 : p 2 = 1 ∨ p 2 = 2 ∨ p 2 = 3 := by omega
  rcases c5 with c5 | c5 | c5
  · refine .inr ⟨.E6, eqs ![1,2,2] ?_ ?_ ?_⟩ <;> simp <;> omega
  · refine .inr ⟨.E7, eqs ![1,2,3] ?_ ?_ ?_⟩ <;> simp <;> omega
  · refine .inr ⟨.E8, eqs ![1,2,4] ?_ ?_ ?_⟩ <;> simp <;> omega

end Arche.Lessons.RootSystems.Dynkin
