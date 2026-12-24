import Arche.Lessons.Quivers.Paths

/-! `ring.quivers.dynkin.proof`, step 2: a connected graph with a positive form consists of three
paths with a common end. Only integer vectors are used. -/

namespace Arche.Lessons.Quivers.Forbidden

open Finset Graphs Paths

variable {I A : Type} [Fintype I] [Fintype A] {Γ : Quiv I A}

/-- The vector with the value `2` up to the distance `T`, then `1`, and then `0`. -/
def val (T t : ℕ) : ℤ := if t ≤ T then 2 else if t = T + 1 then 1 else 0

lemma val_sum (T m : ℕ) (h : T < m) :
    ∑ t ∈ range m, (val T (t + 1) ^ 2 - val T t * val T (t + 1)) = -1 := by
  have key (j : ℕ) : ∑ t ∈ range (T + 1 + j), (val T (t + 1) ^ 2 - val T t * val T (t + 1)) = -1 := by
    induction j with
    | zero =>
      rw [add_zero, sum_range_succ, sum_eq_zero]
      · simp [val]
      · intro t ht
        have := mem_range.1 ht
        simp [val, this.le, Nat.succ_le_of_lt this]
    | succ j ih =>
      rw [← add_assoc, sum_range_succ, ih]
      have h1 : val T (T + 1 + j + 1) = 0 := by
        rw [val, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h1]; norm_num
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  exact key j

/-- The graph `Γ` with one more vertex, joined to `i`. -/
def plus {I A : Type} (Γ : Quiv I A) (i : I) : Quiv (Option I) (Option A) where
  src a := a.map Γ.src
  tgt a := match a with
    | none => some i
    | some a => some (Γ.tgt a)

lemma form_plus (Γ : Quiv I A) (i : I) (c : ℤ) (y : I → ℤ) :
    form (plus Γ i) (fun j => j.elim c y) = c ^ 2 - c * y i + form Γ y := by
  unfold form
  rw [Fintype.sum_option, Fintype.sum_option]
  change c ^ 2 + ∑ i, y i ^ 2 - (c * y i + ∑ a, y (Γ.src a) * y (Γ.tgt a)) = _
  ring

/-- A vertex with four neighbours, or two vertices with three neighbours. Three paths with at least
two vertices each, and one more vertex `w` that is joined to a vertex `v k₀ t₀` which is not the
last one of its path. With the value `2` on the vertices between the common vertex and `v k₀ t₀` and
the value `1` on the four further neighbours the form is `0`. -/
lemma not_pos_of_extra {n : Fin 3 → ℕ} {v : Fin 3 → ℕ → I} (h : Emb Γ n v) (hn : ∀ k, 1 ≤ n k)
    {k₀ : Fin 3} {t₀ : ℕ} (ht₀ : t₀ < n k₀) {w : I} (hw : ¬ On n v w) {a₀ : A}
    (ha : Joins Γ a₀ (v k₀ t₀) w) : ∃ x : I → ℤ, x ≠ 0 ∧ form Γ x ≤ 0 := by
  classical
  obtain ⟨η, hη, hj⟩ := h.exists_edges
  let T (k : Fin 3) : ℕ := if k = k₀ then t₀ else 0
  have hT k : T k < n k := by
    by_cases hk : k = k₀
    · subst hk; simpa [T] using ht₀
    · simpa [T, hk] using Nat.lt_of_succ_le (hn k)
  let y : Option (Arm n) → ℤ
    | none => 2
    | some a => val (T a.1) (a.2 + 1)
  have hy k t (ht : t ≤ n k) : line y k t = val (T k) t := by
    rcases t with _ | t
    · simp [line, y, val]
    · have : t < n k := ht
      simp [line, y, this]
  have hy0 a : 0 ≤ y a := by
    rcases a with _ | a
    · norm_num [y]
    · change 0 ≤ val _ _
      unfold val; split_ifs <;> norm_num
  have h1 : form (starG n) y = 1 := by
    rw [form_star]
    have : ∀ k, ∑ t ∈ range (n k), (line y k (t + 1) ^ 2 - line y k t * line y k (t + 1)) = -1 := by
      intro k
      rw [← val_sum (T k) (n k) (hT k)]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.1 ht
      rw [hy k _ this.le, hy k _ this]
    rw [sum_congr rfl fun k _ => this k]
    simp [y]
  let i₀ := (starG n).tgt ⟨k₀, ⟨t₀, ht₀⟩⟩
  have hi₀ : y i₀ = 2 := by
    have := line_tgt y k₀ ⟨t₀, ht₀⟩
    rw [hy _ _ ht₀.le] at this
    rw [this]; simp [val, T]
  let y' : Option (Option (Arm n)) → ℤ := fun i => i.elim 1 y
  have h2 : form (plus (starG n) i₀) y' = 0 := by
    rw [form_plus, h1, hi₀]; norm_num
  let φ' : Option (Option (Arm n)) → I := fun i => i.elim w (Emb.φ n v)
  let η' : Option (Arm n) → A := fun a => a.elim a₀ η
  have hw' x : Emb.φ n v x ≠ w := fun e => hw ((h.on_iff w).2 ⟨x, e⟩)
  have hφ' : Function.Injective φ' := by
    rintro (_ | x) (_ | x') e
    · rfl
    · exact absurd e.symm (hw' x')
    · exact absurd e (hw' x)
    · exact congrArg some (h.φ_inj e)
  have hη0 b : η b ≠ a₀ := by
    intro e
    have := hj b
    rw [e] at this
    rcases ha with ⟨-, h3⟩ | ⟨h3, -⟩ <;> rcases this with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact hw' _ (h5.symm.trans h3)
    · exact hw' _ (h5.symm.trans h3)
    · exact hw' _ (h4.symm.trans h3)
    · exact hw' _ (h4.symm.trans h3)
  have hη' : Function.Injective η' := by
    rintro (_ | b) (_ | b') e
    · rfl
    · exact absurd e.symm (hη0 b')
    · exact absurd e (hη0 b)
    · exact congrArg some (hη e)
  refine ⟨Function.extend φ' y' 0, fun h0 => ?_, (form_part_le Γ (plus (starG n) i₀) hφ' hη' ?_ y'
    ?_).trans h2.le⟩
  · have := congrFun h0 (φ' none)
    rw [hφ'.extend_apply] at this
    exact one_ne_zero this
  · rintro (_ | b)
    · change Joins Γ a₀ w (Emb.φ n v i₀)
      rw [h.φ_tgt]; exact ha.symm
    · exact hj b
  · rintro (_ | i)
    · exact zero_le_one
    · exact hy0 i

/-- `ring.quivers.dynkin.proof`, step 2: if the form of a connected graph is positive on the
integer vectors, the graph consists of three paths with a common end. (A path is the case in which
two of them have one vertex.) -/
theorem exists_star (hc : Γ.Connected) (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Γ x) :
    ∃ n : Fin 3 → ℕ, GIso (starG n) Γ := by
  classical
  -- three paths of maximal total length, all with at least two vertices if this is possible
  let Claw : Prop := ∃ n v, Emb Γ n v ∧ ∀ k, 1 ≤ n k
  let S : Set ℕ := {m | ∃ n v, Emb Γ n v ∧ (Claw → ∀ k, 1 ≤ n k) ∧ ∑ k, n k = m}
  have hS : S.Nonempty := by
    by_cases h : Claw
    · obtain ⟨n, v, h1, h2⟩ := id h
      exact ⟨_, n, v, h1, fun _ => h2, rfl⟩
    · obtain ⟨i⟩ := hc.1
      exact ⟨_, fun _ => 0, fun _ _ => i, ⟨fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩,
        fun h' => absurd h' h, rfl⟩
  have hcard (n : Fin 3 → ℕ) : Fintype.card (Option (Arm n)) = ∑ k, n k + 1 := by simp
  have hB : BddAbove S := ⟨Fintype.card I, by
    rintro _ ⟨n, v, h, -, rfl⟩
    have := Fintype.card_le_of_injective _ h.φ_inj
    rw [hcard] at this
    omega⟩
  obtain ⟨n, v, h, hcl, hm⟩ := Nat.sSup_mem hS hB
  -- they contain all vertices
  have step : ∀ a i j, Joins Γ a i j → On n v i → On n v j := by
    rintro a i w ha ⟨k₀, t₀, ht₀, rfl⟩
    by_contra hw
    -- no path ends at `v k₀ t₀`
    have hend : ∀ k, v k (n k) ≠ v k₀ t₀ := by
      intro k e
      obtain ⟨v', h'⟩ := h.extend hw (k₀ := k) (a := a) (e ▸ ha)
      have : ∑ k', Function.update n k (n k + 1) k' ∈ S := by
        refine ⟨_, v', h', fun c k' => ?_, rfl⟩
        by_cases hk : k' = k
        · subst hk; simp
        · rw [Function.update_of_ne hk]; exact hcl c k'
      have := le_csSup hB this
      rw [← hm, ← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ n (mem_univ k),
        Function.update_self, sum_congr rfl fun k' hk' => Function.update_of_ne (ne_of_mem_erase hk') _ _]
        at this
      omega
    have ht : t₀ < n k₀ := lt_of_le_of_ne ht₀ fun e => hend k₀ (by rw [e])
    -- all paths have at least two vertices
    have hn : ∀ k, 1 ≤ n k := by
      rcases t₀ with _ | t
      · intro k
        by_contra h0
        refine hend k ?_
        rw [show n k = 0 by omega]; exact h.center _ _
      · refine hcl ⟨fun _ => 1, fun k s => if s = 0 then v k₀ (t + 1) else
          ![w, v k₀ t, v k₀ (t + 2)] k, ⟨fun _ _ => rfl, ?_, ?_, ?_⟩, fun _ => le_rfl⟩
        · intro k s _ k'
          have h1 : v k₀ t ≠ v k₀ (t + 1) := fun e => by
            have := h.line_inj (by omega) ht.le e; omega
          have h2 : v k₀ (t + 2) ≠ v k₀ (t + 1) := fun e => by
            have := h.line_inj (by omega) ht.le e; omega
          have h3 : w ≠ v k₀ (t + 1) := fun e => hw ⟨_, _, ht.le, e.symm⟩
          fin_cases k <;> simpa
        · intro k s k' s' hs hs' e
          refine ⟨?_, by omega⟩
          have h1 : v k₀ t ≠ v k₀ (t + 2) := fun e => by
            have := h.line_inj (by omega) (by omega) e; omega
          have h2 : v k₀ t ≠ w := fun e => hw ⟨_, _, by omega, e⟩
          have h3 : v k₀ (t + 2) ≠ w := fun e => hw ⟨_, _, by omega, e⟩
          fin_cases k <;> fin_cases k' <;>
            first
              | rfl
              | (exfalso; simp at e; first
                  | exact h1 e | exact h2 e | exact h3 e
                  | exact h1 e.symm | exact h2 e.symm | exact h3 e.symm)
        · intro k s hs
          obtain rfl : s = 0 := by omega
          obtain ⟨b, hb⟩ := h.edge k₀ t (by omega)
          obtain ⟨c, hc⟩ := h.edge k₀ (t + 1) ht
          fin_cases k
          · exact ⟨a, ha⟩
          · exact ⟨b, hb.symm⟩
          · exact ⟨c, hc⟩
    obtain ⟨x, hx, hx'⟩ := not_pos_of_extra h hn ht hw ha
    exact absurd (hp x hx) (not_lt.2 hx')
  have hall : ∀ i, On n v i := hc.eq_univ _ ⟨0, 0, Nat.zero_le _, rfl⟩ fun a =>
    ⟨step a _ _ (.inl ⟨rfl, rfl⟩), step a _ _ (.inr ⟨rfl, rfl⟩)⟩
  have hφ : Function.Bijective (Emb.φ n v) := ⟨h.φ_inj, fun i => (h.on_iff i).1 (hall i)⟩
  obtain ⟨η, hη, hj⟩ := h.exists_edges
  -- one more edge would close a path; with the value `1` everywhere the form would be `≤ 0`
  have hη' : Function.Surjective η := by
    by_contra hs
    have h1 := Fintype.card_lt_of_injective_not_surjective η hη hs
    have h2 := Fintype.card_of_bijective hφ
    rw [hcard] at h2
    have h3 : Fintype.card (Arm n) = ∑ k, n k := by simp
    obtain ⟨i⟩ := hc.1
    have := hp (fun _ => 1) fun h0 => one_ne_zero (congrFun h0 i)
    simp only [form, one_pow, mul_one, sum_const, card_univ, nsmul_eq_mul] at this
    omega
  exact ⟨n, Equiv.ofBijective _ hφ, Equiv.ofBijective _ ⟨hη, hη'⟩, hj⟩

end Arche.Lessons.Quivers.Forbidden
