import Arche.Lessons.Quivers.Roots
import Mathlib.GroupTheory.OrderOfElement

/-! `ring.quivers.gabriel.proof`, step 3: the vertices are numbered, and the maps `s_i` are applied
in the order `1, 2, …, n, 1, 2, …`. A nonnegative vector becomes negative somewhere. -/

namespace Arche.Lessons.Quivers.Walk

open Finset Roots

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {Q : Quiv I A}

omit [DecidableEq I] in
/-- Step 3: the vertices have numbers `0, …, n - 1` such that every arrow goes from a larger to a
smaller number. In a set of vertices each of which is the end of an arrow from the set, the vector
with the value `1` on the set would have `q ≤ 0`. -/
lemma exists_numbering (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Q x) :
    ∃ num : I ≃ Fin (Fintype.card I), ∀ a, num (Q.tgt a) < num (Q.src a) := by
  classical
  have key : ∀ (m : ℕ) (S : Finset I), S.card = m → ∃ f : I → ℕ, (∀ i ∈ S, f i < m) ∧
      Set.InjOn f S ∧ ∀ a, Q.src a ∈ S → Q.tgt a ∈ S → f (Q.tgt a) < f (Q.src a) := by
    intro m
    induction m with
    | zero =>
      intro S hS
      obtain rfl := card_eq_zero.1 hS
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    | succ m ih =>
      intro S hS
      obtain ⟨i, hi, hin⟩ : ∃ i ∈ S, ∀ a, Q.tgt a = i → Q.src a ∉ S := by
        by_contra h
        push Not at h
        choose g hg hg' using h
        have hne : S.Nonempty := card_pos.1 (by omega)
        obtain ⟨j, hj⟩ := hne
        have h1 := hp (fun i => if i ∈ S then 1 else 0) fun h0 => by
          have := congrFun h0 j
          simp [hj] at this
        have h2 : (S.card : ℤ) ≤ ∑ a, (if Q.src a ∈ S then (1 : ℤ) else 0) *
            (if Q.tgt a ∈ S then 1 else 0) := by
          let e : S → A := fun i => g i i.2
          have he : Function.Injective e := fun i j h => Subtype.ext (by
            rw [← hg i i.2, ← hg j j.2]; exact congrArg Q.tgt h)
          calc (S.card : ℤ) = ∑ b ∈ univ.image e, 1 := by simp [card_image_of_injective _ he]
            _ = ∑ b ∈ univ.image e, (if Q.src b ∈ S then (1 : ℤ) else 0) *
                (if Q.tgt b ∈ S then 1 else 0) := by
              refine sum_congr rfl fun b hb => ?_
              obtain ⟨i, -, rfl⟩ := mem_image.1 hb
              simp only [e, hg i i.2, hg' i i.2, i.2, ite_true, mul_one]
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => by
              split_ifs <;> norm_num
        have h3 : ∑ i, (if i ∈ S then (1 : ℤ) else 0) ^ 2 = S.card := by simp
        change 0 < ∑ i, (if i ∈ S then (1 : ℤ) else 0) ^ 2 - ∑ a, (if Q.src a ∈ S then (1 : ℤ) else 0) *
          (if Q.tgt a ∈ S then 1 else 0) at h1
        rw [h3] at h1
        omega
      obtain ⟨f, h1, h2, h3⟩ := ih (S.erase i) (by rw [card_erase_of_mem hi, hS]; rfl)
      refine ⟨Function.update f i m, fun j hj => ?_, fun j hj j' hj' e => ?_, fun a ha ha' => ?_⟩
      · by_cases h : j = i
        · subst h; simp
        · rw [Function.update_of_ne h]
          exact (h1 j (mem_erase.2 ⟨h, hj⟩)).trans (Nat.lt_succ_self _)
      · by_cases h : j = i <;> by_cases h' : j' = i
        · rw [h, h']
        · rw [h, Function.update_self, Function.update_of_ne h'] at e
          exact absurd (h1 j' (mem_erase.2 ⟨h', hj'⟩)) (by omega)
        · rw [h', Function.update_self, Function.update_of_ne h] at e
          exact absurd (h1 j (mem_erase.2 ⟨h, hj⟩)) (by omega)
        · rw [Function.update_of_ne h, Function.update_of_ne h'] at e
          exact h2 (mem_erase.2 ⟨h, hj⟩) (mem_erase.2 ⟨h', hj'⟩) e
      · have ht : Q.tgt a ≠ i := fun h => hin a h ha
        have ht' := mem_erase.2 ⟨ht, ha'⟩
        rw [Function.update_of_ne ht]
        by_cases h : Q.src a = i
        · rw [h, Function.update_self]; exact h1 _ ht'
        · rw [Function.update_of_ne h]; exact h3 a (mem_erase.2 ⟨h, ha⟩) ht'
  obtain ⟨f, h1, h2, h3⟩ := key _ univ rfl
  let g : I → Fin (Fintype.card I) := fun i => ⟨f i, h1 i (mem_univ _)⟩
  have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j h => h2 (mem_coe.2 (mem_univ _)) (mem_coe.2 (mem_univ _)) (congrArg Fin.val h),
      by simp⟩
  exact ⟨Equiv.ofBijective g hg, fun a => h3 a (mem_univ _) (mem_univ _)⟩

/-- The vertex of the step `k`, counted from `0`. -/
def vtx [Nonempty I] (num : I ≃ Fin (Fintype.card I)) (k : ℕ) : I :=
  num.symm ⟨k % Fintype.card I, Nat.mod_lt _ Fintype.card_pos⟩

variable (Q) in
/-- The result of `r` steps that begin with the step `k`. -/
def after [Nonempty I] (num : I ≃ Fin (Fintype.card I)) : ℕ → ℕ → (I → ℤ) →ₗ[ℤ] (I → ℤ)
  | _, 0 => LinearMap.id
  | k, r + 1 => after num (k + 1) r ∘ₗ s Q (vtx num k)

section Walk
variable [Nonempty I] {num : I ≃ Fin (Fintype.card I)}

lemma after_succ (k r : ℕ) (d : I → ℤ) :
    after Q num k (r + 1) d = s Q (vtx num (k + r)) (after Q num k r d) := by
  induction r generalizing k d with
  | zero => rfl
  | succ r ih =>
    change after Q num (k + 1) (r + 1) (s Q _ d) = _
    rw [ih, Nat.add_right_comm]; rfl

lemma after_add (k r t : ℕ) (d : I → ℤ) :
    after Q num k (r + t) d = after Q num (k + r) t (after Q num k r d) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← add_assoc, after_succ, ih, after_succ, add_assoc]

omit [DecidableEq I] in
lemma vtx_add (k : ℕ) : vtx num (k + Fintype.card I) = vtx num k := by
  unfold vtx; congr 2; exact Nat.add_mod_right _ _

lemma after_period (k r : ℕ) (d : I → ℤ) :
    after Q num (k + Fintype.card I) r d = after Q num k r d := by
  induction r with
  | zero => rfl
  | succ r ih => rw [after_succ, after_succ, ih, Nat.add_right_comm, vtx_add]

variable (Q num) in
/-- The map `c = s_n ⋯ s_1`. -/
def c : (I → ℤ) →ₗ[ℤ] (I → ℤ) := after Q num 0 (Fintype.card I)

lemma after_mul (j : ℕ) (d : I → ℤ) : after Q num 0 (Fintype.card I * j) d = (c Q num ^ j) d := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : ∀ (j r : ℕ) (d : I → ℤ),
        after Q num (0 + Fintype.card I * j) r d = after Q num 0 r d := by
      intro j r d
      induction j with
      | zero => rfl
      | succ j ih => rw [Nat.mul_succ, ← add_assoc, after_period, ih]
    rw [Nat.mul_succ, after_add, h, ih, pow_succ']; rfl

variable (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Q x)
include hp

lemma form_after (k r : ℕ) (d : I → ℤ) : form Q (after Q num k r d) = form Q d := by
  induction r with
  | zero => rfl
  | succ r ih => rw [after_succ, form_s hp, ih]

lemma after_inj (k r : ℕ) : Function.Injective (after Q num k r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih =>
    intro d d' h
    rw [after_succ, after_succ] at h
    exact ih (by rw [← s_s hp (vtx num (k + r)) (after Q num k r d), h, s_s hp])

/-- A power of `c` is the identity, since `c` permutes the finite set `Φ`, which contains the
basis. -/
lemma exists_pow (hc : Q.Connected) : ∃ h, 0 < h ∧ c Q num ^ h = 1 := by
  have : Finite {d : I → ℤ | form Q d = 1} := finite_roots hc hp
  let f : {d : I → ℤ | form Q d = 1} → {d : I → ℤ | form Q d = 1} :=
    fun d => ⟨c Q num d, (form_after hp _ _ _).trans d.2⟩
  have hf : Function.Injective f := fun d d' h =>
    Subtype.ext (after_inj hp _ _ (congrArg Subtype.val h))
  let π : Equiv.Perm {d : I → ℤ | form Q d = 1} :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  obtain ⟨h, h0, h1⟩ := (isOfFinOrder_of_finite π).exists_pow_eq_one
  have h2 (j : ℕ) (d : {d : I → ℤ | form Q d = 1}) : ((π ^ j) d : I → ℤ) = (c Q num ^ j) d := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change c Q num ((π ^ j) d) = c Q num ((c Q num ^ j) d)
      rw [ih]
  refine ⟨h, h0, LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_⟩
  have h3 := h2 h ⟨Pi.single i 1, form_single hp i⟩
  rw [h1] at h3
  exact h3.symm

omit hp in
/-- A vector that `c` fixes is fixed by all `s_i`, since `s_i` changes only the coordinate `i`. -/
lemma fixed {x : I → ℤ} (hx : c Q num x = x) (i : I) : s Q i x = x := by
  -- after the step `m` the coordinate of its vertex does not change any more
  have hv {m m' : ℕ} (h : m < m') (h' : m' < Fintype.card I) : vtx num m ≠ vtx num m' := by
    intro e
    have := congrArg Fin.val (num.symm.injective e)
    simp only [Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt (h.trans h')] at this
    omega
  have h1 (m : ℕ) (hm : m < Fintype.card I) : ∀ t, m + 1 + t ≤ Fintype.card I →
      after Q num 0 (m + 1 + t) x (vtx num m) = after Q num 0 (m + 1) x (vtx num m) := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      rw [← add_assoc, after_succ, s_ne _ (hv (by omega) (by omega)), ih (by omega)]
  have h2 (m : ℕ) : m ≤ Fintype.card I → after Q num 0 m x = x := by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      have h3 := ih (by omega)
      have h4 := h1 m hm (Fintype.card I - (m + 1)) (by omega)
      rw [Nat.add_sub_cancel' hm] at h4
      change c Q num x _ = _ at h4
      rw [hx] at h4
      rw [after_succ, zero_add, h3] at h4 ⊢
      funext j
      by_cases hj : j = vtx num m
      · subst hj; exact h4.symm
      · exact s_ne _ hj _
  have h3 := after_succ (Q := Q) (num := num) 0 (num i) x
  rw [h2 _ (num i).2, h2 _ (num i).2.le, zero_add] at h3
  have h4 : vtx num (num i) = i := by
    unfold vtx
    simp only [Nat.mod_eq_of_lt (num i).2]
    exact num.symm_apply_apply i
  rw [h4] at h3
  exact h3.symm

/-- `ring.quivers.gabriel.proof`, step 3: the sequence that begins with a nonnegative vector
`d ≠ 0` contains a vector with a negative coordinate. -/
theorem exists_neg (hc : Q.Connected) {d : I → ℤ} (hd : d ≠ 0) (hd0 : 0 ≤ d) :
    ∃ r, ¬ 0 ≤ after Q num 0 r d := by
  by_contra hall
  push Not at hall
  obtain ⟨h, h0, h1⟩ := exists_pow (num := num) hp hc
  let x := ∑ j ∈ range h, (c Q num ^ j) d
  have hcx : c Q num x = x := by
    have h2 := sum_range_succ (fun j => (c Q num ^ j) d) h
    rw [sum_range_succ', h1] at h2
    change c Q num (∑ j ∈ range h, (c Q num ^ j) d) = ∑ j ∈ range h, (c Q num ^ j) d
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (add_right_cancel h2)
    rw [pow_succ']; rfl
  have hB i : B Q x (Pi.single i 1) = 0 := by
    have h2 := fixed hcx i
    rw [s_eq] at h2
    have h3 := congrFun (sub_eq_self.1 h2) i
    simpa using h3
  have hx : form Q x = 0 := by
    have h2 := B_sum Q x univ x fun i => Pi.single i 1
    have h3 : ∑ i, x i • (Pi.single i 1 : I → ℤ) = x := by
      funext j
      rw [Finset.sum_apply, sum_eq_single j] <;> simp +contextual
    rw [h3, B_self, sum_eq_zero fun i _ => by rw [hB, mul_zero]] at h2
    omega
  have hx0 : x = 0 := by
    by_contra h2
    exact absurd (hp x h2) (by omega)
  -- but `x` is at least `d`
  have h2 : d ≤ x := by
    have h3 := single_le_sum (f := fun j => (c Q num ^ j) d) (s := range h)
      (fun j _ => by rw [← after_mul]; exact hall _) (mem_range.2 h0)
    exact h3
  exact hd (le_antisymm (hx0 ▸ h2) hd0)

end Walk

end Arche.Lessons.Quivers.Walk
