import Arche.Lessons.Quivers.Bars

/-! Representations of a line, steps 1 and 2: the intervals are indecomposable and pairwise not
isomorphic, and those that end at the last vertex are totally ordered by homomorphisms. -/

namespace Arche.Lessons.Quivers.IntervalOrder

open Rep Adapted

universe u
variable {K : Type u} [Field K] {n : ℕ} {Q : Quiv (Fin n) (Fin (n - 1))}

/-- The arrow with the number `a` joins `a` and `a + 1`, in one of the two directions. The
vertices are numbered from `0`. -/
def IsLine (Q : Quiv (Fin n) (Fin (n - 1))) : Prop :=
  ∀ a, ((Q.src a : ℕ) = a ∧ (Q.tgt a : ℕ) = a + 1) ∨ ((Q.src a : ℕ) = a + 1 ∧ (Q.tgt a : ℕ) = a)

lemma IsLine.op (h : IsLine Q) : IsLine Q.op := fun a => (h a).symm.imp And.symm And.symm

/-- The representation `[i, j]`. -/
@[reducible] noncomputable def interval (Q : Quiv (Fin n) (Fin (n - 1))) (i j : Fin n) : Rep K Q :=
  thin Q fun k => i ≤ k ∧ k ≤ j

/-! ### Step 1 -/

/-- A property of the living vertices that passes along the arrows in both directions. -/
lemma walk (hQ : IsLine Q) {i j : Fin n} (R : Fin n → Prop) (h0 : R i)
    (h : ∀ a, i ≤ Q.src a → Q.src a ≤ j → i ≤ Q.tgt a → Q.tgt a ≤ j → (R (Q.src a) ↔ R (Q.tgt a))) :
    ∀ k, i ≤ k → k ≤ j → R k := by
  have key : ∀ (d : ℕ) (k : Fin n), (k : ℕ) = i + d → k ≤ j → R k := by
    intro d
    induction d with
    | zero => intro k hk _; rwa [show k = i from Fin.ext (by simpa using hk)]
    | succ d ih =>
      intro k hk hkj
      have hkj' : (k : ℕ) ≤ j := hkj
      have hkn := k.2
      let l : Fin n := ⟨i + d, by omega⟩
      have hl := ih l rfl (by change (i : ℕ) + d ≤ j; omega)
      let a : Fin (n - 1) := ⟨i + d, by omega⟩
      have ha : (a : ℕ) = i + d := rfl
      have hl' : (l : ℕ) = i + d := rfl
      rcases hQ a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : Q.src a = l := Fin.ext (by omega)
        have e2 : Q.tgt a = k := Fin.ext (by omega)
        have := h a
        rw [e1, e2] at this
        refine (this ?_ ?_ ?_ ?_).1 hl <;> rw [Fin.le_def] <;> omega
      · have e1 : Q.src a = k := Fin.ext (by omega)
        have e2 : Q.tgt a = l := Fin.ext (by omega)
        have := h a
        rw [e1, e2] at this
        refine (this ?_ ?_ ?_ ?_).2 hl <;> rw [Fin.le_def] <;> omega
  intro k h1 h2
  have h1' : (i : ℕ) ≤ k := h1
  exact key (k - i) k (by omega) h2

/-- Step 1, first part: in a decomposition each vertex belongs to only one summand, and
neighbouring vertices belong to the same one. -/
theorem interval_indec (hQ : IsLine Q) {i j : Fin n} (hij : i ≤ j) :
    (interval Q i j : Rep K Q).Indec := by
  have line (k : Fin n) (hk : i ≤ k ∧ k ≤ j) (T : Submodule K ((interval Q i j : Rep K Q).obj k)) :
      T = ⊥ ∨ T = ⊤ := by
    by_cases hT : T = ⊥
    · exact .inl hT
    right
    obtain ⟨z, hz, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
    have h1 : z ⟨(), hk⟩ ≠ 0 := fun h => h0 (funext fun ⟨_, _⟩ => h)
    rw [eq_top_iff]
    intro y _
    have : y = (y ⟨(), hk⟩ / z ⟨(), hk⟩) • z := by
      funext ⟨_, _⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    rw [this]
    exact T.smul_mem _ hz
  have ne (k : Fin n) (hk : i ≤ k ∧ k ≤ j) :
      (⊤ : Submodule K ((interval Q i j : Rep K Q).obj k)) ≠ ⊥ := by
    intro h
    have : (fun _ => 1 : (interval Q i j : Rep K Q).obj k) ∈ (⊥ : Submodule K _) := h ▸ trivial
    exact one_ne_zero (congrFun ((Submodule.mem_bot K).1 this) ⟨(), hk⟩)
  refine indec_of_sub (fun z => ?_) fun T U hT hU h => ?_
  · have := z i
    exact ne i ⟨le_rfl, hij⟩ (Submodule.eq_bot_of_subsingleton)
  -- the arrows between living vertices transport the vanishing in both directions
  have main (T U : ∀ k, Submodule K ((interval Q i j : Rep K Q).obj k))
      (hT : ∀ a, ∀ x ∈ T (Q.src a), (interval Q i j : Rep K Q).map a x ∈ T (Q.tgt a))
      (hU : ∀ a, ∀ x ∈ U (Q.src a), (interval Q i j : Rep K Q).map a x ∈ U (Q.tgt a))
      (h : ∀ k, IsCompl (T k) (U k)) (h0 : T i = ⊥) : ∀ k, T k = ⊥ := by
    have key := walk hQ (i := i) (j := j) (fun k => T k = ⊥) h0 ?_
    · intro k
      by_cases hk : i ≤ k ∧ k ≤ j
      · exact key k hk.1 hk.2
      · rw [eq_bot_iff]
        intro z _
        exact (Submodule.mem_bot K).2 (funext fun u => absurd u.2 hk)
    · intro a h1 h2 h3 h4
      have hs : i ≤ Q.src a ∧ Q.src a ≤ j := ⟨h1, h2⟩
      have ht : i ≤ Q.tgt a ∧ Q.tgt a ≤ j := ⟨h3, h4⟩
      have one : (interval Q i j : Rep K Q).map a (fun _ => 1) = fun _ => 1 := by
        funext u; simp [hs]
      have mem (T : ∀ k, Submodule K ((interval Q i j : Rep K Q).obj k))
          (hT : ∀ a, ∀ x ∈ T (Q.src a), (interval Q i j : Rep K Q).map a x ∈ T (Q.tgt a))
          (h : T (Q.src a) = ⊤) : T (Q.tgt a) ≠ ⊥ := by
        intro h'
        have := hT a (fun _ => 1) (h ▸ trivial)
        rw [one, h'] at this
        exact one_ne_zero (congrFun ((Submodule.mem_bot K).1 this) ⟨(), ht⟩)
      constructor
      · intro hb
        have hU' : U (Q.src a) = ⊤ := by simpa [hb] using (h (Q.src a)).sup_eq_top
        rcases line _ ht (U (Q.tgt a)) with h5 | h5
        · exact absurd h5 (mem U hU hU')
        · simpa [h5] using (h (Q.tgt a)).inf_eq_bot
      · intro hb
        rcases line _ hs (T (Q.src a)) with h5 | h5
        · exact h5
        · exact absurd hb (mem T hT h5)
  rcases line i ⟨le_rfl, hij⟩ (T i) with h0 | h0
  · exact .inl (main T U hT hU h h0)
  · exact .inr (main U T hU hT (fun k => (h k).symm) (by simpa [h0] using (h i).inf_eq_bot))

/-- Step 1, second part: different intervals have different dimension vectors. -/
theorem interval_inj {i j i' j' : Fin n} (hij : i ≤ j) (hij' : i' ≤ j')
    (h : (interval Q i j : Rep K Q).Iso (interval Q i' j')) : i = i' ∧ j = j' := by
  obtain ⟨e, -⟩ := h
  have key {i j i' j' : Fin n}
      (e : ∀ k, (interval Q i j : Rep K Q).obj k ≃ₗ[K] (interval Q i' j' : Rep K Q).obj k)
      (k : Fin n) (hk : i ≤ k ∧ k ≤ j) : i' ≤ k ∧ k ≤ j' := by
    by_contra h
    have h1 : e k (fun _ => 1) = e k 0 := funext fun u => absurd u.2 h
    exact one_ne_zero (congrFun ((e k).injective h1) ⟨(), hk⟩)
  have h1 := key e i ⟨le_rfl, hij⟩
  have h2 := key e j ⟨hij, le_rfl⟩
  have h3 := key (fun k => (e k).symm) i' ⟨le_rfl, hij'⟩
  have h4 := key (fun k => (e k).symm) j' ⟨hij', le_rfl⟩
  exact ⟨le_antisymm h3.1 h1.1, le_antisymm h2.2 h4.2⟩

/-! ### Step 2: the order of the intervals that end at the last vertex -/

/-- The arrow between `j - 1` and `j` goes to `j`. -/
def Up (Q : Quiv (Fin n) (Fin (n - 1))) (j : ℕ) : Prop :=
  ∃ a, (Q.src a : ℕ) + 1 = j ∧ (Q.tgt a : ℕ) = j

open Classical in
/-- A number that describes the order: `[i, e] ≤ [j, e]` means `key i ≤ key j`. -/
noncomputable def key (Q : Quiv (Fin n) (Fin (n - 1))) (j : ℕ) : ℤ :=
  if Up Q j then -2 ^ j else 2 ^ j

lemma key_up {i j : ℕ} (h : i < j) (hj : Up Q j) : key Q j < key Q i := by
  have : (2 : ℤ) ^ i < 2 ^ j := pow_lt_pow_right₀ (by norm_num) h
  have : (0 : ℤ) < 2 ^ i := by positivity
  simp only [key, hj, ite_true]
  split_ifs <;> linarith

lemma key_down {i j : ℕ} (h : i < j) (hj : ¬ Up Q j) : key Q i < key Q j := by
  have : (2 : ℤ) ^ i < 2 ^ j := pow_lt_pow_right₀ (by norm_num) h
  have : (0 : ℤ) < 2 ^ i := by positivity
  simp only [key, hj, ite_false]
  split_ifs <;> linarith

lemma up_iff (hQ : IsLine Q) (a : Fin (n - 1)) : Up Q (a + 1) ↔ (Q.src a : ℕ) = a := by
  constructor
  · rintro ⟨b, h1, h2⟩
    have hb := hQ b
    have ha := hQ a
    have : a = b := Fin.ext (by omega)
    subst this
    omega
  · intro h
    have := hQ a
    exact ⟨a, by omega, by omega⟩

/-- Step 2: for `i ≠ j` there is a homomorphism `[i, e] → [j, e]` that is the identity at the last
vertex `e` exactly if `key i < key j`. So there is one in exactly one of the two directions, and
these homomorphisms order the intervals totally. -/
theorem hom_iff (hQ : IsLine Q) {i j e : Fin n} (he : (e : ℕ) + 1 = n) (hij : i ≠ j) :
    (∃ f, IsHom (interval Q i e : Rep K Q) (interval Q j e) f ∧
      ∀ z, ext (Q := Q) (fun k => j ≤ k ∧ k ≤ e) e (f e z) =
        ext (Q := Q) (fun k => i ≤ k ∧ k ≤ e) e z) ↔ key Q i < key Q j := by
  classical
  have le_e (k : Fin n) : k ≤ e := by rw [Fin.le_def]; omega
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  constructor
  · rintro ⟨f, hf, h1⟩
    by_contra hk
    -- `f` is the identity at all vertices where both intervals live
    have all : ∀ (d : ℕ) (k : Fin n), (k : ℕ) + d = e → i ≤ k → j ≤ k → ∀ z,
        ext (Q := Q) (fun k => j ≤ k ∧ k ≤ e) k (f k z) =
          ext (Q := Q) (fun k => i ≤ k ∧ k ≤ e) k z := by
      intro d
      induction d with
      | zero => intro k hk _ _; rw [show k = e from Fin.ext (by simpa using hk)]; exact h1
      | succ d ih =>
        intro k hk hik hjk
        let l : Fin n := ⟨k + 1, by omega⟩
        have hl' : (l : ℕ) = k + 1 := rfl
        have hil : i ≤ l := by rw [Fin.le_def] at *; omega
        have hjl : j ≤ l := by rw [Fin.le_def] at *; omega
        have hl := ih l (by omega) hil hjl
        let a : Fin (n - 1) := ⟨k, by omega⟩
        have ha : (a : ℕ) = k := rfl
        rcases hQ a with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · have e1 : Q.src a = k := Fin.ext (by omega)
          have e2 : Q.tgt a = l := Fin.ext (by omega)
          rw [← e1] at hik hjk ⊢
          rw [← e2] at hil hjl hl
          intro z
          have h4 := ext_map (Q := Q) (K := K) (P := fun k => j ≤ k ∧ k ≤ e) a (f _ z)
            ⟨hjl, le_e _⟩
          rw [← h4, hf a z, hl]
          exact ext_map (Q := Q) (P := fun k => i ≤ k ∧ k ≤ e) a z ⟨hil, le_e _⟩
        · have e1 : Q.src a = l := Fin.ext (by omega)
          have e2 : Q.tgt a = k := Fin.ext (by omega)
          rw [← e2] at hik hjk ⊢
          rw [← e1] at hil hjl hl
          intro z
          let z' : (interval Q i e : Rep K Q).obj (Q.src a) := fun _ => z ⟨(), hik, le_e _⟩
          have hz : (interval Q i e : Rep K Q).map a z' = z := by
            funext ⟨_, _⟩; simp [z', hil, le_e]
          rw [← hz, ← hf a z']
          refine (ext_map (Q := Q) (P := fun k => j ≤ k ∧ k ≤ e) a (f _ z') ⟨hjk, le_e _⟩).trans ?_
          rw [hl]
          exact (ext_map (Q := Q) (P := fun k => i ≤ k ∧ k ≤ e) a z' ⟨hik, le_e _⟩).symm
    -- the arrow before the larger one of `i` and `j` gives a contradiction
    rcases Nat.lt_or_gt_of_ne hij' with h | h
    · have hu : Up Q j := by
        by_contra hu; exact hk (key_down h hu)
      obtain ⟨a, h2, h3⟩ := hu
      have e2 : Q.tgt a = j := Fin.ext h3
      have hi : i ≤ Q.src a := by rw [Fin.le_def]; omega
      have hi' : i ≤ Q.tgt a := by rw [Fin.le_def]; omega
      have hj : ¬ j ≤ Q.src a := by rw [Fin.le_def]; omega
      have h4 := hf a fun _ => 1
      have h5 := all (e - j) (Q.tgt a) (by have := le_e j; rw [Fin.le_def] at this; omega) hi'
        e2.ge ((interval Q i e : Rep K Q).map a fun _ => 1)
      rw [← h4, ext_map (Q := Q) (P := fun k => i ≤ k ∧ k ≤ e) a _ ⟨hi', le_e _⟩] at h5
      rw [ext_map (Q := Q) (P := fun k => j ≤ k ∧ k ≤ e) a _ ⟨e2.ge, le_e _⟩] at h5
      simp [ext, hj, hi, le_e] at h5
    · have hu : ¬ Up Q i := fun hu => hk (key_up h hu)
      let a : Fin (n - 1) := ⟨i - 1, by omega⟩
      have ha : (a : ℕ) + 1 = i := by change (i : ℕ) - 1 + 1 = i; omega
      rw [← ha, up_iff hQ] at hu
      have hl := (hQ a).resolve_left fun h => hu h.1
      have e1 : Q.src a = i := Fin.ext (by omega)
      have hi : ¬ i ≤ Q.tgt a := by rw [Fin.le_def]; omega
      have hj : j ≤ Q.src a := by rw [Fin.le_def]; omega
      have hj' : j ≤ Q.tgt a := by rw [Fin.le_def]; omega
      have h4 := hf a fun _ => 1
      have h5 := all (e - i) (Q.src a) (by have := le_e i; rw [Fin.le_def] at this; omega) e1.ge
        hj fun _ => 1
      have h6 : (interval Q i e : Rep K Q).map a (fun _ => 1) = 0 :=
        funext fun u => absurd u.2.1 hi
      rw [h6, map_zero] at h4
      rw [← ext_map (Q := Q) (P := fun k => j ≤ k ∧ k ≤ e) a _ ⟨hj', le_e _⟩] at h5
      have h7 : (interval Q j e : Rep K Q).map a (f _ fun _ => 1) = 0 := h4
      rw [h7, map_zero] at h5
      simp [ext, e1, le_e] at h5
  · intro hk
    refine ⟨fun k => LinearMap.pi fun _ => ext (Q := Q) (fun k => i ≤ k ∧ k ≤ e) k, ?_, ?_⟩
    · intro a z
      funext ⟨_, hjt, _⟩
      have hjt' : (j : ℕ) ≤ Q.tgt a := hjt
      have ha := hQ a
      have hup := up_iff hQ a
      by_cases hi : i ≤ Q.tgt a <;> by_cases hj : j ≤ Q.src a
      · refine Eq.trans ?_ (ext_map (Q := Q) (P := fun k => i ≤ k ∧ k ≤ e) a z ⟨hi, le_e _⟩).symm
        simp [hj, le_e]
      · refine Eq.trans ?_ (ext_map (Q := Q) (P := fun k => i ≤ k ∧ k ≤ e) a z ⟨hi, le_e _⟩).symm
        -- here `j` is the target, and `i` is not the smaller one
        have : ¬ i ≤ Q.src a := by
          intro h
          rw [Fin.le_def] at h hj hi
          have e1 : (j : ℕ) = a + 1 := by omega
          have := key_up (Q := Q) (i := i) (j := j) (by omega) (by rw [e1, hup]; omega)
          omega
        simp [hj, ext, this]
      · have : ¬ i ≤ Q.src a := by
          intro h
          rw [Fin.le_def] at h hj hi
          have e1 : (i : ℕ) = a + 1 := by omega
          have := key_down (Q := Q) (i := j) (j := i) (by omega) (by rw [e1, hup]; omega)
          omega
        simp [hj, ext, this, hi, le_e]
      · simp [hj, ext, hi]
    · intro z
      rw [ext_of ⟨le_e j, le_rfl⟩]; rfl

end Arche.Lessons.Quivers.IntervalOrder
