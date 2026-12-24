import Arche.Lessons.Braids.Simple
import Mathlib.Data.Set.Finite.List

/-! # Garside's theorem -/

namespace Arche.Lessons.Braids.Garside

open Equiv Simple

variable {n : ℕ}

/-! ### Words and moves -/

/-- One application of one of Artin's relations inside a positive word, in either direction. -/
def Step (a b : List (Fin (n - 1))) : Prop :=
  ∃ x y u v : List (Fin (n - 1)),
    (ArtinRel n (.ofList u) (.ofList v) ∨ ArtinRel n (.ofList v) (.ofList u)) ∧
      a = x ++ u ++ y ∧ b = x ++ v ++ y

abbrev Moves : List (Fin (n - 1)) → List (Fin (n - 1)) → Prop := Relation.ReflTransGen Step

lemma Step.symm {a b : List (Fin (n - 1))} (h : Step a b) : Step b a := by
  obtain ⟨x, y, u, v, h, rfl, rfl⟩ := h
  exact ⟨x, y, v, u, h.symm, rfl, rfl⟩

lemma Step.context {a b : List (Fin (n - 1))} (h : Step a b) (p q : List (Fin (n - 1))) :
    Step (p ++ a ++ q) (p ++ b ++ q) := by
  obtain ⟨x, y, u, v, h, rfl, rfl⟩ := h
  exact ⟨p ++ x, y ++ q, u, v, h, by simp, by simp⟩

lemma Moves.symm {a b : List (Fin (n - 1))} (h : Moves a b) : Moves b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.symm ih

lemma Moves.context {a b : List (Fin (n - 1))} (h : Moves a b) (p q : List (Fin (n - 1))) :
    Moves (p ++ a ++ q) (p ++ b ++ q) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.context p q)

lemma Step.word_eq {a b : List (Fin (n - 1))} (h : Step a b) : word a = word b := by
  obtain ⟨x, y, u, v, h, rfl, rfl⟩ := h
  have : word u = word v := by
    rw [word_eq_mk, word_eq_mk]
    rcases h with h | h
    · exact PresentedMonoid.mk_eq_mk_of_rel h
    · exact (PresentedMonoid.mk_eq_mk_of_rel h).symm
  simp [this]

/-- Two words have the same product in `B_n⁺` exactly if they are connected by a chain of moves. -/
lemma word_eq_iff (a b : List (Fin (n - 1))) : word a = word b ↔ Moves a b := by
  constructor
  · intro h
    rw [word_eq_mk, word_eq_mk, PresentedMonoid.mk_eq_mk_iff] at h
    have key : ∀ x y : FreeMonoid (Fin (n - 1)), ConGen.Rel (ArtinRel n) x y →
        Moves x.toList y.toList := by
      intro x y h
      induction h with
      | of x y h => exact .single ⟨[], [], x.toList, y.toList, Or.inl h, by simp, by simp⟩
      | refl x => exact .refl
      | symm _ ih => exact Moves.symm ih
      | trans _ _ h k => exact h.trans k
      | @mul w x y z _ _ h k =>
        have h1 := Moves.context h [] y.toList
        have h2 := Moves.context k x.toList []
        simp only [List.nil_append, List.append_nil] at h1 h2
        simpa using h1.trans h2
    exact key _ _ h
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans h.word_eq

/-! ### The common multiple of two generators -/

/-- `r(sᵢΔᵢⱼ)`. -/
def t (i j : Fin (n - 1)) : Positive n := r (s i * dl i j)

lemma t_eq (i j : Fin (n - 1)) : t i j = word (dlTail i j) := by
  have h : (i :: dlTail i j).length = ell (pw (i :: dlTail i j)) := by
    rw [ell_dl, pw_dlTail]
  have := r_pw (reduced_tail h).1
  rw [← this, t, ← pw_dlTail, pw_cons, ← mul_assoc, s_sq, one_mul]

lemma r_dl (i j : Fin (n - 1)) : r (dl i j) = pσ i * t i j := by
  rw [t_eq, ← word_cons, ← pw_dlTail, r_pw]
  rw [ell_dl, pw_dlTail]

@[simp] lemma t_self (i : Fin (n - 1)) : t i i = 1 := by simp [t_eq, dlTail]

/-- `r(sᵢz) = r(sᵢΔᵢⱼ) r(Δᵢⱼ⁻¹z)` if `Δᵢⱼ ⪯ z`. -/
lemma r_tail {i j : Fin (n - 1)} {z : Perm (Fin n)} (h : Pre (dl i j) z) :
    r (s i * z) = t i j * r ((dl i j)⁻¹ * z) := by
  have hz : Pre (s i) (s i * (s i * z)) := by
    rw [← mul_assoc, s_sq, one_mul]; exact pre_trans (s_pre_dl i j) h
  have : Pre (s i * dl i j) (s i * z) := (pre_shift hz).2 (by
    simp only [← mul_assoc, s_sq, one_mul]; exact ⟨s_pre_dl i j, h⟩)
  rw [r_pre this, t]
  congr 2
  simp [mul_assoc, ← mul_assoc (s i) (s i)]

lemma dlTail_far {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    dlTail i j = [j] ∧ dlTail j i = [i] := by
  have e : i ≠ j := by rintro rfl; omega
  unfold dlTail
  constructor
  · rw [ite_eq_right e, ite_eq_right (by omega)]
  · rw [ite_eq_right e.symm, ite_eq_right (by omega)]

lemma dlTail_near {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    dlTail i j = [j, i] ∧ dlTail j i = [i, j] := by
  have e : i ≠ j := by rintro rfl; omega
  unfold dlTail
  constructor
  · rw [ite_eq_right e, ite_eq_left (by omega)]
  · rw [ite_eq_right e.symm, ite_eq_left (by omega)]

/-- Artin's relations replace one word for `Δᵢⱼ` by the other one. -/
lemma artin_iff (u v : List (Fin (n - 1))) :
    (ArtinRel n (.ofList u) (.ofList v) ∨ ArtinRel n (.ofList v) (.ofList u)) ↔
      ∃ j k, j ≠ k ∧ u = j :: dlTail j k ∧ v = k :: dlTail k j := by
  have split (u v : List (Fin (n - 1))) (h : ArtinRel n (.ofList u) (.ofList v)) :
      ∃ j k, j ≠ k ∧ u = j :: dlTail j k ∧ v = k :: dlTail k j := by
    generalize hu : FreeMonoid.ofList u = u' at h
    generalize hv : FreeMonoid.ofList v = v' at h
    cases h with
    | far i j h =>
      refine ⟨i, j, by rintro rfl; omega, ?_, ?_⟩
      · rw [(dlTail_far h).1]; exact congrArg FreeMonoid.toList hu
      · rw [(dlTail_far h).2]; exact congrArg FreeMonoid.toList hv
    | near i j h =>
      refine ⟨i, j, by rintro rfl; omega, ?_, ?_⟩
      · rw [(dlTail_near h).1]; exact congrArg FreeMonoid.toList hu
      · rw [(dlTail_near h).2]; exact congrArg FreeMonoid.toList hv
  constructor
  · rintro (h | h)
    · exact split u v h
    · obtain ⟨j, k, ne, hv, hu⟩ := split v u h
      exact ⟨k, j, ne.symm, hu, hv⟩
  · rintro ⟨j, k, ne, rfl, rfl⟩
    have ne : j.val ≠ k.val := fun h => ne (Fin.ext h)
    rcases (by omega : j.val + 1 = k.val ∨ k.val + 1 = j.val ∨ j.val + 2 ≤ k.val ∨
      k.val + 2 ≤ j.val) with h | h | h | h
    · rw [(dlTail_near h).1, (dlTail_near h).2]; exact Or.inl (.near j k h)
    · rw [(dlTail_near h).1, (dlTail_near h).2]; exact Or.inr (.near k j h)
    · rw [(dlTail_far h).1, (dlTail_far h).2]; exact Or.inl (.far j k h)
    · rw [(dlTail_far h).1, (dlTail_far h).2]; exact Or.inr (.far k j h)

/-- The first letters before and after one move. -/
lemma step_first {i : Fin (n - 1)} {a w : List (Fin (n - 1))} (h : Step (i :: a) w) :
    ∃ m d, w = m :: d ∧ ∃ c, word a = t i m * c ∧ word d = t m i * c := by
  obtain ⟨x, y, u, v, h, e, rfl⟩ := h
  cases x with
  | cons k x =>
    -- the move does not touch the first letter
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨i, x ++ v ++ y, rfl, _, (one_mul _).symm.trans (by rw [t_self]), ?_⟩
    rw [t_self, one_mul]
    exact (Step.word_eq ⟨x, y, u, v, h, rfl, rfl⟩).symm
  | nil =>
    -- the move replaces one form of `Δᵢₘ` by the other one
    obtain ⟨j, k, -, rfl, rfl⟩ := (artin_iff u v).1 h
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨k, _, rfl, word y, by simp [t_eq], by simp [t_eq]⟩

/-! ### Steps 1 and 2: induction on the length and on the number of moves -/

/-- The statements `C(N)` and `L(N)` together: if `σᵢa = σⱼb` has the length `N`, then
`a = r(sᵢΔᵢⱼ)c` and `b = r(sⱼΔᵢⱼ)c` for some `c`. For `i = j` this says `a = b`. -/
def CL (n N : ℕ) : Prop := ∀ (i j : Fin (n - 1)) (a b : Positive n), len a + 1 = N →
  pσ i * a = pσ j * b → ∃ c, a = t i j * c ∧ b = t j i * c

lemma cancel_word {N : ℕ} (h : ∀ M ≤ N, CL n M) (l : List (Fin (n - 1))) (a b : Positive n)
    (hl : len (word l * a) ≤ N) (e : word l * a = word l * b) : a = b := by
  induction l with
  | nil => simpa using e
  | cons i l ih =>
    simp only [word_cons, mul_assoc] at e hl
    rw [len_mul, len_pσ] at hl
    obtain ⟨c, h1, h2⟩ := h _ (by omega) i i (word l * a) (word l * b) rfl e
    rw [t_self, one_mul] at h1 h2
    exact ih (by omega) (h1.trans h2.symm)

lemma cancel_r {N : ℕ} (h : ∀ M ≤ N, CL n M) (w : Perm (Fin n)) (a b : Positive n)
    (hl : len (r w * a) ≤ N) (e : r w * a = r w * b) : a = b := cancel_word h _ a b hl e

/-- Step 1: among the permutations `w` with `r(w) ∣ d` there is a greatest one. -/
lemma greatest_div {N : ℕ} (h : ∀ M ≤ N, CL n M) (d : Positive n) (hd : len d ≤ N) :
    ∃ g : Perm (Fin n), r g ∣ d ∧ ∀ w, r w ∣ d → Pre w g := by
  refine greatest_perm {w | r w ∣ d} (by simp) (fun u w hw uw => ?_) ?_
  · exact (Dvd.intro _ (r_pre uw).symm).trans hw
  · rintro u i j ui uj ⟨a, ha⟩ ⟨b, hb⟩
    have r1 (i) (ui : Pre u (u * s i)) : r (u * s i) = r u * pσ i := by
      rw [r_pre ui, inv_mul_cancel_left, r_s]
    rw [r1 i ui, mul_assoc] at ha
    rw [r1 j uj, mul_assoc] at hb
    have e := cancel_r h u _ _ (ha ▸ hd) (ha.symm.trans hb)
    have hl : len (pσ i * a) ≤ N := by rw [ha, len_mul] at hd; omega
    rw [len_mul, len_pσ] at hl
    obtain ⟨c, h1, -⟩ := h _ (by omega) i j a b rfl e
    refine ⟨c, ?_⟩
    rw [r_pre (pre_mul_dl ui uj), inv_mul_cancel_left, r_dl, ha, h1]
    simp only [mul_assoc]

/-- The combination of two shorter chains. -/
lemma combine {N : ℕ} (h : ∀ M ≤ N, CL n M) (i m j : Fin (n - 1)) (a b d c₁ c₂ : Positive n)
    (hd : len d ≤ N) (ha : a = t i m * c₁) (h1 : d = t m i * c₁) (h2 : d = t m j * c₂)
    (hb : b = t j m * c₂) : ∃ c, a = t i j * c ∧ b = t j i * c := by
  obtain ⟨g, ⟨e', hg⟩, top⟩ := greatest_div h d hd
  have p1 := not_pre_s_mul (s_pre_dl m i)
  have p2 := not_pre_s_mul (s_pre_dl m j)
  obtain ⟨y, hy⟩ := exists_join (s m * dl m i) (s m * dl m j)
  obtain ⟨-, hz⟩ := join_s p1 p2 hy
  simp only [← mul_assoc, s_sq, one_mul] at hz
  have yg : Pre y g := hy.2.2 g (top _ ⟨c₁, h1⟩) (top _ ⟨c₂, h2⟩)
  obtain ⟨e, he⟩ : ∃ e, d = r y * e := ⟨r (y⁻¹ * g) * e', by
    rw [hg, r_pre yg, mul_assoc]⟩
  -- `c₁ = r(y₁)e` and `c₂ = r(y₂)e`, where `z = Δᵢₘy₁ = Δⱼₘy₂`
  have tail (k) (c) (hk : Pre (s m * dl m k) y) (hc : d = t m k * c) :
      c = r ((dl m k)⁻¹ * (s m * y)) * e := by
    refine cancel_r h (s m * dl m k) _ _ (by rw [← t, ← hc]; exact hd) ?_
    rw [← t, ← hc, he, r_pre hk, ← t, mul_assoc]
    congr 3
  have a' : a = r (s i * (s m * y)) * e := by
    rw [ha, tail i c₁ hy.1 h1, ← mul_assoc, dl_comm m i, ← r_tail (dl_comm m i ▸ hz.1)]
  have b' : b = r (s j * (s m * y)) * e := by
    rw [hb, tail j c₂ hy.2.1 h2, ← mul_assoc, dl_comm m j, ← r_tail (dl_comm m j ▸ hz.2.1)]
  have si := pre_trans (s_pre_dl' m i) hz.1
  have sj := pre_trans (s_pre_dl' m j) hz.2.1
  refine ⟨r ((dl i j)⁻¹ * (s m * y)) * e, ?_, ?_⟩
  · rw [a', r_tail (dl_pre si sj), mul_assoc]
  · rw [b', r_tail (dl_pre sj si), mul_assoc, dl_comm j i]

/-- Step 2: `C(N)` and `L(N)` hold for all `N`. -/
lemma cl (n N : ℕ) : CL n N := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro i j a b hN e
    obtain ⟨a, rfl⟩ := word_surjective a
    obtain ⟨b, rfl⟩ := word_surjective b
    rw [← word_cons, ← word_cons, word_eq_iff] at e
    -- induction on the number of moves
    generalize hw : i :: a = w at e
    induction e using Relation.ReflTransGen.head_induction_on generalizing i a with
    | refl =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      exact ⟨word a, by simp, by simp⟩
    | head st rest ih =>
      subst hw
      have lst := congrArg len st.word_eq
      obtain ⟨m, d, rfl, c₁, h1, h2⟩ := step_first st
      simp only [len_word, List.length_cons] at lst hN
      obtain ⟨c₂, h3, h4⟩ := ih m d (by rw [len_word]; omega) rfl
      exact combine (N := N - 1) (fun M hM => IH M (by omega)) i m j _ _ (word d) c₁ c₂
        (by rw [len_word]; omega) h1 h2 h3 h4

/-! ### Step 3: parts (a) and (b) -/

lemma cancel_left {x y z : Positive n} (h : x * y = x * z) : y = z := by
  obtain ⟨l, rfl⟩ := word_surjective x
  exact cancel_word (fun M _ => cl n M) l y z le_rfl h

/-- Reading words backwards. -/
def rev (n : ℕ) : Positive n →* (Positive n)ᵐᵒᵖ :=
  pLift (fun i => .op (pσ i))
    (fun i j h => by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, pσ_far i j h])
    (fun i j h => by
      simp only [← MulOpposite.op_mul, ← mul_assoc]; rw [pσ_near i j h])

lemma rev_rev (x : Positive n) : (rev n (rev n x).unop).unop = x := by
  obtain ⟨l, rfl⟩ := word_surjective x
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi : rev n (pσ i) = .op (pσ i) := rfl
    simp [hi, ih]

lemma cancel_right {x y z : Positive n} (h : y * x = z * x) : y = z := by
  have h := congrArg (fun a => (rev n a).unop) h
  simp only [map_mul, MulOpposite.unop_mul] at h
  rw [← rev_rev y, cancel_left h, rev_rev]

lemma dl_dvd {i j : Fin (n - 1)} {x : Positive n} (h : pσ i ∣ x) (k : pσ j ∣ x) :
    r (dl i j) ∣ x := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, hb⟩ := k
  obtain ⟨c, h1, -⟩ := cl n _ i j a b rfl hb
  exact ⟨c, by rw [r_dl, h1, mul_assoc]⟩

/-! ### Step 4: the half twist -/

/-- The half twist `Δ = r(w₀)` in `B_n⁺`. -/
def pΔ (n : ℕ) : Positive n := r (w0 n)

/-- The half twist in `B_n`. -/
def Δ (n : ℕ) : Braid n := toBraid n (pΔ n)

/-- `w₀sₙ₋ᵢ = sᵢw₀`; on `Fin (n-1)` the index `n - i` of the atom is `Fin.rev i`. -/
lemma w0_s (i : Fin (n - 1)) : w0 n * s i.rev = s i * w0 n := by
  ext x
  have hx := x.isLt
  have hi := i.isLt
  have h1 : ∀ y : Fin n, (w0 n y).val = n - 1 - y.val := fun y => by
    change (Fin.rev y).val = _; rw [Fin.val_rev]; omega
  simp only [Perm.mul_apply, h1, s_val, Fin.val_rev]
  split_ifs <;> omega

/-- `Δ = σᵢv = vσₙ₋ᵢ` with one `v`. -/
lemma pΔ_split (i : Fin (n - 1)) : ∃ v, pΔ n = pσ i * v ∧ pΔ n = v * pσ i.rev := by
  have h : Pre (s i) (w0 n) := pre_w0 _
  refine ⟨r (s i * w0 n), ?_, ?_⟩
  · have := r_pre h
    rwa [r_s, s_inv] at this
  · have e : (s i * w0 n) * s i.rev = w0 n := by
      rw [mul_assoc, w0_s, ← mul_assoc, s_sq, one_mul]
    have hl := ell_s_mul h
    rw [pΔ, ← r_s i.rev, ← r_mul, e]
    rw [e, ell_s]; exact hl

lemma σ_pΔ (i : Fin (n - 1)) : pσ i * pΔ n = pΔ n * pσ i.rev := by
  obtain ⟨v, h1, h2⟩ := pΔ_split i
  rw [h2, ← mul_assoc, ← h1, ← h2]

lemma σ_pΔ_pow (k : ℕ) (i : Fin (n - 1)) : ∃ i', pσ i * pΔ n ^ k = pΔ n ^ k * pσ i' := by
  induction k generalizing i with
  | zero => exact ⟨i, by simp⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih i.rev
    exact ⟨j, by rw [pow_succ', ← mul_assoc, σ_pΔ, mul_assoc, hj, mul_assoc]⟩

lemma dvd_pow_len (l : List (Fin (n - 1))) : word l ∣ pΔ n ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨i', hi'⟩ := σ_pΔ_pow l.length i
    obtain ⟨v, hv, -⟩ := pΔ_split i'
    refine ⟨y * v, ?_⟩
    rw [word_cons, List.length_cons, mul_assoc, ← mul_assoc (word l), ← hy, ← mul_assoc, hi',
      mul_assoc, ← hv, pow_succ]

lemma dvd_pow {x : Positive n} {k : ℕ} (h : len x ≤ k) : x ∣ pΔ n ^ k := by
  obtain ⟨l, rfl⟩ := word_surjective x
  rw [len_word] at h
  exact (dvd_pow_len l).trans (pow_dvd_pow _ h)

/-! ### Step 5: the braid group -/

lemma full_comm (x : Positive n) : Commute (pΔ n ^ 2) x := by
  obtain ⟨l, rfl⟩ := word_surjective x
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons]
    refine Commute.mul_right ?_ ih
    change _ = _
    have h := σ_pΔ i.rev
    rw [Fin.rev_rev] at h
    rw [pow_two, mul_assoc, ← h, ← mul_assoc, ← σ_pΔ, mul_assoc]

/-- The pairs `(k, x)`, read as `Δ^(-2k)x`; `(k, x)` and `(l, y)` are identified if
`Δ^(2l)x = Δ^(2k)y`. -/
def frac (n : ℕ) : Con (Multiplicative ℕ × Positive n) where
  r a b := (pΔ n ^ 2) ^ b.1.toAdd * a.2 = (pΔ n ^ 2) ^ a.1.toAdd * b.2
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := by
        rintro ⟨k, x⟩ ⟨l, y⟩ ⟨m, z⟩ h1 h2
        simp only at h1 h2 ⊢
        apply cancel_left (x := (pΔ n ^ 2) ^ l.toAdd)
        rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_assoc, h1, ← mul_assoc, ← pow_add,
          add_comm, pow_add, mul_assoc, h2, ← mul_assoc, ← pow_add, add_comm, pow_add, mul_assoc] }
  mul' := by
    rintro ⟨k, x⟩ ⟨l, y⟩ ⟨k', x'⟩ ⟨l', y'⟩ h1 h2
    simp only [Prod.mk_mul_mk, toAdd_mul, pow_add] at h1 h2 ⊢
    have c1 := (full_comm (n := n) x).pow_left l'.toAdd
    have c2 := (full_comm (n := n) y).pow_left k'.toAdd
    calc _ = ((pΔ n ^ 2) ^ l.toAdd * x) * ((pΔ n ^ 2) ^ l'.toAdd * x') := by
          simp only [mul_assoc]; rw [← mul_assoc _ x, c1.eq]; simp only [mul_assoc]
      _ = ((pΔ n ^ 2) ^ k.toAdd * y) * ((pΔ n ^ 2) ^ k'.toAdd * y') := by rw [h1, h2]
      _ = _ := by
          simp only [mul_assoc]; rw [← mul_assoc y, ← c2.eq]; simp only [mul_assoc]

/-- `x ↦ (0, x)`. -/
def intoFrac (n : ℕ) : Positive n →* (frac n).Quotient :=
  (frac n).mk'.comp (MonoidHom.inr _ _)

lemma intoFrac_injective : Function.Injective (intoFrac n) := by
  intro x y h
  have h : (frac n) (1, x) (1, y) := (Con.eq _).1 h
  have h : (pΔ n ^ 2) ^ 0 * x = (pΔ n ^ 2) ^ 0 * y := h
  simpa using h

/-- `σᵢy = Δ² = yσᵢ`. -/
lemma exists_inverse (i : Fin (n - 1)) : ∃ y, pσ i * y = pΔ n ^ 2 ∧ y * pσ i = pΔ n ^ 2 := by
  obtain ⟨v, hv, -⟩ := pΔ_split i
  have h : pσ i * (v * pΔ n) = pΔ n ^ 2 := by rw [← mul_assoc, ← hv, pow_two]
  refine ⟨v * pΔ n, h, cancel_left (x := pσ i) ?_⟩
  rw [← mul_assoc, h, (full_comm _).eq]

lemma frac_unit (i : Fin (n - 1)) : ∃ u : (frac n).Quotientˣ, (u : (frac n).Quotient) =
    intoFrac n (pσ i) := by
  obtain ⟨y, h1, h2⟩ := exists_inverse i
  refine ⟨⟨intoFrac n (pσ i), (frac n).mk' (.ofAdd 1, y), ?_, ?_⟩, rfl⟩
  · refine (Con.eq (frac n) (a := (1 * .ofAdd 1, pσ i * y)) (b := (1, 1))).2 ?_
    change (pΔ n ^ 2) ^ 0 * (pσ i * y) = (pΔ n ^ 2) ^ (0 + 1) * 1
    simp [h1]
  · refine (Con.eq (frac n) (a := (.ofAdd 1 * 1, y * pσ i)) (b := (1, 1))).2 ?_
    change (pΔ n ^ 2) ^ 0 * (y * pσ i) = (pΔ n ^ 2) ^ (1 + 0) * 1
    simp [h2]

/-- The homomorphism from `B_n` to the group of fractions. -/
noncomputable def toFrac (n : ℕ) : Braid n →* (frac n).Quotientˣ :=
  lift (fun i => (frac_unit i).choose)
    (fun i j h => Units.ext (by
      simp only [Units.val_mul, (frac_unit _).choose_spec, ← map_mul, pσ_far i j h]))
    (fun i j h => Units.ext (by
      simp only [Units.val_mul, (frac_unit _).choose_spec, ← map_mul, pσ_near i j h]))

lemma toBraid_injective : Function.Injective (toBraid n) := by
  have : (Units.coeHom _).comp ((toFrac n).comp (toBraid n)) = intoFrac n :=
    pHom_ext fun i => by simp [toFrac, (frac_unit i).choose_spec]
  intro x y h
  apply intoFrac_injective
  rw [← this]
  simp [h]

lemma Δ_sq_comm (b : Braid n) : Commute (Δ n ^ 2) b := by
  have gen (i) : Commute (Δ n ^ 2) (σ i) := by
    have := congrArg (toBraid n) (full_comm (pσ i)).eq
    change _ = _
    simpa [Δ] using this
  induction b using braid_induction with
  | one => exact .one_right _
  | gen i => exact gen i
  | inv i => exact (gen i).inv_right
  | mul a b ha hb => exact ha.mul_right hb

/-- Every braid has the form `Δ^(-2k)x`. -/
lemma exists_frac (b : Braid n) : ∃ (k : ℕ) (x : Positive n), b = (Δ n ^ 2)⁻¹ ^ k * toBraid n x := by
  induction b using braid_induction with
  | one => exact ⟨0, 1, by simp⟩
  | gen i => exact ⟨0, pσ i, by simp⟩
  | inv i =>
    obtain ⟨y, -, h⟩ := exists_inverse i
    refine ⟨1, y, ?_⟩
    have h := congrArg (toBraid n) h
    simp only [map_mul, toBraid_pσ, map_pow] at h
    rw [pow_one, Δ, ← h, mul_inv_rev, inv_mul_cancel_right]
  | mul a b ha hb =>
    obtain ⟨k, x, rfl⟩ := ha
    obtain ⟨l, y, rfl⟩ := hb
    refine ⟨k + l, x * y, ?_⟩
    have := ((Δ_sq_comm (toBraid n x)).inv_left.pow_left l).eq
    rw [pow_add, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (toBraid n x), ← this]
    simp only [mul_assoc]

/-! ### Step 6: the order -/

lemma eq_one_of_len {x : Positive n} (h : len x = 0) : x = 1 := by
  obtain ⟨l, rfl⟩ := word_surjective x
  rw [len_word, List.length_eq_zero_iff] at h
  subst h; rfl

lemma len_le_of_dvd {x y : Positive n} (h : x ∣ y) : len x ≤ len y := by
  obtain ⟨z, rfl⟩ := h; simp

lemma dvd_antisymm' {x y : Positive n} (h : x ∣ y) (k : y ∣ x) : x = y := by
  have h1 := len_le_of_dvd k
  obtain ⟨z, rfl⟩ := h
  rw [len_mul] at h1
  rw [eq_one_of_len (x := z) (by omega), mul_one]

lemma exists_σ_dvd {x : Positive n} (h : x ≠ 1) : ∃ i, pσ i ∣ x := by
  obtain ⟨l, rfl⟩ := word_surjective x
  cases l with
  | nil => exact absurd rfl h
  | cons i l => exact ⟨i, by simp⟩

lemma finite_len (N : ℕ) : {x : Positive n | len x ≤ N}.Finite := by
  refine ((List.finite_length_le (Fin (n - 1)) N).image word).subset fun x hx => ?_
  obtain ⟨l, rfl⟩ := word_surjective x
  exact ⟨l, by simpa using hx, rfl⟩

/-- A finite set of positive braids that contains `1`, is closed under divisors, and contains
`u r(Δᵢⱼ)` with `uσᵢ` and `uσⱼ`, has a greatest element for divisibility. -/
lemma greatest_pos (A : Set (Positive n)) (fin : A.Finite) (one : 1 ∈ A)
    (down : ∀ u w, w ∈ A → u ∣ w → u ∈ A)
    (h : ∀ u i j, u * pσ i ∈ A → u * pσ j ∈ A → u * r (dl i j) ∈ A) : ∃ g ∈ A, ∀ a ∈ A, a ∣ g := by
  refine Greatest.greatestIn (· ∣ ·) dvd_refl (fun _ _ _ => dvd_trans) (fun _ _ => dvd_antisymm')
    A fin 1 one (fun a _ => one_dvd a) ?_
  have between {u c : Positive n} (uc : u ∣ c) (ne : u ≠ c) : ∃ i, u * pσ i ∣ c := by
    obtain ⟨z, rfl⟩ := uc
    obtain ⟨i, hi⟩ := exists_σ_dvd (x := z) (by rintro rfl; simp at ne)
    exact ⟨i, mul_dvd_mul_left _ hi⟩
  have ne_mul (u : Positive n) (i) : u * pσ i ≠ u := fun e => by
    have := congrArg len e; simp at this
  intro u _ c hc d hd ⟨uc, ne, cov⟩ ⟨ud, ne', cov'⟩
  obtain ⟨i, h1⟩ := between uc ne
  obtain ⟨j, h2⟩ := between ud ne'
  have e1 := (cov _ (down _ _ hc h1) (Dvd.intro _ rfl) h1).resolve_left (ne_mul u i)
  have e2 := (cov' _ (down _ _ hd h2) (Dvd.intro _ rfl) h2).resolve_left (ne_mul u j)
  subst e1; subst e2
  refine ⟨_, h u i j hc hd, mul_dvd_mul_left _ ?_, mul_dvd_mul_left _ ?_⟩
  · exact ⟨_, r_dl i j⟩
  · exact ⟨_, dl_comm i j ▸ r_dl j i⟩

lemma mul_dl_dvd {u a : Positive n} {i j : Fin (n - 1)} (h : u * pσ i ∣ a) (k : u * pσ j ∣ a) :
    u * r (dl i j) ∣ a := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, hy⟩ := k
  rw [mul_assoc, mul_assoc] at hy
  rw [mul_assoc]
  exact mul_dvd_mul_left _ (dl_dvd ⟨x, rfl⟩ ⟨y, cancel_left hy⟩)

/-- Greatest common divisors in `B_n⁺`. -/
lemma exists_gcd (a b : Positive n) : ∃ g, g ∣ a ∧ g ∣ b ∧ ∀ h, h ∣ a → h ∣ b → h ∣ g := by
  obtain ⟨g, ⟨h1, h2⟩, top⟩ := greatest_pos {x : Positive n | x ∣ a ∧ x ∣ b}
    ((finite_len (len a)).subset fun x hx => len_le_of_dvd hx.1) ⟨one_dvd _, one_dvd _⟩
    (fun u w hw uw => ⟨uw.trans hw.1, uw.trans hw.2⟩)
    (fun u i j hi hj => ⟨mul_dl_dvd hi.1 hj.1, mul_dl_dvd hi.2 hj.2⟩)
  exact ⟨g, h1, h2, fun h ha hb => top h ⟨ha, hb⟩⟩

/-- Least common multiples in `B_n⁺`. -/
lemma exists_lcm (a b : Positive n) : ∃ m, a ∣ m ∧ b ∣ m ∧ ∀ h, a ∣ h → b ∣ h → m ∣ h := by
  have ha : a ∣ pΔ n ^ (len a + len b) := dvd_pow (by omega)
  have hb : b ∣ pΔ n ^ (len a + len b) := dvd_pow (by omega)
  obtain ⟨m, hm, top⟩ := greatest_pos {u : Positive n | ∀ h, a ∣ h → b ∣ h → u ∣ h}
    ((finite_len _).subset fun x hx => len_le_of_dvd (hx _ ha hb)) (fun _ _ _ => one_dvd _)
    (fun u w hw uw h h1 h2 => uw.trans (hw h h1 h2))
    (fun u i j hi hj h h1 h2 => mul_dl_dvd (hi h h1 h2) (hj h h1 h2))
  exact ⟨m, top a fun h h1 _ => h1, top b fun h _ h2 => h2, hm⟩

/-- `a ≤ b` if `a⁻¹b` belongs to `B_n⁺`, that is, to its image in `B_n`. -/
def Le (a b : Braid n) : Prop := ∃ x : Positive n, toBraid n x = a⁻¹ * b

def IsLeast' (a b m : Braid n) : Prop := Le a m ∧ Le b m ∧ ∀ h, Le a h → Le b h → Le m h
def IsGreatest' (a b g : Braid n) : Prop := Le g a ∧ Le g b ∧ ∀ h, Le h a → Le h b → Le h g

lemma le_refl' (a : Braid n) : Le a a := ⟨1, by simp⟩
lemma le_trans' {a b c : Braid n} (h : Le a b) (k : Le b c) : Le a c := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  exact ⟨x * y, by rw [map_mul, hx, hy]; group⟩
lemma le_antisymm' {a b : Braid n} (h : Le a b) (k : Le b a) : a = b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := k
  have h1 := e_toBraid x
  have h2 := e_toBraid y
  rw [hx, e_mul, e_inv] at h1
  rw [hy, e_mul, e_inv] at h2
  rw [eq_one_of_len (x := x) (by omega), map_one] at hx
  exact (inv_mul_eq_one.1 hx.symm)
lemma le_mul {a b : Braid n} (c : Braid n) : Le (c * a) (c * b) ↔ Le a b := by
  unfold Le
  rw [show (c * a)⁻¹ * (c * b) = a⁻¹ * b by group]

/-- On positive braids the order is divisibility: this uses that `B_n⁺ → B_n` is injective. -/
lemma le_iff_dvd (x y : Positive n) : Le (toBraid n x) (toBraid n y) ↔ x ∣ y := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, toBraid_injective (by rw [map_mul, hz, mul_inv_cancel_left])⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [map_mul, inv_mul_cancel_left]⟩

/-- Two braids become positive after multiplication by one power of `Δ²`. -/
lemma common_power (a b : Braid n) : ∃ (k : ℕ) (x y : Positive n),
    (Δ n ^ 2) ^ k * a = toBraid n x ∧ (Δ n ^ 2) ^ k * b = toBraid n y := by
  obtain ⟨k, x, rfl⟩ := exists_frac a
  obtain ⟨l, y, rfl⟩ := exists_frac b
  refine ⟨k + l, (pΔ n ^ 2) ^ l * x, (pΔ n ^ 2) ^ k * y, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, ← Δ, inv_pow, add_comm k l, pow_add, mul_assoc, mul_inv_cancel_left]
  · rw [map_mul, map_pow, map_pow, ← Δ, inv_pow, pow_add, mul_assoc, mul_inv_cancel_left]

lemma glb_pos (a b : Positive n) : ∃ g, IsGreatest' (toBraid n a) (toBraid n b) g := by
  obtain ⟨g, h1, h2, top⟩ := exists_gcd a b
  refine ⟨toBraid n g, (le_iff_dvd _ _).2 h1, (le_iff_dvd _ _).2 h2, fun h ha hb => ?_⟩
  obtain ⟨k, x, rfl⟩ := exists_frac h
  -- compare `x` with `Δ^(2k)a` and `Δ^(2k)b`
  have up (c : Positive n) (hc : Le ((Δ n ^ 2)⁻¹ ^ k * toBraid n x) (toBraid n c)) :
      x ∣ (pΔ n ^ 2) ^ k * c := by
    rw [← le_iff_dvd, map_mul, map_pow, map_pow, ← Δ, ← le_mul ((Δ n ^ 2)⁻¹ ^ k)]
    rwa [inv_pow, inv_mul_cancel_left, ← inv_pow]
  obtain ⟨g₁, u1, u2, top₁⟩ := exists_gcd ((pΔ n ^ 2) ^ k * a) ((pΔ n ^ 2) ^ k * b)
  obtain ⟨g', rfl⟩ := top₁ ((pΔ n ^ 2) ^ k) ⟨a, rfl⟩ ⟨b, rfl⟩
  have cancel (c : Positive n) (hc : (pΔ n ^ 2) ^ k * g' ∣ (pΔ n ^ 2) ^ k * c) : g' ∣ c := by
    obtain ⟨z, hz⟩ := hc
    exact ⟨z, cancel_left (by rw [hz, mul_assoc])⟩
  have hx := (top₁ x (up a ha) (up b hb)).trans
    (mul_dvd_mul_left ((pΔ n ^ 2) ^ k) (top g' (cancel a u1) (cancel b u2)))
  rw [← le_iff_dvd, map_mul, map_pow, map_pow, ← Δ, ← le_mul ((Δ n ^ 2)⁻¹ ^ k)] at hx
  rwa [inv_pow, inv_mul_cancel_left, ← inv_pow] at hx

lemma lub_pos (a b : Positive n) : ∃ m, IsLeast' (toBraid n a) (toBraid n b) m := by
  obtain ⟨m, h1, h2, top⟩ := exists_lcm a b
  refine ⟨toBraid n m, (le_iff_dvd _ _).2 h1, (le_iff_dvd _ _).2 h2, fun h ha hb => ?_⟩
  -- an upper bound of the positive braid `a` is positive
  obtain ⟨z, hz⟩ := ha
  obtain rfl : h = toBraid n (a * z) := by rw [map_mul, hz, mul_inv_cancel_left]
  exact (le_iff_dvd _ _).2 (top _ ⟨z, rfl⟩ ((le_iff_dvd _ _).1 hb))

lemma exists_glb (a b : Braid n) : ∃ g, IsGreatest' a b g := by
  obtain ⟨k, x, y, hx, hy⟩ := common_power a b
  obtain ⟨g, h1, h2, top⟩ := glb_pos x y
  rw [← hx] at h1 top
  rw [← hy] at h2 top
  have hg : g = (Δ n ^ 2) ^ k * (((Δ n ^ 2) ^ k)⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  rw [hg, le_mul] at h1 h2
  exact ⟨_, h1, h2, fun h ha hb => by
    rw [← le_mul ((Δ n ^ 2) ^ k), ← hg]
    exact top _ ((le_mul _).2 ha) ((le_mul _).2 hb)⟩

lemma exists_lub (a b : Braid n) : ∃ m, IsLeast' a b m := by
  obtain ⟨k, x, y, hx, hy⟩ := common_power a b
  obtain ⟨g, h1, h2, top⟩ := lub_pos x y
  rw [← hx] at h1 top
  rw [← hy] at h2 top
  have hg : g = (Δ n ^ 2) ^ k * (((Δ n ^ 2) ^ k)⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  rw [hg, le_mul] at h1 h2
  exact ⟨_, h1, h2, fun h ha hb => by
    rw [← le_mul ((Δ n ^ 2) ^ k), ← hg]
    exact top _ ((le_mul _).2 ha) ((le_mul _).2 hb)⟩

/-- `grp.braids.garside.proof`. Here `x ∣ y` in `B_n⁺` means `y = xz` with some `z`, `pΔ n` is the half
twist in `B_n⁺`, `Δ n` its image in `B_n`, and `Fin.rev i` is the index `n - i` of the atom. -/
theorem garside (n : ℕ) :
    -- (a)
    ((∀ x y z : Positive n, x * y = x * z → y = z) ∧
      ∀ x y z : Positive n, y * x = z * x → y = z) ∧
    -- (b)
    (∀ (i j : Fin (n - 1)) (x : Positive n), i ≠ j → pσ i ∣ x → pσ j ∣ x → r (dl i j) ∣ x) ∧
    -- (c)
    ((∀ i : Fin (n - 1), pσ i * pΔ n = pΔ n * pσ i.rev) ∧
      ∀ (x : Positive n) (k : ℕ), len x ≤ k → x ∣ pΔ n ^ k) ∧
    -- (d)
    (Function.Injective (toBraid n) ∧
      ∀ b : Braid n, ∃ (k : ℕ) (x : Positive n), b = Δ n ^ (-2 * k : ℤ) * toBraid n x) ∧
    -- (e)
    ((∀ a : Braid n, Le a a) ∧ (∀ a b c : Braid n, Le a b → Le b c → Le a c) ∧
      (∀ a b : Braid n, Le a b → Le b a → a = b) ∧
      (∀ a b c : Braid n, Le a b → Le (c * a) (c * b)) ∧
      (∀ a b : Braid n, ∃ m, Le a m ∧ Le b m ∧ ∀ h, Le a h → Le b h → Le m h) ∧
      ∀ a b : Braid n, ∃ g, Le g a ∧ Le g b ∧ ∀ h, Le h a → Le h b → Le h g) := by
  refine ⟨⟨fun _ _ _ => cancel_left, fun _ _ _ => cancel_right⟩, fun _ _ _ _ => dl_dvd,
    ⟨σ_pΔ, fun _ _ => dvd_pow⟩, ⟨toBraid_injective, fun b => ?_⟩, le_refl',
    fun _ _ _ => le_trans', fun _ _ => le_antisymm', fun _ _ c => (le_mul c).2, exists_lub, exists_glb⟩
  obtain ⟨k, x, hx⟩ := exists_frac b
  refine ⟨k, x, ?_⟩
  rw [hx, zpow_mul, zpow_natCast, zpow_neg]
  rfl

end Arche.Lessons.Braids.Garside
