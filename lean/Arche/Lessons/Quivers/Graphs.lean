import Arche.Lessons.Quivers.Shared2

/-! The graphs of `ring.quivers.dynkin`: paths, and three paths with one common end. A finite graph
is a `Quiv I A` whose directions are ignored. -/

namespace Arche.Lessons.Quivers.Graphs

open Finset

variable {I A I' A' I'' A'' : Type}

/-- The edge `a` joins `i` and `j`. -/
def Joins (Γ : Quiv I A) (a : A) (i j : I) : Prop :=
  (Γ.src a = i ∧ Γ.tgt a = j) ∨ (Γ.src a = j ∧ Γ.tgt a = i)

lemma Joins.symm {Γ : Quiv I A} {a : A} {i j : I} (h : Joins Γ a i j) : Joins Γ a j i := Or.symm h

/-- An isomorphism of graphs: bijections of the vertices and of the edges that fit together. -/
def GIso (Γ : Quiv I A) (Γ' : Quiv I' A') : Prop :=
  ∃ (e : I ≃ I') (f : A ≃ A'), ∀ a, Joins Γ' (f a) (e (Γ.src a)) (e (Γ.tgt a))

lemma GIso.symm {Γ : Quiv I A} {Γ' : Quiv I' A'} (h : GIso Γ Γ') : GIso Γ' Γ := by
  obtain ⟨e, f, h⟩ := h
  refine ⟨e.symm, f.symm, fun a => ?_⟩
  have := h (f.symm a)
  rw [f.apply_symm_apply] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨by rw [h1, e.symm_apply_apply], by rw [h2, e.symm_apply_apply]⟩
  · exact .inr ⟨by rw [h2, e.symm_apply_apply], by rw [h1, e.symm_apply_apply]⟩

lemma GIso.trans {Γ : Quiv I A} {Γ' : Quiv I' A'} {Γ'' : Quiv I'' A''} (h : GIso Γ Γ')
    (g : GIso Γ' Γ'') : GIso Γ Γ'' := by
  obtain ⟨e, f, h⟩ := h
  obtain ⟨e', f', g⟩ := g
  refine ⟨e.trans e', f.trans f', fun a => ?_⟩
  have := g (f a)
  rcases h a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this
  exacts [this, this.symm]

/-- Isomorphic graphs have the same form. -/
lemma GIso.form {R : Type*} [CommRing R] [Fintype I] [Fintype A] [Fintype I'] [Fintype A']
    {Γ : Quiv I A} {Γ' : Quiv I' A'} (h : GIso Γ Γ') :
    ∃ e : I ≃ I', ∀ x : I' → R, form Γ' x = form Γ (x ∘ e) := by
  obtain ⟨e, f, h⟩ := h
  refine ⟨e, fun x => ?_⟩
  unfold Quivers.form
  rw [← e.sum_comp, ← f.sum_comp]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rcases h a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rfl
  · exact mul_comm _ _

lemma GIso.pos {R : Type*} [CommRing R] [LinearOrder R] [Fintype I] [Fintype A] [Fintype I']
    [Fintype A'] {Γ : Quiv I A} {Γ' : Quiv I' A'} (h : GIso Γ Γ')
    (hp : ∀ x : I → R, x ≠ 0 → 0 < Quivers.form Γ x) (x : I' → R) (hx : x ≠ 0) :
    0 < Quivers.form Γ' x := by
  obtain ⟨e, he⟩ := h.form (R := R)
  rw [he]
  refine hp _ fun h0 => hx (funext fun i => ?_)
  have := congrFun h0 (e.symm i)
  simpa using this

/-- The path `A_n`: the vertices `0, …, n - 1`, and an edge between `a` and `a + 1`. -/
def path (n : ℕ) : Quiv (Fin n) (Fin (n - 1)) where
  src a := ⟨a, by omega⟩
  tgt a := ⟨a + 1, by omega⟩

/-- The vertices of three paths with `n k + 1` vertices except the common one. The pair `(k, t)` is
the vertex on the path `k` with the distance `t + 1` from the common vertex. -/
abbrev Arm (n : Fin 3 → ℕ) : Type := Σ k : Fin 3, Fin (n k)

/-- Three paths with `n 0 + 1`, `n 1 + 1` and `n 2 + 1` vertices that have exactly one common
vertex, an end of each. It is `none`. Each other vertex has one edge to its neighbour in the
direction of the common vertex. -/
def starG (n : Fin 3 → ℕ) : Quiv (Option (Arm n)) (Arm n) where
  src a := some a
  tgt a := if h : (a.2 : ℕ) = 0 then none else some ⟨a.1, ⟨a.2 - 1, by have := a.2.2; omega⟩⟩

/-- Three paths with `p`, `q` and `r` vertices that have exactly one common vertex, an end of
each. -/
abbrev tri (p q r : ℕ) := starG ![p - 1, q - 1, r - 1]

lemma star_perm (n : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) : GIso (starG (n ∘ σ)) (starG n) := by
  let f : Arm (n ∘ σ) ≃ Arm n := Equiv.sigmaCongrLeft (β := fun k => Fin (n k)) σ
  refine ⟨f.optionCongr, f, ?_⟩
  rintro ⟨k, t⟩
  refine .inl ⟨rfl, ?_⟩
  have hf : f ⟨k, t⟩ = ⟨σ k, t⟩ := rfl
  rw [hf]
  unfold starG
  dsimp only
  split_ifs <;> rfl

/-- A path is the case in which one of the three paths has one vertex. -/
lemma star_path (n : Fin 3 → ℕ) (h0 : n 0 = 0) : GIso (starG n) (path (n 1 + n 2 + 1)) := by
  -- the common vertex gets the number `n 1`
  let g (a : Arm n) : ℕ := if a.1 = 1 then n 1 - 1 - a.2 else n 1 + 1 + a.2
  let g' (a : Arm n) : ℕ := if a.1 = 1 then n 1 - 1 - a.2 else n 1 + a.2
  have cases (a : Arm n) : (a.1 = 1 ∧ (a.2 : ℕ) < n 1) ∨ (a.1 = 2 ∧ (a.2 : ℕ) < n 2) := by
    obtain ⟨k, t⟩ := a
    fin_cases k
    · exact absurd t.2 (by change ¬ (t : ℕ) < n 0; omega)
    · exact .inl ⟨rfl, t.2⟩
    · exact .inr ⟨rfl, t.2⟩
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hg1 {a : Arm n} (h : a.1 = 1) : g a = n 1 - 1 - a.2 ∧ g' a = n 1 - 1 - a.2 :=
    ⟨ite_eq_left h, ite_eq_left h⟩
  have hg2 {a : Arm n} (h : a.1 = 2) : g a = n 1 + 1 + a.2 ∧ g' a = n 1 + a.2 :=
    ⟨ite_eq_right (h ▸ h21), ite_eq_right (h ▸ h21)⟩
  have ext {a b : Arm n} (h1 : a.1 = b.1) (h2 : (a.2 : ℕ) = b.2) : a = b := by
    obtain ⟨k, t⟩ := a
    obtain ⟨k', t'⟩ := b
    obtain rfl : k = k' := h1
    obtain rfl : t = t' := Fin.ext h2
    rfl
  let e (i : Option (Arm n)) : Fin (n 1 + n 2 + 1) := match i with
    | none => ⟨n 1, by omega⟩
    | some a => ⟨g a, by
        rcases cases a with ⟨h, h'⟩ | ⟨h, h'⟩
        · have := (hg1 h).1; omega
        · have := (hg2 h).1; omega⟩
  let f (a : Arm n) : Fin (n 1 + n 2 + 1 - 1) := ⟨g' a, by
    rcases cases a with ⟨h, h'⟩ | ⟨h, h'⟩
    · have := (hg1 h).2; omega
    · have := (hg2 h).2; omega⟩
  have card : Fintype.card (Arm n) = n 1 + n 2 := by
    rw [Fintype.card_sigma]; simp [Fin.sum_univ_three, h0]
  have he : Function.Injective e := by
    have h1 (a : Arm n) : g a ≠ n 1 := by
      rcases cases a with ⟨h, h'⟩ | ⟨h, h'⟩
      · have := (hg1 h).1; omega
      · have := (hg2 h).1; omega
    rintro (_ | a) (_ | b) h
    · rfl
    · exact absurd (congrArg Fin.val h).symm (h1 b)
    · exact absurd (congrArg Fin.val h) (h1 a)
    · have h : g a = g b := congrArg Fin.val h
      rcases cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
      · rw [(hg1 ha).1, (hg1 hb).1] at h
        rw [ext (ha.trans hb.symm) (by omega)]
      · rw [(hg1 ha).1, (hg2 hb).1] at h; omega
      · rw [(hg2 ha).1, (hg1 hb).1] at h; omega
      · rw [(hg2 ha).1, (hg2 hb).1] at h
        rw [ext (ha.trans hb.symm) (by omega)]
  have hf : Function.Injective f := by
    intro a b h
    have h : g' a = g' b := congrArg Fin.val h
    rcases cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
    · rw [(hg1 ha).2, (hg1 hb).2] at h
      exact ext (ha.trans hb.symm) (by omega)
    · rw [(hg1 ha).2, (hg2 hb).2] at h; omega
    · rw [(hg2 ha).2, (hg1 hb).2] at h; omega
    · rw [(hg2 ha).2, (hg2 hb).2] at h
      exact ext (ha.trans hb.symm) (by omega)
  refine ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).2 ⟨he, by simp [card]⟩),
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨hf, by simp [card]⟩),
    fun a => ?_⟩
  change Joins _ (f a) (e (some a)) (e ((starG n).tgt a))
  -- the number of the neighbour in the direction of the common vertex
  have ht : (e ((starG n).tgt a) : ℕ) = if a.1 = 1 then n 1 - a.2 else n 1 + a.2 := by
    unfold starG
    dsimp only
    split_ifs with h1 h2 h2
    · change n 1 = _; omega
    · change n 1 = _; omega
    · refine (hg1 (a := ⟨a.1, ⟨a.2 - 1, _⟩⟩) h2).1.trans ?_
      have := cases a
      have h3 : ¬ a.1 = 2 := by rw [h2]; decide
      simp only [h3, false_and, or_false] at this
      dsimp only
      omega
    · refine (hg2 (a := ⟨a.1, ⟨a.2 - 1, _⟩⟩)
        ((cases a).resolve_left fun h => h2 h.1).1).1.trans ?_
      dsimp only
      omega
  rcases cases a with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [ite_eq_left h] at ht
    refine .inl ⟨Fin.ext ?_, Fin.ext ?_⟩
    · change g' a = g a; rw [(hg1 h).1, (hg1 h).2]
    · rw [ht]; change g' a + 1 = _; rw [(hg1 h).2]; omega
  · rw [ite_eq_right (h ▸ h21)] at ht
    refine .inr ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [ht]; change g' a = _; rw [(hg2 h).2]
    · change g' a + 1 = g a; rw [(hg2 h).1, (hg2 h).2]; omega

/-! ### The form of three paths -/

section Form
variable {R : Type*} [CommRing R] {n : Fin 3 → ℕ}

/-- The values of a vector along the path `k`, beginning at the common vertex. -/
def line (y : Option (Arm n) → R) (k : Fin 3) : ℕ → R
  | 0 => y none
  | t + 1 => if h : t < n k then y (some ⟨k, ⟨t, h⟩⟩) else 0

lemma line_succ (y : Option (Arm n) → R) (k : Fin 3) (t : Fin (n k)) :
    line y k (t + 1) = y (some ⟨k, t⟩) := by simp [line]

lemma line_tgt (y : Option (Arm n) → R) (k : Fin 3) (t : Fin (n k)) :
    y ((starG n).tgt ⟨k, t⟩) = line y k t := by
  obtain ⟨_ | t, ht⟩ := t
  · rfl
  · have : t < n k := by omega
    simp [starG, line, this]

lemma form_star (y : Option (Arm n) → R) : form (starG n) y =
    y none ^ 2 + ∑ k, ∑ t ∈ range (n k), (line y k (t + 1) ^ 2 - line y k t * line y k (t + 1)) := by
  unfold form
  rw [Fintype.sum_option, Fintype.sum_sigma, Fintype.sum_sigma, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib, ← Fin.sum_univ_eq_sum_range
    (fun t => line y k (t + 1) ^ 2 - line y k t * line y k (t + 1))]
  refine sum_congr rfl fun t _ => ?_
  rw [line_tgt y, line_succ y, mul_comm]
  rfl

end Form

end Arche.Lessons.Quivers.Graphs
