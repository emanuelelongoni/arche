import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Set.Image
import Mathlib.Tactic

/-! Affine planes given by points and lines only, and the rigidity of their dilatations. -/

namespace Arche.Lessons.GeoCoordinates.Plane

/-- An affine plane: lines are sets of points, two different points lie on exactly one line,
the axiom of parallels holds, and three different points do not lie on one line. -/
structure AffinePlane (P : Type*) where
  lines : Set (Set P)
  join : ∀ p q, p ≠ q → ∃! l, l ∈ lines ∧ p ∈ l ∧ q ∈ l
  playfair : ∀ l ∈ lines, ∀ p, p ∉ l → ∃! m, m ∈ lines ∧ p ∈ m ∧ ∀ x ∈ m, x ∉ l
  triangle : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ l ∈ lines, ¬ (a ∈ l ∧ b ∈ l ∧ c ∈ l)

/-- Parallel: equal or without a common point. -/
def Par {P : Type*} (l m : Set P) : Prop := l = m ∨ ∀ x ∈ l, x ∉ m

variable {P : Type*}

lemma Par.refl (l : Set P) : Par l l := Or.inl rfl
lemma Par.symm {l m : Set P} (h : Par l m) : Par m l := by unfold Par at *; grind
lemma Par.eq {l m : Set P} (h : Par l m) {x : P} (a : x ∈ l) (b : x ∈ m) : l = m := by
  unfold Par at h; grind

namespace AffinePlane
variable (A : AffinePlane P)

open Classical in
/-- The line through two different points (and the empty set for equal points). -/
noncomputable def ln (p q : P) : Set P := if h : p ≠ q then (A.join p q h).choose else ∅

variable {A} {p q r s x y : P} {l m n : Set P}

lemma ln_spec (h : p ≠ q) : A.ln p q ∈ A.lines ∧ p ∈ A.ln p q ∧ q ∈ A.ln p q := by
  unfold ln; rw [dite_eq_left h]; exact (A.join p q h).choose_spec.1
lemma ln_line (h : p ≠ q) : A.ln p q ∈ A.lines := (ln_spec h).1
lemma ln_left (h : p ≠ q) : p ∈ A.ln p q := (ln_spec h).2.1
lemma ln_right (h : p ≠ q) : q ∈ A.ln p q := (ln_spec h).2.2
lemma ln_eq (hl : l ∈ A.lines) (h : p ≠ q) (a : p ∈ l) (b : q ∈ l) : A.ln p q = l :=
  (A.join p q h).unique (ln_spec h) ⟨hl, a, b⟩
lemma ln_comm (p q : P) : A.ln p q = A.ln q p := by
  by_cases h : p = q
  · rw [h]
  · exact ln_eq (ln_line (Ne.symm h)) h (ln_right (Ne.symm h)) (ln_left (Ne.symm h))
lemma one (hl : l ∈ A.lines) (hm : m ∈ A.lines) (h : l ≠ m)
    (a : x ∈ l) (b : x ∈ m) (c : y ∈ l) (d : y ∈ m) : x = y := by
  by_contra e
  exact h ((ln_eq hl e a c).symm.trans (ln_eq hm e b d))

lemma par_trans (hl : l ∈ A.lines) (hm : m ∈ A.lines) (hn : n ∈ A.lines)
    (a : Par l m) (b : Par m n) : Par l n := by
  by_cases e : l = n
  · exact Or.inl e
  refine Or.inr fun x xl xn => e ?_
  by_cases xm : x ∈ m
  · exact (a.eq xl xm).trans (b.eq xm xn)
  · have a' := a.resolve_left (by rintro rfl; exact xm xl)
    have b' := b.symm.resolve_left (by rintro rfl; exact xm xn)
    exact (A.playfair m hm x xm).unique ⟨hl, xl, a'⟩ ⟨hn, xn, b'⟩

lemma through (hl : l ∈ A.lines) (p : P) : ∃ m ∈ A.lines, p ∈ m ∧ Par m l := by
  by_cases h : p ∈ l
  · exact ⟨l, hl, h, Or.inl rfl⟩
  · obtain ⟨m, ⟨a, b, c⟩, _⟩ := A.playfair l hl p h
    exact ⟨m, a, b, Or.inr c⟩

lemma meet (h : ¬ Par l m) : ∃ x, x ∈ l ∧ x ∈ m := by unfold Par at h; grind

lemma not_par (h : l ≠ m) (a : x ∈ l) (b : x ∈ m) : ¬ Par l m := fun k => h (k.eq a b)

lemma off (hl : l ∈ A.lines) : ∃ r, r ∉ l := by
  obtain ⟨a, b, c, -, -, -, h⟩ := A.triangle
  by_contra k; push Not at k
  exact h l hl ⟨k a, k b, k c⟩

variable (A)
/-- A dilatation: `σ(P)σ(Q)` is parallel to `PQ` for all `P ≠ Q`. -/
def IsDil (σ : Equiv.Perm P) : Prop := ∀ p q, p ≠ q → Par (A.ln (σ p) (σ q)) (A.ln p q)
/-- A translation: a dilatation that is the identity or has no fixed point. -/
def IsTrans (σ : Equiv.Perm P) : Prop := A.IsDil σ ∧ (σ = 1 ∨ ∀ p, σ p ≠ p)
/-- The translations all of whose traces are parallel to `l`, and the identity. -/
def IsDir (l : Set P) (σ : Equiv.Perm P) : Prop :=
  A.IsTrans σ ∧ ∀ p, σ p ≠ p → Par (A.ln p (σ p)) l
variable {A}

/-! Step 1: points and lines. -/

lemma two_lines (p : P) : ∃ l ∈ A.lines, ∃ m ∈ A.lines, l ≠ m ∧ p ∈ l ∧ p ∈ m := by
  obtain ⟨a, b, c, ab, ac, bc, h⟩ := A.triangle
  by_contra k; push Not at k
  -- the lines that join `p` to those of the three points that differ from `p` would be equal
  have key : ∀ u v, u ≠ p → v ≠ p → A.ln p u = A.ln p v := fun u v hu hv => by
    by_contra e
    exact k _ (ln_line hu.symm) _ (ln_line hv.symm) e (ln_left hu.symm) (ln_left hv.symm)
  obtain ⟨u, hu⟩ : ∃ u, u ≠ p := by
    by_cases e : a = p
    · exact ⟨b, fun k => ab (e.trans k.symm)⟩
    · exact ⟨a, e⟩
  have all : ∀ v, v ∈ A.ln p u := fun v => by
    by_cases e : v = p
    · rw [e]; exact ln_left hu.symm
    · rw [key u v hu e]; exact ln_right (Ne.symm e)
  exact h _ (ln_line hu.symm) ⟨all a, all b, all c⟩

lemma other (A : AffinePlane P) (p : P) : ∃ q, q ≠ p := by
  obtain ⟨a, b, -, ab, -⟩ := A.triangle
  by_cases e : a = p
  · exact ⟨b, fun k => ab (e.trans k.symm)⟩
  · exact ⟨a, e⟩

lemma two_points (hl : l ∈ A.lines) : ∃ p ∈ l, ∃ q ∈ l, p ≠ q := by
  have ne : ∃ p, p ∈ l := by
    by_contra k; push Not at k
    obtain ⟨p, -⟩ := off hl
    obtain ⟨m, hm, n, hn, mn, pm, pn⟩ := two_lines (A := A) p
    exact mn ((A.playfair l hl p (k p)).unique ⟨hm, pm, fun x _ => k x⟩ ⟨hn, pn, fun x _ => k x⟩)
  obtain ⟨p, pl⟩ := ne
  by_contra k; push Not at k
  obtain ⟨q, qp⟩ := other A p
  obtain ⟨r, hr⟩ := off (A := A) (ln_line qp.symm)
  have rq : r ≠ q := by rintro rfl; exact hr (ln_right qp.symm)
  have rp : r ≠ p := by rintro rfl; exact hr (ln_left qp.symm)
  have p1 : p ∉ A.ln r q := fun h => hr
    (by rw [ln_eq (ln_line rq) qp.symm h (ln_right rq)]; exact ln_left rq)
  obtain ⟨n, ⟨hn, rn, dn⟩, -⟩ := A.playfair _ (ln_line qp.symm) r hr
  have p2 : p ∉ n := fun h => dn p h (ln_left qp.symm)
  have q2 : q ∉ n := fun h => dn q h (ln_right qp.symm)
  have only : ∀ x ∈ l, x = p := fun x hx => (k p pl x hx).symm
  have e := (A.playfair l hl r (fun h => rp (only r h))).unique
    ⟨ln_line rq, ln_left rq, fun x hx h => p1 (only x h ▸ hx)⟩
    ⟨hn, rn, fun x hx h => p2 (only x h ▸ hx)⟩
  exact q2 (e ▸ ln_right rq)

lemma three_lines (p : P) : ∃ l ∈ A.lines, ∃ m ∈ A.lines, ∃ n ∈ A.lines,
    l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ p ∈ l ∧ p ∈ m ∧ p ∈ n := by
  obtain ⟨q, qp⟩ := other A p
  obtain ⟨r, hr⟩ := off (A := A) (ln_line qp.symm)
  have rq : q ≠ r := by rintro rfl; exact hr (ln_right qp.symm)
  have rp : p ≠ r := by rintro rfl; exact hr (ln_left qp.symm)
  have pn : p ∉ A.ln q r := fun h => hr
    (by rw [ln_eq (ln_line rq) qp.symm h (ln_left rq)]; exact ln_right rq)
  obtain ⟨n, ⟨hn, pn', dn⟩, -⟩ := A.playfair _ (ln_line rq) p pn
  refine ⟨_, ln_line qp.symm, _, ln_line rp, n, hn, ?_, ?_, ?_, ln_left qp.symm, ln_left rp, pn'⟩
  · intro e; exact hr (e ▸ ln_right rp)
  · intro e; exact dn q (e ▸ ln_right qp.symm) (ln_left rq)
  · intro e; exact dn r (e ▸ ln_right rp) (ln_right rq)

variable {σ τ ρ : Equiv.Perm P}

lemma ne_map (h : p ≠ q) : σ p ≠ σ q := fun e => h (σ.injective e)

lemma dil_image (h : A.IsDil σ) (hl : l ∈ A.lines) : σ '' l ∈ A.lines ∧ Par (σ '' l) l := by
  obtain ⟨p, pl, q, ql, pq⟩ := two_points hl
  have par : ∀ r ∈ l, r ≠ p → A.ln (σ p) (σ r) = A.ln (σ p) (σ q) := fun r rl rp => by
    have a := h p r rp.symm
    have b := h p q pq
    rw [ln_eq hl rp.symm pl rl] at a
    rw [ln_eq hl pq pl ql] at b
    exact (par_trans (ln_line (ne_map rp.symm)) hl (ln_line (ne_map pq)) a b.symm).eq
      (ln_left (ne_map rp.symm)) (ln_left (ne_map pq))
  have e : σ '' l = A.ln (σ p) (σ q) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨r, rl, rfl⟩
      by_cases rp : r = p
      · rw [rp]; exact ln_left (ne_map pq)
      · rw [← par r rl rp]; exact ln_right (ne_map (Ne.symm rp))
    · intro y hy
      obtain ⟨r, rfl⟩ := σ.surjective y
      refine ⟨r, ?_, rfl⟩
      by_cases rp : r = p
      · rw [rp]; exact pl
      have a := h p r (Ne.symm rp)
      have b := h p q pq
      rw [ln_eq (ln_line (ne_map pq)) (ne_map (Ne.symm rp)) (ln_left (ne_map pq)) hy] at a
      rw [ln_eq hl pq pl ql] at b
      have c := (par_trans (ln_line (Ne.symm rp)) (ln_line (ne_map pq)) hl a.symm b).eq
        (ln_left (Ne.symm rp)) pl
      exact c ▸ ln_right (Ne.symm rp)
  rw [e]
  have b := h p q pq
  rw [ln_eq hl pq pl ql] at b
  exact ⟨ln_line (ne_map pq), b⟩

/-! Step 2: two points suffice. -/

lemma ext_off (h : A.IsDil σ) (k : A.IsDil τ) (pq : p ≠ q) (a : σ p = τ p) (b : σ q = τ q)
    (hr : r ∉ A.ln p q) : σ r = τ r := by
  have pr : p ≠ r := by rintro rfl; exact hr (ln_left pq)
  have qr : q ≠ r := by rintro rfl; exact hr (ln_right pq)
  have np : ¬ Par (A.ln p r) (A.ln q r) := by
    refine not_par (fun e => hr ?_) (ln_right pr) (ln_right qr)
    rw [ln_eq (ln_line pr) pq (ln_left pr) (e ▸ ln_left qr)]; exact ln_right pr
  -- both images lie on the two parallels
  have e1 : A.ln (σ p) (σ r) = A.ln (τ p) (τ r) :=
    (par_trans (ln_line (ne_map pr)) (ln_line pr) (ln_line (ne_map pr)) (h p r pr)
      (k p r pr).symm).eq (ln_left (ne_map pr)) (by rw [a]; exact ln_left (ne_map pr))
  have e2 : A.ln (σ q) (σ r) = A.ln (τ q) (τ r) :=
    (par_trans (ln_line (ne_map qr)) (ln_line qr) (ln_line (ne_map qr)) (h q r qr)
      (k q r qr).symm).eq (ln_left (ne_map qr)) (by rw [b]; exact ln_left (ne_map qr))
  refine one (ln_line (ne_map (σ := σ) pr)) (ln_line (ne_map (σ := σ) qr)) (fun e => np ?_)
    (ln_right (ne_map pr)) (ln_right (ne_map qr)) (by rw [e1]; exact ln_right (ne_map pr))
    (by rw [e2]; exact ln_right (ne_map qr))
  exact par_trans (ln_line pr) (ln_line (ne_map (σ := σ) pr)) (ln_line qr) (h p r pr).symm
    (e ▸ h q r qr)

lemma dil_ext (h : A.IsDil σ) (k : A.IsDil τ) (pq : p ≠ q) (a : σ p = τ p) (b : σ q = τ q) :
    σ = τ := by
  ext r
  by_cases hr : r ∈ A.ln p q
  · by_cases rp : r = p
    · rw [rp, a]
    obtain ⟨s, hs⟩ := off (A := A) (ln_line pq)
    have ps : p ≠ s := by rintro rfl; exact hs (ln_left pq)
    refine ext_off h k ps a (ext_off h k pq a b hs) fun hr' => hs ?_
    rw [← ln_eq (ln_line pq) (Ne.symm rp) (ln_left pq) hr,
      ln_eq (ln_line ps) (Ne.symm rp) (ln_left ps) hr']
    exact ln_right ps
  · exact ext_off h k pq a b hr

lemma dil_one : A.IsDil 1 := fun _ _ _ => Par.refl _

lemma one_fixed (h : A.IsDil σ) (n : σ ≠ 1) (a : σ p = p) (b : σ q = q) : p = q := by
  by_contra e; exact n (dil_ext h dil_one e a b)

/-! Step 3: traces. -/

lemma trace_image (h : A.IsDil σ) (n : p ≠ σ p) : σ '' (A.ln p (σ p)) = A.ln p (σ p) :=
  (dil_image h (ln_line n)).2.eq ⟨p, ln_left n, rfl⟩ (ln_right n)

lemma traces_par (h : A.IsTrans τ) (n : τ ≠ 1) (p q : P) :
    Par (A.ln p (τ p)) (A.ln q (τ q)) := by
  have f := h.2.resolve_left n
  by_contra k
  obtain ⟨x, a, b⟩ := meet k
  have a' : τ x ∈ A.ln p (τ p) := trace_image h.1 (f p).symm ▸ ⟨x, a, rfl⟩
  have b' : τ x ∈ A.ln q (τ q) := trace_image h.1 (f q).symm ▸ ⟨x, b, rfl⟩
  exact f x (one (ln_line (f p).symm) (ln_line (f q).symm) (fun e => k (Or.inl e)) a' b' a b)

/-! Step 4: one point suffices for translations. -/

lemma trans_ext (h : A.IsTrans τ) (k : A.IsTrans ρ) (e : τ p = ρ p) : τ = ρ := by
  by_cases fix : τ p = p
  · rw [h.2.resolve_right fun f => f p fix, k.2.resolve_right fun f => f p (e ▸ fix)]
  have t1 : τ ≠ 1 := by rintro rfl; exact fix rfl
  have r1 : ρ ≠ 1 := by rintro rfl; exact fix e
  obtain ⟨q, hq⟩ := off (A := A) (ln_line (Ne.symm fix))
  have pq : p ≠ q := by rintro rfl; exact hq (ln_left (Ne.symm fix))
  have fq := (h.2.resolve_left t1 q).symm
  have gq := (k.2.resolve_left r1 q).symm
  -- both images lie on the parallel to the trace through `q`
  have e1 : A.ln q (τ q) = A.ln q (ρ q) := by
    have a := traces_par h t1 q p
    have b := traces_par k r1 p q
    rw [← e] at b
    exact (par_trans (ln_line fq) (ln_line (Ne.symm fix)) (ln_line gq) a b).eq
      (ln_left fq) (ln_left gq)
  -- and on the parallel to `pq` through the image of `p`
  have e2 : A.ln (τ p) (τ q) = A.ln (ρ p) (ρ q) :=
    (par_trans (ln_line (ne_map pq)) (ln_line pq) (ln_line (ne_map pq)) (h.1 p q pq)
      (k.1 p q pq).symm).eq (ln_left (ne_map pq)) (by rw [e]; exact ln_left (ne_map pq))
  refine dil_ext h.1 k.1 pq e (one (ln_line fq) (ln_line (ne_map (σ := τ) pq)) (fun c => ?_)
    (ln_right fq) (ln_right (ne_map pq)) (e1 ▸ ln_right gq) (e2 ▸ ln_right (ne_map pq)))
  have d := (par_trans (ln_line (Ne.symm fix)) (ln_line fq) (ln_line pq)
    (traces_par h t1 p q) (c ▸ h.1 p q pq)).eq (ln_left (Ne.symm fix)) (ln_left pq)
  exact hq (d ▸ ln_right pq)

/-! Step 5: groups. -/

lemma app_inv (σ : Equiv.Perm P) (p : P) : σ (σ⁻¹ p) = p := σ.apply_symm_apply p
lemma inv_app (σ : Equiv.Perm P) (p : P) : σ⁻¹ (σ p) = p := σ.symm_apply_apply p

lemma dil_mul (h : A.IsDil σ) (k : A.IsDil τ) : A.IsDil (σ * τ) := fun p q pq =>
  par_trans (ln_line (ne_map (σ := σ * τ) pq)) (ln_line (ne_map (σ := τ) pq)) (ln_line pq)
    (h _ _ (ne_map pq)) (k p q pq)

lemma dil_inv (h : A.IsDil σ) : A.IsDil σ⁻¹ := fun p q pq => by
  have := h (σ⁻¹ p) (σ⁻¹ q) (ne_map pq)
  rw [app_inv, app_inv] at this
  exact this.symm

lemma trans_inv (h : A.IsTrans τ) : A.IsTrans τ⁻¹ := by
  refine ⟨dil_inv h.1, h.2.imp (fun e => by rw [e, inv_one]) fun f p e => f p ?_⟩
  exact (Equiv.Perm.inv_eq_iff_eq.mp e).symm

lemma trans_mul (h : A.IsTrans ρ) (k : A.IsTrans τ) : A.IsTrans (ρ * τ) := by
  refine ⟨dil_mul h.1 k.1, or_iff_not_imp_right.mpr fun f => ?_⟩
  push Not at f
  obtain ⟨p, hp⟩ := f
  have : τ p = ρ⁻¹ p := (Equiv.Perm.eq_inv_iff_eq).mpr hp
  rw [trans_ext k (trans_inv h) this, mul_inv_cancel]

lemma trans_conj (h : A.IsDil σ) (k : A.IsTrans τ) : A.IsTrans (σ * τ * σ⁻¹) := by
  refine ⟨dil_mul (dil_mul h k.1) (dil_inv h), k.2.imp (fun e => by rw [e]; group) fun f q e => ?_⟩
  exact f (σ⁻¹ q) (Equiv.Perm.eq_inv_iff_eq.mpr e)

variable (A)
/-- The group of all dilatations. -/
def Dil : Subgroup (Equiv.Perm P) where
  carrier := {σ | A.IsDil σ}
  mul_mem' := dil_mul
  one_mem' := dil_one
  inv_mem' := dil_inv

/-- The group `T` of the translations. -/
def T : Subgroup (Equiv.Perm P) where
  carrier := {σ | A.IsTrans σ}
  mul_mem' := trans_mul
  one_mem' := ⟨dil_one, Or.inl rfl⟩
  inv_mem' := trans_inv
variable {A}

lemma dir_mul (hl : l ∈ A.lines) (h : A.IsDir l ρ) (k : A.IsDir l τ) : A.IsDir l (ρ * τ) := by
  refine ⟨trans_mul h.1 k.1, fun p f => ?_⟩
  obtain ⟨m, hm, pm, ml⟩ := through hl p
  have on : ∀ {κ : Equiv.Perm P}, A.IsDir l κ → ∀ {x}, x ∈ m → κ x ∈ m := fun {κ} a {x} xm => by
    by_cases e : κ x = x
    · rw [e]; exact xm
    · rw [(par_trans hm hl (ln_line (Ne.symm e)) ml (a.2 x e).symm).eq xm (ln_left (Ne.symm e))]
      exact ln_right (Ne.symm e)
  rw [ln_eq hm (Ne.symm f) pm (on h (on k pm))]; exact ml

variable (A)
/-- For a line `l` the group `T_π`, where `π` is the class of the lines parallel to `l`. -/
def Tdir (l : A.lines) : Subgroup (Equiv.Perm P) where
  carrier := {σ | A.IsDir l σ}
  mul_mem' := dir_mul l.2
  one_mem' := ⟨⟨dil_one, Or.inl rfl⟩, fun _ h => (h rfl).elim⟩
  inv_mem' := by
    intro τ h
    refine ⟨trans_inv h.1, fun p f => ?_⟩
    have g : τ (τ⁻¹ p) ≠ τ⁻¹ p := by rw [app_inv]; exact Ne.symm f
    have := h.2 _ g
    rw [app_inv, ln_comm] at this
    exact this
variable {A}

lemma dir_conj (hl : l ∈ A.lines) (h : A.IsDil σ) (k : A.IsDir l τ) :
    A.IsDir l (σ * τ * σ⁻¹) := by
  refine ⟨trans_conj h k.1, fun q f => ?_⟩
  obtain ⟨p, rfl⟩ := σ.surjective q
  simp only [Equiv.Perm.mul_apply, inv_app] at f ⊢
  have g : τ p ≠ p := fun e => f (by rw [e])
  exact par_trans (ln_line (ne_map (Ne.symm g))) (ln_line (Ne.symm g)) hl (h p _ (Ne.symm g))
    (k.2 p g)

/-- A translation has only one direction. -/
lemma dir_unique (hl : l ∈ A.lines) (hm : m ∈ A.lines) (n : ¬ Par l m)
    (h : A.IsDir l τ) (k : A.IsDir m τ) : τ = 1 := by
  by_contra t
  have f := h.1.2.resolve_left t
  obtain ⟨p, -⟩ := two_points hl
  exact n (par_trans hl (ln_line (f p).symm) hm (h.2 p (f p)).symm (k.2 p (f p)))

/-- Every translation has a direction. -/
lemma dir_self (h : A.IsTrans τ) (f : τ p ≠ p) : A.IsDir (A.ln p (τ p)) τ :=
  ⟨h, fun q _ => traces_par h (by rintro rfl; exact f rfl) q p⟩

/-! Step 6: commuting. -/

lemma comm_ne (hl : l ∈ A.lines) (hm : m ∈ A.lines) (n : ¬ Par l m)
    (h : A.IsDir l τ) (k : A.IsDir m ρ) : τ * ρ = ρ * τ := by
  have a : A.IsDir m (τ * ρ * τ⁻¹ * ρ⁻¹) :=
    (A.Tdir ⟨m, hm⟩).mul_mem (dir_conj hm h.1.1 k) ((A.Tdir ⟨m, hm⟩).inv_mem k)
  have b : A.IsDir l (τ * ρ * τ⁻¹ * ρ⁻¹) := by
    have := (A.Tdir ⟨l, hl⟩).mul_mem h (dir_conj hl k.1.1 ((A.Tdir ⟨l, hl⟩).inv_mem h))
    rwa [show τ * (ρ * τ⁻¹ * ρ⁻¹) = τ * ρ * τ⁻¹ * ρ⁻¹ by group] at this
  have c := dir_unique hl hm n b a
  rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at c

lemma comm_all (hl : l ∈ A.lines) (hm : m ∈ A.lines) (n : ¬ Par l m)
    (h : A.IsDir l τ) (t : τ ≠ 1) (k : A.IsDir m ρ) (r : ρ ≠ 1) :
    ∀ κ κ', A.IsTrans κ → A.IsTrans κ' → κ * κ' = κ' * κ := by
  obtain ⟨p, -⟩ := two_points hl
  -- two translations of the same direction commute, with the help of a third one
  have same : ∀ {j} {κ κ' μ : Equiv.Perm P}, j ∈ A.lines → A.IsDir j κ → A.IsDir j κ' →
      A.IsTrans μ → ¬ A.IsDir j μ → κ * κ' = κ' * κ := by
    intro j κ κ' μ hj a b c d
    have go : ∀ {ν}, A.IsTrans ν → ¬ A.IsDir j ν → κ * ν = ν * κ := fun {ν} c d => by
      have f : ν p ≠ p := by
        intro e
        have : ν = 1 := c.2.resolve_right fun f => f p e
        exact d (this ▸ (A.Tdir ⟨j, hj⟩).one_mem)
      refine comm_ne hj (ln_line f.symm) (fun e => d ⟨c, fun q g => ?_⟩) a (dir_self c f)
      exact par_trans (ln_line g.symm) (ln_line f.symm) hj ((dir_self c f).2 q g) e.symm
    have e1 := go c d
    have e2 : κ * (μ * κ') = (μ * κ') * κ := go (trans_mul c b.1) fun e => d (by
      have := (A.Tdir ⟨j, hj⟩).mul_mem e ((A.Tdir ⟨j, hj⟩).inv_mem b)
      rwa [mul_inv_cancel_right] at this)
    rw [← mul_assoc, e1, mul_assoc, mul_assoc] at e2
    exact mul_left_cancel e2
  intro κ κ' a b
  by_cases ka : κ = 1
  · rw [ka, one_mul, mul_one]
  by_cases kb : κ' = 1
  · rw [kb, one_mul, mul_one]
  have fa := a.2.resolve_left ka p
  have fb := b.2.resolve_left kb p
  have la := ln_line (A := A) fa.symm
  by_cases e : Par (A.ln p (κ p)) (A.ln p (κ' p))
  · have b' : A.IsDir (A.ln p (κ p)) κ' := ⟨b, fun q g =>
      par_trans (ln_line g.symm) (ln_line fb.symm) la ((dir_self b fb).2 q g) e.symm⟩
    -- one of the two given translations has another direction
    by_cases c : A.IsDir (A.ln p (κ p)) τ
    · refine same la (dir_self a fa) b' k.1 fun d => ?_
      have ft := h.1.2.resolve_left t p
      have fr := k.1.2.resolve_left r p
      have x := par_trans hl (ln_line ft.symm) la (h.2 p ft).symm (c.2 p ft)
      have y := par_trans hm (ln_line fr.symm) la (k.2 p fr).symm (d.2 p fr)
      exact n (par_trans hl la hm x y.symm)
    · exact same la (dir_self a fa) b' h.1 c
  · exact comm_ne la (ln_line fb.symm) e (dir_self a fa) (dir_self b fb)

/-- geo.coordinates.rigid.proof. Parts (a) to (f), in this order. A class of parallel lines is
given by one of its lines. -/
theorem rigid (A : AffinePlane P) :
    ((∀ l ∈ A.lines, ∃ p ∈ l, ∃ q ∈ l, p ≠ q) ∧
      (∀ p, ∃ l ∈ A.lines, ∃ m ∈ A.lines, ∃ n ∈ A.lines,
        l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ p ∈ l ∧ p ∈ m ∧ p ∈ n) ∧
      ∀ σ, A.IsDil σ → ∀ l ∈ A.lines, σ '' l ∈ A.lines ∧ Par (σ '' l) l) ∧
    ((∀ σ τ p q, A.IsDil σ → A.IsDil τ → p ≠ q → σ p = τ p → σ q = τ q → σ = τ) ∧
      ∀ σ p q, A.IsDil σ → σ ≠ 1 → σ p = p → σ q = q → p = q) ∧
    ((∀ σ p, A.IsDil σ → p ≠ σ p → σ '' (A.ln p (σ p)) = A.ln p (σ p)) ∧
      ∀ τ, A.IsTrans τ → τ ≠ 1 → ∀ p q, Par (A.ln p (τ p)) (A.ln q (τ q))) ∧
    (∀ τ ρ p, A.IsTrans τ → A.IsTrans ρ → τ p = ρ p → τ = ρ) ∧
    (A.T ≤ A.Dil ∧ (A.T.subgroupOf A.Dil).Normal ∧
      (∀ l, A.Tdir l ≤ A.T) ∧
      ∀ l, ∀ σ ∈ A.Dil, ∀ τ ∈ A.Tdir l, σ * τ * σ⁻¹ ∈ A.Tdir l) ∧
    ((∃ l m, ¬ Par l.1 m.1 ∧ (∃ τ ∈ A.Tdir l, τ ≠ 1) ∧ ∃ ρ ∈ A.Tdir m, ρ ≠ 1) →
      ∀ κ ∈ A.T, ∀ κ' ∈ A.T, κ * κ' = κ' * κ) := by
  refine ⟨⟨fun _ => two_points, three_lines, fun _ h _ => dil_image h⟩,
    ⟨fun _ _ _ _ => dil_ext, fun _ _ _ => one_fixed⟩,
    ⟨fun _ _ => trace_image, fun _ => traces_par⟩, fun _ _ _ => trans_ext,
    ⟨fun _ h => h.1, ⟨fun n h g => ?_⟩, fun _ _ h => h.1, fun l _ h _ => dir_conj l.2 h⟩, ?_⟩
  · exact trans_conj g.2 h
  · rintro ⟨l, m, n, ⟨τ, h, t⟩, ρ, k, r⟩ κ a κ' b
    exact comm_all l.2 m.2 n h t k r κ κ' a b

end AffinePlane
end Arche.Lessons.GeoCoordinates.Plane

