import Arche.Lessons.GeoCoordinates.Stretchings
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.RingTheory.LocalRing.Basic

/-! The division ring of an affine plane in which (D1) holds. -/

set_option linter.unusedSectionVars false

namespace Arche.Lessons.GeoCoordinates.Plane.AffinePlane
variable {P : Type*} (A : AffinePlane P) [D1 A]

instance : CommGroup A.T :=
  { (inferInstance : Group A.T) with
    mul_comm := fun a b => Subtype.ext ((Translations.translations A).2 a a.2 b b.2) }

/-- The commutative group of the translations, written additively. -/
abbrev V := Additive A.T

variable {A}
/-- The map of the points that belongs to an element of `V`. -/
def mv (τ : A.V) : Equiv.Perm P := (Additive.toMul τ).1

lemma mv_add (τ ρ : A.V) : mv (τ + ρ) = mv τ * mv ρ := rfl
lemma mv_zero : mv (0 : A.V) = 1 := rfl
lemma mv_trans (τ : A.V) : A.IsTrans (mv τ) := (Additive.toMul τ).2
lemma mv_inj {τ ρ : A.V} (h : mv τ = mv ρ) : τ = ρ := Subtype.ext h
lemma mv_ext {τ ρ : A.V} {p : P} (h : mv τ p = mv ρ p) : τ = ρ :=
  mv_inj (trans_ext (mv_trans τ) (mv_trans ρ) h)
lemma mv_ne {τ : A.V} (h : τ ≠ 0) (p : P) : mv τ p ≠ p := fun e => h (mv_ext (p := p) e)

lemma dir_add {l : Set P} (hl : l ∈ A.lines) {τ ρ : A.V} (h : A.IsDir l (mv τ))
    (k : A.IsDir l (mv ρ)) : A.IsDir l (mv (τ + ρ)) := (A.Tdir ⟨l, hl⟩).mul_mem h k
lemma dir_neg {l : Set P} (hl : l ∈ A.lines) {τ : A.V} (h : A.IsDir l (mv τ)) :
    A.IsDir l (mv (-τ)) := (A.Tdir ⟨l, hl⟩).inv_mem h
lemma dir_zero {l : Set P} (hl : l ∈ A.lines) : A.IsDir l (mv (0 : A.V)) :=
  (A.Tdir ⟨l, hl⟩).one_mem

variable (A)
/-- Step 1: the ring `K` of the homomorphisms `T → T` that map each `T_π` into itself. -/
def K : Subring (AddMonoid.End A.V) where
  carrier := {α | ∀ l ∈ A.lines, ∀ τ, A.IsDir l (mv τ) → A.IsDir l (mv (α τ))}
  mul_mem' := fun a b l hl τ h => a l hl _ (b l hl τ h)
  one_mem' := fun _ _ _ h => h
  add_mem' := fun a b l hl τ h => dir_add hl (a l hl τ h) (b l hl τ h)
  zero_mem' := fun _ hl _ _ => dir_zero hl
  neg_mem' := fun a l hl τ h => dir_neg hl (a l hl τ h)
variable {A}

/-- The translation `τ_{pq}`. -/
noncomputable def tp (A : AffinePlane P) [D1 A] (p q : P) : A.V :=
  Additive.ofMul ⟨((Translations.translations A).1 p q).choose, ((Translations.translations A).1 p q).choose_spec.1.1⟩

variable {p q r s u x o q' r' : P} {l m n : Set P} {τ ρ : A.V}

lemma tp_app (p q : P) : mv (A.tp p q) p = q := ((Translations.translations A).1 p q).choose_spec.1.2
lemma tp_eq (h : mv τ p = q) : A.tp p q = τ := mv_ext (p := p) ((tp_app p q).trans h.symm)
lemma tp_add (p q r : P) : A.tp p r = A.tp q r + A.tp p q := tp_eq (by
  rw [mv_add, Equiv.Perm.mul_apply, tp_app, tp_app])
lemma tp_dir (h : p ≠ q) : A.IsDir (A.ln p q) (mv (A.tp p q)) := by
  have := dir_self (mv_trans (A.tp p q)) (p := p) (by rw [tp_app]; exact h.symm)
  rwa [tp_app] at this
lemma tp_ne (h : p ≠ q) : A.tp p q ≠ 0 := fun e => h (by
  have := tp_app (A := A) p q
  rwa [e] at this)
/-- A translation of direction `l` moves a point along the line of the class through it. -/
lemma dir_on (_ : l ∈ A.lines) (h : A.IsDir l (mv τ)) (hp : p ∈ l) : mv τ p ∈ l := by
  by_cases e : mv τ p = p
  · rw [e]; exact hp
  · rw [← (h.2 p e).eq (ln_left (Ne.symm e)) hp]; exact ln_right (Ne.symm e)
lemma dir_par (hl : l ∈ A.lines) (hm : m ∈ A.lines) (h : A.IsDir l (mv τ)) (k : Par l m) :
    A.IsDir m (mv τ) :=
  ⟨h.1, fun p f => par_trans (ln_line (Ne.symm f)) hl hm (h.2 p f) k⟩
lemma dir_of (hl : l ∈ A.lines) (hp : p ∈ l) (hq : q ∈ l) : A.IsDir l (mv (A.tp p q)) := by
  by_cases e : p = q
  · have : A.tp p q = 0 := tp_eq (by rw [e]; rfl)
    rw [this]; exact dir_zero hl
  · rw [← ln_eq hl e hp hq]; exact tp_dir e

instance : Nontrivial A.V := by
  obtain ⟨p, q, -, h, -⟩ := A.triangle
  exact ⟨_, _, tp_ne h⟩

/-! Step 2: no divisors of zero. -/

lemma kill_other {α : AddMonoid.End A.V} (a : α ∈ A.K) (hl : l ∈ A.lines) (hm : m ∈ A.lines)
    (n : ¬ Par l m) (t : τ ≠ 0) (h : A.IsDir l (mv τ)) (z : α τ = 0) (k : A.IsDir m (mv ρ)) :
    α ρ = 0 := by
  obtain ⟨p, -⟩ := two_points hl
  have no : ¬ A.IsDir m (mv (ρ + τ)) := fun e => t (mv_inj (dir_unique hl hm n h (by
    have := dir_add hm (dir_neg hm k) e
    rwa [neg_add_cancel_left] at this)))
  have ne : ρ + τ ≠ 0 := fun e => no (e ▸ dir_zero hm)
  have f := (mv_ne ne p).symm
  have d := dir_self (mv_trans (ρ + τ)) f.symm
  have e : α ρ = α (ρ + τ) := by rw [map_add, z, add_zero]
  exact mv_inj (dir_unique (ln_line f) hm (fun c => no (dir_par (ln_line f) hm d c))
    (e ▸ a _ (ln_line f) _ d) (a m hm ρ k))

lemma kill {α : AddMonoid.End A.V} (a : α ∈ A.K) (t : τ ≠ 0) (z : α τ = 0) : α = 0 := by
  obtain ⟨p, -⟩ := A.triangle
  have f := (mv_ne t p).symm
  have hl := ln_line (A := A) f
  have d := dir_self (mv_trans τ) f.symm
  obtain ⟨r, hr⟩ := off hl
  have pr := ne_of (ln_left f) hr
  -- a translation of another direction
  have n : ¬ Par (A.ln p (mv τ p)) (A.ln p r) := fun c =>
    hr (c.eq (ln_left f) (ln_left pr) ▸ ln_right pr)
  have zr := kill_other a hl (ln_line pr) n t d z (tp_dir pr)
  refine AddMonoidHom.ext fun κ => ?_
  by_cases k0 : κ = 0
  · rw [k0]; exact map_zero α
  have g := (mv_ne k0 p).symm
  have dk := dir_self (mv_trans κ) g.symm
  by_cases c : Par (A.ln p (mv τ p)) (A.ln p (mv κ p))
  · exact (kill_other a (ln_line pr) hl (fun c => n c.symm) (tp_ne pr) (tp_dir pr) zr
      (dir_par (ln_line g) hl dk c.symm))
  · exact (kill_other a hl (ln_line g) c t d z dk)

/-! Step 3: from a number to a stretching. -/

lemma stretch {α : AddMonoid.End A.V} (a : α ∈ A.K) (z : α ≠ 0) (o : P) :
    ∃! σ : Equiv.Perm P, A.IsDil σ ∧ σ o = o ∧ ∀ τ : A.V, mv (α τ) = σ * mv τ * σ⁻¹ := by
  let f : P → P := fun q => mv (α (A.tp o q)) o
  have fo : f o = o := by
    have : A.tp o o = 0 := tp_eq rfl
    simp only [f, this, map_zero]; rfl
  have step : ∀ q r, f r = mv (α (A.tp q r)) (f q) := fun q r => by
    simp only [f]; rw [tp_add o q r, map_add]; rfl
  have par : ∀ q r, q ≠ r → f q ≠ f r ∧ Par (A.ln (f q) (f r)) (A.ln q r) := fun q r qr => by
    have ne : α (A.tp q r) ≠ 0 := fun e => z (kill a (tp_ne qr) e)
    have g := mv_ne ne (f q)
    rw [step q r]
    exact ⟨g.symm, (a _ (ln_line qr) _ (tp_dir qr)).2 _ g⟩
  -- the image of a point stays on its line through `o`
  have ray : ∀ q, o ≠ q → f q ∈ A.ln o q ∧ f q ≠ o := fun q oq => by
    have h := par o q oq
    rw [fo] at h
    exact ⟨h.2.eq (ln_left h.1) (ln_left oq) ▸ ln_right h.1, h.1.symm⟩
  have sur : Function.Surjective f := fun x => by
    by_cases ox : o = x
    · exact ⟨o, fo.trans ox⟩
    obtain ⟨r, hr⟩ := off (A := A) (ln_line ox)
    have or' := ne_of (ln_left ox) hr
    obtain ⟨r1, r2⟩ := ray r or'
    have r3 : f r ∉ A.ln o x := fun h => r2 (one (ln_line or') (ln_line ox)
      (fun e => hr (e ▸ ln_right or')) r1 h (ln_left or') (ln_left ox))
    have xr := ne_of (ln_right ox) r3
    have hk := ln_line (A := A) xr
    have np : ¬ Par (A.pl (A.ln x (f r)) r) (A.ln o x) := fun e => r3 (by
      rw [← (par_trans hk (pl_line hk r) (ln_line ox) (pl_par hk r).symm e).eq (ln_left xr)
        (ln_right ox)]
      exact ln_right xr)
    obtain ⟨q, q1, q2⟩ := meet np
    have oq : o ≠ q := by
      rintro rfl
      have e := ln_eq (pl_line hk r) or' q1 (pl_mem hk r)
      have e' := (pl_par hk r).eq (e ▸ r1) (ln_right xr)
      have e2 : A.ln o r = A.ln o x := by
        rw [e, e']; exact (ln_eq hk ox (e' ▸ q1) (ln_left xr)).symm
      exact hr (e2 ▸ ln_right or')
    have qr := ne_of q2 hr
    refine ⟨q, ?_⟩
    have h1 : f q ∈ A.ln o x := by rw [← ln_eq (ln_line ox) oq (ln_left ox) q2]; exact (ray q oq).1
    have h2 := par q r qr
    have h3 : A.ln (f q) (f r) = A.ln x (f r) := by
      refine (par_trans (ln_line h2.1) (ln_line qr) hk h2.2 ?_).eq (ln_right h2.1) (ln_right xr)
      rw [ln_eq (pl_line hk r) qr q1 (pl_mem hk r)]; exact pl_par hk r
    exact one (ln_line ox) hk (fun e => r3 (e ▸ ln_right xr)) h1 (h3 ▸ ln_left h2.1)
      (ln_right ox) (ln_left xr)
  have inj : Function.Injective f := fun q r e => by
    by_contra h; exact (par q r h).1 e
  let σ := Equiv.ofBijective f ⟨inj, sur⟩
  have dil : A.IsDil σ := fun q r qr => (par q r qr).2
  have so : σ⁻¹ o = o := by rw [Equiv.Perm.inv_eq_iff_eq]; exact fo.symm
  refine ⟨σ, ⟨dil, fo, fun τ => ?_⟩, fun ρ h => ?_⟩
  · refine trans_ext (p := o) (mv_trans _) (trans_conj dil (mv_trans τ)) ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, so]
    exact congrArg (fun κ => mv (α κ) o) (tp_eq rfl).symm
  · ext q
    have ρo : ρ⁻¹ o = o := by rw [Equiv.Perm.inv_eq_iff_eq]; exact h.2.1.symm
    have := h.2.2 (A.tp o q)
    calc ρ q = (ρ * mv (A.tp o q) * ρ⁻¹) o := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ρo, tp_app]
      _ = σ q := by rw [← this]; rfl

/-! Step 4: from a stretching to a number. -/

/-- Conjugation by a dilatation, as an endomorphism of the group of translations. -/
def conj (σ : Equiv.Perm P) (h : A.IsDil σ) : AddMonoid.End A.V where
  toFun τ := Additive.ofMul ⟨σ * mv τ * σ⁻¹, trans_conj h (mv_trans τ)⟩
  map_zero' := mv_inj (by change σ * 1 * σ⁻¹ = 1; group)
  map_add' τ ρ := mv_inj (by
    change σ * (mv τ * mv ρ) * σ⁻¹ = (σ * mv τ * σ⁻¹) * (σ * mv ρ * σ⁻¹); group)

lemma mv_conj {σ : Equiv.Perm P} (h : A.IsDil σ) (τ : A.V) :
    mv (conj σ h τ) = σ * mv τ * σ⁻¹ := rfl
lemma conj_mem {σ : Equiv.Perm P} (h : A.IsDil σ) : conj σ h ∈ A.K :=
  fun _ hl _ k => dir_conj hl h k
lemma conj_inv {σ : Equiv.Perm P} (h : A.IsDil σ) : conj σ h * conj σ⁻¹ (dil_inv h) = 1 := by
  refine AddMonoidHom.ext fun τ => mv_inj ?_
  change σ * (σ⁻¹ * mv τ * σ⁻¹⁻¹) * σ⁻¹ = mv τ; group
lemma inv_conj {σ : Equiv.Perm P} (h : A.IsDil σ) : conj σ⁻¹ (dil_inv h) * conj σ h = 1 := by
  refine AddMonoidHom.ext fun τ => mv_inj ?_
  change σ⁻¹ * (σ * mv τ * σ⁻¹) * σ⁻¹⁻¹ = mv τ; group
lemma conj_ne {σ : Equiv.Perm P} (h : A.IsDil σ) : conj σ h ≠ 0 := fun e => by
  have := conj_inv h
  rw [e, zero_mul] at this
  obtain ⟨τ, ht⟩ := exists_ne (0 : A.V)
  exact ht (DFunLike.congr_fun this τ).symm

lemma inverse (α : A.K) (h : α ≠ 0) : ∃ β : A.K, α * β = 1 ∧ β * α = 1 := by
  obtain ⟨o, -⟩ := A.triangle
  obtain ⟨σ, ⟨d, -, e⟩, -⟩ := stretch α.2 (fun k => h (Subtype.ext k)) o
  have : α.1 = conj σ d := AddMonoidHom.ext fun τ => mv_inj (e τ)
  refine ⟨⟨_, conj_mem (dil_inv d)⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change α.1 * _ = 1; rw [this]; exact conj_inv d
  · change _ * α.1 = 1; rw [this]; exact inv_conj d

/-! Step 6: all quotients exist. -/

lemma quotient [D2 A] (hl : l ∈ A.lines) (t : τ ≠ 0) (h : A.IsDir l (mv τ))
    (k : A.IsDir l (mv ρ)) : ∃! α : A.K, α.1 τ = ρ := by
  have uniq : ∀ α β : A.K, α.1 τ = ρ → β.1 τ = ρ → α = β := fun α β a b => by
    have := kill (α - β).2 t (by change α.1 τ - β.1 τ = 0; rw [a, b, sub_self])
    exact sub_eq_zero.mp (Subtype.ext this)
  by_cases r0 : ρ = 0
  · exact ⟨0, r0.symm, fun β b => uniq β 0 b r0.symm⟩
  obtain ⟨o, ho, -⟩ := two_points hl
  obtain ⟨σ, d, σo, σq⟩ := exists_stretch hl ho (dir_on hl h ho) (dir_on hl k ho)
    (mv_ne t o) (mv_ne r0 o)
  have e : conj σ d τ = ρ := by
    refine mv_ext (p := o) ?_
    have so : σ⁻¹ o = o := by rw [Equiv.Perm.inv_eq_iff_eq]; exact σo.symm
    rw [mv_conj, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, so, σq]
  exact ⟨⟨_, conj_mem d⟩, e, fun β b => uniq β _ b e⟩

end Arche.Lessons.GeoCoordinates.Plane.AffinePlane

namespace Arche.Lessons.GeoCoordinates.Scalars
open Plane Plane.AffinePlane
variable {P : Type*}

/-- geo.coordinates.scalars.proof. Parts (a) to (d), in this order. In (a) the ring laws and the
laws of a module are carried by the types `Ring A.K` and `Module A.K A.V`. -/
theorem scalars (A : AffinePlane P) [D1 A] :
    ((0 : A.K) ≠ 1 ∧ (∀ (α β : A.K) (τ : A.V), (α + β).1 τ = α.1 τ + β.1 τ) ∧
      (∀ (α β : A.K) (τ : A.V), (α * β).1 τ = α.1 (β.1 τ)) ∧
      ∃ _ : Module A.K A.V, ∀ (α : A.K) (τ : A.V), α • τ = α.1 τ) ∧
    (∀ o, (∀ α : A.K, α ≠ 0 → ∃! σ : Equiv.Perm P,
        A.IsDil σ ∧ σ o = o ∧ ∀ τ : A.V, mv (α.1 τ) = σ * mv τ * σ⁻¹) ∧
      ∀ σ : Equiv.Perm P, A.IsDil σ → σ o = o →
        ∃ α : A.K, α ≠ 0 ∧ ∀ τ : A.V, mv (α.1 τ) = σ * mv τ * σ⁻¹) ∧
    ((∀ α : A.K, α ≠ 0 → ∃ β : A.K, α * β = 1 ∧ β * α = 1) ∧
      ∀ (α : A.K) (τ : A.V), α.1 τ = 0 → α = 0 ∨ τ = 0) ∧
    (D2 A → ∀ l ∈ A.lines, ∀ τ ρ : A.V, A.IsDir l (mv τ) → A.IsDir l (mv ρ) → τ ≠ 0 →
      ∃! α : A.K, α.1 τ = ρ) := by
  refine ⟨⟨fun h => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, inferInstance, fun _ _ => rfl⟩,
    fun o => ⟨fun α h => stretch α.2 (fun k => h (Subtype.ext k)) o, fun σ d _ =>
      ⟨⟨_, conj_mem d⟩, fun k => conj_ne d (congrArg Subtype.val k), fun τ => mv_conj d τ⟩⟩,
    ⟨inverse, fun α τ h => ?_⟩, fun _ l hl τ ρ h k t => quotient hl t h k⟩
  · obtain ⟨τ, ht⟩ := exists_ne (0 : A.V)
    exact ht (DFunLike.congr_fun (congrArg Subtype.val h) τ).symm
  · by_cases t : τ = 0
    · exact Or.inr t
    · exact Or.inl (Subtype.ext (kill α.2 t h))

end Arche.Lessons.GeoCoordinates.Scalars
