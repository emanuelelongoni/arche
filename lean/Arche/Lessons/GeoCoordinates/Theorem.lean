import Arche.Lessons.GeoCoordinates.Scalars
import Arche.Lessons.GeoCoordinates.Numbers

/-! Coordinates from Desargues, and the numbers recovered from the plane. -/

set_option linter.unusedSectionVars false

namespace Arche.Lessons.GeoCoordinates.Plane.AffinePlane

/-- The ring of a plane with (D1) is a division ring, by geo.coordinates.scalars (c). -/
noncomputable instance {P : Type*} (A : AffinePlane P) [D1 A] : DivisionRing A.K :=
  have : Nontrivial A.K := ⟨0, 1, (Scalars.scalars A).1.1⟩
  DivisionRing.ofIsUnitOrEqZero fun α => by
    by_cases h : α = 0
    · exact Or.inr h
    · obtain ⟨β, a, b⟩ := (Scalars.scalars A).2.2.1.1 α h
      exact Or.inl ⟨⟨α, β, a, b⟩, rfl⟩

section Basis
variable {P : Type*} {A : AffinePlane P} [D1 A] {l m : Set P} {τ₁ τ₂ : A.V}

lemma smul_dir (hl : l ∈ A.lines) (α : A.K) (h : A.IsDir l (mv τ₁)) :
    A.IsDir l (mv (α • τ₁)) := α.2 l hl _ h
lemma smul_zero_or (α : A.K) (h : α • τ₁ = 0) (t : τ₁ ≠ 0) : α = 0 :=
  ((Scalars.scalars A).2.2.1.2 α τ₁ h).resolve_right t

/-- Step 2: two translations of different directions are a basis. -/
lemma basis_T [D2 A] (hl : l ∈ A.lines) (hm : m ∈ A.lines) (n : ¬ Par l m)
    (h1 : A.IsDir l (mv τ₁)) (h2 : A.IsDir m (mv τ₂)) (t1 : τ₁ ≠ 0) (t2 : τ₂ ≠ 0) (τ : A.V) :
    ∃! c : A.K × A.K, τ = c.1 • τ₁ + c.2 • τ₂ := by
  obtain ⟨p, -⟩ := A.triangle
  have a := pl_line hl p
  have b := pl_line hm (mv τ p)
  obtain ⟨r, r1, r2⟩ := meet (l := A.pl l p) (m := A.pl m (mv τ p)) fun e =>
    n (par_trans hl a hm (pl_par hl p).symm (par_trans a b hm e (pl_par hm _)))
  have split : τ = A.tp p r + A.tp r (mv τ p) := by
    rw [add_comm, ← tp_add]; exact (tp_eq rfl).symm
  obtain ⟨ξ, e1, -⟩ := (Scalars.scalars A).2.2.2 ‹_› l hl τ₁ (A.tp p r) h1
    (dir_par a hl (dir_of a (pl_mem hl p) r1) (pl_par hl p)) t1
  obtain ⟨η, e2, -⟩ := (Scalars.scalars A).2.2.2 ‹_› m hm τ₂ (A.tp r (mv τ p)) h2
    (dir_par b hm (dir_of b r2 (pl_mem hm _)) (pl_par hm _)) t2
  have e : τ = ξ • τ₁ + η • τ₂ := split.trans (congrArg₂ (· + ·) e1.symm e2.symm)
  refine ⟨(ξ, η), e, ?_⟩
  rintro ⟨ξ', η'⟩ e'
  have eq : (ξ - ξ') • τ₁ = (η' - η) • τ₂ := by
    have := e.symm.trans e'
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, this, add_comm]
  have z : (ξ - ξ') • τ₁ = 0 := mv_inj (dir_unique hl hm n (smul_dir hl _ h1)
    (eq ▸ smul_dir hm _ h2))
  have x1 := smul_zero_or _ z t1
  have x2 := smul_zero_or _ (eq.symm.trans z) t2
  exact Prod.ext (sub_eq_zero.mp x1).symm (sub_eq_zero.mp x2)

/-- Step 3: the coordinates with respect to three points that are not on one line. -/
lemma coordinates [D2 A] {o e₁ e₂ : P} (n1 : o ≠ e₁) (n2 : o ≠ e₂) (h : e₂ ∉ A.ln o e₁) :
    ∃ φ : P ≃ A.K × A.K, (∀ l, l ∈ A.lines ↔ φ '' l ∈ (coord A.K).lines) ∧
      φ o = (0, 0) ∧ φ e₁ = (1, 0) ∧ φ e₂ = (0, 1) := by
  have np : ¬ Par (A.ln o e₁) (A.ln o e₂) := fun k =>
    h (k.eq (ln_left n1) (ln_left n2) ▸ ln_right n2)
  have B := basis_T (ln_line n1) (ln_line n2) np (tp_dir n1) (tp_dir n2) (tp_ne n1) (tp_ne n2)
  generalize hτ₁ : A.tp o e₁ = τ₁ at *
  generalize hτ₂ : A.tp o e₂ = τ₂ at *
  let vec : A.K × A.K → A.V := fun c => c.1 • τ₁ + c.2 • τ₂
  let c : A.V → A.K × A.K := fun τ => (B τ).choose
  have vc : ∀ τ, vec (c τ) = τ := fun τ => (B τ).choose_spec.1.symm
  have cv : ∀ x, c (vec x) = x := fun x => ((B (vec x)).choose_spec.2 x rfl).symm
  have vadd : ∀ x y, vec (x + y) = vec x + vec y := fun x y => by
    simp only [vec, Prod.fst_add, Prod.snd_add, add_smul]; abel
  have vsmul : ∀ (κ : A.K) x, vec (κ • x) = κ • vec x := fun κ x => by
    simp only [vec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]
  let φ : P ≃ A.K × A.K :=
    { toFun := fun p => c (A.tp o p)
      invFun := fun x => mv (vec x) o
      left_inv := fun p => by simp only [vc]; exact tp_app o p
      right_inv := fun x => by simp only [tp_eq rfl]; exact cv x }
  have φv : ∀ p x, φ p = x ↔ A.tp o p = vec x := fun p x =>
    ⟨fun k => by rw [← k]; exact (vc _).symm, fun k => by change c _ = x; rw [k, cv]⟩
  -- a line goes to a line: `p` gives the base point and a translation gives the vector
  have key : ∀ l ∈ A.lines, ∀ p ∈ l, ∀ τ : A.V, τ ≠ 0 → A.IsDir l (mv τ) →
      φ '' l = L (φ p) (c τ) := by
    intro l hl p pl τ t d
    have mem : ∀ q, q ∈ l ↔ φ q ∈ L (φ p) (c τ) := fun q => by
      constructor
      · intro ql
        obtain ⟨κ, k, -⟩ := (Scalars.scalars A).2.2.2 ‹_› l hl τ (A.tp p q) d (dir_of hl pl ql) t
        refine ⟨κ, (φv _ _).mpr ?_⟩
        rw [vadd, vsmul, vc, ← (φv p (φ p)).mp rfl, tp_add o p q, add_comm]
        exact congrArg _ k.symm
      · rintro ⟨κ, k⟩
        have := (φv _ _).mp k
        rw [vadd, vsmul, vc, ← (φv p (φ p)).mp rfl, tp_add o p q, add_comm] at this
        have k := add_left_cancel this
        have := dir_on hl (smul_dir hl κ d) pl
        rwa [← k, tp_app] at this
    ext x
    constructor
    · rintro ⟨q, ql, rfl⟩; exact (mem q).mp ql
    · intro hx; exact ⟨φ.symm x, (mem _).mpr (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply x⟩
  have c0 : ∀ τ, τ ≠ 0 → c τ ≠ 0 := fun τ t k => t (by
    rw [← vc τ, k]; simp [vec])
  have lines : ∀ l ∈ A.lines, φ '' l ∈ (coord A.K).lines := fun l hl => by
    obtain ⟨p, pl, q, ql, pq⟩ := two_points hl
    exact ⟨φ p, _, c0 _ (tp_ne pq), key l hl p pl _ (tp_ne pq) (dir_of hl pl ql)⟩
  refine ⟨φ, fun l => ⟨lines l, ?_⟩, (φv _ _).mpr ?_, (φv _ _).mpr ?_, (φv _ _).mpr ?_⟩
  · rintro ⟨x, v, hv, k⟩
    -- the line through the point with coordinates `x` in the direction of the vector `v`
    have t : vec v ≠ 0 := fun k => hv (by
      rw [← cv v, k, ← cv 0]; simp [vec])
    have f := (mv_ne t (φ.symm x)).symm
    have := key _ (ln_line f) _ (ln_left f) _ t (dir_self (mv_trans _) f.symm)
    rw [cv, φ.apply_symm_apply, ← k] at this
    exact φ.injective.image_injective this ▸ ln_line f
  · have : A.tp o o = 0 := tp_eq rfl
    rw [this]; simp [vec]
  · rw [hτ₁]; simp [vec]
  · rw [hτ₂]; simp [vec]

end Basis

/-! Step 4: the numbers come back. -/

section Recover
variable {K : Type*} [DivisionRing K]

lemma shift_dir (v w : K × K) (p : K × K) (h : ∃ t : K, v = t • w) (hw : w ≠ 0) :
    (coord K).IsDir (L p w) (Equiv.addRight v) := by
  have ne : v ≠ 0 → ∀ p, (Equiv.addRight v) p ≠ p := fun h p e => h (by simpa using e)
  refine ⟨⟨fun p q pq => ?_, ?_⟩, fun q f => ?_⟩
  · refine (ln_par ((Equiv.addRight v).injective.ne pq) pq).mpr ⟨1, one_ne_zero, ?_⟩
    simp
  · by_cases v0 : v = 0
    · exact Or.inl (by ext1 x; simp [v0])
    · exact Or.inr (ne v0)
  · obtain ⟨t, rfl⟩ := h
    have t0 : t ≠ 0 := by rintro rfl; simp at f
    rw [ln_L f.symm]
    refine (L_par (sub_ne_zero.mpr f) hw).mpr ⟨t⁻¹, inv_ne_zero t0, ?_⟩
    simp [smul_smul, inv_mul_cancel₀ t0]

/-- The maps `x ↦ x + v` are all translations, so `T` is the additive group `K²`. -/
def sh : (K × K) ≃+ (coord K).V where
  toFun v := Additive.ofMul ⟨Equiv.addRight v, by
    by_cases h : v = 0
    · exact (shift_dir v (1, 0) 0 ⟨0, by rw [h, zero_smul]⟩ (by simp)).1
    · exact (shift_dir v v 0 ⟨1, (one_smul _ _).symm⟩ h).1⟩
  invFun τ := mv τ 0
  left_inv v := zero_add v
  right_inv τ := mv_ext (p := 0) (zero_add (mv τ 0))
  map_add' v w := mv_ext (p := 0) (by
    change 0 + (v + w) = (0 + w) + v; abel)

/-- `T_π` is `Kw` for the class `π` of the lines `p + Kw`. -/
lemma sh_dir (v w p : K × K) (hw : w ≠ 0) :
    (coord K).IsDir (L p w) (mv (sh v)) ↔ ∃ t : K, v = t • w := by
  refine ⟨fun h => ?_, fun h => shift_dir v w p h hw⟩
  have h' := dir_par (L_line hw) (L_line hw) h ((L_par (p := p) (q := 0) hw hw).mpr
    ⟨1, one_ne_zero, one_smul _ _⟩)
  obtain ⟨t, ht⟩ := dir_on (L_line hw) h' L_base
  exact ⟨t, ((zero_add v).symm.trans ht).trans (zero_add _)⟩

variable (K) in
/-- The multiplications `v ↦ λv` as elements of the ring of the plane `K²`. -/
def mult : K →+* (coord K).K where
  toFun c := ⟨sh.toAddMonoidHom.comp
      ((DistribSMul.toAddMonoidHom (K × K) c).comp sh.symm.toAddMonoidHom), by
    rintro _ ⟨p, w, hw, rfl⟩ τ h
    obtain ⟨v, rfl⟩ := sh.surjective τ
    obtain ⟨t, rfl⟩ := (sh_dir v w p hw).mp h
    refine (sh_dir _ w p hw).mpr ⟨c * t, ?_⟩
    simp [mul_smul]⟩
  map_one' := Subtype.ext (AddMonoidHom.ext fun τ => by
    change sh ((1 : K) • sh.symm τ) = τ; simp)
  map_zero' := Subtype.ext (AddMonoidHom.ext fun τ => by
    change sh ((0 : K) • sh.symm τ) = 0; simp)
  map_mul' a b := Subtype.ext (AddMonoidHom.ext fun τ => by
    change sh ((a * b) • sh.symm τ) = sh (a • sh.symm (sh (b • sh.symm τ))); simp [mul_smul])
  map_add' a b := Subtype.ext (AddMonoidHom.ext fun τ => by
    change sh ((a + b) • sh.symm τ) = sh (a • sh.symm τ) + sh (b • sh.symm τ)
    rw [← map_add, add_smul])

/-- An additive map with `f(v) ∈ Kv` for all `v` is a multiplication. -/
lemma is_mult (f : (K × K) →+ (K × K)) (h : ∀ v, v ≠ 0 → ∃ t : K, f v = t • v) :
    ∃ c : K, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := h (1, 0) (by simp)
  obtain ⟨d, hd⟩ := h (0, 1) (by simp)
  have cd : d = c := by
    obtain ⟨t, ht⟩ := h ((1, 0) + (0, 1)) (by simp)
    rw [map_add, hc, hd] at ht
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at ht
    exact ht.2.trans ht.1.symm
  subst cd
  have x : ∀ k : K, f (k, 0) = d • (k, 0) := fun k => by
    by_cases k0 : k = 0
    · subst k0; rw [show ((0 : K), (0 : K)) = 0 from rfl, map_zero, smul_zero]
    obtain ⟨k', hk⟩ := h (k, 0) (by simp [k0])
    obtain ⟨n, hn⟩ := h ((k, 0) + (0, 1)) (by simp)
    rw [map_add, hk, hd] at hn
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at hn
    rw [hk]; simp only [Prod.smul_mk, smul_eq_mul, mul_zero, hn.1, hn.2]
  have y : ∀ k : K, f (0, k) = d • (0, k) := fun k => by
    by_cases k0 : k = 0
    · subst k0; rw [show ((0 : K), (0 : K)) = 0 from rfl, map_zero, smul_zero]
    obtain ⟨k', hk⟩ := h (0, k) (by simp [k0])
    obtain ⟨n, hn⟩ := h ((1, 0) + (0, k)) (by simp)
    rw [map_add, hk, hc] at hn
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at hn
    rw [hk]; simp only [Prod.smul_mk, smul_eq_mul, mul_zero, hn.1, hn.2]
  refine ⟨d, fun v => ?_⟩
  have : v = (v.1, 0) + (0, v.2) := by simp
  rw [this, map_add, x, y, smul_add]

variable (K) in
lemma mult_bijective : Function.Bijective (mult K) := by
  constructor
  · intro a b e
    have := DFunLike.congr_fun (congrArg Subtype.val e) (sh ((1, 0) : K × K))
    change sh (a • sh.symm (sh ((1, 0) : K × K))) = sh (b • sh.symm (sh ((1, 0) : K × K))) at this
    simpa using this
  · intro α
    let f : (K × K) →+ (K × K) :=
      sh.symm.toAddMonoidHom.comp ((α.1 : (coord K).V →+ (coord K).V).comp sh.toAddMonoidHom)
    obtain ⟨c, hc⟩ := is_mult f fun v hv => by
      refine (sh_dir _ v 0 hv).mp ?_
      have := α.2 _ (L_line (p := 0) hv) (sh v)
        ((sh_dir v v 0 hv).mpr ⟨1, (one_smul _ _).symm⟩)
      have e : sh (f v) = α.1 (sh v) := sh.apply_symm_apply _
      rw [e]; exact this
    refine ⟨c, Subtype.ext (AddMonoidHom.ext fun τ => ?_)⟩
    change sh (c • sh.symm τ) = α.1 τ
    rw [← hc]
    change sh (sh.symm (α.1 (sh (sh.symm τ)))) = α.1 τ; simp

end Recover

section Transfer
variable {P Q : Type*} {A : AffinePlane P} {B : AffinePlane Q} (φ : P ≃ Q)

/-- A bijection that sends lines exactly to lines. -/
def Coll (A : AffinePlane P) (B : AffinePlane Q) (φ : P ≃ Q) : Prop :=
  ∀ l, l ∈ A.lines ↔ φ '' l ∈ B.lines

variable {φ} (h : Coll A B φ)
include h

lemma Coll.symm : Coll B A φ.symm := fun l => by
  rw [h (φ.symm '' l), φ.image_symm_image]
lemma Coll.ln {p q : P} (pq : p ≠ q) : φ '' A.ln p q = B.ln (φ p) (φ q) :=
  (ln_eq ((h _).mp (ln_line pq)) (φ.injective.ne pq) ⟨p, ln_left pq, rfl⟩
    ⟨q, ln_right pq, rfl⟩).symm
omit h in
/-- Parallel lines go to parallel lines. -/
lemma par_image {l m : Set P} (k : Par l m) : Par (φ '' l) (φ '' m) := by
  rcases k with rfl | k
  · exact Or.inl rfl
  · refine Or.inr ?_
    rintro _ ⟨x, a, rfl⟩ ⟨y, b, e⟩
    exact k x a (φ.injective e ▸ b)

lemma Coll.dir {l : Set P} {σ : Equiv.Perm P} (k : A.IsDir l σ) :
    B.IsDir (φ '' l) (φ.permCongrHom σ) := by
  have ap : ∀ p, φ.permCongrHom σ (φ p) = φ (σ p) := fun p =>
    congrArg (fun x => φ (σ x)) (φ.symm_apply_apply p)
  refine ⟨⟨fun p q pq => ?_, k.1.2.imp (fun e => by rw [e, map_one]) fun f p e => ?_⟩,
    fun p f => ?_⟩
  · obtain ⟨p, rfl⟩ := φ.surjective p
    obtain ⟨q, rfl⟩ := φ.surjective q
    have pq : p ≠ q := fun e => pq (by rw [e])
    rw [ap, ap, ← h.ln pq, ← h.ln (ne_map pq)]
    exact par_image (k.1.1 p q pq)
  · obtain ⟨p, rfl⟩ := φ.surjective p
    rw [ap] at e
    exact f p (φ.injective e)
  · obtain ⟨p, rfl⟩ := φ.surjective p
    rw [ap] at f ⊢
    have g : σ p ≠ p := fun e => f (by rw [e])
    rw [← h.ln (Ne.symm g)]
    exact par_image (k.2 p g)

lemma Coll.trans {σ : Equiv.Perm P} (k : A.IsTrans σ) : B.IsTrans (φ.permCongrHom σ) := by
  by_cases e : σ = 1
  · rw [e, map_one]; exact ⟨dil_one, Or.inl rfl⟩
  · obtain ⟨p, -⟩ := A.triangle
    exact (h.dir (dir_self k (k.2.resolve_left e p))).1

variable [D1 A] [D1 B]

/-- `τ ↦ φτφ⁻¹` is an isomorphism of the groups of translations. -/
def Coll.V : A.V ≃+ B.V where
  toFun τ := Additive.ofMul ⟨φ.permCongrHom (mv τ), h.trans (mv_trans τ)⟩
  invFun τ := Additive.ofMul ⟨φ.symm.permCongrHom (mv τ), h.symm.trans (mv_trans τ)⟩
  left_inv τ := mv_inj (φ.permCongrHom.symm_apply_apply (mv τ))
  right_inv τ := mv_inj (φ.permCongrHom.apply_symm_apply (mv τ))
  map_add' τ ρ := mv_inj (map_mul φ.permCongrHom (mv τ) (mv ρ))

/-- It respects directions, so it carries the ring of one plane to that of the other. -/
def Coll.K : A.K ≃+* B.K where
  toFun α := ⟨h.V.toAddMonoidHom.comp ((α.1 : A.V →+ A.V).comp h.V.symm.toAddMonoidHom),
    fun l hl τ k => by
      have a := h.symm.dir k
      have b := h.dir (α.2 _ ((h.symm l).mp hl) (h.V.symm τ) a)
      rwa [φ.image_symm_image] at b⟩
  invFun β := ⟨h.V.symm.toAddMonoidHom.comp ((β.1 : B.V →+ B.V).comp h.V.toAddMonoidHom),
    fun l hl τ k => by
      have a := h.dir k
      have b := h.symm.dir (β.2 _ ((h l).mp hl) (h.V τ) a)
      rwa [φ.symm_image_image] at b⟩
  left_inv α := Subtype.ext (AddMonoidHom.ext fun τ => by
    change h.V.symm (h.V (α.1 (h.V.symm (h.V τ)))) = α.1 τ; simp)
  right_inv β := Subtype.ext (AddMonoidHom.ext fun τ => by
    change h.V (h.V.symm (β.1 (h.V (h.V.symm τ)))) = β.1 τ; simp)
  map_mul' α β := Subtype.ext (AddMonoidHom.ext fun τ => by
    change h.V (α.1 (β.1 (h.V.symm τ))) = h.V (α.1 (h.V.symm (h.V (β.1 (h.V.symm τ))))); simp)
  map_add' α β := Subtype.ext (AddMonoidHom.ext fun τ => by
    change h.V (α.1 (h.V.symm τ) + β.1 (h.V.symm τ)) = _; exact map_add h.V _ _)

end Transfer

end Arche.Lessons.GeoCoordinates.Plane.AffinePlane

namespace Arche.Lessons.GeoCoordinates.Theorem
open Plane Plane.AffinePlane

/-- geo.coordinates.theorem.proof. Parts (a), (b), (c), and the last remark of (c): the division
ring of coordinates is determined by the plane. -/
theorem coordinate_theorem :
    (∀ (K : Type*) [DivisionRing K], D1 (coord K) ∧ D2 (coord K)) ∧
    (∀ (P : Type*) (A : AffinePlane P) [D1 A] [D2 A] (o e₁ e₂ : P), o ≠ e₁ → o ≠ e₂ → e₁ ≠ e₂ →
      (∀ l ∈ A.lines, ¬ (o ∈ l ∧ e₁ ∈ l ∧ e₂ ∈ l)) →
      ∃ φ : P ≃ A.K × A.K, (∀ l, l ∈ A.lines ↔ φ '' l ∈ (coord A.K).lines) ∧
        φ o = (0, 0) ∧ φ e₁ = (1, 0) ∧ φ e₂ = (0, 1)) ∧
    (∀ (K L : Type*) [DivisionRing K] [DivisionRing L] (φ : K × K ≃ L × L),
      (∀ l, l ∈ (coord K).lines ↔ φ '' l ∈ (coord L).lines) → Nonempty (K ≃+* L)) ∧
    (∀ (P : Type*) (A : AffinePlane P) [D1 A] (L : Type*) [DivisionRing L] (φ : P ≃ L × L),
      (∀ l, l ∈ A.lines ↔ φ '' l ∈ (coord L).lines) → Nonempty (A.K ≃+* L)) := by
  refine ⟨fun K _ => ⟨inferInstance, inferInstance⟩, fun P A _ _ o e₁ e₂ n1 n2 _ h => ?_,
    fun K L _ _ φ h => ?_, fun P A _ L _ φ h => ?_⟩
  · exact coordinates n1 n2 fun k => h _ (ln_line n1) ⟨ln_left n1, ln_right n1, k⟩
  · exact ⟨((RingEquiv.ofBijective _ (mult_bijective K)).trans (Coll.K h)).trans
      (RingEquiv.ofBijective _ (mult_bijective L)).symm⟩
  · exact ⟨(Coll.K h).trans (RingEquiv.ofBijective _ (mult_bijective L)).symm⟩

end Arche.Lessons.GeoCoordinates.Theorem
