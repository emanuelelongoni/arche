import Mathlib
import Arche.Lessons.Singular.Cup
import Arche.Lessons.Simplicial.Euler

/-! top.cohomology.duality-all-dimensions.proof: Poincaré duality for a finite simplicial complex
whose space is a closed manifold. The steps are in `Local` and `Fundamental` (Step 1), `Dual`
(Step 2), `Layer` (Step 3), `Fundamental.stages` (Step 4), `Cup` (Step 5) and here. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Duality
open Pairs Theta Space Arche.Lessons.Singular.Simplicial Arche.Lessons.Singular.Barycentric
open Arche.Lessons.Singular.Link Arche.Lessons.Singular.Local Arche.Lessons.Singular.Contract
open Arche.Lessons.Singular.Dual Arche.Lessons.Singular.Layer Arche.Lessons.Singular.Fundamental
open Arche.Lessons.Singular.Cup Function Module
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap ordered ordered_set oriented word_zero Face faceBasis push diff)
open Arche.Lessons.Simplicial.Euler (alt)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]
local notation "SC" => Arche.Lessons.Simplicial.Chains.C
local notation "SH" => Arche.Lessons.Simplicial.Chains.H
local notation "SZ" => Arche.Lessons.Simplicial.Chains.Z
local notation "SB" => Arche.Lessons.Simplicial.Chains.B
local notation "hcl" => Arche.Lessons.Simplicial.Boundary.cls

/-! ### Cohomology -/
variable (R) in
/-- The cocycles of degree `p` on `K`. A cochain is written as a linear function on the chains of
all sets of vertices; only its values on the simplices of `K` of dimension `p` matter. -/
def coc (K : Complex V) (p : ℕ) : Submodule R (E R V →ₗ[R] R) where
  carrier := {a | ∀ x : E R V, x ∈ SC R K (p+2) → a (d R x) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb x hx => by rw [LinearMap.add_apply,ha x hx,hb x hx,add_zero]
  smul_mem' := fun r a ha x hx => by rw [LinearMap.smul_apply,ha x hx,smul_zero]
variable (R) in
/-- The coboundaries of degree `p`: on the simplices of `K` of dimension `p` they agree with `δb`,
and with `0` for `p = 0`. -/
def cob (K : Complex V) : ℕ → Submodule R (E R V →ₗ[R] R)
  | 0 => {
      carrier := {a | ∀ x : E R V, x ∈ SC R K 1 → a x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb x hx => by rw [LinearMap.add_apply,ha x hx,hb x hx,add_zero]
      smul_mem' := fun r a ha x hx => by rw [LinearMap.smul_apply,ha x hx,smul_zero] }
  | p+1 => {
      carrier := {a | ∃ b : E R V →ₗ[R] R, ∀ x : E R V, x ∈ SC R K (p+2) → a x = b (d R x)}
      zero_mem' := ⟨0,fun _ _ => rfl⟩
      add_mem' := fun ⟨b,hb⟩ ⟨b',hb'⟩ => ⟨b+b',fun x hx => by
        rw [LinearMap.add_apply,hb x hx,hb' x hx,LinearMap.add_apply]⟩
      smul_mem' := fun r a ⟨b,hb⟩ => ⟨r • b,fun x hx => by
        rw [LinearMap.smul_apply,hb x hx,LinearMap.smul_apply]⟩ }
/-- The quotient of `Z` by `B`. -/
abbrev Quo {M : Type} [AddCommGroup M] [Module R M] (Z B : Submodule R M) := Z ⧸ B.comap Z.subtype
variable (R) in
/-- `H^p(K;R)`. -/
abbrev Coh (K : Complex V) (p : ℕ) := Quo (coc R K p) (cob R K p)
/-- The class of a cocycle. -/
def ccl {K : Complex V} {p : ℕ} {a : E R V →ₗ[R] R} (ha : a ∈ coc R K p) : Coh R K p :=
  Submodule.Quotient.mk ⟨a,ha⟩
lemma ccl_eq {K : Complex V} {p : ℕ} {a b : E R V →ₗ[R] R} (ha : a ∈ coc R K p)
    (hb : b ∈ coc R K p) : ccl ha = ccl hb ↔ a - b ∈ cob R K p := Submodule.Quotient.eq _
lemma ccl_rep {K : Complex V} {p : ℕ} (x : Coh R K p) :
    ∃ (a : E R V →ₗ[R] R) (ha : a ∈ coc R K p), x = ccl ha := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨a.1,a.2,rfl⟩

/-! ### The dual pieces -/
/-- The coefficient of the oriented simplex `[v₀,…,v_n]` in `c`. -/
def coef (c : E R V) (l : List V) : R :=
  (basis R).repr c l.toFinset * (basis R).repr (word R l) l.toFinset
/-- `z_σ` for the oriented simplex `σ = [v₀,…,v_p]`: the sum over all sequences
`(v_{p+1},…,v_n)`, with `q = n - p`. A sequence that does not give a simplex has the coefficient
`0`. -/
def piece (c : E R V) (q : ℕ) (l : List V) : E R (Fl V) :=
  ∑ f : Fin q → V, coef c (l ++ List.ofFn f) • word R (flag l.toFinset (List.ofFn f))
/-- `Θ(a) = ∑ a(σ) z_σ`, over the simplices of dimension `p` with the increasing orientation. -/
def Θ (c : E R V) (p q : ℕ) (a : E R V →ₗ[R] R) : E R (Fl V) :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset V => s.card = p+1), a (basis R s) • piece c q (ordered s)

lemma coef_eq {K : Complex V} {m : ℕ} {c : E R V} (hc : c ∈ SC R K m) {l : List V}
    (hl : l.length = m) : coef c l = aug R V (cs c (word R l)) := by
  by_cases h : l.Nodup
  · have t := top_coef hc (t := l.toFinset) (by rw [List.toFinset_card_of_nodup h,hl])
    rcases oriented R h with e|e
    · rw [coef,e,t]; simp
    · rw [coef,e,map_neg,map_neg,map_neg,t]; simp
  · rw [coef,word_zero R h]; simp
lemma piece_eq {K : Complex V} {n q : ℕ} {c : E R V} (hc : c ∈ SC R K (n+1)) {l : List V}
    (hl : l.length + q = n+1) : piece c q l = G q l.toFinset (cs c (word R l)) := by
  rw [piece,G_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [coef_eq hc (by simp; omega),word_app,cs_mul]
/-- The product `a(σ) z_σ` does not depend on the orientation of `σ`. -/
lemma piece_free {K : Complex V} {n q : ℕ} {c : E R V} (hc : c ∈ SC R K (n+1)) {l : List V}
    (hl : l.length + q = n+1) (hn : l.Nodup) (a : E R V →ₗ[R] R) :
    a (word R l) • piece c q l = a (basis R l.toFinset) • piece c q (ordered l.toFinset) := by
  rw [piece_eq hc hl,piece_eq hc (by
    rw [ordered_length,List.toFinset_card_of_nodup hn]; exact hl),ordered_set,← canonical]
  rcases oriented R hn with e|e <;> rw [e]
  simp
lemma Θ_eq {K : Complex V} {n p q : ℕ} (h : p + q = n) {c : E R V} (hc : c ∈ SC R K (n+1))
    (a : E R V →ₗ[R] R) : Θ c p q a = theta n c q a := by
  rw [Θ,theta_apply]
  refine Finset.sum_congr (Finset.filter_congr fun s _ => by omega) fun s hs => ?_
  have := (Finset.mem_filter.mp hs).2
  rw [piece_eq hc (by rw [ordered_length]; omega),ordered_set,← canonical]

/-! ### Part (a) -/
lemma gen {M : Type} [AddCommGroup M] [Module R M] {Z₁ Z₂ B₁ B₂ : Submodule R M} (h : Z₁ = Z₂)
    (g : B₁ = B₂) : ∃ e : (Z₁ ⧸ B₁.comap Z₁.subtype) ≃ₗ[R] (Z₂ ⧸ B₂.comap Z₂.subtype),
      ∀ z (hz : z ∈ Z₁), ∃ hz' : z ∈ Z₂,
        e (Submodule.Quotient.mk ⟨z,hz⟩) = Submodule.Quotient.mk ⟨z,hz'⟩ := by
  subst h; subst g
  exact ⟨LinearEquiv.refl _ _,fun z hz => ⟨hz,rfl⟩⟩

/-- All nonempty simplices. -/
lemma upAll (K : Complex V) : Up K {s | s ∈ K.faces ∧ s.Nonempty} :=
  ⟨fun _ h => h.2,fun _ h _ ht g => ⟨ht,h.2.mono g⟩⟩
lemma upNone (K : Complex V) : Up K ∅ := ⟨fun _ h => h.elim,fun _ h => h.elim⟩

lemma vanish {K : Complex V} {k : ℕ} (a : E R V →ₗ[R] R) : (∀ x : E R V, x ∈ SC R K k → a x = 0) ↔
    ∀ s ∈ K.faces, s.card = k → a (basis R s) = 0 :=
  ⟨fun h _ hs hk => h _ (basis_sc hs hk),fun h => sc_eq (g := 0) h⟩
lemma dt_apply {K : Complex V} {k : ℕ} (a : E R V →ₗ[R] R) : ∀ x : E R V, x ∈ SC R K k →
    a (dt R V x) = (-1:R)^(k+1) * a (d R x) :=
  sc_eq (f := a ∘ₗ dt R V) (g := (-1:R)^(k+1) • (a ∘ₗ d R)) fun s _ hk => by
    change a (dt R V (basis R s)) = (-1:R)^(k+1) * a (d R (basis R s))
    rw [dt_basis,hk,map_smul,smul_eq_mul]
lemma unit_sign (k : ℕ) : (-1:R)^k * (-1)^k = 1 := by rw [← mul_pow]; simp

/-- The cohomology of `K` is the homology of the complex of cochains. -/
lemma side₁ (K : Complex V) {n p q : ℕ} (h : p + q = n) :
    ∃ e : Coh R K p ≃ₗ[R] H (co R K n (upAll K)) (co R K n (upNone K)) (q+1),
      ∀ a (ha : a ∈ coc R K p), ∃ ha' : a ∈ Z (co R K n (upAll K)) (co R K n (upNone K)) (q+1),
        e (ccl ha) = cls (C := Co R V) ha' := by
  have free : ∀ a : E R V →ₗ[R] R, a ∈ (co R K n (upAll K)).S (q+1) := fun _ _ h₁ h₂ h₃ =>
    absurd ⟨h₁,Finset.card_pos.mp (by omega)⟩ h₃
  have hQ (a : E R V →ₗ[R] R) (j k : ℕ) (hk : k + j = n+2) : a ∈ (co R K n (upNone K)).S j ↔
      ∀ x : E R V, x ∈ SC R K k → a x = 0 := by
    rw [vanish]
    exact ⟨fun g s hs _ => g s hs (by omega) (fun q => q.elim),
      fun g s hs _ _ => g s hs (by omega)⟩
  refine gen (M := E R V →ₗ[R] R) ?_ ?_
  · ext a
    constructor
    · refine fun g => ⟨free a,(hQ (a ∘ₗ dt R V) q (p+2) (by omega)).mpr fun x hx => ?_⟩
      rw [LinearMap.comp_apply,dt_apply a x hx,g x hx,mul_zero]
    · intro g x hx
      have := (hQ (a ∘ₗ dt R V) q (p+2) (by omega)).mp g.2 x hx
      rw [LinearMap.comp_apply,dt_apply a x hx] at this
      rw [← one_mul (a _),← unit_sign (R := R) (p+2+1),mul_assoc,this,mul_zero]
  · ext a
    refine Iff.trans ?_ mem_B.symm
    cases p with
    | zero =>
      constructor
      · exact fun g => ⟨0,Submodule.zero_mem _,a,(hQ a (q+1) 1 (by omega)).mpr g,
          (congrArg (· + a) (map_zero ((Co R V).d (q+1)))).trans (zero_add a)⟩
      · rintro ⟨(X : E R V →ₗ[R] R),hX,(Q : E R V →ₗ[R] R),hQ',e⟩ x hx
        replace e : X ∘ₗ dt R V + Q = a := e
        have h1 : X (basis R ∅) = 0 := hX ∅ K.empty (by simp; omega) (fun g => by simpa using g.2)
        rw [← e,LinearMap.add_apply,(hQ Q (q+1) 1 (by omega)).mp hQ' x hx,add_zero,
          LinearMap.comp_apply,dt_apply X x hx]
        have : X (d R x) = 0 := by
          refine sc_eq (K := K) (k := 0) (f := X) (g := 0) (fun t _ ht => ?_) _ (d_mem R hx)
          rw [Finset.card_eq_zero.mp ht]; exact h1
        rw [this,mul_zero]
    | succ p =>
      constructor
      · rintro ⟨b,hb⟩
        refine ⟨(-1:R)^(p+2+1) • b,fun s h₁ h₂ h₃ => absurd ⟨h₁,Finset.card_pos.mp (by omega)⟩ h₃,
          a - ((-1:R)^(p+2+1) • b) ∘ₗ dt R V,(hQ _ (q+1) (p+2) (by omega)).mpr fun x hx => ?_,
          add_sub_cancel (G := E R V →ₗ[R] R) _ _⟩
        rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,dt_apply b x hx,hb x hx,
          smul_eq_mul,← mul_assoc,unit_sign,one_mul,sub_self]
      · rintro ⟨(X : E R V →ₗ[R] R),hX,(Q : E R V →ₗ[R] R),hQ',e⟩
        replace e : X ∘ₗ dt R V + Q = a := e
        refine ⟨(-1:R)^(p+2+1) • X,fun x hx => ?_⟩
        rw [← e,LinearMap.add_apply,(hQ Q (q+1) (p+2) (by omega)).mp hQ' x hx,add_zero,
          LinearMap.comp_apply,dt_apply X x hx]
        rfl

/-- The homology of the last stage of the filtration is that of `K'`. -/
lemma side₂ (K : Complex V) (q : ℕ) :
    ∃ e : H (sA R (ch K {s | s ∈ K.faces ∧ s.Nonempty})) (sA R (ch K ∅)) (q+1) ≃ₗ[R]
        SH R (bar K) false (q+1),
      ∀ (z : E R (Fl V)) (hz : z ∈ Z (sA R (ch K {s | s ∈ K.faces ∧ s.Nonempty})) (sA R (ch K ∅)) (q+1)),
        ∃ hz' : z ∈ SZ R (bar K) false (q+1), e (cls (C := Am R V) hz) = hcl ⟨z,hz'⟩ := by
  have f₁ : (ch K {s | s ∈ K.faces ∧ s.Nonempty}).faces = (bar K).faces :=
    Set.ext fun c => ⟨fun g => g.1,fun g => ⟨g,g.1⟩⟩
  have f₂ (k : ℕ) (x : E R (Fl V)) : x ∈ SC R (ch K ∅) (k+1) ↔ x = 0 :=
    ⟨sc_none (fun t ht hk => by
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
      exact ht.2 v hv) x,fun g => g ▸ Submodule.zero_mem _⟩
  have f₃ (k : ℕ) : SC R (ch K {s | s ∈ K.faces ∧ s.Nonempty}) k = SC R (bar K) k :=
    le_antisymm (sc_mono f₁.le k) (sc_mono f₁.ge k)
  refine gen (M := E R (Fl V)) ?_ ?_
  · ext x
    refine and_congr (by rw [← f₃]; rfl) (Iff.trans ?_ (LinearMap.mem_ker (f := diff R false (q+1))
      (y := (x : E R (Fl V)))).symm)
    cases q with
    | zero => exact ⟨fun _ => by rw [diff,ite_eq_right (by simp)]; rfl,fun _ => Submodule.zero_mem ((sA R (ch K ∅)).S 0)⟩
    | succ q =>
      rw [diff,ite_eq_left (Or.inr (by omega))]
      exact f₂ q (d R x)
  · ext x
    refine mem_B.trans ?_
    rw [Arche.Lessons.Simplicial.Chains.B,diff,ite_eq_left (Or.inr (by omega)),← f₃]
    constructor
    · rintro ⟨(y : E R (Fl V)),hy,(w : E R (Fl V)),hw,e⟩
      obtain rfl := (f₂ q w).mp hw
      exact ⟨y,hy,(add_zero (M := E R (Fl V)) _).symm.trans e⟩
    · rintro ⟨y,hy,e⟩
      exact ⟨y,hy,0,Submodule.zero_mem _,(add_zero (M := E R (Fl V)) _).trans e⟩

section main
variable {K : Complex V} {n : ℕ} (M : Manifold (sp K) n) {c : E R V} (hK : c ∈ SC R K (n+1))
  (hc : d R c = 0) (units : ∀ t ∈ K.faces, t.card = n+1 → IsUnit ((basis R).repr c t))
include M hK hc units

/-- `Θ` induces isomorphisms `H^p(K) → H_{n-p}(K')`. -/
theorem partA {p q : ℕ} (h : p + q = n) :
    ∃ e : Coh R K p ≃ₗ[R] SH R (bar K) false (q+1), ∀ (a : E R V →ₗ[R] R) (ha : a ∈ coc R K p),
      ∃ hz : Θ c p q a ∈ SZ R (bar K) false (q+1), e (ccl ha) = hcl ⟨_,hz⟩ := by
  obtain ⟨e₁,h₁⟩ := side₁ (R := R) K h
  obtain ⟨e₃,h₃⟩ := side₂ (R := R) K q
  let e₂ := LinearEquiv.ofBijective _
    (stages hc hK M units (upNone K) _ (upAll K) (fun _ h => h.1) (q+1))
  refine ⟨(e₁.trans e₂).trans e₃,fun a ha => ?_⟩
  obtain ⟨ha',g⟩ := h₁ a ha
  obtain ⟨hz,g'⟩ := h₃ (theta n c q a) ((theta_in hc hK (upAll K)).Z (theta_in hc hK (upNone K)) ha')
  rw [Θ_eq h hK]
  refine ⟨hz,?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,g,← g']
  rfl
end main

/-- `λ` induces isomorphisms `H_q(K') → H_q(K)`. -/
theorem last_iso [Nonempty V] (K : Complex V) (q : ℕ) :
    ∃ e : SH R (bar K) false (q+1) ≃ₗ[R] SH R K false (q+1), ∀ (z : E R (Fl V))
      (hz : z ∈ SZ R (bar K) false (q+1)), ∃ hz' : push R last z ∈ SZ R K false (q+1),
        e (hcl ⟨z,hz⟩) = hcl ⟨_,hz'⟩ := by
  obtain ⟨e₁,h₁⟩ := ordinary (R := R) (bar K) q
  obtain ⟨e₃,h₃⟩ := ordinary (R := R) K q
  let e₂ := LinearEquiv.ofBijective _ (last_bij (R := R) K _ _ (.inr ⟨rfl,rfl⟩) last_pt (q+1))
  refine ⟨(e₁.trans e₂).trans e₃.symm,fun z hz => ?_⟩
  obtain ⟨hz₁,g₁⟩ := h₁ z hz
  have hz' : push R last z ∈ SZ R K false (q+1) := by
    refine ⟨Arche.Lessons.Simplicial.Boundary.preserves R (last_map K) hz.1,LinearMap.mem_ker.mpr ?_⟩
    rw [Arche.Lessons.Simplicial.Boundary.commute R last false hz.1,LinearMap.mem_ker.mp hz.2,map_zero]
  refine ⟨hz',?_⟩
  obtain ⟨hz₂,g₂⟩ := h₃ _ hz'
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,g₁,LinearEquiv.symm_apply_eq,g₂]
  rfl

/-! ### Part (b) -/
lemma cycle_iff {K : Complex V} {q : ℕ} {z : E R V} : z ∈ SZ R K false (q+1) ↔
    z ∈ SC R K (q+1) ∧ (1 ≤ q → d R z = 0) := by
  refine and_congr_right fun _ => ?_
  refine LinearMap.mem_ker.trans ?_
  rw [diff]
  by_cases h : 1 ≤ q
  · rw [ite_eq_left (Or.inr (by omega))]; exact ⟨fun g _ => g,fun g => g h⟩
  · rw [ite_eq_right (by simp; omega)]; exact ⟨fun _ g => absurd g h,fun _ => rfl⟩
lemma bound_iff {K : Complex V} {q : ℕ} {z : E R V} : z ∈ SB R K false (q+1) ↔
    ∃ x : E R V, x ∈ SC R K (q+2) ∧ d R x = z := by
  rw [Arche.Lessons.Simplicial.Chains.B,diff,ite_eq_left (Or.inr (by omega))]; rfl
/-- The value of a coboundary on a cycle is `0`. -/
lemma cob_cycle {K : Complex V} {q : ℕ} {b : E R V →ₗ[R] R} (hb : b ∈ cob R K q) {z : E R V}
    (hz : z ∈ SZ R K false (q+1)) : b z = 0 := by
  obtain ⟨h₁,h₂⟩ := cycle_iff.mp hz
  cases q with
  | zero => exact hb z h₁
  | succ q => obtain ⟨g,hg⟩ := hb; rw [hg z h₁,h₂ (by omega),map_zero]
/-- The value of a cocycle on a boundary is `0`. -/
lemma coc_bound {K : Complex V} {q : ℕ} {b : E R V →ₗ[R] R} (hb : b ∈ coc R K q) {z : E R V}
    (hz : z ∈ SB R K false (q+1)) : b z = 0 := by
  obtain ⟨x,hx,rfl⟩ := bound_iff.mp hz; exact hb x hx

section field
variable {F : Type} [Field F]
local instance : Module.Finite F (E F V) := Module.Finite.of_basis (basis F)
/-- Over a field a cocycle that is `0` on all cycles is a coboundary (top.cohomology.universal). -/
lemma universal₁ {K : Complex V} {p : ℕ} {a : E F V →ₗ[F] F}
    (h : ∀ z, z ∈ SZ F K false (p+1) → a z = 0) : a ∈ cob F K p := by
  cases p with
  | zero => exact fun x hx => h x (cycle_iff.mpr ⟨hx,fun g => absurd g (by omega)⟩)
  | succ p =>
    let f : SC F K (p+2) →ₗ[F] E F V := (d F).domRestrict _
    have : a.domRestrict (SC F K (p+2)) ∈ LinearMap.range f.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
      exact fun x hx => h x.1 (cycle_iff.mpr ⟨x.2,fun _ => hx⟩)
    obtain ⟨b,hb⟩ := this
    exact ⟨b,fun x hx => (LinearMap.congr_fun hb ⟨x,hx⟩).symm⟩

lemma dim_le (K : Complex V) (p : ℕ) : finrank F (Coh F K p) ≤ finrank F (SH F K false (p+1)) := by
  let ev₀ : coc F K p →ₗ[F] Module.Dual F (SH F K false (p+1)) :=
    { toFun := fun a => Submodule.liftQ _ (a.1 ∘ₗ (SZ F K false (p+1)).subtype)
        fun z hz => coc_bound a.2 hz
      map_add' := fun a b => LinearMap.ext fun x => by
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
      map_smul' := fun r a => LinearMap.ext fun x => by
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl }
  let ev : Coh F K p →ₗ[F] Module.Dual F (SH F K false (p+1)) :=
    Submodule.liftQ _ ev₀ fun a ha => LinearMap.mem_ker.mpr (LinearMap.ext fun x => by
      obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact cob_cycle ha z.2)
  have inj : Injective ev := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨a,ha,rfl⟩ := ccl_rep x
    refine (Submodule.Quotient.mk_eq_zero _).mpr (universal₁ fun z hz => ?_)
    exact LinearMap.congr_fun hx (hcl ⟨z,hz⟩)
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Subspace.dual_finrank_eq] at this

variable {K : Complex V} {n : ℕ} (M : Manifold (sp K) n) {c : E F V} (hK : c ∈ SC F K (n+1))
  (hc : d F c = 0) (units : ∀ t ∈ K.faces, t.card = n+1 → IsUnit ((basis F).repr c t))
include M hK hc units

theorem dims {p q : ℕ} (h : p + q = n) :
    finrank F (SH F K false (p+1)) = finrank F (SH F K false (q+1)) := by
  rcases isEmpty_or_nonempty V with hV|hV
  · have z (k : ℕ) : finrank F (SH F K false (k+1)) = 0 := by
      have : Subsingleton (SH F K false (k+1)) := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have e (w : SZ F K false (k+1)) : w = 0 := Subtype.ext (sc_none (fun t _ hk => by
          rw [Finset.eq_empty_of_isEmpty t] at hk; simp at hk) w.1 w.2.1)
        rw [e u,e v]
      exact finrank_zero_of_subsingleton
    rw [z,z]
  · have eq {p q : ℕ} (h : p + q = n) : finrank F (Coh F K p) = finrank F (SH F K false (q+1)) :=
      ((partA M hK hc units h).choose.trans (last_iso K q).choose).finrank_eq
    have h₁ := eq h
    have h₂ := eq (p := q) (q := p) (by omega)
    have h₃ := dim_le (F := F) K p
    have h₄ := dim_le (F := F) K q
    omega

theorem pairing [Nonempty V] {p q : ℕ} (h : p + q = n) (x : Coh F K p) (hx : x ≠ 0) :
    ∃ y : Coh F K q, ∀ (a b : E F V →ₗ[F] F) (ha : a ∈ coc F K p) (hb : b ∈ coc F K q),
      ccl ha = x → ccl hb = y → cup p a b c ≠ 0 := by
  obtain ⟨e₁,h₁⟩ := partA M hK hc units h
  obtain ⟨e₂,h₂⟩ := last_iso (R := F) K q
  obtain ⟨a₀,ha₀,rfl⟩ := ccl_rep x
  -- The class of `λ_* Θ(a)`.
  have rule (a) (ha : a ∈ coc F K p) : ∃ hz : push F last (Θ c p q a) ∈ SZ F K false (q+1),
      e₂ (e₁ (ccl ha)) = hcl ⟨_,hz⟩ := by
    obtain ⟨hz,g⟩ := h₁ a ha
    obtain ⟨hz',g'⟩ := h₂ _ hz
    exact ⟨hz',by rw [g,g']⟩
  obtain ⟨hz₀,g₀⟩ := rule a₀ ha₀
  have nz : push F last (Θ c p q a₀) ∉ SB F K false (q+1) := fun g => hx (by
    apply e₁.injective; apply e₂.injective
    rw [g₀,map_zero,map_zero]
    exact (Arche.Lessons.Simplicial.Boundary.zeroClass _).mpr g)
  obtain ⟨b₀,hb₀,hB⟩ := Submodule.exists_le_ker_of_notMem nz
  have hb₀' : b₀ ∈ coc F K q := fun x hx => hB (bound_iff.mpr ⟨x,hx,rfl⟩)
  refine ⟨ccl hb₀',fun a b ha hb ea eb => ?_⟩
  rw [← formula h hK,← Θ_eq h hK]
  obtain ⟨hz,g⟩ := rule a ha
  rw [ea,g₀] at g
  have v₁ := coc_bound hb ((Arche.Lessons.Simplicial.Boundary.same _ _).mp g)
  have v₂ := cob_cycle ((ccl_eq hb hb₀').mp eb) hz₀
  rw [map_sub,sub_eq_zero] at v₁
  rw [LinearMap.sub_apply,sub_eq_zero] at v₂
  rw [← v₁]
  change b (push F last (Θ c p q a₀)) ≠ 0
  rw [v₂]; exact hb₀
end field

/-! ### Part (c) -/
theorem partC {K : Complex V} {n : ℕ} (M : Manifold (sp K) n) (hn : 1 ≤ n) (odd : Odd n) :
    alt (Nat.card V) (fun p => (Nat.card (Face K (p+1)) : ℤ)) = 0 := by
  rw [(Arche.Lessons.Simplicial.Euler.certificate (ZMod 2) K).1]
  let f : ℕ → ℤ := fun p => (finrank (ZMod 2) (SH (ZMod 2) K false (p+1)) : ℤ)
  have zero (p : ℕ) (h : ∀ t ∈ K.faces, t.card ≠ p+1) : f p = 0 := by
    have : Subsingleton (SH (ZMod 2) K false (p+1)) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have e (w : SZ (ZMod 2) K false (p+1)) : w = 0 := Subtype.ext (sc_none h w.1 w.2.1)
      rw [e u,e v]
    exact congrArg Nat.cast (finrank_zero_of_subsingleton (R := ZMod 2))
  have up (p : ℕ) (h : n+1 ≤ p) : f p = 0 := zero p fun t ht g => by
    have := cards M t ht; omega
  have up' (p : ℕ) (h : Nat.card V ≤ p) : f p = 0 := zero p fun t ht g => by
    have := Finset.card_le_univ t; rw [← Nat.card_eq_fintype_card] at this; omega
  have sym (p : ℕ) (h : p ≤ n) : f (n-p) = f p := congrArg Nat.cast
    (dims M total_mem (total_cycle M hn) (fun t ht g => by rw [total_coef ht g]; exact isUnit_one)
      (show n - p + p = n by omega))
  change alt (Nat.card V) f = 0
  have e : alt (Nat.card V) f = alt (n+1) f := by
    unfold alt
    rcases le_total (Nat.card V) (n+1) with h|h
    · refine Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_
      rw [up' i (by simpa using hi),mul_zero]
    · refine (Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_).symm
      rw [up i (by simpa using hi),mul_zero]
  rw [e]
  have neg : alt (n+1) f = - alt (n+1) f := by
    conv_lhs => rw [alt,← Finset.sum_range_reflect]
    rw [alt,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := by have := Finset.mem_range.mp hi; omega
    rw [show n + 1 - 1 - i = n - i by omega,sym i hi]
    have : (-1:ℤ)^(n-i) * (-1)^i = -1 := by
      rw [← pow_add,show n - i + i = n by omega]; exact odd.neg_one_pow
    have s := unit_sign (R := ℤ) i
    have : (-1:ℤ)^(n-i) = -(-1)^i := by linear_combination (-1)^i * this - (-1)^(n-i) * s
    rw [this]; ring
  omega

lemma coh_high {K : Complex V} {n p : ℕ} (M : Manifold (sp K) n) (h : n < p) :
    Subsingleton (Coh R K p) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a,ha,rfl⟩ := ccl_rep x
  obtain ⟨b,hb,rfl⟩ := ccl_rep y
  obtain ⟨p,rfl⟩ : ∃ r, p = r+1 := ⟨p-1,by omega⟩
  refine (ccl_eq ha hb).mpr ⟨0,fun x hx => ?_⟩
  rw [sc_none (fun t ht g => by have := cards M t ht; omega) x hx,map_zero,map_zero,map_zero]

/-- top.cohomology.duality-all-dimensions.proof. A complex contains the empty face; `sp K` is `|K|`,
`bar K` is `K'`, chains of dimension `p` have `p + 1` vertices, and `q = n - p`. -/
theorem certificate {V : Type} [Fintype V] [LinearOrder V] [Nonempty V] (K : Complex V) (n : ℕ)
    (hn : 1 ≤ n) (M : ∀ x : sp K, ∃ O : Set (sp K), IsOpen O ∧ x ∈ O ∧
      Nonempty (O ≃ₜ EuclideanSpace ℝ (Fin n))) :
    -- The dimensions of the simplices, and the cycle modulo two.
    (∀ s ∈ K.faces, s.Nonempty → ∃ t ∈ K.faces, s ⊆ t ∧ t.card = n+1) ∧
    (∀ s ∈ K.faces, s.card ≤ n+1) ∧
    (total K n ∈ SC (ZMod 2) K (n+1) ∧ d (ZMod 2) (total K n) = 0 ∧
      ∀ t ∈ K.faces, t.card = n+1 → (basis (ZMod 2)).repr (total K n) t = 1) ∧
    (∀ (R : Type) [CommRing R] (c : E R V), c ∈ SC R K (n+1) → d R c = 0 →
      (∀ t ∈ K.faces, t.card = n+1 → (basis R).repr c t = 1 ∨ (basis R).repr c t = -1) →
      -- `Θ` does not depend on the orientations.
      (∀ p q, p + q = n → ∀ (l : List V), l.Nodup → l.length = p+1 → ∀ a : E R V →ₗ[R] R,
        a (word R l) • piece c q l = a (basis R l.toFinset) • piece c q (ordered l.toFinset)) ∧
      -- (a)
      (∀ p q, p + q = n →
        (∃ e : Coh R K p ≃ₗ[R] SH R (bar K) false (q+1), ∀ (a : E R V →ₗ[R] R) (ha : a ∈ coc R K p),
          ∃ hz : Θ c p q a ∈ SZ R (bar K) false (q+1), e (ccl ha) = hcl ⟨_,hz⟩) ∧
        (∃ e : SH R (bar K) false (q+1) ≃ₗ[R] SH R K false (q+1), ∀ (z : E R (Fl V))
          (hz : z ∈ SZ R (bar K) false (q+1)), ∃ hz' : push R last z ∈ SZ R K false (q+1),
            e (hcl ⟨z,hz⟩) = hcl ⟨_,hz'⟩)) ∧
      (∀ p, n < p → Subsingleton (Coh R K p))) ∧
    -- (b)
    (∀ (F : Type) [Field F] (c : E F V), c ∈ SC F K (n+1) → d F c = 0 →
      (∀ t ∈ K.faces, t.card = n+1 → (basis F).repr c t = 1 ∨ (basis F).repr c t = -1) →
      ∀ p q, p + q = n →
        (∀ x : Coh F K p, x ≠ 0 → ∃ y : Coh F K q, ∀ (a b : E F V →ₗ[F] F) (ha : a ∈ coc F K p)
          (hb : b ∈ coc F K q), ccl ha = x → ccl hb = y → cup p a b c ≠ 0) ∧
        finrank F (SH F K false (p+1)) = finrank F (SH F K false (q+1))) ∧
    -- (c)
    (Odd n → alt (Nat.card V) (fun p => (Nat.card (Face K (p+1)) : ℤ)) = 0) := by
  have un {R : Type} [CommRing R] {r : R} (h : r = 1 ∨ r = -1) : IsUnit r := by
    rcases h with rfl|rfl
    · exact isUnit_one
    · exact isUnit_one.neg
  exact ⟨fun s hs ne => tops M hs ne,cards M,⟨total_mem,total_cycle M hn,fun t => total_coef⟩,
    fun R _ c hK hc u => ⟨fun p q h l hl hp a => piece_free hK (by omega) hl a,
      fun p q h => ⟨partA M hK hc (fun t ht g => un (u t ht g)) h,last_iso K q⟩,
      fun p h => coh_high M h⟩,
    fun F _ c hK hc u p q h => ⟨pairing M hK hc (fun t ht g => un (u t ht g)) h,
      dims M hK hc (fun t ht g => un (u t ht g)) h⟩,
    partC M hn⟩
end Arche.Lessons.Singular.Duality
