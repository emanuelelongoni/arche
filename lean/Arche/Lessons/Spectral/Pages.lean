import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Tactic

/-!
# The pages of a filtered complex

A complex is a family `X n` of modules with maps `d i j`, which are zero unless `i + 1 = j`.
The page `E_r^{p,q}` is written `Page r p n` with the total degree `n = p + q`, as in the prose,
which leaves out the second index.
-/

namespace Arche.Lessons.Spectral.Pages

universe u v w
variable {R : Type u} [Ring R]

section Subquotients
variable {M N P M' N' P' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
  [Module R M] [Module R N] [Module R P] [Module R M'] [Module R N'] [Module R P']

/-- The quotient `A/(A ∩ B)` of two submodules. It is `A/B` when `B ≤ A`. -/
abbrev SQ (A B : Submodule R M) := A ⧸ B.submoduleOf A

/-- The class of an element of `A`. -/
def cl {A B : Submodule R M} : A →ₗ[R] SQ A B := Submodule.mkQ _

lemma cl_surj {A B : Submodule R M} : Function.Surjective (cl : A →ₗ[R] SQ A B) :=
  Submodule.mkQ_surjective _

lemma cl_zero {A B : Submodule R M} (x : A) : (cl x : SQ A B) = 0 ↔ (x : M) ∈ B := by
  exact Submodule.Quotient.mk_eq_zero _

lemma cl_eq {A B : Submodule R M} (x y : A) :
    (cl x : SQ A B) = cl y ↔ (x : M) - y ∈ B := by
  rw [← sub_eq_zero, ← map_sub, cl_zero]; rfl

/-- The map of subquotients induced by a linear map. -/
def sqMap (f : M →ₗ[R] N) {A B : Submodule R M} {A' B' : Submodule R N}
    (hA : ∀ x ∈ A, f x ∈ A') (hB : ∀ x ∈ B, f x ∈ B') : SQ A B →ₗ[R] SQ A' B' :=
  Submodule.mapQ _ _ (f.restrict hA) fun x hx => hB x.1 hx

@[simp] lemma sqMap_cl (f : M →ₗ[R] N) {A B : Submodule R M} {A' B' : Submodule R N}
    (hA : ∀ x ∈ A, f x ∈ A') (hB : ∀ x ∈ B, f x ∈ B') (x : A) :
    sqMap f hA hB (cl x) = cl ⟨f x, hA x x.2⟩ := rfl

/-- The homology of `M → N → P` at the middle. -/
abbrev Mid (a : M →ₗ[R] N) (b : N →ₗ[R] P) := SQ (LinearMap.ker b) (LinearMap.range a)

/-- The map on homology that a commutative ladder induces. -/
def midMap {a : M →ₗ[R] N} {b : N →ₗ[R] P} {a' : M' →ₗ[R] N'} {b' : N' →ₗ[R] P'}
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : P →ₗ[R] P')
    (ha : ∀ x, g (a x) = a' (f x)) (hb : ∀ x, h (b x) = b' (g x)) : Mid a b →ₗ[R] Mid a' b' :=
  sqMap g (fun x hx => by rw [LinearMap.mem_ker] at *; rw [← hb, hx, map_zero])
    (by rintro _ ⟨x, rfl⟩; exact ⟨f x, (ha x).symm⟩)

lemma midMap_bij {a : M →ₗ[R] N} {b : N →ₗ[R] P} {a' : M' →ₗ[R] N'} {b' : N' →ₗ[R] P'}
    {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} {h : P →ₗ[R] P'}
    {ha : ∀ x, g (a x) = a' (f x)} {hb : ∀ x, h (b x) = b' (g x)}
    (hf : Function.Surjective f) (hg : Function.Bijective g) (hh : Function.Injective h) :
    Function.Bijective (midMap f g h ha hb) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    obtain ⟨x, rfl⟩ := cl_surj m
    rw [midMap, sqMap_cl, cl_zero] at hm
    obtain ⟨y, hy⟩ := hm
    obtain ⟨z, rfl⟩ := hf y
    rw [cl_zero]
    exact ⟨z, hg.1 (by rw [ha, hy])⟩
  · intro m
    obtain ⟨⟨x, hx⟩, rfl⟩ := cl_surj m
    obtain ⟨y, rfl⟩ := hg.2 x
    exact ⟨cl ⟨y, hh (by rw [hb, map_zero]; exact hx)⟩, rfl⟩

/-- The five lemma for two short exact sequences, `mod.exact.five`. -/
lemma five (f : M →ₗ[R] N) (g : N →ₗ[R] P) (f' : M' →ₗ[R] N') (g' : N' →ₗ[R] P')
    (a : M →ₗ[R] M') (b : N →ₗ[R] N') (c : P →ₗ[R] P')
    (hab : ∀ x, f' (a x) = b (f x)) (hbc : ∀ x, g' (b x) = c (g x))
    (e : Function.Exact f g) (hg : Function.Surjective g)
    (hf' : Function.Injective f') (e' : Function.Exact f' g')
    (ha : Function.Bijective a) (hc : Function.Bijective c) : Function.Bijective b := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨x, rfl⟩ := (e y).1 (hc.1 (by rw [← hbc, hy, map_zero, map_zero]))
    rw [← hab] at hy
    rw [ha.1 (hf' (hy.trans (by rw [map_zero, map_zero])) : a x = a 0), map_zero]
  · intro y
    obtain ⟨z, hz⟩ := hc.2 (g' y)
    obtain ⟨w, rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (e' (y - b w)).1 (by rw [map_sub, hbc, hz, sub_self])
    obtain ⟨v, rfl⟩ := ha.2 x
    exact ⟨f v + w, by rw [map_add, ← hab, hx, sub_add_cancel]⟩

end Subquotients

variable {X : ℤ → Type v} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
  {Y : ℤ → Type w} [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]

variable (R X) in
/-- A cochain complex on the modules `X n`. -/
structure Cx where
  d : ∀ i j, X i →ₗ[R] X j
  shape : ∀ i j, i + 1 ≠ j → d i j = 0
  dd : ∀ i j k x, d j k (d i j x) = 0

/-- The cohomology `H^n`. -/
abbrev Cx.H (K : Cx R X) (n : ℤ) := Mid (K.d (n - 1) n) (K.d n (n + 1))

/-- A map of complexes. -/
structure Cx.Hom (K : Cx R X) (L : Cx R Y) where
  f : ∀ n, X n →ₗ[R] Y n
  comm : ∀ i j x, f j (K.d i j x) = L.d i j (f i x)

/-- The map that a map of complexes induces on cohomology. -/
def Cx.Hom.H {K : Cx R X} {L : Cx R Y} (φ : K.Hom L) (n : ℤ) : K.H n →ₗ[R] L.H n :=
  midMap (φ.f _) (φ.f _) (φ.f _) (φ.comm _ _) (φ.comm _ _)

/-- A decreasing filtration by subcomplexes. -/
structure Filt (K : Cx R X) where
  F : ℤ → ∀ n, Submodule R (X n)
  anti : ∀ p q n, p ≤ q → F q n ≤ F p n
  d_mem : ∀ p i j x, x ∈ F p i → K.d i j x ∈ F p j

/-- In every degree the filtration begins with everything and ends with zero. -/
def Filt.Bounded {K : Cx R X} (Φ : Filt K) : Prop :=
  ∀ n, ∃ s t, s ≤ t ∧ Φ.F s n = ⊤ ∧ Φ.F t n = ⊥

variable {K : Cx R X} (Φ : Filt K) {L : Cx R Y} (Ψ : Filt L)

namespace Filt

/-- `Z_r^p`: elements of `F^p` whose boundary lies in `F^{p+r}`. For `r = -1` this is `F^p`. -/
def Z (r p n : ℤ) : Submodule R (X n) := Φ.F p n ⊓ (Φ.F (p + r) (n + 1)).comap (K.d n (n + 1))

/-- `B_r^p = Z_{r-1}^{p+1} + d Z_{r-1}^{p-r+1}`. -/
def B (r p n : ℤ) : Submodule R (X n) :=
  Φ.Z (r - 1) (p + 1) n ⊔ (Φ.Z (r - 1) (p - r + 1) (n - 1)).map (K.d (n - 1) n)

/-- The page `E_r^{p,q}` with `n = p + q`. -/
abbrev Page (r p n : ℤ) := SQ (Φ.Z r p n) (Φ.B r p n)

variable {Φ}

lemma mem_Z {r p n : ℤ} {x : X n} :
    x ∈ Φ.Z r p n ↔ x ∈ Φ.F p n ∧ K.d n (n + 1) x ∈ Φ.F (p + r) (n + 1) := Iff.rfl

lemma mem_Z' {r p n q m : ℤ} (hm : n + 1 = m) (hq : p + r = q) {x : X n} :
    x ∈ Φ.Z r p n ↔ x ∈ Φ.F p n ∧ K.d n m x ∈ Φ.F q m := by subst hm hq; rfl

lemma mem_B {r p n a b c l : ℤ} (ha : a = r - 1) (hb : b = p + 1) (hc : c = p - r + 1)
    (hl : l + 1 = n) {x : X n} :
    x ∈ Φ.B r p n ↔ ∃ y ∈ Φ.Z a b n, ∃ z ∈ Φ.Z a c l, y + K.d l n z = x := by
  obtain rfl : l = n - 1 := by omega
  subst ha hb hc
  simp [B, Submodule.mem_sup]

lemma Z_neg_one (p n : ℤ) : Φ.Z (-1) p n = Φ.F p n := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, Φ.anti _ _ _ (by omega) (Φ.d_mem _ _ _ _ h)⟩⟩

lemma Z_inf (r p n : ℤ) : Φ.Z r p n ⊓ Φ.F (p + 1) n = Φ.Z (r - 1) (p + 1) n := by
  ext x
  rw [Submodule.mem_inf, mem_Z, mem_Z' rfl (show p + 1 + (r - 1) = p + r by ring)]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Φ.anti _ _ _ (by omega) h.1, h.2⟩, h.1⟩⟩

lemma Z_mono {r p r' p' n : ℤ} (hp : p' ≤ p) (hr : p' + r' ≤ p + r) :
    Φ.Z r p n ≤ Φ.Z r' p' n :=
  fun _ h => ⟨Φ.anti _ _ _ hp h.1, Φ.anti _ _ _ hr h.2⟩

/-- A boundary of an element of `Z_r^p` is a cycle in `F^{p+r}`, so it lies in every `Z_s^{p+r}`. -/
lemma dZ {r p n q m s : ℤ} (hm : n + 1 = m) (hq : p + r = q) {x : X n} (h : x ∈ Φ.Z r p n) :
    K.d n m x ∈ Φ.Z s q m :=
  ⟨((mem_Z' hm hq).1 h).2, by
    change K.d m (m + 1) (K.d n m x) ∈ Φ.F (q + s) (m + 1)
    rw [K.dd]; exact zero_mem _⟩

lemma B_le_Z {r p n : ℤ} : Φ.B r p n ≤ Φ.Z r p n := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := (mem_B rfl rfl rfl (sub_add_cancel n 1)).1 hx
  exact add_mem (Z_mono (by omega) (by omega) hy) (dZ (sub_add_cancel n 1) (by ring) hz)

/-! ### Step 1 -/

lemma dB {r p n q m : ℤ} (hm : n + 1 = m) (hq : p + r = q) {x : X n} (h : x ∈ Φ.B r p n) :
    K.d n m x ∈ Φ.B r q m := by
  obtain ⟨y, hy, z, hz, rfl⟩ := (mem_B rfl rfl rfl (sub_add_cancel n 1)).1 h
  refine (mem_B rfl rfl (show p + 1 = q - r + 1 by omega) hm).2 ⟨0, zero_mem _, y, hy, ?_⟩
  rw [map_add, K.dd, add_zero, zero_add]

variable (Φ) in
/-- The differential `d_r : E_r^p → E_r^{p+r}`, `[x] ↦ [dx]`. -/
def dr (r : ℤ) {p n q m : ℤ} (hm : n + 1 = m) (hq : p + r = q) :
    Φ.Page r p n →ₗ[R] Φ.Page r q m :=
  sqMap (K.d n m) (fun _ => dZ hm hq) (fun _ => dB hm hq)

lemma dr_cl {r p n q m : ℤ} (hm : n + 1 = m) (hq : p + r = q) (x : Φ.Z r p n) :
    Φ.dr r hm hq (cl x) = cl ⟨K.d n m x, dZ hm hq x.2⟩ := rfl

lemma dr_dr {r p n q m q' m' : ℤ} (hm : n + 1 = m) (hq : p + r = q) (hm' : m + 1 = m')
    (hq' : q + r = q') (e : Φ.Page r p n) : Φ.dr r hm' hq' (Φ.dr r hm hq e) = 0 := by
  obtain ⟨x, rfl⟩ := cl_surj e
  rw [dr_cl, dr_cl, cl_zero]
  simp only [K.dd]
  exact zero_mem _

/-! ### Step 2 -/

/-- The kernel of `d_r` consists of the classes of `Z_{r+1}^p + Z_{r-1}^{p+1}`. -/
lemma dr_eq_zero {r p n q m : ℤ} (hm : n + 1 = m) (hq : p + r = q)
    (x : Φ.Z r p n) :
    Φ.dr r hm hq (cl x) = 0 ↔ ∃ u ∈ Φ.Z (r + 1) p n, ∃ z ∈ Φ.Z (r - 1) (p + 1) n, u + z = x := by
  rw [dr_cl, cl_zero]
  constructor
  · intro h
    obtain ⟨y, hy, z, hz, e⟩ := (mem_B rfl rfl (show p + 1 = q - r + 1 by omega) hm).1 h
    have hy' : K.d n m (x - z) = y := by rw [map_sub]; exact sub_eq_of_eq_add e.symm
    refine ⟨x - z, (mem_Z' hm (show p + (r + 1) = q + 1 by omega)).2 ⟨sub_mem x.2.1 ?_, ?_⟩,
      z, hz, sub_add_cancel _ _⟩
    · exact Φ.anti _ _ _ (by omega) hz.1
    · rw [hy']; exact hy.1
  · rintro ⟨u, hu, z, hz, e⟩
    refine (mem_B rfl rfl (show p + 1 = q - r + 1 by omega) hm).2
      ⟨K.d n m u, dZ hm (by omega) hu, z, hz, ?_⟩
    rw [← map_add, e]

/-! ### Step 3 -/

/-- The homology of the page `E_r` at the place `(p, n)`. -/
abbrev PageH (Φ : Filt K) (r p n : ℤ) :=
  Mid (Φ.dr r (sub_add_cancel n 1) (sub_add_cancel p r)) (Φ.dr r (rfl : n + 1 = n + 1) (rfl : p + r = _))

lemma Z_succ_le {r p n : ℤ} : Φ.Z (r + 1) p n ≤ Φ.Z r p n := Z_mono le_rfl (by omega)

/-- An element of `Z_{r+1}^p` gives a class in the homology of `E_r`. -/
def toPageH (Φ : Filt K) (r p n : ℤ) : Φ.Z (r + 1) p n →ₗ[R] Φ.PageH r p n :=
  cl ∘ₗ LinearMap.codRestrict _ (cl ∘ₗ Submodule.inclusion Z_succ_le) fun x =>
    (dr_eq_zero _ _ _).2 ⟨x, x.2, 0, zero_mem _, add_zero _⟩

lemma toPageH_apply {r p n : ℤ} (x : Φ.Z (r + 1) p n) :
    Φ.toPageH r p n x = (cl (⟨cl ⟨x, Z_succ_le x.2⟩,
      (dr_eq_zero _ _ _).2 ⟨x, x.2, 0, zero_mem _, add_zero _⟩⟩ :
        LinearMap.ker (Φ.dr r (rfl : n + 1 = n + 1) (rfl : p + r = _))) : Φ.PageH r p n) := rfl

lemma toPageH_surj {r p n : ℤ} : Function.Surjective (Φ.toPageH r p n) := by
  intro e
  obtain ⟨⟨e, he⟩, rfl⟩ := cl_surj e
  obtain ⟨x, rfl⟩ := cl_surj e
  obtain ⟨u, hu, z, hz, e⟩ := (dr_eq_zero _ _ x).1 he
  refine ⟨⟨u, hu⟩, congrArg cl (Subtype.ext ?_)⟩
  refine (cl_eq _ _).2 ((mem_B rfl rfl rfl (sub_add_cancel n 1)).2 ⟨-z, neg_mem hz, 0, zero_mem _, ?_⟩)
  change -z + _ = u - (x : X n)
  rw [← e, map_zero]; abel

/-- The denominator is `(Z_{r+1}^p ∩ Z_{r-1}^{p+1}) + d Z_r^{p-r} = B_{r+1}^p`. -/
lemma toPageH_eq_zero {r p n : ℤ} (x : Φ.Z (r + 1) p n) :
    Φ.toPageH r p n x = 0 ↔ (x : X n) ∈ Φ.B (r + 1) p n := by
  rw [toPageH_apply, cl_zero, mem_B (show r = r + 1 - 1 by ring) rfl (show p - r = p - (r + 1) + 1 by ring)
    (sub_add_cancel n 1)]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := cl_surj w
    rw [dr_cl, eq_comm, cl_eq] at hw
    obtain ⟨y, hy, z, hz, e⟩ := (mem_B rfl rfl rfl (sub_add_cancel n 1)).1 hw
    have hw' : (z + w : X (n - 1)) ∈ Φ.Z r (p - r) (n - 1) :=
      add_mem (Z_mono (by omega) (by omega) hz) w.2
    have e' : y + K.d (n - 1) n (z + w) = x := by
      rw [map_add, ← add_assoc, e]; exact sub_add_cancel _ _
    -- the element `y` lies in the intersection
    have hy2 : y ∈ Φ.Z (r + 1) p n := by
      rw [← eq_sub_iff_add_eq] at e'
      rw [e']
      exact sub_mem x.2 (dZ (sub_add_cancel n 1) (by ring) hw')
    refine ⟨y, (mem_Z' rfl (show p + 1 + r = p + (r + 1) by ring)).2 ⟨hy.1, hy2.2⟩, _, hw', e'⟩
  · rintro ⟨y, hy, z, hz, e⟩
    refine ⟨cl ⟨z, hz⟩, ?_⟩
    rw [dr_cl, eq_comm, cl_eq]
    refine (mem_B rfl rfl rfl (sub_add_cancel n 1)).2
      ⟨y, Z_mono le_rfl (by omega) hy, 0, zero_mem _, ?_⟩
    change y + _ = (x : X n) - K.d (n - 1) n z
    rw [← e, map_zero]; abel

/-- `E_{r+1}^p ≅ H(E_r)`, induced by the identity on representatives. -/
noncomputable def next (Φ : Filt K) (r p n : ℤ) :
    Φ.Page (r + 1) p n ≃ₗ[R] Φ.PageH r p n :=
  (Submodule.quotEquivOfEq _ _ (by ext x; exact (toPageH_eq_zero x).symm)).trans
    ((Φ.toPageH r p n).quotKerEquivOfSurjective (toPageH_surj))

lemma next_cl {r p n : ℤ} (x : Φ.Z (r + 1) p n) :
    Φ.next r p n (cl x) = Φ.toPageH r p n x := rfl

/-! ### Step 4 -/

variable (Φ) in
/-- The quotient complex `F^p/F^{p+1}`. -/
def gr (p : ℤ) : Cx R fun n => SQ (Φ.F p n) (Φ.F (p + 1) n) where
  d i j := sqMap (K.d i j) (Φ.d_mem _ _ _) (Φ.d_mem _ _ _)
  shape i j h := by
    ext e
    simp [sqMap, K.shape i j h]
  dd i j k e := by
    obtain ⟨x, rfl⟩ := cl_surj e
    rw [sqMap_cl, sqMap_cl, cl_zero]
    simp only [K.dd]
    exact zero_mem _

lemma Z_zero (p n : ℤ) : Φ.Z 0 p n = Φ.F p n := by
  ext x
  exact ⟨fun h => h.1, fun h => (mem_Z' rfl (add_zero p)).2 ⟨h, Φ.d_mem _ _ _ _ h⟩⟩

/-- For `r = 0` the denominator is `F^{p+1} + d F^{p+1} = F^{p+1}`. -/
lemma B_zero (p n : ℤ) : Φ.B 0 p n = Φ.F (p + 1) n := by
  ext x
  rw [mem_B (show (-1 : ℤ) = 0 - 1 by ring) rfl (show p + 1 = p - 0 + 1 by ring)
    (sub_add_cancel n 1)]
  simp only [Z_neg_one]
  exact ⟨by rintro ⟨y, hy, z, hz, rfl⟩; exact add_mem hy (Φ.d_mem _ _ _ _ hz),
    fun h => ⟨x, h, 0, zero_mem _, by rw [map_zero, add_zero]⟩⟩

variable (Φ) in
/-- The page `E_0^p` is `F^p/F^{p+1}`. -/
def zeroPage {p' p : ℤ} (h : p' = p) (n : ℤ) :
    Φ.Page 0 p' n →ₗ[R] SQ (Φ.F p n) (Φ.F (p + 1) n) :=
  sqMap LinearMap.id (by rw [Z_zero, h]; exact fun _ h => h) (by rw [B_zero, h]; exact fun _ h => h)

lemma zeroPage_bij {p' p : ℤ} (h : p' = p) (n : ℤ) : Function.Bijective (Φ.zeroPage h n) := by
  subst h
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    obtain ⟨x, rfl⟩ := cl_surj e
    rw [zeroPage, sqMap_cl, cl_zero] at he
    rw [cl_zero, B_zero]; exact he
  · intro e
    obtain ⟨x, rfl⟩ := cl_surj e
    exact ⟨cl ⟨x, by rw [Z_zero]; exact x.2⟩, rfl⟩

lemma zeroPage_d {p₁ p₂ p : ℤ} (h₁ : p₁ = p) (h₂ : p₂ = p) {n m : ℤ} (hm : n + 1 = m)
    (h : p₁ + 0 = p₂) (e : Φ.Page 0 p₁ n) :
    Φ.zeroPage h₂ m (Φ.dr 0 hm h e) = (Φ.gr p).d n m (Φ.zeroPage h₁ n e) := by
  obtain ⟨x, rfl⟩ := cl_surj e
  rfl

/-- `E_1^p ≅ H(F^p/F^{p+1})`: Step 3 for `r = 0`. -/
noncomputable def firstPage (Φ : Filt K) (p n : ℤ) : Φ.Page 1 p n ≃ₗ[R] (Φ.gr p).H n :=
  (Φ.next 0 p n).trans (LinearEquiv.ofBijective
    (midMap (Φ.zeroPage (sub_zero p) (n - 1)) (Φ.zeroPage rfl n) (Φ.zeroPage (add_zero p) (n + 1))
      (zeroPage_d _ _ _ _) (zeroPage_d _ _ _ _))
    (midMap_bij (zeroPage_bij _ _).2 (zeroPage_bij _ _) (zeroPage_bij _ _).1))

/-! ### Step 5 -/

variable (Φ) in
/-- `F^pH^n`: the classes of the cycles in `F^p`. -/
def FH (p n : ℤ) : Submodule R (K.H n) :=
  ((Φ.F p n).comap (LinearMap.ker (K.d n (n + 1))).subtype).map cl

lemma cl_mem_FH {p n : ℤ} (x : LinearMap.ker (K.d n (n + 1))) (h : (x : X n) ∈ Φ.F p n) :
    (cl x : K.H n) ∈ Φ.FH p n := ⟨x, h, rfl⟩

lemma FH_anti {p q n : ℤ} (h : p ≤ q) : Φ.FH q n ≤ Φ.FH p n :=
  Submodule.map_mono (Submodule.comap_mono (Φ.anti _ _ _ h))

/-- The quotient `F^pH^n/F^{p+1}H^n`. -/
abbrev GrH (Φ : Filt K) (p n : ℤ) := SQ (Φ.FH p n) (Φ.FH (p + 1) n)

/-- For large `r` the module `Z_r^p` consists of the cycles in `F^p`. -/
lemma Z_large {r p n t : ℤ} (ht : Φ.F t (n + 1) = ⊥) (hr : t ≤ p + r) :
    Φ.Z r p n = Φ.F p n ⊓ LinearMap.ker (K.d n (n + 1)) := by
  ext x
  rw [mem_Z, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => h ▸ zero_mem _⟩
  have := Φ.anti _ _ _ hr h
  rwa [ht, Submodule.mem_bot] at this

/-- For large `r` the denominator is `Z^{p+1} + (dC^{n-1} ∩ F^p)`. -/
lemma B_large {r p n s t : ℤ} (ht : Φ.F t (n + 1) = ⊥) (hr : t ≤ p + r)
    (hs : Φ.F s (n - 1) = ⊤) (hr' : p - r + 1 ≤ s) :
    Φ.B r p n = (Φ.F (p + 1) n ⊓ LinearMap.ker (K.d n (n + 1))) ⊔
      (LinearMap.range (K.d (n - 1) n) ⊓ Φ.F p n) := by
  rw [B, Z_large ht (by omega)]
  congr 1
  ext x
  have top (z : X (n - 1)) : z ∈ Φ.F (p - r + 1) (n - 1) := Φ.anti _ _ _ hr' (by rw [hs]; trivial)
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, ((mem_Z' (sub_add_cancel n 1) (show p - r + 1 + (r - 1) = p by ring)).1 hz).2⟩
  · rintro ⟨⟨z, rfl⟩, h⟩
    exact ⟨z, (mem_Z' (sub_add_cancel n 1) (show p - r + 1 + (r - 1) = p by ring)).2 ⟨top z, h⟩, rfl⟩

/-- The page has arrived at `(p, n)`: `Z` and `B` have their final values. -/
structure Arrived (Φ : Filt K) (r p n : ℤ) : Prop where
  z : Φ.Z r p n = Φ.F p n ⊓ LinearMap.ker (K.d n (n + 1))
  b : Φ.B r p n = (Φ.F (p + 1) n ⊓ LinearMap.ker (K.d n (n + 1))) ⊔
      (LinearMap.range (K.d (n - 1) n) ⊓ Φ.F p n)

lemma exists_arrived (hΦ : Φ.Bounded) (p n : ℤ) : ∃ r₀, 0 ≤ r₀ ∧ ∀ r, r₀ ≤ r → Φ.Arrived r p n := by
  obtain ⟨-, t, -, -, ht⟩ := hΦ (n + 1)
  obtain ⟨s, -, -, hs, -⟩ := hΦ (n - 1)
  refine ⟨max 0 (max (t - p) (p + 1 - s)), le_max_left _ _, fun r hr => ?_⟩
  simp only [max_le_iff] at hr
  exact ⟨Z_large ht (by omega), B_large ht (by omega) hs (by omega)⟩

variable {r p n : ℤ}

/-- A cycle of `F^p` goes to its class. -/
def toGrH (h : Φ.Arrived r p n) : Φ.Z r p n →ₗ[R] Φ.GrH p n :=
  cl ∘ₗ LinearMap.codRestrict _
    (cl ∘ₗ Submodule.inclusion (h.z.le.trans inf_le_right))
    fun x => cl_mem_FH _ (h.z.le x.2).1

lemma toGrH_surj (h : Φ.Arrived r p n) : Function.Surjective (toGrH h) := by
  intro e
  obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, rfl⟩ := cl_surj e
  exact ⟨⟨x, h.z.ge ⟨hx, x.2⟩⟩, rfl⟩

lemma toGrH_eq_zero (h : Φ.Arrived r p n) (x : Φ.Z r p n) :
    toGrH h x = 0 ↔ (x : X n) ∈ Φ.B r p n := by
  have hx := h.z.le x.2
  refine (cl_zero _).trans ?_
  rw [h.b, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨c, hc⟩ := (cl_eq _ _).1 e.symm
    exact ⟨y, ⟨hy, y.2⟩, x - y, ⟨⟨c, hc⟩, sub_mem hx.1 (Φ.anti _ _ _ (by omega) hy)⟩,
      add_sub_cancel _ _⟩
  · rintro ⟨y, hy, z, ⟨⟨c, hc⟩, -⟩, e⟩
    refine ⟨⟨y, hy.2⟩, hy.1, Eq.symm ((cl_eq _ _).2 ?_)⟩
    exact ⟨c, hc.trans (eq_sub_of_add_eq' e)⟩

/-- `E_r^p ≅ F^pH^n/F^{p+1}H^n` for large `r`, induced by the identity on representatives. -/
noncomputable def limit (h : Φ.Arrived r p n) : Φ.Page r p n ≃ₗ[R] Φ.GrH p n :=
  (Submodule.quotEquivOfEq _ _ (by ext x; exact (toGrH_eq_zero h x).symm)).trans
    ((toGrH h).quotKerEquivOfSurjective (toGrH_surj h))

lemma limit_cl (h : Φ.Arrived r p n) (x : Φ.Z r p n) : limit h (cl x) = toGrH h x := rfl

end Filt

/-! ### Step 6 -/

namespace Cx.Hom
open Filt
variable {Φ Ψ} (φ : K.Hom L) (hφ : ∀ p n x, x ∈ Φ.F p n → φ.f n x ∈ Ψ.F p n)
include hφ

lemma map_Z {r p n : ℤ} (x : X n) (h : x ∈ Φ.Z r p n) : φ.f n x ∈ Ψ.Z r p n :=
  ⟨hφ _ _ _ h.1, by
    change L.d n (n + 1) (φ.f n x) ∈ Ψ.F (p + r) (n + 1)
    rw [← φ.comm]; exact hφ _ _ _ h.2⟩

lemma map_B {r p n : ℤ} (x : X n) (h : x ∈ Φ.B r p n) : φ.f n x ∈ Ψ.B r p n := by
  obtain ⟨y, hy, z, hz, rfl⟩ := (mem_B rfl rfl rfl (sub_add_cancel n 1)).1 h
  exact (mem_B rfl rfl rfl (sub_add_cancel n 1)).2
    ⟨_, φ.map_Z hφ _ hy, _, φ.map_Z hφ _ hz, by rw [map_add, φ.comm]⟩

/-- The map that `φ` induces on the page `E_r`. -/
def page (r p n : ℤ) : Φ.Page r p n →ₗ[R] Ψ.Page r p n :=
  sqMap (φ.f n) (φ.map_Z hφ) (φ.map_B hφ)

lemma page_dr {r p n q m : ℤ} (hm : n + 1 = m) (hq : p + r = q) (e : Φ.Page r p n) :
    φ.page hφ r q m (Φ.dr r hm hq e) = Ψ.dr r hm hq (φ.page hφ r p n e) := by
  obtain ⟨x, rfl⟩ := cl_surj e
  exact congrArg cl (Subtype.ext (φ.comm _ _ _))

/-- An isomorphism of one page is an isomorphism of its homology, which is the next page. -/
lemma page_succ {r : ℤ} (h : ∀ p n, Function.Bijective (φ.page hφ r p n)) (p n : ℤ) :
    Function.Bijective (φ.page hφ (r + 1) p n) := by
  have key : (Ψ.next r p n) ∘ (φ.page hφ (r + 1) p n) =
      (midMap (φ.page hφ r (p - r) (n - 1)) (φ.page hφ r p n) (φ.page hφ r (p + r) (n + 1))
        (φ.page_dr hφ _ _) (φ.page_dr hφ _ _)) ∘ (Φ.next r p n) := by
    funext e
    obtain ⟨x, rfl⟩ := cl_surj e
    rfl
  have h2 := (midMap_bij (ha := φ.page_dr hφ _ _) (hb := φ.page_dr hφ _ _)
    (h (p - r) (n - 1)).2 (h p n) (h (p + r) (n + 1)).1).comp (Φ.next r p n).bijective
  rw [← key] at h2
  exact (Function.Bijective.of_comp_iff' (Ψ.next r p n).bijective _).1 h2

lemma page_later {r s : ℤ} (hrs : r ≤ s) (h : ∀ p n, Function.Bijective (φ.page hφ r p n)) :
    ∀ p n, Function.Bijective (φ.page hφ s p n) := by
  induction s, hrs using Int.leInduction with
  | base => exact h
  | succ s _ ih => exact φ.page_succ hφ ih

lemma map_FH {p n : ℤ} (e : K.H n) (h : e ∈ Φ.FH p n) : φ.H n e ∈ Ψ.FH p n := by
  obtain ⟨x, hx, rfl⟩ := h
  exact cl_mem_FH _ (hφ _ _ _ hx)

/-- The quotients of the filtration of the cohomology are isomorphic. -/
lemma grH_bij (hΦ : Φ.Bounded) (hΨ : Ψ.Bounded) {r : ℤ}
    (h : ∀ p n, Function.Bijective (φ.page hφ r p n)) (p n : ℤ) :
    Function.Bijective (sqMap (φ.H n) (φ.map_FH hφ) (φ.map_FH hφ) : Φ.GrH p n →ₗ[R] Ψ.GrH p n) := by
  obtain ⟨a, -, ha⟩ := exists_arrived hΦ p n
  obtain ⟨b, -, hb⟩ := exists_arrived hΨ p n
  let s := max r (max a b)
  have hs := φ.page_later hφ (le_max_left r (max a b)) h p n
  have hA := ha s (by simp [s])
  have hB := hb s (by simp [s])
  have key : (sqMap (φ.H n) (φ.map_FH hφ) (φ.map_FH hφ) : Φ.GrH p n →ₗ[R] Ψ.GrH p n) ∘ limit hA =
      limit hB ∘ φ.page hφ s p n := by
    funext e
    obtain ⟨x, rfl⟩ := cl_surj e
    rfl
  have h2 := (limit hB).bijective.comp hs
  rw [← key] at h2
  exact (Function.Bijective.of_comp_iff _ (limit hA).bijective).1 h2

/-- One step of the climb: the five lemma for `0 → F^{p+1}H → F^pH → F^pH/F^{p+1}H → 0`. -/
lemma climb {p n : ℤ}
    (h₁ : Function.Bijective ((φ.H n).restrict (φ.map_FH hφ (p := p + 1))))
    (h₂ : Function.Bijective
      (sqMap (φ.H n) (φ.map_FH hφ) (φ.map_FH hφ) : Φ.GrH p n →ₗ[R] Ψ.GrH p n)) :
    Function.Bijective ((φ.H n).restrict (φ.map_FH hφ (p := p))) :=
  five (Submodule.inclusion (FH_anti (by omega))) cl (Submodule.inclusion (FH_anti (by omega))) cl
    _ _ _ (fun _ => rfl) (fun _ => rfl)
    (fun x => (cl_zero x).trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩) cl_surj
    (Submodule.inclusion_injective _)
    (fun x => (cl_zero x).trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩)
    h₁ h₂

omit hφ in
lemma FH_bot {t n : ℤ} (h : Φ.F t n = ⊥) : Φ.FH t n = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, h, Submodule.mem_bot] at hx
  exact (cl_zero _).2 (by change (x : X n) = 0 at hx; rw [hx]; exact zero_mem _)

omit hφ in
lemma FH_top {s n : ℤ} (h : Φ.F s n = ⊤) : Φ.FH s n = ⊤ := by
  rw [eq_top_iff]
  rintro e -
  obtain ⟨x, rfl⟩ := cl_surj e
  exact cl_mem_FH _ (by rw [h]; trivial)

/-- An isomorphism of one page gives an isomorphism on cohomology. -/
theorem H_bij (hΦ : Φ.Bounded) (hΨ : Ψ.Bounded) {r : ℤ}
    (h : ∀ p n, Function.Bijective (φ.page hφ r p n)) (n : ℤ) : Function.Bijective (φ.H n) := by
  obtain ⟨s, t, -, hs, ht⟩ := hΦ n
  obtain ⟨s', t', -, hs', ht'⟩ := hΨ n
  have all (p : ℤ) (hp : p ≤ max t t') :
      Function.Bijective ((φ.H n).restrict (φ.map_FH hφ (p := p))) := by
    induction p, hp using Int.leInductionDown with
    | base =>
      have h1 : Φ.FH (max t t') n = ⊥ :=
        le_bot_iff.1 ((FH_anti (le_max_left _ _)).trans (FH_bot ht).le)
      have h2 : Ψ.FH (max t t') n = ⊥ :=
        le_bot_iff.1 ((FH_anti (le_max_right _ _)).trans (FH_bot ht').le)
      have := (Submodule.subsingleton_iff_eq_bot).2 h1
      have := (Submodule.subsingleton_iff_eq_bot).2 h2
      exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    | pred p _ ih =>
      refine φ.climb hφ ?_ (φ.grH_bij hφ hΦ hΨ h _ _)
      rwa [sub_add_cancel]
  let m := min (max t t') (min s s')
  have h1 : Φ.FH m n = ⊤ := top_le_iff.1 ((FH_top hs).ge.trans (FH_anti (by simp [m])))
  have h2 : Ψ.FH m n = ⊤ := top_le_iff.1 ((FH_top hs').ge.trans (FH_anti (by simp [m])))
  have hm := all m (min_le_left _ _)
  constructor
  · intro x y e
    have := @hm.1 ⟨x, by rw [h1]; trivial⟩ ⟨y, by rw [h1]; trivial⟩ (Subtype.ext e)
    exact congrArg Subtype.val this
  · intro y
    obtain ⟨x, hx⟩ := hm.2 ⟨y, by rw [h2]; trivial⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end Cx.Hom

open Filt

/-- `mod.spectral.convergence.proof`, all four parts. In (a) the differentials are induced by `d`,
their squares vanish, and `[x] ↦ [[x]]` is an isomorphism from `E_{r+1}` to the homology of `E_r`.
In (b) `[x]` goes to the class of `[x] ∈ F^p/F^{p+1}`. In (c) the submodules that define the page
stop changing, and a representative, which is then a cycle, goes to its class. -/
theorem convergence :
    -- (a)
    ((∀ r p n (x : Φ.Z r p n), Φ.dr r rfl rfl (cl x) =
        (cl ⟨K.d n (n + 1) x, dZ rfl rfl x.2⟩ : Φ.Page r (p + r) (n + 1))) ∧
      (∀ r p n (e : Φ.Page r p n), Φ.dr r rfl rfl (Φ.dr r (rfl : n + 1 = _) (rfl : p + r = _) e) = 0) ∧
      ∀ r p n, ∃ e : Φ.Page (r + 1) p n ≃ₗ[R] Φ.PageH r p n,
        ∀ (x : X n) (h : x ∈ Φ.Z (r + 1) p n) (h' : x ∈ Φ.Z r p n), ∃ h'', e (cl ⟨x, h⟩) =
          (cl (⟨cl ⟨x, h'⟩, h''⟩ : LinearMap.ker (Φ.dr r _ _)) : Φ.PageH r p n)) ∧
    -- (b)
    (∀ p n, ∃ e : Φ.Page 1 p n ≃ₗ[R] (Φ.gr p).H n,
      ∀ (x : X n) (h : x ∈ Φ.Z 1 p n) (h' : x ∈ Φ.F p n), ∃ h'', e (cl ⟨x, h⟩) =
        (cl (⟨cl ⟨x, h'⟩, h''⟩ : LinearMap.ker ((Φ.gr p).d n (n + 1))) : (Φ.gr p).H n)) ∧
    -- (c)
    (Φ.Bounded → ∀ p n, ∃ r₀, 0 ≤ r₀ ∧ ∀ r, r₀ ≤ r →
      Φ.Z r p n = Φ.Z r₀ p n ∧ Φ.B r p n = Φ.B r₀ p n ∧
      ∃ e : Φ.Page r p n ≃ₗ[R] Φ.GrH p n, ∀ (x : X n) (h : x ∈ Φ.Z r p n), ∃ h' h'',
        e (cl ⟨x, h⟩) =
          (cl (⟨(cl (⟨x, h'⟩ : LinearMap.ker (K.d n (n + 1))) : K.H n), h''⟩ : Φ.FH p n) :
            Φ.GrH p n)) ∧
    -- (d)
    (∀ (φ : K.Hom L) (hφ : ∀ p n x, x ∈ Φ.F p n → φ.f n x ∈ Ψ.F p n), Φ.Bounded → Ψ.Bounded →
      ∀ r, 0 ≤ r → (∀ p n, Function.Bijective (φ.page hφ r p n)) →
        ∀ n, Function.Bijective (φ.H n)) := by
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ e => dr_dr _ _ _ _ e,
    fun r p n => ⟨Φ.next r p n, fun x h h' => ⟨_, rfl⟩⟩⟩,
    fun p n => ⟨Φ.firstPage p n, fun x h h' => ⟨?_, rfl⟩⟩, fun hΦ p n => ?_,
    fun φ hφ hΦ hΨ r _ h => φ.H_bij hφ hΦ hΨ h⟩
  · exact (cl_zero _).2 ((mem_Z' rfl rfl).1 h).2
  · obtain ⟨r₀, h0, hr⟩ := exists_arrived hΦ p n
    refine ⟨r₀, h0, fun r h => ⟨(hr r h).z.trans (hr r₀ le_rfl).z.symm,
      (hr r h).b.trans (hr r₀ le_rfl).b.symm, limit (hr r h), fun x hx => ⟨((hr r h).z.le hx).2, _, rfl⟩⟩⟩

end Arche.Lessons.Spectral.Pages
