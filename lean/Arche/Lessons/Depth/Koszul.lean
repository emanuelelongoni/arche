import Arche.Lessons.Depth.Depth

namespace Arche.Lessons.Depth.Koszul

open Arche.Lessons.Depth.Shared Arche.Lessons.Depth.Depth IsLocalRing Submodule Pointwise

universe u
section Complex
variable {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The number of elements of `I` that are less than `i`. If `i` has the place `j` in `I`, this
is `j - 1`. -/
def before (I : Finset (Fin n)) (i : Fin n) : ℕ := (I.filter (· < i)).card

variable (M) in
/-- All chains `∑ m_I e_I` of the Koszul complex, written by their coefficients `m_I`. -/
abbrev Chains (n : ℕ) : Type _ := Finset (Fin n) → M

/-- The chain `m e_I`. -/
def e (I : Finset (Fin n)) (m : M) : Chains M n := Pi.single I m

/-- The boundary `∂(m e_I) = ∑_j (-1)^(j-1) x_{i_j} m e_{I ∖ {i_j}}`, extended linearly. -/
def boundary : Chains M n →ₗ[R] Chains M n :=
  ∑ I : Finset (Fin n), ∑ i ∈ I, ((-1) ^ before I i * x i) •
    (LinearMap.single R (fun _ => M) (I.erase i) ∘ₗ LinearMap.proj I)

lemma e_smul (I : Finset (Fin n)) (a : R) (m : M) : a • e I m = e I (a • m) := by
  ext J
  by_cases h : J = I
  · subst h; simp [e]
  · simp [e, Pi.single_eq_of_ne h]

@[simp] lemma e_zero (I : Finset (Fin n)) : e I (0 : M) = 0 := Pi.single_zero I

lemma boundary_e (I : Finset (Fin n)) (m : M) :
    boundary x (e I m) = ∑ i ∈ I, e (I.erase i) (((-1) ^ before I i * x i) • m) := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single I]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e_smul]
    simp [e]
  · intro J _ ne
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [e, Pi.single_eq_of_ne ne]
  · simp

/-- Chains are sums of the `m e_I`. -/
lemma sum_e (c : Chains M n) : c = ∑ I, e I (c I) := (Finset.univ_sum_single c).symm

/-- The degree `p` part `K_p`, the chains with sets of `p` elements only. -/
def K (p : ℕ) : Submodule R (Chains M n) where
  carrier := {c | ∀ I : Finset (Fin n), I.card ≠ p → c I = 0}
  add_mem' h h' I hI := by simp [h I hI, h' I hI]
  zero_mem' _ _ := rfl
  smul_mem' a c h I hI := by simp [h I hI]

lemma e_mem {I : Finset (Fin n)} {p : ℕ} (h : I.card = p) (m : M) :
    e I m ∈ K (R := R) (M := M) (n := n) p := by
  intro J hJ
  exact Pi.single_eq_of_ne (M := fun _ => M) (fun h' : J = I => hJ (h' ▸ h)) m

lemma map_mem {p q : ℕ} (f : Chains M n →ₗ[R] Chains N n)
    (h : ∀ I : Finset (Fin n), I.card = p → ∀ m, f (e I m) ∈ K (R := R) q) {c : Chains M n}
    (hc : c ∈ K (R := R) p) : f c ∈ K (R := R) q := by
  rw [sum_e c, map_sum]
  refine sum_mem fun I _ => ?_
  by_cases hI : I.card = p
  · exact h I hI _
  · rw [hc I hI, e_zero, map_zero]; exact zero_mem _

lemma boundary_mem {p : ℕ} {c : Chains M n} (hc : c ∈ K (R := R) (p+1)) :
    boundary x c ∈ K (R := R) p := by
  refine map_mem _ (fun I hI m => ?_) hc
  rw [boundary_e]
  exact sum_mem fun i hi => e_mem (by rw [Finset.card_erase_of_mem hi, hI]; rfl) _

lemma boundary_zero {c : Chains M n} (hc : c ∈ K (R := R) 0) : boundary x c = 0 := by
  rw [sum_e c, map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  by_cases hI : I.card = 0
  · rw [Finset.card_eq_zero.mp hI, boundary_e, Finset.sum_empty]
  · rw [hc I hI, e_zero, map_zero]

lemma before_erase_lt {I : Finset (Fin n)} {i j : Fin n} (hj : j ∈ I) (h : j < i) :
    before (I.erase j) i + 1 = before I i := by
  rw [before, before, Finset.filter_erase, Finset.card_erase_add_one]
  simp [hj, h]

lemma before_erase_ge {I : Finset (Fin n)} {i j : Fin n} (h : i ≤ j) :
    before (I.erase j) i = before I i := by
  rw [before, before, Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp [h]

/-- The Koszul complex is a complex: the two ways to remove `i` and `j` have opposite signs. -/
lemma boundary_boundary (c : Chains M n) : boundary x (boundary x c) = 0 := by
  rw [sum_e c, map_sum, map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  generalize c I = m
  simp only [boundary_e, map_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h
    obtain ⟨hi, ne, hj⟩ := h
    have key (i j : Fin n) (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) :
        (-1 : R) ^ before (I.erase i) j * x j * ((-1) ^ before I i * x i) +
          (-1) ^ before (I.erase j) i * x i * ((-1) ^ before I j * x j) = 0 := by
      rw [← before_erase_lt hi lt, before_erase_ge lt.le, pow_succ]
      ring
    dsimp only
    rw [Finset.erase_right_comm (a := j) (b := i), e, e, ← Pi.single_add, smul_smul, smul_smul,
      ← add_smul]
    have : (-1 : R) ^ before (I.erase i) j * x j * ((-1) ^ before I i * x i) +
          (-1) ^ before (I.erase j) i * x i * ((-1) ^ before I j * x j) = 0 := by
      rcases lt_or_gt_of_ne ne with lt | lt
      · rw [add_comm]; exact key j i hj hi lt
      · exact key i j hi hj lt
    rw [this, zero_smul, Pi.single_zero]
  · rintro ⟨i, j⟩ h - eq
    simp only [Finset.mem_sigma, Finset.mem_erase] at h
    exact h.2.1 (congrArg Sigma.fst eq)
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at h ⊢
    exact ⟨h.2.2, h.2.1.symm, h.1⟩
  · intros; rfl

/-- The homotopy of Step 1: `h(m e_I) = 0` if `i ∈ I`, and otherwise
`h(m e_I) = (-1)^s m e_{I ∪ {i}}` with the number `s` of elements of `I` less than `i`. -/
def homotopy (i : Fin n) : Chains M n →ₗ[R] Chains M n :=
  ∑ I : Finset (Fin n), if i ∈ I then 0 else (-1 : R) ^ before I i •
    (LinearMap.single R (fun _ => M) (insert i I) ∘ₗ LinearMap.proj I)

lemma homotopy_e (i : Fin n) (I : Finset (Fin n)) (m : M) :
    homotopy (R := R) i (e I m) =
      if i ∈ I then 0 else e (insert i I) ((-1 : R) ^ before I i • m) := by
  simp only [homotopy, LinearMap.sum_apply]
  rw [Finset.sum_eq_single I]
  · split_ifs
    · rfl
    · rw [← e_smul]; simp [e]
  · intro J _ ne
    split_ifs
    · rfl
    · simp [e, Pi.single_eq_of_ne ne]
  · simp

lemma homotopy_mem (i : Fin n) {p : ℕ} {c : Chains M n} (hc : c ∈ K (R := R) p) :
    homotopy (R := R) i c ∈ K (R := R) (p+1) := by
  refine map_mem _ (fun I hI m => ?_) hc
  rw [homotopy_e]
  split_ifs with h
  · exact zero_mem _
  · exact e_mem (by rw [Finset.card_insert_of_notMem h, hI]) _

lemma sign_sq (k : ℕ) : (-1 : R) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow]; simp

/-- Step 1. `∂h + h∂` is the multiplication by `x_i`. -/
lemma homotopy_identity (i : Fin n) (c : Chains M n) :
    boundary x (homotopy (R := R) i c) + homotopy (R := R) i (boundary x c) = x i • c := by
  suffices h : ∀ I (m : M), boundary x (homotopy (R := R) i (e I m)) +
      homotopy (R := R) i (boundary x (e I m)) = x i • e I m by
    rw [sum_e c]
    simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun I _ => h I _
  intro I m
  rw [homotopy_e, boundary_e, map_sum]
  simp only [homotopy_e]
  by_cases hi : i ∈ I
  · -- Only the term in which `i` is removed contributes.
    rw [ite_eq_left hi, map_zero, zero_add, Finset.sum_eq_single_of_mem i hi]
    · rw [ite_eq_right (Finset.notMem_erase i I), Finset.insert_erase hi, before_erase_ge le_rfl,
        smul_smul, ← mul_assoc, sign_sq, one_mul, e_smul]
    · intro j _ ne
      rw [ite_eq_left (Finset.mem_erase.mpr ⟨ne.symm, hi⟩)]
  · have self : before (insert i I) i = before I i := by
      rw [← before_erase_ge (I := insert i I) le_rfl, Finset.erase_insert hi]
    rw [ite_eq_right hi, boundary_e, Finset.sum_insert hi, Finset.erase_insert hi, self, smul_smul,
      mul_right_comm, sign_sq, one_mul, ← e_smul, add_assoc, ← Finset.sum_add_distrib]
    -- The terms that remove some `j ∈ I` cancel.
    rw [Finset.sum_eq_zero, add_zero]
    intro j hj
    have ne : j ≠ i := fun h => hi (h ▸ hj)
    rw [ite_eq_right fun h => hi (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne ne.symm,
      smul_smul, smul_smul, e, e, ← Pi.single_add, ← add_smul]
    have hj' : j ∈ insert i I := Finset.mem_insert_of_mem hj
    have : (-1 : R) ^ before (insert i I) j * x j * (-1) ^ before I i +
        (-1) ^ before (I.erase j) i * ((-1) ^ before I j * x j) = 0 := by
      rcases lt_or_gt_of_ne ne with lt | lt
      · have a : before (insert i I) j = before I j := by
          rw [← before_erase_ge (I := insert i I) lt.le, Finset.erase_insert hi]
        rw [a, ← before_erase_lt hj lt, pow_succ]
        ring
      · have a : before I j + 1 = before (insert i I) j := by
          rw [← before_erase_lt (Finset.mem_insert_self i I) lt, Finset.erase_insert hi]
        rw [← a, before_erase_ge lt.le, pow_succ]
        ring
    rw [this, zero_smul, Pi.single_zero]

/-- Cycles of degree `p`. -/
def Z (p : ℕ) : Submodule R (Chains M n) := K p ⊓ LinearMap.ker (boundary x)

/-- Boundaries of degree `p`. -/
def B (p : ℕ) : Submodule R (Chains M n) := (K (p+1)).map (boundary x)

variable (M) in
/-- The Koszul homology `H_p(K(x_1, …, x_n; M))`. -/
abbrev H (p : ℕ) : Type _ :=
  (Z x p : Submodule R (Chains M n)) ⧸ (B x p : Submodule R (Chains M n)).submoduleOf (Z x p)

lemma mem_Z {p : ℕ} {c : Chains M n} : c ∈ Z x p ↔ c ∈ K (R := R) p ∧ boundary x c = 0 := Iff.rfl

lemma mem_B {p : ℕ} {c : Chains M n} :
    c ∈ B x p ↔ ∃ b ∈ K (R := R) (p+1), boundary x b = c := Iff.rfl

lemma B_le_Z (p : ℕ) : (B x p : Submodule R (Chains M n)) ≤ Z x p := by
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨boundary_mem x hb, boundary_boundary x b⟩

lemma vanish_iff {p : ℕ} : Subsingleton (H x M p) ↔ (Z x p : Submodule R (Chains M n)) ≤ B x p := by
  rw [Submodule.Quotient.subsingleton_iff, submoduleOf_eq_top]

/-- Step 1. The ideal `(x_1, …, x_n)` kills the homology. -/
lemma kills {y : R} (hy : y ∈ Ideal.span (Set.range x)) {p : ℕ} {c : Chains M n}
    (hc : c ∈ Z x p) : y • c ∈ B x p := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨homotopy (R := R) i c, homotopy_mem i hc.1, ?_⟩
    have := homotopy_identity x i c
    rwa [(mem_Z x).mp hc |>.2, map_zero, add_zero] at this
  | zero => rw [zero_smul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
  | smul a b _ h => rw [smul_assoc]; exact smul_mem _ a h

/-- A linear map of modules acts on the coefficients of chains and commutes with `∂`. -/
def onChains (f : M →ₗ[R] N) : Chains M n →ₗ[R] Chains N n := f.compLeft _

lemma onChains_boundary (f : M →ₗ[R] N) (c : Chains M n) :
    onChains f (boundary x c) = boundary x (onChains f c) := by
  have he (I) (m : M) : onChains f (e I m : Chains M n) = e I (f m) := by
    ext J
    exact Pi.apply_single (fun _ => f) (fun _ => map_zero f) I m J
  rw [sum_e c]
  simp only [map_sum, he, boundary_e, map_smul]

section Sequence
variable (M) in
/-- The projection `M → M/yM`. -/
abbrev modulo (y : R) : M →ₗ[R] QuotSMulTop y M := mkQ _

variable {y : R} (reg : IsSMulRegular M y)

/-- The chains of `M/yM` of degree `p` lift to chains of `M` of degree `p`. -/
lemma lift {p : ℕ} (c : Chains (QuotSMulTop y M) n) (hc : c ∈ K (R := R) p) :
    ∃ b ∈ K (R := R) (M := M) p, onChains (modulo M y) b = c := by
  classical
  choose g hg using mkQ_surjective (y • ⊤ : Submodule R M)
  refine ⟨fun I => if I.card = p then g (c I) else 0, fun I hI => ite_eq_right hI, funext fun I => ?_⟩
  change modulo M y (if I.card = p then g (c I) else 0) = c I
  split_ifs with h
  · exact hg _
  · rw [map_zero, hc I h]

/-- A chain that vanishes modulo `y` is divisible by `y`. -/
lemma divide {p : ℕ} {c : Chains M n} (hc : c ∈ K (R := R) p)
    (h : onChains (modulo M y) c = 0) : ∃ b ∈ K (R := R) (M := M) p, c = y • b := by
  classical
  have h' (I) : ∃ w, c I = y • w := (Shared.mk_eq_zero M).mp (congrFun h I)
  choose g hg using h'
  refine ⟨fun I => if I.card = p then g I else 0, fun I hI => ite_eq_right hI, funext fun I => ?_⟩
  change c I = y • (if I.card = p then g I else 0)
  split_ifs with hI
  · exact hg I
  · rw [hc I hI, smul_zero]

lemma onChains_mem (f : M →ₗ[R] N) {p : ℕ} {c : Chains M n} (hc : c ∈ K (R := R) p) :
    onChains f c ∈ K (R := R) p := fun I hI => by
  change f (c I) = 0
  rw [hc I hI, map_zero]

lemma onChains_smul (b : Chains M n) :
    onChains (modulo M y) (y • b) = 0 :=
  funext fun I => (Shared.mk_eq_zero M).mpr ⟨b I, rfl⟩

include reg

lemma cancel {b b' : Chains M n} (h : y • b = y • b') : b = b' :=
  funext fun I => reg (congrFun h I)

variable (hy : y ∈ Ideal.span (Set.range x))
include hy

/-- Step 3. `H_p(M) → H_p(M/yM)` is injective, because `y` kills `H_p(M)`. -/
lemma injective {p : ℕ} (c : Chains M n) (hc : c ∈ Z x p)
    (h : onChains (modulo M y) c ∈ B x p) : c ∈ B x p := by
  obtain ⟨b', hb', eq⟩ := h
  obtain ⟨b, hb, rfl⟩ := lift b' hb'
  rw [← onChains_boundary] at eq
  obtain ⟨a, ha, e'⟩ := divide (y := y) (c := c - boundary x b)
    (sub_mem hc.1 (boundary_mem x hb)) (by rw [map_sub, eq, sub_self])
  have az : a ∈ Z x p := ⟨ha, by
    apply cancel reg
    rw [← map_smul, ← e', map_sub, boundary_boundary, (mem_Z x).mp hc |>.2, sub_zero, smul_zero]⟩
  have := add_mem (kills x hy az) (⟨b, hb, rfl⟩ : boundary x b ∈ B x p)
  rwa [← e', sub_add_cancel] at this

/-- Step 3. The connecting map `H_{p+1}(M/yM) → H_p(M)` is surjective: for a cycle `c` there is a
chain `b` with `∂b = yc`, and it is a cycle modulo `y`. If that cycle is a boundary, so is `c`. -/
lemma connecting {p : ℕ} (c : Chains M n) (hc : c ∈ Z x p) :
    ∃ b ∈ K (R := R) (p+1), boundary x b = y • c ∧
      onChains (modulo M y) b ∈ Z x (p+1) ∧
      (onChains (modulo M y) b ∈ B x (p+1) → c ∈ B x p) := by
  obtain ⟨b, hb, eq⟩ := kills x hy hc
  refine ⟨b, hb, eq, (mem_Z x).mpr ⟨onChains_mem _ hb, ?_⟩, ?_⟩
  · rw [← onChains_boundary, eq, onChains_smul]
  · rintro ⟨a', ha', e'⟩
    obtain ⟨a, ha, rfl⟩ := lift a' ha'
    rw [← onChains_boundary] at e'
    obtain ⟨d, hd, e2⟩ := divide (y := y) (c := b - boundary x a)
      (sub_mem hb (boundary_mem x ha)) (by rw [map_sub, e', sub_self])
    refine ⟨d, hd, cancel reg ?_⟩
    rw [← map_smul, ← e2, map_sub, boundary_boundary, sub_zero, eq]

omit hy in
/-- Step 3. Exactness in the middle: a cycle modulo `y` lifts to a chain `c` with `∂c = ya` for a
cycle `a`, and if `a` is a boundary, the class comes from `H_p(M)`. -/
lemma middle {p : ℕ} (c' : Chains (QuotSMulTop y M) n) (hc : c' ∈ Z x p)
    (h : ∀ q, q + 1 = p → (Z x q : Submodule R (Chains M n)) ≤ B x q) :
    ∃ c ∈ (Z x p : Submodule R (Chains M n)), onChains (modulo M y) c = c' := by
  obtain ⟨hK, hd⟩ := (mem_Z x).mp hc
  obtain ⟨c, hcK, rfl⟩ := lift c' hK
  cases p with
  | zero => exact ⟨c, ⟨hcK, boundary_zero x hcK⟩, rfl⟩
  | succ q =>
    rw [← onChains_boundary] at hd
    obtain ⟨a, ha, eq⟩ := divide (boundary_mem x hcK) hd
    have az : a ∈ Z x q := ⟨ha, by
      apply cancel reg
      rw [← map_smul, ← eq, boundary_boundary, smul_zero]⟩
    obtain ⟨g, hg, rfl⟩ := h q rfl az
    refine ⟨c - y • g, (mem_Z x).mpr ⟨sub_mem hcK (smul_mem _ _ hg), ?_⟩, ?_⟩
    · rw [map_sub, map_smul, eq, sub_self]
    · rw [map_sub, onChains_smul, sub_zero]

/-- Step 3. The consequences of `0 → H_p(M) → H_p(M/yM) → H_{p-1}(M) → 0`. -/
lemma vanish_quot (p : ℕ) : Subsingleton (H x (QuotSMulTop y M) p) ↔
    Subsingleton (H x M p) ∧ ∀ q, q + 1 = p → Subsingleton (H x M q) := by
  simp only [vanish_iff]
  constructor
  · intro h
    refine ⟨fun c hc => injective x reg hy c hc (h ((mem_Z x).mpr
      ⟨onChains_mem _ hc.1, ?_⟩)), ?_⟩
    · rw [← onChains_boundary, (mem_Z x).mp hc |>.2, map_zero]
    · rintro q rfl c hc
      obtain ⟨b, -, -, hz, back⟩ := connecting x reg hy c hc
      exact back (h hz)
  · rintro ⟨h1, h2⟩ c' hc'
    obtain ⟨c, hc, rfl⟩ := middle x reg c' hc' h2
    obtain ⟨b, hb, rfl⟩ := h1 hc
    exact ⟨_, onChains_mem _ hb, (onChains_boundary x _ b).symm⟩

end Sequence
end Complex

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {n : ℕ} (x : Fin n → R)

omit [IsNoetherianRing R] [IsLocalRing R] in
/-- There are no sets of more than `n` elements. -/
lemma high {M : Type*} [AddCommGroup M] [Module R M] {p : ℕ} (hp : n < p) {c : Chains M n}
    (hc : c ∈ K (R := R) p) : c = 0 :=
  funext fun I => hc I (by have := I.card_le_univ; rw [Fintype.card_fin] at this; omega)

omit [IsNoetherianRing R] in
/-- Step 2. An element `z ≠ 0` with `mz = 0` gives the cycle `z e_{1,…,n}`, and there are no
boundaries in degree `n`. -/
lemma top (hx : Ideal.span (Set.range x) = maximalIdeal R) {M : Type u} [AddCommGroup M]
    [Module R M] {z : M} (hz : z ≠ 0) (h : ∀ a ∈ maximalIdeal R, a • z = 0) :
    Nontrivial (H x M n) := by
  by_contra triv
  rw [not_nontrivial_iff_subsingleton, vanish_iff] at triv
  have cyc : e Finset.univ z ∈ Z x n := by
    refine (mem_Z x).mpr ⟨e_mem (by simp) z, ?_⟩
    rw [boundary_e]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_smul, h (x i) (hx ▸ Ideal.subset_span ⟨i, rfl⟩), smul_zero, e_zero]
  obtain ⟨b, hb, eq⟩ := triv cyc
  rw [high n.lt_succ_self hb, map_zero] at eq
  apply hz
  have := congrFun eq Finset.univ
  simpa [e] using this.symm

/-- Step 3. The largest degree `q` with `H_q(M) ≠ 0` satisfies `q + depth M = n`. -/
lemma formula (hx : Ideal.span (Set.range x) = maximalIdeal R) (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
      depth R M = d → ∃ q, q + d = n ∧ Nontrivial (H x M q) ∧ ∀ p > q, Subsingleton (H x M p) := by
  induction d with
  | zero =>
    intro M _ _ _ _ hd
    obtain ⟨z, hz, h⟩ := depth_eq_zero_iff.mp hd
    refine ⟨n, rfl, top x hx hz h, fun p hp => (vanish_iff x).mpr fun c hc => ?_⟩
    rw [high hp hc.1]
    exact zero_mem _
  | succ d ih =>
    intro M _ _ _ _ hd
    obtain ⟨y, hy, reg⟩ := exists_regular (R := R) (M := M) (by omega)
    have := quotient_nontrivial (M := M) hy
    obtain ⟨q, sum, ne, high⟩ := ih (QuotSMulTop y M) (by have := depth_quot hy reg; omega)
    have shift := vanish_quot (M := M) x reg (hx ▸ hy)
    have zero (p : ℕ) (hp : q ≤ p) : Subsingleton (H x M p) :=
      ((shift (p+1)).mp (high (p+1) (by omega))).2 p rfl
    have low : ∃ r, r + 1 = q ∧ Nontrivial (H x M r) := by
      by_contra! no
      refine not_subsingleton_iff_nontrivial.mpr ne ((shift q).mpr ⟨zero q le_rfl, fun r hr => ?_⟩)
      exact not_nontrivial_iff_subsingleton.mp (by simpa using no r hr)
    obtain ⟨r, rfl, hr⟩ := low
    exact ⟨r, by omega, hr, fun p hp => zero p hp⟩

/-- ring.depth.koszul.proof: `depth M = n - max {p : H_p(M) ≠ 0}` for every finite generating
family `x_1, …, x_n` of the maximal ideal. -/
theorem koszul (hx : Ideal.span (Set.range x) = maximalIdeal R)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    depth R M ≤ n ∧ IsGreatest {p | Nontrivial (H x M p)} (n - depth R M) ∧
      ∀ p > n - depth R M, Subsingleton (H x M p) := by
  obtain ⟨q, sum, ne, high⟩ := formula x hx _ M rfl
  obtain rfl : q = n - depth R M := by omega
  refine ⟨by omega, ⟨ne, fun p hp => ?_⟩, high⟩
  by_contra no
  exact not_subsingleton_iff_nontrivial.mpr hp (high p (by omega))

end Arche.Lessons.Depth.Koszul
