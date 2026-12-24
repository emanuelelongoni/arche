import Arche.Lessons.CharPoly.Nilpotent
import Arche.Lessons.LieAlgebras.Semisimple
import Arche.Lessons.LieRepresentations.Reducible
import Arche.Lessons.LieStructure.Shared

namespace Arche.Lessons.LieStructure.JacobsonMorozov
open Module LieAlgebra LieAlgebras.Semisimple Shared LieRepresentations
attribute [local instance 100] LieRing.ofAssociativeRing

section Trace
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- `lin.charpoly.nilpotent-traces`, for operators. -/
lemma nilpotent_of_traces (B : End ℂ V) (h : ∀ k, 1 ≤ k → LinearMap.trace ℂ V (B ^ k) = 0) :
    IsNilpotent B := by
  let b := finBasis ℂ V
  have := (CharPoly.Nilpotent.traces (LinearMap.toMatrix b b B)).mpr fun k hk _ => by
    rw [LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace]; exact h k hk
  obtain ⟨k, hk⟩ := this
  refine ⟨k, (LinearMap.toMatrix b b).injective ?_⟩
  rw [← LinearMap.toMatrix_pow, hk, map_zero]

/-- Step 1. -/
theorem trace_zero {A Z : End ℂ V} (hA : IsNilpotent A)
    (h : A * (A * Z - Z * A) = (A * Z - Z * A) * A) : LinearMap.trace ℂ V (A * Z) = 0 := by
  set B := A * Z - Z * A with hB
  have cAB : Commute A B := h
  -- B is nilpotent, since its powers are commutators
  have nB : IsNilpotent B := by
    apply nilpotent_of_traces
    rintro (_ | k) hk
    · omega
    have e : B ^ (k + 1) = A * (Z * B ^ k) - Z * B ^ k * A := by
      rw [pow_succ']
      nth_rewrite 1 [hB]
      rw [mul_assoc Z, ← (cAB.pow_right k).eq]
      noncomm_ring
    rw [e, map_sub, LinearMap.trace_mul_comm, sub_self]
  -- A^i Z = Z A^i + i B A^(i-1)
  have comm (i : ℕ) : A ^ (i + 1) * Z = Z * A ^ (i + 1) + ((i + 1 : ℕ) : ℂ) • (B * A ^ i) := by
    induction i with
    | zero => simp [hB]
    | succ i ih =>
      have a1 : A * (B * A ^ i) = B * A ^ (i + 1) := by
        rw [← mul_assoc, cAB.eq, mul_assoc, ← pow_succ']
      have a2 : A * (Z * A ^ (i + 1)) = Z * A ^ (i + 2) + B * A ^ (i + 1) := by
        rw [hB, pow_succ' A (i + 1)]; noncomm_ring
      rw [pow_succ' A (i + 1), mul_assoc, ih, mul_add, mul_smul_comm, a1, a2,
        ← pow_succ', Nat.cast_succ (i + 1), add_smul, one_smul]
      abel
  -- on ker A^(i+1) the map A^i turns AZ into (i+1)B
  have turn (i : ℕ) (v : V) (hv : (A ^ (i + 1)) v = 0) :
      (A ^ i) ((A * Z) v) = ((i + 1 : ℕ) : ℂ) • B ((A ^ i) v) := by
    have := LinearMap.congr_fun (comm i) v
    rw [← mul_apply_eq_comp, ← mul_assoc, ← pow_succ, this]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, hv, map_zero, zero_add]
  have keep (i : ℕ) (v : V) (hv : (A ^ (i + 1)) v = 0) : (A ^ (i + 1)) ((A * Z) v) = 0 := by
    rw [pow_succ', mul_apply_eq_comp, turn i v hv, map_smul, ← mul_apply_eq_comp A B, cAB.eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp A, ← pow_succ', hv, map_zero, smul_zero]
  have iter (i k : ℕ) (v : V) (hv : (A ^ (i + 1)) v = 0) :
      (A ^ (i + 1)) (((A * Z) ^ k) v) = 0 ∧
      (A ^ i) (((A * Z) ^ k) v) = (((i + 1 : ℕ) : ℂ) ^ k) • (B ^ k) ((A ^ i) v) := by
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ' (A * Z), mul_apply_eq_comp (A * Z)]
      refine ⟨keep i _ ih.1, ?_⟩
      rw [turn i _ ih.1, ih.2, map_smul, smul_smul, pow_succ' B, mul_apply_eq_comp, ← pow_succ']
  obtain ⟨k, hk⟩ := nB
  -- so AZ is nilpotent on every quotient of the chain of kernels
  have down (i : ℕ) (v : V) (hv : (A ^ i) v = 0) : ((A * Z) ^ (k * i)) v = 0 := by
    induction i generalizing v with
    | zero => simpa using hv
    | succ i ih =>
      rw [mul_add, mul_one, pow_add, mul_apply_eq_comp]
      apply ih
      rw [(iter i k v hv).2, hk, LinearMap.zero_apply, smul_zero]
  obtain ⟨m, hm⟩ := hA
  have : IsNilpotent (A * Z) := ⟨k * m, LinearMap.ext fun v => down m v (by rw [hm]; rfl)⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent this).eq_zero
end Trace

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

/-- Step 2. -/
theorem candidate (hL : NoSolvable L) {e : L} (he : Nil e) : ∃ x : L, ⁅e, ⁅e, x⁆⁆ = (-2 : ℂ) • e := by
  let A := ad ℂ L e
  let κ := killingForm ℂ L
  have skew (y z : L) : κ ⁅e, y⁆ z = -κ y ⁅e, z⁆ := by
    have := LieModule.traceForm_apply_lie_apply' ℂ L L e y z
    exact this
  have refl : κ.IsRefl := (LieModule.traceForm_isSymm ℂ L L).isRefl
  let R := LinearMap.range (A ^ 2)
  have mem : e ∈ R := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal (nondeg hL) refl R]
    intro z hz
    -- z is orthogonal to A²L, so it lies in the kernel of A²
    have ker : ⁅e, ⁅e, z⁆⁆ = 0 := by
      apply (nondeg hL).2
      intro y
      have : κ ((A ^ 2) y) z = 0 := hz _ ⟨y, rfl⟩
      rw [sq, mul_apply_eq_comp] at this
      change κ ⁅e, ⁅e, y⁆⁆ z = 0 at this
      rwa [skew, skew, neg_neg] at this
    change κ z e = 0
    rw [← refl.eq_iff, killingForm_apply_apply]
    refine trace_zero he ?_
    have t : ad ℂ L ⁅e, ⁅e, z⁆⁆ = 0 := by rw [ker, map_zero]
    rw [LieHom.map_lie, LieHom.map_lie, Ring.lie_def, Ring.lie_def] at t
    exact sub_eq_zero.mp t
  obtain ⟨w, hw⟩ := mem
  refine ⟨(-2 : ℂ) • w, ?_⟩
  rw [lie_smul, lie_smul]
  rw [sq, mul_apply_eq_comp] at hw
  exact congrArg _ hw

omit [FiniteDimensional ℂ L] in
/-- Step 4: on the kernel of `ad e` the eigenvalues of `ad h` are integers `≥ 0`. -/
theorem eigenvalue {e h x : L} (he : Nil e) (hx : ⁅e, x⁆ = h) (hh : ⁅h, e⁆ = (2 : ℂ) • e)
    {u : L} (hu : ⁅e, u⁆ = 0) (nu : u ≠ 0) {c : ℂ} (hc : ⁅h, u⁆ = c • u) : ∃ k : ℕ, c = k := by
  by_contra! no
  let A := ad ℂ L e
  let H := ad ℂ L h
  let X := ad ℂ L x
  have HA : A * H = H * A - (2 : ℂ) • A := by
    have : H * A - A * H = (2 : ℂ) • A := by
      rw [← Ring.lie_def, ← LieHom.map_lie, hh, map_smul]
    rw [← this]; abel
  have AX : A * X = X * A + H := by
    have : A * X - X * A = H := by rw [← Ring.lie_def, ← LieHom.map_lie, hx]
    rw [← this]; abel
  -- A^j H = (H - 2j) A^j
  have pH (j : ℕ) : A ^ j * H = H * A ^ j - (2 * j : ℂ) • A ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih, mul_sub, mul_smul_comm, ← mul_assoc, HA, sub_mul, smul_mul_assoc,
        mul_assoc, ← pow_succ']
      push_cast
      module
  -- A^i X - X A^i = i (H - i + 1) A^(i-1)
  have pX (i : ℕ) : A ^ (i + 1) * X = X * A ^ (i + 1) + (i + 1 : ℂ) • (H * A ^ i - (i : ℂ) • A ^ i) := by
    induction i with
    | zero => simpa using AX
    | succ i ih =>
      have s1 : A ^ (i + 2) * X = A ^ (i + 1) * (A * X) := by rw [pow_succ A (i + 1), mul_assoc]
      rw [s1, AX, mul_add, ← mul_assoc, ih, pH (i + 1), add_mul, smul_mul_assoc, sub_mul,
        smul_mul_assoc, mul_assoc X, mul_assoc H, ← pow_succ, ← pow_succ]
      push_cast
      module
  -- so u lies in every A^i L
  have all (i : ℕ) : ∃ w, (A ^ i) w = u := by
    induction i with
    | zero => exact ⟨u, rfl⟩
    | succ i ih =>
      obtain ⟨w, hw⟩ := ih
      have z : (A ^ (i + 1)) w = 0 := by rw [pow_succ', mul_apply_eq_comp, hw]; exact hu
      have t := LinearMap.congr_fun (pX i) w
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
        z, hw, map_zero, zero_add] at t
      rw [show H u = c • u from hc, ← sub_smul, smul_smul] at t
      have ne : ((i : ℂ) + 1) * (c - i) ≠ 0 :=
        mul_ne_zero (Nat.cast_add_one_ne_zero i) (sub_ne_zero.mpr (no i))
      exact ⟨(((i : ℂ) + 1) * (c - i))⁻¹ • X w, by rw [map_smul, t, inv_smul_smul₀ ne]⟩
  obtain ⟨m, hm⟩ := he
  obtain ⟨w, hw⟩ := all m
  exact nu (hw.symm.trans (by rw [hm]; rfl))

/-- Steps 3 and 5. -/
theorem triple (hL : NoSolvable L) {e : L} (he : Nil e) :
    ∃ h f : L, ⁅h, e⁆ = (2 : ℂ) • e ∧ ⁅h, f⁆ = (-2 : ℂ) • f ∧ ⁅e, f⁆ = h := by
  obtain ⟨x, hx⟩ := candidate hL he
  let h := ⁅e, x⁆
  have eh : ⁅e, h⁆ = (-2 : ℂ) • e := hx
  have hh : ⁅h, e⁆ = (2 : ℂ) • e := by rw [← lie_skew, eh, neg_smul, neg_neg]
  let y := ⁅h, x⁆ + (2 : ℂ) • x
  have hy : ⁅e, y⁆ = 0 := by
    rw [lie_add, leibniz_lie, eh, smul_lie, lie_smul]
    change (-2 : ℂ) • h + ⁅h, h⁆ + (2 : ℂ) • h = 0
    rw [lie_self]; module
  let K := LinearMap.ker (ad ℂ L e)
  have stab : ∀ u ∈ K, (ad ℂ L h + (2 : ℂ) • LinearMap.id : End ℂ L) u ∈ K := by
    intro u hu
    have hu : ⁅e, u⁆ = 0 := hu
    change ⁅e, ⁅h, u⁆ + (2 : ℂ) • u⁆ = 0
    rw [lie_add, leibniz_lie, eh, smul_lie, lie_smul, hu]; simp
  let T := (ad ℂ L h + (2 : ℂ) • LinearMap.id : End ℂ L).restrict stab
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, hu⟩ hT
    have q : ⁅h, u⁆ + (2 : ℂ) • u = 0 := congrArg Subtype.val hT
    by_contra nu
    obtain ⟨k, hk⟩ := eigenvalue he rfl hh (u := u) hu (fun z => nu (Subtype.ext z)) (c := -2)
      (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left q)
    have : ((k + 2 : ℕ) : ℂ) = 0 := by push_cast; rw [← hk]; norm_num
    exact absurd (Nat.cast_eq_zero.mp this) (by omega)
  obtain ⟨⟨u, hu⟩, hT⟩ := LinearMap.surjective_of_injective inj ⟨y, hy⟩
  have q : ⁅h, u⁆ + (2 : ℂ) • u = y := congrArg Subtype.val hT
  refine ⟨h, x - u, hh, ?_, ?_⟩
  · have : ⁅h, x - u⁆ + (2 : ℂ) • (x - u) = 0 := by
      rw [lie_sub, smul_sub]
      calc _ = y - (⁅h, u⁆ + (2 : ℂ) • u) := by simp only [y]; abel
        _ = 0 := by rw [q, sub_self]
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
  · rw [lie_sub, show ⁅e, u⁆ = 0 from hu, sub_zero]

/-- Step 6: the homomorphism from the 2 by 2 matrices of trace 0. -/
def hom (h e f : L) (he : ⁅h, e⁆ = (2 : ℂ) • e) (hf : ⁅h, f⁆ = (-2 : ℂ) • f) (ef : ⁅e, f⁆ = h) :
    Sl2Model.L →ₗ⁅ℂ⁆ L where
  toFun x := x.val 0 0 • h + x.val 0 1 • e + x.val 1 0 • f
  map_add' x y := by simp; module
  map_smul' c x := by simp; module
  map_lie' {x y} := by
    have eh : ⁅e, h⁆ = (-2 : ℂ) • e := by rw [← lie_skew, he, neg_smul]
    have fh : ⁅f, h⁆ = (2 : ℂ) • f := by rw [← lie_skew, hf, neg_smul, neg_neg]
    have fe : ⁅f, e⁆ = -h := by rw [← lie_skew, ef]
    simp only [LieAlgebra.SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Sl2Model.lower, add_lie, lie_add, smul_lie, lie_smul, lie_self, he, hf, ef,
      eh, fh, fe]
    module

/-- ring.lie-structure.jacobson-morozov.proof. -/
theorem jacobsonMorozov (hL : NoSolvable L) {e : L} (ne : e ≠ 0) (he : IsNilpotent (ad ℂ L e)) :
    ∃ h f : L, ⁅h, e⁆ = (2 : ℂ) • e ∧ ⁅h, f⁆ = (-2 : ℂ) • f ∧ ⁅e, f⁆ = h ∧
      ∃ φ : Sl2Model.L →ₗ⁅ℂ⁆ L, Function.Injective φ ∧
        φ Sl2Model.e = e ∧ φ Sl2Model.h = h ∧ φ Sl2Model.f = f ∧
        φ.range.toSubmodule = Submodule.span ℂ {e, h, f} := by
  obtain ⟨h, f, r1, r2, r3⟩ := triple hL he
  let φ := hom h e f r1 r2 r3
  have pe : φ Sl2Model.e = e := by simp [φ, hom, Sl2Model.e]
  have ph : φ Sl2Model.h = h := by simp [φ, hom, Sl2Model.h]
  have pf : φ Sl2Model.f = f := by simp [φ, hom, Sl2Model.f]
  refine ⟨h, f, r1, r2, r3, φ, ?_, pe, ph, pf, ?_⟩
  · -- the kernel is an ideal without the matrix e
    rw [← LieHom.ker_eq_bot]
    by_contra k
    have top := Reducible.simple φ.ker k
    have : Sl2Model.e ∈ φ.ker := by rw [top]; trivial
    exact ne (pe.symm.trans (LieHom.mem_ker.mp this))
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl | rfl)
      exacts [⟨_, pe⟩, ⟨_, ph⟩, ⟨_, pf⟩]

end Arche.Lessons.LieStructure.JacobsonMorozov
