import Arche.Lessons.RiemannSurfaces.AlgebraicKummer

/-! The genus of the surface of `y ^ 2 = P(x)`, and the change of coordinates that makes the degree
of `P` odd. -/

namespace Arche.Lessons.RiemannSurfaces.HyperellipticGenus
noncomputable section
open Set Filter Polynomial Topology
open Shared Functions Arche.Lessons.RiemannSurfaces.Degree AlgebraicPoly AlgebraicModel AlgebraicKummer
  RiemannHurwitz
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

/-- `P` is not constant and has as many different zeros as its degree. -/
def Good (P : ℂ[X]) : Prop := 1 ≤ P.natDegree ∧ P.roots.toFinset.card = P.natDegree

variable {P : ℂ[X]}

lemma Good.ne (h : Good P) : P ≠ 0 := by
  rintro rfl
  simpa using h.1

lemma Good.simple (h : Good P) {a : ℂ} (ha : P.eval a = 0) : P.derivative.eval a ≠ 0 := by
  intro hd
  have m := (one_lt_rootMultiplicity_iff_isRoot h.ne).mpr ⟨ha, hd⟩
  have c1 := Multiset.toFinset_card_le P.roots
  have c2 := P.card_roots'
  have nd : P.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by have := h.2; omega)
  have := Multiset.nodup_iff_count_le_one.mp nd a
  rw [count_roots] at this
  omega

lemma Good.irreducible (h : Good P) : Irreducible (kum 2 P) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree h.ne]; exact_mod_cast (by have := h.1; omega))
  exact kum_irreducible two_ne_zero ha (h.simple ha)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {x y : X → OnePoint ℂ}

section one
variable (h : Good P) (M : Model (kum 2 P) x y)
include h M

/-- Step 1: `x` has the degree `2`; it is ramified over the zeros of `P`, and over `∞` exactly if
the degree of `P` is odd. -/
theorem stepOne : (¬ ∃ q, ∀ p, x p = q) ∧ IsDegree x 2 ∧
    (∀ a : ℂ, P.eval a = 0 → ∃ p, x ⁻¹' {(a : OnePoint ℂ)} = {p} ∧ ram x p = 2) ∧
    (Odd P.natDegree → ∃ p, x ⁻¹' {OnePoint.infty} = {p} ∧ ram x p = 2) ∧
    ∀ p, (¬ ∃ a : ℂ, P.eval a = 0 ∧ x p = a) → (x p = OnePoint.infty → Even P.natDegree) →
      ram x p = 1 := by
  have irr := h.irreducible
  have dg : (kum 2 P).natDegree = 2 := kum_degree P
  have nc := M.nonconstant irr (by rw [dg]; norm_num)
  have hd := M.degree irr (by rw [dg]; norm_num)
  rw [dg] at hd
  have r0 p : ram x p ≠ 0 := (ram_pos M.hx nc p).ne'
  refine ⟨nc, hd, fun a ha => ?_, fun od => ?_, fun p h1 h2 => ?_⟩
  · exact single hd two_ne_zero a (fun p hp => ram_zero M two_ne_zero hp ha (h.simple ha) (r0 p)) r0
  · refine single hd two_ne_zero _ (fun p hp => ?_) r0
    have := ram_infty M two_ne_zero hp h.ne (r0 p)
    exact (Nat.Coprime.dvd_mul_left (Nat.coprime_two_left.mpr od)).mp this
  · by_cases hp : x p = OnePoint.infty
    · exact ram_infty_one M two_ne_zero nc h.ne (h2 hp).two_dvd hp
    · exact ram_other M two_ne_zero nc hp fun e => h1 ⟨_, e, (coe_toC hp).symm⟩

/-- Step 2: the genus. -/
theorem genus : IsGenus X ((P.natDegree - 1) / 2) := by
  classical
  obtain ⟨nc, hd, one, inf, other⟩ := stepOne h M
  let R₀ : Finset (OnePoint ℂ) := P.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  let R : Finset (OnePoint ℂ) := if Odd P.natDegree then insert OnePoint.infty R₀ else R₀
  have m0 (q) : q ∈ R₀ ↔ ∃ a : ℂ, P.eval a = 0 ∧ q = a := by
    simp only [R₀, Finset.mem_map, Multiset.mem_toFinset, mem_roots h.ne]
    exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩, fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩⟩
  have c0 : R₀.card = P.natDegree := by rw [Finset.card_map, h.2]
  have ni : OnePoint.infty ∉ R₀ := fun hi => by
    obtain ⟨a, -, e⟩ := (m0 _).mp hi
    exact OnePoint.infty_ne_coe a e
  have s := sum_ram (f := x) (d := 2) (R := R) (fun q hq => by
      by_cases od : Odd P.natDegree
      · rw [show R = _ from ite_eq_left od, Finset.mem_insert] at hq
        rcases hq with rfl | hq
        · exact inf od
        · obtain ⟨a, ha, rfl⟩ := (m0 _).mp hq; exact one a ha
      · rw [show R = _ from ite_eq_right od] at hq
        obtain ⟨a, ha, rfl⟩ := (m0 _).mp hq; exact one a ha) (fun p hp => by
      by_cases od : Odd P.natDegree
      · rw [show R = _ from ite_eq_left od, Finset.mem_insert, not_or] at hp
        exact other p (fun e => hp.2 ((m0 _).mpr e)) fun e => absurd e hp.1
      · rw [show R = _ from ite_eq_right od] at hp
        exact other p (fun e => hp ((m0 _).mpr e)) fun _ => Nat.not_odd_iff_even.mp od)
  obtain ⟨𝒯, e⟩ := from_sphere M.hx nc hd
  have g : 𝒯.χ = 2 - 2 * (((P.natDegree - 1) / 2 : ℕ) : ℤ) := by
    rw [e, s]
    have := h.1
    by_cases od : Odd P.natDegree
    · rw [show R = _ from ite_eq_left od, Finset.card_insert_of_notMem ni, c0]
      obtain ⟨k, hk⟩ := od
      rw [hk, show (2 * k + 1 - 1) / 2 = k by omega]
      push_cast; ring
    · rw [show R = _ from ite_eq_right od, c0]
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp od
      rw [hk, show (k + k - 1) / 2 = k - 1 by omega]
      push_cast [show 1 ≤ k by omega]; ring
  exact ⟨⟨𝒯⟩, fun 𝒯' => (RiemannHurwitzInvariance.invariant 𝒯' 𝒯).trans g⟩

end one

/-! ### Making a model -/

lemma fin_off {f : X → OnePoint ℂ} (hf : Holo f) (nf : ∃ p, f p ≠ OnePoint.infty) :
    {p | f p = OnePoint.infty}.Finite := finite_of_near fun p => by
  by_contra hn
  obtain ⟨q, hq⟩ := nf
  exact hq (congrFun (identity hf (contMDiff_const (c := OnePoint.infty))
    ((not_eventually.mp hn).mono fun _ => not_not.mp)) q)

/-- A meromorphic function is a holomorphic map to the sphere, up to finitely many values. -/
lemma fill' {h : X → ℂ} (hh : Mero h) : ∃ f : X → OnePoint ℂ, Holo f ∧
    (∃ p, f p ≠ OnePoint.infty) ∧ {p | ¬ f p = h p}.Finite ∧ ∀ p, HoloAt h p → f p = h p := by
  obtain ⟨f, hf, nf, near, -, e⟩ := EgSphereTorus.fill hh
  refine ⟨f, hf, nf, ?_, e⟩
  refine ((fin_off hf nf).union (finite_of_near (P := fun p => toC (f p) ≠ h p) fun p =>
    (near p).mono fun q hq hn => hn hq)).subset fun p hp => ?_
  by_contra hn
  rw [mem_union, not_or] at hn
  exact hp (by rw [← coe_toC hn.1]; exact congrArg _ (not_not.mp hn.2))

lemma mk_model {F : ℂ[X][X]} (hx : Holo x) (nx : ∃ p, x p ≠ OnePoint.infty) (hy : Holo y)
    (ny : ∃ p, y p ≠ OnePoint.infty) {A : Set X} (hA : A.Finite)
    (fin : ∀ p ∉ A, x p ≠ OnePoint.infty ∧ y p ≠ OnePoint.infty)
    (eqn : ∀ p ∉ A, F.evalEval (toC (x p)) (toC (y p)) = 0)
    (inj : InjOn (fun p => (toC (x p), toC (y p))) Aᶜ)
    (sur : ({c : ℂ × ℂ | F.evalEval c.1 c.2 = 0} \ (fun p => (toC (x p), toC (y p))) '' Aᶜ).Finite) :
    Model F x y := by
  refine ⟨hx, nx, hy, ny, fun p h1 h2 => ?_, A, _, hA, sur, fin, fun p hp => ⟨eqn p hp, ?_⟩, inj, ?_⟩
  · have c : ContinuousAt (fun q => F.evalEval (toC (x q)) (toC (y q))) p :=
      ContinuousAt.comp (g := fun c : ℂ × ℂ => F.evalEval c.1 c.2)
        (f := fun q => (toC (x q), toC (y q))) (AlgebraicCover.curve_cont F).continuousAt
        ((zeroPart (hx p) h1).continuousAt.prodMk (zeroPart (hy p) h2).continuousAt)
    have := punctured p
    refine tendsto_nhds_unique (l := 𝓝[≠] p) (c.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)
    exact (off_finite hA p).mono fun q hq => (eqn q hq).symm
  · exact fun h => h.2 ⟨p, hp, rfl⟩
  · rintro c ⟨hc, hn⟩
    by_contra h
    exact hn ⟨hc, h⟩

end
end Arche.Lessons.RiemannSurfaces.HyperellipticGenus
