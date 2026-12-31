import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Transport
import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Returns
import Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Symmetric

/-! No formula on a disc for a single root of xⁿ − nx + t from degree five on. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Obstruction

open Set Metric Filter Topology Equiv
open scoped unitInterval commutatorElement
open Shared Transport
open Arche.Lessons.MissingAlgebra.Parameters
open Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.Next.N3Radicals.Layers (list_roots mem_base)
open Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Symmetric (asCommutator triple tri)

variable {a : ℂ} {n k : ℕ} {E : Set ℂ} {r : Fin n → ℂ} {u v : Perm (Fin n)}

/-- Inverse labelling compensates for the order of composition of paths:
realising u sends the root labelled u(i) to the root labelled i. -/
def Realises (E : Set ℂ) (a : ℂ) (r : Fin n → ℂ) (k : ℕ) (u : Perm (Fin n)) : Prop :=
  ∃ α ∈ NoFormula.L a k, (∀ t, α t ∈ B n \ E) ∧ ∀ i, Moves n α (r (u i)) (r i)

lemma Realises.commutator (h : Realises E a r k u) (j : Realises E a r k v) :
    Realises E a r (k+1) ⁅u, v⁆ := by
  obtain ⟨α, ha, sa, m⟩ := h
  obtain ⟨β, hb, sb, l⟩ := j
  have ra (s) : α.symm s ∈ B n \ E := sa _
  have rb (s) : β.symm s ∈ B n \ E := sb _
  refine ⟨NoFormula.comm α β, ⟨α, ha, β, hb, rfl⟩,
    trans_mem (trans_mem (trans_mem sa sb) ra) rb, fun i => ?_⟩
  have back (j) : Moves n α.symm (r (u⁻¹ j)) (r j) := by
    have mv := moves_symm id (m (u⁻¹ j))
    simpa using! mv
  have last : Moves n β.symm (r (v⁻¹ i)) (r i) := by
    have mv := moves_symm id (l (v⁻¹ i))
    simpa using! mv
  exact moves_trans id (moves_trans id (moves_trans id (m _) (l _)) (back _)) last

lemma realise_cycle (hn : 5 ≤ n) (hE : E.Countable) (ha : a ∈ B n \ E)
    (inj : Function.Injective r) (roots : ∀ x, (fam n a).IsRoot x ↔ ∃ i, r i = x) (k : ℕ) :
    ∀ u : Perm (Fin n), u.IsThreeCycle → Realises E a r k u := by
  induction k with
  | zero =>
    intro u _
    obtain ⟨α, h, m⟩ := all_moves (by omega) hE ha inj roots u⁻¹
    exact ⟨α, mem_univ _, h, fun i => by simpa using m (u i)⟩
  | succ k ih =>
    intro u hs
    obtain ⟨u, v, hu, hv, rfl⟩ := asCommutator hn hs
    exact (ih u hu).commutator (ih v hv)

/-- Reparametrising to any initial interval lets endpoint uniqueness compare
the two germs at any time. -/
lemma along_eq {γ : I → ℂ} {F G : I → Fn} (c : Continuous γ) (h : Along γ F)
    (k : Along γ G) (e : F 0 =ᶠ[𝓝 (γ 0)] G 0) (t : I) : F t =ᶠ[𝓝 (γ t)] G t := by
  let φ : I → I := fun s => s * t
  have cp : Continuous φ := by unfold φ; fun_prop
  have part {H : I → Fn} (a : Along γ H) : Along (γ ∘ φ) (H ∘ φ) :=
    ⟨fun _ => a.hol _, fun _ => cp.continuousAt.eventually (a.near _)⟩
  have eq := (part h).unique (part k) (c.comp cp) (by simpa [φ] using e)
  simpa [φ] using eq

lemma fixed_root {α : Path a a} {f : Fn} (init : ∀ᶠ z in 𝓝 a, (fam n z).IsRoot (f z))
    (h : Carry α f f) : Moves n α (f a) (f a) := by
  obtain ⟨F, hF, s, t⟩ := h
  have idPath : Along α (fun _ => id) := Along.fixed (fun _ => analyticAt_id)
  have e : (fun z => poly n (F 0 z)) =ᶠ[𝓝 (α 0)] id := by
    rw [α.source]
    filter_upwards [s, init] with z hz hroot
    rw [hz]; exact root.mp hroot
  have eq := along_eq α.continuous (hF.comp (f := poly n) (fun _ => analytic n _)) idPath e
  exact ⟨⟨_, hF.values α.continuous⟩, by simpa using s.eq_of_nhds, by simpa using t.eq_of_nhds,
    fun u => root.mpr (eq u).eq_of_nhds⟩

/-- All the listed choices of signs and any chosen entire functions are
allowed. The contradiction needs just one solution on one open disc. -/
theorem impossible (hn : 5 ≤ n) (Φ : Set Fn) :
    ¬ Solves Φ (fun t x => x ^ n - (n : ℂ) * x + t = 0) := by
  rintro ⟨b, ρ, hρ, f, formula, solves⟩
  obtain ⟨E, hE, N, returns⟩ := Returns.returns isOpen_ball formula
  have h2 : 2 ≤ n := by omega
  obtain ⟨a, avoid, ha⟩ := ((hE.union (bad_finite h2).countable).dense_compl ℝ).exists_mem_open
    (isOpen_ball (x := b) (ε := ρ)) ⟨b, mem_ball_self hρ⟩
  have good : a ∈ B n \ E :=
    ⟨Classical.byContradiction fun h => avoid (.inr h), fun h => avoid (.inl h)⟩
  obtain ⟨r, inj, roots⟩ := list_roots h2 ⟨a, (mem_base h2).mpr good.1⟩
  have init : ∀ᶠ z in 𝓝 a, (fam n z).IsRoot (f z) :=
    (isOpen_ball.eventually_mem ha).mono fun z hz => root_iff.mpr (solves z hz)
  obtain ⟨i, hi⟩ := (roots _).mp init.self_of_nhds
  obtain ⟨j, l, hj, _, _, hl, _, _, hl'⟩ :=
    NoFormula.two_more (by simpa using hn) i i i
  have cyc := triple hj.symm hl.symm hl'.symm
  obtain ⟨p, hp, safe, m⟩ := realise_cycle hn hE good inj roots N (tri i j l) cyc
  have home := returns a ha N le_rfl p hp (fun t => (safe t).2)
  have stay : Moves n p (r i) (r i) := by rw [hi]; exact fixed_root init home
  have back : Moves n p.symm (r i) (r (tri i j l i)) := moves_symm id (m i)
  have eq := inj (moves_unique h2 (γ := p.symm) (fun t => (safe _).1) back (moves_symm id stay))
  apply hj
  simpa [tri, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj.symm hl.symm] using eq

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Obstruction
