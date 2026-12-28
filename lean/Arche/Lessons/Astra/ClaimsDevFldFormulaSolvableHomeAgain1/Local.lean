import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Formula

/-! Local formulas. Restricting the domain, padding the depth bound and
combining two formulas do not add any choice of branch. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Local

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Lines (good)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Germs (sheet_exists power)
open Set Filter Topology Metric Complex

variable {x v : ℂ} {f g P : ℂ → ℂ} {D S : Set ℂ} {n m : ℕ}

lemma restrict (h : Line D n f) (s : S ⊆ D) : Line S n f := by
  induction h with
  | num => exact .num _
  | var => exact .var
  | add _ _ u v => exact .add u v
  | sub _ _ u v => exact .sub u v
  | mul _ _ u v => exact .mul u v
  | div _ _ e u v => exact .div u v fun z hz => e z (s hz)
  | entire _ e u => exact .entire u e
  | root m hm _ a e u => exact .root m hm u (a.mono s) fun z hz => e z (s hz)
  | log _ a e u => exact .log u (a.mono s) fun z hz => e z (s hz)
  | integral _ e u => exact .integral u fun z hz => e z (s hz)
  | eq _ e u => exact .eq u (e.mono s)
  | up _ u => exact .up u

lemma pad (h : Line D n f) (le : n ≤ m) : Line D m f :=
  Nat.le_induction h (fun _ _ g => Line.up g) m le

def Here (x : ℂ) (f : ℂ → ℂ) := ∃ D ∈ 𝓝 x, ∃ n, Line D n f

lemma Here.ball (hf : Here x f) :
    ∃ r > 0, ∃ n, Line (Metric.ball x r) n f := by
  obtain ⟨D, hd, n, h⟩ := hf
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.mp hd
  exact ⟨r, hr, n, restrict h s⟩

lemma Here.an (hf : Here x f) : AnalyticAt ℂ f x := by
  obtain ⟨r, hr, n, h⟩ := hf.ball
  have hx := mem_ball_self (x := x) hr
  exact (good isOpen_ball (convex_ball _ _) ⟨x,hx⟩ h).1 _ hx

lemma Here.num (z : ℂ) : Here x (fun _ => z) := ⟨univ, univ_mem, 0, .num z⟩
lemma Here.var : Here x id := ⟨univ, univ_mem, 0, .var⟩

lemma Here.entire (hf : Here x f) (hp : Differentiable ℂ P) : Here x (P ∘ f) := by
  obtain ⟨D, hd, n, h⟩ := hf
  exact ⟨D, hd, n, .entire h hp⟩

lemma Here.both (hf : Here x f) (hg : Here x g) :
    ∃ D ∈ 𝓝 x, ∃ n, Line D n f ∧ Line D n g := by
  obtain ⟨D, hd, n, h⟩ := hf
  obtain ⟨S, hs, m, k⟩ := hg
  exact ⟨D ∩ S, inter_mem hd hs, max n m, pad (restrict h inter_subset_left) (le_max_left _ _),
    pad (restrict k inter_subset_right) (le_max_right _ _)⟩

lemma Here.add (hf : Here x f) (hg : Here x g) : Here x (fun z => f z + g z) := by
  obtain ⟨D, hd, n, u, v⟩ := hf.both hg
  exact ⟨D, hd, n, u.add v⟩

lemma Here.sub (hf : Here x f) (hg : Here x g) : Here x (fun z => f z - g z) := by
  obtain ⟨D, hd, n, u, v⟩ := hf.both hg
  exact ⟨D, hd, n, u.sub v⟩

lemma Here.mul (hf : Here x f) (hg : Here x g) : Here x (fun z => f z * g z) := by
  obtain ⟨D, hd, n, u, v⟩ := hf.both hg
  exact ⟨D, hd, n, u.mul v⟩

lemma Here.div (hf : Here x f) (hg : Here x g) (hn : g x ≠ 0) : Here x (fun z => f z / g z) := by
  obtain ⟨D, hd, n, u, v⟩ := hf.both hg
  have h : {z | g z ≠ 0} ∈ 𝓝 x := hg.an.continuousAt.eventually_ne hn
  exact ⟨D ∩ {z | g z ≠ 0}, inter_mem hd h, n, .div (restrict u inter_subset_left)
    (restrict v inter_subset_left) (fun _ hz => hz.2)⟩

lemma Here.sheet (hf : Here x f) (s : Sheet P f x v g)
    (step : ∀ {D n}, Line D n f → AnalyticOnNhd ℂ g D →
      (∀ z ∈ D, P (g z) = f z) → Line D (n+1) g) : Here x g := by
  obtain ⟨D, hd, n, h⟩ := hf
  let S := {z | AnalyticAt ℂ g z ∧ P (g z) = f z}
  have hs : S ∈ 𝓝 x := s.1.eventually_analyticAt.and s.2.2
  exact ⟨D ∩ S, inter_mem hd hs, n+1, step (restrict h inter_subset_left)
    (fun _ hz => hz.2.1) (fun _ hz => hz.2.2)⟩

lemma Here.root (hf : Here x f) (hm : 0 < m) (hn : f x ≠ 0) :
    ∃ g, Here x g ∧ (∀ᶠ z in 𝓝 x, g z ^ m = f z) := by
  obtain ⟨v, e⟩ := IsAlgClosed.exists_pow_nat_eq (f x) hm
  obtain ⟨g, hg⟩ := sheet_exists (power hm) hf.an e hn
  exact ⟨g, hf.sheet hg (.root m hm ·), hg.2.2⟩

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Local
