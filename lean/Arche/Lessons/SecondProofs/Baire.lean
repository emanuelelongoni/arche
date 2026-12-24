import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic
namespace Arche.Lessons.SecondProofs.Baire
open Set

variable {X : Type*} [TopologicalSpace X]

/-- Every point has a compact neighbourhood: a compact set that contains an open set containing
the point. -/
def LocallyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ K O : Set X, IsCompact K ∧ IsOpen O ∧ x ∈ O ∧ O ⊆ K

/-- Step 1. Small neighbourhoods. -/
lemma step1 [T2Space X] (H : LocallyCompact X) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ U := by
  obtain ⟨K, O₀, hK, hO₀, hxO₀, hOK⟩ := H x
  let W := U ∩ interior K
  have oW : IsOpen W := hU.inter isOpen_interior
  have xW : x ∈ W := ⟨hx, mem_interior.mpr ⟨O₀, hOK, hO₀, hxO₀⟩⟩
  have cK : IsClosed K := hK.isClosed
  have cKW : IsCompact (K \ W) := hK.diff oW
  obtain ⟨O, O', hO, hO', xO, KO, dis⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := x)) cKW (disjoint_singleton_left.mpr fun h => h.2 xW)
  have VK : closure (O ∩ W) ⊆ K :=
    closure_minimal (fun y hy => interior_subset hy.2.2) cK
  have VO : closure (O ∩ W) ⊆ O'ᶜ :=
    closure_minimal (fun y hy h => disjoint_left.mp dis hy.1 h) hO'.isClosed_compl
  refine ⟨O ∩ W, hO.inter oW, ⟨xO rfl, xW⟩, hK.of_isClosed_subset isClosed_closure VK, ?_⟩
  intro y hy
  by_contra no
  exact VO hy (KO ⟨VK hy, fun h => no h.1⟩)

/-- Step 2. A nested sequence. Here `V 0 = U`, and `V (n+1)` is the set `V_{n+1}` of the text,
while `D n` is its `D_{n+1}`. -/
lemma step2 [T2Space X] (H : LocallyCompact X) {D : ℕ → Set X} (oD : ∀ n, IsOpen (D n))
    (dD : ∀ n, Dense (D n)) {U : Set X} (hU : IsOpen U) (ne : U.Nonempty) :
    ∃ V : ℕ → Set X, V 0 = U ∧ (∀ n, IsOpen (V n) ∧ (V n).Nonempty) ∧
      ∀ n, IsCompact (closure (V (n + 1))) ∧ closure (V (n + 1)) ⊆ V n ∩ D n := by
  have next : ∀ (n : ℕ) (V : {V : Set X // IsOpen V ∧ V.Nonempty}),
      ∃ W : {V : Set X // IsOpen V ∧ V.Nonempty},
        IsCompact (closure W.1) ∧ closure W.1 ⊆ V.1 ∩ D n := by
    rintro n ⟨V, oV, nV⟩
    obtain ⟨x, hx⟩ := (dD n).inter_open_nonempty V oV nV
    obtain ⟨W, oW, xW, cW, sW⟩ := step1 H (oV.inter (oD n)) hx
    exact ⟨⟨W, oW, x, xW⟩, cW, sW⟩
  choose g hg using next
  let V : ℕ → {V : Set X // IsOpen V ∧ V.Nonempty} := fun n => Nat.rec ⟨U, hU, ne⟩ g n
  exact ⟨fun n => (V n).1, rfl, fun n => (V n).2, fun n => hg n (V n)⟩

/-- Step 3. The intersection meets every nonempty open set. -/
lemma step3 [T2Space X] (H : LocallyCompact X) {D : ℕ → Set X} (oD : ∀ n, IsOpen (D n))
    (dD : ∀ n, Dense (D n)) {U : Set X} (hU : IsOpen U) (ne : U.Nonempty) :
    (U ∩ ⋂ n, D n).Nonempty := by
  obtain ⟨V, V0, hV, hc⟩ := step2 H oD dD hU ne
  have down : ∀ n, closure (V (n + 1 + 1)) ⊆ closure (V (n + 1)) := fun n =>
    ((hc (n + 1)).2.trans inter_subset_left).trans subset_closure
  have anti : Antitone fun n => closure (V (n + 1)) := antitone_nat_of_succ_le down
  have common : ∃ x, ∀ n, x ∈ closure (V (n + 1)) := by
    by_contra! none
    -- The complements cover the first closure, and finitely many are enough.
    obtain ⟨t, ht⟩ := (hc 0).1.elim_finite_subcover (fun n => (closure (V (n + 1)))ᶜ)
      (fun n => isClosed_closure.isOpen_compl)
      (fun x _ => mem_iUnion.mpr (none x))
    -- The smallest of the corresponding sets would be empty.
    obtain ⟨x, hx⟩ := (hV (t.sup id + 1)).2
    have hx' := subset_closure hx
    obtain ⟨n, hn, h⟩ := mem_iUnion₂.mp (ht (anti (Nat.zero_le _) hx'))
    exact h (anti (Finset.le_sup (f := id) hn) hx')
  obtain ⟨x, hx⟩ := common
  exact ⟨x, V0 ▸ ((hc 0).2 (hx 0)).1, mem_iInter.mpr fun n => ((hc n).2 (hx n)).2⟩

/-- top.second-proofs.baire.proof. In a Hausdorff space in which every point has a compact
neighbourhood countably many open dense sets have a dense intersection, and if the space is not
empty, it is not a union of countably many closed sets without interior points. -/
theorem baire [T2Space X] (H : LocallyCompact X) :
    (∀ D : ℕ → Set X, (∀ n, IsOpen (D n)) → (∀ n, Dense (D n)) → Dense (⋂ n, D n)) ∧
    (Nonempty X → ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → (∀ n, interior (F n) = ∅) →
      ⋃ n, F n ≠ univ) := by
  refine ⟨fun D oD dD => dense_iff_inter_open.mpr fun U hU ne => step3 H oD dD hU ne, ?_⟩
  -- Step 4.
  intro ne F cF iF all
  obtain ⟨x, -, hx⟩ := step3 H (D := fun n => (F n)ᶜ) (fun n => (cF n).isOpen_compl)
    (fun n => interior_eq_empty_iff_dense_compl.mp (iF n)) isOpen_univ univ_nonempty
  obtain ⟨n, hn⟩ := mem_iUnion.mp (all ▸ mem_univ x)
  exact mem_iInter.mp hx n hn

end Arche.Lessons.SecondProofs.Baire
