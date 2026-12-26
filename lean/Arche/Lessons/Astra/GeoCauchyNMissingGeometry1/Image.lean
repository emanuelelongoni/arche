import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Complete
import Arche.Lessons.GeoCauchy.FourChanges

open Set NormedSpace InnerProductGeometry
open scoped RealInnerProductSpace
namespace Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Image

open Arche.Lessons.GeoCauchy Arche.Lessons.GeoCauchy.Shared Arche.Lessons.GeoCauchy.Polygon
open Arche.Lessons.Polytopes.Shared
open Arche.Lessons.Astra.GeoCauchySecondLaneTwo1 Opening Link
noncomputable section

variable {P Q : Set E} {x : Vert P}

private def Supported (n : ℕ) (b : ℕ → E) : Prop :=
  ∀ i < n, ∃ s : ℝ, ∀ j < n, j ≠ i → j ≠ nxt n i → 0 < s * det (b i) (b (nxt n i)) (b j)

/-- Two successive supporting planes must agree in orientation because both see
the same consecutive triple, up to a cyclic permutation. -/
private lemma orient {n : ℕ} {b : ℕ → E} (hn : 3 ≤ n) (supp : Supported n b)
    (first : ∀ j < n, j ≠ 0 → j ≠ nxt n 0 → 0 < det (b 0) (b (nxt n 0)) (b j)) :
    LeftOfSides n b := by
  intro i
  induction i with
  | zero => exact fun _ => first
  | succ i ih =>
    intro hi j hj ne ne'
    have hnxt : nxt n i = i+1 := by unfold nxt; split <;> omega
    have notPrev : i ≠ nxt n (i+1) := by unfold nxt; split <;> omega
    have lt : nxt n (i+1) < n := by unfold nxt; split <;> omega
    have prev := ih (by omega) _ lt (Ne.symm notPrev)
      (by rw [hnxt]; unfold nxt; split <;> omega)
    rw [hnxt,det_cycle] at prev
    obtain ⟨s,out⟩ := supp _ hi
    have sp := pos_of_mul_pos_left (out i (by omega) (by omega) notPrev) prev.le
    exact pos_of_mul_pos_right (out j hj ne ne') sp.le

private lemma neg_det (a b c : E) : det (-a) (-b) (-c) = -det a b c := by
  simp [det_eq]
  ring

private lemma neg_ang (a b c : E) : ang (-a) (-b) (-c) = ang a b c := by
  have neg_proj (u v : E) : proj (-u) (-v) = -proj u v := by
    simp [proj]; abel
  simp only [ang,neg_proj,angle_neg_neg]

private lemma polygon {n : ℕ} {b : ℕ → E} (hn : 3 ≤ n) (supp : Supported n b)
    (unit : ∀ i < n, ‖b i‖ = 1) :
    ∃ c : ℕ → E, Shared.Convex n c ∧
      (∀ i, dist' (c i) (c (nxt n i)) = dist' (b i) (b (nxt n i))) ∧
      (∀ i, corner n c i = corner n b i) := by
  obtain ⟨s,out⟩ := supp 0 (by omega)
  rcases le_total 0 s with h|h
  · exact ⟨b,neighbours hn unit (orient hn supp (fun j hj h1 h2 =>
      pos_of_mul_pos_right (out j hj h1 h2) h)), fun _ => rfl,fun _ => rfl⟩
  have inv : Supported n (fun i => -b i) := by
    intro i hi
    obtain ⟨r,hr⟩ := supp i hi
    refine ⟨-r,fun j hj h1 h2 => ?_⟩
    rw [neg_det,neg_mul_neg]
    exact hr j hj h1 h2
  refine ⟨fun i => -b i, neighbours hn (fun i hi => by rw [norm_neg,unit i hi])
    (orient hn inv ?_),fun _ => angle_neg_neg _ _,fun _ => neg_ang _ _ _⟩
  intro j hj h1 h2
  apply pos_of_mul_pos_right _ (neg_nonneg.mpr h)
  rw [neg_det,neg_mul_neg]
  exact out j hj h1 h2

private lemma lengths (D : Fan x) (f : Vert P → E) (hf : Preserves f)
    (i : ℕ) (hi : i < D.n) :
    ‖f (D.e i) - f x‖ = ‖(D.e i).val - x.val‖ := by
  obtain ⟨h,hx,he,_⟩ := D.facets i hi
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hf _ _ ⟨_,h,he,hx⟩

private lemma next_lt {n i : ℕ} (hi : i < n) : nxt n i < n := by
  unfold nxt
  split <;> omega

private lemma sides (D : Fan x) (f : Vert P → E) (hf : Preserves f)
    (i : ℕ) (hi : i < D.n) :
    dist' (ray Subtype.val x D.e i) (ray Subtype.val x D.e (nxt D.n i)) =
    angle (ray f x D.e i) (ray f x D.e (nxt D.n i)) := by
  obtain ⟨h,_,he,hj⟩ := D.facets i hi
  have a := lengths D f hf i hi
  have b := lengths D f hf _ (next_lt hi)
  have c := hf (D.e i) (D.e (nxt D.n i)) ⟨_,h,he,hj⟩
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (f x),
    ← sub_sub_sub_cancel_right (D.e i).val (D.e (nxt D.n i)).val x.val] at c
  have z := congrArg (fun t : ℝ => t^2) c
  simp only [norm_sub_sq_real,a,b] at z
  have ip : ⟪f (D.e i) - f x, f (D.e (nxt D.n i)) - f x⟫ =
      ⟪(D.e i).val - x.val, (D.e (nxt D.n i)).val - x.val⟫ := by linarith
  simp only [dist',ray,angle_normalize_left,angle_normalize_right]
  unfold angle
  rw [a,b,ip]


theorem changes {P Q : Set E} (_hp : IsPolytope P) (_dp : dim P = 3)
    (hq : IsPolytope Q) (dq : dim Q = 3) (φ : Vert P ≃ Vert Q)
    (adj : ∀ a b, (edgeGraph P).Adj a b ↔ (edgeGraph Q).Adj (φ a) (φ b))
    (faces : ∀ K, Facet P K → ∃ L, Facet Q L ∧ ∀ v : Vert P, v.val ∈ K ↔ (φ v).val ∈ L)
    (hf : Preserves (fun v => (φ v).val)) {x : Vert P} (D : Fan x)
    (ex : ∃ i < D.n, SignType.sign (dihedral D (fun v => (φ v).val) i - dihedral D Subtype.val i) ≠ 0) :
    4 ≤ FourChanges.changes D.n
      (fun i => SignType.sign (dihedral D (fun v => (φ v).val) i - dihedral D Subtype.val i)) := by
  let f : Vert P → E := fun v => (φ v).val
  let a := ray Subtype.val x D.e
  let b := ray f x D.e
  have hn := D.three
  have nz (i : ℕ) (hi : i < D.n) : (D.e i).val - x.val ≠ 0 :=
    sub_ne_zero.mpr (D.adj i hi).1.symm
  have ca := neighbours hn (fun i hi => norm_normalize_eq_one_iff.mpr (nz i hi)) D.oriented
  have ub (i : ℕ) (hi : i < D.n) : ‖b i‖ = 1 := by
    apply norm_normalize_eq_one_iff.mpr
    rw [← norm_ne_zero_iff, lengths D f hf i hi]
    exact norm_ne_zero_iff.mpr (nz i hi)
  have supp : Supported D.n b := by
    intro i hi
    let k := nxt D.n i
    have hk : k < D.n := next_lt hi
    let e (j : ℕ) (hj : j < D.n) : Nbr (φ x) := ⟨φ (D.e j),(adj _ _).mp (D.adj j hj)⟩
    have ne : e i hi ≠ e k hk := by
      intro eq
      have hh : D.e i = D.e k := φ.injective (congrArg Subtype.val eq)
      have same : a i = a k := by unfold a ray; rw [hh]
      have h : 0 < det (a i) (a k) (a (prv D.n i)) :=
        D.oriented i hi _ (by unfold prv; split <;> omega)
          (by unfold prv; split <;> omega) (by unfold prv nxt; split_ifs <;> omega)
      rw [same] at h
      have h' := det_swap (a k) (a k) (a (prv D.n i))
      linarith
    obtain ⟨fk,hx,he,hk'⟩ := D.facets i hi
    obtain ⟨L,fl,mem⟩ := faces (D.H i) fk
    obtain ⟨_,s,hs⟩ := Support.support hq dq (φ x) _ _ ne fl
      ((mem _).mp hx) ((mem _).mp he) ((mem _).mp hk')
    refine ⟨s,fun j hj h1 h2 => ?_⟩
    exact hs _ (φ (D.e j)).property.1 (fun h => h2 ((D.only i hi j hj ((mem _).mpr h)).resolve_left h1))
  obtain ⟨c,cc,side,angEq⟩ := polygon hn supp ub
  have marks : FourChanges.mark D.n a c =
      (fun i => SignType.sign (dihedral D f i - dihedral D Subtype.val i)) := by
    funext i
    rw [FourChanges.mark,angEq]
    rfl
  change 4 ≤ FourChanges.changes D.n (fun i => SignType.sign (dihedral D f i - dihedral D Subtype.val i))
  rw [← marks]
  apply FourChanges.four_changes D.n a c ca cc
  · intro i hi
    rw [side]
    exact sides D f hf i hi
  · rw [marks]
    exact ex

end
end Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Image
