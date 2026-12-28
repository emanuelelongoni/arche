import Arche.Lessons.Astra.ClaimsGluingSpaces1.Joined
import Arche.Lessons.Astra.ClaimsGluingSpaces1.Connected
namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Frame
noncomputable section
open Set Topology Metric Rods Sheets Joints

abbrev Parts := (Bool × Base) ⊕ (Bool × Ann)

/-- Join the two punctured tori at the outer rim by identity.
At each smaller hole attach opposite ends of a cylinder by opposite radii. -/
def joinEnds (p : Bool × Base) (q : Bool × Ann) :=
  p.2.val = inner q.1 ((q.2.2.val : ℂ) * q.2.1) ∧ endAt p.1 q.2

def stitch : Parts → Parts → Prop
  | .inl p, .inl r => p.2 = r.2 ∧ (p.1 = r.1 ∨ ‖gap p.2.val‖ = 2)
  | .inl p, .inr q => joinEnds p q
  | .inr q, .inl p => joinEnds p q
  | .inr q, .inr s => q = s

def place : Parts → Shape :=
  Sum.elim (fun p => sheet p.1 p.2) (fun q => cylinder q.1 q.2)

lemma precise (x y : Parts) : stitch x y ↔ place x = place y := by
  cases x with
  | inl p =>
    cases y with
    | inl r => exact (seam _ _ _ _).symm
    | inr q => simpa only [stitch,joinEnds,place,Sum.elim_inl,Sum.elim_inr,arrow,Tube.total_tube]
        using (attach q.1 p.1 p.2 q.2).symm
  | inr q =>
    cases y with
    | inl p =>
      rw [eq_comm]
      simpa only [stitch,joinEnds,place,Sum.elim_inl,Sum.elim_inr,arrow,Tube.total_tube]
        using (attach q.1 p.1 p.2 q.2).symm
    | inr s =>
      change q = s ↔ cylinder q.1 q.2 = cylinder s.1 s.2
      constructor
      · rintro rfl; rfl
      · intro e
        exact Prod.ext (separate _ _ _ _ e)
          (Tube.inj (congrArg (fun t : Shape => t.val.2) e))

abbrev seams : Setoid Parts where
  r := stitch
  iseqv := by
    constructor
    · intro x; rw [precise]
    · intro x y h; exact (precise y x).mpr ((precise _ _).mp h).symm
    · intro x y z h k
      exact (precise x z).mpr (((precise _ _).mp h).trans ((precise _ _).mp k))

lemma continuous_place : Continuous place := by
  apply Continuous.sumElim
  · apply continuous_prod_of_discrete_left.mpr
    exact fun b => (emb b).continuous
  · apply continuous_prod_of_discrete_left.mpr
    exact fun a => (cyl_emb a).continuous

theorem certificate :
    ConnectedSpace Shape ∧ Nonempty (Quotient seams ≃ₜ Shape) ∧
    IsClosedEmbedding Handles.diskMap ∧
    Handles.chart '' ball 0 (Real.sqrt 3) = {p | 2 < ‖gap p‖} ∧
    Handles.chart '' sphere 0 (Real.sqrt 3) = {p | ‖gap p‖ = 2} ∧
    (∀ a, IsClosedEmbedding (disk a)) ∧
    Disjoint (range (disk true)) (range (disk false)) ∧
    (⋃ a, inner a '' ball 0 (1/2)) = {p | ‖gap p‖ < 1/2} ∧
    (∀ a z, ‖z‖ ≤ 1/2 → gap (inner a z) = z) := by
  obtain ⟨d,h,r⟩ := Handles.certificate
  simp only [outer] at h r
  refine ⟨Joined.connected Connected.connected,?_,d,h,r,disk_emb,Connected.apart,cuts,
    fun a _ hz => recover a hz⟩
  let f := Quotient.lift (s := seams) place (fun x y h => (precise x y).mp h)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ e
      exact Quotient.sound ((precise x y).mpr e)
    · intro s
      obtain (⟨b,p,e⟩|⟨a,q,e⟩) := cover s
      · exact ⟨Quotient.mk seams (.inl (b,p)),e⟩
      · exact ⟨Quotient.mk seams (.inr (a,q)),e⟩
  have hf : Continuous (Equiv.ofBijective f bij) := continuous_place.quotient_lift _
  exact ⟨hf.homeoOfEquivCompactToT2⟩
end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Frame
