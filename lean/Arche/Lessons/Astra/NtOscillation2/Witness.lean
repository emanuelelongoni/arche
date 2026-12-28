import Arche.Lessons.Astra.NtOscillation2.PV
import Arche.Lessons.Astra.NtOscillation2.Transfer
import Arche.Lessons.Astra.NtOscillation2.FiniteTable
namespace Arche.Lessons.Astra.NtOscillation2.Witness
noncomputable section
open Transfer Filter Topology
def li (x : ℝ) := limUnder (𝓝[>] (0:ℝ)) (fun e => PV.cut e x)

theorem normalization : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    Tendsto (fun e => PV.cut e x) (𝓝[>] 0) (𝓝 (li x)) ∧ li x = C + offset x := by
  obtain ⟨C,h⟩ := PV.shift
  refine ⟨C,fun x hx => ?_⟩
  have he : li x = C + offset x := (h x hx).limUnder_eq
  rw [he]
  exact ⟨h x hx,rfl⟩

theorem fromLittlewood (hl : ∀ B : ℝ, (∃ᶠ x in atTop, B < error x) ∧
    (∃ᶠ x in atTop, error x < B)) :
    (¬ ∀ x : ℝ, 2 ≤ x → count x < li x) ∧
    ∀ X : ℝ, (∃ x ≥ max 2 X, li x < count x) ∧
      (∃ x ≥ max 2 X, count x < li x) := by
  obtain ⟨C,h⟩ := normalization
  suffices ∀ X : ℝ, (∃ x ≥ max 2 X, li x < count x) ∧
      (∃ x ≥ max 2 X, count x < li x) by
    refine ⟨fun hf => ?_,this⟩
    obtain ⟨x,hx,hg⟩ := (this 2).1
    exact hg.not_ge (hf x ((le_max_left _ _).trans hx)).le
  intro X
  obtain ⟨⟨x,hx,ha⟩,y,hy,hb⟩ := signs hl C X
  exact ⟨⟨x,hx,by rwa [(h x ((le_max_left _ _).trans hx)).2]⟩,
    y,hy,by rwa [(h y ((le_max_left _ _).trans hy)).2]⟩

theorem fromPrimeChecks (ht : ∀ p : ℕ, Nat.Prime p → p ≤ 10^7 → count p < li p)
    (x : ℝ) (hx : 2 ≤ x) (hx' : x ≤ 10^7) : count x < li x := by
  obtain ⟨C,h⟩ := normalization
  rw [(h x hx).2]
  apply FiniteTable.reduce C _ x hx hx'
  intro p hp hle
  have he := ht p hp hle
  rw [(h _ (by exact_mod_cast hp.two_le)).2, count, Nat.floor_natCast] at he
  exact he
end
end Arche.Lessons.Astra.NtOscillation2.Witness
