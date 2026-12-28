import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.AnaPiecesComputation4.Boundary
set_option maxHeartbeats 1500000

def X (t : ℝ) := 1 - 6*t + t^2
def Y (t : ℝ) := 16*t*(1-t)^2
def den (t : ℝ) := (6+X t)^2 + Y t
def polyPart (x y : ℝ) := 9615967 - 11132068*x + 205562*(x^2-y) - 5823*(x^3-3*x*y)
def residual (t : ℝ) :=
  (polyPart (X t) (Y t) - 62500000*t)*den t + 9349594*(6+X t)

-- Positive Bernstein coefficients on the two halves of the edge.
theorem edge (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) :
    |residual t| ≤ 20000 * den t := by
  rw [abs_le]
  constructor
  · rw [neg_le_iff_add_nonneg]
    by_cases h : t ≤ 1/2
    · have ha : 0 ≤ 2*t-0 := by linarith
      have hb : 0 ≤ 1-2*t := by linarith
      have hp : 0 ≤ (1971630080*(2*t-0)^0*(1-2*t)^10 +
          9058284544*(2*t-0)^1*(1-2*t)^9 +
          12707055872*(2*t-0)^2*(1-2*t)^8 +
          3387238912*(2*t-0)^3*(1-2*t)^7 +
          8078088000*(2*t-0)^4*(1-2*t)^6 +
          50663238400*(2*t-0)^5*(1-2*t)^5 +
          87294210400*(2*t-0)^6*(1-2*t)^4 +
          72817541312*(2*t-0)^7*(1-2*t)^3 +
          32852790796*(2*t-0)^8*(1-2*t)^2 +
          7720371804*(2*t-0)^9*(1-2*t)^1 +
          742894001*(2*t-0)^10*(1-2*t)^0) / 1024 := by positivity
      convert hp using 1
      unfold residual polyPart den X Y
      ring
    · have ha : 0 ≤ 2*t-1 := by linarith
      have hb : 0 ≤ 2-2*t := by linarith
      have hp : 0 ≤ (742894001*(2*t-1)^0*(2-2*t)^10 +
          7137508216*(2*t-1)^1*(2-2*t)^9 +
          27607018504*(2*t-1)^2*(2-2*t)^8 +
          54271812608*(2*t-1)^3*(2-2*t)^7 +
          55395192256*(2*t-1)^4*(2-2*t)^6 +
          24671760000*(2*t-1)^5*(2-2*t)^5 +
          1268711872*(2*t-1)^6*(2-2*t)^4 +
          2292601856*(2*t-1)^7*(2-2*t)^3 +
          5288121856*(2*t-1)^8*(2-2*t)^2 +
          1931128832*(2*t-1)^9*(2-2*t)^1 +
          2867200*(2*t-1)^10*(2-2*t)^0) / 1024 := by positivity
      convert hp using 1
      unfold residual polyPart den X Y
      ring
  · rw [← sub_nonneg]
    by_cases h : t ≤ 1/2
    · have ha : 0 ≤ 2*t-0 := by linarith
      have hb : 0 ≤ 1-2*t := by linarith
      have hp : 0 ≤ (35409920*(2*t-0)^0*(1-2*t)^10 +
          9619475456*(2*t-0)^1*(1-2*t)^9 +
          65260304128*(2*t-0)^2*(1-2*t)^8 +
          188817561088*(2*t-0)^3*(1-2*t)^7 +
          301725432000*(2*t-0)^4*(1-2*t)^6 +
          290405561600*(2*t-0)^5*(1-2*t)^5 +
          172369149600*(2*t-0)^6*(1-2*t)^4 +
          62135418688*(2*t-0)^7*(1-2*t)^3 +
          12958409204*(2*t-0)^8*(1-2*t)^2 +
          1449548196*(2*t-0)^9*(1-2*t)^1 +
          78865999*(2*t-0)^10*(1-2*t)^0) / 1024 := by positivity
      convert hp using 1
      unfold residual polyPart den X Y
      ring
    · have ha : 0 ≤ 2*t-1 := by linarith
      have hb : 0 ≤ 2-2*t := by linarith
      have hp : 0 ≤ (78865999*(2*t-1)^0*(2-2*t)^10 +
          127771784*(2*t-1)^1*(2-2*t)^9 +
          1062421496*(2*t-1)^2*(2-2*t)^8 +
          12175547392*(2*t-1)^3*(2-2*t)^7 +
          44708487744*(2*t-1)^4*(2-2*t)^6 +
          77702640000*(2*t-1)^5*(2-2*t)^5 +
          70700568128*(2*t-1)^6*(2-2*t)^4 +
          32072838144*(2*t-1)^7*(2-2*t)^3 +
          5402438144*(2*t-1)^8*(2-2*t)^2 +
          34951168*(2*t-1)^9*(2-2*t)^1 +
          160972800*(2*t-1)^10*(2-2*t)^0) / 1024 := by positivity
      convert hp using 1
      unfold residual polyPart den X Y
      ring
end Arche.Lessons.Astra.AnaPiecesComputation4.Boundary
