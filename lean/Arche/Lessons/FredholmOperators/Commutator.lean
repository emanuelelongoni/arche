import Arche.Lessons.FredholmOperators.Atkinson
import Arche.Lessons.FredholmOperators.Trace

noncomputable section
namespace Arche.Lessons.FredholmOperators.Commutator
open Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace of a projection of finite rank is its rank: it is the identity on its image. -/
theorem trace_projection {Q : H →L[ℂ] H} (hQ : IsIdempotentElem Q) (hF : FiniteRank Q) :
    trace Q = Module.finrank ℂ Q.range := by
  have : FiniteDimensional ℂ Q.range := hF
  rw [trace_eq Q Q.range fun x => ⟨x, rfl⟩]
  have e : (Q.toLinearMap.restrict fun x (_ : x ∈ Q.range) => (⟨x, rfl⟩ : Q x ∈ Q.range)) =
      LinearMap.id := by
    refine LinearMap.ext fun y => Subtype.ext ?_
    obtain ⟨y, x, rfl⟩ := y
    exact DFunLike.congr_fun hQ x
  exact (congrArg _ e).trans (LinearMap.trace_id ℂ Q.range)

/-- Step 1: the best inverse. -/
theorem best {T : H →L[ℂ] H} (hT : Fredholm T) : ∃ S₀ : H →L[ℂ] H,
    FiniteRank (1 - S₀ * T) ∧ FiniteRank (1 - T * S₀) ∧
    trace (1 - S₀ * T) - trace (1 - T * S₀) = index T := by
  obtain ⟨S₀, a, b, p, i, r⟩ := Atkinson.parametrix hT
  refine ⟨S₀, a, b, ?_⟩
  have := hT.ker
  have ip : IsIdempotentElem (1 - S₀ * T) := p ▸ T.ker.isIdempotentElem_starProjection
  have rk : (1 - S₀ * T).range = T.ker := by rw [p]; exact T.ker.range_starProjection
  rw [trace_projection ip a, trace_projection i b, r, rk]
  simp [index]

/-- ana.fredholm.commutator.proof. -/
theorem commutator (T S : H →L[ℂ] H) (h : TraceClass (1 - S * T)) (h' : TraceClass (1 - T * S)) :
    Fredholm T ∧ TraceClass (T * S - S * T) ∧
    (index T : ℂ) = trace (1 - S * T) - trace (1 - T * S) ∧
    trace (1 - S * T) - trace (1 - T * S) = trace (T * S - S * T) := by
  have hT : Fredholm T := Atkinson.of_inverses h.isCompact h'.isCompact
  obtain ⟨S₀, a, b, tr⟩ := best hT
  have ta := TraceClass.of_finiteRank a
  have tb := TraceClass.of_finiteRank b
  -- Step 2
  let D := S - S₀
  have hDT : TraceClass (D * T) := by
    have e : D * T = (1 - S₀ * T) - (1 - S * T) := by simp only [D, sub_mul]; abel
    exact e ▸ ta.sub h
  have hD : TraceClass D := by
    have e : D = D * T * S₀ + D * (1 - T * S₀) := by
      rw [mul_sub, mul_one, mul_assoc]; abel
    rw [e]
    exact (hDT.mul_right S₀).add (tb.mul_left D)
  -- Step 3
  have e : 1 - S * T = (1 - S₀ * T) - D * T := by simp only [D, sub_mul]; abel
  have e' : 1 - T * S = (1 - T * S₀) - T * D := by simp only [D, mul_sub]; abel
  have c : T * S - S * T = (1 - S * T) - (1 - T * S) := by abel
  refine ⟨hT, c ▸ h.sub h', ?_, by rw [c, trace_sub h h']⟩
  rw [e, e', trace_sub ta hDT, trace_sub tb (hD.mul_left T), trace_comm' hD T, ← tr]
  ring

end Arche.Lessons.FredholmOperators.Commutator

