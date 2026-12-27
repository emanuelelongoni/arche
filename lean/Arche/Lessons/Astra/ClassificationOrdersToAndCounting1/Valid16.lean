import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Sixteen
import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.TableValid

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Sixteen
open Shared

set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem checked_0 : Tables.check 16 (table 0) = true := by decide +kernel
theorem checked_1 : Tables.check 16 (table 1) = true := by decide +kernel
theorem checked_2 : Tables.check 16 (table 2) = true := by decide +kernel
theorem checked_3 : Tables.check 16 (table 3) = true := by decide +kernel
theorem checked_4 : Tables.check 16 (table 4) = true := by decide +kernel
theorem checked_5 : Tables.check 16 (table 5) = true := by decide +kernel
theorem checked_6 : Tables.check 16 (table 6) = true := by decide +kernel
theorem checked_7 : Tables.check 16 (table 7) = true := by decide +kernel
theorem checked_8 : Tables.check 16 (table 8) = true := by decide +kernel
theorem checked_9 : Tables.check 16 (table 9) = true := by decide +kernel
theorem checked_10 : Tables.check 16 (table 10) = true := by decide +kernel
theorem checked_11 : Tables.check 16 (table 11) = true := by decide +kernel
theorem checked_12 : Tables.check 16 (table 12) = true := by decide +kernel
theorem checked_13 : Tables.check 16 (table 13) = true := by decide +kernel

theorem valid (i : ℕ) (h : i < 14) :
    ∃ M : Model 16, ∃ e : M.carrier ≃ Fin 16,
      ∀ a b, (e (a*b)).val = Tables.op 16 (table i) (e a).val (e b).val := by
  apply Tables.model _ _ (by decide)
  interval_cases i
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Sixteen
