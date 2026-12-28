import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Tent

def start (N i : ℕ) := 2*i-N + (N-2*i)

def atIndex (L : List ℕ) (i : ℕ) := (L[i]?).getD 0

def row (N : ℕ) : ℕ → List ℕ
  | 0 => (List.range N).map (fun i => N + start N i)
  | t+1 =>
    let l := row N t
    (List.range N).map fun i =>
      4 * atIndex l i + atIndex l ((i + (N-1)) % N) +
        (2 * N * 6^t - atIndex l ((i+1) % N))

def error (N i : ℕ) :=
  let v := atIndex (row N N) i
  let w := N * 6^N + 4^N * start N ((i+N/2)%N)
  v-w + (w-v)

def peak (N : ℕ) := ((List.range N).map (error N)).foldl Nat.max 0

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
example : 2 * peak 20 * 100 < 69 * 20 * 4^20 := by decide +kernel
example : 2 * peak 100 < 350 * 100 * 4^100 := by decide +kernel

end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Tent
