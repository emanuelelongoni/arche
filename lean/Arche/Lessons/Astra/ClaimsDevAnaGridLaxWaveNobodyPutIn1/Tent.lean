import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Tent

def start (N i : ℕ) := 2*i-N + (N-2*i)

def force (i : ℕ) (f : ℕ → ℕ) : ℕ :=
  match i with
  | 0 => f 0
  | j+1 => f (j+1)

def row (N : ℕ) : ℕ → ℕ → ℕ
  | 0, i => N + start N i
  | t+1, i => force i fun j =>
      4 * row N t j + row N t ((j + (N-1)) % N) +
        (2 * N * 6^t - row N t ((j+1) % N))

def error (N i : ℕ) :=
  let v := row N N i
  let w := N * 6^N + 4^N * start N ((i+N/2)%N)
  v-w + (w-v)

def peak (N : ℕ) := ((List.range N).map (error N)).foldr max 0

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
example : 2 * peak 20 * 100 < 69 * 20 * 4^20 := by decide +kernel
example : 2 * peak 100 < 350 * 100 * 4^100 := by decide +kernel

end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Tent
