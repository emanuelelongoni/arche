import Arche.Lessons.Astra.CombCorridorsHardQuestions4.Split

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions4.Counts

open Census Split

private def tableFour : Adjacency :=
  #[[1, 2, 3],
    [0, 2, 4],
    [0, 1, 5],
    [0, 4, 6],
    [1, 3, 7],
    [2, 6, 8],
    [3, 5, 9],
    [4, 8, 10],
    [5, 7, 11],
    [6, 10, 12],
    [7, 9, 13],
    [8, 12, 14],
    [9, 11, 15],
    [10, 14, 16],
    [11, 13, 17],
    [12, 16, 18],
    [13, 15, 19],
    [14, 18, 20],
    [15, 17, 21],
    [16, 20, 22],
    [17, 19, 23],
    [18, 22, 24],
    [19, 21, 25],
    [20, 24, 26],
    [21, 23, 27],
    [22, 26, 27],
    [23, 25, 27],
    [24, 25, 26]]

private theorem table_at_four : table 4 = tableFour := by decide +kernel

private theorem jobs_at_four : jobs tableFour 4 0 268435454 =
    [([1, 2, 5, 6], 6, 268435352),
     ([1, 2, 5, 8], 8, 268435160),
     ([1, 4, 3, 6], 6, 268435364),
     ([1, 4, 7, 8], 8, 268435052),
     ([1, 4, 7, 10], 10, 268434284),
     ([2, 1, 4, 3], 3, 268435424),
     ([2, 1, 4, 7], 7, 268435304),
     ([2, 5, 6, 3], 3, 268435346),
     ([2, 5, 6, 9], 9, 268434842),
     ([2, 5, 8, 7], 7, 268435034),
     ([2, 5, 8, 11], 11, 268433114),
     ([3, 4, 1, 2], 2, 268435424),
     ([3, 4, 7, 8], 8, 268435046),
     ([3, 4, 7, 10], 10, 268434278),
     ([3, 6, 5, 2], 2, 268435346),
     ([3, 6, 5, 8], 8, 268435094),
     ([3, 6, 9, 10], 10, 268433846),
     ([3, 6, 9, 12], 12, 268430774)] := by decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem branch_0 : finishJob tableFour (some 0) 23 ([1, 2, 5, 6], 6, 268435352) =
    [[1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22, 25, 26, 27, 24, 23, 20, 19, 16, 15, 12, 11, 8, 7, 4, 3]] := by decide +kernel

private theorem branch_1 : finishJob tableFour (some 0) 23 ([1, 2, 5, 8], 8, 268435160) =
    [] := by decide +kernel

private theorem branch_2 : finishJob tableFour (some 0) 23 ([1, 4, 3, 6], 6, 268435364) =
    [[1, 4, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 27, 26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2]] := by decide +kernel

private theorem branch_3 : finishJob tableFour (some 0) 23 ([1, 4, 7, 8], 8, 268435052) =
    [] := by decide +kernel

private theorem branch_4 : finishJob tableFour (some 0) 23 ([1, 4, 7, 10], 10, 268434284) =
    [] := by decide +kernel

private theorem branch_5 : finishJob tableFour (some 0) 23 ([2, 1, 4, 3], 3, 268435424) =
    [] := by decide +kernel

private theorem branch_6 : finishJob tableFour (some 0) 23 ([2, 1, 4, 7], 7, 268435304) =
    [[2, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 26, 25, 27, 24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 6, 3]] := by decide +kernel

private theorem branch_7 : finishJob tableFour (some 0) 23 ([2, 5, 6, 3], 3, 268435346) =
    [] := by decide +kernel

private theorem branch_8 : finishJob tableFour (some 0) 23 ([2, 5, 6, 9], 9, 268434842) =
    [] := by decide +kernel

private theorem branch_9 : finishJob tableFour (some 0) 23 ([2, 5, 8, 7], 7, 268435034) =
    [[2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 27, 25, 22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 4, 1]] := by decide +kernel

private theorem branch_10 : finishJob tableFour (some 0) 23 ([2, 5, 8, 11], 11, 268433114) =
    [] := by decide +kernel

private theorem branch_11 : finishJob tableFour (some 0) 23 ([3, 4, 1, 2], 2, 268435424) =
    [] := by decide +kernel

private theorem branch_12 : finishJob tableFour (some 0) 23 ([3, 4, 7, 8], 8, 268435046) =
    [[3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 24, 27, 26, 25, 22, 21, 18, 17, 14, 13, 10, 9, 6, 5, 2, 1]] := by decide +kernel

private theorem branch_13 : finishJob tableFour (some 0) 23 ([3, 4, 7, 10], 10, 268434278) =
    [] := by decide +kernel

private theorem branch_14 : finishJob tableFour (some 0) 23 ([3, 6, 5, 2], 2, 268435346) =
    [] := by decide +kernel

private theorem branch_15 : finishJob tableFour (some 0) 23 ([3, 6, 5, 8], 8, 268435094) =
    [[3, 6, 5, 8, 11, 14, 13, 16, 19, 22, 21, 24, 27, 25, 26, 23, 20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 2]] := by decide +kernel

private theorem branch_16 : finishJob tableFour (some 0) 23 ([3, 6, 9, 10], 10, 268433846) =
    [] := by decide +kernel

private theorem branch_17 : finishJob tableFour (some 0) 23 ([3, 6, 9, 12], 12, 268430774) =
    [] := by decide +kernel

private theorem words_at_four : closedWords 4 =
    [[0, 1, 2, 5, 6, 9, 10, 13, 14, 17, 18, 21, 22, 25, 26, 27, 24, 23, 20, 19, 16, 15, 12, 11, 8, 7, 4, 3],
     [0, 1, 4, 3, 6, 9, 12, 11, 14, 17, 20, 19, 22, 25, 27, 26, 23, 24, 21, 18, 15, 16, 13, 10, 7, 8, 5, 2],
     [0, 2, 1, 4, 7, 10, 9, 12, 15, 18, 17, 20, 23, 26, 25, 27, 24, 21, 22, 19, 16, 13, 14, 11, 8, 5, 6, 3],
     [0, 2, 5, 8, 7, 10, 13, 16, 15, 18, 21, 24, 23, 26, 27, 25, 22, 19, 20, 17, 14, 11, 12, 9, 6, 3, 4, 1],
     [0, 3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 23, 24, 27, 26, 25, 22, 21, 18, 17, 14, 13, 10, 9, 6, 5, 2, 1],
     [0, 3, 6, 5, 8, 11, 14, 13, 16, 19, 22, 21, 24, 27, 25, 26, 23, 20, 17, 18, 15, 12, 9, 10, 7, 4, 1, 2]] := by
  change (suffixes (table 4) (some 0) (4 + 23) 0 268435454).map (0 :: ·) = _
  rw [table_at_four, split, jobs_at_four]
  simp only [List.flatMap_cons, List.flatMap_nil, branch_0, branch_1, branch_2, branch_3, branch_4, branch_5, branch_6, branch_7, branch_8, branch_9, branch_10, branch_11, branch_12, branch_13, branch_14, branch_15, branch_16, branch_17]
  rfl

theorem counts : ∀ n : Fin 5, (cycleEdges n.val).length = 3 := by
  intro n
  fin_cases n
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · change (cycleEdges 4).length = 3
    rw [cycleEdges, words_at_four]
    decide +kernel

end Arche.Lessons.Astra.CombCorridorsHardQuestions4.Counts
