import Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Cube
namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Chain
open Set
noncomputable section
open Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Cube
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def s0 : List Sticker := []

-- U R D
private def g0_0 : Word := [0]
private def g0_1 : Word := [1]
private def g0_2 : Word := [3]
private def w0 : List Word := [
  [],
  g0_0,
  g0_1,
  g0_0 ++ g0_0,
  g0_1 ++ g0_0,
  g0_1 ++ g0_1,
  g0_0 ++ g0_0 ++ g0_0,
  g0_1 ++ g0_0 ++ g0_0,
  g0_1 ++ g0_0 ++ g0_1,
  g0_1 ++ g0_1 ++ g0_1,
  g0_1 ++ g0_1 ++ g0_2,
  g0_0 ++ g0_0 ++ g0_0 ++ g0_1,
  g0_1 ++ g0_0 ++ g0_0 ++ g0_0,
  g0_1 ++ g0_0 ++ g0_1 ++ g0_0,
  g0_1 ++ g0_0 ++ g0_1 ++ g0_1,
  g0_1 ++ g0_1 ++ g0_2 ++ g0_2,
  g0_0 ++ g0_0 ++ g0_0 ++ g0_1 ++ g0_1,
  g0_0 ++ g0_0 ++ g0_0 ++ g0_1 ++ g0_2,
  g0_1 ++ g0_0 ++ g0_1 ++ g0_0 ++ g0_0,
  g0_1 ++ g0_0 ++ g0_1 ++ g0_1 ++ g0_1,
  g0_1 ++ g0_0 ++ g0_1 ++ g0_1 ++ g0_2,
  g0_0 ++ g0_0 ++ g0_0 ++ g0_1 ++ g0_2 ++ g0_2,
  g0_1 ++ g0_0 ++ g0_1 ++ g0_0 ++ g0_0 ++ g0_0,
  g0_1 ++ g0_0 ++ g0_1 ++ g0_1 ++ g0_2 ++ g0_2]
def s1 : List Sticker := .inl (0,0) :: s0
theorem l0 : 24 * Nat.card (F s1) ≤ Nat.card (F s0) :=
  lower s0 (.inl (0,0)) w0 (by decide +kernel) (by decide +kernel)

-- D L B
private def g1_0 : Word := [3]
private def g1_1 : Word := [4]
private def g1_2 : Word := [5]
private def w1 : List Word := [
  [],
  g1_1,
  g1_1 ++ g1_0,
  g1_1 ++ g1_1,
  g1_1 ++ g1_0 ++ g1_0,
  g1_1 ++ g1_1 ++ g1_0,
  g1_1 ++ g1_1 ++ g1_1,
  g1_1 ++ g1_1 ++ g1_2,
  g1_1 ++ g1_0 ++ g1_0 ++ g1_0,
  g1_1 ++ g1_0 ++ g1_0 ++ g1_2,
  g1_1 ++ g1_1 ++ g1_0 ++ g1_0,
  g1_1 ++ g1_1 ++ g1_0 ++ g1_1,
  g1_1 ++ g1_1 ++ g1_2 ++ g1_2,
  g1_1 ++ g1_0 ++ g1_0 ++ g1_0 ++ g1_1,
  g1_1 ++ g1_0 ++ g1_0 ++ g1_0 ++ g1_2,
  g1_1 ++ g1_1 ++ g1_0 ++ g1_1 ++ g1_0,
  g1_1 ++ g1_1 ++ g1_0 ++ g1_1 ++ g1_1,
  g1_1 ++ g1_0 ++ g1_0 ++ g1_0 ++ g1_1 ++ g1_1,
  g1_1 ++ g1_0 ++ g1_0 ++ g1_0 ++ g1_2 ++ g1_2,
  g1_1 ++ g1_1 ++ g1_0 ++ g1_1 ++ g1_0 ++ g1_0,
  g1_1 ++ g1_1 ++ g1_0 ++ g1_1 ++ g1_1 ++ g1_1]
def s2 : List Sticker := .inl (1,0) :: s1
theorem l1 : 21 * Nat.card (F s2) ≤ Nat.card (F s1) :=
  lower s1 (.inl (1,0)) w1 (by decide +kernel) (by decide +kernel)

-- D B
private def g2_0 : Word := [3]
private def g2_1 : Word := [5]
private def w2 : List Word := [
  [],
  g2_1,
  g2_1 ++ g2_0,
  g2_1 ++ g2_1,
  g2_1 ++ g2_0 ++ g2_0,
  g2_1 ++ g2_1 ++ g2_0,
  g2_1 ++ g2_1 ++ g2_1,
  g2_1 ++ g2_0 ++ g2_0 ++ g2_0,
  g2_1 ++ g2_1 ++ g2_0 ++ g2_0,
  g2_1 ++ g2_1 ++ g2_0 ++ g2_1,
  g2_1 ++ g2_0 ++ g2_0 ++ g2_0 ++ g2_1,
  g2_1 ++ g2_1 ++ g2_0 ++ g2_0 ++ g2_0,
  g2_1 ++ g2_1 ++ g2_0 ++ g2_1 ++ g2_0,
  g2_1 ++ g2_1 ++ g2_0 ++ g2_1 ++ g2_1,
  g2_1 ++ g2_0 ++ g2_0 ++ g2_0 ++ g2_1 ++ g2_1,
  g2_1 ++ g2_1 ++ g2_0 ++ g2_1 ++ g2_0 ++ g2_0,
  g2_1 ++ g2_1 ++ g2_0 ++ g2_1 ++ g2_1 ++ g2_1,
  g2_1 ++ g2_1 ++ g2_0 ++ g2_1 ++ g2_0 ++ g2_0 ++ g2_0]
def s3 : List Sticker := .inl (2,0) :: s2
theorem l2 : 18 * Nat.card (F s3) ≤ Nat.card (F s2) :=
  lower s2 (.inl (2,0)) w2 (by decide +kernel) (by decide +kernel)

-- D RD2R'
private def g3_0 : Word := [3]
private def g3_1 : Word := [1,3,3,1,1,1]
private def w3 : List Word := [
  [],
  g3_1,
  g3_1 ++ g3_0,
  g3_1 ++ g3_0 ++ g3_0,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_0,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_1,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_0 ++ g3_1,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_1 ++ g3_0,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_0 ++ g3_1 ++ g3_0,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_1 ++ g3_0 ++ g3_0,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_1 ++ g3_0 ++ g3_1,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_0 ++ g3_1 ++ g3_0 ++ g3_0,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_0 ++ g3_1 ++ g3_0 ++ g3_1,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_0 ++ g3_1 ++ g3_0 ++ g3_0 ++ g3_0,
  g3_1 ++ g3_0 ++ g3_0 ++ g3_0 ++ g3_1 ++ g3_0 ++ g3_0 ++ g3_1]
def s4 : List Sticker := .inl (3,0) :: s3
theorem l3 : 15 * Nat.card (F s4) ≤ Nat.card (F s3) :=
  lower s3 (.inl (3,0)) w3 (by decide +kernel) (by decide +kernel)

-- D R2U2LU2R2
private def g4_0 : Word := [3]
private def g4_1 : Word := [1,1,0,0,4,0,0,1,1]
private def w4 : List Word := [
  [],
  g4_0,
  g4_1,
  g4_0 ++ g4_0,
  g4_0 ++ g4_1,
  g4_1 ++ g4_0,
  g4_0 ++ g4_0 ++ g4_0,
  g4_0 ++ g4_0 ++ g4_1,
  g4_0 ++ g4_1 ++ g4_0,
  g4_1 ++ g4_0 ++ g4_1,
  g4_0 ++ g4_0 ++ g4_0 ++ g4_1,
  g4_0 ++ g4_0 ++ g4_1 ++ g4_0]
def s5 : List Sticker := .inl (4,0) :: s4
theorem l4 : 12 * Nat.card (F s5) ≤ Nat.card (F s4) :=
  lower s4 (.inl (4,0)) w4 (by decide +kernel) (by decide +kernel)

-- UFDLU'F'R' RU'F'R'D'LF
private def g5_0 : Word := [0,2,3,4,0,0,0,2,2,2,1,1,1]
private def g5_1 : Word := [1,0,0,0,2,2,2,1,1,1,3,3,3,4,2]
private def w5 : List Word := [
  [],
  g5_0,
  g5_1,
  g5_0 ++ g5_1,
  g5_1 ++ g5_0,
  g5_1 ++ g5_1,
  g5_0 ++ g5_1 ++ g5_0,
  g5_0 ++ g5_1 ++ g5_1,
  g5_1 ++ g5_0 ++ g5_1]
def s6 : List Sticker := .inl (5,0) :: s5
theorem l5 : 9 * Nat.card (F s6) ≤ Nat.card (F s5) :=
  lower s5 (.inl (5,0)) w5 (by decide +kernel) (by decide +kernel)

-- RF'UF'DFD2L2F'U' RU'FUR2F2RBL'U2
private def g6_0 : Word := [1,2,2,2,0,2,2,2,3,2,3,3,4,4,2,2,2,0,0,0]
private def g6_1 : Word := [1,0,0,0,2,0,1,1,2,2,1,5,4,4,4,0,0]
private def w6 : List Word := [
  [],
  g6_0,
  g6_1,
  g6_0 ++ g6_0,
  g6_0 ++ g6_1,
  g6_1 ++ g6_0]
def s7 : List Sticker := .inl (6,0) :: s6
theorem l6 : 6 * Nat.card (F s7) ≤ Nat.card (F s6) :=
  lower s6 (.inl (6,0)) w6 (by decide +kernel) (by decide +kernel)

-- RUF'BR'B'DU' R2L2U2B2F2U2
private def g7_0 : Word := [1,0,2,2,2,5,1,1,1,5,5,5,3,0,0,0]
private def g7_1 : Word := [1,1,4,4,0,0,5,5,2,2,0,0]
private def w7 : List Word := [
  [],
  g7_0,
  g7_1,
  g7_0 ++ g7_0,
  g7_0 ++ g7_1,
  g7_1 ++ g7_0,
  g7_0 ++ g7_0 ++ g7_0,
  g7_0 ++ g7_0 ++ g7_1,
  g7_0 ++ g7_1 ++ g7_0,
  g7_1 ++ g7_0 ++ g7_0,
  g7_0 ++ g7_0 ++ g7_0 ++ g7_0,
  g7_0 ++ g7_0 ++ g7_0 ++ g7_1,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_0,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_1,
  g7_0 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_1,
  g7_0 ++ g7_0 ++ g7_0 ++ g7_1 ++ g7_0,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_0,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_1,
  g7_0 ++ g7_0 ++ g7_0 ++ g7_1 ++ g7_0 ++ g7_1,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_0,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_1,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_1,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_1 ++ g7_0,
  g7_1 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_0 ++ g7_1 ++ g7_0 ++ g7_1]
def s8 : List Sticker := .inr (0,0) :: s7
theorem l7 : 24 * Nat.card (F s8) ≤ Nat.card (F s7) :=
  lower s7 (.inr (0,0)) w7 (by decide +kernel) (by decide +kernel)

-- FUD'R'BL'RU' DB'UD'RU'
private def g8_0 : Word := [2,0,3,3,3,1,1,1,5,4,4,4,1,0,0,0]
private def g8_1 : Word := [3,5,5,5,0,3,3,3,1,0,0,0]
private def w8 : List Word := [
  [],
  g8_0,
  g8_0 ++ g8_0,
  g8_0 ++ g8_1,
  g8_0 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_1 ++ g8_1,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_1,
  g8_0 ++ g8_1 ++ g8_1 ++ g8_0,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_1 ++ g8_1 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_1 ++ g8_1 ++ g8_0 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_1 ++ g8_1 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_1 ++ g8_1 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_1,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_1,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_1 ++ g8_0,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_1 ++ g8_1,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_1 ++ g8_0 ++ g8_0,
  g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_0 ++ g8_1 ++ g8_0 ++ g8_0 ++ g8_0]
def s9 : List Sticker := .inr (1,0) :: s8
theorem l8 : 22 * Nat.card (F s9) ≤ Nat.card (F s8) :=
  lower s8 (.inr (1,0)) w8 (by decide +kernel) (by decide +kernel)

-- DR'FB'UF'L'R R2U2D2L2D2U2
private def g9_0 : Word := [3,1,1,1,2,5,5,5,0,2,2,2,4,4,4,1]
private def g9_1 : Word := [1,1,0,0,3,3,4,4,3,3,0,0]
private def w9 : List Word := [
  [],
  g9_0,
  g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1 ++ g9_0 ++ g9_1,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0,
  g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_1 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0 ++ g9_0]
def s10 : List Sticker := .inr (2,0) :: s9
theorem l9 : 20 * Nat.card (F s10) ≤ Nat.card (F s9) :=
  lower s9 (.inr (2,0)) w9 (by decide +kernel) (by decide +kernel)

-- R2BUD'R'F2DU' R'B'DF'BR'FR
private def g10_0 : Word := [1,1,5,0,3,3,3,1,1,1,2,2,3,0,0,0]
private def g10_1 : Word := [1,1,1,5,5,5,3,2,2,2,5,1,1,1,2,1]
private def w10 : List Word := [
  [],
  g10_0,
  g10_0 ++ g10_0,
  g10_0 ++ g10_0 ++ g10_0,
  g10_0 ++ g10_0 ++ g10_1,
  g10_0 ++ g10_0 ++ g10_0 ++ g10_0,
  g10_0 ++ g10_0 ++ g10_1 ++ g10_1,
  g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0,
  g10_0 ++ g10_0 ++ g10_1 ++ g10_1 ++ g10_1,
  g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0,
  g10_0 ++ g10_0 ++ g10_1 ++ g10_1 ++ g10_1 ++ g10_1,
  g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0,
  g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_1,
  g10_0 ++ g10_0 ++ g10_1 ++ g10_1 ++ g10_1 ++ g10_1 ++ g10_0,
  g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_1 ++ g10_1,
  g10_0 ++ g10_0 ++ g10_1 ++ g10_1 ++ g10_1 ++ g10_1 ++ g10_0 ++ g10_0,
  g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_0 ++ g10_1 ++ g10_1 ++ g10_1,
  g10_0 ++ g10_0 ++ g10_1 ++ g10_1 ++ g10_1 ++ g10_1 ++ g10_0 ++ g10_0 ++ g10_0]
def s11 : List Sticker := .inr (3,0) :: s10
theorem l10 : 18 * Nat.card (F s11) ≤ Nat.card (F s10) :=
  lower s10 (.inr (3,0)) w10 (by decide +kernel) (by decide +kernel)

-- RBRFB'D'F'R' R2U'D'B2U2F2D'U'
private def g11_0 : Word := [1,5,1,2,5,5,5,3,3,3,2,2,2,1,1,1]
private def g11_1 : Word := [1,1,0,0,0,3,3,3,5,5,0,0,2,2,3,3,3,0,0,0]
private def w11 : List Word := [
  [],
  g11_0,
  g11_0 ++ g11_0,
  g11_0 ++ g11_1,
  g11_0 ++ g11_0 ++ g11_0,
  g11_0 ++ g11_0 ++ g11_1,
  g11_0 ++ g11_1 ++ g11_1,
  g11_0 ++ g11_0 ++ g11_0 ++ g11_0,
  g11_0 ++ g11_0 ++ g11_1 ++ g11_1,
  g11_0 ++ g11_1 ++ g11_1 ++ g11_0,
  g11_0 ++ g11_1 ++ g11_1 ++ g11_1,
  g11_0 ++ g11_0 ++ g11_0 ++ g11_0 ++ g11_1,
  g11_0 ++ g11_0 ++ g11_1 ++ g11_1 ++ g11_1,
  g11_0 ++ g11_1 ++ g11_1 ++ g11_0 ++ g11_0,
  g11_0 ++ g11_1 ++ g11_1 ++ g11_0 ++ g11_0 ++ g11_0,
  g11_0 ++ g11_1 ++ g11_1 ++ g11_0 ++ g11_0 ++ g11_1]
def s12 : List Sticker := .inr (4,0) :: s11
theorem l11 : 16 * Nat.card (F s12) ≤ Nat.card (F s11) :=
  lower s11 (.inr (4,0)) w11 (by decide +kernel) (by decide +kernel)

-- RDF'BR'B'FR' R2U'D'B2U2F2D'U'
private def g12_0 : Word := [1,3,2,2,2,5,1,1,1,5,5,5,2,1,1,1]
private def g12_1 : Word := [1,1,0,0,0,3,3,3,5,5,0,0,2,2,3,3,3,0,0,0]
private def w12 : List Word := [
  [],
  g12_0,
  g12_1,
  g12_0 ++ g12_0,
  g12_0 ++ g12_1,
  g12_1 ++ g12_0,
  g12_0 ++ g12_0 ++ g12_0,
  g12_1 ++ g12_0 ++ g12_0,
  g12_0 ++ g12_0 ++ g12_0 ++ g12_0,
  g12_0 ++ g12_0 ++ g12_0 ++ g12_1,
  g12_1 ++ g12_0 ++ g12_0 ++ g12_0,
  g12_1 ++ g12_0 ++ g12_0 ++ g12_1,
  g12_0 ++ g12_0 ++ g12_0 ++ g12_0 ++ g12_1,
  g12_1 ++ g12_0 ++ g12_0 ++ g12_0 ++ g12_1]
def s13 : List Sticker := .inr (5,0) :: s12
theorem l12 : 14 * Nat.card (F s13) ≤ Nat.card (F s12) :=
  lower s12 (.inr (5,0)) w12 (by decide +kernel) (by decide +kernel)

-- L2DLUD'B'U'L2 R2UD'F2DU'
private def g13_0 : Word := [4,4,3,4,0,3,3,3,5,5,5,0,0,0,4,4]
private def g13_1 : Word := [1,1,0,3,3,3,2,2,3,0,0,0]
private def w13 : List Word := [
  [],
  g13_0,
  g13_0 ++ g13_0,
  g13_0 ++ g13_0 ++ g13_0,
  g13_0 ++ g13_0 ++ g13_1,
  g13_0 ++ g13_0 ++ g13_0 ++ g13_0,
  g13_0 ++ g13_0 ++ g13_0 ++ g13_1,
  g13_0 ++ g13_0 ++ g13_1 ++ g13_1,
  g13_0 ++ g13_0 ++ g13_0 ++ g13_1 ++ g13_1,
  g13_0 ++ g13_0 ++ g13_1 ++ g13_1 ++ g13_0,
  g13_0 ++ g13_0 ++ g13_1 ++ g13_1 ++ g13_0 ++ g13_0,
  g13_0 ++ g13_0 ++ g13_1 ++ g13_1 ++ g13_0 ++ g13_0 ++ g13_0]
def s14 : List Sticker := .inr (6,0) :: s13
theorem l13 : 12 * Nat.card (F s14) ≤ Nat.card (F s13) :=
  lower s13 (.inr (6,0)) w13 (by decide +kernel) (by decide +kernel)

-- U2D2FU'DR2DU'B DRFB'D2BF'RD'
private def g14_0 : Word := [0,0,3,3,2,0,0,0,3,1,1,3,0,0,0,5]
private def g14_1 : Word := [3,1,2,5,5,5,3,3,5,2,2,2,1,3,3,3]
private def w14 : List Word := [
  [],
  g14_0,
  g14_1,
  g14_0 ++ g14_0,
  g14_1 ++ g14_0,
  g14_1 ++ g14_1,
  g14_0 ++ g14_0 ++ g14_0,
  g14_0 ++ g14_0 ++ g14_1,
  g14_0 ++ g14_0 ++ g14_0 ++ g14_0,
  g14_0 ++ g14_0 ++ g14_1 ++ g14_0]
def s15 : List Sticker := .inr (7,0) :: s14
theorem l14 : 10 * Nat.card (F s15) ≤ Nat.card (F s14) :=
  lower s14 (.inr (7,0)) w14 (by decide +kernel) (by decide +kernel)

-- R2UD'F2DU' L2FR'LD'L2DL'RF'
private def g15_0 : Word := [1,1,0,3,3,3,2,2,3,0,0,0]
private def g15_1 : Word := [4,4,2,1,1,1,4,3,3,3,4,4,3,4,4,4,1,2,2,2]
private def w15 : List Word := [
  [],
  g15_0,
  g15_1,
  g15_0 ++ g15_0,
  g15_1 ++ g15_1,
  g15_0 ++ g15_0 ++ g15_1,
  g15_0 ++ g15_0 ++ g15_1 ++ g15_0,
  g15_0 ++ g15_0 ++ g15_1 ++ g15_1]
def s16 : List Sticker := .inr (8,0) :: s15
theorem l15 : 8 * Nat.card (F s16) ≤ Nat.card (F s15) :=
  lower s15 (.inr (8,0)) w15 (by decide +kernel) (by decide +kernel)

-- DL2UD'B2U' L2FUD'L'B2LDU'F'
private def g16_0 : Word := [3,4,4,0,3,3,3,5,5,0,0,0]
private def g16_1 : Word := [4,4,2,0,3,3,3,4,4,4,5,5,4,3,0,0,0,2,2,2]
private def w16 : List Word := [
  [],
  g16_0,
  g16_1,
  g16_0 ++ g16_1,
  g16_1 ++ g16_1,
  g16_0 ++ g16_1 ++ g16_1]
def s17 : List Sticker := .inr (9,0) :: s16
theorem l16 : 6 * Nat.card (F s17) ≤ Nat.card (F s16) :=
  lower s16 (.inr (9,0)) w16 (by decide +kernel) (by decide +kernel)

-- D'B2U'DL2UBR'LU'L2UL'RB'L2
private def g17_0 : Word := [3,3,3,5,5,0,0,0,3,4,4,0,5,1,1,1,4,0,0,0,4,4,0,4,4,4,1,5,5,5,4,4]
private def w17 : List Word := [
  [],
  g17_0]
def s18 : List Sticker := .inr (10,0) :: s17
theorem l17 : 2 * Nat.card (F s18) ≤ Nat.card (F s17) :=
  lower s17 (.inr (10,0)) w17 (by decide +kernel) (by decide +kernel)

end
end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Chain
