import Magnum.Chess.Termination

/-!
# Magnum.Chess.Initial

Standard FIDE initial chessboard, `initialPosition`, `initialGameState`,
and verified exact measure / ply upper-bound theorems for standard chess.
-/

namespace Magnum.Chess

private def whiteBackRank : Rank8 :=
  { f0 := some ⟨.white, .rook⟩
    f1 := some ⟨.white, .knight⟩
    f2 := some ⟨.white, .bishop⟩
    f3 := some ⟨.white, .queen⟩
    f4 := some ⟨.white, .king⟩
    f5 := some ⟨.white, .bishop⟩
    f6 := some ⟨.white, .knight⟩
    f7 := some ⟨.white, .rook⟩ }

private def whitePawnRank : Rank8 :=
  { f0 := some ⟨.white, .pawn⟩
    f1 := some ⟨.white, .pawn⟩
    f2 := some ⟨.white, .pawn⟩
    f3 := some ⟨.white, .pawn⟩
    f4 := some ⟨.white, .pawn⟩
    f5 := some ⟨.white, .pawn⟩
    f6 := some ⟨.white, .pawn⟩
    f7 := some ⟨.white, .pawn⟩ }

private def blackPawnRank : Rank8 :=
  { f0 := some ⟨.black, .pawn⟩
    f1 := some ⟨.black, .pawn⟩
    f2 := some ⟨.black, .pawn⟩
    f3 := some ⟨.black, .pawn⟩
    f4 := some ⟨.black, .pawn⟩
    f5 := some ⟨.black, .pawn⟩
    f6 := some ⟨.black, .pawn⟩
    f7 := some ⟨.black, .pawn⟩ }

private def blackBackRank : Rank8 :=
  { f0 := some ⟨.black, .rook⟩
    f1 := some ⟨.black, .knight⟩
    f2 := some ⟨.black, .bishop⟩
    f3 := some ⟨.black, .queen⟩
    f4 := some ⟨.black, .king⟩
    f5 := some ⟨.black, .bishop⟩
    f6 := some ⟨.black, .knight⟩
    f7 := some ⟨.black, .rook⟩ }

/-- Standard FIDE initial 8×8 chessboard. -/
def initialBoard : Board :=
  { r0 := whiteBackRank
    r1 := whitePawnRank
    r2 := .empty
    r3 := .empty
    r4 := .empty
    r5 := .empty
    r6 := blackPawnRank
    r7 := blackBackRank }

/-- Standard FIDE initial `Position` (White to move, all castling rights, clock 0). -/
def initialPosition : Position :=
  { board := initialBoard
    sideToMove := .white
    castling := .all
    enPassant := none
    halfMoveClock := 0 }

/-- Standard FIDE initial `GameState` (empty prior history). -/
def initialGameState : GameState :=
  { pos := initialPosition
    history := [] }

theorem initialBoard_pieceCount : pieceCount initialBoard = 32 := rfl

theorem initialBoard_pawnSteps : pawnStepsRemaining initialBoard = 96 := rfl

theorem initialBoard_irreversibleBudget : irreversibleBudget initialBoard = 128 := rfl

/-- Explicit machine-checked ply bound from the initial chess position via `chessMeasure`. -/
theorem initialGameState_measure : chessMeasure initialGameState = 19478 := rfl

/-- The initial standard chess position is non-terminal. -/
theorem initialGameState_nonterminal : terminal initialGameState = none := by
  decide

/-- Neither king is in check in the initial position. -/
theorem initialBoard_not_inCheck_white : inCheck initialBoard .white = false := by
  decide

theorem initialBoard_not_inCheck_black : inCheck initialBoard .black = false := by
  decide

end Magnum.Chess
