/-!
# Magnum.Basic

Bootstrap smoke module for the `Magnum` Lean 4 chess formalization project.
Verifies clean compilation, decidable kernel reduction (zero `native_decide`),
and zero custom axioms.
-/

namespace Magnum

/-- The three possible game-theoretic outcomes of a zero-sum chess game. -/
inductive Outcome where
  | whiteWin
  | draw
  | blackWin
  deriving DecidableEq, Repr

/-- The two players in chess. -/
inductive Color where
  | white
  | black
  deriving DecidableEq, Repr

/-- Swap the active player. -/
def Color.opp : Color → Color
  | .white => .black
  | .black => .white

/-- Switching sides twice returns to the original color. -/
theorem Color.opp_opp (c : Color) : c.opp.opp = c := by
  cases c <;> rfl

/-- Standard 8×8 chessboard has 64 squares (pure kernel reduction smoke check). -/
theorem board_square_count : 8 * 8 = 64 := by
  decide

end Magnum
