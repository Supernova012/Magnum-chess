import Magnum.Chess.Board

/-!
# Magnum.Chess.Move

Chess move representation, Markovian `Position`, castling rights updates,
and board/position transition functions (`applyBoardMove`, `applyMove`).
-/

namespace Magnum.Chess

/-- Classification of a chess move, encoding all special FIDE moves. -/
inductive MoveKind where
  | quiet
  | doublePawnPush
  | capture
  | enPassant
  | promotion (promo : PromoPiece)
  | castleKingside
  | castleQueenside
  deriving DecidableEq, Repr

/-- A chess move from `fromSq` to `toSq` with its semantic `kind`. -/
structure Move where
  fromSq : Square
  toSq   : Square
  kind   : MoveKind
  deriving DecidableEq, Repr

/-- The Markovian FIDE chess position (everything except move-repetition history). -/
structure Position where
  board         : Board
  sideToMove    : Color
  castling      : CastlingRights
  enPassant     : Option Square
  halfMoveClock : Nat
  deriving DecidableEq, Repr

/-- Starting square of the king for color `c`. -/
@[inline] def kingHome : Color → Square
  | .white => Square.e1
  | .black => Square.e8

/-- Destination square of the king on kingside castling. -/
@[inline] def kingCastleK : Color → Square
  | .white => Square.g1
  | .black => Square.g8

/-- Destination square of the king on queenside castling. -/
@[inline] def kingCastleQ : Color → Square
  | .white => Square.c1
  | .black => Square.c8

/-- Starting square of the kingside rook. -/
@[inline] def rookHomeK : Color → Square
  | .white => Square.h1
  | .black => Square.h8

/-- Starting square of the queenside rook. -/
@[inline] def rookHomeQ : Color → Square
  | .white => Square.a1
  | .black => Square.a8

/-- Destination square of the kingside rook after castling. -/
@[inline] def rookCastleK : Color → Square
  | .white => Square.f1
  | .black => Square.f8

/-- Destination square of the queenside rook after castling. -/
@[inline] def rookCastleQ : Color → Square
  | .white => Square.d1
  | .black => Square.d8

/-- The b1/b8 square that must be empty (though may be attacked) for queenside castling. -/
@[inline] def queenKnightHome : Color → Square
  | .white => Square.b1
  | .black => Square.b8

/-- The square of the enemy pawn captured during an en passant move from `fromSq` to `toSq`. -/
@[inline] def epCapSq (fromSq toSq : Square) : Square :=
  ⟨toSq.file, fromSq.rank⟩

/-- The en passant target square created by a double pawn push on `file` by `side`. -/
@[inline] def doublePushEpSq (side : Color) (file : Idx8) : Square :=
  match side with
  | .white => ⟨file, .i2⟩
  | .black => ⟨file, .i5⟩

/-- Apply a move's board transformation only (shared by `applyMove` and check filtering). -/
def applyBoardMove (b : Board) (side : Color) (m : Move) : Board :=
  match m.kind with
  | .quiet | .doublePawnPush | .capture =>
    let p := b.get m.fromSq
    (b.set m.fromSq none).set m.toSq p
  | .enPassant =>
    let p := b.get m.fromSq
    let capSq := epCapSq m.fromSq m.toSq
    ((b.set m.fromSq none).set capSq none).set m.toSq p
  | .promotion promo =>
    (b.set m.fromSq none).set m.toSq (some ⟨side, promo.toPieceType⟩)
  | .castleKingside =>
    let b1 := (b.set (kingHome side) none).set (rookHomeK side) none
    (b1.set (kingCastleK side) (some ⟨side, .king⟩)).set (rookCastleK side) (some ⟨side, .rook⟩)
  | .castleQueenside =>
    let b1 := (b.set (kingHome side) none).set (rookHomeQ side) none
    (b1.set (kingCastleQ side) (some ⟨side, .king⟩)).set (rookCastleQ side) (some ⟨side, .rook⟩)

/-- Update castling rights whenever a king/rook moves from or is captured on its home square. -/
def updateCastling (cr : CastlingRights) (fromSq toSq : Square) : CastlingRights :=
  { wk := cr.wk && fromSq != Square.e1 && toSq != Square.e1 && fromSq != Square.h1 && toSq != Square.h1
    wq := cr.wq && fromSq != Square.e1 && toSq != Square.e1 && fromSq != Square.a1 && toSq != Square.a1
    bk := cr.bk && fromSq != Square.e8 && toSq != Square.e8 && fromSq != Square.h8 && toSq != Square.h8
    bq := cr.bq && fromSq != Square.e8 && toSq != Square.e8 && fromSq != Square.a8 && toSq != Square.a8 }

/-- `true` iff `m` is a pawn move or a capture (resets the FIDE half-move clock to 0). -/
def isIrreversibleMove (b : Board) (m : Move) : Bool :=
  match m.kind with
  | .doublePawnPush | .capture | .enPassant | .promotion _ => true
  | .castleKingside | .castleQueenside => false
  | .quiet =>
    match b.get m.fromSq with
    | some ⟨_, .pawn⟩ => true
    | _ => false

/-- Apply a move to a `Position`, updating board, side to move, castling rights,
    en passant target, and the FIDE half-move clock. -/
def applyMove (pos : Position) (m : Move) : Position :=
  { board := applyBoardMove pos.board pos.sideToMove m
    sideToMove := pos.sideToMove.opp
    castling := updateCastling pos.castling m.fromSq m.toSq
    enPassant :=
      match m.kind with
      | .doublePawnPush => some (doublePushEpSq pos.sideToMove m.fromSq.file)
      | _ => none
    halfMoveClock := if isIrreversibleMove pos.board m then 0 else pos.halfMoveClock + 1 }

end Magnum.Chess
