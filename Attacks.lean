import Magnum.Chess.Board

/-!
# Magnum.Chess.Attacks

Square attack detection (`isAttacked`) and check detection (`inCheck`) for FIDE chess,
written directly over `Idx8` step functions and `Board.get` for fast Lean 4 kernel reduction.
-/

namespace Magnum.Chess

/-- Check if square `(of, or)` exists and holds exact piece `target`. -/
@[inline] def hasPieceAtOpt (b : Board) (of : Option Idx8) (or : Option Idx8)
    (target : Piece) : Bool :=
  match of, or with
  | some f, some r => b.get ⟨f, r⟩ == some target
  | _, _ => false

/-- Check if `sq` is attacked by a pawn of `byColor`. -/
def isAttackedByPawn (b : Board) (sq : Square) (byColor : Color) : Bool :=
  let attacker : Piece := ⟨byColor, .pawn⟩
  let pawnRank := match byColor with
    | .white => sq.rank.prev
    | .black => sq.rank.next
  hasPieceAtOpt b sq.file.prev pawnRank attacker ||
  hasPieceAtOpt b sq.file.next pawnRank attacker

/-- Check if `sq` is attacked by a knight of `byColor`. -/
def isAttackedByKnight (b : Board) (sq : Square) (byColor : Color) : Bool :=
  let n : Piece := ⟨byColor, .knight⟩
  let f := sq.file
  let r := sq.rank
  hasPieceAtOpt b f.prev  r.prev2 n ||
  hasPieceAtOpt b f.next  r.prev2 n ||
  hasPieceAtOpt b f.prev2 r.prev  n ||
  hasPieceAtOpt b f.next2 r.prev  n ||
  hasPieceAtOpt b f.prev2 r.next  n ||
  hasPieceAtOpt b f.next2 r.next  n ||
  hasPieceAtOpt b f.prev  r.next2 n ||
  hasPieceAtOpt b f.next  r.next2 n

/-- Check if `sq` is attacked by a king of `byColor`. -/
def isAttackedByKing (b : Board) (sq : Square) (byColor : Color) : Bool :=
  let k : Piece := ⟨byColor, .king⟩
  let f := sq.file
  let r := sq.rank
  hasPieceAtOpt b f.prev   r.prev   k ||
  hasPieceAtOpt b (some f) r.prev   k ||
  hasPieceAtOpt b f.next   r.prev   k ||
  hasPieceAtOpt b f.prev   (some r) k ||
  hasPieceAtOpt b f.next   (some r) k ||
  hasPieceAtOpt b f.prev   r.next   k ||
  hasPieceAtOpt b (some f) r.next   k ||
  hasPieceAtOpt b f.next   r.next   k

/-- Single-square step helpers for the 8 compass rays. -/
@[inline] def stepN  (s : Square) : Option Square := s.rank.next.map (⟨s.file, ·⟩)
@[inline] def stepS  (s : Square) : Option Square := s.rank.prev.map (⟨s.file, ·⟩)
@[inline] def stepE  (s : Square) : Option Square := s.file.next.map (⟨·, s.rank⟩)
@[inline] def stepW  (s : Square) : Option Square := s.file.prev.map (⟨·, s.rank⟩)

@[inline] def stepNE (s : Square) : Option Square :=
  match s.file.next, s.rank.next with | some f, some r => some ⟨f, r⟩ | _, _ => none

@[inline] def stepNW (s : Square) : Option Square :=
  match s.file.prev, s.rank.next with | some f, some r => some ⟨f, r⟩ | _, _ => none

@[inline] def stepSE (s : Square) : Option Square :=
  match s.file.next, s.rank.prev with | some f, some r => some ⟨f, r⟩ | _, _ => none

@[inline] def stepSW (s : Square) : Option Square :=
  match s.file.prev, s.rank.prev with | some f, some r => some ⟨f, r⟩ | _, _ => none

/-- Walk along a ray for up to `fuel` steps and test whether the first occupied square
    holds a `byColor` slider of type `slider` or `.queen`. -/
def rayAttacked (b : Board) (step : Square → Option Square) (byColor : Color)
    (slider : PieceType) : Nat → Square → Bool
  | 0, _ => false
  | fuel + 1, cur =>
    match step cur with
    | none => false
    | some nxt =>
      match b.get nxt with
      | none => rayAttacked b step byColor slider fuel nxt
      | some p => p.color == byColor && (p.ptype == slider || p.ptype == .queen)

/-- Check if `sq` is attacked along any orthogonal ray (rook or queen of `byColor`). -/
def isAttackedOrtho (b : Board) (sq : Square) (byColor : Color) : Bool :=
  rayAttacked b stepN byColor .rook 7 sq ||
  rayAttacked b stepS byColor .rook 7 sq ||
  rayAttacked b stepE byColor .rook 7 sq ||
  rayAttacked b stepW byColor .rook 7 sq

/-- Check if `sq` is attacked along any diagonal ray (bishop or queen of `byColor`). -/
def isAttackedDiag (b : Board) (sq : Square) (byColor : Color) : Bool :=
  rayAttacked b stepNE byColor .bishop 7 sq ||
  rayAttacked b stepNW byColor .bishop 7 sq ||
  rayAttacked b stepSE byColor .bishop 7 sq ||
  rayAttacked b stepSW byColor .bishop 7 sq

/-- `true` iff square `sq` is attacked by at least one piece of color `byColor`. -/
def isAttacked (b : Board) (sq : Square) (byColor : Color) : Bool :=
  isAttackedByPawn b sq byColor ||
  isAttackedByKnight b sq byColor ||
  isAttackedByKing b sq byColor ||
  isAttackedOrtho b sq byColor ||
  isAttackedDiag b sq byColor

/-- `true` iff the king of color `c` is currently in check on board `b`. -/
def inCheck (b : Board) (c : Color) : Bool :=
  match b.findKing c with
  | none => false
  | some kSq => isAttacked b kSq c.opp

end Magnum.Chess
