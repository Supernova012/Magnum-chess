import Magnum.Chess.Types

/-!
# Magnum.Chess.Board

Fast 2-level nested-structure chessboard (`Board` of 8 `Rank8`s, each with 8 `Option Piece` fields).
This gives O(1) lookup and update (2 constructor pattern matches) in Lean 4's kernel,
making `decide` / `rfl` verification of move generation and proof certificates dramatically faster
than `Array` or `List`.

Also provides `Board.get_set_eq`, `Board.get_set_ne`, and the universal additive update lemma
`Board.sum_set` used to prove strict finite termination.
-/

namespace Magnum.Chess

/-- One rank (8 files `a`..`h`) of the chessboard. -/
structure Rank8 where
  f0 : Option Piece
  f1 : Option Piece
  f2 : Option Piece
  f3 : Option Piece
  f4 : Option Piece
  f5 : Option Piece
  f6 : Option Piece
  f7 : Option Piece
  deriving DecidableEq, Repr

namespace Rank8

/-- An empty rank (all 8 squares `none`). -/
def empty : Rank8 := ⟨none, none, none, none, none, none, none, none⟩

/-- O(1) lookup by file index. -/
@[inline] def get (r : Rank8) : Idx8 → Option Piece
  | .i0 => r.f0 | .i1 => r.f1 | .i2 => r.f2 | .i3 => r.f3
  | .i4 => r.f4 | .i5 => r.f5 | .i6 => r.f6 | .i7 => r.f7

/-- O(1) update by file index. -/
@[inline] def set (r : Rank8) (f : Idx8) (v : Option Piece) : Rank8 :=
  match f with
  | .i0 => { r with f0 := v } | .i1 => { r with f1 := v }
  | .i2 => { r with f2 := v } | .i3 => { r with f3 := v }
  | .i4 => { r with f4 := v } | .i5 => { r with f5 := v }
  | .i6 => { r with f6 := v } | .i7 => { r with f7 := v }

/-- Sum a weight function over all 8 squares of a rank. -/
def sum (g : Idx8 → Option Piece → Nat) (r : Rank8) : Nat :=
  g .i0 r.f0 + g .i1 r.f1 + g .i2 r.f2 + g .i3 r.f3 +
  g .i4 r.f4 + g .i5 r.f5 + g .i6 r.f6 + g .i7 r.f7

/-- Find the file of a specific piece on this rank, if present. -/
def findPiece (r : Rank8) (target : Piece) : Option Idx8 :=
  if r.f0 == some target then some .i0
  else if r.f1 == some target then some .i1
  else if r.f2 == some target then some .i2
  else if r.f3 == some target then some .i3
  else if r.f4 == some target then some .i4
  else if r.f5 == some target then some .i5
  else if r.f6 == some target then some .i6
  else if r.f7 == some target then some .i7
  else none

theorem get_set_eq (r : Rank8) (f : Idx8) (v : Option Piece) :
    (r.set f v).get f = v := by
  cases f <;> rfl

theorem get_set_ne (r : Rank8) (f1 f2 : Idx8) (v : Option Piece) (h : f1 ≠ f2) :
    (r.set f1 v).get f2 = r.get f2 := by
  cases f1 <;> cases f2 <;> first | exact absurd rfl h | rfl

theorem sum_set (g : Idx8 → Option Piece → Nat) (r : Rank8) (f : Idx8) (v : Option Piece) :
    (r.set f v).sum g + g f (r.get f) = r.sum g + g f v := by
  cases f <;> simp only [set, get, sum] <;> omega

theorem sum_add (g1 g2 : Idx8 → Option Piece → Nat) (r : Rank8) :
    r.sum (fun f p => g1 f p + g2 f p) = r.sum g1 + r.sum g2 := by
  simp only [sum]
  omega

end Rank8

/-- An 8×8 chessboard stored as 8 ranks (`r0` = rank 1, ..., `r7` = rank 8). -/
structure Board where
  r0 : Rank8
  r1 : Rank8
  r2 : Rank8
  r3 : Rank8
  r4 : Rank8
  r5 : Rank8
  r6 : Rank8
  r7 : Rank8
  deriving DecidableEq, Repr

namespace Board

/-- An empty 8×8 board. -/
def empty : Board :=
  ⟨.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty⟩

/-- O(1) lookup of a rank by rank index. -/
@[inline] def getRank (b : Board) : Idx8 → Rank8
  | .i0 => b.r0 | .i1 => b.r1 | .i2 => b.r2 | .i3 => b.r3
  | .i4 => b.r4 | .i5 => b.r5 | .i6 => b.r6 | .i7 => b.r7

/-- O(1) lookup of a square (2 pattern matches in Lean's kernel). -/
@[inline] def get (b : Board) (sq : Square) : Option Piece :=
  (b.getRank sq.rank).get sq.file

/-- O(1) functional update of a single square. -/
@[inline] def set (b : Board) (sq : Square) (v : Option Piece) : Board :=
  match sq.rank with
  | .i0 => { b with r0 := b.r0.set sq.file v }
  | .i1 => { b with r1 := b.r1.set sq.file v }
  | .i2 => { b with r2 := b.r2.set sq.file v }
  | .i3 => { b with r3 := b.r3.set sq.file v }
  | .i4 => { b with r4 := b.r4.set sq.file v }
  | .i5 => { b with r5 := b.r5.set sq.file v }
  | .i6 => { b with r6 := b.r6.set sq.file v }
  | .i7 => { b with r7 := b.r7.set sq.file v }

/-- Build a board from a list of `(Square, Piece)` placements. -/
def ofList (ps : List (Square × Piece)) : Board :=
  ps.foldl (fun b (sq, p) => b.set sq (some p)) Board.empty

/-- Sum a weight function over all 64 squares of the board. -/
def sum (g : Square → Option Piece → Nat) (b : Board) : Nat :=
  b.r0.sum (fun f p => g ⟨f, .i0⟩ p) + b.r1.sum (fun f p => g ⟨f, .i1⟩ p) +
  b.r2.sum (fun f p => g ⟨f, .i2⟩ p) + b.r3.sum (fun f p => g ⟨f, .i3⟩ p) +
  b.r4.sum (fun f p => g ⟨f, .i4⟩ p) + b.r5.sum (fun f p => g ⟨f, .i5⟩ p) +
  b.r6.sum (fun f p => g ⟨f, .i6⟩ p) + b.r7.sum (fun f p => g ⟨f, .i7⟩ p)

/-- Find the king of color `c` on the board (scans rank 1 upward for White, rank 8 downward for Black). -/
def findKing (b : Board) (c : Color) : Option Square :=
  let k : Piece := ⟨c, .king⟩
  match c with
  | .white =>
    if let some f := b.r0.findPiece k then some ⟨f, .i0⟩
    else if let some f := b.r1.findPiece k then some ⟨f, .i1⟩
    else if let some f := b.r2.findPiece k then some ⟨f, .i2⟩
    else if let some f := b.r3.findPiece k then some ⟨f, .i3⟩
    else if let some f := b.r4.findPiece k then some ⟨f, .i4⟩
    else if let some f := b.r5.findPiece k then some ⟨f, .i5⟩
    else if let some f := b.r6.findPiece k then some ⟨f, .i6⟩
    else if let some f := b.r7.findPiece k then some ⟨f, .i7⟩
    else none
  | .black =>
    if let some f := b.r7.findPiece k then some ⟨f, .i7⟩
    else if let some f := b.r6.findPiece k then some ⟨f, .i6⟩
    else if let some f := b.r5.findPiece k then some ⟨f, .i5⟩
    else if let some f := b.r4.findPiece k then some ⟨f, .i4⟩
    else if let some f := b.r3.findPiece k then some ⟨f, .i3⟩
    else if let some f := b.r2.findPiece k then some ⟨f, .i2⟩
    else if let some f := b.r1.findPiece k then some ⟨f, .i1⟩
    else if let some f := b.r0.findPiece k then some ⟨f, .i0⟩
    else none

theorem get_set_eq (b : Board) (sq : Square) (v : Option Piece) :
    (b.set sq v).get sq = v := by
  cases sq with
  | mk f r =>
    cases r <;> simp only [set, get, getRank, Rank8.get_set_eq]

theorem get_set_ne (b : Board) (s1 s2 : Square) (v : Option Piece) (h : s1 ≠ s2) :
    (b.set s1 v).get s2 = b.get s2 := by
  cases s1 with
  | mk f1 r1 =>
    cases s2 with
    | mk f2 r2 =>
      by_cases hr : r1 = r2
      · subst hr
        have hf : f1 ≠ f2 := fun hf => h (by subst hf; rfl)
        cases r1 <;> simp only [set, get, getRank, Rank8.get_set_ne _ _ _ _ hf]
      · cases r1 <;> cases r2 <;> first | exact absurd rfl hr | rfl

theorem sum_set (g : Square → Option Piece → Nat) (b : Board) (sq : Square) (v : Option Piece) :
    (b.set sq v).sum g + g sq (b.get sq) = b.sum g + g sq v := by
  cases sq with
  | mk f r =>
    cases r with
    | i0 => simp only [set, get, getRank, sum]; have := Rank8.sum_set (fun f' p => g ⟨f', .i0⟩ p) b.r0 f v; omega
    | i1 => simp only [set, get, getRank, sum]; have := Rank8.sum_set (fun f' p => g ⟨f', .i1⟩ p) b.r1 f v; omega
    | i2 => simp only [set, get, getRank, sum]; have := Rank8.sum_set (fun f' p => g ⟨f', .i2⟩ p) b.r2 f v; omega
    | i3 => simp only [set, get, getRank, sum]; have := Rank8.sum_set (fun f' p => g ⟨f', .i3⟩ p) b.r3 f v; omega
    | i4 => simp only [set, get, getRank, sum]; have := Rank8.sum_set (fun f' p => g ⟨f', .i4⟩ p) b.r4 f v; omega
    | i5 => simp only [set, get, getRank, sum]; have := Rank8.sum_set (fun f' p => g ⟨f', .i5⟩ p) b.r5 f v; omega
    | i6 => simp only [set, get, getRank, sum]; have := Rank8.sum_set (fun f' p => g ⟨f', .i6⟩ p) b.r6 f v; omega
    | i7 => simp only [set, get, getRank, sum]; have := Rank8.sum_set (fun f' p => g ⟨f', .i7⟩ p) b.r7 f v; omega

theorem sum_add (g1 g2 : Square → Option Piece → Nat) (b : Board) :
    b.sum (fun sq p => g1 sq p + g2 sq p) = b.sum g1 + b.sum g2 := by
  simp only [sum, Rank8.sum]
  omega

end Board

end Magnum.Chess
