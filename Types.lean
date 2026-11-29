import Magnum.Basic

/-!
# Magnum.Chess.Types

Core primitive types for FIDE standard 8×8 chess:
- `Idx8`: 0..7 file/rank index using an 8-constructor enum for O(1) kernel pattern matching.
- `Square`: `(file, rank)` pair with conversions to/from `Fin 64` and named algebraic constants `a1`..`h8`.
- `PieceType`, `PromoPiece`, `Piece`.
- `CastlingRights`.
-/

namespace Magnum.Chess

/-- An 8-valued coordinate index (`0` through `7`), represented as a flat enum so
    Lean's kernel performs O(1) pattern matching without `Nat` arithmetic or proof terms. -/
inductive Idx8 where
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7
  deriving DecidableEq, Repr

namespace Idx8

/-- Convert an `Idx8` to its natural number value `0..7`. -/
def toNat : Idx8 → Nat
  | .i0 => 0 | .i1 => 1 | .i2 => 2 | .i3 => 3
  | .i4 => 4 | .i5 => 5 | .i6 => 6 | .i7 => 7

/-- Convert an `Idx8` to `Fin 8`. -/
def toFin : Idx8 → Fin 8
  | .i0 => ⟨0, by decide⟩ | .i1 => ⟨1, by decide⟩
  | .i2 => ⟨2, by decide⟩ | .i3 => ⟨3, by decide⟩
  | .i4 => ⟨4, by decide⟩ | .i5 => ⟨5, by decide⟩
  | .i6 => ⟨6, by decide⟩ | .i7 => ⟨7, by decide⟩

/-- Convert a `Fin 8` to `Idx8`. -/
def ofFin (x : Fin 8) : Idx8 :=
  match x.val with
  | 0 => .i0 | 1 => .i1 | 2 => .i2 | 3 => .i3
  | 4 => .i4 | 5 => .i5 | 6 => .i6 | _ => .i7

/-- Convert a `Nat` to `Option Idx8`. -/
def ofNat? : Nat → Option Idx8
  | 0 => some .i0 | 1 => some .i1 | 2 => some .i2 | 3 => some .i3
  | 4 => some .i4 | 5 => some .i5 | 6 => some .i6 | 7 => some .i7
  | _ => none

/-- Step +1 along an axis (`none` at `i7`). -/
def next : Idx8 → Option Idx8
  | .i0 => some .i1 | .i1 => some .i2 | .i2 => some .i3 | .i3 => some .i4
  | .i4 => some .i5 | .i5 => some .i6 | .i6 => some .i7 | .i7 => none

/-- Step -1 along an axis (`none` at `i0`). -/
def prev : Idx8 → Option Idx8
  | .i0 => none      | .i1 => some .i0 | .i2 => some .i1 | .i3 => some .i2
  | .i4 => some .i3 | .i5 => some .i4 | .i6 => some .i5 | .i7 => some .i6

/-- Step +2 along an axis (`none` at `i6`, `i7`). -/
def next2 : Idx8 → Option Idx8
  | .i0 => some .i2 | .i1 => some .i3 | .i2 => some .i4 | .i3 => some .i5
  | .i4 => some .i6 | .i5 => some .i7 | .i6 => none      | .i7 => none

/-- Step -2 along an axis (`none` at `i0`, `i1`). -/
def prev2 : Idx8 → Option Idx8
  | .i0 => none      | .i1 => none      | .i2 => some .i0 | .i3 => some .i1
  | .i4 => some .i2 | .i5 => some .i3 | .i6 => some .i4 | .i7 => some .i5

/-- List of all 8 indices in ascending order. -/
def all : List Idx8 := [.i0, .i1, .i2, .i3, .i4, .i5, .i6, .i7]

theorem toNat_le_seven (x : Idx8) : x.toNat ≤ 7 := by
  cases x <;> decide

theorem toNat_lt_eight (x : Idx8) : x.toNat < 8 := by
  cases x <;> decide

theorem toNat_inj {a b : Idx8} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all [toNat]

theorem next_toNat {a b : Idx8} (h : a.next = some b) : b.toNat = a.toNat + 1 := by
  cases a <;> simp [next] at h <;> subst h <;> rfl

theorem prev_toNat {a b : Idx8} (h : a.prev = some b) : b.toNat + 1 = a.toNat := by
  cases a <;> simp [prev] at h <;> subst h <;> rfl

theorem next2_toNat {a b : Idx8} (h : a.next2 = some b) : b.toNat = a.toNat + 2 := by
  cases a <;> simp [next2] at h <;> subst h <;> rfl

theorem prev2_toNat {a b : Idx8} (h : a.prev2 = some b) : b.toNat + 2 = a.toNat := by
  cases a <;> simp [prev2] at h <;> subst h <;> rfl

theorem next_ne {a b : Idx8} (h : a.next = some b) : a ≠ b := by
  intro heq; subst heq; cases a <;> simp [next] at h

theorem prev_ne {a b : Idx8} (h : a.prev = some b) : a ≠ b := by
  intro heq; subst heq; cases a <;> simp [prev] at h

theorem next2_ne {a b : Idx8} (h : a.next2 = some b) : a ≠ b := by
  intro heq; subst heq; cases a <;> simp [next2] at h

theorem prev2_ne {a b : Idx8} (h : a.prev2 = some b) : a ≠ b := by
  intro heq; subst heq; cases a <;> simp [prev2] at h

theorem ofFin_toFin (x : Idx8) : ofFin x.toFin = x := by
  cases x <;> rfl

end Idx8

/-- A square on the 8×8 chessboard: `file` is `a..h` (`i0..i7`), `rank` is `1..8` (`i0..i7`). -/
structure Square where
  file : Idx8
  rank : Idx8
  deriving DecidableEq, Repr

namespace Square

/-- Linear index `0..63` (`rank * 8 + file`). -/
def toNat (sq : Square) : Nat :=
  sq.rank.toNat * 8 + sq.file.toNat

theorem toNat_lt_64 (sq : Square) : sq.toNat < 64 := by
  have hf := sq.file.toNat_lt_eight
  have hr := sq.rank.toNat_lt_eight
  simp only [toNat]
  omega

/-- Convert a `Square` to `Fin 64`. -/
def toFin (sq : Square) : Fin 64 :=
  ⟨sq.toNat, sq.toNat_lt_64⟩

/-- Convert a `Fin 64` to `Square`. -/
def ofFin (x : Fin 64) : Square :=
  { file := Idx8.ofFin ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩
    rank := Idx8.ofFin ⟨x.val / 8, Nat.div_lt_of_lt_mul x.isLt⟩ }

/-- `true` if the square is a light square (`a1` is dark, `h1` is light, `a8` is light). -/
def isLight (sq : Square) : Bool :=
  (sq.file.toNat + sq.rank.toNat) % 2 == 1

/-- Named algebraic square constants (`a1` through `h8`). -/
def a1 : Square := ⟨.i0, .i0⟩
def b1 : Square := ⟨.i1, .i0⟩
def c1 : Square := ⟨.i2, .i0⟩
def d1 : Square := ⟨.i3, .i0⟩
def e1 : Square := ⟨.i4, .i0⟩
def f1 : Square := ⟨.i5, .i0⟩
def g1 : Square := ⟨.i6, .i0⟩
def h1 : Square := ⟨.i7, .i0⟩

def a2 : Square := ⟨.i0, .i1⟩
def b2 : Square := ⟨.i1, .i1⟩
def c2 : Square := ⟨.i2, .i1⟩
def d2 : Square := ⟨.i3, .i1⟩
def e2 : Square := ⟨.i4, .i1⟩
def f2 : Square := ⟨.i5, .i1⟩
def g2 : Square := ⟨.i6, .i1⟩
def h2 : Square := ⟨.i7, .i1⟩

def a3 : Square := ⟨.i0, .i2⟩
def b3 : Square := ⟨.i1, .i2⟩
def c3 : Square := ⟨.i2, .i2⟩
def d3 : Square := ⟨.i3, .i2⟩
def e3 : Square := ⟨.i4, .i2⟩
def f3 : Square := ⟨.i5, .i2⟩
def g3 : Square := ⟨.i6, .i2⟩
def h3 : Square := ⟨.i7, .i2⟩

def a4 : Square := ⟨.i0, .i3⟩
def b4 : Square := ⟨.i1, .i3⟩
def c4 : Square := ⟨.i2, .i3⟩
def d4 : Square := ⟨.i3, .i3⟩
def e4 : Square := ⟨.i4, .i3⟩
def f4 : Square := ⟨.i5, .i3⟩
def g4 : Square := ⟨.i6, .i3⟩
def h4 : Square := ⟨.i7, .i3⟩

def a5 : Square := ⟨.i0, .i4⟩
def b5 : Square := ⟨.i1, .i4⟩
def c5 : Square := ⟨.i2, .i4⟩
def d5 : Square := ⟨.i3, .i4⟩
def e5 : Square := ⟨.i4, .i4⟩
def f5 : Square := ⟨.i5, .i4⟩
def g5 : Square := ⟨.i6, .i4⟩
def h5 : Square := ⟨.i7, .i4⟩

def a6 : Square := ⟨.i0, .i5⟩
def b6 : Square := ⟨.i1, .i5⟩
def c6 : Square := ⟨.i2, .i5⟩
def d6 : Square := ⟨.i3, .i5⟩
def e6 : Square := ⟨.i4, .i5⟩
def f6 : Square := ⟨.i5, .i5⟩
def g6 : Square := ⟨.i6, .i5⟩
def h6 : Square := ⟨.i7, .i5⟩

def a7 : Square := ⟨.i0, .i6⟩
def b7 : Square := ⟨.i1, .i6⟩
def c7 : Square := ⟨.i2, .i6⟩
def d7 : Square := ⟨.i3, .i6⟩
def e7 : Square := ⟨.i4, .i6⟩
def f7 : Square := ⟨.i5, .i6⟩
def g7 : Square := ⟨.i6, .i6⟩
def h7 : Square := ⟨.i7, .i6⟩

def a8 : Square := ⟨.i0, .i7⟩
def b8 : Square := ⟨.i1, .i7⟩
def c8 : Square := ⟨.i2, .i7⟩
def d8 : Square := ⟨.i3, .i7⟩
def e8 : Square := ⟨.i4, .i7⟩
def f8 : Square := ⟨.i5, .i7⟩
def g8 : Square := ⟨.i6, .i7⟩
def h8 : Square := ⟨.i7, .i7⟩

/-- All 64 squares in rank-major order (`a1`..`h8`). -/
def all : List Square :=
  Idx8.all.flatMap fun r => Idx8.all.map fun f => ⟨f, r⟩

end Square

/-- The six chess piece types. -/
inductive PieceType where
  | pawn
  | knight
  | bishop
  | rook
  | queen
  | king
  deriving DecidableEq, Repr

/-- Valid pawn promotion targets (FIDE Art. 3.7.5.1: Q, R, B, or N — never pawn or king). -/
inductive PromoPiece where
  | queen
  | rook
  | bishop
  | knight
  deriving DecidableEq, Repr

namespace PromoPiece

def toPieceType : PromoPiece → PieceType
  | .queen  => .queen
  | .rook   => .rook
  | .bishop => .bishop
  | .knight => .knight

def all : List PromoPiece := [.queen, .rook, .bishop, .knight]

theorem toPieceType_ne_pawn (p : PromoPiece) : p.toPieceType ≠ .pawn := by
  cases p <;> decide

end PromoPiece

/-- A colored chess piece. -/
structure Piece where
  color : Color
  ptype : PieceType
  deriving DecidableEq, Repr

/-- Castling availability flags for both colors and both wings. -/
structure CastlingRights where
  wk : Bool
  wq : Bool
  bk : Bool
  bq : Bool
  deriving DecidableEq, Repr

namespace CastlingRights

def all : CastlingRights := ⟨true, true, true, true⟩
def none : CastlingRights := ⟨false, false, false, false⟩

end CastlingRights

end Magnum.Chess
