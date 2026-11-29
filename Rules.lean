import Magnum.Chess.Move
import Magnum.Chess.Attacks

/-!
# Magnum.Chess.Rules

Complete FIDE Standard Chess move generation (`pseudoLegalMoves`, `legalMoves`),
FIDE Article 9.2 position key (`PositionKey`, `positionKey`), full `GameState` with
repetition history (`stepState`), insufficient material detection (`isInsufficientMaterial`),
and exact FIDE 2023 terminal/draw evaluation (`terminal`):
1. Checkmate (takes precedence over 5-fold repetition and 75-move rule per FIDE Art. 9.6.1 & 9.6.2)
2. Stalemate
3. Insufficient material (sound subset of FIDE Art. 5.2.2 dead positions:
   K vs K, K+N vs K, K+B vs K, K+B vs K+B with same-colored bishops)
4. Mandatory 5-fold repetition (FIDE Art. 9.6.1)
5. Mandatory 75-move rule (FIDE Art. 9.6.2)
-/

namespace Magnum.Chess

/-- The 8 compass directions for sliding pieces. -/
inductive Dir where
  | n | s | e | w | ne | nw | se | sw
  deriving DecidableEq, Repr

namespace Dir

/-- Step one square in direction `d`. -/
@[inline] def step : Dir → Square → Option Square
  | .n  => stepN
  | .s  => stepS
  | .e  => stepE
  | .w  => stepW
  | .ne => stepNE
  | .nw => stepNW
  | .se => stepSE
  | .sw => stepSW

/-- A coordinate measure that strictly increases on every step in direction `d`. -/
def coord : Dir → Square → Nat
  | .n  | .ne | .nw => fun sq => sq.rank.toNat
  | .s  | .se | .sw => fun sq => 7 - sq.rank.toNat
  | .e              => fun sq => sq.file.toNat
  | .w              => fun sq => 7 - sq.file.toNat

theorem coord_lt (d : Dir) {a b : Square} (h : d.step a = some b) :
    d.coord a < d.coord b := by
  cases d with
  | n =>
    simp only [step, stepN, Option.map_eq_some_iff] at h
    rcases h with ⟨r', hr', rfl⟩
    have := Idx8.next_toNat hr'
    simp only [coord]; omega
  | s =>
    simp only [step, stepS, Option.map_eq_some_iff] at h
    rcases h with ⟨r', hr', rfl⟩
    have h1 := Idx8.prev_toNat hr'
    have h2 := a.rank.toNat_le_seven
    simp only [coord]; omega
  | e =>
    simp only [step, stepE, Option.map_eq_some_iff] at h
    rcases h with ⟨f', hf', rfl⟩
    have := Idx8.next_toNat hf'
    simp only [coord]; omega
  | w =>
    simp only [step, stepW, Option.map_eq_some_iff] at h
    rcases h with ⟨f', hf', rfl⟩
    have h1 := Idx8.prev_toNat hf'
    have h2 := a.file.toNat_le_seven
    simp only [coord]; omega
  | ne =>
    simp only [step, stepNE] at h
    cases hf : a.file.next <;> cases hr : a.rank.next <;> simp [hf, hr] at h
    subst h
    have := Idx8.next_toNat hr
    simp only [coord]; omega
  | nw =>
    simp only [step, stepNW] at h
    cases hf : a.file.prev <;> cases hr : a.rank.next <;> simp [hf, hr] at h
    subst h
    have := Idx8.next_toNat hr
    simp only [coord]; omega
  | se =>
    simp only [step, stepSE] at h
    cases hf : a.file.next <;> cases hr : a.rank.prev <;> simp [hf, hr] at h
    subst h
    have h1 := Idx8.prev_toNat hr
    have h2 := a.rank.toNat_le_seven
    simp only [coord]; omega
  | sw =>
    simp only [step, stepSW] at h
    cases hf : a.file.prev <;> cases hr : a.rank.prev <;> simp [hf, hr] at h
    subst h
    have h1 := Idx8.prev_toNat hr
    have h2 := a.rank.toNat_le_seven
    simp only [coord]; omega

end Dir

/-- Prepend all 4 mandatory promotion moves (Q, R, B, N) from `fromSq` to `toSq`. -/
@[inline] def addPromos (fromSq toSq : Square) (acc : List Move) : List Move :=
  ⟨fromSq, toSq, .promotion .queen⟩ ::
  ⟨fromSq, toSq, .promotion .rook⟩ ::
  ⟨fromSq, toSq, .promotion .bishop⟩ ::
  ⟨fromSq, toSq, .promotion .knight⟩ :: acc

/-- Add a single non-pawn jump/step move (for knights and kings) if target is on board. -/
@[inline] def addStepMove (b : Board) (side : Color) (fromSq : Square)
    (of : Option Idx8) (or : Option Idx8) (acc : List Move) : List Move :=
  match of, or with
  | some f, some r =>
    let toSq : Square := ⟨f, r⟩
    match b.get toSq with
    | none => ⟨fromSq, toSq, .quiet⟩ :: acc
    | some p => if p.color != side then ⟨fromSq, toSq, .capture⟩ :: acc else acc
  | _, _ => acc

/-- Add all sliding moves from `fromSq` along direction `d`. -/
def addRayMoves (b : Board) (side : Color) (fromSq : Square) (d : Dir) :
    Nat → Square → List Move → List Move
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
    match d.step cur with
    | none => acc
    | some nxt =>
      match b.get nxt with
      | none => addRayMoves b side fromSq d fuel nxt (⟨fromSq, nxt, .quiet⟩ :: acc)
      | some p => if p.color != side then ⟨fromSq, nxt, .capture⟩ :: acc else acc

/-- Add a pawn diagonal capture or en passant capture on target file `of` and forward rank `r1`. -/
def addPawnDiag (pos : Position) (sq : Square) (of : Option Idx8) (r1 : Idx8)
    (promoToRank epTargetRank : Idx8) (acc : List Move) : List Move :=
  match of with
  | none => acc
  | some f1 =>
    let target : Square := ⟨f1, r1⟩
    match pos.board.get target with
    | some p =>
      if p.color != pos.sideToMove then
        if r1 == promoToRank then addPromos sq target acc
        else ⟨sq, target, .capture⟩ :: acc
      else acc
    | none =>
      match pos.enPassant with
      | some epSq =>
        if epSq == target && r1 == epTargetRank &&
           pos.board.get (epCapSq sq target) == some ⟨pos.sideToMove.opp, .pawn⟩ then
          ⟨sq, target, .enPassant⟩ :: acc
        else acc
      | none => acc

/-- Generate all pseudo-legal pawn moves from `sq`. -/
def addPawnMoves (pos : Position) (sq : Square) (acc : List Move) : List Move :=
  let side := pos.sideToMove
  let fwdRank := match side with | .white => sq.rank.next | .black => sq.rank.prev
  let promoToRank := match side with | .white => Idx8.i7 | .black => Idx8.i0
  let startRank := match side with | .white => Idx8.i1 | .black => Idx8.i6
  let dblRank := match side with | .white => Idx8.i3 | .black => Idx8.i4
  let epTargetRank := match side with | .white => Idx8.i5 | .black => Idx8.i2
  match fwdRank with
  | none => acc
  | some r1 =>
    let fwdSq : Square := ⟨sq.file, r1⟩
    let acc1 :=
      match pos.board.get fwdSq with
      | some _ => acc
      | none =>
        if r1 == promoToRank then
          addPromos sq fwdSq acc
        else
          let accSingle := ⟨sq, fwdSq, .quiet⟩ :: acc
          if sq.rank == startRank then
            let dblSq : Square := ⟨sq.file, dblRank⟩
            match pos.board.get dblSq with
            | none => ⟨sq, dblSq, .doublePawnPush⟩ :: accSingle
            | some _ => accSingle
          else accSingle
    let acc2 := addPawnDiag pos sq sq.file.prev r1 promoToRank epTargetRank acc1
    addPawnDiag pos sq sq.file.next r1 promoToRank epTargetRank acc2

/-- Generate all pseudo-legal knight moves from `sq`. -/
def addKnightMoves (b : Board) (side : Color) (sq : Square) (acc : List Move) : List Move :=
  let f := sq.file
  let r := sq.rank
  let acc := addStepMove b side sq f.prev  r.prev2 acc
  let acc := addStepMove b side sq f.next  r.prev2 acc
  let acc := addStepMove b side sq f.prev2 r.prev  acc
  let acc := addStepMove b side sq f.next2 r.prev  acc
  let acc := addStepMove b side sq f.prev2 r.next  acc
  let acc := addStepMove b side sq f.next2 r.next  acc
  let acc := addStepMove b side sq f.prev  r.next2 acc
  addStepMove b side sq f.next r.next2 acc

/-- Generate all pseudo-legal bishop moves from `sq`. -/
def addBishopMoves (b : Board) (side : Color) (sq : Square) (acc : List Move) : List Move :=
  let acc := addRayMoves b side sq .ne 7 sq acc
  let acc := addRayMoves b side sq .nw 7 sq acc
  let acc := addRayMoves b side sq .se 7 sq acc
  addRayMoves b side sq .sw 7 sq acc

/-- Generate all pseudo-legal rook moves from `sq`. -/
def addRookMoves (b : Board) (side : Color) (sq : Square) (acc : List Move) : List Move :=
  let acc := addRayMoves b side sq .n 7 sq acc
  let acc := addRayMoves b side sq .s 7 sq acc
  let acc := addRayMoves b side sq .e 7 sq acc
  addRayMoves b side sq .w 7 sq acc

/-- Generate all pseudo-legal queen moves from `sq`. -/
def addQueenMoves (b : Board) (side : Color) (sq : Square) (acc : List Move) : List Move :=
  addRookMoves b side sq (addBishopMoves b side sq acc)

/-- Generate all pseudo-legal king step moves (excluding castling) from `sq`. -/
def addKingStepMoves (b : Board) (side : Color) (sq : Square) (acc : List Move) : List Move :=
  let f := sq.file
  let r := sq.rank
  let acc := addStepMove b side sq f.prev   r.prev   acc
  let acc := addStepMove b side sq (some f) r.prev   acc
  let acc := addStepMove b side sq f.next   r.prev   acc
  let acc := addStepMove b side sq f.prev   (some r) acc
  let acc := addStepMove b side sq f.next   (some r) acc
  let acc := addStepMove b side sq f.prev   r.next   acc
  let acc := addStepMove b side sq (some f) r.next   acc
  addStepMove b side sq f.next r.next acc

/-- Generate kingside and queenside castling moves per FIDE Art. 3.8.2. -/
def addCastlingMoves (pos : Position) (acc : List Move) : List Move :=
  let side := pos.sideToMove
  let b := pos.board
  let hasK := match side with | .white => pos.castling.wk | .black => pos.castling.bk
  let hasQ := match side with | .white => pos.castling.wq | .black => pos.castling.bq
  let acc1 :=
    if hasK &&
       b.get (kingHome side) == some ⟨side, .king⟩ &&
       b.get (rookHomeK side) == some ⟨side, .rook⟩ &&
       b.get (rookCastleK side) == none &&
       b.get (kingCastleK side) == none &&
       !isAttacked b (kingHome side) side.opp &&
       !isAttacked b (rookCastleK side) side.opp &&
       !isAttacked b (kingCastleK side) side.opp then
      ⟨kingHome side, kingCastleK side, .castleKingside⟩ :: acc
    else acc
  if hasQ &&
     b.get (kingHome side) == some ⟨side, .king⟩ &&
     b.get (rookHomeQ side) == some ⟨side, .rook⟩ &&
     b.get (rookCastleQ side) == none &&
     b.get (kingCastleQ side) == none &&
     b.get (queenKnightHome side) == none &&
     !isAttacked b (kingHome side) side.opp &&
     !isAttacked b (rookCastleQ side) side.opp &&
     !isAttacked b (kingCastleQ side) side.opp then
    ⟨kingHome side, kingCastleQ side, .castleQueenside⟩ :: acc1
  else acc1

/-- Dispatch move generation for a friendly piece of type `pt` on `sq`. -/
def addPieceMoves (pos : Position) (sq : Square) (pt : PieceType) (acc : List Move) : List Move :=
  match pt with
  | .pawn   => addPawnMoves pos sq acc
  | .knight => addKnightMoves pos.board pos.sideToMove sq acc
  | .bishop => addBishopMoves pos.board pos.sideToMove sq acc
  | .rook   => addRookMoves pos.board pos.sideToMove sq acc
  | .queen  => addQueenMoves pos.board pos.sideToMove sq acc
  | .king   => addKingStepMoves pos.board pos.sideToMove sq acc

/-- Add pseudo-legal moves originating at a single square `sq`. -/
@[inline] def addCellMoves (pos : Position) (sq : Square) (acc : List Move) : List Move :=
  match pos.board.get sq with
  | none => acc
  | some p => if p.color == pos.sideToMove then addPieceMoves pos sq p.ptype acc else acc

/-- Add pseudo-legal moves originating on rank `r`. -/
def addRankMoves (pos : Position) (r : Idx8) (acc : List Move) : List Move :=
  let acc := addCellMoves pos ⟨.i0, r⟩ acc
  let acc := addCellMoves pos ⟨.i1, r⟩ acc
  let acc := addCellMoves pos ⟨.i2, r⟩ acc
  let acc := addCellMoves pos ⟨.i3, r⟩ acc
  let acc := addCellMoves pos ⟨.i4, r⟩ acc
  let acc := addCellMoves pos ⟨.i5, r⟩ acc
  let acc := addCellMoves pos ⟨.i6, r⟩ acc
  addCellMoves pos ⟨.i7, r⟩ acc

/-- Generate all pseudo-legal moves in `pos` (does not filter moves leaving own king in check,
    except castling which already checks king safety on home, transit, and destination squares). -/
def pseudoLegalMoves (pos : Position) : List Move :=
  let acc := addCastlingMoves pos []
  let acc := addRankMoves pos .i0 acc
  let acc := addRankMoves pos .i1 acc
  let acc := addRankMoves pos .i2 acc
  let acc := addRankMoves pos .i3 acc
  let acc := addRankMoves pos .i4 acc
  let acc := addRankMoves pos .i5 acc
  let acc := addRankMoves pos .i6 acc
  addRankMoves pos .i7 acc

/-- Check whether pseudo-legal move `m` leaves the mover's own king safe (not in check). -/
@[inline] def isMoveKingSafe (pos : Position) (m : Move) : Bool :=
  !(inCheck (applyBoardMove pos.board pos.sideToMove m) pos.sideToMove)

/-- All FIDE-legal moves in `pos`. -/
def legalMoves (pos : Position) : List Move :=
  (pseudoLegalMoves pos).filter (isMoveKingSafe pos)

/-- Check if an en passant capture from `(of, pawnRank)` to `epSq` is actually legal in `pos`. -/
def canEpFrom (pos : Position) (of : Option Idx8) (pawnRank : Idx8) (epSq : Square) : Bool :=
  match of with
  | none => false
  | some f =>
    let fromSq : Square := ⟨f, pawnRank⟩
    pos.board.get fromSq == some ⟨pos.sideToMove, .pawn⟩ &&
    isMoveKingSafe pos ⟨fromSq, epSq, .enPassant⟩

/-- Effective en passant target per FIDE Article 9.2.2.1:
    returns `some epSq` iff `pos.enPassant = some epSq` AND at least one legal en passant
    capture to `epSq` exists in `pos`. -/
def effectiveEnPassant (pos : Position) : Option Square :=
  match pos.enPassant with
  | none => none
  | some epSq =>
    let expectedRank := match pos.sideToMove with | .white => Idx8.i5 | .black => Idx8.i2
    let pawnRank := match pos.sideToMove with | .white => Idx8.i4 | .black => Idx8.i3
    if epSq.rank == expectedRank &&
       pos.board.get epSq == none &&
       pos.board.get ⟨epSq.file, pawnRank⟩ == some ⟨pos.sideToMove.opp, .pawn⟩ &&
       (canEpFrom pos epSq.file.prev pawnRank epSq || canEpFrom pos epSq.file.next pawnRank epSq) then
      some epSq
    else none

/-- FIDE Article 9.2 position identity for repetition detection. -/
structure PositionKey where
  board              : Board
  sideToMove         : Color
  castling           : CastlingRights
  effectiveEnPassant : Option Square
  deriving DecidableEq, Repr

/-- Compute the FIDE Article 9.2 repetition key of a `Position`. -/
def positionKey (pos : Position) : PositionKey :=
  { board := pos.board
    sideToMove := pos.sideToMove
    castling := pos.castling
    effectiveEnPassant := effectiveEnPassant pos }

/-- Full FIDE game state: current `Position` plus list of prior `PositionKey`s.
    The current position's key is `positionKey s.pos`, so total occurrences of the current
    position equals `1 + count (positionKey s.pos) s.history`. -/
structure GameState where
  pos     : Position
  history : List PositionKey
  deriving DecidableEq, Repr

/-- Advance a `GameState` by move `m`, recording the previous position key in `history`. -/
def stepState (s : GameState) (m : Move) : GameState :=
  { pos := applyMove s.pos m
    history := positionKey s.pos :: s.history }

/-- Count how many times the current `PositionKey` has occurred in `s` (including current). -/
def repetitionCount (s : GameState) : Nat :=
  let key := positionKey s.pos
  1 + s.history.foldl (fun acc k => if k == key then acc + 1 else acc) 0

/-- Material summary for decidable insufficient-material detection (sound subset of FIDE Art. 5.2.2). -/
structure MaterialSummary where
  hasMajorOrPawn : Bool := false
  knights        : Nat  := 0
  wLightBishops  : Nat  := 0
  wDarkBishops   : Nat  := 0
  bLightBishops  : Nat  := 0
  bDarkBishops   : Nat  := 0

def addSquareMaterial (sq : Square) (op : Option Piece) (ms : MaterialSummary) :
    MaterialSummary :=
  match op with
  | none => ms
  | some p =>
    match p.ptype with
    | .king => ms
    | .pawn | .rook | .queen => { ms with hasMajorOrPawn := true }
    | .knight => { ms with knights := ms.knights + 1 }
    | .bishop =>
      match p.color, sq.isLight with
      | .white, true  => { ms with wLightBishops := ms.wLightBishops + 1 }
      | .white, false => { ms with wDarkBishops  := ms.wDarkBishops + 1 }
      | .black, true  => { ms with bLightBishops := ms.bLightBishops + 1 }
      | .black, false => { ms with bDarkBishops  := ms.bDarkBishops + 1 }

def addRankMaterial (r : Idx8) (rk : Rank8) (ms : MaterialSummary) : MaterialSummary :=
  let ms := addSquareMaterial ⟨.i0, r⟩ rk.f0 ms
  let ms := addSquareMaterial ⟨.i1, r⟩ rk.f1 ms
  let ms := addSquareMaterial ⟨.i2, r⟩ rk.f2 ms
  let ms := addSquareMaterial ⟨.i3, r⟩ rk.f3 ms
  let ms := addSquareMaterial ⟨.i4, r⟩ rk.f4 ms
  let ms := addSquareMaterial ⟨.i5, r⟩ rk.f5 ms
  let ms := addSquareMaterial ⟨.i6, r⟩ rk.f6 ms
  addSquareMaterial ⟨.i7, r⟩ rk.f7 ms

/-- Decidable sufficient-condition check for FIDE Art. 5.2.2 dead positions (insufficient material):
    returns `true` for K vs K, K+N vs K, K+B vs K, and K+B vs K+B with same-colored bishops.
    (General dead-position detection with blocked pawn structures is omitted here and documented
    as an explicit scope boundary.) -/
def isInsufficientMaterial (b : Board) : Bool :=
  let ms : MaterialSummary := {}
  let ms := addRankMaterial .i0 b.r0 ms
  let ms := addRankMaterial .i1 b.r1 ms
  let ms := addRankMaterial .i2 b.r2 ms
  let ms := addRankMaterial .i3 b.r3 ms
  let ms := addRankMaterial .i4 b.r4 ms
  let ms := addRankMaterial .i5 b.r5 ms
  let ms := addRankMaterial .i6 b.r6 ms
  let ms := addRankMaterial .i7 b.r7 ms
  if ms.hasMajorOrPawn then false
  else
    let wB := ms.wLightBishops + ms.wDarkBishops
    let bB := ms.bLightBishops + ms.bDarkBishops
    let totalB := wB + bB
    (ms.knights == 0 && totalB == 0) ||
    (ms.knights == 1 && totalB == 0) ||
    (ms.knights == 0 && totalB == 1) ||
    (ms.knights == 0 && wB == 1 && bB == 1 &&
      ((ms.wLightBishops == 1 && ms.bLightBishops == 1) ||
       (ms.wDarkBishops == 1 && ms.bDarkBishops == 1)))

/-- Outcome corresponding to a victory by color `c`. -/
@[inline] def winnerOutcome : Color → Outcome
  | .white => .whiteWin
  | .black => .blackWin

/-- FIDE 2023 terminal evaluation of a `GameState`:
    1. No legal moves + in check → Checkmate (winner is `sideToMove.opp`).
       Checked FIRST so checkmate overrides 5-fold repetition (Art. 9.6.1) and 75-move rule (Art. 9.6.2).
    2. No legal moves + not in check → Stalemate (draw).
    3. Insufficient material (Art. 5.2.2 subset) → Draw.
    4. 5-fold repetition (Art. 9.6.1) → Draw.
    5. 75-move rule (`halfMoveClock ≥ 150`, Art. 9.6.2) → Draw.
    Otherwise `none` (game is ongoing). -/
def terminal (s : GameState) : Option Outcome :=
  if (legalMoves s.pos).isEmpty then
    if inCheck s.pos.board s.pos.sideToMove then
      some (winnerOutcome s.pos.sideToMove.opp)
    else
      some .draw
  else if isInsufficientMaterial s.pos.board then
    some .draw
  else if repetitionCount s ≥ 5 then
    some .draw
  else if s.pos.halfMoveClock ≥ 150 then
    some .draw
  else
    none

/-- Every non-terminal chess state has at least one legal move. -/
theorem nonempty_of_nonterminal (s : GameState) (h : terminal s = none) :
    legalMoves s.pos ≠ [] := by
  intro hempty
  simp [terminal, hempty] at h
  split at h <;> cases h

/-- Every non-terminal chess state has `halfMoveClock < 150`. -/
theorem halfMoveClock_lt_150_of_nonterminal (s : GameState) (h : terminal s = none) :
    s.pos.halfMoveClock < 150 := by
  unfold terminal at h
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · omega

end Magnum.Chess
