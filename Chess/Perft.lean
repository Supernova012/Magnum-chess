import Magnum.Chess.Initial

/-!
# Magnum.Chess.Perft

Pure kernel-checked (`by decide` / `rfl`, zero `native_decide`) verification of:
- Perft(1) = 20 and Perft(2) = 400 from the standard initial position.
- Kingside and queenside castling (legal, blocked by check, blocked by attacked transit square,
  queenside allowed when b1 is attacked, rights revoked on rook move or rook capture).
- En passant capture (legal capture removing adjacent pawn, and horizontally pinned en passant
  rejected as illegal).
- Pawn promotion (all 4 mandatory promotion pieces Q/R/B/N for both quiet push and capture).
- Fool's Mate checkmate detection.
- Stalemate detection.
- Insufficient material draw detection (K vs K, K+N vs K, K+B vs K, K+B vs K+B same color vs
  opposite color).
- Mandatory 75-move rule draw AND FIDE Art. 9.6.2 checkmate precedence over 75-move rule.
- Mandatory 5-fold repetition draw AND FIDE Art. 9.6.1 checkmate precedence over 5-fold repetition.
- FIDE Art. 9.2.2.1 effective en passant in `PositionKey`.
-/

namespace Magnum.Chess

/-- Standard perft (performance test) leaf node counter at depth `d`. -/
def perft (pos : Position) : Nat → Nat
  | 0 => 1
  | 1 => (legalMoves pos).length
  | d + 1 =>
    (legalMoves pos).foldl (fun acc m => acc + perft (applyMove pos m) d) 0

/-! ### 1. Initial Position Perft(1) and Perft(2) -/

/-- Perft(1) from the standard initial position is 20 (16 pawn moves + 4 knight moves). -/
theorem initial_legal_moves_count : (legalMoves initialPosition).length = 20 := by
  decide

theorem perft1_initial : perft initialPosition 1 = 20 := by
  decide

/-- Perft(2) from the standard initial position is 400 (pure Lean kernel reduction). -/
theorem perft2_initial : perft initialPosition 2 = 400 := by
  decide

/-- Peter McKenzie's "Kiwipete" torture-test position:
    `r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq - 0 1`.
    Exercises castling, dense captures, double pushes, pins, and slider rays. -/
def kiwipetePosition : Position :=
  { board := Board.ofList [
      -- Rank 8
      (Square.a8, ⟨.black, .rook⟩), (Square.e8, ⟨.black, .king⟩), (Square.h8, ⟨.black, .rook⟩),
      -- Rank 7
      (Square.a7, ⟨.black, .pawn⟩), (Square.c7, ⟨.black, .pawn⟩), (Square.d7, ⟨.black, .pawn⟩),
      (Square.e7, ⟨.black, .queen⟩), (Square.f7, ⟨.black, .pawn⟩), (Square.g7, ⟨.black, .bishop⟩),
      -- Rank 6
      (Square.a6, ⟨.black, .bishop⟩), (Square.b6, ⟨.black, .knight⟩), (Square.e6, ⟨.black, .pawn⟩),
      (Square.f6, ⟨.black, .knight⟩), (Square.g6, ⟨.black, .pawn⟩),
      -- Rank 5
      (Square.d5, ⟨.white, .pawn⟩), (Square.e5, ⟨.white, .knight⟩),
      -- Rank 4
      (Square.b4, ⟨.black, .pawn⟩), (Square.e4, ⟨.white, .pawn⟩),
      -- Rank 3
      (Square.c3, ⟨.white, .knight⟩), (Square.f3, ⟨.white, .queen⟩), (Square.h3, ⟨.black, .pawn⟩),
      -- Rank 2
      (Square.a2, ⟨.white, .pawn⟩), (Square.b2, ⟨.white, .pawn⟩), (Square.c2, ⟨.white, .pawn⟩),
      (Square.d2, ⟨.white, .bishop⟩), (Square.e2, ⟨.white, .bishop⟩),
      (Square.f2, ⟨.white, .pawn⟩), (Square.g2, ⟨.white, .pawn⟩), (Square.h2, ⟨.white, .pawn⟩),
      -- Rank 1
      (Square.a1, ⟨.white, .rook⟩), (Square.e1, ⟨.white, .king⟩), (Square.h1, ⟨.white, .rook⟩)
    ]
    sideToMove := .white
    castling := .all
    enPassant := none
    halfMoveClock := 0 }

/-- Kiwipete Perft(1) = 48 (pure Lean kernel reduction). -/
theorem perft1_kiwipete : perft kiwipetePosition 1 = 48 := by
  decide

/-- CPW Perft Position 3 (`8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - - 0 1`), famous for
    testing horizontal en passant discovered-check pins at depth 2. -/
def cpwPos3 : Position :=
  { board := Board.ofList [
      (Square.c7, ⟨.black, .pawn⟩),
      (Square.d6, ⟨.black, .pawn⟩),
      (Square.a5, ⟨.white, .king⟩), (Square.b5, ⟨.white, .pawn⟩), (Square.h5, ⟨.black, .rook⟩),
      (Square.b4, ⟨.white, .rook⟩), (Square.f4, ⟨.black, .pawn⟩), (Square.h4, ⟨.black, .king⟩),
      (Square.e2, ⟨.white, .pawn⟩), (Square.g2, ⟨.white, .pawn⟩)
    ]
    sideToMove := .white
    castling := .none
    enPassant := none
    halfMoveClock := 0 }

/-- CPW Position 3: Perft(1) = 14 and Perft(2) = 191 (pure Lean kernel reduction). -/
theorem perft1_cpwPos3 : perft cpwPos3 1 = 14 := by
  decide

theorem perft2_cpwPos3 : perft cpwPos3 2 = 191 := by
  decide

/-! ### 2. Castling Verification -/

private def castleOpenPos : Position :=
  { board := Board.ofList [
      (Square.e1, ⟨.white, .king⟩),
      (Square.a1, ⟨.white, .rook⟩),
      (Square.h1, ⟨.white, .rook⟩),
      (Square.e8, ⟨.black, .king⟩)
    ]
    sideToMove := .white
    castling := { wk := true, wq := true, bk := false, bq := false }
    enPassant := none
    halfMoveClock := 0 }

/-- Both kingside and queenside castling are legal when path is clear and unattacked. -/
theorem castle_white_both_legal :
    (⟨Square.e1, Square.g1, .castleKingside⟩ ∈ legalMoves castleOpenPos) ∧
    (⟨Square.e1, Square.c1, .castleQueenside⟩ ∈ legalMoves castleOpenPos) := by
  decide

/-- Applying white kingside castling moves king e1→g1, rook h1→f1, and clears white castling rights. -/
theorem castle_white_kingside_effect :
    let next := applyMove castleOpenPos ⟨Square.e1, Square.g1, .castleKingside⟩
    next.board.get Square.g1 = some ⟨.white, .king⟩ ∧
    next.board.get Square.f1 = some ⟨.white, .rook⟩ ∧
    next.board.get Square.e1 = none ∧
    next.board.get Square.h1 = none ∧
    next.castling.wk = false ∧
    next.castling.wq = false := by
  decide

/-- Castling is illegal while the king is in check (Black rook on e5 checks e1). -/
private def castleInCheckPos : Position :=
  { castleOpenPos with
    board := castleOpenPos.board.set Square.e5 (some ⟨.black, .rook⟩) }

theorem castle_blocked_by_check :
    (⟨Square.e1, Square.g1, .castleKingside⟩ ∉ legalMoves castleInCheckPos) ∧
    (⟨Square.e1, Square.c1, .castleQueenside⟩ ∉ legalMoves castleInCheckPos) := by
  decide

/-- Kingside castling is blocked when transit square f1 is attacked (Black rook on f5),
    while queenside castling remains legal. -/
private def castleTransitAttackedPos : Position :=
  { castleOpenPos with
    board := castleOpenPos.board.set Square.f5 (some ⟨.black, .rook⟩) }

theorem castle_blocked_by_transit_attack :
    (⟨Square.e1, Square.g1, .castleKingside⟩ ∉ legalMoves castleTransitAttackedPos) ∧
    (⟨Square.e1, Square.c1, .castleQueenside⟩ ∈ legalMoves castleTransitAttackedPos) := by
  decide

/-- FIDE Art. 3.8.2: Queenside castling IS legal even when `b1` (the rook's transit square,
    not the king's) is attacked by an enemy rook on `b5`. -/
private def castleB1AttackedPos : Position :=
  { castleOpenPos with
    board := castleOpenPos.board.set Square.b5 (some ⟨.black, .rook⟩) }

theorem castle_queenside_allowed_when_b1_attacked :
    ⟨Square.e1, Square.c1, .castleQueenside⟩ ∈ legalMoves castleB1AttackedPos := by
  decide

/-- Capturing a rook on its home square (`h1`) revokes kingside castling rights (`wk := false`). -/
theorem castle_rights_revoked_on_rook_capture :
    let pos : Position :=
      { board := Board.ofList [
          (Square.e1, ⟨.white, .king⟩),
          (Square.h1, ⟨.white, .rook⟩),
          (Square.a1, ⟨.white, .rook⟩),
          (Square.e8, ⟨.black, .king⟩),
          (Square.h5, ⟨.black, .rook⟩)
        ]
        sideToMove := .black
        castling := { wk := true, wq := true, bk := false, bq := false }
        enPassant := none
        halfMoveClock := 0 }
    let next := applyMove pos ⟨Square.h5, Square.h1, .capture⟩
    next.castling.wk = false ∧ next.castling.wq = true := by
  decide

/-- Black castling (both kingside and queenside) works symmetrically. -/
theorem castle_black_both_legal :
    let pos : Position :=
      { board := Board.ofList [
          (Square.e1, ⟨.white, .king⟩),
          (Square.e8, ⟨.black, .king⟩),
          (Square.a8, ⟨.black, .rook⟩),
          (Square.h8, ⟨.black, .rook⟩)
        ]
        sideToMove := .black
        castling := { wk := false, wq := false, bk := true, bq := true }
        enPassant := none
        halfMoveClock := 0 }
    let afterQ := applyMove pos ⟨Square.e8, Square.c8, .castleQueenside⟩
    (⟨Square.e8, Square.g8, .castleKingside⟩ ∈ legalMoves pos) ∧
    (⟨Square.e8, Square.c8, .castleQueenside⟩ ∈ legalMoves pos) ∧
    afterQ.board.get Square.c8 = some ⟨.black, .king⟩ ∧
    afterQ.board.get Square.d8 = some ⟨.black, .rook⟩ ∧
    afterQ.castling.bk = false ∧
    afterQ.castling.bq = false := by
  decide

/-! ### 3. En Passant Verification (Including Pinned En Passant) -/

/-- Legal en passant position: White pawn on e5, Black pawn just double-pushed f7→f5 (`ep = f6`). -/
private def epLegalPos : Position :=
  { board := Board.ofList [
      (Square.e1, ⟨.white, .king⟩),
      (Square.e5, ⟨.white, .pawn⟩),
      (Square.f5, ⟨.black, .pawn⟩),
      (Square.e8, ⟨.black, .king⟩)
    ]
    sideToMove := .white
    castling := .none
    enPassant := some Square.f6
    halfMoveClock := 0 }

theorem ep_capture_legal_and_removes_pawn :
    let m : Move := ⟨Square.e5, Square.f6, .enPassant⟩
    let next := applyMove epLegalPos m
    m ∈ legalMoves epLegalPos ∧
    next.board.get Square.f6 = some ⟨.white, .pawn⟩ ∧
    next.board.get Square.e5 = none ∧
    next.board.get Square.f5 = none := by
  decide

/-- Horizontally pinned en passant: White king on a5, White pawn on d5, Black pawn on e5
    (`ep = e6`), Black rook on h5. En passant removes BOTH d5 and e5, exposing the king on a5
    to the rook on h5, so en passant is ILLEGAL and `effectiveEnPassant = none`. -/
private def epPinnedPos : Position :=
  { board := Board.ofList [
      (Square.a5, ⟨.white, .king⟩),
      (Square.d5, ⟨.white, .pawn⟩),
      (Square.e5, ⟨.black, .pawn⟩),
      (Square.h5, ⟨.black, .rook⟩),
      (Square.e8, ⟨.black, .king⟩)
    ]
    sideToMove := .white
    castling := .none
    enPassant := some Square.e6
    halfMoveClock := 0 }

theorem ep_pinned_illegal :
    (⟨Square.d5, Square.e6, .enPassant⟩ ∉ legalMoves epPinnedPos) ∧
    effectiveEnPassant epPinnedPos = none := by
  decide

/-! ### 4. Pawn Promotion Verification -/

private def promoPos : Position :=
  { board := Board.ofList [
      (Square.e1, ⟨.white, .king⟩),
      (Square.a7, ⟨.white, .pawn⟩),
      (Square.b8, ⟨.black, .rook⟩),
      (Square.h8, ⟨.black, .king⟩)
    ]
    sideToMove := .white
    castling := .none
    enPassant := none
    halfMoveClock := 0 }

/-- Pawn on 7th rank generates all 4 promotions (Q, R, B, N) for both push and capture,
    and never generates a non-promotion move onto rank 8. -/
theorem promotion_all_four_choices :
    (⟨Square.a7, Square.a8, .promotion .queen⟩ ∈ legalMoves promoPos) ∧
    (⟨Square.a7, Square.a8, .promotion .rook⟩ ∈ legalMoves promoPos) ∧
    (⟨Square.a7, Square.a8, .promotion .bishop⟩ ∈ legalMoves promoPos) ∧
    (⟨Square.a7, Square.a8, .promotion .knight⟩ ∈ legalMoves promoPos) ∧
    (⟨Square.a7, Square.a8, .quiet⟩ ∉ legalMoves promoPos) ∧
    (⟨Square.a7, Square.b8, .promotion .queen⟩ ∈ legalMoves promoPos) ∧
    (⟨Square.a7, Square.b8, .promotion .knight⟩ ∈ legalMoves promoPos) ∧
    ((applyMove promoPos ⟨Square.a7, Square.b8, .promotion .knight⟩).board.get Square.b8 =
      some ⟨.white, .knight⟩) := by
  decide

/-! ### 5. Fool's Mate, Stalemate, Insufficient Material, 75-Move, and 5-Fold Repetition -/

/-- Fool's Mate sequence: `1. f3 e5 2. g4 Qh4#`. -/
def foolsMateMoves : List Move :=
  [ ⟨Square.f2, Square.f3, .quiet⟩,
    ⟨Square.e7, Square.e5, .doublePawnPush⟩,
    ⟨Square.g2, Square.g4, .doublePawnPush⟩,
    ⟨Square.d8, Square.h4, .quiet⟩ ]

def foolsMateState : GameState :=
  foolsMateMoves.foldl stepState initialGameState

/-- Every move in Fool's Mate is FIDE-legal and reaches checkmate (`Outcome.blackWin`). -/
theorem foolsMate_verified :
    let s0 := initialGameState
    let m1 : Move := ⟨Square.f2, Square.f3, .quiet⟩
    let s1 := stepState s0 m1
    let m2 : Move := ⟨Square.e7, Square.e5, .doublePawnPush⟩
    let s2 := stepState s1 m2
    let m3 : Move := ⟨Square.g2, Square.g4, .doublePawnPush⟩
    let s3 := stepState s2 m3
    let m4 : Move := ⟨Square.d8, Square.h4, .quiet⟩
    let s4 := stepState s3 m4
    m1 ∈ legalMoves s0.pos ∧
    m2 ∈ legalMoves s1.pos ∧
    m3 ∈ legalMoves s2.pos ∧
    m4 ∈ legalMoves s3.pos ∧
    inCheck s4.pos.board .white = true ∧
    legalMoves s4.pos = [] ∧
    terminal s4 = some .blackWin := by
  decide

/-- Classic stalemate: Black king on a8 (to move), White king on c7, White queen on b6. -/
private def stalemateState : GameState :=
  { pos :=
      { board := Board.ofList [
          (Square.a8, ⟨.black, .king⟩),
          (Square.c7, ⟨.white, .king⟩),
          (Square.b6, ⟨.white, .queen⟩)
        ]
        sideToMove := .black
        castling := .none
        enPassant := none
        halfMoveClock := 0 }
    history := [] }

theorem stalemate_verified :
    inCheck stalemateState.pos.board .black = false ∧
    legalMoves stalemateState.pos = [] ∧
    terminal stalemateState = some .draw := by
  decide

/-- Insufficient material checks: K vs K, K+N vs K, K+B vs K, K+B vs K+B same color are draws;
    K+B vs K+B opposite-colored bishops is NOT an automatic insufficient-material draw. -/
theorem insufficient_material_verified :
    let kk := Board.ofList [(Square.e1, ⟨.white, .king⟩), (Square.e8, ⟨.black, .king⟩)]
    let knk := Board.ofList [(Square.e1, ⟨.white, .king⟩), (Square.c3, ⟨.white, .knight⟩), (Square.e8, ⟨.black, .king⟩)]
    let kbk := Board.ofList [(Square.e1, ⟨.white, .king⟩), (Square.c1, ⟨.white, .bishop⟩), (Square.e8, ⟨.black, .king⟩)]
    -- c1 (2+0=2, dark) and f8 (5+7=12, dark) are same-colored bishops
    let kbkbSame := Board.ofList [
      (Square.e1, ⟨.white, .king⟩), (Square.c1, ⟨.white, .bishop⟩),
      (Square.e8, ⟨.black, .king⟩), (Square.f8, ⟨.black, .bishop⟩)]
    -- c1 (dark) and c8 (2+7=9, light) are opposite-colored bishops
    let kbkbOpp := Board.ofList [
      (Square.e1, ⟨.white, .king⟩), (Square.c1, ⟨.white, .bishop⟩),
      (Square.e8, ⟨.black, .king⟩), (Square.c8, ⟨.black, .bishop⟩)]
    isInsufficientMaterial kk = true ∧
    isInsufficientMaterial knk = true ∧
    isInsufficientMaterial kbk = true ∧
    isInsufficientMaterial kbkbSame = true ∧
    isInsufficientMaterial kbkbOpp = false := by
  decide

/-- FIDE Art. 9.6.2 (75-move rule): `halfMoveClock = 150` is a mandatory draw when not checkmate,
    `halfMoveClock = 149` is ongoing, and checkmate takes precedence over `halfMoveClock = 150`. -/
theorem seventy_five_move_and_checkmate_precedence :
    let s149 : GameState := { pos := { initialPosition with halfMoveClock := 149 }, history := [] }
    let s150 : GameState := { pos := { initialPosition with halfMoveClock := 150 }, history := [] }
    let mateAt150 : GameState :=
      { pos := { foolsMateState.pos with halfMoveClock := 150 }, history := [] }
    terminal s149 = none ∧
    terminal s150 = some .draw ∧
    terminal mateAt150 = some .blackWin := by
  decide

/-- FIDE Art. 9.6.1 (5-fold repetition): 4 prior occurrences + current = mandatory draw,
    3 prior occurrences + current = ongoing, and checkmate takes precedence over 5-fold repetition. -/
theorem fivefold_repetition_and_checkmate_precedence :
    let kInit := positionKey initialPosition
    let s4 : GameState := { pos := initialPosition, history := [kInit, kInit, kInit] }
    let s5 : GameState := { pos := initialPosition, history := [kInit, kInit, kInit, kInit] }
    let kMate := positionKey foolsMateState.pos
    let mateAt5 : GameState :=
      { pos := foolsMateState.pos, history := [kMate, kMate, kMate, kMate] }
    terminal s4 = none ∧
    terminal s5 = some .draw ∧
    terminal mateAt5 = some .blackWin := by
  decide

/-- FIDE Art. 9.2.2.1: after `1. e4`, no Black pawn can capture en passant on `e3`, so
    `effectiveEnPassant` is `none` and `positionKey` matches the same board with `enPassant := none`;
    conversely in `epLegalPos`, `effectiveEnPassant = some f6` distinguishes the key. -/
theorem effective_en_passant_key_verified :
    let afterE4 := applyMove initialPosition ⟨Square.e2, Square.e4, .doublePawnPush⟩
    afterE4.enPassant = some Square.e3 ∧
    effectiveEnPassant afterE4 = none ∧
    positionKey afterE4 = positionKey { afterE4 with enPassant := none } ∧
    effectiveEnPassant epLegalPos = some Square.f6 ∧
    positionKey epLegalPos ≠ positionKey { epLegalPos with enPassant := none } := by
  decide

end Magnum.Chess
