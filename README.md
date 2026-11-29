# Lean for Chess

A Lean 4 project formalizing the rules and state of standard 8×8 chess. The project focuses on making chess positions, moves, and selected rule outcomes precise enough for machine-checked proofs.

It also includes Perft results and rule-specific examples that help check the move generator against established chess benchmarks.

## Scope

The core formalization models:

- Chess pieces, squares, boards, positions, and game history.
- Legal move generation, including castling, en passant, and promotion.
- Check, checkmate, and stalemate.
- The modeled automatic-draw conditions: fivefold repetition, the 75-move rule, and an explicit insufficient-material predicate.

## Verified examples

The Lean proofs include:

- Initial-position Perft(1) = 20 and Perft(2) = 400.
- Kiwipete Perft(1) = 48.
- CPW Position 3 Perft(1) = 14 and Perft(2) = 191.
- Examples covering castling, en passant legality, promotion, checkmate, stalemate, and automatic-draw conditions.

## Build

Install Lean using [elan](https://github.com/leanprover/elan), then run:

```sh
lake build
```

The toolchain version is pinned in `lean-toolchain`. The core Lean project has no external Lean package dependencies.

## Project layout

```text
Magnum/
├── Basic.lean
├── Chess.lean
└── Chess/
    ├── Types.lean
    ├── Board.lean
    ├── Move.lean
    ├── Attacks.lean
    ├── Rules.lean
    ├── Termination.lean
    ├── Initial.lean
    └── Perft.lean
```

`Magnum/Chess.lean` is the public import for the chess formalization. `Magnum.lean` is the package-level entry point.
