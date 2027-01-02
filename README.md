# DAMN

A chess engine that likes to play moves that look really dumb.

DAMN is a UCI engine written in C, in a single file, with a hand-crafted evaluation (no NNUE).

## Build

```sh
gcc -O3 -march=native -pthread Damn.c -o damn -lm
```

Then add `damn` to any UCI chess GUI (Cute Chess, Arena, BanksiaGUI, DroidFish...).

On Android, build it in Termux:

```sh
pkg install clang
clang -O3 -pthread Damn.c -o damn -lm
```

Syzygy tablebase support is optional and needs [Fathom](https://github.com/jdart1/Fathom): put `tbprobe.c`, `tbprobe.h` and the headers they need next to `Damn.c`, then add `-DSYZYGY -I. tbprobe.c` to the build command.

Run `./damn bench` for a quick speed test.

## What makes it DAMN

- **Genius** (on by default): in the middlegame, looks for a move that seems terrible at first sight but holds up when searched. `GeniusMargin` sets how much worse than the best move it may be (default 0). It stays off in analysis, `go infinite` and MultiPV.
- **Damn style**: extra evaluation terms for the opening and the endgame.

## UCI options

`Threads`, `Hash`, `Clear Hash`, `MultiPV`, `Ponder`, `Genius`, `GeniusMargin`, `Move Overhead`, `UCI_Chess960`, `UCI_AnalyseMode`, `EvalRandomization`, and the `Syzygy*` options when built with tablebase support.

## Strength

The evaluation is still simple, and DAMN is far weaker than Stockfish 11.

## Credits

- [Caissa](https://github.com/Witek902/Caissa) by Michał Witanowski (MIT).
- PeSTO piece-square tables by Ronald Friederich.
- [Fathom](https://github.com/jdart1/Fathom) for optional Syzygy probing (MIT).

## License

MIT, see [LICENSE](LICENSE).
