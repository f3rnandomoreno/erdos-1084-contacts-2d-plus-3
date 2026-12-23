# Referees' programs

Two separate AI agents (Claude) refereed this work. Their code is unchanged, with comments in Spanish; only internal file names in the header comments of `first/` were replaced. `run_checks.sh` does not run them and the proof does not use them.

## first/ (reviewed the draft of the proof)

It found two missing one-line cases and lowered the range from d >= 14 to d >= 10.

| File | What it does |
|---|---|
| `recuento.py` | integer check of the count without the term max(0, i+w-d-1); run `python3 recuento.py 10 60` (failures for d <= 13 are expected) |
| `extension.py` | the same check with that term; no failures for 10 <= d <= 400 |
| `construccion_A.py` | the construction with rational intervals; run `python3 construccion_A.py 5 10 15 24 40` |
| `ensayo_D1.py`, `control_D1.py` | floating-point test of Lemmas 8 and 9, and its negative controls (need numpy) |

## second/ (reviewed the paper, with no knowledge of the first review)

It found no step that does not follow. Its five minor objections are corrected in the paper.

| File | What it does |
|---|---|
| `mi_aritmetica.py` | its own integer check, written before opening `code/bounds.py`; reproduces Table 1, the example d = 15 and the failures at d = 9 |
| `mi_construccion.py`, `ej15.py` | the construction to 80 digits, and the example d = 15 |
| `anidamiento.cpp` | Lemmas 8 and 9 on 684,439 weighted graphs, no violation |
| `libre.cpp`, `reticulo.cpp` | heuristic searches for more contacts; none exceeded the formula for d >= 5 |
| `d3_n6.py`, `d4_n11.py` | exact configurations: a second extremal set for d = 3, n = 6, and f_4(11) >= 37 |
