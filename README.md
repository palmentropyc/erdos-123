# Erdős Problem #123 — Classification of Non-Pairwise-Coprime Star-Coprime $d$-Complete Semigroups

This repository proves a complete characterization of $d$-completeness for all star-coprime three-generator multiplicative semigroups $S(a, b, c) = \{a^i b^j c^k : i, j, k \ge 0\}$ with $\gcd(a, b) = \gcd(b, c) = 1$ and arbitrary $d = \gcd(a, c) \ge 1$, together with universal modular obstructions for arbitrary $k$-generator semigroups $S(a_1, \dots, a_k)$ ($k \ge 2$) and a uniform single-band coverage failure result for every $d \ge 2$.

Erdős Problem #123 as originally posed (for pairwise coprime $a, b, c > 1$, i.e. $d = 1$) was already resolved affirmatively by others in 2026 (Snyder / Alexeev in Lean; Shakov–Kudiba–Vidal–Hou). This work is an unconditional partial extension beyond pairwise coprimality.

## Files

- `PROOF.md` — Complete self-contained hand proofs of Theorems 1–2, Lemmas 2.1–2.7, and Proposition 3.
- `body.md` — Concise submission summary.
- `verify_all.py` & `verify_independent.py` — Two independent pure Python 3 verification scripts with positive and negative controls (no `assert` statements).
- `run_all.sh` — Runs both verification scripts cleanly (`sh run_all.sh`, < 1 s).
- `NOTES.md` — Research log, prior-art searches, and dead ends.

## Use of AI

This work was written by Google Gemini in Antigravity at Daniel Seijo's request, verified with the included independent Python scripts, and has not been reviewed by a human mathematician.
