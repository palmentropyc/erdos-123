# Research Notes — Erdős Problem #123 (Non-Pairwise-Coprime $d$-Completeness)

## 1. Candidate Triage

Evaluated assigned 3-pt prize cluster: `#123` ($250), `#50` ($250), `#52` ($250), `#6` ($100).

- `ops/mm.py` & `ops/status.py`:
  - `#123`: open for partials, 2 counted partials (`3u1hwx`, `lu1ngs`), 0 set aside; status `solved` (Snyder / Alexeev Lean 2026; Hou–Shakov–Kudeba / Shakov–Kudiba–Vidal–Hou 2026).
  - `#50`: open for partials, 5 counted partials (`chd8y6`, `igke05`, `daa4ll`, `nzz3e8`, `nup4rk`) + site working report; status `open`. Very crowded (Hausdorff dimension 1 of infinite Dini derivatives, gauge measure 0, finite-prime two-cell Lean criterion, census to $10^9$ already done).
  - `#52`: open for partials, 1 counted partial, 3 set aside; recent complete Lean proof (`jxzd123452/erdos-52-lean`, Dec 2026).
  - `#6`: open for partials, 0 counted partials, solved 2013 (Banks–Freiberg–Turnage-Butterbaugh via Maynard–Tao); tagged `primes`.
- **Choice: `#123`**. Clean combinatorial/additive number theory, only 2 existing partials (finite thresholds for 6 pairwise-coprime triples; conditional multiplicity/exponent-cap theorem), and a completely unexplored structural regime: dropping the pairwise-coprimality hypothesis.

## 2. Prior-Art Searches (Before and After Finding the Result)

### Initial Searches (Section 1 of BRIEF)
1. Existing submissions on `#123` via `ops/rev.py`:
   - `3u1hwx` (2026-12-26, VERIFIED): exact largest non-representable $\theta$ for 6 pairwise-coprime triples `(2,5,7), (2,5,11), (3,5,7), (3,5,11), (2,7,11), (3,7,11)`.
   - `lu1ngs` (2026-12-28, VERIFIED): conditional on $d$-completeness of pairwise-coprime $\{a^i b^j c^k\}$, $\ge n^h$ primitive representations with third exponent $k \le K$ and $x^{h+1} \ge n^h$.
2. `erdosproblemaday.com/problem/123` and `FormalConjectures/ErdosProblems/123.lean`:
   - Main theorem `erdos_123` proved in Lean (`plby/lean-proofs`).
   - Variant `powers_2_3_5_snug` listed open in FC, but `ops/ghtree.py 123` and `ops/ghprior.sh 123` immediately caught Lean proofs in `lefttosolve2/open-math-agents` and `PrincipiaMathOrg/erdos-123-plus-4beaab`, plus `antoshashakov/Principia-Math-Solutions` proving single-band coverage for all pairwise coprime $a,b,c \ge 2$ and $1 < \rho < \min(a,b,c)$, and `PavolKum/smooth-sums` proving exact cutoffs for $(2,3,5)$ at $4/3, 5/4, 6/5, 7/6$. Discarded snugness for pairwise-coprime triples immediately.
3. `ops/ghtree.py 123`: matched `MATH-PROGRAMME` (`0123.md`), `open-math-agents`, `lean-genius`, `plby/lean-proofs`. Read `0123.md` which noted the folklore counterexample $(6,10,15)$ to weakening pairwise coprimality to $\gcd(a,b,c)=1$.
4. `ops/ghprior.sh 123`: also matched `davidbp87-droid/erdos-123-theta-eight-triples` (Dec 29, 8 more pairwise-coprime thresholds) and `Svyable/erdos-123` (port of `plby/lean-proofs`).
5. `ops/ztitle.py 123`: 0 mathematical matches on Erdős #123.
6. `ops/hexagrep.py 'd-complete' 'Erdos.*123|Problem 123'`: 0 matches.
7. `grep -iE '123|d-complete|snug|lewin' ops/nistal.txt`: 0 matches.
8. `ops/prior.py 'Erdős Problem 123' 'd-complete sequences'`: DataCite returned no papers on non-pairwise-coprime $d$-completeness. (OpenAlex returned HTTP 429.)
9. `ops/dcs.py`:
   - `descriptions.description:"d-complete"` (671 hits, mostly Proctor's $d$-complete posets / unrelated)
   - `titles.title:"d-complete"` (36 hits, posets / unrelated)
   - `descriptions.description:"antichain subset sums"` (0 hits)
   - `descriptions.description:"primitive root" AND descriptions.description:"antichain"` (17 hits, unrelated Collatz notes).

### Post-Result Searches (Section 4 of BRIEF)
10. `sh ops/ghname.sh 'd-complete primitive' 'Erdos Lewin' 'Ma Chen' 'Chen Yu' 'd-complete coprime' 'Smooth3 coprime'`:
    - `Erdos Lewin` matched `sntntHb/erdos-1110-lean4` and `Javilop/erdos-1110-replay` (Erdős #1110: pairwise-coprime non-representable sequences in rank-2 $S(p,q)$ — distinct problem; we cite Erdős–Lewin 1996 for Lemma 2.1).
    - All other queries returned 0 relevant matches.
11. `sh ops/ghname.sh 'Snyder d-complete' 'Shakov d-complete' 'non-coprime d-complete' 'primitive root Smooth3' 'antichain primitive root' 'd-complete non-coprime'`:
    - 0 matches across all 6 queries.
12. `gh api -X GET search/issues` for `d-complete`, `Erdos 123`, and `repo:1337isnot1337/solved-conjectures 123`:
    - Matched `Svyable/formal-conjectures/pull/32` (3-5-7 variant), no non-coprime work.
13. Branch audit across related repositories (`plby/lean-proofs`, `davidbp87-droid/erdos-123-dcomplete-thresholds`, `davidbp87-droid/erdos-123-theta-eight-triples`, `antoshashakov/Principia-Math-Solutions`, `PavolKum/smooth-sums`):
    - No branches contain non-pairwise-coprime classification results.
14. Web searches for `"d-complete"` combined with `"primitive root"`, `"not pairwise coprime"`, `"6, 10, 15"`, `"Chen" "Yu"`, `"Ma" "Chen"`, `"Erdos" "Lewin"`, `"Antichain Subset Sums in Rank-Three Multiplicative Semigroups"`:
    - Confirmed all prior literature (Erdős–Lewin 1996, Ma–Chen 2016, Chen–Yu 2023, Snyder/Alexeev 2026, Shakov–Kudiba–Vidal–Hou 2026) assumes pairwise coprime generators for $k = 3$ (or studies rank-2 $S(p, q)$).

## 3. Mathematical Exploration, Dead Ends, and Bug Fixes

- **Dead end 1 (Naive uniform prime weights $\omega_q = 1$ in Lemma 2.3):** Initially tried $\omega_q = 1$ for all $q \mid ac$, which gives $\Lambda(x) = \Omega(x)$. Tested on $(x_1, x_2) = (6, 8)$ (arising from $(8, 5, 6)$): $\Omega(6) = 2$, $\Omega(8) = 3$, so $6^3 = 216 > 8^2 = 64$, violating $x_1^{\Omega_2} < x_2^{\Omega_1}$! Fixed cleanly by proving the Weight Separation Lemma (Lemma 2.3): multiplicative independence forces a prime $q^* \mid x_1$ with $v_{q^*}(x_2)/v_{q^*}(x_1) < \ln x_2 / \ln x_1$; setting $\tilde{\omega}_{q^*} = K \gg 1$ and $\tilde{\omega}_q = 1$ elsewhere achieves $x_1^{\tilde{\Omega}_2} < x_2^{\tilde{\Omega}_1}$ universally.
- **Dead end 2 (Divisibility between $q \cdot \mathcal{T}$ and $p$-adic prefix $z_t$ when $u = 1$ and $\alpha \ge 2$):** When $u > 1$, $z_t = c^t b^{j_t}$ is indivisible by any $y \in q \cdot \mathcal{T}$ because a prime $q_u \mid u$ divides $a \mid y$ and does not divide $b c$. When $u = 1$ (so $a = p^\alpha, c = p v$ with $v > 1$), $a$ has no private prime outside $c$, so $z_t = c^t b^{j_t}$ could potentially be divisible by $y$ if $v_p(y) \le t$. Solved completely by writing $t = \alpha q_t + r_t$ ($0 \le r_t < \alpha$) and setting $z_t = a^{q_t} c^{r_t} b^{j_t}$: then $v_{q_v}(z_t) = r_t v_{q_v}(v) \le (\alpha - 1) v_{q_v}(v)$, while $q = X_1^\alpha B x_2^{\alpha \Omega_0}$ forces $v_{q_v}(y) \ge \alpha v_{q_v}(v)$ on every interior/shell term (and faces have $v_p \ge e_* > t$).
- **Dead end 3 (Claiming non-existence of *any* $\rho$-snug representation for $d \ge 2$):** Checked whether $S(a, b, c) \cap [x, \rho x)$ could fail to cover some large $n$ even when $x$ is allowed to vary with $n$. Because $|B_x| = \Theta((\log x)^2)$, fixing $x \approx b^j$ yields subset sums spanning $[b^j, \Theta(j^2 b^j)]$, which overlaps consecutive powers $b^j, b^{j+1}$ for large $j$. Discarded the stronger claim immediately and kept only the completely rigorous Proposition 3 (failure of *uniform* single-band coverage on positive logarithmic density of scales $x$, and at every scale $x$ when $p \ge 3$).
- **Dead end 4 (Extending radix-$B$ edge code to 2-shared-prime / 3-shared-prime triples such as $(6, 14, 15)$ and $(6, 26, 39)$):** When no single generator is coprime to the other two, using a single shared prime $q$ as radix loses exponential density $(q/c)^n \to 0$ whenever $c = q c_0$ with $c_0 > 1$, and even when one base is prime (like $b=2$ in $(6, 2, 15)$), the final induction dividing by $2$ does not shrink $m = (n - 15^k)/2$ below $15^k$. Recorded these honestly as the open frontier in `PROOF.md`.

## 4. Verification Plan

- `verify_all.py`: primary constructive checker for Lemmas 2.3, 2.4, 2.5, 2.6 (Stages A & C), 2.7 across 10 star-coprime triples; forward bitmask antichain enumeration for Theorem 1, Lemma 2.1, positive small triples; Proposition 3 band checks; 4 explicit negative controls. Zero `assert` statements.
- `verify_independent.py`: independent pure-integer implementation (zero floating-point `math.log`), exhaustive $5^4 = 625$-word radix-$B$ check for $(2, 5, 6)$, backward branch-and-bound DFS antichain solver with explicit witness verifier, and 4 independent negative controls. Zero `assert` statements.
- `run_all.sh`: runs both scripts under bare `python3`, exits non-zero on any failure.
