Repository: https://github.com/palmentropyc/erdos-123

**Note on status:** The original printed Erdős Problem #123 ($d$-completeness of $S(a,b,c)=\{a^i b^j c^k : i,j,k \ge 0\}$ for pairwise coprime $a,b,c>1$) was already resolved affirmatively by others in 2026 (GPT 5.6 prompted by C. Snyder, Lean-formalized by B. Alexeev / Star Fleet Math; and independently in single-band form by A. Shakov, C. Kudiba, D. Vidal, and E. Hou). This is an unconditional partial advance extending #123 beyond pairwise coprimality.

### Statement

A set $S \subseteq \mathbb{Z}_{\ge 1}$ is *$d$-complete* if every sufficiently large integer is a sum of distinct elements of $S$, none dividing another (a divisibility antichain). Erdős Problem #123 asks whether $S(a,b,c)=\{a^i b^j c^k : i,j,k \ge 0\}$ is $d$-complete for pairwise coprime $a,b,c>1$. It is folklore that $\gcd(a,b,c)=1$ alone fails (e.g., $(6,10,15)$ fails mod $3$). We determine the exact arithmetic boundary of $d$-completeness when pairwise coprimality is dropped.

### Known

- Erdős–Lewin (1996) classified rank-2 coprime $S(m,b)$ ($d$-complete iff $\{m,b\}=\{2,3\}$) and proved special triples including $(3,5,7)$; Ma–Chen (2016) and Chen–Yu (2023) proved wider pairwise-coprime families.
- In 2026, Snyder / Alexeev (`plby/lean-proofs`) settled #123 for all pairwise coprime $a,b,c>1$, and Shakov–Kudiba–Vidal–Hou (`antoshashakov/Principia-Math-Solutions`) proved single-band coverage in $S(a,b,c) \cap [x, \rho x)$ for $1 < \rho < \min(a,b,c)$.
- Prior EPAD partials on #123 give exact thresholds for six pairwise-coprime triples (`3u1hwx`) and a conditional multiplicity/exponent-cap theorem (`lu1ngs`).

### Result

We prove three unconditional all-parameter theorems completely by hand in `PROOF.md`:

1. **Theorem 1 (Universal Modular Obstruction, all $k \ge 2$).** Let $a_1,\dots,a_k > 1$. If $g=\gcd(a_1,\dots,a_k)>1$, no $n>1$ with $g \nmid n$ is $d$-representable in $S(a_1,\dots,a_k)$. If $\gcd(a_1,\dots,a_k)=1$, set $d_j=\gcd(\{a_i:i \neq j\})$ and $r_j=\operatorname{ord}_{d_j}(a_j)$. Every $d$-representable $n \ge 1$ satisfies $n \bmod d_j \in \{0\} \cup \langle a_j \bmod d_j \rangle$. Hence whenever $d_j>1$ is composite, or $d_j=p$ is prime and $a_j$ is not a primitive root mod $p$, all $d_j - 1 - r_j \ge 1$ omitted residue classes mod $d_j$ (natural density $\ge 1/d_j$) contain zero $d$-representable positive integers, so $S(a_1,\dots,a_k)$ is not $d$-complete.

2. **Theorem 2 (Complete Classification of Star-Coprime Triples).** Let $a,b,c > 1$ satisfy $\gcd(a,b)=\gcd(b,c)=1$ and set $d=\gcd(a,c) \ge 1$. Then $S(a,b,c)$ is $d$-complete **if and only if** one of the following holds:
   - (1) $d = 1$ (pairwise coprime; Erdős #123);
   - (2) $a, c$ are multiplicatively independent, $d = p$ is prime, and $b$ is a primitive root mod $p$;
   - (3) $(\min(a,c),\max(a,c),b)$ equals $(2,2^s,3)$ or $(3,3^s,2)$ for some $s \ge 1$ ($S(a,b,c)=S(2,3)$).

3. **Proposition 3 (Failure of Uniform Single-Band Coverage for $d \ge 2$).** Whenever $\gcd(a,b)=\gcd(b,c)=1$, $d=\gcd(a,c)=p \ge 2$ is prime, and $1 < \rho < b$, the band $B_x = S(a,b,c) \cap [x,\rho x)$ has all elements divisible by $p$ for every $x \in (b^j, b^{j+1}/\rho)$ (logarithmic density $1-\log_b \rho > 0$), missing all $n \not\equiv 0 \pmod p$; for $p \ge 3$, $B_x$ misses at least $(p-2)/p$ of all integers at *every* scale $x>0$. Thus $d$-completeness extends past $d=1$ while uniform single-band coverage breaks down immediately.

### Method

Theorem 1 uses that an antichain contains at most one pure power $a_j^e$. Theorem 2's necessity combines Theorem 1 with a self-contained proof of Erdős–Lewin's rank-2 theorem (Lemma 2.1). For Case (2) sufficiency, we adapt Snyder's radix-AP / homogeneous-radix / face-correction / interior-shell method (`plby/lean-proofs`) with three new mechanisms for the shared prime $p$:
- **Weight Separation (Lemma 2.3):** Positive prime weights $\omega_q > 0$ yield a valuation functional $\Lambda$ (whose level sets are automatically antichains, even when $c \mid a$) with $\Lambda(B)=\Lambda(X_1)=\Omega_0$, $X_1 < B$, and $B^{\Omega_2} < x_2^{\Omega_0}$, giving coprime bases $A=B^W < B'=X_1 x_2^{u_0}$ on the same $\Lambda$-level.
- **Two-Stage Correction (Lemma 2.6):** Factoring the AP step $q\Delta = p^{e_*} M_*$ ($p \nmid M_*$), three boundary faces on level $D_M$ satisfy $\gcd(g_1,g_2,g_3,M_*)=1$ and cover all residues mod $M_*$ with $v_p \ge e_*$; a $p$-adic prefix $Z=\{z_t\}$ ($z_t=c^t b^{j_t}$ if $u>1$; $z_t=a^{q_t}c^{r_t}b^{j_t}$ with $t=\alpha q_t+r_t$ if $u=1$) clears all digits mod $p^{e_*}$ via $b$ primitive root mod $p$, while $j_t > R N_M$ and $a^\alpha c^\alpha \mid q$ prevent divisibility collisions.
- **Star-Coprime Induction (Lemma 2.7):** Dividing by $b$ with multiplicative density of $\{x_1^{\varphi(b)u} x_2^{\varphi(b)w}\}$ extends $[N_0, R_{\text{ind}} N_0]$ to all $n \ge N_0$.

### How to check

Run `sh run_all.sh` (pure Python 3 stdlib, < 1 s). Two independent scripts (`verify_all.py`, `verify_independent.py`; zero `assert`) verify all constructive lemmas on 10 star-coprime triples (covering $u=1, \alpha \ge 2$, $a>c$, Wieferich $b=8 \pmod 9$, and $(6,8)$ where uniform weights fail), exhaustive radix-$B$ bijectivity, homogeneous-radix intervals, exhaustive obstructions (forward bitmask vs. backward DFS), positive finite witnesses, Proposition 3, and 8 negative controls.

### What is not ours

The pairwise-coprime case $d=1$ (Snyder/Alexeev 2026; Shakov–Kudiba–Vidal–Hou 2026), the radix/AP/face/shell proof pattern adapted from Snyder (`plby/lean-proofs`), and the rank-2 classification Lemma 2.1 (Erdős–Lewin 1996).

### Status

Unconditional all-parameter partial result extending Erdős #123. Rank-3 triples with 2 or 3 shared primes satisfying Theorem 1 (e.g. $(6,2,15)$, $(6,14,15)$, $(6,26,39)$) remain open. Written by Google Gemini in Antigravity; not reviewed by a human mathematician.
