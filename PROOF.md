# Beyond Pairwise Coprimality in Erdős Problem #123: Complete Classification of Star-Coprime $d$-Complete Semigroups

## 1. Context and Problem Statement

For integers $a_1, \dots, a_k > 1$, define the multiplicative semigroup
$$S(a_1, \dots, a_k) := \left\{ a_1^{e_1} \cdots a_k^{e_k} : e_1, \dots, e_k \in \mathbb{Z}_{\ge 0} \right\} \subseteq \mathbb{Z}_{\ge 1}.$$
A finite set $A \subset \mathbb{Z}_{\ge 1}$ is a *divisibility antichain* (or *primitive set*) if $x \nmid y$ for all distinct $x, y \in A$. A positive integer $n$ is *$d$-representable* in $S$ if $n = \sum_{x \in A} x$ for some finite divisibility antichain $A \subset S$. The set $S$ is *$d$-complete* (Erdős–Lewin [ErLe96]) if every sufficiently large integer is $d$-representable in $S$.

**Status of the original printed problem.** Erdős Problem #123 asks whether $S(a, b, c)$ is $d$-complete for all pairwise coprime integers $a, b, c > 1$. That printed question has **already been resolved in the affirmative by others in 2026**: an elementary radix-and-van-der-Waerden proof was found by GPT 5.6 prompted by C. Snyder and formalized in Lean 4 by B. Alexeev / Star Fleet Math (`plby/lean-proofs`), and an independent Fourier / local central limit theorem proof establishing single-band coverage in $[x, \rho x)$ for every $1 < \rho < \min(a, b, c)$ was given by A. Shakov, C. Kudiba, D. Vidal, and E. Hou (`antoshashakov/Principia-Math-Solutions`). Earlier partial cases were proved by Erdős–Lewin [ErLe96], Ma–Chen [MaCh16], and Chen–Yu [ChYu23]. Two partial results have also been verified on Erdős Problem a Day: exact thresholds for six pairwise-coprime triples (submission `3u1hwx`) and a conditional multiplicity/exponent-cap theorem assuming $d$-completeness of pairwise-coprime $S(a,b,c)$ (submission `lu1ngs`).

**What this note proves.** It is classical folklore in the problem statement that replacing pairwise coprimality by collective coprimality $\gcd(a, b, c) = 1$ fails, with the standard counterexample $(6, 10, 15)$. However, the exact boundary between $d$-complete and non-$d$-complete triples without pairwise coprimality has not been classified. We prove three unconditional all-parameter theorems by hand:

1. **Theorem 1 (Universal Modular Obstruction, all $k \ge 2$).** Necessary arithmetic conditions on arbitrary $S(a_1, \dots, a_k)$, giving a positive-density union of congruence classes containing zero $d$-representable positive integers whenever any $(k-1)$-wise greatest common divisor fails to be $1$ or a prime for which the remaining generator is a primitive root.
2. **Theorem 2 (Complete Classification of Star-Coprime Triples).** For *every* triple of integers $a, b, c > 1$ with $\gcd(a, b) = \gcd(b, c) = 1$ and arbitrary $d = \gcd(a, c) \ge 1$, a complete if-and-only-if characterization of when $S(a, b, c)$ is $d$-complete. In particular, every rank-3 star-coprime triple with $d = p$ prime and $b$ a primitive root modulo $p$ is $d$-complete—extending Erdős #123 cleanly past pairwise coprimality.
3. **Proposition 3 (Failure of Uniform Single-Band Coverage for $d \ge 2$).** In sharp contrast to the pairwise-coprime local limit theorem of Shakov–Kudiba–Vidal–Hou, whenever $d = \gcd(a, c) = p \ge 2$ and $1 < \rho < b$, single-band coverage fails on a set of scales $x$ of positive logarithmic density $1 - \log_b \rho$ (and for $p \ge 3$ fails at *every* scale $x$), even when $S(a, b, c)$ is $d$-complete by Theorem 2.

Every theorem and lemma below is proved completely by hand, with zero unproved external inputs beyond standard elementary number theory (Euler's theorem, Bézout's identity, CRT, Dirichlet's approximation theorem) and van der Waerden's theorem. Two independent pure-Python verification scripts (`verify_all.py` and `verify_independent.py`) validate the constructive lemmas, obstructions, and controls on concrete families.

---

## 2. Main Statements

### Theorem 1 (Universal Modular Obstruction for $S(a_1, \dots, a_k)$)
Let $k \ge 2$ and let $a_1, \dots, a_k > 1$ be integers.
1. If $g := \gcd(a_1, \dots, a_k) > 1$, then no integer $n > 1$ with $g \nmid n$ is $d$-representable in $S(a_1, \dots, a_k)$.
2. Assume $\gcd(a_1, \dots, a_k) = 1$. For each $j \in \{1, \dots, k\}$, let $d_j := \gcd(\{a_i : i \neq j\})$, and let $r_j := \operatorname{ord}_{d_j}(a_j)$ denote the multiplicative order of $a_j$ modulo $d_j$ (note $\gcd(a_j, d_j) = 1$). Then every $d$-representable integer $n \ge 1$ satisfies
   $$n \bmod d_j \in \{0\} \cup \langle a_j \bmod d_j \rangle \subseteq \mathbb{Z}/d_j\mathbb{Z}.$$
   Consequently, if $d_j > 1$ is composite or if $d_j = p$ is prime and $a_j$ is not a primitive root modulo $p$, then the set of unrepresentable positive integers contains the union of all $d_j - 1 - r_j \ge 1$ congruence classes modulo $d_j$ outside $\{0\} \cup \langle a_j \bmod d_j \rangle$ (which has natural density $(d_j - 1 - r_j)/d_j \ge 1/d_j > 0$, and at least $(d_j - 1 - \varphi(d_j))/d_j$ from non-unit classes alone when $d_j$ is composite), and $S(a_1, \dots, a_k)$ is not $d$-complete.

In particular, for $k = 3$: if $S(a, b, c)$ is $d$-complete, then $\gcd(a, b, c) = 1$ and every pairwise greatest common divisor $d = \gcd(x, y) > 1$ among $\{a, b, c\}$ must be a prime $p$ for which the remaining generator $z$ is a primitive root modulo $p$.

### Theorem 2 (Complete Classification of Star-Coprime Triples)
Let $a, b, c > 1$ be integers such that $\gcd(a, b) = \gcd(b, c) = 1$, and set $d := \gcd(a, c) \ge 1$. Then $S(a, b, c)$ is $d$-complete **if and only if** one of the following mutually exclusive conditions holds:
1. $d = 1$ (the pairwise-coprime regime of Erdős #123; note $d = 1$ forces $a, c$ to be multiplicatively independent);
2. $a$ and $c$ are multiplicatively independent (i.e., $a^x = c^y$ with $x, y \in \mathbb{Z}_{\ge 0}$ implies $x = y = 0$), $d = p$ is prime, and $b$ is a primitive root modulo $p$;
3. either $(\min(a, c), \max(a, c), b) = (2, 2^s, 3)$ or $(\min(a, c), \max(a, c), b) = (3, 3^s, 2)$ for some integer $s \ge 1$ (in which case $S(a, b, c) = S(2, 3)$).

### Proposition 3 (Failure of Uniform Single-Band Coverage for $d \ge 2$)
Let $a, b, c > 1$ satisfy $\gcd(a, b) = \gcd(b, c) = 1$ and $d = \gcd(a, c) = p \ge 2$ prime. Fix any real $\rho \in (1, b)$, and for $x > 0$ let $B_x := S(a, b, c) \cap [x, \rho x)$.
1. For every integer $j \ge 0$ and every real $x \in (b^j, b^{j+1}/\rho)$ (a set of scales of logarithmic density $1 - \log_b \rho > 0$), every element of $B_x$ is divisible by $p$, so no integer $n \not\equiv 0 \pmod p$ is a subset sum of $B_x$.
2. For *every* real $x > 0$, $B_x$ contains at most one pure power of $b$. Consequently, when $p \ge 3$, for every $x > 0$ the subset sums of $B_x$ occupy at most two residue classes modulo $p$, missing at least $(p - 2)/p$ of all integers.

---

## 3. Proof of Theorem 1

**Part 1.** Suppose $g = \gcd(a_1, \dots, a_k) > 1$. Every element $a_1^{e_1} \cdots a_k^{e_k} \in S(a_1, \dots, a_k)$ other than $1$ has $\sum e_i \ge 1$, hence is divisible by $g$. If $A \subset S(a_1, \dots, a_k)$ is a divisibility antichain containing $1$, then $A = \{1\}$ (since $1$ divides every positive integer), giving sum $1$. If $1 \notin A$, then $g \mid x$ for all $x \in A$, so $g \mid \sum_{x \in A} x$. Hence no integer $n > 1$ with $g \nmid n$ is $d$-representable.

**Part 2.** Assume $\gcd(a_1, \dots, a_k) = 1$, fix $j \in \{1, \dots, k\}$, and let $d_j = \gcd(\{a_i : i \neq j\}) > 1$. Since $\gcd(a_1, \dots, a_k) = 1$, we have $\gcd(a_j, d_j) = 1$. Any element $x = a_1^{e_1} \cdots a_k^{e_k} \in S(a_1, \dots, a_k)$ with $\sum_{i \neq j} e_i \ge 1$ is divisible by $a_i$ for some $i \neq j$, hence divisible by $d_j$. The only elements of $S(a_1, \dots, a_k)$ not of this form are the pure powers $a_j^e$ ($e \ge 0$). Since any two distinct pure powers $a_j^{e_1}, a_j^{e_2}$ satisfy $a_j^{\min(e_1, e_2)} \mid a_j^{\max(e_1, e_2)}$, a divisibility antichain $A \subset S(a_1, \dots, a_k)$ contains **at most one** pure power of $a_j$.

Therefore, modulo $d_j$, the sum $\sum_{x \in A} x$ is congruent either to $0$ (if $A$ contains no pure power of $a_j$) or to $a_j^e$ for some $e \ge 0$ (if $A$ contains the unique pure power $a_j^e$). Hence
$$\sum_{x \in A} x \bmod d_j \in \{0\} \cup \langle a_j \bmod d_j \rangle.$$
Since $\gcd(a_j, d_j) = 1$, we have $\langle a_j \bmod d_j \rangle \subseteq (\mathbb{Z}/d_j\mathbb{Z})^\times$, so $|\{0\} \cup \langle a_j \bmod d_j \rangle| = 1 + r_j \le 1 + \varphi(d_j)$.
- If $d_j > 1$ is composite, then $\varphi(d_j) \le d_j - 2$ (every integer $u \in \{1, \dots, d_j - 1\}$ with $\gcd(u, d_j) > 1$ is neither $0$ nor a unit mod $d_j$), so $d_j - 1 - r_j \ge d_j - 1 - \varphi(d_j) \ge 1$.
- If $d_j = p$ is prime and $a_j$ is not a primitive root modulo $p$, then $r_j < p - 1$, so $d_j - 1 - r_j = p - 1 - r_j \ge 1$.

Notice that $0 \bmod d_j \in \{0\}$ and $1 \bmod d_j = a_j^0 \bmod d_j \in \langle a_j \bmod d_j \rangle$, so every integer $n \ge 1$ lying in any of the $d_j - 1 - r_j$ omitted congruence classes modulo $d_j$ fails to be $d$-representable. These omitted classes form a set of positive natural density $(d_j - 1 - r_j)/d_j \ge 1/d_j$, so $S(a_1, \dots, a_k)$ is not $d$-complete. $\square$

---

## 4. Proof of Theorem 2

### 4.1. Self-Contained Rank-2 Classification (Lemma 2.1)

We first record a self-contained proof of the rank-2 classification of Erdős–Lewin [ErLe96].

**Lemma 2.1 (Erdős–Lewin [ErLe96]).** *Let $m, b > 1$ be integers with $\gcd(m, b) = 1$. Then $S(m, b)$ is $d$-complete if and only if $\{m, b\} = \{2, 3\}$.*

*Proof.*
**($\Leftarrow$):** For $\{m, b\} = \{2, 3\}$, we show by strong induction on $n \ge 1$ that every positive integer $n$ is $d$-representable in $S(2, 3)$ (Jansen's induction, as reported in [ErLe96]). Base $n = 1$: take $\{1\}$. For $n \ge 2$: if $2 \mid n$, scale a representation of $n/2$ by $2$. If $2 \nmid n$, let $3^k$ be the largest power of $3$ with $3^k \le n$. If $n = 3^k$, take $\{3^k\}$. Otherwise $n - 3^k$ is positive and even, and since $n < 3^{k+1}$ we have $m' := (n - 3^k)/2 < 3^k$. Let $A'$ be a $d$-representation of $m'$ in $S(2, 3)$, and set $A := \{2x : x \in A'\} \cup \{3^k\}$. Every $2x$ is even while $3^k$ is odd, so $2x \nmid 3^k$ and $2x \neq 3^k$; conversely, since $\gcd(3^k, 2) = 1$ and $x \le m' < 3^k$, we have $3^k \nmid x$ and hence $3^k \nmid 2x$. Thus $A$ is a divisibility antichain in $S(2, 3)$ with sum $n$.

**($\Rightarrow$):** Without loss of generality assume $2 \le m < b$ with $\gcd(m, b) = 1$. We first claim that for every integer $k \ge 1$,
$$mk \text{ is } d\text{-representable in } S(m, b) \iff k \text{ is } d\text{-representable in } S(m, b).$$
The implication ($\Leftarrow$) is immediate upon scaling by $m$. For ($\Rightarrow$), let $A \subset S(m, b)$ be a divisibility antichain summing to $mk$. Every element of $S(m, b)$ not divisible by $m$ is a pure power $b^j$. Since any two pure powers of $b$ are comparable under divisibility, $A$ contains at most one pure power $b^j$. If $A$ contained such a pure power $b^j$, then $mk = \sum_{x \in A} x \equiv b^j \pmod m$, contradicting $\gcd(m, b) = 1$. Therefore every $x \in A$ is divisible by $m$, so $A' := \{x/m : x \in A\} \subset S(m, b)$ is a divisibility antichain summing to $k$.

By induction on $t \ge 0$, if $n_0 \ge 1$ is not $d$-representable in $S(m, b)$, then $m^t n_0$ is not $d$-representable in $S(m, b)$ for any $t \ge 0$, so $S(m, b)$ is not $d$-complete.
- If $m \ge 3$, then $S(m, b) \cap [1, 2] = \{1\}$, whose subset sums are $0$ and $1$; thus $n_0 = 2$ is unrepresentable, hence $2 m^t$ is unrepresentable for all $t \ge 0$.
- If $m = 2$ and $b \ge 5$, then $S(2, b) \cap [1, 3] = \{1, 2\}$; since $1 \mid 2$, the only antichain subsets are $\emptyset, \{1\}, \{2\}$ with sums $0, 1, 2$. Thus $n_0 = 3$ is unrepresentable, hence $3 \cdot 2^t$ is unrepresentable for all $t \ge 0$.

Therefore $\{m, b\} = \{2, 3\}$. $\square$

---

### 4.2. Necessity in Theorem 2

Suppose $\gcd(a, b) = \gcd(b, c) = 1$, $d = \gcd(a, c)$, and $S(a, b, c)$ is $d$-complete. By Theorem 1 applied with $k = 3$ and $j = 2$ ($d_2 = d$, $a_2 = b$), either $d = 1$ or $d = p$ is prime and $b$ is a primitive root modulo $p$.

- If $d = 1$, we are in Case (1) (and since $a, c > 1$ share no prime factor, $a$ and $c$ are multiplicatively independent).
- If $d = p$ is prime and $b$ is a primitive root modulo $p$:
  - If $a$ and $c$ are multiplicatively independent, we are in Case (2).
  - If $a$ and $c$ are multiplicatively dependent, then $a^{r_1} = c^{r_2}$ for some positive integers $r_1, r_2$. By unique prime factorization, $a$ and $c$ share the same prime factors and there exist integers $m > 1$ and $e_1, e_2 \ge 1$ with $a = m^{e_1}$ and $c = m^{e_2}$. Then $p = d = \gcd(a, c) = m^{\min(e_1, e_2)}$. Since $p$ is prime and $m > 1$, this forces $m = p$ and $\min(e_1, e_2) = 1$. Hence $(\min(a, c), \max(a, c)) = (p, p^s)$ where $s = \max(e_1, e_2) \ge 1$, so $S(a, b, c) = S(p, b)$. Since $\gcd(p, b) = 1$, Lemma 2.1 implies $\{p, b\} = \{2, 3\}$, giving Case (3).

---

### 4.3. Sufficiency in Theorem 2

Case (3) yields $S(a, b, c) = S(2, 3)$, which is $d$-complete by Lemma 2.1. Case (1) ($d = 1$) is already known (Snyder / Alexeev 2026; Shakov–Kudiba–Vidal–Hou 2026) and also arises as the degenerate $e_* = 0$ case of the proof below (omitting Stage C, where no $p$-adic prefix is needed).

We now give a complete, self-contained proof of **Case (2)**. Fix integers $a, b, c > 1$ such that:
- $a$ and $c$ are multiplicatively independent;
- $\gcd(a, b) = \gcd(b, c) = 1$;
- $d := \gcd(a, c) = p$ is prime;
- $b$ is a primitive root modulo $p$ (i.e., $\operatorname{ord}_p(b) = p - 1$; for $p = 2$ this holds automatically since $b$ is odd).

Since $\gcd(a, c) = p$, we have $\min(v_p(a), v_p(c)) = 1$. Swapping $a$ and $c$ if necessary, assume without loss of generality that
$$v_p(c) = 1, \qquad c = p v \;\; (p \nmid v), \qquad a = p^\alpha u \;\; (\alpha \ge 1,\; p \nmid u), \qquad \gcd(u, v) = 1.$$
Because $a$ and $c$ are multiplicatively independent, they cannot both be powers of $p$, so at least one of $u, v$ is strictly greater than $1$. Moreover $a \neq c$. Let $\{x_1, x_2\} = \{a, c\}$ with $x_1 < x_2$. Note that $\gcd(x_1, x_2) = p$ and $\gcd(b, x_1 x_2) = 1$.

Our overall architecture adapts Snyder's radix-AP / homogeneous-radix / boundary-face / interior-shell / induction framework from the pairwise-coprime setting (`plby/lean-proofs`), introducing three new mechanisms required by the shared prime $p$: (i) a positive prime-valuation weight separation lemma (Lemma 2.3) that forces constant-weight antichains and $B^{\Omega_2} < x_2^{\Omega_0}$ even when $a, c$ share primes or one divides the other; (ii) splitting the AP step $q\Delta = p^{e_*} M_*$ into a coprime-to-$p$ face-correction stage (Stage A) and a $p$-adic digit-clearing prefix $\{z_t\}$ (Stage C) that handles both $u > 1$ and $u = 1$ (including $\alpha \ge 2$) without divisibility collisions; and (iii) performing the final Erdős–Lewin induction by dividing by the star-coprime base $b$ (Lemma 2.7).

---

#### Lemma 2.2 (Unique Exponent Representation)
*The map $(I, J, K) \mapsto x_1^I b^J x_2^K$ from $\mathbb{Z}_{\ge 0}^3$ to $S(a, b, c)$ is injective.*

*Proof.* Suppose $x_1^{I_1} b^{J_1} x_2^{K_1} = x_1^{I_2} b^{J_2} x_2^{K_2}$. Since $\gcd(b, x_1 x_2) = 1$, comparing $q$-adic valuations for any prime $q \mid b$ forces $J_1 = J_2$. Cancelling $b^{J_1}$ leaves $x_1^{I_1} x_2^{K_1} = x_1^{I_2} x_2^{K_2}$, whence $x_1^{|I_1 - I_2|} = x_2^{|K_2 - K_1|}$ (with both exponents nonnegative after swapping if needed, or $x_1^{I_1 - I_2} x_2^{K_1 - K_2} = 1$). Since $x_1, x_2 > 1$ are multiplicatively independent, $I_1 = I_2$ and $K_1 = K_2$. $\square$

---

#### Lemma 2.3 (Weight Antichain & Weight Separation)
1. *For any strictly positive integer weights $\omega_q \in \mathbb{Z}_{>0}$ defined on all primes $q \mid abc$, define $\Lambda(y) := \sum_{q \mid abc} \omega_q v_q(y)$ for $y \in S(a, b, c)$. If $y, z \in S(a, b, c)$ satisfy $\Lambda(y) = \Lambda(z)$ and $y \neq z$, then $y \nmid z$ and $z \nmid y$.*
2. *There exist strictly positive integer weights $\omega_q \in \mathbb{Z}_{>0}$ ($q \mid abc$) and integers $s \ge 1$, $R \ge 1$ such that, setting $X_1 := x_1^s$, $B := b^R$, $\Omega_0 := \Lambda(X_1) \in \mathbb{Z}_{>0}$, and $\Omega_2 := \Lambda(x_2) \in \mathbb{Z}_{>0}$, we have:*
   $$\Lambda(B) = \Lambda(X_1) = \Omega_0, \qquad X_1 < B, \qquad \text{and} \qquad B^{\Omega_2} < x_2^{\Omega_0}.$$

*Proof.*
For (1), if $y \mid z$ and $y \neq z$, then $z/y > 1$ has all its prime factors dividing $abc$, so $v_q(y) \le v_q(z)$ for all $q \mid abc$ with strict inequality for at least one $q \mid abc$. Since every $\omega_q > 0$, this forces $\Lambda(y) < \Lambda(z)$, a contradiction.

For (2), first consider only the primes $q \mid x_1 x_2$. We claim there exists a prime $q^* \mid x_1$ such that
$$\frac{v_{q^*}(x_2)}{v_{q^*}(x_1)} < \frac{\ln x_2}{\ln x_1}.$$
Suppose for contradiction that $v_q(x_2) / v_q(x_1) \ge \ln x_2 / \ln x_1$ for every prime $q \mid x_1$. Multiplying by $v_q(x_1) \ln q > 0$ and summing over $q \mid x_1$ yields
$$\ln x_2 = \sum_{q \mid x_2} v_q(x_2) \ln q \ge \sum_{q \mid x_1} v_q(x_2) \ln q \ge \frac{\ln x_2}{\ln x_1} \sum_{q \mid x_1} v_q(x_1) \ln q = \ln x_2.$$
Thus every inequality is an equality: $v_q(x_2) = 0$ for all $q \nmid x_1$, and $v_q(x_2) / v_q(x_1) = \ln x_2 / \ln x_1 = r \in \mathbb{Q}_{>0}$ for all $q \mid x_1$. Writing $r = m_2 / m_1$ with $m_1, m_2 \in \mathbb{Z}_{>0}$ gives $x_2^{m_1} = x_1^{m_2}$, contradicting the multiplicative independence of $x_1$ and $x_2$.

Fix such a prime $q^* \mid x_1$. For an integer $K \ge 1$, put $\tilde{\omega}_{q^*} := K$ and $\tilde{\omega}_q := 1$ for all other primes $q \mid x_1 x_2$, and let $\tilde{\Omega}_1 := \sum_{q \mid x_1 x_2} \tilde{\omega}_q v_q(x_1)$ and $\tilde{\Omega}_2 := \sum_{q \mid x_1 x_2} \tilde{\omega}_q v_q(x_2)$. As $K \to \infty$, $\tilde{\Omega}_2 / \tilde{\Omega}_1 \to v_{q^*}(x_2) / v_{q^*}(x_1) < \ln x_2 / \ln x_1$. Fix a positive integer $K$ large enough that $\tilde{\Omega}_2 / \tilde{\Omega}_1 < \ln x_2 / \ln x_1$, i.e., $x_1^{\tilde{\Omega}_2} < x_2^{\tilde{\Omega}_1}$.

Now let $\lambda := x_2^{\tilde{\Omega}_1 / \tilde{\Omega}_2} / x_1 > 1$. Choose an integer $s \ge 1$ large enough that $\lambda^s > b$, and set $X_1 := x_1^s$. Let $R \ge 1$ be the least positive integer with $b^R > X_1$ (explicitly, $R = \lfloor \log_b(X_1) \rfloor + 1 \ge 1$ since $X_1 \ge 2$). Set $B := b^R$. Then
$$X_1 < B \le b X_1 < \lambda^s X_1 = x_2^{s \tilde{\Omega}_1 / \tilde{\Omega}_2},$$
whence $B^{\tilde{\Omega}_2} < x_2^{s \tilde{\Omega}_1}$.

Finally, let $\Omega(b) := \sum_{q \mid b} v_q(b) \ge 1$. Since $\gcd(b, x_1 x_2) = 1$, the primes dividing $b$ are disjoint from those dividing $x_1 x_2$. Define strictly positive integer weights on all primes $q \mid abc$ by:
$$\omega_q := \begin{cases} R \cdot \Omega(b) \cdot \tilde{\omega}_q & \text{if } q \mid x_1 x_2, \\ s \cdot \tilde{\Omega}_1 & \text{if } q \mid b. \end{cases}$$
Then $\Omega_0 := \Lambda(X_1) = s R \Omega(b) \tilde{\Omega}_1$, $\Omega_2 := \Lambda(x_2) = R \Omega(b) \tilde{\Omega}_2$, and
$$\Lambda(B) = R \cdot \Omega(b) \cdot (s \tilde{\Omega}_1) = \Omega_0 = \Lambda(X_1).$$
Raising $B^{\tilde{\Omega}_2} < x_2^{s \tilde{\Omega}_1}$ to the power $R \Omega(b) \ge 1$ yields $B^{\Omega_2} < x_2^{\Omega_0}$. $\square$

---

#### Lemma 2.4 (Radix-$B$ Edge Code and Arbitrarily Long Primitive AP on One $\Lambda$-Level)
*Fix the weights $\omega_q$ and $X_1, B, \Omega_0, \Omega_2$ from Lemma 2.3. Notice $B > X_1 \ge 2$, so $B \ge 3$ and $B - 2 \ge 1$. Define*
$$H := \varphi(B) (B - 2) \Omega_0, \qquad H' := H + \Omega_0.$$
*Choose an integer $u_0 = k \Omega_0$ ($k \in \mathbb{Z}_{>0}$) such that $u_0 \ge H + 2 \Omega_0$ and, setting*
$$W := 1 + k \Omega_2 \in \mathbb{Z}_{>0}, \qquad A := B^W, \qquad B' := X_1 x_2^{u_0},$$
*we have $A < B'$. Then $\gcd(A, B') = 1$, $\Lambda(A) = \Lambda(B') = W \Omega_0$, and for $L := 4 A B'$ there exist integers $n_0 \ge 1$, $B_0 \ge 0$, $\Delta \ge 1$, and finite subsets $S_0, S_1, \dots, S_{L-1} \subset S(a, b, c)$ such that for every $r \in \{0, 1, \dots, L - 1\}$:*
1. *$\sum_{y \in S_r} y = B_0 + r \Delta$;*
2. *every $y \in S_r$ has $\Lambda(y) = \Lambda_{n_0} := \big(n_0 - 1 + \varphi(B)(B - 2)\Omega_2\big)\Omega_0$;*
3. *every $y \in S_r$ is of the form $X_1^I B^J x_2^K$ with $0 \le J \le n_0 - 1$ and $0 \le K \le H$.*

*Proof.*
First verify the existence of $u_0 = k \Omega_0$ with $A < B'$: we have
$$\frac{B'}{A} = \frac{X_1 x_2^{k \Omega_0}}{B^{1 + k \Omega_2}} = \frac{X_1}{B} \left( \frac{x_2^{\Omega_0}}{B^{\Omega_2}} \right)^k.$$
By Lemma 2.3, $x_2^{\Omega_0} / B^{\Omega_2} > 1$, so $B' > A$ holds for all sufficiently large $k \in \mathbb{Z}_{>0}$. Fix such a $k$ with $k \ge \varphi(B)(B - 2) + 2$ (so $u_0 = k\Omega_0 \ge H + 2\Omega_0$). Clearly $\gcd(A, B') = \gcd(b^{RW}, x_1^s x_2^{u_0}) = 1$ and $\Lambda(A) = W \Omega_0 = (1 + k \Omega_2)\Omega_0 = \Omega_0 + u_0 \Omega_2 = \Lambda(B')$.

For each $t \in \{0, 1, \dots, B - 2\}$, define the edge term
$$T_t := X_1^{\varphi(B) \Omega_2 t} \cdot x_2^{\varphi(B) \Omega_0 (B - 2 - t)} \in S(a, c).$$
Since $\gcd(X_1, B) = \gcd(x_2, B) = 1$, Euler's theorem gives $T_t \equiv 1 \pmod B$ for every $t$. Moreover,
$$\Lambda(T_t) = \varphi(B)\Omega_2 t \cdot \Omega_0 + \varphi(B)\Omega_0(B - 2 - t) \cdot \Omega_2 = \varphi(B)(B - 2)\Omega_2 \Omega_0,$$
independent of $t$, and the $x_2$-exponent of $T_t$ is $\varphi(B)\Omega_0(B - 2 - t) \in [0, H]$. Set $C_{\text{edge}} := \sum_{t=0}^{B-2} T_t \ge 1$.

For any integer $n \ge 1$, define the grid elements
$$X_{i, t} := B^i X_1^{n - 1 - i} T_t \qquad (0 \le i < n,\; 0 \le t \le B - 2).$$
Every $X_{i, t}$ has the same $\Lambda$-weight $\Lambda_n = (n - 1 + \varphi(B)(B - 2)\Omega_2)\Omega_0$, $B$-exponent $i \in [0, n - 1]$, and $x_2$-exponent $\varphi(B)\Omega_0(B - 2 - t) \in [0, H]$. By Lemma 2.2, $(i, t) \mapsto X_{i, t}$ is injective (the $b$-exponent $R i$ determines $i$ and the $x_2$-exponent determines $t$).

For each word $w = (w_0, \dots, w_{n-1}) \in \{0, 1, \dots, B - 1\}^n$, set
$$S(w) := \{ X_{i, t} : 0 \le i < n,\; 0 \le t < w_i \}, \qquad \Sigma(w) := \sum_{y \in S(w)} y = \sum_{i = 0}^{n - 1} B^i D_i(w_i),$$
where $D_i(r) := X_1^{n - 1 - i} \sum_{t = 0}^{r - 1} T_t$. Since $T_t \equiv 1 \pmod B$, we have $D_i(r) \equiv r X_1^{n - 1 - i} \pmod B$. Because $\gcd(X_1, B) = 1$, $r \mapsto D_i(r) \bmod B$ is injective on $\{0, \dots, B - 1\}$ for every $i$. By induction on $n$, the map $w \mapsto \Sigma(w) \bmod B^n$ is injective (hence bijective) on $\{0, \dots, B - 1\}^n$: if $\Sigma(w) \equiv \Sigma(w') \pmod{B^n}$, reducing mod $B$ forces $w_0 = w'_0$, subtracting $D_0(w_0)$ and dividing by $B$ reduces to $n - 1$.

Moreover, since $X_1 \le B - 1$,
$$0 \le \Sigma(w) \le C_{\text{edge}} \sum_{i = 0}^{n - 1} B^i X_1^{n - 1 - i} = C_{\text{edge}} \frac{B^n - X_1^n}{B - X_1} < C_{\text{edge}} B^n.$$
For each $m \in \{0, 1, \dots, B^n - 1\}$, let $w_m$ be the unique word with $\Sigma(w_m) \equiv m \pmod{B^n}$, and define the $C_{\text{edge}}$-coloring $\chi(m) := \lfloor \Sigma(w_m) / B^n \rfloor \in \{0, 1, \dots, C_{\text{edge}} - 1\}$. By van der Waerden's theorem, choose $n_0 \ge 1$ so large that $B^{n_0} \ge W(C_{\text{edge}}, L)$. Then there exist $m_0 \ge 0$, $\Delta \ge 1$, and a color $q_0 \in \{0, \dots, C_{\text{edge}} - 1\}$ such that $m_0 + (L - 1)\Delta < B^{n_0}$ and $\chi(m_0 + r \Delta) = q_0$ for all $0 \le r < L$. Putting $B_0 := q_0 B^{n_0} + m_0$ and $S_r := S(w_{m_0 + r \Delta})$ gives
$$\sum_{y \in S_r} y = \Sigma(w_{m_0 + r\Delta}) = q_0 B^{n_0} + m_0 + r \Delta = B_0 + r \Delta$$
for all $0 \le r < L$, satisfying (1)–(3). $\square$

---

#### Lemma 2.5 (Homogeneous Radix Interval Amplification)
*Let $A, B' \ge 1$ be coprime integers, and set $L := 4 A B'$. For every integer $M \ge 0$, let*
$$\mathcal{R}_M := \left\{ \sum_{m = 0}^{M} r_m A^{M - m} (B')^m : r_0, \dots, r_M \in \{0, 1, \dots, L - 1\} \right\}.$$
*Then for every $M \ge 0$, there exist integers $0 \le U_M \le V_M$ such that*
$$V_M - U_M \ge 2 A (B')^{M + 1} \qquad \text{and} \qquad [U_M, V_M] \cap \mathbb{Z} \subseteq \mathcal{R}_M.$$
*Furthermore, if $A < B'$, then $V_M \le L (B')^{M + 1}$.*

*Proof.*
We induct on $M \ge 0$. For $M = 0$, $\mathcal{R}_0 = \{0, 1, \dots, 4 A B' - 1\}$; set $U_0 := 0$ and $V_0 := 4 A B' - 1$. Since $A, B' \ge 1$, $V_0 - U_0 = 4 A B' - 1 \ge 2 A B'$.

Assume the result holds at $M$ with $[U_M, V_M] \cap \mathbb{Z} \subseteq \mathcal{R}_M$ and $V_M - U_M \ge 2 A (B')^{M + 1}$. Note that
$$\mathcal{R}_{M+1} = \{ A x + r (B')^{M+1} : x \in \mathcal{R}_M,\; 0 \le r < 4 A B' \}.$$
Define
$$U_{M+1} := A U_M + (A - 1)(B')^{M+1}, \qquad V_{M+1} := A V_M + A (4 B' - 1)(B')^{M+1}.$$
Take any integer $n \in [U_{M+1}, V_{M+1}]$. Since $\gcd(A, (B')^{M+1}) = 1$, there exists a unique $s \in \{0, 1, \dots, A - 1\}$ such that $s (B')^{M+1} \equiv n \pmod A$. Put $y := (n - s (B')^{M+1})/A \in \mathbb{Z}$. From $n \ge U_{M+1}$ and $s \le A - 1$ we get $y \ge U_M$; from $n \le V_{M+1}$ and $s \ge 0$ we get $y \le V_M + (4 B' - 1)(B')^{M+1}$. Because the interval $[U_M, V_M]$ has length $V_M - U_M \ge 2 A (B')^{M+1} \ge (B')^{M+1}$, the translates $[U_M + q (B')^{M+1}, V_M + q (B')^{M+1}]$ for $q = 0, 1, \dots, 4 B' - 1$ overlap consecutively and cover $[U_M, V_M + (4 B' - 1)(B')^{M+1}]$. Hence there exist $x \in [U_M, V_M] \cap \mathbb{Z} \subseteq \mathcal{R}_M$ and $q \in \{0, 1, \dots, 4 B' - 1\}$ with $y = x + q (B')^{M+1}$. Setting $r := A q + s \in \{0, 1, \dots, 4 A B' - 1\}$ gives $n = A x + r (B')^{M+1} \in \mathcal{R}_{M+1}$.

For the width:
$$V_{M+1} - U_{M+1} = A(V_M - U_M) + \big(A(4 B' - 1) - (A - 1)\big)(B')^{M+1} \ge (4 A B' - 2 A + 1)(B')^{M+1} \ge 2 A (B')^{M+2},$$
since $4 A B' - 2 A + 1 - 2 A B' = 2 A (B' - 1) + 1 > 0$. Finally, if $A < B'$, then $B' - A \ge 1$ and every element of $\mathcal{R}_M$ is at most $(L - 1)\sum_{m=0}^M A^{M-m} (B')^m < L \frac{(B')^{M+1}}{B' - A} \le L (B')^{M+1}$. $\square$

---

#### Lemma 2.6 (Arbitrarily Wide Contiguous $d$-Representable Base Interval)
*For every real $R_{\text{ind}} > 1$ and every $N_{\min} \ge 1$, there exist integers $N_0 \ge N_{\min}$ and $N_1 \ge R_{\text{ind}} N_0$ such that every integer $n \in [N_0, N_1]$ is $d$-representable in $S(a, b, c)$.*

*Proof.*
Keep the fixed constants $X_1, B, \Omega_0, \Omega_2, H, H', u_0, W, A, B', L, n_0, B_0, \Delta, S_0, \dots, S_{L-1}$ from Lemmas 2.3 and 2.4. Recall $A < B'$, $B = b^R$, $X_1 = x_1^s$, and $\alpha = v_p(a) \ge 1$.

Define the interior multiplier
$$q := X_1^\alpha B x_2^{\alpha \Omega_0} \in S(a, b, c).$$
Then $\Lambda(q) = (\alpha + 1 + \alpha \Omega_2)\Omega_0$, and regardless of whether $x_1 = a$ or $x_2 = a$, $q$ is divisible by both $a^\alpha$ and $c^\alpha$ (since $\alpha s \ge \alpha$ and $\alpha \Omega_0 \ge \alpha$), and has strictly positive exponents in $X_1, B, x_2$.

For any integer $M \ge 1$ and any digit tuple $\mathbf{r} = (r_0, \dots, r_M) \in \{0, \dots, L - 1\}^{M+1}$, define
$$\mathcal{T}_M(\mathbf{r}) := \bigcup_{m = 0}^{M} A^{M - m} (B')^m \cdot S_{r_m}.$$
For each $m$ and each $y \in S_{r_m}$, the $x_2$-exponent of $A^{M - m} (B')^m y$ lies in $[m u_0, m u_0 + H]$. Since $u_0 \ge H + 2 \Omega_0 > H$, these intervals are pairwise disjoint as $m$ varies over $\{0, \dots, M\}$. By Lemma 2.2, the $M + 1$ sets $A^{M - m} (B')^m S_{r_m}$ are pairwise disjoint, and every element of $q \cdot \mathcal{T}_M(\mathbf{r})$ has the same $\Lambda$-weight
$$D_M := N_M \Omega_0, \qquad N_M := M W + (n_0 - 1) + \varphi(B)(B - 2)\Omega_2 + (\alpha + 1 + \alpha \Omega_2).$$
Moreover, setting $\text{Offset}_M := B_0 \sum_{m=0}^M A^{M-m} (B')^m$, if $k = \sum_{m=0}^M r_m A^{M-m} (B')^m \in [U_M, V_M]$ (from Lemma 2.5), then
$$\sum_{y \in q \cdot \mathcal{T}_M(\mathbf{r})} y = q \cdot \text{Offset}_M + (q \Delta) \cdot k.$$
Every element of $q \cdot \mathcal{T}_M(\mathbf{r})$ has:
- $x_2$-exponent in $\alpha \Omega_0 + \bigcup_{m=0}^M [m u_0, m u_0 + H]$;
- $b$-exponent at most $R + R W M + R (n_0 - 1) \le R N_M$;
- strictly positive exponents in $X_1$, $B$, and $x_2$, and divisibility by $q$.

Now factor the step $q \Delta > 0$ as
$$q \Delta = p^{e_*} M_*, \qquad e_* := v_p(q \Delta) \ge 1, \qquad p \nmid M_*.$$
We assemble three pairwise-disjoint auxiliary sets for all sufficiently large $M$:

**Stage A (Boundary-face corrections modulo $M_*$, on the same $\Lambda$-level $D_M$).**
If $M_* = 1$, set $C_0^{(M)} := \emptyset$ and $C_{\text{face}}(M) := 0$. Assume $M_* > 1$. For each $y \in \{X_1, B, x_2\}$, the sequence $(y^t \bmod M_*)_{t \ge 0}$ is eventually periodic by the pigeonhole principle; taking the maximum preperiod and the least common multiple of the periods yields positive integers $P_*, T_* \ge 1$ such that
$$y^{P_* + t + T_*} \equiv y^{P_* + t} \pmod{M_*} \qquad (\forall t \ge 0,\; \forall y \in \{X_1, B, x_2\}).$$
Put $E_* := \max(P_*, e_*, \alpha, 1)$. For $t \in \{0, 1, \dots, M_* - 1\}$, define three boundary-face families:
- Face 1 ($X_1$-exponent $0$): $K_1(t) := (E_* + t T_*)\Omega_0$, $J_1(t) := N_M - (E_* + t T_*)\Omega_2$, $g_{1, t} := B^{J_1(t)} x_2^{K_1(t)}$;
- Face 2 ($x_2$-exponent $0$): $I_2(t) := E_* + t T_*$, $J_2(t) := N_M - (E_* + t T_*)$, $g_{2, t} := X_1^{I_2(t)} B^{J_2(t)}$;
- Face 3 ($B$-exponent $0$): $K_3(t) := (E_* + t T_*)\Omega_0$, $I_3(t) := N_M - (E_* + t T_*)\Omega_2$, $g_{3, t} := X_1^{I_3(t)} x_2^{K_3(t)}$.

For all sufficiently large $M$, we have $J_1(M_* - 1), J_2(M_* - 1), I_3(M_* - 1) \ge P_* \ge 1$. Then:
1. Every $g_{i, t}$ belongs to $S(a, b, c)$ and satisfies $\Lambda(g_{i, t}) = N_M \Omega_0 = D_M$.
2. For each $i \in \{1, 2, 3\}$ and all $0 \le t < M_*$, $g_{i, t} \equiv g_{i, 0} \pmod{M_*}$ (since every exponent is $\ge P_*$ and shifts by a multiple of $T_*$).
3. Every $g_{i, t}$ has $v_p(g_{i, t}) \ge E_* \ge e_*$ (since $v_p(x_1) \ge 1$ and $v_p(x_2) \ge 1$), so $g_{i, t} \equiv 0 \pmod{p^{e_*}}$.
4. Every $g_{i, t}$ has $b$-exponent at most $R N_M$, and since $X_1 < B$,
   $$g_{i, t} \le x_2^{(E_* + M_* T_*)\Omega_0} B^{N_M} = O(A^M)$$
   (using $B^{N_M} = B^{M W + O(1)} = O(A^M)$).
5. Because every $g_{i, t}$ has exactly one of its three $(X_1, B, x_2)$-exponents equal to $0$ (different for $i = 1, 2, 3$), the three faces are pairwise disjoint by Lemma 2.2, and disjoint from every term divisible by $q$.
6. We claim $\gcd(g_{1,0}, g_{2,0}, g_{3,0}, M_*) = 1$. Suppose a prime $\ell$ divides all four. Since $\ell \mid M_*$ and $p \nmid M_*$, we have $\ell \neq p$. If $\ell \mid b$, then $\gcd(b, x_1 x_2) = 1$ implies $\ell \nmid x_1 x_2$, contradicting $\ell \mid g_{3, 0} = X_1^{I_3(0)} x_2^{K_3(0)}$. Thus $\ell \nmid b$. Then $\ell \mid g_{1,0} = B^{J_1(0)} x_2^{K_1(0)}$ forces $\ell \mid x_2$, while $\ell \mid g_{2,0} = X_1^{I_2(0)} B^{J_2(0)}$ forces $\ell \mid x_1$. Hence $\ell \mid \gcd(x_1, x_2) = p$, contradicting $\ell \neq p$.

By Bézout's identity modulo $M_*$, there exist integers $c_1, c_2, c_3$ with $c_1 g_{1,0} + c_2 g_{2,0} + c_3 g_{3,0} \equiv 1 \pmod{M_*}$. For each $r \in \{0, 1, \dots, M_* - 1\}$, pick $n_i := (r c_i) \bmod M_* \in \{0, \dots, M_* - 1\}$ ($i = 1, 2, 3$) and define
$$C_r^{(M)} := \{g_{1, t} : 0 \le t < n_1\} \cup \{g_{2, t} : 0 \le t < n_2\} \cup \{g_{3, t} : 0 \le t < n_3\}.$$
Then $\sum C_r^{(M)} \equiv r \pmod{M_*}$, $\sum C_r^{(M)} \equiv 0 \pmod{p^{e_*}}$, and $C_{\text{face}}(M) := \max_r \sum C_r^{(M)} = O(A^M)$.

**Stage B (Optional interior shell $\{s_1, \dots, s_T\}$, on the same $\Lambda$-level $D_M$).**
Recall $H' = H + \Omega_0$, so $H < H' < u_0$ and $\Omega_0 \mid H'$. For any $m \in \{1, \dots, M - 1\}$ and $J \in \{0, 1, \dots, S_m\}$, where
$$S_m := (M - m) W + m + (n_0 - 1) - \Omega_2,$$
define
$$s(m, J) := q \cdot X_1^{S_m - J} B^J x_2^{m u_0 + H'}.$$
Direct computation checks $\Lambda(s(m, J)) = \Lambda(q) + S_m \Omega_0 + (m u_0 + H')\Omega_2 = N_M \Omega_0 = D_M$ (using $u_0 \Omega_2 / \Omega_0 = W - 1$ and $H'/\Omega_0 = \varphi(B)(B-2) + 1$). Moreover, since $B' = X_1 x_2^{u_0}$,
$$s(m, 0) = c_0 \left(\frac{X_1^W}{B'}\right)^{M - m} (B')^M, \qquad c_0 := \frac{q \cdot X_1^{n_0 - 1} x_2^{H'}}{X_1^{\Omega_2}} \in \mathbb{Q}_{>0},$$
and $s(m, J) = (B / X_1)^J s(m, 0)$. Since $X_1 < B$, we have $X_1^W < B^W = A < B'$, so $X_1^W / B' < 1$. Fix an integer $m_{\text{start}} \ge 1$ such that $c_0 (X_1^W / B')^{m_{\text{start}}} \le 1$. Set
$$T := \left\lceil R_{\text{ind}} \cdot (q B_0 + q \Delta L + 2) B' \cdot \frac{B}{X_1} \right\rceil \ge 1.$$
For each $j \in \{1, 2, \dots, T\}$, put $m_j := M - m_{\text{start}} - j + 1$. For all sufficiently large $M$:
- $m_j \ge 1$ and $S_{m_j} \ge M - \Omega_2 > 0$;
- $s(m_j, 0) \le (B')^M$;
- $s(m_j, S_{m_j}) = (B / X_1)^{S_{m_j}} s(m_j, 0) \ge (B / X_1)^{M - \Omega_2} c_0 (X_1^W / B')^{m_{\text{start}} + T} (B')^M > (B')^M$ (as $B/X_1 > 1$ and $T$ is fixed).

Thus, taking $J_j \in [0, S_{m_j}]$ maximal with $s(m_j, J_j) \le (B')^M$, the element $s_j := s(m_j, J_j)$ satisfies
$$\frac{X_1}{B} (B')^M < s_j \le (B')^M \qquad (j = 1, \dots, T).$$
Notice $(B / X_1)^{J_j} \le (B')^M / s(m_j, 0) \le c_0^{-1} (B' / X_1^W)^{m_{\text{start}} + T}$, so $J_j$ is bounded by a constant independent of $M$; hence for large $M$, $v_b(s_j) = R(1 + J_j) \le R N_M$. Finally, the $x_2$-exponents of $s_1, \dots, s_T$ are $\alpha \Omega_0 + m_j u_0 + H'$, which are pairwise distinct and lie strictly outside $\alpha \Omega_0 + \bigcup_{m=0}^M [m u_0, m u_0 + H]$ (since $H < H' < u_0$). Because each $s_j$ is divisible by $q$, the set $\{s_1, \dots, s_T\}$ is disjoint from both $q \cdot \mathcal{T}_M(\mathbf{r})$ and every face set $C_r^{(M)}$.

**Stage C ($p$-adic digit-clearing prefix $Z$ modulo $p^{e_*}$).**
Recall $c = p v$ ($p \nmid v$), $a = p^\alpha u$ ($p \nmid u$, $\alpha \ge 1$), $\gcd(u, v) = 1$, and at least one of $u, v$ is $> 1$. For each $t \in \{0, 1, \dots, e_* - 1\}$, allocate the exponent block
$$\mathcal{B}_t := \left\{ R N_M + (e_* - 1 - t)(p - 1) + 1,\; \dots,\; R N_M + (e_* - t)(p - 1) \right\}.$$
Each block $\mathcal{B}_t$ consists of $p - 1$ consecutive integers, and every choice $j_t \in \mathcal{B}_t$ automatically satisfies
$$j_0 > j_1 > \dots > j_{e_* - 1} > R N_M.$$
For $t \in \{0, \dots, e_* - 1\}$ and $j \in \mathcal{B}_t$, define the template element $z_t(j) \in S(a, b, c)$ in two cases:
- **Subcase (i): $u > 1$.** Set $z_t(j) := c^t b^j = p^t v^t b^j$.
- **Subcase (ii): $u = 1$ (so $a = p^\alpha$ and $v > 1$).** Write $t = \alpha q_t + r_t$ with $q_t \in \mathbb{Z}_{\ge 0}$ and $0 \le r_t \le \alpha - 1$, and set $z_t(j) := a^{q_t} c^{r_t} b^j = p^t v^{r_t} b^j$.

In both subcases, $v_p(z_t(j)) = t$, and $z_t(j) / p^t = v^{e(t)} b^j$ with $p \nmid v$. Since $b$ is a primitive root modulo $p$, as $j$ ranges over the $p - 1$ consecutive integers of $\mathcal{B}_t$, the residue $z_t(j)/p^t \bmod p$ runs bijectively over $(\mathbb{Z}/p\mathbb{Z})^\times$.

Therefore, given *any* integer $y'$, we inductively construct a set $Z = Z(y') \subset S(a, b, c)$ of size at most $e_*$ as follows: starting with $y_0 := y'$, at step $t = 0, 1, \dots, e_* - 1$ (maintaining $p^t \mid y_t$), if $p \mid (y_t / p^t)$ we set $y_{t+1} := y_t$ and include no term at digit $t$; otherwise we choose the unique $j_t \in \mathcal{B}_t$ such that $z_t(j_t)/p^t \equiv y_t / p^t \pmod p$, include $z_t(j_t)$ in $Z$, and set $y_{t+1} := y_t - z_t(j_t)$. After $e_*$ steps,
$$\sum_{z \in Z} z \equiv y' \pmod{p^{e_*}},$$
and every such sum is bounded uniformly by
$$Z_{\max}(M) := e_* \max(a, c)^{e_*} b^{R N_M + e_* (p - 1)} = O(B^{N_M}) = O(A^M).$$

**Antichain verification for the combined set.**
For any $\mathbf{r}$, any $r \in \{0, \dots, M_* - 1\}$, any $\ell \in \{0, \dots, T\}$, and any $Z = Z(y')$ from Stage C, put
$$\mathcal{L} := \big(q \cdot \mathcal{T}_M(\mathbf{r})\big) \cup C_r^{(M)} \cup \{s_1, \dots, s_\ell\}, \qquad \mathcal{A} := \mathcal{L} \cup Z.$$
We verify that $\mathcal{A}$ is a divisibility antichain:
1. *Inside $\mathcal{L}$:* The three pieces are pairwise disjoint and every element of $\mathcal{L}$ has the same $\Lambda$-weight $D_M$, so $\mathcal{L}$ is a divisibility antichain by Lemma 2.3(1).
2. *Inside $Z$:* For any two distinct elements $z_s(j_s), z_t(j_t) \in Z$ with $s < t$, we have $v_p(z_t) = t > s = v_p(z_s)$ (so $z_t \nmid z_s$) and $v_b(z_s) = j_s > j_t = v_b(z_t)$ with $\gcd(b, ac) = 1$ (so $z_s \nmid z_t$).
3. *No $z_t \in Z$ divides any $y \in \mathcal{L}$:* Every $z_t \in Z$ has $v_b(z_t) = j_t > R N_M \ge v_b(y)$, and $\gcd(b, ac) = 1$ implies $z_t \nmid y$ (and $z_t \neq y$).
4. *No $y \in \mathcal{L}$ divides any $z_t \in Z$:*
   - If $y \in C_r^{(M)}$, then $v_p(y) \ge e_* > t = v_p(z_t)$, so $y \nmid z_t$.
   - If $y \in (q \cdot \mathcal{T}_M(\mathbf{r})) \cup \{s_1, \dots, s_\ell\}$, then $q \mid y$, so $a^\alpha \mid y$ and $c^\alpha \mid y$.
     - In Subcase (i) ($u > 1$), fix any prime $q_u \mid u$; then $q_u \mid a \mid y$, while $\gcd(q_u, b c) = 1$ gives $q_u \nmid c^t b^{j_t} = z_t$, so $y \nmid z_t$.
     - In Subcase (ii) ($u = 1, v > 1$), fix any prime $q_v \mid v$; then $c^\alpha \mid y$ implies $v_{q_v}(y) \ge \alpha v_{q_v}(v) > (\alpha - 1) v_{q_v}(v) \ge r_t v_{q_v}(v) = v_{q_v}(z_t)$, so $y \nmid z_t$.

**Covering the contiguous interval $[N_0, N_1]$.**
Set
$$Lo_M := q \cdot \text{Offset}_M + (q \Delta) U_M + C_{\text{face}}(M), \qquad Hi_M := q \cdot \text{Offset}_M + (q \Delta) V_M,$$
$$N_0 := Lo_M + Z_{\max}(M), \qquad N_1 := Hi_M + \sum_{j = 1}^{T} s_j.$$
Since $A < B'$, we have $C_{\text{face}}(M) + Z_{\max}(M) = O(A^M) = o((B')^M)$. Choose $M$ sufficiently large that all Stage A and Stage B lower bounds hold, $N_0 \ge N_{\min}$, $C_{\text{face}}(M) + Z_{\max}(M) \le (B')^M$, and
$$Hi_M - N_0 = (q \Delta)(V_M - U_M) - C_{\text{face}}(M) - Z_{\max}(M) \ge 2 A q \Delta (B')^{M + 1} - (B')^M > (B')^M.$$
Check the ratio $N_1 / N_0$: using $\text{Offset}_M \le B_0 (B')^{M+1}$ and $U_M \le V_M \le L (B')^{M+1}$ (Lemma 2.5),
$$N_0 \le (q B_0 + q \Delta L) (B')^{M + 1} + (B')^M \le (q B_0 + q \Delta L + 2) B' \cdot (B')^M,$$
while $N_1 \ge \sum_{j=1}^T s_j > T \cdot \frac{X_1}{B} (B')^M \ge R_{\text{ind}} N_0$ by our choice of $T$.

Finally, take *any* integer $n \in [N_0, N_1]$. Because $0 < s_j \le (B')^M < Hi_M - N_0$ for all $j = 1, \dots, T$, the intervals $I_\ell := [N_0 + \sum_{j=1}^\ell s_j, \, Hi_M + \sum_{j=1}^\ell s_j]$ ($\ell = 0, 1, \dots, T$) overlap consecutively and cover $[N_0, N_1]$. Choose $\ell \in \{0, \dots, T\}$ such that $n \in I_\ell$, and put $n' := n - \sum_{j=1}^\ell s_j \in [N_0, Hi_M]$.
Apply Stage C to $y' := n' - q \cdot \text{Offset}_M$ to obtain $Z$ with $\sum Z \equiv n' - q \cdot \text{Offset}_M \pmod{p^{e_*}}$ and $0 \le \sum Z \le Z_{\max}(M)$. Put $n'' := n' - \sum Z$. Then $n'' \in [Lo_M, Hi_M]$ and $n'' \equiv q \cdot \text{Offset}_M \pmod{p^{e_*}}$.
Now let $r := (n'' - q \cdot \text{Offset}_M) \bmod M_* \in \{0, \dots, M_* - 1\}$, and take $C_r^{(M)}$ from Stage A. Since $\sum C_r^{(M)} \equiv r \pmod{M_*}$ and $\sum C_r^{(M)} \equiv 0 \pmod{p^{e_*}}$, the Chinese Remainder Theorem ($\gcd(p^{e_*}, M_*) = 1$) gives
$$n'' - \sum C_r^{(M)} - q \cdot \text{Offset}_M \equiv 0 \pmod{q \Delta}.$$
Set $k := (n'' - \sum C_r^{(M)} - q \cdot \text{Offset}_M) / (q \Delta) \in \mathbb{Z}$. From $Lo_M \le n'' \le Hi_M$ and $0 \le \sum C_r^{(M)} \le C_{\text{face}}(M)$ we get $U_M \le k \le V_M$. By Lemma 2.5, $k \in \mathcal{R}_M$, giving a tuple $\mathbf{r}$ with $\sum (q \cdot \mathcal{T}_M(\mathbf{r})) = q \cdot \text{Offset}_M + (q \Delta) k$. Hence the divisibility antichain $\mathcal{A} = (q \cdot \mathcal{T}_M(\mathbf{r})) \cup C_r^{(M)} \cup \{s_1, \dots, s_\ell\} \cup Z$ sums to $n$. $\square$

---

#### Lemma 2.7 (Multiplicative Density and Erdős–Lewin Induction Dividing by $b$)
*Under the hypotheses of Case (2), $S(a, b, c)$ is $d$-complete.*

*Proof.*
We first establish multiplicative density of the subsemigroup $G_b := \{ x_1^{\varphi(b) u} x_2^{\varphi(b) w} : u, w \in \mathbb{Z}_{\ge 0} \}$. Let $\alpha_1 := \ln(x_1^{\varphi(b)}) > 0$ and $\alpha_2 := \ln(x_2^{\varphi(b)}) > 0$. Since $x_1, x_2$ are multiplicatively independent, $\theta := \alpha_1 / \alpha_2 \notin \mathbb{Q}$. For any $\rho > 1$, let $\varepsilon := \ln \rho > 0$ and pick an integer $Q > \alpha_2 / \varepsilon$. Consider the $Q + 1$ fractional parts $\{t \theta\} \in [0, 1)$ for $t = 0, 1, \dots, Q$; since $\theta$ is irrational, they are pairwise distinct. Partitioning $[0, 1)$ into $Q$ subintervals of length $1/Q$, by the pigeonhole principle two indices $0 \le t_1 < t_2 \le Q$ satisfy $0 < |\{t_2 \theta\} - \{t_1 \theta\}| < 1/Q$. Thus there exist integers $p_0, q_0 > 0$ with $0 < |p_0 \alpha_1 - q_0 \alpha_2| < \alpha_2 / Q < \varepsilon$. Swapping $\alpha_1, \alpha_2$ if needed, assume $\delta_0 := p_0 \alpha_1 - q_0 \alpha_2 \in (0, \varepsilon)$. Let $\sigma := q_0 \alpha_2 > 0$, choose $K_0 \in \mathbb{Z}_{>0}$ with $K_0 \delta_0 \ge \sigma$, and put $X_0 := (K_0 + 1)\sigma$. For every real $x \ge X_0$, let $k := \lfloor x / \sigma \rfloor \ge K_0 + 1$, so $0 \le x - k \sigma < \sigma \le k \delta_0$. Put $t := \lfloor (x - k\sigma)/\delta_0 \rfloor \in \{0, 1, \dots, k - 1\}$; then $u := p_0 t \ge 0$ and $w := q_0 (k - t) \ge 0$ satisfy
$$u \alpha_1 + w \alpha_2 = k \sigma + t \delta_0 \in (x - \delta_0, x] \subset (x - \varepsilon, x].$$
Exponentiating yields: for every $\rho > 1$, there exists $Y_0(\rho) \ge 1$ such that every interval $[Y, \rho Y)$ with $Y \ge Y_0(\rho)$ contains an element $M_{u, w} = x_1^{\varphi(b) u} x_2^{\varphi(b) w} \in G_b$ (which automatically satisfies $M_{u, w} \equiv 1 \pmod b$ and $\gcd(M_{u, w}, b) = 1$).

Next, construct residue correction sets modulo $b$ inside $S(x_1, x_2)$:
- If $b = 2$, set $T^{(1)} := \{1\}$.
- If $b \ge 3$, set $\Omega(x_i) := \sum_q v_q(x_i) \ge 1$ ($i = 1, 2$), and for $t \in \{0, 1, \dots, b - 2\}$ define
  $$\tilde{T}_t := x_1^{\varphi(b) \Omega(x_2) t} x_2^{\varphi(b) \Omega(x_1) (b - 2 - t)} \in S(x_1, x_2), \qquad T^{(r)} := \{\tilde{T}_0, \dots, \tilde{T}_{r-1}\} \quad (1 \le r \le b - 1).$$
In both cases, for every $r \in \{1, \dots, b - 1\}$: the elements of $T^{(r)}$ are pairwise distinct (by Lemma 2.2) with constant $\Omega$-weight (hence $T^{(r)}$ is a divisibility antichain by Lemma 2.3(1) with uniform weights $\omega_q = 1$), every element of $T^{(r)}$ is congruent to $1 \pmod b$ and coprime to $b$, and $\sum_{y \in T^{(r)}} y \equiv r \pmod b$.

For each $r \in \{1, \dots, b - 1\}$, put $S_r := \sum_{y \in T^{(r)}} y \ge 1$ and $\mu_r := \min T^{(r)} \ge 1$. Define
$$\delta := \min_{1 \le r \le b - 1} \frac{b \mu_r}{2 S_r} > 0, \qquad \rho := \frac{1 + \delta}{1 + \delta/2} > 1, \qquad S_{\max} := \max_{1 \le r \le b - 1} S_r,$$
$$R_{\text{ind}} := \max\left( b,\; \left\lceil \frac{2 b (1 + \delta/2)}{\delta} \right\rceil \right), \qquad N_{\min} := \left\lceil (1 + \delta) S_{\max} Y_0(\rho) \right\rceil.$$
By Lemma 2.6, there exist integers $N_0 \ge N_{\min}$ and $N_1 \ge R_{\text{ind}} N_0$ such that every integer in $[N_0, N_1]$ is $d$-representable in $S(a, b, c)$.

We prove by strong induction on $n \ge N_0$ that every integer $n \ge N_0$ is $d$-representable in $S(a, b, c)$. For $n \in [N_0, N_1]$ this holds by choice of $[N_0, N_1]$. Assume $n > N_1$ and every integer in $[N_0, n - 1]$ is $d$-representable.
- **Case 1: $b \mid n$.** Since $n > N_1 \ge b N_0$, we have $N_0 \le n/b < n$. By the induction hypothesis, $n/b$ has a $d$-representation $A' \subset S(a, b, c)$; then $b \cdot A' \subset S(a, b, c)$ is a $d$-representation of $n$.
- **Case 2: $b \nmid n$.** Let $r := n \bmod b \in \{1, \dots, b - 1\}$. Since $n > N_1 > N_0 \ge (1 + \delta) S_{\max} Y_0(\rho)$, we have
  $$Y := \frac{n}{(1 + \delta) S_r} \ge Y_0(\rho),$$
  so there exists $M_{u, w} \in G_b$ with $Y \le M_{u, w} < \rho Y$, i.e.,
  $$\frac{n}{1 + \delta} \le M_{u, w} S_r < \frac{n}{1 + \delta/2}.$$
  Put $t := M_{u, w} \cdot T^{(r)} \subset S(x_1, x_2)$. Since $M_{u, w} \equiv 1 \pmod b$, we have $\sum_{y \in t} y = M_{u, w} S_r \equiv r \equiv n \pmod b$, so $m := (n - M_{u, w} S_r)/b$ is an integer. Moreover,
  $$\frac{\delta}{2 b (1 + \delta/2)} n < m \le \frac{\delta}{b (1 + \delta)} n.$$
  By our choice of $R_{\text{ind}}$ and $n > R_{\text{ind}} N_0$, the lower bound gives $m > N_0$ (and clearly $m < n$). By the induction hypothesis, $m$ has a $d$-representation $s \subset S(a, b, c)$. Form $A := (b \cdot s) \cup t \subset S(a, b, c)$. We verify that $A$ is a divisibility antichain:
  - Both $b \cdot s$ and $t$ are divisibility antichains (scaling preserves antichains).
  - For any $b x \in b \cdot s$ and $y \in t$, we have $b \mid b x$ while $\gcd(b, y) = 1$, so $b x \neq y$ and $b x \nmid y$.
  - Conversely, since $\gcd(b, y) = 1$, $y \mid b x$ holds if and only if $y \mid x$. Yet every $x \in s$ satisfies
    $$x \le m \le \frac{\delta}{b (1 + \delta)} n \le \frac{\mu_r}{2 S_r} \cdot \frac{n}{1 + \delta} \le \frac{1}{2} M_{u, w} \mu_r < M_{u, w} \mu_r = \min(t) \le y,$$
    so $0 < x < y$, hence $y \nmid x$ and $y \nmid b x$.
  Therefore $A$ is a $d$-representation of $n$ in $S(a, b, c)$.

This completes the induction and the proof of Theorem 2. $\square$

---

## 5. Proof of Proposition 3

Let $a, b, c > 1$ satisfy $\gcd(a, b) = \gcd(b, c) = 1$ and $d = \gcd(a, c) = p \ge 2$ prime. Fix $\rho \in (1, b)$, and let $B_x = S(a, b, c) \cap [x, \rho x)$.

1. Every element $a^i b^j c^k \in S(a, b, c)$ with $i + k \ge 1$ is divisible by $p$, so the only elements of $S(a, b, c)$ not divisible by $p$ are the pure powers $b^j$ ($j \ge 0$). If $x \in (b^j, b^{j+1}/\rho)$ for some integer $j \ge 0$, then $b^j < x < \rho x < b^{j+1}$, so $B_x$ contains no pure power of $b$. Hence every element of $B_x$ is a multiple of $p$, and every subset sum of $B_x$ is $0 \pmod p$. In logarithmic coordinates $\log_b x \in (j, j + 1 - \log_b \rho)$, these intervals occupy length $1 - \log_b \rho$ in every unit interval $[j, j + 1)$, so their logarithmic density is $1 - \log_b \rho > 0$.
2. For any $x > 0$, if $b^{j_1}, b^{j_2} \in B_x$ with $j_1 < j_2$, then $b^{j_2} / b^{j_1} \ge b > \rho$, contradicting $x \le b^{j_1} < b^{j_2} < \rho x$. Thus $B_x$ contains at most one pure power of $b$. Since all other elements of $B_x$ are $0 \pmod p$, every subset sum of $B_x$ is congruent modulo $p$ either to $0$ or to the unique pure power $b^j \in B_x$ (if one exists). When $p \ge 3$, at least $p - 2$ residue classes modulo $p$ are missed by all subset sums of $B_x$. $\square$

---

## 6. Computational Verification

All theorems above are proved completely by hand. Two independent pure Python 3 standard-library scripts (`verify_all.py` and `verify_independent.py`, invoked via `sh run_all.sh`, zero `assert` statements, runtime under 1 second) provide independent finite checks and positive/negative controls:

- **Constructive lemma verification (`verify_all.py` & `verify_independent.py`):** Explicitly constructs and checks Lemma 2.3 (weight separation in exact integer arithmetic, zero floating-point in `verify_independent.py`), Lemma 2.4 (including an exhaustive check of all $5^4 = 625$ words and 16 grid terms for $(2, 5, 6)$ at $n = 4$), Lemma 2.5 (explicit inductive interval coverage for $(2, 3)$, $(3, 5)$, $(2, 5)$), Stage A (Bézout gcd $= 1$ mod $M_*$), Stage C ($p$-adic prefix antichain, full coverage mod $p^{e_*}$, and cross-non-divisibility against interior and face representatives), and Lemma 2.7 (induction gadgets mod $b$) across 10 star-coprime rank-3 triples covering all subcases: $(2,5,6)$, $(6,5,2)$, $(4,5,6)$, $(8,5,6)$, $(6,5,14)$, $(3,2,15)$, $(9,2,15)$, $(9,8,15)$ (Wieferich base $8^2 \equiv 1 \pmod 9$), $(15,2,35)$, and $(14,3,35)$ (plus $(6,5,8)$ where uniform weights fail $6^3 > 8^2$).
- **Exhaustive obstruction checks (two independent algorithms: forward bitmask enumeration vs. backward branch-and-bound DFS):** Confirms zero representable integers in all predicted forbidden congruence classes for $(4,5,12)$, $(6,5,18)$, $(9,2,18)$, $(6,7,15)$, $(10,4,15)$, $(6,10,15)$, and the 4-generator semigroup $(6,15,21,10)$, and confirms the unrepresentable sequences $3 \cdot 2^t$ in $S(5,2,25)$ and $2 \cdot 3^t$ in $S(3,5,9)$.
- **Positive finite-range checks:** Confirms $(2,5,6)$ represents every $n \in [24, 500]$ (only misses $3, 23$), $(3,2,15)$ represents every $n \in [1, 500]$, and $(4,5,6)$ represents every $n \in [404, 1000]$, with every witness checked independently for membership, distinctness, antichain property, and sum.
- **Proposition 3 checks:** Verifies 0-pure-power and 1-pure-power bands for $(6,5,14)$ and $(15,2,35)$.
- **Negative controls:** Eight explicit negative controls across both scripts confirm that sabotaged inputs (non-primitive-root triples, multiplicatively dependent pairs, non-antichains, non-semigroup elements, duplicate elements, wrong sums, and naive uniform weights on $(6, 8)$) are rejected for the exact expected reasons.

---

## 7. Attribution, Limits, and Open Frontier

- **What is not ours:**
  - The original pairwise-coprime Erdős Problem #123 ($d = 1$ in Theorem 2) was resolved in 2026 by GPT 5.6 prompted by C. Snyder, formalized in Lean by B. Alexeev / Star Fleet Math (`plby/lean-proofs`), and independently by A. Shakov, C. Kudiba, D. Vidal, and E. Hou (`antoshashakov/Principia-Math-Solutions`). Our base-interval architecture in Lemmas 2.4–2.6 adapts Snyder's radix-AP / homogeneous-radix / face-correction / interior-shell method.
  - The rank-2 coprime classification (Lemma 2.1, Case (3) of Theorem 2) is due to Erdős and Lewin [ErLe96] (with Jansen's induction for $S(2, 3)$); we include a short self-contained proof only for completeness.
  - Earlier pairwise-coprime partial results are due to Erdős–Lewin [ErLe96], Ma–Chen [MaCh16], and Chen–Yu [ChYu23], and earlier EPAD partial submissions `3u1hwx` (exact thresholds for six pairwise-coprime triples) and `lu1ngs` (conditional multiplicity with capped third exponent).
- **What is ours:** Theorem 1 (universal modular obstructions for $S(a_1, \dots, a_k)$), Theorem 2 (complete classification of all star-coprime triples, in particular the full sufficiency proof of Case (2) for all rank-3 triples with one shared prime and a primitive root), and Proposition 3 (uniform single-band coverage failure for $d \ge 2$).
- **Open frontier:** Theorem 2 completely classifies all triples $(a, b, c)$ in which at least one generator is coprime to the other two. For rank-3 triples with *two* or *three* pairwise greatest common divisors greater than $1$ that still satisfy the necessary conditions of Theorem 1—such as $(6, 2, 15)$, $(6, 14, 15)$, $(18, 20, 15)$, and $(6, 26, 39)$—$d$-completeness remains open. In those regimes no single generator is coprime to the other two, so both the radix-$B$ edge code and the Erdős–Lewin division step require a different mechanism. We conjecture that for every multiplicatively independent triple $(a, b, c)$ with $\gcd(a, b, c) = 1$, the necessary condition of Theorem 1 (each pairwise gcd $> 1$ is prime with the remaining generator a primitive root modulo it) is also sufficient for $d$-completeness.

---

## References

- [ErLe96] P. Erdős and M. Lewin, *$d$-complete sequences of integers*, Math. Comp. 65 (1996), 837–840.
- [MaCh16] M.-M. Ma and Y.-G. Chen, *On $d$-complete sequences of integers*, J. Number Theory 164 (2016), 1–12.
- [ChYu23] Y.-G. Chen and W.-X. Yu, *On $d$-complete sequences of integers, II*, Acta Arith. 207 (2023), 161–181.
- [SnAl26] C. Snyder, B. Alexeev, Star Fleet Math et al., Lean 4 formalization of Erdős Problem #123, `github.com/plby/lean-proofs` (`src/latest/ErdosProblems/Erdos123.lean`).
- [SKVH26] A. Shakov, C. Kudiba, D. Vidal, and E. Hou, *Antichain Subset Sums in Rank-Three Multiplicative Semigroups*, `github.com/antoshashakov/Principia-Math-Solutions` (`erdos123/`).
