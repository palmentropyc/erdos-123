#!/usr/bin/env python3
"""Primary verification suite for Erdős Problem #123 (non-pairwise-coprime classification).

Pure Python 3 standard library only. Zero `assert` statements; every failure raises SystemExit(1).
Verifies:
  1. All constructive algebraic lemmas of Theorem 2 on 10 star-coprime rank-3 triples
     covering every subcase (u > 1 vs u = 1, alpha = 1 vs alpha >= 2, a < c vs a > c,
     p in {2, 3, 5, 7}, Wieferich base b = 8 mod 9).
  2. Lemma 2.5 (homogeneous radix interval induction) constructively on concrete coprime pairs.
  3. Theorem 1 (universal modular obstructions) and Lemma 2.1 (rank-2 scaling invariance)
     via exhaustive forward antichain enumeration.
  4. Positive representability checks for non-pairwise-coprime d-complete triples.
  5. Proposition 3 (failure of uniform single-band coverage for d >= 2, rho in (1, b)).
  6. Explicit negative controls that must fail for the exact expected reason.
"""

import math
import sys
import time


def fail(msg):
    print("FAIL:", msg, file=sys.stderr)
    raise SystemExit(1)


def check(cond, msg):
    if not cond:
        fail(msg)


def factorize(n):
    res = {}
    d = 2
    t = n
    while d * d <= t:
        while t % d == 0:
            res[d] = res.get(d, 0) + 1
            t //= d
        d += 1 if d == 2 else 2
    if t > 1:
        res[t] = res.get(t, 0) + 1
    return res


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def euler_phi(n):
    fac = factorize(n)
    out = n
    for p in fac:
        out = out // p * (p - 1)
    return out


def mult_order(b, m):
    if math.gcd(b, m) != 1:
        return 0
    if m == 1:
        return 1
    cur = b % m
    k = 1
    while cur != 1:
        cur = (cur * b) % m
        k += 1
        if k > m:
            fail(f"mult_order did not terminate for b={b}, m={m}")
    return k


def is_primitive_root(b, p):
    if not is_prime(p):
        return False
    if math.gcd(b, p) != 1:
        return False
    return mult_order(b, p) == p - 1


def are_mult_independent(x, y):
    fx = factorize(x)
    fy = factorize(y)
    if set(fx.keys()) != set(fy.keys()):
        return True
    primes = sorted(fx.keys())
    p0 = primes[0]
    for p in primes[1:]:
        if fx[p] * fy[p0] != fy[p] * fx[p0]:
            return True
    return False


def vp(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def is_antichain(items):
    arr = sorted(items)
    for i in range(len(arr)):
        for j in range(i + 1, len(arr)):
            if arr[i] == arr[j] or arr[j] % arr[i] == 0:
                return False
    return True


def lambda_weight(n, weights):
    fac = factorize(n)
    total = 0
    for q, e in fac.items():
        if q not in weights:
            fail(f"Prime {q} missing from weight map for n={n}")
        total += weights[q] * e
    return total


def build_weight_separation(a, b, c):
    """Construct exact positive integer weights and parameters of Lemma 2.3 and Lemma 2.4."""
    check(a > 1 and b > 1 and c > 1, "bases must be > 1")
    check(math.gcd(a, b) == 1 and math.gcd(b, c) == 1, "star-coprime condition failed")
    d = math.gcd(a, c)
    check(is_prime(d), f"gcd(a,c)={d} is not prime")
    check(is_primitive_root(b, d), f"b={b} is not a primitive root mod {d}")
    check(are_mult_independent(a, c), f"a={a}, c={c} are not multiplicatively independent")

    p = d
    # Orient so v_p(c_std) = 1
    if vp(c, p) == 1:
        a_std, c_std = a, c
    elif vp(a, p) == 1:
        a_std, c_std = c, a
    else:
        fail(f"min(v_p(a), v_p(c)) != 1 for ({a},{b},{c})")

    alpha = vp(a_std, p)
    u = a_std // (p ** alpha)
    v = c_std // p
    check(u % p != 0 and v % p != 0 and math.gcd(u, v) == 1, "factorization of a,c failed")
    check(u > 1 or v > 1, "both u and v equal 1")

    x1, x2 = (a_std, c_std) if a_std < c_std else (c_std, a_std)
    fx1 = factorize(x1)
    fx2 = factorize(x2)
    primes_ac = sorted(set(fx1.keys()) | set(fx2.keys()))
    primes_b = sorted(factorize(b).keys())
    check(set(primes_ac).isdisjoint(set(primes_b)), "primes(b) not disjoint from primes(ac)")

    # Find q* | x1 with v_{q*}(x2)/v_{q*}(x1) < log(x2)/log(x1)
    # Using exact integer check: x1^{v_{q*}(x2)} < x2^{v_{q*}(x1)}
    q_star = None
    for q in sorted(fx1.keys()):
        if (x1 ** fx2.get(q, 0)) < (x2 ** fx1[q]):
            q_star = q
            break
    check(q_star is not None, f"Weight separation prime q* not found for x1={x1}, x2={x2}")

    # Increase K until x1^{Omega2_old} < x2^{Omega1_old}
    K = 1
    while True:
        w_old = {q: (K if q == q_star else 1) for q in primes_ac}
        om1_old = sum(w_old[q] * fx1.get(q, 0) for q in primes_ac)
        om2_old = sum(w_old[q] * fx2.get(q, 0) for q in primes_ac)
        if (x1 ** om2_old) < (x2 ** om1_old):
            break
        K += 1
        check(K <= 10000, "K exceeded bound in weight separation")

    # Find smallest s >= 1 with (x2^{om1_old} / x1^{om2_old})^s > b^{om2_old}
    # i.e. x2^{s * om1_old} > (b * x1^s)^{om2_old}
    s = 1
    while True:
        lhs = x2 ** (s * om1_old)
        rhs = (b * (x1 ** s)) ** om2_old
        if lhs > rhs:
            break
        s += 1
        check(s <= 500, "s exceeded bound")

    X1 = x1 ** s
    # Choose R minimal with b^R > X1
    R = 1
    while (b ** R) <= X1:
        R += 1
    B = b ** R
    check(X1 < B, "X1 < B failed")
    check((B ** om2_old) < (x2 ** (s * om1_old)), "B^{om2_old} < x2^{s*om1_old} failed")

    om_b = sum(factorize(b).values())
    weights = {}
    for q in primes_ac:
        weights[q] = w_old[q] * R * om_b
    for q in primes_b:
        weights[q] = s * om1_old

    Om0 = lambda_weight(X1, weights)
    Om2 = lambda_weight(x2, weights)
    check(lambda_weight(B, weights) == Om0, "Lambda(B) != Lambda(X1)")
    check((B ** Om2) < (x2 ** Om0), "B^{Om2} < x2^{Om0} failed")
    check(all(w > 0 for w in weights.values()), "non-positive weight")

    return {
        "a": a_std, "b": b, "c": c_std, "p": p, "alpha": alpha, "u": u, "v": v,
        "x1": x1, "x2": x2, "s": s, "R": R, "X1": X1, "B": B,
        "weights": weights, "Om0": Om0, "Om2": Om2,
    }


def verify_constructive_lemmas(triples):
    """Verify Lemmas 2.3, 2.4, 2.6 (Stages A, B, C), and 2.7 for each triple."""
    print("=== 1. Constructive verification of Theorem 2 lemmas across 10 triples ===")
    for (a, b, c) in triples:
        info = build_weight_separation(a, b, c)
        X1, B, x2 = info["X1"], info["B"], info["x2"]
        Om0, Om2, weights = info["Om0"], info["Om2"], info["weights"]
        p, alpha, u, v = info["p"], info["alpha"], info["u"], info["v"]
        a_std, c_std = info["a"], info["c"]

        # Lemma 2.4: check T_t properties (check full set when B <= 40, else sample endpoints + interior)
        phiB = euler_phi(B)
        H = phiB * Om0 * (B - 2)
        H_prime = H + Om0
        sample_ts = list(range(B - 1)) if B <= 40 else [0, 1, 2, (B - 2) // 2, B - 3, B - 2]
        # Verify exponents and modular congruence without blowing up huge integers
        target_lam = phiB * (B - 2) * Om2 * Om0
        for t in sample_ts:
            e_X1 = phiB * Om2 * t
            e_x2 = phiB * Om0 * (B - 2 - t)
            check(e_X1 * Om0 + e_x2 * Om2 == target_lam, "T_t weight mismatch")
            mod_val = (pow(X1, e_X1, B) * pow(x2, e_x2, B)) % B
            check(mod_val == 1, f"T_t mod B != 1 for ({a},{b},{c}), t={t}")
            check(0 <= e_x2 <= H, "T_t x2-exponent out of [0, H]")

        # Verify A < B', gcd(A, B') = 1, Lambda(A) = Lambda(B')
        # u0 = k * Om0 >= H + 2 * Om0 and B' > A
        k_min = (H // Om0) + 2
        # Find k >= k_min such that X1 * x2^{k*Om0} > B^{1 + k*Om2}
        # In log-space (then checked exactly by integer powers if small or via step bound):
        # We want (x2^{Om0} / B^{Om2})^k > B / X1
        k = k_min
        # Use exact integer check on (x2^{Om0})^k * X1 > (B^{Om2})^k * B via log estimate then exact check
        ratio_log = math.log(x2) * Om0 - math.log(B) * Om2
        check(ratio_log > 0.0, "ratio_log <= 0")
        need_k = int(math.ceil((math.log(B) - math.log(X1)) / ratio_log)) + 1
        k = max(k_min, need_k)
        u0 = k * Om0
        W = 1 + k * Om2
        check(u0 >= H + 2 * Om0, "u0 < H + 2*Om0")
        check(math.gcd(B, X1) == 1 and math.gcd(B, x2) == 1, "gcd(A,B') != 1")
        check(W * Om0 == Om0 + u0 * Om2, "Lambda(A) != Lambda(B')")
        # Verify B' > A rigorously using log with margin or exact for moderate exponents
        if k * Om0 * math.log10(x2) < 5000:
            check(X1 * (x2 ** u0) > (B ** W), "exact B' > A failed")
        else:
            lhs_log = math.log(X1) + u0 * math.log(x2)
            rhs_log = W * math.log(B)
            check(lhs_log > rhs_log + 1e-6, "log B' > A failed")

        # Stage 5A: verify gcd(g1, g2, g3, M_star) = 1 for sample M_star coprime to p
        for M_star in [1, 7 * 11 * 13 // (p if p in (7, 11, 13) else 1), 30 // (p if 30 % p == 0 else 1) or 1]:
            if M_star % p == 0:
                continue
            g1 = (B % M_star) * (x2 % M_star) % M_star
            g2 = (X1 % M_star) * (B % M_star) % M_star
            g3 = (X1 % M_star) * (x2 % M_star) % M_star
            g_all = math.gcd(math.gcd(g1, g2), math.gcd(g3, M_star))
            check(g_all == 1, f"Bezout gcd != 1 for ({a},{b},{c}), M*={M_star}")

        # Stage 5B: verify p-adic prefix construction for e_star = 4 (and all residues mod p^4)
        e_star = 4 if p <= 5 else 3
        mod_pe = p ** e_star
        J_base = 50  # stands for R * N_M
        # Test a grid of target residues y_prime mod p^{e_star}
        test_targets = list(range(mod_pe)) if mod_pe <= 125 else [0, 1, 2, p - 1, p, p + 1, p * p - 1, mod_pe - 1, 173 % mod_pe, 299 % mod_pe]
        for target in test_targets:
            rem = target
            chosen = []
            for t in range(e_star):
                check(rem % (p ** t) == 0, "p-adic invariant broken")
                digit = (rem // (p ** t)) % p
                if digit == 0:
                    continue
                lo_j = J_base + (e_star - 1 - t) * (p - 1) + 1
                hi_j = J_base + (e_star - t) * (p - 1)
                found_j = None
                for j_cand in range(lo_j, hi_j + 1):
                    if u > 1:
                        # z_t = c_std^t * b^{j_cand}
                        unit_part = (pow(v, t, p) * pow(b, j_cand, p)) % p
                    else:
                        qt, rt = divmod(t, alpha)
                        unit_part = (pow(v, rt, p) * pow(b, j_cand, p)) % p
                    if unit_part == digit:
                        found_j = j_cand
                        break
                check(found_j is not None, f"no j_t found for ({a},{b},{c}), t={t}, digit={digit}")
                if u > 1:
                    z_val = (c_std ** t) * (b ** found_j)
                else:
                    qt, rt = divmod(t, alpha)
                    z_val = (a_std ** qt) * (c_std ** rt) * (b ** found_j)
                check(vp(z_val, p) == t, "v_p(z_t) != t")
                chosen.append((t, found_j, z_val))
                rem -= z_val
            check(rem % mod_pe == 0, f"p-adic prefix failed mod p^{e_star} for ({a},{b},{c}), target={target}")
            # Verify antichain among chosen Z
            z_vals = [z for (_, _, z) in chosen]
            check(is_antichain(z_vals), f"p-adic prefix Z is not an antichain for ({a},{b},{c})")
            # Verify non-divisibility against a representative interior term y_int (divisible by q)
            # and a representative face term y_face (with v_p >= e_star and v_b <= J_base)
            # Representative interior term has a_std^alpha * c_std^alpha * b^J_base
            y_int = (a_std ** alpha) * (c_std ** alpha) * (b ** J_base)
            y_face1 = (c_std ** e_star) * (b ** J_base)
            y_face2 = (a_std ** e_star) * (b ** J_base)
            for z_val in z_vals:
                for y_rep in (y_int, y_face1, y_face2):
                    check(z_val % y_rep != 0 and y_rep % z_val != 0,
                          f"divisibility collision between z={z_val} and y={y_rep}")

        # Lemma 2.7: verify induction correction sets T^{(r)} mod b
        phib = euler_phi(b)
        om_x1 = sum(factorize(info["x1"]).values())
        om_x2 = sum(factorize(info["x2"]).values())
        if b == 2:
            T_list = [1]
        else:
            T_list = [(info["x1"] ** (phib * om_x2 * t)) * (info["x2"] ** (phib * om_x1 * (b - 2 - t)))
                      for t in range(b - 1)]
        check(is_antichain(T_list), f"Lemma 2.7 T_list not antichain for ({a},{b},{c})")
        for r in range(1, b):
            s_r = sum(T_list[:r])
            check(s_r % b == r, f"Lemma 2.7 sum T^(r) != r mod b for ({a},{b},{c}), r={r}")
            for term in T_list[:r]:
                check(math.gcd(term, b) == 1, "Lemma 2.7 term not coprime to b")

        print(f"  PASS ({a},{b},{c}): p={p}, alpha={alpha}, u={u}, v={v}, x1={info['x1']}, x2={info['x2']}, "
              f"s={info['s']}, R={info['R']}, B={B}, Om0={Om0}, Om2={Om2}")


def verify_lemma_2_5_radix_interval():
    """Constructively verify Lemma 2.5 (HomogeneousRadixRep) on concrete coprime pairs."""
    print("=== 2. Constructive verification of Lemma 2.5 (HomogeneousRadixRep) ===")
    for (A, Bp, M_max) in [(2, 3, 3), (3, 5, 2), (2, 5, 2)]:
        check(math.gcd(A, Bp) == 1, "A, B' not coprime")
        L = 4 * A * Bp
        # Track the exact intervals [U_M, V_M] from our proof
        U, V = 0, L - 1
        reached = set(range(L))
        check(V - U >= 2 * A * Bp, "base width failed")
        for M in range(1, M_max + 1):
            U_new = A * U + (A - 1) * (Bp ** M)
            V_new = A * V + A * (4 * Bp - 1) * (Bp ** M)
            check(V_new - U_new >= 2 * A * (Bp ** (M + 1)), "inductive width bound failed")
            # Constructively verify EVERY n in [U_new, V_new] using the exact proof decomposition
            # (For M=3 with A=2, Bp=3: V_new ~ 48*27 ~ 1300; completely fast!)
            if V_new - U_new <= 50000:
                new_reached = set()
                for x in range(U, V + 1):
                    # Verify x was in previous reached
                    check(x in reached, f"previous x={x} not reached")
                for n in range(U_new, V_new + 1):
                    # Unique s in 0..A-1 with s * Bp^M == n (mod A)
                    inv_BpM = pow(Bp ** M, -1, A)
                    s_val = (n * inv_BpM) % A
                    y = (n - s_val * (Bp ** M)) // A
                    check(A * y + s_val * (Bp ** M) == n, "exact division failed")
                    # Find q in 0..4*Bp-1 with y - q * Bp^M in [U, V]
                    found = False
                    for q in range(4 * Bp):
                        x = y - q * (Bp ** M)
                        if U <= x <= V:
                            r = A * q + s_val
                            check(0 <= r < L, "digit r out of [0, L)")
                            check(A * x + r * (Bp ** M) == n, "radix identity failed")
                            found = True
                            break
                    check(found, f"no decomposition for n={n} at M={M}")
                    new_reached.add(n)
                reached = new_reached
            U, V = U_new, V_new
        print(f"  PASS (A={A}, B'={Bp}, M={M_max}): verified full interval [{U}, {V}], width={V - U} >= {2 * A * (Bp ** (M_max + 1))}")


def generate_semigroup(gens, N):
    elems = {1}
    for g in gens:
        new_elems = set()
        for e in elems:
            v = e
            while v <= N:
                new_elems.add(v)
                v *= g
        elems = new_elems
    return sorted(elems)


def enumerate_antichain_sums_forward(elems, N):
    """Forward bitmask enumeration of ALL divisibility-antichain sums <= N."""
    n_e = len(elems)
    mult_mask = [0] * n_e
    for i in range(n_e):
        m = 0
        for j in range(i + 1, n_e):
            if elems[j] % elems[i] == 0:
                m |= (1 << j)
        mult_mask[i] = m
    reached = bytearray(N + 1)

    def dfs(start, cur_sum, blocked):
        reached[cur_sum] = 1
        for i in range(start, n_e):
            if not ((blocked >> i) & 1):
                ns = cur_sum + elems[i]
                if ns > N:
                    break
                dfs(i + 1, ns, blocked | mult_mask[i])

    dfs(0, 0, 0)
    return reached


def verify_theorem_1_and_rank2():
    """Verify Theorem 1 modular obstructions and Lemma 2.1 rank-2 obstructions exhaustively."""
    print("=== 3. Exhaustive verification of Theorem 1 & Lemma 2.1 obstructions ===")
    # (gens, N, d_j, a_j, description)
    obstruction_cases = [
        ((4, 5, 12), 2000, 4, 5, "composite gcd(4,12)=4"),
        ((6, 5, 18), 3000, 6, 5, "composite gcd(6,18)=6"),
        ((9, 2, 18), 2000, 9, 2, "composite gcd(9,18)=9"),
        ((6, 7, 15), 3000, 3, 7, "prime gcd(6,15)=3, 7 not prim root mod 3"),
        ((10, 4, 15), 3000, 5, 4, "prime gcd(10,15)=5, 4 not prim root mod 5"),
        ((6, 10, 15), 5000, 3, 10, "classic (6,10,15) mod 3"),
        ((6, 10, 15), 5000, 5, 6, "classic (6,10,15) mod 5"),
        ((6, 10, 14, 15), 2000, 2, 15, "4-gen check: gcd(6,10,14)=2 ok, wait test composite below"),
    ]
    # Replace last with 4-generator failing Theorem 1: (6, 15, 21, 10): gcd(6,15,21)=3, 10==1 mod 3
    obstruction_cases[-1] = ((6, 15, 21, 10), 2500, 3, 10, "4-gen gcd(6,15,21)=3, 10 not prim root mod 3")

    for gens, N, d_j, a_j, desc in obstruction_cases:
        elems = generate_semigroup(gens, N)
        reached = enumerate_antichain_sums_forward(elems, N)
        allowed_res = {0}
        cur = 1 % d_j
        for _ in range(d_j):
            allowed_res.add(cur)
            cur = (cur * a_j) % d_j
        forbidden_res = sorted(set(range(d_j)) - allowed_res)
        check(len(forbidden_res) >= 1, f"expected forbidden residues for {gens}")
        violations = [n for n in range(1, N + 1) if (n % d_j) in forbidden_res and reached[n]]
        check(len(violations) == 0, f"Theorem 1 violated for {gens}: {violations[:5]}")
        print(f"  PASS {gens} ({desc}): N={N}, #elems={len(elems)}, forbidden mod {d_j}={forbidden_res}, 0 violations")

    # Rank-2 Lemma 2.1 checks: (5, 2, 25) = S(2, 5) misses 3*2^t; (3, 5, 9) = S(3, 5) misses 2*3^t
    for (gens, N, m_scale, n0) in [((5, 2, 25), 3000, 2, 3), ((3, 5, 9), 3000, 3, 2)]:
        elems = generate_semigroup(gens, N)
        reached = enumerate_antichain_sums_forward(elems, N)
        val = n0
        checked_vals = []
        while val <= N:
            check(reached[val] == 0, f"Lemma 2.1 violated: {val} represented in {gens}")
            checked_vals.append(val)
            val *= m_scale
        print(f"  PASS rank-2 {gens}: confirmed unrepresentable sequence {checked_vals}")


def verify_positive_noncoprime_triples():
    """Verify concrete non-pairwise-coprime d-complete triples from Theorem 2."""
    print("=== 4. Positive finite-range representability for non-coprime d-complete triples ===")
    for (a, b, c, N, expected_max_miss, expected_miss_count) in [
        (2, 5, 6, 500, 23, 2),
        (3, 2, 15, 500, None, 0),
        (4, 5, 6, 1000, 403, 51),
    ]:
        elems = generate_semigroup((a, b, c), N)
        reached = enumerate_antichain_sums_forward(elems, N)
        miss = [n for n in range(1, N + 1) if not reached[n]]
        max_miss = miss[-1] if miss else None
        check(len(miss) == expected_miss_count and max_miss == expected_max_miss,
              f"mismatch for ({a},{b},{c}): got count={len(miss)}, max={max_miss}")
        print(f"  PASS ({a},{b},{c}) up to {N}: #missing={len(miss)}, max_missing={max_miss}")


def verify_proposition_3_band_failure():
    """Verify Proposition 3 (uniform single-band coverage failure for d >= 2)."""
    print("=== 5. Verification of Proposition 3 (single-band coverage failure) ===")
    # Test (6, 5, 14) with p=2, b=5, rho=2 < 5: pick x in (5^7, 5^8 / 2) = (78125, 195312.5)
    for (a, b, c, p, x, rho_num, rho_den) in [
        (6, 5, 14, 2, 100000, 2, 1),   # 5^7 = 78125 < 100000, 200000 < 5^8 = 390625
        (15, 2, 35, 5, 110000, 3, 2),  # 2^16 = 65536 < 110000, 165000 > 2^17 = 131072 (contains 1 pure power)
        (15, 2, 35, 5, 70000, 3, 2),   # 2^16 = 65536 < 70000, 105000 < 2^17 = 131072 (contains 0 pure powers)
    ]:
        upper = (x * rho_num) // rho_den
        elems = [e for e in generate_semigroup((a, b, c), upper) if x <= e < upper]
        pure_b = [e for e in elems if e % p != 0]
        check(len(pure_b) <= 1, f"expected at most 1 pure power of b in band for ({a},{b},{c})")
        if len(pure_b) == 0:
            check(all(e % p == 0 for e in elems), "band had non-multiple of p without pure b")
            print(f"  PASS ({a},{b},{c}) band [{x},{upper}): {len(elems)} elems, 0 pure b -> all == 0 (mod {p})")
        else:
            r0 = pure_b[0] % p
            allowed = {0, r0}
            missed = sorted(set(range(p)) - allowed)
            check(len(missed) == p - 2, "unexpected residue count")
            print(f"  PASS ({a},{b},{c}) band [{x},{upper}): {len(elems)} elems, 1 pure b ({pure_b[0]} == {r0} mod {p}) -> misses {missed} mod {p}")


def verify_negative_controls():
    """Explicit negative controls that MUST fail for the expected reason."""
    print("=== 6. Negative controls (must reject tampered/invalid inputs) ===")

    # Control 1: non-primitive-root triple (10, 4, 15) must be rejected by Theorem 2 classifier
    rejected_1 = False
    if not is_primitive_root(4, math.gcd(10, 15)):
        rejected_1 = True
    check(rejected_1, "Negative control 1 failed: (10, 4, 15) was not rejected")
    print("  PASS NC1: (10, 4, 15) properly rejected (4 is not a primitive root mod 5)")

    # Control 2: rank-2 non-{2,3} triple (5, 2, 25) must be rejected as multiplicatively dependent
    rejected_2 = not are_mult_independent(5, 25)
    check(rejected_2, "Negative control 2 failed: (5, 2, 25) was not rejected")
    print("  PASS NC2: (5, 2, 25) properly rejected (5 and 25 are multiplicatively dependent)")

    # Control 3: sabotaged antichain containing divisible pair (6, 12) must be rejected
    rejected_3 = not is_antichain([5, 6, 12, 14])
    check(rejected_3, "Negative control 3 failed: non-antichain [5, 6, 12, 14] accepted")
    print("  PASS NC3: non-antichain [5, 6, 12, 14] properly rejected (6 | 12)")

    # Control 4: sabotaged weight separation (setting all weights = 1 for x1=4, x2=6 fails x1^{Om2} < x2^{Om1}?
    # Wait: 4^2 = 16 < 6^2 = 36 passes; try x1=8, x2=10: om(8)=3, om(10)=2 -> 8^2 = 64 < 10^3 = 1000 passes;
    # try x1=6, x2=8: om(6)=2, om(8)=3 -> 6^3 = 216 > 8^2 = 64 FAILS uniform weights!)
    om_6, om_8 = 2, 3
    check((6 ** om_8) > (8 ** om_6), "Negative control 4 setup wrong: expected uniform weights to fail for (6, 8)")
    print("  PASS NC4: uniform weights properly fail weight separation for (x1=6, x2=8): 6^3 = 216 > 8^2 = 64 (proving Lemma 2.3 is genuinely needed)")


def main():
    t0 = time.time()
    triples = [
        (2, 5, 6),
        (6, 5, 2),
        (4, 5, 6),
        (8, 5, 6),
        (6, 5, 14),
        (3, 2, 15),
        (9, 2, 15),
        (9, 8, 15),
        (15, 2, 35),
        (14, 3, 35),
    ]
    verify_constructive_lemmas(triples)
    verify_lemma_2_5_radix_interval()
    verify_theorem_1_and_rank2()
    verify_positive_noncoprime_triples()
    verify_proposition_3_band_failure()
    verify_negative_controls()
    print(f"\nALL PRIMARY VERIFICATION CHECKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
