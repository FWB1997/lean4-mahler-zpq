#!/usr/bin/env python3
"""
Standalone exact-rational (fractions.Fraction) and numerical verification script
for Paper I (Generalized Mahler Z_{p/q}-Numbers and Mahler 3/2 Problem).

Checks:
1. Exact Perron-Markov return probabilities p_0 .. p_17 for Mahler 3/2,
   min_{3 <= n <= 17} p_n = p_8 = 3328/6561, integer sqrt(5) certificate
   800000000000 < 894441^2, exact rational contraction r_0 <= 962219/1000000,
   and certified exponent delta_{3/2} > 0.016036.
2. Exact operator Fourier identity, injectivity of Psi_k^{(p,q)}, and
   universal closed-form contraction r_0(p, q) <= 1 - S(p, q) / 16 across
   prime and composite denominators q in {2, 3, 4, 6}.
3. Exact subgroup Poisson summation over H_v = q^v Z / q^k Z for composite
   denominators q in {4, 6, 12}.
"""

from __future__ import annotations

import cmath
import math
from fractions import Fraction


def check_theorem1_mahler32() -> None:
    print("=== [1/3] Theorem 1 (Mahler 3/2 p2-skipping certificate) ===")
    dist: dict[Fraction, Fraction] = {Fraction(1, 2): Fraction(1, 1)}
    p_list: list[Fraction] = [Fraction(1, 1)]
    for _ in range(1, 18):
        nxt: dict[Fraction, Fraction] = {}
        for b, prob in dist.items():
            if b <= Fraction(1, 3):
                nb = Fraction(3, 2) * b
                nxt[nb] = nxt.get(nb, Fraction(0)) + prob
            else:
                q0 = Fraction(1, 3) / b
                q1 = Fraction(1, 1) - q0
                nxt[Fraction(1, 2)] = nxt.get(Fraction(1, 2), Fraction(0)) + prob * q0
                nb1 = Fraction(3, 2) * b - Fraction(1, 2)
                nxt[nb1] = nxt.get(nb1, Fraction(0)) + prob * q1
        dist = nxt
        assert sum(dist.values()) == Fraction(1, 1)
        p_list.append(dist.get(Fraction(1, 2), Fraction(0)))

    assert p_list[0] == Fraction(1, 1)
    assert p_list[1] == Fraction(2, 3)
    assert p_list[2] == Fraction(4, 9)
    assert p_list[8] == Fraction(3328, 6561)
    assert min(p_list[3:18]) == Fraction(3328, 6561)

    # Integer certificate for 11317/100000 < (16/27)*(1 - (1 + sqrt(5))/4)
    assert 800_000_000_000 < 894_441 ** 2
    kappa0 = Fraction(11317, 100000)
    kappa0_exact = (16.0 / 27.0) * (1.0 - math.cos(math.pi / 5.0))
    assert float(kappa0) < kappa0_exact

    m_pre, r_max, m_tot = 18, 14, 21
    p_hit = Fraction(2, 3) * Fraction(3328, 6561)  # 6656 / 19683
    u_star = Fraction(3, 1) * (Fraction(3, 2) ** r_max)
    c21 = Fraction(2, 3) ** m_tot
    beta = Fraction(1, 20000)
    S = kappa0 * p_hit

    v1 = (1 + beta * (c21 * u_star + 6 * (1 - c21))) / (1 + beta * u_star)
    v2a = (1 - S + beta * (c21 * 2 + 6 * (1 - c21) - 2 * S)) / (1 + 2 * beta)
    v2b = (1 - S + beta * (c21 * u_star + 6 * (1 - c21) - 2 * S)) / (1 + beta * u_star)
    r0_exact = (1 + 6 * beta) * max(v1, v2a, v2b)
    r0_cert = Fraction(962219, 1000000)
    assert r0_exact <= r0_cert

    rho = 1.0 - 1.0 / math.log2(3.0)
    c2 = -math.log(float(r0_cert)) / math.log(1.0 / rho)
    delta_m32 = c2 * math.log2(4.0 / 3.0)
    assert delta_m32 > 0.016036

    print(f"  min(p_3..p_17) = p_8 = {p_list[8]} ({float(p_list[8]):.8f})")
    print(f"  exact r_0 = {float(r0_exact):.8f} <= {r0_cert} ({float(r0_cert):.6f})")
    print(f"  certified delta_(3/2) = {delta_m32:.8f} > 0.016036")


def check_theorem2_general_zpq() -> None:
    print("\n=== [2/3] Theorem 2 (All coprime q < p < q^2, prime and composite q) ===")
    test_pairs = [
        (3, 2), (4, 3), (5, 3), (7, 3),
        (5, 4), (7, 4), (11, 4), (15, 4),
        (7, 6), (13, 6), (25, 6), (35, 6),
    ]
    for p, q in test_pairs:
        assert math.gcd(p, q) == 1 and q < p < q * q
        k = 4 if q <= 4 else 3
        mod = q ** k

        states: list[tuple[tuple[int, ...], Fraction]] = [((), Fraction(1, q))]
        for _ in range(k):
            nxt: list[tuple[tuple[int, ...], Fraction]] = []
            for w, b in states:
                mb = math.ceil(p * b) - 1
                for d in range(mb):
                    nxt.append((w + (d,), Fraction(1, q)))
                nxt.append((w + (mb,), Fraction(p, q) * b - Fraction(mb, q)))
            states = nxt

        words = [w for w, _ in states]
        invp = pow(p, -1, mod)
        invp_pows = [invp]
        for _ in range(1, k):
            invp_pows.append((invp_pows[-1] * invp) % mod)
        pts = [(-sum(w[j] * (q ** j) * invp_pows[j] for j in range(k))) % mod for w in words]
        assert len(set(pts)) == len(pts), f"Injectivity failed for {p}/{q}"

        def eval_P(thetas: list[float], idx: int, b: Fraction) -> complex:
            if idx == len(thetas):
                return complex(Fraction(1, 1) / b)
            th = thetas[idx]
            mb = math.ceil(p * b) - 1
            s = 0j
            for d in range(mb):
                s += float(Fraction(1, p) / b) * cmath.exp(2j * math.pi * d * th) * eval_P(thetas, idx + 1, Fraction(1, q))
            w_last = float((p * b - mb) / (p * b))
            s += w_last * cmath.exp(2j * math.pi * mb * th) * eval_P(thetas, idx + 1, Fraction(p, q) * b - Fraction(mb, q))
            return s

        for r in [1, q, q + 1]:
            if r >= mod:
                continue
            direct = sum(cmath.exp(2j * math.pi * ((r * x) % mod) / mod) for x in pts)
            thetas = [
                ((-r * pow(p, -(j + 1), q ** (k - j))) % (q ** (k - j))) / (q ** (k - j))
                for j in range(k)
            ]
            op_val = (1.0 / q) * ((p / q) ** k) * eval_P(thetas, 0, Fraction(1, q))
            assert abs(direct - op_val) < 1e-10

        K = Fraction(p * q, p - q)
        D = p // q
        delta_star = 1.0 / (p + q)
        if p >= 2 * q:
            d_core = 1
            kappa = (q / p) * (D - math.sin(math.pi * D * delta_star) / math.sin(math.pi * delta_star))
        else:
            b1 = Fraction(p - q, q * q)
            s_step = 0
            cur = b1
            while cur <= Fraction(1, p):
                cur *= Fraction(p, q)
                s_step += 1
            d_core = s_step + 2
            kappa = 2.0 * ((q / p) ** d_core) * (1.0 - math.cos(math.pi * delta_star))

        m_pre = max(1, math.ceil(math.log(4 * q / (p - q)) / math.log(p / q)) + 1)
        m_tot = m_pre + d_core
        u_star = Fraction(p, 1) * (Fraction(p, q) ** (m_pre - 1))
        c = Fraction(q, p) ** m_tot
        assert u_star >= 4 * K and c <= Fraction(1, 4)

        p_hit = (q / p) * ((D * q / p) ** (m_pre - 1))
        S = kappa * p_hit
        assert 0.0 < S < 0.4
        beta = S / (4.0 * float(K))
        R1_us = (1 + beta * (float(c) * float(u_star) + float(K) * (1 - float(c)))) / (1 + beta * float(u_star))
        R2_q = (1 - S + beta * (float(c) * q + float(K) * (1 - float(c)) - q * S)) / (1 + q * beta)
        R2_us = (1 - S + beta * (float(c) * float(u_star) + float(K) * (1 - float(c)) - q * S)) / (1 + beta * float(u_star))
        act_r0 = (1 + float(K) * beta) * max(R1_us, R2_q, R2_us)
        bound_r0 = 1.0 - S / 16.0
        assert act_r0 <= bound_r0 + 1e-15

        rho = 1.0 - math.log(q) / math.log(p)
        delta_pq = (math.log(q * q / p) / math.log(q)) * (-math.log(bound_r0) / math.log(1.0 / rho))
        assert delta_pq > 0.0
        print(f"  {p:2d}/{q} | D={D} d_core={d_core:2d} m_pre={m_pre:2d} | act_r0={act_r0:.8f} <= 1-S/16={bound_r0:.8f} | delta={delta_pq:.3e}")


def check_composite_subgroup_poisson() -> None:
    print("\n=== [3/3] Subgroup Poisson summation for composite q = 4, 6, 12 ===")
    for q, k, N in [(4, 4, 4), (6, 3, 6), (12, 2, 4)]:
        mod = q ** k
        R = mod // N
        assert R >= 2 * q
        ind2 = [1 if (x == 0 or mod - 2 * N < x < mod) else 0 for x in range(mod)]
        w = [sum(ind2[(x - y) % mod] for y in range(2 * N)) / N for x in range(mod)]
        w_hat = [
            sum(w[x] * cmath.exp(2j * math.pi * r * x / mod) for x in range(mod)).real
            for r in range(mod)
        ]
        V0 = int(math.floor(math.log(R / 2.0) / math.log(q)))
        for v in range(V0 + 1):
            step = q ** v
            lhs = sum(w_hat[r] for r in range(0, mod, step)) / mod
            rhs = 2.0 / step
            assert abs(lhs - rhs) < 1e-10
    print("  Subgroup Poisson summation verified across all shells for q in {4, 6, 12}.")


if __name__ == "__main__":
    check_theorem1_mahler32()
    check_theorem2_general_zpq()
    check_composite_subgroup_poisson()
    print("\nALL CONSTANT AND OPERATOR CHECKS PASSED.")
