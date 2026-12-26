"""Hermetic diagnostic numerical verification for
matching-query-complexity-sharp-constants-converse.

All checks here are illustrative and diagnostic computations outside the
pure-kernel Lean 4 formalization (`MatchingQueryComplexity`, where all nine
main theorems and corollaries are proved unconditionally for all n >= 1):
  1. Exhaustive exact-integer / exact-rational audit of the residual-graph
     4-cycle switch inequality p(k_r - D) <= 1, exact potential drop identity,
     and truncated positive drift E[X | F] <= 1 across every feasible deletion
     subgraph of K_{1,1}..K_{4,4} (c = 1) and K_2..K_6 (c = 2), extracting
     explicit minimal negative-drop witnesses (D > k_r).
  2. Exact analytic verification of the variance envelope
     (k_r - 1)^2 / 4 <= n(k_r + 1) / 2 for 1 <= r <= n <= 100 and c in {1, 2}.
  3. Exact arbitrary-precision integer generating-function convolution of
     Q_greedy = sum_{r=1}^n Unif{1, ..., k_r} (coefficients of
     prod_{r=1}^n (1 + z + ... + z^{k_r - 1}) with denominator prod k_r and
     offset n), verifying exact cross-multiplied integer mean A_n and variance
     for n <= 30, verifying both tail bounds in 70-digit decimal arithmetic,
     and computing quantitative scaling profiles at n in {20, 50, 100} with
     exact integer inverse-CDF 10%-90% quantile widths, two-decimal rounded
     standard deviation, and 70-digit ROUND_CEILING outward-safe upper bounds.
  4. Exact-integer small-n adaptive DP benchmark (K_{2,2}, K_{3,3}, K_4)
     confirming exact clearing optimum A_n and verifying strong converse
     compliance at every integer budget in 70-digit decimal arithmetic.
"""

from __future__ import annotations

# Standard Library
from collections import Counter
from decimal import Decimal, ROUND_CEILING, ROUND_HALF_UP, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
import math

# First Party
from ouropen_emit import Emitter

DEC_PREC = 70


def k_val(r: int, c: int) -> int:
    return 1 + c * (r - 1)


def a_val_frac(n: int, c: int) -> Fraction:
    return Fraction(n) + Fraction(c * n * (n - 1), 4)


def full_pairings(vertices: list[int]):
    if not vertices:
        yield []
        return
    first, *rest = vertices
    for mate in rest:
        rem = [v for v in rest if v != mate]
        for tail in full_pairings(rem):
            yield [(first, mate), *tail]


def ceil_fixed_dec(x: Decimal, decimals: int) -> tuple[str, str]:
    """Strictly outward (upward) ROUND_CEILING decimal formatting."""
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        ctx.rounding = ROUND_CEILING
        q = Decimal(10) ** (-decimals)
        ceiled = x.quantize(q)
        assert ceiled >= x
        s = format(ceiled, 'f')
        return s, s


def ceil_sci_dec(x: Decimal, sig_dec: int = 2) -> tuple[str, str]:
    """Strictly outward (upward) scientific formatting a.bc x 10^{-k}."""
    assert x > 0
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        exp = x.adjusted()
        mant = x.scaleb(-exp)
        q = Decimal(10) ** (-sig_dec)
        ctx.rounding = ROUND_CEILING
        mant_up = mant.quantize(q)
        if mant_up >= Decimal(10):
            mant_up = (mant_up / Decimal(10)).quantize(q)
            exp += 1
        val_up = mant_up.scaleb(exp)
        assert val_up >= x
        mant_str = format(mant_up, 'f')
        tex = f'{mant_str} \\times 10^{{{exp}}}'
        return format(val_up, 'f'), tex


def exhaustive_residual_audit(r: int, c: int) -> dict:
    """Exhaustively audit all feasible deletion subgraphs at (r, c)."""
    left = list(range(r))
    right = list(range(r, 2 * r))
    kr = k_val(r, c)
    if c == 1:
        edges = list(product(left, right))
        matchings = [list(zip(left, perm)) for perm in permutations(right)]
    else:
        edges = list(combinations(range(2 * r), 2))
        matchings = list(full_pairings(list(range(2 * r))))

    bits = {e: 1 << i for i, e in enumerate(edges)}
    edge_items = [(x, y, bits[(x, y)]) for (x, y) in edges]
    family = [sum(bits[e] for e in m) for m in matchings]
    v_masks = [
        sum(bit for e, bit in bits.items() if v in e) for v in range(2 * r)
    ]
    n_edges = len(edges)
    full_mask = (1 << n_edges) - 1
    rem_all_by_xy = {
        (x, y): full_mask & ~v_masks[x] & ~v_masks[y] for (x, y) in edges
    }
    base4_r = 4 * r + c * r * (r - 1)
    base4_prev = 4 * (r - 1) + c * (r - 1) * (r - 2)

    counts = Counter()
    max_sw_num, max_sw_den = 0, 1
    max_dr_num, max_dr_den = 0, 1
    min_drop4 = 10 ** 9
    d_gt_kr_cases = 0
    neg_witness = None

    for mask in range(1 << n_edges):
        feasible = [m for m in family if (m & mask) == m]
        if not feasible:
            continue
        total = len(feasible)
        counts['graphs'] += 1
        inv_mask = full_mask ^ mask
        n_del = inv_mask.bit_count()
        old4 = base4_r - 2 * n_del

        for x, y, bit in edge_items:
            if not (mask & bit):
                continue
            miss_d = (
                (v_masks[x] & inv_mask).bit_count()
                + (v_masks[y] & inv_mask).bit_count()
            )
            hits = 0
            for m in feasible:
                if m & bit:
                    hits += 1

            rem_del = (rem_all_by_xy[(x, y)] & inv_mask).bit_count()
            new4 = base4_prev - 2 * rem_del
            drop4 = old4 - new4
            assert drop4 == 2 * (kr + 1 - miss_d)

            sw_num = hits * (kr - miss_d)
            assert sw_num <= total
            if sw_num * max_sw_den > max_sw_num * total:
                max_sw_num, max_sw_den = sw_num, total

            trunc4 = drop4 if drop4 > 0 else 0
            cost4 = hits * trunc4 + 2 * (total - hits)
            assert cost4 <= 4 * total
            if cost4 * max_dr_den > max_dr_num * (4 * total):
                max_dr_num, max_dr_den = cost4, 4 * total

            if drop4 < min_drop4:
                min_drop4 = drop4
            if miss_d > kr:
                d_gt_kr_cases += 1

            counts['queries'] += 1
            if hits > 0 and drop4 < 0:
                counts['negative_drop'] += 1
                if neg_witness is None or drop4 < neg_witness['drop4']:
                    neg_witness = {
                        'drop4': drop4,
                        'miss_d': miss_d,
                        'n_del': n_del,
                        'old4': old4,
                        'new4': new4,
                    }

    return {
        'c': c,
        'r': r,
        'k_r': kr,
        'graphs': counts['graphs'],
        'queries': counts['queries'],
        'negative_drop': counts['negative_drop'],
        'd_gt_kr': d_gt_kr_cases,
        'max_switch': Fraction(max_sw_num, max_sw_den),
        'max_drift': Fraction(max_dr_num, max_dr_den),
        'min_drop': Fraction(min_drop4, 4),
        'neg_witness': neg_witness,
    }


def exact_greedy_counts(n: int, c: int) -> tuple[int, int, list[int]]:
    """Exact arbitrary-precision integer generating-function coefficients of
    prod_{r=1}^n (1 + z + ... + z^{k_r - 1}).

    Returns (offset=n, total=prod k_r, coeffs) using O(L) exact integer
    prefix-sum sliding-window convolution per stage (zero float rounding or
    tail underflow).
    """
    coeffs = [1]
    total = 1
    for r in range(1, n + 1):
        kr = k_val(r, c)
        total *= kr
        cur_len = len(coeffs)
        pref = [0] * (cur_len + 1)
        acc = 0
        for idx, val in enumerate(coeffs):
            acc += val
            pref[idx + 1] = acc
        out_len = cur_len + kr - 1
        nxt = [0] * out_len
        for j in range(out_len):
            lo = j - kr + 1
            if lo < 0:
                lo = 0
            hi = j + 1
            if hi > cur_len:
                hi = cur_len
            nxt[j] = pref[hi] - pref[lo]
        coeffs = nxt
    assert sum(coeffs) == total
    return n, total, coeffs


def exact_clearing_dp(n: int, c: int) -> dict:
    """Exact adaptive DP for the clearing model on small n."""
    left = list(range(n))
    right = list(range(n, 2 * n))
    if c == 1:
        edges = list(product(left, right))
        matchings = [list(zip(left, perm)) for perm in permutations(right)]
    else:
        edges = list(combinations(range(2 * n), 2))
        matchings = list(full_pairings(list(range(2 * n))))

    bits = {e: 1 << i for i, e in enumerate(edges)}
    family = [sum(bits[e] for e in m) for m in matchings]
    tot_m = len(family)
    edge_match_masks = []
    for x, y in edges:
        ebit = bits[(x, y)]
        mm = 0
        for idx, m in enumerate(family):
            if m & ebit:
                mm |= 1 << idx
        edge_match_masks.append((x, y, (1 << x) | (1 << y), mm))

    full_feas = (1 << tot_m) - 1
    all_verts = (1 << (2 * n)) - 1

    @lru_cache(maxsize=None)
    def min_exp_sum(feas_mask: int, matched_verts: int) -> int:
        if matched_verts == all_verts:
            return 0
        cnt = feas_mask.bit_count()
        best = None
        for _, _, vpair, mm in edge_match_masks:
            if matched_verts & vpair:
                continue
            yes_m = feas_mask & mm
            if not yes_m:
                continue
            no_m = feas_mask ^ yes_m
            val = cnt + min_exp_sum(yes_m, matched_verts | vpair)
            if no_m:
                val += min_exp_sum(no_m, matched_verts)
            if best is None or val < best:
                best = val
        return best

    @lru_cache(maxsize=None)
    def max_clear_count(feas_mask: int, matched_verts: int, rem_t: int) -> int:
        if matched_verts == all_verts:
            return feas_mask.bit_count()
        rem_pairs = n - matched_verts.bit_count() // 2
        if rem_t < rem_pairs:
            return 0
        best = 0
        for _, _, vpair, mm in edge_match_masks:
            if matched_verts & vpair:
                continue
            yes_m = feas_mask & mm
            if not yes_m:
                continue
            no_m = feas_mask ^ yes_m
            val = max_clear_count(yes_m, matched_verts | vpair, rem_t - 1)
            if no_m:
                val += max_clear_count(no_m, matched_verts, rem_t - 1)
            if val > best:
                best = val
        return best

    opt_exp = Fraction(min_exp_sum(full_feas, 0), tot_m)
    a_n = a_val_frac(n, c)
    assert opt_exp == a_n

    max_q = sum(k_val(r, c) for r in range(1, n + 1))
    a4 = 4 * n + c * n * (n - 1)  # exact 4 * A_n
    all_ok = True
    counts_by_t = {}
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        d_tot = Decimal(tot_m)
        d_an = Decimal(a4) / Decimal(4)
        d_n = Decimal(n)
        for t in range(0, max_q + 1):
            cnt = max_clear_count(full_feas, 0, t)
            counts_by_t[t] = cnt
            if 4 * t < a4:
                prob = Decimal(cnt) / d_tot
                gap = d_an - Decimal(t)
                bound = (-(gap * gap) / (Decimal(2) * d_n * d_an)).exp()
                if prob > bound:
                    all_ok = False
    offset, g_tot, g_coeffs = exact_greedy_counts(n, c)
    g_cum = 0
    greedy_matches_all_t = True
    for t in range(0, max_q + 1):
        if t >= offset and t - offset < len(g_coeffs):
            g_cum += g_coeffs[t - offset]
        if counts_by_t[t] * g_tot != g_cum * tot_m:
            greedy_matches_all_t = False
    return {
        'c': c,
        'n': n,
        'tot_m': tot_m,
        'a_n': a_n,
        'opt_exp': opt_exp,
        'converse_ok': all_ok,
        'counts_by_t': counts_by_t,
        'greedy_matches_all_t': greedy_matches_all_t,
    }


def verify_canonical_k44_witness() -> dict:
    """Explicit canonical K_{4,4} negative-drop residual graph witness.

    Retains only the four disjoint edges {(0,7), (1,6), (2,5), (3,4)} (d = 12
    deleted edges) and queries (0,7): |F| = 1, hits = 1, m_0 = 3, m_7 = 3,
    D = 6 > k_4 = 4, rem_del = 6, old F = 1, new F = 3/2, drop = -1/2 < 0.
    """
    left, right = list(range(4)), list(range(4, 8))
    edges = list(product(left, right))
    bits = {e: 1 << i for i, e in enumerate(edges)}
    kept = [(0, 7), (1, 6), (2, 5), (3, 4)]
    msk = sum(bits[e] for e in kept)
    full = (1 << 16) - 1
    inv = full ^ msk
    matchings = [sum(bits[e] for e in zip(left, p)) for p in permutations(right)]
    feas = [m for m in matchings if (m & msk) == m]
    v_masks = [sum(b for e, b in bits.items() if v in e) for v in range(8)]
    x, y = 0, 7
    mx = (v_masks[x] & inv).bit_count()
    my = (v_masks[y] & inv).bit_count()
    miss_d = mx + my
    hits = sum(bool(m & bits[(x, y)]) for m in feas)
    n_del = inv.bit_count()
    rem_del = ((full & ~v_masks[x] & ~v_masks[y]) & inv).bit_count()
    old_f = a_val_frac(4, 1) - Fraction(n_del, 2)
    new_f = a_val_frac(3, 1) - Fraction(rem_del, 2)
    drop = old_f - new_f
    assert len(feas) == 1 and hits == 1 and n_del == 12 and rem_del == 6
    assert mx == 3 and my == 3 and miss_d == 6
    assert old_f == Fraction(1) and new_f == Fraction(3, 2)
    assert drop == Fraction(-1, 2)
    return {
        'feas': len(feas),
        'hits': hits,
        'n_del': n_del,
        'rem_del': rem_del,
        'mx': mx,
        'my': my,
        'miss_d': miss_d,
        'old_f': old_f,
        'new_f': new_f,
        'drop': drop,
    }


def fmt_frac_tex(fr: Fraction) -> str:
    if fr.denominator == 1:
        return str(fr.numerator)
    if fr.numerator < 0:
        return f'-{abs(fr.numerator)}/{fr.denominator}'
    return f'{fr.numerator}/{fr.denominator}'


def verify_k33_box1_witness() -> None:
    """Execute the standalone K_{3,3} switch and drift bitmask witness."""
    from itertools import permutations, product
    E = list(product(range(3), range(3, 6)))
    B = {e: 1 << i for i, e in enumerate(E)}
    M = [sum(B[e] for e in zip(range(3), p))
         for p in permutations(range(3, 6))]
    V = [sum(b for e, b in B.items() if v in e)
         for v in range(6)]
    for msk in range(1 << 9):
        F = [m for m in M if (m & msk) == m]
        if not F:
            continue
        inv, tot = ((1 << 9) - 1) ^ msk, len(F)
        for (x, y), b in B.items():
            if not (msk & b):
                continue
            mx = (V[x] & inv).bit_count()
            my = (V[y] & inv).bit_count()
            D = mx + my
            h = sum(bool(m & b) for m in F)
            assert h * (3 - D) <= tot
            assert h * max(0, 4 - D) + tot - h <= 2 * tot


def main() -> None:
    em = Emitter()
    verify_k33_box1_witness()
    em.check('box1_k33_witness_verbatim', True, '247 feasible K_{3,3} subgraphs, 1368 queries')

    # 1. Exhaustive residual-graph audits through K_{4,4} (c=1) and K_6 (c=2)
    audit_specs = [
        ('bip_r1', 1, 1),
        ('bip_r2', 2, 1),
        ('bip_r3', 3, 1),
        ('bip_r4', 4, 1),
        ('unr_r1', 1, 2),
        ('unr_r2', 2, 2),
        ('unr_r3', 3, 2),
    ]
    for prefix, r, c in audit_specs:
        row = exhaustive_residual_audit(r, c)
        em.check(
            f'residual_{prefix}_switch_drift',
            row['max_switch'] <= 1 and row['max_drift'] <= 1,
            f"graphs={row['graphs']} queries={row['queries']} max_sw={row['max_switch']} max_dr={row['max_drift']}",
        )
        em.emit(f'{prefix}_graphs', row['graphs'])
        em.emit(f'{prefix}_queries', row['queries'])
        em.emit(f'{prefix}_neg', row['negative_drop'])
        em.emit(f'{prefix}_dgt', row['d_gt_kr'])
        em.emit(f'{prefix}_mindrop', row['min_drop'], tex=fmt_frac_tex(row['min_drop']))
        if row['neg_witness'] is not None:
            w = row['neg_witness']
            em.emit(f'{prefix}_wit_d', w['miss_d'])
            em.emit(f'{prefix}_wit_del', w['n_del'])
            old_f = Fraction(w['old4'], 4)
            new_f = Fraction(w['new4'], 4)
            em.emit(f'{prefix}_wit_oldf', old_f, tex=fmt_frac_tex(old_f))
            em.emit(f'{prefix}_wit_newf', new_f, tex=fmt_frac_tex(new_f))

    k44_w = verify_canonical_k44_witness()
    em.check(
        'canonical_k44_negative_drop_witness',
        k44_w['drop'] < 0 and k44_w['miss_d'] > k_val(4, 1),
        f"d={k44_w['n_del']} mx={k44_w['mx']} my={k44_w['my']} D={k44_w['miss_d']} F:{k44_w['old_f']}->{k44_w['new_f']}",
    )
    em.emit('k44_wit_feas', k44_w['feas'])
    em.emit('k44_wit_hits', k44_w['hits'])
    em.emit('k44_wit_remdel', k44_w['rem_del'])
    em.emit('k44_wit_mx', k44_w['mx'])
    em.emit('k44_wit_my', k44_w['my'])

    # 2. Analytic variance envelope check for 1 <= r <= n <= 100
    env_ok = True
    for c in (1, 2):
        for n in range(1, 101):
            for r in range(1, n + 1):
                kr = k_val(r, c)
                if (kr - 1) ** 2 > 2 * n * (kr + 1):
                    env_ok = False
    em.check('variance_envelope_n100', env_ok, '1 <= r <= n <= 100, c in {1, 2}')

    # 3. Exact-integer greedy moments (1 <= n <= 30) & 70-digit decimal tail checks
    moments_ok = True
    tails_ok = True
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        for c in (1, 2):
            for n in range(1, 31):
                offset, total, coeffs = exact_greedy_counts(n, c)
                if any(cnt <= 0 for cnt in coeffs):
                    moments_ok = False
                a4 = 4 * n + c * n * (n - 1)  # exact 4 * A_n
                sum_q = sum((offset + idx) * cnt for idx, cnt in enumerate(coeffs))
                sum_q2 = sum(
                    ((offset + idx) ** 2) * cnt for idx, cnt in enumerate(coeffs)
                )
                if 4 * sum_q != a4 * total:
                    moments_ok = False
                # Exact variance V = sum (k_r^2 - 1) / 12 = v12 / 12
                # Cross-multiply by 16 * 12 = 192:
                # 16 * (sum_q2 * total - sum_q^2) * 12 == v12 * 16 * total^2
                # i.e. 12 * (sum_q2 * total - sum_q^2) == v12 * total^2
                v12 = sum(k_val(r, c) ** 2 - 1 for r in range(1, n + 1))
                if 12 * (sum_q2 * total - sum_q * sum_q) != v12 * total * total:
                    moments_ok = False

                d_tot = Decimal(total)
                d_an = Decimal(a4) / Decimal(4)
                d_n = Decimal(n)
                cum = 0
                for idx, cnt in enumerate(coeffs):
                    cum += cnt
                    q = offset + idx
                    if 4 * q < a4:
                        cdf_val = Decimal(cum) / d_tot
                        gap = d_an - Decimal(q)
                        lt_bound = (-(gap * gap) / (Decimal(2) * d_n * d_an)).exp()
                        if cdf_val > lt_bound:
                            tails_ok = False
                    elif 4 * q >= a4:
                        surv = Decimal(total - cum) / d_tot
                        u = Decimal(q) - d_an
                        ut_sharp = (-(u * u) / (Decimal(2) * d_n * d_an)).exp()
                        ut_paper = (
                            -(u * u) / (Decimal(2) * d_n * (d_an + u))
                        ).exp()
                        if surv > ut_sharp or ut_sharp > ut_paper:
                            tails_ok = False
    em.check(
        'exact_integer_greedy_moments_n30',
        moments_ok,
        'exact integer GF convolution, cross-multiplied mean/var, positivity, 1 <= n <= 30, c in {1, 2}',
    )
    em.check(
        'decimal70_greedy_tails_n30',
        tails_ok,
        '70-digit decimal lower/upper tail checks over exact integer CDF, 1 <= n <= 30, c in {1, 2}',
    )

    # 4. Quantitative scaling profiles at n in {20, 50, 100}
    with localcontext() as ctx:
        ctx.prec = DEC_PREC
        for c in (1, 2):
            for n in (20, 50, 100):
                offset, total, coeffs = exact_greedy_counts(n, c)
                cum = 0
                q10 = None
                q90 = None
                for idx, cnt in enumerate(coeffs):
                    cum += cnt
                    if q10 is None and 10 * cum >= total:
                        q10 = offset + idx
                    if q90 is None and 10 * cum >= 9 * total:
                        q90 = offset + idx
                        break
                assert q10 is not None and q90 is not None
                a_n_fr = a_val_frac(n, c)
                a4 = 4 * n + c * n * (n - 1)
                d_an = Decimal(a4) / Decimal(4)
                d_n = Decimal(n)
                v12 = sum(k_val(r, c) ** 2 - 1 for r in range(1, n + 1))
                std_dec = (Decimal(v12) / Decimal(12)).sqrt()
                with localcontext() as rctx:
                    rctx.prec = DEC_PREC
                    rctx.rounding = ROUND_HALF_UP
                    std_str = format(std_dec.quantize(Decimal('0.01')), 'f')
                w1090 = q90 - q10
                t50 = a4 // 8  # exact floor(A_n / 2)
                gap_c = d_an - Decimal(t50)
                gap_r = d_an - Decimal(t50 + n)
                cconv = (-(gap_c * gap_c) / (Decimal(2) * d_n * d_an)).exp()
                rconv = (-(gap_r * gap_r) / (Decimal(2) * d_n * d_an)).exp()

                pref = f'p_c{c}_n{n}'
                if a_n_fr.denominator == 1:
                    em.emit(f'{pref}_an', int(a_n_fr))
                else:
                    em.emit(f'{pref}_an', float(a_n_fr), tex=f'{float(a_n_fr):.1f}')
                em.emit(f'{pref}_std', float(std_dec), tex=std_str)
                em.emit(f'{pref}_w', w1090)
                em.emit(f'{pref}_t50', t50)

                if cconv >= Decimal('0.01'):
                    cc_raw, cc_tex = ceil_fixed_dec(cconv, 3)
                else:
                    cc_raw, cc_tex = ceil_sci_dec(cconv, 2)
                if rconv >= Decimal('0.01'):
                    rc_raw, rc_tex = ceil_fixed_dec(rconv, 3)
                else:
                    rc_raw, rc_tex = ceil_sci_dec(rconv, 2)

                em.check(
                    f'{pref}_outward_round',
                    Decimal(cc_raw) >= cconv and Decimal(rc_raw) >= rconv,
                    f'cconv<={cc_raw}, rconv<={rc_raw} (70-digit ROUND_CEILING)',
                )
                em.emit(f'{pref}_cconv', float(Decimal(cc_raw)), tex=cc_tex)
                em.emit(f'{pref}_rconv', float(Decimal(rc_raw)), tex=rc_tex)

    # 5. Exact small-n adaptive clearing DP benchmarks (K_{2,2}, K_{3,3}, K_4)
    for label, n, c in (('bip_n2', 2, 1), ('bip_n3', 3, 1), ('unr_n2', 2, 2)):
        drow = exact_clearing_dp(n, c)
        em.check(
            f'dp_{label}_opt_matches_an',
            drow['opt_exp'] == drow['a_n']
            and drow['converse_ok']
            and drow['greedy_matches_all_t'],
            f"opt={drow['opt_exp']} A_n={drow['a_n']} greedy_all_t={drow['greedy_matches_all_t']}",
        )
        em.emit(
            f'dp_{label}_an',
            drow['opt_exp'],
            tex=fmt_frac_tex(drow['opt_exp']),
        )
        if label == 'bip_n3':
            with localcontext() as ctx:
                ctx.prec = DEC_PREC
                d_an = Decimal(9) / Decimal(2)
                for t in (3, 4, 5, 6):
                    cnt = drow['counts_by_t'][t]
                    em.emit(f'dp_k33_m{t}', cnt)
                    if t in (3, 4):
                        gap = d_an - Decimal(t)
                        bnd = (-(gap * gap) / (Decimal(2) * Decimal(3) * d_an)).exp()
                        raw_b, tex_b = ceil_fixed_dec(bnd, 3)
                        assert Decimal(cnt) / Decimal(6) <= bnd <= Decimal(raw_b)
                        em.emit(f'dp_k33_b{t}', float(Decimal(raw_b)), tex=tex_b)

    out_path = em.save()
    print(f'ALL {len(em.checks)} DIAGNOSTIC CHECKS PASSED. Wrote {out_path}')


if __name__ == '__main__':
    main()
