#!/usr/bin/env python3
"""
Standalone Zero-Shared-Code Verifier for Erdős–Gyárfás f(6) and f(7) Witnesses
Author: de Vallibus (@devallibus), github.com/devallibus
License: Apache-2.0

Independently certifies JSON and graph6 (.g6 / .g6.gz) cubic graph witnesses
without any external solver dependencies:

1. Full-Graph Mode (.json with explicit `edges` / `graph6` and `vertex_blocks`):
   - Verifies exact order N, size M = 3N/2, simplicity, connectedness, and 3-regularity.
   - Extracts the 3-edge-cut quotient graph B directly from `vertex_blocks` and `edges`:
     * Checks |delta(V_u)| == 3 and connectedness of every induced block G[V_u];
     * Enumerates all internal simple cycles of every G[V_u] by fresh NetworkX DFS and
       asserts zero forbidden powers of two;
     * Enumerates all port-to-port simple path lengths inside every G[V_u] by fresh DFS;
     * Computes the exact Cutoff Lemma bound `k_needed`;
     * Runs exact monotone-lower-bound pruned simple-cycle enumeration (or brute-force up
       to `k_needed` with `--unpruned-cutoff`) and verifies exact Minkowski sums avoid
       {4, 8, ..., 2^k}.
   - Runs direct full-graph C3, C4, and C8 simple-cycle counters directly on G.

2. Graph6 Certificate Mode (.g6 / .g6.gz):
   - Decodes the canonical graph6 string (decompressing gzip automatically if .g6.gz).
   - Verifies exact order N, size M = 3N/2, simplicity, connectedness, 3-regularity,
     and direct full-graph C3, C4, C8 counts (plus exact edge-set equivalence against
     a companion .json file when `--match-json <path>` is supplied).

3. Algebraic Equivariant Quotient Mode (.json with `mode == "algebraic_equivariant"`):
   - Reconstructs the finite group SL(2, 83) from scratch from the generating matrices
     `gen_a`, `gen_b`, verifies det(a) = det(b) = 1 (mod 83), exact group order 571,704,
     connectedness of Theta(SL(2, 83); I, a, b) (base_n = 1,143,408), free Borel B_83
     orbit partition (168 orbits of exact size 6,806), and exact base girth g = 30 via
     rooted BFS.
   - Reconstructs raw subcubic 3-port gadgets {G1, G3, G7, G15} from scratch and verifies
     internal cycle avoidance and contiguous corner path-length intervals by fresh DFS.
   - Runs exact bidirectional line-digraph Dijkstra of radius <= 64 across all 252
     side-0 orbit-representative arcs, unconditionally certifying that every non-internal
     simple cycle has lifted length >= 129 (avoiding {4, 8, 16, 32, 64, 128}).
"""

import argparse
import gzip
import json
import time
from collections import defaultdict, deque
import networkx as nx


def decode_graph6(g6: str) -> nx.Graph:
    s = g6.strip().encode("ascii")
    if s[0] != 126:
        n = s[0] - 63
        idx = 1
    elif s[1] != 126:
        n = ((s[1] - 63) << 12) | ((s[2] - 63) << 6) | (s[3] - 63)
        idx = 4
    else:
        raise ValueError("Unsupported 8-byte graph6 header")

    G = nx.Graph()
    G.add_nodes_from(range(n))
    bits = []
    for b in s[idx:]:
        val = b - 63
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)

    k = 0
    for j in range(1, n):
        for i in range(j):
            if k < len(bits) and bits[k] == 1:
                G.add_edge(i, j)
            k += 1
    return G


def count_small_cycles_direct(G: nx.Graph, target_len: int) -> int:
    n = G.number_of_nodes()
    if n < target_len:
        return 0
    adj = [sorted(G.neighbors(u)) for u in range(n)]
    path_len = target_len - 1
    left_len = path_len // 2
    right_len = path_len - left_len

    def collect_paths(start: int, depth: int, base_forbid: int):
        res = defaultdict(list)
        stack = [(start, 0, base_forbid, 0)]
        while stack:
            cur, d, forb, inter = stack.pop()
            if d == depth:
                res[cur].append(inter)
                continue
            nd = d + 1
            for w in adj[cur]:
                bit = 1 << w
                if not (forb & bit):
                    if nd == depth:
                        res[w].append(inter)
                    else:
                        stack.append((w, nd, forb | bit, inter | bit))
        return res

    total_edge_hits = 0
    for u, v in G.edges():
        if u > v:
            u, v = v, u
        base_forbid = (1 << u) | (1 << v)
        left = collect_paths(u, left_len, base_forbid)
        if not left:
            continue
        right = collect_paths(v, right_len, base_forbid)
        for mid, lmasks in left.items():
            rmasks = right.get(mid)
            if not rmasks:
                continue
            for lm in lmasks:
                for rm in rmasks:
                    if (lm & rm) == 0:
                        total_edge_hits += 1

    assert total_edge_hits % target_len == 0
    return total_edge_hits // target_len


def exact_girth_adj(adj_slots) -> int:
    n = len(adj_slots)
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            if 2 * du + 1 >= best:
                break
            for v, _ in adj_slots[u]:
                if dist[v] == -1:
                    dist[v] = du + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cand = du + dist[v] + 1
                    if cand < best:
                        best = cand
    return best


def verify_partition_quotient_independent(
    G: nx.Graph,
    blocks: list[list[int]],
    forbid_powers: set[int],
    unpruned: bool = False,
) -> dict:
    """Zero-shared-code 3-edge-cut quotient extractor and Minkowski-sum verifier."""
    n = G.number_of_nodes()
    all_verts = [v for blk in blocks for v in blk]
    assert sorted(all_verts) == list(range(n)), "Blocks do not partition V(G)!"

    block_of = [0] * n
    for b_idx, blk in enumerate(blocks):
        for v in blk:
            block_of[v] = b_idx

    nb = len(blocks)
    boundary_edges = [[] for _ in range(nb)]
    inter_edges = []
    for u, v in sorted(G.edges()):
        bu, bv = block_of[u], block_of[v]
        if bu != bv:
            eid = len(inter_edges)
            inter_edges.append((bu, u, bv, v))
            boundary_edges[bu].append((eid, u, bv))
            boundary_edges[bv].append((eid, v, bu))

    for b_idx in range(nb):
        assert len(boundary_edges[b_idx]) == 3, f"Block {b_idx} boundary size != 3!"

    slot_of_eid = {}
    for b_idx in range(nb):
        for s_idx, (eid, _v, _ob) in enumerate(boundary_edges[b_idx]):
            slot_of_eid[(b_idx, eid)] = s_idx

    adj_slots = [[None] * 3 for _ in range(nb)]
    for eid, (bu, _u, bv, _v) in enumerate(inter_edges):
        su = slot_of_eid[(bu, eid)]
        sv = slot_of_eid[(bv, eid)]
        adj_slots[bu][su] = (bv, sv)
        adj_slots[bv][sv] = (bu, su)

    base_G = nx.Graph()
    base_G.add_nodes_from(range(nb))
    for bu, _u, bv, _v in inter_edges:
        assert bu != bv and not base_G.has_edge(bu, bv), "Base quotient graph is not simple!"
        base_G.add_edge(bu, bv)
    assert nx.is_connected(base_G) and all(d == 3 for _, d in base_G.degree())
    base_girth = exact_girth_adj(adj_slots)
    base_bip = nx.is_bipartite(base_G)

    max_forbid = max(forbid_powers)
    corner_sets = [[None] * 3 for _ in range(nb)]
    corner_mins = [[0] * 3 for _ in range(nb)]
    min_step_per_block = []

    for b_idx, blk in enumerate(blocks):
        sub = G.subgraph(blk)
        assert nx.is_connected(sub), f"Block {b_idx} is disconnected!"
        if len(blk) >= 3:
            for cyc in nx.simple_cycles(sub):
                clen = len(cyc)
                if clen in forbid_powers:
                    raise AssertionError(f"Block {b_idx} contains internal forbidden C_{clen}!")

        pverts = [boundary_edges[b_idx][s][1] for s in range(3)]
        for s_in in range(3):
            for s_out in range(s_in + 1, 3):
                opp = 3 - s_in - s_out
                va, vb = pverts[s_in], pverts[s_out]
                if va == vb:
                    lens = frozenset({0})
                else:
                    lens = frozenset(len(p) - 1 for p in nx.all_simple_paths(sub, va, vb))
                assert lens, f"Empty path set in block {b_idx}"
                corner_sets[b_idx][opp] = lens
                corner_mins[b_idx][opp] = min(lens)
        min_step_per_block.append(1 + min(corner_mins[b_idx]))

    min_steps_sorted = sorted(min_step_per_block)
    running = 0
    k_needed = 0
    for idx, st in enumerate(min_steps_sorted):
        running += st
        if running <= max_forbid:
            k_needed = idx + 1
        else:
            break

    def check_cycle(cyc_corners):
        cur = {0}
        for u, opp in cyc_corners:
            plens = corner_sets[u][opp]
            nxt = set()
            for a in cur:
                for b in plens:
                    val = a + 1 + b
                    nxt.add(val if val <= max_forbid else max_forbid + 1)
            cur = nxt
        hit = cur & forbid_powers
        if hit:
            raise AssertionError(
                f"Base cycle of len {len(cyc_corners)} lifts to forbidden {sorted(hit)}!"
            )
        return sum(1 + corner_mins[u][opp] for u, opp in cyc_corners)

    search_cap = max_forbid + 12 if not unpruned else 10**9
    len_cap = k_needed

    checked_critical = 0
    min_lifted = 10**9

    for start in range(nb):
        st_cmin_floor = min(corner_mins[start])
        for s_first in range(3):
            nxt, s_in = adj_slots[start][s_first]
            if nxt <= start:
                continue
            path_v = [start, nxt]
            path_in = [0, s_in]
            path_out = [s_first]

            def dfs(cur, cur_in, vis, cur_min):
                nonlocal checked_critical, min_lifted
                k = len(path_v)
                c_arr = corner_mins[cur]
                for s_out in range(3):
                    if s_out == cur_in:
                        continue
                    opp_cur = 3 - cur_in - s_out
                    nxt_min = cur_min + 1 + c_arr[opp_cur]
                    w, w_in = adj_slots[cur][s_out]
                    if w == start:
                        if k >= 3 and s_first < w_in:
                            opp_st = 3 - w_in - s_first
                            mn = nxt_min + corner_mins[start][opp_st]
                            if mn < min_lifted:
                                min_lifted = mn
                            if mn <= max_forbid or unpruned:
                                path_out.append(s_out)
                                path_in[0] = w_in
                                cyc_c = [
                                    (path_v[i], 3 - path_in[i] - path_out[i])
                                    for i in range(k)
                                ]
                                path_out.pop()
                                check_cycle(cyc_c)
                                checked_critical += 1
                    elif k < len_cap and w > start and not (vis & (1 << w)):
                        if nxt_min + st_cmin_floor <= search_cap:
                            path_out.append(s_out)
                            path_v.append(w)
                            path_in.append(w_in)
                            dfs(w, w_in, vis | (1 << w), nxt_min)
                            path_v.pop()
                            path_in.pop()
                            path_out.pop()

            dfs(nxt, s_in, (1 << start) | (1 << nxt), 1)

    return {
        "base_n": nb,
        "base_girth": base_girth,
        "base_bipartite": base_bip,
        "k_needed": k_needed,
        "checked_critical_cycles_le_max_forbid": checked_critical,
        "min_lifted_cycle": min_lifted,
    }


def verify_graph6_file(path: str, match_json: str | None = None):
    t0 = time.time()
    if path.endswith(".gz"):
        with gzip.open(path, "rt", encoding="ascii") as f:
            g6 = f.read().strip()
    else:
        with open(path, "r", encoding="ascii") as f:
            g6 = f.read().strip()

    G = decode_graph6(g6)
    n = G.number_of_nodes()
    m = G.number_of_edges()
    assert m == 3 * n // 2, f"Size mismatch: {m} vs {3*n//2}"
    assert nx.is_connected(G), "Disconnected graph6 graph!"
    assert all(d == 3 for _, d in G.degree()), "Graph6 graph is not 3-regular!"

    c3 = count_small_cycles_direct(G, 3)
    c4 = count_small_cycles_direct(G, 4)
    c8 = count_small_cycles_direct(G, 8)
    assert c4 == 0 and c8 == 0, f"Direct C4/C8 check failed: {(c4, c8)}"

    matched_note = ""
    if match_json:
        with open(match_json, "r", encoding="utf-8") as f:
            data = json.load(f)
        assert n == data["n"], f"Order mismatch vs {match_json}: {n} vs {data['n']}"
        edges_g6 = {tuple(sorted(e)) for e in G.edges()}
        edges_js = {tuple(sorted(e)) for e in data["edges"]}
        assert edges_g6 == edges_js, f"Edge-set mismatch vs {match_json}!"
        matched_note = f", exact_edge_match={match_json}"

    dt = time.time() - t0
    print(f"[PASS {dt:.2f}s] {path} (Graph6 Round-Trip Certificate)")
    print(f"  N={n}, M={m}, cubic=True, connected=True, C3={c3}, C4={c4}, C8={c8}{matched_note}")


def verify_algebraic_equivariant(path: str, data: dict):
    """Zero-shared-code verifier for Exoo-Jajcay SL(2, 83) bipartite girth-30 f(7) witnesses."""
    t0 = time.time()
    kind = data["algebraic_kind"]
    target_k = data["target_k"]
    forbid = {2**i for i in range(2, target_k + 1)}

    if kind not in ("ej30_sl2_83_borel", "theta_2orbit_kempe"):
        raise ValueError(f"Unsupported algebraic_kind: {kind}")

    # 1. Build raw subcubic 3-port gadgets from scratch and verify via fresh NetworkX DFS.
    g1_edges, g1_ports = [], [0, 0, 0]
    g3_edges, g3_ports = [(0, 1), (1, 2), (0, 2)], [0, 1, 2]
    g7_edges = [(1, 2), (2, 3), (1, 3), (4, 5), (5, 6), (4, 6), (0, 2), (0, 5), (3, 6)]
    g7_ports = [0, 1, 4]
    g15_edges = [(off + a, off + b) for off in (1, 8) for (a, b) in g7_edges] + [
        (0, 1 + g7_ports[1]),
        (0, 8 + g7_ports[1]),
        (1 + g7_ports[2], 8 + g7_ports[2]),
    ]
    g15_ports = [0, 1 + g7_ports[0], 8 + g7_ports[0]]
    raw_gadgets = {
        "G1": (1, g1_edges, g1_ports),
        "G3": (3, g3_edges, g3_ports),
        "G7": (7, g7_edges, g7_ports),
        "G15": (15, g15_edges, g15_ports),
    }

    verified_g_cmins = {}
    for gname, (gord, gedges, gports) in raw_gadgets.items():
        sub = nx.Graph()
        sub.add_nodes_from(range(gord))
        sub.add_edges_from(gedges)
        assert nx.is_connected(sub)
        degs = [sub.degree(v) for v in range(gord)]
        for pv in gports:
            degs[pv] += 1
        assert all(d == 3 for d in degs)
        for cyc in nx.simple_cycles(sub):
            assert len(cyc) not in forbid, f"Forbidden internal C_{len(cyc)} in {gname}"
        cmins = [0, 0, 0]
        for s_in in range(3):
            for s_out in range(s_in + 1, 3):
                va, vb = gports[s_in], gports[s_out]
                plens = (
                    [0]
                    if va == vb
                    else [len(pth) - 1 for pth in nx.all_simple_paths(sub, va, vb)]
                )
                assert set(plens) == set(range(min(plens), max(plens) + 1))
                cmins[3 - s_in - s_out] = min(plens)
        verified_g_cmins[gname] = cmins

    # 2. Reconstruct SL(2, 83) from scratch and certify connectedness, free Borel orbits, and exact girth 30.
    p = data.get("prime", 83)
    assert p == 83

    def mmul(X, Y):
        return (
            (X[0] * Y[0] + X[1] * Y[2]) % p,
            (X[0] * Y[1] + X[1] * Y[3]) % p,
            (X[2] * Y[0] + X[3] * Y[2]) % p,
            (X[2] * Y[1] + X[3] * Y[3]) % p,
        )

    def minv(X):
        return (X[3] % p, (-X[1]) % p, (-X[2]) % p, X[0] % p)

    id_m = (1, 0, 0, 1)
    a_m = tuple(x % p for x in data.get("gen_a", [0, 1, 82, 6]))
    b_m = tuple(x % p for x in data.get("gen_b", [1, 11, 23, 5]))
    assert (a_m[0] * a_m[3] - a_m[1] * a_m[2]) % p == 1, "det(gen_a) != 1"
    assert (b_m[0] * b_m[3] - b_m[1] * b_m[2]) % p == 1, "det(gen_b) != 1"
    ai_m = minv(a_m)
    bi_m = minv(b_m)
    gens = (a_m, ai_m, b_m, bi_m)

    mats = [id_m]
    m_idx = {id_m: 0}
    hd = 0
    while hd < len(mats):
        cur = mats[hd]
        hd += 1
        for gn in gens:
            nxm = mmul(cur, gn)
            if nxm not in m_idx:
                m_idx[nxm] = len(mats)
                mats.append(nxm)
    grp_ord = len(mats)
    assert grp_ord == 571_704 and 2 * grp_ord == data["base_n"]

    # Canonical Borel B_83 left-coset index [c : d] in PG(1, 83) (84 orbits per side, each of size 6,806).
    inv_mod = [0] + [pow(x, 81, 83) for x in range(1, 83)]
    mat_pg = [83 if m[2] == 0 else (m[3] * inv_mod[m[2]]) % 83 for m in mats]
    rep_mid = [-1] * 84
    cnt_pg = [0] * 84
    for mid, pg in enumerate(mat_pg):
        cnt_pg[pg] += 1
        if rep_mid[pg] == -1:
            rep_mid[pg] = mid
    assert all(c == 6806 for c in cnt_pg)

    volts = (id_m, a_m, b_m)
    ivolts = (id_m, ai_m, bi_m)
    rm = tuple([m_idx[mmul(m, volts[s])] for m in mats] for s in range(3))
    rim = tuple([m_idx[mmul(m, ivolts[s])] for m in mats] for s in range(3))

    # Exact base girth via rooted BFS from (side=0, I) (vertex-transitive on each side via left SL(2, 83)).
    n_verts = 2 * grp_ord
    dist_g = [-1] * n_verts
    par_s = [-1] * n_verts
    dist_g[0] = 0
    qg = deque([0])
    girth = 10**9
    while qg:
        u = qg.popleft()
        du = dist_g[u]
        if 2 * du >= girth:
            break
        sd = 0 if u < grp_ord else 1
        mid = u if sd == 0 else u - grp_ord
        ps = par_s[u]
        for s in range(3):
            if s == ps:
                continue
            nmid = rm[s][mid] if sd == 0 else rim[s][mid]
            v = (grp_ord + nmid) if sd == 0 else nmid
            if dist_g[v] == -1:
                dist_g[v] = du + 1
                par_s[v] = s
                qg.append(v)
            else:
                c = du + dist_g[v] + 1
                if c < girth:
                    girth = c
    assert girth == 30 == data["base_girth"]

    if kind == "theta_2orbit_kempe":
        orb_g = ["G15"] * 168
        orb_p = [[0, 1, 2]] * 84 + [[1, 0, 2]] * 84
    else:
        orb_g = data["orbit_gadgets"]
        orb_p = data["orbit_perms"]
        assert len(orb_g) == 168 and len(orb_p) == 168

    calc_N = 6806 * sum(raw_gadgets[gn][0] for gn in orb_g)
    assert calc_N == data["n"], f"Total order N mismatch: {calc_N} vs {data['n']}"
    cmin_orb = [
        [verified_g_cmins[orb_g[o]][orb_p[o][opp]] for opp in range(3)]
        for o in range(168)
    ]

    # 3. Exact bidirectional line-digraph Dijkstra of radius <= 64 across all 252 side-0 orbit arcs.
    num_arcs = n_verts * 3
    dist_f = bytearray([255]) * num_arcs
    dist_b = bytearray([255]) * num_arcs
    min_lifted = 10**9

    for o0 in range(84):
        for s0 in range(3):
            g0 = rep_mid[o0] * 3 + s0
            tf = [g0]
            tb = [g0]
            dist_f[g0] = 0
            dist_b[g0] = 0
            bf = [[] for _ in range(65)]
            bb = [[] for _ in range(65)]
            bf[0].append(g0)
            bb[0].append(g0)

            for d in range(65):
                for x in bf[d]:
                    if dist_f[x] != d:
                        continue
                    v = x // 3
                    s = x % 3
                    if v < grp_ord:
                        nmid = rm[s][v]
                        nv = grp_ord + nmid
                        no = 84 + mat_pg[nmid]
                    else:
                        nmid = rim[s][v - grp_ord]
                        nv = nmid
                        no = mat_pg[nmid]
                    for s_out in ((s + 1) % 3, (s + 2) % 3):
                        nd = d + 1 + cmin_orb[no][3 - s - s_out]
                        if nd <= 64:
                            y = nv * 3 + s_out
                            if nd < dist_f[y]:
                                if dist_f[y] == 255:
                                    tf.append(y)
                                dist_f[y] = nd
                                bf[nd].append(y)

                for y in bb[d]:
                    if dist_b[y] != d:
                        continue
                    nv = y // 3
                    s_out = y % 3
                    if nv >= grp_ord:
                        nmid = nv - grp_ord
                        no = 84 + mat_pg[nmid]
                        for s_in in ((s_out + 1) % 3, (s_out + 2) % 3):
                            nd = d + 1 + cmin_orb[no][3 - s_in - s_out]
                            if nd <= 64:
                                x = rim[s_in][nmid] * 3 + s_in
                                if nd < dist_b[x]:
                                    if dist_b[x] == 255:
                                        tb.append(x)
                                    dist_b[x] = nd
                                    bb[nd].append(x)
                    else:
                        nmid = nv
                        no = mat_pg[nmid]
                        for s_in in ((s_out + 1) % 3, (s_out + 2) % 3):
                            nd = d + 1 + cmin_orb[no][3 - s_in - s_out]
                            if nd <= 64:
                                x = (grp_ord + rm[s_in][nmid]) * 3 + s_in
                                if nd < dist_b[x]:
                                    if dist_b[x] == 255:
                                        tb.append(x)
                                    dist_b[x] = nd
                                    bb[nd].append(x)

            for x in tf:
                df = dist_f[x]
                v = x // 3
                s = x % 3
                if v < grp_ord:
                    nmid = rm[s][v]
                    nv = grp_ord + nmid
                    no = 84 + mat_pg[nmid]
                else:
                    nmid = rim[s][v - grp_ord]
                    nv = nmid
                    no = mat_pg[nmid]
                for s_out in ((s + 1) % 3, (s + 2) % 3):
                    y = nv * 3 + s_out
                    if dist_b[y] <= 64:
                        tot = df + 1 + cmin_orb[no][3 - s - s_out] + dist_b[y]
                        if tot < min_lifted:
                            min_lifted = tot
                        if tot <= 128:
                            raise AssertionError(
                                f"Forbidden/short cycle weight {tot} <= 128 detected!"
                            )

            for x in tf:
                dist_f[x] = 255
            for y in tb:
                dist_b[y] = 255

    dt = time.time() - t0
    certified_lb = min(min_lifted, 129)
    print(f"[PASS {dt:.2f}s] {path} (Zero-Shared-Code EJ30 Bipartite Girth-30 Algebraic Proof)")
    print(
        f"  N={calc_N:,}, M={3 * calc_N // 2:,}, cubic=True, connected=True, "
        f"bipartite_base=True, base_n=1,143,408, exact_base_girth=30"
    )
    print(
        f"  target=f({target_k}), forbid={sorted(forbid)}, checked_side0_orbit_arcs=252, "
        f"min_lifted_cycle>={certified_lb}"
    )


def verify_witness_file(path: str, unpruned: bool = False, match_json: str | None = None):
    if path.endswith((".g6", ".g6.gz")):
        verify_graph6_file(path, match_json=match_json)
        return

    t0 = time.time()
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)

    if data.get("mode") == "algebraic_equivariant":
        verify_algebraic_equivariant(path, data)
        return

    if "graph6" in data and data["graph6"]:
        G = decode_graph6(data["graph6"])
    else:
        G = nx.Graph()
        G.add_nodes_from(range(data["n"]))
        G.add_edges_from(data["edges"])

    n = G.number_of_nodes()
    m = G.number_of_edges()
    assert n == data["n"], f"Order mismatch: {n} vs {data['n']}"
    assert m == 3 * n // 2, f"Size mismatch: {m} vs {3 * n // 2}"
    assert nx.is_connected(G), "Disconnected graph!"
    assert all(d == 3 for _, d in G.degree()), "Graph is not 3-regular!"

    target_k = data["target_k"]
    forbid = {2**i for i in range(2, target_k + 1)}

    q_info = verify_partition_quotient_independent(
        G, data["vertex_blocks"], forbid, unpruned=unpruned
    )

    c3 = count_small_cycles_direct(G, 3)
    c4 = count_small_cycles_direct(G, 4)
    c8 = count_small_cycles_direct(G, 8)
    assert c4 == 0 and c8 == 0, f"Direct C4/C8 check failed: {(c4, c8)}"

    dt = time.time() - t0
    print(f"[PASS {dt:.2f}s] {path}")
    print(
        f"  N={n}, M={m}, cubic=True, connected=True, target=f({target_k}), "
        f"forbid={sorted(forbid)}"
    )
    print(f"  Zero-Shared-Code Quotient Proof: {q_info}")
    print(f"  Direct Full-Graph Cycle Counts: C3={c3}, C4={c4}, C8={c8}")


def main():
    parser = argparse.ArgumentParser(
        description="Standalone zero-shared-code verifier for Erdos-Gyarfas f(6) and f(7) witnesses."
    )
    parser.add_argument("files", nargs="+", help="Witness .json, .g6, or .g6.gz files to verify")
    parser.add_argument(
        "--unpruned-cutoff",
        action="store_true",
        help="Enumerate all base cycles up to k_needed without lower-bound pruning",
    )
    parser.add_argument(
        "--match-json",
        default=None,
        help="Optional companion .json file to verify exact edge-set equality for a .g6/.g6.gz file",
    )
    args = parser.parse_args()
    for p in args.files:
        verify_witness_file(p, unpruned=args.unpruned_cutoff, match_json=args.match_json)


if __name__ == "__main__":
    main()
