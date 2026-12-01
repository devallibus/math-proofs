#!/usr/bin/env python3
"""
Standalone Zero-Shared-Code Verifier for the Sub-104 Planar Cubic (C4, C8, C16)
Pareto Frontier Certificates (Companion to The Planar de Vallibus Graph, N = 104).

Usage:
    python verify_pareto_certificates.py
"""
import json
import os
import time
from collections import Counter
import networkx as nx


def count_simple_cycles_exact(G, target_lengths):
    """Exact bitmask DFS cycle counter for small cubic graphs."""
    n = G.number_of_nodes()
    adj = [sorted(G.neighbors(u)) for u in range(n)]
    max_len = max(target_lengths)
    counts = {L: 0 for L in target_lengths}
    target_set = set(target_lengths)

    for start in range(n):
        # Shortest distances from start restricted to vertices >= start
        dist = [-1] * n
        dist[start] = 0
        q = [start]
        qi = 0
        while qi < len(q):
            u = q[qi]
            qi += 1
            du = dist[u]
            if du >= max_len - 1:
                continue
            for v in adj[u]:
                if v >= start and dist[v] == -1:
                    dist[v] = du + 1
                    q.append(v)

        def dfs(u, depth, visited):
            for v in adj[u]:
                if v == start:
                    if depth >= 3 and depth in target_set:
                        counts[depth] += 1
                elif v > start and depth < max_len and not (visited & (1 << v)):
                    dv = dist[v]
                    if dv != -1 and depth + dv <= max_len:
                        dfs(v, depth + 1, visited | (1 << v))

        dfs(start, 1, 1 << start)

    # Each undirected cycle is counted twice (both orientations from its min vertex)
    for L in counts:
        assert counts[L] % 2 == 0
        counts[L] //= 2
    return counts


def face_degree_histogram(emb):
    visited = set()
    hist = Counter()
    for u in emb.nodes():
        for v in emb.neighbors_cw_order(u):
            if (u, v) not in visited:
                face = emb.traverse_face(u, v, mark_half_edges=visited)
                hist[len(face)] += 1
    return dict(sorted(hist.items()))


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    json_path = os.path.join(here, "sub104_pareto_frontier_9champions.json")
    with open(json_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    print(f"Verifying {data['count']} sub-104 planar cubic Pareto champions...")
    for rec in data["records"]:
        t0 = time.time()
        G = nx.from_graph6_bytes(rec["graph6"].encode("ascii"))
        n = G.number_of_nodes()
        m = G.number_of_edges()
        assert n == rec["n"], f"Order mismatch: {n} != {rec['n']}"
        assert m == 3 * n // 2, f"Not cubic edge count: {m}"
        assert all(d == 3 for _, d in G.degree()), "Not 3-regular"
        assert nx.is_connected(G), "Not connected"
        kappa = nx.node_connectivity(G)
        lam = nx.edge_connectivity(G)
        assert kappa == 3 and lam == 3, f"Expected 3-connected, got kappa={kappa}, lam={lam}"

        is_planar, emb = nx.check_planarity(G)
        assert is_planar, "Graph is not planar!"
        emb.check_structure()
        faces = face_degree_histogram(emb)
        f_count = sum(faces.values())
        assert n - m + f_count == 2, f"Euler formula failed: {n} - {m} + {f_count}"

        cyc = count_simple_cycles_exact(G, [4, 8, 16])
        assert cyc[4] == rec["c4"] == 0, f"C4 mismatch: {cyc[4]}"
        assert cyc[8] == rec["c8"] == 0, f"C8 mismatch: {cyc[8]}"
        assert cyc[16] == rec["c16"], f"C16 mismatch: {cyc[16]} != {rec['c16']}"

        dt = time.time() - t0
        print(
            f"[PASS {dt:.2f}s] N={n:3d} M={m:3d} F={f_count:2d} (chi=2) "
            f"kappa=3 (C4,C8,C16)=({cyc[4]},{cyc[8]},{cyc[16]:2d}) faces={faces}"
        )

    print("ALL 9 SUB-104 PARETO CHAMPIONS INDEPENDENTLY VERIFIED!")


if __name__ == "__main__":
    main()
