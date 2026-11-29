# Proof of the Bishops vs. Queens Maximum Moves Conjecture (OEIS A278212)

**Result:** For every $n \ge 1$, let $a(n)$ (OEIS [A278212](https://oeis.org/A278212)) be the maximum total number of legal moves that any set of same-colored bishops can make on an $n \times n$ chessboard, and let $q(n)$ (OEIS [A275815](https://oeis.org/A275815)) be the corresponding maximum for same-colored queens. Then for every integer $n \ge 1$,
$$a(n) = \left\lfloor \frac{q(n)}{2} \right\rfloor.$$

In particular, for all $n \ge 6$,
$$a(n) = 4(n - 2)^2, \qquad q(n) = 8(n - 2)^2 \quad (\text{proved here for } n \ge 8,\text{ with } q(6) \in \{128,129\}\text{ and } q(7)=200).$$

**Formal verification:** Machine-checked in Lean 4 (no `sorry`, no `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) in [`lefttosolve2/open-math-agents` PR #94830](https://github.com/lefttosolve2/open-math-agents/pull/94830) (`proofs/oeis-a278212.lean`), verified by GitHub Actions CI.

**Attribution & Credits:**
- Conjecture posed by Peter Kagey (OEIS [A278212](https://oeis.org/A278212), 2016; related queen formula $8(n-2)^2$ conjectured by Alec Jones on [A275815](https://oeis.org/A275815)).
- Lean 4 problem statement formalized by `@max-otc` ([PR #57429](https://github.com/lefttosolve2/open-math-agents/pull/57429)).
- The directed-prefix bounded-incidence upper-bound framework builds on `@physbuzz`'s notes on `oeis-a275815`.
- Complete proof and Lean 4 formalization authored via `@devallibus` (using Antigravity / Gemini 4 Neon, with initial exploration by Codex / GPT-6.2 Astra).

---

## 1. Setup and Backward-Ray Reformulation

Let $B_n = \{0, 1, \dots, n-1\}^2$ be the $n \times n$ chessboard, and let $\mathcal{D}$ be a set of unit step directions:
- **Bishops:** $\mathcal{D}_B = \{(\pm 1, \pm 1)\}$ ($|\mathcal{D}_B| = 4$).
- **Queens:** $\mathcal{D}_Q = \mathcal{D}_B \cup \{(\pm 1, 0), (0, \pm 1)\}$ ($|\mathcal{D}_Q| = 8$).

Given any subset of occupied squares $S \subseteq B_n$, a legal move is a triple $(p, d, k)$ with $p \in S$, $d \in \mathcal{D}$, and $k \ge 1$ such that the destination $x = p + k d \in B_n$ and all squares $p + j d$ ($1 \le j \le k$) are unoccupied (pieces of the same color block rays and cannot capture each other). Let $\operatorname{moves}_{\mathcal{D}}(n, S)$ be the total number of legal moves.

### Lemma 1 (Backward-Ray Reformulation)
For each square $x \in B_n$ and direction $d \in \mathcal{D}$, say that $(x, d)$ is **reachable**, written $\operatorname{reach}(S, x, d)$, if $x \notin S$ and there exists $k \in \{1, \dots, n\}$ such that $x - k d \in S$. Then
$$\operatorname{moves}_{\mathcal{D}}(n, S) = \sum_{x \in B_n} \sum_{d \in \mathcal{D}} \mathbf{1}_{\operatorname{reach}(S, x, d)}.$$

*Proof.* For a fixed destination $x \notin S$ and arrival direction $d \in \mathcal{D}$, look backward along the ray $x - d, x - 2d, \dots$ until exiting $B_n$. If no square on this backward ray belongs to $S$, no piece can arrive at $x$ in direction $d$. If at least one square belongs to $S$, then the **nearest** occupied square $p = x - k_{\min} d \in S$ has a clear path to $x$ and blocks every occupied square farther back, contributing **exactly one** legal move into $x$ along direction $d$. $\square$

---

## 2. Perimeter Lower Bound ($n \ge 2$)

Place pieces on the entire perimeter $\partial B_n = \{(r, c) \in B_n : r \in \{0, n-1\} \text{ or } c \in \{0, n-1\}\}$, leaving the $(n-2) \times (n-2)$ interior empty.

For every interior square $x \in \{1, \dots, n-2\}^2$ and every direction $d \in \mathcal{D}$, stepping backward along $-d$ from $x$ must hit $\partial B_n$ before leaving $B_n$. Thus $\operatorname{reach}(\partial B_n, x, d)$ holds for all $(n-2)^2$ interior squares and all $|\mathcal{D}|$ directions, giving:
$$a(n) \ge 4(n - 2)^2, \qquad q(n) \ge 8(n - 2)^2 \qquad \text{for all } n \ge 2.$$

---

## 3. Master Weighted Prefix-Incidence Inequality

For $(x, d) \in B_n \times \mathcal{D}$, define its **closed backward prefix**
$$\operatorname{Prefix}(x, d) = \{x - j d : 0 \le j \le n\} \cap B_n.$$
Notice $j = 0$ is included, so $x \in \operatorname{Prefix}(x, d)$.

### Theorem 2 (Weighted Prefix-Incidence Bound)
Fix $D \ge 1$ and any integer weights $0 \le w(x, d) \le D$ for $(x, d) \in B_n \times \mathcal{D}$. Define the **load** of each board square $y \in B_n$ by
$$\operatorname{load}(y) = \sum_{\substack{x \in B_n,\; d \in \mathcal{D} \\ y \in \operatorname{Prefix}(x, d)}} w(x, d).$$
Then for every piece configuration $S \subseteq B_n$,
$$D \cdot \operatorname{moves}_{\mathcal{D}}(n, S) + \sum_{x \in B_n} \sum_{d \in \mathcal{D}} w(x, d) + \sum_{y \in S} \bigl(D|\mathcal{D}| - \operatorname{load}(y)\bigr) \le D |\mathcal{D}| n^2.$$

*Proof.* Fix any $(x, d) \in B_n \times \mathcal{D}$ and set $r = \mathbf{1}_{\operatorname{reach}(S, x, d)} + \mathbf{1}_{x \in S}$. Because $\operatorname{reach}(S, x, d)$ requires $x \notin S$, we always have $r \in \{0, 1\}$. Moreover, whenever $r = 1$, at least one square $y \in S$ belongs to $\operatorname{Prefix}(x, d)$ (either $y = x$ when $x \in S$, or $y = x - kd$ when $\operatorname{reach}(S, x, d)$ holds). Thus
$$r \le 1 \qquad \text{and} \qquad r \le \sum_{y \in S} \mathbf{1}_{y \in \operatorname{Prefix}(x, d)}.$$
Multiplying the first inequality by $D - w(x, d) \ge 0$ and the second by $w(x, d) \ge 0$ and adding yields
$$D \cdot r \le \bigl(D - w(x, d)\bigr) + w(x, d) \sum_{y \in S} \mathbf{1}_{y \in \operatorname{Prefix}(x, d)}.$$
Summing over all $(x, d) \in B_n \times \mathcal{D}$:
- The left-hand side sums to $D \cdot \operatorname{moves}_{\mathcal{D}}(n, S) + D |\mathcal{D}| |S|$ by Lemma 1.
- Swapping sums on the right-hand side gives $D |\mathcal{D}| n^2 - \sum_{x, d} w(x, d) + \sum_{y \in S} \operatorname{load}(y)$.

Rearranging completes the proof. $\square$

### Corollary 3 (Unweighted Bound, $D = 1$)
If $P \subseteq B_n \times \mathcal{D}$ is any set of selected pairs such that every board square $y \in B_n$ belongs to at most $|\mathcal{D}|$ prefixes $\operatorname{Prefix}(x, d)$ with $(x, d) \in P$, then for every $S \subseteq B_n$,
$$\operatorname{moves}_{\mathcal{D}}(n, S) \le |\mathcal{D}| n^2 - |P|.$$

*(Note: Theorem 2 is also the exact LP dual of the natural linear programming relaxation of $\max_S \operatorname{moves}_{\mathcal{D}}(n, S)$, which is why it yields both the uniform closed-form proofs for large $n$ and exact kernel-checkable certificates for small $n$!)*

---

## 4. Exact Formula for All Bishops ($n \ge 6$)

### Theorem 4
For all $n \ge 6$, $a(n) = 4(n - 2)^2$.

*Proof.* By Section 2, $a(n) \ge 4(n - 2)^2$. For the upper bound, we construct a $D_4$-symmetric prefix family $P_B \subseteq B_n \times \mathcal{D}_B$ with $|P_B| = 16(n - 1)$ and $\operatorname{load}(y) \le 4$ for every $y \in B_n$.

For the southeast direction $d = (1, 1)$, each square $(r, c) \in B_n$ lies on a diagonal of offset $k = |r - c| \in \{0, \dots, n-1\}$ at depth $\min(r, c)$ from the starting border of that diagonal. Select $(x, (1,1)) \in P_B$ iff $\min(r, c) < L_B(n, |r - c|)$, where
$$L_B(n, k) = \begin{cases} 3 & \text{if } k = 1, \\ 1 & \text{if } k \in \{n - 2, n - 1\}, \\ 2 & \text{otherwise.} \end{cases}$$
Define $P_B$ for the other three diagonal directions by reflecting the board accordingly.

1. **Count of selected pairs:** For $n \ge 6$, $L_B(n, k) \le n - k$ on every diagonal (the diagonal length is $n - k$), so the number of selected squares for $d = (1, 1)$ is
   $$L_B(n, 0) + 2\sum_{k=1}^{n-1} L_B(n, k) = 2 + 2\bigl(3 + 2(n - 4) + 1 + 1\bigr) = 4n - 4.$$
   Summing over all 4 directions gives $|P_B| = 16(n - 1)$.

2. **Load bound ($\le 4$ at every square):** Let $y = (r, c) \in B_n$, and write $a = r$, $b = n - 1 - r$, $c_0 = c$, $d_0 = n - 1 - c$ (so $a + b = c_0 + d_0 = n - 1$). In direction $(1, 1)$, a prefix $\operatorname{Prefix}(x, (1,1))$ contains $y$ iff $x$ lies at depth $t$ along the same diagonal with $\min(a, c_0) \le t < L_B(n, |a - c_0|)$. Thus the load at $y$ is exactly
   $$\operatorname{load}(y) = \bigl(L_B(n, |a - c_0|) - \min(a, c_0)\bigr)_+ + \bigl(L_B(n, |b - d_0|) - \min(b, d_0)\bigr)_+ + \bigl(L_B(n, |a - d_0|) - \min(a, d_0)\bigr)_+ + \bigl(L_B(n, |b - c_0|) - \min(b, c_0)\bigr)_+,$$
   where $(u)_+ = \max(u, 0)$. By symmetry of $(a, b)$ and $(c_0, d_0)$, assume $a \le b$, $c_0 \le d_0$, and $a \le c_0$; then the four terms simplify to
   $$\bigl(L_B(n, c_0 - a) - a\bigr)_+ + \bigl(L_B(n, c_0 - a) - d_0\bigr)_+ + \bigl(L_B(n, d_0 - a) - a\bigr)_+ + \bigl(L_B(n, d_0 - a) - c_0\bigr)_+.$$
   Checking the finite cases of $L_B \in \{1, 2, 3\}$ with $a + b = c_0 + d_0 = n - 1 \ge 5$ shows this sum never exceeds $4$:
   - If $a \ge 2$, each term is $\le 1$, so the sum is $\le 4$.
   - If $a = 1$, then $d_0 \ge 2$ (as $c_0 + d_0 \ge 5$), so the second term is $\le 1$. At most one of $c_0 - a, d_0 - a$ can equal $1$ unless $c_0 = d_0 = 2$ (which forces $n = 5$, excluded by $n \ge 6$!), so the sum is $\le 2 + 1 + 1 + 0 = 4$ (or $1 + 0 + 2 + 1 = 4$).
   - If $a = 0$, then $c_0 + d_0 = n - 1 \ge 5$, so $d_0 \ge 3$ (making the second term $0$). If $c_0 = 1$, then $d_0 = n - 2$ gives $L_B(n, 1) = 3$ and $L_B(n, n-2) = 1$, totaling $3 + 0 + 1 + 0 = 4$. If $c_0 = 0$, $d_0 = n - 1$ gives $2 + 0 + 1 + 1 = 4$. If $c_0 \ge 2$, both $L_B$ values are $\le 2$, giving $\le 2 + 0 + 2 + 0 = 4$.

By Corollary 3, $a(n) \le 4n^2 - 16(n - 1) = 4(n - 2)^2$. $\square$

---

## 5. Exact Formula for Queens ($n \ge 8$)

### Theorem 5
For all $n \ge 8$, $q(n) = 8(n - 2)^2$.

*Proof.* Again $q(n) \ge 8(n - 2)^2$ by the perimeter placement. For the upper bound, we select $P_Q = P_{\text{orth}} \cup P_{\text{diag}} \subseteq B_n \times \mathcal{D}_Q$:

- **Orthogonal directions** $d \in \{(\pm 1, 0), (0, \pm 1)\}$: on each edge row/column ($y \in \{0, n-1\}$), select depth $1$; on each of the $n - 2$ interior rows/columns, select depth $2$.
  - Count per direction: $2 \cdot 1 + (n - 2) \cdot 2 = 2n - 2$. Across all 4 orthogonal directions: $8n - 8$.
- **Diagonal directions** $d \in \{(\pm 1, \pm 1)\}$: use the $D_4$-symmetric prefix depth
  $$L_Q(n, k) = \begin{cases} 4 & \text{if } k = 0, \\ 5 & \text{if } k = 1, \\ 4 & \text{if } k = 2, \\ 3 & \text{if } 3 \le k \le n - 4, \\ 2 & \text{if } k = n - 3, \\ 1 & \text{if } k \in \{n - 2, n - 1\}. \end{cases}$$
  - Count per diagonal direction (for $n \ge 8$):
    $$L_Q(n, 0) + 2\sum_{k=1}^{n-1} L_Q(n, k) = 4 + 2\bigl(5 + 4 + 3(n - 6) + 2 + 1 + 1\bigr) = 6n - 6.$$
  - Across all 4 diagonal directions: $24n - 24$.

Combining both gives $|P_Q| = (8n - 8) + (24n - 24) = 32(n - 1)$.

By $D_4$ symmetry (ordering $a \le b$, $c_0 \le d_0$, $a \le c_0$ with $a + b = c_0 + d_0 = n - 1 \ge 7$), the total orthogonal + diagonal load at any board cell $y \in B_n$ satisfies $\operatorname{load}(y) \le 8$ (verified exhaustively over all case splits of $L_Q$ and edge indicators in Lean's `queen_load_ordered`).

By Corollary 3,
$$q(n) \le 8n^2 - 32(n - 1) = 8(n - 2)^2. \qquad \square$$

---

## 6. Small Boards ($n = 1, \dots, 7$) and Complete Assembly

For small boards, note a pleasant simplification: to prove $a(n) = \lfloor q(n) / 2 \rfloor$, whenever $q(n)$ is even it suffices to prove $2 a(n) \le q(n) \le 2 a(n) + 1$!

| $n$ | Optimal Bishop Count $a(n)$ | Verified Queen Bounds $q(n)$ | $\lfloor q(n)/2 \rfloor$ | Upper-Bound Method |
|---:|---:|---:|---:|---|
| 1 | $0$ | $0$ | $0$ | Trivial (no moves on $1\times 1$) |
| 2 | $2$ | $4 \le q(2) \le 5$ | $2$ | Kernel-verified weighted prefix certificate |
| 3 | $8$ | $17 \le q(3) \le 17$ | $8$ | Kernel-verified weighted prefix certificate |
| 4 | $20$ | $40 \le q(4) \le 41$ | $20$ | Kernel-verified weighted prefix certificate |
| 5 | $38$ | $76 \le q(5) \le 77$ | $38$ | Kernel-verified weighted prefix certificate |
| 6 | $64 = 4(6-2)^2$ | $128 \le q(6) \le 129$ | $64$ | Bishops: Theorem 4; Queens: certificate |
| 7 | $100 = 4(7-2)^2$ | $200 \le q(7) \le 200$ | $100$ | Bishops: Theorem 4; Queens: certificate |
| $\ge 8$ | $4(n-2)^2$ | $8(n-2)^2$ | $4(n-2)^2$ | Bishops: Theorem 4; Queens: Theorem 5 |

### Explicit Lower-Bound Witnesses for $n = 2, 3, 4, 5$

**Bishops** (`B` = bishop, `.` = empty):
```text
n=2 (a=2)    n=3 (a=8)     n=4 (a=20)      n=5 (a=38)
. .          B . B         B . . B         B . B B B
B B          B . B         B . . B         B . . . .
             B . .         B . . B         . . . B .
                           B . . B         B . . . .
                                           B . B B B
```

**Queens** (`Q` = queen, `.` = empty):
```text
n=2 (q=4)    n=3 (q=17)    n=4 (q=40)      n=5 (q=76)
. .          Q . Q         Q . Q Q         . Q Q Q .
Q Q          . . Q         Q . . .         Q . . . Q
             . Q .         . . . Q         . . Q . .
                           . Q . Q         Q . . . Q
                                           . Q Q Q .
```

For each finite upper bound in the table above, the Lean proof embeds a compact weighted prefix-incidence certificate (from Theorem 2, generalized with small branch-and-bound case splits where the LP relaxation has a tiny integrality gap), verified directly inside Lean's kernel via `rfl` / `decide`-free arithmetic without `native_decide`.

Combining all cases ($n = 1$, $n \in \{2,3,4,5\}$, $n \in \{6,7\}$, and $n \ge 8$) proves
$$\forall n \ge 1, \qquad a(n) = \left\lfloor \frac{q(n)}{2} \right\rfloor. \qquad \blacksquare$$

---

## Suggested OEIS Comment (once PR #94830 merges)

> Peter Kagey's conjecture `a(n) = floor(A275815(n)/2)` holds for all `n >= 1`, and `a(n) = 4*(n-2)^2` for all `n >= 6`. Formally verified in Lean 4 at https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a278212.lean (using a weighted directed-prefix incidence upper bound and perimeter lower bound).
