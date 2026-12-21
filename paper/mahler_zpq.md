# Unconditional Logarithmic Improvements to Counting Bounds for Generalized Mahler $Z_{p/q}$-Numbers via Exact Perron–Foster–Lyapunov Twisted Transfer Operators

> [!IMPORTANT]
> **AI 署名与完成度声明 / Authorship & AI Transparency Notice**
>
> **本任务（数学证明构思、论证迭代、常数优化、论文撰写及全部 Lean 4 端到端形式化验证）几乎全部由 Gemini 4 neon 完成。**
>
> **This research, proof construction, manuscript preparation, and complete Lean 4 + Mathlib formalization were almost entirely completed by Gemini 4 neon** (with human direction, curation, and release stewardship by **FWB1997**). Independent mathematical soundness verification is provided directly by the **Lean 4.36.0 kernel** with zero `sorry`, zero `admit`, zero `native_decide`, and exclusively standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Abstract

For coprime integers $q \ge 2$ and $q < p < q^2$, a generalized Mahler $Z_{p/q}$-number is a real number $\xi > 0$ satisfying $\{\xi (p/q)^n\} \in [0, 1/q)$ for all $n \ge 0$. Mahler (1968) proved $Z_{3/2}(X) = O(X^{\log_2 \phi})$ for $Z_{p/q}(X) := \#\{\xi \in (0, X) : \xi \text{ is a } Z_{p/q}\text{-number}\}$, and Flatto (1992) and Flatto–Lagarias–Pollington (1995) sharpened the peer-reviewed upper bound to $Z_{p/q}(X) = O(X^{\log_q(p/q)})$ (yielding $O(X^{\log_2(3/2)})$ for $p/q = 3/2$).

We introduce an exact Perron-normalized twisted transfer operator $\mathcal{P}_\theta$ acting directly on the non-Markovian $\beta$-subshift $\Sigma_{p/q}$ (eliminating the entropy gap of finite-memory Markov approximations to exact zero). Combining a universal Foster–Lyapunov drift inequality, phase-independent multi-path return diamonds at $b = 1/q$, an unconditional $q$-adic near-zero contiguous run lemma valid for both prime and composite $q$, and a 3-line subgroup Poisson summation over $q^v\mathbb{Z}/q^k\mathbb{Z}$, we establish an unconditional logarithmic improvement over the Flatto (1992) and Flatto–Lagarias–Pollington (1995) counting bounds across the entire sharp parameter range $q < p < q^2$:
$$Z_{p/q}(X) \;\ll_{p,q}\; X^{\log_q(p/q)} (\log X)^{-\delta(p,q)}$$
with an explicit closed-form constant $\delta(p,q) > 0$. For the classical Mahler $3/2$ problem, a $p_2$-skipping pre-hitting refinement yields
$$Z_{3/2}(X) \;\ll\; X^{\log_2(3/2)} (\log X)^{-0.016036}.$$
All proofs of Theorems 1 and 2 are fully formalized end-to-end in Lean 4.36.0 + Mathlib (see Section 5). We also map the precise structural barriers preventing unconditional power-saving upgrades via two-block $2$-adic splitting, direct $L^2$/$L^4$ pair-correlation energies, $5$-letter Erdős–Kahane $L^p$ moments, and the $abc$ conjecture, and formulate the exact multi-scale diophantine repulsion criterion separating logarithmic from subexponential decay.

---

## 1. Introduction and Main Results

Throughout, let $q \ge 2$ and $p$ be coprime integers satisfying the sharp Flatto–Lagarias–Pollington decoupling condition $q < p < q^2$, and set
$$\alpha := \log_q\!\left(\frac{p}{q}\right) \in (0, 1), \qquad 1 - \alpha = \log_q\!\left(\frac{q^2}{p}\right) \in (0, 1), \qquad \rho_{p,q} := 1 - \frac{\log q}{\log p} \in \left(0, \frac{1}{2}\right).$$
We use the strict right-open interval convention $[0, 1/q)$ and follow Mahler (1968) and Flatto–Lagarias–Pollington (1995) by counting $\xi > 0$ (including $\xi = 0$ changes the count by at most $1$):
$$Z_{p/q}(X) := \#\left\{\xi \in (0, X) : \left\{\xi \left(\frac{p}{q}\right)^n\right\} \in \left[0, \frac{1}{q}\right) \text{ for all } n \ge 0\right\}.$$

*(Literature context: In the peer-reviewed literature through 2026, Flatto (1992) and Flatto–Lagarias–Pollington (1995) remain the published counting bounds for $Z_{p/q}(X)$. We note transparently that an unrefereed preprint dated December 19, 2026, `hexagon:2612.03991v1`, claims a power-saving bound for Mahler $Z$-numbers. The present work provides a self-contained, elementary, and completely machine-verified Lean 4 + Mathlib proof of unconditional logarithmic savings across the entire coprime regime $q < p < q^2$, together with a sharp analysis of the intrinsic barriers between logarithmic and power-saving decay.)*

*(Asymptotic threshold and scope note: Step 6 requires $R = q^k / N \ge 2q$, which holds for all $X \ge X_0(p, q)$ where $(\log_q X_0)^{c_2(p,q)} = 2q$; e.g., for $p/q = 3/2$ this yields an explicit effective threshold $X_0(3, 2) = 2^{4^{1/c_2}}$. Because the unconditional near-zero run lemma extracts $Q \asymp \log k$ disjoint good blocks, producing polynomial decay $k^{-c_2}$ rather than exponential decay in $k$, this method intrinsically stops at logarithmic-power savings $(\log X)^{-\delta(p,q)}$; Section 4 characterizes the exact barriers to power savings.)*

### Theorem 1 (Unconditional Logarithmic Improvement for Mahler's $3/2$ Problem)
For all sufficiently large $X$, unconditionally,
$$Z_{3/2}(X) \;\ll\; X^{\log_2(3/2)} (\log X)^{-0.016036}.$$
*(Formalized as `AdelicTransferMathlib.PaperI.theorem_1_mahler_3_2`. Using only the minimal $9$-step rational return table $p_0, \dots, p_8$, the same proof yields exponent $-0.012027 < -3/250$; avoiding $p_2 = 4/9$ via $m_{\mathrm{pre}} = 18$ upgrades the exponent to $-0.01603626$.)*

### Theorem 2 (Infinite-Family Unconditional Bound for All Coprime $q < p < q^2$)
Let $q \ge 2$ and $p$ be arbitrary coprime integers (with $q$ prime or composite) satisfying $q < p < q^2$, and let $D := \lfloor p/q \rfloor \in \{1, \dots, q-1\}$ and $\delta_* := \frac{1}{p+q} \le \frac{1}{5}$. Define:
- If $q < p < 2q$ ($D = 1$): let $s \ge 0$ be the minimal integer with $(p/q)^s \frac{p-q}{q^2} > \frac{1}{p}$, set $d_{\mathrm{core}} := s + 2$, and $\kappa_{p,q} := 2(q/p)^{d_{\mathrm{core}}}(1 - \cos(\pi\delta_*))$.
- If $2q \le p < q^2$ ($D \ge 2$): set $d_{\mathrm{core}} := 1$ and $\kappa_{p,q} := \frac{q}{p}\left(D - \frac{\sin(\pi D\delta_*)}{\sin(\pi\delta_*)}\right)$.
- Set $m_{\mathrm{pre}} := \max\!\left(1,\, \left\lceil \frac{\log(4q/(p-q))}{\log(p/q)} \right\rceil + 1\right)$, $p_{\mathrm{hit}} := \frac{q}{p}\left(\frac{Dq}{p}\right)^{m_{\mathrm{pre}}-1}$, and $S(p,q) := \kappa_{p,q}\, p_{\mathrm{hit}} \in (0, 2/5)$.

Then unconditionally, for all sufficiently large $X$,
$$Z_{p/q}(X) \;\ll_{p,q}\; X^{\log_q(p/q)} (\log X)^{-\delta(p,q)}, \qquad \delta(p,q) := \log_q\!\left(\frac{q^2}{p}\right)\frac{-\log\!\left(1 - \frac{S(p,q)}{16}\right)}{\log(1/\rho_{p,q})} > 0.$$
*(Formalized as `AdelicTransferMathlib.PaperI.theorem_2_generalized_mahler_zpq` and `AdelicTransferMathlib.PaperI.deltaPQ_pos`.)*

**Sharpness and Dual Litmus Controls.** The proof structurally requires all three defining constraints of the Mahler regime:
1. *Interval width $\le 1/q$*: widening $[0, 1/2)$ to $\|\xi(3/2)^n\| \le 1/3$ (arc length $2/3$, where Pollington 1981 constructed uncountably many solutions) expands the digit alphabet to $\{-1,0,1\}$, pushing the transfer operator's Perron eigenvalue above $2$ and reversing the main-term contraction $R^{\alpha-1}$.
2. *Non-integral denominator $q \ge 2$*: for integer or Pisot bases ($q = 1$, or Tijdeman's $\beta > 2$ regime $p > q^2$), either the $q$-adic valuation place disappears or $\alpha = \log_q(p/q) > 1$ breaks injectivity of $\Psi_k^{(p,q)}$ and unit-interval uniqueness.
3. *Multiplicative independence $\gcd(p, q) = 1$*: for a pure base-$q$ Cantor shift, $\eta_{t+1} = q\eta_t$ commutes with $q$-adic scaling and produces zero run-length contraction.

---

## 2. Proof of Theorem 2 (All Coprime $q < p < q^2$)

### Step 1: Exact Digit Alphabet, Unit-Interval Uniqueness, and $q$-adic Injectivity
For any $Z_{p/q}$-number $\xi \in (0, X)$, write $\xi(p/q)^n = x_n + \theta_n$ with $x_n = \lfloor \xi(p/q)^n \rfloor \in \mathbb{Z}_{\ge 0}$ and $\theta_n \in [0, 1/q)$. Multiplying $x_{n+1} + \theta_{n+1} = \frac{p}{q}(x_n + \theta_n)$ by $q$ yields
$$\epsilon_n := q x_{n+1} - p x_n = p\theta_n - q\theta_{n+1} \in \mathbb{Z}.$$
Since $\theta_n, \theta_{n+1} \in [0, 1/q)$, we have $-1 < \epsilon_n < p/q$. Because $\gcd(p, q) = 1$ and $q < p < q^2$, we have $q \nmid p$ and $1 \le D := \lfloor p/q \rfloor = \lfloor (p-1)/q \rfloor \le q - 1$, so the digit alphabet is $\mathcal{A}_{p,q} := \{0, 1, \dots, D\} \subseteq \{0, 1, \dots, q-1\}$.
- Since $p x_n + \epsilon_n = q x_{n+1} \equiv 0 \pmod q$ and $\gcd(p, q) = 1$, $\epsilon_n$ is uniquely determined by $x_n \bmod q$, and vice versa.
- The fractional part obeys $\theta_{n+1} = T(\theta_n) := \frac{p}{q}\theta_n - \frac{\epsilon_n}{q}$, which lies in $[0, 1/q)$ if and only if $\theta_n \in [\epsilon_n/p, (\epsilon_n+1)/p)$, i.e., $\epsilon_n = \lfloor p \theta_n \rfloor$.
- **Uniqueness per unit interval**: if $\xi, \xi' \in [m, m+1)$ are both $Z_{p/q}$-numbers, then $x_0 = x_0' = m$, hence inductively $\epsilon_n = \epsilon_n'$ and $x_{n+1} = x_{n+1}'$ for all $n \ge 0$, forcing $|\xi - \xi'| = (q/p)^n|\theta_n - \theta_n'| \le \frac{1}{q}(q/p)^n \to 0$, so $\xi = \xi'$.
- **Exact $q$-adic encoding**: multiplying $q x_{j+1} - p x_j = \epsilon_j$ by $q^j p^{-(j+1)}$ in $\mathbb{Z}/q^k\mathbb{Z}$ (valid for prime or composite $q$ as $\gcd(p,q)=1$) and telescoping $j = 0, \dots, k-1$ yields
  $$x_0 \equiv \Psi_k^{(p,q)}(\epsilon) := -\sum_{j=0}^{k-1} \epsilon_j q^j p^{-(j+1)} \pmod{q^k}.$$
  Because $\mathcal{A}_{p,q} \subseteq \{0, \dots, q-1\}$ and $p \in (\mathbb{Z}/q^k\mathbb{Z})^\times$, inductive reduction modulo $q, q^2, \dots, q^k$ proves that $\Psi_k^{(p,q)} : \Sigma_{p/q}^{(k)} \to \mathbb{Z}/q^k\mathbb{Z}$ is injective, where $\Sigma_{p/q}^{(k)}$ is the set of words $w = (w_0, \dots, w_{k-1}) \in \mathcal{A}_{p,q}^k$ with nonempty cylinder $I(w) := \{\theta \in [0, 1/q) : \lfloor p T^j(\theta) \rfloor = w_j,\ 0 \le j < k\}$.

### Step 2: Exact Perron-Normalized Twisted Markov Operator $\mathcal{P}_\theta$ (Zero Entropy Gap)
An immediate induction on $n \ge 0$ shows that every valid cylinder $I(w)$ ($w \in \Sigma_{p/q}^{(n)}$) maps under $T^n$ onto a strictly right-open interval $[0, b(w))$ with $b(w) \in (0, 1/q]$ anchored at $0$: given $T^n(I(w)) = [0, b)$, define
$$m(b) := \lceil p b \rceil - 1 \in \{0, 1, \dots, D\},$$
which satisfies $m(b) < p b \le m(b) + 1$ with zero ambiguity at $b = d/p$. Then $[0, b) \cap [d/p, (d+1)/p) \neq \emptyset \iff 0 \le d \le m(b)$; each full interval $0 \le d \le m(b)-1$ maps onto $[0, 1/q)$, while $[m(b)/p, b)$ maps onto $[0, \frac{p}{q}b - \frac{m(b)}{q})$ with right endpoint in $(0, 1/q]$.

Define the twisted transfer operator $\mathcal{M}_\theta$ on functions $g : (0, 1/q] \to \mathbb{C}$ by
$$(\mathcal{M}_\theta g)(b) := \sum_{d=0}^{m(b)-1} e(d\theta)\, g\!\left(\frac{1}{q}\right) + e(m(b)\theta)\, g\!\left(\frac{p}{q}b - \frac{m(b)}{q}\right),$$
where $e(u) := e^{2\pi i u}$. We work in the weighted Banach space
$$\mathcal{B}_W := \left\{f : (0, 1/q] \to \mathbb{C} \;:\; \|f\|_W := \sup_{b \in (0, 1/q]} \frac{|f(b)|}{W(b)} < \infty\right\}, \qquad W(b) := 1 + \beta \varphi(b), \quad \varphi(b) := \frac{1}{b},$$
which contains $\varphi$ ($\|\varphi\|_W = \beta^{-1}$) and is preserved by every $\mathcal{P}_\theta$ without any measurability issues (indeed, the orbit starting from $1/q$ is countable).
- **Exact Perron eigenfunction**: $h(b) := b$ satisfies $(\mathcal{M}_0 h)(b) = \frac{m(b)}{q} + \left(\frac{p}{q}b - \frac{m(b)}{q}\right) = \frac{p}{q} h(b)$ identically on $(0, 1/q]$.
- **Exact Perron-normalized Markov operator**: define $(\mathcal{P}_\theta f)(b) := \frac{q}{pb}(\mathcal{M}_\theta(h f))(b)$, explicitly
  $$(\mathcal{P}_\theta f)(b) = \sum_{d=0}^{m(b)-1} \frac{1}{pb} e(d\theta)\, f\!\left(\frac{1}{q}\right) + \frac{pb - m(b)}{pb} e(m(b)\theta)\, f\!\left(\frac{p}{q}b - \frac{m(b)}{q}\right).$$
  The weights are strictly positive and sum to $1$, so $\mathcal{P}_0 \mathbf{1} = \mathbf{1}$ and $|(\mathcal{P}_\theta f)(b)| \le (\mathcal{P}_0 |f|)(b)$ pointwise.
- **Exact Fourier identity**: letting $\varphi(b) := 1/b$ (so $h\varphi \equiv \mathbf{1}$) and $\theta_j(r) := -r(p^{-(j+1)} \bmod q^{k-j})/q^{k-j} \pmod 1$, expanding by the first symbol $\epsilon_0$ and inducting on $k$ gives
  $$\sum_{\epsilon \in \Sigma_{p/q}^{(k)}} e\!\left(\frac{r \Psi_k^{(p,q)}(\epsilon)}{q^k}\right) = \frac{1}{q}\left(\frac{p}{q}\right)^k \bigl(\mathcal{P}_{\theta_0(r)} \mathcal{P}_{\theta_1(r)} \cdots \mathcal{P}_{\theta_{k-1}(r)} \varphi\bigr)\!\left(\frac{1}{q}\right). \tag{1}$$

### Step 3: Universal Foster–Lyapunov Drift and Arbitrary-Length Neutral Bound
For every $b \in (0, 1/q]$, the factor $(pb - m(b))$ cancels identically:
$$(\mathcal{P}_0 \varphi)(b) = \frac{m(b)}{pb}\cdot q + \frac{pb - m(b)}{pb}\cdot \frac{q}{pb - m(b)} = \frac{q}{p}\varphi(b) + \frac{m(b)}{pb}\, q \;\le\; \frac{q}{p}\varphi(b) + q, \tag{FL}$$
using $0 \le m(b) < pb$. Setting $K := K_{p,q} := \frac{pq}{p-q}$ and iterating $n \ge 0$ times yields
$$(\mathcal{P}_0^n \varphi)(b) \;\le\; \left(\frac{q}{p}\right)^n \varphi(b) + K\left(1 - \left(\frac{q}{p}\right)^n\right).$$
From $\varphi(b) \ge q$ and $\mathcal{P}_0\mathbf{1}=\mathbf{1}$ we also have $(\mathcal{P}_0^k \varphi)(1/q) \ge q$, hence
$$\left(\frac{p}{q}\right)^k \;\le\; |\Sigma_{p/q}^{(k)}| \;\le\; \frac{p}{p-q}\left(\frac{p}{q}\right)^k + 1 \;\le\; \frac{2p-q}{p-q}\left(\frac{p}{q}\right)^k.$$
For any $\beta > 0$, set $W(b) := 1 + \beta\varphi(b)$ and $\|f\|_W := \sup_{b \in (0, 1/q]} |f(b)|/W(b)$. For any neutral product $M_{\mathrm{neut}} = \mathcal{P}_{\theta_a}\cdots\mathcal{P}_{\theta_{b-1}}$ of arbitrary length $n \ge 0$ and arbitrary phases, (FL) immediately implies
$$\|M_{\mathrm{neut}}\|_{W \to W} \;\le\; \sup_{b \in (0, 1/q]} \frac{1 + \beta\bigl((q/p)^n \varphi(b) + K(1 - (q/p)^n)\bigr)}{1 + \beta\varphi(b)} \;\le\; 1 + K\beta. \tag{NEUT}$$

### Step 4: Phase-Independent Return Diamond and Closed-Form Contraction $r_0 = 1 - S/16$
Fix threshold $\delta_* := \frac{1}{p+q} \le \frac{1}{5}$ and suppose $\|\theta_{j^*}\|_{\mathbb{T}} \ge \delta_*$.

1. **Core diamond at $b = 1/q$**:
   - *Case $q < p < 2q$ ($D = 1$)*: from $b = 1/q$, branch $d = 1$ moves to $b_1 := (p-q)/q^2 \in (0, 1/q)$ with weight $(p-q)/p$ and phase $e(\theta_{j^*})$. Let $s \ge 0$ be the smallest integer with $(p/q)^s b_1 > 1/p$. Minimality gives $(p/q)^{s-1} b_1 \le 1/p$ (when $s \ge 1$), hence $b_s := (p/q)^s b_1 \in (1/p, 1/q]$ without overshoot. Setting $d_{\mathrm{core}} := s + 2$, path $1\,0^{s+1}$ deterministically multiplies by $p/q$ for $s$ steps (weight $1$, phase $1$) and jumps $b_s \to 1/q$ via $d = 0$ with weight $\frac{1}{p b_s}$. Its total weight is
     $$\frac{p-q}{p} \cdot \frac{1}{p(p/q)^s \frac{p-q}{q^2}} = \left(\frac{q}{p}\right)^{s+2} = \left(\frac{q}{p}\right)^{d_{\mathrm{core}}},$$
     matching path $0^{d_{\mathrm{core}}}$ identically with phase ratio $e(\theta_{j^*})$ independent of $\theta_{j^*+1}, \dots, \theta_{j^*+d_{\mathrm{core}}-1}$. Merging these two paths in $M_{\mathrm{core}} := \mathcal{P}_{\theta_{j^*}}\cdots\mathcal{P}_{\theta_{j^*+d_{\mathrm{core}}-1}}$ yields, for every $|f| \le W$,
     $$|(M_{\mathrm{core}} f)(1/q)| \;\le\; (\mathcal{P}_0^{d_{\mathrm{core}}} W)(1/q) - \kappa_{p,q} W(1/q), \qquad \kappa_{p,q} = 2\left(\frac{q}{p}\right)^{d_{\mathrm{core}}}\bigl(1 - \cos(\pi\delta_*)\bigr) < \frac{2}{5}.$$
   - *Case $2q \le p < q^2$ ($D \ge 2$, forcing $q \ge 3$)*: set $d_{\mathrm{core}} := 1$ and $M_{\mathrm{core}} := \mathcal{P}_{\theta_{j^*}}$. All $D$ branches $d = 0, \dots, D-1$ return to $1/q$ in one step with weight $q/p$ each, contributing $\frac{q}{p}\bigl(\sum_{d=0}^{D-1} e(d\theta_{j^*})\bigr) f(1/q)$, whose modulus is $\frac{q}{p}\frac{|\sin(\pi D\theta_{j^*})|}{|\sin(\pi\theta_{j^*})|}|f(1/q)|$. Since $D\delta_* < \frac{p/q}{p+q} < \frac{1}{q} \le \frac{1}{3}$:
     - On $(0, 1/D]$, $\frac{d}{d\theta}\frac{\sin(\pi D\theta)}{\sin(\pi\theta)} \le 0$ (for $\pi D\theta < \pi/2$ by strict convexity $\tan(Du) > D\tan u$; for $\pi D\theta \in [\pi/2, \pi)$ since $\cos(\pi D\theta) \le 0 < \cos(\pi\theta)$), so the maximum on $[\delta_*, 1/D]$ is $\frac{\sin(\pi D\delta_*)}{\sin(\pi\delta_*)}$.
     - On $[1/D, 1/2]$, $\frac{|\sin(\pi D\theta)|}{|\sin(\pi\theta)|} \le \frac{1}{\sin(\pi/D)} \le \frac{D}{2} < \frac{3\sqrt{3}}{2\pi} D = \frac{\sin(\pi/3)}{\pi/3} D < \frac{\sin(\pi D\delta_*)}{\sin(\pi\delta_*)}$.
     Hence $|(M_{\mathrm{core}} f)(1/q)| \le (\mathcal{P}_0 W)(1/q) - \kappa_{p,q} W(1/q)$ with $\kappa_{p,q} := \frac{q}{p}\left(D - \frac{\sin(\pi D\delta_*)}{\sin(\pi\delta_*)}\right) < 1 - \frac{3\sqrt{3}}{2\pi} < \frac{1}{5}$.

2. **Pre-hitting lower bound and universal closed-form contraction**:
   Set $m_{\mathrm{pre}} := \max\!\left(1,\, \left\lceil \frac{\log(4q/(p-q))}{\log(p/q)} \right\rceil + 1\right)$, $m_{\mathrm{tot}} := m_{\mathrm{pre}} + d_{\mathrm{core}}$, $b_* := \frac{1}{p}(q/p)^{m_{\mathrm{pre}}-1}$, and $u_* := 1/b_* = p(p/q)^{m_{\mathrm{pre}}-1}$.
   - *Universal parameter inequalities*: we always have $u_* \ge 4K$ and $c := (q/p)^{m_{\mathrm{tot}}} \le 1/4$:
     - If $p > 5q$: $m_{\mathrm{pre}} = 1$, $d_{\mathrm{core}} = 1$, $u_* = p > \frac{4pq}{p-q} = 4K$, and $c = (q/p)^2 < 1/25$.
     - If $2q \le p < 5q$ ($p = 5q$ is impossible since $\gcd(p, q) = 1$): $4q/(p-q) > 1 \implies m_{\mathrm{pre}} \ge 2$, $u_* \ge 4K$, $m_{\mathrm{tot}} \ge 3 \implies c < 1/8$.
     - If $q < p < 2q$: $4q/(p-q) > 4 \implies (p/q)^{m_{\mathrm{pre}}-1} \ge 4$, so $u_* \ge 4K$ and $c < 1/4$.
   - *Pre-hitting probability*: every $b \in (b_*, 1/q]$ deterministically reaches $(1/p, 1/q]$ in $r \in \{0, \dots, m_{\mathrm{pre}}-1\}$ steps, jumps to $1/q$ at step $r+1$ with probability $\frac{m(b')}{pb'} \ge \frac{q}{p}$, and remains at $1/q$ for the next $m_{\mathrm{pre}} - 1 - r$ steps with probability $(Dq/p)^{m_{\mathrm{pre}}-1-r} \ge (Dq/p)^{m_{\mathrm{pre}}-1}$, giving $\mathbb{P}_b(X_{m_{\mathrm{pre}}} = 1/q) \ge p_{\mathrm{hit}} := \frac{q}{p}\left(\frac{Dq}{p}\right)^{m_{\mathrm{pre}}-1}$.
   - *Contraction*: let $M_{\mathrm{good}} := \mathcal{P}_{\theta_{j^* - m_{\mathrm{pre}}}} \cdots \mathcal{P}_{\theta_{j^* + d_{\mathrm{core}} - 1}}$, $S := \kappa_{p,q} p_{\mathrm{hit}} \in (0, 2/5)$, and $\beta := \frac{S}{4K}$ (so $K\beta = S/4 < 1/10$ and $\beta u_* \ge S$). By positivity of $\mathcal{P}_0^{m_{\mathrm{pre}}}$, for all $|f| \le W$,
     $$|(M_{\mathrm{good}} f)(b)| \le (\mathcal{P}_0^{m_{\mathrm{tot}}} W)(b) - \kappa_{p,q} W(1/q)\, \mathbb{P}_b(X_{m_{\mathrm{pre}}} = 1/q).$$
     Writing $u = 1/b \ge q$:
     - On $u \ge u_*$: $R_1(u) := \frac{1 + \beta(cu + K(1-c))}{1 + \beta u}$ is strictly decreasing in $u$, and at $u = u_*$ ($K \le u_*/4, c \le 1/4, K\beta < 1/10$),
       $$(1 + K\beta)R_1(u_*) = \frac{1 + \beta((2-c)K + cu_*) + \beta(K\beta)(cu_* + K(1-c))}{1 + \beta u_*} \le \frac{1 + (\frac{3}{4} + \frac{1}{20})\beta u_*}{1 + \beta u_*} < 1 - \frac{\beta u_*}{8(1 + \beta u_*)} \le 1 - \frac{S}{16},$$
       since $x \mapsto \frac{x}{1+x}$ is increasing and $\beta u_* \ge S$ with $S < 1$.
     - On $q \le u < u_*$: $R_2(u) := \frac{1 - S + \beta(cu + K(1-c) - qS)}{1 + \beta u}$ is a Möbius function with positive denominator, attaining its maximum at $u \in \{q, u_*\}$. We have $R_2(u_*) < R_1(u_*)$, and at $u = q$, $R_2(q) = 1 - S + \frac{\beta(1-c)(K-q)}{1 + q\beta} < 1 - S + \frac{S}{4}$, giving $(1 + K\beta)R_2(q) < (1 + \frac{S}{4})(1 - \frac{3}{4}S) = 1 - \frac{1}{2}S - \frac{3}{16}S^2 < 1 - \frac{S}{16}$.

   Hence $\|M_{\mathrm{neut}} M_{\mathrm{good}}\|_{W \to W} \le r_0(p,q) := 1 - \frac{S}{16} < 1$. Factoring $\mathcal{P}_{\theta_0}\cdots\mathcal{P}_{\theta_{k-1}}$ across any $Q$ pairwise disjoint length-$m_{\mathrm{tot}}$ good blocks $[j_i - m_{\mathrm{pre}}, j_i + d_{\mathrm{core}} - 1] \subset [0, k-1]$ and using $\|\varphi\|_W = \beta^{-1}$, $|\Sigma_{p/q}^{(k)}| \ge (p/q)^k$ yields
   $$|\widehat{\mu_{p/q, k}}(r)| \;\le\; C_1(p,q)\, r_0(p,q)^Q, \qquad C_1(p,q) := \frac{(1 + q\beta)(1 + K\beta)}{q\beta} > 4. \tag{CONT}$$

### Step 5: Exact $v_q(r)$ Near-Zero Run-Length Lemma (Prime and Composite $q$)
For every $r \in (\mathbb{Z}/q^k\mathbb{Z}) \setminus \{0\}$, set $v_q(r) := \max\{v \in \{0, \dots, k-1\} : q^v \mid r\}$ (independent of representative modulo $q^k$). Reverse indices via $t := k - 1 - j \in \{0, \dots, k-1\}$ and let $v_t(r) := \theta_{k-1-t}(r)$. Let $M_k \in \{1, \dots, q^k - 1\}$ be the unique residue with $p^k M_k \equiv -1 \pmod{q^k}$; then $\gcd(M_k, q) = 1$ and $q^{t+1} \mid q^k$ gives $-p^{-(k-t)} \equiv p^t M_k \pmod{q^{t+1}}$, yielding the exact identity
$$v_t(r) \;\equiv\; \frac{r M_k}{q}\left(\frac{p}{q}\right)^t \pmod 1 \qquad (0 \le t \le k - 1).$$

**Lemma (Contiguous Near-Zero Run Contraction).** Let $r \in (\mathbb{Z}/q^k\mathbb{Z}) \setminus \{0\}$ with $v = v_q(r)$, and let integers $v \le t_0 \le t_1 \le k - 1$. If $\|v_t(r)\|_{\mathbb{T}} < \frac{1}{p+q}$ for all $t \in [t_0, t_1]$, then $t_0 > \rho_{p,q}\, t_1$.

*Proof.* Write $\frac{r M_k}{q}(p/q)^t = n_t + \eta_t$ ($n_t \in \mathbb{Z}, |\eta_t| < \frac{1}{p+q}$). For every $t \in [t_0, t_1 - 1]$, $q n_{t+1} - p n_t = p\eta_t - q\eta_{t+1} \in \mathbb{Z} \cap (-1, 1) = \{0\}$, so $\eta_{t+1} = (p/q)\eta_t$ and $\eta_{t_1} = (p/q)^{t_1 - t_0} \eta_{t_0}$. Since $t_0 + 1 \le k$ and $t_0 \ge v_q(r)$, we have $q^{t_0 + 1} \nmid r$. Because $\gcd(M_k p^{t_0}, q) = 1$, we have $\gcd(M_k p^{t_0}, q^{t_0+1}) = 1$ (valid for composite $q$ as well), hence $q^{t_0 + 1} \nmid r M_k p^{t_0}$. Thus $\eta_{t_0} \in q^{-(t_0 + 1)}\mathbb{Z} \setminus \{0\}$, so $|\eta_{t_0}| \ge q^{-(t_0 + 1)}$, whence
$$\left(\frac{p}{q}\right)^{t_1 - t_0} q^{-(t_0 + 1)} \le |\eta_{t_1}| < \frac{1}{p+q} \implies p^{t_1 - t_0} < \frac{q}{p+q} q^{t_1} < q^{t_1} \implies t_0 > \rho_{p,q}\, t_1. \qquad \square$$

Define $a_0 := k - 1 - m_{\mathrm{pre}}$, $a_{i+1} := \lfloor \rho a_i \rfloor - m_{\mathrm{tot}}$, $B := \frac{m_{\mathrm{tot}} + 1}{1 - \rho}$, and $C_0 := d_{\mathrm{core}} + \rho B$. Since $B > m_{\mathrm{pre}} + 1$, we have $a_0 + B > k$ and $a_{i+1} + B > \rho(a_i + B)$, giving $a_i \ge \rho^i k - B$. Whenever $\rho^{i+1} k \ge v + C_0$, we obtain $\rho a_i \ge v + d_{\mathrm{core}} \in \mathbb{Z}$, so $\lfloor \rho a_i \rfloor \ge v + d_{\mathrm{core}} \ge \max(v, d_{\mathrm{core}})$. Each interval $[\lfloor \rho a_i \rfloor, a_i]$ therefore contains a good step $t^{(i)}$ with $\|v_{t^{(i)}}(r)\|_{\mathbb{T}} \ge \delta_*$, yielding $Q \ge \lfloor \frac{\log(k/(v+C_0))}{\log(1/\rho)} \rfloor$ pairwise disjoint good blocks inside $[0, k-1]$. Setting $c_2 := \frac{-\log r_0}{\log(1/\rho)}$ and $C_2 := C_1 r_0^{-1}$, both regimes $k \ge (v + C_0)/\rho$ and $k < (v + C_0)/\rho$ (where $C_2 ((v+C_0)/k)^{c_2} > C_1 > 4 > 1 \ge |\widehat{\mu_{p/q,k}}(r)|$) yield for **all $k \ge 1$ and all $r \in (\mathbb{Z}/q^k\mathbb{Z}) \setminus \{0\}$**:
$$|\widehat{\mu_{p/q, k}}(r)| \;\le\; C_2 \left(\frac{v_q(r) + C_0}{k}\right)^{c_2}. \tag{DECAY}$$

### Step 6: 3-Line Subgroup Poisson Summation (Zero $\log\log X$ Loss, Zero Tail Cutoff)
Let $N := \lceil X \rceil$, choose $k$ with $R := q^k / N \ge 2q$, and define $w(x) := \frac{1}{N}(\mathbf{1}_{[0, 2N)} * \mathbf{1}_{(-2N, 0]})(x)$ on $\mathbb{Z}/q^k\mathbb{Z}$. Since $4N \le 2q N \le q^k$, there is no wraparound: $w \ge 0$, $w|_{[0, N]} \ge 1$, $w(0) = 2$, $\operatorname{supp}(w) \subseteq [-(2N-1), 2N-1]$, and $\widehat{w}(r) = \frac{1}{N}\left|\sum_{y=0}^{2N-1} e(ry/q^k)\right|^2 \ge 0$. Set $V_0 := \lfloor \log_q(R/2) \rfloor \in [1, k - 1]$ (so $q^{V_0} > R/(2q)$).

For every $0 \le v \le V_0$ (prime or composite $q$), the annihilator of $H_v := q^v\mathbb{Z}/q^k\mathbb{Z}$ is $H_v^\perp = q^{k-v}\mathbb{Z}/q^k\mathbb{Z}$. Since $q^{k-v} \ge 2N$, $\operatorname{supp}(w) \cap H_v^\perp = \{0\}$, so character orthogonality gives the exact identity
$$\frac{1}{q^k}\sum_{r \in H_v} \widehat{w}(r) = \frac{1}{q^v}\sum_{x \in H_v^\perp} w(x) = \frac{w(0)}{q^v} = \frac{2}{q^v}.$$
Partitioning $\mathbb{Z}/q^k\mathbb{Z}$ into $H_{V_0}$ (absorbing $r = 0$ and all $v_q(r) \ge V_0$ simultaneously) and $\{r \neq 0 : v_q(r) = v\} \subseteq H_v$ ($0 \le v \le V_0 - 1$) yields
$$Z_{p/q}(X) \le \sum_{\epsilon \in \Sigma_{p/q}^{(k)}} w(\Psi_k^{(p,q)}(\epsilon)) \le |\Sigma_{p/q}^{(k)}|\left(\frac{2}{q^{V_0}} + \sum_{v=0}^{V_0-1} \frac{2 C_2}{q^v}\left(\frac{v + C_0}{k}\right)^{c_2}\right) \le |\Sigma_{p/q}^{(k)}|\left(\frac{4q}{R} + \frac{C_3}{k^{c_2}}\right),$$
where $C_3(p, q) := 2 C_2 \sum_{v=0}^\infty \frac{(v + C_0)^{c_2}}{q^v} < \infty$. Choosing $k := \lceil \log_q(N(\log_q X)^{c_2}) \rceil$ gives $R \in [(\log_q X)^{c_2}, q(\log_q X)^{c_2}]$ and $k \ge \log_q X$; substituting $|\Sigma_{p/q}^{(k)}| \le \frac{2p-q}{p-q}(NR)^\alpha$ yields $Z_{p/q}(X) \ll_{p,q} X^\alpha (\log X)^{-(1-\alpha)c_2}$, proving Theorem 2. $\square$

---

## 3. Proof of Theorem 1 ($p_2$-Skipping Refinement for Mahler $3/2$)

Apply Steps 1-6 to $p = 3, q = 2$ ($d_{\mathrm{core}} = 3$, $\delta_* = 1/5$, $\kappa_0 := \frac{11317}{100000} < \frac{16}{27}(1 - \cos(\pi/5)) = \frac{16}{27}\left(1 - \frac{1+\sqrt{5}}{4}\right)$, certified by the integer inequality $800000000000 < 894441^2$). Exact rational computation of the Markov return probabilities $p_n := \mathbb{P}_{1/2}(X_n = 1/2)$ for $0 \le n \le 17$ (machine-checked in Lean 4 via `AdelicTransfer.PaperI.mahler32_p2_skip_certificate`) gives:
- $p_0 = 1$, $p_1 = 2/3$, $p_2 = 4/9$ (unique dip below $1/2$),
- $p_3 = p_4 = 16/27$, $p_5 = p_6 = p_7 = 128/243$, $p_8 = 3328/6561 \approx 0.507240$,
- $p_9 = p_{10} = 10240/19683$, $p_{11} = 90112/177147$, $p_{12} = 274432/531441$,
- $p_{13} = 2465792/4782969$, $p_{14} = 7389184/14348907$, $p_{15} = 22183936/43046721$, $p_{16} = 199590912/387420489$, $p_{17} = 598916096/1162261467$,

confirming $\min_{3 \le n \le 17} p_n = p_8 = 3328/6561$. Taking $m_{\mathrm{pre}} = 18$, $r_{\max} = 14$, $m_{\mathrm{tot}} = 21$, and $b_* = \frac{1}{3}(2/3)^{14}$, every $b \in (b_*, 1/2]$ enters $(1/3, 1/2]$ in $r \in \{0, \dots, 14\}$ steps, jumps to $1/2$ with probability $\ge 2/3$, and remains for $17 - r \in [3, 17]$ steps, bypassing $p_2$ completely and giving $p_{\mathrm{hit}} = \frac{2}{3}\cdot\frac{3328}{6561} = \frac{6656}{19683}$ and $S = \kappa_0 p_{\mathrm{hit}}$.

Crucially, because both cancelling paths `000` and `100` terminate at $b = 1/2$, the subtraction term in Step 4 retains the exact weight $W(1/2) = 1 + 2\beta$ (not merely $1$):
$$R_2(u) = \frac{1 - S + \beta\bigl(c_{21} u + 6(1 - c_{21}) - 2 S\bigr)}{1 + \beta u}.$$
At $\beta = 1/20000$, evaluating the three exact Möbius endpoints gives $(1+6\beta)R_1(u_*) \approx 0.958631$, $(1+6\beta)R_2(u_*) \approx 0.921952$, and $(1+6\beta)R_2(2) \approx 0.96221897 \le 962219/1000000 =: r_0$ (all verified in pure Lean 4 Core). Hence $c_2 = \frac{-\log r_0}{\log(1/\rho)} \ge 0.0386381$ and $\delta_0 = c_2 \log_2(4/3) \ge 0.0160362 > 0.016036$. $\square$

---

## 4. Structural Obstructions to Unconditional Power Savings and Multi-Scale Repulsion

1. **Two-Block Splitting vs. Nonlinear Hensel Shear (M1)**: Fixing the first $k_1$ digits yields $x_{k_1} = x_{k_1}^{(0)}(\epsilon_{\mathrm{low}}) + 3^{k_1} y$ with *constant* slope $3^{k_1}$, preventing the variable-slope $a^{-1}$ frequency shearing behind power-saving bounds on Erdős #406. At $2^{k_1} = X$, Cauchy–Schwarz reduces power savings to proving excess Rényi $2$-entropy $H_2(x_{k_1}^{(0)}(\epsilon)\bmod 2^{k_2}) \ge (\alpha+\delta)k_2$ (halving the RMS Fourier decay requirement from $R^{-0.585}$ to $R^{-0.2925}$), yet the injective $5$-letter Erdős–Kahane carry coding $r \mapsto (r\bmod 2, d_0, \dots, d_{k_1-2}) \in \{0,1\}\times\{-2,-1,0,1,2\}^{k_1-1}$ hits a $>10\times$ entropy gap ($H_2^{\mathrm{bin}}(2\varepsilon) + 4\varepsilon$ vs. $0.415\varepsilon$).
2. **Direct $L^2$ and $L^4$ Energy Obstructions (M2 & $E_4$)**: For $E_2(X, k)$, Pigeonhole gives $E_2(X,k) \ge |A_k|^2/R \asymp X^{2\alpha} R^{2\alpha-1}$ with $2\alpha - 1 = \log_2(9/8) > 0$. For $E_4$, global $2$-adic energy satisfies $E_4(0,k) = (1 + \Theta(k))|A_k|^4/2^k$ (each dyadic shell contributing $\Theta(1)$), losing by $R^{\alpha - 1/4} \approx R^{0.335}$; localized $E_4^{\mathrm{sm}}(X,k)$ via Hölder demands relative error $\ll R^{-(4\alpha-1)-4\varepsilon} \approx R^{-1.34-4\varepsilon}$.
3. **Exact Multi-Scale Diophantine Repulsion Criterion ($abc$ and Subexponential Threshold)**: Even the full $abc$ conjecture caps single-frequency near-zero runs only at $s \le (\log_3 2)\eta k + \varepsilon_{\mathrm{abc}} k$, yielding $O(1/\eta)$ good blocks rather than linear $\Omega(k)$. For $\alpha_t := (-3^{-(k-t)} \bmod 2^{t+1})/2^{t+1}$, excluding the trivial $3$-power tail $t \ge k - v_3(r)$ (where $r = 3^s$ attains $\|3^s\alpha_{k-s}\|_{\mathbb{T}} = 2^{-(k-s+1)}$) restricts to $t \in [\lceil k/2 \rceil, \lfloor 3k/4 \rfloor]$. Any pointwise repulsion $\|r\alpha_t\|_{\mathbb{T}} \ge \exp(-B(\log(2|r|))^\tau)$ ($\tau \ge 1$) for $1 \le |r| \le \exp(A k^{1/(\tau+1)})$ upgrades Theorem 1 to $Z_{3/2}(X) \ll X^{\log_2(3/2)}\exp(-c(\log X)^\gamma)$ with $\gamma = \frac{1}{\tau+1} \in (0, 1/2]$ (reaching $\exp(-c\sqrt{\log X})$ at $\tau = 1$); crossing $\gamma > 1/2$ is pointwise forbidden by Dirichlet's approximation theorem and requires averaged multi-scale non-alignment.

---

## 5. Complete Lean 4 Formalization Map

Every step of Proofs 1 and 2 is formalized end-to-end in `leanprover/lean4:v4.36.0` + Mathlib (pinned commit `fc4f59e5`) with zero `sorry`, zero `admit`, and zero `native_decide`:

| Paper Section / Step | Lean 4 Module | Verified Theorem(s) |
| :--- | :--- | :--- |
| Step 1 (Uniqueness & $\Psi_k^{(p,q)}$ injectivity) | `AdelicTransferMathlib/PaperI/ComplexOp.lean` | `zNumber_unique_in_unit_interval`, `psiZMod_injective` |
| Step 2 (Exact Perron operator & Fourier identity) | `AdelicTransferMathlib/PaperI/ComplexOp.lean` | `exact_fourier_identity` |
| Step 3 (Foster–Lyapunov drift & neutral bound) | `AdelicTransfer/PaperI.lean`, `ComplexOp.lean` | `foster_lyapunov_drift_all_pq`, `iterated_foster_lyapunov`, `uniform_neutral_block_bound`, `foster_lyapunov_drift_real` |
| Step 4 (Return diamonds & $1 - S/16$ contraction) | `AdelicTransfer/PaperI.lean`, `ComplexOp.lean` | `equal_weight_diamond_all_pq`, `mobius_endpoint_max`, `R1_antitone`, `universal_contraction_all_pq`, `core_diamond_all_pq`, `good_block_contraction_all_pq` |
| Step 5 ($v_q(r)$ run-length & Fourier decay) | `AdelicTransfer/PaperI.lean`, `LogAndPoisson.lean` | `coprime_remainder_lower_bound`, `near_zero_run_bound_all_pq`, `near_zero_run_contraction`, `uniform_fourier_decay` |
| Step 6 (Subgroup Poisson summation & counting) | `AdelicTransferMathlib/PaperI/LogAndPoisson.lean` | `subgroup_poisson_summation`, `poisson_counting_bound` |
| Theorem 2 (All coprime $q < p < q^2$) | `AdelicTransferMathlib/PaperI/MainTheorems.lean` | `deltaPQ_pos`, `theorem_2_generalized_mahler_zpq` |
| Theorem 1 ($p_2$-skipping Mahler $3/2$, $-0.016036$) | `AdelicTransfer/PaperI.lean`, `ComplexOp.lean`, `MainTheorems.lean` | `mahler32_perron_exact`, `mahler32_p2_skip_certificate`, `mahler32_good_block_contraction`, `delta_m32_gt`, `theorem_1_mahler_3_2` |

---

## References

- K. Mahler, *"An unsolved problem on the powers of $3/2$"*, J. Austral. Math. Soc. **8** (1968), 313-321.
- A. D. Pollington, *"Progressions arithmétiques généralisées et le problème des $(3/2)^n$"*, C. R. Acad. Sci. Paris Sér. I Math. **292** (1981), 383-384.
- L. Flatto, *"$Z$-numbers and $\beta$-transformations"*, Symbolic Dynamics and Its Applications, Contemp. Math. **135** (1992), 185-201.
- L. Flatto, J. C. Lagarias, and A. D. Pollington, *"On the range of fractional parts $\{\xi(p/q)^n\}$"*, Acta Arith. **70** (1995), 125-147.
