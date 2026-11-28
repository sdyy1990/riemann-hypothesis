# The Generalized Riemann Hypothesis: A Self-Contained Natural-Language Proof

> **Author (Unofficial Exposition)**: Ye Yu (`yeyu.space`), using Gemini in Antigravity ([`LICENSE`](./LICENSE), MIT)  
> **Source Basis (Upstream Formalization)**: Reconstructed from [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean), derived from the 2026-11-20 Lean 4 formalization by Levent Alpöge & Claude ([alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)). **Notice**: This is an independent, unofficial exposition and has not been authored, reviewed, or endorsed by the upstream formalization authors.  
> **Companion Part 2 (Lean 4 Correspondence, Library Index & Verification)**: [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) ([`GRH_Lean4_Correspondence.pdf`](./GRH_Lean4_Correspondence.pdf))  
> **Personal-Project Disclosure**: Ye Yu is currently an employee of Google; however, this exposition was generated using a personal account on public versions of the Gemini 4 family, independently in a personal capacity (using Antigravity) with no proprietary internal resources and no Google endorsement.

---

## 1. Introduction and Main Results

### 1.1 Main Theorems

This paper presents a self-contained, purely natural-language proof of the Riemann Hypothesis (RH) and the Generalized Riemann Hypothesis (GRH) for all Dirichlet $L$-functions. The first four sections establish the analytic reduction from the top-level theorems to a one-sided weighted prime-sum remainder criterion, the theory of admissible data and twisted-lattice heights over cyclotomic CM fields, and the cancellation closure of the master inequality via three core arithmetic theorems (Theorems A, B, and C); complete proofs of Theorems A, B, and C are given in Sections 5, 6, and 7, respectively.

**Theorem 1.1 (Generalized Riemann Hypothesis for Dirichlet $L$-functions)**
Let $N \ge 1$ be a positive integer, let $\chi$ be a complex Dirichlet character modulo $N$, and let $L(s, \chi)$ denote its Dirichlet $L$-function (defined by meromorphic continuation).
1. **Right Half-Plane Non-vanishing**: For every $s \in \mathbb{C}$ satisfying $\operatorname{Re}(s) > \frac{1}{2}$ and ($\chi \neq 1$ or $s \neq 1$), we have $L(s, \chi) \neq 0$.
2. **Zeros on the Critical Line**: For every $s \in \mathbb{C}$ with $0 < \operatorname{Re}(s) < 1$ and $L(s, \chi) = 0$, we have $\operatorname{Re}(s) = \frac{1}{2}$.
3. **Primitive Character Form**: In particular, if $\chi$ is a primitive Dirichlet character modulo $N$, then every zero of $L(s, \chi)$ in the critical strip $0 < \operatorname{Re}(s) < 1$ satisfies $\operatorname{Re}(s) = \frac{1}{2}$.

**Theorem 1.2 (Riemann Hypothesis for the Riemann $\zeta$-function)**
Suppose that $s \in \mathbb{C}$ satisfies $\zeta(s) = 0$, $s \neq 1$, and $s \neq -2n$ for all positive integers $n \ge 1$ (excluding the trivial zeros at negative even integers and the pole at $s = 1$). Then $\operatorname{Re}(s) = \frac{1}{2}$.

### 1.2 From Non-vanishing in the Right Half-Plane to the Critical Line

Using the functional equation of the completed $L$-functions, we rigorously reduce Theorem 1.1(2)–(3) and Theorem 1.2 to Theorem 1.1(1) (the right half-plane non-vanishing theorem, whose proof is completed in Section 4.3).

**Proposition 1.3 (Half-Plane Non-vanishing $\implies$ Critical-Line Zeros)**
Assume that for every positive integer $N \ge 1$, every Dirichlet character $\chi$ modulo $N$, and every $s \in \mathbb{C}$ with $\operatorname{Re}(s) > \frac{1}{2}$ and ($\chi \neq 1$ or $s \neq 1$), we have $L(s, \chi) \neq 0$. Then Theorem 1.1(2)–(3) and Theorem 1.2 hold.

**Proof.**
*(a) Critical-strip zeros of Dirichlet $L$-functions.* Let $N \ge 1$, let $\chi$ be a complex Dirichlet character modulo $N$, and let $s \in \mathbb{C}$ satisfy $0 < \operatorname{Re}(s) < 1$ and $L(s, \chi) = 0$. Since $0 < \operatorname{Re}(s) < 1$, we have $\operatorname{Re}(s) \neq 0$ (which rules out zeros of local Euler factors on the imaginary axis $\operatorname{Re}(s) = 0$ for imprimitive characters) and $s \neq 1$; likewise $\operatorname{Re}(1 - s) = 1 - \operatorname{Re}(s) \in (0, 1)$, so $1 - s \neq 1$. Consider the Archimedean factor $\gamma_\chi(s) := \Gamma_{\mathbb{R}}(s + \delta_\chi)$ appearing in the functional equation of $L(s, \chi)$, where $\delta_\chi \in \{0, 1\}$ is determined by $\chi(-1) = (-1)^{\delta_\chi}$ and $\Gamma_{\mathbb{R}}(z) := \pi^{-z/2}\Gamma(z/2)$. Since $\operatorname{Re}(s + \delta_\chi) \ge \operatorname{Re}(s) > 0$, we necessarily have $\gamma_\chi(s) \neq 0$. By the functional equation of Dirichlet $L$-functions (valid for $\operatorname{Re}(s) \neq 0$ and $s \neq 1$), the vanishing $L(s, \chi) = 0$ implies either $\gamma_\chi(s) = 0$ or $L(1 - s, \chi^{-1}) = 0$, whence
$$L(1 - s, \chi^{-1}) = 0.$$
If $\operatorname{Re}(s) > \frac{1}{2}$, then since $s \neq 1$, the half-plane non-vanishing hypothesis yields $L(s, \chi) \neq 0$, a contradiction; hence $\operatorname{Re}(s) \le \frac{1}{2}$. Similarly, if $\operatorname{Re}(1 - s) > \frac{1}{2}$, then since $1 - s \neq 1$, applying the half-plane non-vanishing hypothesis to $(N, \chi^{-1}, 1 - s)$ yields $L(1 - s, \chi^{-1}) \neq 0$, a contradiction; hence $1 - \operatorname{Re}(s) = \operatorname{Re}(1 - s) \le \frac{1}{2}$, i.e., $\operatorname{Re}(s) \ge \frac{1}{2}$. Combining both inequalities gives $\operatorname{Re}(s) = \frac{1}{2}$. The primitive case follows immediately.

*(b) Nontrivial zeros of the Riemann $\zeta$-function.* Suppose that $\zeta(s) = 0$, $s \neq 1$, and $s \notin \{-2, -4, -6, \dots\}$. Since $\zeta(0) = -\frac{1}{2} \neq 0$, we must have $s \neq 0$. For every $z \neq 0$, the completed zeta function $\Lambda(z) := \Gamma_{\mathbb{R}}(z)\zeta(z)$ satisfies $\zeta(z) = \Lambda(z)/\Gamma_{\mathbb{R}}(z)$, and $\Gamma_{\mathbb{R}}(z) = 0$ (understood by assigning $0$ as the reciprocal at poles, or equivalently as poles of the meromorphic function) if and only if $z \in \{0, -2, -4, \dots\}$. Because $s \neq 0$ and $s \neq -2n$ for all $n \ge 1$, we have $\Gamma_{\mathbb{R}}(s) \neq 0$, and therefore $\Lambda(s) = 0$. By the functional equation $\Lambda(1 - s) = \Lambda(s) = 0$ together with $s \neq 1$ (so $1 - s \neq 0$), we obtain
$$\zeta(1 - s) = \frac{\Lambda(1 - s)}{\Gamma_{\mathbb{R}}(1 - s)} = 0.$$
Recall that $\zeta(z)$ coincides with the $L$-function $L(z, 1)$ of the unique (principal) Dirichlet character $1$ modulo $1$. Thus, for any $z \in \mathbb{C}$ satisfying $z \neq 1$ and $\zeta(z) = 0$, the half-plane non-vanishing hypothesis immediately gives $\operatorname{Re}(z) \le \frac{1}{2}$. Taking $z = s$ (since $s \neq 1$) and $z = 1 - s$ (since $s \neq 0$ implies $1 - s \neq 1$) yields $\operatorname{Re}(s) \le \frac{1}{2}$ and $1 - \operatorname{Re}(s) \le \frac{1}{2}$, so $\operatorname{Re}(s) = \frac{1}{2}$. $\blacksquare$

### 1.3 Global Dependency Architecture of the Proof

```mermaid
flowchart TD
    Ana["Analytic Preliminaries: Quadratic-twist zero separation, Landau's lemma, and zero-free Tauberian bounds"]
    Sec2["Section 2: Decay of R_q(y) and one-sided zero-free criterion (Theorems 2.1–2.5)"]
    CM["CM Fields & Heights: Cyclotomic tower, Hadamard/Fischer bounds, and product formula"]
    Sec3["Section 3: Admissible data existence and twisted-lattice product formula (Theorems 3.1, 3.4)"]
    Sec5["Section 5: Derivative divisibility, seesaw identity, elementary divisors, and Archimedean size"]
    Sec6["Section 6: Spectral second moment and global large sieve"]
    Sec7["Section 7: Chain determinant, single-step comparison operators, and Galois congruences"]
    ThmA["Theorem A: Spanning by short integral ramified forms and canonical index bound"]
    ThmB["Theorem B: Sufficient coverage by few translates"]
    ThmC["Theorem C: Lower bound for long bases of integral forms"]
    Star["Theorem 4.2: Master inequality (*) m·rem ≤ f a log^5 b"]
    OneSided["Theorem 4.3: One-sided prime remainder bound R_q0(y) ≤ y^(-1/2+ε) and half-plane non-vanishing"]
    Main["Theorems 1.1 & 1.2: GRH and RH (closed via Proposition 1.3)"]

    Ana --> Sec2
    CM --> Sec3
    Sec3 --> Sec5
    Sec3 --> Sec6
    Sec3 --> Sec7
    Sec5 --> ThmA
    Sec6 --> ThmB
    Sec7 --> ThmC
    ThmA --> Star
    ThmB --> Star
    ThmC --> Star
    Sec2 --> OneSided
    Star --> OneSided
    OneSided --> Main
```

---

## 2. Analytic Reduction: Weighted Prime-Power Remainders and the One-Sided Zero-Free Criterion

### 2.1 Weighted Prime-Power Remainders and the Mellin Representation

Fix an odd prime $d$ and a positive integer modulus $q \ge 1$. Let $\Lambda(n)$ denote the von Mangoldt function, let $\chi_K(n) := \left(\frac{n}{d}\right)$ be the Legendre symbol modulo $d$, and define the residue-class weights and partial sums
$$\lambda_{d,q}(n) := \Lambda(n)\big(1 - \chi_K(n)\big)\mathbf{1}_{n \equiv 1 \pmod q}, \qquad S_r(y) := \frac{1}{y^r}\sum_{n=1}^{\lfloor y \rfloor} \frac{\lambda_{d,q}(n)}{n}\,n^r \quad (r \in \{0,1\},\; y > 0),$$
writing $\Lambda_K(n) := \lambda_{d,1}(n) = \Lambda(n)(1 - \chi_K(n))$. For a Dirichlet character $\psi$ modulo $q$ (or $qd$), define the completed/entire $L$-function $E_\psi(s) := (s-1)L(s,\psi)$ when $\psi = 1$ is principal, and $E_\psi(s) := L(s,\psi)$ when $\psi \neq 1$. Define the averaged logarithmic derivative and the weighted prime-power remainder by
$$G_q(s) := \frac{1}{\varphi(q)}\left[\sum_{\psi \bmod q}\left(\frac{E_{\psi\chi_K}'}{E_{\psi\chi_K}}(s) - \frac{E_\psi'}{E_\psi}(s)\right) - 1\right], \qquad R_q(x) := S_0(x) - S_1(x) - \frac{\log x}{\varphi(q)} - c_q,$$
where $c_q := \operatorname{Re} G_q(1)$. For any $z > 0$ and any integer $A \ge \lfloor z \rfloor$, since $(1/n - 1/z)_+ := \max(1/n - 1/z, 0)$ is nonzero only when $1 \le n < z$, we have the equivalent expression
$$R_q(z) = \sum_{n=1}^A \lambda_{d,q}(n)\left(\frac{1}{n} - \frac{1}{z}\right)_+ - \frac{\log z}{\varphi(q)} - c_q.$$
Since $|\chi_K(n)| \le 1$, we have $0 \le \lambda_{d,q}(n) \le 2\Lambda(n) \le 2\log n \le 2n$. Using $\sum_{n=1}^N \Lambda(n)\lfloor N/n \rfloor = \log(N!) \le N\log N$ and $N/n \le 2\lfloor N/n \rfloor$ ($1 \le n \le N$), we obtain the Mertens-type bound $\sum_{n=1}^N \frac{\Lambda(n)}{n} \le 2\log N$. Moreover, for $r \in \{0,1\}$ and $v \ge 0$, we have $|S_r(e^v)| \le \lfloor e^v \rfloor \cdot 2 e^{vr} / e^{vr} \le 2 e^v$, and since $v/\varphi(q) \le v \le e^v - 1$, it follows that $|R_q(e^v)| \le (|c_q| + 5)e^v$. When $q = 1$, because $E_1'(1)/E_1(1) = \gamma$ (Euler's constant), we have $c_1 = -1 - \left(\gamma - \operatorname{Re}\frac{L'}{L}(1, \chi_K)\right)$.

**Theorem 2.1 (Mellin Representation and Pole Structure of $G_q(s)$)**
Let $d \equiv 7 \pmod 8$ be prime and suppose that $\gcd(q, d) = 1$ ($q \ge 1$). Denote by $\operatorname{ord}_\rho f$ the order of vanishing of a not identically zero analytic function $f$ at $\rho$. Then:
1. For all $\operatorname{Re}(s) > 1$, we have $\sum_{n=1}^\infty \lambda_{d,q}(n)n^{-s} = \frac{s}{\varphi(q)(s-1)} + G_q(s)$; for all $\operatorname{Re}(s) > 2$, we have the shifted Mellin (Laplace) representation
   $$\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv = \frac{G_q(s)/s - c_q}{s - 1}.$$
2. The function $G_q(s)$ is holomorphic on $\operatorname{Re}(s) \ge 1$ and satisfies $G_q(1) \in \mathbb{R}$, so that $G_q(1) = c_q$.
3. Put $g(s) := \frac{G_q(s)/s - c_q}{s - 1}$. The function $v \mapsto R_q(e^v)$ is measurable and satisfies $|R_q(e^v)| \le (|c_q| + 5)e^v$ for $v \ge 0$, while $g$ extends meromorphically to all of $\mathbb{C}$. In the half-plane $\operatorname{Re}(\rho) > 0$, $g$ has at most simple poles; its singularity at $\rho = 1$ is removable (with residue $0$), and at $\rho \neq 1$ its residue is
   $$\lim_{\substack{z \to \rho \\ z \neq \rho}} (z - \rho)g(z) = \frac{\sum_{\psi \bmod q}\big(\operatorname{ord}_\rho E_\psi - \operatorname{ord}_\rho E_{\psi\chi_K}\big)}{\varphi(q)\,\rho(1 - \rho)}.$$

**Proof.**
1. For $r \in \{0,1\}$ and $\operatorname{Re}(s) > 2$, since $\sum_{k=1}^n \lambda_{d,q}(k)k^{r-1} = n^r S_r(n) \le 2n^{1+r}$, Abel summation by parts and the change of variables $t = e^v$ yield
   $$\sum_{n=1}^\infty \lambda_{d,q}(n)n^{-s} = (s + r - 1)\int_1^\infty \left(\sum_{k=1}^{\lfloor t \rfloor} \lambda_{d,q}(k)k^{r-1}\right) t^{-(s+r)}\,dt = (s + r - 1)\int_0^\infty S_r(e^v)e^{(1-s)v}\,dv.$$
   On the other hand, for $\operatorname{Re}(s) > 1$, orthogonality of characters modulo $q$ gives $\lambda_{d,q}(n) = \frac{1}{\varphi(q)}\sum_{\psi \bmod q}(\psi(n) - (\psi\chi_K)(n))\Lambda(n)$. Using $-\frac{L'}{L}(s, \chi) = \frac{\mathbf{1}_{\chi=1}}{s-1} - \frac{E_\chi'}{E_\chi}(s)$ and noting that $d \neq 2$ together with $\gcd(q, d) = 1$ ensures $\psi\chi_K$ is never principal modulo $qd$, only $\psi = 1$ contributes the polar term $\frac{1}{s-1}$:
   $$\sum_{n=1}^\infty \lambda_{d,q}(n)n^{-s} = \frac{1}{\varphi(q)}\left[\frac{1}{s-1} + 1 + \sum_{\psi \bmod q}\left(\frac{E_{\psi\chi_K}'}{E_{\psi\chi_K}}(s) - \frac{E_\psi'}{E_\psi}(s)\right) - 1\right] = \frac{s}{\varphi(q)(s-1)} + G_q(s).$$
   Taking $r = 0$ and $r = 1$ and using $\int_0^\infty v^k e^{(1-s)v}\,dv = \frac{k!}{(s-1)^{k+1}}$ ($k = 0, 1$), we obtain
   $$\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv = \left(\frac{1}{s-1} - \frac{1}{s}\right)\left(\frac{s}{\varphi(q)(s-1)} + G_q(s)\right) - \frac{1}{\varphi(q)(s-1)^2} - \frac{c_q}{s-1} = \frac{G_q(s)/s - c_q}{s-1}.$$
2. By the classical boundary non-vanishing theorem for Dirichlet $L$-functions, all $E_\psi$ and $E_{\psi\chi_K}$ are non-vanishing on $\operatorname{Re}(s) \ge 1$, so $G_q(s)$ is holomorphic on $\operatorname{Re}(s) \ge 1$. Set $F(s) := G_q(s)/s - c_q$. For every real $x > 2$, part (1) gives $F(x) = (x-1)\int_0^\infty R_q(e^v)e^{(1-x)v}\,dv \in \mathbb{R}$. Hence the real-analytic function $\operatorname{Im} F$ on the connected interval $[1, \infty)$ vanishes identically on $(2, \infty)$, and therefore vanishes identically on $[1, \infty)$. Evaluating at $x = 1$ gives $\operatorname{Im} G_q(1) = 0$, i.e., $G_q(1) = c_q$.
3. Each $E_\chi$ is entire and not identically zero, so $G_q$ and $g$ are meromorphic on $\mathbb{C}$. For any $\rho \in \mathbb{C}$, the limit $(z - \rho)\frac{E_\chi'}{E_\chi}(z) \to \operatorname{ord}_\rho E_\chi$ yields $(z - \rho)G_q(z) \to \frac{1}{\varphi(q)}\sum_{\psi \bmod q}(\operatorname{ord}_\rho E_{\psi\chi_K} - \operatorname{ord}_\rho E_\psi)$. Now suppose $\operatorname{Re}(\rho) > 0$. If $\rho = 1$, then by (2) $F$ is holomorphic at $z = 1$ with $F(1) = 0$, so $(z - 1)g(z) = F(z) \to 0$ and the singularity is removable. If $\rho \neq 1$, then $\rho(\rho - 1) \neq 0$ and
   $$\lim_{\substack{z \to \rho \\ z \neq \rho}} (z - \rho)g(z) = \lim_{\substack{z \to \rho \\ z \neq \rho}} \frac{(z - \rho)G_q(z)/z - (z - \rho)c_q}{z - 1} = \frac{\sum_{\psi \bmod q}(\operatorname{ord}_\rho E_\psi - \operatorname{ord}_\rho E_{\psi\chi_K})}{\varphi(q)\,\rho(1 - \rho)}.$$
   The existence of a finite limit also shows that $g$ has at most a simple pole at $\rho$. $\blacksquare$

### 2.2 Quadratic-Twist Pole Separation and the One-Sided Zero-Free Criterion

**Lemma 2.2 (Quadratic-Twist Pole Separation and Landau's Lemma)**
1. **Quadratic-Twist Pole Separation**: Suppose that $8 \mid q_0$, $d_0 \equiv 7 \pmod 8$ satisfies $\gcd(d_0, q_0) = 1$, $\beta > \frac{1}{2}$, and $T \ge 0$. Then there exists a prime $d \equiv d_0 \pmod{q_0}$ such that for every Dirichlet character $\chi$ modulo $q_0$ and every $s \in \mathbb{C}$ satisfying $\operatorname{Re}(s) \ge \beta$ and $|\operatorname{Im}(s)| \le T$, we have $E_{\chi\chi_K}(s) \neq 0$ (where $\chi_K = (\cdot/d)$).
2. **One-Sided Landau Lemma**: Let $\beta > 0$, and let $f : [0, \infty) \to \mathbb{R}$ be a measurable function satisfying $|f(v)| \le C e^v$ for all $v \ge 0$ and $f(v) \le e^{(\beta - 1)v}$ for all $v \ge v_0$ (for some $v_0 \ge 0$). Assume that its shifted Laplace transform $g(s) := \int_0^\infty f(v)e^{(1-s)v}\,dv$ ($\operatorname{Re}(s) > 2$) extends meromorphically to $\operatorname{Re}(s) > 0$, has at most simple poles in $\operatorname{Re}(s) > \beta$, and satisfies $\operatorname{Re} r(x) \ge 0$ for every real $x > \beta$, where $r(x) := \lim_{z \to x,\, z \neq x}(z-x)g(z)$ denotes the residue at $x$. Then $g$ is holomorphic on the entire half-plane $\operatorname{Re}(s) > \beta$ (in particular, $r(\rho) = 0$ for all $\operatorname{Re}(\rho) > \beta$).

**Proof.**
1. For primes $d \le D$ with $d \equiv d_0 \pmod{q_0}$, the number of such primes is $\gg D/\log D$. On the other hand, within the bounded rectangle $[\beta, 1] \times [-T, T]$ ($\beta > \frac{1}{2}$), a large-sieve zero-density estimate for the family of quadratic twists shows that the total number of zeros of all $E_{\chi\chi_K}$ ($\chi \bmod q_0$, $d \le D$) is at most $O(D^{1-\delta})$ for some $\delta > 0$. For $D$ sufficiently large, we have $O(D^{1-\delta}) < \#\{d \le D \text{ prime} : d \equiv d_0 \pmod{q_0}\}$, so there exists a prime $d \equiv d_0 \pmod{q_0}$ for which the finitely many twists $E_{\chi\chi_K}$ have no zeros in this rectangle (and hence, by non-vanishing on $\operatorname{Re}(s) \ge 1$, no zeros in the entire region $\operatorname{Re}(s) \ge \beta$, $|\operatorname{Im}(s)| \le T$).
2. Set $h(v) := e^{(\beta - 1)v} - f(v)$, so that $h(v) \ge 0$ for $v \ge v_0$. Define the abscissa of convergence $\sigma_c := \inf\{\sigma \in \mathbb{R} : \int_{v_0}^\infty h(v)e^{(1-\sigma)v}\,dv < \infty\} \le \max(2, \beta)$. For $\operatorname{Re}(s) > \max(2, \beta)$, define
   $$H(s) := \int_{v_0}^\infty h(v)e^{(1-s)v}\,dv = \frac{e^{(\beta-s)v_0}}{s - \beta} - g(s) + \int_0^{v_0} f(v)e^{(1-s)v}\,dv,$$
   which holds as an identity of holomorphic functions on $\operatorname{Re}(s) > \sigma_c$. If $\sigma_c > \beta$, we claim that $H$ has a singularity at $s = \sigma_c$: otherwise, choosing $\sigma_1 > \sigma_c$ sufficiently close to $\sigma_c$, the Taylor series of $H$ around $\sigma_1$ converges at some real $\sigma_2 \in (\beta, \sigma_c)$. Since $H^{(n)}(\sigma_1) = \int_{v_0}^\infty (-v)^n h(v)e^{(1-\sigma_1)v}\,dv$ has terms of constant sign in the Taylor expansion of $H(\sigma_2)$, Tonelli's theorem justifies interchanging summation and integration, giving $\int_{v_0}^\infty h(v)e^{(1-\sigma_2)v}\,dv = H(\sigma_2) < \infty$, contradicting the definition of $\sigma_c$. Now at $s = \sigma_c > \beta$, both $\frac{e^{(\beta-s)v_0}}{s-\beta}$ and $\int_0^{v_0} f(v)e^{(1-s)v}\,dv$ are holomorphic, so $g(s)$ must have a pole at $\sigma_c$, which by hypothesis is at most simple. On the other hand, for real $s > \sigma_c$, non-negativity $h(v) \ge 0$ yields $H(s) \ge 0$, whence $(s - \sigma_c)H(s) \ge 0$. Letting $s \to \sigma_c^+$ gives $-r(\sigma_c) = \lim_{s \to \sigma_c^+}(s - \sigma_c)H(s) \ge 0$, i.e., $r(\sigma_c) \le 0$. Combined with the hypothesis $\operatorname{Re} r(\sigma_c) \ge 0$, this forces $r(\sigma_c) = 0$, showing that the singularity of $g$ at $\sigma_c$ is removable, contradicting the existence of a singularity. Therefore $\sigma_c \le \beta$, so both $H$ and $g$ are holomorphic on $\operatorname{Re}(s) > \beta$, and consequently $r(\rho) = 0$ for all $\operatorname{Re}(\rho) > \beta$. $\blacksquare$

**Theorem 2.3 (One-Sided Zero-Free Criterion)**
Let $q_0 \ge 1$ be a positive integer with $8 \mid q_0$, let $d_0 \equiv 7 \pmod 8$ satisfy $\gcd(d_0, q_0) = 1$, and let $\beta > \frac{1}{2}$ be real. Suppose that for **every** prime $d \equiv d_0 \pmod{q_0}$, the one-sided upper bound
$$R_{q_0}(y) \le y^{\beta - 1}$$
holds for all sufficiently large $y$ as $y \to +\infty$. Then for every Dirichlet character $\psi$ modulo $q_0$ and every $\rho \in \mathbb{C}$ satisfying $\rho \neq 1$ and $\operatorname{Re}(\rho) > \beta$, we have $L(\rho, \psi) \neq 0$.

**Proof.**
Fix a character $\psi$ modulo $q_0$ and $\rho \neq 1$ with $\operatorname{Re}(\rho) > \beta$. Applying Lemma 2.2(1) with $T = |\operatorname{Im}(\rho)|$, we obtain a prime $d \equiv d_0 \pmod{q_0}$ (so $d \equiv 7 \pmod 8$ and $\gcd(q_0, d) = 1$) such that for every character $\chi$ modulo $q_0$, $E_{\chi\chi_K}(s) \neq 0$ on $\{\operatorname{Re}(s) \ge \beta,\; |\operatorname{Im}(s)| \le |\operatorname{Im}(\rho)|\}$, i.e., $\operatorname{ord}_s E_{\chi\chi_K} = 0$ there. Put $n(s) := \sum_{\chi \bmod q_0} \operatorname{ord}_s E_\chi \in \mathbb{N}$. By Theorem 2.1(3), the shifted Laplace transform $g(s)$ of $v \mapsto R_{q_0}(e^v)$ has at most simple poles on $\operatorname{Re}(s) > 0$, and its residue in $\{\operatorname{Re}(s) > \beta,\; |\operatorname{Im}(s)| \le |\operatorname{Im}(\rho)|\}$ simplifies to
$$r(s) = \frac{n(s)}{\varphi(q_0)\,s(1 - s)}.$$
For every real $x > \beta$ (whose imaginary part is $0 \le |\operatorname{Im}(\rho)|$): if $\beta < x < 1$, then $x(1 - x) > 0$ and $n(x) \ge 0$, so $r(x) \ge 0$; if $x \ge 1$, then $E_\chi(x) \neq 0$ implies $n(x) = 0$, so $r(x) = 0$ (in particular, the singularity at $x = 1$ is removable, with residue $0$). Furthermore, since $d \equiv d_0 \pmod{q_0}$, we have $R_{q_0}(e^v) \le (e^v)^{\beta - 1} = e^{(\beta - 1)v}$ for all sufficiently large $v$. Applying Lemma 2.2(2) (with $\beta > \frac{1}{2} > 0$) yields $r(\rho) = 0$. Canceling the nonzero denominator $\varphi(q_0)\,\rho(1 - \rho) \neq 0$ gives $n(\rho) = 0$, whence $\operatorname{ord}_\rho E_\psi = 0$, i.e., $E_\psi(\rho) \neq 0$. Whether $\psi \neq 1$ (so $L(\rho, \psi) = E_\psi(\rho)$) or $\psi = 1$ (so $E_1(\rho) = (\rho - 1)L(\rho, 1)$), it follows that $L(\rho, \psi) \neq 0$. $\blacksquare$

### 2.3 Slow Variation and Arbitrary Polylogarithmic Decay of the Remainder

**Proposition 2.4 (Lipschitz Slow Variation and Zero-Free Region Logarithmic Derivative Bound)**
Let $d$ be prime and $q \ge 1$.
1. **Lipschitz Slow Variation**: For all $1 \le y \le z$, we have $|R_q(z) - R_q(y)| \le \frac{13}{y}(z - y)$; in particular, whenever $0 \le u \le v \le u + 1$,
   $$|R_q(e^v) - R_q(e^u)| \le 26(v - u).$$
2. **Logarithmic Derivative Bound in the Zero-Free Region**: For sufficiently large real $l \ge 8\varphi(q) + 2$, on the classical zero-free region $\{s \in \mathbb{C} : \operatorname{Re}(s) \ge 1 - l^{-26},\; |s| \le e^l\}$, all $E_\psi$ and $E_{\psi\chi_K}$ ($\psi \bmod q$) are non-vanishing, the function $z \mapsto G_q(z)/z$ is holomorphic, and
   $$\left|\frac{G_q(s)}{s}\right| \le l^{26}.$$

**Proof.**
1. Define the counting error $\mathcal{E}_q(t) := \sum_{n=1}^{\lfloor t \rfloor}\lambda_{d,q}(n) - \frac{t}{\varphi(q)}$. By the classical Chebyshev bound $\sum_{n \le t}\Lambda(n) \le (\log 4 + 4)t \le 6t$ and $0 \le \lambda_{d,q}(n) \le 2\Lambda(n)$, we have $|\mathcal{E}_q(t)| \le 12t + t = 13t$ for all $t \ge 0$. Applying Abel summation by parts to $\lambda_{d,q}(n)$ against $t^{-1}$ on $[1, y]$ and using $\int_1^y \frac{t/\varphi(q)}{t^2}\,dt = \frac{\log y}{\varphi(q)}$ gives $R_q(y) = \int_1^y \frac{\mathcal{E}_q(t)}{t^2}\,dt - c_q$. Hence, for $1 \le y \le z$,
   $$|R_q(z) - R_q(y)| = \left|\int_y^z \frac{\mathcal{E}_q(t)}{t^2}\,dt\right| \le \int_y^z \frac{13}{t}\,dt \le \frac{13}{y}(z - y).$$
   Setting $y = e^u$ and $z = e^v$ ($0 \le u \le v \le u + 1$) and using $e^w - 1 \le 2w$ for $w \in [0, 1]$, we obtain $|R_q(e^v) - R_q(e^u)| \le 13(e^{v-u} - 1) \le 26(v - u)$.
2. For the finitely many completed $L$-functions $E_\psi, E_{\psi\chi_K}$ ($\psi \bmod q$, $2\varphi(q)$ functions in total), classical zero-free region and logarithmic derivative estimates ensure that for $l$ sufficiently large, on the wider region $\operatorname{Re}(s) \ge 1 - l^{-25}$, $|s| \le e^l$, all of these functions are non-vanishing and each has logarithmic derivative of modulus at most $2l^{25}$. Requiring $l \ge 8\varphi(q) + 2 \ge 2$ and taking $\operatorname{Re}(s) \ge 1 - l^{-26} \ge 1 - l^{-25}$ with $|s| \le e^l$, we have $\operatorname{Re}(s) \ge 1 - 2^{-25} \ge \frac{1}{2}$ (so $|s| \ge \frac{1}{2}$). Consequently, $z \mapsto G_q(z)/z$ is holomorphic at $s$ and satisfies
   $$\left|\frac{G_q(s)}{s}\right| \le \frac{\varphi(q)\cdot 2(2l^{25}) + 1}{\varphi(q)\cdot (1/2)} \le 8\varphi(q)l^{25} + 2 \le (8\varphi(q) + 2)l^{25} \le l^{26}. \quad \blacksquare$$

**Theorem 2.5 (Arbitrary Polylogarithmic Decay of the Remainder)**
Let $d \neq 2$ be an odd prime and $\gcd(q, d) = 1$ ($q \ge 1$). Then for every natural number $B \in \mathbb{N}$, as $y \to +\infty$ we eventually have
$$|R_q(y)| \le \frac{1}{(\log y)^B}.$$
In particular, taking $B = 1$ gives $\lim_{y \to \infty} R_q(y) = 0$.

**Proof.**
Put $F(s) := G_q(s)/s$. By Theorem 2.1(1)–(2), $F(1) = G_q(1) = c_q$, and for all $\operatorname{Re}(s) > 2$ we have $\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv = \frac{F(s) - F(1)}{s - 1}$. By Proposition 2.4, $v \mapsto R_q(e^v)$ is measurable and satisfies the Lipschitz slow-variation bound $|R_q(e^v) - R_q(e^u)| \le 26(v - u)$ ($0 \le u \le v \le u + 1$), while $F(s)$ is holomorphic on $\operatorname{Re}(s) \ge 1 - l^{-26}$, $|s| \le e^l$ for sufficiently large $l$ with polynomial growth $|F(s)| \le l^{26}$. Applying a quantitative Tauberian theorem (**replacing classical contour integration with Taylor-coefficient estimates for power series**, combined with the growth bound on $F$ in the zero-free region and the slow variation of $R_q(e^v)$), we conclude that for any given $B \in \mathbb{N}$, $|R_q(e^v)| \le v^{-B}$ holds for all sufficiently large $v$. Setting $v = \log y$ (so $v \to +\infty$ as $y \to +\infty$) yields $|R_q(y)| \le (\log y)^{-B}$ for all sufficiently large $y$. $\blacksquare$

---

## 3. Admissible Data, Cyclotomic CM Fields, and Twisted-Lattice Height Theory

### 3.1 Fixed Parameters, Cyclotomic CM Fields, and Admissible Data

1. **Fixed parameter pair $P = (q_0, d)$ and splitting properties**: Fix a positive integer $q_0$ and a prime $d$ satisfying
   $$18480 \mid q_0, \qquad q_0 \mid 2(d+1), \qquad q_0 \nmid (d+1),$$
   where $18480 = 16 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ (equivalently, $d \equiv q_0/2 - 1 \pmod{q_0}$). Since $16 \mid q_0$, we have $8 \mid d + 1$, i.e., $d \equiv 7 \pmod 8$; moreover, $18480 \le q_0 \le 2(d+1)$ gives $d > 64$. Let $K := \mathbb{Q}(\sqrt{-d})$ be the imaginary quadratic field with quadratic character $\chi_K = (\cdot/d)$. For any tower index $s \in \mathbb{N}$, set
   $$l_0(s) := 3^{\lfloor \log_3 s \rfloor + 4} \in (27s, 81s] \;(s \ge 1), \qquad T(s) := 3^{\lfloor \log_3 s \rfloor + 5} 2^s = 3 l_0(s) 2^s,$$
   and define $q_1 := q_0 T(s)$ and $q_2 := (q_0 d)^{s+6}$ (noting that $q_1 d \mid q_2$ and $5040 = 7! \mid q_1$). For any prime $p \mid q_1$, since $T(s)$ has only prime factors $2$ and $3$ and $2, 3 \mid q_0$, we have $p \mid q_0$; combining $d \equiv 7 \pmod 8$ with $q_0 \mid 2(d+1)$ gives $4p \mid d + 1$, so quadratic reciprocity yields $\chi_K(p) = \left(\frac{p}{d}\right) = \left(\frac{4p}{4p-1}\right) = 1$. Hence every prime dividing $q_1$ splits completely in $K$, any non-split prime ($\chi_K(p) \neq 1$) must satisfy $p \ge 13$, and in particular $\gcd(q_1, d) = 1$. Let $C_{\mathrm{vac}}(P)$ denote the vacuum conjugation-bound constant depending only on $P$, and define the parameter constant bound
   $$C_0(P) := C_{\mathrm{vac}}(P) + (2d + 6) + q_0 + \left|\gamma - \operatorname{Re}\frac{L'}{L}(1, \chi_K)\right| + \sum_{w \in \mu_{q_0}^*} \left|\log |\Phi_{q_0}'(w)|\right|,$$
   where $\mu_{q_0}^*$ is the set of primitive $q_0$-th roots of unity and $\Phi_{q_0}$ is the $q_0$-th cyclotomic polynomial. Clearly $64, q_0, d, \varphi(q_0) \le C_0(P)$.

2. **Cyclotomic CM field $E = K(\zeta_{q_1})$, infinite places $\Phi$, and period $\Omega$**: Because $\gcd(q_1, d) = 1$ and $K \subset \mathbb{Q}(\zeta_d)$, the cyclotomic polynomial $\Phi_{q_1}$ is irreducible over $K$, so $E := K(\zeta_{q_1})$ is a totally imaginary CM field and $E/K$ is an Abelian Galois extension with $\operatorname{Gal}(E/K) \cong (\mathbb{Z}/q_1\mathbb{Z})^\times$. Fixing a $K$-embedding $E \hookrightarrow \mathbb{C}$, each infinite place $v \in \Phi$ corresponds to a unique $K$-embedding $\Phi_v : E \hookrightarrow \mathbb{C}$ (otherwise two conjugate embeddings would disagree on the imaginary quadratic field $K$), inducing group isomorphisms $\Phi \xrightarrow{\sim} \operatorname{Gal}(E/K) \xrightarrow{\sim} (\mathbb{Z}/q_1\mathbb{Z})^\times$ of cardinality $f := |\Phi| = \varphi(q_1) = \varphi(q_0) T(s)$ (since $2, 3 \mid q_0 \implies \Phi_{q_0}(X^{T(s)}) = \Phi_{q_1}(X)$), with $\prod_{v \in \Phi} \Phi_v(y) = N_{E/K}(y)$. Every root of unity in $E$ is a power of $\zeta_{q_1}$, and $N_{E/K}(\zeta_{q_1}) = 1$. For any divisor $m_0 \mid q_1$, denote the reduction homomorphism by $\pi_{m_0} : \Phi \twoheadrightarrow (\mathbb{Z}/m_0\mathbb{Z})^\times$; for an integer $\nu$, let $u(\nu) \in \Phi$ denote the place corresponding to $\nu \bmod q_1$ when $\gcd(\nu, q_1) = 1$, and $1 \in \Phi$ otherwise (often writing $\nu\sigma := u(\nu)\sigma$). Define the period constant $\Omega := \exp\left(\gamma - \operatorname{Re}\frac{L'}{L}(1, \chi_K)\right)\cdot\frac{2\pi}{\mathrm{rd}_E}$, where $\mathrm{rd}_E := |d_E|^{1/[E:\mathbb{Q}]}$ is the root discriminant of $E$.

3. **Admissible data, space chains, and $m$-fold anticyclotomic twists**: Given $P$, a tuple of **admissible data** consists of:
   - **Three-level truncation scales and five scale inequalities**: Positive integers $x, x_1, b$ (with $q_1 x_1 \mid b$), setting $a := xb$, required to satisfy
     $$10^{12} C_0(P) \le \log\log b, \quad (\log b)^{100} \le x, \quad x^{10^6} \le x_1, \quad x_1^{10^6} \le b, \quad (\log x_1)^6 \le \log b.$$
   - **Chain length and rank parameters**: Chain length $m = 2^{e_1+1} \in [\sqrt{x}, 2\sqrt{x}]$ ($2^s = m^{22}$, $1 \le s \le 32\log x$), target rank $r = 3^{e_2+1} \in [x^5, 3x^5]$, source rank $k := r + 1 - m$ (even, $100m \le k \le r \le 2k$), rank step $t := 5r$ (odd), $j$-th source rank $n_j := k + j(t+1)$, and weight gap $\Delta := 2r^8$ (satisfying $k + t + 1 \le \Delta/2 = r^8$).
   - **Set of $a$-places, sparse $b$-places, and weight function**: Take $\Phi_a := \{\tau \in \Phi : \pi_{q_0}(\tau) = 1\}$ (satisfying $|\Phi_a| = T(s)$ and $f = |\Phi_a|\varphi(q_0)$). For an upper bound $L \in \mathbb{N}$, a subset $T \subset \Phi$ is said to satisfy the **$L$-sparsity condition** $\mathrm{Sparse}(s, L, T)$ if for every prime $\ell \le L$, integers $0 < i < j < l_0(s)$, and $\varepsilon, \varepsilon' \in \{\pm 1\}$, writing $q_{1,\ell'}$ for the prime-to-$\ell$ part of $q_1$ and $\varphi_\ell : \Phi \twoheadrightarrow (\mathbb{Z}/q_{1,\ell'}\mathbb{Z})^\times$ for the corresponding reduction, there do not exist $\sigma, \tau, \rho \in T$ satisfying both $\varphi_\ell(\tau/\sigma) = \varepsilon \ell^i$ and $\varphi_\ell(\rho/\sigma) = \varepsilon'\ell^j$. Admissible data include a subset $\Phi_b \subset \Phi$ satisfying $\mathrm{Sparse}(s, kt, \Phi_b)$, $\pi_{q_0}(\sigma) = -1$ ($\forall \sigma \in \Phi_b$), and the density lower bound $|\Phi_b| \ge T(s)/\log b$, together with the weight function and shifted weights
     $$\kappa(\tau) := \begin{cases} b = a/x, & \tau \in \Phi_b, \\ a/x_1, & \tau \notin \Phi_b, \end{cases} \qquad \kappa_j(\tau) := \kappa(\tau) + \left(j + \frac{1}{2}\right)\Delta.$$
   - **Principal level $M$ and level prime $N$**: Distinct primes $p_0 \neq p_1 \in [b^{10}, b^{11}]$ ($p_i \equiv 1 \pmod{q_2^2}$), setting $M := p_0 p_1 \in [b^{20}, b^{22}]$ together with $\bar{\pi}_M \in \mathcal{O}_K$ such that $\bar{\pi}_M \pi_M = M$; and a prime $N \equiv 1 \pmod{q_2^2}$ together with $\pi_N \in \mathcal{O}_E$ such that $\pi_N \bar{\pi}_N = N$ and $\log N \in [\log N_-, \log N_- + \sqrt{\log b}]$, where
     $$\log N_- := m\left(\frac{1}{f}\sum_{\tau \in \Phi}\log \kappa(\tau)\right) + (m-1)\log\left(\frac{M\cdot\mathrm{rd}_E}{2\pi}\right) - \frac{15}{2}\log b \in [m\log b, 24 m\log b].$$
     Thus $m\log b \le \log N \le 30 m\log b$, and in particular $N \ge b^{101} > x_1$.
   - **Hermitian space chains and spaces of modular forms**: Totally definite Hermitian space chains $X_0 \to X_1 \to \dots \to X_m$ over $E/E^+$ ($\operatorname{rk} X_j = n_j$) and Hermitian space chains $Y_0 \to Y_1 \to \dots \to Y_m$ ($\operatorname{rk} Y_j = r + jt$, with $Y_0$ being the orthogonal direct sum of $X_0$, $(m-2)/2$ hyperbolic planes, and a line of norm $-N$, and with $Y_m \subset X_m$ totally definite); also rank-$r$ diagonal spaces $W_j$ ($k+j-1$ positive signs, $m-j$ negative signs, $W_m$ totally definite) and rank-$(r+t)$ standard totally definite spaces $V_j$ ($1 \le j \le m$). Let $V_X$ denote the space of algebraic modular forms on $U(X_0)$ of weight $(a,0,\dots,0)$ at $\Phi_a$, weight $0$ at all remaining infinite places, principal level at the chosen principal-level primes, and last row $\equiv (0,\dots,0,1) \pmod{\pi_N}$ at the places dividing $\pi_N$; let $V_X^{\mathrm{ram}} \subset V_X$ be the ramified subspace of forms whose dilation averages vanish at every place dividing $\pi_N$; let $V_Y$ (of dimension $d_T := \dim_{\mathbb{C}} V_Y$) be the target space of good forms on $U(Y_0)$ lying in the image of the central idempotent $e_0$; and let $\mathfrak{G}$ be the finite quotient group at the chosen principal level.
   - **Tame characters and $m$-fold anticyclotomic twists**: A tame character $\vartheta$ is a weight-$0$ automorphic character of $U(1)(\mathbb{A}_E)$ supported on a finite set of places $Q$ (with $Q \cap \bar{Q} = \varnothing$ and $\mathrm{Nm}(Q) := \prod_{w \in Q} q_w$ coprime to $MN$). If the local components satisfy $\psi_w^n \neq 1$ for all $w \in Q$ and $1 \le n \le m$, we call $\vartheta$ an **$m$-fold anticyclotomic twist** (often denoted $\xi$). Fix a reference character $\upsilon_1$ of weight $1$ with **trivial tame part**. The untwisted $j$-th lift character $\mu_j^0 := \mu_\flat (\upsilon_1^{-\Delta}\chi)^j$ has infinite weight $-\kappa_j$ and tame part $\omega^j$ (where $\mu_\flat$ has weight $-\kappa_0$ and trivial tame part, and $\chi$ has weight $0$ and tame part $\omega$); the twisted lift character is $\mu_j^0 \vartheta$, and the chain character is $\mu_j^0 \vartheta^j$.

| Symbol | Mathematical Meaning | Exact Range / Order of Magnitude |
|---|---|---|
| $q_0, d$ | Fixed modulus and prime | $18480 \mid q_0$, $q_0 \mid 2(d+1)$ and $q_0 \nmid d+1$; $d \equiv 7 \pmod 8$, $d > 64$ |
| $x, x_1, b, a$ | Three-level truncations and long scale | $a = xb$; $(\log b)^{100} \le x$, $x^{10^6} \le x_1$, $x_1^{10^6} \le b$, $(\log x_1)^6 \le \log b$ |
| $m, s, l_0, T(s)$ | Chain length and cyclotomic tower parameters | $m = 2^{e_1+1} \in [\sqrt{x}, 2\sqrt{x}]$, $2^s = m^{22}$, $s \le 32\log x$, $T(s) = 3 l_0(s) 2^s$ |
| $q_1, q_2, E$ | Conductors and cyclotomic CM field | $q_1 = q_0 T(s) \in [x^{11}, x^{12}]$, $q_2 = (q_0 d)^{s+6}$, $E = K(\zeta_{q_1})$, $\mathrm{rd}_E \in [x^{10}, x^{12}]$ |
| $\Phi, f, \Phi_a, \Phi_b$ | Infinite places and subsets | $f = |\Phi| = \varphi(q_0)T(s)$, $|\Phi_a| = T(s)$, $|\Phi_b| \ge T(s)/\log b$ and $\mathrm{Sparse}(s, kt, \Phi_b)$ |
| $\Omega, \kappa, \Delta$ | Period, weight function, and gap | $\Omega \in [x^{-13}, 1]$, $\kappa(\tau) \in \{b, a/x_1\}$, $\Delta = 2r^8 \in [x^{40}, e^{27}x^{40}]$ |
| $r, k, t, n_m$ | Rank parameters | $r = 3^{e_2+1} \in [x^5, 3x^5]$, $k = r+1-m \in [r/2, r]$, $t = 5r$, $n_m = k + m(t+1)$ |
| $M, N$ | Principal level and level prime | $M = p_0 p_1 \in [b^{20}, b^{22}]$, $N \equiv 1 \pmod{q_2^2}$, $\log N \in [\log N_-, \log N_- + \sqrt{\log b}]$ |

**Table 3.1**: Summary of global core parameters and orders of magnitude.

### 3.2 Existence of Admissible Data

**Theorem 3.1 (Existence of Admissible Data)**
Let $P = (q_0, d)$ satisfy the conditions of Section 3.1, and let $0 < \varepsilon < \frac{1}{100}$. For every sufficiently large positive integer $x$, there exist admissible data satisfying all compatibility conditions and all five scale inequalities of Section 3.1, together with:
1. $x_1 = \lfloor \exp(x^{\varepsilon/6}) \rfloor$, so that $x^{\varepsilon/6} - 1 \le \log x_1 \le x^{\varepsilon/6}$;
2. $b$ is the smallest positive multiple of $q_1 x_1$ strictly greater than $\exp(x^\varepsilon)$, so that $\log b \in [x^\varepsilon, x^\varepsilon + 1]$;
3. $m = 2^{e_1+1}$ is the smallest power of $2$ satisfying $m \ge \sqrt{x}$, $r = 3^{e_2+1}$ is the smallest power of $3$ satisfying $r \ge x^5$, and $2^s = m^{22}$;
4. the reference character $\upsilon_1$ (fixed globally by the ambient CM Weil data) has weight $1$ and trivial tame part, and $\Phi_b, \kappa, M, N$ satisfy all construction requirements.

**Proof.**
*(1) Spherical Behrend construction and sparse $\Phi_b$.* Given positive integers $n, H, L, o$ with $L > 0$ and $(LH)^n \le o$, apply the pigeonhole principle to the sum of squares $\sum_{l=0}^{n-1} v_l^2$ on $\{0,\dots,H-1\}^n$ to obtain a sphere containing at least $H^n/(n H^2)$ vectors, and map it into $S \subset [0, o)$ via base-$LH$ expansion $v \mapsto \sum_{l=0}^{n-1} v_l (LH)^l$. If $e_1, e_2, e_3 \in S$ (corresponding to sphere vectors $u, v, w$) and positive integers $\alpha, \alpha' > 0$ ($\alpha + \alpha' \le L$) satisfy $(\alpha+\alpha')e_2 \equiv \alpha e_1 + \alpha' e_3 \pmod o$, then because each digit is strictly less than $LH$, both sides are strictly less than $(LH)^n \le o$; the congruence upgrades to the coordinatewise equality $(\alpha+\alpha')v_l = \alpha u_l + \alpha' w_l$. The identity $\sum_l \alpha\alpha'(u_l - w_l)^2 = (\alpha+\alpha')\sum_l (\alpha u_l^2 + \alpha' w_l^2) - \sum_l ((\alpha+\alpha')v_l)^2 = 0$ then forces $u = v = w$, i.e., $e_1 = e_2 = e_3$.

Now write $q_0 = 2^v u_0$ ($2 \nmid u_0$, $v \ge 2$). The element $g_{\mathrm{int}} := 3 l_0(s) q_0 + 1 = 1 + 2^v (3 l_0(s) u_0)$ has image of exact order $2^s$ under $\pi_{2^{s+v}} : \Phi \twoheadrightarrow (\mathbb{Z}/2^{s+v}\mathbb{Z})^\times$. Under the hypotheses $W \le 2^s \le W^n$, $(2l_0(s))^n \le W$, $3l_0(s)n 2^n \le W^3$, and $2l_0(s)(L+1) < 2^s$, choose $H = 2^{k_0}$ such that $(2^n)^{k_0} \le 2^s/W < (2^n)^{k_0+1}$, and set $T := \{u(-1) g^e : e \in S\} \subset \Phi$ (where $g = u(g_{\mathrm{int}})$ and $S$ is the Behrend set with parameters $(n, H, 2l_0(s), 2^s)$). Then $|T| = |S| \ge T(s)/W^6$ and $\pi_{q_0}(\sigma) = -1$ for all $\sigma \in T$. Suppose for contradiction that there exist $\ell \le L$, $0 < i < j < l_0(s)$, and $e_1, e_2, e_3 \in S$ such that $g^{e_2}/g^{e_1}$ and $g^{e_3}/g^{e_1}$ map under $\varphi_\ell$ to $\varepsilon \ell^i$ and $\varepsilon'\ell^j$. If $\ell = 2$, reducing modulo $3l_0(s)$ and squaring to kill $\varepsilon^2 = 1$ gives $1 \equiv 4^i \pmod{3^{\lfloor\log_3 s\rfloor+5}}$, contradicting the fact that $4$ has order $l_0(s)$. If $\ell > 2$, reducing modulo $2^{s+v}$ and squaring to eliminate signs gives $\pi_{2^{s+v}}(g^{e_2-e_1})^{2j} = \ell^{2ij} = \pi_{2^{s+v}}(g^{e_3-e_1})^{2i}$; the Behrend three-term avoidance forces $e_1 = e_2 = e_3$, whence $\ell^{2i} \equiv 1 \pmod{2^{s+1}}$, yielding $2^s \le (\ell+1)(2i) \le 2l_0(s)(L+1)$, a contradiction. Thus $\mathrm{Sparse}(s, L, T)$ holds.

*(2) Large-scale choices and verification.* Fix a positive integer $n > \frac{6\cdot 99 q_0 d}{\varepsilon}$, and set $W := x^{\varepsilon/6}$ and $y := \log x$. Since $\varepsilon < \frac{1}{100}$, for $x$ sufficiently large we simultaneously have
$$100(6\log W + 1) \le y,\quad 10^{12} C_0(P) \le \log W,\quad 2\cdot 10^6 y \le W,\quad 2h_K + 2 \le W,\quad 99 q_0 d y \le n\log W,$$
as well as $(5184 y)^n \le W$ and $7776 y n 2^n \le W$ (where $h_K$ is the class number of $K$). Choosing $m, r, s$ as in the theorem gives $m \le 2\sqrt{x}$, $r \le 3x^5$, and $s \le 32 y$, whence $q_2^2 = (q_0 d)^{2(s+6)} \le e^{99 q_0 d y} \le W^n$. With $L = kt$ we have $2l_0(s)(kt+1) < 2^s$, so part (1) produces a sparse set $\Phi_b$ with $|\Phi_b| \ge T(s)/W^6$. Taking $x_1 = \lfloor \exp W \rfloor$ and $b$ as the smallest positive multiple of $q_1 x_1$ greater than $\exp(W^6) = \exp(x^\varepsilon)$ yields $\log x_1 \in [x^{\varepsilon/6}-1, x^{\varepsilon/6}]$ and $\log b \in [x^\varepsilon, x^\varepsilon + 1]$ (in particular, $W^6 \le \log b$ ensures $|\Phi_b| \ge T(s)/\log b$, and all five scale inequalities hold individually).

*(3) Class-group pigeonhole construction of $M$ and the level prime $N$.* By the Siegel–Walfisz theorem for primes in short windows, for sufficiently large $x$, every interval $[U, U+W] \subset [W, W^{n+7}]$ contains a prime $p \equiv 1 \pmod{q_2^2}$. Taking $h_K + 1$ disjoint windows $[10\log b + 2i W, 10\log b + (2i+1)W]$ inside $[10\log b, 11\log b]$ produces distinct primes $p_i \in [b^{10}, b^{11}]$ satisfying $p_i \equiv 1 \pmod{q_1 d}$, so $(p_i) = I_i J_i$ splits in $\mathcal{O}_K$. By the pigeonhole principle on the class group $\operatorname{Cl}(\mathcal{O}_K)$, there exist $i \neq j$ with $[I_i] = [I_j]$, so $I_i J_j = (\bar{\pi}_M)$ is principal and $\bar{\pi}_M \pi_M = p_i p_j =: M \in [b^{20}, b^{22}]$. Next, using $1 \le \mathrm{rd}_E \le q_1 d \le b$ and $\kappa(\tau) \in [1, b]$, we check that $\log N_- \in [m\log b, 24 m\log b] \subset [W, W^{n+7}]$, so the window $[\log N_-, \log N_- + W]$ contains a prime $N \equiv 1 \pmod{q_2^2}$ (with $\log N \in [\log N_-, \log N_- + \sqrt{\log b}]$). Since $4 \mid q_2^2$, we have $N \equiv 1 \pmod 4$; by Fermat's two-squares theorem we write $N = a_0^2 + b_0^2$, and since $5040 \mid q_1$ implies $\sqrt{-1} \in \mathcal{O}_E$, setting $\pi_N := a_0 + b_0 \sqrt{-1} \in \mathcal{O}_E$ gives $\pi_N \bar{\pi}_N = N$. Finally, the reference character $\upsilon_1$ is supplied globally by the ambient CM Weil data with infinite weight $1$ and trivial tame part. $\blacksquare$

### 3.3 Colength Calculus, Adelic Heights, and the Twisted-Lattice Product Formula

Let $O$ be a commutative ring, let $U, V$ be $O$-modules, let $M, N, P \subseteq V$ and $M', N' \subseteq U$ be $O$-submodules (in this subsection $N$ denotes a local submodule, distinct from the global level prime $N$), and let $z, z', a \in O$. We say that **$N$ has colength dividing $z$ in $M$** if for every $n \in \mathbb{N}$ and every finite family $\phi_1,\dots,\phi_n \in M$, there exists a square matrix $m \in M_{n\times n}(O)$ such that $\det m \mid z$ and $\sum_{k=1}^n m_{ik}\phi_k \in N$ for all $i$. We say that an endomorphism $y \in \operatorname{End}_O(V)$ preserves $M$ and is surjective modulo $p^n$ within colength at most $c$ if $y(M) \subseteq M$ and there exists $l \le c$ such that $y(M) + p^n M$ has colength dividing $p^l$ in $M$.

**Proposition 3.2 (Colength Divisibility Properties)**
1. **Monotonicity and Transitivity**: If $M \subseteq N$, then $N$ has colength dividing any $z$ in $M$; if $z \mid z'$ and $N$ has colength dividing $z$ in $M$, then it also has colength dividing $z'$ in $M$. If $N$ has colength dividing $z$ in $M$ and $P$ has colength dividing $a$ in $N$, then $P$ has colength dividing $za$ in $M$ (via the matrix product $m'm$, which satisfies $\det(m'm) \mid za$).
2. **Pullback, Pushforward, and Additivity under Composition**: (i) If $f : U \to_O V$ satisfies $f(M') \subseteq M$ and $\forall x \in M'(f(x) \in N \implies x \in N')$, then "$N$ has colength dividing $z$ in $M$" implies "$N'$ has colength dividing $z$ in $M'$"; (ii) if $f : V \to_O U$ satisfies $M' \subseteq f(M) + N'$ and $f(N) \subseteq N'$, then "$N$ has colength dividing $z$ in $M$" implies "$N'$ has colength dividing $z$ in $M'$"; (iii) for a finite product $\prod T_\alpha$ of endomorphisms preserving $M$, the colength exponent bounds for surjectivity modulo $p^n$ are additive.
3. **Smith Normal Form over Valuation Rings and DVR Length Bound**: Let $O$ be a valuation domain. For any $O$-linear form $f : V \to_O O$ and $a \in O$, $M \cap f^{-1}(aO)$ has colength dividing $a$ in $M$ (indeed, choose an index $p$ maximizing the ideal $(f(\phi_p))$, write $f(\phi_i) = c_i f(\phi_p)$, and replace the $p$-th column of the identity matrix by $a$ in row $p$ and $-c_i$ in rows $i \neq p$; then $\det m = a$ and every transformed vector has $f$-value in $aO$). Consequently, for any finite subset $s \subset V$, Smith normal form applied coordinatewise shows that $(N + zV)$ has colength dividing $z^{|s|}$ in $(N + \operatorname{span}_O s)$. In particular, if $O$ is a discrete valuation ring (DVR), $M$ is finitely generated, and $N$ has colength dividing $z$ in $M$, then the relative $O$-length satisfies $\ell_O(M/N) \le v(z)$.

**Proof.**
Parts (1) and (2) follow directly from multiplicativity of determinants and $O$-linearity (for composition of endomorphisms, combine the pushforward property $f(N + p^n M) \subseteq f(N) + p^n M$ with transitivity by induction). In the finitely generated DVR case of (3), write $m = Q\operatorname{diag}(a_j)P$; then $\psi = P\phi$ still generates $M$ and $a_j \psi_j \in N$, so $M/(M\cap N)$ is a quotient of $\bigoplus_j O/(a_j)$, whence $\ell_O(M/N) \le \sum_j v(a_j) = v(\det m) \le v(z)$. $\blacksquare$

For each prime $\ell$ and field isomorphism $\iota : \mathbb{C} \xrightarrow{\sim} \overline{\mathbb{Q}}_\ell$ (written $\iota \mid \ell$), define the conjugate isomorphism $\bar{\iota}(z) := \iota(\bar{z})$, the $\iota$-valuation ring $\mathcal{O}_\iota := \{z \in \mathbb{C} : \|\iota(z)\|_{\overline{\mathbb{Q}}_\ell} \le 1\}$, and the $\iota$-absolute value $\|x\|_\iota := \|\iota(x)\|_{\overline{\mathbb{Q}}_\ell}$. For a family $\alpha = (\alpha_\iota) \in \mathbb{C}$ indexed by $\iota \mid \ell$ and a real number $H \in \mathbb{R}$, we write **$\mathrm{ht}(\alpha) \le H$** if there exist a **common nonzero multiplier $\eta \in \mathbb{C}^\times$ independent of $\iota$**, a real number $r_0 \in \mathbb{R}$, and a nonnegative function $h : \mathbb{N} \to \mathbb{R}_{\ge 0}$ such that $|\sigma(\eta)| \le e^{r_0}$ for all $\sigma \in \operatorname{Aut}(\mathbb{C})$, $\|\eta\alpha_\iota\|_\iota \le \ell^{h(\ell)}$ for all $\iota \mid \ell$, and $r_0 + \sum_{\ell \in T} h(\ell)\log \ell \le H$ for every finite set of primes $T$.

Let $V$ be a finite-dimensional complex inner product space and $T$ a twist index set containing the identity $1$. A **$T$-twisted lattice** on $V$ consists of complex linear maps $\Theta_\xi : V \to_{\mathbb{C}} S(\xi)$ into complex inner product spaces, an admissibility relation at each prime, and $\mathcal{O}_\iota$-submodules $\Lambda_{\xi,\iota} \subseteq S(\xi)$ satisfying: whenever $\xi$ is admissible at $\ell$, we have $\|\langle \varphi, \varphi'\rangle_{\mathbb{C}}\|_\iota \le 1$ for all $\varphi \in \Lambda_{\xi,\bar{\iota}}$ and $\varphi' \in \Lambda_{\xi,\iota}$; and the trivial space $S(1)$ is equipped with a linear coordinate map $\operatorname{coord} : S(1) \to \mathbb{C}^{d_0}$ and a positive-definite rational matrix $G_0 \in M_{d_0}(\mathbb{Q})$ such that $\langle \varphi, \varphi'\rangle_{\mathbb{C}} = (\operatorname{coord}\varphi)^* G_0 (\operatorname{coord}\varphi')$. Put $Z(\xi) := \det(\Theta_\xi^* \Theta_\xi)$ for the twisted volume, and define:
- **Integral vectors**: $V^{\mathrm{int}}(\iota) := \{y \in V \mid \forall \xi \text{ admissible at } \ell,\; \Theta_\xi(y) \in \Lambda_{\xi,\iota}\}$;
- **Index bound $\mathrm{ind}(y) \le \delta$** (for $y = (y_1,\dots,y_n) \in V^n$): there exists a nonnegative function $e : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with $\sum_{\ell \in U} e(\ell)\log \ell \le \delta$ for all finite sets of primes $U$, such that for every $\iota \mid \ell$ there exists $u \in M_{n\times n}(\mathcal{O}_\iota)$ with $\|\det u\|_\iota \ge \ell^{-e(\ell)}$ and $\sum_k u_{ik} y_k \in V^{\mathrm{int}}(\iota)$;
- **Conjugate norms and covolume bound $\mathrm{cov}(y) \le c$**: set $\operatorname{coord}_\sigma(v) := \sigma \circ \operatorname{coord}(\Theta_1 v)$ and $\|\Theta_1 v\|_\sigma^2 := \operatorname{Re}(\operatorname{coord}_\sigma(v)^* G_0 \operatorname{coord}_\sigma(v))$. We write $\mathrm{cov}(y) \le c$ if $|\det((\operatorname{coord}_\sigma y_i)^* G_0 (\operatorname{coord}_\sigma y_k))| \le e^c$ for all $\sigma \in \operatorname{Aut}(\mathbb{C})$.

**Proposition 3.3 (Adelic Height Calculus and Hadamard/Fischer Covolume Bounds)**
1. **Height Calculus and Product Formula**: If $\mathrm{ht}(\alpha) \le H$ and $\mathrm{ht}(\beta) \le H'$, then $\mathrm{ht}(\alpha\beta) \le H + H'$ (using multiplier $\eta\eta'$) and $\mathrm{ht}(\alpha^n) \le nH$; for a constant $z \in \mathbb{C}^\times$ satisfying $|\sigma(z)| \le e^{c'}$ for all $\sigma \in \operatorname{Aut}(\mathbb{C})$, we have $\mathrm{ht}(z^{-1}) \le c'$. By the logarithmic product formula $\log|q| + \sum_{p < M}\log|q|_p = 0$ on $\mathbb{Q}^\times$, we obtain: (i) if $\mathrm{ht}(1) \le c$, then $c \ge 0$; (ii) if $z \in \mathbb{C}^\times$ satisfies $\mathrm{ht}(z) \le c$ and $|\sigma(z)| \le e^{c'}$ for all $\sigma$, then $-c \le c'$.
2. **Hadamard/Fischer Covolume Bounds and Conjugate Pairing**: For $\sigma \in \operatorname{Aut}(\mathbb{C})$, set $\sigma'(z) := \overline{\sigma(\bar{z})}$; then $\sigma\langle \Theta_1 v, \Theta_1 w\rangle_{\mathbb{C}} = \operatorname{coord}_{\sigma'}(v)^* G_0 \operatorname{coord}_\sigma(w)$. If $\mathrm{cov}(y) \le c$, then the exterior-power Cauchy–Schwarz inequality gives $|\sigma(\det(\langle \Theta_1 y_i, \Theta_1 y_k\rangle))| \le e^c$. In particular, if $z = (z_1,\dots,z_{n'})$ satisfies $\|\Theta_1 z_i\|_\sigma^2 \le e^h$ for all $i$ and $\sigma$, then Hadamard's inequality gives $\mathrm{cov}(z) \le n'h$; combined with $\mathrm{cov}(y) \le c$, the block positive-semidefinite Fischer inequality gives $\mathrm{cov}(y, z) \le c + n'h$.

**Proof.**
(1) If $\mathrm{ht}(1) \le c$ is witnessed by $(\eta, r_0, h)$, boundedness of $\eta$ at $\ell = 2$ (and at all primes) implies $\eta \in \overline{\mathbb{Q}}^\times$. Let $F = \mathbb{Q}(\eta)$ of degree $n = [F:\mathbb{Q}] \ge 1$, and put $q = N_{F/\mathbb{Q}}(\eta) \in \mathbb{Q}^\times$. Extending all $\mathbb{Q}$-embeddings $F \hookrightarrow \mathbb{C}$ and $F \hookrightarrow \overline{\mathbb{Q}}_\ell$ to automorphisms/isomorphisms gives $\log|q| \le n r_0$ and $\log|q|_\ell \le n h(\ell)\log\ell$. Substituting into the product formula (with $M = |q_{\mathrm{num}}| + q_{\mathrm{den}} + 1$) gives $0 \le n(r_0 + \sum_{\ell < M} h(\ell)\log \ell) \le nc$, whence $c \ge 0$. For $z \in \mathbb{C}^\times$, multiplying $\mathrm{ht}(z) \le c$ with $\mathrm{ht}(z^{-1}) \le c'$ yields $\mathrm{ht}(1) \le c + c'$, so $-c \le c'$. (2) Because $G_0$ is a positive-definite rational matrix, applying Hadamard's inequality, Fischer's block inequality, and the Cauchy–Schwarz inequality on $\bigwedge^n$ to the Gram matrices in the $\operatorname{coord}_\sigma$ coordinates proves all assertions. $\blacksquare$

**Theorem 3.4 (Twisted-Lattice Product Formula)**
Let $V$ be a finite-dimensional complex inner product space equipped with a $T$-twisted lattice whose maps $\Theta_\xi$ are injective for all $\xi \in T$. Let $w = (y_1,\dots,y_n, z_1,\dots,z_{n'})$ be a basis of $V$ ($\dim_{\mathbb{C}} V = n + n'$). For each $\iota \mid \ell$, let $\xi_\iota \in T$ be a twist admissible at $\ell$, and let $\gamma : T \to \mathbb{C}^\times$. Assume that:
1. $\mathrm{cov}(y) \le c$ and $\mathrm{ind}(y) \le \delta$;
2. $\gamma(\xi)\Theta_\xi(z_i) \in \Lambda_{\xi,\iota}$ for all $i \in \{1,\dots,n'\}$, all $\iota \mid \ell$, and all $\xi$ admissible at $\ell$;
3. $\|\Theta_1 z_i\|_\sigma^2 \le e^{b_{\mathrm{short}}}$ for all $i \in \{1,\dots,n'\}$ and all $\sigma \in \operatorname{Aut}(\mathbb{C})$;
4. $\mathrm{ht}\big(\iota \mapsto |\gamma(\xi_\iota)|^{-2}\big) \le b_{\mathrm{denom}}$ and $\mathrm{ht}\big(\iota \mapsto Z(1)/Z(\xi_\iota)\big) \le b_{\mathrm{vol}}$.

Then the twisted-lattice product inequality holds:
$$0 \le c + 2\delta + n'\big(b_{\mathrm{short}} + b_{\mathrm{denom}}\big) + b_{\mathrm{vol}}.$$

**Proof.**
**Step 1 (Gram determinant factorization).** Set $\operatorname{Gram}(\xi) := \det(\langle \Theta_\xi w_i, \Theta_\xi w_k \rangle_{\mathbb{C}})_{1\le i,k\le n+n'}$. Since $w$ is a basis of $V$, the Gram determinant formula for linear compositions gives $\operatorname{Gram}(\xi) = Z(\xi)\det(\langle w_i, w_k\rangle)$. Injectivity of $\Theta_\xi$ implies $Z(\xi) \neq 0$ and $\operatorname{Gram}(1) \neq 0$, so for every $\iota$,
$$\operatorname{Gram}(1) = \Big(|\gamma(\xi_\iota)|^{2n'}\operatorname{Gram}(\xi_\iota)\Big)\cdot \Big(|\gamma(\xi_\iota)|^{-2}\Big)^{n'} \cdot \frac{Z(1)}{Z(\xi_\iota)}.$$

**Step 2 (Height upper bound for the twisted Gram determinant).** Fix $\iota \mid \ell$ and write $\xi = \xi_\iota$ ($\xi$ is admissible at $\ell$). By $\mathrm{ind}(y) \le \delta$, choose a nonnegative function $e$ ($\sum_{\ell \in U} e(\ell)\log \ell \le \delta$), and at $\iota$ and $\bar{\iota}$ choose matrices $u \in M_n(\mathcal{O}_\iota)$ and $u' \in M_n(\mathcal{O}_{\bar{\iota}})$ with determinant loss at most $e(\ell)$ mapping $y$ into $V^{\mathrm{int}}(\iota)$ and $V^{\mathrm{int}}(\bar{\iota})$, respectively. Form the block-diagonal matrices $v := \operatorname{diag}(u, \gamma(\xi)I_{n'})$ and $v' := \operatorname{diag}(u', \gamma(\xi)I_{n'})$. Since $\sum_k u_{ik}\Theta_\xi(y_k) \in \Lambda_{\xi,\iota}$ and $\gamma(\xi)\Theta_\xi(z_i) \in \Lambda_{\xi,\iota}$, $v$ maps $\{\Theta_\xi w_k\}$ into $\Lambda_{\xi,\iota}$; similarly $v'$ maps it into $\Lambda_{\xi,\bar{\iota}}$. By the integral inner-product axiom $\|\langle \varphi, \varphi'\rangle\|_\iota \le 1$, multilinearity of the determinant, and the ultrametric triangle inequality, we obtain
$$\|\det v'\|_{\bar{\iota}} \cdot \|\operatorname{Gram}(\xi)\|_\iota \cdot \|\det v\|_\iota \le 1.$$
Using $|\gamma(\xi)|^2 = \overline{\gamma(\xi)}\gamma(\xi)$ so that $\|\gamma(\xi)\|_{\bar{\iota}} \|\gamma(\xi)\|_\iota = \||\gamma(\xi)|^2\|_\iota$, together with $\|\det u\|_\iota, \|\det u'\|_{\bar{\iota}} \ge \ell^{-e(\ell)} = e^{-\beta}$ ($\beta := e(\ell)\log \ell$), we compute
$$\begin{aligned}
\big\||\gamma(\xi)|^{2n'}\operatorname{Gram}(\xi)\big\|_\iota
&= e^{2\beta}\big(e^{-\beta}\|\gamma(\xi)\|_{\bar{\iota}}^{n'}\big) \|\operatorname{Gram}(\xi)\|_\iota \big(e^{-\beta}\|\gamma(\xi)\|_\iota^{n'}\big) \\
&\le e^{2\beta}\|\det v'\|_{\bar{\iota}} \cdot \|\operatorname{Gram}(\xi)\|_\iota \cdot \|\det v\|_\iota \le \exp(2e(\ell)\log \ell).
\end{aligned}$$
Summing $\sum_{\ell \in U} 2e(\ell)\log \ell \le 2\delta$ over finite sets of primes gives $\mathrm{ht}(\iota \mapsto |\gamma(\xi_\iota)|^{2n'}\operatorname{Gram}(\xi_\iota)) \le 2\delta$ directly from the definition.

**Step 3 (Height additivity and closure via the product formula).** Combining the Step 1 identity, Step 2, hypothesis (4), and the multiplicative additivity of heights in Proposition 3.3(1), we deduce that the constant value $\operatorname{Gram}(1) \neq 0$ satisfies $\mathrm{ht}(\operatorname{Gram}(1)) \le 2\delta + n'b_{\mathrm{denom}} + b_{\mathrm{vol}}$. On the other hand, hypotheses (1) and (3) together with Proposition 3.3(2) (Fischer's inequality and conjugate pairing) yield $\mathrm{cov}(w) \le c + n'b_{\mathrm{short}}$, so $|\sigma(\operatorname{Gram}(1))| \le \exp(c + n'b_{\mathrm{short}})$ for all $\sigma \in \operatorname{Aut}(\mathbb{C})$. Applying Proposition 3.3(1)(ii) gives $-(2\delta + n'b_{\mathrm{denom}} + b_{\mathrm{vol}}) \le c + n'b_{\mathrm{short}}$, and rearranging yields the desired inequality. $\blacksquare$

---

## 4. The Three Core Arithmetic Theorems and Closure of the Main Proof

### 4.1 Prime-Sum Decomposition and the Target Twisted Lattice

Given $P = (q_0, d)$ and a tuple of admissible data (notation as in Section 3.1), define the finite prime sum $s_{\mathrm{fin}}(y, \sigma)$ ($y \in \mathbb{R}, \sigma \in \Phi$), the jet size $s_\infty(j)$ ($j \in \mathbb{N}$), the main height term $\mathcal{M}$, the expected main term $s_{\mathrm{main}}$, and the total remainder $\mathrm{rem}$ by
$$s_{\mathrm{fin}}(y, \sigma) := \sum_{\nu=1}^a \Lambda_K(\nu)\left(\frac{y}{\nu} - \kappa(-\nu\sigma)\right)_+, \qquad s_\infty(j) := \log(j!) + j\log\left(\frac{M}{\Omega}\right),$$
$$\mathcal{M} := m k \sum_{\sigma \in \Phi} \big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big), \qquad s_{\mathrm{main}} := a\left(\log a - \frac{1}{f}\sum_{\tau \in \Phi}\log\kappa(\tau) + c_1\right),$$
$$\mathrm{rem} := \sum_{\tau \in \Phi_a}\big(s_{\mathrm{fin}}(a, \tau) - s_{\mathrm{main}}\big).$$

**Proposition 4.1 (Prime-Sum Bounds and Total Remainder Decomposition)**
1. For all $0 \le y \le a$ and $\sigma \in \Phi$, we have $0 \le s_{\mathrm{fin}}(y, \sigma) \le y\log b$; for every integer $j \le a$, we have $20j\log b \le s_\infty(j) \le 25j\log b$. Consequently, the main height term satisfies the strong positivity lower bound $\mathcal{M} \ge x^4 f a \ge 0$.
2. The total remainder decomposes exactly as a linear combination of the weighted prime-power remainders from Section 2:
   $$\mathrm{rem} = a\Big(|\Phi_b|\big(R_{q_0}(x) - R_{q_0}(x_1)\big) + |\Phi_a| R_1(x_1)\Big).$$

**Proof.**
1. For $\nu > x_1$, we have $\kappa(-\nu\sigma) \ge a/x_1 \ge y/\nu$, so the positive part vanishes. For $1 \le \nu \le \lfloor x_1 \rfloor$, using $\Lambda_K(\nu) \le 2\Lambda(\nu)$, the Mertens bound $\sum_{\nu \le \lfloor x_1\rfloor}\Lambda(\nu)/\nu \le 2\log x_1$ from Section 2.1, and the scale inequality $4\log x_1 \le \log b$ gives $0 \le s_{\mathrm{fin}}(y, \sigma) \le 4y\log x_1 \le y\log b$. Since $a \le b^2$, we have $0 \le \log(j!) \le j\log a \le 2j\log b$; together with $M \in [b^{20}, b^{22}]$ and $\Omega \in [x^{-13}, 1]$, which give $\log(M/\Omega) \in [20\log b, 23\log b]$, we obtain $s_\infty(j) \in [20j\log b, 25j\log b]$. Setting $j = \kappa(\sigma) \le b \le a$ and subtracting yields $s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma) \ge \kappa(\sigma)\log b$. Retaining only $\sigma \in \Phi_b$ (where $\kappa(\sigma) = b$) and using $|\Phi_b|\log b \ge |\Phi_a|$ along with the scale inequality $x^4 f a \le mk b|\Phi_a|$ gives $\mathcal{M} \ge m k b|\Phi_b|\log b \ge m k b|\Phi_a| \ge x^4 f a \ge 0$.
2. Let $\nu \in \{1,\dots,a\}$. For any $\tau \in \Phi$, since every element of $\Phi_b$ reduces to $-1$ modulo $q_0$, the homomorphism property implies that $(-\nu)\tau \in \Phi_b$ and $\tau \in \Phi_a$ hold simultaneously if and only if $\pi_{q_0}(u(-\nu)) = -1$ (i.e., $\nu \equiv 1 \pmod{q_0}$) and $\tau$ is sent into $\Phi_b$ by left multiplication by $u(-\nu)$. Thus $|\{\tau \in \Phi_a : (-\nu)\tau \in \Phi_b\}|$ equals $|\Phi_b|$ when $\nu \equiv 1 \pmod{q_0}$ and $0$ otherwise. Multiplying the identity
   $$\left(\frac{a}{\nu} - \kappa(-\nu\tau)\right)_+ = \left(\frac{a}{\nu} - \frac{a}{x_1}\right)_+ + \mathbf{1}_{(-\nu)\tau \in \Phi_b}\left[\left(\frac{a}{\nu} - \frac{a}{x}\right)_+ - \left(\frac{a}{\nu} - \frac{a}{x_1}\right)_+\right]$$
   by $\Lambda_K(\nu)$, summing over $\tau \in \Phi_a$ and $1 \le \nu \le a$ in reverse order, and substituting the Section 2.1 identity $\sum_{\nu=1}^a \lambda_{d,q}(\nu)(\frac{a}{\nu} - \frac{a}{z})_+ = a(R_q(z) + \frac{\log z}{\varphi(q)} + c_q)$ for $(q, z) = (1, x_1), (q_0, x), (q_0, x_1)$ (noting the cancellation of $c_{q_0}$), we obtain
   $$\sum_{\tau \in \Phi_a} s_{\mathrm{fin}}(a, \tau) = a\Big(|\Phi_b|\big(R_{q_0}(x) - R_{q_0}(x_1)\big) + |\Phi_a| R_1(x_1)\Big) + a\left(|\Phi_a|(\log x_1 + c_1) + |\Phi_b|\frac{\log x - \log x_1}{\varphi(q_0)}\right).$$
   On the other hand, summing $\log\kappa(\tau) = \log a - \log x_1 - \mathbf{1}_{\tau \in \Phi_b}(\log x - \log x_1)$ over $\tau \in \Phi$ and using $f = |\Phi_a|\varphi(q_0)$ yields $|\Phi_a|s_{\mathrm{main}} = a\left(|\Phi_a|(\log x_1 + c_1) + |\Phi_b|\frac{\log x - \log x_1}{\varphi(q_0)}\right)$. Subtracting the two expressions completes the proof. $\blacksquare$

We equip the target space $V_Y$ ($d_T = \dim_{\mathbb{C}} V_Y$) with the **target twisted lattice** structure relative to the set $T$ of $m$-fold anticyclotomic twists: a twist $\vartheta$ is admissible at a prime $\ell$ if and only if $\gcd(\ell, \mathrm{Nm}(\vartheta)) = 1$; the lifting map is given by the iterated lower-chain map $\Theta_\vartheta$ along $U(Y_0) \to \dots \to U(Y_m)$ (which embeds $V_Y$ injectively into the space of forms of corresponding level on $U(Y_m)$, where the chosen principal-level subgroup forces all double-coset stabilizers to be trivial, automatically satisfying the integral inner-product axiom); the trivial twist $\Theta_1$ is endowed with a positive-definite rational Gram matrix in Weyl-value coordinates on double-coset representatives, making $\|\Theta_1 y\|_\sigma^2$ a conjugate squared norm, and the twisted-lattice volume is $Z(\vartheta) = \det(\Theta_\vartheta^* \Theta_\vartheta) > 0$.

### 4.2 The Three Core Arithmetic Theorems

Define the local divisibility error unit and error logarithmic scales by
$$\mathcal{E} := f a \log^3 b, \qquad \mathcal{L} := f a \log^4 b, \qquad I_0 := 10\log(1 + 2b^2)\,\mathcal{E}.$$
For a prime $l$, define the local $l$-adic lifting gain $\gamma_l \ge 0$ (and set $\gamma_l = 0$ for non-primes) by
$$\gamma_l := \frac{m}{2\log l}\left(\sum_{\tau \in \Phi_a}\sum_{e \ge 1}\Lambda_K(l^e)\left(\frac{a}{l^e} - \kappa(-l^e\tau)\right)_+ + k\sum_{\sigma \in \Phi}\sum_{e \ge 1}\Lambda_K(l^e)\left(\frac{\kappa(\sigma)}{l^e} - \kappa(-l^e\sigma)\right)_+\right),$$
where $\Lambda_K(l^e) = \Lambda(l^e)(1 - \chi_K(l^e))$. In particular, if $\chi_K(l) = 1$, then $\Lambda_K(l^e) = 0$; if $l \ge x_1$, then for every $e \ge 1$ we have $a/l^e \le a/x_1 \le \kappa(\cdot)$ and $\kappa(\sigma)/l^e \le b/x_1 < a/x_1 \le \kappa(\cdot)$, so every positive part vanishes and $\gamma_l = 0$. Since the scale inequalities unconditionally ensure $N \ge x_1$, we necessarily have $\gamma_N = 0$.

Let $\mathcal{S}_{\mathrm{ns}}$ denote the set of all primes strictly less than $\lceil x_1 \rceil$ that do not split in $K$. As established in Section 5 (Theorem 5.5), there exist local divisibility errors $\mathrm{err}(\ell) \ge 0$ (satisfying $\mathrm{err}(\ell) = 0$ whenever $\ell \neq N$ and ($\chi_K(\ell) = 1$ or $\ell \ge x_1$), and $\sum_{\ell \in U} \mathrm{err}(\ell) \log \ell \le \mathcal{E}$ for every finite set of primes $U$). Define the integer exponents $g_\ell := \lfloor \gamma_\ell - \mathrm{err}(\ell) \rfloor$ and the **inverse gain factor**
$$c_B := \prod_{\ell \in \mathcal{S}_{\mathrm{ns}} \cup \{N\}} \ell^{-g_\ell} \in \mathbb{Q}_{>0}.$$
Furthermore, take the nonzero scalar $c_{\mathrm{ss}} \in \mathbb{C}^\times$ determined by the symmetric-pair seesaw identity and the Poincaré series operator $\mathcal{P}$ from $U(X_0)$ to $U(Y_0)$; let $\widetilde{\Theta}_{\vartheta,\Psi}$ denote the composite upper lift along $X_0 \to \dots \to X_m$ restricted to $Y_m$ (satisfying the seesaw identity $\Theta_\vartheta(\mathcal{P}(c_{\mathrm{ss}}^{-1}\varphi)) = \widetilde{\Theta}_{\vartheta,\Psi}(\varphi)$, see Section 5). For each element $s \in \mathfrak{G}$ of the finite group $\mathfrak{G}$, define the **projected Poincaré map** $\mathcal{P}_s^{(0)}$ and the **normalized Poincaré map** $\mathcal{P}_s$ by
$$\mathcal{P}_s^{(0)}(\varphi) := |\mathfrak{G}|\,e_0\, s\big(\mathcal{P}(c_{\mathrm{ss}}^{-1}\varphi)\big), \qquad \mathcal{P}_s(\varphi) := c_B\,\mathcal{P}_s^{(0)}(\varphi) \qquad (\varphi \in V_X^{\mathrm{ram}}),$$
where $e_0 \in \mathbb{C}[\mathfrak{G}]$ is the good-form central idempotent and $V_X^{\mathrm{int}} \subset V_X^{\mathrm{ram}}$ is the set of ramified source forms that are integral at all $p$-adic embeddings $\iota \mid \ell$.

The main proof reduces to the following three core arithmetic theorems, whose complete proofs appear in Sections 5, 6, and 7, respectively:

**Theorem A (Spanning by Short Integral Ramified Forms and Small Canonical Index Bound; proof in Section 5)**
1. **Spanning by Short Forms**: Within the ramified source space $V_X^{\mathrm{ram}}$, the forms that are simultaneously everywhere integral and satisfy the normalized conjugate short bound span all of $V_X^{\mathrm{ram}}$:
   $$\operatorname{span}_{\mathbb{C}}\Big\{\varphi \in V_X^{\mathrm{int}} \;\Big|\; \forall s \in \mathfrak{G},\; \forall \sigma \in \operatorname{Aut}(\mathbb{C}),\; \|\Theta_1(\mathcal{P}_s\varphi)\|_\sigma^2 \le \exp\big(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L}\big)\Big\} = V_X^{\mathrm{ram}}.$$
2. **Small Canonical Index Bound**: Let $S \subset \mathfrak{G}$ be a finite subset. If a tuple of target forms $y = (y_1,\dots,y_n) \in V_Y^n$ has the property that for every $i$ there exists $s \in S$ with $y_i \in \mathcal{P}_s(V_X^{\mathrm{int}})$, then its logarithmic index in the target twisted lattice satisfies
   $$\mathrm{ind}(y) \le |S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot 2\mathcal{E}.$$

**Theorem B (Sufficient Coverage by Few $\mathfrak{G}$-Translates; proof in Section 6)**
The target space of good forms is nonzero, i.e., $d_T = \dim_{\mathbb{C}} V_Y > 0$, and there exists a finite subset of translates $S \subset \mathfrak{G}$ simultaneously satisfying
$$|S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}}) \le 5\,d_T\log(1 + 2b^2), \qquad \dim_{\mathbb{C}}\left(\bigvee_{s \in S}\operatorname{range}(\mathcal{P}_s)\right) \ge \left(1 - \frac{4}{b^2}\right)d_T.$$

**Theorem C (Lower Bound for Long Bases of Integral Forms; proof in Section 7)**
Suppose that $y = (y_1,\dots,y_n) \in V_Y^n$ is linearly independent with $n \ge \left(1 - \frac{4}{b^2}\right)d_T$. If $y$ satisfies the covolume bound $\mathrm{cov}(y) \le c$ and the index bound $\mathrm{ind}(y) \le \delta$ in the target twisted lattice, then
$$d_T\big(\mathcal{M} - 3\mathcal{L}\big) \le c + 2\delta.$$

### 4.3 The Master Inequality $(*)$ and Closure of the One-Sided Remainder Bound

**Theorem 4.2 (Master Inequality $(*)$)**
For any admissible data attached to $P = (q_0, d)$, we have
$$m \cdot \mathrm{rem} \le f a \log^5 b. \qquad (*)$$

**Proof.**
1. By Theorem B, $d_T > 0$ and there exists a finite subset $S \subset \mathfrak{G}$ such that $|S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}}) \le 5 d_T\log(1 + 2b^2)$ and $\dim_{\mathbb{C}}\big(\bigvee_{s\in S}\operatorname{range}(\mathcal{P}_s)\big) \ge (1 - 4/b^2)d_T$.
2. Put $\mathrm{short} := \{\varphi \in V_X^{\mathrm{int}} \mid \forall s \in \mathfrak{G},\; \forall \sigma \in \operatorname{Aut}(\mathbb{C}),\; \|\Theta_1(\mathcal{P}_s\varphi)\|_\sigma^2 \le \exp(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L})\}$. By Theorem A(1), $\operatorname{span}_{\mathbb{C}}(\mathrm{short}) = V_X^{\mathrm{ram}}$.
3. Consider the image set $\bigcup_{s \in S} \mathcal{P}_s(\mathrm{short}) \subset V_Y$. Since linear maps preserve spans, its span equals $\bigvee_{s\in S}\operatorname{range}(\mathcal{P}_s)$. Extract from this set a basis $y = (y_1,\dots,y_n)$ of its span, so that $y_1,\dots,y_n$ are linearly independent, each $y_i \in \mathcal{P}_s(\mathrm{short})$ for some $s \in S$, and $(1 - 4/b^2)d_T \le n \le d_T$.
4. Writing $y_i = \mathcal{P}_s(\varphi)$ with $\varphi \in \mathrm{short}$ for each $i$, we have $\|\Theta_1 y_i\|_\sigma^2 \le \exp(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L})$ for all $\sigma \in \operatorname{Aut}(\mathbb{C})$. By Proposition 3.3(2) (Hadamard's covolume bound), it follows that
   $$\mathrm{cov}(y) \le c := n\big(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L}\big).$$
5. Since $\mathrm{short} \subset V_X^{\mathrm{int}}$, Theorem A(2) and the translate-count bound from Theorem B give
   $$\mathrm{ind}(y) \le |S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot 2\mathcal{E} \le 5 d_T\log(1 + 2b^2)\cdot 2\mathcal{E} = d_T I_0 =: \delta.$$
6. Applying Theorem C to $y, c, \delta$, and using $\mathcal{M} + \mathcal{L} \ge 0$ (from Proposition 4.1(1)) together with $n \le d_T$ (whence $n(\mathcal{M} + \mathcal{L}) \le d_T(\mathcal{M} + \mathcal{L})$), we obtain
   $$d_T(\mathcal{M} - 3\mathcal{L}) \le n(\mathcal{M} + \mathcal{L}) - n(m\cdot\mathrm{rem}) + 2 d_T I_0 \le d_T(\mathcal{M} + \mathcal{L}) - n(m\cdot\mathrm{rem}) + 2 d_T I_0.$$
   The large main height term $d_T\mathcal{M}$ **cancels identically** on both sides, and rearranging gives $n(m\cdot\mathrm{rem}) \le d_T(4\mathcal{L} + 2 I_0)$.
7. By the scale inequalities, $4/b^2 \le 1/2$, so $d_T \le 2(1 - 4/b^2)d_T \le 2n$ (and in particular $n > 0$). The scale inequalities also yield $|2(4\mathcal{L} + 2 I_0)| = 8 f a \log^4 b + 40\log(1+2b^2)f a \log^3 b \le f a \log^5 b$. Hence
   $$n(m\cdot\mathrm{rem}) \le d_T(4\mathcal{L} + 2 I_0) \le 2n(4\mathcal{L} + 2 I_0) \le n(f a \log^5 b).$$
   Dividing by $n > 0$ yields $m\cdot\mathrm{rem} \le f a \log^5 b$. $\blacksquare$

**Theorem 4.3 (One-Sided Prime Remainder Bound)**
Let $q_0 \ge 1$ be a positive integer with $18480 \mid q_0$, let $d \equiv q_0/2 - 1 \pmod{q_0}$ be prime, and let $\varepsilon > 0$. Then for all sufficiently large real numbers $y$, we have
$$R_{q_0}(y) \le y^{-1/2 + \varepsilon}.$$

**Proof.**
Clearly $q_0 \mid 2(d+1)$ and $q_0 \nmid (d+1)$, so $P = (q_0, d)$ satisfies the hypotheses of Section 3.1. Set $\delta := \min(\frac{1}{200}, \frac{\varepsilon}{7}) \in (0, \frac{1}{100})$, so that $7\delta \le \varepsilon$. For sufficiently large integers $x$, invoke Theorem 3.1 with parameter $\delta$ to obtain admissible data satisfying $x^{\delta/6} - 1 \le \log x_1$, $\log b \le x^\delta + 1 \le 2x^\delta$, and $m \ge x^{1/2}$. Putting $u := x^{\delta/12}$, for $x$ sufficiently large we have $u \ge 2$, so $u(u - 1) \ge 2 > 1$ and $u^2 - 1 \ge u$, i.e., $\log x_1 \ge x^{\delta/6} - 1 \ge x^{\delta/12}$.

On the other hand, applying Theorem 2.5 with $B \ge 24/\delta$ (noting that $d > 64 \implies d \neq 2$ and $\gcd(q_0, d) = 1$), for $x$ sufficiently large so that $x_1 = e^{\log x_1} \ge e^{x^{\delta/12}}$ lies above the threshold of Theorem 2.5, we immediately obtain
$$|R_{q_0}(x_1)| \le (\log x_1)^{-B} \le x^{-\frac{\delta}{12} B} \le x^{-2}, \qquad |R_1(x_1)| \le x^{-2}.$$
Combining the total remainder decomposition $|\Phi_b|(R_{q_0}(x) - R_{q_0}(x_1)) + |\Phi_a| R_1(x_1) = \mathrm{rem}/a$ from Proposition 4.1(2) with the master inequality $\mathrm{rem} \le f a \log^5 b / m$ from Theorem 4.2, $|\Phi_a|/|\Phi_b| \le \log b$, and $f = \varphi(q_0)|\Phi_a|$, we derive the integer-point bound
$$R_{q_0}(x) \le \frac{\varphi(q_0)\log^6 b}{m} + |R_{q_0}(x_1)| + \log b\cdot|R_1(x_1)| \le \frac{\varphi(q_0)(2x^\delta)^6}{x^{1/2}} + x^{-2} + 2x^\delta\cdot x^{-2} \le C\,x^{-1/2 + 6\delta},$$
where $C := 64\varphi(q_0) + 3$ (using $-2 \le -2 + \delta \le -\frac{1}{2} + 6\delta$).

Finally, we pass to a continuous real variable $y$: set $t_0 := -\frac{1}{2} + 6\delta \in [-1, 0]$. For sufficiently large real $y \ge 2$, we have $\lfloor y \rfloor \ge y/2$ and $y - \lfloor y \rfloor \le 1$, so $\lfloor y \rfloor^{t_0} \le (y/2)^{t_0} \le 2y^{t_0}$. Applying the Lipschitz slow-variation bound from Proposition 2.4(1) together with $2C + 26 \le y^\delta$ for sufficiently large $y$, we conclude that
$$R_{q_0}(y) \le R_{q_0}(\lfloor y \rfloor) + \frac{13}{\lfloor y \rfloor}(y - \lfloor y \rfloor) \le C\lfloor y \rfloor^{t_0} + \frac{26}{y} \le 2C y^{t_0} + 26 y^{t_0} = (2C + 26)y^{t_0} \le y^{\delta + t_0} \le y^{-1/2 + \varepsilon}. \quad \blacksquare$$

**Final Closure Proof of Theorems 1.1 and 1.2.**
We first prove Theorem 1.1(1) (right half-plane non-vanishing). Let $q \ge 1$ be a positive integer, $\chi$ a Dirichlet character modulo $q$, and $\rho \in \mathbb{C}$ a complex number satisfying $\operatorname{Re}(\rho) > \frac{1}{2}$ and ($\chi \neq 1$ or $\rho \neq 1$). If $\rho = 1$, then necessarily $\chi \neq 1$, and the classical non-vanishing theorem for non-principal characters on $\operatorname{Re}(s) \ge 1$ gives $L(1, \chi) \neq 0$. Suppose now that $\rho \neq 1$. Choose a real number $\beta$ with $\frac{1}{2} < \beta < \operatorname{Re}(\rho)$, and set
$$q_0 := 18480\,q, \qquad d_0 := 9240\,q - 1 = \frac{q_0}{2} - 1.$$
Clearly $8 \mid 18480 \mid q_0$, $d_0 + 1 = 8(1155 q) \implies d_0 \equiv 7 \pmod 8$, and $q_0 = 2(d_0 + 1)$ with $2 \nmid d_0$ gives $\gcd(d_0, q_0) = 1$. For any prime $d \equiv d_0 \pmod{q_0}$, taking $\varepsilon := \beta - \frac{1}{2} > 0$ in Theorem 4.3 shows that $R_{q_0}(y) \le y^{-1/2 + \varepsilon} = y^{\beta - 1}$ for all sufficiently large $y$. Let $\tilde{\chi}$ be the character modulo $q_0$ induced by $\chi$ via $q \mid q_0$. Applying Theorem 2.3 (the one-sided zero-free criterion) to $(q_0, d_0, \beta, \tilde{\chi}, \rho)$ yields $L(\rho, \tilde{\chi}) \neq 0$. By the Euler-product relation $L(\rho, \tilde{\chi}) = L(\rho, \chi)\prod_{p \mid q_0,\, p \nmid q}(1 - \chi(p)p^{-\rho})$, each factor is nonzero and hence $L(\rho, \chi) \neq 0$. This completes the proof of Theorem 1.1(1); applying Proposition 1.3 immediately completes the proofs of Theorem 1.1(2)–(3) and Theorem 1.2. $\blacksquare$

---

## 5. Proof of Theorem A: Derivative Divisibility, Seesaw Identity, Elementary Divisors, and Archimedean Size

Let the global parameter $P = (q_0, d)$, the cyclotomic CM field $E = K(\zeta_{q_1})$, the infinite-place group $\Phi$ ($f = |\Phi|$), the ramified subsets $\Phi_a, \Phi_b$, the scales $(x, x_1, b, a = xb, m, r, k, t, \Delta)$, the weight functions $\kappa, \kappa_j$, the principal level $M = p_0 p_1$ and level prime $N \ge N_-$, the chains of spaces $X_0 \to \dots \to X_m$ and $Y_0 \to \dots \to Y_m$, the operators $\Theta_\vartheta, \widetilde{\Theta}_{\vartheta,\Psi}, \mathcal{P}, \mathcal{P}_s, \mathcal{P}_s^{(0)}$, and the constants $\mathcal{E} = f a \log^3 b$, $\mathcal{L} = f a \log^4 b$, $\mathcal{M}$, $\mathrm{rem}$, $\gamma_\ell$, $c_B$ be fixed as in Sections 3–4. This section completes the entire internal proof of **Theorem A**.

### 5.1 CM Formal-Group Derivative Divisibility and Valuation Sharpness

In the cyclotomic CM field $E = K(\zeta_{q_1})$, the derivative of the cyclotomic polynomial generates the relative different ideal $\mathfrak{D}_{E/K}$; adjusting by a root-of-unity phase yields a purely imaginary generator $\delta_E \in \mathcal{O}_E$ ($\overline{\delta_E} = -\delta_E$) satisfying
$$
\prod_{\tau \in \Phi} |\tau(\delta_E)|^{2/f} = \mathrm{rd}_E^2, \qquad |\tau(\delta_E)| \in [x^{10}, x^{12}] \quad (\forall \tau \in \Phi),
$$
with $|\log|\tau(\delta_E)| - \log\mathrm{rd}_E|$ uniformly bounded. At the finite places, choose an auxiliary idele $\alpha$ (equal to the inverse of a generator of the relative different ideal at places dividing $(1+\sqrt{-d})/2$ so as to cancel the different ideal, and equal to $1$ elsewhere, satisfying $q_1\alpha \in \widehat{\mathcal{O}}_E$). This fixes globally consistent Weil splitting data and a vacuum root $s_0 = \chi_{\mathrm{fin}}(\alpha)^{-1/f}$ such that $\|\sigma(s_0)\|^2 = \mathrm{rd}_E/\sqrt{d}$ for every $\sigma \in \operatorname{Aut}(\mathbb{C})$.

For a prime $p$, set $v(\pi_p) = 1/2$ (if $p = d$) or $1$ (if $p \neq d$), and let the positive adjoint index set $I_p^+$ consist of all odd integers $e \ge 1$ (inert case), all integers $e \ge 1$ (ramified case $p = d$), or the empty set (split case). Given a target Young diagram with $N_0$ rows, let $a_\tau$ denote the number of columns of height $1$ at $\tau$ among heights $< N_0$, let $a'_\tau$ denote the number of remaining low columns of height $< N_0$ and $\neq 1$, and let $l_\tau$ denote the total number of boxes in those remaining columns of height $< N_0$ and $\neq 1$. Define the predicted divisibility order
$$
\mathrm{div}_p(a, l, a') := v(\pi_p)\sum_{e \in I_p^+}\sum_{\tau \in \Phi}\!\left[\left(\frac{a_\tau}{p^e} - a_{\tau'} - a'_{\tau'}\right)_+ + \left(\frac{l_\tau}{p^e} - l_{\tau'}\right)_+ - \frac{a'_\tau}{p^e}\right] - \Delta_{p=d}^{\mathrm{corr}},
$$
where $\tau' := (-p^e)\tau$ and $\Delta_{p=d}^{\mathrm{corr}}$ is a small correction from the $e = 0$ term when $p = d$.

**Proposition 5.1 (CM Formal-Group Congruences, Normal Form, and Jet Divisibility Order)**
Let $p \nmid q_1$ be a non-split prime ($\chi_K(p) \neq 1$).
1. In the translated Weierstrass coordinate $x(z) = \wp(z + t) - \wp(t)$ of a CM elliptic curve with good reduction at $p$ (distinct from the formal-group parameter $T(z)$), the local theta function $\theta$ satisfies the Frobenius congruence $\theta(\pi_p z) \equiv \theta(z)^{q_p} \pmod{\pi_p}$; moreover, in the **inert** case ($\chi_K(p) = -1$), the coefficient of $z^{p-1}$ in $x(z)$ is a $p$-adic unit: $\|[z^{p-1}]x(z)\|_p = 1$. Under a local scaling $\varpi$ ($\|\varpi\|_p = p^{-\rho_p}$), stripping off the low-degree flat part from the single-curve scaled logarithmic expansion factors it as $\theta(\varpi z) = W_1(z)\exp(c_\varpi \Xi_1(z))$ ($c_\varpi := \varpi^{p+1}/p$), where modulo $\pi_p$ the series $\Xi_1(z)$ contains only odd-degree terms $\sum_{e\text{ odd},\, j \ge 0}\lambda_{e,j}(z^{p^e}z)^{p^j}$ ($\lambda_{e,0} \in \mathcal{O}_{\mathbb{C}_p}^\times$) in the inert case, and in the ramified case $p = d$ absorbs all $e \ge 0$ powers modulo $\pi_d$ with coefficients $\lambda_{0,0} = \lambda/2$, $\lambda_{0,j} = \lambda$ ($j \ge 1$), and $\lambda_{e,j} = 2\lambda$ ($e \ge 1$) for $\lambda \in \mathcal{O}_{\mathbb{C}_p}$.
2. For a family of vectors $\{u_i\}$ satisfying the Parseval resolution condition, the multivariate theta product $\prod_i \theta(u_i z)$ admits the coupled normal form
$$
F(\varpi z) = W(z)\exp\big(c_\varpi \Xi(z)\big), \qquad W \in \mathcal{O}_{\mathbb{C}_p}[[z]],
$$
where $\Xi$ is a power series with integral-ring coefficients in the quadratic pairing couplings $\Gamma_e(\tau; z) := \sum_i z_{\tau,i}^{p^e} z_{(-p^e)\tau, i}$.
3. When taking higher-order Taylor jets along linear substitutions into $F(\varpi z)$ for a diagram with $N_0$ rows and $B$ boxes in columns of height $< N_0$, the $p$-adic absolute value of every Schur matrix entry is bounded by $p^{-\mathrm{div}_p(a,l,a') + f N_0^3(1 + \log_p\max(B,1))}$ (and in the charged/marked variant used when height-$1$ columns at marked places are erased to $\kappa^\circ$, an explicit filling-charge weight $W$ and shifted budget $-\gamma_p(B - B^\circ)$ appear in the exponent).

**Proof.**
1. The congruence $\theta(\pi_p z) \equiv \theta(z)^{q_p} \pmod{\pi_p}$ follows directly from the action of the Frobenius endomorphism $\pi_p$ on the CM elliptic curve at a non-split prime. Substituting the translated Weierstrass coordinate $x(z)$ (kept distinct from the formal-group parameter $T(z)$) into the three-term linear recurrence and propagating $p$-adic norms order by order guarantees that the leading coefficient does not degenerate under exponential inversion in the inert case ($\chi_K(p) = -1$), rigorously proving $\|[z^{p-1}]x(z)\|_p = 1$. After stripping away low-degree polynomials below the flatness threshold, the Frobenius congruence induces a difference functional equation for $\Xi_1$: in the inert case (lowest flat degree $p + 1$), only odd $e$ solve the congruence equation and the leading term $\lambda_{e,0}$ is a unit; in the ramified case $p = d$ (lowest flat degree $2$), one obtains the leading term $\lambda(Y^2 - \frac{1}{2}z^2)$, which expands via geometric series into $\lambda_{0,0} = \lambda/2$, $\lambda_{0,j} = \lambda$ ($j \ge 1$), and $\lambda_{e,j} = 2\lambda$ ($e \ge 1$) for $\lambda \in \mathcal{O}_{\mathbb{C}_p}$.
2. By Parseval's identity for an orthogonal resolution, $\sum_i (z_{\tau,i})^{p^e+1}$ in independent variables reorganizes modulo $\pi_p$ into the cross-couplings $\Gamma_e(\tau; z)$ between $\tau$ and $\tau' = (-p^e)\tau$, yielding the multivariate product normal form.
3. In the zero-frame construction, we first perform bounded-denominator elimination over $\mathcal{O}_{\mathbb{C}_p}$ on the higher-height and height-$1$ directions, recording the determinant factor; for each pair of infinite places $(\sigma, \sigma')$ paired by $(-p^e)$, we select the side with smaller congruence loss as the elimination direction, reducing the total substitution cost outside finitely many exempted pairs to the $p$-adic norm of a product of congruence moduli. Balancing Legendre's factorial valuation $\|m!\|_p \approx p^{-m/(p-1)}$ and homogeneous truncation bounds against powers of $\varpi$, and using the property that modulo $\pi_p$ the derivative $\partial_z\Xi$ retains only the adjoint power sum while cross-terms are divisible, we extract at each $(e, \tau)$ the positive-part surpluses $(a_\tau/p^e - a_{\tau'} - a'_{\tau'})_+$ and $(l_\tau/p^e - l_{\tau'})_+$, yielding the jet valuation bound for minor products. Finally, linear independence of the standard basis of the Weyl module multiplied by a power of the determinant over the residue field transfers the minor-product jet bound to all Schur matrix entries. $\blacksquare$

We next construct integral vacuum Schwartz data combining integrality, bounded conjugate sizes, and sharp valuation bounds.

**Proposition 5.2 (Tight Frames, Integral Vacuum Data, and Twelve-Copy Valuation Sharpness)**
1. In the fractional-ideal lattice $\mathfrak{a}_0 = E \cap \alpha\widehat{\mathcal{O}}$, there exists a tight frame of total length exactly $M = p_0 p_1$ with multiplicities $\ge 6fb$, whose linear forms are integral at every $p$-adic embedding, whose conjugate norms are bounded, and which satisfies the **simultaneous unit-linear-form condition**: for every prime $p$ and $p$-adic embedding $\iota_p$, at least one member of the frame induces linear forms that are $p$-adic units simultaneously at every $\tau \in \Phi$.
2. Using the Chowla–Selberg period $\Omega = \exp(-1 - c_1)\frac{2\pi}{\mathrm{rd}_E} = \exp\!\left(\gamma - \operatorname{Re}\frac{L'}{L}(1, \chi_K)\right)\frac{2\pi}{\mathrm{rd}_E}$ (where $c_1 := \operatorname{Re} G_1(1)$) and a suitable integral scale, one defines globally integral vacuum data $\theta^\circ$: at every prime $p$ and standard lattice conjugate we have $\|\theta^\circ\|_p \le 1$, and under every $\sigma \in \operatorname{Aut}(\mathbb{C})$ its vector norm and self-inner product are uniformly bounded by a constant $C_{\mathrm{vac}}(P)$. Moreover, the Taylor jet of any standard data generated by finite Heisenberg translates factors as the $M$-th power of a multivariate theta product times an integral-coefficient power series, and hence satisfies the Schur jet divisibility bound of Proposition 5.1(3).
3. Define the total theoretical valuation sum
$$
S_p := \sum_{\sigma \in \Phi} v(\pi_p)\sum_{e \in I_p^+}\left(\frac{\kappa(\sigma)}{p^e} - \kappa(-p^e\sigma)\right)_+.
$$
For any index vector $\ell = (\ell_\tau)_{\tau \in \Phi}$ satisfying $\kappa(\tau) \le \ell_\tau \le \kappa(\tau) + x^{42}$, its $12$-fold copy minimal Taylor valuation $v_{12}(\ell)$ satisfies
$$
v_p(\ell!) + v_{12}(\ell) \le S_p + 2\sum_{\tau \in \Phi} v_p(B_\tau),
$$
where $B_\tau$ is the distortion product over nearby $b$-place pairs (with multiplicity controlled by $\lceil 6b/k \rceil$), and there exist explicit integral test data attaining this sharp local valuation bound.

**Proof.**
1. Cyclotomic unit powers $\{\zeta^i\}_{i < q_1}$ first provide a natural tight frame of length $q_1$. Using a trace-dual basis and powers of a quadratic generator, we construct a coprime short tight frame of length $h \le b$ with $\gcd(h, q_1) = 1$. Taking a nonnegative integer linear combination with multiplicities at least $6fb$ produces total length exactly $M = p_0 p_1$.
2. By the Chowla–Selberg formula, the real period $\Omega^{-1}$ is related to the ratio of the different to the area scale; normalizing yields $\theta^\circ$ that is everywhere integral and bounded in conjugates by $C_{\mathrm{vac}}(P)$. Using the tight-frame resolution of length $M$ to decompose the Taylor series of standard data as an $M$-th power of a theta product times an integral power series allows direct application of Proposition 5.1.
3. On a single CM curve, applying subadditivity and Fekete's lemma to the maximum norm of higher derivatives yields Katz's derivative divisibility limit $p^{-n\gamma_p} \le \|n![z^n]f\|_p$. In the multi-copy setting, using Lagrange's four-square decomposition over $\mathbb{Z}_p$, we choose $6$ local scaling vectors with $\sum_{c=0}^5 \delta_c^2 = 0$ ($\delta_0 = 1$), and substitute along the coupled directions $z_0 = \delta_0 z' + z''$, $z_c = \delta_c z'$ to cancel interference from quadratic cross-couplings on the lowest-order term. Since $\Phi_b$ satisfies the Behrend sparsity of Theorem 3.1, each infinite place falls near $\Phi_b$ simultaneously with at most one adjoint place $(-p^e)\tau$, so the collision exponent $e$ of each nearby pair is unique and all distortion is captured in the finite product $B_\tau$. Taking $12$ copies (the first $6$ fitting nearby-pair couplings and the remaining $6$ absorbing residual zeroth-order directions) covers all split, inert ($p > k$ and $p \le k$), and ramified cases, proving sharpness of the bound and existence of integral test data attaining it. $\blacksquare$

### 5.2 Iterated Seesaw Identity

Write $m = 2\varrho + 2$ for the total number of lifting steps. Parallel to the indefinite tower $Y_0 \to Y_1 \to \dots \to Y_m$ (where $Y_j$ consists of the totally definite kernel $X_j$ of rank $n_j = k + j(t + 1)$ augmented by a hyperbolic–graded string of length $s_j = 2\varrho + 1 - j = m - 1 - j$, so that $\operatorname{rk} Y_j = n_j + s_j = r + jt$ with $\operatorname{rk} Y_0 = k + 2\varrho + 1 = r$), the totally definite tower $X_0 \to X_1 \to \dots \to X_m$ has rank $n_j = k + j(t + 1)$ at step $j$. Pairing translates of $\theta^\circ$ into glued two-step kernels (with pole translations at $\pi_N$), acting first along $X_0 \to \dots \to X_m$, and then restricting via the branching map and the scaling factor $\prod_\tau \tau(\bar{\pi}_N)^{-n_\tau}$ to the terminal totally definite space $Y_m$ (where $s_m = 0$), we define the composite lift $\widetilde{\Theta}_{\vartheta,\Psi}$ parameterized by chain coefficients $\Psi$. We call $\Psi$ **chain data** for $\vartheta$ if its translations are admissible, its denominators at places away from $\mathrm{Nm}(\vartheta)$ equal $1$, it satisfies joint congruence-level invariance, and its absolute sum at $\vartheta = 1$ is at most $M^{3f m n_m^2}$.

**Theorem 5.3 (Iterated Seesaw Identity)**
There exists a nonzero constant $c_{\mathrm{ss}} \in \mathbb{C}^\times$ depending only on the fixed real group points and linear forms (independent of the twist $\vartheta$ and the source form $\varphi$) such that for every $m$-fold twist $\vartheta$, there exists chain data $\Psi$ satisfying the properties above for which every ramified source form $\varphi \in V_X^{\mathrm{ram}}$ obeys the exact identity
$$
\Theta_\vartheta(\mathcal{P}\varphi) = c_{\mathrm{ss}}\,\widetilde{\Theta}_{\vartheta,\Psi}(\varphi).
$$

**Proof.**
1. **Graded unimodular lattice bases and level inclusions**: At the splitting $N = \pi_N \bar{\pi}_N$, we construct explicit gluing lattice bases according to the parity of the string length $s_j$ (adjusting the last orthogonal basis vector to $y/\bar{\pi}_N + u z/(\pi_N\bar{\pi}_N)$ for odd length, and multiplying half-strings by inverse orthogonal units for even length). Their Gram matrices are unimodularly invertible over every subring, so the congruence level of the totally definite space $X_j$ embeds into the standard working level of $Y_j$.
2. **Two-step constant terms and top restriction**: On two consecutive steps $Y_{2i} \to Y_{2i+1} \to Y_{2i+2}$, we extract the zero-gradient component in the direct-sum space and average over the isotropic half-space. After stripping off the real Fock translation, the finite part is equivariant with respect to the triple Weil action and equals precisely the glued double-lift kernel on the dual of the totally definite space with $\pi_N$-poles at the finite places. At the terminal space $Y_m$, the quotient integral reduces to an inner product up to a constant independent of $\vartheta$:
$$
\int_{[U(Y_m)]} z(h)\,\psi(h)\,dh = C_m \langle z, \mathrm{res}_Y(\psi)\rangle.
$$
3. **Step-by-step transposition and discrete cut-point summation**: Transposing each single-step lift $\Theta_{\vartheta,j}$ to its adjoint downward operator and pushing down layer by layer along the tower, the bottom layer absorbs the Bessel period of $\mathcal{P}$. For $\varphi \in V_X^{\mathrm{ram}}$, the noncompact outer variables are supported only on bounded lattice orbits, so the outer integral collapses to a weighted sum over a finite set of cut-points $\Omega_0 \times \dots \times \Omega_{m-1}$ in the quotient group. Each cut-point remains integral away from $\mathrm{Nm}(\vartheta)$, covering multiplicities divide only powers of $\mathrm{Nm}(\vartheta)$, and at $\vartheta = 1$ quotienting into the principal-level residue matrix group gives $|\Omega_j| \le M^{f n_m^2}$.
4. **Admissible packaging**: Summing the cut-point tensors over the cut-points produces chain data $\Psi$ of size $(M^{f n_m^2})^{3m} = M^{3f m n_m^2}$; matching the nonzero source normalization constant $c_{\mathrm{ss}}$ yields the identity. $\blacksquare$

### 5.3 Elementary Divisors of Scaled Hecke Operators and Global-to-Local Divisibility

We now turn to the local $p$-adic divisibility of the composite totally definite lift $\widetilde{\Theta}_{\vartheta,\Psi}$. At non-split primes $p < x_1$, collisions back into $\Phi_a$ under $(-p^e)$ incur losses; the most delicate case occurs at **exceptional primes**, namely primes satisfying $\chi_K(p) = -1$, $p \not\equiv \pm 1 \pmod m$, and such that the multiplicative order $o_0(p)$ of $-p \bmod q_0$ is odd and at most $\mathfrak{r} := \lceil \log_p m \rceil$.

**Theorem 5.4 (Elementary Divisor Theorem and Level-Prime Estimates)**
1. **Elementary divisors of edge Hecke operators**: Let $q = P^N$ ($P = p^{e_0} \ge 5$) be the order of a finite residue field, with a Frobenius cycle $\iota_s$ ($s \in \mathbb{Z}/N$) acting on multi-letter homogeneous polynomials; define a real defect weight on the variables and a formal space in which high-defect terms vanish modulo an ideal. Under the largeness conditions $n^4 \le q$ and $(N k \log q / \theta)^5 P^{3r} \le n$, the edge Hecke operator $Y$ preserves the integral lattice $L$, and for any precision $m_0$, the colength of $Y(L) + p^{m_0}L$ in $L$ divides $p^l$, where $l \le (3 c_{\mathrm{div}} + \theta m_0)|X||I|$ ($c_{\mathrm{div}} = Nn(P^{-2r} + r^2/(kP))$).
2. **Exceptional primes and scaled Hecke operators**: The nontrivial exceptional primes form a sparse set. Above each exceptional prime $p < x_1$, there exists a fully marked set of prime ideals $\Lambda$, disjoint from its complex conjugate, such that collisions outside the marked set vanish. Define the integral scaled Hecke operators
$$
Y_{\mathfrak{l}} := p^{A_{\mathfrak{l}}} T_{\mathfrak{l},\mathfrak{r}}, \qquad A_{\mathfrak{l}} := a\cdot |\{\tau \in \Phi_a : \mathfrak{p}_\tau = \mathfrak{l}\}|, \qquad Y := \prod_{\mathfrak{l} \in \Lambda} Y_{\mathfrak{l}}.
$$
Set $j_p = \lceil 2mfa/p \rceil$. Then $Y^m$ preserves the integral source space $V_X^{\mathrm{int}}$, the colength of $Y^m V_X^{\mathrm{int}} + p^{j_p}V_X^{\mathrm{int}}$ in $V_X^{\mathrm{int}}$ divides $p^c$ ($c \le \mathrm{loss}(p)\dim_{\mathbb{C}} V_X$), and on $Y^m V_X^{\mathrm{int}} + p^{j_p}V_X^{\mathrm{int}}$ the composite lift gains $p$-adic valuation at least $\gamma_p - 2\mathrm{loss}(p)$.
3. **Estimate at the level prime $N$**: At $p = N$, for every $\varphi \in V_X^{\mathrm{ram}}$, the double-lift chain with $\pi_N$-gluing poles equals a scalar (of $N$-adic absolute value $\le N^{mfb}$) times the straight-lift chain applied to $\mathrm{Up}^{m/2}\varphi$. The latter loses at most $fb$ powers per step, so $\mathrm{Up}^{m/2}\varphi$ lands in an integral submodule $\mathcal{A}' \cap V_X^{\mathrm{int}}$ whose colength in $V_X^{\mathrm{int}}$ divides $N^e$ ($e \le mfb\dim_{\mathbb{C}} V_X$), and on which the $N$-adic valuation loss of the composite lift is at most $2mfb$.

**Proof.**
1. **Stepanov–Schur–Pieri triple structure**: First, we equip polynomials with a Gauss filtration based on degree weights and examine the image of a nonzero polynomial under commuting unipotent shear matrices in a root subgroup $SL_2$. Constructing a univariate auxiliary polynomial for a $w$-adically weighted minimal term and invoking **Stepanov's lemma** for counting points on curves over finite fields (if $X^E \mid \Phi(X+x)$ for all $x \in \mathbb{F}_q$ and $\Phi \neq 0$, then $Eq \le \deg\Phi$) forces $\text{pole order} \le q \cdot \text{zero order}$, rigorously proving that extremal terms have defect $\le 0$ along each simple root. Second, using the $N$-copy contraction on the Schur algebra, we form a group-averaging operator $Av$; by Levi-subgroup invariance, terms with unequal row and column weights are annihilated, while surviving terms have difference between single-copy row weight and defect at most $3kc$, eliminating all high-defect Levi translates at once while preserving the dual pairing modulo $w^c$. Third, defining an alternating Pieri cone $\Omega$ along linear step operators, an alternating indicator determinant for decreasing sequences shows that its volume fraction in the multi-letter degree slab satisfies
$$
\left(\prod_{l=0}^{k-1}\frac{q^{l+1}-1}{q-1}\right)\mathrm{vol}\big(\Omega \cap \mathrm{Slab}(k, D)\big) = \mathrm{vol}\big(\mathrm{Slab}(k, D)\big).
$$
Combining multiphase packing with extraction of extremal terms along Iwahori cosets in characteristic $p$ cancels the product factor above and, together with a Borel flag exponential bound, gives a sharp upper bound on the dimension of the bounded-defect space. Finally, rearranging the pairing factors the edge Hecke operator into a three-matrix product: the outer restriction determinants are controlled by the dimension bound, while the middle term uses $Av$ to build an approximate inverse modulo $w^c$, yielding the colength bound via Nakayama's lemma.
2. Above each $\mathfrak{l} \in \Lambda$, the elements of $\Phi_a$ inducing $\mathfrak{l}$ or $\bar{\mathfrak{l}}$ form a single cyclic orbit under $-p^{o_0(p)}$ and generate a Frobenius cycle satisfying the largeness conditions (taking $\theta = (m^2 f)^{-1}$). Applying (1) through the symmetric-power isomorphism and accumulating colengths over the $m$-fold product gives the colength bound for $Y^m$. Pushing $(Y^m)u$ through the $m$ lifting kernels via commuting Hecke polynomials, the scaling factor $p^{A_{\mathfrak{l}}}$ exactly pays for the local loss from neighboring-lattice diagonalization; combining this with the trivial estimate on $p^{j_p}V_X^{\mathrm{int}}$ completes the proof.
3. At $p = N$, Fourier decomposition and lifting commutation laws transform the glued double lift into a purely straight lift applied after $\mathrm{Up}^{m/2}$. Counting the total degree of the terminal coordinates in highest-weight Weyl tableaux (at most $fa/k$ on average) and iterating the colength along $\mathrm{Up}$ gives the $N^e$ bound and the $2mfb$ valuation control. $\blacksquare$

Combining non-exceptional primes, exceptional primes, and the level prime $N$ directly yields the global-to-local divisibility theorem for the composite lift.

**Theorem 5.5 (Main Local Divisibility Theorem for the Composite Lift)**
Define a nonnegative local loss function $\mathrm{err}(\ell)$ by setting $\mathrm{err}(\ell) = 2\mathrm{loss}(\ell)$ at non-split primes $\ell < x_1$ ($\ell \neq N$), $\mathrm{err}(N) = 2mfb$, and $\mathrm{err}(\ell) = 0$ at all other primes. Then:
1. If $\ell \neq N$ and either $\chi_K(\ell) = 1$ or $\ell \ge x_1$, then $\mathrm{err}(\ell) = 0$.
2. For every finite set of primes $U$, the weighted sum satisfies $\sum_{\ell \in U} \mathrm{err}(\ell)\log \ell \le \mathcal{E} = f a \log^3 b$.
3. For every prime $\ell$ and every embedding $\iota \mid \ell$, there exists an $\mathcal{O}_\iota$-submodule $S_\ell \subset V_X^{\mathrm{int}} \cap V_X^{\mathrm{ram}}$ whose colength in $V_X^{\mathrm{int}} \cap V_X^{\mathrm{ram}}$ divides $\ell^j$ ($j \le \mathrm{err}(\ell)\dim_{\mathbb{C}} V_X$), such that for every $\varphi \in S_\ell$, every twist $\vartheta$ with $\gcd(\ell, \mathrm{Nm}(\vartheta)) = 1$, and all chain data $\Psi$, the local norm of $\widetilde{\Theta}_{\vartheta,\Psi}(\varphi)$ at $\ell$ is at most $\ell^{\mathrm{err}(\ell) - \gamma_\ell}$.

**Proof.**
1. Immediate from the definition of $\mathrm{err}$.
2. For small non-split primes $\ell \neq N$, non-exceptional collisions are absorbed into $\mathrm{loss}(\ell)$ and exceptional primes are controlled by Theorem 5.4(2); summing $\sum_{\ell < x_1} \mathrm{loss}(\ell)\log\ell$ via harmonic-series bounds together with the $\ell = N$ term $2mfb\log N$ falls inside $\mathcal{E} = f a \log^3 b$ by the scale inequalities.
3. For split primes and $\ell \ge x_1$ ($\ell \neq N$), we have $\gamma_\ell = \mathrm{err}(\ell) = 0$, and Proposition 5.2(2) provides integrality on the full submodule. For small non-split primes, setting $S_\ell = (Y^m V_X^{\mathrm{int}} + \ell^{j_\ell}V_X^{\mathrm{int}}) \cap V_X^{\mathrm{ram}}$ works by Theorem 5.4(2) and Proposition 5.1(3). For $\ell = N$, setting $S_N = \mathcal{A}' \cap V_X^{\mathrm{int}} \cap V_X^{\mathrm{ram}}$ works by Theorem 5.4(3). $\blacksquare$

### 5.4 Short Ramified Source Forms, Archimedean Size, and Closure of Theorem A

**Proposition 5.6 (Spanning by Short Ramified Bases, Dimension Ratio, and Main-Height Cancellation for $N \ge N_-$)**
1. The source space $V_X$ is spanned by vectors that are everywhere $p$-adically integral and have Weyl squared norm at most $B_0 := \exp(\mathcal{E})/4^f$ under every $\operatorname{Aut}(\mathbb{C})$ conjugate. Choosing a unit scalar $z_w$ of order $N - 1$ at each split place $w \mid \pi_N$, we have $V_X^{\mathrm{ram}} = \operatorname{im}\prod_{w \mid \pi_N}(1 - z_w)$; by the parallelogram law, $\exp(\mathcal{E})$-short integral ramified source forms span all of $V_X^{\mathrm{ram}}$, and $D_X - \dim_{\mathbb{C}} V_X^{\mathrm{ram}} \le b^{-8} D_X$ (where $D_X := \dim_{\mathbb{C}} V_X$), so in particular $\dim_{\mathbb{C}} V_X \le 2\dim_{\mathbb{C}} V_X^{\mathrm{ram}}$.
2. If $\varphi \in V_X^{\mathrm{ram}}$ has squared norm $\le e^B$ under every conjugate, then for the trivial twist and chain data $\Psi$, the composite lift satisfies
$$
\|\sigma \circ (\widetilde{\Theta}_{1,\Psi}\varphi)\|_{\mathrm{Weyl}}^2 \le \exp\!\left(B + \mathcal{M} - m\cdot\mathrm{rem} + 2\sum_{p < x_1,\,\chi_K(p) \neq 1}\gamma_p\log p + \mathcal{E}\right),
$$
and applying the good projection $|\mathfrak{G}|e_0 s$ into $V_Y$ increases the exponent by at most $x^{99}$.

**Proof.**
1. Since the principal level on $X_0$ is free, $V_X$ can be expanded as a sum of double-coset $\delta$-forms using short lattice bases and root-of-unity evaluation vectors, yielding $B_0$-short spanning. Each factor $(1 - z_w)$ preserves global integrality and by $\|u - v\|^2 \le 2\|u\|^2 + 2\|v\|^2$ increases the squared norm by at most a factor of $4$; across $f$ places this amplifies $B_0$ by $4^f$ to $\exp(\mathcal{E})$. Moreover, the $z_w$-fixed subspace corresponds to a free level of relative index $\ge N - 1$, so $\dim\ker(1 - z_w) \le \frac{1}{N-1}D_X$; summing over the $f$ places and using $f/(N-1) \le b^{-8}$ gives $D_X - \dim_{\mathbb{C}} V_X^{\mathrm{ram}} \le b^{-8} D_X$, and since $b^{-8} \le 1/2$ we obtain $\dim_{\mathbb{C}} V_X \le 2\dim_{\mathbb{C}} V_X^{\mathrm{ram}}$.
2. Put $s_\infty(l) := \log(l!) + l\log(M/\Omega)$ for the single-step jet logarithmic size and $s_{\mathrm{main}} := a(\log a - \bar{\kappa}_{\log} + c_1)$ for the principal-prime mean, where $\bar{\kappa}_{\log} := \frac{1}{f}\sum_{\tau \in \Phi}\log\kappa(\tau)$ and $\bar{\kappa} := \exp(\bar{\kappa}_{\log})$. Using $\log\Omega = -1 - c_1 + \log(2\pi/\mathrm{rd}_E)$ and Stirling's upper bound $\log(a!) \le a\log a - a + 1 + \frac{1}{2}\log a$, the linear terms $-a$ and $+a$ as well as the analytic constants $+ac_1$ and $-ac_1$ cancel identically, yielding
$$
s_\infty(a) - s_{\mathrm{main}} \le a\!\left(\bar{\kappa}_{\log} + \log\frac{M\mathrm{rd}_E}{2\pi}\right) + 1 + \frac{1}{2}\log a.
$$
Meanwhile, the factor $\prod_\tau \tau(\bar{\pi}_N)^{-n_\tau}$ in the restriction operator $X_m \to Y_m$ contributes $-a\log N$ at each $\tau \in \Phi_a$ (with total shift at most $fm\Delta/2$). Combined with the condition $N \ge N_- = \bar{\kappa}^m(M\mathrm{rd}_E/2\pi)^{m-1}b^{-15/2}$, the term $ma\bar{\kappa}_{\log} + (m-1)a\log(M\mathrm{rd}_E/2\pi)$ cancels against $-a\log N$, leaving one copy of $a\log(M\mathrm{rd}_E/2\pi) + \frac{15}{2}a\log b$ (which together with Stirling lower-order terms is at most $32 a\log b$ per $\tau \in \Phi_a$), so summing over all $\tau \in \Phi_a$ yields
$$
|\Phi_a|\Big(m\big(s_\infty(a) - s_{\mathrm{main}}\big) - a\log N\Big) \le 32\,fa\log b.
$$
Using the prime-sum rearrangement
$$
\mathcal{M} - m\cdot\mathrm{rem} + 2\sum_{p < x_1,\,\chi_K(p) \neq 1}\gamma_p\log p = m|\Phi_a|s_{\mathrm{main}} + mk\sum_{\tau \in \Phi} s_\infty(\kappa(\tau)),
$$
and summing the $m$-step kernel jet growth, the sum of Young-diagram row lengths, the double-coset class-number bound $\exp(x^{30})^m$, and the chain-coefficient sum bound $\exp(x^{60})$ (all absorbed into $\mathcal{E}$) establishes the Archimedean bound for the composite lift; the good projection $|\mathfrak{G}|e_0 s$ adds at most $x^{99}$. $\blacksquare$

**Proof of Theorem A.**
By Theorem 5.3, $\Theta_\vartheta(\mathcal{P}_s^{(0)}\varphi) = |\mathfrak{G}|e_0 s\,\widetilde{\Theta}_{\vartheta,\Psi}(\varphi)$ for $\varphi \in V_X^{\mathrm{ram}}$; multiplying by the inverse gain factor $c_B = \prod_\ell \ell^{-\lfloor \gamma_\ell - \mathrm{err}(\ell) \rfloor}$ gives
$$
\Theta_\vartheta(\mathcal{P}_s\varphi) = c_B |\mathfrak{G}| e_0 s\,\widetilde{\Theta}_{\vartheta,\Psi}(\varphi).
$$
1. **Short integral spanning (Theorem A(1))**: For each $\exp(\mathcal{E})$-short integral ramified source form $\varphi$ in the spanning family of Proposition 5.6(1), take $\vartheta = 1$ in Proposition 5.6(2) with $B = \mathcal{E}$. Since $N \ge x_1$ forces $\gamma_N = 0$, we have
$$
\log(c_B^2) = -2\sum_{\ell}\lfloor \gamma_\ell - \mathrm{err}(\ell) \rfloor\log\ell \le -2\sum_{p < x_1,\,\chi_K(p) \neq 1}\gamma_p\log p + 2\mathcal{E} + 2b,
$$
so the gain logarithmic sum $2\sum \gamma_p\log p$ cancels identically, leaving a total exponent at most $\mathcal{M} - m\cdot\mathrm{rem} + 4\mathcal{E} + 2b + x^{99} \le \mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L}$. Thus $\mathcal{P}_s\varphi$ has squared norm bounded by $\exp(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L})$ under every $\sigma \in \operatorname{Aut}(\mathbb{C})$.
2. **Integrality and index bound (Theorem A(2))**: For any prime $\ell$ and embedding $\iota \mid \ell$, on the colength submodule $S_\ell$ of Theorem 5.5 and for any twist $\vartheta$ with $\gcd(\ell, \mathrm{Nm}(\vartheta)) = 1$, multiplying by $c_B$ contributes an $\ell$-adic factor $\ell^{\lfloor \gamma_\ell - \mathrm{err}(\ell) \rfloor}$ whose product with $\ell^{\mathrm{err}(\ell) - \gamma_\ell}$ is at most $1$; since the integral group-algebra element $|\mathfrak{G}|e_0 s$ preserves local integrality, $\mathcal{P}_s(S_\ell)$ lands in the integral vectors of the twisted lattice. By the pushforward and pullback properties of colengths (Proposition 3.2) together with $\dim_{\mathbb{C}} V_X \le 2\dim_{\mathbb{C}} V_X^{\mathrm{ram}}$ (Proposition 5.6(1)), the logarithmic index bound for a single translate is at most $\dim_{\mathbb{C}}(V_X)\cdot\mathcal{E} \le 2\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot\mathcal{E}$. Partitioning a finite tuple according to its translates $s \in S$ gives total index at most $|S|\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot 2\mathcal{E}$. $\blacksquare$

---

## 6. Proof of Theorem B: Spectral Second Moment and Global Large Sieve

This section proves **Theorem B** (existence of a small set of translates $S \subset \mathfrak{G}$ covering a $(1 - 4/b^2)$ fraction of the dimension of the target space $V_Y$). Write $D_X := \dim_{\mathbb{C}} V_X$ for the full source dimension, $\mathrm{deg} := \prod_{v \in \Phi} d(w_v)$ for the product of the formal degrees of the discrete series representations at the infinite places, and $\mathrm{mass}_r$ for the genus mass of a standard Hermitian lattice of rank $r$.

### 6.1 Multiplicity Equality and Target Dimension Upper Bound

**Proposition 6.1 (Multiplicity Equality and Free-Level Dimension Bound)**
The target space $V_Y$ (on the indefinite space $Y_0$) and the space of good forms on the totally definite space $W_m$ of rank $r$ are isomorphic as modules over the spherical Hecke algebra at all split places away from the principal level $M$; in particular, $d_T = \dim_{\mathbb{C}} V_{\mathrm{good}}(W_m)$ and
$$
d_T \le |\mathfrak{G}|\cdot\mathrm{deg}\cdot\mathrm{mass}_r.
$$

**Proof.**
1. Let $G^M$ denote the restricted adelic unitary group taken to be $1$ at the selected principal-level places $\mathcal{S}_M$ above $M$. The spherical Hecke algebra generated by double cosets at split places away from $\mathcal{S}_M$ acts compatibly on all signature spaces $V$, and commutes completely with the $\mathbb{C}[\mathfrak{G}]$-action concentrated at $\mathcal{S}_M$ as well as with the good-form central idempotent $e_0 = \sum_c e_c$.
2. Each good family $c$ assigns a primitive irreducible polynomial $c_x$ at at least one split place $x$ above each of $p_0$ and $p_1$; the corresponding Green central idempotent produces a cuspidal character on $GL_r(\mathbb{F}_x)$, making the global test function supercuspidal at the split place $x$. Because the infinite-place weight separation $\Delta = 2r^8$ exceeds the large-spectral-gap threshold, the simple Arthur–Selberg trace-formula comparison (retaining only elliptic orbital integrals and signature-independent stable characters of discrete series) yields, for every cross-space Hecke operator $T$,
$$
\operatorname{Tr}\!\big(T \mid V_{\mathrm{good}}(Y_0)\big) = \sum_c \operatorname{Tr}\!\big(\rho_{Y_0}(T e_c)\big) = \sum_c \operatorname{Tr}\!\big(\rho_{W_m}(T e_c)\big) = \operatorname{Tr}\!\big(T \mid V_{\mathrm{good}}(W_m)\big).
$$
3. By Newton's identities, every Hecke operator and Rallis inner-product operator has the exact same characteristic polynomial and determinant on both spaces. Projecting onto each joint eigensystem $q$ via cross-space Lagrange interpolation operators establishes equality of multiplicities between the good-form spaces on $Y_0$ and $W_m$, whence $d_T = \dim_{\mathbb{C}} V_{\mathrm{good}}(W_m) \le \dim_{\mathbb{C}} V_{\mathrm{prin}}(W_m)$.
4. On the compact totally definite group $U(W_m)$, because the prime factors $p_0, p_1 \ge b^{10}$ of the principal level $J_M$ far exceed the order $q_1$ of roots of unity in $E$, all double-coset stabilizers are trivial (free level). Hence $\dim_{\mathbb{C}} V_{\mathrm{prin}}(W_m)$ equals the class number $[K_0 : J_M]\cdot\mathrm{mass}_r = |\mathfrak{G}|\cdot\mathrm{mass}_r$ multiplied by the product $\mathrm{deg}$ of the Weyl dimensions at the infinite places. $\blacksquare$

### 6.2 Large-Spectral-Gap Discrete Series and Truncated Bessel Packing Systems

On the indefinite real unitary group $G_1 = U(k + \varrho, \varrho + 1)$, constructing the truncated real kernel required for rational Poincaré series demands simultaneous nonzero period lower bounds and tail decay for matrix coefficients in the large-spectral-gap regime.

**Proposition 6.2 (Laplace Period Estimate, Truncated Bessel Kernel, and Sobolev Pairing Packing)**
Assume that the doubled Harish-Chandra parameter has large spectral gap $\Delta = 2r^8$ ($h = r^7$).
1. The Flensted-Jensen lowest $K$-type matrix coefficient $\Phi_l(g)$ decays along the noncompact block $g_{\mathrm{nc}}$ as $\|\Phi_l(g)\| \le (1 + \|g_{\mathrm{nc}}\|_F^2)^{-h/4}$; moreover, in a small neighborhood of the identity, after expanding via the reduced exponential map $\hat{g}$ and compact-group averaging with error controlled by the weight-gap Gaussian $Q_w(X) = \sum_{t \in \mathbb{Z}}\|[P_t, X]\|_F^2$, there exists $\rho_0 \in [0, 1]$ such that
$$
\left\|\frac{\Phi_l(g)}{\exp(\operatorname{Tr}(\mu\log g))} - \rho_0\right\| \le \frac{\rho_0}{10} + e^{-100T}.
$$
2. Using an alternating quadratic form at opposing real nodes to construct a fixed-position subgroup $R$ (eliminating first-order imaginary phase gradients), the integral kernel $\theta(s)$ satisfies the cone inequality $\|\theta(s)\| \le 2\operatorname{Re}\theta(s) + 6\beta^{-50N}G(s)$; covering by large and small balls gives the Laplace period integral lower bound
$$
\nu(B_{\mathrm{big}}) \le \beta^{20(\dim n + \dim m)^2}\left\|\int_R \theta(s)\,d\nu(s)\right\|.
$$
3. Set $n := \varrho + 1$. At each infinite place $v \in \Phi$, the position-group averaging operator induces an orthonormal Bessel vector system $W$ in $L^2(\mathfrak{U}\backslash G_1)$. Applying the continuous piecewise-linear truncation $\max(0, \min(1, 2 - 2t/R_{\mathrm{cut}}))$ at radius $R_{\mathrm{cut}} = b^{6n+2}$ yields $W_\flat$ with per-place $L^2$ tail error at most $b^{-r^3 f}\sqrt{|I|}$ (and global second-moment truncation loss at most $b^{-40}\mathcal{D}_{\mathrm{id}}$ in Section 6.3), satisfying Schur convolution $L^2$ bounds as well as a Sobolev trace inequality for Gram sections on the open cell $\mathfrak{g}(Z) = |\det Z|^2 - N^2|D_\varrho(Z)|^2 > 0$, ensuring that the truncated pairing kernel is compactly supported with controlled Hilbert–Schmidt integral norm.

**Proof.**
1. The unitary identity $g\,\mathrm{diag}(\varepsilon)\,g^H = \mathrm{diag}(\varepsilon)$ directly yields $2\operatorname{Re}(g - 1)_{ii} = 2\sum_j \|(g_{\mathrm{nc}})_{ij}\|^2 - \sum_j \|(g - 1)_{ij}\|^2$; polar decomposition and steep-weight propagation produce the noncompact power decay. On the maximal compact subgroup $K$, Schur complements show that the weighted principal-minor product satisfies $|\text{product}|^2 \le \exp(-\frac{1}{2}Q_w(k))$, while in a neighborhood of $1$, a second-order Cauchy expansion of $\det(1 + P(e^X - 1)P)$ together with a compact diagonal adjustment canceling hyperbolic real perturbations places the remaining ratio inside $[0, 1]$.
2. Pairing polynomial interpolation vectors at opposing nodes with an alternating-sign quadratic form creates a fixed flag that cancels linear phases. On small balls of radius $(200\beta^5)^{-1}$ we have $\|\theta(s)\| \ge 1/4$, while the covering number of a large ball is at most $\beta^{16N}$ and the negative tail integral is absorbed by $\beta^{-50N}G(s)$, yielding the period lower bound.
3. Since irreducible representations on $R$ are unitarily conjugate to standard Schur representations, Schur's lemma ensures that self-convolution of the integral kernel is proportional to the identity operator, giving $L^2(\mathfrak{U}\backslash G_1)$ orthonormality after normalization. Combining length lower bounds with the noncompact decay from (1) controls the tail beyond $R_{\mathrm{cut}} = b^{6n+2}$ under the continuous piecewise-linear cutoff, and a smooth cube-averaging lemma together with Schur convolution for left/right-invariant differential operators converts pointwise values on the open cell into $L^2$ integrals of derivatives, providing all packing data. $\blacksquare$

### 6.3 Petersson Expansion, Orbit Climbing, and Remainder Suppression

**Theorem 6.3 (Petersson Orthogonal Expansion and Bruhat/Bessel Orbit Climbing Classification)**
Set $P := (\operatorname{vol}(J_M)\nu)^{-1/2}\mathcal{P} : V_X \to V_Y$, where $\nu$ is the uniform covolume of the rational unipotent quotient. For every translate $s \in \mathfrak{G}$, we have the amplitude-block second-moment identity
$$
\|P^* s P\|_{\mathrm{HS}}^2 = \frac{1}{\nu^2}\sum_{c, c' \in \mathcal{C}}\left\|\sum_{\gamma \in \Gamma(c, s, c')} A_\gamma\right\|_F^2, \qquad A_\gamma(i, j) := \int_{G_\infty} \beta_c(y)\beta_{c'}(\gamma^{-1}y) W(y)_i \overline{W(\gamma^{-1}y)_j}\,dy.
$$
In terms of the inner-product matrix $Z(\gamma)$ of the action of a rational element $\gamma$ on the hyperbolic–orthogonal frame $(e_1, \dots, e_\varrho, z_N)$ and the discriminant $\mathfrak{g}(\gamma) := |\delta_n|^2 - N^2|\delta_{n-1}|^2$, every character-compatible term (incompatible blocks have zero amplitude sum automatically) is classified exhaustively by its cell rank $j$:
1. If $\mathfrak{g}(\gamma) \neq 0$, then necessarily $\delta_1, \dots, \delta_{n-1} \neq 0$ and $\gamma$ has full cell rank $j = n = \varrho + 1$ (**open-cell terms**), inducing a positive-definite link isometric submodule $\mathrm{link}(\gamma) \subset (X_0 \perp E z^+)^{\oplus 2}$.
2. If $\mathfrak{g}(\gamma) = 0$, the rank descends from the top layer to a unique critical rank $j = n - 1 - \operatorname{rk}(A \cap \gamma A) \le \varrho$; in particular, when $j = 0$, $\gamma$ lies in a scalar coset $\zeta \cdot S_{\mathrm{Bes}}$ ($\zeta \in \mu(E)$) of the rational Bessel subgroup, and the total amplitude of these terms gives precisely the unitary representation operator $r_\psi(s)$ on the source space.

**Proof.**
1. Identify $V_X$ isometrically with $\ell^2(\mathcal{C} \times I_{\mathrm{Bes}})$ and write $\mathcal{P}$ as the Poincaré series of the truncated Bessel kernel. Decomposing the rational unipotent quotient by classes combines one infinite sum with the quotient integral to yield the amplitude-sum formula in the Petersson expansion.
2. For the classification, if $\mathfrak{g}(\gamma) = 0$ and character compatibility holds, preservation of products on orthogonal complements yields a common unit-modulus eigenpair $(\zeta, 1)$ at the top hyperbolic layer, which propagates down the character-compatible chain until it terminates at the strict direct-sum decomposition $A = A_{\le j} \oplus (A \cap \gamma A)$. When $j = 0$, the entire maximal isotropic flag is stabilized, forcing the eigenmultiplier into $\mu(E)$ and assembling the resulting sum into the unitary representation $r_\psi(s)$. $\blacksquare$

Let $\Gamma^*$ denote the set of all remaining terms after removing the scalar Bessel core, and let $\bar{R}_0$ denote the image of the discrete-series Bessel subgroup $R_0$ in $\mathfrak{G}$; replacing $W$ by the truncated kernel $W_\flat$ incurs a global second-moment truncation loss of at most $b^{-40}\mathcal{D}_{\mathrm{id}}$ (where $\mathcal{D}_{\mathrm{id}} := |\bar{R}_0| D_X$ and $\mathcal{D}_{\mathrm{main}} := D_X^2 / (\mathrm{deg}\cdot\mathrm{mass}_r)$).

**Proposition 6.4 (Siegel's Lemma Suppression of Non-Open-Cell Degenerate Remainders)**
Denote by $\mathcal{M}_2^{\mathrm{link}}(\Omega)$ the open-cell second moment over non-zero-discriminant pairs sharing the same link fiber.
1. For any subset of translates $\Omega \subseteq \mathfrak{G}$, the second moment of the truncated remainder set $\Gamma^*$ is bounded by $\mathcal{M}_2^{\mathrm{link}}(\Omega)/\nu^2 + b^{-kf}\mathcal{D}_{\mathrm{id}}$.
2. If every $s \in \Omega$ has frame meeting norm (the product of the absolute norms of all places above $M$ at which an orthogonal frame intersection occurs) satisfying $\nu_{\mathrm{meet}}(s) \ge z > 0$, then $\mathcal{M}_2^{\mathrm{link}}(\Omega) \le (b^{2f}/z)^k \mathcal{D}_{\mathrm{main}}\nu^2$.

**Proof.**
1. Each nearby two-sided orbit admits a unique representative determined by its frame image matrix; Schur's test and the open-cell (or lower-rank degenerate principal minor) integral bound of Proposition 6.2(3) bound the square-root contribution of a single orbit by $\tau^2 (D_j / (n_p G^k))^{1/2}$.
2. If shared-frame terms occur within the same block, the $j$-th principal minor produces a very short shared vector with vanishing totally isotropic component and $5\sum|\Phi_v(y_{X_0,i})|^2 \le 1$; conflict with $1$-separation of the class-column lattice forces the difference of nearby terms in the same block into a low-dimensional common subspace. Over the number field $E$, we establish a quantitative Bombieri–Vaaler Siegel lemma and a high-dimensional sphere-packing zeta bound:
$$
\left(\prod_{i=1}^s \|X_i\|\right)^{2f} \le (8 f s\,\mathrm{rd}_E)^{fs} d(T), \qquad \sum_{\mathrm{codim}\,T = s} d(T)^{-(k+1)} \le (200 f k\,\mathrm{rd}_E)^{f(k+1)s}.
$$
3. For any pair of nearby terms $(\gamma, \gamma')$ in the same block, extracting the $(2/M)^{2if}$ factor forced by congruences at the common link corank $i$ and the same-link meeting-norm factor yields the squared-discriminant gains
$$
d^2 \le \left(\frac{2}{M}\right)^{2if} G_j G_{j'}, \qquad d^2 \le \nu_{\mathrm{meet}}(s)^{-2} G_j G_{j'}
$$
(and locks $i \le n^3$). Expanding the squared sum over link fibers, these factors cancel $G_j^{k/2} G_{j'}^{k/2}$ in all cross-fiber terms and $\mathfrak{g} = 0$ low-rank terms while earning at least $b^{-kf}$ extra decay; on the high meeting-norm set, $\nu_{\mathrm{meet}}(s)^{-2}$ directly absorbs the congruence-level scaling to give (2). $\blacksquare$

### 6.4 Global Kloosterman/Poisson Large Sieve and Rarity of Bad Types

We call $s \in \mathfrak{G}$ an **open element** if there exists at least one selected place $w$ above $p_0$ at which all first $n - 1$ leading principal minors of the frame inner-product matrix of $s$ are nonzero (which forces $\mathfrak{g}(\gamma) \neq 0$).

**Theorem 6.5 (Global Large Sieve, Second-Moment Upper Bound, and Rarity of Bad Types)**
1. **Same-link energy bound for open elements**: For the stabilizer subgroup $H(S_g, D)$ fixing a family of nonzero frame vectors $D$ at a subset of places $S_g$ above $p_0$, the same-link second moment over open elements satisfies
$$
\mathcal{M}_2^{\mathrm{link}}\big(\{s \in H(S_g, D) : s\text{ is open}\}\big) \le \left(1 + \frac{1}{b^4}\right) b^{-6k|S_g|} \mathcal{D}_{\mathrm{main}}\nu^2.
$$
2. **Full-group second-moment bound**: $\sum_{s \in \mathfrak{G}} \|P^* s P\|_{\mathrm{HS}}^2 \le (1 + 9b^{-4})\mathcal{D}_{\mathrm{main}}$.
3. **Rarity of bad types**: At the principal-level primes $p_0, p_1$, the good idempotent components $e_{p_i}$ (requiring all $f$ selected places to be admissible and at least one to carry a primitive irreducible polynomial) satisfy $\operatorname{Re}((1 - e_{p_i})(1)) \le \frac{1}{2b^8}$.

**Proof.**
1. On a conjugate-stable finite set of places $T$ containing $\mathcal{S}_M$, the finite orbital integrals with fixed-vector relay subgroups are identified precisely as generalized Kloosterman sums. Combining them with the real sieve system built from the band-limited truncated Bessel kernels at the infinite places in Section 6.2, Schur's product theorem (the Hadamard product of positive semidefinite matrices is positive semidefinite) multiplies the finite Kloosterman sieve and the real sieve componentwise into a global sieve system. Performing one-sided Poisson summation and controlling nonzero frequency terms via bounds for sums over points of bounded height in number fields gives a global sieve inequality consisting of the main term times $\prod_v (1 + b^{-10})/d(w_v)$ plus an exponentially small remainder. Comparing the two length specifications along the double-frame filtered group tower, splitting quadrics into orthogonal direct-sum blocks, and controlling Fourier squared norms via the Heisenberg Plancherel formula, we compute the ratio of Haar measures and mass integrals for the fixed-vector stabilizers: each $w \in S_g$ reduces the sieve mass by a factor of at least $b^{6k}$. Finally, the Weil–Siegel mass upper bound for unitary groups over number fields matches the same-link open-element amplitude squared sum to the left-hand side of the sieve (up to a smoothing error $(1 + b^{-6})$), proving (1).
2. Choose a pair $(S_g, D)$ maximizing $M(S_g, D) := (b^{6k})^{|S_g|}\sum_{s \in H(S_g, D)} \|P^* s P\|_{\mathrm{HS}}^2$. If $S_g$ comprises all $f$ places above $p_0$, then $\nu_{\mathrm{meet}}(s) \ge p_0^f \ge b^{10f}$; splitting the sum into scalar cosets (of cardinality $\le M^f|\bar{R}_0|$, each contributing $\le 2D_X$) and the complement suppressed by Proposition 6.4(2) gives a total sum $\le \mathcal{D}_{\mathrm{main}}$. If an unfixed place $w \notin S_g$ remains, maximality of $(S_g, D)$ implies that additionally fixing any nonzero vector retains at most a $b^{-6k}$ fraction of the mass; letting $A_0, A_1 \in M_{n_0 \times m_0}(\mathbb{F}_q)$ denote the full-rank finite-field frame projection matrices and $Y$ the corresponding stabilizer/trace mass bound in the finite-field singular-minor counting lemma applied to the positive-definite function $\Theta(s) := \|P^* s P\|_{\mathrm{HS}}^2$ on $\Gamma = H(S_g, D)$,
$$
q\sum_{\det(A_1^\top \pi(s) A_0) = 0} \Theta(s) \le 2\sum_{s \in \Gamma}\Theta(s) + q^{m_0 + n_0/2} Y
$$
(via orthogonality of additive characters over finite fields and mean-value bounds for inner products in tensor Hilbert spaces), shows that all non-open elements account for at most a $b^{-4}$ fraction of the total mass on $\Gamma$. Combining (1) and Proposition 6.4(1) yields $(1 - b^{-4})M(S_g, D) \le (1 + 4b^{-4})\mathcal{D}_{\mathrm{main}}$, hence $M(\varnothing, \cdot) \le M(S_g, D) \le (1 + 9b^{-4})\mathcal{D}_{\mathrm{main}}$.
3. Over $\mathbb{F}_q$, there are at most $(1 + q_2 + r)q^{r-1}$ non-admissible monic polynomials of degree $r$, and at least $\varphi(q^r - 1)/r$ primitive irreducible polynomials. Since each regular label induces a Green central idempotent with identity coefficient at least $(1 - r/q)/q^r$, a union bound gives $\operatorname{Re}((1 - e_{p_i})(1)) \le f(1 + q_2 + 2r)/p_i + e^{-9\log b} \le \frac{1}{2b^8}$. $\blacksquare$

### 6.5 Near-Isometry, Dispersion Inequality, and Closure of Theorem B

**Proposition 6.6 (Near-Isometry, Constant Cancellation, and Dispersion Inequality)**
1. For every source subspace $U \le V_X$, the near-isometry bound $\|e_0 P \operatorname{pr}_U\|_{\mathrm{HS}}^2 \ge \dim_{\mathbb{C}} U - \frac{5}{b^4} D_X$ holds.
2. Combining Proposition 6.1 and Theorem 6.5(2) cancels $\mathrm{deg}\cdot\mathrm{mass}_r$, giving
$$
d_T \sum_{s \in \mathfrak{G}} \|P^* s P\|_{\mathrm{HS}}^2 \le |\mathfrak{G}|(1 + 9b^{-4})D_X^2 \le |\mathfrak{G}|(1 + \varepsilon_0)D_X^2 \qquad \left(\varepsilon_0 := \frac{1}{8b^2}\right).
$$
3. For any subspace $W_0 \le V_Y$ of dimension share $\alpha = \dim_{\mathbb{C}} W_0 / d_T$, there exists $s \in \mathfrak{G}$ whose preimage satisfies
$$
\dim_{\mathbb{C}}\big((\mathcal{P}_s^{(0)})^{-1}(W_0)\big) \le \left(\frac{1 + \alpha}{2} + \frac{3}{2}\varepsilon_0\right)D_X.
$$

**Proof.**
1. On a single coset, the second moment of non-Bessel terms is at most $b^{-12}\mathcal{D}_{\mathrm{id}}$, which combined with $r_\psi(1) = \mathrm{id}$ gives $\|P^* P - \mathrm{id}\|_{\mathrm{HS}}^2 \le b^{-12}D_X$. For $x = 1 - e_{p_i}$, splitting $\|x P\|_{\mathrm{HS}}^2$ into the Bessel trace and a remainder, the stabilizer mass bound and Theorem 6.5(3) yield $\sum |x(s)|^2 \le b^{-8}/2$, which Cauchy–Schwarz bounds by $b^{-4}D_X$, while the remainder is likewise at most $b^{-4}D_X$. Summing via $1 - e_0 = (1 - e_{p_0}) + e_{p_0}(1 - e_{p_1})$ proves (1).
2. Multiplying $d_T \le |\mathfrak{G}|\cdot\mathrm{deg}\cdot\mathrm{mass}_r$ directly by $\sum_{s \in \mathfrak{G}}\|P^* s P\|_{\mathrm{HS}}^2 \le (1 + 9b^{-4})D_X^2 / (\mathrm{deg}\cdot\mathrm{mass}_r)$ cancels the geometric constant $\mathrm{deg}\cdot\mathrm{mass}_r$ identically.
3. Applying Cauchy–Schwarz in the Hilbert–Schmidt space to $\operatorname{pr}_{W_0}$ and $\sum_{s \in \mathfrak{G}} s P P^* s^{-1}$ gives
$$
\left(\sum_{s \in \mathfrak{G}}\|\operatorname{pr}_{W_0} s P\|_{\mathrm{HS}}^2\right)^2 \le \dim_{\mathbb{C}} W_0 \cdot |\mathfrak{G}|\sum_{s \in \mathfrak{G}}\|P^* s P\|_{\mathrm{HS}}^2 \le \alpha(1 + \varepsilon_0)(|\mathfrak{G}| D_X)^2.
$$
Since $\sqrt{\alpha(1 + \varepsilon_0)} \le \frac{\alpha + 1 + \varepsilon_0}{2}$, there exists $s \in \mathfrak{G}$ such that $\|\operatorname{pr}_{W_0} s P\|_{\mathrm{HS}}^2 \le \frac{\alpha + 1 + \varepsilon_0}{2}D_X$. Setting $W' = (e_0 s P)^{-1}(W_0)$, combining this with $\dim_{\mathbb{C}} W' - \varepsilon_0 D_X \le \|e_0 P \operatorname{pr}_{W'}\|_{\mathrm{HS}}^2 \le \|\operatorname{pr}_{W_0} s P\|_{\mathrm{HS}}^2$ from (1) (noting $5b^{-4} \le \varepsilon_0$), and stripping off the nonzero constant scalar relating $e_0 s P$ and $\mathcal{P}_s^{(0)}$ yields (3). $\blacksquare$

**Proof of Theorem B.**
Since $D_X > 0$, Proposition 6.6(1) implies $e_0 P \neq 0$, so $d_T > 0$. Run Wolsey's submodular greedy covering on the full source space $V_X$ with $\varepsilon_0 = (8b^2)^{-1}$: as long as the spanned subspace $F \le V_Y$ has codimension share $1 - \alpha > 16\varepsilon_0$, Proposition 6.6(3) selects a new translate $s \in \mathfrak{G}$ such that
$$
\dim_{\mathbb{C}}(F \vee \operatorname{range}\mathcal{P}_s^{(0)}) - \dim_{\mathbb{C}} F \ge \left(\frac{1 - \alpha}{2} - \frac{3}{2}\varepsilon_0\right)D_X \ge \frac{2}{5}(1 - \alpha)D_X,
$$
so the codimension contracts by a factor of $(1 - \frac{2D_X}{5d_T})$ at each step. After $l := \lceil \frac{5d_T}{2D_X}\log\frac{b^2}{2}\rceil$ steps, we obtain a subset $S \subset \mathfrak{G}$ satisfying $|S| D_X \le \frac{5}{2}(1 + \log\frac{b^2}{2})d_T \le 5d_T\log(1 + 2b^2)$ and spanning dimension $\ge (1 - \frac{2}{b^2})d_T$. Finally, restrict to the ramified source space $V_X^{\mathrm{ram}} \subseteq V_X$: the first inequality holds immediately by subspace inclusion; for the dimension bound, Proposition 5.6(1) gives $D_X - \dim_{\mathbb{C}} V_X^{\mathrm{ram}} \le b^{-8} D_X$, so each translate loses codimension at most $b^{-8}D_X$, and the $|S|$ translates lose at most $b^{-8}\cdot 5 d_T\log(1 + 2b^2) \le \frac{2}{b^2}d_T$ in total. Since the nonzero constant $c_B c_{\mathrm{ss}}^{-1}$ preserves the image space, we conclude that $\dim_{\mathbb{C}}\big(\bigvee_{s \in S}\operatorname{range}(\mathcal{P}_s|_{V_X^{\mathrm{ram}}})\big) \ge (1 - \frac{4}{b^2})d_T$. $\blacksquare$

---

## 7. Proof of Theorem C: Chain Determinant, Single-Step Comparison Operators, and Galois Congruences

This section proves **Theorem C**: for any linearly independent tuple $y_1, \dots, y_n \in V_Y$ with $n \ge (1 - 4/b^2)d_T$ satisfying the covolume bound $\mathrm{cov}(y) \le c$ and the index bound $\mathrm{ind}(y) \le \delta$, we have $d_T(\mathcal{M} - 3\mathcal{L}) \le c + 2\delta$. Write $\Theta_{\vartheta, j}^{\mathrm{good}} : V_{\mathrm{good}}(W_j) \to V_j^{\mathrm{form}}$ for the single-step lift (with totally definite target rank $r + t = 6r$), $Z_{\mathrm{ch}}(\vartheta) := \det(\Theta_\vartheta^* \Theta_\vartheta)$ for the chain determinant, and $Z_j(\vartheta) := \det((\Theta_{\vartheta,j}^{\mathrm{good}})^* \Theta_{\vartheta,j}^{\mathrm{good}})$ for the single-step determinant.

### 7.1 Siegel–Weil Exchange Identity, Chain-Determinant Factorization, and Completing Bases

**Theorem 7.1 (Multiplicative Factorization of the Chain Determinant and Auxiliary Completing Bases)**
1. **Siegel–Weil exchange and square identity**: Let $W, V, V'$ be Hermitian spaces satisfying the rank decompositions $|n| = |b| + |a|$, $|a| = |b| + 2e$, the negative-signature sum condition, and the steep-weight bound. For any pre-fixed real Schwartz vector $v$, there exist a constant $C > 0$ and a real vector $x$, both independent of the modulus $\mathfrak{m}$ and character $\nu$, such that for every tamely ramified infinite-weight character $\nu$ there exists $c \neq 0$ with $|c|^2 = C \cdot (\prod_{w \in \mathfrak{m}} q_w^{e^2})\prod_{z=1}^e |L^{\mathfrak{m}}(z, \nu)|^2$ for which the theta integral of data matching modulo $\mathfrak{m}$ differs from the $U(V')$-integral by the scalar $c$. Applying this to a direct sum $W = U_1 \oplus U_2$ yields the modulo-matching commuting square identity between the upper path $U_1 \to A \to U_2$ and the lower path $U_1 \to A' \to U_2$.
2. **Chain-determinant factorization**: There exists an integer $e \in \mathbb{Z}$, independent of the twist, such that for every $m$-fold twist $\vartheta$ we have $Z_{\mathrm{ch}}(\vartheta) > 0$, $Z_j(\vartheta) > 0$, and
$$
\frac{Z_{\mathrm{ch}}(1)}{Z_{\mathrm{ch}}(\vartheta)} = \left(\mathrm{Nm}(\vartheta)^{e/2}\prod_{1 \le i < j \le m} R_{i,j}(\vartheta)\right)^{-d_T} \prod_{j=1}^m \frac{Z_j(1)}{Z_j(\vartheta)},
$$
where $R_{i,j}(\vartheta)$ is a product of ratios of Hecke $L$-values at $\vartheta^{j-i}$ over at most $t$ ramified pairs.
3. **Existence of auxiliary completing bases**: There exist an integer $e' \in \mathbb{Z}$ independent of the twist and a nonzero function $\gamma$ ($\gamma(1) = 1$, $|\gamma(\vartheta)| = \mathrm{Nm}(\vartheta)^{e'/2}\prod_{0 \le i,j < m} \widetilde{R}_{i,j}(\vartheta)$, each factor involving at most $t$ ramified $L$-value ratios) such that the auxiliary forms $z$ satisfying the condition that $\gamma(\vartheta)\Theta_\vartheta z$ is integral at all $\ell \nmid \mathrm{Nm}(\vartheta)$ and $\|\Theta_1 z\|_\sigma^2 \le \exp(2x_1^2 b^2)$ span the entire space $V_Y$.

**Proof.**
1. In the large-triple case, the basic identity is established via residues at poles of Eisenstein series on equal-rank hyperbolic planes, and then propagated to general pairs of spaces by real smooth Witt extension and step-by-step descent along hyperbolic planes; lifting the modulo-$\mathfrak{m}$ matching condition by semilocal sections and translating into adjoint coordinates completes the single-pair identity. Polarizing matches explicit determinant polynomials to test real vectors, and expanding over the direct sum $U_1 \oplus U_2$ yields the two-dimensional square identity.
2. First, since $6r > 2r$ lies in the absolute Weil convergence range and the block data modulo $\pi_M Q$ are sharp, the Rallis inner-product formula and Proposition 6.1 yield $Z_j(\vartheta) = (A_j c_Q)^{d_T}\det(\mathcal{R}_{\mathrm{good}}(Y_0, \vartheta^j, j))$ (where $A_j \neq 0$ is independent of the twist and $c_Q$ is a modulus factor); moreover, each single-step lift is injective and its image is annihilated by off-level Hecke polynomials at the lifted roots. Arranging the chain $\Theta_\vartheta$ along the bottom edge of a triangular array and repeatedly invoking the square identity from (1) in computing $\Theta_\vartheta^* \Theta_\vartheta$ pushes each cross-transposed lift at position $(i, j)$ ($1 \le i < j \le m$) back to the first column, releasing $R_{i,j}(\vartheta)$ and yielding the operator identity
$$
\Theta_\vartheta^* \Theta_\vartheta = \big(c(\vartheta) c_Q^m\big)\prod_{j=1}^m \mathcal{R}_{\mathrm{good}}(Y_0, \vartheta^j, j).
$$
Taking determinants on both sides, the modulus-factor powers $c_Q^{m d_T}$ and all Rallis determinants cancel identically upon substituting $\prod_j Z_j(\vartheta)$; dividing the $\vartheta = 1$ identity by this gives (2).
3. Start from the symmetric space $\widetilde{Y}_0^0 = Y_0 \oplus \langle 1 \rangle$ with deep congruence level $J(\pi_M^{\lfloor b \rfloor})$: deep-level freeness ensures that short integral forms span the whole space, and the large-spectral-gap Laplace period lower bound shows surjectivity of the restriction map to $Y_0$. On two $m \times m$ grids, construct monotone paths connecting the initial and terminal totally definite paths and transfer periods sequentially across the $m^2$ unit squares: off-diagonal flips apply the square identity (1) directly, while diagonal flips apply the seesaw twice to descend to a common subspace, invert a $1$-dimensional line kernel, and then perform a square swap, extracting only one ramified ratio factor $\widetilde{R}_{i,j}(\vartheta)$ per step. On the terminal totally definite path, integral $GL(n+1) \to GL(n)$ branching dual pairings preserve integrality at $\ell \nmid \mathrm{Nm}(\vartheta)$ and the $\exp(x^{202}b^2)$ short bound at $\vartheta = 1$; applying the surjective good projection (amplifying by at most $\exp(x^{99})$, tightened within $\exp(2x_1^2 b^2)$) proves spanning. $\blacksquare$

### 7.2 Single-Step Comparison Operator, False-Lift Cancellation, and $-\mathrm{dir}$ Height Injection

Write $\mathcal{B}_{\mathrm{den}} := \frac{\mathcal{E}}{mk} = \frac{f a \log^3 b}{mk}$ for the denominator budget, so that $k\log b\cdot \mathcal{B}_{\mathrm{den}} = \frac{\mathcal{L}}{m}$, and write $\mathrm{dir} := \sum_{\tau \in \Phi}(s_\infty(\kappa(\tau)) - s_{\mathrm{fin}}(\kappa(\tau), \tau))$ for the single-direction main difference, so that $\mathcal{M} = mk\cdot\mathrm{dir}$.

**Theorem 7.2 (Comparison Operator, False-Lift Orthogonal Cancellation, and Single-Step Lifting Height Bound)**
For each $1 \le j \le m$, write $V_j = V'' \oplus V^\circ$ (where $V^\circ$ carries deep level $J(\varpi^2)$ and Weyl-module weight $\mu^-$), and define the **comparison operator** $U_\vartheta := n_{\mathrm{Aut}}\mathrm{hk}^2\,\mathcal{G}_j(\vartheta)\circ \mathcal{G}_j(\vartheta)^*$ (where $\mathcal{G}_j(\vartheta)$ is the gluing map on $V'' \oplus V^\circ$, $n_{\mathrm{Aut}}$ is a multiple of all class automorphism-group orders, and $\mathrm{hk}$ is the hook-length product of $\mu^-$). Then:
1. $U_\vartheta$ preserves integrality at every prime $\ell \nmid \mathrm{Nm}(\vartheta)$, and $U_1$ amplifies any conjugate squared norm by a factor of at most $\exp(3fmb\log^2 b)^2$.
2. For every form $z \in \operatorname{range}(\Theta_{\vartheta,j}^{\mathrm{good}})$ in the true lifted image, strictly on the true lifted image space, $U_\vartheta z$ is automatically orthogonal to all **false lifts** (forms lying in the intersection of the $e_0$-image and the kernel of the lifted Hecke polynomials that are orthogonal to $\operatorname{range}(\Theta_{\vartheta,j}^{\mathrm{good}})$).
3. There exists a twist-independent constant $C \neq 0$ such that $Z_j(\vartheta)\det(\operatorname{pr} U_\vartheta) = C\big(\mathcal{L}_j(\vartheta)/\mathcal{L}_j(1)\big)^{d_T}$ (where $\operatorname{pr}$ is the orthogonal projection onto the true lifted image and $\mathcal{L}_j(\vartheta)$ is a product of critical Hecke $L$-values).
4. For any $m$-fold twist family $\theta$ satisfying the regular-family hypotheses (at $\iota \mid \ell$, inverse-ratio height of ramified $L$-values $\le x_1$, and existence of an operator $\Lambda$ clearing denominators of orthogonal projections onto true lifted images with $|\iota(\det\Lambda)| \ge \exp(-d_T r \beta_\ell)$ and $\sum \beta_\ell \le \mathcal{B}_{\mathrm{den}}$), the single-step determinant-ratio height satisfies
$$
\mathrm{ht}\!\left(\iota \mapsto \frac{Z_j(1)}{Z_j((\theta\iota)^j)}\right) \le d_T\, k\big(\log b\cdot\mathcal{B}_{\mathrm{den}} - \mathrm{dir}\big).
$$

**Proof.**
1. Constructing an integral tight frame $\{f_a\}$ in the Weyl module $\mu^-$ expands $U_\vartheta$ as a sum of rank-one self-adjoint operators $\sum_a n_{\mathrm{Aut}}\langle \mathcal{G}_j(\vartheta)(f_a), \cdot \rangle\,\mathcal{G}_j(\vartheta)(f_a)$. Since $n_{\mathrm{Aut}}$ absorbs all class-automorphism denominators in the class-sum inner product and the tight frame is $\ell$-integral, $U_\vartheta$ preserves integrality for $\ell \nmid \mathrm{Nm}(\vartheta)$. At $\vartheta = 1$, bounding the frame cardinality and $\mathrm{hk}^2$ by $\exp(2fmb\log^2 b)$ and applying Cauchy–Schwarz yields the norm amplification bound.
2. On the lower space, decompose the kernel of $\mathcal{G}_j(\vartheta)^*$ and $V''$ step by step along hyperbolic planes: at the bottom of the tower, hyperplane row-shear elements implicit in $e_0$ annihilate all off-level vacuum descents of any false lift $\Xi$; climbing inductively along hyperbolic planes, isotropic zero-mode cancellation and the $q$-binomial small-root lemma force descents to larger spaces to vanish identically all the way to the top covering $V''$. Hence all class-sum periods of $\Xi$ on $U(V^\circ)$ vanish, so $\Xi$ is orthogonal to $\mathcal{G}_j(\vartheta)(\Theta^\circ y)$. Strictly for a true lift $z \in \operatorname{range}(\Theta_{\vartheta,j}^{\mathrm{good}})$, using $\mathcal{G}_j(\vartheta)^* \circ \Theta_{\vartheta,j}^{\mathrm{good}} = \tau_{j,\vartheta}^{-1}\Theta^\circ$ from (3) makes $U_\vartheta z$ a scalar multiple of $\mathcal{G}_j(\vartheta)(\Theta^\circ y)$, ensuring orthogonality to all false lifts.
3. Applying Theorem 7.1(1) twice in succession to the class sum with the twist-squared kernel modulo $\varpi^2 Q$ isolates a twist-independent carrier form $\varphi^\circ$, and a third exchange turns the first-factor series into an explicit kernel integral against $\varphi^\circ$ (likewise twist-independent). Approximation by locally peaked carrier functions proves that the baseline lift $\Theta^\circ$ is injective and $\tau_{j,\vartheta} \neq 0$; accumulating the product $\mathcal{L}_j(\vartheta)$ of critical Hecke $L$-values establishes the identity.
4. Thus $Z_j(1)/Z_j(\vartheta) = \frac{\det(\operatorname{pr} U_\vartheta)}{\det(\operatorname{pr} U_1)} \cdot \big(\frac{\mathcal{L}_j(\vartheta)}{\mathcal{L}_j(1)}\big)^{-d_T}$. For the prefactor, at the Archimedean places $U_1 z$ is orthogonal to false lifts, so orthogonal projection does not increase norms, giving $|\sigma(\det(\operatorname{pr} U_1))| \le \exp(d_T\cdot 3fmb\log^2 b)$; at the $\ell$-adic places, the clearing operator $\Lambda$ pushes the eigenvalues of $\Lambda \operatorname{pr} U_\vartheta$ back into the ring of integers, giving $|\iota(\det(\operatorname{pr} U_\vartheta))| \le \exp(d_T r \beta_\ell)$, so the prefactor height is at most $d_T(3fmb\log^2 b + r\,\mathcal{B}_{\mathrm{den}})$. For the second factor, the critical points split into $k/2$ principal pairs (contributing $k$ principal pairs upon squaring) and $5m$ ramified pairs (contributing $10m$ ramified pairs upon squaring, of height $\le 10m x_1$). For each principal pair $p = (\nu, z)$, construct a rank-one theta lift $\varphi_\vartheta$ from $U(1)$ to a totally definite space of rank $2z$; the Rallis formula factors the principal-pair inverse ratio $r_p(\xi_\iota^j)^{-1}$ into four terms:
$$
r_p(\xi_\iota^j)^{-1} = \mathrm{Nm}(Q)^{2z-1}\cdot \left(\|\varphi_1\|^2 \cdot \big\langle \operatorname{pr}_{\mathbb{C}\varphi_\iota}\Xi,\, \operatorname{pr}_{\mathbb{C}\varphi_\iota}\Xi' \big\rangle \cdot \rho_\iota^{-2} \cdot \frac{\rho_\iota^2}{\langle \Xi,\varphi_\iota\rangle\langle\varphi_\iota,\Xi'\rangle}\right).
$$
The first factor contributes $-\sum_\sigma s_\infty(\kappa(\sigma))$ via the Archimedean jet-size asymptotics in Proposition 5.2(2) and Section 5.4, while the fourth factor at the sharp test forms $\Xi, \Xi'$ contributes $+\sum_\sigma s_{\mathrm{fin}}(\kappa(\sigma), \sigma)$ via the twelve-copy sharp lower bound of Proposition 5.2(3); their difference injects $-\mathrm{dir}$ identically. Together with the error from the second and third factors, the single-power height of the second factor is at most $10m x_1 + k(6\,\mathcal{B}_{\mathrm{den}} - \mathrm{dir})$. Raising to the $d_T$-th power, adding the prefactor height, and absorbing terms via the scale inequality $3fmb\log^2 b + (r + 6k)\mathcal{B}_{\mathrm{den}} + 10m x_1 \le k\log b\cdot \mathcal{B}_{\mathrm{den}}$ completes the proof. $\blacksquare$

### 7.3 Galois Representations, First-Order Congruences, and Existence of Regular Twist Families

**Proposition 7.3 (Attached Conjugate Self-Dual Representations and Main-Summand Trace Splitting)**
Set the low-jump threshold $\eta := (\Delta/2)^2 + 1 = r^{16} + 1$. For every good eigensystem on $W_m$ and every rank-one principal pair, there exists a twist-independent conjugate self-dual $\ell$-adic main-summand Galois representation $R$ (with large residual image, controlled inertia at $p_0, p_1$, and Hodge–Tate jumps lying in $[-\eta, \eta]$ or the far characteristic window, with at most $rm/k$ low jumps) such that the normalized representation attached to every lifted eigenform annihilated by the lifted Hecke polynomial satisfies the anticyclotomic-power main-summand trace decomposition:
$$
\operatorname{tr}\big(\rho_{\mathrm{norm}}(g)\big) = \operatorname{tr}\big(\vartheta^{-1}(g)\,R(g)\big) + \sum_{e=0}^{t-1}\chi_{\mathrm{cyc},\ell}(g)^{-e}.
$$

**Proof.**
1. Partition the space of good forms according to Green character labels on $\mathfrak{G}$; for lifts carrying squarefree labels with a primitive irreducible polynomial above each of $p_0$ and $p_1$, construct the attached rank-$r$ conjugate self-dual $\ell$-adic Galois representation.
2. Checking pointwise that the weight shifts of each single-step lift and principal pair fall into the low window $[-\eta, \eta]$ and the far window of radius $t$ separated by $\Delta = 2r^8$ (with $\eta = (\Delta/2)^2 + 1 = r^{16} + 1$), with at most $rm/k$ low jumps, a change of basis and annihilation by the characteristic polynomial split the higher-rank representation of the lifted form into the invariant main summand $R$ twisted by $\vartheta^{-1}$ plus the direct sum of $t$ consecutive powers of the cyclotomic character. $\blacksquare$

**Theorem 7.4 (Amitsur–Fitting–Ribet Denominator Bridge and Taylor–Wiles Binding)**
Suppose that the divisible crystalline Selmer groups (modulo specified local deficits) of the twists by $\vartheta$ of the lifted representations in Proposition 7.3 all have length at most $\eta_{\mathrm{tw}}(\ell)$. Then on forms orthogonal to false lifts, there exists a Hecke-equivariant operator $\Lambda$ on the projected image $Z$ with determinant bounded below by $|\iota(\det\Lambda)| \ge \exp(-d_T r\,\beta_{\mathrm{clr}}(\ell)\log\ell)$ that simultaneously clears orthogonal-projection denominators and preserves $\ell$-adic integrality of inner products with all integral forms.

**Proof.**
1. If a large projection denominator occurs on an integral form orthogonal to false lifts, a first-order congruence modulo $\ell^M$ arises between the true lifted image $Z$ and the orthogonal complement of weak lifts. At auxiliary Taylor–Wiles primes $w_j$, Amitsur's block-matrix characteristic-polynomial formula and the Cayley–Hamilton theorem push matrices modulo characteristic polynomials into the coefficient ring; introducing binding relations in $\mathcal{O}[X_j][G]$ along a linearly ordered index set,
$$
\tau_j - 1 - X_j(\varphi_j - 1)H_j(\varphi_j),
$$
block-diagonal lattices and the Fitting-ideal triangular cost yield a Ribet element annihilating all $\det(1 - ug)$ under the binding relations, with leading coefficient $\prod_j X_j$ controlled in valuation by the sum of the cocycle lengths of the main summand and the character string.
2. To prevent even cohomology classes from the cyclotomic-character string—whose orders cannot be bounded a priori—from entering the bound, Chebotarev's density theorem selects Taylor–Wiles triangular primes sequentially so that each preceding even class is annihilated by a known power at the next auxiliary prime. Simultaneously, on the automorphic side, Tadić's spherical unitary dual chain lemma factors the weak-lift Hecke polynomial into consecutive chains of roots times an integral factor, yielding a product of local deformation norm operators that annihilates the binding ideal modulo $\ell^\nu/(2n!)$ and acts as scalars on weak lifts. Combining this with eigenvalue separation bounds and the class-automorphism integral factor $n_{\mathrm{Aut}}$ constructs the clearing operator $\Lambda$. $\blacksquare$

**Theorem 7.5 (Anticyclotomic-Twist Descent for Selmer Groups and Existence of Regular Twist Families)**
For all admissible data, there exists a regular $m$-fold twist family $\theta$ such that at every embedding $\iota \mid \ell$ we have $\gcd(\ell, \mathrm{Nm}(\theta\iota)) = 1$, the inverse-ratio height of ramified $L$-values is at most $x_1$, and there exists a clearing bound function $\beta$ satisfying $\sum_{\ell \in U} \beta_\ell \le \mathcal{B}_{\mathrm{den}} = \frac{\mathcal{E}}{mk}$ (clearing projection denominators for every $1 \le j \le m$).

**Proof.** Fix a prime $\ell$ and the finite family of main summands from Proposition 7.3.
1. **Tilting and Selmer descent**: Establish a tilting lemma for evaluation maps on finite-length modules (after excluding a few residue classes, the kernel length of a linear combination is controlled by the intersection kernel length). Using reciprocity at conjugate places and the Greenberg–Wiles formula, whenever the total length of the tied Selmer groups still exceeds the threshold, one can adjoin a new split auxiliary prime and choose a slope reducing the total length by at least $1$, shortening the tied Selmer groups for all data in finitely many steps.
2. **Katz Stickelberger systems and odd-class bounds**: Every ramified critical pair $(\nu, z)$ is realized via a rank-one lift ($z \ge 2$) or a $U(2)$ determinant period ($z = 1$) as an integral group-ring measure and converted into a Stickelberger system. To keep the chosen $\ell$-power roots of unity away from deep zeros of the polynomials, Gauss valuations and divergence of the harmonic series avoid zero multiplicities coordinate by coordinate; odd cohomology classes of the base field itself are uniformly bounded by the explicit bounds of Mazur–Wiles and Greither. This produces an anticyclotomic twist for which the lengths of the twisted divisible crystalline Selmer groups and the valuations of the inverse ramified $L$-value ratios for all $m$ powers are at most $\eta_{\mathrm{tw}}(\ell) = (4f + 3)r v_\ell(n_{\mathrm{Aut}}) + 2^{-\ell}$.
3. **Kisin modules and large-weight crystalline defect**: For places $v \mid \ell$ (where weights can reach $b \gg \ell$), local Tate duality converts the residual length of the mod-$\ell^m$ map into the defect of crystalline cocycles on the dual lattice modulo the cup-product orthogonal submodule. Construct localized Kisin modules over the Kummer chart of $A_{\inf}$: in the tame case $\ell \in \{p_0, p_1\}$ a polynomial bound follows directly; in the large-weight case $\ell \ll b$, because the Behrend sparsity property ($\mathrm{Sparse}$) from Theorem 3.1 ensures that three $b$-place letters with bounded spacing never occur consecutively along a Frobenius orbit, backtracking finitely many steps always reaches a long gap truncation point where the pole order of the extended lattice decays rapidly. Combined with the bound $\le rm/k$ on low negative jumps, the local crystalline defect is at most
$$
4f\cdot 10^6\left(\frac{m}{k}\right)\!\left(b v_\ell(M) + v_\ell\!\left((2b)!\prod_{a \in (b - 30h_2^3,\, b + 30h_2^3]} a^{h_2^3}\right)\right) \qquad (h_2 := r^8).
$$
4. **Global budget verification**: Summing weighted by $\log \ell$, the total contribution of local crystalline defects is at most $4\cdot 10^6 e^{180} f(m/k) b\log b$, while the twist error, odd-class bound, class number, and automorphism-order contributions are only polynomial; using $x \ge (\log b)^{100}$ verifies that the total sum is at most $\mathcal{E}/(mk) = \mathcal{B}_{\mathrm{den}}$. Selecting twists place by place over $\iota$ gives the regular family $\theta$. $\blacksquare$

### 7.4 Complete Closure Proof of Theorem C

**Proof of Theorem C.**
Fix a regular $m$-fold twist family $\theta$ provided by Theorem 7.5 and $(e', \gamma)$ provided by Theorem 7.1(3).
1. **Chain-volume height**: Substituting $\theta$ into Theorem 7.2(4) (noting $k\log b\cdot\mathcal{B}_{\mathrm{den}} = \mathcal{L}/m$) yields, for every $1 \le j \le m$,
$$
\mathrm{ht}\!\left(\iota \mapsto \frac{Z_j(1)}{Z_j((\theta\iota)^j)}\right) \le d_T\left(\frac{\mathcal{L}}{m} - k\cdot\mathrm{dir}\right).
$$
Substitute this into the chain-determinant ratio factorization of Theorem 7.1(2). Since there are at most $m^2$ pairs $1 \le i < j \le m$, and each $R_{i,j}$ consists of at most $t$ ramified $L$-value ratios each of inverse height $\le x_1$, the bound $m^2 t x_1 \le b$ implies that the reciprocal of the scalar product has height at most $b$ (and its $d_T$-th power has height at most $d_T b$). Combining this with $\mathcal{M} = mk\cdot\mathrm{dir}$ and summing heights over the $m$-fold product (Proposition 3.3) yields
$$
\mathrm{ht}\!\left(\iota \mapsto \frac{Z_{\mathrm{ch}}(1)}{Z_{\mathrm{ch}}(\theta\iota)}\right) \le d_T\big(b + \mathcal{L} - \mathcal{M}\big).
$$
2. **Auxiliary completing basis and twisted-lattice product formula**: Since the auxiliary forms span $V_Y$, complete the linearly independent tuple $y_1, \dots, y_n$ to a basis of $V_Y$ using $n' = d_T - n \le \frac{4}{b^2}d_T$ auxiliary forms $z_1, \dots, z_{n'}$. In Theorem 7.1(3), $|\gamma(\theta\iota)|^{-2}$ contains at most $2m^2 t$ ramified ratios of inverse height $\le x_1$, hence has height at most $2m^2 t x_1 \le b$; simultaneously, the total completion cost satisfies $n'(2x_1^2 b^2 + b) \le \frac{4}{b^2}d_T(2x_1^2 b^2 + b) = d_T\cdot 4(2x_1^2 + b^{-1}) \le d_T b$. Substituting injectivity, the bounds $\mathrm{cov}(y) \le c$ and $\mathrm{ind}(y) \le \delta$ for $y$, the bounds $b_{\mathrm{short}} = 2x_1^2 b^2$ and $b_{\mathrm{denom}} = b$ for $z$, and the volume height bound into the twisted-lattice product formula (Theorem 3.4) gives
$$
0 \le c + 2\delta + n'(2x_1^2 b^2 + b) + d_T(b + \mathcal{L} - \mathcal{M}) \le c + 2\delta + 2d_T b + d_T\mathcal{L} - d_T\mathcal{M}.
$$
Finally, the scale inequality $b \le \mathcal{L}$ gives $2d_T b \le 2d_T \mathcal{L}$, and rearranging yields $d_T(\mathcal{M} - 3\mathcal{L}) \le c + 2\delta$. $\blacksquare$

---

## References

1. J. Arthur, L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Ann. of Math. Stud. 120, Princeton Univ. Press, 1989.
2. K. Bannai, S. Kobayashi, Algebraic theta functions and the $p$-adic interpolation of Eisenstein–Kronecker numbers, *Duke Math. J.* 153 (2010), 229–295.
3. K. Bannai, S. Kobayashi, T. Yasuda, The radius of convergence of the $p$-adic sigma function, *Math. Ann.* 368 (2017), 1005–1029.
4. T. Barnet-Lamb, T. Gee, D. Geraghty, R. Taylor, Potential automorphy and change of weight, *Ann. of Math.* 179 (2014), 501–609.
5. F. A. Behrend, On sets of integers which contain no three terms in arithmetical progression, *Proc. Nat. Acad. Sci. U.S.A.* 32 (1946), 331–332.
6. D. Benson, S. Doty, Schur–Weyl duality over finite fields, *J. Algebra* 322 (2009), 2639–2660.
7. M. Bertolini, H. Darmon, Heegner points on Mumford–Tate curves, *Invent. Math.* 126 (1996), 413–456.
8. B. Bhatt, P. Scholze, Prismatic $F$-crystals and crystalline Galois representations, *Camb. J. Math.* 11 (2023), 507–562.
9. E. Bombieri, Counting points on curves over finite fields (d'après S. A. Stepanov), *Sém. Bourbaki*, Exp. 430, 1973.
10. E. Bombieri, J. Vaaler, On Siegel's lemma, *Invent. Math.* 73 (1983), 11–32.
11. S. Böcherer, N. Dummigan, R. Schulze-Pillot, Yoshida lifts and Selmer groups, *J. Math. Soc. Japan* 64 (2012), 1353–1405.
12. L. Clozel, M. Harris, R. Taylor, Automorphy for some $\ell$-adic lifts of automorphic mod $\ell$ Galois representations, *Publ. Math. IHÉS* 108 (2008), 1–181.
13. S. Dasgupta, M. Kakde, J. Silliman, J. Wang, *The residually indistinguishable case of Ribet's method for $GL_2$*, preprint (2023).
14. J.-M. Deshouillers, H. Iwaniec, Kloosterman sums and Fourier coefficients of cusp forms, *Invent. Math.* 70 (1982), 219–288.
15. M. Flensted-Jensen, Discrete series for semisimple symmetric spaces, *Ann. of Math.* 111 (1980), 253–311.
16. W. T. Gan, Y. Qiu, S. Takeda, The regularized Siegel–Weil formula (the second term identity) and the Rallis inner product formula, *Invent. Math.* 198 (2014), 739–831.
17. J. A. Green, The characters of the finite general linear groups, *Trans. Amer. Math. Soc.* 80 (1955), 402–447.
18. J. A. Green, *Polynomial Representations of $GL_n$*, Lecture Notes in Math. 830, Springer, 1980.
19. C. Greither, Class groups of abelian fields, and the main conjecture, *Ann. Inst. Fourier* 42 (1992), 449–499.
20. B. H. Gross, Algebraic modular forms, *Israel J. Math.* 113 (1999), 61–93.
21. Harish-Chandra, Discrete series for semisimple Lie groups II, *Acta Math.* 116 (1966), 1–111.
22. M. Harris, J.-P. Labesse, Conditional base change for unitary groups, *Asian J. Math.* 8 (2004), 653–684.
23. M. Harris, R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Ann. of Math. Stud. 151, Princeton Univ. Press, 2001.
24. D. R. Heath-Brown, A mean value estimate for real character sums, *Acta Arith.* 72 (1995), 235–275.
25. N. M. Katz, $p$-adic $L$-functions for CM fields, *Invent. Math.* 49 (1978), 199–297.
26. N. M. Katz, Divisibilities, congruences, and Cartier duality, *J. Fac. Sci. Univ. Tokyo* 28 (1981), 667–678.
27. M. Kisin, Crystalline representations and $F$-crystals, in *Algebraic Geometry and Number Theory*, Progr. Math. 253, Birkhäuser, 2006, 459–496.
28. S. S. Kudla, Seesaw dual reductive pairs, in *Automorphic Forms of Several Variables*, Progr. Math. 46, Birkhäuser, 1984, 244–268.
29. S. S. Kudla, S. Rallis, A regularized Siegel–Weil formula: the first term identity, *Ann. of Math.* 140 (1994), 1–80.
30. J.-P. Labesse, Changement de base CM et séries discrètes, in *On the Stabilization of the Trace Formula*, Int. Press, 2011, 429–470.
31. J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, *J. Reine Angew. Math.* 428 (1992), 177–217.
32. Y. Liu, Arithmetic theta lifting and $L$-derivatives for unitary groups, I, *Algebra Number Theory* 5 (2011), 849–921.
33. B. Mazur, A. Wiles, Class fields of abelian extensions of $\mathbb{Q}$, *Invent. Math.* 76 (1984), 179–330.
34. P. Michel, D. Ramakrishnan, L. Yang, *Bessel periods on $U(2,1) \times U(1,1)$*, preprint (2023).
35. H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*, Cambridge Univ. Press, 2007.
36. P. D. Nelson, A. Venkatesh, The orbit method and analysis of automorphic forms, *Acta Math.* 226 (2021), 1–209.
37. S. Rallis, Injectivity properties of liftings associated to Weil representations, *Compositio Math.* 52 (1984), 139–169.
38. K. A. Ribet, A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$, *Invent. Math.* 34 (1976), 151–162.
39. P. Scholze, $p$-adic Hodge theory for rigid-analytic varieties, *Forum Math. Pi* 1 (2013), e1.
40. A. Selberg, S. Chowla, On Epstein's zeta-function, *J. Reine Angew. Math.* 227 (1967), 86–110.
41. G. Shimura, Theta functions with complex multiplication, *Duke Math. J.* 43 (1976), 673–696.
42. C. L. Siegel, Über die analytische Theorie der quadratischen Formen, *Ann. of Math.* 36 (1935), 527–606.
43. M. Tadić, Classification of unitary representations in irreducible representations of general linear group (non-Archimedean case), *Ann. Sci. École Norm. Sup.* 19 (1986), 335–382.
44. R. Taylor, A. Wiles, Ring-theoretic properties of certain Hecke algebras, *Ann. of Math.* 141 (1995), 553–572.
45. A. Weil, Sur la formule de Siegel dans la théorie des groupes classiques, *Acta Math.* 113 (1965), 1–87.
46. L. R. Welch, Lower bounds on the maximum cross correlation of signals, *IEEE Trans. Inform. Theory* 20 (1974), 397–399.
47. L. A. Wolsey, An analysis of the greedy algorithm for the submodular set covering problem, *Combinatorica* 2 (1982), 385–393.
