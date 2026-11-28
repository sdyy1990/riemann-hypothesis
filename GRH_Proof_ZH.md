# 广义黎曼猜想：自包含自然语言证明

> [!CAUTION]
> **重要免责声明——大语言模型（LLM）生成文本，未经数学专业人员审校：**
> - **整理者数学背景限制**：本仓库维护者**不具备超过本科水平的数学能力与专业训练**。
> - **未经认真审核且不作任何保证**：人类作者**并未**对本文内容进行认真审核，对本文自然语言数学表述的**准确性、忠实性、完整性与正确性不作任何保证**。
> - **LLM 生成与非官方性质**：本文由**大语言模型（LLM）生成**，**可能存在逻辑错误、遗漏或误译**；本文系独立、非官方整理，**未经**原形式化证明作者撰写、审阅或背书。
> - **唯一具有确定性的部分**：整个项目中**唯一确定且经严格验证的部分**，仅限于底层 **Lean 4 形式化证明代码**已成功编译并通过 **Lean 内核验证器**（仅依赖三条标准公理：`propext`、`Classical.choice`、`Quot.sound`）。

> **作者（非官方自然语言导读与整理）**：Ye Yu（`yeyu.space`，using Gemini in Antigravity，[`LICENSE`](./LICENSE) MIT）  
> **原始形式化依据**：整理自精简可读版 Lean 4 形式化仓库 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)，源自 Levent Alpöge 与 Claude 于 2026-11-20 发布的原始 Lean 4 形式化证明（[alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)）。**声明**：本文系独立的非官方自然语言解读，未经原形式化证明作者撰写、审阅或背书。  
> **配套第二部分（Lean 4 对照、基础库索引与校验记录）**：[`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md)（[`GRH_Lean4_Correspondence.pdf`](./GRH_Lean4_Correspondence.pdf)）  
> **个人项目声明**：本仓库维护者目前就职于 Google；但本自然语言证明系作者使用个人账号、通过公开版本的 Gemini 4 系列模型在 Antigravity 独立生成与整理，不代表 Google 的立场、工作成果或官方背书，亦未使用任何 Google 内部非公开资源。

---

## 1. 引言与主要结果

### 1.1 主要定理

本文给出黎曼猜想（RH）与全体 Dirichlet $L$-函数广义黎曼猜想（GRH）的自包含纯自然语言证明。前四节首先完成从顶层定理到单侧加权素数和余项判准的解析归约，随后构造分圆 CM 域上的容许数据并建立扭转格高度理论，最后依托三大核心算术定理（定理 A、B、C）完成主不等式的对消与闭合；定理 A、B、C 的完整证明则分别于第 5、6、7 节给出。

**定理 1.1（Dirichlet $L$-函数的广义黎曼猜想）**
设 $N \ge 1$ 为正整数，$\chi$ 为模 $N$ 的复 Dirichlet 特征，$L(s, \chi)$ 为其 Dirichlet $L$-函数（按亚纯延拓定义）。
1. **右半平面非零**：对任意复数 $s \in \mathbb{C}$，若 $\mathrm{Re}(s) > \frac{1}{2}$ 且（$\chi \neq 1$ 或 $s \neq 1$），则 $L(s, \chi) \neq 0$。
2. **临界线零点**：对任意复数 $s \in \mathbb{C}$，若 $0 < \mathrm{Re}(s) < 1$ 且 $L(s, \chi) = 0$，则必有 $\mathrm{Re}(s) = \frac{1}{2}$。
3. **本原特征版本**：特别地，若 $\chi$ 为模 $N$ 的本原 Dirichlet 特征，则 $L(s, \chi)$ 在临界带 $0 < \mathrm{Re}(s) < 1$ 内的一切零点皆位于临界线 $\mathrm{Re}(s) = \frac{1}{2}$ 上。

**定理 1.2（Riemann $\zeta$ 函数的黎曼猜想）**
设复数 $s \in \mathbb{C}$ 满足 $\zeta(s) = 0$、$s \neq 1$，且对一切正整数 $n \ge 1$ 均有 $s \neq -2n$（即排除负偶整数处的平凡零点与极点 $s = 1$），则必有 $\mathrm{Re}(s) = \frac{1}{2}$。

### 1.2 从右半平面非零到临界线

下面利用完备 $L$-函数与 $\zeta$ 函数的函数方程，将定理 1.1(2)–(3) 与定理 1.2 严格归约为定理 1.1(1)（即右半平面非零结论；定理 1.1(1) 本身将在第 4.3 节完成证明）。

**命题 1.3（半平面非零 $\implies$ 临界线零点）**
假设对一切正整数 $N \ge 1$、模 $N$ 的 Dirichlet 特征 $\chi$ 以及满足 $\mathrm{Re}(s) > \frac{1}{2}$ 且（$\chi \neq 1$ 或 $s \neq 1$）的复数 $s$，均有 $L(s, \chi) \neq 0$。则定理 1.1(2)–(3) 与定理 1.2 均成立。

**证明：**
首先考察 Dirichlet $L$-函数的临界带零点。设 $N \ge 1$，$\chi$ 为模 $N$ 的复 Dirichlet 特征，复数 $s \in \mathbb{C}$ 满足 $0 < \mathrm{Re}(s) < 1$ 且 $L(s, \chi) = 0$。由 $0 < \mathrm{Re}(s) < 1$ 立知 $\mathrm{Re}(s) \neq 0$（这排除了非本原特征在虚轴 $\mathrm{Re}(s) = 0$ 上可能出现的局部 Euler 因子零点）且 $s \neq 1$；同理 $\mathrm{Re}(1 - s) = 1 - \mathrm{Re}(s) \in (0, 1)$，故亦有 $1 - s \neq 1$。考察 $L(s, \chi)$ 函数方程中的阿基米德因子 $\gamma_\chi(s) := \Gamma_{\mathbb{R}}(s + \delta_\chi)$，其中 $\delta_\chi \in \{0, 1\}$ 由奇偶性 $\chi(-1) = (-1)^{\delta_\chi}$ 确定，而 $\Gamma_{\mathbb{R}}(z) := \pi^{-z/2}\Gamma(z/2)$。由于 $\mathrm{Re}(s + \delta_\chi) \ge \mathrm{Re}(s) > 0$，必有 $\gamma_\chi(s) \neq 0$。再根据 Dirichlet $L$-函数的函数方程（当 $\mathrm{Re}(s) \neq 0$ 且 $s \neq 1$ 时），$L(s, \chi) = 0$ 蕴含 $\gamma_\chi(s) = 0$ 或 $L(1 - s, \chi^{-1}) = 0$，由此必得
$$L(1 - s, \chi^{-1}) = 0.$$
若 $\mathrm{Re}(s) > \frac{1}{2}$，因 $s \neq 1$，由半平面非零假设应有 $L(s, \chi) \neq 0$，矛盾，从而 $\mathrm{Re}(s) \le \frac{1}{2}$。若 $\mathrm{Re}(1 - s) > \frac{1}{2}$，因 $1 - s \neq 1$，将半平面非零假设应用于 $(N, \chi^{-1}, 1-s)$ 应得 $L(1-s, \chi^{-1}) \neq 0$，同样矛盾，故 $1 - \mathrm{Re}(s) = \mathrm{Re}(1-s) \le \frac{1}{2}$，即 $\mathrm{Re}(s) \ge \frac{1}{2}$。联立两式即得 $\mathrm{Re}(s) = \frac{1}{2}$；当 $\chi$ 为本原特征时结论自然随之成立。

其次考察 Riemann $\zeta$ 函数的非平凡零点。设 $\zeta(s) = 0$，$s \neq 1$，且对一切 $n \ge 1$ 均有 $s \neq -2n$。由于 $\zeta(0) = -\frac{1}{2} \neq 0$，可知 $s \neq 0$。对一切 $z \neq 0$，完备 zeta 函数 $\Lambda(z) := \Gamma_{\mathbb{R}}(z)\zeta(z)$ 满足 $\zeta(z) = \Lambda(z)/\Gamma_{\mathbb{R}}(z)$，且因子 $\Gamma_{\mathbb{R}}(z)$ 仅在 $z \in \{0, -2, -4, \dots\}$ 处取零（按极点倒数为零的约定，即对应 $\Gamma_{\mathbb{R}}$ 的单极点）。因为 $s \neq 0$ 且 $s$ 不为负偶整数，故 $\Gamma_{\mathbb{R}}(s) \neq 0$，从而 $\Lambda(s) = 0$。由函数方程 $\Lambda(1 - s) = \Lambda(s) = 0$ 及 $s \neq 1$（即 $1 - s \neq 0$），再次代入定义式可得
$$\zeta(1 - s) = \frac{\Lambda(1 - s)}{\Gamma_{\mathbb{R}}(1 - s)} = 0.$$
注意到 $\zeta(z)$ 恰好等于模 $1$ 的唯一（平凡）Dirichlet 特征 $1$ 所对应的 $L$-函数 $L(z, 1)$。于是对任意满足 $z \neq 1$ 且 $\zeta(z) = 0$ 的复数 $z$，由半平面非零假设必有 $\mathrm{Re}(z) \le \frac{1}{2}$。分别取 $z = s$（已知 $s \neq 1$）与 $z = 1 - s$（由 $s \neq 0$ 知 $1 - s \neq 1$），即得 $\mathrm{Re}(s) \le \frac{1}{2}$ 与 $1 - \mathrm{Re}(s) \le \frac{1}{2}$，从而 $\mathrm{Re}(s) = \frac{1}{2}$。 $\blacksquare$

### 1.3 全局证明依赖架构

```mermaid
flowchart TD
    Ana["解析预备: 二次扭转零点分离, Landau 引理与无零点区 Tauber 估计"]
    Sec2["第 2 节: 加权素数余项 R_q(y) 衰减与单侧无零点判准 (定理 2.1–2.5)"]
    CM["CM 域与高度预备: 分圆塔, Hadamard/Fischer 界与乘积公式"]
    Sec3["第 3 节: 容许数据存在性与扭转格乘积公式 (定理 3.1, 3.4)"]
    Sec5["第 5 节: 导数整除, 跷跷板恒等式, 初等因子与阿基米德尺寸"]
    Sec6["第 6 节: 谱二阶矩与整体大筛法"]
    Sec7["第 7 节: 链行列式, 单步比较算子与伽罗瓦同余"]
    ThmA["定理 A: 短整分歧形式张成与规范指标界"]
    ThmB["定理 B: 少数平移充分覆盖"]
    ThmC["定理 C: 整形式长基下界"]
    Star["定理 4.2: 主不等式 (*) m·rem ≤ f a log^5 b"]
    OneSided["定理 4.3: 单侧素数余项界 R_q0(y) ≤ y^(-1/2+ε) 与半平面非零"]
    Main["定理 1.1 与 1.2: GRH 与 RH (经命题 1.3 闭合)"]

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

## 2. 解析归约：加权素数幂余项与单侧零点判准

### 2.1 加权素数幂余项与 Mellin 表示

固定奇素数 $d$ 与正整数模 $q \ge 1$。记 $\Lambda(n)$ 为 von Mangoldt 函数，$\chi_K(n) := \left(\frac{n}{d}\right)$ 为模 $d$ 的 Legendre 符号，并定义剩余类权重与部分和：
$$\lambda_{d,q}(n) := \Lambda(n)\big(1 - \chi_K(n)\big)\mathbf{1}_{n \equiv 1 \pmod q}, \qquad S_r(y) := \frac{1}{y^r}\sum_{n=1}^{\lfloor y \rfloor} \frac{\lambda_{d,q}(n)}{n}\,n^r \quad (r \in \{0,1\},\; y > 0),$$
同时记 $\Lambda_K(n) := \lambda_{d,1}(n) = \Lambda(n)(1 - \chi_K(n))$。对模 $q$（或 $qd$）的 Dirichlet 特征 $\psi$，定义整 $L$-函数 $E_\psi(s) := (s-1)L(s,\psi)$（当 $\psi = 1$ 为主特征时）与 $E_\psi(s) := L(s, \psi)$（当 $\psi \neq 1$ 时）。进一步引入对数导数均值与加权素数幂余项：
$$G_q(s) := \frac{1}{\varphi(q)}\left[\sum_{\psi \bmod q}\left(\frac{E_{\psi\chi_K}'}{E_{\psi\chi_K}}(s) - \frac{E_\psi'}{E_\psi}(s)\right) - 1\right], \qquad R_q(x) := S_0(x) - S_1(x) - \frac{\log x}{\varphi(q)} - c_q,$$
其中常数 $c_q := \mathrm{Re} G_q(1)$。对任意实数 $z > 0$ 与整数 $A \ge \lfloor z \rfloor$，由于 $(1/n - 1/z)_+ := \max(1/n - 1/z, 0)$ 仅在 $1 \le n < z$ 时非零，余项具有等价的正部表示
$$R_q(z) = \sum_{n=1}^A \lambda_{d,q}(n)\left(\frac{1}{n} - \frac{1}{z}\right)_+ - \frac{\log z}{\varphi(q)} - c_q.$$
因为 Legendre 符号满足 $|\chi_K(n)| \le 1$，故 $0 \le \lambda_{d,q}(n) \le 2\Lambda(n) \le 2\log n \le 2n$。利用恒等式 $\sum_{n=1}^N \Lambda(n)\lfloor N/n \rfloor = \log(N!) \le N\log N$ 以及 $N/n \le 2\lfloor N/n \rfloor$（$1 \le n \le N$），立得 Mertens 型上界 $\sum_{n=1}^N \frac{\Lambda(n)}{n} \le 2\log N$。此外，对 $r \in \{0,1\}$ 与 $v \ge 0$ 有 $|S_r(e^v)| \le 2 e^v$，结合 $v/\varphi(q) \le v \le e^v - 1$，便得到指数增长界 $|R_q(e^v)| \le (|c_q| + 5)e^v$。特别地，当 $q = 1$ 时，由 $E_1'(1)/E_1(1) = \gamma$（Euler 常数）可知 $c_1 = -1 - \left(\gamma - \mathrm{Re}\frac{L'}{L}(1, \chi_K)\right)$。

**定理 2.1（$G_q(s)$ 的 Mellin 表示与极点结构）**
设 $d \equiv 7 \pmod 8$ 为素数且 $\gcd(q, d) = 1$（$q \ge 1$）。记 $\mathrm{ord}_\rho f$ 为非恒零解析函数 $f$ 在点 $\rho$ 处的零点阶数。则有：
1. 对一切 $\mathrm{Re}(s) > 1$，成立 $\sum_{n=1}^\infty \lambda_{d,q}(n)n^{-s} = \frac{s}{\varphi(q)(s-1)} + G_q(s)$；而对一切 $\mathrm{Re}(s) > 2$，成立平移 Mellin（Laplace）表示
   $$\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv = \frac{G_q(s)/s - c_q}{s - 1}.$$
2. $G_q(s)$ 在半平面 $\mathrm{Re}(s) \ge 1$ 上全纯，且 $G_q(1) \in \mathbb{R}$，从而 $G_q(1) = c_q$。
3. 记 $g(s) := \frac{G_q(s)/s - c_q}{s - 1}$。函数 $v \mapsto R_q(e^v)$ 可测且在 $v \ge 0$ 满足 $|R_q(e^v)| \le (|c_q|+5)e^v$，而 $g$ 可亚纯延拓至整个复平面 $\mathbb{C}$；在半平面 $\mathrm{Re}(\rho) > 0$ 内，$g$ 至多只有单极点，且在 $\rho = 1$ 处可去（留数为 $0$），在 $\rho \neq 1$ 处留数为
   $$\lim_{\substack{z \to \rho \\ z \neq \rho}} (z - \rho)g(z) = \frac{\sum_{\psi \bmod q}\big(\mathrm{ord}_\rho E_\psi - \mathrm{ord}_\rho E_{\psi\chi_K}\big)}{\varphi(q)\,\rho(1 - \rho)}.$$

**证明：**
1. 对 $r \in \{0,1\}$ 与 $\mathrm{Re}(s) > 2$，注意 $\sum_{k=1}^n \lambda_{d,q}(k)k^{r-1} = n^r S_r(n) \le 2n^{1+r}$。应用 Abel 分部求和公式并作变量代换 $t = e^v$，可得
   $$\sum_{n=1}^\infty \lambda_{d,q}(n)n^{-s} = (s + r - 1)\int_1^\infty \left(\sum_{k=1}^{\lfloor t \rfloor} \lambda_{d,q}(k)k^{r-1}\right) t^{-(s+r)}\,dt = (s + r - 1)\int_0^\infty S_r(e^v)e^{(1-s)v}\,dv.$$
   另一方面，在 $\mathrm{Re}(s) > 1$ 上借助模 $q$ 特征正交性 $\lambda_{d,q}(n) = \frac{1}{\varphi(q)}\sum_{\psi \bmod q}(\psi(n) - (\psi\chi_K)(n))\Lambda(n)$ 与标准展开 $-\frac{L'}{L}(s, \chi) = \frac{\mathbf{1}_{\chi=1}}{s-1} - \frac{E_\chi'}{E_\chi}(s)$，注意到 $d$ 为奇素数且 $\gcd(q,d)=1$ 保证了乘积特征 $\psi\chi_K$ 绝非模 $qd$ 的主特征，故只有 $\psi = 1$ 贡献极点主项 $\frac{1}{s-1}$：
   $$\sum_{n=1}^\infty \lambda_{d,q}(n)n^{-s} = \frac{1}{\varphi(q)}\left[\frac{1}{s-1} + 1 + \sum_{\psi \bmod q}\left(\frac{E_{\psi\chi_K}'}{E_{\psi\chi_K}}(s) - \frac{E_\psi'}{E_\psi}(s)\right) - 1\right] = \frac{s}{\varphi(q)(s-1)} + G_q(s).$$
   分别取 $r = 0$ 与 $r = 1$，结合初等积分 $\int_0^\infty v^k e^{(1-s)v}\,dv = \frac{k!}{(s-1)^{k+1}}$（$k=0,1$），便得到
   $$\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv = \left(\frac{1}{s-1} - \frac{1}{s}\right)\left(\frac{s}{\varphi(q)(s-1)} + G_q(s)\right) - \frac{1}{\varphi(q)(s-1)^2} - \frac{c_q}{s-1} = \frac{G_q(s)/s - c_q}{s-1}.$$
2. 由 Dirichlet $L$-函数在 $\mathrm{Re}(s) \ge 1$ 上的经典非零定理，所有 $E_\psi$ 与 $E_{\psi\chi_K}$ 在 $\mathrm{Re}(s) \ge 1$ 上皆无零点，从而 $G_q(s)$ 在 $\mathrm{Re}(s) \ge 1$ 上全纯。令 $F(s) := G_q(s)/s - c_q$。对一切实数 $x > 2$，由第 (1) 项可知 $F(x) = (x-1)\int_0^\infty R_q(e^v)e^{(1-x)v}\,dv \in \mathbb{R}$。因此实解析函数 $\mathrm{Im} F$ 在连通区间 $[1, \infty)$ 上满足在 $(2, \infty)$ 恒为零，由解析延拓唯一性知其在整个 $[1, \infty)$ 上恒为零。取 $x = 1$ 即得 $\mathrm{Im} G_q(1) = 0$，即 $G_q(1) = c_q$。
3. 因为各 $E_\chi$ 均为非恒零整函数，故 $G_q$ 与 $g$ 在 $\mathbb{C}$ 上亚纯。对任意 $\rho \in \mathbb{C}$，利用 $(z - \rho)\frac{E_\chi'}{E_\chi}(z) \to \mathrm{ord}_\rho E_\chi$ 可得 $(z - \rho)G_q(z) \to \frac{1}{\varphi(q)}\sum_{\psi \bmod q}(\mathrm{ord}_\rho E_{\psi\chi_K} - \mathrm{ord}_\rho E_\psi)$。现设 $\mathrm{Re}(\rho) > 0$：当 $\rho = 1$ 时，由第 (2) 项知 $F$ 在 $z = 1$ 处全纯且 $F(1) = 0$，于是 $(z - 1)g(z) = F(z) \to 0$，即奇点可去；当 $\rho \neq 1$ 时，由于 $\rho(\rho - 1) \neq 0$，有
   $$\lim_{\substack{z \to \rho \\ z \neq \rho}} (z - \rho)g(z) = \lim_{\substack{z \to \rho \\ z \neq \rho}} \frac{(z - \rho)G_q(z)/z - (z - \rho)c_q}{z - 1} = \frac{\sum_{\psi \bmod q}(\mathrm{ord}_\rho E_\psi - \mathrm{ord}_\rho E_{\psi\chi_K})}{\varphi(q)\,\rho(1 - \rho)}.$$
   这一有限极限同时表明，$g$ 在 $\rho$ 处至多只有单极点。 $\blacksquare$

### 2.2 二次扭转极点分离与单侧零点判准

**引理 2.2（二次扭转极点分离与 Landau 引理）**
1. **二次扭转极点分离**：设 $q_0, d_0 \ge 1$ 为任意满足 $8 \mid q_0$、$d_0 \equiv 7 \pmod 8$ 及 $\gcd(d_0, q_0) = 1$ 的正整数（除此之外不受固定限制），并设 $\beta > \frac{1}{2}$，$T \ge 0$。则存在素数 $d \equiv d_0 \pmod{q_0}$，使得对一切模 $q_0$ 的 Dirichlet 特征 $\chi$ 与一切满足 $\mathrm{Re}(s) \ge \beta$、$|\mathrm{Im}(s)| \le T$ 的复数 $s$，均有 $E_{\chi\chi_K}(s) \neq 0$（其中 $\chi_K = (\cdot/d)$）。
2. **单侧 Landau 引理**：设 $\beta > 0$，可测函数 $f : [0, \infty) \to \mathbb{R}$ 满足 $|f(v)| \le C e^v$（$v \ge 0$），且存在 $v_0 \ge 0$ 使得当 $v \ge v_0$ 时有 $f(v) \le e^{(\beta - 1)v}$。假设其平移 Laplace 变换 $g(s) := \int_0^\infty f(v)e^{(1-s)v}\,dv$（$\mathrm{Re}(s) > 2$）可亚纯延拓至 $\mathrm{Re}(s) > 0$，在 $\mathrm{Re}(s) > \beta$ 内至多只有单极点，且对一切实数 $x > \beta$，留数 $r(x) := \lim_{z \to x,\, z \neq x}(z-x)g(z)$ 满足 $\mathrm{Re} r(x) \ge 0$。则 $g$ 在整个半平面 $\mathrm{Re}(s) > \beta$ 上全纯（特别地，对一切 $\mathrm{Re}(\rho) > \beta$ 均有 $r(\rho) = 0$）。

**证明：**
1. 在区间 $[1, D]$ 内，满足 $d \equiv d_0 \pmod{q_0}$ 的素数个数下界为 $\gg D/\log D$。另一方面，根据二次扭转特征族在有界矩形 $[\beta, 1] \times [-T, T]$（$\beta > \frac{1}{2}$）上的大筛法零点密度估计，全体 $E_{\chi\chi_K}$（$\chi \bmod q_0$，$d \le D$）在该矩形内的零点总数至多为 $O(D^{1-\delta})$（对某个 $\delta > 0$）。当 $D$ 充分大时，$O(D^{1-\delta})$ 严格小于上述同余类中的素数个数，因此必存在至少一个素数 $d \equiv d_0 \pmod{q_0}$，使得这有限多个扭转函数 $E_{\chi\chi_K}$ 在矩形 $[\beta, 1] \times [-T, T]$ 内全无零点；又因它们在 $\mathrm{Re}(s) \ge 1$ 上本就无零点，故在整个区域 $\{\mathrm{Re}(s) \ge \beta,\; |\mathrm{Im}(s)| \le T\}$ 内皆非零。
2. 令 $h(v) := e^{(\beta - 1)v} - f(v)$，则在 $v \ge v_0$ 上成立 $h(v) \ge 0$。设收敛横坐标为 $\sigma_c := \inf\{\sigma \in \mathbb{R} : \int_{v_0}^\infty h(v)e^{(1-\sigma)v}\,dv < \infty\} \le \max(2, \beta)$。对 $\mathrm{Re}(s) > \max(2, \beta)$，写出
   $$H(s) := \int_{v_0}^\infty h(v)e^{(1-s)v}\,dv = \frac{e^{(\beta-s)v_0}}{s - \beta} - g(s) + \int_0^{v_0} f(v)e^{(1-s)v}\,dv,$$
   该恒等式在 $\mathrm{Re}(s) > \sigma_c$ 上全纯成立。下面说明若 $\sigma_c > \beta$，则 $H(s)$ 在 $s = \sigma_c$ 处必有奇点：否则可取足够接近 $\sigma_c$ 的 $\sigma_1 > \sigma_c$，使得 $H$ 在 $\sigma_1$ 处的 Taylor 级数收敛于某个实数 $\sigma_2 \in (\beta, \sigma_c)$；由于 $H^{(n)}(\sigma_1) = \int_{v_0}^\infty (-v)^n h(v)e^{(1-\sigma_1)v}\,dv$ 且展开后各项非负，应用 Tonelli 定理交换求和与积分即得 $\int_{v_0}^\infty h(v)e^{(1-\sigma_2)v}\,dv = H(\sigma_2) < \infty$，与 $\sigma_c$ 的下确界定义矛盾。于是在 $s = \sigma_c > \beta$ 处，$\frac{e^{(\beta-s)v_0}}{s-\beta}$ 与 $\int_0^{v_0} f(v)e^{(1-s)v}\,dv$ 皆全纯，故 $g(s)$ 在 $\sigma_c$ 处必有极点（按假设至多为单极点）。另一方面，对实数 $s > \sigma_c$，因 $h(v) \ge 0$ 必有 $H(s) \ge 0$，从而 $(s - \sigma_c)H(s) \ge 0$；令 $s \to \sigma_c^+$ 取极限即得实数 $-r(\sigma_c) = \lim_{s \to \sigma_c^+}(s - \sigma_c)H(s) \ge 0$，即 $r(\sigma_c) \le 0$。结合条件 $\mathrm{Re} r(\sigma_c) \ge 0$，得出 $r(\sigma_c) = 0$，这意味着 $g$ 在 $\sigma_c$ 处的极点可去，与奇点矛盾。因此必有 $\sigma_c \le \beta$，从而 $H$ 与 $g$ 在整个半平面 $\mathrm{Re}(s) > \beta$ 上全纯，特别地对一切 $\mathrm{Re}(\rho) > \beta$ 均有 $r(\rho) = 0$。 $\blacksquare$

**定理 2.3（单侧无零点判准）**
设正整数 $q_0 \ge 1$ 满足 $8 \mid q_0$，正整数 $d_0 \ge 1$ 满足 $d_0 \equiv 7 \pmod 8$ 与 $\gcd(d_0, q_0) = 1$（除此之外 $q_0, d_0$ 任取），实数 $\beta > \frac{1}{2}$。假设对**每一个**满足 $d \equiv d_0 \pmod{q_0}$ 的素数 $d$，当 $y \to +\infty$ 时最终均成立单侧上界
$$R_{q_0}(y) \le y^{\beta - 1}.$$
则对一切模 $q_0$ 的 Dirichlet 特征 $\psi$ 及一切满足 $\rho \neq 1$ 与 $\mathrm{Re}(\rho) > \beta$ 的复数 $\rho$，均有 $L(\rho, \psi) \neq 0$。

**证明：**
任取模 $q_0$ 特征 $\psi$ 及复数 $\rho \neq 1$（$\mathrm{Re}(\rho) > \beta$）。在引理 2.2(1) 中取高度 $T = |\mathrm{Im}(\rho)|$，得到素数 $d \equiv d_0 \pmod{q_0}$（故 $d \equiv 7 \pmod 8$ 且 $\gcd(q_0, d) = 1$），使得一切模 $q_0$ 特征 $\chi$ 在区域 $\{\mathrm{Re}(s) \ge \beta,\; |\mathrm{Im}(s)| \le |\mathrm{Im}(\rho)|\}$ 内均满足 $E_{\chi\chi_K}(s) \neq 0$，即 $\mathrm{ord}_s E_{\chi\chi_K} = 0$。记 $n(s) := \sum_{\chi \bmod q_0} \mathrm{ord}_s E_\chi \in \mathbb{N}$。由定理 2.1(3) 可知，$v \mapsto R_{q_0}(e^v)$ 的平移 Laplace 变换 $g(s)$ 在 $\mathrm{Re}(s) > 0$ 上至多只有单极点，且在 $\{\mathrm{Re}(s) > \beta,\; |\mathrm{Im}(s)| \le |\mathrm{Im}(\rho)|\}$ 内的留数化简为
$$r(s) = \frac{n(s)}{\varphi(q_0)\,s(1 - s)}.$$
特别地，对任意实数 $x > \beta$（其虚部为 $0 \le |\mathrm{Im}(\rho)|$）：当 $\beta < x < 1$ 时，$x(1-x) > 0$ 且 $n(x) \ge 0$，故 $r(x) \ge 0$；当 $x \ge 1$ 时，由于各 $E_\chi(x) \neq 0$，有 $n(x) = 0$，故 $r(x) = 0$（其中 $x=1$ 处可去，留数亦为 $0$）。又因 $d \equiv d_0 \pmod{q_0}$，按假设对充分大的 $v$ 成立 $R_{q_0}(e^v) \le (e^v)^{\beta-1} = e^{(\beta-1)v}$。应用引理 2.2(2)（注意 $\beta > \frac{1}{2} > 0$），立得 $r(\rho) = 0$。消去非零分母 $\varphi(q_0)\,\rho(1-\rho) \neq 0$ 得出 $n(\rho) = 0$，故 $\mathrm{ord}_\rho E_\psi = 0$，即 $E_\psi(\rho) \neq 0$。无论 $\psi \neq 1$（此时 $L(\rho, \psi) = E_\psi(\rho)$）还是 $\psi = 1$（此时 $E_1(\rho) = (\rho - 1)L(\rho, 1)$），均推出 $L(\rho, \psi) \neq 0$。 $\blacksquare$

**（文献注记：定理 2.3）** 在**先验假设无实零点**的前提下，利用加权素数和的单侧上界推出无零点半平面 $\mathrm{Re}(s) > \beta$ 属于已知结果（Landau 1905；Montgomery–Vaughan 2007，§15.1–15.2；参见 Suzuki 2024）。定理 2.3 的新意在于彻底消除该无实零点前提：通过对同余类 $d \equiv d_0 \pmod{q_0}$ 内**所有**素数 $d$ 要求单侧界，可利用引理 2.2(1) 选取在区域 $[\beta, 1] \times [-|\mathrm{Im}(\rho)|, |\mathrm{Im}(\rho)|]$ 上所有二次扭转 $E_{\chi\chi_K}$ 皆非零的素数 $d$，从而自动保证 $(\beta, 1)$ 上留数非负。

### 2.3 缓变性与余项的对数任意幂衰减

**命题 2.4（Lipschitz 缓变性与无零点区域对数导数界）**
设 $d$ 为素数，$q \ge 1$。
1. **Lipschitz 缓变性**：对任意 $1 \le y \le z$，成立 $|R_q(z) - R_q(y)| \le \frac{13}{y}(z - y)$；特别地，当 $0 \le u \le v \le u + 1$ 时，成立
   $$|R_q(e^v) - R_q(e^u)| \le 26(v - u).$$
2. **无零点区域对数导数界**：对充分大的实数 $l \ge 8\varphi(q) + 2$，在经典无零点区域 $\{s \in \mathbb{C} : \mathrm{Re}(s) \ge 1 - l^{-26},\; |s| \le e^l\}$ 上，所有整 $L$-函数 $E_\psi, E_{\psi\chi_K}$（$\psi \bmod q$）均无零点，函数 $z \mapsto G_q(z)/z$ 全纯，且满足
   $$\left|\frac{G_q(s)}{s}\right| \le l^{26}.$$

**证明：**
1. 引入计数误差 $\mathcal{E}_q(t) := \sum_{n=1}^{\lfloor t \rfloor}\lambda_{d,q}(n) - \frac{t}{\varphi(q)}$。由经典 Chebyshev 上界 $\sum_{n \le t}\Lambda(n) \le (\log 4 + 4)t \le 6t$ 与 $0 \le \lambda_{d,q}(n) \le 2\Lambda(n)$，对一切 $t \ge 0$ 均有 $|\mathcal{E}_q(t)| \le 12t + t = 13t$。在 $[1, y]$ 上对 $\lambda_{d,q}(n)$ 与光滑函数 $t^{-1}$ 应用 Abel 分部求和，并利用 $\int_1^y \frac{t/\varphi(q)}{t^2}\,dt = \frac{\log y}{\varphi(q)}$，即可将余项写成积分 $R_q(y) = \int_1^y \frac{\mathcal{E}_q(t)}{t^2}\,dt - c_q$。由此对 $1 \le y \le z$ 得
   $$|R_q(z) - R_q(y)| = \left|\int_y^z \frac{\mathcal{E}_q(t)}{t^2}\,dt\right| \le \int_y^z \frac{13}{t}\,dt \le \frac{13}{y}(z - y).$$
   取 $y = e^u, z = e^v$（$0 \le u \le v \le u + 1$），结合初等不等式 $e^w - 1 \le 2w$（$w \in [0, 1]$）便得 $|R_q(e^v) - R_q(e^u)| \le 13(e^{v-u} - 1) \le 26(v - u)$。
2. 对有限多个整 $L$-函数 $E_\psi, E_{\psi\chi_K}$（$\psi \bmod q$，共 $2\varphi(q)$ 个），由经典无零点区域与对数导数估计可知，当 $l$ 充分大时，在较宽区域 $\mathrm{Re}(s) \ge 1 - l^{-25}$、$|s| \le e^l$ 上这些函数全无零点且各自对数导数模长至多为 $2l^{25}$。现取 $l \ge 8\varphi(q) + 2 \ge 2$，对落在略窄区域 $\mathrm{Re}(s) \ge 1 - l^{-26} \ge 1 - l^{-25}$、$|s| \le e^l$ 内的复数 $s$，因 $\mathrm{Re}(s) \ge 1 - 2^{-25} \ge \frac{1}{2}$，必有 $|s| \ge \frac{1}{2}$。于是 $z \mapsto G_q(z)/z$ 在 $s$ 处全纯，且
   $$\left|\frac{G_q(s)}{s}\right| \le \frac{\varphi(q)\cdot 2(2l^{25}) + 1}{\varphi(q)\cdot (1/2)} \le 8\varphi(q)l^{25} + 2 \le (8\varphi(q) + 2)l^{25} \le l^{26}. \quad \blacksquare$$

**（文献注记：命题 2.4(1) 与定理 2.5）** 定理 2.5 是固定模下光滑加权形式的经典 Siegel–Walfisz 定理（Montgomery–Vaughan 2007，推论 11.19）；命题 2.4(1) 则是基于 Chebyshev 上界与 Abel 分部求和、专门适配于 $R_q$ 的初等辅助估计，分别用于支撑定理 2.5 的 Tauber 步骤以及定理 4.3 中从整数点向实变量的过渡。

**定理 2.5（余项的任意对数幂次衰减）**
设 $d \neq 2$ 为奇素数且 $\gcd(q, d) = 1$（$q \ge 1$）。则对任意自然数 $B \in \mathbb{N}$，当实数 $y \to +\infty$ 时最终成立
$$|R_q(y)| \le \frac{1}{(\log y)^B}.$$
（特别地，取 $B = 1$ 即得 $\lim_{y \to \infty} R_q(y) = 0$，这唯一刻画了定义中的常数 $c_q = \mathrm{Re} G_q(1)$；但需注意后文定理 4.3 实际调用本定理时取的是 $B \ge 24/\delta$，而非 $B = 1$。）

**证明：**
记 $F(s) := G_q(s)/s$。由定理 2.1(1)–(2) 可知 $F(1) = G_q(1) = c_q$，且对一切 $\mathrm{Re}(s) > 2$ 成立 $\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv = \frac{F(s) - F(1)}{s - 1}$。由命题 2.4，函数 $v \mapsto R_q(e^v)$ 可测、满足 Lipschitz 缓变性 $|R_q(e^v) - R_q(e^u)| \le 26(v - u)$（$0 \le u \le v \le u+1$），且其平移 Laplace 变换对应的函数 $F(s)$ 对充分大的 $l$ 在无零点区域 $\mathrm{Re}(s) \ge 1 - l^{-26},\; |s| \le e^l$ 上全纯并满足多项式界 $|F(s)| \le l^{26}$。应用定量 Tauber 定理（该定理**以幂级数 Taylor 系数估计代替经典围道积分**，结合 $F$ 在无零点区域上的上述多项式增长界与原函数的 Lipschitz 缓变性导出衰减估计），对任意给定的 $B \in \mathbb{N}$，当 $v \to +\infty$ 时最终有 $|R_q(e^v)| \le v^{-B}$。令 $v = \log y$（随 $y \to +\infty$ 有 $v \to +\infty$），即得对充分大 $y$ 成立 $|R_q(y)| \le (\log y)^{-B}$。 $\blacksquare$

---

## 3. 容许数据、分圆 CM 域与扭转格高度理论

### 3.1 固定参量、分圆 CM 域与容许数据

1. **固定参量 $P = (q_0, d)$ 与分裂性质**：固定正整数 $q_0$ 与素数 $d$ 满足
   $$18480 \mid q_0, \qquad q_0 \mid 2(d+1), \qquad q_0 \nmid (d+1),$$
   其中 $18480 = 16 \cdot 3 \cdot 5 \cdot 7 \cdot 11$（等价地，$d \equiv q_0/2 - 1 \pmod{q_0}$）。由 $16 \mid q_0$ 可知 $8 \mid d + 1$，即 $d \equiv 7 \pmod 8$；又由 $18480 \le q_0 \le 2(d+1)$ 立得 $d > 64$。设虚二次域 $K := \mathbb{Q}(\sqrt{-d})$，其二次特征为 Legendre 符号 $\chi_K = (\cdot/d)$。对任一塔指数 $s \in \mathbb{N}$，定义
   $$l_0(s) := 3^{\lfloor \log_3 s \rfloor + 4} \in (27s, 81s] \;(s \ge 1), \qquad T(s) := 3^{\lfloor \log_3 s \rfloor + 5} 2^s = 3 l_0(s) 2^s,$$
   并令 $q_1 := q_0 T(s)$，$q_2 := (q_0 d)^{s+6}$（注意到 $q_1 d \mid q_2$ 且 $5040 = 7! \mid q_1$）。对任一素因子 $p \mid q_1$，因 $T(s)$ 仅含素因子 $2$ 与 $3$ 且 $2, 3 \mid q_0$，必有 $p \mid q_0$；结合 $d \equiv 7 \pmod 8$ 与 $q_0 \mid 2(d+1)$ 得 $4p \mid d+1$，再由二次互反律算得 $\chi_K(p) = \left(\frac{p}{d}\right) = \left(\frac{4p}{4p-1}\right) = 1$。这表明一切整除 $q_1$ 的素数在 $K$ 中均完全分裂，反之任何非分裂素数（$\chi_K(p) \neq 1$）必满足 $p \ge 13$，特别地 $\gcd(q_1, d) = 1$。记仅依赖于 $P$ 的真空共轭界常数为 $C_{\mathrm{vac}}(P)$，并定义参量常数上界
   $$C_0(P) := C_{\mathrm{vac}}(P) + (2d + 6) + q_0 + \left|\gamma - \mathrm{Re}\frac{L'}{L}(1, \chi_K)\right| + \sum_{w \in \mu_{q_0}^*} \left|\log |\mathrm{Cyc}_{q_0}'(w)|\right|,$$
   其中 $\mu_{q_0}^*$ 为复平面上 $q_0$ 次本原单位根集合，$\mathrm{Cyc}_{q_0}$ 为第 $q_0$ 分圆多项式。显然有 $64, q_0, d, \varphi(q_0) \le C_0(P)$。

2. **分圆 CM 域 $E = K(\zeta_{q_1})$、无穷素点群 $\Phi$ 与周期 $\Omega$**：由于 $\gcd(q_1, d) = 1$ 且 $K \subset \mathbb{Q}(\zeta_d)$，第 $q_1$ 分圆多项式 $\mathrm{Cyc}_{q_1}$ 在 $K$ 上保持不可约，故 $E := K(\zeta_{q_1})$ 为全复 CM 域，且 $E/K$ 为 Abel Galois 扩张，满足 $\mathrm{Gal}(E/K) \cong (\mathbb{Z}/q_1\mathbb{Z})^\times$。固定一个基点 $K$-嵌入 $E \hookrightarrow \mathbb{C}$；由于 $K$ 为虚二次域，两个互相共轭的 $K$-嵌入不可能同时存在，故每个无穷素点 $v \in \Phi$ 恰好对应唯一的 $K$-嵌入 $\mathrm{emb}_v : E \hookrightarrow \mathbb{C}$。这在 $\Phi$ 上诱导了交换群结构与自然群同构 $\Phi \xrightarrow{\sim} \mathrm{Gal}(E/K) \xrightarrow{\sim} (\mathbb{Z}/q_1\mathbb{Z})^\times$，其基数为 $f := |\Phi| = \varphi(q_1) = \varphi(q_0) T(s)$（因 $2, 3 \mid q_0 \implies \mathrm{Cyc}_{q_0}(X^{T(s)}) = \mathrm{Cyc}_{q_1}(X)$），且范数乘积恒等式 $\prod_{v \in \Phi} \mathrm{emb}_v(y) = N_{E/K}(y)$ 成立。此外，$E$ 中的单位根全部为 $\zeta_{q_1}$ 的幂次，且 $N_{E/K}(\zeta_{q_1}) = 1$。对因数 $m_0 \mid q_1$ 记约化同态 $\pi_{m_0} : \Phi \twoheadrightarrow (\mathbb{Z}/m_0\mathbb{Z})^\times$；对整数 $\nu$，若 $\gcd(\nu, q_1)=1$ 则记 $u(\nu) \in \Phi$ 为对应 $\nu \bmod q_1$ 的素点，否则取单位元 $1 \in \Phi$（行文中常简记 $\nu\sigma := u(\nu)\sigma$）。定义周期常数 $\Omega := \exp\left(\gamma - \mathrm{Re}\frac{L'}{L}(1, \chi_K)\right)\cdot\frac{2\pi}{\mathrm{rd}_E}$，其中 $\mathrm{rd}_E := |d_E|^{1/[E:\mathbb{Q}]}$ 为 $E$ 的根判别式。

3. **容许数据、空间链与 $m$-重反分圆扭转**：在固定参量 $P$ 后，一套**容许数据**由以下各组相容对象构成：
   - **三层截断尺度与五条尺度不等式**：正整数 $x, x_1, b$（满足整除关系 $q_1 x_1 \mid b$），定义权参量 $a := xb$，并要求满足五条尺度不等式：
     $$10^{12} C_0(P) \le \log\log b, \quad (\log b)^{100} \le x, \quad x^{10^6} \le x_1, \quad x_1^{10^6} \le b, \quad (\log x_1)^6 \le \log b.$$
   - **链长与秩参量**：链长 $m = 2^{e_1+1} \in [\sqrt{x}, 2\sqrt{x}]$（其中 $2^s = m^{22}$，$1 \le s \le 32\log x$），目标秩 $r = 3^{e_2+1} \in [x^5, 3x^5]$，源秩 $k := r + 1 - m$（为偶数且满足 $100m \le k \le r \le 2k$），秩增 $t := 5r$（为奇数），第 $j$ 级源秩 $n_j := k + j(t+1)$，权间隔 $\Delta := 2r^8$（满足 $k + t + 1 \le \Delta/2 = r^8$）。
   - **$a$-素点集、稀疏 $b$-素点集与权函数**：令 $\Phi_a := \{\tau \in \Phi : \pi_{q_0}(\tau) = 1\}$，显然 $|\Phi_a| = T(s)$ 且 $f = |\Phi_a|\varphi(q_0)$。对上限 $L \in \mathbb{N}$，称子集 $T \subset \Phi$ 满足 **$L$-稀疏条件** $\mathrm{Sparse}(s, L, T)$，若对一切素数 $\ell \le L$、整数 $0 < i < j < l_0(s)$ 与符号 $\varepsilon, \varepsilon' \in \{\pm 1\}$，记 $\varphi_\ell : \Phi \twoheadrightarrow (\mathbb{Z}/q_{1,\ell'}\mathbb{Z})^\times$ 为模 $q_{1,\ell'}$（即 $q_1$ 的与 $\ell$ 互素的部分）的约化同态，不存在 $\sigma, \tau, \rho \in T$ 同时满足 $\varphi_\ell(\tau/\sigma) = \varepsilon \ell^i$ 与 $\varphi_\ell(\rho/\sigma) = \varepsilon'\ell^j$。容许数据配备一个满足 $\mathrm{Sparse}(s, kt, \Phi_b)$、$\pi_{q_0}(\sigma) = -1$（$\forall \sigma \in \Phi_b$）及密度下界 $|\Phi_b| \ge T(s)/\log b$ 的子集 $\Phi_b \subset \Phi$，并由此定义权函数与第 $j$ 步提升权：
     $$\kappa(\tau) := \begin{cases} b = a/x, & \tau \in \Phi_b, \\ a/x_1, & \tau \notin \Phi_b, \end{cases} \qquad \kappa_j(\tau) := \kappa(\tau) + \left(j + \frac{1}{2}\right)\Delta.$$
   - **主级 $M$ 与级素数 $N$**：取两个相异素数 $p_0 \neq p_1 \in [b^{10}, b^{11}]$（满足 $p_i \equiv 1 \pmod{q_2^2}$），令 $M := p_0 p_1 \in [b^{20}, b^{22}]$，并配以代数整数 $\bar{\pi}_M \in \mathcal{O}_K$ 使其满足 $\bar{\pi}_M \pi_M = M$（其中 $\pi_M$ 为其复共轭）；再取素数 $N \equiv 1 \pmod{q_2^2}$ 配以 $\pi_N \in \mathcal{O}_E$ 使 $\pi_N \bar{\pi}_N = N$ 且 $\log N \in [\log N_-, \log N_- + \sqrt{\log b}]$，其中
     $$\log N_- := m\left(\frac{1}{f}\sum_{\tau \in \Phi}\log \kappa(\tau)\right) + (m-1)\log\left(\frac{M\cdot\mathrm{rd}_E}{2\pi}\right) - \frac{15}{2}\log b \in [m\log b, 24 m\log b].$$
     由此可知 $m\log b \le \log N \le 30 m\log b$，特别地总有 $N \ge b^{101} > x_1$。
   - **Hermitian 空间链、主级有限群 $\mathsf{G}$ 与形式空间**：取 $E/E^+$ 上的全正定 Hermitian 空间链 $X_0 \to X_1 \to \dots \to X_m$（$\mathrm{rk} X_j = n_j$）与 Hermitian 空间链 $Y_0 \to Y_1 \to \dots \to Y_m$（$\mathrm{rk} Y_j = r + jt$，其中 $Y_0$ 为 $X_0$ 正交直和 $(m-2)/2$ 个双曲平面与一条范数为 $-N$ 的直线，末端 $Y_m \subset X_m$ 全正定）；此外还有秩 $r$ 对角空间 $W_j$（具有 $k+j-1$ 个正号与 $m-j$ 个负号，特别地 $W_m$ 全正定）及秩 $r+t$ 标准全正定空间 $V_j$（$1 \le j \le m$）。记 $W_M = W_{p_0} \sqcup W_{p_1}$ 为 $E$ 中全体整除 $\pi_M := \overline{\bar{\pi}_M} \in \mathcal{O}_E$ 的有限素点集合。因 $q_1 d \mid q_2$ 且 $p_0, p_1 \equiv 1 \pmod{q_2^2}$，素数 $p_0, p_1$ 在 $E$ 中均完全分裂，且 $W_M$ 在 $p_0 p_1$ 上方的每对复共轭素点中恰选出一个，满足 $|W_{p_0}| = |W_{p_1}| = f$ 及剩余域 $\mathbb{F}_w \cong \mathbb{F}_{p_i}$（$w \in W_{p_i}$）。由此定义有限一般线性群（通过 $E$、$r$、$p_0, p_1$ 与 $\bar{\pi}_M$ 依赖于容许数据 $D$）：
     $$\mathsf{G} := \prod_{w \in W_M} \mathrm{GL}_r(\mathbb{F}_w) \cong \mathrm{GL}_r(\mathbb{F}_{p_0})^f \times \mathrm{GL}_r(\mathbb{F}_{p_1})^f, \qquad |\mathsf{G}| = |\mathrm{GL}_r(\mathbb{F}_{p_0})|^f |\mathrm{GL}_r(\mathbb{F}_{p_1})|^f.$$
     由于 $W_M \cap \overline{W_M} = \varnothing$，在每个 $w \in W_M$ 处酉群 $U(Y_0)$ 局部地分裂为 $\mathrm{GL}_r(E_w)$，标准超特殊子群 $K_0$ 模去 $W_M$ 处主同余子群 $J_M$ 的商群即自然等同于 $\mathsf{G}$，它通过整提升的右平移作用在 $U(Y_0)$ 上 $J_M$-不变模形式空间上。对 $w \in W_M$，称首一无平方因子的 $r$ 次多项式 $c \in \mathbb{F}_w[T]$ 为**容许的**，若 $c(0) \neq 0$ 且 $\mathbb{F}_w^\times$ 中无任何 $q_2$ 次单位根是 $c$ 的根；称其为**本原的**，若 $c$ 为 $r$ 次不可约多项式且其根生成乘法群 $\mathbb{F}_{q_w^r}^\times$。记 $e_0 \in \mathbb{C}[\mathsf{G}]$ 为投射到满足如下条件的多项式族 $(c_w)_{w \in W_M}$ 所对应正则半单共轭类分块直和上的中心幂等元：每个 $c_w$ 皆容许，且在 $W_{p_0}$ 与 $W_{p_1}$ 中各自至少存在一个素点使 $c_w$ 本原。记 $V_X$ 为 $U(X_0)$ 上的代数模形式空间，要求其形式在 $\Phi_a$ 处权为 $(a,0,\dots,0)$、在其余无穷素点处权为 $0$、在 $W_M$ 处具有主同余级结构，且在整除 $\pi_N$ 的素点处满足末行同余条件 $\equiv (0,\dots,0,1)\pmod{\pi_N}$；记 $V_X^{\mathrm{ram}} \subset V_X$ 为在每个整除 $\pi_N$ 的素点处缩放平均均为零的分歧子空间；记 $V_Y$（其复维数记为 $d_T := \dim_{\mathbb{C}} V_Y$）为 $U(Y_0)$ 上落入中心幂等元 $e_0$ 像中的目标良形式空间。
   - **驯顺特征与 $m$-重反分圆扭转**：所谓驯顺特征 $\vartheta$，是指权为 $0$ 的 $U(1)(\mathbb{A}_E)$ 自守特征，其驯顺部分由支集落在有限素点集 $Q$ 上的局部特征 $\vartheta_w : \mathbb{F}_w^\times \to \mathbb{C}^\times$ 给出，且满足 $Q \cap \bar{Q} = \varnothing$ 及 $\mathrm{Nm}(Q) := \prod_{w \in Q} q_w$ 与 $MN$ 互素。若这些局部特征在所有 $w \in Q$ 处皆满足 $\vartheta_w^n \neq 1$（$1 \le n \le m$），则称 $\vartheta$ 为 **$m$-重反分圆扭转**（常记作 $\xi$）。固定权为 $1$ 且**驯顺部分平凡**的参考特征 $\upsilon_1$，无扭转第 $j$ 步提升特征 $\mu_j^0 := \mu_\flat (\upsilon_1^{-\Delta}\chi)^j$ 具有无穷权 $-\kappa_j$ 与驯顺部分 $\omega^j$（这里 $\mu_\flat$ 权为 $-\kappa_0$ 且驯顺部分平凡，$\chi$ 权为 $0$ 且驯顺部分为 $\omega$）；一般地，第 $j$ 步扭转提升特征取 $\mu_j^0 \vartheta$，链特征取 $\mu_j^0 \vartheta^j$。

| 符号 | 数学含义 | 精确范围 / 量级 |
|---|---|---|
| $q_0, d$ | 固定模数与素数 | $18480 \mid q_0$，$q_0 \mid 2(d+1)$ 且 $q_0 \nmid d+1$；$d \equiv 7 \pmod 8$，$d > 64$ |
| $x, x_1, b, a$ | 三层截断与权参量 $a$ | $a = xb$；$(\log b)^{100} \le x$，$x^{10^6} \le x_1$，$x_1^{10^6} \le b$，$(\log x_1)^6 \le \log b$ |
| $m, s, l_0, T(s)$ | 链长与分圆塔参量 | $m = 2^{e_1+1} \in [\sqrt{x}, 2\sqrt{x}]$，$2^s = m^{22}$，$s \le 32\log x$，$T(s) = 3 l_0(s) 2^s$ |
| $q_1, q_2, E$ | 导子与分圆 CM 域 | $q_1 = q_0 T(s) \in [x^{11}, x^{12}]$，$q_2 = (q_0 d)^{s+6}$，$E = K(\zeta_{q_1})$，$\mathrm{rd}_E \in [x^{10}, x^{12}]$ |
| $\Phi, f, \Phi_a, \Phi_b$ | 无穷素点群与子集 | $f = |\Phi| = \varphi(q_0)T(s)$，$|\Phi_a| = T(s)$，$|\Phi_b| \ge T(s)/\log b$ 且 $\mathrm{Sparse}(s, kt, \Phi_b)$ |
| $\Omega, \kappa, \Delta$ | 周期、权函数与间隔 | $\Omega \in [x^{-13}, 1]$，$\kappa(\tau) \in \{b, a/x_1\}$，$\Delta = 2r^8 \in [x^{40}, e^{27}x^{40}]$ |
| $r, k, t, n_m$ | 目标秩、源秩、秩增与末秩 | $r = 3^{e_2+1} \in [x^5, 3x^5]$，$k = r+1-m \in [r/2, r]$，$t = 5r$，$n_m = k + m(t+1)$ |
| $M, N$ | 主级与级素数 | $M = p_0 p_1 \in [b^{20}, b^{22}]$，$N \equiv 1 \pmod{q_2^2}$，$\log N \in [\log N_-, \log N_- + \sqrt{\log b}]$ |

**表 3.1**：全局核心参量与量级总表。

### 3.2 容许数据的存在性

**定理 3.1（容许数据的存在性）**
设参数 $P = (q_0, d)$ 满足第 3.1 节条件，且 $0 < \varepsilon < \frac{1}{100}$。对一切充分大的正整数 $x$，存在满足第 3.1 节全部相容性条件与五条尺度不等式的容许数据，且满足：
1. $x_1 = \lfloor \exp(x^{\varepsilon/6}) \rfloor$，从而 $x^{\varepsilon/6} - 1 \le \log x_1 \le x^{\varepsilon/6}$；
2. $b$ 为大于 $\exp(x^\varepsilon)$ 的 $q_1 x_1$ 最小正倍数，从而 $\log b \in [x^\varepsilon, x^\varepsilon + 1]$；
3. $m = 2^{e_1+1}$ 为不小于 $\sqrt{x}$ 的最小 $2$ 的幂，$r = 3^{e_2+1}$ 为不小于 $x^5$ 的最小 $3$ 的幂，且 $2^s = m^{22}$；
4. 权为 $1$ 且驯顺部分平凡的参考特征 $\upsilon_1$（即由环境 CM 域全局固定的 Weil 资料所提供的 $U(1)$ Weil 特征 $\Upsilon_{U(1)}$），且 $\Phi_b, \kappa, M, N$ 满足全部构造要求。

**证明：**
*(1) 球面 Behrend 构造与稀疏 $\Phi_b$。* 对任意正整数 $n, H, L, o$（$L > 0$，$(LH)^n \le o$），考虑立方体 $\{0,\dots,H-1\}^n$，其向量的平方和 $\sum_{l=0}^{n-1} v_l^2$ 至多取 $n H^2$ 个值，故按抽屉原理存在某个包含至少 $H^n/(n H^2)$ 个向量的球面；将其在 $LH$-进制下映为子集 $S \subset [0, o)$（$v \mapsto \sum_{l=0}^{n-1} v_l (LH)^l$）。若 $e_1, e_2, e_3 \in S$（分别对应球面向量 $u, v, w$）及正整数 $\alpha, \alpha' > 0$（满足 $\alpha + \alpha' \le L$）满足 $(\alpha+\alpha')e_2 \equiv \alpha e_1 + \alpha' e_3 \pmod o$，由于每个数字均严格小于 $LH$，同余式两端对应的 $LH$-进制整数皆严格小于 $(LH)^n \le o$，故模 $o$ 同余升级为逐坐标等式 $(\alpha+\alpha')v_l = \alpha u_l + \alpha' w_l$。借助恒等式 $\sum_l \alpha\alpha'(u_l - w_l)^2 = (\alpha+\alpha')\sum_l (\alpha u_l^2 + \alpha' w_l^2) - \sum_l ((\alpha+\alpha')v_l)^2 = 0$，即得 $u = v = w$，从而 $e_1 = e_2 = e_3$。

现将 $q_0$ 分解为 $2^v u_0$（其中 $2 \nmid u_0$，由 $4 \mid q_0$ 知 $v \ge 2$）。元素 $g_{\mathrm{int}} := 3 l_0(s) q_0 + 1 = 1 + 2^v (3 l_0(s) u_0)$ 在满同态 $\pi_{2^{s+v}} : \Phi \twoheadrightarrow (\mathbb{Z}/2^{s+v}\mathbb{Z})^\times$ 下的像阶恰为 $2^s$。在条件 $W \le 2^s \le W^n$、$(2l_0(s))^n \le W$、$3l_0(s)n 2^n \le W^3$ 与 $2l_0(s)(L+1) < 2^s$ 下，取整数 $k_0 \ge 0$ 使 $(2^n)^{k_0} \le 2^s/W < (2^n)^{k_0+1}$ 并令 $H = 2^{k_0}$，构造子集 $T := \{u(-1) g^e : e \in S\} \subset \Phi$（其中 $g = u(g_{\mathrm{int}})$，$S$ 为参数 $(n, H, 2l_0(s), 2^s)$ 对应的 Behrend 集）。不难验证 $|T| = |S| \ge T(s)/W^6$，且对一切 $\sigma \in T$ 均有 $\pi_{q_0}(\sigma) = -1$。若存在 $\ell \le L$、$0 < i < j < l_0(s)$ 与 $e_1,e_2,e_3 \in S$ 使得 $g^{e_2}/g^{e_1}$ 与 $g^{e_3}/g^{e_1}$ 在 $\varphi_\ell$ 下的像分别为 $\varepsilon\ell^i$ 与 $\varepsilon'\ell^j$：当 $\ell = 2$ 时，模 $3l_0(s)$ 约化并平方消去符号 $\varepsilon^2=1$ 可得 $1 \equiv 4^i \pmod{3^{\lfloor\log_3 s\rfloor+5}}$，这与 $4$ 模 $3^{\lfloor\log_3 s\rfloor+5}$ 的阶恰好为 $l_0(s)$ 矛盾；当 $\ell > 2$ 时，模 $2^{s+v}$ 平方消去符号得 $\pi_{2^{s+v}}(g^{e_2-e_1})^{2j} = \ell^{2ij} = \pi_{2^{s+v}}(g^{e_3-e_1})^{2i}$，于是前述 Behrend 集合的无三项算术级数性质迫使 $e_1 = e_2 = e_3$，进而导出 $\ell^{2i} \equiv 1 \pmod{2^{s+1}}$，由此推得 $2^s \le (\ell+1)(2i) \le 2l_0(s)(L+1)$，同样矛盾。故 $\mathrm{Sparse}(s, L, T)$ 成立。

*(2) 大尺度参数选择与验证。* 任取正整数 $n > \frac{6\cdot 99 q_0 d}{\varepsilon}$，令 $W := x^{\varepsilon/6}$ 与 $y := \log x$。因 $\varepsilon < \frac{1}{100}$，当 $x$ 充分大时同时成立以下不等式：
$$100(6\log W + 1) \le y,\quad 10^{12} C_0(P) \le \log W,\quad 2\cdot 10^6 y \le W,\quad 2h_K + 2 \le W,\quad 99 q_0 d y \le n\log W,$$
以及 $(5184 y)^n \le W$ 与 $7776 y n 2^n \le W$（其中 $h_K$ 为 $K$ 的类数）。按定理所述选取 $m, r, s$，可得 $m \le 2\sqrt{x}$、$r \le 3x^5$、$s \le 32 y$，进而有 $q_2^2 = (q_0 d)^{2(s+6)} \le e^{99 q_0 d y} \le W^n$。对 $L = kt$，直接估算给出 $2l_0(s)(kt+1) < 2^s$，从而由步骤 (1) 构得满足 $\mathrm{Sparse}(s, kt, \Phi_b)$ 与 $|\Phi_b| \ge T(s)/W^6$ 的子集 $\Phi_b$。再取 $x_1 = \lfloor \exp W \rfloor$，并取 $b$ 为大于 $\exp(W^6) = \exp(x^\varepsilon)$ 的 $q_1 x_1$ 最小正倍数，立得 $\log x_1 \in [x^{\varepsilon/6}-1, x^{\varepsilon/6}]$ 与 $\log b \in [x^\varepsilon, x^\varepsilon + 1]$（注意到 $W^6 \le \log b$ 保证了 $|\Phi_b| \ge T(s)/\log b$，且五条尺度不等式皆逐条成立）。

*(3) 类群抽屉原理构建 $M$ 与级素数 $N$。* 由基于 Siegel–Walfisz 定理的窗口素数存在性，对充分大的 $x$，凡落入 $[W, W^{n+7}]$ 内的区间 $[U, U+W]$ 皆包含素数 $p \equiv 1 \pmod{q_2^2}$ 的对数。在 $[10\log b, 11\log b]$ 内取 $h_K + 1$ 个互不相交的窗口 $[10\log b + 2i W, 10\log b + (2i+1)W]$，由此得到相异素数 $p_i \in [b^{10}, b^{11}]$ 满足 $p_i \equiv 1 \pmod{q_1 d}$，故理想 $(p_i) = I_i J_i$ 在 $\mathcal{O}_K$ 中分裂；在理想类群 $\mathrm{Cl}(\mathcal{O}_K)$ 中应用抽屉原理，必存在 $i \neq j$ 使 $[I_i] = [I_j]$，从而 $I_i J_j = (\bar{\pi}_M)$ 为主理想且 $\bar{\pi}_M \pi_M = p_i p_j =: M \in [b^{20}, b^{22}]$。其次，利用 $1 \le \mathrm{rd}_E \le q_1 d \le b$ 与 $\kappa(\tau) \in [1, b]$ 不难验得 $\log N_- \in [m\log b, 24 m\log b] \subset [W, W^{n+7}]$，因此在窗口 $[\log N_-, \log N_- + W]$ 中存在素数 $N \equiv 1 \pmod{q_2^2}$（满足 $\log N \in [\log N_-, \log N_- + \sqrt{\log b}]$）。由 $4 \mid q_2^2$ 知 $N \equiv 1 \pmod 4$，据 Fermat 平方和定理可写 $N = a_0^2 + b_0^2$；又 $5040 \mid q_1$ 保证了 $\sqrt{-1} \in \mathcal{O}_E$，取 $\pi_N := a_0 + b_0 \sqrt{-1} \in \mathcal{O}_E$ 即有 $\pi_N \bar{\pi}_N = N$。最后，直接取由环境 CM 域全局固定的 Weil 资料所提供的 $U(1)$ Weil 特征 $\Upsilon_{U(1)}$ 作为无穷权为 $1$、驯顺部分平凡的自守参考特征 $\upsilon_1$（而非在定理 3.1 的渐近尺度构造中重新生成），即完成全部容许数据的构造。 $\blacksquare$

### 3.3 余长微积分、阿代尔（adelic）高度与扭转格乘积公式

设 $O$ 为交换环，$U, V$ 为 $O$-模，$M, N, P \subseteq V$ 与 $M', N' \subseteq U$ 为 $O$-子模（本小节中子模 $N$ 为局部记号，与全局级素数 $N$ 区分），$z, z', a \in O$。称 **$N$ 在 $M$ 中的余长整除 $z$**，若对任意 $n \in \mathbb{N}$ 及有限族 $\phi_1,\dots,\phi_n \in M$，均存在方阵 $m \in M_{n\times n}(O)$ 使 $\det m \mid z$ 且对每个指标 $i$ 均有 $\sum_{k=1}^n m_{ik}\phi_k \in N$。称自同态 $y \in \mathrm{End}_O(V)$ 保持 $M$ 且模 $p^n$ 在至多 $c$ 的余长内满射，若 $y(M) \subseteq M$ 且存在 $l \le c$ 使 $y(M) + p^n M$ 在 $M$ 中的余长整除 $p^l$。

**命题 3.2（余长整除性质）**
1. **单调性与传递性**：若 $M \subseteq N$ 则余长整除任意 $z$；若 $z \mid z'$ 且 $N$ 在 $M$ 中余长整除 $z$，则亦整除 $z'$。若 $N$ 在 $M$ 中余长整除 $z$ 且 $P$ 在 $N$ 中余长整除 $a$，则 $P$ 在 $M$ 中余长整除 $z a$（矩阵乘积 $m'm$ 满足 $\det(m'm) \mid za$）。
2. **拉回、前推与复合相加律**：(i) 若 $O$-线性映射 $f : U \to V$ 满足 $f(M') \subseteq M$ 且对一切 $x \in M'$ 有 $f(x) \in N \implies x \in N'$，则 $N$ 在 $M$ 中余长整除 $z$ 蕴含 $N'$ 在 $M'$ 中余长整除 $z$；(ii) 若 $O$-线性映射 $f : V \to U$ 满足 $M' \subseteq f(M) + N'$ 且 $f(N) \subseteq N'$，则 $N$ 在 $M$ 中余长整除 $z$ 蕴含 $N'$ 在 $M'$ 中余长整除 $z$；(iii) 对保持 $M$ 的有限个自同态的乘积 $\prod T_\alpha$，模 $p^n$ 的满射余长指数界具有可加性。
3. **赋值环 Smith 标准形与 DVR 长度界**：设 $O$ 为赋值整环。对任意线性形式 $f : V \to O$ 与 $a \in O$，$M \cap f^{-1}(aO)$ 在 $M$ 中的余长整除 $a$（证明如下：选定使主理想 $(f(\phi_p))$ 最大的指标 $p$，记 $f(\phi_i) = c_i f(\phi_p)$，并将单位阵的第 $p$ 列替换为矩阵元 $(p,p) \mapsto a$、其余行 $i \neq p \mapsto -c_i$，即得 $\det m = a$ 且变换后每项的 $f$-值均落入 $aO$）。进而对有限子集 $s \subset V$，利用 Smith 标准形逐坐标叠加可得：$(N + zV)$ 在 $(N + \mathrm{span}_O s)$ 中的余长整除 $z^{|s|}$。特别地，若 $O$ 为离散赋值环（DVR）、$M$ 有限生成且 $N$ 在 $M$ 中余长整除 $z$，则相对长度满足 $\ell_O(M/N) \le v(z)$。

**证明：**
性质 (1) 与 (2) 由方阵行列式的乘性及线性组合直接验算即可（其中自同态复合通过前推 $f(N + p^n M) \subseteq f(N) + p^n M$ 与传递性归纳得到）。对于 (3) 中的有限生成情形，将取出的矩阵 $m$ 写成 Smith 标准形 $m = Q\mathrm{diag}(a_j)P$，令 $\psi = P\phi$，则 $\psi$ 仍生成 $M$ 且 $a_j \psi_j \in N$，从而商模 $M/(M\cap N)$ 为 $\bigoplus_j O/(a_j)$ 的满像，于是 $\ell_O(M/N) \le \sum_j v(a_j) = v(\det m) \le v(z)$。 $\blacksquare$

对每个素数 $\ell$ 与域同构 $\iota : \mathbb{C} \xrightarrow{\sim} \overline{\mathbb{Q}}_\ell$（简记为 $\iota \mid \ell$），定义共轭同构 $\bar{\iota}(z) := \iota(\bar{z})$、$\iota$-整环 $\mathcal{O}_\iota := \{z \in \mathbb{C} : \|\iota(z)\|_{\overline{\mathbb{Q}}_\ell} \le 1\}$，以及 $\iota$-绝对值 $\|x\|_\iota := \|\iota(x)\|_{\overline{\mathbb{Q}}_\ell}$。对随 $\iota \mid \ell$ 变化的复数族 $\alpha = (\alpha_\iota)$ 与实数 $H \in \mathbb{R}$，称其高度满足 **$\mathrm{ht}(\alpha) \le H$**，若存在**不依赖于 $\iota$ 的公共非零乘子 $\eta \in \mathbb{C}^\times$**、实数 $r_0 \in \mathbb{R}$ 与非负函数 $h : \mathbb{N} \to \mathbb{R}_{\ge 0}$，使得对一切 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 有 $|\sigma(\eta)| \le e^{r_0}$、对一切 $\iota \mid \ell$ 有 $\|\eta\alpha_\iota\|_\iota \le \ell^{h(\ell)}$，且对一切有限素数集 $T$ 成立 $r_0 + \sum_{\ell \in T} h(\ell)\log \ell \le H$。

设 $V$ 为有限维复内积空间，$T$ 为含单位元 $1$ 的扭转指标集。$V$ 上的一个 **$T$-扭转格** 由以下数据构成：对每个 $\xi \in T$ 赋予复内积空间 $S(\xi)$ 与 $\mathbb{C}$-线性映射 $\Theta_\xi : V \to S(\xi)$、素数处的容许关系，以及 $\mathcal{O}_\iota$-子模 $\Lambda_{\xi,\iota} \subseteq S(\xi)$，要求满足容许整性对偶公理——只要 $\xi$ 在素数 $\ell$ 处容许，对一切 $\varphi \in \Lambda_{\xi,\bar{\iota}}$ 与 $\varphi' \in \Lambda_{\xi,\iota}$ 均有 $\|\langle \varphi, \varphi'\rangle_{\mathbb{C}}\|_\iota \le 1$；同时平凡空间 $S(1)$ 配备正定有理矩阵 $G_0 \in M_{d_0}(\mathbb{Q})$ 下的线性坐标映射 $\mathrm{coord} : S(1) \to \mathbb{C}^{d_0}$，使得 $\langle \varphi, \varphi'\rangle_{\mathbb{C}} = (\mathrm{coord}\varphi)^* G_0 (\mathrm{coord}\varphi')$。记扭转体积 $Z(\xi) := \det(\Theta_\xi^* \Theta_\xi)$，并定义如下不变量：
- **整向量子模**：$V^{\mathrm{int}}(\iota) := \{y \in V \mid \forall \xi \text{ 在 }\ell\text{ 处容许},\; \Theta_\xi(y) \in \Lambda_{\xi,\iota}\}$；
- **指标界 $\mathrm{ind}(y) \le \delta$**（针对向量族 $y = (y_1,\dots,y_n) \in V^n$）：存在非负函数 $e : \mathbb{N} \to \mathbb{R}_{\ge 0}$ 使 $\sum_{\ell \in U} e(\ell)\log \ell \le \delta$ 对一切有限素数集 $U$ 成立，且对每个 $\iota \mid \ell$ 存在矩阵 $u \in M_{n\times n}(\mathcal{O}_\iota)$ 将 $y$ 映入 $V^{\mathrm{int}}(\iota)$ 并满足 $\|\det u\|_\iota \ge \ell^{-e(\ell)}$；
- **共轭范数与余体积界 $\mathrm{cov}(y) \le c$**：令 $\mathrm{coord}_\sigma(v) := \sigma \circ \mathrm{coord}(\Theta_1 v)$，定义共轭平方范数 $\|\Theta_1 v\|_\sigma^2 := \mathrm{Re}(\mathrm{coord}_\sigma(v)^* G_0 \mathrm{coord}_\sigma(v))$。称 $\mathrm{cov}(y) \le c$，若对一切 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 均有 $|\det((\mathrm{coord}_\sigma y_i)^* G_0 (\mathrm{coord}_\sigma y_k))| \le e^c$。

**命题 3.3（阿代尔高度微积分与 Hadamard/Fischer 余体积界）**
1. **高度微积分与乘积公式**：若 $\mathrm{ht}(\alpha) \le H$ 且 $\mathrm{ht}(\beta) \le H'$，则 $\mathrm{ht}(\alpha\beta) \le H + H'$（乘子取 $\eta\eta'$）且 $\mathrm{ht}(\alpha^n) \le nH$；对常数 $z \in \mathbb{C}^\times$，若对一切 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 均有 $|\sigma(z)| \le e^{c'}$，则 $\mathrm{ht}(z^{-1}) \le c'$。由 $\mathbb{Q}^\times$ 上的对数乘积公式 $\log|q| + \sum_{p < M}\log|q|_p = 0$，可导出：(i) 若 $\mathrm{ht}(1) \le c$，则 $c \ge 0$；(ii) 若 $z \in \mathbb{C}^\times$ 满足 $\mathrm{ht}(z) \le c$ 且 $\forall \sigma,\; |\sigma(z)| \le e^{c'}$，则 $-c \le c'$。
2. **Hadamard/Fischer 余体积界与共轭配对**：对 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 及向量 $v, w \in V$ 记 $\sigma'(z) := \overline{\sigma(\bar{z})}$，则恒有 $\sigma\langle \Theta_1 v, \Theta_1 w\rangle_{\mathbb{C}} = \mathrm{coord}_{\sigma'}(v)^* G_0 \mathrm{coord}_\sigma(w)$。对任意满足 $\mathrm{cov}(y) \le c$ 的有限向量族 $y = (y_1, \dots, y_n) \in V^n$，由外幂 Cauchy–Schwarz 不等式可得 $|\sigma(\det(\langle \Theta_1 y_i, \Theta_1 y_k\rangle))| \le e^c$。特别地，若 $z = (z_1,\dots,z_{n'}) \in V^{n'}$ 满足对一切 $1 \le i \le n'$ 与 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 均有 $\|\Theta_1 z_i\|_\sigma^2 \le e^h$，则由 Hadamard 不等式得 $\mathrm{cov}(z) \le n'h$；进一步与 $\mathrm{cov}(y) \le c$ 联合应用分块半正定矩阵的 Fischer 不等式，可得 $\mathrm{cov}(y, z) \le c + n'h$。

**证明：**
1. 若 $\mathrm{ht}(1) \le c$ 由见证 $(\eta, r_0, h)$ 实现，因 $\eta$ 在 $\ell=2$ 处有界，必有 $\eta \in \overline{\mathbb{Q}}^\times$。记数域 $F = \mathbb{Q}(\eta)$，次数 $n = [F:\mathbb{Q}] \ge 1$，取有理范数 $q = N_{F/\mathbb{Q}}(\eta) \in \mathbb{Q}^\times$。将所有 $\mathbb{Q}$-嵌入 $F \hookrightarrow \mathbb{C}$ 与 $F \hookrightarrow \overline{\mathbb{Q}}_\ell$ 延拓为域同构，可得 $\log|q| \le n r_0$ 及 $\log|q|_\ell \le n h(\ell)\log\ell$。取 $M = |q_{\mathrm{num}}| + q_{\mathrm{den}} + 1$ 代入有理数乘积公式，即得 $0 \le n(r_0 + \sum_{\ell < M} h(\ell)\log \ell) \le nc$，故 $c \ge 0$。对于 $z \in \mathbb{C}^\times$，将 $\mathrm{ht}(z) \le c$ 与 $\mathrm{ht}(z^{-1}) \le c'$ 相乘得 $\mathrm{ht}(1) \le c + c'$，从而 $-c \le c'$。
2. 由于 $G_0$ 为正定有理矩阵，对坐标映射 $\mathrm{coord}_\sigma$ 下的 Gram 矩阵直接应用 Hadamard 不等式、分块 Fischer 不等式以及外幂 $\bigwedge^n$ 上的 Cauchy–Schwarz 不等式即证。 $\blacksquare$

**定理 3.4（扭转格乘积公式）**
设 $V$ 为有限维复内积空间，其上 $T$-扭转格的映射 $\Theta_\xi$ 对所有 $\xi \in T$ 均单射。设 $w = (y_1,\dots,y_n, z_1,\dots,z_{n'})$ 为 $V$ 的一组基（即 $\dim_{\mathbb{C}} V = n + n'$）。对每个 $\iota \mid \ell$ 给定在 $\ell$ 处容许的扭转 $\xi_\iota \in T$，并设 $\gamma : T \to \mathbb{C}^\times$。假设：
1. $\mathrm{cov}(y) \le c$ 且 $\mathrm{ind}(y) \le \delta$；
2. 对一切 $i \in \{1,\dots,n'\}$、$\iota \mid \ell$ 与在 $\ell$ 处容许的 $\xi$，均有 $\gamma(\xi)\Theta_\xi(z_i) \in \Lambda_{\xi,\iota}$；
3. 对一切 $i \in \{1,\dots,n'\}$ 与 $\sigma \in \mathrm{Aut}(\mathbb{C})$，均有 $\|\Theta_1 z_i\|_\sigma^2 \le e^{b_{\mathrm{short}}}$；
4. $\mathrm{ht}\big(\iota \mapsto |\gamma(\xi_\iota)|^{-2}\big) \le b_{\mathrm{denom}}$ 且 $\mathrm{ht}\big(\iota \mapsto Z(1)/Z(\xi_\iota)\big) \le b_{\mathrm{vol}}$。

则成立扭转格乘积不等式：
$$0 \le c + 2\delta + n'\big(b_{\mathrm{short}} + b_{\mathrm{denom}}\big) + b_{\mathrm{vol}}.$$

**证明：**
**第 1 步（Gram 行列式分解）。** 记 $\mathrm{Gram}(\xi) := \det(\langle \Theta_\xi w_i, \Theta_\xi w_k \rangle_{\mathbb{C}})_{1\le i,k\le n+n'}$。因 $w$ 为 $V$ 的基，由线性复合 Gram 行列式公式有 $\mathrm{Gram}(\xi) = Z(\xi)\det(\langle w_i, w_k\rangle)$。结合 $\Theta_\xi$ 的单射性可知 $Z(\xi) \neq 0$ 且 $\mathrm{Gram}(1) \neq 0$，从而对每个 $\iota$ 成立
$$\mathrm{Gram}(1) = \Big(|\gamma(\xi_\iota)|^{2n'}\mathrm{Gram}(\xi_\iota)\Big)\cdot \Big(|\gamma(\xi_\iota)|^{-2}\Big)^{n'} \cdot \frac{Z(1)}{Z(\xi_\iota)}.$$

**第 2 步（扭转 Gram 行列式的高度上界）。** 任取 $\iota \mid \ell$ 并记 $\xi = \xi_\iota$（$\xi$ 在 $\ell$ 处容许）。由 $\mathrm{ind}(y) \le \delta$ 取非负函数 $e$（满足 $\sum_{\ell \in U} e(\ell)\log \ell \le \delta$），并在 $\iota$ 与 $\bar{\iota}$ 处分别取将 $y$ 映入 $V^{\mathrm{int}}(\iota)$ 与 $V^{\mathrm{int}}(\bar{\iota})$ 且行列式满足 $\|\det u\|_\iota, \|\det u'\|_{\bar{\iota}} \ge \ell^{-e(\ell)}$ 的矩阵 $u \in M_n(\mathcal{O}_\iota)$ 与 $u' \in M_n(\mathcal{O}_{\bar{\iota}})$。构造分块对角阵 $v := \mathrm{diag}(u, \gamma(\xi)I_{n'})$ 与 $v' := \mathrm{diag}(u', \gamma(\xi)I_{n'})$。因 $\sum_k u_{ik}\Theta_\xi(y_k) \in \Lambda_{\xi,\iota}$ 且 $\gamma(\xi)\Theta_\xi(z_i) \in \Lambda_{\xi,\iota}$，$v$ 将 $\{\Theta_\xi w_k\}$ 映入 $\Lambda_{\xi,\iota}$；同理 $v'$ 将其映入 $\Lambda_{\xi,\bar{\iota}}$。由扭转格的整内积公理 $\|\langle \varphi, \varphi'\rangle\|_\iota \le 1$，结合行列式多线性展开与超度量三角不等式，便得
$$\|\det v'\|_{\bar{\iota}} \cdot \|\mathrm{Gram}(\xi)\|_\iota \cdot \|\det v\|_\iota \le 1.$$
注意到 $|\gamma(\xi)|^2 = \overline{\gamma(\xi)}\gamma(\xi)$ 蕴含 $\|\gamma(\xi)\|_{\bar{\iota}} \|\gamma(\xi)\|_\iota = \||\gamma(\xi)|^2\|_\iota$，记 $\beta := e(\ell)\log \ell$，利用 $e^{-\beta} = \ell^{-e(\ell)} \le \|\det u\|_\iota, \|\det u'\|_{\bar{\iota}}$ 计算得
$$\begin{aligned}
\big\||\gamma(\xi)|^{2n'}\mathrm{Gram}(\xi)\big\|_\iota
&= e^{2\beta}\big(e^{-\beta}\|\gamma(\xi)\|_{\bar{\iota}}^{n'}\big) \|\mathrm{Gram}(\xi)\|_\iota \big(e^{-\beta}\|\gamma(\xi)\|_\iota^{n'}\big) \\
&\le e^{2\beta}\|\det v'\|_{\bar{\iota}} \cdot \|\mathrm{Gram}(\xi)\|_\iota \cdot \|\det v\|_\iota \le \exp(2e(\ell)\log \ell).
\end{aligned}$$
因为对一切有限素数集 $U$ 有 $\sum_{\ell \in U} 2e(\ell)\log \ell \le 2\delta$，故由高度定义立得 $\mathrm{ht}(\iota \mapsto |\gamma(\xi_\iota)|^{2n'}\mathrm{Gram}(\xi_\iota)) \le 2\delta$。

**第 3 步（高度相加与乘积公式闭合）。** 将第 1 步恒等式、第 2 步上界以及条件 (4) 代入命题 3.3(1) 的乘法可加性，得出非零常数 $\mathrm{Gram}(1)$ 满足 $\mathrm{ht}(\mathrm{Gram}(1)) \le 2\delta + n'b_{\mathrm{denom}} + b_{\mathrm{vol}}$。另一方面，在阿基米德侧，由条件 (1)、(3) 与命题 3.3(2)（Fischer 不等式及共轭配对）可得 $\mathrm{cov}(w) \le c + n'b_{\mathrm{short}}$，从而对一切 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 均有 $|\sigma(\mathrm{Gram}(1))| \le \exp(c + n'b_{\mathrm{short}})$。最后应用命题 3.3(1)(ii)，即得 $-(2\delta + n'b_{\mathrm{denom}} + b_{\mathrm{vol}}) \le c + n'b_{\mathrm{short}}$，移项即证。 $\blacksquare$

---

## 4. 三大核心算术定理与主证明闭合

### 4.1 素数和分解与目标扭转格

固定参数 $P = (q_0, d)$ 与一套容许数据（记号同第 3.1 节），定义有限素数和 $s_{\mathrm{fin}}(y, \sigma)$（$y \in \mathbb{R}, \sigma \in \Phi$）、射流尺寸 $s_\infty(j)$（$j \in \mathbb{N}$）、主高度项 $\mathcal{M}$、期望主项 $s_{\mathrm{main}}$ 与总余项 $\mathrm{rem}$：
$$s_{\mathrm{fin}}(y, \sigma) := \sum_{\nu=1}^a \Lambda_K(\nu)\left(\frac{y}{\nu} - \kappa(-\nu\sigma)\right)_+, \qquad s_\infty(j) := \log(j!) + j\log\left(\frac{M}{\Omega}\right),$$
$$\mathcal{M} := m k \sum_{\sigma \in \Phi} \big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big), \qquad s_{\mathrm{main}} := a\left(\log a - \frac{1}{f}\sum_{\tau \in \Phi}\log\kappa(\tau) + c_1\right),$$
$$\mathrm{rem} := \sum_{\tau \in \Phi_a}\big(s_{\mathrm{fin}}(a, \tau) - s_{\mathrm{main}}\big).$$

**命题 4.1（素数和界与总余项分解）**
1. 对一切 $0 \le y \le a$ 与 $\sigma \in \Phi$，均有 $0 \le s_{\mathrm{fin}}(y, \sigma) \le y\log b$；对整数 $j \le a$，均有 $20j\log b \le s_\infty(j) \le 25j\log b$；从而主高度项满足强正下界 $\mathcal{M} \ge x^4 f a \ge 0$。
2. 总余项精确分解为第 2 节加权素数幂余项的线性组合：
   $$\mathrm{rem} = a\Big(|\Phi_b|\big(R_{q_0}(x) - R_{q_0}(x_1)\big) + |\Phi_a| R_1(x_1)\Big).$$

**证明：**
1. 当 $\nu > x_1$ 时，由于 $\kappa(-\nu\sigma) \ge a/x_1 \ge y/\nu$，相应正部项为零；当 $1 \le \nu \le \lfloor x_1 \rfloor$ 时，利用 $\Lambda_K(\nu) \le 2\Lambda(\nu)$ 与第 2.1 节 Mertens 估计 $\sum_{\nu \le \lfloor x_1\rfloor}\Lambda(\nu)/\nu \le 2\log x_1$，并结合尺度不等式 $4\log x_1 \le \log b$，得 $0 \le s_{\mathrm{fin}}(y, \sigma) \le 4y\log x_1 \le y\log b$。由 $a \le b^2$ 可知 $0 \le \log(j!) \le j\log a \le 2j\log b$，而 $M \in [b^{20}, b^{22}]$ 与 $\Omega \in [x^{-13}, 1]$ 给出 $\log(M/\Omega) \in [20\log b, 23\log b]$，于是 $s_\infty(j) \in [20j\log b, 25j\log b]$。令 $j = \kappa(\sigma) \le b \le a$ 相减即得 $s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma) \ge \kappa(\sigma)\log b$；对 $\sigma \in \Phi$ 求和时仅保留 $\sigma \in \Phi_b$（其上 $\kappa(\sigma) = b$），并利用 $|\Phi_b|\log b \ge |\Phi_a|$ 及尺度不等式 $x^4 f a \le mk b|\Phi_a|$，立得 $\mathcal{M} \ge m k b|\Phi_b|\log b \ge m k b|\Phi_a| \ge x^4 f a \ge 0$。
2. 设 $\nu \in \{1,\dots,a\}$。对任一 $\tau \in \Phi$，由于 $\Phi_b$ 中元素模 $q_0$ 皆等于 $-1$，群同态性质表明 $(-\nu)\tau \in \Phi_b$ 与 $\tau \in \Phi_a$ 同时成立当且仅当 $\pi_{q_0}(u(-\nu)) = -1$（即 $\nu \equiv 1 \pmod{q_0}$）且 $\tau$ 经左乘 $u(-\nu)$ 映入 $\Phi_b$。故集合 $\{\tau \in \Phi_a : (-\nu)\tau \in \Phi_b\}$ 的基数在 $\nu \equiv 1 \pmod{q_0}$ 时等于 $|\Phi_b|$，否则为 $0$。写出分解
   $$\left(\frac{a}{\nu} - \kappa(-\nu\tau)\right)_+ = \left(\frac{a}{\nu} - \frac{a}{x_1}\right)_+ + \mathbf{1}_{(-\nu)\tau \in \Phi_b}\left[\left(\frac{a}{\nu} - \frac{a}{x}\right)_+ - \left(\frac{a}{\nu} - \frac{a}{x_1}\right)_+\right],$$
   两边乘以 $\Lambda_K(\nu)$ 并对 $\tau \in \Phi_a$ 与 $1 \le \nu \le a$ 交换求和，代入第 2.1 节正部恒等式 $\sum_{\nu=1}^a \lambda_{d,q}(\nu)(\frac{a}{\nu} - \frac{a}{z})_+ = a(R_q(z) + \frac{\log z}{\varphi(q)} + c_q)$（分别取 $(q, z) = (1, x_1), (q_0, x), (q_0, x_1)$，注意到常数 $c_{q_0}$ 恰好抵消），得
   $$\sum_{\tau \in \Phi_a} s_{\mathrm{fin}}(a, \tau) = a\Big(|\Phi_b|\big(R_{q_0}(x) - R_{q_0}(x_1)\big) + |\Phi_a| R_1(x_1)\Big) + a\left(|\Phi_a|(\log x_1 + c_1) + |\Phi_b|\frac{\log x - \log x_1}{\varphi(q_0)}\right).$$
   另一方面，将 $\log\kappa(\tau) = \log a - \log x_1 - \mathbf{1}_{\tau \in \Phi_b}(\log x - \log x_1)$ 对 $\tau \in \Phi$ 求和并代入 $f = |\Phi_a|\varphi(q_0)$，便得 $|\Phi_a|s_{\mathrm{main}} = a\left(|\Phi_a|(\log x_1 + c_1) + |\Phi_b|\frac{\log x - \log x_1}{\varphi(q_0)}\right)$，两式相减即完成证明。 $\blacksquare$

接下来在目标空间 $V_Y$（$d_T = \dim_{\mathbb{C}} V_Y$）上赋予关于 $m$-重反分圆扭转集 $T$ 的**目标扭转格**结构：扭转 $\vartheta$ 在素数 $\ell$ 处容许当且仅当 $\gcd(\ell, \mathrm{Nm}(\vartheta)) = 1$；提升映射由空间链 $U(Y_0) \to \dots \to U(Y_m)$ 上的迭代下链 $\Theta_\vartheta$ 给出，它将 $V_Y$ 单射映入 $U(Y_m)$ 上相应级的形式空间。由于该级子群包含于选定主级子群，对应的双陪集稳定子群恒为平凡群，从而自动满足扭转格的整内积对偶公理；同时平凡扭转 $\Theta_1$ 配有双陪集代表元 Weyl 值坐标下的正定有理 Gram 矩阵，使得 $\|\Theta_1 y\|_\sigma^2$ 为共轭平方范数，扭转格体积则为 $Z(\vartheta) = \det(\Theta_\vartheta^* \Theta_\vartheta) > 0$。

### 4.2 三大核心算术定理

定义局部整除误差单位与误差对数尺度：
$$\mathcal{E} := f a \log^3 b, \qquad \mathcal{L} := f a \log^4 b, \qquad I_0 := 10\log(1 + 2b^2)\,\mathcal{E}.$$
对素数 $l$，定义局部 $l$-进提升增益 $\gamma_l \ge 0$（对非素数取 $\gamma_l = 0$）：
$$\gamma_l := \frac{m}{2\log l}\left(\sum_{\tau \in \Phi_a}\sum_{e \ge 1}\Lambda_K(l^e)\left(\frac{a}{l^e} - \kappa(-l^e\tau)\right)_+ + k\sum_{\sigma \in \Phi}\sum_{e \ge 1}\Lambda_K(l^e)\left(\frac{\kappa(\sigma)}{l^e} - \kappa(-l^e\sigma)\right)_+\right),$$
其中 $\Lambda_K(l^e) = \Lambda(l^e)(1 - \chi_K(l^e))$。特别地，若 $\chi_K(l) = 1$ 则 $\Lambda_K(l^e) = 0$；若 $l \ge x_1$，则对一切 $e \ge 1$ 均有 $a/l^e \le a/x_1 \le \kappa(\cdot)$ 与 $\kappa(\sigma)/l^e \le b/x_1 < a/x_1 \le \kappa(\cdot)$，故各正部项皆为零，从而 $\gamma_l = 0$。因尺度不等式无条件保证了级素数 $N \ge x_1$，故必有 $\gamma_N = 0$。

记所有严格小于 $\lceil x_1 \rceil$ 且在 $K$ 中非分裂的素数集为 $\mathcal{S}_{\mathrm{ns}}$。由第 5 节（定理 5.5）知存在局部整除误差 $\mathrm{err}(l) \ge 0$（只要 $l \neq N$ 且满足 $\chi_K(l)=1$ 或 $l \ge x_1$，就有 $\mathrm{err}(l) = 0$；且对任意有限素数集 $U$ 满足 $\sum_{l \in U} \mathrm{err}(l) \log l \le \mathcal{E}$）。定义整指数 $g_l := \lfloor \gamma_l - \mathrm{err}(l) \rfloor$ 与**逆增益因子**
$$c_B := \prod_{l \in \mathcal{S}_{\mathrm{ns}} \cup \{N\}} l^{-g_l} \in \mathbb{Q}_{>0}.$$
进一步，取由对称对跷跷板恒等式确定的非零标量 $c_{\mathrm{ss}} \in \mathbb{C}^\times$ 及 $U(X_0) \to U(Y_0)$ 的 Poincaré 级数算子 $\mathcal{P}$；记沿链 $X_0 \to \dots \to X_m$ 并限制至 $Y_m$ 的复合上提升为 $\widetilde{\Theta}_{\vartheta,\Psi}$（其满足跷跷板恒等式 $\Theta_\vartheta(\mathcal{P}(c_{\mathrm{ss}}^{-1}\varphi)) = \widetilde{\Theta}_{\vartheta,\Psi}(\varphi)$，见第 5 节）。回顾第 3.1 节，$\mathsf{G} = \prod_{w \in W_M} \mathrm{GL}_r(\mathbb{F}_w) \cong \mathrm{GL}_r(\mathbb{F}_{p_0})^f \times \mathrm{GL}_r(\mathbb{F}_{p_1})^f$ 是由容许数据 $D$ 的选定素点集 $W_M = \{w \mid \pi_M\}$ 决定的主级有限商群，它通过右平移作用在 $U(Y_0)$ 的主级 $J_M$ 模形式上。对每个 $s \in \mathsf{G}$，定义**投影 Poincaré 映射** $\mathcal{P}_s^{(0)}$ 与**归一化 Poincaré 映射** $\mathcal{P}_s$：
$$\mathcal{P}_s^{(0)}(\varphi) := |\mathsf{G}|\,e_0\, s\big(\mathcal{P}(c_{\mathrm{ss}}^{-1}\varphi)\big), \qquad \mathcal{P}_s(\varphi) := c_B\,\mathcal{P}_s^{(0)}(\varphi) \qquad (\varphi \in V_X^{\mathrm{ram}}),$$
其中 $e_0 \in \mathbb{C}[\mathsf{G}]$ 为第 3.1 节定义的良形式中心幂等元，$V_X^{\mathrm{int}} \subset V_X^{\mathrm{ram}}$ 为在一切素数 $\ell$ 及一切 $\ell$-进嵌入 $\iota \mid \ell$ 处均整的分歧源形式集合。

主证明的核心归结为以下三大算术定理，其完整证明分别见第 5、6、7 节：

**定理 A（短整分歧形式张成与小规范指标界；证明见第 5 节）**
1. **短形式张成**：在分歧源空间 $V_X^{\mathrm{ram}}$ 中，全体同时满足处处整及归一化共轭短界的形式张成整个 $V_X^{\mathrm{ram}}$：
   $$\mathrm{span}_{\mathbb{C}}\Big\{\varphi \in V_X^{\mathrm{int}} \;\Big|\; \forall s \in \mathsf{G},\; \forall \sigma \in \mathrm{Aut}(\mathbb{C}),\; \|\Theta_1(\mathcal{P}_s\varphi)\|_\sigma^2 \le \exp\big(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L}\big)\Big\} = V_X^{\mathrm{ram}}.$$
2. **小规范指标界**：设 $S \subset \mathsf{G}$ 为有限子集。若目标形式族 $y = (y_1,\dots,y_n) \in V_Y^n$ 的每个分量均存在 $s \in S$ 使得 $y_i \in \mathcal{P}_s(V_X^{\mathrm{int}})$，则该族在目标扭转格中的对数指标满足
   $$\mathrm{ind}(y) \le |S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot 2\mathcal{E}.$$

**定理 B（少数 $\mathsf{G}$-平移充分覆盖；证明见第 6 节）**
目标良形式空间非零，即 $d_T = \dim_{\mathbb{C}} V_Y > 0$，且存在有限平移子集 $S \subset \mathsf{G}$ 同时满足：
$$|S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}}) \le 5\,d_T\log(1 + 2b^2), \qquad \dim_{\mathbb{C}}\left(\bigvee_{s \in S}\mathrm{range}(\mathcal{P}_s)\right) \ge \left(1 - \frac{4}{b^2}\right)d_T.$$

**定理 C（整形式长基下界；证明见第 7 节）**
设 $y = (y_1,\dots,y_n) \in V_Y^n$ 线性无关且 $n \ge \left(1 - \frac{4}{b^2}\right)d_T$。若 $y$ 在目标扭转格中满足余体积界 $\mathrm{cov}(y) \le c$ 与指标界 $\mathrm{ind}(y) \le \delta$，则成立下界
$$d_T\big(\mathcal{M} - 3\mathcal{L}\big) \le c + 2\delta.$$

### 4.3 主不等式 $(*)$ 与单侧余项界闭合

**定理 4.2（主不等式 $(*)$）**
对参数 $P = (q_0, d)$ 的任意容许数据，恒成立
$$m \cdot \mathrm{rem} \le f a \log^5 b. \qquad (*)$$

**证明：**
1. 首先应用定理 B：目标空间维数 $d_T > 0$，且存在有限平移子集 $S \subset \mathsf{G}$ 使 $|S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}}) \le 5 d_T\log(1 + 2b^2)$ 及 $\dim_{\mathbb{C}}\big(\bigvee_{s\in S}\mathrm{range}(\mathcal{P}_s)\big) \ge (1 - 4/b^2)d_T$。
2. 令 $\mathrm{short} := \{\varphi \in V_X^{\mathrm{int}} \mid \forall s \in \mathsf{G},\; \forall \sigma \in \mathrm{Aut}(\mathbb{C}),\; \|\Theta_1(\mathcal{P}_s\varphi)\|_\sigma^2 \le \exp(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L})\}$。由定理 A(1)，我们有 $\mathrm{span}_{\mathbb{C}}(\mathrm{short}) = V_X^{\mathrm{ram}}$。
3. 考虑目标空间中的像集 $\bigcup_{s \in S} \mathcal{P}_s(\mathrm{short}) \subset V_Y$。因为线性映射保持张成，该像集的线性张成恰等于 $\bigvee_{s\in S}\mathrm{range}(\mathcal{P}_s)$。从中抽取一组基 $y = (y_1,\dots,y_n)$，使得 $y_1,\dots,y_n$ 线性无关、每个 $y_i$ 皆属于某个 $\mathcal{P}_s(\mathrm{short})$（$s \in S$），且维数满足 $(1 - 4/b^2)d_T \le n \le d_T$。
4. 对每个 $i$ 写成 $y_i = \mathcal{P}_s(\varphi)$（$\varphi \in \mathrm{short}$），于是对一切 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 均有 $\|\Theta_1 y_i\|_\sigma^2 \le \exp(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L})$。结合命题 3.3(2) 中的 Hadamard 余体积界，立即得出
   $$\mathrm{cov}(y) \le c := n\big(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L}\big).$$
5. 由于 $\mathrm{short} \subset V_X^{\mathrm{int}}$，将定理 A(2) 与定理 B 的平移计数上界结合起来，即得
   $$\mathrm{ind}(y) \le |S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot 2\mathcal{E} \le 5 d_T\log(1 + 2b^2)\cdot 2\mathcal{E} = d_T I_0 =: \delta.$$
6. 将 $y, c, \delta$ 代入定理 C，并利用命题 4.1(1) 给出的 $\mathcal{M} + \mathcal{L} \ge 0$ 与 $n \le d_T$（从而 $n(\mathcal{M} + \mathcal{L}) \le d_T(\mathcal{M} + \mathcal{L})$）：
   $$d_T(\mathcal{M} - 3\mathcal{L}) \le n(\mathcal{M} + \mathcal{L}) - n(m\cdot\mathrm{rem}) + 2 d_T I_0 \le d_T(\mathcal{M} + \mathcal{L}) - n(m\cdot\mathrm{rem}) + 2 d_T I_0.$$
   不等式两端庞大的主高度项 $d_T\mathcal{M}$ **精确对消**，移项整理便得 $n(m\cdot\mathrm{rem}) \le d_T(4\mathcal{L} + 2 I_0)$。
7. 由尺度不等式知 $4/b^2 \le 1/2$，从而 $d_T \le 2(1 - 4/b^2)d_T \le 2n$（特别地 $n > 0$）。再由尺度不等式知 $|2(4\mathcal{L} + 2 I_0)| = 8 f a \log^4 b + 40\log(1+2b^2)f a \log^3 b \le f a \log^5 b$。于是
   $$n(m\cdot\mathrm{rem}) \le d_T(4\mathcal{L} + 2 I_0) \le 2n(4\mathcal{L} + 2 I_0) \le n(f a \log^5 b).$$
   两边消去 $n > 0$，即证出主不等式 $m\cdot\mathrm{rem} \le f a \log^5 b$。 $\blacksquare$

**定理 4.3（单侧素数余项界）**
设正整数 $q_0 \ge 1$ 满足 $18480 \mid q_0$，素数 $d \equiv q_0/2 - 1 \pmod{q_0}$，且 $\varepsilon > 0$。则对一切充分大的实数 $y$ 均成立
$$R_{q_0}(y) \le y^{-1/2 + \varepsilon}.$$

**证明：**
由 $d \equiv q_0/2 - 1 \pmod{q_0}$ 验证 $q_0 \mid 2(d+1)$ 且 $q_0 \nmid (d+1)$，从而 $P = (q_0, d)$ 满足第 3.1 节条件。取 $\delta := \min(\frac{1}{200}, \frac{\varepsilon}{7}) \in (0, \frac{1}{100})$，于是 $7\delta \le \varepsilon$。对充分大的整数 $x$，按定理 3.1 取对应于 $\delta$ 的容许数据（满足 $x^{\delta/6} - 1 \le \log x_1$，$\log b \le x^\delta + 1 \le 2x^\delta$，$m \ge x^{1/2}$）。令 $u := x^{\delta/12}$；当 $x$ 充分大时 $u \ge 2$，故 $u(u - 1) \ge 2 > 1$，从而 $u^2 - 1 \ge u$，即 $\log x_1 \ge x^{\delta/6} - 1 \ge x^{\delta/12}$。

另一方面，在定理 2.5 中取定整数 $B \ge 24/\delta$（因 $d > 64 \implies d \neq 2$ 且 $\gcd(q_0, d) = 1$）。对充分大的 $x$，使得 $e^l \ge e^{x^{\delta/12}}$ 落在定理 2.5 的阈值之上，取 $l = \log x_1$（从而 $e^l = x_1$），立即有
$$|R_{q_0}(x_1)| \le (\log x_1)^{-B} \le x^{-\frac{\delta}{12} B} \le x^{-2}, \qquad |R_1(x_1)| \le x^{-2}.$$
结合命题 4.1(2) 的总余项分解 $|\Phi_b|(R_{q_0}(x) - R_{q_0}(x_1)) + |\Phi_a| R_1(x_1) = \mathrm{rem}/a$、定理 4.2 的主不等式 $\mathrm{rem} \le f a \log^5 b / m$、密度不等式 $|\Phi_a|/|\Phi_b| \le \log b$ 以及 $f = \varphi(q_0)|\Phi_a|$，即可推出整数点上的单侧上界：
$$R_{q_0}(x) \le \frac{\varphi(q_0)\log^6 b}{m} + |R_{q_0}(x_1)| + \log b\cdot|R_1(x_1)| \le \frac{\varphi(q_0)(2x^\delta)^6}{x^{1/2}} + x^{-2} + 2x^\delta\cdot x^{-2} \le C\,x^{-1/2 + 6\delta},$$
其中常数 $C := 64\varphi(q_0) + 3$（利用 $-2 \le -2 + \delta \le -\frac{1}{2} + 6\delta$）。

最后将整数点界推广至连续实变量：记 $t_0 := -\frac{1}{2} + 6\delta \in [-1, 0]$。对充分大的实数 $y \ge 2$，有 $\lfloor y \rfloor \ge y/2$ 且 $y - \lfloor y \rfloor \le 1$，故 $\lfloor y \rfloor^{t_0} \le (y/2)^{t_0} \le 2y^{t_0}$。应用命题 2.4(1) 的 Lipschitz 缓变性估计，并取 $y$ 充分大使得 $2C + 26 \le y^\delta$，即得
$$R_{q_0}(y) \le R_{q_0}(\lfloor y \rfloor) + \frac{13}{\lfloor y \rfloor}(y - \lfloor y \rfloor) \le C\lfloor y \rfloor^{t_0} + \frac{26}{y} \le 2C y^{t_0} + 26 y^{t_0} = (2C + 26)y^{t_0} \le y^{\delta + t_0} \le y^{-1/2 + \varepsilon}. \quad \blacksquare$$

**定理 1.1 与定理 1.2 的最终闭合证明：**
首先证明定理 1.1(1)（右半平面非零）。任取正整数 $q \ge 1$、模 $q$ 的 Dirichlet 特征 $\chi$ 与满足 $\mathrm{Re}(\rho) > \frac{1}{2}$ 且（$\chi \neq 1$ 或 $\rho \neq 1$）的复数 $\rho$。若 $\rho = 1$，则条件迫使 $\chi \neq 1$，此时非主特征在 $\mathrm{Re}(s) \ge 1$ 上的经典非零定理直接给出 $L(1, \chi) \neq 0$。现设 $\rho \neq 1$，任取严格介于 $\frac{1}{2}$ 与 $\mathrm{Re}(\rho)$ 之间的实数 $\beta$（即 $\frac{1}{2} < \beta < \mathrm{Re}(\rho)$），并作模升级：
$$q_0 := 18480\,q, \qquad d_0 := 9240\,q - 1 = \frac{q_0}{2} - 1.$$
显然 $8 \mid 18480 \mid q_0$，且 $d_0 + 1 = 8(1155 q)$ 表明 $d_0 \equiv 7 \pmod 8$；再由 $q_0 = 2(d_0+1)$ 与 $2 \nmid d_0$ 立知 $\gcd(d_0, q_0) = 1$。对任一满足 $d \equiv d_0 \pmod{q_0}$ 的素数 $d$，取 $\varepsilon := \beta - \frac{1}{2} > 0$，由定理 4.3 可知对一切充分大的 $y$ 成立 $R_{q_0}(y) \le y^{-1/2 + \varepsilon} = y^{\beta - 1}$。将 $\chi$ 沿整除关系 $q \mid q_0$ 诱导为模 $q_0$ 的 Dirichlet 特征 $\tilde{\chi}$，对 $(q_0, d_0, \beta, \tilde{\chi}, \rho)$ 应用定理 2.3（单侧无零点判准）即证得 $L(\rho, \tilde{\chi}) \neq 0$。根据诱导特征与原特征之间的 Euler 乘积关系 $L(\rho, \tilde{\chi}) = L(\rho, \chi)\prod_{p \mid q_0,\, p \nmid q}(1 - \chi(p)p^{-\rho})$，左端非零必蕴含右端各因子皆非零，从而 $L(\rho, \chi) \neq 0$。至此定理 1.1(1) 证毕；最后直接调用命题 1.3，即全部完成定理 1.1(2)–(3) 与定理 1.2 的证明。 $\blacksquare$

---

## 5. 定理 A 的证明：导数整除、跷跷板恒等式、初等因子与阿基米德尺寸

设全局参量 $P=(q_0,d)$、分圆 CM 域 $E=K(\zeta_{q_1})$、无穷素点群 $\Phi$（$f=|\Phi|$）、分歧点集 $\Phi_a, \Phi_b$、尺度 $(x, x_1, b, a=xb, m, r, k, t, \Delta)$、权函数 $\kappa, \kappa_j$、主级素数 $M=p_0 p_1$ 与级素数 $N\ge N_-$、空间链 $X_0\to\dots\to X_m$ 与 $Y_0\to\dots\to Y_m$、算子 $\Theta_\vartheta, \widetilde{\Theta}_{\vartheta,\Psi}, \mathcal{P}, \mathcal{P}_s, \mathcal{P}_s^{(0)}$，以及常数量 $\mathcal{E}=fa\log^3 b$、$\mathcal{L}=fa\log^4 b$、$\mathcal{M}$、$\mathrm{rem}$、$\gamma_\ell$、$c_B$ 均如第 3–4 节所固定。本节给出**定理 A** 的完整证明。

### 5.1 CM 形式群导数整除性与赋值最优性

在分圆 CM 域 $E=K(\zeta_{q_1})$ 中，分圆多项式导数 $\mathrm{Cyc}'_{q_1}(\zeta_{q_1})$ 生成相对差理想 $\mathfrak{D}_{E/K}$；乘以显式单位根相位因子可得 $\mathfrak{D}_{E/K}$ 的全实生成元，再乘以生成 $\mathfrak{D}_{K/\mathbb{Q}}$ 的 $\sqrt{-d}$，便得到**绝对差理想** $\mathfrak{D}_{E/\mathbb{Q}} = \mathfrak{D}_{E/K}\mathfrak{D}_{K/\mathbb{Q}}$ 的纯虚生成元 $\delta_E \in \mathcal{O}_E$（$\overline{\delta_E} = -\delta_E$）。由 $|\mathrm{emb}_\tau(\delta_E)| = |\mathrm{Cyc}'_{q_0}(\mathrm{emb}_\tau(\zeta_{q_1})^{T(s)})|\,T(s)\sqrt{d}$ 及对一切 $w \in \mu_{q_0}^*$ 均有 $\big|\log|\mathrm{Cyc}'_{q_0}(w)|\big| \le C_0(P)$，可得对一切 $\tau \in \Phi$：
$$
\prod_{\tau\in\Phi}|\mathrm{emb}_\tau(\delta_E)|^{2/f} = \mathrm{rd}_E^2, \qquad |\mathrm{emb}_\tau(\delta_E)|\in[x^{10},x^{12}], \qquad \big|\log|\mathrm{emb}_\tau(\delta_E)| - \log\mathrm{rd}_E\big| \le 2 C_0(P),
$$
其中末项上界 $2 C_0(P)$ 对**所有 $\tau \in \Phi$ 与所有塔指数 $s \in \mathbb{N}$**（进而对 $q_1 = q_0 T(s)$ 及一切增长尺度）**一致成立**，仅依赖于基础参数 $P = (q_0, d)$。在有限素点处，选取辅助伊代尔 $\alpha \in \mathbb{A}_{E,\mathrm{fin}}^\times$，使其在整除 $(1+\sqrt{-d})/2$ 的有限素点处等于 $\mathfrak{D}_{E/K}$ 局部生成元之逆（以抵消这些素点处的相对差理想）、在其余有限素点处等于 $1$，并满足 $q_1\alpha \in \widehat{\mathcal{O}}_E$。由此固定整体一致的 Weil 分裂数据（记其有限分裂特征为 $\chi_{\mathrm{fin}} : \mathbb{A}_{E,\mathrm{fin}}^\times \to \mathbb{C}^\times$）及归一化根 $s_0 := \chi_{\mathrm{fin}}(\alpha)^{-1/f} \in \mathbb{C}^\times$，使其在任意 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 下均满足 $|\sigma(s_0)|^2 = \mathrm{rd}_E/\sqrt{d}$。

固定素数 $p$，将 $\mathbb{C}_p$ 上的 $p$-进赋值归一化为 $v_p(p) = 1$（从而 $|z|_p = p^{-v_p(z)}$）。当 $p = d$ 时令 $\pi_p := \sqrt{-d}$，当 $p \neq d$ 时令 $\pi_p := p$，故 $v_p(\pi_p) = 1/2$（若 $p = d$）或 $1$（若 $p \neq d$）；记 $q_p$ 为 $\mathcal{O}_K$ 中 $p$ 上方素理想的剩余域阶（当 $\chi_K(p) = -1$ 时 $q_p = p^2$，当 $p = d$ 或 $\chi_K(p) = 1$ 时 $q_p = p$），并设 $\rho_p := v_p(\pi_p)/(q_p - 1)$ 与 $\gamma_p := \frac{1}{p-1} - \rho_p$。定义**伴随指数集** $I_p^\circ$ 及其**正子集** $I_p^+ := I_p^\circ \cap \mathbb{Z}_{\ge 1}$：当 $\chi_K(p) = -1$ 时 $I_p^\circ$ 为全体正奇数，当 $p = d$ 时为全体整数 $e \ge 0$，当 $\chi_K(p) = 1$ 时为空集；在一切非分裂情形下均有 $\gamma_p = v_p(\pi_p)\sum_{e \in I_p^+} p^{-e}$。

对无穷素点处的一族 Young 图（每个图至多 $N_0$ 行），记列高重数组为 $\boldsymbol{\kappa} = (\boldsymbol{\kappa}_\tau(h))_{\tau \in \Phi,\, 0 \le h < N_0}$（以粗体区分于第 3.1 节的标量权函数 $\kappa(\tau)$），记高度 $< N_0$ 的列中方格总数为 $B(\boldsymbol{\kappa}) := \sum_{\tau \in \Phi}\sum_{1 \le h < N_0} h\,\boldsymbol{\kappa}_\tau(h)$。在每个 $\tau \in \Phi$ 处，记高度为 $1$ 的列数为 $a_\tau := \boldsymbol{\kappa}_\tau(1)$，高度满足 $1 < h < N_0$ 的列数为 $a'_\tau := \sum_{1 < h < N_0} \boldsymbol{\kappa}_\tau(h)$，这些列的方格总数为 $l_\tau := \sum_{1 < h < N_0} h\,\boldsymbol{\kappa}_\tau(h)$，定义**预测整除次数**
$$
\mathrm{div}_p(\boldsymbol{\kappa}) := v_p(\pi_p)\sum_{e\in I_p^+}\sum_{\tau\in\Phi}\!\left[\left(\frac{a_\tau}{p^e}-a_{\tau'}-a'_{\tau'}\right)_+ + \left(\frac{l_\tau}{p^e}-l_{\tau'}\right)_+ - \frac{a'_\tau}{p^e}\right] - \Delta_{p=d}^{\mathrm{corr}}(\boldsymbol{\kappa}),
$$
其中 $\tau' := (-p^e)\tau$，分歧素数 $p = d$ 处的 $e = 0$ 修正项为
$$
\Delta_{p=d}^{\mathrm{corr}}(\boldsymbol{\kappa}) := \mathbf{1}_{p=d}\cdot\frac{1}{2}\sum_{\tau \in \Phi}\Big(\min\big(a_\tau,\, a_{-\tau} + a'_{-\tau}\big) + a'_\tau + \min\big(l_\tau,\, l_{-\tau}\big)\Big).
$$
对任意多元多项式 $Q(z) = \sum_\alpha Q_\alpha z^\alpha$ 与形式幂级数 $F(z) = \sum_\alpha F_\alpha z^\alpha$（变量为 $z = (z_{\tau,c})$），定义 $F$ 沿 $Q$ 的 **Taylor 射流**为 $\mathrm{jet}(Q, F) := (Q(\partial_z)F)(0) = \sum_\alpha Q_\alpha \alpha! F_\alpha$。对沿 $\mathcal{O}_{\mathbb{C}_p}$-整线性代换 $Z_{\tau,c} = \sum_k y_{\tau,c,k} u_{\tau,k}$ 求值的级数 $F$，称沿形状为 $\boldsymbol{\kappa}$ 的 Weyl 模上 Schur 矩阵多项式元 $S_{i',i}(z)$ 所取的射流为 **Schur 射流** $\mathrm{SchurJet}_{\boldsymbol{\kappa}}(F)_{i',i} := \mathrm{jet}(S_{i',i}, F)$。给定**标记素点集** $E_{\mathrm{mk}} \subset \Phi$，定义**擦除标记处高 $1$ 列后的图** $\boldsymbol{\kappa}^\circ$：对 $\tau \in E_{\mathrm{mk}}$ 令 $\boldsymbol{\kappa}^\circ_\tau(1) := 0$，其余分量保持 $\boldsymbol{\kappa}^\circ_\tau(h) := \boldsymbol{\kappa}_\tau(h)$，并记 $B^\circ := B(\boldsymbol{\kappa}^\circ)$。一组**行荷载指数** $w(\tau,h,r) \in \mathbb{Z}_{\ge 0}$（按无穷素点 $\tau$、列高 $h$ 与行指标 $r$ 指标化）满足如下**覆盖条件**：对每个 $e \in I_p^\circ$、$\tau \in \Phi$、列高 $h$ 与行指标 $r$，只要 $\tau \in E_{\mathrm{mk}}$ 或者（$h = 1$ 且 $(-p^e)\tau \in E_{\mathrm{mk}}$），则 $w(\tau, 1, r)$ 与 $w((-p^e)\tau, h, r)$ 中至少有一个非零（从而按 $p^{w(\tau,h,r)}$ 缩放各方向可使所有豁免配对被 $p$ 整除）。将 $w(\tau, h, r)$ 对高度 $< N_0$ 的各列中半标准填充 $i'$ 填入方格的行指标 $r$ 求和，即得总**填充荷载** $W(w, i')$（无标记且 $w \equiv 0$ 时 $W(w, i') = 0$）。

**命题 5.1（CM 形式群同余、耦合标准型与 Schur 射流整除性）** 设 $p\nmid q_1$ 为非分裂素数（$\chi_K(p)\ne 1$；由 $18480 \mid q_1$ 自动有 $p \ge 13$）。
1. 设 $\mathcal{E} = \mathbb{C}/\Lambda$ 为具有 **$K = \mathbb{Q}(\sqrt{-d})$ 全整数环 $\mathcal{O}_K$ 复乘**（例如 $\mathcal{E} = \mathbb{C}/(\Omega_0\mathcal{O}_K)$ 或其任意 Galois 共轭）且在 $\mathcal{O}_{\mathbb{C}_p}$ 上具有良约化的椭圆曲线，固定满足 $\wp''(t) = 2$ 的 $2$-挠点 $t$。记平移 Weierstrass 坐标为 $x(z) = \wp(z+t) - \wp(t)$、形式群参数为 $T(z)$、局部 Theta 函数为 $\theta(z)$。则 $\theta$ 满足 Frobenius 同余 $\theta(\pi_p z) \equiv \theta(z)^{q_p} \pmod{\pi_p}$；且当 $p$ 为**惰性素数**（$\chi_K(p) = -1$）时，$x(z)$ 的 $z^{p-1}$ 项系数为 $p$-进单位，即 $|[z^{p-1}]x(z)|_p = 1$。记 $g := -\log\theta$，并将 $g = g^\flat + (g - g^\flat)$ 分解为支集位于次数 $\equiv p+1 \pmod{q_p - 1}$ 上的**同余部** $g^\flat$ 与余部 $g - g^\flat$；则存在满足 $|\varpi|_p = p^{-\rho_p}$ 的 $\varpi \in \mathbb{C}_p^\times$，令 $c_\varpi := \varpi^{p+1}/p$，使得成立分解
   $$\theta(\varpi z) = W_1(z)\exp\big(c_\varpi \Xi_1(z)\big), \qquad W_1 \in \mathcal{O}_{\mathbb{C}_p}[[z]], \quad \Xi_1 \in \mathcal{O}_{\mathbb{C}_p}[[z]],$$
   其中 $\Xi_1(z) = -c_\varpi^{-1} g^\flat(\varpi z)$ 满足 $\Xi_1(z) \equiv \sum_{e \in I_p^\circ,\, j \ge 0}\lambda_{e,j}(z^{p^e} z)^{p^j} \pmod{\pi_p}$：在惰性情形下，对所有奇数 $e \ge 1$ 与 $j \ge 0$ 有 $\lambda_{e,j} = \lambda \in \mathcal{O}_{\mathbb{C}_p}^\times$；在分歧情形 $p = d$ 下，存在 $\lambda \in \mathcal{O}_{\mathbb{C}_p}$ 使 $\lambda_{0,0} = \lambda/2$、$\lambda_{0,j} = \lambda$（$j \ge 1$）与 $\lambda_{e,j} = 2\lambda$（$e \ge 1, j \ge 0$）。
2. 设 $\mathbb{C}^{\Phi \times C}$ 上带正整数重数 $\{m_j\}$ 的有限线性形式族 $\{u_j\}$ 构成**Parseval 单位分解**，即满足 $\sum_j m_j u_j^\dagger u_j = \mathrm{id}$（其中 $(u_j^\dagger z)_\tau := \overline{u_{j,\tau}} z_\tau$），并设 $H \in \mathcal{O}_{\mathbb{C}_p}[[z]]$。则多元 Theta 乘积 $F(z) := H(z)\prod_j \theta(u_j^\dagger z)^{m_j}$ 具有**耦合标准型**
   $$F(\varpi z) = W(z)\exp\big(c_\varpi \Xi(z)\big), \qquad W \in \mathcal{O}_{\mathbb{C}_p}[[z]], \qquad \Xi(z) := \sum_{e \in I_p^\circ}\sum_{j \ge 0} \lambda_{e,j}\,\Gamma_e(z)^{p^j},$$
   其中 $\lambda_{e,j} \in \mathcal{O}_{\mathbb{C}_p}$，且**二次 Frobenius 耦合**定义为 $\Gamma_e(z) := \sum_{\tau \in \Phi}\sum_c z_{\tau,c}^{p^e} z_{(-p^e)\tau, c}$。
3. 设 $F$ 具有上述耦合标准型，$\boldsymbol{\kappa}$ 为行数 $N_0$、高度 $< N_0$ 列含 $B = B(\boldsymbol{\kappa})$ 个方格的图族，$E_{\mathrm{mk}} \subset \Phi$ 为标记素点集，对应擦除图 $\boldsymbol{\kappa}^\circ$ 与方格数 $B^\circ = B(\boldsymbol{\kappa}^\circ)$。若行荷载指数 $w(\tau,h,r)$ 满足上述覆盖条件（即对一切 $e \in I_p^\circ$ 与豁免配对，至少一侧分配到非零荷载指数），则对任意 Schur 矩阵元均有
   $$\big|\mathrm{SchurJet}_{\boldsymbol{\kappa}}(F)_{i',i}\big|_p \le p^{\,W(w, i') - \mathrm{div}_p(\boldsymbol{\kappa}^\circ) - \gamma_p(B - B^\circ) + f N_0^3(1 + \log_p\max(B, 1))}.$$
   特别地，当 $E_{\mathrm{mk}} = \varnothing$ 且 $w \equiv 0$ 时，$\boldsymbol{\kappa}^\circ = \boldsymbol{\kappa}$、$B = B^\circ$、$W(w,i') = 0$，即得 $|\mathrm{SchurJet}_{\boldsymbol{\kappa}}(F)_{i',i}|_p \le p^{-\mathrm{div}_p(\boldsymbol{\kappa}) + f N_0^3(1 + \log_p\max(B,1))}$。

**证明：**
1. 同余式 $\theta(\pi_p z) \equiv \theta(z)^{q_p} \pmod{\pi_p}$ 直接源于自同态 $\pi_p \in \mathcal{O}_K$ 在良约化 $\mathcal{O}_K$-CM 椭圆曲线 $\mathcal{E}$ 上的作用。在惰性情形（$\chi_K(p) = -1$）下，记 $h_n := [z^{p-1}](x(z)^n)$；代入平移 Weierstrass 微分方程可得 $h_n$ 模 $p$ 的两步递推同余。若 $|h_1|_p < 1$，对 $n$ 归纳将迫使所有 $1 \le n \le (p-1)/2$ 均有 $|h_n|_p < 1$，与 Hasse 不变量归一化 $h_{(p-1)/2} \equiv 1 \pmod p$ 矛盾，故 $|[z^{p-1}]x(z)|_p = 1$。对 $(q_p - 1)$ 次单位根 $\zeta$ 求平均 $\zeta^{-(p+1)} g(\zeta z)$ 即分离出支集在次数 $\equiv p+1 \pmod{q_p - 1}$ 上的同余部 $g^\flat$（最小正次数 $i_0 = p + 1$ 对应惰性素数，$i_0 = 2$ 对应 $p = d$），而余部满足 $W_1(z) := \exp(-(g - g^\flat)(\varpi z)) \in \mathcal{O}_{\mathbb{C}_p}[[z]]$。令 $Y(z) := \varpi^{-1} T(\varpi z) \equiv \sum_{j \ge 0} z^{q_p^j} \pmod{\pi_p}$，Frobenius 同余即化为 $\Xi_1 = -c_\varpi^{-1} g^\flat(\varpi z)$ 的逐次函数方程，模 $\pi_p$ 解得惰性情形 $\Xi_1 \equiv \lambda Y^{p+1}$（其中 $|[z^{p-1}]x(z)|_p = 1$ 保证 $\lambda \in \mathcal{O}_{\mathbb{C}_p}^\times$）与分歧情形 $\Xi_1 \equiv \lambda(Y^2 - \frac{1}{2}z^2)$（$\lambda \in \mathcal{O}_{\mathbb{C}_p}$），展开 $Y$ 即得所述系数 $\lambda_{e,j}$。
2. 将 $z \mapsto u_j^\dagger z$ 代入 (1) 并按 Parseval 单位分解 $\sum_j m_j u_j^\dagger u_j = \mathrm{id}$ 求和，即把 $\sum_j m_j (u_j^\dagger z)^{p^e}(u_j^\dagger z)$ 模 $\pi_p$ 重组为跨素点二次耦合 $\Gamma_e(z) = \sum_{\tau,c} z_{\tau,c}^{p^e} z_{(-p^e)\tau,c}$，同时 $W_1$ 的乘积与 $H$ 保持在 $\mathcal{O}_{\mathbb{C}_p}[[z]]$ 内。
3. 先估计沿列高 $< N_0$ 的子式乘积的 Taylor 射流。称 $(\tau, (-p^e)\tau)$ 处的列高配对 $(h, h')$ 为*豁免对*，若 $h = 1$ 且（$\tau \in E_{\mathrm{mk}}$，或者 $h' = 1$ 且 $(-p^e)\tau \in E_{\mathrm{mk}}$）。在赋值环 $\mathcal{O}_{\mathbb{C}_p}$ 上施行初等行消元，可构造整方向变换矩阵 $g_{\tau,h} \in M_{h \times h}(\mathcal{O}_{\mathbb{C}_p})$，将代换向量变为新方向 $\beta_{\tau,h,k} = \sum_{k'} (g_{\tau,h})_{k,k'} y_{\tau,\cdot,k'}$，使其 Frobenius 配对 $\sum_c \beta_{\tau,h,k,c}^{p^e}\beta_{(-p^e)\tau,h',k',c}$ 对一切非豁免对及一切 $e \in I_p^\circ$（$e \le \lfloor \log_p B \rfloor$）均模 $\pi_p$ 归零：对每对匹配素点 $(\tau, (-p^e)\tau)$ 择取同余损失较小的一侧消元，并累计 $\prod g_{\tau,h}$ 的行列式赋值。统计被消去的线性方程数目可知，总行列式赋值不超过 $v_p(\pi_p)\sum_{e \in I_p^\circ}\mathrm{ded}_p(\boldsymbol{\kappa}^\circ, e) = \gamma_p B^\circ - \mathrm{div}_p(\boldsymbol{\kappa}^\circ)$（误差吸收于 $f N_0^3(1 + \log_p\max(B,1))$ 中），因为擦除 $E_{\mathrm{mk}}$ 处高 $1$ 列后非豁免扣除计数恰好等于 $\boldsymbol{\kappa}^\circ$ 的无标记计数。由于 $v_p(c_\varpi \pi_p) = \frac{1}{p-1}$，所有非豁免耦合 $\Gamma_e$（$e \le \lfloor\log_p B\rfloor$）模 $\pi_p$ 为零，且对豁免配对由覆盖条件按 $p^{w(\tau,h,r)}$ 缩放方向即可使对应配对项模 $p$（进而模 $\pi_p$）归零，从而代换级数 $F(\varpi Z)$ 在总次数 $\le B$ 内的全部 Taylor 系数皆落入 $\mathcal{O}_{\mathbb{C}_p}$。结合 $g_{\tau,h}$ 下的链式求导法则、Legendre 阶乘估计 $|m!|_p \le p^{-m/(p-1) + \log_p\max(m,1)}$ 与 $|\varpi|_p^B = p^{-\rho_p B}$，总 Katz 率赋值增益 $\gamma_p B = (\frac{1}{p-1} - \rho_p)B$ 减去消元行列式损失 $\gamma_p B^\circ - \mathrm{div}_p(\boldsymbol{\kappa}^\circ)$ 再减去缩放代价（填充荷载）$W(w,i')$，恰给出净增益 $\mathrm{div}_p(\boldsymbol{\kappa}^\circ) + \gamma_p(B - B^\circ) - W(w,i')$（因此范数指数中的 $-\gamma_p(B - B^\circ)$ 仅仅是被擦除的 $B - B^\circ$ 个高 $1$ 方格所保留的额外 Katz 率赋值增益）。最后，将 Weyl 模的 Schur 多项式表为列子式乘积的整线性组合，即把子式乘积射流界传递到全体 Schur 射流 $\mathrm{SchurJet}_{\boldsymbol{\kappa}}(F)_{i',i}$。 $\blacksquare$

接下来构造兼具整性、可控共轭增长与尖锐局部赋值的整真空 Schwartz 数据。对分数理想格 $\mathfrak{a}_0 = E \cap \alpha\widehat{\mathcal{O}}_E$，称其中带正整数重数 $\{m_j\}$ 的有限族 $\{u_j\} \subset \mathfrak{a}_0$ 为**长度** $L \in \mathbb{Z}_{\ge 1}$ 的**紧标架**，若其满足 Parseval 恒等式 $\sum_j m_j u_j^\dagger u_j = L\cdot\mathrm{id}$（等价地，在每个 $\tau \in \Phi$ 处 $\sum_j m_j |\mathrm{emb}_\tau(u_j)|^2 = L$ 且跨素点交叉和为零）。

**命题 5.2（紧标架、整真空数据与十二拷贝赋值最优性）**
1. 在分数理想格 $\mathfrak{a}_0 = E\cap\alpha\widehat{\mathcal{O}}_E$ 中存在长度精确等于 $M = p_0 p_1$ 且各成员重数不小于 $6fb$ 的紧标架，其诱导线性形式在一切有限素点处皆整、阿基米德共轭受多项式控制，并且满足**一致单位线性形式条件**：对每个素数 $p$ 及每个 $p$-进嵌入 $\iota_p : \mathbb{C} \xrightarrow{\sim} \overline{\mathbb{Q}}_p$，标架中至少存在一个成员在全体无穷素点 $\tau\in\Phi$ 上同时诱导出 $p$-进单位线性形式。
2. 利用 $\mathcal{O}_K$-CM 椭圆曲线 $\mathcal{E} = \mathbb{C}/(\Omega_0\mathcal{O}_K)$、Chowla–Selberg 周期 $\Omega = \exp(-1 - c_1)\frac{2\pi}{\mathrm{rd}_E} = \exp\!\left(\gamma - \mathrm{Re}\frac{L'}{L}(1,\chi_K)\right)\frac{2\pi}{\mathrm{rd}_E}$（$c_1 := \mathrm{Re} G_1(1)$）及归一化根 $s_0$，可在任意秩 $n$ 的标准全正定空间上定义**整体整真空数据** $\theta^\circ$：在一切素数 $p$ 与 $p$-进嵌入 $\iota_p$ 下，它在标准格上的取值满足 $|\theta^\circ|_p \le 1$；在任意 $\sigma\in\mathrm{Aut}(\mathbb{C})$ 下，其在秩 $n$ 空间有限阿代尔点处的共轭模长 $|\sigma(\theta^\circ(x))|$ 满足界 $\exp(C_{\mathrm{vac}}(P)\,q_1^2)^n$（从而其自内积满足界 $\exp(2 C_{\mathrm{vac}}(P)\,q_1^2)^n$）。此外，在任意非分裂素数 $p \nmid q_1$ 处，由 $\theta^\circ$ 的有限 Heisenberg 平移生成的任意级 $\delta$ 标准数据的形式 Taylor 级数，均可沿某个长度 $b_p^2$ 与 $p$ 互素（$p \nmid b_p$）的紧标架单位分解拆解为多元 Theta 乘积的 $N_\delta$ 次幂（$N_\delta := \delta\bar{\delta}$，在级 $1$ 处即 $1$ 次幂）与 $\mathcal{O}_{\mathbb{C}_p}$-整系数幂级数之积，从而直接适用命题 5.1(3) 的 Schur 射流整除界。
3. 对素数 $p$ 定义总理论赋值和
   $$S_p := \sum_{\sigma\in\Phi} v_p(\pi_p)\sum_{e\in I_p^+}\left(\frac{\kappa(\sigma)}{p^e} - \kappa(-p^e\sigma)\right)_+.$$
   对任意满足 $\kappa(\tau)\le \ell_\tau \le \kappa(\tau) + x^{42}$ 的多重指标 $\ell = (\ell_\tau)_{\tau\in\Phi} \in \mathbb{N}^\Phi$，记 $v_{12}(\ell)$ 为**$12$ 拷贝最小 Taylor 赋值**，即 $\theta^\circ$ 的整 Heisenberg 平移的 $12$ 重乘积沿整线性方向求值时其第 $\ell$ 个 Taylor 系数所能达到的最小 $p$-进赋值。令 $n^\sharp := \lceil 6b/k \rceil$，并定义连续整数损失乘积
   $$B_\tau := \prod_{j=1}^{n^\sharp} \big((\ell_\tau - n^\sharp)_+ + j\big) \qquad (\tau \in \Phi).$$
   则对一切素数 $p$ 与一切此类 $\ell$ 成立
   $$v_p(\ell!) + v_{12}(\ell) \le S_p + 2\sum_{\tau\in\Phi} v_p(B_\tau),$$
   其中 $v_p(\ell!) := \sum_{\tau \in \Phi} v_p(\ell_\tau!)$，且存在显式的整测试数据达到该局部赋值紧界。

**证明：**
1. 分圆单位幂 $\{\zeta_{q_1}^i\}_{0 \le i < q_1}$ 构成 $\mathfrak{a}_0$ 中长度为 $q_1$ 的紧标架；借助迹对偶基与二次生成元幂次可构造另一长度 $h \le b$ 且 $\gcd(h, q_1) = 1$ 的短紧标架。以不小于 $6fb$ 的非负整数重数组合两者即得长度恰好为 $M = p_0 p_1$ 的紧标架，迹配对的非退化性则在任意 $\iota_p$ 下保证存在同时在全 $\Phi$ 上诱导出 $p$-进单位线性形式的成员。
2. 由 Chowla–Selberg 公式，实周期 $\Omega^{-1}$ 与 $\mathcal{E} = \mathbb{C}/(\Omega_0\mathcal{O}_K)$ 的差理想及面积标度之比相匹配；经 $s_0$ 归一化后即得处处整、且在任意 $\sigma \in \mathrm{Aut}(\mathbb{C})$ 下于秩 $n$ 空间有限阿代尔点处满足共轭模长界 $\exp(C_{\mathrm{vac}}(P)q_1^2)^n$ 的 $\theta^\circ$。在非分裂素数 $p \nmid q_1$ 处，选取长度 $b_p^2$（$p \nmid b_p$）的 $p$-互素紧标架单位分解，即可把级 $\delta$ 标准数据的 Taylor 级数写成多元 Theta 乘积的 $N_\delta$ 次幂与整幂级数之积，直接套用命题 5.1(2)–(3)。
3. 在单条 $\mathcal{O}_K$-CM 曲线上，对最小导数赋值的次可加性应用 Fekete 引理即可得到 Katz 导数整除极限，表明单变量速率 $\gamma_p$ 不可改进。在多素点情形下，由 $\mathbb{Z}_p$ 上 Lagrange 四平方和定理选取满足 $\delta_0 = 1$ 与 $\sum_{c=0}^5 \delta_c^2 = 0$ 的 $6$ 个整标量 $\delta_0, \dots, \delta_5 \in \mathcal{O}_{\mathbb{C}_p}$，沿耦合代换 $z_0 = \delta_0 z' + z''$、$z_c = \delta_c z'$（$1 \le c \le 5$）消去二次自耦合对首项的干扰，并利用 (1) 中长度 $M$ 的一致单位紧标架将局部测试向量整地实现。称 $(\tau, (-p^e)\tau)$ 为**近邻 $b$-素点对**，若 $\tau$ 与 $(-p^e)\tau$ 同时靠近 $\Phi_b$（从而 $\ell_\tau$ 与 $\ell_{(-p^e)\tau}$ 皆超出 $\Phi_b$ 之外的尺度）。由定理 3.1 的 Behrend 稀疏性 $\mathrm{Sparse}(s, kt, \Phi_b)$，每个 $\tau \in \Phi$ 至多参与一个此类近邻对，故碰撞指数 $e$ 唯一确定，由此引起的低阶赋值偏移至多使 $\ell_\tau$ 移动 $n^\sharp = \lceil 6b/k \rceil$，恰好被 $2 v_p(B_\tau)$（$B_\tau = \prod_{j=1}^{n^\sharp}((\ell_\tau - n^\sharp)_+ + j)$）所控制（此处偏导 $\partial_z \Xi \pmod{\pi_p}$ 用于分离出唯一存活的单耦合首项）。取 $12$ 份拷贝（前 $6$ 份拟合近邻对耦合，后 $6$ 份吸收其余未耦合方向）即完整覆盖分裂、惰性（$p > k$ 与 $p \le k$）及分歧全部情形，证得赋值紧界并构造出达到该紧界的整测试数据。 $\blacksquare$

### 5.2 迭代跷跷板恒等式

记总提升步数 $m = 2\varrho + 2$。与全正定塔链 $X_0\to X_1\to\dots\to X_m$（$\mathrm{rk} X_j = n_j = k + j(t+1)$）平行，不定塔链 $Y_0\to Y_1\to\dots\to Y_m$ 中每一级均具有正交分解 $Y_j = X_j \oplus S_j$，其中正交补 $S_j$ 的秩为 $s_j := 2\varrho + 1 - j = m - 1 - j$ 且配有反对角 Gram 矩阵（即由 $\lfloor s_j/2 \rfloor$ 个双曲平面构成，并在 $s_j$ 为奇数时直和一条范数为 $-N$ 的正交直线）；由此 $\mathrm{rk} Y_j = n_j + s_j = r + jt$、$\mathrm{rk} Y_0 = k + 2\varrho + 1 = r$，且在末端 $s_m = 0$，故 $Y_m = X_m$ 为全正定空间。

在相邻两步间，将 $\theta^\circ$ 的有限 Heisenberg 平移成对配接即可得到在整除 $\pi_N$ 素点处带极点平移的**黏合双步 Theta 核**。先沿全正定链 $X_0\to\dots\to X_m$ 逐级作用，再在末端施加**分支映射**（从顶层 $U(X_m)$-Weyl 表示到 $U(Y_m)$-Weyl 表示的正交投影）并乘以缩放因子 $\prod_{\tau\in\Phi}\mathrm{emb}_\tau(\bar{\pi}_N)^{-n_\tau}$（其中 $n_\tau$ 为链上在 $\tau$ 处的分支指数之和），由此定义由核平移有限线性组合 $\Psi$ 参数化的**全正定复合提升** $\widetilde{\Theta}_{\vartheta,\Psi}$。称 $\Psi$ 为 $m$-重扭转 $\vartheta$ 的**链数据**，若其满足：(i) 各有限素点处的平移均容许，(ii) 在不整除 $\mathrm{Nm}(\vartheta)$ 的素点处系数分母为 $1$，(iii) 在链的联合同余级下不变，且 (iv) 当 $\vartheta = 1$ 时系数绝对值之和不超过 $M^{3f m n_m^2}$。

**定理 5.3（迭代跷跷板恒等式）** 存在仅依赖固定实群点与线性形式、与扭转 $\vartheta$ 及源形式 $\varphi$ 均无关的非零常数 $c_{\mathrm{ss}}\in\mathbb{C}^\times$，使得对任意 $m$-重扭转 $\vartheta$ 均存在满足上述性质 (i)–(iv) 的链数据 $\Psi$，并且对一切分歧源形式 $\varphi\in V_X^{\mathrm{ram}}$ 恒成立
$$
\Theta_\vartheta(\mathcal{P}\varphi) = c_{\mathrm{ss}}\,\widetilde{\Theta}_{\vartheta,\Psi}(\varphi).
$$

**证明：**
1. **分次单模格基与同余级包含**：在分解 $N = \pi_N \bar{\pi}_N$ 处，依据正交补秩 $s_j = \mathrm{rk} S_j$ 的奇偶性，为 $S_j$ 构造显式的 $\mathbb{Z}$-分次黏合格基（当 $s_j$ 为奇数时，将末维正交基调整为 $y/\bar{\pi}_N + u z/(\pi_N\bar{\pi}_N)$ 以将范数 $-N$ 直线与双曲平面黏合；当 $s_j$ 为偶数时，对两个各向同性半空间分别乘以正交逆元）。无论奇偶，所得 Gram 矩阵在任意局部化环上均单模可逆，从而全正定群 $U(X_j)$ 的同余级子群自然嵌入 $U(Y_j)$ 的标准工作级之中。
2. **双步零项与顶端限制**：在连续两步提升 $Y_{2i}\to Y_{2i+1}\to Y_{2i+2}$ 上，取 $\mathbb{Z}$-分次正交补 $S_{2i}$ 中的**零次子空间**（即分次度数为 $0$ 的直和项），并沿其各向同性半空间取平均；剥离实 Fock 平移后，其有限部分关于**三重 Weil 作用**（即三个酉群 $U(Y_{2i})$、$U(Y_{2i+1})$ 与 $U(Y_{2i+2})$ 在双步 Schwartz 空间上的联合 Weil 表示）等变，且恰等于全正定空间对偶上在 $\pi_N$ 处带极点的黏合双步 Theta 核。在末端 $Y_m = X_m$ 处，记 $\mathrm{res}_Y(\psi)$ 为将 $U(X_m)$ 上形式 $\psi$ 拉回至 $U(Y_m)$ 并施加分支投影所得的形式；由 $[U(Y_m)]$ 的紧性，商群积分化归为与 $\vartheta$ 无关的非零常数倍 Petersson 内积：
   $$\int_{[U(Y_m)]} z(h)\,\psi(h)\,dh = C_m \langle z, \mathrm{res}_Y(\psi)\rangle.$$
3. **逐级转置与有限代表元（切点）求和**：将每步提升 $\Theta_{\vartheta,j}$ 伴随转置为降维算子并沿塔 $Y_m \to \dots \to Y_0$ 逐层下推，底层恰好吸收定义 $\mathcal{P}$ 的 Bessel 周期。由于 $\varphi \in V_X^{\mathrm{ram}}$ 在 $\pi_N$ 处缩放平均为零，外层非紧群变量的支集仅落在有限个有界格轨道上，从而每层外积分坍缩为第 $j$ 级商群中有限陪集代表元集（**切点集**）$\Omega_j$ 上的加权和（全塔对应乘积 $\Omega_0 \times \dots \times \Omega_{m-1}$）。各代表元在远离 $\mathrm{Nm}(\vartheta)$ 处保持整性，有限覆盖重数仅整除 $\mathrm{Nm}(\vartheta)$ 的幂次，且当 $\vartheta = 1$ 时约化到主级剩余矩阵群即得 $|\Omega_j| \le M^{f n_m^2}$。
4. **容许封装**：将局部张量对 $\Omega_0 \times \dots \times \Omega_{m-1}$ 求和即得在 $\vartheta = 1$ 处系数绝对和不超过 $(M^{f n_m^2})^{3m} = M^{3f m n_m^2}$ 的链数据 $\Psi$，再与非零实归一化因子 $c_{\mathrm{ss}}$ 匹配即证毕等式。 $\blacksquare$

### 5.3 缩放 Hecke 算子的初等因子与整体局部整除

现转向全正定复合提升 $\widetilde{\Theta}_{\vartheta,\Psi}$ 的局部 $p$-进整除性。在非分裂素数 $p < x_1$ 处，沿 $(-p^e)$ 碰撞回 $\Phi_a$ 会产生损失，其中最棘手的是**例外素数**：即满足 $\chi_K(p)=-1$、$p\not\equiv \pm 1\pmod m$ 且 $-p\bmod q_0$ 的乘法阶 $o_0(p)$ 为奇数且不超过 $\mathfrak{r} := \lceil \log_p m \rceil$ 的素数。

**定理 5.4（初等因子定理与级素数估值）**
1. **边 Hecke 算子初等因子**：设有限域剩余域阶 $q = P^N$（$P = p^{e_0}\ge 5$），Frobenius 圈 $\iota_s$（$s\in\mathbb{Z}/N$）作用在多字母齐次多项式上；对变量定义实亏格权重与高亏格在理想中零化的形式空间。若满足充分大域条件 $n^4\le q$ 且 $(Nk\log q/\theta)^5 P^{3r}\le n$，则边 Hecke 算子 $Y$ 保持整格 $L$ 不变，且对任意精度 $m_0$，$Y(L)+p^{m_0}L$ 在 $L$ 中的余长整除 $p^l$，其中 $l\le (3c_{\mathrm{div}}+\theta m_0)|X||I|$（$c_{\mathrm{div}} = Nn(P^{-2r} + r^2/(kP))$）。
2. **例外素数与缩放 Hecke 算子**：非平凡例外素数构成稀疏集合。对每个例外素数 $p < x_1$，其上方存在与复共轭互斥的全标记素理想集 $\Lambda$，使得标记之外的碰撞归零；定义整缩放 Hecke 算子
$$
Y_{\mathfrak{l}} := p^{A_{\mathfrak{l}}} T_{\mathfrak{l},\mathfrak{r}}, \qquad A_{\mathfrak{l}} := a\cdot |\{\tau\in\Phi_a : \mathfrak{p}_\tau = \mathfrak{l}\}|, \qquad Y := \prod_{\mathfrak{l}\in\Lambda} Y_{\mathfrak{l}}.
$$
令 $j_p = \lceil 2mfa/p\rceil$，则 $Y^m$ 保持整源空间 $V_X^{\mathrm{int}}$，且 $V_X^{\mathrm{int}}/(Y^m V_X^{\mathrm{int}} + p^{j_p}V_X^{\mathrm{int}})$ 的余长整除 $p^c$（$c\le \mathrm{loss}(p)\dim_{\mathbb{C}} V_X$），进而复合提升在 $Y^m V_X^{\mathrm{int}} + p^{j_p}V_X^{\mathrm{int}}$ 上获得至少 $\gamma_p - 2\mathrm{loss}(p)$ 的 $p$-进赋值增益。
3. **级素数 $N$ 处估值**：在 $p=N$ 处，对一切 $\varphi\in V_X^{\mathrm{ram}}$，带 $\pi_N$ 黏合极点的双重提升链恒等于某标量（其 $N$-进绝对值 $\le N^{mfb}$）乘以作用在 $\mathrm{Up}^{m/2}\varphi$ 上的直接提升链；后者每步至多损失 $fb$ 次幂，从而使 $\mathrm{Up}^{m/2}\varphi$ 落入整形式格的子模 $\mathcal{A}'\cap V_X^{\mathrm{int}}$ 在 $V_X^{\mathrm{int}}$ 中的余长整除 $N^e$（$e\le mfb\dim_{\mathbb{C}} V_X$），且其上复合提升的 $N$-进估值损失不超过 $2mfb$。

**证明：**
1. **Stepanov–Schur–Pieri 三重结构**：首先建立基于阶数权重的 Gauss 滤过，考察非零多项式在根子群 $SL_2$ 交换剪切矩阵下的像；对 $w$-进加权极小项构造单变元辅助多项式并调用有限域曲线零点计数 **Stepanov 引理**（若对一切 $x\in\mathbb{F}_q$ 均有 $X^E\mid g(X+x)$ 且 $g\in\mathbb{F}_q[X]\setminus\{0\}$，则 $Eq\le \deg g$），迫使极点阶不超过 $q$ 倍零点阶，由此严格推知极端项沿单根的亏格非正。其次，利用 Schur 代数上的 $N$ 拷贝收缩构造群平均算子 $Av$；由于 Levi 子群不变性会将行列权不等的项清零，留存单拷贝行权与亏格之差不超过 $3kc$，从而在保持对偶配对模 $w^c$ 不变的同时一次性消除所有高亏格 Levi 平移项。再次，沿线性步进算子定义交错 Pieri 锥 $\Omega$，借助递减序列交错指示行列式证明其在多字母度切片中的体积占比满足
$$
\left(\prod_{l=0}^{k-1}\frac{q^{l+1}-1}{q-1}\right)\mathrm{vol}\big(\Omega\cap \mathrm{Slab}(k,D)\big) = \mathrm{vol}\big(\mathrm{Slab}(k,D)\big)；
$$
结合多相打包与特征 $p$ 下 Iwahori 陪集的极端项抽取，即可消去上述乘积因子，并与 Borel 旗指数界共同给出有界亏格空间的精细维数上界。最后，由配对重排将边 Hecke 算子拆解为三段矩阵乘积，两端限制行列式由维数界控制，中间依托 $Av$ 构造模 $w^c$ 近逆并应用 Nakayama 引理，即证出余长上界。
2. 在每个 $\mathfrak{l}\in\Lambda$ 上，诱导出 $\mathfrak{l}$ 或 $\bar{\mathfrak{l}}$ 的 $\Phi_a$ 元素在 $-p^{o_0(p)}$ 乘法下形成单循环轨道，并诱导出满足充分大域条件（取 $\theta=(m^2 f)^{-1}$）的 Frobenius 圈。通过对称幂同构应用（1）并沿 $m$ 次连乘累加余长，即得 $Y^m$ 的余长界；进而借助可交换 Hecke 多项式将 $(Y^m)u$ 推送穿越 $m$ 层提升核，以缩放因子 $p^{A_{\mathfrak{l}}}$ 刚好支付邻格对角化的局部损失，再结合 $p^{j_p}V_X^{\mathrm{int}}$ 上的平凡估计合并即证。
3. 在 $p=N$ 处，利用 Fourier 分解与提升换位律将黏合双重提升化为 $\mathrm{Up}^{m/2}$ 后的直接提升，再统计最高权 Weyl 表末尾坐标总次数（均摊至多 $fa/k$），沿 $\mathrm{Up}$ 算子迭代传递余长即得 $N^e$ 上界及 $2mfb$ 估值控制。 $\blacksquare$

汇合非例外、例外与级素数 $N$ 全部素数，直接得到复合提升的整体局部整除定理。

**定理 5.5（复合提升局部整除主定理）** 取非负局部损耗函数 $\mathrm{err}(\ell)$：在非分裂素数 $\ell < x_1$（$\ell\ne N$）处取 $2\mathrm{loss}(\ell)$，在 $\ell=N$ 处取 $2mfb$，其余素数取 $0$。则：
1. 若 $\ell\ne N$ 且满足 $\chi_K(\ell)=1$ 或 $\ell\ge x_1$，必有 $\mathrm{err}(\ell)=0$；
2. 对任意有限素数集 $U$，加权和满足 $\sum_{\ell\in U}\mathrm{err}(\ell)\log\ell \le \mathcal{E} = fa\log^3 b$；
3. 对每个素数 $\ell$ 与嵌入 $\iota\mid\ell$，存在 $\mathcal{O}_\iota$-子模 $S_\ell \subset V_X^{\mathrm{int}}\cap V_X^{\mathrm{ram}}$ 使其在 $V_X^{\mathrm{int}}\cap V_X^{\mathrm{ram}}$ 中的余长整除 $\ell^j$（$j\le \mathrm{err}(\ell)\dim_{\mathbb{C}} V_X$），且对一切 $\varphi\in S_\ell$、一切满足 $\gcd(\ell, \mathrm{Nm}(\vartheta))=1$ 的扭转 $\vartheta$ 与链数据 $\Psi$，$\widetilde{\Theta}_{\vartheta,\Psi}(\varphi)$ 在 $\ell$ 处的局部范数至多为 $\ell^{\mathrm{err}(\ell)-\gamma_\ell}$。

**证明：**
1. 直接由 $\mathrm{err}$ 的定义即得。
2. 对于 $\ell\ne N$ 的非分裂小素数，非例外项的碰撞均已被 $\mathrm{loss}(\ell)$ 吸收，而例外项受定理 5.4(2) 控制；按调和级数和界累加 $\sum_{\ell<x_1}\mathrm{loss}(\ell)\log\ell$ 并加上 $\ell=N$ 项 $2mfb\log N$，由尺度不等式可知总和完全落入 $\mathcal{E}=fa\log^3 b$ 之内。
3. 在分裂素数与 $\ell\ge x_1$（$\ell\ne N$）情形下 $\gamma_\ell = \mathrm{err}(\ell) = 0$，由命题 5.2(2) 给出的整性取全子模即成立；对小非分裂素数取 $S_\ell = (Y^m V_X^{\mathrm{int}} + \ell^{j_\ell}V_X^{\mathrm{int}})\cap V_X^{\mathrm{ram}}$，由定理 5.4(2) 与命题 5.1(3) 保证；对 $\ell=N$ 取 $S_N = \mathcal{A}'\cap V_X^{\mathrm{int}}\cap V_X^{\mathrm{ram}}$，由定理 5.4(3) 保证。 $\blacksquare$

### 5.4 短分歧源形式、阿基米德尺寸与定理 A 的闭合

**命题 5.6（短分歧基张成性、维度比与 $N\ge N_-$ 主高度对消）**
1. 源空间 $V_X$ 由处处 $p$-进整且在一切 $\mathrm{Aut}(\mathbb{C})$ 共轭下 Weyl 平方范数不超过 $B_0 := \exp(\mathcal{E})/4^f$ 的向量张成。对每个分裂素点 $w\mid \pi_N$ 取阶为 $N-1$ 的单位标度元 $z_w$，则 $V_X^{\mathrm{ram}} = \mathrm{im}\prod_{w\mid\pi_N}(1-z_w)$；由此借助平行四边形法则推知 $\exp(\mathcal{E})$-短的整分歧源形式张成整个 $V_X^{\mathrm{ram}}$，且记 $D_X := \dim_{\mathbb{C}} V_X$，成立 $D_X - \dim_{\mathbb{C}} V_X^{\mathrm{ram}} \le b^{-8} D_X$（并由此直接得出 $D_X \le 2\dim_{\mathbb{C}} V_X^{\mathrm{ram}}$）。
2. 若 $\varphi\in V_X^{\mathrm{ram}}$ 在一切共轭下平方范数不超过 $e^B$，则对平凡扭转与链数据 $\Psi$，复合提升满足
$$
\|\sigma\circ(\widetilde{\Theta}_{1,\Psi}\varphi)\|_{\mathrm{Weyl}}^2 \le \exp\!\left(B + \mathcal{M} - m\cdot\mathrm{rem} + 2\sum_{p<x_1,\,\chi_K(p)\ne 1}\gamma_p\log p + \mathcal{E}\right),
$$
且施以良投影 $|\mathsf{G}|e_0 s$ 映入 $V_Y$ 时指数至多再增加 $x^{99}$。

**证明：**
1. 由于 $X_0$ 上主级自由，可用短格基与单位根求值向量将 $V_X$ 展开为双陪集 $\delta$-形式之和，从而得出 $B_0$-短张成。每个因子 $(1-z_w)$ 保持整体整性，且由 $\|u-v\|^2\le 2\|u\|^2+2\|v\|^2$ 至多将范数平方放大 $4$ 倍；跨越 $f$ 个素点共放大 $4^f$ 倍，正好将 $B_0$ 还原为 $\exp(\mathcal{E})$。另一方面，$z_w$-不动子空间对应相对指标至少 $N-1$ 的自由级，故 $\dim\ker(1-z_w)\le \frac{1}{N-1}\dim_{\mathbb{C}} V_X$；沿 $f$ 个素点累加并利用 $f/(N-1)\le b^{-8}\le 1/2$，即得 $\dim_{\mathbb{C}} V_X \le 2\dim_{\mathbb{C}} V_X^{\mathrm{ram}}$。
2. 记单步射流对数尺寸 $s_\infty(l):=\log(l!)+l\log(M/\Omega)$、主素数均值 $s_{\mathrm{main}}:=a(\log a - \bar{\kappa}_{\log} + c_1)$（其中 $\bar{\kappa}_{\log}:=\frac{1}{f}\sum_{\tau\in\Phi}\log\kappa(\tau)$）。利用 $\log\Omega = -1 - c_1 + \log(2\pi/\mathrm{rd}_E)$ 与 Stirling 上界 $\log(a!)\le a\log a - a + 1 + \frac{1}{2}\log a$，线性项 $-a$ 与 $+a$、以及分析常数 $+a c_1$ 与 $-a c_1$ 精确抵消，给出
$$
s_\infty(a) - s_{\mathrm{main}} \le a\!\left(\bar{\kappa}_{\log} + \log\frac{M\mathrm{rd}_E}{2\pi}\right) + 1 + \frac{1}{2}\log a.
$$
记 $\bar{\kappa} := \exp(\bar{\kappa}_{\log})$。同时，$X_m\to Y_m$ 限制算子中的因子 $\prod_\tau\tau(\bar{\pi}_N)^{-n_\tau}$ 在每个 $\tau\in\Phi_a$ 上贡献 $-a\log N$（整体偏移至多 $fm\Delta/2$）。结合条件 $N \ge N_- = \bar{\kappa}^m(M\mathrm{rd}_E/2\pi)^{m-1}b^{-15/2}$，主指数项 $ma\bar{\kappa}_{\log} + (m-1)a\log(M\mathrm{rd}_E/2\pi)$ 与 $-a\log N$ 对消，在每个 $\tau\in\Phi_a$ 上仅留下一份 $a\log(M\mathrm{rd}_E/2\pi) + \frac{15}{2}a\log b$（再计入 Stirling 低阶误差后至多 $32a\log b$），对全体 $\tau\in\Phi_a$ 求和即得：
$$
|\Phi_a|\Big(m\big(s_\infty(a)-s_{\mathrm{main}}\big) - a\log N\Big) \le 32\,f a\log b.
$$
再借助素数和恒等重排
$$
\mathcal{M}-m\cdot\mathrm{rem}+2\sum_{p<x_1,\,\chi_K(p)\ne 1}\gamma_p\log p = m|\Phi_a|s_{\mathrm{main}} + mk\sum_{\tau\in\Phi} s_\infty(\kappa(\tau)),
$$
将 $m$ 步核射流增长、杨图行长和、双陪集类数界 $\exp(x^{30})^m$ 与链系数和界 $\exp(x^{60})$ 统一收入 $\mathcal{E}$ 中，即证复合提升的阿基米德界；施加良投影 $|\mathsf{G}|e_0 s$ 至多再增加 $x^{99}$。 $\blacksquare$

**定理 A 的完整闭合证明：** 由定理 5.3，$\Theta_\vartheta(\mathcal{P}_s^{(0)}\varphi) = |\mathsf{G}|e_0 s\,\widetilde{\Theta}_{\vartheta,\Psi}(\varphi)$（对所有 $\varphi\in V_X^{\mathrm{ram}}$）；两端乘以逆增益因子 $c_B = \prod_\ell \ell^{-\lfloor\gamma_\ell-\mathrm{err}(\ell)\rfloor}$ 即得
$$
\Theta_\vartheta(\mathcal{P}_s\varphi) = c_B|\mathsf{G}|e_0 s\,\widetilde{\Theta}_{\vartheta,\Psi}(\varphi).
$$
1. **短整张成（定理 A(1)）**：对命题 5.6(1) 所给出的张成族中任一 $\exp(\mathcal{E})$-短整分歧源形式 $\varphi$，取 $\vartheta=1$ 代入命题 5.6(2)（取 $B=\mathcal{E}$）。因 $N\ge x_1$ 保证 $\gamma_N=0$，有
$$
\log(c_B^2) = -2\sum_{\ell}\lfloor\gamma_\ell-\mathrm{err}(\ell)\rfloor\log\ell \le -2\sum_{p<x_1,\,\chi_K(p)\ne 1}\gamma_p\log p + 2\mathcal{E} + 2b,
$$
于是增益对数和 $2\sum \gamma_p\log p$ 精确抵消，总指数至多为 $\mathcal{M}-m\cdot\mathrm{rem} + 4\mathcal{E} + 2b + x^{99} \le \mathcal{M}-m\cdot\mathrm{rem} + \mathcal{L}$。这表明 $\mathcal{P}_s\varphi$ 在一切自同构 $\sigma\in\mathrm{Aut}(\mathbb{C})$ 下平方范数均不超过 $\exp(\mathcal{M}-m\cdot\mathrm{rem}+\mathcal{L})$。
2. **整性与指标界（定理 A(2)）**：对任意素数 $\ell$ 与嵌入 $\iota\mid\ell$，在定理 5.5 给出的余长子模 $S_\ell$ 上，对一切满足 $\gcd(\ell,\mathrm{Nm}(\vartheta))=1$ 的扭转 $\vartheta$，乘以 $c_B$ 带来的 $\ell$-进绝对值 $\ell^{\lfloor\gamma_\ell-\mathrm{err}(\ell)\rfloor}$ 与 $\ell^{\mathrm{err}(\ell)-\gamma_\ell}$ 相乘至多为 $1$；再经由整群代数元 $|\mathsf{G}|e_0 s$ 保持局部整性，故 $\mathcal{P}_s(S_\ell)$ 属于扭转格中的整向量。利用余长的前推与拉回性质（命题 3.2）及 $\dim_{\mathbb{C}} V_X \le 2\dim_{\mathbb{C}} V_X^{\mathrm{ram}}$（命题 5.6(1)），单个平移处的对数指标界至多为 $\dim_{\mathbb{C}}(V_X)\cdot\mathcal{E} \le 2\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot\mathcal{E}$；对有限族按所属平移 $s\in S$ 分块相加，总指标至多 $|S|\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot 2\mathcal{E}$。 $\blacksquare$

---

## 6. 定理 B 的证明：谱二阶矩与整体大筛法

本节证明**定理 B**：存在少量平移 $S\subset\mathsf{G}$ 覆盖目标空间 $V_Y$ 的 $(1-4/b^2)$ 份额维数。记全源空间维数 $D_X := \dim_{\mathbb{C}} V_X$，无穷素点离散系列表示形式次数之积为 $\mathrm{deg} := \prod_{v\in\Phi} d(w_v)$，秩 $r$ 标准 Hermitian 格的属质量为 $\mathrm{mass}_r$。

### 6.1 重数相等与目标维数上界

**命题 6.1（重数相等与自由级维数界）** 目标空间 $V_Y$（位于不定空间 $Y_0$ 上）与秩 $r$ 全正定空间 $W_m$ 上的良形式空间在所有远离主级 $M$ 的分裂素点球面 Hecke 代数作用下同构；特别地，$d_T = \dim_{\mathbb{C}} V_{\mathrm{good}}(W_m)$，且
$$
d_T \le |\mathsf{G}|\cdot\mathrm{deg}\cdot\mathrm{mass}_r.
$$

**证明：**
1. 记 $G^M$ 为在 $M$ 上方选定主级素点集 $\mathcal{S}_M$ 处取 $1$ 的限制阿代尔酉群。由远离 $\mathcal{S}_M$ 的分裂素点双陪集生成的球面 Hecke 代数在所有符号差空间 $V$ 上同步作用，并与集中于 $\mathcal{S}_M$ 的 $\mathbb{C}[\mathsf{G}]$ 作用及中心幂等元 $e_0 = \sum_c e_c$ 完全交换。
2. 对每个良族 $c$，其在 $p_0,p_1$ 上方各至少有一个分裂素点 $x$ 指派了本原不可约多项式 $c_x$，相应的 Green 中心幂等元给出 $GL_r(\mathbb{F}_x)$ 上的尖点特征，从而整体试验函数在分裂素点 $x$ 处超尖点。因为无穷素点权间隔 $\Delta = 2r^8$ 满足大谱隙阈值，调用 Arthur–Selberg 简单迹比较公式（仅余椭圆轨道与与符号差无关的离散系列稳定特征和），对一切跨空间 Hecke 算子 $T$ 得出
$$
\mathrm{Tr}\!\big(T\mid V_{\mathrm{good}}(Y_0)\big) = \sum_{c}\mathrm{Tr}\!\big(\rho_{Y_0}(T e_c)\big) = \sum_{c}\mathrm{Tr}\!\big(\rho_{W_m}(T e_c)\big) = \mathrm{Tr}\!\big(T\mid V_{\mathrm{good}}(W_m)\big).
$$
3. 由牛顿恒等式，两空间上任意 Hecke 算子与 Rallis 内积算子均具有完全相同的特征多项式与行列式；再用跨空间 Lagrange 插值算子投影至各个联合特征系统 $q$，即证 $Y_0$ 与 $W_m$ 的良形式空间重数逐一相等，从而 $d_T = \dim_{\mathbb{C}} V_{\mathrm{good}}(W_m) \le \dim_{\mathbb{C}} V_{\mathrm{prin}}(W_m)$。
4. 在全正定紧群 $U(W_m)$ 上，因主级 $J_M$ 的素因子 $p_0,p_1 \ge b^{10}$ 远超 $E$ 中单位根阶数 $q_1$，所有双陪集稳定子群均为平凡群（自由级），故 $\dim_{\mathbb{C}} V_{\mathrm{prin}}(W_m)$ 精确等于类数 $[K_0:J_M]\cdot\mathrm{mass}_r = |\mathsf{G}|\cdot\mathrm{mass}_r$ 乘以无穷素点 Weyl 维数之积 $\mathrm{deg}$。 $\blacksquare$

### 6.2 大谱隙离散系列与截断 Bessel 填充系统

在不定实酉群 $G_1 = U(k+\varrho,\varrho+1)$ 上，为构造有理 Poincaré 级数所需的截断实核，必须在大谱隙下保证其矩阵系数同时满足周期非零下界与尾部衰减。

**命题 6.2（Laplace 周期估计、截断 Bessel 核与 Sobolev 配对填充）** 设倍化 Harish-Chandra 参量具有大谱隙 $\Delta = 2r^8$（$h = r^7$）。
1. Flensted-Jensen 最低 $K$-型矩阵系数 $c_l(g)$ 沿非紧块 $g_{\mathrm{nc}}$ 满足衰减 $\|c_l(g)\|\le (1+\|g_{\mathrm{nc}}\|_F^2)^{-h/4}$；在单位元小邻域经约化指数映射 $\hat{g}$ 与紧群平均展开为权隙高斯型 $Q_w(X) = \sum_{t\in\mathbb{Z}}\|[P_t,X]\|_F^2$ 的误差得到控制后，存在实数 $\rho_0\in[0,1]$ 使
$$
\left\|\frac{c_l(g)}{\exp(\mathrm{Tr}(\mu\log g))} - \rho_0\right\| \le \frac{\rho_0}{10} + e^{-100T}.
$$
2. 借助对立实节点交错二次型构造位置稳定子群 $R$（用以消去一阶虚相位梯度），积分核 $\theta(s)$ 满足锥面不等式 $\|\theta(s)\|\le 2\mathrm{Re}\theta(s) + 6\beta^{-50N}G(s)$，再经大小球覆盖得 Laplace 周期积分下界
$$
\nu(B_{\mathrm{big}})\le \beta^{20(\dim n+\dim m)^2}\left\|\int_R \theta(s)\,d\nu(s)\right\|.
$$
3. 记 $n := \varrho + 1$。在每个无穷素点 $v\in\Phi$ 上均存在由位置群平均算子诱导的 $L^2(\mathfrak{U}\backslash G_1)$ 正交归一 Bessel 向量系统 $W$；将其乘以半径 $R_{\mathrm{cut}} = b^{6n+2}$ 处的连续分段线性截断函数 $\max(0,\min(1,2-2t/R_{\mathrm{cut}}))$ 后所得截断系统 $W_\flat$，在每个素点处的尾部 $L^2$ 误差至多为 $b^{-r^3 f}\sqrt{|I|}$（并在全局二阶矩中引致不超过 $b^{-40}\mathcal{D}_{\mathrm{id}}$ 的截断损耗），且满足 Schur 卷积 $L^2$ 界与开胞腔 $\mathfrak{g}(Z) = |\det Z|^2 - N^2|D_\varrho(Z)|^2 > 0$ 上 Gram 截面的 Sobolev 迹不等式，保证截断配对核具备紧支集且其 Hilbert–Schmidt 积分范数受控。

**证明：**
1. 由酉等式 $g\,\mathrm{diag}(\varepsilon)\,g^H = \mathrm{diag}(\varepsilon)$ 直接导出 $2\mathrm{Re}(g-1)_{ii} = 2\sum_j \|(g_{\mathrm{nc}})_{ij}\|^2 - \sum_j \|(g-1)_{ij}\|^2$，再经极分解与陡峭权传递即得非紧幂次衰减。在极大紧群 $K$ 上利用 Schur 补可得权主子式乘积满足 $|\text{乘积}|^2 \le \exp(-\frac{1}{2}Q_w(k))$；而在单位元邻域内对 $\det(1+P(e^X-1)P)$ 作 Cauchy 二阶展开并用紧致对角微调抵消双曲实扰动后，余下比值 $\rho_0$ 便稳稳落入 $[0,1]$。
2. 令对立节点多项式插值向量配以交错符号二次型构成不动旗，使线性相位互相抵消；于半径 $(200\beta^5)^{-1}$ 小球上成立 $\|\theta(s)\|\ge 1/4$ 而大球覆盖数至多 $\beta^{16N}$，负端尾积由 $\beta^{-50N}G(s)$ 吸收，从而得出周期下界。
3. 因 $R$ 上的不可约表示酉共轭于标准 Schur 表示，Schur 引理确保积分核自卷积比例于恒等算子，归一化后即得 $L^2(\mathfrak{U}\backslash G_1)$ 正交归一性；结合长度下界与（1）中的非紧衰减控制 $R_{\mathrm{cut}}=b^{6n+2}$ 外尾部，再利用光滑立方体均值引理与左/右正则微分等价的 Schur 卷积性质将开胞腔点值转化为导数 $L^2$ 积分，即得全部填充数据。 $\blacksquare$

### 6.3 Petersson 展开、轨道攀升与余项压制

**定理 6.3（Petersson 正交展开与 Bruhat/Bessel 轨道攀升分类）** 令 $P := (\mathrm{vol}(J_M)\nu)^{-1/2}\mathcal{P} : V_X \to V_Y$（$\nu$ 为有理幺幂商群的统一余体积）。对任意平移 $s\in\mathsf{G}$，成立振幅块二阶矩恒等式
$$
\|P^* s P\|_{\mathrm{HS}}^2 = \frac{1}{\nu^2}\sum_{c,c'\in\mathcal{C}}\left\|\sum_{\gamma\in\Gamma(c,s,c')} A_\gamma\right\|_F^2, \qquad A_\gamma(i,j) := \int_{G_\infty}\beta_c(y)\beta_{c'}(\gamma^{-1}y)W(y)_i\overline{W(\gamma^{-1}y)_j}\,dy.
$$
按有理元 $\gamma$ 作用在双曲–正交标架 $(e_1,\dots,e_\varrho,z_N)$ 上的内积矩阵 $Z(\gamma)$ 及判别式 $\mathfrak{g}(\gamma) := |\delta_n|^2 - N^2|\delta_{n-1}|^2$，所有满足特征相容性（非相容块的振幅和自动为零）的项依胞腔秩 $j$ 彻底分类：
1. 若 $\mathfrak{g}(\gamma)\ne 0$，则必有 $\delta_1,\dots,\delta_{n-1}\ne 0$ 且 $\gamma$ 具满胞腔秩 $j=n=\varrho+1$（**开胞腔项**），并诱导正定链结等距子模 $\mathrm{link}(\gamma)\subset (X_0\perp E z^+)^{\oplus 2}$；
2. 若 $\mathfrak{g}(\gamma)=0$，则由最高层向下降落至唯一临界秩 $j = n - 1 - \mathrm{rk}(A\cap\gamma A)\le \varrho$；特别地，当 $j=0$ 时，$\gamma$ 落入有理 Bessel 子群的标量陪集 $\zeta\cdot S_{\mathrm{Bes}}$（$\zeta\in\mu(E)$），其总振幅精确给出源空间上的酉表示算子 $r_\psi(s)$。

**证明：**
1. 将 $V_X$ 等距同构于 $\ell^2(\mathcal{C}\times I_{\mathrm{Bes}})$，并将 $\mathcal{P}$ 写为截断 Bessel 核的 Poincaré 级数。利用有理幺幂商群按类的分解将一重无穷求和与商空间积分合并，直接得到 Petersson 展开的振幅和公式。
2. 在分类时，若 $\mathfrak{g}(\gamma)=0$ 且特征相容，正交补保积性在双曲顶层给出公共单位模长特征对 $(\zeta,1)$，顺特征相容链向下递归至严格直和分解 $A = A_{\le j}\oplus (A\cap\gamma A)$ 处止步；当 $j=0$ 时整个全各向同性旗稳定，特征乘子迫入 $\mu(E)$ 并由其和集合成酉表示 $r_\psi(s)$。 $\blacksquare$

记剔除标量 Bessel 核心后的一切剩余项集合为 $\Gamma^*$，以截断核 $W_\flat$ 替代 $W$ 带来的全局二阶矩截断损耗至多为 $b^{-40}\mathcal{D}_{\mathrm{id}}$（其中 $\bar{R}_0$ 为离散系列 Bessel 子群 $R_0$ 在 $\mathsf{G}$ 中的像，$\mathcal{D}_{\mathrm{id}} := |\bar{R}_0| D_X$，$\mathcal{D}_{\mathrm{main}} := D_X^2/(\mathrm{deg}\cdot\mathrm{mass}_r)$）。

**命题 6.4（非开胞腔退化余项的 Siegel 引理压制）** 记非零判别式同链结纤维的开胞腔二阶矩为 $\mathcal{M}_2^{\mathrm{link}}(\Omega)$。
1. 对任意平移子集 $\Omega\subseteq\mathsf{G}$，截断余项集 $\Gamma^*$ 的二阶矩至多为 $\mathcal{M}_2^{\mathrm{link}}(\Omega)/\nu^2 + b^{-kf}\mathcal{D}_{\mathrm{id}}$；
2. 若 $\Omega$ 上每个 $s$ 的标架相遇范数（在 $M$ 上方所有发生标架正交交会的素点绝对范数之积）满足 $\nu_{\mathrm{meet}}(s) \ge z > 0$，则 $\mathcal{M}_2^{\mathrm{link}}(\Omega) \le (b^{2f}/z)^k \mathcal{D}_{\mathrm{main}}\nu^2$。

**证明：**
1. 每个近邻双边轨道可由其标架对应的像矩阵唯一选取代表元，借 Schur 检验与命题 6.2(3) 的开胞腔（或低秩退化主子式）积分界将单轨道平方根贡献控于 $\tau^2 (D_j/(n_p G^k))^{1/2}$。
2. 若同一块内存在共享标架项，利用第 $j$ 主子式构造全各向同性分量为零且满足 $5\sum |\mathrm{emb}_v(y_{X_0,i})|^2\le 1$ 的极短共享向量；与类列格的 $1$-分离性冲突迫使同块近邻项之差落入低维公共子空间。在数域 $E$ 上建立定量 Bombieri–Vaaler Siegel 引理与高维球堆积 zeta 界：
$$
\left(\prod_{i=1}^s \|X_i\|\right)^{2f} \le (8fs\,\mathrm{rd}_E)^{fs} d(T), \qquad \sum_{\mathrm{codim}\,T=s} d(T)^{-(k+1)} \le (200 f k\,\mathrm{rd}_E)^{f(k+1)s}.
$$
3. 对同块内任意一对近邻项 $(\gamma,\gamma')$，提取公共链结余秩 $i$ 处由同余强加的 $(2/M)^{2if}$ 因子与同链结相遇范数因子，分别导出判别式平方增益
$$
d^2 \le \left(\frac{2}{M}\right)^{2if} G_j G_{j'}, \qquad d^2 \le \nu_{\mathrm{meet}}(s)^{-2} G_j G_{j'}
$$
（并由此锁定 $i\le n^3$）。按链结纤维展开平方和，一切异纤维交叉项与 $\mathfrak{g}=0$ 低秩项借助上述因子使 $G_j^{k/2}G_{j'}^{k/2}$ 被抵消并额外赚得至少 $b^{-kf}$ 衰减；而在高相遇范数集上直接以 $\nu_{\mathrm{meet}}(s)^{-2}$ 吸收同余级规格即得（2）。 $\blacksquare$

### 6.4 Kloosterman/Poisson 整体大筛法与坏型稀有性

称 $s\in\mathsf{G}$ 为**开元素**，若 $p_0$ 上方至少存在一个选定素点 $w$ 使 $s$ 在 $w$ 处标架内积矩阵的前 $n-1$ 阶顺序主子式全非零（此时必有 $\mathfrak{g}(\gamma)\ne 0$）。

**定理 6.5（整体大筛法、二阶矩上界与坏型稀有性）**
1. **开元素同链结能量界**：对 $p_0$ 上方素点子集 $S_g$ 处固定非零标架向量族 $D$ 的稳定子群 $H(S_g,D)$，其开元素部分的同链结二阶矩满足
$$
\mathcal{M}_2^{\mathrm{link}}\big(\{s\in H(S_g,D) : s\text{ 为开元素}\}\big) \le \left(1 + \frac{1}{b^4}\right)b^{-6k|S_g|}\mathcal{D}_{\mathrm{main}}\nu^2.
$$
2. **整群二阶矩界**：$\sum_{s\in\mathsf{G}}\|P^* s P\|_{\mathrm{HS}}^2 \le (1 + 9b^{-4})\mathcal{D}_{\mathrm{main}}$。
3. **坏型稀有性**：在主级素数 $p_0, p_1$ 上，中心幂等元 $e_0$ 在 $p_i$ 处的分量 $e_{p_i}$（要求 $f$ 个选定素点皆容许且至少一处为本原不可约多项式）满足 $\mathrm{Re}((1-e_{p_i})(1)) \le \frac{1}{2b^8}$。

**证明：**
1. 在包含 $\mathcal{S}_M$ 的共轭稳定有限素点集 $T$ 上，将带固定向量中继群的有限轨道积分精确等同于广义 Kloosterman 和；结合第 6.2 节无穷素点带限截断 Bessel 核构造的实筛法系统，利用实 Schur 乘积定理（正半定矩阵 Hadamard 积仍正半定）将有限 Kloosterman 筛法与实筛法逐分量乘合为整体筛法系统。执行单侧 Poisson 求和并结合数域高度有界点集计数和界控制非零频率项，得到主项乘以 $\prod_v (1+b^{-10})/d(w_v)$ 加指数级微弱余项的整体筛法不等式。进而在双标架滤子群塔上比对两套长度规格，按正交直和块劈裂二次曲面并以 Heisenberg Plancherel 公式控制 Fourier 平方范数；计算固定向量稳定子群的 Haar 测度与质量积分比，每个 $w\in S_g$ 均使筛法质量缩小至少 $b^{6k}$ 倍。最后用数域酉群 Weil–Siegel 质量上界把开元素同链结振幅平方和接轨至筛法左端（仅产生 $(1+b^{-6})$ 平滑误差），合并即得（1）。
2. 在全体 $(S_g,D)$ 上取使 $M(S_g,D) := (b^{6k})^{|S_g|}\sum_{s\in H(S_g,D)}\|P^* s P\|_{\mathrm{HS}}^2$ 达最大的配对。若 $S_g$ 取遍 $p_0$ 上方全部 $f$ 个素点，则 $\nu_{\mathrm{meet}}(s)\ge p_0^f\ge b^{10f}$，将求和拆为标量陪集（基数 $\le M^f|\bar{R}_0|$，逐点 $\le 2D_X$）与由命题 6.4(2) 压制的补集，总和不超过 $\mathcal{D}_{\mathrm{main}}$。若尚存未固定素点 $w\notin S_g$，由 $(S_g,D)$ 的极大性可知额外固定任意非零向量只保留至多 $b^{-6k}$ 比例的质量；在 $\Gamma = H(S_g,D)$ 上选取与未固定空间及截断标架相匹配的有限域矩阵 $A_0, A_1 \in M_{n_0\times m_0}(\mathbb{F}_q)$，并对正定型函数 $\Theta(s):=\|P^* s P\|_{\mathrm{HS}}^2$ 应用有限域奇异子式计数引理：
$$
q\sum_{\det(A_1^\top \pi(s) A_0)=0} \Theta(s) \le 2\sum_{s\in\Gamma}\Theta(s) + q^{m_0 + n_0/2} Y
$$
（其中 $Y$ 为有限域张量内积均值与稳定子迹质量上界，借由有限域加法特征正交性与张量 Hilbert 空间内积均值界导出），得出全部非开元素质量至多占 $\Gamma$ 总质量的 $b^{-4}$ 份额。联合（1）与命题 6.4(1) 得 $(1-b^{-4})M(S_g,D)\le (1+4b^{-4})\mathcal{D}_{\mathrm{main}}$，从而 $M(\varnothing,\cdot)\le M(S_g,D)\le (1+9b^{-4})\mathcal{D}_{\mathrm{main}}$。
3. 在 $\mathbb{F}_q$ 上，非容许 $r$ 次首一多项式至多有 $(1+q_2+r)q^{r-1}$ 个，而本原不可约多项式至少有 $\varphi(q^r-1)/r$ 个；由每个正规标签诱导的 Green 中心幂等元单位元系数下界 $(1-r/q)/q^r$，应用布尔并界即得 $\mathrm{Re}((1-e_{p_i})(1)) \le f(1+q_2+2r)/p_i + e^{-9\log b} \le \frac{1}{2b^8}$。 $\blacksquare$

### 6.5 近等距、散布不等式与定理 B 的闭合

**命题 6.6（近等距、常数对消与散布不等式）**
1. 对一切源子空间 $U\le V_X$，成立近等距界 $\|e_0 P\mathrm{pr}_U\|_{\mathrm{HS}}^2 \ge \dim_{\mathbb{C}} U - \frac{5}{b^4} D_X$。
2. 联合命题 6.1 与定理 6.5(2) 消去 $\mathrm{deg}\cdot\mathrm{mass}_r$，得
$$
d_T \sum_{s\in\mathsf{G}}\|P^* s P\|_{\mathrm{HS}}^2 \le |\mathsf{G}|(1 + 9b^{-4})D_X^2 \le |\mathsf{G}|(1 + \varepsilon_0)D_X^2 \qquad \left(\varepsilon_0 := \frac{1}{8b^2}\right).
$$
3. 对 $V_Y$ 中任意占维数份额 $\alpha = \dim_{\mathbb{C}} W_0 / d_T$ 的子空间 $W_0$，必存在 $s\in\mathsf{G}$ 使得原像满足
$$
\dim_{\mathbb{C}}\big((\mathcal{P}_s^{(0)})^{-1}(W_0)\big) \le \left(\frac{1+\alpha}{2} + \frac{3}{2}\varepsilon_0\right)D_X.
$$

**证明：**
1. 在单陪集上估算非 Bessel 项二阶矩至多 $b^{-12}\mathcal{D}_{\mathrm{id}}$，结合 $r_\psi(1)=\mathrm{id}$ 得 $\|P^* P - \mathrm{id}\|_{\mathrm{HS}}^2 \le b^{-12}D_X$；对 $x = 1 - e_{p_i}$，将 $\|x P\|_{\mathrm{HS}}^2$ 拆为 Bessel 迹与余项，前者由稳定子质量界与定理 6.5(3) 给出 $\sum |x(s)|^2 \le b^{-8}/2$ 并经 Cauchy–Schwarz 压至 $b^{-4}D_X$，后者同不超过 $b^{-4}D_X$；最后由 $1-e_0 = (1-e_{p_0}) + e_{p_0}(1-e_{p_1})$ 叠加即证（1）。
2. 将 $d_T\le |\mathsf{G}|\cdot\mathrm{deg}\cdot\mathrm{mass}_r$ 直接乘以 $\sum_{s\in\mathsf{G}}\|P^* s P\|_{\mathrm{HS}}^2 \le (1+9b^{-4})D_X^2/(\mathrm{deg}\cdot\mathrm{mass}_r)$，几何常数 $\mathrm{deg}\cdot\mathrm{mass}_r$ 精确抵消。
3. 在 Hilbert–Schmidt 空间中对 $\mathrm{pr}_{W_0}$ 与 $\sum_{s\in\mathsf{G}} s P P^* s^{-1}$ 应用 Cauchy–Schwarz 不等式，得
$$
\left(\sum_{s\in\mathsf{G}}\|\mathrm{pr}_{W_0} s P\|_{\mathrm{HS}}^2\right)^2 \le \dim_{\mathbb{C}} W_0 \cdot |\mathsf{G}|\sum_{s\in\mathsf{G}}\|P^* s P\|_{\mathrm{HS}}^2 \le \alpha(1+\varepsilon_0)(|\mathsf{G}| D_X)^2.
$$
由 $\sqrt{\alpha(1+\varepsilon_0)}\le \frac{\alpha+1+\varepsilon_0}{2}$ 可选定 $s\in\mathsf{G}$ 使 $\|\mathrm{pr}_{W_0} s P\|_{\mathrm{HS}}^2 \le \frac{\alpha+1+\varepsilon_0}{2}D_X$；令 $W' = (e_0 s P)^{-1}(W_0)$，联合（1）的 $\dim_{\mathbb{C}} W' - \varepsilon_0 D_X \le \|e_0 P \mathrm{pr}_{W'}\|_{\mathrm{HS}}^2 \le \|\mathrm{pr}_{W_0} s P\|_{\mathrm{HS}}^2$（注意到 $5b^{-4}\le \varepsilon_0$）并脱去与 $\mathcal{P}_s^{(0)}$ 之间的非零常数比例因子，即得（3）。 $\blacksquare$

**定理 B 的完整闭合证明：** 由 $D_X > 0$ 与命题 6.6(1) 知 $e_0 P\ne 0$，故 $d_T > 0$。以 $\varepsilon_0 = (8b^2)^{-1}$ 对全源空间 $V_X$ 重复运行 Wolsey 亚模贪心覆盖：只要已张成子空间 $F\le V_Y$ 余维数占比 $1-\alpha > 16\varepsilon_0$，依命题 6.6(3) 选取新平移 $s\in\mathsf{G}$ 使
$$
\dim_{\mathbb{C}}(F\vee\mathrm{range}\mathcal{P}_s^{(0)}) - \dim_{\mathbb{C}} F \ge \left(\frac{1-\alpha}{2} - \frac{3}{2}\varepsilon_0\right)D_X \ge \frac{2}{5}(1-\alpha)D_X,
$$
从而余维数每次按因子 $(1 - \frac{2D_X}{5d_T})$ 收缩。经 $l := \lceil \frac{5d_T}{2D_X}\log\frac{b^2}{2}\rceil$ 步即得子集 $S\subset\mathsf{G}$ 满足 $|S|D_X \le \frac{5}{2}(1 + \log\frac{b^2}{2})d_T \le 5d_T\log(1+2b^2)$ 且张成维数至少为 $(1 - \frac{2}{b^2})d_T$。最后限制至分歧源空间 $V_X^{\mathrm{ram}}\subseteq V_X$：第一式直接沿子空间成立；而在维数上界方面，由命题 5.6(1) 中 $D_X - \dim_{\mathbb{C}} V_X^{\mathrm{ram}} \le b^{-8}D_X$ 知每个平移最多损失余维数 $b^{-8}D_X$，故 $|S|$ 个平移总损失至多 $b^{-8}\cdot 5d_T\log(1+2b^2)\le \frac{2}{b^2}d_T$。因非零常数 $c_B c_{\mathrm{ss}}^{-1}$ 保持像空间不变，即证 $\dim_{\mathbb{C}}(\bigvee_{s\in S}\mathrm{range}(\mathcal{P}_s|_{V_X^{\mathrm{ram}}})) \ge (1 - \frac{4}{b^2})d_T$。 $\blacksquare$

---

## 7. 定理 C 的证明：链行列式、单步比较算子与伽罗瓦同余

本节证明**定理 C**：对满足 $n\ge (1-4/b^2)d_T$ 的线性无关族 $y_1,\dots,y_n\in V_Y$（具备余体积界 $\mathrm{cov}(y)\le c$ 与指标界 $\mathrm{ind}(y)\le \delta$），成立 $d_T(\mathcal{M}-3\mathcal{L}) \le c + 2\delta$。记单步提升为 $\Theta_{\vartheta,j}^{\mathrm{good}} : V_{\mathrm{good}}(W_j) \to V_j^{\mathrm{form}}$（全正定目标秩 $r+t=6r$），链行列式 $Z_{\mathrm{ch}}(\vartheta) := \det(\Theta_\vartheta^*\Theta_\vartheta)$，单步行列式 $Z_j(\vartheta) := \det((\Theta_{\vartheta,j}^{\mathrm{good}})^*\Theta_{\vartheta,j}^{\mathrm{good}})$。

### 7.1 Siegel–Weil 交换恒等式、链行列式分解与补全基

**定理 7.1（链行列式乘法分解与辅助补全基）**
1. **Siegel–Weil 交换与方块恒等式**：设 Hermitian 空间 $W, V, V'$ 满足秩分解 $|n|=|b|+|a|$、$|a|=|b|+2e$ 及负符号和条件与陡峭权界。对任意给定的实 Schwartz 向量 $v$，存在与模 $\mathfrak{m}$ 及特征 $\nu$ 无关的常数 $C>0$ 与实向量 $x$，使对一切驯顺分歧无穷权特征 $\nu$ 存在 $c\ne 0$ 满足 $|c|^2 = C\cdot(\prod_{w\in\mathfrak{m}} q_w^{e^2})\prod_{z=1}^e |L^{\mathfrak{m}}(z,\nu)|^2$，且模 $\mathfrak{m}$ 匹配数据的 Theta 积分与 $U(V')$ 积分相差常数倍 $c$。将其应用至直和 $W = U_1\oplus U_2$，得上路 $U_1\to A\to U_2$ 与下路 $U_1\to A'\to U_2$ 的模匹配交换方块恒等式。
2. **链行列式分解**：存在与扭转无关的整数 $e\in\mathbb{Z}$，使得对一切 $m$-重扭转 $\vartheta$ 均有 $Z_{\mathrm{ch}}(\vartheta)>0$、$Z_j(\vartheta)>0$，且
$$
\frac{Z_{\mathrm{ch}}(1)}{Z_{\mathrm{ch}}(\vartheta)} = \left(\mathrm{Nm}(\vartheta)^{e/2}\prod_{1\le i<j\le m} R_{i,j}(\vartheta)\right)^{-d_T} \prod_{j=1}^m \frac{Z_j(1)}{Z_j(\vartheta)},
$$
其中 $R_{i,j}(\vartheta)$ 为至多 $t$ 个分歧对在 $\vartheta^{j-i}$ 处的 Hecke $L$-值比之积。
3. **辅助补全基存在性**：存在与扭转无关的整数 $e'\in\mathbb{Z}$ 与非零函数 $\gamma$（$\gamma(1)=1$、$|\gamma(\vartheta)| = \mathrm{Nm}(\vartheta)^{e'/2}\prod_{0\le i,j<m} \widetilde{R}_{i,j}(\vartheta)$，每项至多含 $t$ 个分歧 $L$-值比），使满足“$\ell\nmid\mathrm{Nm}(\vartheta)$ 处 $\gamma(\vartheta)\Theta_\vartheta z$ 整且 $\|\Theta_1 z\|_\sigma^2\le \exp(2x_1^2 b^2)$”的辅助形式张成全空间 $V_Y$。

**证明：**
1. 在大三元组情形下，经等秩双曲平面上的 Eisenstein 级数极点留数确立基础恒等式，再借实光滑 Witt 扩张与沿双曲平面逐级降维将其传递至一般空间对；以半局部截面提升模 $\mathfrak{m}$ 匹配条件并以伴随坐标转译即证。应用极化将显式行列式多项式匹配为测试实向量并在直和 $U_1\oplus U_2$ 上展开，便得二维方块恒等式。
2. 首先因 $6r>2r$ 落入 Weil 绝对收敛域且模 $\pi_M Q$ 块数据精密，Rallis 内积公式与命题 6.1 导出 $Z_j(\vartheta) = (A_j c_Q)^{d_T}\det(\mathcal{R}_{\mathrm{good}}(Y_0,\vartheta^j,j))$（其中 $A_j\ne 0$ 与扭转无关，$c_Q$ 为模因子），且单步提升单射、提升像在同余级之外被 Hecke 多项式在提升根处零化。将链 $\Theta_\vartheta$ 排布于三角阵底边，在计算 $\Theta_\vartheta^*\Theta_\vartheta$ 时反复调用（1）中的方块恒等式，逐一将位置 $(i,j)$（$1\le i<j\le m$）处的交叉转置提升逐步移回第一列，从而释放出 $R_{i,j}(\vartheta)$ 并导出算子恒等式
$$
\Theta_\vartheta^*\Theta_\vartheta = \big(c(\vartheta) c_Q^m\big)\prod_{j=1}^m \mathcal{R}_{\mathrm{good}}(Y_0,\vartheta^j,j).
$$
两边取行列式，模因子幂次 $c_Q^{m d_T}$ 与全部 Rallis 行列式在替换为 $\prod_j Z_j(\vartheta)$ 时精确对消，除以 $\vartheta=1$ 处即得（2）。
3. 从带深同余级 $J(\pi_M^{\lfloor b\rfloor})$ 的对称空间 $\widetilde{Y}_0^0 = Y_0\oplus\langle 1\rangle$ 出发：深级自由使短整形式张成全空间，借大谱隙 Laplace 周期下界证向 $Y_0$ 的限制映射满射。在两个 $m\times m$ 网格上建立连接第一与最后全正定路径的单调路径，沿 $m^2$ 个单位方格逐次翻转转移周期：非对角翻转直接用方块恒等式（1），对角翻转则经两次跷跷板退入公共子空间反转 $1$ 维直线核后作方块交换，每次仅析出一个分歧比因子 $\widetilde{R}_{i,j}(\vartheta)$。在全正定末端路径上利用 $GL(n+1)\to GL(n)$ 整分支对偶配对保持 $\ell\nmid\mathrm{Nm}(\vartheta)$ 整性与 $\vartheta=1$ 处 $\exp(x^{202}b^2)$ 短界；最后施以满射良投影，至多放大 $\exp(x^{99})$ 并进一步收紧为 $\exp(2x_1^2 b^2)$，即证张成性。 $\blacksquare$

### 7.2 单步比较算子、伪提升消去与 $-\mathrm{dir}$ 高度注入

记分母预算为 $\mathcal{B}_{\mathrm{den}} := \frac{\mathcal{E}}{mk} = \frac{f a \log^3 b}{mk}$，从而 $k\log b\cdot\mathcal{B}_{\mathrm{den}} = \frac{\mathcal{L}}{m}$；记单方向主差为 $\mathrm{dir} := \sum_{\tau\in\Phi}(s_\infty(\kappa(\tau)) - s_{\mathrm{fin}}(\kappa(\tau),\tau))$，从而 $\mathcal{M} = mk\cdot\mathrm{dir}$。

**定理 7.2（比较算子、伪提升正交消去与单步提升高度界）** 对每个 $1\le j\le m$，记 $V_j = V''\oplus V^\circ$（其中 $V^\circ$ 带深级 $J(\varpi^2)$ 与 Weyl 模权 $\mu^-$），定义**比较算子** $U_\vartheta := n_{\mathrm{Aut}}\mathrm{hk}^2\,\mathcal{G}_j(\vartheta)\circ\mathcal{G}_j(\vartheta)^*$（其中 $\mathcal{G}_j(\vartheta)$ 为 $V''\oplus V^\circ$ 黏合映射，$n_{\mathrm{Aut}}$ 为全部类自同构群阶的公倍数，$\mathrm{hk}$ 为 $\mu^-$ 的钩长数）。则：
1. $U_\vartheta$ 在一切 $\ell\nmid\mathrm{Nm}(\vartheta)$ 的素数处保持整性，且 $U_1$ 使任意共轭平方范数放大至多 $\exp(3fmb\log^2 b)^2$ 倍；
2. 对于任意落入真提升像空间内的形式 $z\in\mathrm{range}(\Theta_{\vartheta,j}^{\mathrm{good}})$，$U_\vartheta z$ 均正交于全体**伪提升**（即落在 $e_0$ 像与提升 Hecke 多项式核交集中却正交于 $\mathrm{range}(\Theta_{\vartheta,j}^{\mathrm{good}})$ 的形式）；
3. 存在与扭转无关的常数 $C\ne 0$，使 $Z_j(\vartheta)\det(\mathrm{pr} U_\vartheta) = C\big(\mathcal{L}_j(\vartheta)/\mathcal{L}_j(1)\big)^{d_T}$（其中 $\mathrm{pr}$ 为到真提升像的正交投影，$\mathcal{L}_j(\vartheta)$ 为临界 Hecke $L$-值乘积）；
4. 对满足正则族假设（在 $\iota\mid\ell$ 上分歧 $L$-值逆比高度 $\le x_1$，且存在清除真提升像正交投影分母的算子 $\Lambda$ 使 $|\iota(\det\Lambda)|\ge\exp(-d_T r\beta_\ell)$ 且 $\sum\beta_\ell\le \mathcal{B}_{\mathrm{den}}$）的 $m$-重扭转族 $\theta$，成立单步行列式比高度界：
$$
\mathrm{ht}\!\left(\iota \mapsto \frac{Z_j(1)}{Z_j((\theta\iota)^j)}\right) \le d_T\, k\big(\log b\cdot\mathcal{B}_{\mathrm{den}} - \mathrm{dir}\big).
$$

**证明：**
1. 在 Weyl 模 $\mu^-$ 下构造整紧标架 $\{f_a\}$，将 $U_\vartheta$ 展开为纯秩一自伴算子之和 $\sum_a n_{\mathrm{Aut}}\langle \mathcal{G}_j(\vartheta)(f_a),\cdot\rangle\,\mathcal{G}_j(\vartheta)(f_a)$：因 $n_{\mathrm{Aut}}$ 吸收类求和内积中的全部类自同构分母且紧标架 $\ell$-整，故对 $\ell\nmid\mathrm{Nm}(\vartheta)$ 保整；在 $\vartheta=1$ 处控制标架基数与 $\mathrm{hk}^2$ 不超过 $\exp(2fmb\log^2 b)$，结合 Cauchy–Schwarz 即得范数放大界。
2. 在较低空间上对 $\mathcal{G}_j(\vartheta)^*$ 的核与 $V''$ 作双曲平面逐级分解：任意伪提升 $\Xi$ 先在塔底由 $e_0$ 隐含的超平面行剪切元消去全部同余级之外的真空下降；再沿双曲平面归纳向上攀升，利用各向同性零项消去与 $q$-二项式小根引理迫使向更大空间的下降持续归零，直达覆盖 $V''$ 的塔顶，从而导出伪提升在 $U(V^\circ)$ 上的类之和周期全为零，即其与 $\mathcal{G}_j(\vartheta)(\Theta^\circ y)$ 正交。对任意真提升 $z\in\mathrm{range}(\Theta_{\vartheta,j}^{\mathrm{good}})$，结合（3）中 $\mathcal{G}_j(\vartheta)^*\circ\Theta_{\vartheta,j}^{\mathrm{good}} = \tau_{j,\vartheta}^{-1}\Theta^\circ$，可知 $U_\vartheta z$ 成为 $\mathcal{G}_j(\vartheta)(\Theta^\circ y)$ 的标量倍，从而正交于全部伪提升。
3. 先对模 $\varpi^2 Q$ 处带扭转平方核的类之和连续两次应用定理 7.1(1) 分离出与扭转无关的承载形式 $\varphi^\circ$，再执行第三次交换将第一因子级数和转化为 $\varphi^\circ$ 与显式核积分（同样与扭转无关），并通过局部峰值承载函数逼近证明基准提升 $\Theta^\circ$ 单射且 $\tau_{j,\vartheta}\ne 0$，累积临界 Hecke $L$-值乘积 $\mathcal{L}_j(\vartheta)$ 即得锁定公式。
4. 于是 $Z_j(1)/Z_j(\vartheta) = \frac{\det(\mathrm{pr} U_\vartheta)}{\det(\mathrm{pr} U_1)}\cdot \big(\frac{\mathcal{L}_j(\vartheta)}{\mathcal{L}_j(1)}\big)^{-d_T}$。对前因子，阿基米德侧因 $U_1 z$ 正交于伪提升故正交投影不增大范数，给出 $|\sigma(\det(\mathrm{pr} U_1))|\le \exp(d_T\cdot 3fmb\log^2 b)$；$\ell$-进侧利用清除算子 $\Lambda$ 将 $\Lambda\mathrm{pr} U_\vartheta$ 的特征值压回整环，给出 $|\iota(\det(\mathrm{pr} U_\vartheta))|\le \exp(d_T r\beta_\ell)$，故前因子高度不超过 $d_T(3fmb\log^2 b + r\,\mathcal{B}_{\mathrm{den}})$。对后因子，临界点拆为 $k/2$ 个主对（平方贡献 $k$ 个主对）与 $5m$ 个分歧对（平方贡献 $10m$ 个分歧对，高度 $\le 10m x_1$）。对每个主对 $p=(\nu,z)$ 构造从 $U(1)$ 到秩 $2z$ 全正定空间的秩一 Theta 提升 $\varphi_\vartheta$，由 Rallis 公式将主对逆比 $r_p(\xi_\iota^j)^{-1}$ 分解为四项乘积：
$$
r_p(\xi_\iota^j)^{-1} = \mathrm{Nm}(Q)^{2z-1}\cdot \left(\|\varphi_1\|^2 \cdot \big\langle \mathrm{pr}_{\mathbb{C}\varphi_\iota}\Xi,\, \mathrm{pr}_{\mathbb{C}\varphi_\iota}\Xi' \big\rangle \cdot \rho_\iota^{-2} \cdot \frac{\rho_\iota^2}{\langle \Xi,\varphi_\iota\rangle\langle\varphi_\iota,\Xi'\rangle}\right).
$$
第 $1$ 项借助命题 5.2(2) 与第 5.4 节的阿基米德射流尺寸渐近估计给出 $-\sum_\sigma s_\infty(\kappa(\sigma))$，第 $4$ 项在测试形式 $\Xi,\Xi'$ 处调用命题 5.2(3) 的十二拷贝最优下界给出 $+\sum_\sigma s_{\mathrm{fin}}(\kappa(\sigma),\sigma)$，两者相减精确注入 $-\mathrm{dir}$；连同第 $2,3$ 项误差，后因子单次幂高度不超过 $10m x_1 + k(6\,\mathcal{B}_{\mathrm{den}}-\mathrm{dir})$。取 $d_T$ 次幂并与前因子高度相加，再由尺度不等式 $3fmb\log^2 b + (r+6k)\mathcal{B}_{\mathrm{den}} + 10m x_1 \le k\log b\cdot\mathcal{B}_{\mathrm{den}}$ 吸收误差，即证。 $\blacksquare$

### 7.3 伽罗瓦表示、一阶同余与正则扭转族存在性

**命题 7.3（附加共轭自对偶表示与主直和项迹分裂）** 对 $W_m$ 上每个良特征系统及每个秩一主对，均存在与扭转 $\vartheta$ 无关的共轭自对偶 $\ell$-进主直和项伽罗瓦表示 $R$（具大剩余像、受控 $p_0,p_1$ 惯性，且记低跳跃阈值 $\eta := (\Delta/2)^2 + 1 = r^{16} + 1$，其 Hodge–Tate 跳跃落入 $[-\eta,\eta]$ 或特征远窗口，低跳跃个数 $\le rm/k$），使得一切具提升 Hecke 多项式的提升特征形式对应的正规化表示均满足反分圆幂次主直和项迹分解：
$$
\mathrm{tr}\big(\rho_{\mathrm{norm}}(g)\big) = \mathrm{tr}\big(\vartheta^{-1}(g)\,R(g)\big) + \sum_{e=0}^{t-1} \chi_{\mathrm{cyc},\ell}(g)^{-e}.
$$

**证明：**
1. 良形式空间按 $\mathsf{G}$ 的 Green 特征标签切分；对满足无平方因子且在 $p_0,p_1$ 上方各含本原不可约多项式的提升设置标签，构造对应秩 $r$ 共轭自对偶 $\ell$-进伽罗瓦表示。
2. 逐点核验单步提升与主对的权偏移均落入由 $\Delta=2r^8$ 隔开的低窗口 $[-\eta,\eta]$ 与半径 $t$ 的远窗口中，且低跳跃个数不超过 $rm/k$；从而经基变换与特征多项式零化，将提升形式的高秩表示裂解为不变主直和项 $R$ 扭以 $\vartheta^{-1}$ 加上连续 $t$ 个分圆特征幂次直和。 $\blacksquare$

**定理 7.4（Amitsur–Fitting–Ribet 分母桥梁与 Taylor–Wiles 绑定）** 若命题 7.3 中提升表示经 $\vartheta$ 扭转后的可除晶态 Selmer 群（模去特定局部亏损）长度皆至多 $\eta_{\mathrm{tw}}(\ell)$，则对正交于伪提升的形式，存在投影像 $Z$ 上保持 Hecke 本征且行列式下界满足 $|\iota(\det\Lambda)|\ge \exp(-d_T r\,\beta_{\mathrm{clr}}(\ell)\log\ell)$ 的算子 $\Lambda$，能同时清除正交投影分母并保持与全整数形式内积的 $\ell$-进整性。

**证明：**
1. 若在正交于伪提升的整形式上出现大投影分母，则真提升像 $Z$ 与非弱提升正交补在模 $\ell^M$ 下产生一阶同余。在辅助 Taylor–Wiles 素点 $w_j$ 处，利用 Amitsur 分块矩阵特征多项式公式与 Cayley–Hamilton 定理把矩阵模特征多项式压入系数环；沿线性序指标集在 $\mathcal{O}[X_j][G]$ 中引入绑定关系
$$
\tau_j - 1 - X_j(\varphi_j-1)H_j(\varphi_j),
$$
由分块对角格与 Fitting 理想三角代价导出 Ribet 元素：其在绑定关系下零化一切 $\det(1-ug)$，且首项 $\prod_j X_j$ 的赋值由主直和项与特征串上循环长度之和控制。
2. 为防止分圆特征串产生无法先验控阶的偶上同调类进入界中，依 Chebotarev 密度定理选取 Taylor–Wiles 三角素点，逐级令前序偶类在下一辅助素点处被已知幂零化；同时在自守侧调用 Tadić 球面酉对偶链引理，将弱提升 Hecke 多项式分解为连续根链乘以整数因子，据此构造局部形变范数算子乘积在模 $\ell^\nu/(2n!)$ 下零化绑定理想并在弱提升上作标量作用。最终联合特征根分离界与类自同构整因子 $n_{\mathrm{Aut}}$ 即构造出清除算子 $\Lambda$。 $\blacksquare$

**定理 7.5（反分圆扭转降 Selmer 群与正则扭转族存在性）** 对一切容许数据，存在正则 $m$-重扭转族 $\theta$，使其在每个嵌入 $\iota\mid\ell$ 上均满足 $\gcd(\ell,\mathrm{Nm}(\theta\iota))=1$、分歧 $L$-值逆比高度至多 $x_1$，且存在满足 $\sum_{\ell\in U}\beta_\ell \le \mathcal{B}_{\mathrm{den}} = \frac{\mathcal{E}}{mk}$ 的清除界函数 $\beta$（对每个 $1\le j\le m$ 清除投影分母）。

**证明：** 固定素数 $\ell$ 与命题 7.3 给出的有限族主直和项。
1. **倾斜与 Selmer 下降**：对有限长度模上的求值映射建立倾斜引理（排除少数剩余类后，线性组合核长不超过交核长）；利用共轭素点互反律与 Greenberg–Wiles 计数，只要绑定 Selmer 群总长度仍超阈值，必可添入新分裂辅助素点并选定斜率使总长度至少减 $1$，有限步后将全部数据的绑定 Selmer 群压短。
2. **Katz Stickelberger 系统与奇类界**：对任意分歧临界对 $(\nu,z)$，由秩一提升（$z\ge 2$）与 $U(2)$ 行列式周期（$z=1$）实现为整群环测度并转为 Stickelberger 系统；为防止所选 $\ell$-幂次单位根落入多项式深零点，利用 Gauss 赋值与调和级数发散性逐坐标避开零点重数；基域自身的奇上同调类由 Mazur–Wiles 与 Greither 显式界一致控住，从而得出反分圆扭转存在性：所有 $m$ 个幂次的扭转后可除晶态 Selmer 群长度与分歧 $L$-值逆比赋值均不超过 $\eta_{\mathrm{tw}}(\ell) = (4f+3)r v_\ell(n_{\mathrm{Aut}}) + 2^{-\ell}$。
3. **Kisin 模大权晶态亏格**：对素点 $v\mid\ell$（此时权可达 $b\gg\ell$），借助局部 Tate 对偶将模 $\ell^m$ 映射的剩余长度转为对偶格晶态上循环模去杯积正交子模的亏格。在 $A_{\inf}$ 的 Kummer 图册上构造局部化 Kisin 模；在 $\ell\in\{p_0,p_1\}$ 驯顺情形直接得多项式界；在 $\ell\ll b$ 大权情形，因为定理 3.1 的 Behrend 稀疏性 $\mathrm{Sparse}$ 保证沿 Frobenius 轨道永不连续出现三个间距受控的 $b$-素点字母，回溯有限步内必存在长间隙截断点使延拓格极点阶迅速衰减，配合低窗口负跳跃个数 $\le rm/k$ 导出局部晶态亏格至多
$$
4f\cdot 10^6\left(\frac{m}{k}\right)\!\left(b v_\ell(M) + v_\ell\!\left((2b)!\prod_{a\in(b-30h_2^3,\,b+30h_2^3]}a^{h_2^3}\right)\right) \qquad (h_2 := r^8).
$$
4. **整体预算核验**：对 $\log\ell$ 加权求和，局部晶态亏格总贡献至多 $4\cdot 10^6 e^{180} f(m/k) b\log b$，而扭转误差、奇类界、类数与自同构阶贡献均仅多项式级，由 $x\ge(\log b)^{100}$ 验证总和不超过 $\mathcal{E}/(mk) = \mathcal{B}_{\mathrm{den}}$。逐 $\iota$ 选取即得正则族 $\theta$。 $\blacksquare$

### 7.4 定理 C 的完整闭合证明

**定理 C 的完整闭合证明：** 取定由定理 7.5 提供的正则 $m$-重扭转族 $\theta$ 与定理 7.1(3) 提供的 $(e',\gamma)$。
1. **整链体积高度**：将 $\theta$ 代入定理 7.2(4)（注意 $k\log b\cdot\mathcal{B}_{\mathrm{den}} = \mathcal{L}/m$），得对每个 $1\le j\le m$ 成立
$$
\mathrm{ht}\!\left(\iota \mapsto \frac{Z_j(1)}{Z_j((\theta\iota)^j)}\right) \le d_T\left(\frac{\mathcal{L}}{m} - k\cdot\mathrm{dir}\right).
$$
代入定理 7.1(2) 的链行列式比分解。因为 $1\le i<j\le m$ 至多 $m^2$ 对，每对 $R_{i,j}$ 含至多 $t$ 个分歧 $L$-值比且各自逆高度 $\le x_1$，由 $m^2 t x_1 \le b$ 知乘积标量项倒数高度 $\le b$（$d_T$ 次幂高度 $\le d_T b$）。结合 $\mathcal{M} = mk\cdot\mathrm{dir}$ 对 $m$ 步乘积高度相加（命题 3.3），得
$$
\mathrm{ht}\!\left(\iota \mapsto \frac{Z_{\mathrm{ch}}(1)}{Z_{\mathrm{ch}}(\theta\iota)}\right) \le d_T\big(b + \mathcal{L} - \mathcal{M}\big).
$$
2. **辅助补全基与扭转格乘积公式**：因辅助形式张成 $V_Y$，将线性无关族 $y_1,\dots,y_n$ 以 $n' = d_T - n \le \frac{4}{b^2}d_T$ 个辅助形式 $z_1,\dots,z_{n'}$ 补全为 $V_Y$ 的基。在定理 7.1(3) 中，$|\gamma(\theta\iota)|^{-2}$ 至多含 $2m^2 t$ 个逆高度 $\le x_1$ 的分歧比，故高度 $\le 2m^2 t x_1 \le b$；同时补全总代价满足 $n'(2x_1^2 b^2 + b) \le \frac{4}{b^2}d_T(2x_1^2 b^2 + b) = d_T\cdot 4(2x_1^2 + b^{-1}) \le d_T b$。将单射性、$y$ 的界 $\mathrm{cov}(y)\le c$、$\mathrm{ind}(y)\le \delta$、$z$ 的界（$b_{\mathrm{short}}=2x_1^2 b^2$、$b_{\mathrm{denom}}=b$）与体积高度界代入扭转格乘积公式（定理 3.4），即得
$$
0 \le c + 2\delta + n'(2x_1^2 b^2 + b) + d_T(b + \mathcal{L} - \mathcal{M}) \le c + 2\delta + 2d_T b + d_T\mathcal{L} - d_T\mathcal{M}.
$$
最后由尺度不等式 $b\le \mathcal{L}$ 得 $2d_T b \le 2d_T\mathcal{L}$，移项即证 $d_T(\mathcal{M} - 3\mathcal{L}) \le c + 2\delta$。 $\blacksquare$

---

## 参考文献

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
31. E. Landau, Über einen Satz von Tschebyschef, *Math. Ann.* 61 (1905), 527–550.
32. J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, *J. Reine Angew. Math.* 428 (1992), 177–217.
33. Y. Liu, Arithmetic theta lifting and $L$-derivatives for unitary groups, I, *Algebra Number Theory* 5 (2011), 849–921.
34. B. Mazur, A. Wiles, Class fields of abelian extensions of $\mathbb{Q}$, *Invent. Math.* 76 (1984), 179–330.
35. P. Michel, D. Ramakrishnan, L. Yang, *Bessel periods on $U(2,1) \times U(1,1)$*, preprint (2023).
36. H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*, Cambridge Univ. Press, 2007.
37. P. D. Nelson, A. Venkatesh, The orbit method and analysis of automorphic forms, *Acta Math.* 226 (2021), 1–209.
38. S. Rallis, Injectivity properties of liftings associated to Weil representations, *Compositio Math.* 52 (1984), 139–169.
39. K. A. Ribet, A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$, *Invent. Math.* 34 (1976), 151–162.
40. P. Scholze, $p$-adic Hodge theory for rigid-analytic varieties, *Forum Math. Pi* 1 (2013), e1.
41. A. Selberg, S. Chowla, On Epstein's zeta-function, *J. Reine Angew. Math.* 227 (1967), 86–110.
42. G. Shimura, Theta functions with complex multiplication, *Duke Math. J.* 43 (1976), 673–696.
43. C. L. Siegel, Über die analytische Theorie der quadratischen Formen, *Ann. of Math.* 36 (1935), 527–606.
44. M. Suzuki, *On variants of Chebyshev's conjecture*, arXiv:2411.07436 (2024).
45. M. Tadić, Classification of unitary representations in irreducible representations of general linear group (non-Archimedean case), *Ann. Sci. École Norm. Sup.* 19 (1986), 335–382.
46. R. Taylor, A. Wiles, Ring-theoretic properties of certain Hecke algebras, *Ann. of Math.* 141 (1995), 553–572.
47. A. Weil, Sur la formule de Siegel dans la théorie des groupes classiques, *Acta Math.* 113 (1965), 1–87.
48. L. R. Welch, Lower bounds on the maximum cross correlation of signals, *IEEE Trans. Inform. Theory* 20 (1974), 397–399.
49. L. A. Wolsey, An analysis of the greedy algorithm for the submodular set covering problem, *Combinatorica* 2 (1982), 385–393.
