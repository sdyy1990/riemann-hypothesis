# 项目方法论与证明压缩探索实录

> [!CAUTION]
> **重要免责声明——大语言模型（LLM）生成文本，未经数学专业人员审校：**
> - **作者数学背景限制**：本仓库维护者**不具备超过本科水平的数学能力与专业训练**。
> - **未经认真审核且不作任何保证**：人类作者**并未**对本方法论报告、自然语言证明、对照手册及实验记录进行认真审核或逐行校对，对任何自然语言分析的**准确性、完整性与正确性不作任何保证**。
> - **LLM 生成与非官方性质**：本仓库全部自然语言说明、审计日志与架构综合分析均**由大语言模型（LLM）生成并执行**，**可能存在逻辑错误、遗漏或误译**；本项目系独立、非官方整理，**未经**原形式化证明作者审阅或背书。
> - **唯一具有确定性的部分**：整个项目中**唯一确定且经严格机器验证的事实**，仅限于底层 **Lean 4 形式化证明代码**（来自 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)，以及下文记录的 2026-11-20 导出证明包与本地 Lean 实验沙盒里程碑）已成功编译并通过 **Lean 内核验证器**（仅依赖三条标准公理：`propext`、`Classical.choice`、`Quot.sound`）。

> **Language / 语言**：[English](./METHODOLOGY_AND_EXPLORATIONS.md) | [简体中文](./METHODOLOGY_AND_EXPLORATIONS.zh-CN.md)  
> **文档定位**：完整沉淀 `sdyy1990/riemann-hypothesis` 项目中所采用的双核校验与多智能体对抗审校方法论、LLM 在高阶数论上的典型失效模式实证清单，以及围绕 Lean 4 证明压缩所做的全部正面突破与编译器否证的负面结果记录。

> **非官方归属声明**：广义黎曼猜想（GRH）与黎曼猜想（RH）的原始数学与形式化证明归功于 **Levent Alpöge 与 Claude**（2026-11-20，[alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)），精简可读版 Lean 4 代码重构归功于 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)。本仓库真正可持续复用的贡献，是以下可复现的**工程验证/双语导读/对抗审计工作流**，以及用编译器和数学结构实测踩出来的**证明压缩边界与死锁分析**。

> **个人项目声明**：本仓库维护者目前就职于 Google；但本仓库及其全部实验与文档均系作者在个人身份下使用公开 LLM 服务于 Antigravity 中独立完成，不代表 Google 的立场、工作成果或官方背书，亦未使用任何 Google 内部非公开资源。

---

## 核心摘要：为什么“方法论与负结果”才是本项目的真正贡献

当一个现代 AI 时代的形式化证明在原始导出态达到 **175,187 个文件 / 1,737 万行代码**、即便经人机重构至 `lsernau/grh-lean` 后仍有 **803 个文件 / 299,902 行有效代码（Effective LOC）** 时，人类读者已无法线性通读，任何“看起来很顺”的 AI 自然语言转述也极易暗藏逻辑反转。围绕这一现实，我们在项目中系统验证了两个核心问题：

1. **多智能体能否把 30 万行 Lean 4 证明稳定地翻译并对齐为可信的自然语言数学正文？**  
   单轮生成**做不到**——哪怕最强模型也会编造看似合理的经典证明步骤、把不等式方向写反、错配参考文献期刊页码，并在中英双语长文中产生语义反转（例如将 `defect` 误译为“亏格”）。只有采用“纯数学/Lean 标识严格隔离 + 逐定理对抗式源码交叉核查 + 修补后独立二次签字”，才能把这类错误成批清出，并坦诚记录每轮审校的模型溯源与人工未核验边界。
2. **能否通过工程抽象（“造轮子”）或直接引入 2026 年最新已形式化的 Lean 定理，将约 12.2 万有效行的 `Core` 主证明（`src/Statements.lean`、`src/Main.lean`、`src/New/`）砍掉 30%–60%？**  
   **实证答案是否定的——在不重写底层数学路线的前提下做不到。** 在独立本地实验沙盒中，我们通过严格内核验证落地的重构共净删 **3,042 有效行**（60 个文件共 `-9,249` 物理行），并从数论第一原理把锐度拷贝数从 **`12` 精确压至理论下界 `6`**（同时发现并证明 $p = 2$ 处存在阻断压到 `4` 的 $\mathbb{Z}_2$ 三平方障碍）；但 3 组面向 `PropOf` 定义等价的 Lean 编译器原型（累计 `53` 项实测）以及跨支柱因果链解剖共同表明：纯代数重构的天花板仅约 `Core` 的 **7%–11%**，三大核心支柱被支撑 GRH 的本质算术锁死，并非单纯代码写啰嗦了。

把**走通的路**与**撞上的钢板**同样如实地保留下来，才能让后续研究者不必在已被证伪的“捷径”上重复踩坑。

---

## 第一部分：核验、转写与多智能体对抗审计方法论

### 1. 内核优先的可信边界（不信自然语言，先用两套独立内核锁死真实性）

在生成和修改任何自然语言文档之前，先用两条互不依赖的机器路径核实底层 Lean 证明：

| 验证路径 | 核验对象 | 工具链与环境 | 实测结果与可复现日志 |
|---|---|---|---|
| **Option A（极小外部内核重放）** | 2026-11-20 原始导出包（`175,187` 文件、`17,374,215` 物理行 / `15,531,759` 非空行、`1,468,418` 条声明） | `leanprover/con-leche --compare` 于 32 核 GCE VM（`251 GiB` 内存，Lean `v4.36.0`） | 总耗时 **`14:15.58`**（峰值内存 `44.57 GiB`）；SHA-256 校验通过后接受 `51,692` 条 challenge 声明与 `1,468,418` 条 solution 声明（仅 5 条公理受证明支撑）；[`option_a_verify.log`](./option_a_verify.log) |
| **Path B（精简版源码从头重编）** | 重构版 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)（`803` 个 `.lean` 文件、`299,902` 有效 LOC） | `lake build Main` + `PrintAxioms` + `lake env leanchecker Main`（`leanprover/lean4:v4.35.0`） | 803 个 `.olean` 全部编过；`leanchecker Main` 耗时 `8.23s`（约 `8.5 GB` 内存）退出码 `0`；5 个主定理仅依赖 `[propext, Classical.choice, Quot.sound]`；[`grh_source_verify.log`](./grh_source_verify.log) |

**极小三文件可信计算基（TCB）：**
- `src/Statements.lean`：**16** 物理行 / **12** 有效行（仅导入 `Mathlib`，不导入 `Lib/Speed`），陈述 `RiemannZetaZerosOnLine` 等 4 个目标命题；
- `src/Main.lean`：**22** 物理行 / **7** 有效行，导出 5 条顶层主定理；
- `src/New/Main.lean`：**65** 物理行 / **32** 有效行，从半平面非零 `New.grh` 推出临界线结论。

此外编写了流式依赖图（DAG）分析脚本 [`analyze_dag.py`](./analyze_dag.py)，用于在不爆内存的前提下统计 ~1.03 GB 原版归档的模块依赖。

### 2. “纯数学—代码标识”严格二分与自动化 `amsart` 排版流水线

- **第一部分（[`GRH_Proof_EN.md`](./GRH_Proof_EN.md) 与 [`GRH_Proof_ZH.md`](./GRH_Proof_ZH.md)）**：严格写成自包含纯数学（第 1–7 节 + 49 篇经典文献），**禁止出现任何 Lean 4 标识符、源文件路径或策略名**（将此前残留在正文里的 `GradeZeroPart`、`NullFrames`、`Υ_{U(1)}` 等泄露名词彻底清除）。
- **第二部分（[`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md)）**：逐一建立全局符号词典（第 1 节）、第 1–7 节至全部分 `308` 个非 `Lib` 文件的映射与代码量表（第 2 节）、`src/Lib` 十六大领域 495 文件索引（第 3 节）及 TCB / `con-leche` 实测记录（第 4 节）。
- **统一编译与质检门禁（[`latex/build_amsart.py`](./latex/build_amsart.py)）**：
  - 将中英文正文与对照手册统一编译为黑白 `amsart` 期刊风格 A4 PDF（Tectonic + 原生 TikZ）。
  - 统一将 Markdown 中的 `operatorname` 宏替换为 GitHub MathJax 与 LaTeX 共容的 `\mathrm`（PR #2），自动拦截任何缺失字、越界断行（`Overfull \hbox = 0`、`Underfull(10000) = 0`），并在第 1 页插入显式免责框、在**每一页页脚强制印制 `"LLM-generated, not verified"`**、且将维护者署名严格限制在仅第 1 页出现一次。

### 3. 多智能体多轮对抗审计与透明模型溯源

所有公开文本均经历了三轮记录在 [`AUDIT_NOTES.md`](./AUDIT_NOTES.md) 中的对抗式 AI 审校：
1. **Round 1 → Round 2（`v1.0` 基线）**：清理 `Prop 1.3`（`Re(s) ≠ 0`）、Chowla–Selberg 周期公式 $\Omega$、12 拷贝总和 $S_p$ 与 `GradeZeroPart` 等早期重大笔误。
2. **Round 2（响应 GitHub Issue #1、#3 与 PR #2）**：修正作者署名与逐页未经验证免责声明（Issue #1）；围绕数学家 Filippo Nuccio 在 Issue #3 提出的 Q1–Q12 逐条核查源码并重写第 5.1–5.2 节（消解 $\Phi$ 的五重过载、将易混淆的哥特体 G 符号规范为 $\mathsf{G}$、补全 $\mathrm{SchurJet}$/$\boldsymbol{\kappa}^\circ$/`NullFrames` 等缺失定义）；合入 `\mathrm` 标准化（PR #2）。
3. **Round 3（`v1.1` 全书第 1–7 节 + 参考文献 + 对照手册全量双路重审）**：将全书拆为前半本（§§1.1–5.4 与对照手册 §§1–2.5）和后半本（§§6.1–7.4、49 篇参考文献与对照手册 §§2.6–5）并行互查，并严格透明记录参与模型：
   - `claude-opus-5-5-high` 在触发 `0%` 配额上限（`429 RESOURCE_EXHAUSTED`）前，完成了中英文全文差异核对（`zh-diff-a`、`zh-diff-b`）及对照手册 §§1–2.5 源码校验（`corr-audit-a`）；
   - 随后第 1–7 节全篇 Lean 源码对抗审计与两轮终审签字由 `gemini-4-hydrogen-xhigh`（`ext-audit-a/b`、`ext-signoff`）与 `gemini-4-neon-xhigh`（`int-audit-a/b`、`int-signoff`）双模型互相挑刺完成；
   - **二次独立把关的价值**：在全部正文修改完进入终审阶段后，`ext-signoff` 仍从刚刚重写的**定理 7.4 证明**中截获了 **1 个新引入的 `[MAJOR]` 错漏**（误将 `AuxiliaryPrimeTie.lean` / `DenominatorBound.lean` 中的有限群阶因子 `N_{grp}` 写成了“Frobenius 根分母 $c$”，且漏写了整除关系所在的环 $\mathcal{O}_{\overline{\mathbb{Q}}_\ell}$），返修重编后两路签字才最终全部转为 `[APPROVED]`。

### 4. LLM 生成高阶数论文本的五大高频失效模式总结

| 失效模式 | 本项目实际抓获的典型错误（均已在 `v1.1` 修复） | 成因与防范铁律 |
|---|---|---|
| **1. “听起来合理”的机理编造** | 第 6.2 节把离散系列 Laplace 系数估计写成“对 $\det(1 + P(e^X-1)P)$ 作 Cauchy 二阶展开 + 紧致对角微调”，而 Lean 源码（`MinorSecondOrder.lean` / `OneMinor.lean` / `GaussianShape.lean`）实际是用块对角幂幺不变性 $\hat{g}=\exp(-u)\exp(Z)\exp(-v)$、指数级数/矩阵对数展开与 Schwarz 引理推出高斯因子 $\exp(-Q_{-\lambda^\rho}/4)$。 | 多文件 Lean 证明过长时，LLM 倾向用教科书常见套路“脑补”桥梁。**铁律：** 必须直接核对实际引理证明体。 |
| **2. 方向反转、漏因子与边界越界** | ① 第 3.2 节素数窗将 $\log p$、$\log N$ 误写成素数 $p$、$N$ 本身；② 第 5.3 节把 Stepanov 不等式反写成 `极点阶 ≤ q·零点阶`（应为 `q·零点阶 ≤ 极点阶`，否则亏损符号反转），且算子平均 `Av` 漏除 $1/\sqrt{q}$；③ 第 7.3 节把 $2\cdot \tilde{n}!$ 写错成 $(2n)!$（指数级误差）；④ 第 7.5 节把 $v_\iota(r_p)$ 估值写反，且漏掉乘积指标正整数限制 $u_0 > 0$（导致可能包含 $0$ 使赋值无穷大）；⑤ 第 5.2 节把余维数 `1` 包含 $Y_m \subset X_m$ 错写成 $Y_m = X_m$、把整矩阵分支映射错写成“正交投影”。 | 单个不等号或下标遗漏就会导致整段定理失真，但行文外观毫无破绽。**铁律：** 对照 Lean 类型声明逐项核验方向、量词与正性前提。 |
| **3. 参考文献幻觉与张冠李戴** | 当上游 `grh_src/REFERENCES.md` 标注 `"work found, no place given"` 时，初稿 LLM 自动“补全”出虚假期刊/页码/名字首字母：文献 #3 错把 **K. Bannai, S. Kobayashi, S. Yasuda, *Math. Z.* 286 (2017), 751–781** 写成 `T. Yasuda, Math. Ann. 368 (2017), 1005–1029`；文献 #6 错把 *Arch. Math.* 93 (2009), 425–435 写成 *J. Algebra*；文献 #33 错把 Y. Liu 2014 年 RTF 论文配成其 2011 年 *ANT* 论文。 | 缺失元数据时 LLM 会拼接高度逼真的假文献条目。**铁律：** 凡上游未核实出处的文献必须外部查证。 |
| **4. 跨章节符号过载与双语语义反转** | `V_X^{int}` 同时指代全局分歧整形式（§4.2）与局部 $\mathcal{O}_\iota$-子模（§5.3，现拆分为 $V_X(\mathcal{O}_\iota)$）；中文把 `defect` 连续 4 次错译为“亏格”（应为“亏损”）；把 `orthogonal complement of weak lifts` 错译为“**非**弱提升正交补”（直接取反）；中文版独自漏出英文版没有的 Lean 符号 `Υ_{U(1)}`。 | 800 行级长文与英汉切分审计易造成名词和符号全局漂移。**铁律：** 建立全局唯一符号表并单独执行中英逐段对照审计。 |
| **5. 修补引入二次回归（Fix Regression）** | 修补定理 7.4 时直接引入新公式却未同步重读源码声明，将 `D.chosenGroupOrder`（$N_{\mathrm{grp}}$）猜成了“Frobenius 根分母 `c`”。 | **铁律：** 每次补丁合并后必须由独立 Agent 再跑一次终审。 |

---

## 第二部分：证明压缩与 Lean 4 结构重构的实证探索（含正面突破与负面结果）

在自然语言导读之外，我们在独立克隆自 `lsernau/grh-lean`（基线 `72fead1`）的**本地隔离实验沙盒**中，固定 `src/Lib/`、`Statements.lean` 与 `Main.lean` 完全不变，系统探索了能否在不削弱公理严谨性的前提下大幅压低 `Core` 代码体积（**308 文件 / 122,410 有效行**）。本仓库不重复存放上游 Lean 源码副本，而是把全部测绘数据、成功提交的检查点以及被编译器否证的路径整理如下。

### 1. 现状代码库的量化病灶与 Lean 4.35 工程防线

对 `308` 个 `Core` 文件（`192,036` 物理行 / `122,410` 有效行 / `9,228` 条声明）与 `CONTENTS.md` 中 `495` 个 `Lib/` 模块（`177,492` 有效行）做全量静态扫描后，发现三类系统性工程债务：

1. **目录结构与依赖环路（10 对双向跨文件夹 `import` 循环）**：核心链最大依赖深度达 **28**，`New/` 下各主目录之间存在 10 对双向交叉导入（如 `Statements.lean` ← `OneSidedBound.lean`、`Determinant` ↔ `OneLift` `11 vs 7`、`UpperBound` ↔ `Spanning` `3 vs 8`、`OneLift` ↔ `Congruences` `1 vs 9`）。
2. **`Data P` 上帝参数全局渗漏**：**113 个文件（42,609 有效行，占 Core 34.8%）** 在签名中硬绑定 `(D : Data P)` 或 `(P : Parameters)`；**129 个文件（48,107 有效行，占 39.3%）** 传递依赖 `AdmissibleData.lean`。通用格论、初等因子与大筛法被迫背负诸如 `10^12`、`x^(10^6)`、`18480` 与 `5040` 的尺标常数。
3. **Lean 4.35 阐释器与样板热点**：全库实测 `grind` **832 次**、`submatrix` **452 次**、`fromBlocks` **184 次**、`HasLogBound` **117 次**（`43` 个硬编码 `outParam` 类型类实例）、`5040` **108 次**、`seal` **71 次**、`18480` **37 次**，以及 **12 处显式 `set_option`**（其中 5 处被迫关闭 `backward.isDefEq.respectTransparency`，4 处拉高 `synthInstance.maxSize 512`，3 处拉高 `maxHeartbeats 200000`）。单文件编译最慢热点为 `SidePoints.lean`（`112s`）、`Columns.lean`（`85s`）、`EdgePairEvaluation.lean`（`77s`）、`RibetMatrices.lean`（`68s`）。

由此总结出重构必须严守的 **四条 Lean 4.35 工程防线**：(a) 载体固定为单态 `Type`（对照全库 `1,653` 次 `Type` vs `317` 次 `Type*`，杜绝结构体字段宇宙泄漏）；(b) 禁用重型 `class` 与 `outParam`，改用显式 `structure` 契约；(c) 对 `Matrix`/`Gf` 分块只用轻量有限双射 `BlockSplit (ε : n₁ ⊕ n₂ ≃ n)` 包装，防止不透明 `≃ₗ[E]` 破坏 `isDefEq` 定义归约；(d) 保留大求和的 `seal Finset.sum` 防线。并规划出严格无环三层架构（`Layer 0` 纯轮子 → `Layer 1` 抽象对消元定理 → `Layer 2` CM/酉群实例化）：

```mermaid
flowchart LR
    subgraph Now["现状 New/ 耦合拓扑 (存在 10 对双向循环)"]
        N_Red["Reduction"] <-->|"双向环"| N_Up["UpperBound"]
        N_Red <-->|"双向环"| N_Der["Derivatives"]
        N_Red <-->|"双向环"| N_Det["Determinant"]
        N_Der <-->|"双向环"| N_Up
        N_Up <-->|"双向环"| N_Span["Spanning"]
        N_Up <-->|"双向环"| N_One["OneLift"]
        N_Span <-->|"双向环"| N_Det
        N_Det <-->|"双向环"| N_One
        N_Det <-->|"双向环"| N_Cong["Congruences"]
        N_One <-->|"双向环"| N_Cong
    end

    subgraph Target["目标无环三层架构 (0 对双向环)"]
        L0["Layer 0: 纯可复用基础引擎 (Criterion, Lattice, Behrend, Covering, GridSpec, FloorSieve, BlockSplit, GaloisEngine)"]
        L1["Layer 1: 抽象协议 A/B/C 与一页纸对消元定理"]
        L2["Layer 2: CM/酉群参数 Data P 与 A/B/C 实例化"]
        L0 --> L1
        L0 --> L2
        L1 --> L2
    end
```

### 2. 本地 Lean 实验沙盒实测里程碑（全量内核验证通过）

| 本地实验提交 | 重构内容 | 阶段变化 | 相对基线 `72fead1`（`191,998` 物理行 / `122,391` 有效行 / `9,142` 声明） |
|---|---|---|---|
| **Sprint 1–2 (`1728187`)** | 在 `Derivatives/Sharpness/*` 将锐度拷贝数从 **`12 → 6`** 参数化落地，并抽离 `OneSidedSpectralMeasure` 与 `CancellationProtocol` | 首轮核心验证 | 消除虚高后半拷贝填充，通过内核编译 |
| **Sprint 3 (`b39990d`)** | 抽离 `SpreadCovering` 与 `Behrend` 过滤器，清理 `18` 个低扇出 `New/` 模块的死声明 | `+89 / -905` | `191,235` 物理行 / `122,002` 有效行 |
| **Checkpoint #1 (`3903267`)** | 对 `New/Derivatives/` 与 `New/Congruences/` 共 `37` 个文件实施第一波重构（其中 `NullFrames.lean` 因触发 200k 心跳超时按 3 次重试保护规则干净回滚） | `Derivatives` 有效行 `-17.5%`（`7,763 → 6,405`）、声明 `-38.9%`（`701 → 428`）；`Congruences` 有效行 `-5.0%` | `+5,190 / -13,317`（`183,108` 物理行 / `119,531` 有效行 `-2.34%`；局部 `have` 总数几乎未变 `15,287 → 15,264`） |
| **Checkpoint #2 (`1824742`)** | 落地三大跨文件“深水区引擎”：在 `RibetMethod.lean` 用 `evalR` + `matPolyEquiv` Cramer 消元替代自定义商环模（`563 → 375` 物理行，**-33.4%**）；在 `Colength.lean` 改用 1 步 Hermite 法线式（`264 → 209` 物理行，**-20.8%**）；在 `ElementaryDivisorTheorem.lean` 用 Smith 法线式 + `(Q*R*B - B)*R` 单位扰动直接替代中山引理与异常生成集（`1,219 → 1,103` 物理行，**-9.5%**） | `+470 / -829`（净减 `359` 物理行 / `182` 有效行 / `40` 声明） | **累计 60 文件修改（`+6,166 / -15,415`，净减 `9,249` 物理行 / `3,042` 有效行）**；全库收于 `182,749` 物理行 / `119,349` 有效行 / `8,673` 声明；`lake build Main`（`9,850` 任务）、`PrintAxioms`（3 公理）与 `leanchecker Main` 全部通过（退出码 `0`） |

**核心经验：** 单文件内的引理折叠只能减少公开声明数（`-38.9%`），对有效行数（`-2.34%`）效果甚微，因为局部 `have` 只是内联转移；只有提炼**跨文件的公共代数引擎**才能在代码体量上产生实质净收益。

### 3. 算术精算案例：锐度拷贝数 `12 → 6` 与 $p = 2$ 的 Legendre 三平方障碍

- **为什么不能直觉砍到 `4` 份拷贝：** 本证明中全部非分裂素数都满足 $p \ge 13$，而 3 元二次型 $\sum_{c=0}^2 \delta_c^2 = 0$ 在奇素数 $\mathbb{Z}_p$ 上必有非平凡解，初稿因此推测可将 `12` 拷贝直接砍到 `4`。逐行复核 `LeastValuation.lean`、`Cases.lean` 与 `BoundAttained.lean` 后发现该推测**在数学上不成立**：全局变量高度拼接要求 `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` 对**一切素数 $p$（包括 $p = 2$）**成立；即便 $p = 2$ 在 $K$ 中分裂（$S_2 = 0$），为了抵消阶乘的 2-进赋值 $-v_2(l!)$，分支 $p = 2$ 仍必须求解 $\delta_0 = 1,\;\sum_{c=0}^{n-1}\delta_c^2 = 0$ 于 **$\mathbb{Z}_2$**。而在模 $8$ 下平方数只有 $\{0, 1, 4\}$，$-1 \equiv 7 \pmod 8$ 不可能表示为 3 个平方之和，因此 $p = 2$ 单一半块就存在 **`1 + 4 = 5` 份拷贝的硬算术下界**。
- **跨全部 5 类素数分支的精确极小拷贝数矩阵：**

| 素数分支（`Cases.lean`） | 前半块（耦合）真实需求 | 后半块（剩余度）真实需求 | 原代码填充 | **$\mathbb{Z}_p$ 框架内精确极小需求** |
|---|---|---|---|---|
| **分裂 $p = 2$** | $0$ | `leastValLE_of_unit_coefficients`（$\mathbb{Z}_2$ 四平方障碍） | $6 + 6 = 12$ | **$0 + 5 = 5$** |
| **奇分裂 $p \ge 3$** | $0$ | `leastValLE_of_unit_coefficients`（Hensel 解 $x^2+y^2=-1$） | $6 + 6 = 12$ | **$0 + 3 = 3$** |
| **惰性 $p > k$（$p \ge 13$）** | `IsCouplingFamily`（3 拷贝） | `leastValLE_zero_of_span`（`h_one_copy` 仅用 1 拷贝） | $6 + 6 = 12$ | **$3 + 1 = 4$** |
| **分歧 $p = d$（$p \ge 13$）** | $0$（无近邻对） | `leastValLE_of_unit_coefficients`（3 拷贝） | $6 + 6 = 12$ | **$0 + 3 = 3$** |
| **惰性 $p \le k$（$p \ge 13$）** | `IsNearPair`（3 拷贝） | `leastValLE_of_unit_coefficients`（3 拷贝） | $6 + 6 = 12$ | **$3 + 3 = 6$** |

只要把 $p = 2$ 与奇素数区分处理，跨一切素数的**精确理论极小统一拷贝数即为 $\max(5, 3, 4, 3, 6) = \mathbf{6}$**（天然为偶数，可将 `TwistedValueHeights.lean` 的指标分解 `12+4+4+(2z-20)` 瘦身为 **`6+4+4+(2z-14)`**；而中间两段 `4+4` 受 $U(1) \times U(2z')$ 收敛 Weil-range 下限 $2z' \ge 4$ 锁死，不可再省）。

### 4. 用 Lean 编译器实测打破虚高估算（3 套 `PropOf` 沙盒与“暗物质区”负结果校准）

针对早期基于正则/关键词检索乐观估算的“轮子图谱”（曾估算 5 类轮子可减 `~15,000` 有效行、暗物质全扫描可减 `~21,070` 有效行），我们要求探索 Agent **直接构造独立可编译的 Lean 沙盒并用 `PropOf` 精确对齐 `@New....` 公开签名**（全部通过 strict flags 与 3 公理 `#print axioms` 检查，汇总 `53` 项实测），实测挤出了大量水分：

| 沙盒验证路线 | 编译实测规模（全部退出码 `0`） | 与乐观估算的反差与真实诊断 | 校准后真实净收益 |
|---|---|---|---|
| **1. `Spanning/Frames/` 统一框架（`LocalGaugeTheory`）** | `796` 物理行沙盒；**12 项 `PropOf`**（实/有限各 6 项） | 早期误配对了文件名，实查发现该目录**原本就已有 11 文件 / 4,858 有效行的抽象主干**（`PlaceData`/`Gauge`，占目录 44%）；硬套新包装反而净增 `40` 行，只宜微调上移 3 处无封装引理 | **`+70 ~ +120` eff** *(原估 `+3,450`)* |
| **2. `Determinant/` + `UpperBound/Objects/` 镜像对偶** | `1,428` 物理行沙盒；**23 项 `PropOf`** | `FirstPath`/`LastPath`、`Turns`/`DiagonalTurns`、`Columns`/`Rows` 实际是**顺序流水线的不同推进阶段**；覆盖 `41` 文件（`17,440` 有效行）中高达 **98.0%** 是不可约领域数学 | **`+200 ~ +240` eff** *(原估 `+3,460`)* |
| **3. 汇合分块矩阵重写（`BlockTRS` + `block_nf`）** | `1,048` 物理行沙盒；**18 项 `PropOf`**（跨 9 文件） | 原库已广泛使用 `ColumnRowPartitioned.lean` 与 `grind`；重头引理证明体实测仅缩减 `-15.3%`（`347 → 294` 有效行），需精选重度 `submatrix` 文件方能净赚 | **`+250 ~ +400` eff** *(原估 `+3,300`)* |
| **4. 声明级“暗物质区”重审（7 大未开发子目录）** | 扣除与上述重叠后逐一精读 `49` 文件（`30,852` 有效行） | 原代码大量运用 `grw`/`gcongr`/`fun_prop`/`grind`/`seal`，约 **74%**（`22,742` 有效行）是领域数学本体，仅 **26%**（`8,110` 有效行）可抽为 9 个逻辑引擎（理论净减 `~6,870` 有效行） | **预计落地 `~3,500–5,500` eff** *(原正则估 `~21,070`)* |

**冷静结论：** 在当前证明架构与不改动 `src/Lib/` 的前提下，稳健且维持可读性的 Lean 工程极限净缩减空间约为 `Core` 的 **7%–11%（~8,000–13,000 有效行）**——原库本身已经高度凝练。

### 5. 深层数学结构解剖：为什么压过 30% 必须靠新数学路线而非改代码？

#### 切口 1 — 直接引入 2026 年公开前沿 Lean 定理的局限性
- **`github.com/openai/math`（`QuasiRiemannHypothesis.lean`，$\mathrm{Re}(s) > 7/8$ 无零点）**：接口可直接接入最外层仅 `~3.6K` 行的 `New/Reduction/`，把经典 3-4-1 素数定理逼出来的超指数尺标塔压扁成多项式尺标（局域省 **~1,500–2,500 有效行**）；但其基于三次 theta 亚纯形式与矩公式的方法在 $\mathrm{Re}(s) \approx 0.87495$ 处撞上代数正定性硬墙，**推不到 $1/2$**，对后方约 **11.2 万行的三大核心支柱 A/B/C 一行都省不掉**（若计入自包含总代码量甚至会净增）。
- **其他 2026 公开成果（函数域几何 Langlands / Arthur 分解、DeepMind `Cogentic` 等）**：面向分裂半单群 / $L_N[1/3]$ 分解 / 通信复杂度，且部分仓库尚未放出 Lean 源码，无法直接对接 CM 数域上的酉群 $U(p,q)$。

#### 切口 2 — 解剖最大支柱 `Spanning/`（`39,368` 有效行）背后的跨支柱 `4/b²` 数学死锁
顺着 `MainInequality.lean` → `ShortAndEnough.lean` → `LongForms.lean` → `FewTranslates.lean` → `MomentBounds.lean` 通读后，可以看清整座证明体量的真实“元凶”：

1. **顶层反证并不苛刻**：`MainInequality.lean` 只需覆盖比例超过 **$1/2$**（即漏网率 $\eta \le 1/2$）。
2. **定理 C 的满基补全代价把 `Spanning/` 逼入绝境**：`LongForms.lean` 要把扭转格体积公式挂钩到特征行列式比，必须把 $n$ 个短形式补全为 $V_Y$ 的满空间方阵基。补入每个辅助形式（`AuxiliaryForms/`，约 5K 有效行）的范数平方高达 $\exp(2x_1^2 b^2)$；为了用 `n'(2x_1^2 b^2 + b) <= d_T b` 压死 $b^2$，定理 C 硬生生迫使漏网比例必须压到 **$n' / d_T \le 4/b^2$**。
3. **`4/b²` 反过来锁定了 `1 + 9/b⁴` 紧二阶矩**：在群覆盖不等式中，若二阶矩常数只有粗上界 $K$，覆盖进度在 $\alpha \approx 1/K$ 处就会停滞。要逼近 $\alpha = 1 - 4/b^2$，二阶矩常数被死死钉在 **$K = 1 + O(b^{-2})$**（源码实作到了 **`1 + 9/b^4`**）。即便把 `FewTranslates.lean` 的 Welch (1974) 换成 Matrix Spencer 或任意现代矩阵集中不等式，想控制 $\mathsf{G}$-同型分量退化比例 $< O(b^{-2})$，上游几万行的紧方差分析**仍然一行不能省**。
4. **两条数学突围口各自面临的本质钢板**：
   - **子路径 A1（把辅助形式高度从 $\exp(2x_1^2 b^2)$ 降下来）**：在 `SpanningForms.lean` 中，指数上的 $b^2$ 来自网格模水平 $M^b$ 与 Weyl 权盒数 $O(br^4)$ 的二次耦合（$\log((M^b)^{O(b)}) = O(b^2\log M)$）；若能直接构造高度仅 $\exp(O(fa\log^4 b))$ 的满基张成形式，本质上等价于重新发明一套直接代替定理 A + B 的自守构造。
   - **子路径 A2（不对 `n >= d_T/2` 个短形式作满基补全，直接在非满子空间 $W \subsetneq V_Y$ 证明定理 C）**：立刻连撞两堵硬墙——① `NormOfChain.lean` 的链 Gram 算子乘积拆解 $\Theta(\vartheta)^* \Theta(\vartheta) = c(\vartheta)c_Q^m \prod_{j=1}^m R_j(\vartheta^j)$ 仅对**全空间**（Hecke 稳定）成立，限制到任意 Poincaré 张成子空间 $W$ 后压缩行列式不再可乘；② 退回单步时，向非 Hecke 子空间 $u_\vartheta(W)$ 的正交投影既失去 $\mathrm{Aut}(\mathbb{C})$ 共轭控制，又会直接把 $W$ 与 $W^\perp$ 的同余分母带进高度里（而取 $m=1$ 虽可免去投影 `pr`，却失去了压死误差项的 $m$ 倍放大）。

---

## 对后续研究者的可复用启示

1. **AI 辅助超大规模形式化解读**：必须坚持“内核重放锚定 → 纯数学与代码标识严格隔离 → 多路模型交叉对抗核查 → 补丁后独立二次签字”，并对大模型幻觉重点设防（证明机理编造、不等号反转、残缺文献脑补与双语词义反转）。
2. **Lean 4 大型数论库架构设计**：优先使用单态 `Type`、显式 `structure` 契约、保透明性的 `BlockSplit` 索引双射，以及精算后的拷贝参数（`6` vs `12`）。
3. **关于 GRH 证明的真正简化方向**：在本路线内部压掉 >20% 的篇幅属于数学结构幻觉——真正的大幅简化只能等待数学界找到**同时绕开满基行列式乘积拆解与 $1 + O(b^{-2})$ 紧二阶矩**的全新证明思路。
