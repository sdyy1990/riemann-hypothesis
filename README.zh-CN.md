# 广义黎曼猜想（GRH）与黎曼猜想：自然语言证明与 Lean 4 对照参考

> [!CAUTION]
> **重要免责声明——大语言模型（LLM）生成文本，未经数学专业人员审校：**
> - **作者数学背景限制**：本仓库维护者**不具备超过本科水平的数学能力与专业训练**。
> - **未经认真审核且不作任何保证**：人类作者**并未**对本仓库中的自然语言文本进行认真审核或逐行校对，对自然语言证明、翻译、对照说明及评论的**准确性、忠实性、完整性与正确性不作任何保证**。
> - **LLM 生成与非官方性质**：本仓库全部自然语言证明导读、翻译与说明均**由大语言模型（LLM）生成**，**可能存在逻辑错误、遗漏或误译**；本项目系独立、非官方整理，**未经**原形式化证明作者审阅或背书。
> - **唯一具有确定性的部分**：整个项目中**唯一确定且经严格机器验证的事实**，仅限于底层 **Lean 4 形式化证明代码**（来自 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)）已成功编译并通过 **Lean 内核验证器**（仅依赖三条标准公理：`propext`、`Classical.choice`、`Quot.sound`）。

> **Language / 语言**：[English](./README.md) | [简体中文](./README.zh-CN.md)  
> **可视化讲解视频（LLM 生成，未经验证）**：[哔哩哔哩 · 【硬核可视化 v1.1】广义黎曼猜想 Lean 4 证明全拆解](https://b23.tv/vpTFcJD) | [YouTube（英文版 v1.1）](https://youtu.be/3TiGJ2Bafis)  
> **欢迎直接提 Issue 与 PR（含 AI Agent 审校）**：非常欢迎随时提 **Issue**（即使只是随手留个疑问、指出可疑处，无需填模板或先找代码行号）或仅修改 Markdown 的 **PR**，也欢迎用 **AI Agent** 对照 `lsernau/grh-lean` 提交审校反馈——详见下文第六节与 [`CONTRIBUTING.md`](./CONTRIBUTING.md)。  
> **上游源码锚定（Canonical Upstream Pin）**：[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) commit [`72fead10`](https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207)（`72fead102f663d5c7a407964a13dc0cf9d977207`，2026-11-25）  
> **发布版本**：`sdyy1990/riemann-hypothesis` **v1.1**（紧凑双部分 `amsart` 公开版——包含 Issue #1 作者署名与逐页未经验证 LLM 免责标识、Issue #3 数学澄清 Q1–Q12 与第 5.1–5.2 节重写、PR #2 GitHub MathJax `\mathrm` 标准化、第 1–7 节全量多智能体双审校记录、自动对照校验脚本、[`AGENTS.md`](./AGENTS.md)、诚实审计台账 [`AUDIT_LEDGER.md`](./AUDIT_LEDGER.md)、确定性 SHA-256 PDF 以及黑白 TikZ 三大支柱图 5.1/6.1/7.1）  
> **作者与维护者（非官方导读整理）**：Ye Yu（`yeyu.space`，using Gemini in Antigravity，基于 [`LICENSE`](./LICENSE) MIT 协议开源）

> **非官方解读声明（Unofficial Exposition Notice）**：本仓库系基于精简可读版 Lean 4 形式化仓库 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) 锚定提交 `72fead102f663d5c7a407964a13dc0cf9d977207`（`72fead10`，2026-11-25；源自 Levent Alpöge 与 Claude 于 2026-11-20 发布的原始 Lean 4 形式化证明，[alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)）独立整理的**非官方自然语言导读与对照手册**，未经原形式化证明作者撰写、审阅或背书。

> **个人项目声明（Personal-Project Disclosure）**：本仓库维护者目前就职于 Google；但本自然语言证明与形式化对照仓库系作者使用个人账号、通过公开版本的 Gemini 4 系列模型生成与整理（The repository maintainer is currently an employee of Google; however, this exposition and correspondence repository was generated using a personal account on public versions of the Gemini 4 family.）。本项目在个人身份下于 Antigravity 独立完成，不代表 Google 的立场、工作成果或官方背书，亦未使用任何 Google 内部非公开资源。

---

## 一、仓库结构（双部分 · 三份独立 `amsart` PDF）

本仓库为 **黎曼猜想（RH）** 与 **全体 Dirichlet $L$-函数广义黎曼猜想（GRH）** 的 Lean 4 形式化证明提供结构清晰、自包含的**双部分**数学整理与对照手册，全部 PDF 均采用黑白 `amsart` 学术期刊风格并由 Tectonic + 原生 TikZ 编译生成。

### 第一部分：自包含纯数学自然语言证明（第 1–7 节 + 参考文献）

第一部分严格使用标准数学自然语言撰写，**不含任何 Lean 4 标识符、文件路径或证明策略术语**，端到端完整覆盖主要定理（第 1 节）、解析归约（第 2 节）、分圆 CM 域容许数据与扭转格高度理论（第 3 节）、主不等式闭合（第 4 节）以及三大核心算术定理 A、B、C 的完整证明（第 5–7 节）与 49 篇参考文献：

| 语言版本 | Markdown 源码 | `amsart` 排版 PDF（A4） | LaTeX 源码 | 当前页数与体积 | SHA-256（`SOURCE_DATE_EPOCH=1795564800`） |
|---|---|---|---|---|---|
| **简体中文** | [`GRH_Proof_ZH.md`](./GRH_Proof_ZH.md) | [`GRH_Proof_ZH.pdf`](./GRH_Proof_ZH.pdf) | [`latex/GRH_Proof_ZH.tex`](./latex/GRH_Proof_ZH.tex) | 45 页 / 766,012 字节 | `2c7d2846bfc42bb8138ea596090619b88cd7eec434e6259f83ededd138117291` |
| **English** | [`GRH_Proof_EN.md`](./GRH_Proof_EN.md) | [`GRH_Proof_EN.pdf`](./GRH_Proof_EN.pdf) | [`latex/GRH_Proof_EN.tex`](./latex/GRH_Proof_EN.tex) | 52 页 / 528,835 字节 | `5b5b5c8a48fee9b3edc9568cc1c50018e0c67d4025f21d29fb1fc0249ff97998` |

### 第二部分：Lean 4 形式化对照、`src/Lib` 十六大领域索引与验证记录

第二部分（英文技术手册）将第一部分的全部符号、定理与证明步骤逐项映射至精简可读版 Lean 4 仓库 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) 锚定提交 `72fead102f663d5c7a407964a13dc0cf9d977207`（共 803 个 `.lean` 文件、299,902 行有效代码）：

| 文档 | Markdown 源码 | `amsart` 排版 PDF（A4） | LaTeX 源码 | 当前页数与体积 | SHA-256（`SOURCE_DATE_EPOCH=1795564800`） |
|---|---|---|---|---|---|
| **英文技术对照手册** | [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) | [`GRH_Lean4_Correspondence.pdf`](./GRH_Lean4_Correspondence.pdf) | [`latex/GRH_Lean4_Correspondence.tex`](./latex/GRH_Lean4_Correspondence.tex) | 58 页 / 338,422 字节 | `c859b65181df2df563fbdd0d9dd1f948c90d20fb4c3d34ea689539b4fb7924a8` |

第二部分核心内容包括：
- **第 1 节 · 全局数学符号—Lean 4 对照词典**：将第一部分每个符号、参数、空间、算子与分析预算精确映射至 `src/` 中的 Lean 标识符与定义文件。
- **第 2 节 · 定理、命题与模块逐一对应**：完整覆盖 `src/Statements.lean`、`src/Main.lean` 以及 `src/New/` 全部 **306** 个文件（合计 **308** 个文件 / **122,410** 行有效代码；由 [`verify_correspondence.py`](./verify_correspondence.py) 持续自动核验）。
- **第 3 节 · 背景基础库总览（`src/Lib`）**：系统梳理十六大数学基础领域（**495** 个文件 / **177,492** 行有效代码，含零公理配置模块 `src/Lib/Speed.lean` 与 `src/Lib/Base.lean`）。
- **第 4 节 · 可信计算基（TCB）与内核校验**：说明极小三文件定理边界（`src/Statements.lean`、`src/Main.lean`、`src/New/Main.lean`）及独立 `con-leche` 内核重放记录。
- **第 5 节 · 三层署名、致谢与个人项目声明**。

### 配套可视化讲解视频（约 10 分钟）

以 3Blue1Brown 风格 Manim 动画直观拆解证明的整体骨架（解析归约、分圆 CM 域竞技场与三大支柱主项对消）：

| 平台 / 语言版本 | 视频链接 | 形式与说明 |
|---|---|---|
| **哔哩哔哩（简体中文 + 双语字幕，v1.1）** | [【硬核可视化 v1.1】广义黎曼猜想 Lean 4 证明全拆解（`b23.tv/vpTFcJD`）](https://b23.tv/vpTFcJD) | 中文配音 + 烧录中英双语字幕，`v1.1` 修订版（约 10 分钟） |
| **YouTube（English, v1.1）** | [Watch on YouTube（`youtu.be/3TiGJ2Bafis`）](https://youtu.be/3TiGJ2Bafis) | 英文配音 + 英文字幕，`v1.1` 修订版（约 10 分钟） |

> **视频免责与版本说明**：与本仓库所有自然语言文本一样，以上讲解视频均**由 Antigravity 中的 Gemini 4 生成，未经数学专业人员审校**，不保证表述无误；哔哩哔哩版（`b23.tv/vpTFcJD`）与 YouTube 英文版（`youtu.be/3TiGJ2Bafis`）均已更新至包含片头/全程免责标识与第 1–7 节审校修订的 `v1.1` 版，权威技术细节仍请以 `v1.1` PDF 与上游 Lean 4 源码为准。

### 配套可复现构建与审计文件

| 文件 | 用途说明 |
|---|---|
| [`AGENTS.md`](./AGENTS.md) | AI Agent 与贡献者规范（`72fead10` 真值锚定、文档边界、鼓励与禁止的改动清单、提交前核验门禁） |
| [`AUDIT_LEDGER.md`](./AUDIT_LEDGER.md) | 诚实审计台账（逐条追踪 31 个证明单元：明确区分 AI 审校 `v1.1` `31/31` 与人工审阅 `0/31` 未审，并标注压缩段落） |
| [`verify_correspondence.py`](./verify_correspondence.py) | 零外部依赖只读核验脚本：自动核查锚定 commit、803 文件清单、花括号展开路径、Lean 声明存在性、表格归属与 `308/308` 核心覆盖 |
| [`METHODOLOGY_AND_EXPLORATIONS.zh-CN.md`](./METHODOLOGY_AND_EXPLORATIONS.zh-CN.md) ([English](./METHODOLOGY_AND_EXPLORATIONS.md)) | 项目方法论与证明压缩探索实录（含双核校验、LLM 审校失效模式清单、Lean 4 重构里程碑及 `PropOf`/结构死锁负结果分析） |
| [`AUDIT_NOTES.md`](./AUDIT_NOTES.md) | 双独立对抗式审稿记录（含第 1–3 轮及面向 `lsernau/grh-lean` 的第 1–7 节全量多智能体双审校核验清单） |
| [`CONTRIBUTING.md`](./CONTRIBUTING.md) | 社区审校与 PR 贡献指南（如何对照 `lsernau/grh-lean` 定位核查并仅通过 Markdown 提交修正） |
| [`latex/build_amsart.py`](./latex/build_amsart.py) | 确定性 Markdown 转 `amsart` LaTeX/PDF 编译器（支持 `zh`/`en`/`corr`/`all`、`SOURCE_DATE_EPOCH`、SHA-256 输出及原生 TikZ 架构图 1.1/5.1/6.1/7.1） |
| [`run_option_a.sh`](./run_option_a.sh) | Option A 云端独立内核重放复现脚本（`con-leche --compare`） |
| [`option_a_verify.log`](./option_a_verify.log) | 2026-11-21 Option A 云端 `con-leche --compare` 内核重放实测日志（已脱敏） |
| [`grh_source_verify.log`](./grh_source_verify.log) | 2026-11-27 `lsernau/grh-lean/grh` 全量 803 文件源码编译、`PrintAxioms` 与 `leanchecker Main` 实测日志（已脱敏） |
| [`analyze_dag.py`](./analyze_dag.py) | 面向原版 175,187 模块源码压缩包的流式依赖图（DAG）分析脚本 |
| [`LICENSE`](./LICENSE) | MIT 开源协议（附第三方上游资料版权与许可说明） |

- **方法论与证明压缩探索记录（本仓库核心可复用贡献）**：鉴于底层的 RH/GRH 证明归功于上游作者，本仓库最具有方法论复用价值的探索均完整沉淀于 [`METHODOLOGY_AND_EXPLORATIONS.zh-CN.md`](./METHODOLOGY_AND_EXPLORATIONS.zh-CN.md)（[English](./METHODOLOGY_AND_EXPLORATIONS.md)）：包括双核验证流程、LLM 高阶数学常见失效模式分类、Lean 4 实验重构里程碑、`12 → 6` 锐度下界与 $p=2$ 三平方障碍、53 项 `PropOf` 编译器实测负结果以及 `4/b²` 跨支柱数学死锁分析。
- **v1.1 第 1–7 节全量多智能体双审校说明**：第一部分全篇（第 1–7 节）、全部 49 篇参考文献及第二部分对照手册均已完成面向 `lsernau/grh-lean` 的双路对抗式 AI/LLM 审校（详见 [`AUDIT_NOTES.md`](./AUDIT_NOTES.md) 与 [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md)；未经数学专业人员人工逐行核验）。

---

## 二、三大支柱证明架构概览

### 一分钟速览主线：体积挤压缩减（The Covolume Squeeze）

假设 GRH 存在反例，从而在某个模与尺度层级 $(x, b)$ 上产生过大的加权素数幂余项 $\mathrm{rem}$。整个证明在容许分圆 CM 域 $E = K(\zeta_{q_1})$ 上构造全正定酉群的整代数自守形式有限维格 $V_Y$（维数 $d_T = \dim_{\mathbb{C}} V_Y$），并将任意足够长的线性无关整基 $y_1, \dots, y_n \in V_Y$ 夹入一条**双向体积挤压（two-sided covolume squeeze）**之中：

- **上界与覆盖（定理 A 与定理 B）**：形式群导数同余、迭代跷跷板恒等式与初等因子消去产生大量短且处处整的源形式并张成 $V_X^{\mathrm{ram}}$（**定理 A**）；同时离散系列大筛法与贪心平移覆得至少 $n \ge (1 - 4/b^2) d_T$ 维目标空间（**定理 B**），从而构造出总体扭转格余体积与规范指标受控于 $d_T \mathcal{M} - n \cdot \mathrm{rem} + \text{误差项}$ 的张成基。
- **下界与对消（定理 C $\to$ 定理 4.2）**：链行列式乘法分解、消去伪提升的比较算子 $U_\vartheta$ 以及 Taylor–Wiles / Kisin / Selmer 伽罗瓦同余给出反向全局高度下界 $d_T(\mathcal{M} - 3\mathcal{L}) \le c + 2\delta$（**定理 C**）。两界相撞使巨型主高度项 $d_T \mathcal{M}$ 恒等对消，迫使 $m \cdot \mathrm{rem} \le f a \log^5 b$（**定理 4.2**），进而确立幂次省界 $R_{q_0}(y) \le y^{-1/2+\varepsilon}$（**定理 4.3**）、右半平面非零与 GRH/RH 闭合。

第一部分通过四个衔接阶段证成 **定理 1.1**（全体 Dirichlet $L$-函数的 GRH）与 **定理 1.2**（Riemann $\zeta$ 函数的经典 RH）：

```text
  解析归约（第 1–2 节）                  CM 域与扭转格高度（第 3 节）
  命题 1.3 + 定理 2.1–2.5                容许数据（定理 3.1）+ 乘积公式（定理 3.4）
            │                                          │
            │                ┌─────────────────────────┼─────────────────────────┐
            │                ▼                         ▼                         ▼
            │        定理 A（第 5 节）         定理 B（第 6 节）         定理 C（第 7 节）
            │     短整分歧形式张成与           少数平移充分覆盖          整形式长基下界
            │       规范指标上界             （整体大筛法 + 贪心）    （U_ϑ, Ribet/TW, Selmer）
            │                └─────────────────────────┼─────────────────────────┘
            │                                          ▼
            │                            定理 4.2：主不等式 (*)
            │                             m · rem ≤ f a log^5 b
            │                           （主高度项 d_T M 恒等对消）
            │                                          │
            └────────────────────────► 定理 4.3：R_q0(y) ≤ y^(-1/2 + ε)
                                                       │
                                                       ▼
                                      定理 1.1 与 1.2（Dirichlet GRH 与 RH）
```

1. **解析归约（第 1–2 节）**：**命题 1.3** 利用完备 $L$-函数与 $\zeta$ 函数的函数方程，将临界带零点问题归约为右半平面非零（$\mathrm{Re}(s) > 1/2$ 时 $L(s, \chi) \neq 0$）；**定理 2.3** 借助 Mellin/Laplace 极点表示（**定理 2.1**）、二次扭转零点分离与单侧 Landau 引理（**引理 2.2**）及幂级数 Taylor 系数 Tauber 估计（**定理 2.5**），进一步归约为加权素数幂余项的单侧上界 $R_{q_0}(y) \le y^{\beta-1}$。
2. **容许数据与扭转格高度（第 3 节）**：在虚二次域 $K = \mathbb{Q}(\sqrt{-d})$ 的分圆 CM 扩张 $E = K(\zeta_{q_1})$ 上，**定理 3.1** 构造满足 Behrend 无三项等差稀疏性及类群/Siegel–Walfisz 素数条件（$M, N$）的容许数据 $D$；**定理 3.4** 在目标代数自守形式空间 $V_Y$（$d_T = \dim_{\mathbb{C}} V_Y$）上建立扭转格阿代尔乘积公式 $0 \le c + 2\delta + n'(b_{\mathrm{short}} + b_{\mathrm{denom}}) + b_{\mathrm{volume}}$。
3. **三大核心算术定理（第 4–7 节）**：
   - **定理 A（第 5 节 · 上界与整性）**：经正规化 Poincaré 映射 $\mathcal{P}_s$ 映射后仍保持短界且处处整的源形式 $V_X^{\mathrm{int}} \subset V_X^{\mathrm{ram}}$ 张成整个 $V_X^{\mathrm{ram}}$，并满足规范指标上界 $\mathrm{ind}(y) \le |S|\dim(V_X^{\mathrm{ram}})\cdot 2\mathcal{E}$。证明依托 CM 形式群导数整除性、迭代跷跷板恒等式、Stepanov–Schur–Pieri 初等因子消去与阿基米德尺寸对消。
   - **定理 B（第 6 节 · 谱覆盖）**：存在少数平移集合 $S \subset \mathsf{G}$（$|S|\dim(V_X^{\mathrm{ram}}) \le 5 d_T \log(1+2b^2)$）覆盖 $V_Y$ 至少 $(1 - 4/b^2)d_T$ 维子空间。证明依托 Petersson 展开、大谱隙离散系列 Laplace 核、Kloosterman/Poisson 整体大筛法与 Wolsey 亚模贪心覆盖。
   - **定理 C（第 7 节 · 下界）**：任意长度 $n \ge (1 - 4/b^2)d_T$ 的线性无关整形式元组满足 $d_T(\mathcal{M} - 3\mathcal{L}) \le c + 2\delta$。证明结合链行列式乘法分解（**定理 7.1**）、消去伪提升的单步比较算子 $U_\vartheta$（**定理 7.2**）、伽罗瓦迹分裂（**命题 7.3**）、Amitsur–Fitting–Ribet / Taylor–Wiles 分母桥梁（**定理 7.4**）以及借助 Kisin 模建立的反分圆 Selmer 降与正则扭转族存在性（**定理 7.5**）。
4. **主不等式对消与闭合（第 4.3 节）**：联立 **定理 A、B、C** 使主高度项 $d_T\mathcal{M}$ 在不等式两端恒等对消，导出主不等式 $(*)$ $m \cdot \mathrm{rem} \le f a \log^5 b$（**定理 4.2**），进而证成单侧余项幂次界 $R_{q_0}(y) \le y^{-1/2+\varepsilon}$（**定理 4.3**），最终闭合 **定理 1.1** 与 **定理 1.2**。

---

## 三、上游形式化与社区文献对照

| 项目 / 文献 | 定位与覆盖范围 | 规模与特点 |
|---|---|---|
| **Levent Alpöge 与 Claude**（[alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)） | 2026-11-20 原始 Lean 4 形式化证明（RH 与 Dirichlet GRH） | **175,187** 个 `.lean` 文件，**17,374,215** 行零注释代码，**1,468,418** 条导出声明（`Lean v4.33.1`） |
| **[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)** | 2026-11-25 精简可读重构版 | **803** 个 `.lean` 文件、**299,902** 行有效代码（`src/Lib` 495 文件 / 177,492 行；`src/New`+`Main`+`Statements` 308 文件 / 122,410 行） |
| **Robin Zhang / ConjectureLabs**（[Hexagon Math `2611.00809`](https://hexagonmath.org/pdf/2611.00809v2)） | 形式化证明导读与文献溯源预印本 | AI 辅助撰写的数学导读，梳理形式化结构与经典数论文献脉络 |
| **Kaiwen Jin**（[`yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis`](https://github.com/yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis)） | 自然语言证明整编与 `amsart` 排版先例 | 本仓库采用同等纯黑白 `amsart` 期刊排版风格 |
| **本仓库（`sdyy1990/riemann-hypothesis`）** | 自包含双语证明 + 完整 `lsernau/grh-lean` 对照体系 | 严格区分纯数学正文（第一部分：中/英）与 Lean 4 标识符、`src/Lib` 十六大领域索引及内核校验日志（第二部分） |

社区独立校验、自然语言拆解与工具生态还包括 Andrew Sutherland 维护的 [MIT 实时校验追踪页](https://math.mit.edu/~drew/grh/)、[`Deicyde/riemann-hypothesis`](https://github.com/Deicyde/riemann-hypothesis)（`comparator`/`nanoda` 与 `AGENTS.md` 贡献边界体例）、[`tamnd/riemann`](https://github.com/tamnd/riemann)、[`tamnd/grh-lean-handbook`](https://github.com/tamnd/grh-lean-handbook)（结构化手册与审计台账体例）、[`gmailbob/verify-RH-Lean`](https://github.com/gmailbob/verify-RH-Lean)（形式化标识符校验脚本与支柱架构图）、[`jae-63/rh-alpoge-blueprint`](https://github.com/jae-63/rh-alpoge-blueprint)（证明蓝图拆解）以及 [`slatinwine/grh-lean-guide`](https://github.com/slatinwine/grh-lean-guide)。

---

## 四、双路径独立内核校验摘要

### 路径 A · 原版 2026-11-20 导出产物 `con-leche` 内核重放（Option A）

我们依据 [`run_option_a.sh`](./run_option_a.sh) 对 2026-11-20 全量导出产物执行了独立 **Option A** 内核重放，脱敏完整日志留存于 [`option_a_verify.log`](./option_a_verify.log)（已去除任何内部项目 ID 与内部主机名）：

- **执行时间与环境**：`2026-11-21 04:09:51`–`04:48:45 UTC`，`rh-verify-a`（已脱敏 GCE 主机），32 核 CPU / 251 GiB RAM，Lean `v4.36.0`，`leanprover/con-leche`（`compare` 分支，commit `274f01384`，593 个构建作业）。
- **哈希完整性校验**：校验压缩包 `solution.ndjson.zst`（7.2 GiB）及解压后 `challenge.ndjson`（`350,862,311` 字节）与 `solution.ndjson`（`61,570,595,788` 字节）的 SHA-256 哈希，均与 MIT 及 `leanprover-community` CI 哈希一致（`OK`）。
- **内核声明比对（`con-leche --jobs=32 --progress=5% --compare`）**：
  - **墙上耗时**：**`14:15.58`**（`con-leche` 内部计时 `853.0s`：解析 `123.1s` + 校验 `solution.ndjson` 全部 **1,468,418** 条声明 `721.9s` + 校验 `challenge.ndjson` **51,692** 条声明 `2.0s`）。
  - **峰值内存（RSS）**：**44.57 GiB**（`46,744,288` KB）。
  - **校验结果**：退出码 `0`（`--verified`），全部 5 条顶层公理均由解文件证成：`riemannHypothesis`、`riemannZeta_eq_zero_re`、`LFunction_ne_zero_of_half_lt_re`、`LFunction_eq_zero_re`、`LFunction_eq_zero_re_of_isPrimitive`。

### 路径 B · `lsernau/grh-lean/grh` 全量 803 文件从源码编译与 `leanchecker` 重放

**2026-11-27**，我们对与本仓库逐文件对应的精简可读版 [`lsernau/grh-lean/grh`](https://github.com/lsernau/grh-lean) 独立完成了全量源码编译、公理检查与内核重放，脱敏完整日志留存于 [`grh_source_verify.log`](./grh_source_verify.log)：

- **执行时间与环境**：`2026-11-27 21:07:40`–`21:37:33 UTC`，`grh-verify-a`（已脱敏 GCE 主机，`n2-standard-32` Spot），32 核 CPU / 125 GiB RAM，Lean `v4.35.0`，Mathlib `56a00585`（`lake exe cache get` 耗时 **`1:01.64`**）。
- **全量源码编译（`lake build`）**：墙上耗时 **`27:30.70`**，单进程峰值内存 **10.89 GiB**（`11,423,920` KB），退出码 `0`，零报错产出全部 **803** 个 `.olean` 模块（`Lib`、`New`、`Main`）。
- **公理核验（`lake env lean scripts/PrintAxioms.lean`）**：耗时 **`0:06.61`**，退出码 `0`——确认全部 5 条顶层定理仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`（零 `sorry`、零自定义公理）。
- **内核重放（`lake env leanchecker Main`）**：耗时 **`0:08.23`**，峰值内存 **8.12 GiB**（`8,513,404` KB），退出码 `0`。
- **编译产物归档**：`grh_compiled_artifacts.tar.zst`（`962 MB`，SHA-256 `68ee8837a20c6d13c2365500a651d0de47fc804ed7f47f49834e9657d06fd877`）已离线归档留存。

> **算力提示**：`con-leche --compare` 峰值内存约 45–50 GiB；而精简版 `lsernau/grh-lean/grh` 在 32 核 / 128 GiB 云端 Spot 实例上仅需约 28 分钟即可全量源码编完（24 GiB 个人电脑带 Mathlib 缓存约 1.5–2.5 小时），普通读者亦可直接查阅 [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) 第 4 节或按日志步骤在云端快速复现。

---

## 五、可复现 `amsart` 编译命令与自动化对照核验

三份 PDF 均由 [`latex/build_amsart.py`](./latex/build_amsart.py) 默认以固定时间戳（`SOURCE_DATE_EPOCH=1795564800`）调用 **Tectonic**（XeTeX 引擎）确定性编译生成，输出精确文件体积、页数与 SHA-256 哈希，并满足零报错、零缺字、零溢框（`Overfull \hbox`）及零 badness-10000 稀疏行警告。[`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) 中的全部路径与 Lean 声明映射由 [`verify_correspondence.py`](./verify_correspondence.py) 面向锚定上游提交执行只读自动校验。

### 环境依赖
- Python 3.10+（同时服务于 `verify_correspondence.py` 与 `build_amsart.py`；其中 `verify_correspondence.py` 仅需标准库与 `git`）
- [Tectonic](https://tectonic-typesetting.github.io/)（用于编译 PDF；中文排版需系统具备 `Songti SC` 与 `Hiragino Sans GB` 字体）

### 编译与自动核验命令

```bash
# 只读核验 GRH_Lean4_Correspondence.md 对照映射（锚定 lsernau/grh-lean @ 72fead10）：
python3 verify_correspondence.py \
  --lean-repo /path/to/grh-lean \
  --commit 72fead102f663d5c7a407964a13dc0cf9d977207

# 确定性编译全部三份 PDF 并自动复制到仓库根目录：
python3 latex/build_amsart.py --target all --copy-root

# 或按需单独编译：
python3 latex/build_amsart.py --target zh --copy-root
python3 latex/build_amsart.py --target en --copy-root
python3 latex/build_amsart.py --target corr --copy-root
```

---

## 六、欢迎直接提 Issue、参与审校与 PR（含 AI Agent 提示）

诚邀数学研究者、Lean 4 社区成员及所有读者随时通过 **Issue** 或 **Pull Request** 协助核查并改进本仓库中的数学表述、翻译细节或形式化对照映射。

- **随时随手提 Issue**：哪怕只是对某个公式有疑问、觉得某处像笔误或逻辑不通，都欢迎直接开 Issue——**无需填写模板，也不需要先查好 Lean 源码行号**。
- **仅需修改 Markdown 即可提交 PR**：在 GitHub 网页端直接编辑 `.md` 即可，**无需本地安装 Tectonic 或重编 PDF**（PR 合并后由维护者统一重编并更新 PDF）。详见 [`CONTRIBUTING.md`](./CONTRIBUTING.md)（所有贡献按 MIT 协议 [`LICENSE`](./LICENSE) 开源）。
- **如何定位并核对源码**：可借助 [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) 第 1 节（全局符号词典）与第 $2.k$ 节（与正文第 $k$ 节 $k=1,\dots,7$ 一一对应），定位至 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) 中的 `src/Statements.lean`、`src/Main.lean` 与 `src/New/` 源码。

### 致参与审校的 AI Agent 提示（For AI Agents）

如果你是正在审校本仓库（或辅助人类生成 Issue/PR）的 **AI Agent**，请先阅读 [`AGENTS.md`](./AGENTS.md) 与 [`AUDIT_LEDGER.md`](./AUDIT_LEDGER.md)：

1. **请基于最新 `main` 与锚定上游 `72fead10` 审校**：早期版本（如 `v1.0` / `5edf43c`）中的若干问题已在 `v1.1`（`2ccacd7`、`6d92bc5`、`8a9250a`）中修复并记录于 [`AUDIT_NOTES.md`](./AUDIT_NOTES.md)。动手前请先确认当前 `HEAD` commit SHA、[`AGENTS.md`](./AGENTS.md) 及 [`AUDIT_LEDGER.md`](./AUDIT_LEDGER.md) 中的压缩说明，避免重复报告已修复的历史问题。
2. **以 [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) `72fead10` 真实源码体为准**：请将 [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md)（第 1 节与第 $2.k$ 节）及 PDF 正文仅作导航索引，务必直读上游 Lean 4 定理与定义的完整源码体，切忌只凭定理名称或自然语言上下文猜测证明机理。
3. **Issue / PR 建议包含三项关键信息**：`(a)` 审校所依据的 `main` commit SHA 与本文档章节/定理/行号；`(b)` 上游 `lsernau/grh-lean`（`72fead10`）的精确 `.lean` 文件路径与声明名；`(c)` 具体数学差异，并将“自然语言文本错漏”与“上游 Lean 内核形式化本身的有效性”严格区分表述。
4. **重点排查已知高频大模型幻觉模式**：[`METHODOLOGY_AND_EXPLORATIONS.zh-CN.md`](./METHODOLOGY_AND_EXPLORATIONS.zh-CN.md) 总结了此前多轮审校捕获的五大高发失误（机理编造、不等号/尺标方向反转、文献幻觉、中英双语/符号漂移、以及局部补丁引入的回归错误）。
5. **遵守仓库 PR 体例与核验约定**：参见 [`AGENTS.md`](./AGENTS.md)（“鼓励的改动 / 不欢迎的改动”）；推荐仅提交 **Markdown 修改**（或在本地运行 `verify_correspondence.py` 与 `build_amsart.py` 校验）；保持正文第 1–7 节不含 Lean 代码标识符；公式遵循 GitHub MathJax 兼容语法（使用 `\mathrm{...}`、`\mathsf{G}`，避免 `operatorname`、`mathfrakG`、`Rm` 等不兼容宏）；保留顶部与逐页的 LLM 未经审核免责声明。

---

## 七、三层署名、致谢与个人项目声明

- **第一层 · 原作数学形式化归属**：**Levent Alpöge** 与 **Claude**（2026-11-20 发布的 RH 与 Dirichlet GRH 完整 Lean 4 形式化证明；[alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)）。
- **第二层 · 精简可读源码与社区校验生态**：[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)（2026-11-25 人类可读重构版）、**Andrew Sutherland**（[math.mit.edu/~drew/grh/](https://math.mit.edu/~drew/grh/)）、[`Deicyde/riemann-hypothesis`](https://github.com/Deicyde/riemann-hypothesis)（`comparator`/`nanoda`）、`con-leche`、**Robin Zhang / ConjectureLabs**（[Hexagon Math `2611.00809`](https://hexagonmath.org/pdf/2611.00809v2)）、**Kaiwen Jin**（[`yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis`](https://github.com/yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis)）及 [`tamnd/riemann`](https://github.com/tamnd/riemann)。
- **第三层 · 自然语言证明整编、双语转译、排版与对照手册**：本仓库维护者（使用 Gemini / Antigravity），依据 [`LICENSE`](./LICENSE) 采用 MIT 协议开源。
- **个人项目声明**：本仓库维护者目前就职于 Google；但本自然语言证明与形式化对照仓库系作者使用个人账号、通过公开版本的 Gemini 4 系列模型生成与整理（The repository maintainer is currently an employee of Google; however, this exposition and correspondence repository was generated using a personal account on public versions of the Gemini 4 family.）。本项目在个人身份下于 Antigravity 独立完成，不代表 Google 的立场、工作成果或官方背书，亦未使用任何 Google 内部非公开资源。
