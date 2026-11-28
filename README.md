# Generalized Riemann Hypothesis (GRH) & Riemann Hypothesis: Natural-Language Proof and Lean 4 Correspondence

> **Language / 语言**: [English](./README.md) | [简体中文](./README.zh-CN.md)  
> **Release**: `sdyy1990/riemann-hypothesis` **v1.0** (Compact 2-Part `amsart` Public Edition)  
> **Author & Maintainer (Unofficial Exposition)**: Ye Yu (`yeyu.space`), using Gemini in Antigravity ([`LICENSE`](./LICENSE), MIT)

> **Unofficial Exposition Notice**: This repository is an **independent, unofficial natural-language exposition and correspondence guide** reconstructed from [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (derived from the 2026-11-20 Lean 4 formalization by Levent Alpöge & Claude, [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)). It has **not** been authored, reviewed, or endorsed by the upstream formalization authors.

> **Personal-Project Disclosure**: Ye Yu is currently an employee of Google; however, this exposition and correspondence repository was generated using a personal account on public versions of the Gemini 4 family. Prepared independently in a personal capacity (using Antigravity), it does not represent the views, work, or official endorsement of Google, and uses no proprietary internal resources.

---

## 1. Repository Architecture (2-Part, 3-PDF Release)

This repository provides a clean, self-contained **two-part** natural-language exposition and formal correspondence for the Lean 4 proof of the **Riemann Hypothesis (RH)** and the **Generalized Riemann Hypothesis (GRH) for all Dirichlet $L$-functions**, typeset in monochrome `amsart` journal style via Tectonic + native TikZ.

### Part 1 — Pure Natural-Language, Self-Contained Proofs (§§1–7 + References)

Part 1 is written strictly in standard mathematical prose with **zero Lean 4 identifiers, file paths, or tactic terminology**, presenting an end-to-end proof from the main theorems (§1) through analytic reduction (§2), admissible cyclotomic CM data and twisted-lattice heights (§3), the master inequality closure (§4), and complete proofs of Theorems A, B, and C (§§5–7) with 47 classical references:

| Language | Markdown Source | Typeset PDF (`amsart`, A4) | LaTeX Source | Current Size |
|---|---|---|---|---|
| **English** | [`GRH_Proof_EN.md`](./GRH_Proof_EN.md) | [`GRH_Proof_EN.pdf`](./GRH_Proof_EN.pdf) | [`latex/GRH_Proof_EN.tex`](./latex/GRH_Proof_EN.tex) | 43 pages / 412,506 bytes |
| **Simplified Chinese** | [`GRH_Proof_ZH.md`](./GRH_Proof_ZH.md) | [`GRH_Proof_ZH.pdf`](./GRH_Proof_ZH.pdf) | [`latex/GRH_Proof_ZH.tex`](./latex/GRH_Proof_ZH.tex) | 38 pages / 619,560 bytes |

### Part 2 — Lean 4 Correspondence, `src/Lib` Index & Verification Companion

Part 2 bridges Part 1 line-by-line to the streamlined human-readable Lean 4 refactoring [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (803 `.lean` files, 299,902 effective lines of code):

| Document | Markdown Source | Typeset PDF (`amsart`, A4) | LaTeX Source | Current Size |
|---|---|---|---|---|
| **English Companion** | [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) | [`GRH_Lean4_Correspondence.pdf`](./GRH_Lean4_Correspondence.pdf) | [`latex/GRH_Lean4_Correspondence.tex`](./latex/GRH_Lean4_Correspondence.tex) | 56 pages / 323,849 bytes |

Contents of Part 2:
- **§1 Global Mathematical Notation to Lean 4 Dictionary**: Maps every symbol, parameter, space, operator, and analytic budget in Part 1 to its exact Lean 4 identifier and defining module.
- **§2 Theorem, Proposition & File Correspondence**: Full mapping from Part 1 §§1–7 across `src/Statements.lean`, `src/Main.lean`, and all **306** files of `src/New/` (**308** files / **122,410** effective LOC total).
- **§3 Background Library Overview (`src/Lib`)**: Technical index of all **16** foundational domains (**495** files / **177,492** effective LOC, including the zero-axiom `Lib/Speed` configuration).
- **§4 Trusted Computing Base (TCB) & Verification**: Three-file statement boundary (`src/Statements.lean`, `src/Main.lean`, `src/New/Main.lean`) and independent `con-leche` kernel replay records.
- **§5 Attribution, Credits & Personal-Project Disclosure**.

### Supporting Reproducible & Audit Files

| File | Role |
|---|---|
| [`AUDIT_NOTES.md`](./AUDIT_NOTES.md) | Dual adversarial peer-review audit log (external reviewer `35a915d1-1720-472e-a259-ef7f61db1547` + internal `gemini-4-neon-xhigh` auditor) and Round-1 closure verification record |
| [`latex/build_amsart.py`](./latex/build_amsart.py) | Unified Markdown-to-`amsart` LaTeX/PDF compiler (`zh`, `en`, `corr`, `all`) |
| [`run_option_a.sh`](./run_option_a.sh) | Reproducible cloud script for independent `con-leche --compare` kernel replay |
| [`option_a_verify.log`](./option_a_verify.log) | Redacted execution log of the 2026-11-21 Option A cloud `con-leche --compare` kernel replay |
| [`grh_source_verify.log`](./grh_source_verify.log) | Redacted execution log of the 2026-11-27 full from-source `lake build` (803 `.olean`s), `PrintAxioms`, and `leanchecker Main` replay of `lsernau/grh-lean/grh` |
| [`analyze_dag.py`](./analyze_dag.py) | Streaming dependency-DAG analyzer for the upstream 175,187-module Lean 4 source archive |
| [`LICENSE`](./LICENSE) | MIT License (plus informational third-party license/copyright notes) |

---

## 2. Three-Pillar Proof Architecture

Part 1 establishes **Theorem 1.1** (GRH for all Dirichlet $L$-functions) and **Theorem 1.2** (the classical Riemann Hypothesis for $\zeta(s)$) via a four-stage architecture:

```text
  Analytic Reduction (§§1–2)             CM Fields & Twisted Lattices (§3)
  Prop 1.3 + Thms 2.1–2.5                Admissible Data (Thm 3.1) + Product Formula (Thm 3.4)
            │                                          │
            │                ┌─────────────────────────┼─────────────────────────┐
            │                ▼                         ▼                         ▼
            │       Theorem A (§5)            Theorem B (§6)            Theorem C (§7)
            │    Short Integral Spanning    Few-Translate Coverage   Long-Basis Lower Bound
            │    & Small Canonical Index     (Large Sieve + Greedy)    (U_ϑ, Ribet/TW, Selmer)
            │                └─────────────────────────┼─────────────────────────┘
            │                                          ▼
            │                          Theorem 4.2: Master Inequality (*)
            │                             m · rem ≤ f a log^5 b
            │                            (d_T M cancels identically)
            │                                          │
            └────────────────────────► Theorem 4.3: R_q0(y) ≤ y^(-1/2 + ε)
                                                       │
                                                       ▼
                                       Theorems 1.1 & 1.2 (Dirichlet GRH & RH)
```

1. **Analytic Reduction (§§1–2)**: **Proposition 1.3** uses the functional equation to reduce critical-line zeros to right half-plane non-vanishing ($L(s, \chi) \neq 0$ for $\operatorname{Re}(s) > 1/2$). **Theorem 2.3** reduces half-plane non-vanishing to a one-sided upper bound $R_{q_0}(y) \le y^{\beta-1}$ on the weighted prime-power remainder $R_{q_0}(y)$, combining the Mellin/Laplace pole identity (**Theorem 2.1**), quadratic-twist zero separation and a one-sided Landau lemma (**Lemma 2.2**), and Tauberian polylogarithmic decay (**Theorem 2.5**).
2. **Admissible Data & Twisted-Lattice Heights (§3)**: Over cyclotomic CM extensions $E = K(\zeta_{q_1})$ of $K = \mathbb{Q}(\sqrt{-d})$, **Theorem 3.1** constructs admissible data $D$ with Behrend three-term-free sparsity and class-group/Siegel–Walfisz primes $M, N$; **Theorem 3.4** proves the adelic twisted-lattice product formula $0 \le c + 2\delta + n'(b_{\mathrm{short}} + b_{\mathrm{denom}}) + b_{\mathrm{volume}}$ on target algebraic modular forms $V_Y$ ($d_T = \dim_{\mathbb{C}} V_Y$).
3. **The Three Core Arithmetic Pillars (§§4–7)**:
   - **Theorem A (§5 — Upper Bound & Integrality)**: Short, everywhere-integral ramified source forms $V_X^{\mathrm{int}} \subset V_X^{\mathrm{ram}}$ span $V_X^{\mathrm{ram}}$ under normalized Poincaré maps $\mathcal{P}_s$, with small canonical index $\mathrm{ind}(y) \le |S|\dim(V_X^{\mathrm{ram}})\cdot 2\mathcal{E}$, proved via CM formal-group derivative divisibility, the iterated seesaw identity, Stepanov–Schur–Pieri elementary divisors, and Archimedean size cancellation.
   - **Theorem B (§6 — Spectral Coverage)**: Few translates $S \subset \mathfrak{G}$ ($|S|\dim(V_X^{\mathrm{ram}}) \le 5 d_T \log(1+2b^2)$) cover at least $(1 - 4/b^2)d_T$ dimensions of $V_Y$, proved via Petersson unfolding, large-gap discrete series Laplace bounds, Kloosterman/Poisson global large sieve, and Wolsey submodular greedy covering.
   - **Theorem C (§7 — Lower Bound)**: Any linearly independent tuple $y$ of length $n \ge (1 - 4/b^2)d_T$ satisfies $d_T(\mathcal{M} - 3\mathcal{L}) \le c + 2\delta$, proved via chain-determinant factorization (**Theorem 7.1**), single-step comparison operators $U_\vartheta$ eliminating false lifts (**Theorem 7.2**), Galois trace splitting (**Proposition 7.3**), the Amitsur–Fitting–Ribet/Taylor–Wiles denominator bridge (**Theorem 7.4**), and anticyclotomic Selmer descent using Kisin modules (**Theorem 7.5**).
4. **Master Inequality Cancellation & Closure (§4.3)**: Combining **Theorems A, B, C** causes the dominant height term $d_T\mathcal{M}$ to cancel identically, yielding **Theorem 4.2** ($m \cdot \mathrm{rem} \le f a \log^5 b$), which implies the power-saving one-sided bound $R_{q_0}(y) \le y^{-1/2 + \varepsilon}$ (**Theorem 4.3**) and closes **Theorems 1.1 & 1.2**.

---

## 3. Ecosystem Context & Literature Comparison

| Project / Reference | Scope & Role | Key Scale / Notes |
|---|---|---|
| **Levent Alpöge & Claude** ([alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)) | Original 2026-11-20 Lean 4 formalization of RH and Dirichlet GRH | **175,187** `.lean` files, **17,374,215** LOC (zero comments), **1,468,418** exported declarations (`Lean v4.33.1`) |
| **[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)** | Streamlined, commented, human-readable Lean 4 refactoring (2026-11-25) | **803** `.lean` files, **299,902** effective LOC (`src/Lib`: 495 files / 177,492 LOC; `src/New` + `Main` + `Statements`: 308 files / 122,410 LOC) |
| **Robin Zhang / ConjectureLabs** ([Hexagon Math `2611.00809`](https://hexagonmath.org/pdf/2611.00809v2)) | Companion mathematical guide and literature provenance notes | Preliminary AI-assisted guide mapping the formal Lean 4 architecture to classical number-theory literature |
| **Kaiwen Jin** ([`yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis`](https://github.com/yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis)) | Pioneering natural-language proof exposition & `amsart` typesetting precedent | Inspired the clean monochrome `amsart` monograph formatting adopted here |
| **This Repository (`sdyy1990/riemann-hypothesis`)** | Self-contained bilingual proofs + full `lsernau/grh-lean` correspondence | Strictly separates pure mathematical exposition (Part 1: EN/ZH) from Lean 4 identifiers, `src/Lib` 16-domain index, and verification logs (Part 2) |

Other key community verification and decomposition efforts include Andrew Sutherland's [MIT verification tracker](https://math.mit.edu/~drew/grh/), [`Deicyde/riemann-hypothesis`](https://github.com/Deicyde/riemann-hypothesis) (`comparator`/`nanoda`), and [`tamnd/riemann`](https://github.com/tamnd/riemann).

---

## 4. Dual Independent Verification Summary

### Path A — Independent `con-leche` Kernel Replay of the 2026-11-20 Uncondensed Export

An independent **Option A** kernel replay of the full 2026-11-20 exported proof artifacts was executed via [`run_option_a.sh`](./run_option_a.sh) and logged in [`option_a_verify.log`](./option_a_verify.log) (redacted of internal project IDs and hostnames):

- **Execution Window & Environment**: `2026-11-21 04:09:51`–`04:48:45 UTC`, `rh-verify-a` (redacted GCE host), 32 CPUs, 251 GiB RAM, Lean `v4.36.0`, `leanprover/con-leche` (`compare` branch, commit `274f01384`, 593 build jobs).
- **Cryptographic Integrity**: Verified SHA-256 checksums of compressed `solution.ndjson.zst` (7.2 GiB) and unpacked `challenge.ndjson` (`350,862,311` bytes) and `solution.ndjson` (`61,570,595,788` bytes) against MIT and `leanprover-community` CI hashes (`OK`).
- **Kernel Comparison (`con-leche --jobs=32 --progress=5% --compare`)**:
  - **Wall-clock elapsed**: **`14:15.58`** (`853.0s` internal timer: `123.1s` parse + `721.9s` checking **1,468,418** declarations in `solution.ndjson` + `2.0s` checking **51,692** declarations in `challenge.ndjson`).
  - **Peak RSS**: **44.57 GiB** (`46,744,288` KB).
  - **Result**: Exit status `0` (`--verified`), confirming all five top-level theorems against pure-Mathlib statements: `riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, and `LFunction_eq_zero_re_of_isPrimitive`.

### Path B — Full From-Source Build, Axiom Audit & `leanchecker` Replay of `lsernau/grh-lean/grh`

On **2026-11-27**, we independently built all **803** `.lean` modules of the streamlined readable edition [`lsernau/grh-lean/grh`](https://github.com/lsernau/grh-lean) from source and replayed the compiled kernel environment, logged in [`grh_source_verify.log`](./grh_source_verify.log) (redacted):

- **Execution Window & Environment**: `2026-11-27 21:07:40`–`21:37:33 UTC`, `grh-verify-a` (redacted GCE host, `n2-standard-32` Spot), 32 CPUs, 125 GiB RAM, Lean `v4.35.0`, Mathlib `56a00585` (`lake exe cache get`: **`1:01.64`**).
- **Full Source Build (`lake build`)**: **`27:30.70`** wall-clock, peak single-process RSS **10.89 GiB** (`11,423,920` KB), exit status `0`, producing all **803** compiled `.olean` modules (`Lib`, `New`, `Main`).
- **Axiom Audit (`lake env lean scripts/PrintAxioms.lean`)**: **`0:06.61`**, exit `0` — verified all five top-level theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms).
- **Kernel Replay (`lake env leanchecker Main`)**: **`0:08.23`**, peak RSS **8.12 GiB** (`8,513,404` KB), exit `0`.
- **Archived Compiled Artifacts**: Compressed `grh_compiled_artifacts.tar.zst` (`962 MB`, SHA-256 `68ee8837a20c6d13c2365500a651d0de47fc804ed7f47f49834e9657d06fd877`) archived locally offline.

> **Resource Note**: Because `con-leche --compare` requires ~45–50 GiB RAM, while a full from-source build of `lsernau/grh-lean/grh` runs comfortably on a 32-vCPU / 128 GiB cloud VM in ~28 minutes (or ~1.5–2.5 h on a 24 GiB workstation with Mathlib cache), local readers can inspect [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) §4 or reproduce either verification path cleanly on cloud Spot instances.

---

## 5. Reproducible `amsart` Build

All three PDFs are generated deterministically from their Markdown sources by [`latex/build_amsart.py`](./latex/build_amsart.py) using **Tectonic** (XeTeX engine, zero errors, zero missing characters, zero overfull `\hbox`, zero underfull badness-10000 warnings).

### Prerequisites
- Python 3.10+
- [Tectonic](https://tectonic-typesetting.github.io/) (with `Songti SC` / `Hiragino Sans GB` available on macOS for Chinese typesetting)

### Build Commands

```bash
# Build all three PDFs (GRH_Proof_ZH.pdf, GRH_Proof_EN.pdf, GRH_Lean4_Correspondence.pdf)
# and copy them to the repository root:
python3 latex/build_amsart.py --target all --copy-root

# Or build individual targets:
python3 latex/build_amsart.py --target en --copy-root
python3 latex/build_amsart.py --target zh --copy-root
python3 latex/build_amsart.py --target corr --copy-root
```

---

## 6. Three-Tier Attribution, Credits & Disclosure

- **Tier 1 — Original Mathematical Formalization**: **Levent Alpöge** & **Claude** (2026-11-20 Lean 4 formalization of RH & Dirichlet GRH; [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)).
- **Tier 2 — Streamlined Source & Community Verification Ecosystem**: [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (2026-11-25 human-readable refactoring), **Andrew Sutherland** ([math.mit.edu/~drew/grh/](https://math.mit.edu/~drew/grh/)), [`Deicyde/riemann-hypothesis`](https://github.com/Deicyde/riemann-hypothesis) (`comparator`/`nanoda`), `con-leche`, **Robin Zhang** / ConjectureLabs ([Hexagon Math `2611.00809`](https://hexagonmath.org/pdf/2611.00809v2)), **Kaiwen Jin** ([`yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis`](https://github.com/yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis)), and [`tamnd/riemann`](https://github.com/tamnd/riemann).
- **Tier 3 — Natural-Language Exposition, Bilingual Translation, Typesetting & Correspondence**: **Ye Yu** (`yeyu.space`, using Gemini in antigravity), released under the MIT License ([`LICENSE`](./LICENSE)).
- **Personal-Project Disclosure**: Ye Yu is currently an employee of Google; however, this exposition and correspondence repository was generated using a personal account on public versions of the Gemini 4 family. Prepared independently in a personal capacity (using Antigravity), it does not represent the views, work, or official endorsement of Google, and uses no proprietary internal resources.
