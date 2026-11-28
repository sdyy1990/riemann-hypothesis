# Project Methodology & Empirical Proof-Compression Explorations

> [!CAUTION]
> **IMPORTANT DISCLAIMER — LLM-Generated Text, Not Audited by a Mathematician:**
> - **No Advanced Mathematical Training:** The repository maintainer does **not** have mathematical ability or training beyond the **undergraduate level**.
> - **No Human Review & No Guarantee:** The human author has **not** carefully reviewed or audited this methodology report, the natural-language proof, the correspondence tables, or the experimental summaries, and offers **no guarantee whatsoever** of the accuracy, completeness, or correctness of any natural-language analysis in this repository.
> - **LLM-Generated & Unofficial:** All natural-language explanations, audit logs, and architectural syntheses were **generated and executed by large language models (LLMs)** and **may contain logical errors, omissions, or oversights**. This is an independent, unofficial project and has **not** been reviewed or endorsed by the upstream formalization authors.
> - **What Is Actually Verified:** The **only** certain and machine-established fact in this project is that the underlying **Lean 4 formal verification** (from [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean), as well as the exported 2026-11-20 proof artifact and local Lean sandbox checkpoints recorded below) compiles and passes the **Lean kernel verifier** (using only the three standard axioms: `propext`, `Classical.choice`, `Quot.sound`).

> **Language / 语言**: [English](./METHODOLOGY_AND_EXPLORATIONS.md) | [简体中文](./METHODOLOGY_AND_EXPLORATIONS.zh-CN.md)  
> **Scope**: Engineering workflow, dual adversarial AI/LLM audit methodology, empirical Lean 4 proof-compression experiments (verified wins and compiler-measured negative results), and structural mathematical obstruction analyses conducted during the creation of `sdyy1990/riemann-hypothesis`.

> **Unofficial Attribution Notice**: The mathematical proof of the Riemann Hypothesis (RH) and Generalized Riemann Hypothesis (GRH) belongs entirely to **Levent Alpöge & Claude** (2026-11-20 Lean 4 formalization, [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)), and the streamlined readable Lean 4 refactoring belongs to [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean). This repository's reusable contribution lies in the **reproducible verification/exposition methodology** and the **open record of formal compression experiments and mathematical obstructions** documented below.

> **Personal-Project Disclosure**: The repository maintainer is currently an employee of Google; however, this repository, its experiments, and all prose documents were produced independently in a personal capacity using a personal account on public LLM models (in Antigravity). It does not represent the views, work, or official endorsement of Google, and uses no proprietary internal resources.

---

## Executive Summary: Why Methodology & Negative Results Are the Real Contribution

When an LLM-era formal proof spans **175,187 files / 17.37 million lines** in its raw exported form—or even **803 files / 299,902 effective lines** after human/AI cleanup in `lsernau/grh-lean`—no single reader can ingest it linearly, and no casual natural-language summary can be trusted without systematic kernel-grounded checks. Across this project we explored two complementary questions:

1. **Can AI agents translate a 300K-line Lean 4 proof into self-contained mathematical prose and maintain truth under adversarial scrutiny?**  
   Only *partially* on a first pass—even strong LLMs hallucinate references, reverse subtle inequalities, fabricate plausible-sounding classical mechanisms where the Lean code does something different, and drift across bilingual translations. Catching those bugs requires strict separation between pure mathematics and Lean identifiers, adversarial cross-checking directly against source declarations, and transparent documentation of what was fixed and by which models.
2. **Can the ~122K-line `Core` proof (`src/Statements.lean`, `src/Main.lean`, `src/New/`) be drastically compressed (say 30%–60%) via algebraic abstraction or by importing 2026 Lean-formalized theorems?**  
   **Empirical answer: No—at least not without inventing a genuinely new mathematical route.** While targeted engineering refactorings cleanly eliminated **3,042 effective lines** (`-9,249` physical lines across `60` files) under full kernel verification—and a first-principles arithmetic audit cut the sharpness copy parameter from **`12` down to `6`** (proving `6` is exact due to a hidden $\mathbb{Z}_2$ three-square obstruction at $p = 2$)—three independent Lean compiler prototypes (`53` `PropOf` definitional-equality tests) and cross-pillar dependency analyses revealed that pure engineering abstraction plateaus around **7%–11%** of `Core`, because the three pillars are locked together by hard load-bearing mathematical constraints behind GRH.

Recording both **what worked** and **exactly why ambitious shortcuts failed** prevents future researchers and formalizers from repeating dead-end refactors.

---

## Part I — Verification, Exposition & Adversarial Audit Methodology

### 1. Kernel-First Verification Boundary (Don't Trust Prose; Trust Two Independent Kernels)

Before writing a line of natural-language mathematics, we established two independent machine-verified anchors so prose bugs could never compromise mathematical certainty:

| Verification Path | Target Artifact | Toolchain & Environment | Measured Result & Log |
|---|---|---|---|
| **Option A Replay (Minimal External Checker)** | Raw 2026-11-20 artifact (`175,187` files, `17,374,215` lines / `15,531,759` non-empty, `1,468,418` exported declarations) | `leanprover/con-leche --compare` on 32-core GCE VM (`251` GiB RAM, Lean `v4.36.0`) | `14:15.58` wall clock (`44.57 GiB` peak RSS); verified SHA-256 of `challenge.ndjson` / `solution.ndjson`; accepted `51,692` challenge & `1,468,418` solution decls (`5` axioms justified); [`option_a_verify.log`](./option_a_verify.log) |
| **Path B Replay (From-Source Refactored Library)** | Refactored [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (`803` `.lean` files, `299,902` effective LOC) | Fresh `lake build Main` + `PrintAxioms` + `lake env leanchecker Main` (`leanprover/lean4:v4.35.0`) | All `803` `.olean`s built cleanly; `leanchecker Main` exited `0` in `8.23s` (`~8.5 GB` RSS); 5 main theorems use only `[propext, Classical.choice, Quot.sound]`; [`grh_source_verify.log`](./grh_source_verify.log) |

**Three-File Human-Auditable Statement Boundary (TCB):** Only three tiny files define what is actually proved, independent of the ~300K-line proof internals:
- `src/Statements.lean` (**16** physical / **12** effective LOC, imports `Mathlib` only, zero `Lib/Speed`): defines `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, and `PrimitiveDirichletLZerosOnLine`.
- `src/Main.lean` (**22** physical / **7** effective LOC): exports the five top-level theorems (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`).
- `src/New/Main.lean` (**65** physical / **32** effective LOC): derives critical-line statements from half-plane nonvanishing (`New.grh`).

We also wrote a streaming dependency-graph analyzer ([`analyze_dag.py`](./analyze_dag.py)) to handle the 175,187-file (~1.03 GB) archive without blowing memory limits.

### 2. Strict Two-Part Architecture & Reproducible `amsart` Build Pipeline

To keep mathematical readability and formal traceability from polluting each other, the repository enforces a hard boundary:
- **Part 1 ([`GRH_Proof_EN.md`](./GRH_Proof_EN.md) & [`GRH_Proof_ZH.md`](./GRH_Proof_ZH.md))**: Pure natural-language mathematics (§§1–7 + 49 classical references) containing **zero Lean 4 identifiers, file paths, or tactic terminology**. Mixing Lean names (like `GradeZeroPart`, `NullFrames`, or `upsilonU1`) into mathematical prose was repeatedly flagged in external review and eradicated.
- **Part 2 ([`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md))**: Maps every symbol (§1), theorem/module across all 308 non-`Lib` files (§2), all 16 `src/Lib` domains (`495` files / `177,492` eff LOC from `CONTENTS.md`/`INDEX.md`, §3), and the TCB / `con-leche` replay logs (§4).
- **Automated `amsart` Compilation & Publishing Gates ([`latex/build_amsart.py`](./latex/build_amsart.py))**:
  - Compiles Markdown → LaTeX → monochrome A4 PDF via Tectonic + native TikZ (`--target all --copy-root`).
  - Automatically enforces display-equation line wraps (`wide_splits` using `\mathrm` and `\mathsf{G}`), `operatorname`-free Markdown MathJax compatibility (PR #2 standardization to `\mathrm{...}`), Page 1 prominent disclaimer frames, **100% per-page `"LLM-generated, not verified"` footers**, and zero maintainer-name repetition on Pages `2..N`.
  - Automated post-build checks reject any build with `> 0` `Overfull \hbox`, `> 0` `Underfull (badness 10000)`, `> 0` `Missing character`, any missing per-page stamp, or mismatched EN/ZH bibliographies.

### 3. Multi-Agent Dual Adversarial Auditing & Transparent Model Provenance

Rather than trusting a single generation pass, all documents underwent three documented audit rounds (recorded in [`AUDIT_NOTES.md`](./AUDIT_NOTES.md)):
1. **Round 1 → Round 2 (`v1.0` Baseline):** Initial independent external + `gemini-4-neon-xhigh` internal audit catching `CRITICAL-1` ($\mathrm{Re}(s) \neq 0$ vs $s \neq 0$), Chowla–Selberg $\Omega$ formula normalization, 12-copy sharpness sum $S_p$, CM torsion bounds $\exp(C_{\mathrm{vac}}(P)q_1^2)^n$, and `GradeZeroPart` terminology.
2. **Round 2 (GitHub Issue #1, Issue #3, PR #2):** Prompted by mathematician feedback (`@DavidMichaelRoberts`, `@loefflerd`, `@roy7`, `@faenuccio`, `@dancewithheart`):
   - Corrected `\author`/`pdfauthor` attribution and added prominent unverified-LLM disclaimers + per-page PDF stamps (Issue #1).
   - Audited Questions 1–12 directly against `grh_src/src/` (disambiguating 5 uses of $\Phi$, replacing the visually ambiguous Fraktur G symbol with $\mathsf{G}$, explaining $\mathrm{SchurJet}$, erased height-1 diagrams $\boldsymbol{\kappa}^\circ$, $-\gamma_p(B-B^\circ)$, and `NullFrames` row elimination, plus 14 additional §5.1–§5.2 prose fixes) and standardized the `operatorname` LaTeX macro to `\mathrm` (PR #2).
3. **Round 3 (`v1.1` Full §§1–7 + References + Correspondence Multi-Model Audit):** Motivated by Issue #3, we split the entire 50-page monograph into Half A (§§1.1–5.4 + Correspondence §§1–2.5) and Half B (§§6.1–7.4 + 49 References + Correspondence §§2.6–5) and ran parallel adversarial checks directly against `grh_src/src/`:
   - **Transparent Model Accounting:** `claude-opus-5-5-high` completed the EN ↔ ZH prose diffs (`zh-diff-a`, `zh-diff-b`) and Correspondence §§1–2.5 source check (`corr-audit-a`) before hitting `0%` quota (`429 RESOURCE_EXHAUSTED`). Full §§1–7 + References source audits and final sign-off then ran as a dual-model audit pairing `gemini-4-hydrogen-xhigh` (`ext-audit-a`, `ext-audit-b`, `ext-signoff`) against `gemini-4-neon-xhigh` (`int-audit-a`, `int-audit-b`, `int-signoff`).
   - **Independent Sign-Off Value:** During Phase 3 sign-off, even after all edits were freshly written, `ext-signoff` caught **1 newly introduced `[MAJOR]` regression** in the rewritten Theorem 7.4 proof (mislabelling $(2\cdot\tilde{n}!)\,(n_0 c^2)^{|J|+1} \mid \ell^\nu$ as `"Frobenius-root denominator c"` instead of $N_{\mathrm{grp}} := \prod_{w \in W_M}|\mathrm{GL}_{rt}(\mathbb{F}_w)|$ inside $\mathcal{O}_{\overline{\mathbb{Q}}_\ell}$, matching `AuxiliaryPrimeTie.lean:436, 457` and `DenominatorBound.lean:589–590`), plus 3 proof-sketch precision nits—confirming why independent post-edit verification is non-negotiable.

### 4. Empirical Taxonomy of LLM Failure Modes on Graduate Mathematics

Across Rounds 1–3, the serious errors made by LLMs when summarizing Lean 4 developments fell into **five recurring, systematic patterns** (nearly all silent to surface reading, yet fatal to mathematical validity):

| Failure Mode | Concrete Observed Examples (Caught & Fixed in `v1.1`) | Root Cause & Prevention Rule |
|---|---|---|
| **1. Fabricated "Plausible" Proof Mechanisms** | §6.2 claimed Proposition 6.2(1) used a *"second-order Cauchy expansion of $\det(1 + P(e^X - 1)P)$ together with a compact diagonal adjustment"*, whereas `MinorSecondOrder.lean` / `OneMinor.lean` / `GaussianShape.lean` actually use block-diagonal unipotent invariance $\hat{g} = \exp(-u)\exp(Z)\exp(-v)$, exponential-series / matrix-logarithm expansion, Schwarz's lemma, and Gaussian $\exp(-Q_{-\lambda^\rho}/4)$. | When a multi-file Lean proof is long, LLMs guess a textbook heuristic instead of reading the actual lemma names. **Rule:** cite exact theorem bodies during audit. |
| **2. Sign, Inequality-Direction, Quantifier & Scale Inversions** | (a) §3.2 Thm 3.1(3) wrote `"interval contains a prime p"` / `"N"` instead of `log p` / `log N`; (b) §5.3 Thm 5.4(1) reversed Stepanov's inequality (`pole order <= q * zero order` instead of `q * zero order <= pole order`, flipping the defect sign) and dropped `1/\sqrt{q}` in `AveragingMap`; (c) §7.3 Thm 7.4 wrote `(2n)!` instead of `2 * n_tilde!`; (d) §7.5 reversed $v_\iota(r_p)$ vs $v_\iota(r_p^{-1})$ and omitted $u_0 > 0$ (admitting $v_\ell(0) = \infty$); (e) §5.2 wrote terminal equality $Y_m = X_m$ instead of codimension-1 $Y_m \subset X_m$ and orthogonal projection instead of integer $U(Y_m)$-equivariant map. | Small directional or domain slips invert bounds cleanly on paper while looking fluent. **Rule:** explicitly check inequality signs, positivity side-conditions, and terminal dimensions against Lean types. |
| **3. Bibliographic Hallucinations & Citation Drift** | `grh_src/REFERENCES.md` recorded `"work found, no place given"` for Bannai–Kobayashi–Yasuda and Benson–Doty, so the draft LLM filled in plausible-looking but wrong journals/pages/initials: Ref #3 (`T. Yasuda`, *Math. Ann.* 368 (2017)) → actually **K. Bannai, S. Kobayashi, S. Yasuda, *Math. Z.* 286 (2017), 751–781**; Ref #6 (*J. Algebra* 322 (2009)) → actually ***Arch. Math.* 93 (2009), 425–435**; Ref #33 confused Y. Liu's 2011 $L$-derivative paper (*ANT*) with his 2014 RTF paper (***Manuscripta Math.* 145 (2014), 1–69**). | LLMs synthesize realistic bibliographic strings from memory when metadata is partial. **Rule:** externally verify every non-checked citation. |
| **4. Symbol Overloading & Bilingual Semantic Inversions** | Overloaded $V_X^{\mathrm{int}}$ across global ramified sets (§4.2 `D.integralRamified`) and $\iota$-local $\mathcal{O}_\iota$-modules (§5.3 `D.integralSourceForms`, fixed as $V_X(\mathcal{O}_\iota)$); overloaded $n_{\mathrm{Aut}}$ (fixed to explicit $N_{\mathrm{grp}}$), $\Phi$ (5 uses), $\mathcal{S}_M$ vs $W_M$; in Chinese, `defect` → `亏格` (`genus`) 4× instead of `亏损`, `"orthogonal complement of weak lifts"` → `"非弱提升正交补"` (negation flip), plus ZH-only leaked `\Upsilon_{U(1)}`. | Long-context drift across 800-line bilingual files breaks global symbol invariants and technical Chinese compound nouns. **Rule:** maintain a global symbol table and run separate EN↔ZH semantic diff audits. |
| **5. Fix-Induced Regressions During Patching** | While rewriting §7.3 Thm 7.4 proof for `(2 * n_tilde!)(n_0 c^2)^{|J|+1} | l^\nu`, the `v1.1` editor guessed `c` was a `"Frobenius-root denominator"`, whereas Lean (`AuxiliaryPrimeTie.lean:457`, `DenominatorBound.lean:590`) defines `c` as `D.chosenGroupOrder = N_{\mathrm{grp}}` with divisibility in $\mathcal{O}_{\overline{\mathbb{Q}}_\ell}$. | Rewriting prose without re-checking the exact symbol definition in Lean introduces fresh bugs. **Rule:** require a fresh independent sign-off pass *after* every patch. |

---

## Part II — Empirical Proof-Compression & Lean 4 Refactoring Explorations

Beside the natural-language exposition, we conducted an empirical engineering investigation into how much the **308 non-`Lib` Lean 4 files (`122,410` effective LOC)** in `lsernau/grh-lean` can be shortened *without changing the trusted axioms or hiding steps in `sorry`*. All Lean edits were tested in a separate local experimental sandbox cloned from `lsernau/grh-lean` (base commit `72fead1`), leaving `grh/src/Lib/`, `Statements.lean`, and `Main.lean` frozen.

### 1. Quantitative Anatomy of `lsernau/grh-lean`

Static AST/regex and import-graph scans across all **308** `Core` files (`192,036` physical lines / `122,410` effective LOC / `9,228` declarations, cross-referenced with `495` `src/Lib` modules / `177,492` eff LOC in `CONTENTS.md`) revealed substantial architectural coupling:

1. **10 Pairs of Cross-Directory Bidirectional `import` Cycles ("Folders are not layers"):**  
   Maximum Core dependency depth reaches **28** (critical path **29** modules / **12,089** eff LOC), with `New/` subfolders importing each other in both directions (`Statements.lean` ← `OneSidedBound.lean`, `Determinant` ↔ `OneLift` `11 vs 7`, `UpperBound` ↔ `Spanning` `3 vs 8`, `OneLift` ↔ `Congruences` `1 vs 9`, etc.).
2. **Global Leakage of God-Object `(D : Data P)`:**  
   **113 of 308** Core files (`42,609` eff LOC, **34.8%**) take `(D : Data P)` or `(P : Parameters)` directly in signatures; **129** files (`48,107` eff LOC, **39.3%**) transitively depend on `src/New/Reduction/Data/AdmissibleData.lean`—forcing generic lattice, sieve, and elementary-divisor theorems to drag ad-hoc scale-tower parameters (`10^12`, `x^(10^6)`, `18480`, `5040`).
3. **Lean 4.35 Elaborator Friction Hotspots:**  
   Measured across the 308 files: `grind` **832** calls, `submatrix` **452**, `fromBlocks` **184**, `HasLogBound` **117** (with `43` hardcoded `outParam` class instances), `5040` **108**, `seal` **71**, `18480` **37**, and `12` manual `set_option` workarounds (`5` disabling `backward.isDefEq.respectTransparency`, `4` raising `synthInstance.maxSize 512`, `3` raising `synthInstance.maxHeartbeats 200000`). Slowest single files in `grh_source_verify.log`: `SidePoints.lean` (`112s`), `Columns.lean` (`85s`), `EdgePairEvaluation.lean` (`77s`), `RibetMatrices.lean` (`68s`).

The architectural diagnosis produced a **monomorphic `Type`, strictly 3-layer acyclic DAG (`Layer 0 → Layer 1 → Layer 2`)** design built around 8 extracted mathematical interfaces and 4 Lean 4.35 safety guardrails (fix carrier types to `Type`—matching `1,653` monomorphic `Type` vs `317` `Type*` uses in the repo—pass data via explicit `structure` rather than heavy `class`/`outParam`, use lightweight finite bijections `BlockSplit : n₁ ⊕ n₂ ≃ n` to preserve `isDefEq` transparency on `Matrix`/`Gf`, and keep `seal Finset.sum` boundaries intact):

```mermaid
flowchart LR
    subgraph Now["Current New/ Directory Graph (10 Bidirectional Cycles)"]
        N_Red["Reduction"] <-->|"loops"| N_Up["UpperBound"]
        N_Red <-->|"loops"| N_Der["Derivatives"]
        N_Red <-->|"loops"| N_Det["Determinant"]
        N_Der <-->|"loops"| N_Up
        N_Up <-->|"loops"| N_Span["Spanning"]
        N_Up <-->|"loops"| N_One["OneLift"]
        N_Span <-->|"loops"| N_Det
        N_Det <-->|"loops"| N_One
        N_Det <-->|"loops"| N_Cong["Congruences"]
        N_One <-->|"loops"| N_Cong
    end

    subgraph Target["Target Acyclic 3-Layer DAG (0 Cycles)"]
        L0["Layer 0: Pure Engines (Criterion, Lattice, Behrend, Covering, GridSpec, UnifiedFloor, BlockSplit, GaloisEngine)"]
        L1["Layer 1: Protocol A/B/C + One-Page MetaCancellationTheorem"]
        L2["Layer 2: Concrete CM/Unitary Data P + Instantiations A/B/C + GRH Closure"]
        L0 --> L1
        L0 --> L2
        L1 --> L2
    end
```

*(The 8 proposed first-class abstractions are: `OneSidedSpectralMeasure`, `CancellationProtocol` + `ScaleBudget`, `FormalGroupExpProfile` + `SharpnessWitness`, `GridSpec` + `GridPeriodTransfer`, `FloorSieveBridge`, `covering_of_nearIsometry_unitaryAction`, `BlockSplit` + `GhostEradicationSpec`, and `BehrendNo3APFilter` + `CongruenceClearingSpec`.)*

### 2. Formally Verified Lean 4 Compression Checkpoints (Experimental Sandbox)

Before trusting paper estimates, we executed multi-tier agent refactoring sprints on a separate local sandbox (`base = 72fead1`, strictly freezing `src/Lib/`, `Statements.lean`, and `Main.lean`), requiring **every checkpoint** to pass full `lake build Main` (`9,850` jobs), `PrintAxioms` (3 standard axioms only), and `lake env leanchecker Main`:

| Sandbox Commit | Scope & Changes | Delta vs Preceding Checkpoint | Cumulative Change vs `72fead1` (`191,998` phys / `122,391` eff / `9,142` decls) |
|---|---|---|---|
| **Sprint 1–2 (`1728187`)** | Parameterized sharpness copy count **`12 → 6`** across `Sharpness/*` and extracted `OneSidedSpectralMeasure` / `CancellationProtocol` | First structural pass | Sharpness half-copy padding removed; kernel green |
| **Sprint 3 (`b39990d`)** | Extracted `SpreadCovering` & `Behrend` filters, pruned dead decls across `18` low-fanout `New/` files | `+89 / -905` | `191,235` phys / `122,002` eff |
| **Checkpoint #1 (`3903267`)** | Full Wave 1 refactor of `New/Derivatives/` (23 files) & `New/Congruences/` (`37` files total; consolidated `ShortVectors`, `TightFrames`, `FormalGroup/*`, `Lifting/*`; reverted `NullFrames.lean` under 3-attempt heartbeat guardrail) | `Derivatives` `-17.5%` eff (`7,763 → 6,405`) & `-38.9%` decls (`701 → 428`); `Congruences` `-5.0%` eff (`-10.7%` decls) | `+5,190 / -13,317` (`183,108` phys / `119,531` eff `-2.34%` / `8,713` decls; local `have` count barely moved: `15,287 → 15,264`) |
| **Checkpoint #2 (`1824742`)** | Deep-water algebraic engines validated in isolated sandboxes then merged into 3 heavy files: `evalR` + `matPolyEquiv` Cramer clearing in `RibetMethod.lean` (`563 → 375` phys, `-33.4%`), 1-step Hermite normal form in `Colength.lean` (`264 → 209` phys, `-20.8%`), Smith normal form + unit perturbation `(Q*R*B - B)*R` near-right-inverse in `ElementaryDivisorTheorem.lean` (`1,219 → 1,103` phys, `-9.5%`) | `+470 / -829` (`-359` phys / `-182` eff / `-40` decls) | **`60` files changed (`+6,166 / -15,415`, `-9,249` phys / `-3,042` eff)**; final `src/New/` = **`182,749` phys / `119,349` eff / `8,673` decls** (`9,850` Lake jobs & `leanchecker Main` exit `0`) |

**Key Lesson from Checkpoint #1:** Within-file micro-lemma trimming cut declaration counts by nearly 40% in `Derivatives/`, yet reduced *effective* LOC across `src/New/` by only **2.34%** because `have`-steps simply moved inline. Meaningful compression requires **cross-file algebraic engines** (`RibetMethod`, `Colength`, `ElementaryDivisorTheorem`).

### 3. Arithmetic Case Study: Sharpness Copies `12 → 6` and the $p = 2$ Three-Square Obstruction

A textbook case of why Lean 4 compression must follow arithmetic truth rather than optimistic heuristics came from analyzing the **`12` copies** in `src/New/Derivatives/Sharpness/` (`LeastValuation.lean`, `Cases.lean`, `BoundAttained.lean`) and `src/New/OneLift/HeckeValues/TwistedValueHeights.lean`:

- **Why a naïve drop to `4` copies fails mathematically:** Every non-split prime in this setup satisfies $p \ge 13$, where $\sum_{c=0}^2 \delta_c^2 = 0$ already has non-trivial $\mathbb{Z}_p$-solutions in 3 variables. An early draft therefore conjectured cutting `12` copies all the way to `4`. Auditing the Lean proofs revealed a fatal obstruction: `BoundAttained.lean` (`exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`) must hold at **every prime $p$, including $p = 2$**, to assemble the global height bound in `TwistedValueHeights.lean`. Even though $p = 2$ splits in $K$ ($S_2 = 0$), canceling $v_2(l!)$ still invokes `leastValLE_of_unit_coefficients`, requiring $\delta_0 = 1$ and $\sum_{c=0}^{n-1}\delta_c^2 = 0$ over **$\mathbb{Z}_2$**. Because squares mod $8$ are $\{0, 1, 4\}$, $-1 \equiv 7 \pmod 8$ is **never** a sum of $3$ squares (Legendre three-square obstruction), forcing at least $1 + 4 = 5$ copies at $p = 2$!
- **Exact Sharp Lower Bound Across All 5 Prime Branches (`Cases.lean`):**

| Prime Branch | Coupled First Block Need | Residual Uncoupled Block Need | Original Padding | Exact Minimum Copies in $\mathbb{Z}_p$ Framework |
|---|---|---|---|---|
| **Split $p = 2$** | $0$ | `leastValLE_of_unit_coefficients` ($\mathbb{Z}_2$ 4-square obstruction) | $6 + 6 = 12$ | **$0 + 5 = 5$** |
| **Odd split $p \ge 3$** | $0$ | `leastValLE_of_unit_coefficients` ($x^2+y^2=-1$ via Hensel) | $6 + 6 = 12$ | **$0 + 3 = 3$** |
| **Inert $p > k$ ($p \ge 13$)** | `IsCouplingFamily` ($3$ copies) | `leastValLE_zero_of_span` (`h_one_copy`, $1$ copy only) | $6 + 6 = 12$ | **$3 + 1 = 4$** |
| **Ramified $p = d$ ($p \ge 13$)** | $0$ ($\Phi_0 = \varnothing$, no near pairs) | `leastValLE_of_unit_coefficients` ($3$ copies) | $6 + 6 = 12$ | **$0 + 3 = 3$** |
| **Inert $p \le k$ ($p \ge 13$)** | `IsNearPair` couplings ($3$ copies) | `leastValLE_of_unit_coefficients` ($3$ copies) | $6 + 6 = 12$ | **$3 + 3 = 6$** |

Hence separating $p = 2$ from odd primes drops the uniform copy count from $12$ to **$\max(5, 3, 4, 3, 6) = \mathbf{6}$** (still even, slimming `TwistedValueHeights.lean`'s `2z` split from `12 + 4 + 4 + (2z - 20)` to **`6 + 4 + 4 + (2z - 14)`**, while the `4 + 4` middle blocks remain an irreducible Weil-range lower bound $2z' \ge 4$ for $U(1) \times U(2z')$).
*(A parallel boundary check on `5040 = 7!` showed that the 308 `Core` files only consume $\mu_{12}$-equivalent facts ($4 \mid 5040$, $i^2 = -1$, $\tau + \bar{\tau} = 1$), though upstream `src/Lib/{GaloisRep,Shimura,Adelic}` may consume $5, 7 \mid 5040$.)*

### 4. Compiler-Benchmarked Negative & Calibrated Results (`53` `PropOf` Sandboxes)

After Checkpoint #2, we pivoted to cross-pillar "wheel extraction" and first tested optimistic regex/grep-based savings projections (`~15,000` eff LOC across 5 wheel families; `~21,070` eff LOC in an initial dark-matter scan) by building **standalone Lean 4 sandbox prototypes** compiled with strict kernel checks (`-DmaxSynthPendingDepth=3 -DautoImplicit=false -DmaxHeartbeats=4000000`, `0` `sorry`, 3 standard axioms) and **exact `PropOf` definitional-equality proofs** against `@New....` declarations:

| Tested Exploration Direction | Compiler Benchmark (`PropOf` Tests, All `rc = 0`) | Early Heuristic Estimate vs. Verified Reality | Calibrated Net Savings |
|---|---|---|---|
| **1. `Spanning/Frames/` Theory–Model Unification (`LocalGaugeTheory`)** | `796` phys / `628` eff sandbox; **12 `PropOf`** checks (6 Real + 6 Finite across 5 files) | Early grep paired files wrongly and overlooked that `Spanning/Frames/` *already* contains an 11-file / `4,858`-eff abstract spine (`PlaceData`, `Gauge`, `44%` of folder); naïve wrapper *adds* lines (`-40` eff); only 3 unbundled lemma lifts help | **`+70` to `+120` eff** *(vs. `+3,450` estimated)* |
| **2. `Determinant/` + `UpperBound/Objects/` Mirror Duality (`GridSpec`)** | `1,428` phys / `1,255` eff sandbox; **23 `PropOf`** checks across `Exchange`, `Chain`, `AuxForms`, `Objects` | Alleged "mirror pairs" (`FirstPath`/`LastPath`, `Turns`/`DiagonalTurns`, `Columns`/`Rows`) are actually **distinct sequential stages** of one pipeline; across `41` files (`17,440` eff), **98.0%** is irreducible domain math; only selective pairs (`ChainNorms`, `OneSquare`, `DiagonalTurns`) net positive | **`+200` to `+240` eff** *(vs. `+3,460` estimated)* |
| **3. Confluent Block-Matrix TRS (`BlockTRS` + `block_nf` + `Equiv`)** | `1,048` phys / `820` eff sandbox; **18 `PropOf`** checks across 9 files in `OneLift`/`Spanning`/`Chain` | Original proof bodies already used `ColumnRowPartitioned.lean` and `grind` heavily; benchmarked lemma bodies shrunk `-15.3%` (`347 → 294` eff), paying off only with a compact `~200`-eff core applied selectively to heavy `submatrix` files | **`+250` to `+400` eff** *(vs. `+3,300` estimated)* |
| **4. Audited "Dark-Matter" Declaration Survey (`7` Unexplored Pillars)** | Manual signature/proof audit of `49` disjoint files (`30,852` eff out of `56,733` eff; overlap subtracted) | Real proof bodies already rely tightly on `grw`, `gcongr`, `fun_prop`, `grind`, `seal`; **~74%** (`22,742` eff) is irreducible domain mathematics vs **~26%** (`8,110` eff) extractable boilerplate across 9 engines (`AdelicPlaceSplit`, `QuotientLength`, `TiedPrimeSetting`, `LayerCakeTsum`, `CocycleRelations`, `SplittingTransfer`, `ClassUnipotentAction`, `OrderTableLemmas`, `GramLiouville`) | **`~3,500`–`5,500` realistic** *(calibrating `~6,870` theory / `~21,070` regex)* |

**Calibrated Engineering Ceiling:** Inside the existing proof architecture (`src/New/`, keeping `src/Lib/` untouched), safe readable abstraction can reclaim roughly **7%–11%** of `Core` (`~8,000–13,000` effective LOC, including Checkpoint #2's already-landed `3,042` eff LOC), *not* 30%–50%.

### 5. Deep Mathematical Obstruction Analysis: Why >30% Compression Hits Load-Bearing Walls

To test whether external 2026 results or a targeted mathematical redesign could break past that ~10% engineering ceiling, we audited two orthogonal cuts:

#### Cut 1 — Importing 2026 Lean-Formalized Results
- **`github.com/openai/math` (`QuasiRiemannHypothesis.lean`, $\mathrm{Re}(s) > 7/8$):** Its interface matches `New/Reduction/`, so importing it could collapse the `3-4-1` Siegel–Walfisz super-exponential scale tower in `OneSidedBound.lean` down to polynomial scales—saving at most **~1,500–2,500 eff LOC** in `Reduction/` (only ~3.6K total). However, that method uses cubic theta meromorphic forms + Dunn–Radziwiłł moment formulas that hit an algebraic positivity wall near `7/8` (`~0.87495`) and **cannot reach `1/2`**, leaving the entire **~112K-line Theorems A/B/C core** untouched (and importing its Lean proof would actually *increase* self-contained total LOC).
- **Other 2026 Modules (`Arthur` rational filtration on function-field split groups, `Cogentic`, `BusyLean`, spectral/Cohn–Elkies lattice modules):** Address different mathematical objects (function fields, $L_N[1/3]$ integer factoring, communication complexity) with zero drop-in interface for CM-field unitary groups $U(p,q)$.

#### Cut 2 — Anatomy of the Cross-Pillar `4/b^2` Lock Behind `Spanning/` (`39,368` Eff LOC)
Tracing the dependency chain across `MainInequality.lean`, `ShortAndEnough.lean`, `LongForms.lean`, `FewTranslates.lean`, and `MomentBounds.lean` uncovered the hidden structural lock dictating the size of the largest pillar:

1. **Paradox at the Top (`MainInequality.lean`):** The top-level contradiction `meta_cancellation_inequality` only requires covering fraction $1 - \eta \ge 1/2$ ($\eta \le 1/2$, i.e., $n \ge d_T/2$ short linearly independent forms).
2. **Who Forces $\eta = 4/b^2$ (`LongForms.lean`):** Theorem C applies `TwistedLattice.covolume_add_index_nonneg` to a **full square basis** of $V_Y$. To extend an $n$-tuple from Theorem B to a full $d_T$-basis, it appends $n' = d_T - n$ auxiliary forms (`Determinant/AuxiliaryForms/`, ~5K eff LOC) whose lift norm-squared reaches $\exp(2x_1^2 b^2)$. Bounding total completion cost $n'(2x_1^2 b^2 + b) \le d_T b$ forces **`n' <= (4/b^2) d_T`** so $b^{-2}$ cancels $b^2$.
3. **How `4/b^2` Explodes `Spanning/` (`FewTranslates.lean` & `MomentBounds.lean`):** In Cauchy–Schwarz / Welch submodular covering, if the second-moment constant is $K$, coverage stalls around $\alpha \approx 1/K$. Reaching $\alpha = 1 - 4/b^2$ forces **$K = 1 + O(b^{-2})$** (Lean proves **`1 + 9/b^4`**), forcing tens of thousands of lines of `IsOpenElement` non-open error bounds, stabilizer maximization, and Kloosterman dispersion just to pin the leading constant strictly at `1` instead of `2`. Crucially, swapping Welch (1974) for Matrix Spencer / Kadison–Singer **cannot** save upstream work because bounding degraded $\mathsf{G}$-isotypic eigenspaces below fraction $O(b^{-2})$ still requires relative variance $O(b^{-2})$.
4. **Why Both Mathematical Escape Hatches Hit Steel:**
   - **Path A1 (Lower `AuxiliaryForms` height from $\exp(2x_1^2 b^2)$ to $\exp(O(fa\log^4 b))$):** In `SpanningForms.lean`, $b^2$ arises intrinsically from grid congruence level $M^b$ multiplied by Weyl weight-box degree $O(br^4)$ ($\log((M^b)^{O(b)}) = O(b^2\log M)$). Directly building short globally spanning integral forms without this growth is essentially equivalent to reproving Theorems A + B from scratch.
   - **Path A2 (Prove Theorem C directly on an $n \ge d_T/2$ subspace $W \subsetneq V_Y$):** Breaks two pillars at once: (i) `NormOfChain.lean`'s multiplicative factorization $\Theta(\vartheta)^* \Theta(\vartheta) = c(\vartheta)c_Q^m \prod_{j=1}^m R_j(\vartheta^j)$ holds only on the **full** Hecke-stable space $V_Y$ (compressions to non-Hecke Poincaré span $W$ do not factor into single-step determinants); (ii) at a single step $j$, orthogonal projection onto $u_\vartheta(W)$ loses $\mathrm{Aut}(\mathbb{C})$-compatibility (Archimedean norm) and leaks $W \leftrightarrow W^\perp$ congruence denominators into `LiftVolumeHeight.lean` (while $m = 1$ loses the $m$-fold amplification needed to beat `rem`).

---

## Summary Takeaways for Future Researchers

1. **For AI-Assisted Exposition & Verification:** Always anchor natural-language generation to kernel-checked Lean declarations, keep prose and Lean identifiers strictly separated, enforce dual independent verification (including post-edit regression sign-off), and audit references and bilingual terminology explicitly.
2. **For Lean 4 Formalization Engineering:** Prefer monomorphic `Type`, explicit `structure` contracts over heavy `class`/`outParam` search trees, transparent finite-bijection wrappers (`BlockSplit`) over opaque linear equivalences on matrix groups, and parameterized copy witnesses (`6` vs `12`).
3. **For Mathematical Simplification of RH/GRH:** Expecting >20% compression within this architecture mistakes load-bearing beams for syntactic bloat. Breaking the ~110K-line floor would require a genuinely new mathematical bypass around full-basis completion and $m$-step chain determinant factorization—an open mathematical challenge rather than a code refactoring task.
