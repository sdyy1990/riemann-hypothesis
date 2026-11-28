# Adversarial Peer-Review Audit & Closure Notes

> [!CAUTION]
> **IMPORTANT DISCLAIMER — AI/LLM-Executed Checks Only, Not Human Mathematical Verification:**
> - **No Advanced Mathematical Training:** The repository maintainer does **not** have mathematical ability or training beyond the **undergraduate level**.
> - **No Human Review & No Guarantee:** The human author has **not** carefully reviewed or audited the natural-language proof, correspondence text, or even these audit notes, and offers **no guarantee whatsoever** of the accuracy, faithfulness, or correctness of any natural-language content.
> - **LLM-Generated Audit & Text:** Even this `AUDIT_NOTES.md` log and its `"APPROVED"` verdicts reflect **AI/LLM-executed adversarial checks** rather than careful human mathematical verification. Both the natural-language text and the LLM audit notes **may contain logical errors, oversights, or mistranslations**, and are unofficial / unreviewed by the upstream formalization authors.
> - **Only Verified Fact:** The **only** certain and established part of this project is that the underlying **Lean 4 formal verification** compiles and passes the **Lean kernel verifier** (using only the three standard axioms: `propext`, `Classical.choice`, `Quot.sound`).

## Compact 2-Part `amsart` Release — Dual Adversarial Audit Log (Round 1 → Round 2 APPROVED)

- **Audit Sources & Final Round-2 Verdicts**:
  1. **External Peer Reviewer**: Independent adversarial session `35a915d1-1720-472e-a259-ef7f61db1547` (Round 1: `2 [CRITICAL]` / `5 [MAJOR]` / `4 [MINOR]`; **Round 2 Final Verdict: `APPROVED`**, `0 [CRITICAL]` · `0 [MAJOR]` · `0 [MINOR]`).
  2. **Internal Neon Auditor**: `gemini-4-neon-xhigh` across all 308 non-`Lib` `.lean` files, `GUIDE.md`/`INDEX.md`/`CONTENTS.md`/`REFERENCES.md`, `option_a_verify.log`, and Tectonic/PDF outputs (Round 1: `4 [CRITICAL]` / `5 [MAJOR]` / `4 grouped [MINOR]`; Round 2 spot fix of 3 trivial `[MINOR]` typos → **Final Verdict: `APPROVED`**, `0 [CRITICAL]` · `0 [MAJOR]` · `0 [MINOR]`).
- **Synchronized Deliverables & Rebuilt `amsart` PDFs**:
  - [`GRH_Proof_EN.md`](./GRH_Proof_EN.md) → [`GRH_Proof_EN.pdf`](./GRH_Proof_EN.pdf): **43 pages A4 / 411,986 bytes** (`0` errors, `0` missing characters, `0` overfull `\hbox`, `0` underfull badness-10000; embeds `LMRoman10-*`, `LMRomanCaps10-Regular`, `Menlo-Regular`; LaTeX source [`latex/GRH_Proof_EN.tex`](./latex/GRH_Proof_EN.tex)).
  - [`GRH_Proof_ZH.md`](./GRH_Proof_ZH.md) → [`GRH_Proof_ZH.pdf`](./GRH_Proof_ZH.pdf): **38 pages A4 / 617,747 bytes** (`0` errors, `0` missing characters, `0` overfull `\hbox`, `0` underfull badness-10000; embeds `STSongti-SC-Regular/Bold`, `LMRoman10-*`, `LMRomanCaps10-Regular`, `Menlo-Regular`; LaTeX source [`latex/GRH_Proof_ZH.tex`](./latex/GRH_Proof_ZH.tex)).
  - [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) → [`GRH_Lean4_Correspondence.pdf`](./GRH_Lean4_Correspondence.pdf): **56 pages A4 / 323,828 bytes** (`0` errors, `0` missing characters, `0` overfull `\hbox`, `0` underfull badness-10000; embeds `LMRoman10-*`, `LMRomanCaps10-Regular`, `Menlo-Regular`, `STIXGeneral-Regular`; Page 1 single-page TOC; zero `YE YU` on pages 2–56 running headers; LaTeX source [`latex/GRH_Lean4_Correspondence.tex`](./latex/GRH_Lean4_Correspondence.tex)).

### Verified Round-1 Closures Across Part 1 & Part 2

| Area | Audit Finding & Lean Verification Basis | Verified Resolution |
|---|---|---|
| **Chowla–Selberg Period (Prop 5.2(2))** | `PrimeError.lean` (`re_logDerivMean_one`: `c₁ = -1 - chowlaSelbergConst d`), `FieldsAndPlaces.lean` (`bigOmega`) | Corrected $\Omega = \exp(\gamma - c_1)\frac{2\pi}{\mathrm{rd}_E}$ to $\Omega = \exp(-1 - c_1)\frac{2\pi}{\mathrm{rd}_E} = \exp\!\left(\gamma - \operatorname{Re}\frac{L'}{L}(1,\chi_K)\right)\frac{2\pi}{\mathrm{rd}_E}$ in EN & ZH. |
| **12-Copy Valuation Sharpness $S_p$ (Prop 5.2(3))** | `BoundAttained.lean`, `NearPairs.lean`, `Cases.lean` (`D.localPrimeSumTotal p`) | Replaced inflated $\Phi_a + k\sum$ formula with exact $S_p = \sum_{\sigma\in\Phi} v(\pi_p)\sum_{e\in I_p^+}(\kappa(\sigma)/p^e - \kappa(-p^e\sigma))_+$ in EN & ZH. |
| **Young Diagram Counts & Schur Jet Bound (§5.1, Prop 5.1(3))** | `Derivatives/Divisibility/Count.lean` (`heightOneColumns`, `lowColumnCount`, `lowBoxCount`, `norm_jet_minorProd_le_of_hasNormalForm`) | Defined $a_\tau, a'_\tau, l_\tau$ accurately for column heights $< N_0$ (removing "external load" / `外加荷载` misnomer) and removed spurious $+\sum a'_\tau$ from Prop 5.1(3) (adding charged/marked parenthetical). |
| **Tight Frame & Simultaneous Unit Form (Prop 5.2(1))** | `Derivatives/Sharpness/BoundAttained.lean` | Added explicit tight-frame multiplicity $\ge 6fb$ and simultaneous $p$-adic unit-linear-form condition across all $\tau \in \Phi$ in EN & ZH. |
| **CM Formal-Group Coordinate & Congruences (Prop 5.1(1))** | `FrobeniusCongruence.lean`, `Exponent.lean` | Distinguished $x(z) = \wp(z+t)-\wp(t)$ from formal-group parameter $T(z)$; restricted $\|[z^{p-1}]x(z)\|_p = 1$ to inert primes; specified exact ramified $p=d$ coefficients $\lambda_{0,0}=\lambda/2$, $\lambda_{0,j}=\lambda$ ($j\ge 1$), $\lambda_{e,j}=2\lambda$ ($e\ge 1$). |
| **Iterated Seesaw Rank & Archimedean Size (§5.2, Prop 5.6)** | `LabelsAndIndexTypes.lean`, `SeesawIdentity.lean`, `ArchimedeanSize.lean` | Corrected $\operatorname{rk} X_j = n_j = k + j(t+1)$ and $\operatorname{rk} Y_j = r + jt$ in §5.2; exposed $D_X - \dim_{\mathbb{C}} V_X^{\mathrm{ram}} \le b^{-8} D_X$ in Prop 5.6(1); defined $\bar{\kappa}:=\exp(\bar{\kappa}_{\log})$ and corrected the $(m-1)$ cancellation residual $a\log(M\mathrm{rd}_E/2\pi) + \frac{15}{2}a\log b$ in Prop 5.6(2). |
| **Theorem 7.2 Direction & Internal Citations (§7.2)** | `OneLift/LiftVolumeHeight.lean`, `LiftChains.lean`, `AlgebraicPartSize.lean` | Fixed ZH Theorem 7.2 direction (`n_{\mathrm{Aut}}` 为全部类自同构群阶的公倍数); fixed EN/ZH §7.2 Factor-1 citation from Prop 5.1 to Prop 5.2(2) and §5.4 Archimedean jet-size asymptotics. |
| **Global Symbol & Bibliography Hygiene (Part 1)** | Cross-section consistency & literature provenance checks | Unified $\mathrm{err}(\ell)$, $S \subset \mathfrak{G}$, $\mathrm{cov}(y) \le c$, $\rho_0 \in [0,1]$, $\eta := (\Delta/2)^2 + 1 = r^{16} + 1$, `Theorem A(1)`/`Theorem A(2)`; clarified `upsilonU1` ambient CM Weil origin (Thm 3.1(4)), $n:=\varrho+1$ & piecewise-linear Bessel cutoff (Prop 6.2(3)), $\bar{R}_0$ & $A_0,A_1,Y$ (§6.3–6.4), References #13 & #34, and EN/ZH mathematical terminology (`指标界`, `局部范数`, `剪切矩阵`, `良形式/良族/良特征系统`, `测试数据/测试形式`, `exchange`, `false lifts`, `tied Selmer groups`); added Part 1 top attribution & Google personal-project disclosure headers. |
| **Part 2 Correspondence & Identifier Audit** | Nested-comment-stripped check against `grh_src/` (`1,314 / 1,314` identifiers, `308 / 308` non-Lib files) | Removed stale monolithic filename references and 3 docstring-parsed tokens (`` ``c`, ``, `` `sums` ``, `` `is` ``); fixed §1/§2 ownership (`D.ϱ` in `LabelsAndIndexTypes.lean`, `stdSpace`, `New.relLength` in `FittingIdealsAndLengths.lean`, `\Theta_{\vartheta,j}^{\mathrm{good}}`, `loss`/`indexPerDim` local `let`-bindings, `Setup.lean`, `AdmissibleData.lean`, `Count.lean`). |

---

## Archived Historical Note: Prior 12-Item Monolithic Closure (Superseded v0 Draft)

Before refactoring into the compact 2-part `amsart` release (`GRH_Proof_EN`, `GRH_Proof_ZH`, `GRH_Lean4_Correspondence`), an earlier monolithic bilingual draft (`GRH_精简自然语言证明_方案1.md` / `GRH_Concise_Natural_Language_Proof.md`, excluded from the public repository via `.gitignore`) underwent an initial 12-item closure pass against `lsernau/grh-lean` (session `35a915d1-1720-472e-a259-ef7f61db1547`):

| ID | Severity | Historical Location | Lean Source Verification Basis | Disposition |
|---|---|---|---|---|
| `CRITICAL-1` | `[CRITICAL]` | §1.2 (`New.zeros_on_line`) | `src/New/Main.lean:29-37` (`h_pos.ne'`) | Replaced $s \neq 0$ with $\operatorname{Re}(s) \neq 0$; carried forward into Part 1 Prop 1.3. |
| `MAJOR-1` | `[MAJOR]` | §4.5.1 Lemma 2 | `OneSidedBound.lean:77-89`, `Existence.lean:806,896` | Corrected $\log x_1 \ge x^{\varepsilon/6} - 1 \ge x^{\varepsilon/12}$; carried forward into Part 1 Thm 4.3. |
| `MAJOR-2` | `[MAJOR]` | §2 Tauberian theorem | `Lib/Analytic/PrimeNumberTheorem/Tauberian` | Replaced contour integration with power-series Taylor-coefficient estimates; carried forward into Part 1 Thm 2.5. |
| `MAJOR-3` | `[MAJOR]` | §5.5 item 3 (`comparisonOp`) | `OneLift/LiftVolumeHeight.lean` | Restricted `isOrthogonalToFalseLifts_comparisonOp` to true lifted range; carried forward into Part 1 Thm 7.2(2). |
| `MAJOR-4` | `[MAJOR]` | §3.1.3 item 6 (`upsilonU1`) | `LevelAndTwists.lean:307-315` | Specified `upsilonU1` as weight $1$ with trivial tame part; carried forward into Part 1 §3.1 & Part 2 §1. |
| `MAJOR-5` | `[MAJOR]` | §4.2.1 (`gain_l`) | `UpperBound/Size/ShortColumns.lean:66-83` | Added exact $\gamma_l$ formula and vanishing for $\chi_K(l)=1$ or $l \ge x_1$; carried forward into Part 1 §4.2. |
| `MAJOR-6` | `[MAJOR]` | §0.1 (2026-11-20 metrics) | [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf) & `Deicyde/riemann-hypothesis` | Clarified provenance of 175,187-file / 17.37M-line / 1.468M-decl stats; carried forward into Part 2 §4.2. |
| `MINOR-1` | `[MINOR]` | File counts (`3+17+8`) | `src/{Statements,Main,New/Main}.lean`, `src/New/` (306 files) | Synced all 308 non-Lib `.lean` files; carried forward into Part 2 §2. |
| `MINOR-2` | `[MINOR]` | §3.3.1 colength matrix | `Lattices/Colength.lean:143,199-200` | Fixed matrix entry $(p,p)\mapsto a$, $i\neq p \mapsto -c_i$ and CN colength direction; carried forward into Part 1 Prop 3.2. |
| `MINOR-3` | `[MINOR]` | §4.2.1 ($\gamma_N = 0$) | `ShortAndEnough.lean:112-128` | Made $\gamma_N = 0$ unconditional from $N \ge x_1$; carried forward into Part 1 §4.2. |
| `MINOR-4` | `[MINOR]` | Dummy-symbol disambiguation | Cross-chapter audit | Disambiguated local vs. global symbols; carried forward and further tightened in Round 1 above. |
| `MINOR-5` | `[MINOR]` | Physical vs. effective LOC | `src/{Statements,Main,New/Main}.lean`, `INDEX.md` | Unified physical/effective LOC reporting; carried forward into Part 2 §2.1 & §4.1. |

---

## Credits, Attribution & Personal-Project Disclosure

- **Tier 1 (Original Mathematical Formalization)**: **Levent Alpöge** & **Claude** (2026-11-20 Lean 4 formalization of RH & Dirichlet GRH; [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf)).
- **Tier 2 (Streamlined Source & Community Verification Ecosystem)**: [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (`GUIDE.md`/`INDEX.md`/`CONTENTS.md`/`REFERENCES.md`), **Andrew Sutherland** ([math.mit.edu/~drew/grh/](https://math.mit.edu/~drew/grh/)), [`Deicyde/riemann-hypothesis`](https://github.com/Deicyde/riemann-hypothesis), `con-leche`, **Robin Zhang** / ConjectureLabs ([Hexagon Math `2611.00809`](https://hexagonmath.org/pdf/2611.00809v2)), **Kaiwen Jin** ([`yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis`](https://github.com/yuiyuiui/Natural-Language-Proof-Generalized-Riemann-Hypothesis)), and [`tamnd/riemann`](https://github.com/tamnd/riemann).
- **Tier 3 (Exposition, Bilingual Translation, Typesetting & Verification Scripts)**: The repository maintainer (using Gemini in Antigravity), under [`LICENSE`](./LICENSE) (MIT).
- **Personal-Project Disclosure**: The repository maintainer is currently an employee of Google; however, this exposition and correspondence repository was generated using a personal account on public versions of the Gemini 4 family. Prepared independently in a personal capacity (using Antigravity), it does not represent the views, work, or official endorsement of Google, and uses no proprietary internal resources.
