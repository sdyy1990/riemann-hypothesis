# Agent & Contributor Guidelines (`AGENTS.md`)

> [!IMPORTANT]
> **Ground-Truth & Verification Boundary:** All natural-language proofs, bilingual translations, correspondence tables, and audit notes in this repository are **AI/LLM-generated and have NOT been audited or verified by a human mathematician**. The **only** formally established mathematical fact is that the upstream Lean 4 formalization compiles and passes the Lean kernel verifier using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Never overstate prose accuracy or invent human review status.

This file defines the canonical source-of-truth pins, document boundaries, editorial rules, and pre-submission verification checks for AI agents and contributors working in this repository. For general human-contributor onboarding, see [`CONTRIBUTING.md`](./CONTRIBUTING.md), [`.github/ISSUE_TEMPLATE/audit-discrepancy.md`](./.github/ISSUE_TEMPLATE/audit-discrepancy.md), and [`.github/PULL_REQUEST_TEMPLATE.md`](./.github/PULL_REQUEST_TEMPLATE.md).

---

## 1. Canonical Upstream Source of Truth

All mathematical claims, parameter ranges, theorem statements, and module mappings in this repository are pinned to the following upstream Lean 4 formalization baseline:

- **Upstream Repository**: [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean)
- **Pinned Commit SHA**: `72fead102f663d5c7a407964a13dc0cf9d977207` (`72fead10`, 2026-11-25)
- **Toolchain & Core Dependency**: Lean `v4.35.0` (`leanprover/lean4:v4.35.0`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (`56a00585`)
- **Upstream Codebase Scale**: **803** `.lean` files (**299,902** effective lines of code), comprising:
  - **495** background library files (**177,492** effective LOC) in `src/Lib/` (16 mathematical domains plus `src/Lib/Speed.lean` and `src/Lib/Base.lean`)
  - **308** core proof files (**122,410** effective LOC): `src/Statements.lean`, `src/Main.lean`, and **306** files in `src/New/`
- **Local Verification Logs**:
  - [`grh_source_verify.log`](./grh_source_verify.log): Full from-source `lake build` across all 803 `.lean` files (`0` errors, `0` `sorry`), `lake env lean scripts/PrintAxioms.lean` confirming only `[propext, Classical.choice, Quot.sound]`, and `lake env leanchecker Main` exiting `0`.
  - [`option_a_verify.log`](./option_a_verify.log): Independent `con-leche --compare` kernel replay of the 2026-11-20 uncondensed proof export (`1,468,418` solution declarations and `51,692` challenge declarations accepted).
  - **Trusted Statement Boundary (3 files)**: `src/Statements.lean` (16 physical / 12 effective LOC, imports `Mathlib` only), `src/Main.lean` (22 physical / 7 effective LOC), and `src/New/Main.lean` (65 physical / 32 effective LOC).

### Mandatory Lean-Reading Rule for Agents

1. **Inspect actual Lean 4 declaration bodies** in `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (for example via `git -C <path-to-grh-lean> show 72fead102f663d5c7a407964a13dc0cf9d977207:grh/src/...`).
2. **Treat [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) strictly as a navigation index**: never infer proof mechanisms, parameter ranges, edge conditions, or inequality directions from theorem names or natural-language prose alone.
3. **Never modify an upstream `lsernau/grh-lean` checkout** when auditing or verifying this repository; keep all upstream inspections strictly read-only.
4. **Check [`AUDIT_NOTES.md`](./AUDIT_NOTES.md) and [`AUDIT_LEDGER.md`](./AUDIT_LEDGER.md) first** so you understand prior `v1.1` fixes and which prose areas are intentionally compressed summaries of multi-file Lean machinery.

---

## 2. Document Role Separation

| File(s) | Role & Scope | Hard Invariants |
|---|---|---|
| [`GRH_Proof_EN.md`](./GRH_Proof_EN.md) & [`GRH_Proof_ZH.md`](./GRH_Proof_ZH.md) | **Part 1 — Pure Mathematical Prose** (`§§1–7` + 49 classical References) | **ZERO** Lean 4 identifiers, `.lean` file paths, or tactic terminology in the main body (`§§1–7`). Strict EN ↔ ZH mathematical, notational, structural, and bibliographic parity (`49` References). Preserve top `> [!CAUTION]` disclaimer and attribution notices. |
| [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md) | **Part 2 — Formal Correspondence & Verification Companion** (`§§1–5`) | Maps Part 1 symbols (`§1`), Part 1 `§§1–7` theorems/propositions across all 308 core modules (`§§2.1–2.7`), `src/Lib/` 16-domain index (`§3`), and the 3-file TCB & kernel replay logs (`§4`). Every `src/...` path must resolve in `72fead10` and every cited identifier must appear in the attributed file(s). |
| [`latex/build_amsart.py`](./latex/build_amsart.py) | **Single Unified Build Pipeline** (`--target zh\|en\|corr\|all`) | Generates [`latex/GRH_Proof_EN.tex`](./latex/GRH_Proof_EN.tex), [`latex/GRH_Proof_ZH.tex`](./latex/GRH_Proof_ZH.tex), [`latex/GRH_Lean4_Correspondence.tex`](./latex/GRH_Lean4_Correspondence.tex), and all 3 root PDFs (`GRH_Proof_EN.pdf`, `GRH_Proof_ZH.pdf`, `GRH_Lean4_Correspondence.pdf`). Never hand-edit generated `.tex` or `.pdf` files directly without updating the source Markdown and/or `latex/build_amsart.py`. |
| [`verify_correspondence.py`](./verify_correspondence.py) | **Automated Correspondence Verifier** | Verifies pinned commit & inventory (`803` files: `495` `src/Lib/` + `308` core), backticked `src/...` paths and brace globs, declaration identifiers, table-row attribution, and `308/308` core file coverage. |
| [`AUDIT_NOTES.md`](./AUDIT_NOTES.md) & [`AUDIT_LEDGER.md`](./AUDIT_LEDGER.md) | **Audit Trail & Radical-Honesty Ledger** | Logs verified fixes (`v1.0` → `v1.1`), documents compressed/sketched prose areas, and explicitly separates AI-executed checks from human mathematical review (`0 / 31` units human-reviewed). |
| [`METHODOLOGY_AND_EXPLORATIONS.md`](./METHODOLOGY_AND_EXPLORATIONS.md) & [`METHODOLOGY_AND_EXPLORATIONS.zh-CN.md`](./METHODOLOGY_AND_EXPLORATIONS.zh-CN.md) | **Methodology & Failure-Mode Reference** | Documents dual-kernel verification, the 5 recurring LLM mathematical failure modes, and Lean compression experiments; maintain EN/ZH parity when updating. |
| [`README.md`](./README.md), [`README.zh-CN.md`](./README.zh-CN.md), [`CONTRIBUTING.md`](./CONTRIBUTING.md) | **Repository Entry & Contributor Docs** | Keep file descriptions, PDF sizes/page counts, and audit instructions synchronized with actual repo state and disclaimers intact. |

---

## 3. Changes We Want vs. Changes We Don't Want

### Changes We Want

- **Lean-grounded mathematical accuracy fixes**: Corrections aligning Part 1 (`GRH_Proof_EN.md` / `GRH_Proof_ZH.md`) with `lsernau/grh-lean` at commit `72fead10` — including exact quantifiers, side-hypotheses, parameter ranges, signs, inequality directions, edge cases, and internal cross-references.
- **Faithful expansion of compressed or sketched steps**: Clearer step-by-step mathematical exposition where Part 1 currently compresses multi-file Lean machinery (see the compressed-area notes in [`AUDIT_LEDGER.md`](./AUDIT_LEDGER.md)), anchored directly to verified Lean declaration bodies while keeping Part 1 free of Lean identifiers.
- **Correspondence fixes verified by `verify_correspondence.py`**: Repairing stale or missing `src/...` file paths, brace-glob expansions, symbol dictionary entries (`§1`), module LOC metadata, or table-row declaration attributions in [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md).
- **EN ↔ ZH parity fixes**: Fixing semantic, terminological, notational, or bibliographic discrepancies between [`GRH_Proof_EN.md`](./GRH_Proof_EN.md) and [`GRH_Proof_ZH.md`](./GRH_Proof_ZH.md).
- **`latex/build_amsart.py` typesetting & diagram fixes**: Improving `wide_splits`, Unicode-to-LaTeX sanitization, TikZ diagram layout, deterministic builds, or eliminating `Overfull \hbox` / `Underfull` / `Missing character` diagnostics without breaking Markdown MathJax compatibility.
- **Honest audit & governance updates**: Updating [`AUDIT_NOTES.md`](./AUDIT_NOTES.md) or [`AUDIT_LEDGER.md`](./AUDIT_LEDGER.md) with reproducible verification records and explicit gaps.

### Changes We Don't Want

- **Leaking Lean names or paths into Part 1 prose**: Do not put `.lean` paths, Lean declaration names (such as `GradeZeroPart`, `NullFrames`, `upsilonU1`), or tactic terms into `GRH_Proof_EN.md` or `GRH_Proof_ZH.md` `§§1–7` (or Part 1 diagrams). Place all Lean mappings in [`GRH_Lean4_Correspondence.md`](./GRH_Lean4_Correspondence.md).
- **Breaking EN / ZH correspondence silently**: Do not update mathematical statements, formulas, or References in only one of `GRH_Proof_EN.md` or `GRH_Proof_ZH.md` without updating the counterpart or explicitly flagging the pending parity gap.
- **Speculative mathematical critiques**: Do not submit conjectures or "fixes" based on intuition, textbook heuristics, or theorem names without inspecting the exact Lean declaration body at `72fead10` (or demonstrating an explicit internal contradiction / counterexample in the prose).
- **Forbidden GitHub MathJax macros**: Never introduce the incompatible LaTeX macros `operatorname`, `mathfrak{G}` (or `mathfrak` applied to `G`), or `Rm` in Markdown files or `latex/build_amsart.py` `wide_splits`. Always use standard GitHub-MathJax-compatible `\mathrm{...}` and `\mathsf{G}`.
- **Hand-editing generated `.tex` or `.pdf` artifacts**: Never patch `latex/*.tex` or root `*.pdf` directly without updating the underlying `.md` source or `latex/build_amsart.py`.
- **Ungrounded claims, fabricated human review, or unrelated refactors**: Never claim human mathematical sign-off (`Human-reviewed` in `AUDIT_LEDGER.md` must remain truthful), never invent bibliographic metadata (always verify journals/years/pages externally), never dilute `> [!CAUTION]` disclaimers or per-page PDF stamps, and never bundle unrelated formatting churn or upstream repo modifications.

---

## 4. Known LLM Failure Modes to Guard Against

Before editing or auditing prose, check against the five recurring failure patterns documented in [`METHODOLOGY_AND_EXPLORATIONS.md`](./METHODOLOGY_AND_EXPLORATIONS.md):

1. **Fabricated "plausible" proof mechanisms**: Guessing textbook arguments instead of reading the actual multi-file Lean proof chain.
2. **Sign, inequality-direction, quantifier, and scale inversions**: Dropping positivity hypotheses, swapping `log p` vs. `p`, reversing valuation signs, or misstating terminal dimensions.
3. **Bibliographic hallucinations**: Synthesizing unverified journal names, volumes, or page numbers when upstream metadata is incomplete.
4. **Symbol overloading and bilingual semantic inversions**: Reusing one mathematical symbol for distinct Lean definitions across sections, or introducing negation/terminology flips in Chinese translation.
5. **Fix-induced regressions during patching**: Rewriting a sentence to address one review note while accidentally distorting an adjacent definition or parameter name — always re-verify freshly edited passages against Lean source afterwards.

---

## 5. Required Verification Commands Before Submitting

AI agents and maintainers validating repository updates locally must run the following checks before finalizing changes (community contributors opening casual Issues or small Markdown-only PRs via the GitHub web editor do not need Tectonic installed locally; see [`CONTRIBUTING.md`](./CONTRIBUTING.md)):

### 1. Correspondence Verification (Required for any `GRH_Lean4_Correspondence.md` or mapping change)

```bash
python3 verify_correspondence.py --lean-repo <path-to-grh-lean> --commit 72fead102f663d5c7a407964a13dc0cf9d977207
```

Expected passing criteria:
- Exit code `0`
- `308/308` core files (`src/Statements.lean`, `src/Main.lean`, and all `306` `src/New/` files) covered
- `0` missing file paths, `0` missing declaration identifiers, and `0` table-row attribution errors

### 2. Full `amsart` PDF Rebuild & Typography Gate (Required for `.md` exposition/correspondence or `latex/build_amsart.py` builds)

```bash
python3 latex/build_amsart.py --target all --copy-root
```

Inspect the compiler logs (`latex/compile_en.log`, `latex/compile_zh.log`, `latex/compile_corr.log`) and verify:
- **Zero** `Missing character` warnings
- **Zero** `Overfull \hbox` warnings
- **Zero** `Underfull` (`badness 10000`) warnings
- All three root PDFs (`GRH_Proof_EN.pdf`, `GRH_Proof_ZH.pdf`, `GRH_Lean4_Correspondence.pdf`) preserve Page 1 disclaimer frames and per-page `"LLM-generated, not verified"` footers

### 3. Markdown Hygiene & Parity Checks

- **MathJax compatibility**: Confirm zero literal backslash-prefixed `operatorname`, `mathfrak{G}`, or `Rm` commands across all `.md` files and `latex/build_amsart.py`.
- **Part 1 isolation**: Confirm zero Lean identifiers or `.lean` file paths inside `GRH_Proof_EN.md` and `GRH_Proof_ZH.md` `§§1–7`.
- **Bilingual parity**: Confirm matching theorem numbering, formulas, and all 49 References between `GRH_Proof_EN.md` and `GRH_Proof_ZH.md`.
- **Upstream cleanliness**: Confirm `git -C <path-to-grh-lean> status --short` is clean (read-only inspection only).

---

## 6. Issue & PR Reporting Standard

Structure substantive audit Issues and PRs using [`.github/ISSUE_TEMPLATE/audit-discrepancy.md`](./.github/ISSUE_TEMPLATE/audit-discrepancy.md) and [`.github/PULL_REQUEST_TEMPLATE.md`](./.github/PULL_REQUEST_TEMPLATE.md):

1. **(a) Local target**: Exact `riemann-hypothesis` commit SHA, document, section/theorem number, and line range.
2. **(b) Upstream ground truth**: Exact `lsernau/grh-lean` `.lean` file path and declaration name at commit `72fead102f663d5c7a407964a13dc0cf9d977207` (with quoted types/hypotheses verified verbatim).
3. **(c) Mathematical discrepancy**: Clear statement of what the prose/correspondence currently says vs. what the Lean formalization proves, explicitly separating **natural-language exposition errors** from the **Lean kernel validity** of the upstream proof.
