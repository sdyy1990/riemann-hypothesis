## Summary

- **Affected file(s) & section/theorem**: (e.g., `GRH_Proof_EN.md` §5.1 / Proposition 5.2, `GRH_Lean4_Correspondence.md` §2.7)
- **Commit SHA / version reviewed**: (e.g., `8a9250a`)
- **Upstream `lsernau/grh-lean` reference**: (exact file path & declaration name, e.g., `src/New/...`)

### What discrepancy was found and how does this PR fix it?

<!-- Brief explanation comparing the prose/correspondence against the verified Lean 4 formalization. -->

## Checklist

- [ ] Changes are grounded in `lsernau/grh-lean` (exact file/declaration cited above)
- [ ] Part 1 (`GRH_Proof_EN.md` / `GRH_Proof_ZH.md` §§1–7) stays pure natural-language math with zero Lean identifiers
- [ ] GitHub MathJax syntax uses `\mathrm{...}` and `\mathsf{G}` (no MathJax-breaking macros such as `operatorname`, `mathfrak{G}`, or `Rm`)
- [ ] Markdown-only PR is fine — no need to rebuild PDFs (the maintainer will regenerate `latex/*.tex` and `*.pdf` after merge)
