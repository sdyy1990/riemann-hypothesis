#!/usr/bin/env python3
"""
Unified Markdown-to-amsart LaTeX/PDF compiler for the GRH repository.

Supports --target zh|en|corr|all:
  - zh:   GRH_Proof_ZH.md            -> latex/GRH_Proof_ZH.tex & .pdf
  - en:   GRH_Proof_EN.md            -> latex/GRH_Proof_EN.tex & .pdf
  - corr: GRH_Lean4_Correspondence.md -> latex/GRH_Lean4_Correspondence.tex & .pdf
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
LATEX_DIR = REPO_ROOT / "latex"

UPSTREAM_REPO = "lsernau/grh-lean"
UPSTREAM_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"
UPSTREAM_COMMIT_SHORT = "72fead10"
UPSTREAM_COMMIT_DATE = "2026-11-25"
DEFAULT_SOURCE_DATE_EPOCH = "1795564800"  # 2026-11-25T00:00:00Z

# ---------------------------------------------------------------------------
# Unicode -> LaTeX mapping (0 Missing character warnings)
# ---------------------------------------------------------------------------

UNICODE_MATH_MAP: Dict[str, str] = {
    # Greek lower
    "α": r"\alpha",
    "β": r"\beta",
    "γ": r"\gamma",
    "δ": r"\delta",
    "ε": r"\varepsilon",
    "ζ": r"\zeta",
    "η": r"\eta",
    "θ": r"\theta",
    "ϑ": r"\vartheta",
    "ι": r"\iota",
    "κ": r"\kappa",
    "λ": r"\lambda",
    "μ": r"\mu",
    "ν": r"\nu",
    "ξ": r"\xi",
    "π": r"\pi",
    "ρ": r"\rho",
    "ϱ": r"\varrho",
    "σ": r"\sigma",
    "τ": r"\tau",
    "υ": r"\upsilon",
    "φ": r"\varphi",
    "χ": r"\chi",
    "ψ": r"\psi",
    "ω": r"\omega",
    # Greek upper
    "Γ": r"\Gamma",
    "Δ": r"\Delta",
    "Θ": r"\Theta",
    "Λ": r"\Lambda",
    "Ξ": r"\Xi",
    "Π": r"\Pi",
    "Σ": r"\Sigma",
    "Υ": r"\Upsilon",
    "Φ": r"\Phi",
    "Ψ": r"\Psi",
    "Ω": r"\Omega",
    # Script / Blackboard / Fraktur / Sans / Cyrillic
    "ℓ": r"\ell",
    "ℂ": r"\mathbb{C}",
    "ℕ": r"\mathbb{N}",
    "ℚ": r"\mathbb{Q}",
    "ℝ": r"\mathbb{R}",
    "ℤ": r"\mathbb{Z}",
    "𝖥": r"\mathsf{F}",
    "𝖦": r"\mathsf{G}",
    "𝔞": r"\mathfrak{a}",
    "𝔭": r"\mathfrak{p}",
    "Ш": r"{\Sha}",
    # Operators, relations, logic, arrows, musical
    "≤": r"\le",
    "≥": r"\ge",
    "≠": r"\ne",
    "→": r"\to",
    "←": r"\leftarrow",
    "↦": r"\mapsto",
    "∘": r"\circ",
    "∣": r"\mid",
    "⊥": r"\bot",
    "⊤": r"\top",
    "∞": r"\infty",
    "×": r"\times",
    "⊕": r"\oplus",
    "∈": r"\in",
    "∉": r"\notin",
    "⊂": r"\subset",
    "⊆": r"\subseteq",
    "∩": r"\cap",
    "∪": r"\cup",
    "∀": r"\forall",
    "∃": r"\exists",
    "¬": r"\neg",
    "∧": r"\wedge",
    "∨": r"\vee",
    "≡": r"\equiv",
    "∼": r"\sim",
    "≈": r"\approx",
    "≃": r"\simeq",
    "≅": r"\cong",
    "−": r"-",
    "∏": r"\prod",
    "∑": r"\sum",
    "♭": r"\flat",
    "□": r"\square",
    "■": r"\blacksquare",
    "∎": r"\blacksquare",
    "°": r"^\circ",
}

SUBSCRIPT_MAP: Dict[str, str] = {
    "₀": "0",
    "₁": "1",
    "₂": "2",
    "₃": "3",
    "₄": "4",
    "₅": "5",
    "₆": "6",
    "₇": "7",
    "₈": "8",
    "₉": "9",
    "ₐ": "a",
    "ₑ": "e",
    "ᵢ": "i",
    "ⱼ": "j",
    "ₖ": "k",
    "ₗ": "l",
    "ₘ": "m",
    "ₙ": "n",
    "ₒ": "o",
    "ₚ": "p",
    "ᵣ": "r",
    "ₛ": "s",
    "ₜ": "t",
    "ₓ": "x",
    "₊": "+",
    "₋": "-",
}

SUPERSCRIPT_MAP: Dict[str, str] = {
    "⁰": "0",
    "¹": "1",
    "²": "2",
    "³": "3",
    "⁴": "4",
    "⁵": "5",
    "⁶": "6",
    "⁷": "7",
    "⁸": "8",
    "⁹": "9",
    "⁻": "-",
    "⁺": "+",
}


def sanitize_math(math_str: str) -> str:
    """Clean math mode content (Cyrillic Ш, combining diacritics, stray Unicode)."""
    math_str = math_str.replace(r"\text{Ш}", r"{\Sha}").replace(r"\textrm{Ш}", r"{\Sha}")
    out: List[str] = []
    i = 0
    n = len(math_str)
    while i < n:
        ch = math_str[i]
        if i + 1 < n and math_str[i + 1] == "\u0304":
            out.append(rf"\bar{{{ch}}}")
            i += 2
            continue
        if ch == "Ū":
            out.append(r"\bar{U}")
            i += 1
        elif ch == "Ỹ":
            out.append(r"\tilde{Y}")
            i += 1
        elif ch in UNICODE_MATH_MAP:
            out.append(UNICODE_MATH_MAP[ch] + " ")
            i += 1
        elif ch in SUBSCRIPT_MAP:
            grp = []
            while i < n and math_str[i] in SUBSCRIPT_MAP:
                grp.append(SUBSCRIPT_MAP[math_str[i]])
                i += 1
            out.append("_{" + "".join(grp) + "}")
        elif ch in SUPERSCRIPT_MAP:
            grp = []
            while i < n and math_str[i] in SUPERSCRIPT_MAP:
                grp.append(SUPERSCRIPT_MAP[math_str[i]])
                i += 1
            out.append("^{" + "".join(grp) + "}")
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def allow_long_inline_math_breaks(math_tex: str) -> str:
    """In very long inline math spans (>=50 chars), allow line breaks after top-level commas."""
    if len(math_tex) < 50:
        return math_tex
    out: List[str] = []
    depth = 0
    i = 0
    n = len(math_tex)
    while i < n:
        ch = math_tex[i]
        if ch == "\\" and i + 1 < n:
            out.append(ch)
            out.append(math_tex[i + 1])
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}" and depth > 0:
            depth -= 1
        out.append(ch)
        if ch == "," and depth == 0 and i + 1 < n and not math_tex[i + 1 :].startswith(r"\allowbreak"):
            out.append(r"\allowbreak ")
        i += 1
    return "".join(out)


def sanitize_display_math(math_str: str) -> str:
    """Clean display math and split known wide single-line equations cleanly across 2 lines."""
    s = sanitize_math(math_str).strip()
    if r"\begin{aligned}" in s or r"\begin{cases}" in s or r"\begin{multline" in s or "\\\\" in s:
        return s

    wide_splits = [
        (
            r"\int_1^y \frac{\mathcal{E}_q(t)}{t^2}\,dt - c_q = \int_1^y \left(\sum_{n=0}^{\lfloor t \rfloor}\lambda(n)\right)\frac{dt}{t^2} - \frac{\log y}{\varphi(q)} - c_q = S_0(y) - S_1(y) - \frac{\log y}{\varphi(q)} - c_q = R_q(y).",
            r"\int_1^y \frac{\mathcal{E}_q(t)}{t^2}\,dt - c_q &= \int_1^y \left(\sum_{n=0}^{\lfloor t \rfloor}\lambda(n)\right)\frac{dt}{t^2} - \frac{\log y}{\varphi(q)} - c_q \\ &= S_0(y) - S_1(y) - \frac{\log y}{\varphi(q)} - c_q = R_q(y).",
        ),
        (
            r"C_0(P) := C_{\mathrm{vac}}(P) + (2d + 6) + q_0 + \left|\gamma - \mathrm{Re}\frac{L'}{L}(1, \chi_K)\right| + \sum_{w \in \mu_{q_0}^*} \left|\log |\mathrm{Cyc}_{q_0}'(w)|\right|,",
            r"C_0(P) &:= C_{\mathrm{vac}}(P) + (2d + 6) + q_0 \\ &\qquad + \left|\gamma - \mathrm{Re}\frac{L'}{L}(1, \chi_K)\right| + \sum_{w \in \mu_{q_0}^*} \left|\log |\mathrm{Cyc}_{q_0}'(w)|\right|,",
        ),
        (
            r"R_{q_0}(x) \le \frac{\varphi(q_0)\log^6 b}{m} + |R_{q_0}(x_1)| + \log b\cdot|R_1(x_1)| \le \frac{\varphi(q_0)(2x^\delta)^6}{x^{1/2}} + x^{-2} + 2x^\delta\cdot x^{-2} \le C\,x^{-1/2 + 6\delta},",
            r"R_{q_0}(x) &\le \frac{\varphi(q_0)\log^6 b}{m} + |R_{q_0}(x_1)| + \log b\cdot|R_1(x_1)| \\ &\le \frac{\varphi(q_0)(2x^\delta)^6}{x^{1/2}} + x^{-2} + 2x^\delta\cdot x^{-2} \le C\,x^{-1/2 + 6\delta},",
        ),
        (
            r"R_{q_0}(y) \le R_{q_0}(\lfloor y \rfloor) + \frac{13}{\lfloor y \rfloor}(y - \lfloor y \rfloor) \le C\lfloor y \rfloor^{t_0} + \frac{26}{y} \le 2C y^{t_0} + 26 y^{t_0} = (2C + 26)y^{t_0} \le y^{\delta + t_0} \le y^{-1/2 + \varepsilon}.",
            r"R_{q_0}(y) &\le R_{q_0}(\lfloor y \rfloor) + \frac{13}{\lfloor y \rfloor}(y - \lfloor y \rfloor) \le C\lfloor y \rfloor^{t_0} + \frac{26}{y} \\ &\le 2C y^{t_0} + 26 y^{t_0} = (2C + 26)y^{t_0} \le y^{\delta + t_0} \le y^{-1/2 + \varepsilon}.",
        ),
        (
            r"\mathrm{span}_{\mathbb{C}}\Big\{\varphi \in V_X^{\mathrm{int}} \;\Big|\; \forall s \in \mathsf{G},\; \forall \sigma \in \mathrm{Aut}(\mathbb{C}),\; \|\Theta_1(\mathcal{P}_s\varphi)\|_\sigma^2 \le \exp\big(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L}\big)\Big\} = V_X^{\mathrm{ram}}.",
            r"&\mathrm{span}_{\mathbb{C}}\Big\{\varphi \in V_X^{\mathrm{int}} \;\Big|\; \\ &\qquad \forall s \in \mathsf{G},\; \forall \sigma \in \mathrm{Aut}(\mathbb{C}),\; \|\Theta_1(\mathcal{P}_s\varphi)\|_\sigma^2 \le \exp\big(\mathcal{M} - m\cdot\mathrm{rem} + \mathcal{L}\big)\Big\} = V_X^{\mathrm{ram}}.",
        ),
        (
            r"0 \le V + 2\delta + n'(2x_1^2 b^2 + b) + d_T(b + \mathcal{L} - \mathcal{M}) \le V + 2\delta + 2d_T b + d_T\mathcal{L} - d_T\mathcal{M}.",
            r"0 &\le V + 2\delta + n'(2x_1^2 b^2 + b) + d_T(b + \mathcal{L} - \mathcal{M}) \\ &\le V + 2\delta + 2d_T b + d_T\mathcal{L} - d_T\mathcal{M}.",
        ),
        (
            r"\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv = \left(\frac{1}{s-1} - \frac{1}{s}\right)\left(\frac{s}{\varphi(q)(s-1)} + G_q(s)\right) - \frac{1}{\varphi(q)(s-1)^2} - \frac{c_q}{s-1} = \frac{G_q(s)/s - c_q}{s-1}.",
            r"\int_0^\infty R_q(e^v)e^{(1-s)v}\,dv &= \left(\frac{1}{s-1} - \frac{1}{s}\right)\left(\frac{s}{\varphi(q)(s-1)} + G_q(s)\right) - \frac{1}{\varphi(q)(s-1)^2} - \frac{c_q}{s-1} \\ &= \frac{G_q(s)/s - c_q}{s-1}.",
        ),
        (
            r"\sum_{\tau \in \Phi_a} s_{\mathrm{fin}}(a, \tau) = a\Big(|\Phi_b|\big(R_{q_0}(x) - R_{q_0}(x_1)\big) + |\Phi_a| R_1(x_1)\Big) + a\left(|\Phi_a|(\log x_1 + c_1) + |\Phi_b|\frac{\log x - \log x_1}{\varphi(q_0)}\right).",
            r"\sum_{\tau \in \Phi_a} s_{\mathrm{fin}}(a, \tau) &= a\Big(|\Phi_b|\big(R_{q_0}(x) - R_{q_0}(x_1)\big) + |\Phi_a| R_1(x_1)\Big) \\ &\qquad + a\left(|\Phi_a|(\log x_1 + c_1) + |\Phi_b|\frac{\log x - \log x_1}{\varphi(q_0)}\right).",
        ),
        (
            r"\mathcal{M} := m k \sum_{\sigma \in \Phi} \big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big), \qquad \mathrm{dir} := \sum_{\sigma \in \Phi} \big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big) = \frac{\mathcal{M}}{mk}, \qquad s_{\mathrm{main}} := a\left(\log a - \frac{1}{f}\sum_{\tau \in \Phi}\log\kappa(\tau) + c_1\right),",
            r"\mathcal{M} &:= m k \sum_{\sigma \in \Phi} \big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big), \\ \mathrm{dir} &:= \sum_{\sigma \in \Phi} \big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big) = \frac{\mathcal{M}}{mk}, \\ s_{\mathrm{main}} &:= a\left(\log a - \frac{1}{f}\sum_{\tau \in \Phi}\log\kappa(\tau) + c_1\right),",
        ),
        (
            r"\mathcal{M} := m k \sum_{\sigma \in \Phi} \big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big), \qquad \mathrm{dir} := \sum_{\sigma \in \Phi}\big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big) = \frac{\mathcal{M}}{mk}, \qquad s_{\mathrm{main}} := a\left(\log a - \frac{1}{f}\sum_{\tau \in \Phi}\log\kappa(\tau) + c_1\right),",
            r"\mathcal{M} &:= m k \sum_{\sigma \in \Phi} \big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big), \\ \mathrm{dir} &:= \sum_{\sigma \in \Phi}\big(s_\infty(\kappa(\sigma)) - s_{\mathrm{fin}}(\kappa(\sigma), \sigma)\big) = \frac{\mathcal{M}}{mk}, \\ s_{\mathrm{main}} &:= a\left(\log a - \frac{1}{f}\sum_{\tau \in \Phi}\log\kappa(\tau) + c_1\right),",
        ),
        (
            r"\Theta_\vartheta\big(\mathcal{P}_s^{(0)}\varphi\big)(g) = \Theta_\vartheta\big(|\mathsf{G}|e_0 s\, z\big)(g) = \sum_{t \in \mathsf{G}} |\mathsf{G}|e_0(t)\,(\Theta_\vartheta z)\big(g\cdot\iota_{\mathrm{blk}}(ts)\big) = \sum_{t \in \mathsf{G}} |\mathsf{G}|e_0(t)\,(\widetilde{\Theta}_{\vartheta,\Psi}\varphi)\big(g\cdot\iota_{\mathrm{blk}}(ts)\big),",
            r"\Theta_\vartheta\big(\mathcal{P}_s^{(0)}\varphi\big)(g) &= \Theta_\vartheta\big(|\mathsf{G}|e_0 s\, z\big)(g) = \sum_{t \in \mathsf{G}} |\mathsf{G}|e_0(t)\,(\Theta_\vartheta z)\big(g\cdot\iota_{\mathrm{blk}}(ts)\big) \\ &= \sum_{t \in \mathsf{G}} |\mathsf{G}|e_0(t)\,(\widetilde{\Theta}_{\vartheta,\Psi}\varphi)\big(g\cdot\iota_{\mathrm{blk}}(ts)\big),",
        ),
    ]
    for pat, rep in wide_splits:
        if s == pat:
            return "\\begin{aligned}\n" + rep + "\n\\end{aligned}"
    return s


def format_code_span(code: str) -> str:
    """
    Convert an inline backtick code span to \\leancode{...} with:
    - safe LaTeX escaping,
    - smart line-break points (\\penalty50\\hspace{0pt}) after /, _, ., :, (, [, {, comma, -,
    - CamelCase soft breaks for long identifiers,
    - full Unicode math/subscript/superscript/accent mapping (0 Missing character).
    """
    if code == "":
        return ""

    placeholders: List[str] = []

    def _replace_bigop(m: re.Match) -> str:
        op = r"\prod" if m.group(1) == "∏" else r"\sum"
        inner = sanitize_math(m.group(2))
        tok = f"@@CODEPH{len(placeholders)}@@"
        placeholders.append(f"${op}_{{{inner}}}$")
        return tok

    code = re.sub(r"([∏∑])_\{([^}]+)\}", _replace_bigop, code)

    out: List[str] = []
    i = 0
    n = len(code)
    while i < n:
        if code.startswith("@@CODEPH", i):
            end = code.find("@@", i + 8)
            if end != -1:
                idx = int(code[i + 8 : end])
                out.append(placeholders[idx])
                i = end + 2
                continue

        ch = code[i]
        # Combining macron (e.g. H̄, R̄)
        if i + 1 < n and code[i + 1] == "\u0304":
            out.append(rf"\={{{ch}}}")
            i += 2
            continue
        if ch == "Ū":
            out.append(r"\={U}")
            i += 1
            continue
        if ch == "Ỹ":
            out.append(r"\~{Y}")
            i += 1
            continue

        if ch in SUBSCRIPT_MAP:
            grp = []
            while i < n and code[i] in SUBSCRIPT_MAP:
                grp.append(SUBSCRIPT_MAP[code[i]])
                i += 1
            out.append(r"\textsubscript{" + "".join(grp) + "}")
            continue

        if ch in SUPERSCRIPT_MAP:
            grp = []
            while i < n and code[i] in SUPERSCRIPT_MAP:
                grp.append(SUPERSCRIPT_MAP[code[i]])
                i += 1
            out.append(r"\textsuperscript{" + "".join(grp) + "}")
            continue

        if ch in UNICODE_MATH_MAP:
            out.append("$" + UNICODE_MATH_MAP[ch] + "$")
            i += 1
            continue

        if ch == "\\":
            out.append(r"\textbackslash{}")
        elif ch == "{":
            out.append(r"\{\penalty50\hspace{0pt}")
        elif ch == "}":
            out.append(r"\}")
        elif ch == "(":
            out.append(r"(\penalty50\hspace{0pt}")
        elif ch == "[":
            out.append(r"[\penalty50\hspace{0pt}")
        elif ch == "_":
            out.append(r"\_\penalty50\hspace{0pt}")
        elif ch == "$":
            out.append(r"\$")
        elif ch == "&":
            out.append(r"\&")
        elif ch == "%":
            out.append(r"\%")
        elif ch == "#":
            out.append(r"\#")
        elif ch == "~":
            out.append(r"\textasciitilde{}")
        elif ch == "^":
            out.append(r"\textasciicircum{}")
        elif ch == "<":
            out.append(r"\textless{}")
        elif ch == ">":
            out.append(r"\textgreater{}")
        elif ch == "/":
            out.append(r"/\penalty50\hspace{0pt}")
        elif ch == ".":
            out.append(r".\penalty50\hspace{0pt}")
        elif ch == ":":
            out.append(r":\penalty50\hspace{0pt}")
        elif ch == ",":
            out.append(r",\penalty50\hspace{0pt}")
        elif ch == "-":
            out.append(r"-\penalty50\hspace{0pt}")
        else:
            if ch.isupper() and i > 0 and code[i - 1].islower():
                l_idx = i - 1
                while l_idx >= 0 and code[l_idx].isalnum():
                    l_idx -= 1
                r_idx = i
                while r_idx < n and code[r_idx].isalnum():
                    r_idx += 1
                if (r_idx - l_idx - 1) >= 8 and (i - l_idx - 1) >= 2 and (r_idx - i) >= 3:
                    out.append(r"\penalty80\hspace{0pt}")
            out.append(ch)
        i += 1

    return r"\leancode{" + "".join(out) + "}"


def escape_prose(text: str) -> str:
    """Escape LaTeX specials and map any stray Unicode in plain prose."""
    out: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if i + 1 < n and text[i + 1] == "\u0304":
            out.append(rf"\={{{ch}}}")
            i += 2
            continue
        if ch == "Ū":
            out.append(r"\={U}")
            i += 1
            continue
        if ch == "Ỹ":
            out.append(r"\~{Y}")
            i += 1
            continue
        if ch in SUBSCRIPT_MAP:
            grp = []
            while i < n and text[i] in SUBSCRIPT_MAP:
                grp.append(SUBSCRIPT_MAP[text[i]])
                i += 1
            out.append(r"\textsubscript{" + "".join(grp) + "}")
            continue
        if ch in SUPERSCRIPT_MAP:
            grp = []
            while i < n and text[i] in SUPERSCRIPT_MAP:
                grp.append(SUPERSCRIPT_MAP[text[i]])
                i += 1
            out.append(r"\textsuperscript{" + "".join(grp) + "}")
            continue
        if ch in UNICODE_MATH_MAP:
            out.append("$" + UNICODE_MATH_MAP[ch] + "$")
            i += 1
            continue

        if ch == "\\":
            out.append(r"\textbackslash{}")
        elif ch == "{":
            out.append(r"\{")
        elif ch == "}":
            out.append(r"\}")
        elif ch == "_":
            out.append(r"\_")
        elif ch == "$":
            out.append(r"\$")
        elif ch == "&":
            out.append(r"\&")
        elif ch == "%":
            out.append(r"\%")
        elif ch == "#":
            out.append(r"\#")
        elif ch == "~":
            out.append(r"\textasciitilde{}")
        elif ch == "^":
            out.append(r"\textasciicircum{}")
        elif ch == "<":
            out.append(r"\textless{}")
        elif ch == ">":
            out.append(r"\textgreater{}")
        elif ch == "§":
            out.append(r"\S{}")
        elif ch == "½":
            out.append(r"\textonehalf{}")
        elif ch == "–":
            out.append(r"--\penalty50\hspace{0pt}")
        elif ch == "—":
            out.append(r"---\penalty50\hspace{0pt}")
        elif ch == "/" and i > 0 and i + 1 < n and text[i - 1].isalnum() and text[i + 1].isalnum():
            out.append(r"/\penalty50\hspace{0pt}")
        else:
            out.append(ch)
        i += 1
    res = "".join(out)
    res = re.sub(r'"([^"\n]+?)"', r"``\1''", res)
    return res


def convert_inline(text: str) -> str:
    """
    Convert inline Markdown (`code`, $math$, [label](url), **bold**, *italic*)
    to LaTeX without ever letting code/math specials collide with formatting.
    """
    tokens: List[str] = []

    def add_tok(latex_val: str) -> str:
        idx = len(tokens)
        tokens.append(latex_val)
        return f"\x00TOK{idx}\x00"

    buf: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "`":
            j = text.find("`", i + 1)
            if j != -1:
                buf.append(add_tok(format_code_span(text[i + 1 : j])))
                i = j + 1
                continue
        if ch == "\\" and i + 1 < n and text[i + 1] == "$":
            buf.append(add_tok(r"\$"))
            i += 2
            continue
        if ch == "$":
            if i + 1 < n and text[i + 1] == "$":
                j = text.find("$$", i + 2)
                if j != -1:
                    buf.append(add_tok(r"\[" + sanitize_math(text[i + 2 : j]) + r"\]"))
                    i = j + 2
                    continue
            else:
                j = i + 1
                while j < n:
                    if text[j] == "\\" and j + 1 < n:
                        j += 2
                        continue
                    if text[j] == "$":
                        break
                    j += 1
                if j < n and text[j] == "$":
                    buf.append(add_tok("$" + allow_long_inline_math_breaks(sanitize_math(text[i + 1 : j])) + "$"))
                    i = j + 1
                    continue
        buf.append(ch)
        i += 1

    masked = "".join(buf)

    def _replace_link(m: re.Match) -> str:
        label = m.group(1)
        url = m.group(2)
        inner_tex = _format_emphasis_and_escape(label, tokens)
        if url.startswith("http://") or url.startswith("https://"):
            return add_tok(rf"\href{{{url}}}{{{inner_tex}}}")
        return add_tok(inner_tex)

    masked = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", _replace_link, masked)
    result = _format_emphasis_and_escape(masked, tokens)

    while "\x00TOK" in result:
        result = re.sub(r"\x00TOK(\d+)\x00", lambda m: tokens[int(m.group(1))], result)
    return result


def _format_emphasis_and_escape(s: str, tokens: List[str]) -> str:
    """Process **bold** and *italic* while preserving \x00TOK...\x00 placeholders."""
    def escape_chunk_with_toks(chunk: str) -> str:
        res: List[str] = []
        pos = 0
        for m in re.finditer(r"\x00TOK\d+\x00", chunk):
            if m.start() > pos:
                res.append(escape_prose(chunk[pos : m.start()]))
            res.append(m.group(0))
            pos = m.end()
        if pos < len(chunk):
            res.append(escape_prose(chunk[pos:]))
        return "".join(res)

    pos = 0
    bold_re = re.compile(r"\*\*(.+?)\*\*")
    bold_buf: List[str] = []
    bold_tokens: List[str] = []
    for m in bold_re.finditer(s):
        bold_buf.append(s[pos : m.start()])
        inner = _format_italic_and_escape(m.group(1), escape_chunk_with_toks)
        idx = len(bold_tokens)
        bold_tokens.append(rf"\textbf{{{inner}}}")
        bold_buf.append(f"\x01BOLD{idx}\x01")
        pos = m.end()
    bold_buf.append(s[pos:])
    after_bold = "".join(bold_buf)

    parts = re.split(r"(\x01BOLD\d+\x01)", after_bold)
    out: List[str] = []
    for p in parts:
        m = re.fullmatch(r"\x01BOLD(\d+)\x01", p)
        if m:
            out.append(bold_tokens[int(m.group(1))])
        else:
            out.append(_format_italic_and_escape(p, escape_chunk_with_toks))
    return "".join(out)


def _format_italic_and_escape(s: str, escape_fn) -> str:
    italic_re = re.compile(r"(?<!\*)\*(?!\*)(.+?)(?<!\*)\*(?!\*)")
    pos = 0
    out: List[str] = []
    for m in italic_re.finditer(s):
        if m.start() > pos:
            out.append(escape_fn(s[pos : m.start()]))
        out.append(rf"\emph{{{escape_fn(m.group(1))}}}")
        pos = m.end()
    if pos < len(s):
        out.append(escape_fn(s[pos:]))
    return "".join(out)


# ---------------------------------------------------------------------------
# Pure-Math TikZ Diagrams (Part 1 §§1.3, 5, 6, 7; <=15.5cm, ZERO .lean paths)
# ---------------------------------------------------------------------------

def _tikz_monochrome_figure(body_tikz: str, caption_tex: str, align: str = "flush center") -> str:
    """Wrap a monochrome AMS TikZ diagram and caption in a floating figure."""
    return rf"""
\begin{{figure}}[H]
\centering
\begin{{tikzpicture}}[
  font=\rmfamily\footnotesize,
  >=Stealth,
  box/.style={{
    draw=black!85,
    fill=#1,
    rounded corners=3pt,
    line width=0.6pt,
    align={align},
    inner sep=4pt,
    minimum height=0.92cm
  }},
  prep/.style={{box=black!3}},
  sec/.style={{box=black!6}},
  thm/.style={{box=white, line width=0.9pt, draw=black}},
  arr/.style={{->, line width=0.65pt, draw=black!80, rounded corners=3pt}},
  strong/.style={{->, line width=0.9pt, draw=black, rounded corners=3pt}}
]
{body_tikz.strip()}
\end{{tikzpicture}}
\par\vspace{{6pt}}{{\small\normalfont {caption_tex}}}
\end{{figure}}
"""


def tikz_part1_figure1(is_zh: bool) -> str:
    """
    Monochrome AMS TikZ dependency diagram matching Part 1 §1.3
    Mermaid graph (13 nodes, 14 edges, natural width <= 15.5cm, zero crossings,
    pure math labels with zero .lean file paths).
    """
    if is_zh:
        labels = {
            "Ana": r"\textbf{解析预备}\\{\scriptsize 二次扭转零点分离、Landau 引理与无零点区 Tauber 估计}",
            "Sec2": r"\textbf{第 2 节：解析归约}\\{\scriptsize $R_q(y)$ 衰减与单侧无零点判准（定理 2.1--2.5）}",
            "CM": r"\textbf{CM 域与高度预备}\\{\scriptsize 分圆塔 $E = K(\zeta_{q_1})$、Hadamard/Fischer 界与乘积公式}",
            "Sec3": r"\textbf{第 3 节：容许数据与扭转格}\\{\scriptsize 容许数据存在性与扭转格乘积公式（定理 3.1, 3.4）}",
            "Sec5": r"\textbf{第 5 节}\\{\scriptsize 导数整除、跷跷板、初等因子与尺寸}",
            "Sec6": r"\textbf{第 6 节}\\{\scriptsize 谱二阶矩与整体大筛法}",
            "Sec7": r"\textbf{第 7 节}\\{\scriptsize 链行列式、比较算子与伽罗瓦同余}",
            "ThmA": r"\textbf{定理 A}\\{\scriptsize 短整分歧形式张成与规范指标界}",
            "ThmB": r"\textbf{定理 B}\\{\scriptsize 少数 $\mathsf{G}$-平移充分覆盖}",
            "ThmC": r"\textbf{定理 C}\\{\scriptsize 整形式长基下界}",
            "Star": r"\textbf{定理 4.2：主不等式 $(*)$}\\{\scriptsize $m \cdot \mathrm{rem} \le f a \log^5 b$}",
            "OneSided": r"\textbf{定理 4.3：单侧余项界与半平面非零}\\{\scriptsize $R_{q_0}(y) \le y^{-1/2+\varepsilon}$ 导出 $\mathrm{Re}(s) > 1/2$ 无零点}",
            "Main": r"\textbf{定理 1.1 与 1.2：GRH 与 RH}\\{\scriptsize 经命题 1.3（函数方程对称性）完成临界线闭合}",
            "cap": r"图 1.1：整体证明逻辑依赖架构（纯数学模块，从解析与 CM 预备到 GRH / RH 主定理）",
        }
    else:
        labels = {
            "Ana": r"\textbf{Analytic Preliminaries}\\{\scriptsize Quadratic-twist separation, Landau's lemma \& Tauberian estimates}",
            "Sec2": r"\textbf{Section 2: Analytic Reduction}\\{\scriptsize Decay of $R_q(y)$ \& one-sided zero criterion (Thms.~2.1--2.5)}",
            "CM": r"\textbf{CM Fields \& Height Preliminaries}\\{\scriptsize Cyclotomic tower $E=K(\zeta_{q_1})$, Hadamard/Fischer \& product formula}",
            "Sec3": r"\textbf{Section 3: Admissible Data \& Lattices}\\{\scriptsize Existence of admissible data \& twisted lattice product formula (Thms.~3.1, 3.4)}",
            "Sec5": r"\textbf{Section 5}\\{\scriptsize Derivative divisibility, seesaw, elementary divisors}",
            "Sec6": r"\textbf{Section 6}\\{\scriptsize Spectral second moment \& global large sieve}",
            "Sec7": r"\textbf{Section 7}\\{\scriptsize Chain determinant, comparison op \& Galois congruences}",
            "ThmA": r"\textbf{Theorem A}\\{\scriptsize Short integral spanning \& normalized index bound}",
            "ThmB": r"\textbf{Theorem B}\\{\scriptsize Sufficient coverage by few $\mathsf{G}$-translates}",
            "ThmC": r"\textbf{Theorem C}\\{\scriptsize Lower bound on long integral bases}",
            "Star": r"\textbf{Theorem 4.2: Main Inequality $(*)$}\\{\scriptsize $m \cdot \mathrm{rem} \le f a \log^5 b$}",
            "OneSided": r"\textbf{Theorem 4.3: One-Sided Bound \& Half-Plane Nonvanishing}\\{\scriptsize $R_{q_0}(y) \le y^{-1/2+\varepsilon}$ implies $L(s,\chi) \ne 0$ for $\mathrm{Re}(s) > 1/2$}",
            "Main": r"\textbf{Theorems 1.1 \& 1.2: GRH \& RH}\\{\scriptsize Closed on $\mathrm{Re}(s) = 1/2$ via Proposition 1.3}",
            "cap": r"Figure 1.1: Global logical dependency architecture (from analytic and CM preliminaries to GRH and RH).",
        }

    body_tikz = rf"""
% Left flank: Analytic reduction (x = -5.1)
\node[prep, text width=4.3cm] (Ana) at (-5.1, 0.0)
  {{{labels["Ana"]}}};
\node[sec, text width=4.3cm] (Sec2) at (-5.1, -2.0)
  {{{labels["Sec2"]}}};

% Right tree: CM + Arithmetic pillars (x in [-2.35, +7.75])
\node[prep, text width=7.0cm] (CM) at (2.7, 0.0)
  {{{labels["CM"]}}};
\node[sec, text width=7.0cm] (Sec3) at (2.7, -2.0)
  {{{labels["Sec3"]}}};

\node[sec, text width=3.05cm] (Sec5) at (-0.8, -4.1)
  {{{labels["Sec5"]}}};
\node[sec, text width=3.05cm] (Sec6) at (2.7, -4.1)
  {{{labels["Sec6"]}}};
\node[sec, text width=3.05cm] (Sec7) at (6.2, -4.1)
  {{{labels["Sec7"]}}};

\node[thm, text width=3.05cm] (ThmA) at (-0.8, -6.1)
  {{{labels["ThmA"]}}};
\node[thm, text width=3.05cm] (ThmB) at (2.7, -6.1)
  {{{labels["ThmB"]}}};
\node[thm, text width=3.05cm] (ThmC) at (6.2, -6.1)
  {{{labels["ThmC"]}}};

\node[thm, text width=6.6cm] (Star) at (2.7, -8.0)
  {{{labels["Star"]}}};

% Bottom convergence
\node[thm, text width=8.2cm] (OneSided) at (-0.6, -10.1)
  {{{labels["OneSided"]}}};
\node[thm, text width=8.2cm] (Main) at (-0.6, -12.0)
  {{{labels["Main"]}}};

% Edges (planar, strictly corridor-routed, zero crossings)
\draw[arr] (Ana.south) -- (Sec2.north);
\draw[arr] (CM.south) -- (Sec3.north);
\draw[arr] (Sec3.south) -- ++(0,-0.40) -| (Sec5.north);
\draw[arr] (Sec3.south) -- (Sec6.north);
\draw[arr] (Sec3.south) -- ++(0,-0.40) -| (Sec7.north);

\draw[arr] (Sec5.south) -- (ThmA.north);
\draw[arr] (Sec6.south) -- (ThmB.north);
\draw[arr] (Sec7.south) -- (ThmC.north);

\draw[strong] (ThmA.south) -- ++(0,-0.35) -| ([xshift=-2.0cm]Star.north);
\draw[strong] (ThmB.south) -- (Star.north);
\draw[strong] (ThmC.south) -- ++(0,-0.35) -| ([xshift=2.0cm]Star.north);

\draw[strong] (Sec2.south) |- (OneSided.west);
\draw[strong] (Star.south) -- ++(0,-0.45) -| ([xshift=1.8cm]OneSided.north);
\draw[strong] (OneSided.south) -- (Main.north);
"""
    return _tikz_monochrome_figure(body_tikz, labels["cap"], align="center")


def tikz_part1_figure5(is_zh: bool) -> str:
    """Compact monochrome TikZ dependency diagram for Section 5 (Theorem A)."""
    if is_zh:
        labels = {
            "T53": r"\textbf{定理 5.3：迭代跷跷板}\\{\scriptsize $V_X^{\mathrm{ram}}$ 上 $\Theta_\vartheta(\mathcal{P}\varphi)=c_{\mathrm{ss}}\widetilde{\Theta}_{\vartheta,\Psi}(\varphi)$；\\有限切点 $\Omega_0\times\cdots\times\Omega_{m-1}$ 求和}",
            "P51": r"\textbf{命题 5.1：CM 形式群同余}\\{\scriptsize $\theta(\pi_p z)\equiv\theta(z)^{q_p}\pmod{\pi_p}$、\\耦合标准型与 $\mathrm{SchurJet}_{\boldsymbol{\kappa}}$ 整除性}",
            "T54": r"\textbf{定理 5.4：初等因子与级素数}\\{\scriptsize 边算子 $H_{\mathrm{edge}}$、例外素数 $Y^m$\\（$p<x_1$）与 $p=N$ 处 $\mathrm{Up}^{m/2}$}",
            "P52": r"\textbf{命题 5.2：紧标架与真空 $\theta^\circ$}\\{\scriptsize 长 $M$ 标架与 Chowla--Selberg $\Omega$；\\十二拷贝赋值下界 $p^{-S_p}$}",
            "T55": r"\textbf{定理 5.5：局部整除主定理}\\{\scriptsize 子模 $S_\ell$ 与 $\sum\mathrm{err}(\ell)\log\ell\le\mathcal{E}$，\\复合提升规范至多 $\ell^{\mathrm{err}(\ell)-\gamma_\ell}$}",
            "P56": r"\textbf{命题 5.6：短分歧张成与 $N\ge N_-$ 对消}\\{\scriptsize $\exp(\mathcal{E})$-短张成 $V_X^{\mathrm{ram}}$、$\dim_{\mathbb{C}} V_X\le 2\dim_{\mathbb{C}} V_X^{\mathrm{ram}}$、\\$a\log N$ 抵消与类之和范数 $\le\exp(x^{99}+B)$}",
            "ThmA": r"\textbf{定理 A：短整分歧形式张成与小规范指标界}\\{\scriptsize 交织恒等式结合 $c_B$ 与 $e_0$ 抵消 $2\sum\gamma_p\log p$：(1) 满足 $\|\Theta_1(\mathcal{P}_s\varphi)\|_\sigma^2\le\exp(\mathcal{M}-m\cdot\mathrm{rem}+\mathcal{L})$ 的整分歧形式张成 $V_X^{\mathrm{ram}}$；\\(2) 由 $S_\ell$ 余长前推/拉回得 $\mathrm{ind}(y)\le |S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot 2\mathcal{E}$}",
            "cap": r"图 5.1：第 5 节定理 A 内部证明架构（导数整除、迭代跷跷板、初等因子与阿基米德尺寸闭合）",
        }
    else:
        labels = {
            "T53": r"\textbf{Thm.~5.3: Iterated Seesaw}\\{\scriptsize $\Theta_\vartheta(\mathcal{P}\varphi)=c_{\mathrm{ss}}\widetilde{\Theta}_{\vartheta,\Psi}(\varphi)$ on $V_X^{\mathrm{ram}}$;\\cut-point sum $\Omega_0\times\cdots\times\Omega_{m-1}$}",
            "P51": r"\textbf{Prop.~5.1: CM Formal Group}\\{\scriptsize $\theta(\pi_p z)\equiv\theta(z)^{q_p}\pmod{\pi_p}$,\\coupled normal form \& $\mathrm{SchurJet}_{\boldsymbol{\kappa}}$}",
            "T54": r"\textbf{Thm.~5.4: Elementary Divisors}\\{\scriptsize Edge $H_{\mathrm{edge}}$ on $\Lambda_0$, exceptional $Y^m$\\($p<x_1$), \& $\mathrm{Up}^{m/2}$ at $p=N$}",
            "P52": r"\textbf{Prop.~5.2: Tight Frames \& $\theta^\circ$}\\{\scriptsize Length-$M$ frame, Chowla--Selberg $\Omega$,\\12-copy sharpness attaining $p^{-S_p}$}",
            "T55": r"\textbf{Thm.~5.5: Local Divisibility}\\{\scriptsize Submodules $S_\ell\subset V_X(\mathcal{O}_\iota)\cap V_X^{\mathrm{ram}}$,\\$\sum\mathrm{err}(\ell)\log\ell\le\mathcal{E}$, gauge $\le\ell^{\mathrm{err}(\ell)-\gamma_\ell}$}",
            "P56": r"\textbf{Prop.~5.6: Short Spanning \& $N\ge N_-$}\\{\scriptsize $\exp(\mathcal{E})$-short spanning of $V_X^{\mathrm{ram}}$, $\dim_{\mathbb{C}} V_X\le 2\dim_{\mathbb{C}} V_X^{\mathrm{ram}}$,\\$a\log N$ cancellation \& class-sum norm $\le\exp(x^{99}+B)$}",
            "ThmA": r"\textbf{Theorem A: Short Integral Spanning \& Canonical Index Bound}\\{\scriptsize Intertwining with $c_B$ \& $e_0$ cancels $2\sum\gamma_p\log p$: (1) $\mathrm{span}_{\mathbb{C}}\{\varphi\in V_X^{\mathrm{int}}:\|\Theta_1(\mathcal{P}_s\varphi)\|_\sigma^2\le\exp(\mathcal{M}-m\cdot\mathrm{rem}+\mathcal{L})\}=V_X^{\mathrm{ram}}$;\\(2) $\mathrm{ind}(y)\le |S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\cdot 2\mathcal{E}$ via colength pushforward/pullback on $S_\ell$}",
            "cap": r"Figure 5.1: Internal proof architecture of Theorem A (derivative divisibility, iterated seesaw, elementary divisors, and Archimedean size).",
        }

    body_tikz = rf"""
\node[sec, anchor=north, text width=4.2cm, minimum height=1.65cm] (T53) at (-5.05, 0.0)
  {{{labels["T53"]}}};
\node[prep, anchor=north, text width=4.2cm, minimum height=1.65cm] (P51) at (0.0, 0.0)
  {{{labels["P51"]}}};
\node[prep, anchor=north, text width=4.2cm, minimum height=1.65cm] (T54) at (5.05, 0.0)
  {{{labels["T54"]}}};

\node[sec, text width=4.2cm, minimum height=1.65cm, below=0.65cm of P51] (P52)
  {{{labels["P52"]}}};
\node[sec, text width=4.2cm, minimum height=1.65cm, below=0.65cm of T54] (T55)
  {{{labels["T55"]}}};

\node[sec, text width=5.6cm, below=0.65cm of P52, xshift=-1.45cm] (P56)
  {{{labels["P56"]}}};

\node[thm, text width=12.6cm, below=0.65cm of P56, xshift=1.45cm] (ThmA)
  {{{labels["ThmA"]}}};

\draw[arr] (P51.south) -- (P52.north);
\draw[arr] (T54.south) -- (T55.north);
\draw[arr] (P52.east) -- (T55.west |- P52.east);
\draw[arr] (P52.south) -- ([xshift=1.45cm]P56.north);
\draw[strong] (T53.south) -- ([xshift=-5.05cm]ThmA.north);
\draw[arr] (T53.south |- P56.west) -- (P56.west);
\draw[strong] (P56.south) -- ([xshift=-1.45cm]ThmA.north);
\draw[strong] (T55.south) -- ([xshift=5.05cm]ThmA.north);
"""
    return _tikz_monochrome_figure(body_tikz, labels["cap"])


def tikz_part1_figure6(is_zh: bool) -> str:
    """Compact monochrome TikZ dependency diagram for Section 6 (Theorem B)."""
    if is_zh:
        labels = {
            "P61": r"\textbf{命题 6.1：迹公式对比}\\{\scriptsize Arthur--Selberg $Y_0\leftrightarrow W_m$ 重数相等；\\$d_T\le |\mathsf{G}|\cdot\mathrm{deg}\cdot\mathrm{mass}_r$}",
            "P62": r"\textbf{命题 6.2：截断 Bessel 系统}\\{\scriptsize 大谱隙 Flensted-Jensen 衰减、\\$R_{\mathrm{loc}}$ Laplace 周期与 $R_{\mathrm{cut}}=b^{6n+2}$}",
            "T63": r"\textbf{定理 6.3：Petersson 展开}\\{\scriptsize $\|P^*sP\|_{\mathrm{HS}}^2$ 展开；开胞腔 $\mathfrak{g}(\gamma)\neq 0$\\与退化 $\mathfrak{g}(\gamma)=0$（核心 $S_{\mathrm{Bes}}$）}",
            "T65": r"\textbf{定理 6.5：整体大筛法与坏型}\\{\scriptsize $H(S_g,\mathcal{F}_D)$ 筛法上界 $(1+9b^{-4})\mathcal{D}_{\mathrm{main}}$，\\坏型稀有性 $\mathrm{Re}((1-e_{p_i})(1))\le\frac{1}{2b^8}$}",
            "P64": r"\textbf{命题 6.4：Siegel 引理压制}\\{\scriptsize Bombieri--Vaaler 引理压制 $\Gamma^*$，\\含相遇范数 $\nu_{\mathrm{meet}}(s)$ 控制二阶矩}",
            "P66": r"\textbf{命题 6.6：几何常数对消、近等距与散布不等式}\\{\scriptsize 联立命题 6.1 与定理 6.5(2) 精确消去 $\mathrm{deg}\cdot\mathrm{mass}_r$，得 $d_T\sum_{s\in\mathsf{G}}\|P^*sP\|_{\mathrm{HS}}^2\le |\mathsf{G}|(1+\varepsilon_0)D_X^2$（$\varepsilon_0=\frac{1}{8b^2}$）；\\近等距界 $\|e_0 P\mathrm{pr}_U\|_{\mathrm{HS}}^2\ge\dim_{\mathbb{C}} U-\frac{5}{b^4}D_X$ 保证 $d_T>0$ 且存在 $s\in\mathsf{G}$ 使 $\dim_{\mathbb{C}}((\mathcal{P}_s^{(0)})^{-1}(W_0))\le(\frac{1+\alpha}{2}+\frac{3}{2}\varepsilon_0)D_X$}",
            "ThmB": r"\textbf{定理 B：少数 $\mathsf{G}$-平移充分覆盖}\\{\scriptsize Wolsey 亚模贪心覆盖（$l=\lceil\frac{5d_T}{2D_X}\log\frac{b^2}{2}\rceil$ 步）再限制至 $V_X^{\mathrm{ram}}$（$D_X-\dim_{\mathbb{C}} V_X^{\mathrm{ram}}\le b^{-8}D_X$）：\\$d_T>0$，$|S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\le 5\,d_T\log(1+2b^2)$，且 $\dim_{\mathbb{C}}(\bigvee_{s\in S}\mathrm{range}(\mathcal{P}_s))\ge (1-\frac{4}{b^2})d_T$}",
            "cap": r"图 6.1：第 6 节定理 B 内部证明架构（迹比较、截断 Bessel 核、Petersson/Siegel 压制与整体大筛法）",
        }
    else:
        labels = {
            "P61": r"\textbf{Prop.~6.1: Trace Comparison}\\{\scriptsize Arthur--Selberg $Y_0\leftrightarrow W_m$ equality;\\$d_T\le |\mathsf{G}|\cdot\mathrm{deg}\cdot\mathrm{mass}_r$}",
            "P62": r"\textbf{Prop.~6.2: Bessel System $W_\flat$}\\{\scriptsize Large-gap Flensted-Jensen decay,\\Laplace period on $R_{\mathrm{loc}}$, $R_{\mathrm{cut}}=b^{6n+2}$}",
            "T63": r"\textbf{Thm.~6.3: Petersson Expansion}\\{\scriptsize $\|P^*sP\|_{\mathrm{HS}}^2$ via $A_\gamma$; open $\mathfrak{g}(\gamma)\neq 0$\\vs.~degenerate $\mathfrak{g}(\gamma)=0$ \& $S_{\mathrm{Bes}}$}",
            "T65": r"\textbf{Thm.~6.5: Global Large Sieve}\\{\scriptsize Kloosterman/Poisson sieve on $H(S_g,\mathcal{F}_D)$,\\$\sum_s\|P^*sP\|_{\mathrm{HS}}^2\le (1+9b^{-4})\mathcal{D}_{\mathrm{main}}$, bad-type rarity}",
            "P64": r"\textbf{Prop.~6.4: Siegel Suppression}\\{\scriptsize Bombieri--Vaaler lemma kills $\Gamma^*$\\via $\mathcal{M}_2^{\mathrm{link}}(\Omega)/\nu^2+b^{-kf}\mathcal{D}_{\mathrm{id}}$ \& $\nu_{\mathrm{meet}}(s)$}",
            "P66": r"\textbf{Prop.~6.6: Constant Cancellation, Near-Isometry \& Dispersion}\\{\scriptsize Prop.~6.1 $\times$ Thm.~6.5(2) cancels $\mathrm{deg}\cdot\mathrm{mass}_r$: $d_T\sum_{s\in\mathsf{G}}\|P^*sP\|_{\mathrm{HS}}^2\le |\mathsf{G}|(1+\varepsilon_0)D_X^2$ ($\varepsilon_0=\frac{1}{8b^2}$);\\near-isometry $\|e_0 P\mathrm{pr}_U\|_{\mathrm{HS}}^2\ge\dim_{\mathbb{C}} U-\frac{5}{b^4}D_X\implies d_T>0$ \& $\dim_{\mathbb{C}}((\mathcal{P}_s^{(0)})^{-1}(W_0))\le(\frac{1+\alpha}{2}+\frac{3}{2}\varepsilon_0)D_X$}",
            "ThmB": r"\textbf{Theorem B: Sufficient Coverage by Few $\mathsf{G}$-Translates}\\{\scriptsize Wolsey submodular greedy covering ($l=\lceil\frac{5d_T}{2D_X}\log\frac{b^2}{2}\rceil$ steps) + restriction to $V_X^{\mathrm{ram}}$ ($D_X-\dim_{\mathbb{C}} V_X^{\mathrm{ram}}\le b^{-8}D_X$):\\$d_T>0$, $|S|\cdot\dim_{\mathbb{C}}(V_X^{\mathrm{ram}})\le 5\,d_T\log(1+2b^2)$, and $\dim_{\mathbb{C}}(\bigvee_{s\in S}\mathrm{range}(\mathcal{P}_s))\ge (1-\frac{4}{b^2})d_T$}",
            "cap": r"Figure 6.1: Internal proof architecture of Theorem B (trace comparison, truncated Bessel kernel, Petersson/Siegel suppression, and global large sieve).",
        }

    body_tikz = rf"""
\node[prep, anchor=north, text width=4.2cm, minimum height=1.65cm] (P61) at (-5.05, 0.0)
  {{{labels["P61"]}}};
\node[prep, anchor=north, text width=4.2cm, minimum height=1.65cm] (P62) at (0.0, 0.0)
  {{{labels["P62"]}}};
\node[sec, anchor=north, text width=4.2cm, minimum height=1.65cm] (T63) at (5.05, 0.0)
  {{{labels["T63"]}}};

\node[sec, text width=4.2cm, minimum height=1.65cm, below=0.65cm of P62] (T65)
  {{{labels["T65"]}}};
\node[sec, text width=4.2cm, minimum height=1.65cm, below=0.65cm of T63] (P64)
  {{{labels["P64"]}}};

\node[sec, text width=12.6cm, below=0.65cm of T65] (P66)
  {{{labels["P66"]}}};

\node[thm, text width=12.6cm, below=0.65cm of P66] (ThmB)
  {{{labels["ThmB"]}}};

\draw[arr] (P62.east) -- (T63.west |- P62.east);
\draw[arr] (T63.south) -- (P64.north);
\draw[arr] (P62.south) -- (T65.north);
\draw[arr] (P64.west) -- (T65.east |- P64.west);
\draw[arr] (P61.south) -- ([xshift=-5.05cm]P66.north);
\draw[arr] (T65.south) -- (P66.north);
\draw[strong] (P66.south) -- (ThmB.north);
"""
    return _tikz_monochrome_figure(body_tikz, labels["cap"])


def tikz_part1_figure7(is_zh: bool) -> str:
    """Compact monochrome TikZ dependency diagram for Section 7 (Theorem C)."""
    if is_zh:
        labels = {
            "P73": r"\textbf{命题 7.3：伽罗瓦主直和项}\\{\scriptsize 秩 $r'$ 共轭自对偶表示 $R$；\\$\mathrm{tr}(\rho_{\mathrm{norm}})=\mathrm{tr}(\vartheta^{-1}R)+\sum_{e=0}^{t'-1}\chi_{\mathrm{cyc},\ell}^{-e}$}",
            "T71a": r"\textbf{定理 7.1(1)–(2)：链行列式}\\{\scriptsize Siegel--Weil 方块恒等式将 $Z_{\mathrm{ch}}(1)/Z_{\mathrm{ch}}(\vartheta)$\\分解为单步比 $\prod_{j=1}^m Z_j(1)/Z_j(\vartheta^j)$}",
            "T74": r"\textbf{定理 7.4：分母桥梁与绑定}\\{\scriptsize Amitsur--Fitting--Ribet 与 TW 绑定\\导出 $\Lambda\in\mathrm{End}_{\mathbb{C}}(Z)$ 清 $\mathrm{pr}_Z$ 分母}",
            "T75": r"\textbf{定理 7.5：正则扭转族 $\theta$}\\{\scriptsize Selmer 下降、Stickelberger 与 Kisin\\$\mathrm{loc}_\ell\implies\sum_{\ell\in U}\beta_\ell\le\mathcal{B}_{\mathrm{den}}=\mathcal{E}/(mk)$}",
            "T72": r"\textbf{定理 7.2：单步比较算子 $U_\vartheta$}\\{\scriptsize $U_\vartheta=N_{\mathrm{grp}}\mathrm{hk}^2\mathcal{G}_j(\vartheta)\mathcal{G}_j(\vartheta)^*$ 消去伪提升；\\$\mathrm{ht}(Z_j(1)/Z_j((\theta\iota)^j))\le d_T k(\log b\,\mathcal{B}_{\mathrm{den}}-\mathrm{dir})$}",
            "T71b": r"\textbf{定理 7.1(3)：辅助补全基}\\{\scriptsize $m\times m$ 网格构造 $z_1,\dots,z_{n'}$（$n'\le\frac{4}{b^2}d_T$）\\张成 $V_Y$ 且 $\|\Theta_1 z\|_\sigma^2\le\exp(2x_1^2 b^2)$}",
            "ThmC": r"\textbf{定理 C：整形式长基下界}\\{\scriptsize 链体积高度 $\mathrm{ht}(Z_{\mathrm{ch}}(1)/Z_{\mathrm{ch}}(\theta\iota))\le d_T(b+\mathcal{L}-\mathcal{M})$ 与补全基 $z_1,\dots,z_{n'}$（$b_{\mathrm{short}}=2x_1^2 b^2$，$b_{\mathrm{denom}}=b$）\\代入扭转格乘积公式（定理 3.4）：$0\le c+2\delta+2d_T b+d_T\mathcal{L}-d_T\mathcal{M}\implies d_T(\mathcal{M}-3\mathcal{L})\le c+2\delta$}",
            "cap": r"图 7.1：第 7 节定理 C 内部证明架构（链行列式分解、单步比较算子消伪提升与伽罗瓦同余正则扭转族）",
        }
    else:
        labels = {
            "P73": r"\textbf{Prop.~7.3: Galois Main Summand}\\{\scriptsize Rank-$r'$ conjugate self-dual $R$;\\$\mathrm{tr}(\rho_{\mathrm{norm}})=\mathrm{tr}(\vartheta^{-1}R)+\sum_{e=0}^{t'-1}\chi_{\mathrm{cyc},\ell}^{-e}$}",
            "T71a": r"\textbf{Thm.~7.1(1)--(2): Chain Det.}\\{\scriptsize Siegel--Weil square identity factors\\$Z_{\mathrm{ch}}(1)/Z_{\mathrm{ch}}(\vartheta)$ via $\prod_{j=1}^m Z_j(1)/Z_j(\vartheta^j)$}",
            "T74": r"\textbf{Thm.~7.4: Denominator Bridge}\\{\scriptsize Amitsur--Fitting--Ribet + TW binding\\$\implies \Lambda\in\mathrm{End}_{\mathbb{C}}(Z)$ clears $\mathrm{pr}_Z$}",
            "T75": r"\textbf{Thm.~7.5: Regular Family $\theta$}\\{\scriptsize Selmer descent, Stickelberger \& Kisin\\$\mathrm{loc}_\ell\implies\sum_{\ell\in U}\beta_\ell\le\mathcal{B}_{\mathrm{den}}=\mathcal{E}/(mk)$}",
            "T72": r"\textbf{Thm.~7.2: Comparison Op.~$U_\vartheta$}\\{\scriptsize $U_\vartheta=N_{\mathrm{grp}}\mathrm{hk}^2\mathcal{G}_j(\vartheta)\mathcal{G}_j(\vartheta)^*$ kills false lifts;\\$\mathrm{ht}(Z_j(1)/Z_j((\theta\iota)^j))\le d_T k(\log b\,\mathcal{B}_{\mathrm{den}}-\mathrm{dir})$}",
            "T71b": r"\textbf{Thm.~7.1(3): Completing Basis}\\{\scriptsize $m\times m$ grid gives $z_1,\dots,z_{n'}$ ($n'\le\frac{4}{b^2}d_T$)\\spanning $V_Y$ with $\|\Theta_1 z\|_\sigma^2\le\exp(2x_1^2 b^2)$}",
            "ThmC": r"\textbf{Theorem C: Lower Bound for Long Bases of Integral Forms}\\{\scriptsize Chain volume $\mathrm{ht}(Z_{\mathrm{ch}}(1)/Z_{\mathrm{ch}}(\theta\iota))\le d_T(b+\mathcal{L}-\mathcal{M})$ + completing basis $z_1,\dots,z_{n'}$ ($b_{\mathrm{short}}=2x_1^2 b^2$, $b_{\mathrm{denom}}=b$)\\in twisted-lattice product formula (Thm.~3.4): $0\le c+2\delta+2d_T b+d_T\mathcal{L}-d_T\mathcal{M}\implies d_T(\mathcal{M}-3\mathcal{L})\le c+2\delta$}",
            "cap": r"Figure 7.1: Internal proof architecture of Theorem C (chain determinant factorization, comparison operators, and regular Galois twist families).",
        }

    body_tikz = rf"""
\node[prep, anchor=north, text width=4.2cm, minimum height=1.65cm] (P73) at (-5.05, 0.0)
  {{{labels["P73"]}}};
\node[prep, anchor=north, text width=4.2cm, minimum height=1.65cm] (T71a) at (0.0, 0.0)
  {{{labels["T71a"]}}};

\node[sec, text width=4.2cm, minimum height=1.65cm, below=0.65cm of P73] (T74)
  {{{labels["T74"]}}};

\node[sec, text width=4.2cm, minimum height=1.75cm, below=0.65cm of T74] (T75)
  {{{labels["T75"]}}};
\node[sec, anchor=north, text width=4.2cm, minimum height=1.75cm] (T72) at (0.0, 0 |- T75.north)
  {{{labels["T72"]}}};
\node[sec, anchor=north, text width=4.2cm, minimum height=1.75cm] (T71b) at (5.05, 0 |- T75.north)
  {{{labels["T71b"]}}};

\node[thm, text width=12.6cm, below=0.65cm of T72] (ThmC)
  {{{labels["ThmC"]}}};

\draw[arr] (P73.south) -- (T74.north);
\draw[arr] (T74.south) -- (T75.north);
\draw[arr] (T75.east) -- (T72.west |- T75.east);
\draw[arr] (T71a.south) -- (T72.north);
\draw[arr] (T71a.east) -| (T71b.north);
\draw[strong] (T75.south) -- ([xshift=-5.05cm]ThmC.north);
\draw[strong] (T72.south) -- (ThmC.north);
\draw[strong] (T71b.south) -- ([xshift=5.05cm]ThmC.north);
"""
    return _tikz_monochrome_figure(body_tikz, labels["cap"])


# ---------------------------------------------------------------------------
# Table Converter (booktabs + longtable within 16.0cm textwidth)
# ---------------------------------------------------------------------------

def split_md_row(line: str) -> List[str]:
    """Split a Markdown table row by unescaped '|' outside $...$ and `...`."""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|"):
        s = s[:-1]

    cells: List[str] = []
    cur: List[str] = []
    in_code = False
    in_math = False
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "\\" and i + 1 < n:
            cur.append(ch)
            cur.append(s[i + 1])
            i += 2
            continue
        if ch == "`" and not in_math:
            in_code = not in_code
            cur.append(ch)
            i += 1
            continue
        if ch == "$" and not in_code:
            in_math = not in_math
            cur.append(ch)
            i += 1
            continue
        if ch == "|" and not in_code and not in_math:
            cells.append("".join(cur).strip())
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def _choose_table_spec(header: List[str], body: List[List[str]]) -> Tuple[str, str, str]:
    """Return (colspec, tabcolsep, fontsize) fitting strictly within 16.0cm."""
    ncols = len(header)
    h0 = header[0].strip()
    h1 = header[1].strip() if ncols > 1 else ""

    # Schema 1: Notation Dictionary in corr
    if ncols == 4 and "Mathematical Symbol" in h0:
        colspec = (
            r">{\RaggedRight\arraybackslash}p{3.25cm}"
            r">{\RaggedRight\arraybackslash}p{4.10cm}"
            r">{\RaggedRight\arraybackslash}p{3.80cm}"
            r">{\RaggedRight\arraybackslash}p{3.70cm}"
        )
        return colspec, "4pt", r"\footnotesize"

    # Schema 2: Module Group summary in corr
    if ncols == 4 and h0 == "Module Group":
        colspec = (
            r">{\RaggedRight\arraybackslash}p{4.10cm}"
            r">{\raggedleft\arraybackslash}p{1.20cm}"
            r">{\raggedleft\arraybackslash}p{2.10cm}"
            r">{\RaggedRight\arraybackslash}p{7.30cm}"
        )
        return colspec, "4.5pt", r"\small"

    # Schema 3: Part 1 Result -> Lean Theorem mapping in corr
    if ncols == 4 and h0 == "Part 1 Result":
        colspec = (
            r">{\RaggedRight\arraybackslash}p{3.05cm}"
            r">{\RaggedRight\arraybackslash}p{4.15cm}"
            r">{\RaggedRight\arraybackslash}p{3.60cm}"
            r">{\RaggedRight\arraybackslash}p{4.05cm}"
        )
        return colspec, "4pt", r"\footnotesize"

    # Schema 4: Complete File Inventory tables in corr
    if ncols == 4 and h0.startswith("File Path"):
        colspec = (
            r">{\RaggedRight\arraybackslash}p{4.25cm}"
            r">{\raggedleft\arraybackslash}p{1.65cm}"
            r">{\RaggedRight\arraybackslash}p{3.90cm}"
            r">{\RaggedRight\arraybackslash}p{5.05cm}"
        )
        return colspec, "4pt", r"\footnotesize"

    # Schema 5: 16 Domains Summary Table in corr
    if ncols == 7 and "Domain Directory" in h1:
        colspec = (
            r">{\raggedleft\arraybackslash}p{0.90cm}"
            r">{\RaggedRight\arraybackslash}p{2.38cm}"
            r">{\raggedleft\arraybackslash}p{0.88cm}"
            r">{\raggedleft\arraybackslash}p{1.50cm}"
            r">{\raggedleft\arraybackslash}p{1.28cm}"
            r">{\RaggedRight\arraybackslash}p{3.70cm}"
            r">{\RaggedRight\arraybackslash}p{3.86cm}"
        )
        return colspec, "3pt", r"\footnotesize"

    # Schema 6: TCB File table in corr
    if ncols == 4 and h0 == "File":
        colspec = (
            r">{\RaggedRight\arraybackslash}p{3.20cm}"
            r">{\raggedleft\arraybackslash}p{1.65cm}"
            r">{\raggedleft\arraybackslash}p{1.75cm}"
            r">{\RaggedRight\arraybackslash}p{8.25cm}"
        )
        return colspec, "4pt", r"\small"

    # Part 1 Parameter Table (ZH & EN)
    if ncols == 3 and h0 in ("符号", "Symbol"):
        colspec = (
            r">{\RaggedRight\arraybackslash}p{2.30cm}"
            r">{\RaggedRight\arraybackslash}p{4.50cm}"
            r">{\RaggedRight\arraybackslash}p{8.05cm}"
        )
        return colspec, "4pt", r"\small"

    # Dynamic width calculation for any other table within 16.0cm
    tabcolsep_pt = 4.0 if ncols <= 5 else 3.0
    pad_cm = 2 * ncols * tabcolsep_pt * 0.035146
    avail_cm = max(16.0 - pad_cm - 0.12, 8.0)

    max_lens = [len(h) for h in header]
    for r in body:
        for idx, c in enumerate(r[:ncols]):
            max_lens[idx] = max(max_lens[idx], min(len(c), 80))
    weights = [max(l, 6) ** 0.72 for l in max_lens]
    w_sum = sum(weights) or 1.0
    col_widths = [round(avail_cm * w / w_sum, 2) for w in weights]
    # Keep total strictly <= avail_cm
    diff = round(avail_cm - sum(col_widths), 2)
    col_widths[-1] = round(col_widths[-1] + diff, 2)

    colspec = "".join(
        rf">{{\RaggedRight\arraybackslash}}p{{{w:.2f}cm}}" for w in col_widths
    )
    fontsize = r"\footnotesize" if ncols >= 5 else r"\small"
    return colspec, f"{tabcolsep_pt:g}pt", fontsize


def convert_table(rows: List[str], is_zh: bool) -> str:
    """Convert a Markdown table into monochrome booktabs + longtable."""
    header = split_md_row(rows[0])
    body = [split_md_row(r) for r in rows[2:]]
    ncols = len(header)
    colspec, tabcolsep, fontsize = _choose_table_spec(header, body)

    header_tex = " & ".join(
        r"\textbf{" + convert_inline(c) + "}" for c in header
    ) + r" \\"
    cont_label = "续下页" if is_zh else "Continued on next page"

    lines_out = [
        r"\Needspace{10\baselineskip}",
        "{",
        fontsize,
        rf"\setlength{{\tabcolsep}}{{{tabcolsep}}}",
        r"\renewcommand{\arraystretch}{1.24}",
        rf"\begin{{longtable}}{{{colspec}}}",
        r"\toprule",
        header_tex,
        r"\midrule",
        r"\endfirsthead",
        r"\toprule",
        header_tex,
        r"\midrule",
        r"\endhead",
        r"\midrule",
        rf"\multicolumn{{{ncols}}}{{r}}{{\footnotesize\itshape {cont_label}}} \\",
        r"\bottomrule",
        r"\endfoot",
        r"\bottomrule",
        r"\endlastfoot",
    ]

    for idx_r, row in enumerate(body):
        padded = row + [""] * (ncols - len(row))
        is_total = any(
            "**Total" in c or "**合计**" in c for c in padded
        )
        if is_total:
            lines_out.append(r"\midrule")
        elif idx_r > 0:
            lines_out.append(r"\addlinespace[3pt]")
        row_tex = " & ".join(convert_inline(c) for c in padded[:ncols]) + r" \\"
        lines_out.append(row_tex)

    lines_out.append(r"\end{longtable}")
    lines_out.append("}")
    return "\n".join(lines_out)


# ---------------------------------------------------------------------------
# Theorem / Proof Detection Helpers
# ---------------------------------------------------------------------------

PROOF_ZH_RE = re.compile(r"^((?:.*?)证明)[：:。.]?$")
PROOF_EN_RE = re.compile(
    r"^((?:Final\s+(?:Closure\s+)?)?Proof(?:\s+of\s+.+?)?)[.:]?$"
)

THM_ZH_MAP = {
    "定理": "theorem*",
    "命题": "proposition*",
    "引理": "lemma*",
    "推论": "corollary*",
    "定义": "definition*",
    "注": "remark*",
}
THM_EN_MAP = {
    "Theorem": "theorem*",
    "Proposition": "proposition*",
    "Lemma": "lemma*",
    "Corollary": "corollary*",
    "Definition": "definition*",
    "Remark": "remark*",
}
THM_HEADER_RE = re.compile(
    r"^(定理|命题|引理|推论|定义|注|Theorem|Proposition|Lemma|Corollary|Definition|Remark)\b\s*(.*)$"
)


def parse_thm_or_proof_header(raw_para: str) -> Optional[Tuple[str, str, str]]:
    """
    If raw_para starts with a bold Theorem/Proposition/Lemma/Corollary/Definition/Remark
    or Proof header, return (kind, opt_title, body_remainder).
    kind is 'proof' or one of the amsthm env names ('theorem*', ...).
    """
    m = re.match(r"^\*\*(.+?)\*\*\s*(.*)$", raw_para, flags=re.DOTALL)
    if not m:
        return None
    bold_head = m.group(1).strip()
    rest_body = m.group(2).strip()

    # Check proof headers BEFORE theorem headers (so "定理 A 的完整闭合证明：" is a proof!)
    pm_zh = PROOF_ZH_RE.match(bold_head)
    if pm_zh:
        lbl = pm_zh.group(1).strip()
        opt = "" if lbl == "证明" else lbl
        return "proof", opt, rest_body

    pm_en = PROOF_EN_RE.match(bold_head)
    if pm_en:
        lbl = pm_en.group(1).strip()
        opt = "" if lbl == "Proof" else lbl
        return "proof", opt, rest_body

    tm = THM_HEADER_RE.match(bold_head)
    if tm:
        kw = tm.group(1)
        title_rest = tm.group(2).strip()
        # Strip trailing punctuation outside parentheses (e.g. "1.1 (GRH).")
        if title_rest.endswith((".", ":", "：")):
            title_rest = title_rest[:-1].rstrip()
        env = THM_ZH_MAP.get(kw) or THM_EN_MAP[kw]
        return env, title_rest, rest_body

    return None


def strip_trailing_qed(raw_text: str, is_display_math: bool = False) -> Tuple[str, bool]:
    """Strip trailing ■/□/$\blacksquare$/\blacksquare from proof text/math."""
    s = raw_text.rstrip()
    if is_display_math:
        pat = r"(?:\s|\\quad|\\qquad|\\,|\\;|\\ )*(?:\\blacksquare|\\square|[■□∎])\s*$"
        cleaned, cnt = re.subn(pat, "", s)
        return cleaned.rstrip(), cnt > 0
    pat = r"(?:\s|\\quad|\\,|\\;)*(?:\$(?:\\blacksquare|\\square)\$|[■□∎])\s*$"
    cleaned, cnt = re.subn(pat, "", s)
    return cleaned.rstrip(), cnt > 0


# ---------------------------------------------------------------------------
# Block Parser (Headings, Lists, Blockquotes, Math, Mermaid, Tables, Theorems)
# ---------------------------------------------------------------------------

LIST_ITEM_RE = re.compile(r"^(\s*)(?:([-*])|(\d+)\.)\s+(.*)$")
LANG_BAR_RE = re.compile(r"^>\s*\*\*(?:Language\s*/\s*语言|语言\s*/\s*Language)\*\*")


def parse_list_marker(line: str) -> Optional[Tuple[int, str, int, str]]:
    """Return (indent, 'enumerate'|'itemize', start_num, content) if line starts a list item."""
    m = LIST_ITEM_RE.match(line)
    if not m:
        return None
    indent = len(m.group(1))
    if m.group(2) is not None:
        return indent, "itemize", 1, m.group(4)
    return indent, "enumerate", int(m.group(3)), m.group(4)


def line_indent(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def next_nonblank_index(lines: List[str], idx: int) -> Optional[int]:
    j = idx
    n = len(lines)
    while j < n and lines[j].strip() == "":
        j += 1
    return j if j < n else None


def is_block_starter(line: str) -> bool:
    s = line.strip()
    if not s:
        return False
    if s == "---" or s.startswith("#") or s.startswith(">") or s.startswith("```") or s.startswith("|"):
        return True
    if parse_list_marker(line) is not None:
        return True
    if s.startswith("$$"):
        return True
    return False


def build_latex_body(
    lines: List[str],
    is_zh: bool,
    enable_theorems: bool = True,
    include_pillar_figures: bool = False,
) -> Tuple[str, str]:
    """Parse markdown lines into (extracted_title, body_tex)."""
    n = len(lines)
    i = 0
    extracted_title = ""

    # Consume top H1 + metadata blockquote header + initial '---'
    while i < n:
        s = lines[i].strip()
        if not s:
            i += 1
            continue
        if s.startswith("# "):
            extracted_title = s[2:].strip()
            i += 1
            continue
        if s.startswith(">"):
            i += 1
            continue
        if s == "---":
            i += 1
            break
        break

    list_stack: List[Tuple[int, str]] = []
    out: List[str] = []
    mermaid_idx = 0
    in_ragged_group = False
    active_thm_env: Optional[str] = None  # e.g., 'theorem*', ..., or 'proof'
    just_opened_thm_header = False

    def close_ragged() -> None:
        nonlocal in_ragged_group
        if in_ragged_group:
            out.append(r"\par\endgroup")
            in_ragged_group = False

    def close_lists_to(target_indent: int, inclusive: bool = False) -> None:
        close_ragged()
        while list_stack:
            top_ind, env = list_stack[-1]
            if (top_ind >= target_indent) if inclusive else (top_ind > target_indent):
                out.append(rf"\end{{{env}}}")
                list_stack.pop()
            else:
                break

    def close_active_thm() -> None:
        nonlocal active_thm_env
        close_lists_to(-1, inclusive=True)
        if active_thm_env is not None:
            out.append(rf"\end{{{active_thm_env}}}")
            out.append("")
            active_thm_env = None

    while i < n:
        raw = lines[i]
        s = raw.strip()

        # 1. Blank lines
        if not s:
            nxt = next_nonblank_index(lines, i + 1)
            if nxt is None:
                close_active_thm()
                i += 1
                continue
            nxt_line = lines[nxt]
            nxt_s = nxt_line.strip()
            if list_stack:
                nxt_list = parse_list_marker(nxt_line)
                if nxt_list is not None:
                    nxt_ind, nxt_kind, _, _ = nxt_list
                    if nxt_ind < list_stack[-1][0]:
                        close_lists_to(nxt_ind, inclusive=False)
                    if list_stack and list_stack[-1][0] == nxt_ind and list_stack[-1][1] != nxt_kind:
                        close_lists_to(nxt_ind, inclusive=True)
                    i = nxt
                    continue
                elif (
                    not nxt_s.startswith("#")
                    and nxt_s != "---"
                    and not nxt_s.startswith(">")
                    and not nxt_s.startswith("```")
                    and not nxt_s.startswith("|")
                    and line_indent(nxt_line) > list_stack[-1][0]
                ):
                    out.append("")
                    i = nxt
                    continue
                else:
                    close_lists_to(-1, inclusive=True)
                    i = nxt
                    continue
            else:
                i = nxt
                continue

        # 2. Horizontal rules
        if s == "---":
            close_active_thm()
            nxt = next_nonblank_index(lines, i + 1)
            if nxt is not None and not lines[nxt].strip().startswith("#"):
                out.append(r"\par\noindent\rule{\linewidth}{0.4pt}\par\vspace{4pt}")
            i += 1
            continue

        # 3. Skip web language switcher if anywhere
        if LANG_BAR_RE.match(s):
            i += 1
            continue

        # 4. Headings
        hm = re.match(r"^(#{1,4})\s+(.*)$", s)
        if hm:
            close_active_thm()
            lvl = len(hm.group(1))
            raw_heading = hm.group(2).strip()
            htext = convert_inline(raw_heading)
            nxt_nb = next_nonblank_index(lines, i + 1)
            followed_by_table = (
                nxt_nb is not None
                and lines[nxt_nb].strip().startswith("|")
                and nxt_nb + 1 < n
                and re.match(r"^\|[\s:|-]+\|$", lines[nxt_nb + 1].strip()) is not None
            )
            if lvl == 2:
                if raw_heading.startswith(("署名", "致谢", "Credits", "Attribution")):
                    out.append(r"\Needspace{16\baselineskip}")
                    out.append(rf"\section{{{htext}}}")
                else:
                    if re.match(r"^(?:第[一二三四五六七]章|Chapter\s+[1-7]\b)", raw_heading):
                        out.append(r"\clearpage")
                    out.append(r"\Needspace{16\baselineskip}" if followed_by_table else r"\needspace{6\baselineskip}")
                    out.append(rf"\section{{{htext}}}")
            elif lvl == 3:
                if include_pillar_figures:
                    if raw_heading.startswith("5.1 "):
                        out.append(tikz_part1_figure5(is_zh=is_zh))
                    elif raw_heading.startswith("6.1 "):
                        out.append(tikz_part1_figure6(is_zh=is_zh))
                    elif raw_heading.startswith("7.1 "):
                        out.append(tikz_part1_figure7(is_zh=is_zh))
                out.append(r"\Needspace{14\baselineskip}" if followed_by_table else r"\needspace{4.5\baselineskip}")
                out.append(rf"\subsection{{{htext}}}")
            elif lvl == 4:
                out.append(r"\Needspace{12\baselineskip}" if followed_by_table else r"\needspace{4\baselineskip}")
                out.append(rf"\subsubsection{{{htext}}}")
            else:
                out.append(rf"\section{{{htext}}}")
            i += 1
            continue

        # 5. Code fences (Mermaid -> TikZ)
        if s.startswith("```"):
            close_active_thm()
            lang = s[3:].strip().lower()
            block_lines: List[str] = []
            i += 1
            while i < n and not lines[i].strip().startswith("```"):
                block_lines.append(lines[i])
                i += 1
            i += 1
            if lang == "mermaid":
                mermaid_idx += 1
                if mermaid_idx == 1:
                    out.append(tikz_part1_figure1(is_zh=is_zh))
                else:
                    raise ValueError(f"Unexpected mermaid block #{mermaid_idx}")
            else:
                code_body = "\n".join(block_lines)
                out.append(r"\begin{verbatim}" + "\n" + code_body + "\n" + r"\end{verbatim}")
            continue

        # 6. Blockquotes
        if s.startswith(">"):
            close_active_thm()
            q_lines: List[str] = []
            while i < n and lines[i].strip().startswith(">"):
                ql = lines[i].strip()[1:].strip()
                q_lines.append(ql)
                i += 1
            if q_lines and q_lines[0] in ("[!NOTE]", "[!IMPORTANT]", "[!CAUTION]", "[!WARNING]", "[!TIP]"):
                q_lines = q_lines[1:]
            body = "\n\n".join(convert_inline(l) for l in q_lines if l)
            out.append(r"\Needspace{6\baselineskip}")
            out.append("\\begin{amsremark}\n" + body + "\n\\end{amsremark}")
            continue

        # 7. Display math $$...$$
        if s.startswith("$$"):
            if s.endswith("$$") and len(s) > 4:
                raw_math = s[2:-2].strip()
                i += 1
            else:
                math_lines: List[str] = []
                first_rem = s[2:].strip()
                if first_rem:
                    math_lines.append(first_rem)
                i += 1
                while i < n:
                    cur = lines[i].strip()
                    if cur.endswith("$$"):
                        last_rem = cur[:-2].strip()
                        if last_rem:
                            math_lines.append(last_rem)
                        i += 1
                        break
                    else:
                        math_lines.append(cur)
                        i += 1
                raw_math = "\n".join(math_lines)

            has_qed = False
            if active_thm_env == "proof":
                raw_math, has_qed = strip_trailing_qed(raw_math, is_display_math=True)

            math_content = sanitize_display_math(raw_math)
            # Only use \qedhere for single-line display math (aligned handles \end{proof} cleanly)
            if has_qed and "\n" not in math_content:
                math_content = math_content + r" \qedhere"

            if "\n" in math_content:
                out.append("\\[\n" + math_content + "\n\\]")
            else:
                out.append(r"\[ " + math_content + r" \]")

            if has_qed:
                close_active_thm()
            continue

        # 8. Tables
        if s.startswith("|") and i + 1 < n and re.match(r"^\|[\s:|-]+\|$", lines[i + 1].strip()):
            close_active_thm()
            table_rows: List[str] = []
            while i < n and lines[i].strip().startswith("|"):
                table_rows.append(lines[i].strip())
                i += 1
            out.append(convert_table(table_rows, is_zh=is_zh))
            continue

        # 9. Lists (ordered / unordered)
        lm = parse_list_marker(raw)
        if lm is not None:
            ind, kind, start_num, item_first = lm

            def _open_list_env() -> None:
                out.append(rf"\begin{{{kind}}}")
                list_stack.append((ind, kind))
                if kind == "enumerate" and start_num > 1:
                    enum_depth = sum(1 for _, e in list_stack if e == "enumerate")
                    ctr = ["enumi", "enumii", "enumiii", "enumiv"][min(enum_depth - 1, 3)]
                    out.append(rf"\setcounter{{{ctr}}}{{{start_num - 1}}}")

            if not list_stack:
                close_ragged()
                if just_opened_thm_header:
                    out.append(r"\leavevmode")
                    just_opened_thm_header = False
                _open_list_env()
            elif ind > list_stack[-1][0]:
                close_ragged()
                _open_list_env()
            else:
                close_lists_to(ind, inclusive=False)
                if not list_stack or list_stack[-1][0] < ind:
                    _open_list_env()
                elif list_stack[-1][1] != kind:
                    close_lists_to(ind, inclusive=True)
                    _open_list_env()

            para_parts = [item_first.strip()]
            i += 1
            while i < n:
                nxt_raw = lines[i]
                nxt_s = nxt_raw.strip()
                if not nxt_s:
                    break
                if parse_list_marker(nxt_raw) is not None:
                    break
                if (
                    nxt_s.startswith("#")
                    or nxt_s == "---"
                    or nxt_s.startswith(">")
                    or nxt_s.startswith("```")
                    or nxt_s.startswith("|")
                    or nxt_s.startswith("$$")
                ):
                    break
                para_parts.append(nxt_s)
                i += 1
            raw_item = " ".join(para_parts)

            has_qed = False
            if active_thm_env == "proof":
                raw_item, has_qed = strip_trailing_qed(raw_item, is_display_math=False)

            item_tex = convert_inline(raw_item)
            close_ragged()
            if (
                "`[" in raw_item
                or item_tex.count(r"\leancode{") >= 2
                or (item_tex.count("), ") >= 3)
            ):
                out.append(r"\item \begingroup\RaggedRight " + item_tex)
                in_ragged_group = True
            else:
                out.append(r"\item " + item_tex)

            if has_qed:
                close_active_thm()
            continue

        # 10. Regular paragraph (or Theorem / Proof header)
        ind = line_indent(raw)
        prev_was_display_end = i > 0 and lines[i - 1].strip().endswith("$$")
        if list_stack and ind <= list_stack[-1][0] and not prev_was_display_end:
            close_lists_to(ind, inclusive=True)
        para_lines = [s]
        i += 1
        while i < n:
            nxt_raw = lines[i]
            nxt_s = nxt_raw.strip()
            if not nxt_s or is_block_starter(nxt_raw):
                break
            para_lines.append(nxt_s)
            i += 1
        raw_para = " ".join(para_lines)

        parsed_thm = parse_thm_or_proof_header(raw_para) if (enable_theorems and not list_stack) else None
        if parsed_thm is not None:
            close_active_thm()
            env_name, opt_title, body_rem = parsed_thm
            out.append(r"\Needspace{5\baselineskip}")
            if opt_title:
                opt_tex = convert_inline(opt_title)
                if "]" in opt_tex:
                    opt_tex = "{" + opt_tex + "}"
                out.append(rf"\begin{{{env_name}}}[{opt_tex}]")
            else:
                out.append(rf"\begin{{{env_name}}}")
            active_thm_env = env_name

            if body_rem:
                just_opened_thm_header = False
                has_qed = False
                if active_thm_env == "proof":
                    body_rem, has_qed = strip_trailing_qed(body_rem, is_display_math=False)
                out.append(convert_inline(body_rem))
                if has_qed:
                    close_active_thm()
            else:
                just_opened_thm_header = env_name != "proof"
            continue

        just_opened_thm_header = False

        has_qed = False
        if active_thm_env == "proof":
            raw_para, has_qed = strip_trailing_qed(raw_para, is_display_math=False)

        para_tex = convert_inline(raw_para)
        close_ragged()
        if (
            "`[" in raw_para
            or para_tex.count(r"\leancode{") >= 3
            or (" :" in raw_para and r"\leancode{" in para_tex)
        ):
            out.append(r"\begingroup\RaggedRight " + para_tex)
            in_ragged_group = True
        else:
            out.append(para_tex)
            out.append("")

        if has_qed:
            close_active_thm()

    close_active_thm()
    return extracted_title, "\n".join(out)


# ---------------------------------------------------------------------------
# Target Configurations & Preamble Assembly (Monochrome AMS 11pt)
# ---------------------------------------------------------------------------

@dataclass
class TargetConfig:
    name: str
    input_md: Path
    output_tex: Path
    output_pdf: Path
    is_zh: bool
    title: str
    short_title: str
    authors: List[str]
    thanks: str
    abstract: str
    pdftitle: str
    pdfauthor: str
    short_author: Optional[str] = None


def _upstream_pin_tex(is_zh: bool) -> str:
    if is_zh:
        return (
            rf"\texttt{{{UPSTREAM_REPO}}} 提交 \texttt{{{UPSTREAM_COMMIT}}}"
            rf"（\texttt{{{UPSTREAM_COMMIT_SHORT}}}，{UPSTREAM_COMMIT_DATE}）"
        )
    return (
        rf"\texttt{{{UPSTREAM_REPO}}} commit \texttt{{{UPSTREAM_COMMIT}}} "
        rf"(\texttt{{{UPSTREAM_COMMIT_SHORT}}}, {UPSTREAM_COMMIT_DATE})"
    )


def get_target_configs() -> Dict[str, TargetConfig]:
    zh_pin = _upstream_pin_tex(is_zh=True)
    en_pin = _upstream_pin_tex(is_zh=False)
    return {
        "zh": TargetConfig(
            name="zh",
            input_md=REPO_ROOT / "GRH_Proof_ZH.md",
            output_tex=LATEX_DIR / "GRH_Proof_ZH.tex",
            output_pdf=LATEX_DIR / "GRH_Proof_ZH.pdf",
            is_zh=True,
            title="广义黎曼猜想（GRH）自然语言证明",
            short_title="广义黎曼猜想（GRH）自然语言证明",
            short_author="LLM 生成 --- 未经验证 (LLM-generated, not verified)",
            authors=["Ye Yu"],
            thanks=(
                r"非官方自然语言证明导读、整编与 \LaTeX{} 排版：本仓库维护者（\texttt{yeyu.space}，using Gemini in Antigravity），"
                rf"基于精简可读版 Lean~4 形式化仓库 {zh_pin}（源自 Levent Alp\"oge 与 Claude 2026-11-20 的原始 Lean~4 形式化证明，"
                r"\texttt{alpo.ge/remark.pdf}）。声明：本文系独立的非官方自然语言解读，未经原形式化证明作者撰写、审阅或背书。"
                r"个人项目声明：本仓库维护者目前就职于 Google；但本仓库及其证明文本、脚本与 PDF 均系作者以个人身份、"
                r"通过个人账号在公开版本的 Gemini~4 系列模型（Antigravity）上独立生成，"
                r"不代表 Google 的立场、工作成果或官方背书，亦未使用任何 Google 内部专有资源。\spacefactor=3000\relax"
            ),
            abstract=(
                r"本文系基于精简可读版 Lean~4 形式化仓库 \texttt{lsernau/grh-lean}（源自 Levent Alp\"oge 与 Claude 2026-11-20 的原始形式化证明）"
                r"独立整理的非官方纯数学自然语言证明导读，给出黎曼猜想（RH）与全体 Dirichlet $L$-函数广义黎曼猜想（GRH）的自包含纯数学阐述。"
                r"证明首先将临界带零点问题归约为单侧加权素数幂余项判准，继而在分圆 CM 域与全正定酉群的迭代 Theta 提升链上构建目标扭转格，"
                r"通过 Poincaré 级数、迭代跷跷板恒等式、CM 形式群 Frobenius 同余与整体大筛法（定理~A 与定理~B）给出上界，"
                r"再结合链行列式分解、单步比较算子消去伪提升与 Ribet/Taylor--Wiles/Selmer/Breuil--Kisin 正则扭转族（定理~C）给出下界。"
                r"两界对消主高度项导出主不等式 $(*)$，进而确立单侧余项幂次衰减与半平面非零定理，最终经函数方程对称性完成 RH 与 GRH 的闭合。"
            ),
            pdftitle="广义黎曼猜想（GRH）自然语言证明",
            pdfauthor="Ye Yu",
        ),
        "en": TargetConfig(
            name="en",
            input_md=REPO_ROOT / "GRH_Proof_EN.md",
            output_tex=LATEX_DIR / "GRH_Proof_EN.tex",
            output_pdf=LATEX_DIR / "GRH_Proof_EN.pdf",
            is_zh=False,
            title="Generalized Riemann Hypothesis (GRH): A Self-Contained Natural-Language Proof",
            short_title="Generalized Riemann Hypothesis (GRH)",
            short_author="LLM-generated, not verified",
            authors=["Ye Yu"],
            thanks=(
                r"Unofficial natural-language exposition and \LaTeX{} typesetting by the repository maintainer (\texttt{yeyu.space}, using Gemini in Antigravity), "
                rf"reconstructed from the streamlined Lean~4 formalization {en_pin} (derived from the 2026-11-20 Lean~4 formalization "
                r"by Levent Alp\"oge and Claude, \texttt{alpo.ge/remark.pdf}). Notice: this is an independent, unofficial exposition and has not been "
                r"authored, reviewed, or endorsed by the upstream formalization authors. "
                r"Personal-project disclosure: the repository maintainer is currently an employee of Google; however, this repository and its expositions, "
                r"scripts, and PDFs were generated independently in a personal capacity using a personal account on public versions "
                r"of the Gemini~4 model family (in Antigravity). It represents no views, work, or official endorsement of Google, "
                r"and uses no proprietary internal resources."
            ),
            abstract=(
                r"This unofficial monograph presents an independent, self-contained natural-language exposition of the proof of the Riemann Hypothesis (RH) "
                r"and the Generalized Riemann Hypothesis (GRH) for all Dirichlet $L$-functions, reconstructed from the streamlined Lean~4 formalization "
                r"\texttt{lsernau/grh-lean} (derived from the 2026-11-20 formalization by Levent Alp\"oge and Claude). After reducing critical-line zeros to a one-sided weighted prime-power remainder criterion, "
                r"the argument constructs a twisted lattice on target algebraic modular forms over iterated theta-lift chains on definite "
                r"unitary groups. Upper bounds from Poincar\'e series, the iterated seesaw identity, formal-group Frobenius congruences, "
                r"and the large sieve (Theorems~A and~B) are matched against lower bounds from chain determinant factorization, false-lift "
                r"elimination via comparison operators, and regular anticyclotomic twisting families constructed via Ribet/Taylor--Wiles/Selmer/Breuil--Kisin "
                r"congruences (Theorem~C). Canceling the dominant height term yields the main inequality $(*)$, establishing the one-sided "
                r"prime-remainder bound, right half-plane nonvanishing, and both RH and GRH."
            ),
            pdftitle="Generalized Riemann Hypothesis (GRH): A Self-Contained Natural-Language Proof",
            pdfauthor="Ye Yu",
        ),
        "corr": TargetConfig(
            name="corr",
            input_md=REPO_ROOT / "GRH_Lean4_Correspondence.md",
            output_tex=LATEX_DIR / "GRH_Lean4_Correspondence.tex",
            output_pdf=LATEX_DIR / "GRH_Lean4_Correspondence.pdf",
            is_zh=False,
            title="Generalized Riemann Hypothesis in Lean 4: Notation Dictionary, Theorem Correspondence, and Background Library Overview",
            short_title="Notation Dictionary and Library Overview",
            short_author="LLM-generated, not verified",
            authors=["Ye Yu"],
            thanks=(
                r"Prepared by the repository maintainer (\texttt{yeyu.space}, using Gemini in Antigravity), based on the streamlined Lean~4 formalization "
                rf"{en_pin}, derived from the original 2026-11-20 formalization by Levent Alp\"oge and Claude "
                r"(\texttt{alpo.ge/remark.pdf}). Notice: this companion is an independent, unofficial reference and has not been authored, "
                r"reviewed, or endorsed by the upstream formalization authors. "
                r"Personal-project disclosure: the repository maintainer is currently an employee of Google; however, this repository and its expositions, "
                r"correspondence manual, scripts, and PDFs were generated independently in a personal capacity using a personal account "
                r"on public versions of the Gemini~4 model family (in Antigravity). It does not represent the views, work, or official "
                r"endorsement of Google, and uses no proprietary internal resources."
            ),
            abstract=(
                r"This companion reference documents the exact correspondence between the self-contained natural-language proof of RH and "
                r"Dirichlet GRH (Part~1) and the streamlined Lean~4 formalization \texttt{lsernau/grh-lean} (803 \texttt{.lean} files, "
                r"299,902 effective lines of code). It provides a complete symbol-to-identifier dictionary, a theorem-by-theorem mapping and "
                r"full file inventory across \texttt{src/Statements.lean}, \texttt{src/Main.lean}, and all 306 files of \texttt{src/New/} "
                r"(122,410 effective lines), a technical overview of all 16 foundational domains in \texttt{src/Lib/} (495 files, 177,492 "
                r"effective lines, including the zero-axiom \texttt{Lib/Speed} setup), and verification records covering the minimal "
                r"three-file trusted statement boundary and independent \texttt{con-leche} kernel replay."
            ),
            pdftitle="Generalized Riemann Hypothesis in Lean 4: Notation Dictionary, Theorem Correspondence, and Background Library Overview",
            pdfauthor="Ye Yu",
        ),
    }


def build_preamble(cfg: TargetConfig) -> str:
    zh_block = ""
    if cfg.is_zh:
        zh_block = r"""
% --- Chinese Typography (xeCJK, preserving Latin Modern Roman) ---
\usepackage[CJKmath=true]{xeCJK}
\xeCJKsetup{
  PunctStyle = quanjiao,
  AllowBreakBetweenPuncts = true,
  CJKecglue = {\hskip 0.20em plus 0.08em minus 0.04em}
}
\setCJKmainfont[
  BoldFont = {Songti SC Bold},
  ItalicFont = {Songti SC Regular},
  ItalicFeatures = {FakeSlant=0.16},
  BoldItalicFont = {Songti SC Bold},
  BoldItalicFeatures = {FakeSlant=0.16}
]{Songti SC}
\setCJKmonofont[Scale=0.86]{Hiragino Sans GB W3}
"""

    sec_override = ""
    if cfg.is_zh:
        sec_override = r"""
\makeatletter
\def\section{\@startsection{section}{1}\z@{.7\linespacing\@plus\linespacing}{.5\linespacing}{\normalfont\bfseries\centering}}
\def\subsection{\@startsection{subsection}{2}\z@{.65\linespacing\@plus.4\linespacing}{.28\linespacing}{\normalfont\bfseries}}
\def\subsubsection{\@startsection{subsubsection}{3}\z@{.5\linespacing\@plus.3\linespacing}{.22\linespacing}{\normalfont\bfseries\small}}
\makeatother
\renewcommand{\contentsname}{目录}
\renewcommand{\abstractname}{摘要}
"""
    else:
        sec_override = r"""
\makeatletter
\def\subsection{\@startsection{subsection}{2}\z@{.65\linespacing\@plus.4\linespacing}{.28\linespacing}{\normalfont\bfseries}}
\def\subsubsection{\@startsection{subsubsection}{3}\z@{.5\linespacing\@plus.3\linespacing}{.22\linespacing}{\normalfont\bfseries\small}}
\makeatother
"""

    if cfg.is_zh:
        thm_block = r"""
% --- amsthm Theorem / Proof Environments (ZH upright Songti body) ---
\newtheoremstyle{zhplain}%
  {6pt plus 2pt minus 2pt}%
  {6pt plus 2pt minus 2pt}%
  {\normalfont}%
  {0pt}%
  {\bfseries}%
  {：}%
  {0.4em}%
  {\thmname{#1}\thmnote{ #3}}
\theoremstyle{zhplain}
\newtheorem*{theorem*}{定理}
\newtheorem*{proposition*}{命题}
\newtheorem*{lemma*}{引理}
\newtheorem*{corollary*}{推论}
\newtheorem*{definition*}{定义}
\newtheorem*{remark*}{注}
\renewcommand{\proofname}{证明}
"""
    else:
        thm_block = r"""
% --- amsthm Theorem / Proof Environments (EN/Corr standard AMS styles) ---
\newtheoremstyle{enplain}%
  {6pt plus 2pt minus 2pt}%
  {6pt plus 2pt minus 2pt}%
  {\itshape}%
  {0pt}%
  {\bfseries}%
  {.}%
  {0.5em}%
  {\thmname{#1}\thmnote{ #3}}
\newtheoremstyle{endefinition}%
  {6pt plus 2pt minus 2pt}%
  {6pt plus 2pt minus 2pt}%
  {\normalfont}%
  {0pt}%
  {\bfseries}%
  {.}%
  {0.5em}%
  {\thmname{#1}\thmnote{ #3}}
\newtheoremstyle{enremark}%
  {6pt plus 2pt minus 2pt}%
  {6pt plus 2pt minus 2pt}%
  {\normalfont}%
  {0pt}%
  {\itshape}%
  {.}%
  {0.5em}%
  {\thmname{#1}\thmnote{ #3}}
\theoremstyle{enplain}
\newtheorem*{theorem*}{Theorem}
\newtheorem*{proposition*}{Proposition}
\newtheorem*{lemma*}{Lemma}
\newtheorem*{corollary*}{Corollary}
\theoremstyle{endefinition}
\newtheorem*{definition*}{Definition}
\theoremstyle{enremark}
\newtheorem*{remark*}{Remark}
"""

    linespread = "1.24" if cfg.is_zh else "1.16"
    if cfg.is_zh:
        footer_stamp_tex = r"\normalfont\scriptsize\rlap{LLM 生成（未经验证） / \textit{LLM-generated, not verified}}\hfil\thepage\hfil"
    else:
        footer_stamp_tex = r"\normalfont\scriptsize\rlap{\textit{LLM-generated, not verified}}\hfil\thepage\hfil"

    return rf"""\documentclass[11pt]{{amsart}}

% --- Page Geometry (16.0cm textwidth) ---
\usepackage[a4paper, margin=2.5cm, headsep=14pt, footskip=24pt]{{geometry}}

% --- Mathematics & Symbols ---
\usepackage{{amsmath,amssymb,mathtools,mathrsfs,stmaryrd}}
\allowdisplaybreaks[2]

% --- Fonts: Default Latin Modern Roman + Menlo + STIXGeneral Cyrillic Ш ---
\usepackage[no-math]{{fontspec}}
\setmonofont[Scale=0.83]{{Menlo}}
\newfontfamily\cyrfont{{STIXGeneral}}[
  Path=/System/Library/Fonts/Supplemental/,
  Extension=.otf,
  UprightFont=STIXGeneral
]
\newcommand{{\Sha}}{{\text{{\cyrfont Ш}}}}
{zh_block}
% --- Tables, Layout, Spacing, TikZ (Pure Monochrome AMS) ---
\usepackage{{booktabs,longtable,array,ragged2e,needspace,float,enumitem,tikz}}
\usetikzlibrary{{arrows.meta,positioning}}
\setlength{{\RaggedRightRightskip}}{{0pt plus 1fil}}
\raggedbottom

% --- Hyperref (Monochrome hidelinks) ---
\usepackage[
  hidelinks,
  unicode=true,
  bookmarks=true,
  bookmarksdepth=3,
  pdftitle={{{cfg.pdftitle}}},
  pdfauthor={{{cfg.pdfauthor}}}
]{{hyperref}}

% --- AMS bottomnumbers & firstpage pagestyles (per-page LLM disclaimer stamp) ---
\makeatletter
\newcommand*{{\grh@footer}}{{{footer_stamp_tex}}}
\newcommand*{{\ps@bottomnumbers}}{{%
  \ps@headings
  \let\grh@oddhead\@oddhead
  \let\grh@evenhead\@evenhead
  \def\@oddhead{{{{\let\thepage\@empty\grh@oddhead}}}}%
  \def\@evenhead{{{{\let\thepage\@empty\grh@evenhead}}}}%
  \def\@oddfoot{{\grh@footer}}%
  \let\@evenfoot\@oddfoot
}}
\g@addto@macro\ps@firstpage{{%
  \def\@oddfoot{{\grh@footer}}%
  \let\@evenfoot\@oddfoot
}}
\makeatother

% --- Paragraph & Code Macros ---
\setlength{{\parindent}}{{0pt}}
\setlength{{\parskip}}{{4.5pt plus 1.5pt minus 1pt}}
\linespread{{{linespread}}}
\emergencystretch=18em
\tolerance=3500

\DeclareRobustCommand{{\leancode}}[1]{{%
  {{\normalfont\ttfamily\footnotesize\spaceskip=0.28em plus 0.06em minus 0.03em\relax #1}}%
}}
{sec_override}{thm_block}
% --- List & Monochrome Remark Block Spacing ---
\setlist[enumerate]{{leftmargin=1.8em, itemsep=2.5pt, parsep=2pt, topsep=4pt}}
\setlist[itemize]{{leftmargin=1.5em, itemsep=2pt, parsep=2pt, topsep=4pt}}

\newenvironment{{amsremark}}{{%
  \par\medskip\begin{{quote}}\small\RaggedRight
}}{{%
  \par\end{{quote}}\medskip
}}
"""


def render_document(cfg: TargetConfig, extracted_title: str, body_tex: str) -> str:
    doc_title = cfg.title
    if cfg.name in ("zh", "en") and extracted_title:
        doc_title = convert_inline(extracted_title)

    if cfg.short_author and len(cfg.authors) == 1:
        authors_tex = rf"\author[{cfg.short_author}]{{{cfg.authors[0]}}}"
    else:
        authors_tex = "\n".join(rf"\author{{{a}}}" for a in cfg.authors)
    preamble = build_preamble(cfg)
    toc_sec_skip = "0.5pt" if cfg.name == "corr" else "4pt"
    toc_sub_font = r"\footnotesize" if cfg.name == "corr" else r"\small"
    toc_spread = "0.90" if cfg.name == "corr" else ("1.15" if cfg.is_zh else "1.08")

    pin_tex = _upstream_pin_tex(is_zh=cfg.is_zh)
    if cfg.is_zh:
        disclaimer_text = (
            r"\textbf{重要免责声明（LLM 生成文本——未经数学专业审校）。} "
            r"本项目整理者不具备超过本科水平的数学能力，并未对文本内容进行认真审核，"
            r"对自然语言内容的准确性、忠实性与正确性不作任何保证。本文本由大语言模型（LLM）生成，"
            r"可能存在逻辑错误、遗漏或误译；其为非官方文本，亦未经原形式化证明作者审阅或背书。"
            r"\textbf{整个项目中唯一具有确定性的部分，仅限于底层 Lean~4 形式化证明代码已成功编译并通过 Lean 内核验证（仅依赖三条标准公理）。} "
            rf"\textbf{{上游源码锚定：}}{pin_tex}。"
        )
    else:
        disclaimer_text = (
            r"\textbf{IMPORTANT DISCLAIMER (LLM-Generated Text --- Not Audited by a Mathematician).} "
            r"The repository maintainer has no mathematical training beyond the undergraduate level, "
            r"has not carefully reviewed or audited this text, and offers no guarantee of its accuracy, "
            r"faithfulness, completeness, or correctness. This natural-language text was generated by large "
            r"language models (LLMs) and may contain logical errors, omissions, or mistranslations; it is "
            r"unofficial and has not been reviewed or endorsed by the upstream formalization authors. "
            r"\textbf{The only established and certain fact in this project is that the underlying Lean~4 "
            r"formal verification compiles and passes the Lean kernel verifier (using only the three standard axioms).} "
            rf"\textbf{{Pinned Upstream Basis:}} {pin_tex}."
        )

    disclaimer_box = (
        "\n\\par\\vspace{4pt}\n"
        "\\noindent\\fbox{\\parbox{\\dimexpr\\textwidth-2\\fboxsep-2\\fboxrule\\relax}"
        "{\\footnotesize\\emergencystretch=1.5em\n"
        + disclaimer_text
        + "\n}}\n\\par\\vspace{6pt}\n"
    )

    companion_box = ""
    if cfg.name == "en":
        companion_text = (
            r"\textbf{Companion Lean~4 Correspondence \& Lookup Guide.} "
            r"This document intentionally omits Lean identifiers for mathematical readability. "
            r"A companion file in the same repository (\texttt{github.com/sdyy1990/riemann-hypothesis}), "
            r"\texttt{GRH\_Lean4\_Correspondence.pdf} (and \texttt{.md}), maps this exposition to the upstream "
            r"Lean~4 codebase \texttt{lsernau/grh-lean} (803 files, 299,902 effective lines): "
            r"\textbf{(1)~By symbol or parameter:} consult \S1 (\emph{Global Mathematical Notation to Lean~4 Dictionary}) "
            r"for exact Lean identifiers and defining files; "
            r"\textbf{(2)~By section, theorem, or proposition:} Part~1 \S$k$ maps directly to Companion \S$2.k$ "
            r"($k = 1,\dots,7$: \S2.1 main statements, \S2.2 analytic reduction, \S2.3 admissible data \& heights, "
            r"\S2.4 main closure, and \S2.5--\S2.7 Theorems~A--C) with file paths in \texttt{src/Statements.lean}, "
            r"\texttt{src/Main.lean}, and \texttt{src/New/}; "
            r"\textbf{(3)~Library \& verification:} see \S3 for the 16-domain \texttt{src/Lib/} index and \S4 for "
            r"the 3-file Trusted Computing Base and kernel replay logs. "
            r"\emph{Note: the companion document is likewise LLM-generated and not human-audited; use it as a "
            r"navigation index and verify claims directly in the Lean~4 source.}"
        )
        companion_box = (
            "\\noindent\\fbox{\\parbox{\\dimexpr\\textwidth-2\\fboxsep-2\\fboxrule\\relax}"
            "{\\footnotesize\\emergencystretch=1.5em\n"
            + companion_text
            + "\n}}\n\\par\\vspace{6pt}\n"
        )
    elif cfg.name == "zh":
        companion_text = (
            r"\textbf{配套 Lean~4 定理与源码对照查询指南。} "
            r"为保持纯数学可读性，本文正文不含 Lean~4 标识符与文件路径。同一仓库（\texttt{github.com/sdyy1990/riemann-hypothesis}）"
            r"旁配有技术对照文档 \texttt{GRH\_Lean4\_Correspondence.pdf}（及 \texttt{.md}），将本文逐项映射至上游精简版 "
            r"Lean~4 源码库 \texttt{lsernau/grh-lean}（803 个文件、299,902 行有效代码），可按以下方式快速定位："
            r"\textbf{（1）按数学符号或参数查：}查对照文档第~1 节（全局符号---Lean~4 词典），直接获取精确标识符与定义文件；"
            r"\textbf{（2）按章节、定理或命题编号查：}本文第~$k$ 节与对照文档第~$2.k$ 节一一对应（$k=1,\dots,7$：第~2.1 节主定理，"
            r"第~2.2 节解析归约，第~2.3 节容许数据与高度，第~2.4 节主不等式闭合，第~2.5--2.7 节对应定理~A、B、C），"
            r"可直接跳转至 \texttt{src/Statements.lean}、\texttt{src/Main.lean} 与 \texttt{src/New/} 对应模块；"
            r"\textbf{（3）查基础库与内核校验：}见第~3 节（\texttt{src/Lib/} 十六大领域索引）与第~4 节（三文件可信计算基与独立内核重放日志）。"
            r"\emph{注：对照文档同样由 LLM 生成且未经人工审核，仅作检索索引使用，任何数学断言请直接以 Lean~4 源码为准。}"
        )
        companion_box = (
            "\\noindent\\fbox{\\parbox{\\dimexpr\\textwidth-2\\fboxsep-2\\fboxrule\\relax}"
            "{\\footnotesize\\emergencystretch=1.5em\n"
            + companion_text
            + "\n}}\n\\par\\vspace{6pt}\n"
        )

    return (
        preamble
        + rf"""
\begin{{document}}
\pagestyle{{bottomnumbers}}

\title[{cfg.short_title}]{{{doc_title}}}
{authors_tex}
\thanks{{{cfg.thanks}}}
\date{{}}

\begin{{abstract}}
{cfg.abstract}
\end{{abstract}}

\maketitle
{disclaimer_box}{companion_box}
\setcounter{{secnumdepth}}{{0}}
\setcounter{{tocdepth}}{{2}}
\makeatletter
\renewcommand{{\l@section}}{{\@tocline{{1}}{{{toc_sec_skip}}}{{0pt}}{{}}{{\small\bfseries}}}}
\renewcommand{{\l@subsection}}{{\@tocline{{2}}{{0pt}}{{1.4em}}{{0pt}}{{{toc_sub_font}}}}}
\makeatother
{{\linespread{{{toc_spread}}}\selectfont
\tableofcontents
}}
\clearpage

"""
        + body_tex
        + "\n\\end{document}\n"
    )


def _resolve_source_date_epoch(cli_epoch: Optional[str]) -> str:
    raw = cli_epoch if cli_epoch is not None else os.environ.get("SOURCE_DATE_EPOCH")
    raw = (raw or DEFAULT_SOURCE_DATE_EPOCH).strip()
    try:
        val = int(raw)
    except ValueError as exc:
        raise ValueError(f"Invalid SOURCE_DATE_EPOCH {raw!r}: expected integer Unix timestamp") from exc
    return str(val)


def _get_pdf_page_count(pdf_path: Path) -> Optional[int]:
    pdfinfo_bin = shutil.which("pdfinfo")
    if pdfinfo_bin is None and Path("/opt/homebrew/bin/pdfinfo").is_file():
        pdfinfo_bin = "/opt/homebrew/bin/pdfinfo"
    if pdfinfo_bin is None:
        return None
    proc = subprocess.run([pdfinfo_bin, str(pdf_path)], capture_output=True, text=True)
    if proc.returncode != 0:
        return None
    m = re.search(r"^Pages:\s*(\d+)\s*$", proc.stdout, flags=re.MULTILINE)
    return int(m.group(1)) if m else None


def compile_target(
    cfg: TargetConfig,
    tex_only: bool = False,
    copy_root: bool = False,
    source_date_epoch: Optional[str] = None,
) -> None:
    if not cfg.input_md.exists():
        raise FileNotFoundError(f"Missing input markdown: {cfg.input_md}")

    text = cfg.input_md.read_text(encoding="utf-8")
    lines = text.splitlines()
    extracted_title, body_tex = build_latex_body(
        lines,
        is_zh=cfg.is_zh,
        enable_theorems=True,
        include_pillar_figures=(cfg.name in ("en", "zh")),
    )
    full_tex = render_document(cfg, extracted_title, body_tex)

    cfg.output_tex.parent.mkdir(parents=True, exist_ok=True)
    cfg.output_tex.write_text(full_tex, encoding="utf-8")
    print(
        f"[{cfg.name}] Wrote {cfg.output_tex} "
        f"({len(full_tex)} chars, {len(full_tex.splitlines())} lines)"
    )

    if tex_only:
        return

    epoch = _resolve_source_date_epoch(source_date_epoch)
    env = os.environ.copy()
    env["SOURCE_DATE_EPOCH"] = epoch

    cmd = ["tectonic", "-X", "compile", cfg.output_tex.name]
    print(f"[{cfg.name}] Running: {' '.join(cmd)} (cwd={LATEX_DIR}, SOURCE_DATE_EPOCH={epoch})")
    proc = subprocess.run(
        cmd,
        cwd=str(LATEX_DIR),
        env=env,
        capture_output=True,
        text=True,
    )
    log_path = LATEX_DIR / f"compile_{cfg.name}.log"
    combined_log = (proc.stdout or "") + "\n" + (proc.stderr or "")
    log_path.write_text(combined_log, encoding="utf-8")

    if proc.returncode != 0:
        print(combined_log, file=sys.stderr)
        raise RuntimeError(f"[{cfg.name}] tectonic exited with code {proc.returncode}")

    # Check typography diagnostics in tectonic output
    missing_chars = [l for l in combined_log.splitlines() if "Missing character" in l]
    overfull = [l for l in combined_log.splitlines() if "Overfull \\hbox" in l]
    underfull_bad = [
        l for l in combined_log.splitlines() if "Underfull \\hbox" in l and "badness 10000" in l
    ]
    pdf_bytes = cfg.output_pdf.read_bytes()
    sha256 = hashlib.sha256(pdf_bytes).hexdigest()
    size_bytes = len(pdf_bytes)
    page_count = _get_pdf_page_count(cfg.output_pdf)
    pages_str = f", Pages: {page_count}" if page_count is not None else ""
    print(
        f"[{cfg.name}] Compiled {cfg.output_pdf} | "
        f"Missing chars: {len(missing_chars)}, "
        f"Overfull hbox: {len(overfull)}, "
        f"Underfull (10000): {len(underfull_bad)}"
    )
    print(
        f"[{cfg.name}] SOURCE_DATE_EPOCH={epoch} | "
        f"Size: {size_bytes:,} bytes{pages_str} | SHA-256: {sha256}"
    )
    for w in missing_chars + overfull + underfull_bad:
        print(f"  WARN: {w}")

    if copy_root:
        root_pdf = REPO_ROOT / cfg.output_pdf.name
        shutil.copy2(cfg.output_pdf, root_pdf)
        print(f"[{cfg.name}] Copied PDF to {root_pdf}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Compile GRH Markdown files to AMS LaTeX/PDF.")
    parser.add_argument(
        "--target",
        choices=["zh", "en", "corr", "all"],
        required=True,
        help="Target document to compile (zh, en, corr, or all).",
    )
    parser.add_argument(
        "--tex-only",
        action="store_true",
        help="Generate .tex only without running tectonic.",
    )
    parser.add_argument(
        "--copy-root",
        action="store_true",
        help="Copy compiled PDF to repository root.",
    )
    parser.add_argument(
        "--source-date-epoch",
        type=str,
        default=None,
        help=(
            "Unix timestamp for deterministic PDF metadata "
            f"(defaults to SOURCE_DATE_EPOCH env or {DEFAULT_SOURCE_DATE_EPOCH} for {UPSTREAM_COMMIT_DATE}T00:00:00Z)."
        ),
    )
    args = parser.parse_args()

    configs = get_target_configs()
    targets = ["zh", "en", "corr"] if args.target == "all" else [args.target]
    for t in targets:
        compile_target(
            configs[t],
            tex_only=args.tex_only,
            copy_root=args.copy_root,
            source_date_epoch=args.source_date_epoch,
        )


if __name__ == "__main__":
    main()
