# When does a distinction matter for survival?

**Aleksey Salkutsan** · Observable Difference, OD-02.4 · Preprint v6 · 26 December 2026

[DOI 10.5281/zenodo.25657166](https://doi.org/10.5281/zenodo.25657166) · [Read the paper](OD-02-4-preprint.pdf) · [Read the Markdown source](PREPRINT.md) · [Try the example](en.html) · [Русский пример](index.html)

A deterministic system observes a signal and spends a resource at each step. Given a partial log, when can we prove that removing a sensor destroys the guarantee of survival? For fixed observation partitions and independently fillable cells, a minimal positive certificate contains exactly n + m entries whenever a certificate exists. This counts retained entries. Finding them may take more trials.

The paper has eight pages. Page 1 gives the example and the AI disclosure. Pages 2–5 contain the results and enumeration. Page 6 discusses related work and limits. Page 7 distinguishes the three verdicts, and page 8 lists references and reproduction details. The paper has not been peer reviewed. Independent replication and research priority remain open.

## Reproduce from a fresh extraction

The core checks use Bash, Python 3.9 or later with the standard library, and Lean 4.31.0-rc1. Install the toolchain named in [lean-toolchain](lean-toolchain) before going offline. Node.js 18 or later is needed for the interactive logic tests. Run these commands from the directory containing this file.

```sh
shasum -a 256 -c SHA256SUMS
bash verify.sh
node check-ui.js
```

On Linux, `sha256sum -c SHA256SUMS` is an alternative to the first command. Check the manifest first. The proof script regenerates Audit.lean and verification.log and writes compiled modules in the extracted directory. The supplied log records one local run. A different platform may change its text.

| Program | What to check | Expected result |
|---|---|---|
| [experiment.py](experiment.py) | All 19,683 logs × 7 strict ordered refinement pairs in the 3 × 3 model | 137,781 comparisons. Necessary in all completions for 4,092, in none for 61,481, in some for 72,208. |
| [compression.py](compression.py) | Delete entries individually and restore each before the next test | 372, 1,350, 1,674, and 696 certificates of sizes 6 through 9, respectively. Exactly the six-entry cases are minimal. |
| [count.py](count.py) | Truth-table enumeration against the counting formula | 62 partition-pair tests across six table sizes. The 3 × 3 total is 372 pairs of a log and a partition comparison. |
| [verify.sh](verify.sh) | Rebuild six dependency modules and seven result modules, then check the declared axioms of 49 named results | The allowed dependencies are propext, Classical.choice, and Quot.sound. Warnings fail the build. |
| [check-ui.js](check-ui.js) | Compare both language versions on all 729 logs of the 2 × 3 example. Check the Russian reader’s additional parity example. | 729 log comparisons and eight sensor masks. This checks JavaScript logic without a browser. |

The expected data are [census.json](census.json), [compression.json](compression.json), and [counts.json](counts.json). No external datasets or credentials are required.

## Proof map

| Claim | Sources |
|---|---|
| Survival criterion and worst-case sequence | [TMI/Continuation.lean](TMI/Continuation.lean), [Value.lean](Value.lean) |
| Extreme-completion criterion and examples | [Value.lean](Value.lean), [Channels.lean](Channels.lean) |
| Selecting distinct sufficient cells | [Witness.lean](Witness.lean) |
| Minimality, counting formula and seven labeled cases | [Counting.lean](Counting.lean), [Formula.lean](Formula.lean), [Three.lean](Three.lean) |
| Existence of a favorable completion and ambiguity | [Verdict.lean](Verdict.lean) |

## Rebuild the reading copy

The PDF is already included. To reproduce it, install the optional packages in [requirements-pdf.txt](requirements-pdf.txt). Set OD_FONT_DIR to a directory containing licensed copies of Georgia.ttf, Georgia Bold.ttf, Georgia Italic.ttf, Arial.ttf, Arial Bold.ttf, and Arial Unicode.ttf. The default is the macOS Supplemental fonts directory. No standalone fonts are distributed.

```sh
python3 render.py
python3 check_pdf.py
```

The check covers the author, first-page disclosure, bookmarks, internal citations, six reference URLs, key results, and page bounds. The renderer fixes the build timestamp to 26 December 2026. Other font files or tool versions may change the PDF checksum.

## Provenance and disclosure

This article was written with the help of generative AI tools from OpenAI, including Codex. These tools also assisted with translation, proofreading, formalizing proofs in Lean, and writing the Python verification programs.

[TMI/ActivationRelicTwoAxisTime.lean](TMI/ActivationRelicTwoAxisTime.lean) is an unchanged module from the [TMI-Lean Formal Library](https://github.com/kernelpanic888/TMI-Lean-Formal-Library). Its [Apache 2.0 license](TLFL-LICENSE) is included. The five other TMI modules come from earlier stages of the Observable Difference series. The upstream license is not a blanket license for this article or the newly authored material.

## Citation and licenses

Aleksey Salkutsan (2026). *When does a distinction matter for survival? Identifying an essential sensor from incomplete action logs*. Observable Difference, OD-02.4, preprint v6. [10.5281/zenodo.25657166](https://doi.org/10.5281/zenodo.25657166) · [Versioned source](https://github.com/kernelpanic888/observable-difference-survival/releases/tag/v6) · [BibTeX](citation.bib) · [Citation File Format](CITATION.cff).

© 2026 Aleksey Salkutsan. The article, documentation, explanatory text, and published results (including the three JSON files) are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). When reusing these materials, credit the author, link to the license, and indicate any changes.

All original software, including the Lean proofs, Python programs, JavaScript and shell scripts, is licensed under the [Apache License 2.0](LICENSE). In both HTML readers, the prose, labels, and result descriptions are covered by CC BY 4.0. The HTML structure, CSS, and JavaScript are covered by Apache-2.0. See [NOTICE](NOTICE) and the [original TLFL notice](TLFL-LICENSE). Third-party works and fonts retain their own terms.
