# When does a sensor matter for survival? A direct test and exact query bounds

**Aleksey Salkutsan · Observable Difference, OD-02.4 · Preprint v7 · 26 December 2026**

[Read the paper](OD-02-4-v7.pdf) · [LaTeX source](OD-02-4-v7.tex) · [DOI 10.5281/zenodo.25658670](https://doi.org/10.5281/zenodo.25658670) · [Release](https://github.com/kernelpanic888/observable-difference-survival/releases/tag/v7) · [BibTeX](citation.bib)

Can the loss of a sensor destroy a survival guarantee in some completion of an incomplete action log? A direct test gives all three verdicts in O(nm) time for independently fillable entries. We also count how often a deterministic decision tree must read the entire log. For m ≥ 2 actions and h ≥ 1 coarse blocks merging fine classes, the minimum on zero-or-unknown logs is **m^h − 1 full inputs for each answer**. The same tree attains both minima.

[The main theorem](ExactQueries.lean) · [The construction and the signed sum](HardInputs.lean) · [Verification log](verification.log)

This is a preprint. Peer review and independent replication remain open. OpenAI tools, including Codex, assisted with mathematical analysis, proof development, drafting, translation, editing, literature searches and code. The paper discloses their use.

The [public v6 preprint](https://doi.org/10.5281/zenodo.25657166) supplies the original definitions, the universal test, the counting results and the policy enumeration baseline. Version 7 replaces policy enumeration in the existence test with a direct criterion and adds the decision-tree results.

## Reproduce the checks

Use a POSIX shell with Bash, Python 3.9 or later and the installed Lean toolchain in [lean-toolchain](lean-toolchain), Lean 4.31.0-rc1. The checks use the Python standard library and Lean core. No datasets, network calls or installed mathematics library are needed after installing those tools.

From the extracted directory run `bash verify.sh`. It checks SHA-256 digests, copies the sources into a fresh temporary directory, builds the modules with warnings treated as errors, checks the theorem inventory, and audits dependencies. It runs the Lean executable examples, regenerates four JSON reports and rechecks the v6 enumerations. If the launcher is elan, install the pinned toolchain first. The encoded signs and the three-valued log conventions are described in the respective scripts.

A successful run reports 242 named theorems in the TMI.Value namespace (49 carried over from v6 and 193 added in v7). The audit permits only propext, Classical.choice and Quot.sound. All six earlier TMI dependencies are rebuilt. Their internal declarations are outside that count. The check of imported axioms concerns the transitive dependencies of the audited results.

To rebuild the paper separately, run `tectonic OD-02-4-v7.tex` with the required resources cached, or compile the source with a LaTeX installation that includes elsarticle. Build in a separate directory to preserve the deposited PDF and its checksum.

## From the paper to Lean

| Mathematical assertion | Source and entry point |
|---|---|
| Survival on all finite sequences and the original meaning of a sensor | [TMI/Continuation.lean](TMI/Continuation.lean), [Value.lean](Value.lean), continuation_iff, bridge, loss_iff |
| All completions and the earlier policy search | [Value.lean](Value.lean), certificate_iff, and [Verdict.lean](Verdict.lean), possible_iff_policy |
| The local criterion, including the two-label case | [LocalTest.lean](LocalTest.lean), split_options and local_gap_iff |
| Realization of any admissible tuple of masks | [Realize.lean](Realize.lean), masks_realizable, coarse_mask |
| Existence, agreement with v6 and the other verdicts | [Realize.lean](Realize.lean), direct_exact, direct_policy, direct_ambiguous, direct_excluded |
| Executable tests on grouped input | [MaskCheck.lean](MaskCheck.lean), gapB_exact, directB_exact, certainB_exact |
| Exact answer for every verdict, and a cost statement for the same grouping | [Grouped.lean](Grouped.lean), verdictB_exact and grouped_result |
| Reads and action-slot visits of the full-pass schedule | [ScanCost.lean](ScanCost.lean), scan_trace_cells, scan_cost_exact, scan_cost_input |
| At least (n−1)m probes on a complete input, for the discrete/indiscrete pair | [Lower.lean](Lower.lean), lower_possible |
| Cancellation and the concrete zero-or-unknown cube | [SignedLeaves.lean](SignedLeaves.lean), signed_short_sum, and [Cube.lean](Cube.lean), cube_logs_spec, cube_signed, cube_optimal |
| First-hit tree, terminal suffix search and semantics | [TreeDefs.lean](TreeDefs.lean), [TreeSem.lean](TreeSem.lean), play_exact, idle_exact |
| Counts and weights of complete runs with a fixed exterior assignment | [Profile.lean](Profile.lean), pcProbe, [WordCount.lean](WordCount.lean), pcPlay, tokenCount, [Idle.lean](Idle.lean), idle_pc |
| Arbitrary nonempty forbidden families, Lemma 4 | [Relabel.lean](Relabel.lean), [Normalize.lean](Normalize.lean), normalize_words, [Forbidden.lean](Forbidden.lean), forbidden_words |
| Active blocks, masks and the count of forbidden words | [Partition.lean](Partition.lean), layout_exists, [BlockWords.lean](BlockWords.lean), block_exact, block_count |
| From compressed bits to the original cells | [LiftTree.lean](LiftTree.lean), lift_full_iff, lift_tight |
| Explicit optimal tree and signed sum, Lemma 3 | [HardInputs.lean](HardInputs.lean), hard_correct, hard_tight, hard_signed_formula, [ParityEval.lean](ParityEval.lean), parity_eval |
| Simultaneous optima in Theorem 2 | [Achieve.lean](Achieve.lean), JointMin, [ExactQueries.lean](ExactQueries.lean), exact_queries |
| Full ternary alphabet, worst-case depth for either task | [Depth.lean](Depth.lean), possible_depth, verdict_depth |

The Lean names MustAt and MayAt denote the paper's K and P. The generic predicate B in LocalTest is the upper mask P. The letter B in the forbidden-word lemma instead denotes a set of words. A block is represented by a row x, and InBlock describes the fine labels occurring in its coarse block. FreeAt, Shared and Options describe the free labels, I and U.

The semantic results allow unused labels. Grouped requires correct class contents, correct lists of labels per represented block and coverage of the rows. To count distinct rows and actions use complete duplicate-free enumerations, with grouping a permutation of the input. Phase counts refer to the explicit full-pass schedule. They do not measure the runtime of the executable Lean specification, which can recompute masks. The fused Python implementation has been compared with enumeration and the schedule, without a verified compilation or refinement proof.

## Reading the exact-count proof

Start at `exact_queries`. The inputs are two maps on the same contexts, with refinement, an exhaustive row list and a duplicate-free exhaustive action list. Unused labels are allowed. The predicate `Merged` counts a coarse label if it contains two contexts with different fine labels. For m ≥ 2 actions and h ≥ 1 such labels the conclusion is `JointMin` at m^h − 1. Its first clause selects one correct tree before quantifying over the two answers. Its second clause applies to every correct competitor, including trees that query a cell more than once. `FullBinary` identifies logs on which the tree returns a given answer and visits every coordinate. `ExactCount` counts these logs without duplication. The identities of those logs may depend on the tree.

On the binary cube a question mark is encoded by `none` and a zero by `some false`. Compression makes one bit for each fine class and action. The forbidden singleton patterns are the m^h words constant on each active block. The stopping rule omits the last probe on the distinguished word. Each of the remaining words contributes one full input per answer. The unique full lift of a compressed bit adds one question mark per source cell except the last. Thus the number of question marks on a full input is m(n−k)+k for no and one more for yes. Cancelling incomplete paths gives the signed sum in equation (3). The paper also evaluates the same sum directly by grouping inputs with the same compressed matrix.

The higher-level definitions [BinaryBase.lean](BinaryBase.lean) and [Achieve.lean](Achieve.lean) keep correctness, input counts and signs separate. In particular, `hard_signed_formula` uses the completion predicate itself to select logs. The signed count is derived from the witness and cancellation, independently of the direct sum over compressed matrices.

## Reproduce the examples and enumerations

For the example in Section 1 run the following in Python from this directory.

```python
from direct import classify
first = [1, 0, 0, 0, 1, -1]
second = [1, 0, -1, 0, 1, -1]
for cells in (first, second):
    print(classify(cells, 3, [0, 1], [0, 0]))
# ScanResult(verdict='certain', visits=30)
# ScanResult(verdict='ambiguous', visits=30)
```

[direct.py](direct.py) accepts a row-major log with −1 for unknown, 0 for loss and 1 for safe. Labels are integers from 0 to n−1. It checks that fine labels determine coarse labels. With n rows, k fine classes, b coarse blocks and m actions, the visit count is (n+3k+2b)m. One visit can update multiple constant-size flags.

| Independent comparison | Coverage |
|---|---|
| [Examples.lean](Examples.lean) | The executable Lean verdict versus complete policies and fillings on 5,913 cases across nine strict pairs. |
| [check_direct.py](check_direct.py) | All 445,500 log–pair cases for the six strict sizes in Table 1, plus 4,008 boundary cases. Checks individual answers, read order and visit counts. See [direct-results.json](direct-results.json). |
| [check_parity.py](check_parity.py) | Signed sums on 107 strict pairs and 76 boundary pairs, 262,782 log–pair cases. See [parity-results.json](parity-results.json). |
| [hard_inputs.py](hard_inputs.py) | Adaptive tree against the subset-OR reference on 204,304 log–pair cases. Checks separate full-read counts and the number of question marks on those inputs. See [hard-results.json](hard-results.json). |
| [check_words.py](check_words.py) | All 789 nonempty forbidden families over the five indicated shapes. Both counts and all 49,322 answers are checked. See [word-results.json](word-results.json). |

These suites overlap. The signed sum and adaptive checks use the same subset-OR reference. They are local verification runs. The fully queried count on the binary restriction is a minimum over trees for each fixed partition pair. The identity of those inputs can change with the tree.

## Earlier examples

The [v6 paper](OD-02-4-preprint.pdf), its [Markdown source](PREPRINT.md) and the [English](en.html) and [Russian](index.html) examples are retained for existing links. The older PDF tools (render.py, check_pdf.py and requirements-pdf.txt) concern v6 only. The optional command `node check-ui.js` checks the earlier interactive examples. The [v6 release](https://github.com/kernelpanic888/observable-difference-survival/releases/tag/v6) preserves the original distribution.

## Formal boundary and reuse

The proof constructs a mathematical tree using classical decidability of predicates. Its full-input counts are exact on the two-symbol restriction. For unrestricted ternary logs the verified optimum is the worst-case depth nm. No optimum for the number of fully queried ternary logs is asserted. The separate Python programs are executable examples, with no machine-checked proof that their source implements the Lean trees.

The article discloses the role of OpenAI tools, including Codex, in analysis, drafting, proof development and code generation. Original software and proof sources use Apache 2.0. Explanatory material and results use CC BY 4.0. See [NOTICE](NOTICE), [LICENSE](LICENSE) and [TLFL-LICENSE](TLFL-LICENSE).
