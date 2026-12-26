# When does a distinction matter for survival?
## Identifying an essential sensor from incomplete action logs

**Aleksey Salkutsan**

OD-02.4 · Preprint v6 · 26 December 2026 · Not peer reviewed · [DOI 10.5281/zenodo.25657166](https://doi.org/10.5281/zenodo.25657166) · © 2026 Aleksey Salkutsan · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

**Use of AI.** This article was written with the help of generative AI tools from OpenAI, including Codex. These tools also assisted with translation, proofreading, formalizing proofs in Lean, and writing the Python verification programs.

### Abstract

Can an incomplete action log establish that a system can guarantee survival with a sensor but loses that guarantee without it?

Starting with a finite reserve, the system faces arbitrary sequences of contexts. Each context–action pair has a fixed outcome. Entries report whether the reserve fell. Unknown cells can be filled independently.

We prove that the sensor is essential in every completion exactly when two conditions hold. Group contexts by their signals with the sensor. Each group must have at least one action documented to preserve or increase the reserve in every context in that group. Regroup contexts by their signals without the sensor. In at least one group, every action must have a documented loss somewhere in the group.

Whenever the log certifies necessity, **n + m entries** suffice for n contexts and m actions. No smaller subset suffices. We count minimal certificates and test whether the sensor is essential in at least one completion. We verify the proofs in Lean and exhaustively check small instances in Python. The model assumes survival as its objective.

### 1. Five entries in a log

A sensor distinguishes A from B. Without it, both contexts give the same signal. A plus means the reserve held steady or grew, a minus marks a loss, and a question mark denotes an unknown outcome.

| Context | Action 1 | Action 2 | Action 3 |
|---|---|---|---|
| A | + | − | − |
| B | − | + | ? |

An action is **safe** if it does not reduce a positive reserve. With the sensor, choose action 1 in A and action 2 in B. No action is safe in both contexts because every column contains a minus.

The missing entry at (B, 3) changes neither conclusion. Erase the minus at (A, 3) and action 3 is safe in both contexts in exactly one of four completions. Their probabilities are unknown.

A single loss need not exhaust the reserve. Why do three minuses rule out a survival guarantee without the sensor?

<!-- page -->

### 2. How the reserve changes

Let X be a set of n contexts and A a set of m actions, both finite and nonempty. An observation function o maps each context x to a signal o(x). Contexts producing the same signal form an observation class.

At each step, the system chooses an action a given its current reserve E, the full sequence of past contexts, and the signal o(x). We consider only deterministic policies, which give the same action for the same inputs. After acting, the system learns the current context x and immediately receives a fixed nonnegative integer income G(x, a). Each step costs a positive integer c.

If E > 0, the next reserve is max(0, E + G(x, a) − c). If E = 0, it stays at zero. Starting from a fixed positive integer reserve, a policy **guarantees survival** if it keeps the reserve positive on every finite sequence of contexts.

Set T(x, a) = 1 if G(x, a) ≥ c and T(x, a) = 0 otherwise. In this table, rows represent contexts, columns represent actions, and a one marks a safe action. Write **W(o, T)** if every observation class has at least one action that is safe in all contexts of that class.

**Lemma 1.** A policy guaranteeing survival exists if and only if W(o, T) holds.

*Proof.* Choose one common safe action per class. The reserve never decreases. Conversely, suppose a class has no common safe action. Fix a policy. Given the history and reserve, we can predict its response to the signal of that class. Choose a context in the class where that response costs at least one unit of reserve. Repeat with the updated history and reserve. From an initial reserve of e units, this construction reaches zero within e steps. The sequence may depend on the policy. ∎

### 3. What the log establishes

Let r and p be the observation functions with and without the sensor, respectively. We also use r and p for the partitions they induce. The fine partition r refines the coarse partition p, so r(x) = r(y) implies p(x) = p(y).

A log L fixes some entries of T. Each unknown cell can independently take either value. Every such completion is realizable by setting G(x, a) = c · T(x, a). We impose no additional constraints from the timing of observations or a parametric income model.

The **distinction matters** in T if W(r, T) holds and W(p, T) fails. Equivalently, the sensor is essential for the guarantee. The log L is a **certificate** if the distinction matters in every completion of L. The definition allows the policy with the sensor to depend on the completion.

**Theorem 2.** Let L⁻ and L⁺ fill all unknown cells of L with zeros and ones, respectively. The log is a certificate if and only if W(r, L⁻) holds and W(p, L⁺) fails.

*Proof.* Both extreme tables are admissible, so the conditions are necessary. For sufficiency, take any completion T. We have L⁻ ≤ T ≤ L⁺ entrywise. Replacing zeros by ones preserves every common safe action. Thus the choices for r in L⁻ give a single policy valid in all completions. If W(p, T) held, then W(p, L⁺) would hold as well, a contradiction. ∎

<!-- page -->

Deleting an entry means replacing it with a question mark. A certificate is **inclusion-minimal** if deleting any nonempty set of entries destroys the guarantee that the distinction matters.

**Theorem 3.** Every certificate contains a certificate of exactly n + m entries. Every inclusion-minimal certificate has this size.

*Proof.* For each fine class u, choose an action f(u) that is safe throughout u in L⁻. Retain the n ones at (x, f(r(x))), one per row. All these ones were in the original log because L⁻ fills unknown cells with zeros.

In L⁺, some coarse class D has no common safe action. For each action a, choose a row g(a) in D with a zero in column a. Retain the m zeros at (g(a), a), one per column. All these zeros were in the log because L⁺ fills unknown cells with ones.

The ones occupy distinct rows, and the zeros occupy distinct columns. A cell cannot have both values. Thus every certificate contains at least n + m entries. These entries alone suffice for both tests in Theorem 2, so an inclusion-minimal certificate has no others. ∎

The bound concerns retained evidence. It does not determine the number of trials, the bits needed to store cell addresses, or the cost of collecting data safely. Some partition pairs admit no certificate. With rows grouped by class, both tests together take O(nm) cell inspections by intersecting the sets of safe actions within each class.

### 4. Exhaustive checks

Each cell of a 3 × 3 log holds a zero, a one, or a question mark. There are 3⁹ = 19,683 logs. Three contexts admit five partitions and seven ordered pairs in which the first partition strictly refines the second. Testing every log with each pair gives **137,781 comparisons**.

For each complete table, the reference program checks whether some assignment of one action per class works. Lemma 1 justifies this test. Enumerating all compatible tables gives three verdicts. Theorem 2 correctly identified every case in the first row and no others. Appendix A separates the other two verdicts.

| When does the distinction matter? | Comparisons |
|---|---:|
| In every completion | 4,092 |
| In no completion | 61,481 |
| In some but not all completions | 72,208 |

For each of the 4,092 positive comparisons we deleted one known entry at a time, restoring it before the next test. There were 372 cases with six known cells, 1,350 with seven, 1,674 with eight, and 696 with nine. Exactly the six-entry certificates were inclusion-minimal.

Why do single deletions suffice? If deleting several entries preserved the conclusion, restoring all but one of them would preserve it as well. A log counts separately for each partition pair. These counts describe the enumeration and imply no probabilities for real environments.

<!-- page -->

### 5. Counting minimal certificates

For fixed r and p, the Boolean function F(T) = W(r, T) ∧ ¬W(p, T) expresses whether the distinction matters. Each W is an AND over classes of an OR over actions of an AND over rows in the class. Each cell appears once in each formula. Both W formulas are monotone in T, although F need not be.

A log forcing F(T) = 1 is a positive certificate. Inclusion-minimal positive certificates correspond to the prime implicants of F [1].

For any two nondecreasing Boolean functions U and V, a partial assignment forces U ∧ ¬V exactly when its ones alone force U and its zeros alone force ¬V. This follows by considering L⁻ and L⁺. A minimal certificate therefore combines two compatible sets of entries, each minimal for its own condition. Here their sizes are n and m, giving a second proof of Theorem 3. The bound alone does not establish priority.

**Counting theorem.** Let R and P be the sets of nonempty classes of r and p, respectively. Identify r(x) with the class containing x. For fixed partitions and action set A, the number N of inclusion-minimal positive certificates is

$$N = \sum_{f:R\to A}\sum_{D\in P}\prod_{a\in A}\left|\{x\in D : f(r(x))\ne a\}\right|.$$

*Proof.* By the construction in Theorem 3, each minimal certificate is described by a triple (f, D, g). The function f assigns an action to each class in R, fixing the column of the one in each row. A single class D in P contains all m zeros. In column a, the zero may occupy any row x in D with f(r(x)) ≠ a. Denote the selected row by g(a). The factor for a counts these choices. Choices in different columns are independent.

Conversely, every admissible triple gives a certificate of n + m entries. We recover f from the ones, D from the row of any zero, and g from the position of each column’s zero. A zero exists because m > 0. Rows, classes, and actions are labeled. Each log counts once for this partition pair, regardless of how many completions it admits. ∎

**Why 372?** Consider three contexts and three actions. When two classes merge into one, the classes must receive different actions. There are six assignments, each with 1 × 2 × 3 = 6 ways to place the zeros, giving 36 certificates.

When three classes merge into two, the two rows that merge must receive different actions. The third row is unrestricted. This gives 6 × 3 = 18 assignments. Within the merged pair, two zeros are forced and the third has two possible positions. Again there are 36 certificates. Each type of transition occurs three times.

When three classes merge into one, assigning the same action to every row leaves no place for its zero. Assigning one action twice and another once gives 3 × 2 × 3 = 18 assignments and 18 × 1 × 2 × 3 = 108 certificates. The six permutations contribute 6 × 2³ = 48 more. Altogether, **6 × 36 + 108 + 48 = 372**.

<!-- page -->

### Checking the formula and its assumptions

The table sums the minimal certificates over all labeled partition pairs of each type in the 3 × 3 example. The same log may occur under several pairs.

| Classes with sensor | Classes without sensor | Partition pairs | Certificates |
|---|---|---|---|
| 2 | 1 | 3 | 108 |
| 3 | 1 | 1 | 156 |
| 3 | 2 | 3 | 108 |
| Total | | 7 | 372 |

**Enumeration.** The program count.py evaluates F on complete tables, propagates the results to partial logs, and tests minimality by deleting individual entries. It agrees with the formula on all 62 partition-pair tests across six table sizes (2 × 2, 2 × 3, 2 × 4, 3 × 2, 3 × 3, and 4 × 2).

**Formal verification.** In TMI/Continuation.lean, continuation_iff and defeats establish the survival criterion and the bound on time to exhaustion. In Value.lean, read_balance and bridge connect the reserve to the Boolean table. The results certificate_iff and detect_exact justify the two extreme tests. Channels.lean includes five_suffice, persists, and an example where the available data cannot determine the answer.

In Witness.lean, witness_iff, distinct_cells, and keep_witness justify selecting one cell for each element of the disjoint sum X ⊕ A. Each context contributes a one and each action a zero. The selected cells are distinct and sufficient. The finite cardinality n + m follows from these facts.

In Formula.lean, Minimal accounts for deleting any subset of entries. The theorem minimal_iff characterizes minimal certificates by admissible triples. To recover f, unique_code uses the fact that every fine label occurs in at least one row. Counting.lean defines ExactCount using a complete list of the stated length without duplicates. It proves counting rules for disjoint unions, injective images, and independent choices.

The theorem count_formula takes complete, duplicate-free lists of contexts, actions, functions f, and coarse labels. It proves the sum of products in Section 5. Unused coarse labels contribute zero. Refinement is needed for the sensor interpretation, though the counting proof works without it. Three.lean specifies the seven pairs explicitly. In seven_counts and total_372 the Lean kernel checks the individual counts and their sum. The Python program generates the pairs independently.

**When the bound changes.** In Ostonov and Moshkov’s decision tables [2], each row has a nonempty set of admissible decisions. A leaf requires a common decision for all its rows. The analogous assumption here would guarantee at least one safe action in each row.

Take two contexts distinguished by a sensor and merged without it. There are two actions. Only the two diagonal zeros are known. If each row must contain a one, both off-diagonal cells must be ones. The two recorded zeros already certify that the distinction matters. With independent completions the all-zero table is also admissible. To certify necessity, both off-diagonal ones must now be documented. This gives four entries, as predicted by Theorem 3.

<!-- page -->

### 6. Relation to prior work

**Incomplete information.** Libkin [3] examines the classical interpretation of certain answers as answers that hold in all possible worlds. Each world in our model corresponds to one completion of the log. Our Boolean query asks whether removing a sensor eliminates the survival guarantee. Because unknown entries vary independently, the completion space is the Cartesian product of the allowed values of the individual cells.

**Removing attributes.** Miao and colleagues [4] study which attributes can be removed under different criteria for preserving a classification. In our model a row may admit several safe actions, and the whole class must share at least one. We fix two observation partitions and count the outcome entries required to certify a conclusion. The number of retained attributes is a different quantity.

**Safety during learning.** Carr and colleagues [5] study restrictions on actions during learning under partial observability. Our analysis starts with a supplied log. How to collect the required evidence safely remains outside the model.

**Boolean certificates.** Buhrman and de Wolf [6] survey complexity measures for Boolean functions, including certificate complexity. With r and p fixed, we characterize positive certificates for one specific function F. Decision trees can vary which attributes to test. Here the partitions stay fixed and the entries of the action table vary.

This comparison is preliminary. Priority for the certificate bound or equivalent results has not been established.

### 7. Limitations

Every sequence of contexts is allowed. Policies are deterministic, incomes are fixed, and each step costs the same with or without the sensor. Restrictions on the order of contexts may exclude the sequence constructed in the proof of Lemma 1.

Theorem 2 can fail when constraints rule out an extreme completion. Return to Section 1 after the minus at (A, 3) has been erased. Suppose the two unknown outcomes of action 3 cannot both be positive. In every admissible completion, the system can guarantee survival with the sensor and cannot do so without it. But L⁺ assigns two pluses to action 3. The test would miss the distinction because that completion is inadmissible. If both extremes remain admissible, the same proof still applies even when other completions are excluded.

The formal proofs establish consequences of the stated assumptions. Applying them to a physical system requires separate evidence. The results do not establish an intrinsic drive to survive, a ranking among actions that guarantee survival, or consciousness.

<!-- page -->

### Appendix A. Distinguishing the three verdicts

Theorem 2 asks whether the distinction matters in **every** completion. If the answer is no, two possibilities remain. Either the distinction matters in no completion, or it matters in some completions and not in others.

**Why the extremes alone are insufficient.** Consider a blank log with two rows and two columns. The sensor distinguishes the rows. Removing it puts both rows in the same class.

With all zeros, even the sensor cannot guarantee survival. With all ones, survival is guaranteed without it. The distinction matters in neither table. Yet with ones on the diagonal and zeros elsewhere, only the system with the sensor can guarantee survival. Checking F just at the two extremes would miss this case.

**Theorem A.** For each function f assigning one action to each fine class, construct a table T(f). Keep all recorded entries. In each unknown cell (x, a), write one if a = f(r(x)) and zero otherwise.

The distinction matters in at least one admissible completion if and only if it matters in at least one such table T(f).

*Proof.* Every T(f) agrees with the log. For the converse, we construct a suitable T(f) from any completion T in which the distinction matters.

Suppose W(r, T) holds and W(p, T) fails. In each fine class choose a common safe action in T. These choices define f. All cells (x, f(r(x))) are ones in T. They remain ones in T(f), so W(r, T(f)) holds.

At every other cell, T(f) either keeps the recorded value or assigns zero. Thus T(f) ≤ T entrywise. If W(p, T(f)) held, monotonicity of W would imply W(p, T), contradicting our choice of T. The distinction therefore matters in T(f). ∎

The last step uses monotonicity of the class condition. A particular policy that reacts to the reserve may behave differently under different income tables.

**Decision procedure.** If both conditions of Theorem 2 hold, the distinction matters in every completion. Otherwise apply Theorem A. Finding a suitable table T(f) means the verdict depends on the completion. If none exists, the distinction matters in no completion. This includes cases where neither observation mode guarantees survival.

**Search size.** Let k be the number of fine classes, m the number of actions, and u the number of unknown cells. Searching over f examines at most m^k tables. The log has 2^u completions. Either number can be smaller, so there is no uniform speedup.

**Verification.** Verdict.lean proves possible_iff_policy, possibleB_exact, and ambiguous_exact. The program experiment.py compared the combined tests with the exhaustive enumeration in Section 4. All verdicts agreed. These local checks await independent replication.

<!-- page -->

### References

[1] G. Blanc, C. Koch, J. Lange, and L.-Y. Tan (2022). [The Query Complexity of Certification](https://doi.org/10.1145/3519935.3519993). Proceedings of the 54th Annual ACM SIGACT Symposium on Theory of Computing, 623–636.

[2] A. Ostonov and M. Moshkov (2023). [Comparison of Deterministic and Nondeterministic Decision Trees for Decision Tables with Many-valued Decisions from Closed Classes](https://doi.org/10.48550/arXiv.2312.01116). arXiv:2312.01116.

[3] L. Libkin (2016). [Certain Answers as Objects and Knowledge](https://doi.org/10.1016/j.artint.2015.11.004). Artificial Intelligence, 232, 1–19.

[4] D. Q. Miao, Y. Zhao, Y. Y. Yao, H. X. Li, and F. F. Xu (2009). [Relative reducts in consistent and inconsistent decision tables of the Pawlak rough set model](https://doi.org/10.1016/j.ins.2009.08.020). Information Sciences, 179(24), 4140–4150.

[5] S. Carr, N. Jansen, S. Junges, and U. Topcu (2023). [Safe Reinforcement Learning via Shielding under Partial Observability](https://doi.org/10.1609/aaai.v37i12.26723). Proceedings of the AAAI Conference on Artificial Intelligence, 37(12), 14748–14756.

[6] H. Buhrman and R. de Wolf (2002). [Complexity measures and decision tree complexity: a survey](https://doi.org/10.1016/S0304-3975%2801%2900144-X). Theoretical Computer Science, 288(1), 21–43.

### Code and data availability

The accompanying OD-02.4 archive contains the Lean sources, Python enumerators, expected counts, and two interactive examples in English and Russian. All tables are generated from the definitions. No external dataset is required.

Use Python 3.9 or later and the Lean version pinned in lean-toolchain. From the extracted directory, run `bash verify.sh` to rebuild the proofs, audit 49 named results, and compare the enumerations with the supplied counts. With Node.js 18 or later, run `node check-ui.js` to check the interactive logic. The README lists the commands and expected results.

**What to check.** The 3 × 3 census is in census.json. The distribution by certificate size is in compression.json. The breakdown of minimal certificates by table size and partition pair is in counts.json. The three programs regenerate these results from the model.

**Formal dependencies.** The archive includes one unchanged source module from the TMI-Lean Formal Library (TLFL), along with its Apache 2.0 license. The other five modules in the TMI directory supply earlier definitions and results from the Observable Difference series.

The proof audit covers the formal statements in the archive. It does not verify the prose, the Python interpreter, or the empirical suitability of the model.
