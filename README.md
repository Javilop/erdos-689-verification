# Erdős 689 · Covering each integer twice

**Answer.** Yes. For every sufficiently large natural number $n$ one can choose one residue $a_p$ for each prime $p\le n$ so that every $m\in\{1,\ldots,n\}$ satisfies $m\equiv a_p\bmod p$ for at least two distinct primes. The choices may depend on $n$. The threshold is unspecified. The question about arbitrary fixed multiplicities, including ten, remains outside this verification.

## Credit and primary sources

Paul Erdős poses the two-hit and general multiplicity questions on [p. 79 of his 1979 paper](https://www.renyi.hu/~p_erdos/1979-23.pdf#page=9). The sufficiently-large-$n$ quantifier here follows [Thomas Bloom's statement](https://www.erdosproblems.com/689), the [Erdős Problem a Day listing](https://erdosproblemaday.com/problem/689) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/689.lean). The catalogue credits the proof and marks the question solved. The catalogue statement is adapted under Apache-2.0, copyright 2025 The Formal Conjectures Authors.

[Theorem 1.1 of the working manuscript dated 27 April 2026](https://www.ulam.ai/research/erdos689.pdf#page=1), attributed to **Przemek Chojecki** in the catalogue and registry, states the affirmative result. The construction pairs deficient targets with reserve primes by greedy matching. The manuscript invokes Green–Tao for the ternary prime count.

**Linmiao Xu** directed the [AI-assisted Lean development](https://github.com/linrock/math-proofs/tree/54f272582dd71321ab9d458663d675edd3d0a463/erdos-689). It supplies the three-prime estimate by Fourier major and minor arcs, proves the degree bounds and carries the matching through to the [exact covering theorem](https://github.com/linrock/math-proofs/blob/54f272582dd71321ab9d458663d675edd3d0a463/erdos-689/Solution.lean#L18). The pinned build notes describe a pending registration. The subsequent [Palomar entry, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-20-000002&version=1) records registration on 20 September 2026 and links to the [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/35479184777).

The upstream [attribution and license record](https://github.com/linrock/math-proofs/blob/54f272582dd71321ab9d458663d675edd3d0a463/erdos-689/THIRD_PARTY.md) identifies [Principia's Goldbach master](https://github.com/antoshashakov/Principia-Math-Solutions/tree/c9910942522fbd3a07c034ac57947f56df6f0f6d/erdos1054), [PrimeNumberTheoremAnd](https://github.com/ajirving/PrimeNumberTheoremAnd/tree/769d3b81fbff001d9fa7028df0168a8e546cf692), [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect/tree/78dd66840d3efe8c824c699fc03381cec817c271) and [William Blair's Lean proofs](https://github.com/williamjblair/lean-proofs/tree/5d10b4d91f257cfbe8c563cf927f543a868845e0). Xu's local work carries the repository MIT license. The other contributions retain their own licenses. This review fetches those sources at their pinned revision.

## What the review proves

The catalogue and registered statements differ in the spelling of the eventual binder and one filter expression. The review compares both with the capstone and the finite predicate in the analytic assembly. Lean applies the registered theorem to the catalogue statement directly. **pair_iff** sorts two distinct elements of the filtered set of prime moduli. **web_residues** reduces each selected value modulo its prime before considering the target $m$. Primality forces the lower endpoint $2$.

For a fixed $n$, write $P=\prod_{p\le n,\ p\ {\rm prime}}p$, with the empty product equal to $1$. Say an offset $s$ is good if every one of $s+1,\ldots,s+n$ has a divisor $pq$ with primes $p<q\le n$. The review proves two further statements.

1. **cover_iff_progression** holds for every $n$. A double cover exists exactly when some $0\le s<P$ has every $s+kP$ good for $k\ge0$. Given the cover, use the Chinese remainder theorem with $s\equiv-a_p\bmod p$. For every $m$ and $k$, the match at $p$ is equivalent to $p\mid s+kP+m$. Coprimality converts the two hits into divisibility by their product. Conversely, use the first block and choose the residues of $-s$. This argument also covers $n=0$.
2. **repeated_blocks** deduces that for all sufficiently large $n$ and **every** $B\ge0$, there is a good offset in $[B,B+P)$. Write $B=tP+r$ with $0\le r<P$. Use $s+tP$ when $r\le s$ and $s+(t+1)P$ otherwise. The half-open window concerns offsets. The block itself starts one integer after the chosen offset.

The two changed statements ask for three hits or replace the window length $P$ by $n$. Lean checks that the original proof terms cannot be reused at these types. These tests make no claim about the truth of the altered statements.

## What is trusted and checked

The [version-1 record](https://data.palomar-registry.org/entries/PALOMAR-2026-09-20-000002-v1.json) names [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1) without a toolchain commit field. The review checks the executable against release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and the Mathlib lock against 0df444a360eaa60ab8c11dca51a86af692955474. Challenge is a separate statement with an admitted proof. Only Solution and its dependencies are built for the review.

**Imported files.** All 175 local proof modules are reachable by imports. In particular, TernaryFourier433 imports GoldbachChainMaster, which imports PrimeNumberTheoremAnd.PerronFormula, which imports [Wiener.lean](https://github.com/linrock/math-proofs/blob/54f272582dd71321ab9d458663d675edd3d0a463/erdos-689/Proofs/PrimeNumberTheoremAnd/Wiener.lean#L324-L375). The Fourier decay estimates **prelim_decay_2** and **prelim_decay_3** have admitted proofs at lines 326 and 346. **decay_alt** uses the latter at line 375. The first is also named in the blueprint metadata for the second. The verification preserves all three declarations in the imported source. It must reject each of their dependency reports for containing **sorryAx**.

**Lexical precheck.** The extra scan matches six whole-file SHA-256 digests and eight individual words at fixed positions. Besides the two admissions, it accounts for two examples inside a nested documentation comment in AdditiveCombination (172–173), quoted names in Architect.CollectUsed (72) and Architect.Output (65), an unused admission tactic in Architect.Tactic (96), and the blueprint loader in Architect.Load (18). The loader's setting at line 28 belongs to its documentation routine. The verifier never invokes that routine. The scan changes no compiled bytes and grants no exception to the mathematical dependency checks.

**Proof terms.** Each of the five upstream results and eight review theorems must report only a subset of **propext**, **Classical.choice** and **Quot.sound**. An additional check traverses their types and proof terms, including opaque bodies and inductive families. It rejects the three Wiener declarations, every other nonstandard axiom and any unsafe or partial dependency. It sends this closed collection to the [Lean kernel replay implementation](https://github.com/leanprover/lean4/blob/v4.33.1/src/lean/Lean/Replay.lean) in an empty environment and checks that every selected declaration was reconstructed. Separately, **leanchecker --fresh** replays the imported environment and review. A full replay alone can accept a proof term using a declared placeholder, which is why the dependency checks are required.

This AI-assisted verification for Javi Lopez was prepared with OpenAI Codex (GPT-6), with preliminary source comparison by Claude. It claims no discovery priority or independent human review.

## Reproduce the verification

1. Install Lean 4.33.1 and Git. The [workflow](.github/workflows/check.yml) includes the Linux release digest. Run from a clean checkout with Python 3.11 or later.
2. Run `python3 -B -u verify.py --sources-only` for the registry, source and catalogue comparisons. See [the pins](project.json) and [file digests](sources.sha256). This mode stops before compiling.
3. Run `python3 -B -u verify.py` for the complete check. It fetches the pinned proof into a fresh directory, checks the package revisions, obtains the standard mathlib cache and builds the solution from source. It leaves the statement-only Challenge out of the import graph.
4. The verifier compiles [Review689.lean](Review689.lean) with warnings as errors, checks 13 named axiom reports, requires rejection of 2 changed statements and tests the axiom filter on a real placeholder in a separate file. It runs `leanchecker --fresh -v Review689` on the checked module and its imports. The accepted axiom set is contained in `propext`, `Classical.choice` and `Quot.sound`.

The [comparison code](comparison.py) records the exact scope of the source checks. The Lean review adapts the Formal Conjectures statement under [Apache 2.0](LICENSE-Apache-2.0). Linked upstream proof files are fetched at verification time under their original terms.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
