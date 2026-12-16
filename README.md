# A size obstruction to the Scrooge hypothesis

**Brett Kuprel** · [Read the two-page paper](output/pdf/A43.pdf) · [Inspect the Lean statements](A43.lean)

This is a proposed counterexample to [Open Quantum Problems A43](https://openquantumproblems.com/p/A43), pending independent review. It addresses the Scrooge Hypothesis of Liu, McGinley, Schuster and Gosset in [arXiv:2608.12255v1, page 3](https://arxiv.org/pdf/2608.12255v1#page=3), including the entropy condition (ii).

## Result

For any pure state of $ABC$ and any positive-probability measurement outcome $x$ on $B$, the conditional state on $AC$ is pure. Let $M$ be the unnormalized coefficient matrix after fixing $x$ on $B$. Write $p$ for the trace of $MM^\dagger$. The [background state in equation (2)](https://arxiv.org/pdf/2608.12255v1#page=2) satisfies

$$
\rho_A=\frac{MM^\dagger}{p},\qquad S_\infty(\rho_A)\le |C|.
$$

Indeed, the trace of $M^\dagger M$ is at most its number of columns times its operator norm. The two Gram matrices have the same norm.

For integers $m\ge2$, use the square grid of side $3s$ with $s=m^3$ and integer coordinates starting at zero. Take $A=[s,2s)^2$, $C=[0,m)^2$ and $B$ the complement. The shortest path from $A$ to $C$ has at least $m$ edges. The side of $C$ is $m$, so the length in the error exponent is $m$. The left edge of $A$ alone contributes $m^3$ boundary sites. Therefore

$$
\frac{S_\infty(\rho_A)}{|\partial A|} \le \frac{m^2}{m^3}=\frac1m.
$$

For each fixed $c\gt 0$, the probability that $S_\infty(\rho_A)\ge c|\partial A|$ is exactly zero once $m\gt 1/c$. Yet the allowed error is bounded by $K(9m^6)^r e^{-am}\to0$ for fixed $K\ge0$, integer $r\ge0$ and $a\gt 0$. The contradiction holds at every fixed circuit depth, for both the Haar and Clifford versions. The identity observable at $k=1$ suffices.

The counterexample refutes the conjunction in the stated hypothesis. It leaves the moment comparison (i) by itself, possible additional size restrictions, and the classical simulation question unresolved.

## What Lean checks

| File | Main declarations and their roles |
| --- | --- |
| [A43/State.lean](A43/State.lean) | `weight_eq` gives the Born weight. `background_apply` expands the partial trace in coordinates. `background_psd` and `background_trace` check positivity and normalization. `entropy_le_qubits` proves the operator-norm bound. |
| [A43/Grid.lean](A43/Grid.lean) | `admissible_of_two_le` checks the nonempty disjoint tripartition and square. `C_card`, `boundary_lower`, `scale_eq` and `nSites_eq` prove the geometric bounds using Manhattan distance and internal vertex boundary. |
| [A43.lean](A43.lean) | `branch` fixes the measured string. `error_tends_to_zero` establishes the asymptotics. `success_empty` rules out every successful branch. `A43.counterexample` gives probability zero even after intersection with any additional event. `A43.refutation` proves `¬ A43.relaxedClaim` without hypotheses. |

The statement `relaxedClaim` asks only for part (ii) on this one family, allowing a new probability space, state preparation and outcome rule at each size. It would follow by restricting the claimed law to the family, dropping (i) and majorizing its error by the displayed envelope. Lean rules out even that freedom. The universal quantification over amplitude arrays includes the outputs of all circuits. The correspondence to equation (2) and the specialization to the two gate laws are explained in the paper. No sampler or Scrooge moment integral is formalized.

## Reproduce the verification

Lean **4.33.0** and Mathlib **v4.33.0** at [db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d) are pinned. From this directory with Elan installed, run

```sh
lake exe cache get
./verify.sh
```

The [script](verify.sh) builds the project, prints definitions and statements via [Audit.lean](Audit.lean), checks eleven axiom reports against `[propext, Classical.choice, Quot.sound]` and runs `lake env leanchecker -v A43` to replay the four project modules. The expected final line is

```text
All eleven dependency checks and the A43 kernel replay passed.
```

The mathematical proof uses no numerical simulation. To recreate the PDF from [its LaTeX source](A43.tex), install Tectonic and uv, then run `uv run render.py`. The paper build is independent of the Lean verification.
