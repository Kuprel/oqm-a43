# A43 · Testing the revised Scrooge hypothesis

**Brett Kuprel** · [Entropy note](output/pdf/A43-interface.pdf) · [Clifford note](output/pdf/A43-Clifford.pdf) · [Main Lean theorem](A43/Interface.lean) · [Verification](output/verification-interface.txt) · [Original note](output/pdf/A43.pdf)

[Open Quantum Problems A43](https://openquantumproblems.com/p/A43) remains open in the catalogue. The [review of issue #143](https://github.com/jpbruneton/open_quantum_problems/issues/143#issuecomment-7814374685) confirmed the [original counterexample](https://github.com/Kuprel/oqm-a43/tree/0c25a630e38fb32d46dc8e58fe02d611e435ae3d) to clause (ii) as printed, credited a correction and added a size condition. The [17 December statement](https://github.com/jpbruneton/open_quantum_problems/blob/d68c1bb267d008830a1a835ff752b54993f17d71/app/data/cat-complexity.js#L1908-L1923) requires a B–C interface with $\Omega(|\partial A|)$ qubits. The new counterexample below meets that requirement with equality. Both follow-up notes are unreviewed drafts. The catalogue did not rerun the original Lean build and did not award a badge.

## Why the extra condition is insufficient

For a nearest-neighbor circuit of depth $d$ on a product input and every positive-weight computational-basis outcome on $B$, the [background state of Liu et al., Eq. (2)](https://arxiv.org/pdf/2608.12255v1#page=2) satisfies

$$
S_\infty(\rho_A)\le 2d\min_{A\subseteq R\subseteq C^c}|\partial R|.
$$

An internal boundary site has a nearest neighbor outside its region. At most $|\partial R|$ gates cross the cut per layer. A crossing gate has a four-term product expansion, and fixing the measured bits on each side preserves the resulting rank bound. This is an application of the [tensor network cut bound](https://arxiv.org/pdf/1508.04644v3#page=10). It permits a short cut even when the two interfaces are large.

For $m\ge3$, take the nonperiodic grid $[0,2m^2)^2$ with integer coordinates. In the lower-left $2m$ by $2m$ square $R$, put the bottom row and every even column in $A$. Set $C=\{y\ge m^2\}$ and let $B$ be the rest.

| Quantity | Value |
|---|---|
| Boundary of $A$ | $m(2m-1)+m=2m^2$ |
| Boundary of $C$, and each face of the B–C interface | $2m^2$ |
| Boundary of $R$ | At most $4m$ |
| Inscribed square side in $C$ | $m^2$ |
| Distance and length in [Eq. (5)](https://arxiv.org/pdf/2608.12255v1#page=3) | $(m-1)^2$ |
| Total number of qubits | $4m^4$ |

Thus $S_\infty(\rho_A)/|\partial A|\le4d/m$. Given any $c>0$, the event $S_\infty(\rho_A)\ge c|\partial A|$ is empty once $m>4d/c$. The allowed failure probability tends to zero. This contradicts clause (ii) at every fixed depth for Haar and Clifford gates. The same example rules out replacing the boundary size by $\min(|\partial A|,|\partial C|)$.

The conjunction fails already at $k=1$ with the identity observable. **The moment comparison (i) by itself remains open.** These examples do not decide the particular geometries used by the sampling algorithm or the classical simulation question. They use only the background state, so drawing fresh gates on $C$ as in the paper's Eq. (1) has no effect.

### Geometry in Appendix B

The first example also allows growing length parameters under the [extra geometric conditions on pp. 17–18](https://arxiv.org/pdf/2608.12255v1#page=17). That appendix uses these conditions for moment comparisons. The following check uses the graph boundary inside the grid. The tiled comb contracts vertically to its spine and then to a point. Take $m$ a multiple of four, $r=m^2/8$, $v^\star=(8r,12r)$ and $R_C=[6r,10r)\times[10r,14r)$. Use $\ell_C=r$ and $r_{AC}=(m-1)^2$ in that appendix.

A connected set of fewer than $r$ grid edges fits in a coordinate rectangle of spans less than $r$. If it touches the boundary of $R_C$ or of $A\cup B$, the rectangle misses both the origin and $v^\star$. Its complement in the full grid is connected. Indeed a row and column outside the two coordinate spans give a route from every site outside the rectangle. The origin can still reach $v^\star$, and there is only one component of $A$. The short cut used in the entropy proof is near $A$, away from the boundaries tested in condition 5 of that appendix.

## Earlier work on A43

The [November 29 discussion](https://github.com/shunyaekam/oo-research/issues/25) raised the question of the failure rate. Three preprints give counterexamples on squares. I learned of them when checking the literature after posting the follow-up note.

* [Zixuan He, Theorem 1](https://doi.org/10.5281/zenodo.24670318) (November 30, 2026) gives rare events for Haar and Clifford gates that violate the proposed failure rate. On a grid of side $L$, the boundary of $A$ has order $L^{1/3}$ and the interface between $B$ and $C$ has order $L$. These examples already meet the one-sided size requirement added on December 17.
* [Jinfu Gu, Sections 2–3](https://github.com/gjf-web/Jinfu-Gu-Research/blob/4faef72da7feb5167274e3002b133522ada26367/papers/shallow-scrooge.pdf) (December 13, 2026) gives a deterministic obstruction when the boundary of $C$ is small, even with large volume, and a failure-rate obstruction for the opposite arrangement using the trace norm.
* [Saturnboots](https://github.com/Saturnboots/quantum-research-notes/blob/997ebfcce19100811340aa766d454a33a803221c/A43-scrooge-hypothesis/paper.pdf) (December 17, 2026) derives a general lower bound on the failure probability and applies it to separated squares, using entropy continuity for Haar gates.

Page 3 gives another proof of the failure-rate obstruction for squares. I claim no priority for that conclusion or the general disproof. The result in Sections 1–2 uses an intermediate cut. It simultaneously has $|\partial A|=|\partial C|$, an equally large interface on both sides, and eventual failure on every positive-weight branch of every fixed-depth circuit. Weakening the required probability of success to any positive value still fails on this family.

## Other consequences

* **The reviewer's refinement.** If $X$ is the part of $C$ touched by $U_{AB}$, all remaining bits of $C$ start and stay zero during this prefix. At most $2^{|X|}$ columns can be nonzero. A suffix acting only on $C$ preserves the rank bound. This gives $S_\infty\le|X|$. Counting crossing gates directly also gives $S_\infty\le 2d|\partial C|$. This answers the question in the scope paragraph of the [original note](output/pdf/A43.pdf). A large volume of $C$ alone is insufficient.
* **Wide teeth.** Page 2 gives a variant with all three volumes proportional to $n$ and with both the teeth and gaps growing in width.
* **Opposite squares.** Page 3 gives a separate probability obstruction. On a grid of side $2m^2$, take squares of sides $m$ and $m^2$ at opposite corners. There are $b=2m-1=|\partial A|$ vertex-disjoint paths between them. Nevertheless gates near the identity give failure probability at least $\tfrac12 p^{db}2^{-cb/2}$ whenever $cb\ge2$, with $p=p(c,d)>0$. This eventually exceeds $K(4m^4)^r e^{-am^2}$ for every fixed $a>0$, $K,r\ge0$. This example uses the one-sided $\Omega$ condition. The first example has equality on both faces.

## The Clifford moment test

The [second note](output/pdf/A43-Clifford.pdf) addresses a different issue. Even with enough paths to carry the proposed entropy, the **two requirements together** force an impossible pattern of purities.

For a fixed split $A=E\sqcup F$, put $D_E=2^{|E|}$. Test the fourth moment with

$$
O_E=D_E^{-1}\sum_{P\in\{I,X,Y,Z\}^{\otimes |E|}} (P\otimes I_F)^{\otimes 4}.
$$

Up to scale this is the [Pauli projector of Zhu et al., Eq. (34)](https://arxiv.org/pdf/1609.08172#page=11). Each Pauli expectation of a stabilizer state is zero or $\pm1$, so the fourth power equals the square. The score of a pure stabilizer state $\sigma$ is exactly $\mathrm{tr}(\sigma_E^2)$. The mean score of the ideal law with background $\rho$ of rank $D$ is

$$
\frac{D}{D+1}\left(\mathrm{tr}(\rho_E^2)+\mathrm{tr}(\rho_F^2)\right).
$$

This uses the logical description in [Liu et al., Lemma 2](https://arxiv.org/pdf/2608.12255v1#page=33) and the [projective design property](https://arxiv.org/abs/1510.02767) on the logical qubits. There is also a short derivation from symmetry. For distinct labels $P,Q$, pick a site where $PQ$ acts nontrivially and conjugate by a Pauli that anticommutes with $PQ$ there. Exactly one of the two Pauli means changes sign. Their product therefore averages to zero. The Clifford action is transitive on nonidentity labels up to sign. The nonidentity squared means sum to $D-1$, so each averages to $1/(D+1)$ when $D>1$. Pauli expansion and encoding give the two-copy formula used in the note. Dimension one is immediate.

* **Straight bands.** Two copies of the same outer geometry surround a rectangular $A$. There are $|\partial A|$ disjoint paths from $A$ to $C$. The two outer ranks $r,s$ are independent with the same law by light-cone separation and reflection of the [brickwork matchings](https://arxiv.org/pdf/2608.12255v1#page=40). The ideal score divided by the circuit score is $(r+s)/(rs+1)$. Both ranks above one give relative error at least $1/4$. Both equal to one give zero entropy. Exactly one rank above one has probability at most $1/2$. In particular, if (ii) holds with probability at least $1-\epsilon$ in these bands, the four-copy comparison fails with probability at least $(1-\sqrt{\epsilon})^2$ for $\epsilon<1/4$. This example has disconnected $C$.
* **Connected regions.** Use the $n+1$ prefixes of column order to choose the tested subsystems $E$ before sampling. If every test has relative error below one, then $S_\infty(\rho_A)\le4dL+5$ on a grid of side $L$. Page 3 constructs connected, interleaved regions with $|\partial A|=|\partial C|=\Theta(m^3)$, $L=(4m-1)m$, length parameter $m$, and $(1-o(1))|\partial A|$ vertex-disjoint paths from $A$ to $C$. For large $m$ at least one joint test fails on every draw. Summing the failure probabilities gives a **fixed** observable at each size with joint failure probability at least $1/(n+1)$. This exceeds the proposed error.

These contradictions use $k=4$ for Clifford gates. They leave the separate $k=2$ moment question open.

## What Lean checks

| Source | Scope |
|---|---|
| [State](A43/State.lean) and [Rank](A43/Rank.lean) | Born weight, reduced density matrix, trace, positivity and min-entropy from a rank bound. |
| [Circuit](A43/Circuit.lean) and [Cut](A43/Cut.lean) | Coordinate action of each two-qubit matrix, disjoint neighboring gates in a layer, expansion across a cut, postselection and `A43.Circuit.entropy_cut`. |
| [Touched](A43/Touched.lean) | `A43.Circuit.entropy_touched` for any prefix and any suffix acting in $C$. |
| [Comb](A43/Comb.lean) and [Paths](A43/Paths.lean) | Exact interface counts, separation, square containment, connectivity and size of the enclosing cut. |
| [Interface](A43/Interface.lean) | `A43.Comb.counterexample` proves zero probability even with an extra event. `A43.Comb.refutation` proves `¬ A43.Comb.relaxedClaim` without hypotheses. |
| [BranchMass](A43/BranchMass.lean), [SmallGates](A43/SmallGates.lean) and [Rate](A43/Rate.lean) | For opposite squares, `A43.Tail.rare_failure` proves the Born-mass lower bound in the coefficient-matrix model. `A43.Tail.beats_error` compares rates. |
| [FourCopy](A43/FourCopy.lean) | Explicit Pauli matrices, closure under tensor products, positivity and the purity identity given discrete Pauli means. |
| [Symmetry](A43/Symmetry.lean), [Encoding](A43/Encoding.lean) and [Benchmark](A43/Benchmark.lean) | Derivation from finite permutation symmetries, transport to a code and evaluation of both partial traces. |
| [Strips](A43/Strips.lean) | `A43.Four.joint_condition` combines the two scores for a fixed branch. `A43.Four.half` bounds success for two independent copies of a finite distribution. |
| [Sweep](A43/Sweep.lean) | Prefix boundary size and circuit rank, balanced cut, entropy threshold and extraction of a fixed test. |
| [Original entry point](A43.lean) | `A43.counterexample` and `A43.refutation` are the original result on a small $C$ for arbitrary amplitudes. |

The [main Lean claim](A43/Interface.lean) allows an arbitrary distribution on circuits and outcomes at each size, with a fixed depth bound and constants. A full bit string records the outcome on $B$. Its $A,C$ entries are overwritten when forming the branch matrix. The gate matrices need not be unitary, so the empty-event theorem applies to both unitary laws without defining a sampler. Taking a brickwork depth unit to comprise a fixed number of matching layers only changes the constant.

For the square example, the formalization starts from a coefficient matrix. Lean takes as input a normalized product matrix followed by local unitaries and small crossing steps, a decomposition into outcome blocks and a positive probability parameter. The square geometry, identification of the local matrix units, independence and support of the gate laws, and the passage to the joint probability are explained on paper. The wide-teeth variant and Appendix B check are also on paper. Neither the Haar Scrooge moment integral nor a gate sampler is formalized.

For the [Clifford note](Clifford.tex), Lean checks algebra and inequalities under stated assumptions. The stabilizer interpretation, the permutations induced by Pauli and Clifford conjugation, the separation of the three cones, the outer-rank law and the geometry of the interleaved regions are arguments on paper. The sweep uses the one-qubit rank increment, marginal rank subadditivity and the score comparison as inputs. The joint Clifford argument is partially formalized.

## Reproduction

Lean **4.33.0** and Mathlib **v4.33.0** at [db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d) are pinned. With Elan installed, run from this directory

```sh
lake exe cache get
./verify.sh
```

The [script](verify.sh) builds the sources, prints the definitions and statements in [Audit.lean](Audit.lean), checks 65 distinct axiom reports for exactly `propext`, `Classical.choice` and `Quot.sound`, and checks the kernel replay of all 20 modules. The expected last line is `All 65 dependency checks and the A43 kernel replay passed.`

Optional checks and rendering use uv and, for PDFs, Tectonic.

```sh
uv run check_examples.py
uv run check_clifford.py
uv run render_interface.py
uv run render.py
```

The [finite checks](check_examples.py) cover 22 grids, explicit disjoint paths and small matrix examples. The [Clifford checks](check_clifford.py) enumerate all 60 pure two-qubit stabilizer states, verify seven connected grids, compare the rank routine to 24 small statevector simulations and exercise 64 band circuits with three fresh suffixes each. The proofs do not rely on simulations. The first renderer builds the [entropy note](Interface.tex) and [Clifford note](Clifford.tex). The second rebuilds the [original paper](A43.tex).

OpenAI Codex developed these arguments and wrote and tested the Lean proofs, examples and drafts. The [17 December report](https://github.com/jpbruneton/open_quantum_problems/blob/main/docs/reviews/2026-12-17-literature-update.md) concerns only the original submission. The catalogue has not reviewed this follow-up.
