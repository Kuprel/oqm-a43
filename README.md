# A43 · Counterexamples to the Scrooge hypothesis

**22 December 2026: the Clifford version fails on thin strips.** [Paper](output/pdf/A43-clifford-strips.pdf) · [Lean statement and proof](A43/Clifford/Main.lean) · [Verification log](output/verification-clifford.txt)

**Also new: the Haar moment clause (i) fails as printed when $C$ has two components.** This does not cover three strips. [Details](#the-haar-moment-clause-fails-when-c-has-two-components) · [Paper](output/pdf/A43-two-buffers.pdf) · [Verification log](output/verification-buffers.txt)

The [current statement of A43](https://github.com/jpbruneton/open_quantum_problems/blob/38dacfbf/app/data/cat-complexity.js) reads the min-entropy clause (ii) for tripartitions into consecutive full rows, and states the same conjecture for random Clifford gates. That Clifford conjecture is false at every depth. The Haar version stays open. The [catalogue](https://openquantumproblems.com/p/A43) lists A43 as improved. Its [reviewers read](https://github.com/jpbruneton/open_quantum_problems/issues/191) the three papers of December 22 and the Lean statements in full, and did not rebuild the Lean proofs.

Take the open grid of side $L=2m^2$ with $C$ the lowest $m$ rows, $B$ the next $m$ rows and $A$ the rest. Then $|\partial A|=L$, $\ell_C=m$ and $\mathrm{dist}(A,C)=m+1$, so the allowed error tends to zero. Fix a depth $d$ and an entropy constant $c>0$, and put $R=\lfloor 2d/c\rfloor+2$. For all large $m$ there are $R-1$ fixed positive four-copy observables such that, for every relative error $\epsilon<1$ and on **every Clifford circuit of depth $d$ and every possible outcome**, clause (ii) with constant $c$ implies that at least one of them violates clause (i) at $\epsilon$. Hence, for every $\epsilon<1$ and every law of the circuit, one of the observables satisfies

$$
\Pr\{\text{(i) holds for this observable and (ii) holds with constant } c\}\le 1-\frac1{R-1}.
$$

The conjecture needs this probability to tend to one.

| Statement | Lean theorem |
|---|---|
| The statement for every circuit and outcome, under an explicit size condition | [`A43.Strip.per_outcome`](A43/Clifford/Main.lean) |
| The probability bound, for every finite law of depth- $d$ Clifford circuits | [`A43.Strip.uniform_failure`](A43/Clifford/Main.lean) |
| The conjecture fails at every depth, in both conventions | [`A43.Strip.refutation_every_depth`](A43/Clifford/Main.lean) |
| No depth threshold exists | [`A43.Strip.refutation`](A43/Clifford/Main.lean) |

**Thicker strips.** The same holds on an open grid of any side $L$ when $B\cup C$ is the lowest $H$ rows, with $C$ below $B$, whenever

$$
cL\ge 4dH+12d^2+4+d\,(\lfloor L/R\rfloor+1).
$$

For any fixed ratio $\eta$ with $4d\eta<c$, a constant $R$ makes this true for all large $L$ and all $H\le\eta L$. So $B$ and $C$ can both have heights proportional to $\sqrt n$.

| Statement | Lean theorem |
|---|---|
| The statement for every circuit and outcome, under the condition above | [`A43.Thick.per_outcome`](A43/Thick/Main.lean) |
| The probability bound, for all strips with $H\le\eta L$ at once | [`A43.Thick.uniform_failure`](A43/Thick/Main.lean) |
| Both conventions fail when $B$ and $C$ have $\lfloor\eta L\rfloor$ rows each, if $8d\eta<c$ and $\eta<\frac12$ | [`A43.Thick.refutation_proportional`](A43/Thick/Main.lean) |
| At no depth does one constant $c>0$ serve all fixed proportions | [`A43.Thick.refutation`](A43/Thick/Main.lean) |

The two conventions are the catalogue's, where the whole circuit is fixed, and that of [Liu et al., Eq. (1)](https://arxiv.org/pdf/2608.12255v1#page=2), where the gates outside the backward light cone of $A\cup B$ are redrawn inside the ensemble. The proof is formalized from the matrix definitions of Pauli strings, Clifford gates, circuits, Born weights, projected ensembles and the stabilizer Scrooge ensemble.

**Scope.** The heights can be up to a fixed fraction of the side, which depends on $d$ and $c$. Three equal strips are out of reach of this argument. This theorem alone does not refute the moment clause; see the next section. The paper mentions a companion draft, which is not published here. The Lean proof does not depend on it.

Run `lake exe cache get` and then `./verify-clifford.sh`. The last line should be `All 17 dependency checks and the Clifford kernel replay passed.` On a busy machine it took eight minutes. For the thicker strips, run `./verify-thick.sh`. Its last line should be `All 19 dependency checks and the kernel replay passed.` ([log](output/verification-thick.txt))

Anthropic Claude wrote this Lean formalization and the paper, following an argument developed with OpenAI Codex. Neither has been peer reviewed.

## The min-entropy clause holds on strips

[Paper](output/pdf/A43-strip-entropy.pdf) · [Lean statement and proof](A43/Entropy/Haar.lean) · [Verification log](output/verification-entropy-lean.txt)

Let the gates be independent, either all Haar random or all uniform two-qubit Clifford gates. The layers may be arranged in any way in which every four consecutive layers contain every edge of the grid, for example as the four repeating matchings of [Liu et al., Fig. 7](https://arxiv.org/pdf/2608.12255v1#page=40). There are absolute constants $d_0,b_0,L_0$ and $\gamma>0$ with the following property. If the depth is at least $d_0$, the side $L$ is at least $L_0$, and $B$ and $C$ have at least $b_0$ rows, then

$$
\Pr\left\{S_\infty(\rho_A)<\gamma\,|\partial A|\right\}\le 2^{-\gamma|\partial A|}.
$$

This is clause (ii) of A43 for strips. It also shows that the Clifford moment clause (i) fails on its own at every depth $d\ge d_0$, on strips up to a fixed fraction of the side. The Haar moment clause stays open. The paper proves the comparison for typical orientations of a test, but not for every prescribed test.

All six theorems of the paper are proved in Lean, and its steps name the Lean theorems.

| Statement | Lean theorem |
|---|---|
| The min-entropy bound, for both gate laws | [`A43.Entropy.entropy_tail`](A43/Entropy/Haar.lean) |
| The Clifford moment clause fails on its own, in both conventions | [`A43.Entropy.moment_failure_fixed`](A43/Entropy/Main.lean) and [`moment_failure`](A43/Entropy/Main.lean) |
| The variance of a test score under a common random rotation | [`A43.Typical.variance_le`](A43/Typical/Variance.lean) |
| Typical tests have small relative error, for both gate laws | [`A43.Entropy.typical_test`](A43/Entropy/Rotated.lean) |
| All tests on a typical subspace at once | [`A43.Entropy.typical_subspace`](A43/Entropy/Rotated.lean) |
| A prescribed four-copy test fails for Clifford gates and the ordinary Scrooge ensemble | [`A43.Entropy.prescribed_test_fails`](A43/Entropy/FixedTest.lean) |

The constants give no useful value for the critical depth. Not in Lean are the step from the theorem to the wording of the catalogue, which absorbs bounded length scales in the prefactor of the error, and the comments on the conjectures.

Run `./verify-entropy-lean.sh`. The last line should be `All 47 dependency checks and the kernel replay passed.` ([log](output/verification-entropy-lean.txt)) The older `./verify-entropy.sh` runs finite checks for the first version of the proof, which used a signed sum over paths.

OpenAI Codex developed the first version of the proof. Anthropic Claude wrote the Lean proof and revised the paper to follow it. Neither has been peer reviewed.

## The Haar moment clause fails when $C$ has two components

[Paper](output/pdf/A43-two-buffers.pdf) · [Lean](A43/Buffers/TwoBuffers.lean) · [Finite checks](check_buffers.py) · [Verification log](output/verification-buffers.txt)

**Clause (i) fails for Haar gates at every depth $d\ge4$ when $C$ has two components.** Take five bands of full rows $C_+,B_+,A,B_-,C_-$ on the open grid of side $L=80dm$. Here $A$ has $64d$ rows and the other four bands have $h=(L-64d)/4$ rows each, with $B=B_+\cup B_-$ and $C=C_+\cup C_-$. Then $C$ contains an $h\times h$ square and $\mathrm{dist}(A,C)=h+1$, so the allowed error tends to zero. There is a copy number $k(d)$ and, for each grid, a fixed rank-one positive test $O$ chosen before sampling. Almost surely its projected-ensemble score is exactly $0$ and its Scrooge score is positive, so the relative error is $1$. This holds with the whole circuit fixed and with a fresh suffix.

**Why.** The gates in the backward cones of $B_\pm\cup C_\pm$ form two separate circuits. So every state in the projected ensemble has the form $J(u\otimes v)$: a product input on the outer rows of $A$, passed through the remaining circuit on $A$. The average state is $J(\rho_U\otimes\rho_V)J^\dagger$, and the Scrooge ensemble also contains entangled inputs. Local linear equations on boxes of size $O(d)$ correct the exchange of the top half of $A$ between two copies. Their solutions are rational in local exterior coordinates of the state. These coordinates can be read off extra copies of the state, shared across the whole width, so the number of copies depends only on $d$. A $2\times2$ minor then gives one fixed polynomial that vanishes on all products and not on the support of the average state.

**Scope.** The catalogue statement asks only that $C$ contain a square, as does [Eq. (5) of Liu et al.](https://arxiv.org/pdf/2608.12255v1#page=3). The [conditions of their Appendix B](https://arxiv.org/pdf/2608.12255v1#page=17) require $C$ to be connected, and this example does not meet them. It does not apply to three consecutive strips, where $B$ and $C$ are single bands. An unpublished companion note argues that on strips the two moment operators have the same image, so no exact test of this kind exists there. The copy number is astronomically large: the paper's bound is about $2^{7000d^2}$. The quantifiers allow this, because the depth threshold is chosen before $k$.

**What is checked.** Lean checks the final algebra: the shared-copy minors, the degree count and the separation by one fixed bra. The main statements are `A43.TwoBuffers.reference_minors`, `alternate_form` and `separation`, and their input is the hypothesis `A43.TwoBuffers.Encoding`. The geometry, the genericity arguments and the construction of the corrected exchange are on paper only. Run `./verify-buffers.sh`. The last line should be `All 21 dependency checks, the kernel replay and the finite checks passed.` On a busy machine it took seven minutes.

OpenAI Codex developed the argument, the finite checks and the Lean file. Anthropic Claude checked the paper argument step by step, rewrote one step of Section 5 and wrote the audit scripts. The catalogue's reviewers followed the proof and reran two of the finite checks. It has not been peer reviewed.

---

# Earlier result: a moving cut for the entropy bound

**Brett Kuprel** · [Paper](output/pdf/A43-interface.pdf) · [Threshold theorem](A43/Catalogue.lean) · [Finite theorem](A43/Interface.lean) · [Verification](output/verification-interface.txt) · [Additional geometries](output/pdf/A43-supplement.pdf) · [Clifford note](output/pdf/A43-Clifford.pdf)

**Claimed counterexample to the [17 December statement of A43](https://github.com/jpbruneton/open_quantum_problems/blob/d68c1bb267d008830a1a835ff752b54993f17d71/app/data/cat-complexity.js#L1908-L1923).** The entropy condition (ii) can fail on **every positive-weight outcome of every circuit** even when both faces of the interface between $B$ and $C$ have exactly $|\partial A|$ sites. This refutes the conjunction for both gate laws. The separate moment question (i) remains open here.

The [review of issue #143](https://github.com/jpbruneton/open_quantum_problems/issues/143#issuecomment-7814374685) accepted the [original example](https://github.com/Kuprel/oqm-a43/tree/0c25a630e38fb32d46dc8e58fe02d611e435ae3d) with small $C$ as a correction and required an interface of order at least $|\partial A|$. The [new submission](https://github.com/jpbruneton/open_quantum_problems/issues/155) addresses that condition. The [catalogue](https://openquantumproblems.com/p/A43) determines its own status and badge.

## Equal boundaries and a short measured separator

Start at $|0^n\rangle$ on the nonperiodic square grid and apply $d$ matchings of nearest-neighbor two-qubit gates. Measure $B$ in the computational basis. Use the conditional background state of [Liu et al., Eq. (2)](https://arxiv.org/pdf/2608.12255v1#page=2). For $m\ge3$, take integer sites in $[0,2m^2)^2$. Inside the corner square $[0,2m)^2$, put the bottom row and every even column in $A$. Let $C$ be the upper half of the grid and $B$ the rest.

| Quantity | Exact value |
|---|---|
| Boundary of $A$ | $m(2m-1)+m=2m^2$ |
| Boundary of $C$, and each face of the B–C interface | $2m^2$ |
| Measured separator $D$ | $4m-1$ |
| Side of an inscribed square in $C$ | $m^2$ |
| Distance and length in [Eq. (5)](https://arxiv.org/pdf/2608.12255v1#page=3) | $(m-1)^2$ |
| Total number of qubits | $4m^4$ |

Take $I=[0,2m-1)\times[0,2m)$ together with $(2m-1,0)$. Its exterior neighbors $D$ lie in $B$. For each matching put both ends of every gate touching $I$ on the left, and all other gates on the right. This cut contains $A$, avoids $C$ and can change only on $D$. Each layer acts separately on its two sides. For each change of cut, summing over the bits on $D$ multiplies the number of product terms by at most $2^{|D|}$. The first layer starts on its own cut. The final measurement fixes bits on each side separately.

With $(d-1)_+=\max(d-1,0)$, every positive-weight branch satisfies

$$
S_\infty(\rho_A)\le(d-1)_+(4m-1),\qquad
\frac{S_\infty(\rho_A)}{|\partial A|}\le\frac{2(d-1)_+}{m}.
$$

Achieving $S_\infty(\rho_A)\ge c|\partial A|$ for fixed $c>0$ requires **$d>1+cm/2$**. Even depth $o(m)$ fails eventually. For fixed depth the error allowed in Eq. (5) tends to zero while the failure probability is one. The same proof rules out replacing the target by $\min(|\partial A|,|\partial C|)$.

## What the disproof covers

[`A43.Catalogue.equation_five`](A43/Catalogue.lean) refutes the existence of a depth threshold, including the order of the quantifiers. [`A43.Catalogue.refutation`](A43/Catalogue.lean) even permits any error sequence tending to zero. Given any threshold, take the next integer depth. The success probability is zero for all sufficiently large sizes at that depth. This holds for every probability law on the gate choices, with probabilities of measurement outcomes computed from the amplitudes.

A joint success also has to pass (ii). The proof permits any extra test on the outcome, including the event that (i) passes. For example, one can fix one copy and the identity observable. The argument makes no claim about the algorithm's particular geometries, classical simulation or the failure of the moment test in isolation.

The [moving-cut theorem](A43/MovingCut.lean) works for arbitrary matchings with no edge from $I$ to the complement of $I\cup D$. For a prescribed final grid cut $A\subseteq R\subseteq C^c$, moving the cut back to $R$ gives $S_\infty(\rho_A)\le d|\partial R|$. Expanding each crossing gate individually gives the older two-bits-per-crossing estimate, another form of the [tensor network cut bound](https://arxiv.org/pdf/1508.04644v3#page=10).

### Geometry in Appendix B

The first example also allows growing length parameters under the [extra geometric conditions on pp. 17–18](https://arxiv.org/pdf/2608.12255v1#page=17). That appendix uses these conditions for moment comparisons. The following check uses the graph boundary inside the grid. The tiled comb contracts vertically to its spine and then to a point. Take $m$ a multiple of four, $r=m^2/8$, $v^\star=(8r,12r)$ and $R_C=[6r,10r)\times[10r,14r)$. Use $\ell_C=r$ and $r_{AC}=(m-1)^2$ in that appendix.

A connected set of fewer than $r$ grid edges fits in a coordinate rectangle of spans less than $r$. If it touches the boundary of $R_C$ or of $A\cup B$, the rectangle misses both the origin and $v^\star$. Its complement in the full grid is connected. Indeed a row and column outside the two coordinate spans give a route from every site outside the rectangle. The origin can still reach $v^\star$, and there is only one component of $A$. The short cut used in the entropy proof is near $A$, away from the boundaries tested in condition 5 of that appendix.

## Earlier work on A43

The [November 29 discussion](https://github.com/shunyaekam/oo-research/issues/25) raised the question of the failure rate. Three preprints give counterexamples on squares. I learned of them when checking the literature after posting the follow-up note.

* [Zixuan He, Theorem 1](https://doi.org/10.5281/zenodo.24670318) (November 30, 2026) gives rare events for Haar and Clifford gates that violate the proposed failure rate. On a grid of side $L$, the boundary of $A$ has order $L^{1/3}$ and the interface between $B$ and $C$ has order $L$. These examples already meet the one-sided size requirement added on December 17.
* [Jinfu Gu, Sections 2–3](https://github.com/gjf-web/Jinfu-Gu-Research/blob/4faef72da7feb5167274e3002b133522ada26367/papers/shallow-scrooge.pdf) (December 13, 2026) gives a deterministic obstruction when the boundary of $C$ is small, even with large volume, and a failure-rate obstruction for the opposite arrangement using the trace norm.
* [Saturnboots](https://github.com/Saturnboots/quantum-research-notes/blob/997ebfcce19100811340aa766d454a33a803221c/A43-scrooge-hypothesis/paper.pdf) (December 17, 2026) derives a general lower bound on the failure probability and applies it to separated squares, using entropy continuity for Haar gates.

The [supplement](output/pdf/A43-supplement.pdf) gives another proof of the failure-rate obstruction for squares. I claim no priority for that conclusion or the general disproof. The main paper uses a cut that can change between layers. It simultaneously has $|\partial A|=|\partial C|$, an equally large interface on both sides, and eventual failure on every positive-weight branch of every fixed-depth circuit. Weakening the required probability of success to any positive value still fails on this family.

## Other consequences

* **The reviewer's refinement.** If $X$ is the part of $C$ touched by $U_{AB}$, all remaining bits of $C$ start and stay zero during this prefix. At most $2^{|X|}$ columns can be nonzero. A suffix acting only on $C$ preserves the rank bound. This gives $S_\infty\le|X|$. Counting crossing gates directly also gives $S_\infty\le 2d|\partial C|$. This answers the question in the scope paragraph of the [original note](output/pdf/A43.pdf). A large volume of $C$ alone is insufficient.
* **Wide teeth.** Page 1 of the [supplement](output/pdf/A43-supplement.pdf) gives a variant with all three volumes proportional to $n$ and with both the teeth and gaps growing in width.
* **Opposite squares.** Page 2 of the [supplement](output/pdf/A43-supplement.pdf) gives a separate probability obstruction. On a grid of side $2m^2$, take squares of sides $m$ and $m^2$ at opposite corners. There are $b=2m-1=|\partial A|$ vertex-disjoint paths between them. Nevertheless gates near the identity give failure probability at least $\tfrac12 p^{db}2^{-cb/2}$ whenever $cb\ge2$, with $p=p(c,d)>0$. This eventually exceeds $K(4m^4)^r e^{-am^2}$ for every fixed $a>0$, $K,r\ge0$. This example uses the one-sided $\Omega$ condition. The first example has equality on both faces.

## The Clifford moment test

The [Clifford note](output/pdf/A43-Clifford.pdf) addresses a different issue. Even with enough paths to carry the proposed entropy, the **two requirements together** force an impossible pattern of purities.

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
| [MovingCut](A43/MovingCut.lean) and [MovingGrid](A43/MovingGrid.lean) | Changes of cut, arbitrary matchings, separator rank and entropy bounds, prescribed terminal cut. |
| [Born](A43/Born.lean) and [CircuitMass](A43/CircuitMass.lean) | One enumeration of each readout, the Born average of positive pure-state columns and normalization under the two-qubit matrices. |
| [Depth](A43/Depth.lean) | Exact measured separator, finite bounds and the strict necessary depth. |
| [Catalogue](A43/Catalogue.lean) | Conditional Born success mass, integration over arbitrary gate choices, probability-one failure and both threshold refutations. |
| [Touched](A43/Touched.lean) | `A43.Circuit.entropy_touched` for any prefix and any suffix acting in $C$. |
| [Comb](A43/Comb.lean) and [Paths](A43/Paths.lean) | Exact interface counts, separation, square containment, connectivity and size of the enclosing cut. |
| [Interface](A43/Interface.lean) | `A43.Comb.counterexample` proves zero probability even with an extra event. `A43.Comb.refutation` proves `¬ A43.Comb.relaxedClaim` without hypotheses. |
| [BranchMass](A43/BranchMass.lean), [SmallGates](A43/SmallGates.lean) and [Rate](A43/Rate.lean) | For opposite squares, `A43.Tail.rare_failure` proves the Born-mass lower bound in the coefficient-matrix model. `A43.Tail.beats_error` compares rates. |
| [FourCopy](A43/FourCopy.lean) | Explicit Pauli matrices, closure under tensor products, positivity and the purity identity given discrete Pauli means. |
| [Symmetry](A43/Symmetry.lean), [Encoding](A43/Encoding.lean) and [Benchmark](A43/Benchmark.lean) | Derivation from finite permutation symmetries, transport to a code and evaluation of both partial traces. |
| [Strips](A43/Strips.lean) | `A43.Four.joint_condition` combines the two scores for a fixed branch. `A43.Four.half` bounds success for two independent copies of a finite distribution. |
| [Sweep](A43/Sweep.lean) | Prefix boundary size and circuit rank, balanced cut, entropy threshold and extraction of a fixed test. |
| [Buffers/TwoBuffers](A43/Buffers/TwoBuffers.lean) | `A43.TwoBuffers.reference_minors` and `alternate_form` check the exterior coordinates on shared copies. `A43.TwoBuffers.separation` gives one fixed rank-one test with zero mean on encoded products and a positive mean when the support contains a positive-score point. Checked by `verify-buffers.sh`, not by `verify.sh`. |
| [Library entry point](A43.lean) | This imports the revised results and preserves the first proof. `A43.counterexample` and `A43.refutation` are the original result on a small $C$ for arbitrary amplitudes. |

The [pointwise result](A43/Interface.lean) allows an arbitrary distribution on circuits and outcomes at each size, with a fixed depth bound and constants. A full bit string records the outcome on $B$. Its $A,C$ entries are overwritten when forming the branch matrix. The gate matrices need not be unitary, so the empty-event theorem applies to both unitary laws without defining a sampler. Taking a brickwork depth unit to comprise a fixed number of matching layers only changes the constant.

For the square example in the [supplement](Supplement.tex), the formalization starts from a coefficient matrix. Lean takes as input a normalized product matrix followed by local unitaries and small crossing steps, a decomposition into outcome blocks and a positive probability parameter. The square geometry, identification of the local matrix units, independence and support of the gate laws, and the passage to the joint probability are explained on paper. The wide-teeth variant and Appendix B check are also on paper. They play no role in the submitted equal-interface argument. These earlier results use neither the Haar Scrooge moment integral nor a gate sampler, and `A43.lean` contains neither.

For the [Clifford note](Clifford.tex), Lean checks algebra and inequalities under stated assumptions. The stabilizer interpretation, the permutations induced by Pauli and Clifford conjugation, the separation of the three cones, the outer-rank law and the geometry of the interleaved regions are arguments on paper. The sweep uses the one-qubit rank increment, marginal rank subadditivity and the score comparison as inputs. The joint Clifford argument is partially formalized.

## Reproduction

Lean **4.33.0** and Mathlib **v4.33.0** at [db584cd6d46c92f209a44c0f1c829460d327499d](https://github.com/leanprover-community/mathlib4/commit/db584cd6d46c92f209a44c0f1c829460d327499d) are pinned. With Elan installed, run from this directory

```sh
lake exe cache get
./verify.sh
```

The repository is standalone. Its only direct package dependency is Mathlib. [`verify.sh`](verify.sh) builds the library, checks 111 distinct axiom reports for exactly `propext`, `Classical.choice` and `Quot.sound`, audits every library declaration and checks kernel replay of all 26 modules. [`DependencyAudit.lean`](DependencyAudit.lean) walks types and proof bodies, compares the three axioms to Lean's `Init`, checks the theorem references in the main paper, and replays the safe dependency graph in an empty kernel at trust level zero.

The expected last line is `All 111 dependency checks and the A43 kernel replay passed.` The [log](output/verification-interface.txt) includes the printed statements and the dependency report.

Optional independent numerical checks and paper builds use [uv](https://docs.astral.sh/uv/) and [Tectonic](https://tectonic-typesetting.github.io/).

```sh
uv run check_examples.py
uv run check_clifford.py
uv run render_interface.py
uv run render.py
```

The [finite checks](check_examples.py) cover 22 grids, eight separator counts, 31 matching sequences, a saturating Bell pair, disjoint paths and small matrix examples. The [Clifford checks](check_clifford.py) enumerate all 60 pure two-qubit stabilizer states, verify seven connected grids, compare the rank routine to 24 small statevector simulations and exercise 64 band circuits with three fresh suffixes each. The proofs do not rely on simulations. The first renderer builds the [main paper](Interface.tex), [supplement](Supplement.tex) and [Clifford note](Clifford.tex). The second rebuilds the [original paper](A43.tex).

OpenAI Codex developed these arguments and wrote and tested the Lean proofs, examples and drafts. The [17 December report](https://github.com/jpbruneton/open_quantum_problems/blob/main/docs/reviews/2026-12-17-literature-update.md) concerns only the original submission. The catalogue has not reviewed this follow-up.
