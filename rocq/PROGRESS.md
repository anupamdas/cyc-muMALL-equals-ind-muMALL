# Constructive progress and infinite branches

The executable checks a finite condition on a list of recursive proof equations. The manuscript defines progressiveness on the unfolded tree by requiring a progressing thread on every infinite branch. Turning the finite check into a thread witness for each arbitrary branch entails the limited principle of omniscience (LPO). Rocq proves the forward implication from manuscript progressiveness to finite acceptance for every locally correct graph. A single finite example exhibits the obstruction to the converse. Its endsequent also has a short constructive inductive proof.

The finite condition quantifies over nonempty closed walks reachable from the root. Each walk induces a relation on occurrence slots. For each candidate binder size, the relation records which threads avoid unfoldings below that size and which encounter a greatest unfolding of exactly that size. Composing two such relations composes the occurrence paths and takes the disjunction of their marks. For a closed walk, the checker seeks a marked crossing followed by a return to its starting slot over zero or more repetitions. The return may require several repetitions even when the equation labels recur after one. [Progress.v](Progress.v) and [Edges.v](Edges.v) give the definitions and the finite reflection theorem.

In one direction Rocq proves the connection for every locally correct presentation. If the manuscript criterion supplies a progressing thread on every branch, the finite checker accepts. To see why, follow a supplied thread on the ultimately periodic branch being tested. At a fixed phase of the period, each child occurrence has a unique parent. Finite reverse orbits are periodic, so every formula seen on the periodic tail recurs. The least recurring ν formula gives an unfolding-size threshold there. The contrapositive is witnessed: rejection exhibits a particular periodic branch that has no manuscript-progressing thread. [PeriodicDDS.v](PeriodicDDS.v)

Conversely, on *each ultimately periodic branch*, acceptance supplies an actual thread of the kind used in the manuscript. The proof selects a coherent sequence of links for the repeated period and recovers intermediate occurrence positions. The size threshold identifies a recurrent ν formula: the next marked formula of that size occurs as a subformula of the previous one, so the two are equal. The resulting equivalence is `periodic_manuscript_criterion`. The distinction between periodic and arbitrary branches is essential here. [PeriodicCriterion.v](PeriodicCriterion.v)

For the forward implication one tests the supplied manuscript witness only on ultimately periodic branches. Sample the thread together with its phase as the period repeats. Each premise occurrence has a unique parent, so two equal samples at successor times have equal predecessors. An infinite reverse orbit on $W$ possible samples is periodic from its start with period $W!$. To see this, search beyond the desired interval of length $W!$ for two equal samples at distance $d\leq W$. Propagate their equality towards the root and use $d\mid W!$. Thus every formula on the resulting periodic tail recurs. The least recurrent $\nu$-formula gives a size threshold on the whole tail. Following its occurrence until the next principal step supplies a greatest unfolding at that threshold. This proves the finite condition constructively. [Orbit.v](Orbit.v) and [PeriodicDDS.v](PeriodicDDS.v)

## A graph with two distinguishable occurrences

Write $G=\nu X.X$ and $K=\mu X.(X\mathbin{\&}X)$. Start at the sequent $K,G,G$. Unfold $K$ and apply $\&$. Both premises are $K,G,G$. In the first premise use exchange to unfold the first occurrence of $G$ once. In the second, unfold the second occurrence once. Restore the original positions and refer back to the root. The implementation makes both routes seven steps long by inserting a pair of exchanges in the first route. Thus any binary stream specifies a branch, with one bit read on each return to the root. The fact that the two occurrences of $G$ are syntactically identical matters. Exchange acts on their positions.

Every nonempty periodic route has a progressing thread. The finite checker accepts this graph. The proof constructs a finite set of path summaries containing all one-step summaries and closed under extension by an edge. For every summary with the same initial and final node it checks for a slot returning to itself with a greatest unfolding. Induction on the length of a path shows the finite certificate covers every path.

## Try these equations

Paste the following input into the web application.

```text
q0 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = mu(q1)
q1 : |- (mu X. (X & X)) & (mu X. (X & X)), (nu X. X), (nu X. X) = with(q2,q7)
q2 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[0](q3)
q3 : |- (nu X. X), (mu X. (X & X)), (nu X. X) = nu(q4)
q4 : |- (nu X. X), (mu X. (X & X)), (nu X. X) = ex[0](q5)
q5 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[1](q6)
q6 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[1](q0)
q7 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[1](q8)
q8 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[0](q9)
q9 : |- (nu X. X), (mu X. (X & X)), (nu X. X) = nu(q10)
q10 : |- (nu X. X), (mu X. (X & X)), (nu X. X) = ex[0](q11)
q11 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[1](q0)
```

## Why a constructive thread witness would imply LPO

Take an arbitrary branch. A manuscript thread may start at any finite depth. A progressing thread must have a recurrent greatest fixed point, and the only such formula occurring on this graph is $G$. Once the thread visits $G$, ancestry keeps it on the same occurrence through subsequent rounds. Each principal step on that occurrence unfolds $G$. Hence infinitely many principal steps give infinitely many choices of the corresponding premise of $\&$.

Consequently a thread witness for every branch gives, for every binary stream $b$, the disjunction “false occurs arbitrarily late” or “true occurs arbitrarily late.” Given any binary stream $f$, apply this to the cumulative disjunction

$$
b(n)=f(0)\lor f(1)\lor\cdots\lor f(n).
$$

If true occurs arbitrarily late, some $f(i)$ is true. If false occurs arbitrarily late, then each $f(i)$ is false. This is precisely LPO. Rocq checks this implication constructively, including the calculation of the two occurrence tracks and the conversion of arbitrary starting depths to round boundaries.

The obstruction concerns supplying a branch witness from the finite check. The full Rocq simulation uses the criterion for ultimately periodic branches under two premises about the executable parity monitor. For this example take the coinvariant $\top$ for one occurrence of $G$. The two coinduction premises, after exchange at the conclusion, are $\top,K,G$ by the $\top$ rule and $0,\top$ by identity. The resulting proof has four nodes counting the exchange. [Verification guide](../VERIFICATION.md) · [Try the two-clock example](https://anupamdas.github.io/cyc-muMALL-equals-ind-muMALL/)

## Verification

| Result | Rocq declaration |
| --- | --- |
| Manuscript progress entails finite acceptance for every locally correct graph | `PeriodicDDS.manuscript_progress_passes` |
| A rejected locally correct graph has a counterexample branch | `PeriodicDDS.rejected_manuscript_branch` |
| The equations pass the local rule checker | `TwoClocks.local` |
| Every binary stream gives a branch from the root | `ClockThreads.route_root`, `ClockThreads.route_is_branch` |
| Both seven-step occurrence maps | `TwoClocks.trace_round` |
| The graph passes the finite progress check | `two_clocks_accepted` |
| The manuscript thread predicate on such a branch | `ClockThreads.manuscript_thread` |
| Connecting the general manuscript predicate to the clock branches | `ClockBridge.general_thread_on_clocks` |
| Reflection from finite progress to the general manuscript predicate implies LPO | `ClockBridge.graph_reflection_implies_LPO` |
| Explicit checked inductive proof of the endsequent | `TwoClocks.constructive_conclusion` |

The sources are [Omniscience.v](Omniscience.v), [OmniscienceTest.v](OmniscienceTest.v), [OmniscienceThreads.v](OmniscienceThreads.v), and [ClockBridge.v](ClockBridge.v). The last file prints the assumptions of the reflection implication.
