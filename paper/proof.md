# The six-state Semple–Steel threshold is 19

**Theorem.** For every $n\ge19$, every unrooted binary phylogenetic tree with $n$ labelled leaves is defined by $\lceil(n-3)/5\rceil$ characters with at most six states each. The Semple–Steel counting lower bound shows that this number is best possible in the worst case. An 18-leaf tree containing an internal snowflake cannot be defined by three characters, even without a restriction on their numbers of states. Thus **$n_6=19$**.

A character is a map from the leaf labels to a state set. It is convex on a tree if the minimal subtrees of its different nonempty states are pairwise disjoint. To define a tree, the family must be convex on it and must allow no other phylogenetic tree on those labels up to label-preserving isomorphism. Competitors need not be binary, but their internal vertices have degree at least three.

The proof proceeds by reducing the number of leaves by five while reducing the number of characters by one. A finite, structurally inductive table handles the five starting sizes. Lean checks the upper bound independently of the auxiliary Python certificates. The lower bounds are from the literature.

## 1. Model and invariant

The **skeleton** J is the induced tree on the $n-2$ internal nodes of a binary
unrooted phylogenetic tree, with $m=n-3$ edges. Each node p has $3-\deg_J(p)$
incident taxa (leaves). Properly colour its edges with k colours; no colour may
appear more than five times. Deleting one colour gives a character: group
the leaves by component of the full tree after deletion. Each component
contains at least two leaves: each internal vertex retains degree at least
two since the deleted edges are a matching, and every finite nontrivial tree
has at least two leaves. Thus each character has at most six blocks, and it
is convex on the target. The state K(p,c) is the component of p for colour c;
states of different colours are treated as distinct. Along a skeleton path
a colour has equal endpoint states iff no edge of that colour occurs.
Consequently K(p) separates all nodes. Along an edge pq of colour c, the
other $k-1$ states agree and **no third vertex shares all $k-1$**: its path
from p would consist solely of colour c, impossible for a proper colouring
except for the edge pq itself.

We use a host-tree invariant to prove uniqueness. In any host tree with the labels
placed at arbitrary nodes (not necessarily distinct), assign a nonempty
connected region $R_s$ to each state s so that same-colour distinct states
have disjoint regions, and each label belongs to its prescribed regions.
Then, for every internal target node p, the **bag**
$A_p=\bigcap_c R_{K(p,c)}$ is nonempty. Call this property U.
No degree bound, leaf condition or size assumption on this host is needed.

Property U gives definability. In any competing phylogenetic tree, use as host
its tree of internal vertices, put each taxon at its internal neighbour, and
use the internal part of each minimal state subtree as its region. Every block
has at least two leaves, making this placement legitimate. Distinct bags are
disjoint since K separates vertices. By the degree sum, any competitor with
n leaves and all internal degrees at least three has at most $n-2$ internal
nodes. Hence the bags are singletons and exhaust the internal nodes. Every
taxon attaches at its prescribed bag. For a target edge pq, the path between
the two bags is in all $k-1$ common states, so it has no third vertex by the
observation above. Thus every target edge is realised, and the two internal
trees have equal edge counts. This is a label-preserving isomorphism,
including when arbitrary nonbinary competitors were initially allowed.

## 2. The five starting sizes

For $19\le n\le 23$, the required number of colours is four. The formal proof and the independent shape check use different certificates.

### Structural induction used in Lean

Root the skeleton at a cherry, an internal vertex with two incident taxa. The remaining branch is a full binary tree with one incoming internal edge per fork. Its weight, the number of forks, is $n-3$. At the root the two attached taxa already force a common point of its four state regions in every host.

A branch signature consists of four colour counts and a six-bit mask specifying pairs among the four regions at the first fork that must intersect. The incoming edge has colour zero in local coordinates. The other three names may be permuted. A valid signature certifies a proper colouring with these counts and these forced intersections, and also certifies the following implication: if the predecessor has a common point, every fork in the branch has one. A leaf has no incoming internal edge; its attached taxon forces a common point at its predecessor.

At a fork, choose permutations for the two child signatures so the three incident edge colours are distinct. Counts add, including the incoming edge. Across an edge of colour $c$, the other three regions are unchanged and the two $c$-regions are disjoint. Thus an intersection of unchanged regions passes across the edge. Also, if two unchanged regions both meet the two disjoint $c$-regions, they contain the bridge between those regions and meet each other. Pairwise intersections imply a common point by the Helly property of subtrees. These are local implications, valid in arbitrary host trees.

The finite portion is a proof by cases on branch weight, not an assumption about a tree generator. The 30 signatures in DPTable.lean and 145 split cases in DPBases.lean certify both orders of each child pair. For weight $w$ every fork splits as $w=1+i+j$. Each case specifies the two child signatures and their permutations and proves the required implications. For weights 16 through 20 the final signatures, numbered 25 through 29, have count vectors

$$
(5,3,4,4),\quad(4,4,4,5),\quad(5,4,4,5),\quad(5,4,5,5),\quad(5,5,5,5).
$$

Each count lies between one and five. The common point at the cherry starts the certified implication, giving the invariant at all vertices. The theorem SempleSix.Branch.base_certificate and the conversion of an arbitrary skeleton to such a branch are both checked in Lean.

### Independent finite check

Each certificate line is
`shape colours`: a non-plane tree written with x for a leaf, brackets
enclosing three children at the root and two elsewhere, followed by the
colour (0 through 3) of each incoming internal edge in preorder. Label the
x's left to right; arbitrary relabelling transports the construction.
Use `python3 verification/replay.py --example 23` to see the actual partitions.
`python3 verification/replay.py` reads all lines, independently checks colour capacities,
properness, states and the following certificate for U.

Initially link states sharing a leaf. Whenever two states a,b each meet
two different states d,e of one character, link a,b as well. This is sound
in any host: two disjoint connected subtrees d,e are joined by a unique
shortest bridge; every connected set touching both contains the bridge.
Equivalently root the host and compare the topmost nodes of the four
subtrees, as proved in Lean. The checker verifies every K(p) is a clique
in this closure. By the Helly property of subtrees, all regions in K(p)
have a common vertex: among their topmost nodes take one of maximum depth.
Thus U follows. The checker is a sufficient positive test, not a claim
that a failed four-cycle test proves nondefinability.

The independent checker canonicalises
the **full** tree by peeling leaves to its centre and sorting recursively.
It checks no two records represent the same unlabelled shape, and uses the
following separate count. Let B(n) count rooted unordered full binary trees
on n leaves. B(1)=1, and for splits i+j=n, $i\le j$ count B(i)B(j) when i<j,
or choose(B(i)+1,2) when equal. Vertex-rooted unrooted trees consist of
a marked leaf ($B(n-1)$) or an unordered triple of B branches totalling n.
Edge-rooted trees give B(n); oriented-edge-rooted trees give the ordered
sum over i+j=n of B(i)B(j). By tree dissymmetry, the unrooted count is
vertex-rooted plus edge-rooted minus oriented-edge-rooted. Indeed the
central object of the barycentric subdivision accounts for one mark,
and every noncentral vertex/edge mark pairs with the incidence toward
that centre (an edge with a marked endpoint). Both constructions respect
isomorphism. Thus equality of counts plus absence of duplicates proves
exhaustion, independently of the generator.

| n | distinct shapes = expected | extra pairs forced |
|---|---:|---:|
|19|5,098|2,678|
|20|11,020|6,433|
|21|23,846|16,404|
|22|52,233|39,335|
|23|114,796|93,862|
|Total|206,993|158,712|

## 3. Existence of an eligible five-matching for $n\ge24$

Call an internal edge eligible if at least one endpoint has skeleton degree
at most two. Write t,s for numbers of vertices of skeleton degrees three
and two. Then $m=2t+s+1$. If t=0 all $m\ge21$ edges are eligible; otherwise
at most $t-1$ edges have both ends of degree three, since those nodes induce
a forest. Hence there are at least 13 eligible edges except possibly m=21,
t=10, s=0 with nine high–high edges. A forest of maximum degree three can
be edge-coloured with three colours by rooting its components and giving
child edges distinct colours different from the parent edge. With at least
13 edges one colour is a matching of size at least five. In the exception
the ten degree-three vertices induce a tree; each has a high neighbour and
thus at most two leaf neighbours in J. The 12 eligible leaf edges therefore
touch at least six distinct high vertices. Select one at each of five.
In either case choose exactly five edges M.

## 4. Lifting without a separation assumption beyond matching

For each uv in M pick an endpoint of skeleton degree $\le 2$ and delete one taxon
at that endpoint. Contract uv. The operations are disjoint; contracting a
pair of trivalent nodes and deleting one pendant leaf restores trivalence.
The result is a binary tree on $n-5$ leaves, with skeleton $J'=J/M$. Let $\pi$ map
nodes of J to their images. By induction use the old colouring satisfying U
on J'. Pull every edge colour back along the bijection $E(J)\setminus M\to E(J')$ and
give all of M a fresh colour. Properness holds: at an expanded node all
old incident colours were distinct before expansion, and M is a matching.
Old state memberships are exactly $K'(\pi v,c)$ (all new edges are retained
when cutting an old colour); each deleted label inherits its incident old
states. Old colour capacities are unchanged; the new capacity is five.

Consider any model of the lifted characters. Restricting to the old colours
and retained labels, with the **same host and regions**, yields a model of
the smaller tree. Obtain all old bags $A_p$ by U. It remains to prove the new
state at v intersects $A_p$, $p=\pi v$. Denote its region by D.

Choose two different incident directions at v not in M; there are at least
two. Each has a taxon reachable without crossing M since in the residual
component no internal vertex has degree one. Both taxa therefore lie in D.
If either taxon projects to p, its host placement already lies in $D\cap A_p$.
Otherwise each direction is an old edge, and the two projected paths from p
start with distinct neighbours j,k of p in J'. This follows also by
contracting disjoint edges in a tree: paths not using contracted edges remain
simple paths. The chosen labels project to nodes in those respective
branches.

Suppose D misses $A_p$. Starting from D, walk from the first projected taxon's
node back to j, then do the same from the second to k. The growing connected
set meets the old bag at the current node a. For a next edge ab not incident
with p, some old colour c satisfies $K'(a,c)=K'(b,c)\ne K'(p,c)$, since no
third node shares all the states common to adjacent a,b. Adjoin that
state's connected region. It intersects the current set at $A_a$, reaches
$A_b$ and is disjoint from $A_p$. Thus the final connected set still avoids $A_p$
yet meets $A_j$ and $A_k$. The two edges pj,pk have distinct colours. Hence
for every old colour c, at least one of K'(j,c),K'(k,c) equals K'(p,c).
The final set meets every region defining $A_p$. These regions already
intersect at $A_p$, so Helly forces the final set to meet $A_p$, a contradiction.
This proves U for every lifted node. It also covers a newly resolved cherry
without asking any old character to distinguish a pendant edge.

Since $\lceil(n-3)/5\rceil=\lceil((n-5)-3)/5\rceil+1$, the induction covers all $n\ge19$.
The published lower obstruction at n=18 and the Semple–Steel lower bound
give $n_6=19$. The old and new colours induce distinct partitions:
each colour is used; distinct edge-component cuts by proper matchings are
distinguished by which internal edges change state (each block spans its
entire component because all residual internal degrees are at least two).

## 5. Threshold and sources

The [Semple–Steel counting bound, recalled by Li and Long](https://arxiv.org/html/2606.06905v1#S1), gives $d_6(n)\ge\lceil(n-3)/5\rceil$. For $n=18$ this is three. By [Huber, Linz, Moulton and Semple, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v31i4p42), an internal snowflake prevents definition by three characters. An 18-leaf instance is covered explicitly by [Li and Long, Proposition 11](https://arxiv.org/html/2606.06905v1#S6). Thus the general lower bound is not attained at 18; the construction proves attainment at every larger size.

The Lean theorem SempleSix.upper_six proves the upper bound in terms of the minimal spans of states. It does not depend on the independent enumeration. The counting bound and the 18-leaf obstruction are external published results, not axioms added to Lean. This AI-assisted research note has not been peer reviewed.
