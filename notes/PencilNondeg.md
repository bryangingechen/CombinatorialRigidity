# PENCIL-NONDEG: which multigraphs have a nondegenerate pencil realization

The plan and the record of the study behind Phase 46 (work log `notes/Phase46.md`). A read-only study in a
cloud session (Opus 5.6, 2026-12-22) was asked whether the two known necessary conditions are sufficient, and
returned a proof that they are. Sections 2 and 4 to 6 are its report, as it was written; the other sections are the
coordinator's. The project's own; the study did no literature search, and no claim of novelty is made.

## 1. The theorem

A *hub* is a body of degree at least three, and `A_v = N_{≥3}[v]`. Let `K` be an infinite field, `d ≥ 3`, and `G` a
finite multigraph without loops. Then `G` has a pencil realization that is nondegenerate in dimension `d` exactly when
- **(A)** `|A_v| ≤ 3` at every body `v`, that is, every body of degree at least three has at most two neighbours of degree at
  least three, and
- **(B)** no triangle of `G` contains two hubs.

**Status: proved on paper, and in Lean** (Phase 46: `pencilNondegFeasible_iff` at `d = 3`, item 1;
`gradedPencilNondegFeasible_iff_hub_conditions` in dimension `d`, item 2; 2.7 is
`exists_isNondegPencilRealization_forall_restrict`, item 5; 2.8 `holdsGenerally_plane_ne`, items 6a and 6b; 2.6
`exists_pencilHubConditions_not_gradedPencilNondegFeasible`, item 7). The coordinator
checked every step of section 2 against the definitions of the blueprint on 2026-12-22, 2.7 and 2.8 included, and found
no gap. The Lean's conditions are those of
`Graph.PencilHubConditions` (`Pencil/Motive.lean`), and `PencilNondegFeasible.hub_conditions` is the necessity at `d = 3`.

## 2. The proof

No result from outside the project is used.

### 2.1 Reduction to one requirement at a time (d = 3)

Assume (A) and (B). By (A), the parametrization `def:pencil-parametrization` is defined. Γ(G) is a vector space, and p(μ), n(μ) are polynomial in μ. By `lem:pencil-parametrization`(1), the incidences p_w ∈ π_v for w ∈ N[v] hold at every μ. So μ ∈ U(G) exactly when finitely many families of vectors are independent:
- every p_v ≠ 0 and every n_v ≠ 0;
- (i) p_u, p_v at each edge uv;
- (ii) the n_w with w ∈ A_v, at each v;
- (iii) the p_w with w ∈ N[v], at each v that is not a hub.

If each family is independent at some μ of its own, then for each some maximal minor is a nonzero polynomial. The product of these minors is a nonzero polynomial, and as K is infinite it is nonzero at some μ. That μ lies in U(G). So it is enough to treat each family separately.

**Immediate families.**
- *(ii), and n_v ≠ 0 at a hub.* The normals of hubs are the free parameters m_w. Give the at most three hubs of A_v different basis vectors.
- *p_v ≠ 0.* Give the hubs of A_v different basis vectors, and complete them with auxiliary vectors.
- *(iii) when |N[v]| ≤ 2.* This is (i) at an edge, or p_v ≠ 0.
- *n_v ≠ 0 when v is not a hub.* Take μ where the points of N[v] are independent, by (iii). The last three auxiliary vectors of v occur in no point, so choose them to complete these points to three independent vectors.

Two families remain: (i), and (iii) at a body with two distinct neighbours.

**Index choices.** Let e_1, …, e_4 be the standard basis of K⁴. Give each hub w an index f(w) and put m_w = e_{f(w)}. If f is injective on A_v and j is not in f(A_v), then the auxiliary vectors of v can be chosen among the e_i so that p_v = ±e_j. The auxiliary vectors of different bodies are independent parameters, so these choices do not interfere.

### 2.2 Condition (i) at an edge uv

*|A_u ∪ A_v| ≤ 4.*
- If u and v are both hubs, both sets contain u and v, and each has at most one more member.
- If only u is a hub, both sets contain u, |A_u| ≤ 3, and |A_v| ≤ 2 because v has at most two neighbours and is not in A_v.
- If neither is a hub, each set has at most two members.

So f can be injective on A_u ∪ A_v. The sets of unused indices, C_u and C_v, are both nonempty. We need j ∈ C_u and k ∈ C_v with j ≠ k, and then p_u = ±e_j and p_v = ±e_k are independent.

This fails only if C_u = C_v is a single index. Then A_u and A_v have three members each and the same image under f, so A_u = A_v. A body that is not a hub has |A| ≤ 2, so u and v are both hubs. The third member is a hub adjacent to both, which gives a triangle with two hubs, against (B). ∎

### 2.3 Condition (iii) at a body v that is not a hub, with neighbours a ≠ b

Here N[v] = {v, a, b} and A_v ⊆ {a, b}.

**Both a and b are hubs.** If they were adjacent, v, a, b would be a triangle with two hubs. So b ∉ A_a and a ∉ A_b. Put f(a) = 1 and f(b) = 2. Each of A_a∖{a} and A_b∖{b} has at most two members, and contains neither a nor b. Colour their members with 3 and 4 so that f is injective on each set. This is possible:
- if the sets are disjoint or equal, it is clear;
- if they share exactly one member, colour it 3 and the others 4.

Then f(A_a) ⊆ {1,3,4}, f(A_b) ⊆ {2,3,4} and f(A_v) = {1,2}. Take p_a = ±e_2, p_b = ±e_1, p_v = ±e_3.

**Exactly one is a hub, say a.** Put f(a) = 1, and give the at most two other members of A_a the indices 3 and 4. So p_a = ±e_2 is allowed. The body b is not a hub and has v, also not a hub, among its at most two neighbours, so |A_b| ≤ 1. If A_b = {y} and y has no index yet, put f(y) = 1. Let p_b = ±e_j with j ∈ {3,4} and j ≠ f(y), and let p_v = ±e_k with k the other member of {3,4}. This is allowed, as f(A_v) = {1}. The case where a and b are adjacent, y = a, is included.

**Neither is a hub.** Then A_v = ∅. Each of a and b has v among its at most two neighbours, so |A_a|, |A_b| ≤ 1. Give every hub the index 1, and take p_a = ±e_2, p_b = ±e_3, p_v = ±e_4.

In each case the three points are different basis vectors up to sign. This proves sufficiency for d = 3. ∎

### 2.4 Sufficiency in dimension d

Take a nondegenerate realization at d = 3 and the family of d−3 zero lifts. By `lem:pencil-lift-realization` this gives a realization that is nondegenerate in dimension d. ∎

### 2.5 Necessity in dimension d, over any field

Let (b, Π) be nondegenerate in dimension d. By `lem:pencil-adjacent-incidence`, b_w ∈ Π_v for w ∈ N[v].

**(A).** If A_v had four members, their subspaces would all contain b_v ≠ 0, but (ii) bounds the dimension of the intersection by 4 − 4 = 0.

**(B).** Let x, y, z be a triangle with y and z hubs. Each of x, y, z lies in N[y] and in N[z], so b_x, b_y, b_z ∈ Π_y ∩ Π_z. By (ii) at y this has dimension at most 2. By (i), b_y and b_z are independent, so they span it.
- If x is not a hub, then N[x] = {x, y, z}, and its three normals lie in a two-dimensional space, against (iii).
- If x is a hub, then b_y, b_z ∈ Π_x. So Π_x ∩ Π_y ∩ Π_z has dimension at least 2, but (ii) at y with T = {x, y, z} bounds it by 1. ∎

### 2.6 "Infinite" cannot be dropped

Let K = F_q and N ≥ 4, and subdivide each edge of K_N once. The N original bodies are hubs, no two adjacent, and there are no triangles. So |A_v| ≤ 2 everywhere, and (A) and (B) hold. Any two hubs a, b have a common neighbour x, so (ii) at x makes n_a and n_b independent. This needs N different points of projective 3-space over F_q, which is impossible if N > (q⁴−1)/(q−1). ∎

### 2.7 By-product: independent points on every path

**Claim.** Under (A) and (B), at a general nondegenerate realization at d = 3, p_u, p_v, p_w are independent for every path u–v–w with u ≠ w.

*Proof.* As in 2.1, one μ for each path is enough. If v is not a hub, this is (iii). Let v be a hub, and put f(v) = 1 and S_x = A_x∖{v} for x ∈ {u, v, w}. As v lies in all three sets A_x, each S_x has at most two members. If u is not a hub, then |S_u| ≤ 1, and the same holds for w.
- S_v ∩ S_u ⊆ {u}. Another member c would be a hub adjacent to v and u, and v, c, u a triangle with two hubs. Likewise S_v ∩ S_w ⊆ {w}.
- u ∉ S_w, as otherwise u, v, w is a triangle with hubs u and v. Likewise w ∉ S_u.
- |S_u ∩ S_w| ≤ 1. Otherwise S_u = S_w has two members, so u is a hub and u ∈ S_u = S_w, which was excluded.
- No element lies in all three sets, as it would be u, and u ∉ S_w.

Add new dummy elements so that each set has exactly two members. The sets are now three edges of a graph, any two sharing at most one vertex, with no vertex on all three. So they form a triangle, or a graph that becomes a triangle when vertices are identified. Colour that triangle's vertices 2, 3, 4 and pull the colouring back. Then f is injective on each A_x, and the three sets miss three different indices in {2, 3, 4}. Those give the three points. ∎

**Consequence.** A general nondegenerate realization of G restricts to a nondegenerate one of every subgraph H at once. Conditions (i) and (ii) for H are conditions for G on smaller sets, and (iii) for H follows from the claim, from (i), or from p_v ≠ 0. So `lem:pencil-nondegenerate-restrict` holds without its hypothesis on lost neighbours.

### 2.8 By-product: distinct panels

**Claim.** Let G be simple with (A) and (B). At a general nondegenerate realization at d = 3, π_u ≠ π_v for every edge uv in no triangle. In a triangle, all three panels are equal at every nondegenerate realization.

*Proof.* In a triangle at least two bodies are not hubs, by (B). The panel of each is the plane through the three independent points. The third body's panel also contains these points.

Now let uv be in no triangle. Again one μ for each edge is enough.
- *Two hubs:* this is (ii).
- *v a hub, u not, u of degree one:* π_u passes through p_u, p_v and a free auxiliary point, which can be chosen off π_v.
- *v a hub, u not, u with another neighbour t:* t and v are not adjacent, so v ∉ A_t. Then m_v is not a factor of p_t, so p_t ∉ π_v at some μ. But p_t ∈ π_u.
- *Neither a hub, one of degree one:* use a free auxiliary point, as above.
- *Neither a hub, with other neighbours t of u and w of v:* t ≠ w. It is enough that p_t, p_u, p_v, p_w are independent, as then p_t ∉ π_v. Here A_u ⊆ {t} and A_v ⊆ {w}.
  - *t, w adjacent hubs:* f(t) = 1, f(w) = 2. A_t and A_w have at most one further member each, s and r, and s ≠ r by (B). Put f(s) = 3 and f(r) = 4. Take p_t, p_w, p_u, p_v = ±e_4, ±e_3, ±e_2, ±e_1.
  - *t, w nonadjacent hubs:* f(t) = 1, f(w) = 2, the other members coloured 3 and 4 as in 2.3. Take ±e_2, ±e_1, ±e_3, ±e_4 for p_t, p_w, p_u, p_v.
  - *Only t a hub (or only w, by symmetry):* f(t) = 1, the others of A_t get 3 and 4, and p_t = ±e_2. A_v = ∅, so take p_v = ±e_1. A_w has at most one member. If it is y ≠ t, give y the index 3 if it has none. Let p_w and p_u be ±e_3 and ±e_4 in the order that avoids f(y) for p_w.
  - *Neither a hub:* all hubs get index 1, and |A_t|, |A_w| ≤ 1. Take p_t, p_w, p_u, p_v = ±e_2, ±e_3, ±e_1, ±e_4. ∎

**Consequence.** By claim (c) at d = 3, already in the tree, a general nondegenerate realization has the deficiency rank. So every triangle-free simple graph with (A) has a realization at the deficiency rank with distinct points and distinct panels at every edge. For such graphs (B) is empty. This includes K_{2,3}, which has a planar-rigid set, so it partly answers another open question in `pencil-theorem.tex`.

## 3. What was computed

`notes/scripts/natural/nondeg_suff.py`, from the study's script, exact arithmetic, seeded; rerun by the coordinator on
2026-12-22. Every graph counted satisfies (A) and (B), and none failed.

| Population | Graphs | Checked |
|---|---|---|
| all simple graphs on 1 to 9 bodies | 2,342 | a realization over Q, and the index choices of 2.2 and 2.3 |
| all simple graphs on 10 bodies | 6,440 | the same |
| loopless multigraphs on 2 to 6 bodies, multiplicity at most 3 | 3,095, of which 3,007 not simple | the same |
| random multigraphs on 2 to 14 bodies | 20,000, of which 15,431 not simple | the same |
| simple graphs on 2 to 8 bodies, `d = 4`, a random lift | 701 | the definition in dimension 4 |

The study also reported checks of 2.7 and 2.8 and of larger graphs, with no failure (measured, scripts not retained).
No rank was computed, and nothing was run over a finite field. The proof carries the claim, not the runs.

## 4. What gets shorter in the induction

- **`lem:pencil-nondegenerate-dimensions`: the main saving.** The projection K^{d+1} → K⁴ goes, and 2.4–2.5 replace it. In `Feasible.lean`, most of lines 187–743 serve only that proof. I searched 20 of its helpers by name, and none occurs in another file.
- **`lem:pencil-nondegenerate-restrict`**: a shorter statement, by 2.7.
- **Cases (3)–(7)**: "the smaller graph has a nondegenerate realization" is immediate, as (A) and (B) pass to subgraphs.
- **Claim (c)**: its hypothesis can be read off the graph.

**Not shorter:** the seven cases, the lifts, the polynomials E and E_Z, `lem:pencil-rest-points` and `lem:pencil-rest-lifts-trivial`. They concern rank and extension, not existence.

## 5. Text that the theorem makes out of date

The first item and the first open question were changed with item 1 of Phase 46; the third question was changed with item 6b.

- `pencil-realizations.tex`, after `lem:pencil-nondegenerate-necessary`: "We do not know whether the two conditions are sufficient".
- `pencil-theorem.tex`, near line 374 ("is open"), and the first and third open questions, from about line 3866.
- The PENCIL-NONDEG entries in `ROADMAP.md`, `notes/IdeaBacklog.md` and `notes/Phase45-design.md` §7 and §9.4.

## 6. A Lean detail

`Graph.PencilHub` uses a natural-number degree, which is 0 where infinitely many edges meet. So the Lean theorem should assume finitely many edges, or local finiteness, besides `[Finite α]` and no loops. `gradedPencilNondegFeasible_iff` has no such assumption today, so check whether its replacement needs one.
