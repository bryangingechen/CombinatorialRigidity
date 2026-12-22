# Cold read: `pencil-lifting.tex` (reader A)

I read `pencil-lifting.tex` in full and in order. From the overview I read sections 1 to 4 and `sec:pencil-theorem-every-dimension`. My file viewer also returned the reduction section and the first pages of the induction section, so I had seen slightly more than you asked. I read nearly all of `pencil-realizations.tex`.

I checked small cases with modular arithmetic at random pictures: theta graph, C5, C7, K_4, K_{2,3}, K_{3,3}, d = 2, 3, 4. "Checked" below refers to that. Scripts are in the `scratch` subfolder.

# 1. Where I lost the thread

- **L5–10, "the lifted points are the normals of a pencil realization".** I came from the overview, where the lifted point is the body's *point* and the plane through the lifted points of N[v] is its *panel*. Here the lifted point is the normal, and the plane Π_v is not the panel; its polar is the body's flat.
  - The first warning is L176–181, and the comparison comes at L2041.
  - Until then I kept misreading "the plane Π_v" (L277, L333, L1331) as the panel.
  - One sentence at L10 saying "this reverses the overview" would have saved most of my rereading.
- **L17–18, "Base case~(2) of the reduction follows from it".** Nothing in my three files numbers the cases. The overview names four unnumbered ones, and I guessed "a simple two-edge-connected graph".
- **L58–71.** One paragraph brings in ∨, the complement isomorphism, C(x,y), C_e, the framework C, R(G,C) and the d = 2 convention. All are in the previous chapter, but I had to go there to read it.
- **L86–89, "For a simple graph the second condition is that every body has degree at least two".** I read "the second condition" as the second condition of admissibility, for which the sentence is false. It means "at least two neighbours" in the sentence just before.
- **L365–415, formalization note.** It sits at the end of the first subsection and discusses the lifting system, F(q), C', `lem:pencil-jj-chart`, `thm:pencil-jj-equality` and a hub-condition lemma. In reading order I had met none of these, so I skipped it.
- **L486–499, the three announced "cases of the statement".** They mention the flat lifted picture before it is introduced. The first is an implication from dimension d' to d, not a case. I understood the list only after finishing the next three subsections.
- **L836–857, then L859–901, then L962–1017.** The same computation (C(gx,gy) is a fixed linear image of C(x,y)) appears three times. The first two cite `lem:pencil-d-embedding-join`, which comes about 140 lines later under a title about the *screw embedding*. I looked back for it, then forward.
- **L1091–1116.** The definition of pencil realizations at d = 2 is buried between two lemmas on embeddings. L69 and L174 already needed it.
- **L1553–1573.** After a complete proof of the flat rank, a second description begins in new variables T = *^{-1}∘S. The reason given is that a later lemma uses the first part. I did not know what to keep from it.
- **L1909–1956.** Fifty lines on Jackson–Jordán and Whiteley separate the theorem from its consequence at L1958. I had forgotten where the argument stood.
- **L2352–2366.** Inside an example titled "The theta graph…" and opened with "Let d = 3", the graph becomes a 7-cycle and the dimension becomes 4.
- **L2523–2549.** I could not follow the Crapo–Ryan comparison (see section 2).

# 2. Terms and symbols without a definition I could find

- "Base case~(2)" (L18).
- "is a node of that chapter" (L2274). "Node" means nothing to a reader of the text.
- Λ_ĝ, "the screw map of ĝ" (L870), and "the formula displayed after \cref{def:meet}" (L888). Both are in chapters I lack. The second is the only justification offered for the key identity.
- "not vertical" (L278) in dimension d. It is explained only by "φ is injective on Π_v", and defined only at d = 3 in the overview.
- "near" (L593, L640) over an arbitrary field. It means "off the zero set of a polynomial nonzero at q_0", but is not said to.
- "the statement", used from L23 on as a proper name for `def:pencil-d-lifted-rank`, while also meaning the statement of a lemma.
- "The flat split" (L1575). The name is never explained, nor what splits.
- "homothety" and "the contraction step" (L913): later chapters, harmless.
- L2535–2543: "locally linear functions", "nodes", "the preimage of the picture of highest rank in which no closed neighbourhood rises in rank". Undefined, and I could not decode the last phrase.
- L2511: "Crapo's concurrence geometries". L2569–2574: "line-equivalent framework", "the centre of each plate". Undefined.
- "label to spare" (L406, L1840): formalization notes only.

**Overloaded symbols that slowed me down**

| Symbol | Meanings |
|---|---|
| flat | (d−2)-flat; "the flat of v"; the flat lifted picture; flat rank; flat split |
| C | the framework, and the function C(x,y) |
| C' | the d'-framework at L1231, and the framework of lines at L2064 |
| T | a matrix at L923, and a map at L1566 |
| N | N[v], K^N, and a rank at L1778 |
| n | n^i, normals n_v at L1779, the vectors n_v at L2099, and \|V(G)\| at L2426 |
| a, b | coefficients, affine heights, lifted points, and the two bodies of the theta graph |

Products are written ∨ while the exterior power is ⋀². The previous chapter explains this, this one does not.

# 3. Steps I could not reconstruct, or had to supply

I believe every proof in the chapter. Nothing stopped me for good. The gaps were these:

- **L738–745 and L1792–1796: a polynomial s for the rank, "as the extensors are nonzero".** I did not see why nonzero extensors matter, and the cited lemma is not in my files.
  - My reconstruction: the D−1 rows at an edge are taken as polynomials in C_e, such as C_e^i x_j − C_e^j x_i. These span the annihilator of C_e only when C_e ≠ 0.
  - The remark at L541 ("some minor of its rigidity matrix is nonzero, which is a polynomial condition") hides the same point.
- **L884–892: *∘⋀²g = det(g) Λ_ĝ∘*.** I verified it from ⟨*ω, η⟩ = ω∧η and ⟨ĝx, gy⟩ = ⟨x, y⟩, and it is true. The text gives only pointers. The rank statement does not need it, because *∘⋀²g∘*^{-1} is invertible by L848–854. The formula serves only to identify the collineation at L903.
- **L1300–1310 against L1588–1591.** Affine functions are identified with K³ by the dot product, and later with ⋀²K³ by a determinant. I worked out that * relates the two (it is the cross product), but the text does not say so.
- **L2341–2343.** The independence of the four and of the three extensors is asserted. The reason (four lifted points form a basis) is only in the overview.
- **L2457–2461.** "def_2 = 0 … as the partition into singletons has value −3" does not cover the other partitions. The values are right (checked).

# 4. Anything false or inconsistent

I found no false statement. I checked:

- **Formulas:** the flat rank formula, dim L(q) = 3 + def_2, and the general rank equal to the deficiency rank, at all six graphs for d = 2, 3, 4.
- **Theta graph:** ranks 29 and 30, dim L = 4, the fold in L(q).
- **Seven-cycle:** 59 against 60 in dimension four, and deficiencies 1 and 0.
- **By hand:** all twelve counts of `rem:pencil-parameter-count`, and the K_{2,3} and K_{3,3} families.

Points of wording or fit:

- L88, "the second condition", is false under its natural reading (section 1). Sure.
- L485 calls three things "cases of the statement", but the first is a transfer between dimensions. The third then follows from the first at d' = 2, as L2036–2038 half says. So the three are not parallel. Sure.
- L2295 and L2297: the title and "Let d = 3" do not cover the seven-cycle in dimension four. Sure, minor.
- L2289: "bounds the dimension of the lifting space by the number of bodies" undersells the subsection. Its real content is the count of families.

# 5. What I would ask the authors

1. **Is the flat lifted picture, in your reading, a cone over the planar framework?** At zero heights every panel b_v^⊥ contains the height directions. So all hinges contain one common (d−3)-flat, and each is the join of that flat with a pin. At d = 3 the panels are vertical planes and the hinges are vertical lines. A rigidity theorist would recognise coning at once, and `lem:pencil-d-embed-config-rank` would look familiar. The chapter never describes this picture.
2. **What does a non-regular picture look like?** "Regular" carries the one-witness lemma, but no example shows that it matters. K_{2,3} with x, y, z on a line seems to be one: the picture is admissible, dim L(q) = 4 instead of 3, the flat rank drops to 23, and a lifted picture over it has rank 24 (checked). A height there that is not globally affine cannot extend to a general picture.
3. **Is that also the second K_{2,3} family of L2470?** Such pictures have 9 parameters and 4 heights, again 13. If so, it shows why L818 declines to treat all the lifted pictures as irreducible. Neither passage mentions the other.
4. **Why "simple" in `thm:pencil-jj-equality`, when everything before is for multigraphs?** L(q) sees only adjacency, while def_2 counts parallel edges. With every edge of C5 doubled, dim L(q) = 5 but 3 + def_2 = 3 (checked). One sentence would settle it.
5. If the case of equal deficiencies follows from `lem:pencil-d-lifted-rank-of-le` at d' = 2, what is `cor:pencil-d-flat-lifted-rank` needed for?
6. Does the rank depend only on the span of the heights in L(q)/Aff(q)? The overview says so, and it is the real meaning of `lem:pencil-d-rank-scale-shift`. The chapter says only "T also mixes them" (L958).
7. Which later step uses the first part of `lem:pencil-flat-split` at nonzero heights, and for what?

# 6. My summary, from memory

A picture puts the bodies of a graph at points of the plane. It is admissible if adjacent bodies are at different points and no closed neighbourhood is on a line. In dimension d one adds d−2 heights, so each body gets a vector of K^{d+1}. This vector is the normal of the body's panel, and each hinge is the intersection of the two panels.

The lifted points of a closed neighbourhood span only three dimensions exactly when each height agrees there with an affine function. These heights form a linear space L(q). With heights in L(q) the lifted picture is a pencil realization with distinct adjacent panels. So a nonlinear condition has become linear once the picture is fixed.

The target statement is that a general picture with general heights in L(q) reaches the deficiency rank. One lifted picture at that rank suffices if its picture is regular, meaning that dim L(q) is least. The heights there solve a linear system whose coefficients are polynomials in the picture. Where the kernel does not shrink, a solution extends polynomially, by an adjugate argument. A nonzero minor then stays nonzero.

Next come linear maps of the normals:

- Invertible maps preserve the rank, so heights may be mixed invertibly and shifted by globally affine ones.
- Appending zero heights to pass from d' to d adds (D−D')(|V|−1) for a connected graph, since the extensors move by an injective map. So the target statement passes from d' to d when the deficiencies agree.

At d = 2 a lifted picture is just the planar framework: a line for each body and a pin for each edge. Its motions are exactly the families of affine functions h_v with h_u − h_v vanishing at q_u and q_v, and these correspond to L(q). Its rank is therefore 3|V| − dim L(q). Adding zero heights gives the flat rank D(|V|−1) + 3 − dim L(q). Counting families constant on the parts of a partition gives dim L(q) ≥ 3 + def_2.

For simple graphs with all degrees at least two, Katoh–Tanigawa's theorem in the plane, after rescaling the normals, gives the opposite inequality at a general picture. So the flat picture is short by def_2 − def_d, and it already suffices when the two agree.

At d = 3 the polarity turns normals into points and recovers the overview's reading. The theta graph shows the heights gaining the missing one: 29 becomes 30.

**What it is for.** The later induction takes from it:
- the target statement and the one-witness lemma;
- the two-polynomials lemma;
- dim L(q) = 3 + def_2 at a general picture;
- invariance under changes of the heights;
- the base case of equal deficiencies, and the embedding of dimension three in dimension d.

The reduction takes only "target statement implies realization".

*Checked back afterwards:* I had left out the polynomial section lemma's statement for arbitrary polynomial matrices, the flat split, and the bound dim L(q) ≤ |V(G)|.

# 7. Structure

The order definitions, target statement, linear maps, flat, dimension is right. I would change these things:

- **"Dimension three" (L2041) comes too late and is too long.** The two lemmas and L2147–2165 are what I needed directly after `lem:pencil-d-config-realization`. The bulleted dictionary (L2173–2271) restates each result I had just read; I skimmed it and learned almost nothing. L2273–2285 repeats an overview lemma already mentioned at L356–359.
- **Told several times:**
  - The shortfall def_2 − def_d: L348, L1727, L1966, L2265.
  - The definition of a motion: L1023, L1301, L1821.
  - The independence of adjacent lifted points, with the same proof: L304 and L2082.
  - "h_u − h_v vanishes at both ends": L1312 and L1355.
  - def_2 defined at L1445 and again in the lemma at L1460.
  - Whiteley's plates: L1664 and L2579.
  - The Jackson–Jordán derivation: here and in the overview.
- **Too short:** the meaning of regular (no example), what the flat lifted picture looks like, and the consequence of `lem:pencil-d-rank-scale-shift` for the span of the heights.
- **Badly placed:**
  - `lem:pencil-d-embedding-join`, first statement: it belongs before its first use.
  - Pencil realizations at d = 2.
  - The long formalization note at L365.
  - The seven-cycle, which deserves its own example. It shows that one height is not enough in dimension four, and that moral is not stated.
  - L2515–2521, on panels turning about fixed lines. It is the best geometric description in the chapter, and it is in a closing remark about scenes.
- **Purpose unclear after the first paragraph:** "Linear maps of the lifted points" lists formulas without saying it is about *comparing dimensions*. "Examples and remarks" is a mixture. All the others state their purpose well.

# 8. Where a figure would have helped

I drew these while reading. The first three matter most, in this order.

1. **The normal reading at d = 3.** The plane ζ = 0 with the lines of two or three bodies in it, the panels as planes through those lines, and the hinges crossing the plane at the pins. Left, zero heights: panels and hinges vertical. Right, nonzero heights: the same lines, with the panels tilted about them. This would explain the reversed reading, the planar framework, the flat rank and L2515–2521 together. The overview's figure of a lifted picture shows the other reading only.
2. **A picture beside its planar framework.** Points and edges on the left; on the right one line for each body and one pin for each edge, for the theta graph. I drew this for `lem:pencil-lifting-planes-motions`, where the passage from points to lines and from edges to pins is purely verbal. The overview's theta figure shows the picture and the fold, not the planar framework.
3. **Why the witness must be over a regular picture.** A schematic: the space of pictures as a base line, L(q) as fibres of constant dimension, a larger fibre at a special picture, a section through z_0 over a regular q_0, and a height in the larger fibre that does not extend. K_{2,3} with three collinear points could label the special fibre.

Lesser wishes:

- A small diagram of the maps between motions, F(q) and L(q), with the kernel of ⋀²φ and the dimensions, at `lem:pencil-flat-split`.
- A bar showing the flat rank, the deficiency rank and D(|V|−1), with the gaps def_2 − def_d and def_d marked. It could replace some of the four retellings.
- The two K_{2,3} families of L2466 side by side. Only the coplanar one would be new, since the overview already draws the other.
