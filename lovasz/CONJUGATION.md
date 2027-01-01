# Conjugation-closed connection sets: Hamilton cycles for every finite group

**Status.** The theorem is proved below and in Lean, with nothing assumed ([`lean/NormalCayley/General.lean`](lean/NormalCayley/General.lean), `isHamiltonian_of_conj`). A second AI session compiled the Lean file, re-derived every step below and found no gap. No independent expert has reviewed it. The full Lovász conjecture remains open.

**Update.** [SHIFTS.md](SHIFTS.md) contains this theorem, with a shorter proof, and extends it to graphs that are not Cayley graphs.

**Theorem.** Let G be a finite group with |G| ≥ 3, and let S generate G and be closed under conjugation. Then the Cayley graph Cay(G, S), which joins x to xs for s ∈ S, has a Hamilton cycle.

This contains Corollary 2 of [NORMAL_CAYLEY.md](NORMAL_CAYLEY.md), which is the case of solvable G. The other results there, on directed cycles and on sets that are invariant only under a subgroup, are not contained in it.

Examples: all transpositions in Sₙ, all 3-cycles in Aₙ, any conjugacy class that generates a simple group.

## Proof

We may assume S = S⁻¹. For a subgroup H, a *tour* of H is a Hamilton cycle of Cay(H, S ∩ H), and n = |H|.

**1. The square.** Let r, t ∈ S and x ∈ G. Then x, xr, xtr, xt is a closed walk of length 4 in Cay(G, S): the steps are r, r⁻¹tr, r⁻¹, t⁻¹.

Fix one tour T of H. Every coset of H will carry a left translate of T. Let {x, xr} be an edge of such a translate that is still on a cycle Z, and suppose that Z misses the coset xtH. As T has an edge with label r or r⁻¹, some left translate of T covers xtH and uses the edge from xt to xtr. Remove this edge and the edge from x to xr, and add the other two sides of the square. The result is one cycle that covers Z and xtH.

**2. Any edge will do.** Fix s ∈ S. The *neighbours* of a coset vH are the cosets vusH for u ∈ H. There are at most n. If wH is a neighbour of vH and x is any point of vH, then xt ∈ wH for some t ∈ S, a conjugate of s by an element of H. So wH can be joined to vH along any edge of the tour of vH that has not been removed yet. A coset has n such edges, and each joining uses up one edge on either side.

**3. Neighbours are adjacent to each other.** If u, uh ∈ H with h ∈ S, then vuhs = vus · s⁻¹hs. So vusH and vuhsH are equal, or can be joined as in step 2, with s⁻¹hs in place of s. In other words, as u runs through a tour of H, consecutive neighbours of vH can be joined to each other.

**4. Extending a tour.** *Let H have a tour, n ≥ 3 and s ∈ S. Then ⟨H, s⟩ has a tour.*

Consider unions U of cosets of H in ⟨H, s⟩, containing H, with a cycle on U built by step 1, such that every coset in U has used up at most 2 edges, or has all its neighbours in U. The tour of H itself is an example. Take U as large as possible. Suppose that a coset vH in U has o ≥ 1 neighbours outside U. It has used up at most 2 edges.

- If o ≤ n − 2, join all of them to vH directly. There are enough edges.
- If o = n − 1, some two of them, vusH and vuhsH, are different and consecutive as in step 3. Join the first to vH, the second to the first, and the remaining n − 3 to vH. This needs n − 2 edges of vH.
- If o = n, all neighbours are different, and we can take three consecutive ones. Join the first to vH, the second to the first, the third to the second, and the remaining n − 3 to vH. This again needs n − 2 edges.

Each new coset has used up at most 2 edges, vH now has all its neighbours in U, and other cosets have not changed. This contradicts the choice of U. So U contains all neighbours of its cosets. It is then closed under right multiplication by H and s, so U = ⟨H, s⟩.

*Why two consecutive ones exist if o = n − 1.* If one u₀ ∈ H gives a neighbour inside U, the other n − 1 elements give different neighbours outside, and the two elements after u₀ on the tour work. If all u ∈ H give neighbours outside, these are not all equal since o ≥ 2, so they change somewhere along the tour.

**5. Start.** Some subgroup of order at least 3 has a tour. If s ∈ S has order at least 3, take ⟨s⟩. Otherwise all elements of S other than 1 are involutions, and there are two different ones a, b, since |G| ≥ 3. Then ⟨a, b⟩ has the tour 1, a, ab, aba, ….

**6. End.** Take a subgroup H of order at least 3 with a tour, as large as possible. By step 4 it contains every s ∈ S, so H = G. ∎

## Where conjugation is used

Only in steps 1 to 3, always in the form t ∈ S ⟹ r⁻¹tr ∈ S. For a general S the square in step 1 does not close, so this proof says nothing about most cubic Cayley graphs, the case studied elsewhere in this folder.

## Prior work

A search on 26 December 2026 did not find this theorem. That is weak evidence, since the proof is short. Montellano-Ballesteros and Santiago Arguello, [Hamiltonian normal Cayley graphs](https://www.dmgt.uz.zgora.pl/publish/pdf.php?doi=2214) (2019), prove it when S contains special elements. Their second paper, [Hamiltonian cycles in normal Cayley graphs](https://link.springer.com/article/10.1007/s00373-019-02090-7) (2019), could not be opened: Springer was down, and we found no copy on arXiv or elsewhere. [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/s00373-019-02090-7?fields=title,tldr) gives a one-sentence machine-made summary: conditions on the *orders* of the elements of S that imply a Hamilton cycle, built explicitly. That suggests extra assumptions on S, not the general theorem, but it is not proof. **The paper must be read before anyone calls this theorem new.** Witte, [On Hamiltonian circuits in Cayley diagrams](https://www.sciencedirect.com/science/article/pii/0012365X82901741) (1982), was seen through an automated reader of a rough scan, not line by line; the reader found nothing on sets closed under conjugation.

## Check

[`check_normal_cayley.py`](check_normal_cayley.py) found Hamilton cycles in all 120 small cases it tested, 38 of them in the nonsolvable groups A₅, S₅ and PSL(2,7). It searches for cycles directly and does not follow this proof. The second session ran the construction itself on 476 pairs (G, S) up to order 2,520, counting removed edges. No new coset used more than 2, and every final tour was correct.
