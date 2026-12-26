# Coset enumerations for ORDER4.md. Run: gap -q check_order4.g < /dev/null
# Writes order4_groups.txt: for each group a line "d order m k v", then a, b, c as permutations (right multiplication).
SetInfoLevel(InfoWarning, 0);
F := FreeGroup("a", "b", "c");  a := F.1;  b := F.2;  c := F.3;
base := [a^2, b^2, c^2, (a*b)^3, (a*c)^4];
out := OutputTextFile("order4_groups.txt", false);  SetPrintFormattingStatus(out, false);

action := function(rels)  # the generators as permutations of F / <base, rels>
  local G, t;
  G := F / Concatenation(base, rels);
  t := CosetTableFromGensAndRels(FreeGeneratorsOfFpGroup(G), RelatorsOfFpGroup(G), []);
  return List(t{[1, 3, 5]}, PermList);
end;

# order, |ac|, |bc|, |abac|, degree d, number of points v
data := function(g)
  local P, D, K;
  P := Group(g);  D := Group(g[2], g[3]);  K := Intersection(D, D^g[1]);
  return [Size(P), Order(g[1]*g[3]), Order(g[2]*g[3]), Order(g[1]*g[2]*g[1]*g[3]), Size(D)/Size(K), Size(P)/Size(D)];
end;

save := function(g)
  local x, i, n, h, P;
  P := Group(g);  h := RegularActionHomomorphism(P);  n := Size(P);  i := data(g);
  AppendTo(out, i[5], " ", i[1], " ", i[3], " ", i[4], " ", i[6], "\n");
  for x in g do AppendTo(out, JoinStringsWithSeparator(List(ListPerm(Image(h, x), n), String), " "), "\n"); od;
end;

bipartite := function(g)
  local n, G;
  G := Group(g);
  return not IsSubset(Group(g[1]*g[2], g[1]*g[3]), G);
end;

# All quotients of <g> by normal subgroups inside A, in which a, b, c stay distinct involutions.
quotients := function(g, A)
  local P, L, M, h;
  P := Group(g);  L := [];
  for M in NormalSubgroups(P) do
    if IsSubgroup(A, M) then
      h := List(g, x -> Image(FactorCosetAction(P, M), x));
      if ForAll(h, x -> Order(x) = 2) and Size(Set(h)) = 3 then Add(L, h); fi;
    fi;
  od;
  return L;
end;

Print("Section 5, K/N of order 2: [ order, |ac|, |bc|, |abac|, d, v ], bipartite\n");
for s in [b*c*b, c*b*c*b*c] do
  g := action([(b*c)^6, Comm(a, s)]);
  Print(" a commutes with ", s, ": order ", Size(Group(g)), "\n");
  for h in quotients(g, Group(g)) do
    i := data(h);  Print("   ", i, " ", bipartite(h), "\n");
    if i[5] = 6 and bipartite(h) then save(h); fi;
  od;
od;

Print("Section 5, K a four-group and z = (bc)^6 moved by a\n");
for s in [b*c*b, c*b*c*b*c] do for e in [0, 1] do
  Print("   aza = ", s, " z^", e, ": ", data(action([(b*c)^12, a*(b*c)^6*a*(s*(b*c)^(6*e))^-1])), "\n");
od; od;

# Section 6. g: the generators of G/R on the points, with a sign attached. All G with this quotient by a cyclic group R
# of rotations that ab and ac centralise are quotients of U.
extensions := function(name, l, v)
  local g, P, H, w, u, U, A, h;
  g := List(l, x -> PermList(x + 1) * (v+1, v+2));  P := Group(g);
  H := Image(IsomorphismFpGroupByGenerators(P, g));
  w := List(RelatorsOfFpGroup(H), r -> MappedWord(r, FreeGeneratorsOfFpGroup(H), [a, b, c]));
  u := action(Concatenation(List(w, r -> Comm(r, a*b)), List(w, r -> Comm(r, a*c))));
  U := Group(u);  A := NormalClosure(U, Group(Concatenation([()], List(w, r -> MappedWord(r, [a, b, c], u)))));
  Print(" ", name, ": order of G/R ", Size(P), ", order of U ", Size(U), "\n");
  for h in quotients(u, A) do
    if data(h)[6] = v and data(h)[3] >= 3 then Print("   ", data(h), "\n");  save(h); fi;
  od;
end;
Print("Section 6, d = 4\n");
extensions("octahedron", [[0,1,4,5,2,3],[2,3,0,1,4,5],[0,1,3,2,4,5]], 6);
extensions("line graph of the cube", [[0,2,1,4,3,8,9,10,5,6,7,11],[1,0,2,5,6,3,4,7,9,8,11,10],[8,9,2,10,4,11,6,7,0,1,3,5]], 12);
CloseStream(out);
QUIT;
