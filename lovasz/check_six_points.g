# Finite steps of SIX_POINTS.md.
#   gap -q -o 6g -x 100000 check_six_points.g > six.out
#   python3 check_six_points.py six.out
SetInfoLevel(InfoWarning, 0);
F := FreeGroup("a", "b", "c");; a := F.1;; b := F.2;; c := F.3;;
t := a*b*a;; T := t*c;; gens := [a, b, c];;
# (ab)^3 = 1 and aba commutes with c(ab)c
rels := [a^2, b^2, c^2, (a*b)^3, Comm(t, c*a*b*c)];;
loopLetters := [3, 2, 3, 3, 2, 3];;     # the loop cabaca cabaca without its letters a

Table := function(r, sub, max)
  return CosetTableFromGensAndRels(gens, Concatenation(rels, r), sub : max := max, silent := true);
end;;

# 1. The groups Q with (bc)^m = 1 for small m, and the cases |ac| = 2, 3.
for m in [1..6] do
  x := Table([T^4, (b*c)^m], [], 100000);;
  Print("#order of bc divides ", m, ": group of order ", Length(x[1]), ", points ",
        Length(Table([T^4, (b*c)^m], [b, c], 100000)[1]), "\n");
od;
for i in [2, 3] do
  Print("#(ac)^", i, " = 1: points ", Length(Table([T^4, (a*c)^i], [b, c], 100000)[1]), "\n");
od;

# 2. Their quotients in which bc keeps its order.
Quotients := function(m)
  local G, h, P, N, q, x, D, tri, cs, w, g, i, E, R, pos;
  G := F / Concatenation(rels, [T^4, (b*c)^m]);
  h := IsomorphismPermGroup(G); P := Image(h);
  for N in NormalSubgroups(P) do
    q := NaturalHomomorphismByNormalSubgroup(P, N); R := Image(q);
    x := List(GeneratorsOfGroup(G), g -> Image(q, Image(h, g)));
    if Order(x[2]*x[3]) = m and Order(x[1]*x[2]*x[1]*x[3]) = 4 then
      D := Group(x[2], x[3]); cs := RightCosets(R, D);
      pos := g -> Position(cs, D*g);
      tri := Set(List(RightCosets(R, Group(x[1], x[2])), function(z)
        local g; g := Representative(z); return Set([pos(g), pos(x[1]*g), pos(x[1]*x[2]*g)]); end));
      w := []; g := One(R);
      for i in loopLetters do Add(w, pos(g)); g := x[1]*x[i]*g; od;
      Print("CASE ", m, " ", Size(R), " ", Length(cs), " 0 | ", w, " | ", tri, "\n");
    fi;
  od;
end;;
for m in [4, 6, 7, 8, 9] do Quotients(m); od;

# 3. Groups G with T^4 <> 1: |bc| = m in Q, z = T^4 of order n, (bc)^m = z^j.
Lifts := function(m, ns)
  local n, j, x, p;
  for n in ns do for j in [0..n-1] do
    x := Table([T^(4*n), (b*c)^m*T^(-4*j)], [], 60000);
    if x = fail then Print("#no result for ", [m, n, j], "\n");
    else
      p := List([1, 3, 5], i -> PermList(x[i]));
      if Order(p[1]*p[2]*p[1]*p[3]) = 4*n then
        Print("LIFT ", [m, n, j], " | ", x{[1, 3, 5]}, "\n");
      fi;
    fi;
  od; od;
end;;
Lifts(6, [2..6]);; Lifts(7, [2..6]);; Lifts(8, [2, 3, 4, 5, 6, 9]);;

# 4. Coincidences: two of the six points equal, or a further pair of neighbours.
Coincidences := function(m)
  local pts, g, i, j, w, k, d, e, x, D, r, open, small;
  pts := []; g := One(F);
  for i in loopLetters do Add(pts, g); g := g*gens[i]*a; od;
  D := Concatenation(List([0..m-1], i -> (b*c)^i), List([0..m-1], i -> (b*c)^i*b));
  open := []; small := [];
  for i in [1..5] do for j in [i+1..6] do
    w := pts[i]^-1*pts[j];
    for k in ["equal", "neighbours"] do for d in D do
      if k = "equal" then e := [w^-1*d]; else e := List(D, y -> w^-1*d*a*y); fi;
      for r in e do
        x := Table([T^4, (b*c)^m, r], [b, c], 20000);
        if x = fail then AddSet(open, [k, i-1, j-1]);
        elif Length(x[1]) > 1 then AddSet(small, [k, i-1, j-1, Order(PermList(x[3])*PermList(x[5]))]); fi;
      od;
    od; od;
  od; od;
  Print("#|bc| = ", m, ": relations that leave an unbounded group (the 8 known pairs): ", open, "\n");
  Print("#|bc| = ", m, ": relations that leave a small group [kind, i, j, action of bc on the points has order]: ", small, "\n");
end;;
Coincidences(10); Coincidences(12);
QUIT;
