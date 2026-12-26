# Coset enumerations for ORDER3_EVEN.md. Run: gap -q check_order3_even.g < /dev/null
# 1. All groups with (ab)^3 = (bc)^3 = 1 and a 6-cycle in Y with turns that are neither constant nor alternating.
# 2. The groups of the exceptional case of Lemma 5.
# 3. Hamilton cycles in the three small groups, checked step by step.
SetInfoLevel(InfoWarning, 0);
F := FreeGroup("a", "b", "c");  a := F.1;  b := F.2;  c := F.3;
base := [a^2, b^2, c^2, (a*b)^3, (b*c)^3];

action := function(rels)  # the generators as permutations of the group, by right multiplication
  local G, t;
  G := F / Concatenation(base, rels);
  t := CosetTableFromGensAndRels(FreeGeneratorsOfFpGroup(G), RelatorsOfFpGroup(G), []);
  return List(t{[1, 3, 5]}, PermList);
end;

hamilton := function(g, size, word)
  local x, seen, s;
  x := 1;  seen := [];
  for s in word do
    if x in seen then return false; fi;
    AddSet(seen, x);
    x := x^g[Position("abc", s)];
  od;
  return x = 1 and Length(seen) = size and Length(word) = size;
end;

words := [
  [24, 2, "ababacababacabcbababcbac"],
  [48, 4, "ababacababacabcbababcbacababacababacabcbababcbac"],
  [48, 6, "ababacabacabacbcababacacacbabcbababcbabcabacacbc"]];

report := function(name, rels)
  local g, size, l, w, found;
  g := action(rels);
  size := Size(Group(g));
  l := Order(g[1]*g[3]);
  found := "";
  for w in words do
    if w[1] = size and w[2] = l then found := Concatenation(" walk ", String(hamilton(g, size, w[3]))); fi;
  od;
  Print(name, ": |G|=", size, " |ab|=", Order(g[1]*g[2]), " |bc|=", Order(g[2]*g[3]), " |ac|=", l,
        " |abac|=", Order(g[1]*g[2]*g[1]*g[3]), found, "\n");
end;

for e in Tuples([0, 1], 6) do
  if Sum(e) in [1 .. 5] then
    report(Concatenation("turns ", Concatenation(List(e, String))),
           [b^e[1]*a*b^e[2]*c*b^e[3]*a*b^e[4]*c*b^e[5]*a*b^e[6]*c]);
  fi;
od;
z := (a*c)^3;
report("exceptional, (b aca)^2 = 1", [z^2, b*z*b*z, (b*a*c*a)^2]);
report("exceptional, (b aca)^2 = (ac)^3", [z^2, b*z*b*z, (b*a*c*a)^2*z]);
report("cube", [(a*c)^2]);
QUIT;
