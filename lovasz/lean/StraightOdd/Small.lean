import StraightOdd.Fast

/-! The rules for `n = 7` and `n = 5`. Each list of certificates is checked by the kernel for all numbers of
vertices of a block. -/

namespace StraightOdd

/-- the forms of a part with two vertices -/
def Ps (n : ℕ) (A : Par) : List Prt := 
  ([0, 1, 2].filter A.hi).map (pairHi n A) ++ ([0, 1, 2].filter A.lo).map (pairLo n A)
/-- the parts with three or more vertices, at most three light, that are not big -/
def Ms (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n / 2 + 1)).flatMap fun p => ([0, 1, 2, 3].filter fun s => 3 ≤ s + p).map fun s => (s, p)
/-- the numbers of heavy vertices of a big part -/
def Hs (n : ℕ) : List ℕ := (List.range (n + 1)).filter fun p => n < 2 * p

/-- All checks for a scheme. `G` says that there is a big part. -/
structure Checks (n : ℕ) (K : List (ℕ × ℕ)) (A : Par) (cs : List Cert) (G : Bool) : Prop where
  p1 : ((Ps n A).all fun x => fast n K A cs x noP true G none 2) = true
  p2 : ((Ps n A).all fun x => (Ps n A).all fun y => fast n K A cs x y true G (some 0) 4) = true
  m1 : ((Ms n).all fun m => fast n K A cs noP (many n A m.1 m.2) true G (some 1) (m.1 + m.2)) = true
  m2 : ((Ms n).all fun m => (Ps n A).all fun x =>
    fast n K A cs x (many n A m.1 m.2) true G (some 0) (2 + (m.1 + m.2))) = true
  l1 : ((List.range (n / 2 + 1)).all fun p => fast n K A cs noP (large n A p) false G (some 1) p) = true
  l2 : ((List.range (n / 2 + 1)).all fun p => (Ps n A).all fun x =>
    fast n K A cs x (large n A p) false G (some 0) (2 + p)) = true
  b1 : G = true → ((Hs n).all fun p => fast n K A cs noP (bigP n A p) false false (some 1) p) = true
  b2 : G = true → ((Hs n).all fun p => (Ps n A).all fun x =>
    fast n K A cs x (bigP n A p) false false (some 0) (2 + p)) = true

def cs71 : List Cert :=
  [⟨0, 17, 0, 17, 0, 0, 68, 0, 0⟩,
   ⟨0, 0, 0, 17, 17, 0, 0, 0, 0⟩,
   ⟨3, 17, 0, 20, 0, 0, 80, 0, 0⟩,
   ⟨40, 0, 40, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]
def cs72 : List Cert :=
  [⟨0, 5, 0, 5, 0, 0, 20, 0, 0⟩,
   ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨5, 0, 5, 5, 5, 0, 0, 0, 0⟩,
   ⟨0, 3, 0, 3, 0, 0, 0, 0, 0⟩,
   ⟨5, 5, 5, 5, 0, 0, 20, 0, 0⟩]
def cs51 : List Cert :=
  [⟨0, 279, 0, 279, 0, 0, 1116, 0, 0⟩,
   ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨441, 279, 720, 0, 0, 0, 0, 0, 0⟩,
   ⟨720, 0, 640, 0, 80, 640, 0, 0, 0⟩,
   ⟨720, 0, 640, 80, 0, 0, 640, 0, 0⟩,
   ⟨360, 0, 0, 720, 360, 0, 1440, 0, 0⟩,
   ⟨441, 359, 640, 0, 0, 640, 0, 0, 0⟩,
   ⟨0, 47, 0, 248, 263, 248, 263, 0, 0⟩]
def cs52 : List Cert :=
  [⟨70, 630, 0, 700, 0, 0, 2800, 0, 0⟩,
   ⟨770, 630, 1400, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 560, 0, 560, 0, 0, 0, 0, 0⟩,
   ⟨0, 30, 0, 600, 630, 600, 0, 0, 0⟩,
   ⟨1467, 0, 700, 633, 0, 1333, 2800, 0, 0⟩,
   ⟨120, 0, 0, 1280, 1400, 1280, 0, 0, 0⟩,
   ⟨120, 0, 0, 1400, 1280, 0, 1280, 0, 0⟩]

def K7 : List (ℕ × ℕ) := [(1, 7), (2, 13), (3, 18), (4, 22), (5, 25)]
def K5 : List (ℕ × ℕ) := [(1, 5), (2, 9), (3, 12), (4, 14)]

def A71 : Par where
  h := 40
  g := 152
  m := 34
  th := 20
  pr p := if p = 0 then 0 else if p = 1 then 152 else 320
  fl p := if p = 0 then 0 else if p = 1 then 1 else 4
  ce p := if p = 0 then 0 else if p = 1 then 2 else 4
  sn _ := 0
  sd _ := 1
  hi p := Nat.ble p 1
  lo p := Nat.ble 1 p
  a s p := max 0 (80 * 14 - 40 * 7 * s - 80 * p - 152 * p)
def A72 : Par where
  h := 10
  g := 20
  m := 10
  th := 6
  pr p := 20 * p
  fl p := p
  ce p := p
  sn _ := 0
  sd _ := 1
  hi _ := true
  lo p := Nat.ble 1 p
  a s p := max 0 (20 * 14 - 10 * 7 * s - 20 * p - if p = 3 ∧ s ≤ 2 then (if s = 0 then 100 else 80) else 20 * p)
def A51 : Par where
  h := 720
  g := 2736
  m := 558
  th := 360
  pr p := if p = 0 then 0 else if p = 1 then 2736 else 5760
  fl p := if p = 0 then 0 else if p = 1 then 1 else 4
  ce p := if p = 0 then 0 else if p = 1 then 2 else 4
  sn p := if p = 0 then 0 else 1
  sd p := if p = 0 then 1 else if p = 1 then 8 else 4
  hi p := Nat.ble p 1
  lo p := Nat.ble 1 p
  a s p := max 0 (1440 * 10 - 720 * 5 * s - 1440 * p - 2736 * p)
def A52 : Par where
  h := 1400
  g := 3920
  m := 1260
  th := 1120
  pr p := if p = 0 then 0 else if p = 1 then 3920 else 8400
  fl p := if p = 0 then 0 else if p = 1 then 1 else 3
  ce p := if p = 0 then 0 else if p = 1 then 2 else 3
  sn p := if p = 0 then 0 else if p = 1 then 1 else 3
  sd p := if p = 0 then 1 else if p = 1 then 10 else 16
  hi _ := true
  lo p := Nat.ble 1 p
  a s p := max 0 (2800 * 10 - 1400 * 5 * s - 2800 * p -
    if p = 2 ∧ s ≤ 2 then (if s = 0 then 11200 else 8400) else 3920 * p)


set_option maxHeartbeats 4000000 in
lemma checks71 : Checks 7 K7 A71 cs71 false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by simp, by simp⟩
set_option maxHeartbeats 4000000 in
lemma checks72 : Checks 7 K7 A72 cs72 true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel⟩
set_option maxHeartbeats 4000000 in
lemma checks51 : Checks 5 K5 A51 cs51 false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by simp, by simp⟩
set_option maxHeartbeats 4000000 in
lemma checks52 : Checks 5 K5 A52 cs52 true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel⟩

end StraightOdd
