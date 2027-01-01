import PancakeBounds.ShapeCheck

/-!
# Tables of forbidden joinings

Written by a program (see SHAPES.md); every table is proved by the kernel with its certificate.
-/

set_option maxRecDepth 100000

namespace Pancake.FT.SC
open Tree

def T0 : Tab := ⟨2, [],
  [[(1,2)]]⟩
def C0 : Tree :=
  br 0 (sk (sk (cs (br 1 (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (fin (lf 1 [1,0]))))))))))))) (cs (br 1 (sk (sk (sk (sk (fin (br 2 (sk (sk (sk
  (sk (fin (lf 0 [0,0]))))))))))))) (fin (br 2 (sk (cs (lf 2 []) (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 0 [1,0]) (fin (br 3 (sk (sk (sk (sk (fin
  (lf 0 [0,0]))))))))))))))))))))))))
theorem T0_sound : T0.Sound := tab_sound (c := C0) (by decide +kernel)

def T1 : Tab := ⟨4, [],
  [[(1,2)],[(3,4)],[(5,6)],[(0,2),(1,6)],[(0,2),(3,5)],[(0,2),(5,7)],[(0,3),(1,5)],[(0,4),(1,3)],[(0,4),(1,7)],[(0,4),(2,5)],[(0,4),(2,6)],[(0,4),(3,7)],
   [(0,5),(1,6)],[(0,5),(2,7)],[(0,5),(4,6)],[(0,6),(1,5)],[(0,6),(2,4)],[(0,6),(3,7)],[(0,7),(1,5)],[(0,7),(2,6)],[(1,3),(2,4)],[(1,3),(2,7)],[(1,3),(4,6)],
   [(1,4),(2,6)],[(1,5),(2,4)],[(1,5),(2,6)],[(1,5),(3,6)],[(1,5),(3,7)],[(1,6),(2,5)],[(1,6),(2,7)],[(1,6),(5,7)],[(1,7),(2,6)],[(1,7),(3,5)],[(2,4),(5,7)],
   [(2,5),(3,7)],[(2,6),(3,5)],[(2,6),(4,7)],[(3,5),(4,6)],[(3,7),(4,6)],[(0,3),(1,7),(4,6)],[(0,5),(1,7),(2,4)],[(0,6),(1,3),(2,5)],[(0,6),(1,3),(4,7)],
   [(0,6),(1,4),(3,5)],[(0,6),(2,7),(3,5)],[(1,4),(2,5),(3,6)],[(1,7),(2,4),(3,6)],[(1,7),(2,5),(4,6)]]⟩
def C1 : Tree :=
  br 0 (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [3,2,1,0]))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [0,2,1,0]))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  7 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0]))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (sk (sk (sk (sk
  (sk (cs (lf 28 []) (cs (lf 29 []) (fin (br 6 (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,1,0]))))))))))) (sk (sk
  (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,0,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0])))))))))))))))))))))))))))))))))))))))))
  (cs (lf 5 []) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 6 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [1,0,1,0]))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,0,1,0]))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf
  6 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 40 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,0])))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,1,0]) (sk (fin (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [0,0,1,0]))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,2,1,0]))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs
  (lf 6 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0]))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 [])
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 1 (sk (sk
  (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,1,0,0]))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [2,2,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0]))))))))))))))))))))))))))))))))))))))))) (cs (lf 8 []) (cs (br
  2 (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,0,0])))))))))))))))))))))
  (cs (lf 30 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,0]))))))))))) (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,0])))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0])))))))))))))))))))))
  (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,0]))))))))))))))))))))) (sk (sk (fin
  (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [1,1,1,0]))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 35 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0])))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (br 5 (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,0,0]))))))))))) (sk (sk (sk (sk (sk (fin (br 2 (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 1 [1,0,0,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,0]))))))))))))))))))))))))))))))) (cs
  (br 5 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0]))))))))))) (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk
  (cs (lf 38 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0]))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (cs (br
  5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0]))))))))))))))))))))) (sk
  (sk (cs (lf 4 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0]))))))))))) (sk (cs (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0]))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,1,0]) (fin (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 1 (sk (sk (cs (lf 2 [])
  (cs (lf 9 []) (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (cs (lf 31 []) (fin (br 5 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [1,2,0,0]))))))))))) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (fin (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,2,0,0]))))))))))))))))))))))))))))))))))))))))) (cs (lf 10 []) (fin (br 2 (sk (sk (sk (sk (sk (cs (lf 11 []) (cs (lf
  12 []) (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0]))))))))))) (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (cs (lf 4 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0]))))))))))))))))))))))))))))))) (fin (br 6 (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0])))))))))))))))))))))
  (sk (cs (lf 4 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0]))))))))))) (sk (cs (lf
  13 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,0,1,0]))))))))))))))))))))) (cs (lf 15 []) (fin (br 6 (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (sk (fin (br 4 (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [1,0,0,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0])))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 14 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 42 []) (sk (cs (lf 33 []) (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk
  (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,1,0]) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,0])))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,0,0]))))))))))) (sk (sk (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,1,0,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0])))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 38 []) (fin (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [2,0,1,0]))))))))))))))))))))))))))))))) (cs (lf 15 []) (fin (br 6 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 1 [1,1,0,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,0]))))))))))))))))))))) (cs (lf 16 []) (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0]))))))))))) (fin (br 4 (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 0 [1,0,0,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 18 []) (cs (lf 43 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  44 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0])))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,1,0])))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,0]))))))))))))))))))))) (fin (br
  5 (sk (sk (sk (cs (lf 45 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [2,1,1,0]))))))))))))))))))))))))))))))))))))))))) (cs (lf 17 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (lf 18 []) (cs (br 3 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,1,1,0]))))))))))))))))))))))))))))))) (sk (cs (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs
  (lf 46 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,0]))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs
  (lf 3 []) (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 0 [0,2,0,0]) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0])))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0]))))))))))) (sk (cs (lf 19 []) (fin (br 5 (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [1,0,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 22 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,0,0,0]))))))))))))))))))))) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (cs (lf 4 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,0]))))))))))))))))))))))))))))))))))))))))) (cs (br
  2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,0])))))))))))))))))))))
  (cs (lf 21 []) (sk (fin (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,0]))))))))))) (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,2,1,0]) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,0])))))))))))))))))))))))))))))))))))))))))
  (cs (lf 20 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,0])))))))))))
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,0])))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0]))))))))))) (sk (fin (br 4 (sk (sk (sk (sk (sk
  (sk (cs (lf 1 [2,0,0,0]) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,0]))))))))))))))))))))))))))))))) (cs (lf 21 []) (sk
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [2,0,0,0]))))))))))))))))))))) (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,0])))))))))))
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0]))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (fin (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 2 (sk (cs (lf 2
  []) (sk (sk (cs (br 3 (sk (cs (lf 22 []) (sk (sk (sk (sk (cs (br 5 (sk (cs (lf 26 []) (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 48 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,0]))))))))))))))))))))))))))))))) (cs (br 5 (sk (cs (lf
  26 []) (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,0,0]) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,1,0,0]))))))))))))))))))))))))))))))) (fin (br 6 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (fin (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [1,2,0,0]))))))))))))))))))))) (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 26 []) (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0]))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 35 []) (fin (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (cs (br 6 (sk (sk (sk (sk (cs
  (lf 24 []) (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,0,0,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,0])))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 4 (sk (cs (lf 47 []) (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,1,1,0]) (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0]))))))))))))))))))))))))))))))) (cs (lf 36 []) (fin (br 6 (sk (cs (lf 30 []) (sk (sk (cs
  (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 49 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,0]))))))))))))))))))))) (sk (sk
  (sk (fin (br 1 (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,0]))))))))))) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,1,1,0]))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 38 [])
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,0,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,0])))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 3 []) (cs (lf 37 []) (sk (sk (fin (br 4 (sk (cs (lf 25 []) (sk (sk (sk (sk (sk (cs (lf 38 []) (fin (br 1 (sk (sk (sk (sk (sk
  (cs (lf 27 []) (sk (cs (lf 33 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (cs (lf 23 []) (sk (sk (cs (lf 3 []) (cs (br 4 (sk (cs (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,0]))))))))))) (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 31 [])
  (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0]))))))))))))))))))))))))))))))) (sk (sk (fin (br 4 (sk (cs (br 5 (sk (sk
  (sk (sk (sk (sk (cs (lf 4 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0]))))))))))))))))))))) (sk (sk (sk (sk (cs (br
  1 (sk (sk (sk (sk (sk (cs (lf 1 [2,0,1,0]) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,0]))))))))))))))))))))) (sk
  (fin (br 1 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,1,0]))))))))))) (cs (lf 31 []) (sk (fin (br 5 (sk (sk
  (sk (sk (sk (sk (cs (lf 4 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (cs (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,2,1,0]))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,1,0,0]))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0]))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 0 [2,2,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0]))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf
  3 []) (sk (sk (cs (br 5 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 29 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,1,0])))))))))))))))))))))
  (sk (cs (lf 39 []) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,0])))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 40 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,0])))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 28 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0])))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,0,0]) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0])))))))))))))))))))))
  (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0]))))))))))) (sk (sk (cs (br 3 (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,0]))))))))))) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,0,0]) (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,0,0,0]))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0]))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,0,0]))))))))))) (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0])))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (lf 28 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,0]))))))))))) (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0])))))))))))))))))))))))))))))))
  (sk (cs (lf 4 []) (sk (sk (fin (br 1 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,1,0]) (fin (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [1,0,0,0]))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 29 []) (fin (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [0,0,1,0]))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 34 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [1,1,1,0]))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0])))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0]))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,1,0]) (fin
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T1_sound : T1.Sound := tab_sound (c := C1) (by decide +kernel)

def T2 : Tab := ⟨3, [],
  [[(1,2)],[(3,4)],[(0,2),(3,5)],[(0,3),(1,5)],[(0,4),(1,3)],[(0,4),(2,5)],[(1,3),(2,4)],[(1,5),(2,4)]]⟩
def C2 : Tree :=
  br 0 (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0])))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0]))))))))))))))))) (fin (br 4 (sk (sk (sk (cs (lf 3 [])
  (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 4 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0])))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0]))))))))))))))))) (cs (lf 5
  []) (fin (br 4 (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0]))))))))) (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0])
  (fin (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0]))))))))))))))))))))))))))))))))) (cs (br 1 (sk (sk (cs (lf 2 []) (cs (lf 6 []) (sk (sk
  (fin (br 2 (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0]) (fin (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 0
  [0,1,0]))))))))))))))))))))))))))))))))) (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,0,0]))))))))))))))))) (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0]))))))))) (sk (fin
  (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0]))))))))))))))))))))))))))))))))) (fin (br 2 (sk
  (cs (lf 2 []) (sk (sk (cs (br 3 (sk (cs (lf 8 []) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 5 (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,0,0]))))))))))))))))))))))))) (cs (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0]))))))))) (sk (sk (sk (sk
  (fin (br 1 (sk (sk (sk (sk (cs (lf 1 [1,1,0]) (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0]))))))))))))))))))))))))) (fin (br 4
  (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0]) (fin (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0]))))))))))))))))) (sk (cs (lf 3 [])
  (sk (sk (fin (br 1 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0]))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,1,0]))))))))) (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0]) (fin (br 5 (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))
theorem T2_sound : T2.Sound := tab_sound (c := C2) (by decide +kernel)

def T3 : Tab := ⟨5, [],
  [[(1,2)],[(3,4)],[(5,6)],[(7,8)],[(0,2),(1,6)],[(0,2),(3,5)],[(0,2),(4,8)],[(0,2),(5,7)],[(0,2),(7,9)],[(0,3),(1,5)],[(0,4),(1,3)],[(0,4),(1,7)],
   [(0,4),(2,5)],[(0,4),(2,6)],[(0,4),(3,7)],[(0,4),(5,9)],[(0,4),(6,8)],[(0,5),(1,6)],[(0,5),(2,7)],[(0,5),(4,6)],[(0,6),(1,5)],[(0,6),(2,4)],[(0,6),(3,7)],
   [(0,7),(1,5)],[(0,7),(2,6)],[(0,8),(1,7)],[(0,8),(2,6)],[(1,3),(2,4)],[(1,3),(2,7)],[(1,3),(4,6)],[(1,3),(5,9)],[(1,3),(6,8)],[(1,4),(2,6)],[(1,5),(2,4)],
   [(1,5),(2,6)],[(1,5),(2,8)],[(1,5),(3,6)],[(1,5),(3,7)],[(1,5),(4,8)],[(1,5),(7,9)],[(1,6),(2,5)],[(1,6),(2,7)],[(1,6),(3,8)],[(1,6),(5,7)],[(1,7),(2,6)],
   [(1,7),(2,8)],[(1,7),(3,5)],[(1,7),(4,8)],[(1,8),(2,6)],[(1,8),(2,7)],[(1,8),(3,7)],[(1,9),(2,8)],[(1,9),(3,7)],[(2,4),(3,8)],[(2,4),(5,7)],[(2,4),(7,9)],
   [(2,5),(3,7)],[(2,6),(3,5)],[(2,6),(3,9)],[(2,6),(4,7)],[(2,6),(4,8)],[(2,6),(5,9)],[(2,7),(3,8)],[(2,7),(4,9)],[(2,7),(6,8)],[(2,8),(3,7)],[(2,8),(4,6)],
   [(2,8),(5,9)],[(2,9),(3,7)],[(2,9),(4,8)],[(3,5),(4,6)],[(3,5),(4,9)],[(3,5),(6,8)],[(3,6),(4,8)],[(3,7),(4,6)],[(3,7),(4,8)],[(3,7),(5,8)],[(3,7),(5,9)],
   [(3,8),(4,7)],[(3,8),(4,9)],[(3,8),(7,9)],[(3,9),(4,8)],[(3,9),(5,7)],[(4,6),(7,9)],[(4,7),(5,9)],[(4,8),(5,7)],[(4,8),(6,9)],[(5,7),(6,8)],[(5,9),(6,8)],
   [(0,2),(1,4),(3,8)],[(0,2),(1,7),(3,8)],[(0,2),(1,7),(3,9)],[(0,2),(1,7),(4,9)],[(0,2),(1,7),(6,8)],[(0,2),(1,8),(4,6)],[(0,2),(1,8),(5,9)],
   [(0,2),(3,9),(4,7)],[(0,2),(3,9),(5,8)],[(0,2),(4,7),(5,8)],[(0,3),(1,4),(5,9)],[(0,3),(1,4),(6,8)],[(0,3),(1,7),(4,6)],[(0,3),(1,7),(5,9)],
   [(0,3),(1,8),(2,4)],[(0,3),(1,9),(4,7)],[(0,3),(1,9),(5,8)],[(0,4),(1,6),(2,8)],[(0,4),(1,8),(2,9)],[(0,4),(1,8),(3,9)],[(0,4),(1,8),(7,9)],
   [(0,4),(1,9),(3,6)],[(0,4),(1,9),(3,8)],[(0,4),(1,9),(5,7)],[(0,4),(2,8),(3,6)],[(0,4),(2,8),(5,7)],[(0,4),(2,8),(6,9)],[(0,4),(2,9),(5,8)],
   [(0,4),(5,8),(6,9)],[(0,5),(1,7),(2,4)],[(0,5),(1,7),(3,9)],[(0,5),(1,7),(6,8)],[(0,5),(1,9),(4,7)],[(0,5),(1,9),(6,8)],[(0,5),(2,8),(7,9)],
   [(0,5),(2,9),(6,8)],[(0,5),(4,7),(6,8)],[(0,6),(1,3),(2,5)],[(0,6),(1,3),(2,9)],[(0,6),(1,3),(4,7)],[(0,6),(1,3),(4,8)],[(0,6),(1,4),(2,8)],
   [(0,6),(1,4),(3,5)],[(0,6),(1,4),(7,9)],[(0,6),(1,8),(3,9)],[(0,6),(1,8),(5,7)],[(0,6),(1,8),(5,9)],[(0,6),(1,9),(3,5)],[(0,6),(1,9),(4,8)],
   [(0,6),(2,5),(4,8)],[(0,6),(2,5),(7,9)],[(0,6),(2,7),(3,5)],[(0,6),(2,7),(3,9)],[(0,6),(2,7),(4,8)],[(0,6),(2,8),(3,5)],[(0,6),(2,8),(4,7)],
   [(0,6),(2,8),(4,9)],[(0,6),(2,8),(7,9)],[(0,6),(2,9),(5,7)],[(0,7),(1,3),(2,8)],[(0,7),(1,3),(4,9)],[(0,7),(1,4),(5,9)],[(0,7),(1,8),(2,4)],
   [(0,7),(1,8),(2,9)],[(0,7),(1,8),(3,5)],[(0,7),(1,8),(4,6)],[(0,7),(1,8),(5,9)],[(0,7),(1,9),(2,4)],[(0,7),(1,9),(2,5)],[(0,7),(1,9),(3,6)],
   [(0,7),(1,9),(3,8)],[(0,7),(1,9),(4,6)],[(0,7),(1,9),(5,8)],[(0,7),(2,4),(3,9)],[(0,7),(2,4),(6,8)],[(0,7),(2,9),(3,5)],[(0,7),(2,9),(4,6)],
   [(0,7),(3,9),(6,8)],[(0,7),(4,6),(5,8)],[(0,8),(1,3),(4,7)],[(0,8),(1,3),(4,9)],[(0,8),(1,4),(2,5)],[(0,8),(1,4),(2,9)],[(0,8),(1,4),(3,7)],
   [(0,8),(1,4),(5,7)],[(0,8),(1,4),(6,9)],[(0,8),(1,5),(3,9)],[(0,8),(1,5),(4,7)],[(0,8),(1,6),(2,9)],[(0,8),(1,6),(3,5)],[(0,8),(1,6),(5,9)],
   [(0,8),(2,4),(3,6)],[(0,8),(2,4),(5,9)],[(0,8),(2,5),(4,6)],[(0,8),(2,5),(4,9)],[(0,8),(2,5),(6,9)],[(0,8),(2,7),(3,5)],[(0,8),(2,9),(3,5)],
   [(0,8),(2,9),(3,6)],[(0,8),(2,9),(4,7)],[(0,8),(2,9),(5,7)],[(0,8),(3,6),(4,7)],[(0,8),(3,6),(5,9)],[(0,8),(3,9),(4,6)],[(0,9),(1,3),(4,8)],
   [(0,9),(1,5),(4,7)],[(0,9),(1,5),(6,8)],[(0,9),(1,7),(2,4)],[(0,9),(1,7),(4,6)],[(0,9),(2,5),(4,8)],[(0,9),(2,8),(3,5)],[(0,9),(2,8),(5,7)],
   [(1,3),(2,5),(4,9)],[(1,3),(2,8),(4,7)],[(1,3),(2,8),(4,9)],[(1,3),(2,8),(7,9)],[(1,3),(2,9),(5,7)],[(1,3),(5,8),(6,9)],[(1,4),(2,5),(3,6)],
   [(1,4),(2,5),(7,9)],[(1,4),(2,8),(5,7)],[(1,4),(2,9),(3,5)],[(1,5),(2,7),(3,9)],[(1,5),(3,9),(4,7)],[(1,5),(3,9),(6,8)],[(1,6),(2,8),(3,5)],
   [(1,6),(2,8),(7,9)],[(1,6),(5,8),(7,9)],[(1,7),(2,4),(3,6)],[(1,7),(2,4),(5,8)],[(1,7),(2,4),(5,9)],[(1,7),(2,5),(3,9)],[(1,7),(2,5),(4,6)],
   [(1,7),(2,5),(6,8)],[(1,7),(2,9),(6,8)],[(1,7),(3,6),(5,9)],[(1,7),(3,8),(4,6)],[(1,7),(3,8),(5,9)],[(1,7),(3,9),(4,6)],[(1,7),(3,9),(5,8)],
   [(1,8),(2,4),(3,9)],[(1,8),(2,9),(3,5)],[(1,8),(2,9),(4,6)],[(1,8),(2,9),(5,7)],[(1,8),(3,5),(7,9)],[(1,8),(5,7),(6,9)],[(1,9),(2,4),(5,8)],
   [(1,9),(2,5),(3,6)],[(1,9),(2,5),(4,8)],[(1,9),(2,5),(6,8)],[(1,9),(2,6),(5,8)],[(1,9),(2,7),(4,6)],[(1,9),(3,5),(4,7)],[(1,9),(3,6),(5,7)],
   [(1,9),(3,8),(4,6)],[(1,9),(4,7),(5,8)],[(2,5),(3,9),(6,8)],[(2,7),(3,9),(4,6)],[(2,8),(3,5),(4,7)],[(2,8),(3,5),(6,9)],[(2,8),(3,6),(5,7)],
   [(2,8),(4,9),(5,7)],[(3,6),(4,7),(5,8)],[(3,9),(4,6),(5,8)],[(3,9),(4,7),(6,8)],[(0,3),(1,4),(2,8),(6,9)],[(0,3),(1,4),(5,8),(6,9)],[(0,3),(1,7),(5,8),(6,9)],
   [(0,5),(1,8),(2,9),(4,7)],[(0,5),(1,8),(3,6),(4,7)],[(0,6),(1,4),(3,9),(5,8)],[(0,6),(2,5),(3,9),(4,7)],[(0,6),(2,9),(4,7),(5,8)],[(0,7),(1,4),(2,5),(3,8)],
   [(0,7),(1,4),(2,5),(3,9)],[(0,7),(1,4),(2,9),(5,8)],[(0,7),(1,8),(2,5),(4,9)],[(1,6),(2,9),(4,7),(5,8)],[(1,8),(2,5),(3,6),(4,9)]]⟩
def C3 : Tree :=
  br 0 (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0]))))))))))))))))))))))))) (cs (br 7 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,2,1,0]))))))))))))))))))))))))) (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78
  []) (cs (lf 79 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,0,2,1,0])))))))))))))
  (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,0,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 91 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (cs (lf 9 [])
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,1,0]))))))))))))) (sk
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,1,0])))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,3,2,1,0]) (sk (fin (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,2,1,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,2,1,0])))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,3,2,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [0,0,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 38
  []) (cs (lf 39 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [4,3,0,1,0]))))))))))))))))))))))))) (cs (lf 80 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,0,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk (sk
  (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,1,0])))))))))))))))))))))))))
  (cs (lf 98 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 215 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk
  (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 7 (sk (sk (sk (sk
  (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,0,0,1,0]))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 1 [1,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,1,0])))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0]))))))))))))) (sk (sk (sk (sk (sk (fin (br
  4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0])))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,1,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 6 []) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 7 []) (sk (sk (cs (lf 92 []) (cs (lf 93 []) (fin (br 4 (sk (sk (sk (sk (sk (sk
  (cs (br 8 (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,1,0,1,0]))))))))))))) (sk (sk (sk (sk (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,1,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 8 []) (cs (lf 94 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,0,1,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,1,0,1,0]))))))))))))))))))))))))) (cs (lf 95 []) (sk (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,1,0]))))))))))))) (fin (br 6 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 7 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,2,1,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,2,1,0]))))))))))))))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk
  (cs (lf 9 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 97 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [3,2,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 52 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 96
  []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 86 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,2,1,0]) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,2,2,1,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 6 (sk (sk (sk (sk (sk
  (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [3,2,2,1,0]))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,2,2,1,0]))))))))))))))))))))))))) (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (lf 97 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,2,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br
  3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 7 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,2,1,0]))))))))))))))))))))))))) (cs (lf 8 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (cs
  (lf 9 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [0,2,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 54 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,1,0]))))))))))))) (sk (fin (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,1,0])))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 100 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,0,1,0]) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,1,0]))))))))))))))))))))))))))))))))))))) (cs (lf 8 []) (sk (fin (br 6 (sk (sk (sk
  (sk (sk (cs (lf 4 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [2,0,0,1,0]))))))))))))))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [2,1,0,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk
  (cs (lf 3 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (cs (lf 76 []) (sk (sk (sk (sk (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 99 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,1,0])))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (sk (sk (cs (lf 76 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,0,1,0]) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,1,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,0,1,0])))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [0,3,0,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [0,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (cs (lf 7 []) (sk (sk (sk
  (sk (cs (lf 100 []) (cs (lf 86 []) (fin (br 8 (sk (sk (sk (cs (lf 80 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 98 [])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,1,0]))))))))))))))))))))))))) (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk
  (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,2,1,0]))))))))))))) (sk (sk (cs (lf 98 []) (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 1 [0,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 8 []) (cs (br 5 (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (lf 4 []) (cs (lf 9 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,2,1,0]))))))))))))))))))))))))) (sk (sk
  (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,0,2,1,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,1,0])))))))))))))))))))))))))
  (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,2,1,0]))))))))))))) (cs (lf 81
  []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0]))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 9 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,2,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 4 []) (sk (sk (cs (br 7 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,0,2,1,0]))))))))))))))))))))))))) (sk (cs (lf 9 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf
  7 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,1,0]))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,0,2,1,0]))))))))))))))))))))))))) (sk (cs (lf 9 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,0,1,0]))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,0,1,0])
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,0,1,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,0,1,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (sk (cs (lf 99 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,1,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [0,0,2,1,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,1,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10
  []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 34 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,1,0]))))))))))))))))))))))))) (cs (lf 101 []) (fin
  (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,0,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk
  (cs (lf 4 []) (cs (lf 211 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 256 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 0 [1,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,2,1,0,0]))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 102 []) (sk (fin (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 102 []) (cs (br 7 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [3,3,2,0,0]))))))))))))) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 257 []) (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,3,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,1,0])))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,0,0])))))))))))))
  (sk (cs (lf 101 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 11 []) (cs (br 2 (sk (sk (sk (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,3,2,0,0]))))))))))))))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [0,3,2,0,0]))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 42 []) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [4,2,2,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,2,0,0]))))))))))))))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,2,0,0,0]))))))))))))))))))))))))) (cs (lf 71 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (sk (sk (fin (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,1,1,0])))))))))))))
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 86 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [2,2,0,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [3,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,0])))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,2,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 218 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,1,1,0])))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,3,2,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk (sk (sk (sk (cs (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 220 []) (cs (lf 104 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [4,0,2,0,0]))))))))))))) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,0,2,0,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 49 []) (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,0,0])))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 224 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,2,0,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 47 []) (cs
  (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 103 []) (sk (cs (lf 49 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,2,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 103 []) (sk (cs (lf 49 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 6
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,0,2,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,0,0])))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 258 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [1,1,2,1,0]))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,2,0,0]))))))))))))))))))))))))) (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk
  (cs (lf 104 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,2,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk (sk (sk (sk (cs (lf 105 []) (cs (br
  4 (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,0,0,0])))))))))))))))))))))))))
  (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,1,0])))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,0,0,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 50 []) (cs (lf 51 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,0,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,0,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 86 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,3,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,3,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [3,3,1,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,1,0,0])))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 236 []) (sk (sk (fin (br 7 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,0,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,0,0,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (cs (lf 56 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,0,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br
  4 (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,0,0])))))))))))))))))))))))))
  (cs (lf 106 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 240 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5
  []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (cs (lf 62 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,1,2,0,0]))))))))))))) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 107 []) (sk (fin (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 242
  []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,1,0])))))))))))))))))))))))))
  (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 107 []) (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 4 (sk (sk (sk (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 107 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,0,0]))))))))))))))))))))))))))))))))))))) (cs (lf 106 []) (cs (br 6 (sk (sk (sk
  (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,2,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 5 (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 89 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,0,0])))))))))))))))))))))))))
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,2,0,0]))))))))))))) (cs (lf 107
  []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (sk (sk (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,0,0])))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,3,2,0,0]) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,2,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,2,0,0])))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,3,2,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [0,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 5 (sk (sk (cs (br 8 (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [0,3,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [4,1,0,0,0]))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,1,0,0,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 7 (sk (sk (cs (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0,0]))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 68 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8
  (sk (sk (cs (lf 68 []) (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [0,1,0,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,0,0]))))))))))))) (fin (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,0,0,0,0]))))))))))))) (sk
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [0,0,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (cs (lf 61 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 2
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,1,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 86 []) (fin (br 8 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,2,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [2,2,2,0,0]))))))))))))))))))))))))) (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,0,0,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,0,0]))))))))))))))))))))))))) (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk
  (sk (cs (lf 61 []) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,0,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 4 []) (cs
  (lf 87 []) (sk (sk (fin (br 6 (sk (sk (cs (lf 62 []) (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (cs (br 9
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,1,0]))))))))))))) (sk (cs (lf 71 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [0,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,0,0])))))))))))))
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 4 []) (cs (br 6 (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0]))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 252 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [0,0,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 65 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,0,0]))))))))))))))))))))))))) (sk (fin
  (br 2 (sk (sk (sk (sk (sk (sk (sk (cs (lf 65 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,2,0,0]))))))))))))) (sk (fin
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,2,1,0]) (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,0]))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk
  (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0]))))))))))))) (sk (cs (lf 63 []) (fin (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 0 [0,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (sk (cs (br 7 (sk (sk (cs (lf 66 []) (sk (sk (cs (lf 89 []) (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (cs (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,0,0]))))))))))))) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [2,0,0,0,0]))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 7 (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 1 [1,1,0,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0,0]))))))))))))))))))))))))) (sk (sk (cs (br
  2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,2,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0]))))))))))))) (sk (sk
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,0,0]))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [1,1,0,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,0,0])))))))))))))
  (sk (cs (lf 69 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,0,2,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,2,1,1,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,1,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,1,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [0,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [2,2,1,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,0,0])))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0]))))))))))))) (sk (cs (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (lf 12 []) (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 14 []) (sk (cs (lf 43 []) (cs (lf 108 []) (cs (br
  3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0])))))))))))))))))))))))))
  (sk (cs (lf 16 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 118 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  5 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,3,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 7 (sk
  (sk (sk (cs (lf 16 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,3,1,1,0]) (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,1,0]))))))))))))))))))))))))))))))))))))) (cs (lf 17 []) (fin (br 8 (sk (sk (sk (cs (lf 44 [])
  (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,3,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 13 []) (cs (br 2 (sk
  (sk (sk (sk (sk (cs (lf 14 []) (cs (lf 15 []) (cs (lf 51 []) (sk (cs (lf 109 []) (fin (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 111 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf
  4 []) (cs (br 6 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,0,0]))))))))))))) (sk (sk (sk (sk (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 111 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [1,3,1,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (fin (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,0,0]))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 16
  []) (sk (cs (lf 110 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 111 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,3,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 14 []) (cs
  (lf 15 []) (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,2,0,1,0]))))))))))))))))))))))))) (sk (sk (cs (lf 64 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 53 []) (sk (fin (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk
  (cs (lf 4 []) (cs (lf 114 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (lf 112 []) (sk (sk (sk (sk (cs (lf 18 []) (sk (fin (br 3 (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 16 []) (cs (lf 113 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,2,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 2 (sk (sk (sk (sk (sk (cs
  (lf 14 []) (cs (lf 15 []) (cs (br 3 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (sk (sk (fin (br 6 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 64 []) (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,1,1,0])
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,1,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk
  (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 119 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,1,0])))))))))))))))))))))))))
  (cs (lf 18 []) (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 17 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 0 [0,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 117 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [0,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,0]))))))))))))))))))))))))))))))))))))) (cs (lf 115
  []) (cs (lf 16 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (cs (lf 117 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 116 []) (sk (cs (lf 17 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0]))))))))))))) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 118 []) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0]))))))))))))))))))))))))))))))))))))) (cs (lf 16 []) (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 18 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,2,1,0,0]))))))))))))) (cs (lf 118 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,3,2,1,0]))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0]))))))))))))) (sk (cs (lf 17 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,2,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 4 [])
  (sk (sk (cs (lf 18 []) (cs (br 7 (sk (sk (sk (cs (lf 16 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,2,0,0]) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0,0]))))))))))))) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,3,2,0,0]))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 119 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,0,0]))))))))))))) (sk (cs (lf 17 []) (fin (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,0,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,1,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,1,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0,0]))))))))))))))))))))))))) (sk (cs (lf 16 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 84 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,1,0]))))))))))))))))))))))))) (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0]))))))))))))) (sk (cs (lf 17 []) (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 62 []) (cs (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,0,0]))))))))))))))))))))))))) (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,0,2,1,0]) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 20 []) (cs (br 4 (sk (sk (sk
  (sk (sk (sk (cs (lf 21 []) (cs (lf 204 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [3,0,2,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 125 []) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (cs
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,1,0])))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk
  (cs (lf 21 []) (sk (sk (sk (cs (lf 33 []) (cs (br 7 (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0,0])))))))))))))
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,0,0,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,0]))))))))))))))))))))))))) (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4
  (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (cs (lf 19 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 120 []) (sk (cs (lf 46 []) (sk (cs (lf 47 []) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk
  (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,2,1,0])))))))))))))))))))))))))
  (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 49 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 122 []) (sk (fin
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk
  (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 49 []) (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,0,0])))))))))))))
  (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,1,1,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,2,0,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,0,0]))))))))))))))))))))))))) (sk (sk (cs (lf 122 []) (sk (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,0,0]))))))))))))) (sk (sk (cs (lf 121 [])
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,2,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [4,3,1,0,0]))))))))))))))))))))))))) (cs (lf 52 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,1,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57
  []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 50
  []) (cs (lf 20 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [2,3,1,0,0]))))))))))))))))))))))))) (cs (lf 52 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk
  (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 259 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 21 []) (cs (br 6 (sk (sk (sk (cs (lf 260 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,1,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [3,2,2,1,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 52 []) (sk (sk (fin
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,1,0,0]))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  52 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 0 [3,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,0,0]))))))))))))))))))))))))) (cs (lf 54 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  124 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,1,2,0,0]))))))))))))))))))))))))) (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (sk (sk (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 20 []) (cs (lf 53 []) (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 21 []) (cs (lf 123 []) (sk (sk (fin (br 6 (sk (sk (sk
  (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 124 []) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,1,2,0,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [3,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 2 (sk (sk (sk (sk (cs (br
  6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 7 (sk (sk
  (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,0,1,0,0]))))))))))))) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 1 [1,0,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,0,0])))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0]))))))))))))) (sk (sk (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 55 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (lf 55 []) (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,0,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 61 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,2,0,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 60 []) (fin (br 8 (sk (sk (sk (sk (cs (lf 62 []) (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 61 [])
  (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [3,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 20 []) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (br 7 (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,1,1,0,0]))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,1,1,0,0]) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,0,0]))))))))))))))))))))))))))))))))))))) (cs (lf 67 []) (sk (sk (fin (br 6 (sk (sk (sk (sk
  (cs (lf 21 []) (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,1,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [3,0,2,0,0]))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,1,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,0,0]))))))))))))) (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 125 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (br 7 (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,0,0])))))))))))))
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 71 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [3,1,2,1,0]))))))))))))))))))))))))))))))))))))) (cs (lf 70 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (cs (lf 126
  []) (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,1,0]))))))))))))) (cs (lf
  71 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [2,1,1,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 21 []) (sk (sk (sk (cs (br 7 (sk (sk (sk (cs (br 4 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,1,0,0])))))))))))))))))))))))))
  (cs (lf 127 []) (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,0,1,0,0]))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 7 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 77 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0]))))))))))))))))))))))))) (cs (br 3
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 80 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,0,0])))))))))))))
  (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 80 []) (sk (cs (lf 81 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,2,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (cs (lf 83 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk
  (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [0,0,1,0,0]))))))))))))))))))))))))) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,1,1,0]) (sk (sk (fin (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,1,0]))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,0,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 23 []) (cs (lf 128 []) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  130 []) (sk (cs (lf 147 []) (fin (br 7 (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,2,0,0])))))))))))))
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [2,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 129 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 130 []) (cs (lf
  131 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0]))))))))))))) (sk (sk
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0])))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [1,0,2,1,0]))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0]))))))))))))) (sk (cs (lf 32 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0
  [1,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,1,1,0]))))))))))))))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,1,0]))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 134 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 64 []) (cs (lf 143 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [4,2,1,1,0]))))))))))))) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,2,1,1,0]) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 132 []) (cs (br
  3 (sk (sk (sk (sk (sk (cs (lf 133 []) (sk (cs (lf 24 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [3,2,1,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (cs (lf 133 []) (sk
  (sk (sk (sk (cs (br 7 (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 261 []) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,1,0]))))))))))))))))))))))))))))))))))))) (cs (br 7 (sk (sk (sk (cs (lf 24 [])
  (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [0,2,1,1,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,1,1,0]))))))))))))))))))))))))) (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,1,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 134 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 22 []) (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 23 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 135 []) (fin
  (br 7 (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,1,1,1,0]))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,1,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 51 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 232 []) (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,1,1,0]))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 136 [])
  (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,0,0,0])))))))))))))
  (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 135 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,3,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (cs (lf 73 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,1,0])))))))))))))))))))))))))))))))))))))
  (fin (br 7 (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 136 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,3,0,0,0]))))))))))))) (sk (sk (sk (cs (lf 135 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 137 []) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (lf 23 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,1,1,0]))))))))))))))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (cs (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,1,0]))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 139 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 138 []) (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 139 []) (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 53 []) (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 138 []) (sk (sk (sk (sk (sk (sk (fin (br 3
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 80 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,1,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 139 []) (sk (fin (br 7 (sk (sk (sk (cs (lf 24 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,2,0,0]) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,2,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs
  (lf 138 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,2,0,0]))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 1 [1,2,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (cs (lf 23 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  80 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,1,1,0])))))))))))))))))))))))))))))))))))))
  (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 262 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,1,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (cs (lf 140 []) (sk (sk
  (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,1,0])))))))))))))
  (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 141 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 144 []) (cs (lf 65 []) (fin (br 8 (sk (sk (sk (cs (lf 64 []) (sk (cs (br 3 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 143 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,1,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 142 []) (sk (sk (sk (cs (lf 143 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 1 [0,2,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 145 []) (sk (cs (lf 24 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 146 []) (sk
  (cs (lf 147 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,2,0,0])))))))))))))
  (sk (cs (lf 69 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 148 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [2,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (br 4 (sk (sk (sk (sk
  (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0]))))))))))))) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0]))))))))))))))))))))))))))))))))))))) (sk
  (cs (lf 24 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 263 []) (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0]))))))))))))))))))))))))) (cs (lf 71 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 149 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (lf 80 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [0,3,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,1,0]))))))))))))))))))))))))) (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0]))))))))))))) (sk (sk (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,1,0]))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 86 []) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (cs (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,0])))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 87 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 83 []) (fin (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 0 [0,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (cs (lf 73 []) (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0]))))))))))))))))))))))))) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (cs (lf 81
  []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,2,0,0])))))))))))))
  (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,2,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,1,0]))))))))))))) (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,1,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,0,1,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0]))))))))))))))))))))))))) (sk (cs (lf 24 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 84 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,1,0]))))))))))))))))))))))))) (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,0,1,0]) (fin (br 9
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 29 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,1,0]))))))))))))))))))))))))) (cs (lf 151 []) (fin
  (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,0,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 150 []) (cs (br
  4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (cs (lf 71 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,0,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,1,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 151 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 208 []) (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,1,0]))))))))))))))))))))))))) (cs (lf 33 []) (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4
  []) (sk (sk (cs (lf 32 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk (sk (sk (sk (sk (cs (br
  3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 264 []) (cs (lf 265 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [4,0,1,1,0]))))))))))))) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,0,1,1,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 26 []) (sk (cs (br 3 (sk
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,1,0])))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,1,2,1,0])))))))))))))))))))))))))
  (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,2,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (sk
  (sk (sk (sk (cs (lf 166 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [1,2,1,0,0]))))))))))))))))))))))))) (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 266 []) (sk (fin (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 1 [3,0,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0
  [2,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk
  (cs (br 6 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,2,1,0]))))))))))))) (sk (sk (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,1,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 152 []) (fin (br 8 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,3,2,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [1,3,2,0,0]))))))))))))))))))))))))) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 168 []) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,1,1,0]))))))))))))))))))))))))) (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,0,0]))))))))))))) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,2,1,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 25 []) (sk (sk (cs (br
  2 (sk (sk (sk (sk (cs (lf 153 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,2,1,0]))))))))))))))))))))))))) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,1,0]))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (cs (lf 156 []) (sk (sk
  (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 267 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 26 []) (sk (sk (cs (lf 154 []) (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 156 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 73
  []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,3,1,0,0]) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,3,1,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 157 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,1,0,0]))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk
  (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 155 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,1,0])))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 157 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (lf 158 []) (cs (lf 159 []) (cs (lf 26 []) (sk (cs (lf 53 []) (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk
  (cs (lf 162 []) (sk (cs (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,1,0]))))))))))))) (sk (sk (sk
  (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,1,0])))))))))))))))))))))))))))))))))))))
  (sk (fin (br 6 (sk (sk (sk (cs (lf 160 []) (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,2,0,1,0]))))))))))))) (sk (sk (cs (lf 161 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 163 []) (sk
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [4,2,1,0,0]))))))))))))) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,2,1,0,0]) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (lf 55 []) (cs (lf 164 []) (fin (br 8 (sk
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [2,2,1,0,0]))))))))))))))))))))))))) (cs (lf 165 []) (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,1,0,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br
  3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [0,1,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 4
  (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,0,0,0]))))))))))))) (sk (sk (sk (fin (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,2,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,0,0])))))))))))))))))))))))))))))))))))))
  (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0,0]))))))))))))) (sk (sk (sk (fin (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 168 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,1,0])))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,0,0,1,0]))))))))))))))))))))))))) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,1,1,0]) (fin (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,1,1,0]))))))))))))))))))))))))) (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0,0]))))))))))))) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0])))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 26 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 68 []) (sk (sk (sk (fin (br 6 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 250 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,1,0])))))))))))))))))))))))))))))))))))))
  (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,2,1,0]))))))))))))) (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,2,1,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 68 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 6
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,2,1,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk
  (sk (cs (lf 69 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 166 [])
  (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 71 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,2,1,0]) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (fin (br 4 (sk (sk (sk (sk
  (sk (sk (cs (lf 167 []) (sk (cs (lf 71 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [3,0,1,1,0]))))))))))))) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,0,1,1,0]) (sk (fin (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs (lf
  3 []) (sk (sk (cs (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [1,2,0,0,0]))))))))))))))))))))))))) (sk (cs (lf 169 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 72
  []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0,0]))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 1 [1,2,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,2,0,1,0]))))))))))))))))))))))))) (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (cs (lf
  83 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (cs (lf 73 []) (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0]))))))))))))) (sk (cs (lf 81 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,1,1,0])
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,0,0,0])))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,2,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,0,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,2,1,0]))))))))))))) (sk (sk (cs (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,1,0,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,1,0]))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (sk (sk (sk (sk
  (cs (lf 74 []) (sk (sk (sk (cs (lf 168 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [2,0,1,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,0,0])))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,2,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0])))))))))))))))))))))))))
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,1,0])))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,0,0,0])))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 29 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (cs (lf 170 []) (sk
  (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 186 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,0]) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 28 []) (cs (lf
  30 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (cs (lf 170 []) (sk (cs (lf 171 []) (fin (br 6 (sk (sk (sk (sk (sk (cs (lf
  4 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,2,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,0,2,0,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,0,2,0,0]))))))))))))) (sk (cs (lf 32 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk (sk (sk
  (sk (sk (cs (lf 172 []) (cs (lf 28 []) (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 187 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,1,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs
  (lf 4 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 176 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 173 []) (fin (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 176 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [2,1,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 4 []) (cs (lf 175 []) (sk (sk (fin (br 6 (sk (sk (sk
  (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,3,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 176 []) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 174 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [1,2,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk (sk (sk (sk
  (cs (lf 35 []) (sk (cs (lf 28 []) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 177 []) (fin (br 4 (sk (sk (sk (sk (sk (sk
  (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,0,1,0]))))))))))))) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 1 [2,2,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 38 []) (cs (lf 39 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [3,2,0,1,0]))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 178 []) (sk (sk (fin (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs
  (lf 3 []) (sk (sk (cs (br 7 (sk (sk (sk (cs (lf 39 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 177 [])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,0,1,0]))))))))))))))))))))))))))))))))))))) (cs (lf 178 []) (sk (sk (fin
  (br 6 (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,2,0,1,0]))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (cs (lf 177
  []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,1,2,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,2,0,0]))))))))))))))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (sk
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 181 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 42 []) (sk (cs (lf 43 []) (sk (cs (lf 179 []) (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 180 [])
  (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,3,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [2,3,1,1,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (cs (lf 73 []) (sk (sk (sk (sk (sk (sk (fin (br 3
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,1,2,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,2,0,0])))))))))))))))))))))))))))))))))))))
  (fin (br 7 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [3,1,2,0,0]))))))))))))))))))))))))) (sk (cs (lf 45 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 180 []) (sk (sk (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,1,1,0]))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 181
  []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 27 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 182 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 79 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,2,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,1,2,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,2,0,0])))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin (br 7 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,1,2,0,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (cs (lf
  183 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 185 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [0,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,0]))))))))))))))))))))))))))))))))))))) (cs (lf
  58 []) (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 184 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,1,1,0]) (sk (sk
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,1,0]))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (cs
  (lf 184 []) (sk (sk (sk (sk (cs (lf 186 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,1,1,1,0]))))))))))))) (sk (cs (lf 185 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,0]) (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 28 []) (cs (br 3 (sk
  (sk (sk (sk (cs (lf 3 []) (cs (lf 187 []) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 194 []) (sk (sk (sk (fin (br 5 (sk (sk (sk (sk
  (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,1,0])))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [1,2,0,1,0]))))))))))))))))))))))))) (sk (sk (cs (lf 65 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk
  (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,0,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [2,2,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 72 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 70 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,0,1,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 190 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (lf 189 []) (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 188
  []) (sk (cs (lf 70 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 191 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [3,2,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br
  5 (sk (sk (sk (cs (lf 72 []) (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [1,2,0,1,0]))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (cs (lf 194 [])
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,3,0,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 86 []) (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 192 []) (sk (sk
  (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [0,3,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,1,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,3,1,0,0]))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 73 []) (sk (cs (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,2,0,0]))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,1,0,0])
  (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,0,0]))))))))))))) (sk
  (cs (lf 193 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [0,3,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,0,0]))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,1,2,0,0])))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,2,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [0,3,0,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 79 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,1,2,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,1,0])))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,0,0]))))))))))))) (sk (cs (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,0,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 29 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (cs (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,0,0]))))))))))))))))))))))))) (sk (sk (fin
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 61 []) (cs (lf 62 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,0,0])))))))))))))
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,2,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 30 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 [])
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,1,0]))))))))))))) (sk (fin (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,0,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 195 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 33 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,0,0]))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,1,0])))))))))))))
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 209 []) (cs (lf 58 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs
  (lf 34 []) (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,1,0,0,0]))))))))))))))))))))))))) (sk (sk (cs (lf 64 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [2,1,2,1,0]))))))))))))))))))))))))) (cs (lf 67 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 202 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (fin (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5
  []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 4 [])
  (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,0,0]))))))))))))) (sk (sk (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,3,2,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,2,1,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,2,1,0]) (sk (sk (fin (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,1,0]))))))))))))))))))))))))) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,2,1,0]))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,2,0,0])))))))))))))
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (lf 35 []) (sk (cs (lf 36 []) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (lf 64 []) (sk (fin (br
  4 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,1,0]))))))))))))) (sk (sk (sk (fin (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 37 []) (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 7 (sk (sk (sk (cs (lf 39 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,0,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,1,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 196 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (cs (lf 197 []) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 39 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,0,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,2,0,0]))))))))))))))))))))))))) (cs (lf 44 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (cs (lf 45 []) (sk
  (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 42 []) (sk (cs (lf 43 []) (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs
  (lf 201 []) (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,2,0,0])))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,0,0])))))))))))))
  (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 44 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,2,0,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,0,1,0])))))))))))))
  (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,3,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (fin (br 7 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (sk
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,2,0,0]))))))))))))))))))))))))) (sk (cs (lf 45 []) (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,0,0]))))))))))))) (sk (sk (cs (lf 44 []) (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (lf 198 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,0,0]))))))))))))))))))))))))) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,2,0,0]))))))))))))))))))))))))) (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 199 [])
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 49 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [3,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 46 []) (sk (cs (lf 47 []) (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk
  (sk (cs (lf 199 []) (sk (cs (lf 49 []) (sk (fin (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,2,1,0]) (sk (fin
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,0,0]))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 3 (sk
  (sk (sk (sk (sk (cs (lf 48 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,2,0,0]))))))))))))) (sk (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,2,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  78 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,0,1,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [3,0,1,0,0]))))))))))))))))))))))))))))))))))))) (cs (lf 55 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 5 (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,1,0,0])))))))))))))))))))))))))
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0])))))))))))))
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 75 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,0,0]))))))))))))))))))))))))))))))))))))) (cs (lf 58 [])
  (cs (br 6 (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,0,0,0]))))))))))))) (sk (sk (sk (sk (sk (fin (br
  4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 80 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,2,0,0])))))))))))))))))))))))))))))))))))))
  (sk (fin (br 6 (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [3,2,0,0,0]))))))))))))))))))))))))) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,0,0,0,0]) (sk (sk (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,0,0,0]))))))))))))))))))))))))) (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,0,0]))))))))))))) (cs (lf 200 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 59 []) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (sk (sk (fin (br 5 (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [0,1,2,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,2,0,0])))))))))))))))))))))))))))))))))))))
  (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (cs (lf 62 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,0,0]))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,2,1,0])))))))))))))
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,2,0,1,0]))))))))))))) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,1,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 64 []) (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,1,0,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,0,0,0])))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,1,0])))))))))))))))))))))))))
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,0,0,0])))))))))))))
  (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 68 []) (cs (br 5 (sk (sk (sk (cs (lf 201 []) (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk
  (sk (sk (sk (sk (cs (lf 1 [3,1,1,0,0]) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 202 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [3,1,1,0,0]))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 201 []) (sk (cs
  (lf 67 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 202 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [3,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 5 (sk (sk
  (sk (cs (lf 72 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [3,1,0,0,0]))))))))))))))))))))))))) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (cs (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,2,0,0,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (cs (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 253 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [1,0,1,1,0]))))))))))))))))))))))))) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,1,0,0])))))))))))))
  (sk (cs (lf 80 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,0,0,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 6 (sk (sk (sk (cs (lf 75 []) (sk (cs (lf 4 []) (sk (sk (sk
  (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,1,0]))))))))))))) (sk (cs (lf 77 [])
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (fin (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,0,0])))))))))))))
  (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,2,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk
  (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,1,0,0]))))))))))))) (sk
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 89 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,0,0,0])))))))))))))))))))))))))))))))))))))
  (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,1,0,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (sk (fin (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,1,0,0]))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,2,0,0]) (sk
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,2,0,0]))))))))))))))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk
  (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,0,0]))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,0,1,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [3,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  2 (sk (cs (lf 2 []) (sk (sk (cs (br 3 (sk (cs (lf 29 []) (sk (sk (sk (sk (cs (br 5 (sk (cs (lf 35 []) (sk (sk (sk (sk (sk (sk (cs (br 7 (sk
  (cs (lf 219 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 237 []) (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 7 (sk (cs (lf 219 []) (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,1,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0,0])))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,1,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 219 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [0,3,1,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [0,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (cs (lf 35 []) (sk (sk (sk
  (sk (sk (sk (cs (lf 78 []) (cs (lf 79 []) (fin (br 8 (sk (cs (lf 52 []) (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  54 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,1,0,0]))))))))))))))))))))))))) (sk (sk (sk (fin (br 1 (sk (sk (sk
  (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,2,0,0]))))))))))))) (sk (sk (cs (lf 54 []) (fin (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,0,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 55 []) (cs (br 5 (sk (cs (lf 35 []) (sk (sk (sk (sk (cs (lf 4 []) (cs (lf 56 []) (sk (sk (fin (br 6 (sk (cs (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,2,0,0]))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,2,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [1,0,1,0,0]))))))))))))))))))))))))) (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [2,0,2,0,0]))))))))))))) (cs (lf 231 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (cs (br 8 (sk (sk (sk (sk
  (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,0,0])))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [0,3,2,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [0,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 7 (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,2,0,0]))))))))))))))))))))))))) (sk
  (sk (sk (cs (lf 56 []) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 35 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,0,2,0,0]))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 7 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 220 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,2,0,0]))))))))))))))))))))))))) (sk (sk (sk (cs (lf 56
  []) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 35 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,1,0,0])))))))))))))
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,1,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,1,0,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 220 []) (sk (cs (lf 237 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,2,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk
  (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 35 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 221 []) (fin (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,2,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,0,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  56 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 57 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (cs (lf 33 []) (cs (br 7 (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [4,0,0,0,0]))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (cs (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,1,0])))))))))))))))))))))))))
  (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,0,0,0])))))))))))))
  (sk (cs (lf 203 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 4 (sk (cs (lf 209 []) (sk (sk (sk
  (sk (sk (sk (cs (lf 75 []) (cs (br 7 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,1,0,0]))))))))))))) (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 269 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [0,1,1,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,2,2,1,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,2,1,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br
  1 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,0,0]))))))))))))) (sk (cs (lf 238 []) (fin
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 58 []) (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,1,1,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,1,1,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 7 (sk (cs (lf 223 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 245 [])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,0,0,0]))))))))))))))))))))))))))))))))))))) (cs (lf 80 []) (sk (sk (fin (br
  6 (sk (cs (lf 42 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,2,2,0,0]) (sk (sk (fin (br 7 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,0,0]))))))))))))))))))))))))) (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,2,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,1,1,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 247 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 7 (sk (cs
  (lf 222 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,0,0,0]) (sk (fin (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0,0]))))))))))))))))))))))))))))))))))))) (cs (br 6 (sk (cs (lf 42 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,1,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,1,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (cs (lf 42 []) (sk (sk (sk (sk (sk (sk (cs (lf 247 []) (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 222 []) (cs
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,1,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin
  (br 6 (sk (cs (lf 42 []) (sk (sk (cs (br 8 (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [1,3,0,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 223 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 85 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (br 7 (sk (cs (lf 224 []) (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 240 []) (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,0,0,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,1,0]))))))))))))) (sk (sk (sk (sk (cs (lf 240 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 1 [1,0,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 49 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,0,0])))))))))))))))))))))))))
  (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,1,0]))))))))))))) (sk (sk
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,3,0,0,0]))))))))))))) (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 88 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin
  (br 8 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,1,0]))))))))))))) (sk (cs
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,2,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 1 (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 49 []) (sk (cs (lf 239 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,0]) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk
  (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 210 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,1,0])))))))))))))))))))))))))
  (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,1,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,0,0])))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,1,1,1,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,0,0])))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0]))))))))))))) (sk (cs (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (cs (lf 62 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,1,0,0]))))))))))))) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,2,1,0])))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,0,0])))))))))))))
  (sk (cs (lf 32 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 3 []) (cs (lf 59 []) (sk (sk (cs (br 4 (sk
  (cs (lf 34 []) (sk (sk (sk (sk (sk (cs (lf 61 []) (sk (cs (lf 81 []) (fin (br 7 (sk (cs (lf 46 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [4,1,2,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,2,0,0]))))))))))))))))))))))))) (sk
  (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 36 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,2,0,0])))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 63 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 60 []) (fin (br 4 (sk (cs (lf 34 []) (sk (sk (sk (sk (sk (cs (lf 61 []) (cs (lf 62 []) (cs (br 5 (sk (cs (lf 36 []) (sk (sk (sk (sk
  (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 50 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0])))))))))))))))))))))))))
  (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 46 []) (cs (lf 50 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (cs
  (lf 50 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 46 []) (sk (cs (lf 241 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [0,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,0]))))))))))))))))))))))))))))))))))))) (sk (cs
  (lf 5 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 36 []) (sk (cs (lf 46 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,2,0,0])
  (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,2,0,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk
  (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0]))))))))))))) (sk (cs (lf 63 []) (fin (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [0,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (cs (lf 30 []) (sk (sk (cs (lf 3 []) (cs (br 4 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (sk (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (cs (lf 43 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [4,2,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,1,0]))))))))))))))))))))))))))))))))))))) (cs (lf 65 [])
  (fin (br 8 (sk (cs (lf 51 []) (sk (sk (sk (sk (cs (lf 66 []) (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 43 []) (sk (sk (cs (br 6
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,0,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (cs (lf 64 []) (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [4,2,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (cs (lf 248 []) (sk (cs (lf 83 []) (sk (fin (br 6 (sk (cs (lf 43 []) (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk
  (sk (cs (lf 213 []) (sk (sk (cs (lf 51 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,1,1,0]) (sk (fin (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (cs (br 8 (sk
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,2,1,1,0]))))))))))))))))))))))))) (cs (lf 66 []) (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,0,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs
  (br 8 (sk (cs (lf 51 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 242 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [3,1,0,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [0,2,0,1,0]))))))))))))) (sk (sk (sk (cs (lf 242 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,1,0,0,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk
  (cs (lf 40 []) (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 43 []) (sk (sk (cs (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 65 []) (fin (br 8 (sk (cs (lf
  51 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 43 []) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,1,0])))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,1,0])))))))))))))))))))))))))))))))))))))
  (cs (lf 66 []) (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,2,0,1,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,1,0]))))))))))))))))))))))))) (cs (lf 43 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (cs (lf 4 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,1,0]))))))))))))))))))))))))) (fin (br 5 (sk
  (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0,0]))))))))))))) (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (cs (lf 204 []) (sk (cs (lf 205 []) (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4
  []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,0,2,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,0,2,0,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [2,0,2,0,0]))))))))))))) (sk (cs (lf 32 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 206 []) (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [2,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 3 []) (cs (br 4 (sk
  (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 250 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,1,0,1,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 68 []) (cs (lf
  249 []) (sk (sk (fin (br 6 (sk (cs (lf 216 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 250 []) (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 47
  []) (sk (cs (lf 53 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (cs (br 7 (sk (sk (sk (sk (sk (cs (lf
  211 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [2,1,2,1,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (cs (lf 37 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 53 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (cs (lf 37 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 47 []) (sk (sk (fin (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 7 (sk (cs (lf 47 []) (sk (sk (sk (cs
  (lf 251 []) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 37 []) (sk (sk (sk (cs (lf 53 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 69 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 67 []) (sk (sk (fin (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  211 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,1,2,1,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 211 []) (sk (cs (lf 69 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,1,0]) (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 68 []) (cs (br 5
  (sk (cs (lf 37 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,2,2,0,0]))))))))))))) (sk (sk (cs (lf 53 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,1,0,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 6 (sk (cs (br
  5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,2,0,0])))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 37 []) (sk (cs (lf 47 []) (sk (sk (fin (br 5 (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 252 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (cs (lf 69 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  217 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,2,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 4
  []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (lf 37 []) (sk (cs (lf 47 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,2,0,0])
  (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,0,0]))))))))))))))))))))))))))))))))))))) (fin (br 1 (sk (sk (sk
  (sk (sk (cs (lf 37 []) (sk (cs (lf 47 []) (sk (cs (lf 53 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [0,0,2,0,0]))))))))))))) (sk (cs (lf 69 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [4,0,1,1,0]))))))))))))) (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (fin (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,1,1,0]))))))))))))))))))))))))))))))))))))) (cs (lf 71 []) (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf
  4 []) (sk (sk (cs (lf 33 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 207 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,0,1,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [2,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 3 []) (cs (br 4 (sk (cs (lf 212 [])
  (sk (sk (sk (sk (cs (lf 72 []) (cs (br 6 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,0,0,0]))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 232 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,2,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (fin (br
  1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 48 []) (cs (lf 232 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (cs (br
  7 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,1,0,0]))))))))))))) (sk (sk (sk (sk (fin (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 5 (sk (cs (lf 38 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,2,1,0])
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,0,0]))))))))))))))))))))))))))))))))))))) (cs (lf 71 []) (sk (fin (br
  7 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,1,2,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,1,2,1,0])))))))))))))))))))))))))
  (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 234 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 38 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,1,0,0])))))))))))))
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,2,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 70 []) (sk (sk (fin (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 89 [])
  (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,1,1,0]))))))))))))))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,0,0]))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [3,2,1,1,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [1,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 5 (sk (cs (br 7 (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,0,1,0]))))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,1,0,1,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [2,1,0,0,0]))))))))))))))))))))))))) (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [3,1,0,1,0]))))))))))))) (cs (lf 233 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 5 (sk (cs (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 1 [3,0,0,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,0,1,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 268 []) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [0,0,1,1,0]))))))))))))))))))))))))) (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [2,2,0,0,0]))))))))))))) (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,1,1,0]))))))))))))) (sk (fin (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,0,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 71 []) (sk (fin (br 6 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,3,2,0,0]))))))))))))) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [1,2,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,0,1,0]))))))))))))) (sk (cs (lf 225 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 89 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (fin (br
  1 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [3,0,0,1,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,2,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [1,1,2,1,0]))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 234 []) (sk (sk (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,1,0,0]))))))))))))))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0]))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,1,0])))))))))))))
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,2,1,0]) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,2,1,0]))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [0,3,2,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,3,2,1,0]) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (cs (br 7
  (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,2,1,0])))))))))))))))))))))))))
  (sk (cs (lf 89 []) (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,0,2,1,0]))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 7 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 78 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,2,1,0]))))))))))))))))))))))))) (sk (cs (br 3 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,2,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,0,0]))))))))))))) (sk (sk
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,0,0]))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [2,2,1,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,2,0,0])))))))))))))
  (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,1,0]))))))))))))) (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,3,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,1,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,0]) (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  79 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,2,1,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 84 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,1,1,0]))))))))))))))))))))))))) (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,1,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (lf 3 []) (sk (sk (cs (br 5 (sk (cs (br 8 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,0,1,0]))))))))))))))))))))))))) (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 39 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 41 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 72 []) (sk (sk (sk (sk (cs (br 7 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 229 []) (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,1,0,1,0]))))))))))))))))))))))))) (sk (cs (lf 76 []) (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (lf
  31 []) (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,1,0]))))))))))))) (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 254 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 227 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,1,0])))))))))))))))))))))))))
  (sk (cs (lf 76 []) (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [2,3,0,0,0]))))))))))))) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,0,0,0]) (sk (fin (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (cs (br 3 (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 52 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,0,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,0,0,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (lf 227 []) (sk (cs (lf 245 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 [])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 5 []) (sk
  (sk (fin (br 1 (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 229 []) (fin (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,1,0]))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (sk (sk (fin
  (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,0,0]))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf
  76 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,0,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 85 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (cs (br 8 (sk (sk (sk (cs (lf 80 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 214 []) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,0,1,0]))))))))))))))))))))))))) (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 38 [])
  (sk (sk (cs (lf 214 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [0,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 8 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [4,3,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,0,0,0]))))))))))))))))))))))))) (sk (sk (sk (sk (cs
  (lf 74 []) (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,0,0])))))))))))))
  (sk (sk (cs (lf 243 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 6 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 0 [4,3,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,1,1,0]))))))))))))))))))))))))) (sk (cs
  (lf 253 []) (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,1,0])))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 246 []) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,1,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 86 []) (fin (br 8 (sk (cs (br 3 (sk (sk (sk
  (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,2,1,0]))))))))))))) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,1,1,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,3,0,0,0]) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (lf 80 []) (sk (sk (cs (br 1 (sk (sk (sk
  (cs (lf 33 []) (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,1,0]))))))))))))) (fin (br 3 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 255 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,0,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,0,0,0,0]))))))))))))))))))))))))) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,3,1,1,0]) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,0,0]))))))))))))))))))))))))) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs
  (lf 1 [0,2,2,1,0]) (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,0,1,0]))))))))))))))))))))))))) (fin (br 3
  (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,1,0,0]))))))))))))) (sk (sk (cs (br 6 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,1,0]))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,0,0]) (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs
  (br 5 (sk (cs (lf 40 []) (sk (cs (br 6 (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [1,3,0,1,0]))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 1 (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 48 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,0,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [0,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (cs (lf 87 []) (sk (sk (fin (br 6 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (cs (lf 83 []) (fin (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,0,1,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 75 []) (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 1 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,0]))))))))))))))))))))))))) (sk (sk (sk (cs (lf 49 []) (sk (cs (br 3
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,0,1,0])))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (cs (lf 83 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 5 (sk (cs (br 6 (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,1,0]))))))))))))))))))))))))) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 [])
  (cs (lf 81 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [1,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 73 []) (sk (sk (cs (lf 4 []) (cs (br 6 (sk (cs (lf 45 []) (sk (cs
  (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,1,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,1,0,0])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0]))))))))))))) (sk (sk
  (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,1,0,0]))))))))))))) (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 81 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,1,2,0,0])))))))))))))
  (cs (lf 44 []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [3,1,2,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,1,1,0,0]))))))))))))) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,1,0,0]))))))))))))) (sk (fin (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,0,2,0,0])))))))))))))
  (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,0,1,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [1,0,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (fin (br 1 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,0,0]))))))))))))))))))))))))) (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 81 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,0,0]))))))))))))))))))))))))) (cs (br 3 (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 52 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,1,0,0])))))))))))))))))))))))))
  (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,1,0,0]))))))))))))) (cs (lf 81
  []) (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (cs (br 8 (sk (sk (sk (cs (lf 44 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (sk (cs (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 218 []) (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,1,0]))))))))))))))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0])))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,1,2,0,0])))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,1,0])))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,2,0,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,3,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 8 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,0,0])))))))))))))
  (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,1,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [3,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (sk (sk
  (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,2,1,0]))))))))))))) (sk (cs (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,2,1,0])
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,2,1,0]))))))))))))))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (fin
  (br 1 (sk (sk (sk (sk (sk (cs (lf 38 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 226 []) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,1,1,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 244 []) (sk (sk (fin (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,1,0,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,2,1,0,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 4 []) (sk (sk (cs (br 7 (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 48 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [2,0,2,0,0]))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [2,0,2,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (sk (cs (lf
  54 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 89 []) (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 33 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 215 []) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,1,0]))))))))))))))))))))))))) (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs
  (lf 74 []) (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,2,0,0]))))))))))))))))))))))))) (fin (br 3 (sk
  (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,1,0,0]))))))))))))) (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 7 (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 48 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,0,0])))))))))))))
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,0,1,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,0,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (cs (lf 52 []) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (sk (fin
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (cs (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,0,0]))))))))))))) (sk (sk (sk (sk (cs (lf 236 []) (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [0,3,2,0,0]) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,0,0])))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 208 []) (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,0,0,0,0]))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,3,0,1,0]) (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0]))))))))))))))))))))))))) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 0 [2,3,0,0,0])
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,0,0]))))))))))))))))))))))))) (sk (fin (br 3 (sk (sk (sk
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,0,0]))))))))))))) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,2,2,0,0]))))))))))))) (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,1,0,0,0]) (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (cs (br 3
  (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 235 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,3,0,0,0]))))))))))))))))))))))))) (sk (cs (lf 52 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (sk (sk (fin (br 7 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,1,1,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,0,0,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,3,0,1,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 228 []) (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,2,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,2,0,0])
  (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,2,0,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk
  (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,2,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,2,0,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [1,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,1,0]))))))))))))))))))))))))) (sk
  (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 230 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,2,1,0])))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,1,0,1,0])))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,1,0])))))))))))))
  (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,2,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,0,1,0,0]))))))))))))) (sk (cs (lf 32 []) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,0]) (fin (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,0,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (cs (lf 39
  []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,3,0,1,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 41 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,0,1,0]))))))))))))))))))))))))))))))))))))) (sk (cs (br 3
  (sk (sk (sk (sk (sk (cs (lf 48 []) (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,0,2,0,0]))))))))))))) (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [0,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,1,0,0])))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,2,0,1,0]))))))))))))) (sk (cs (lf 54 []) (sk
  (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,2,0,0]) (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,2,0,0])))))))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [0,1,0,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (fin (br 9 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [0,0,1,0,0]))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (sk
  (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,1,1,0]))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk
  (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,0,0]))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [0,1,0,0,0]))))))))))))) (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,0]) (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T3_sound : T3.Sound := tab_sound (c := C3) (by decide +kernel)

def T4 : Tab := ⟨6, [(5,8),(7,10)],
  [[(1,2)],[(3,4)],[(6,9)],[(0,2),(1,6)],[(0,2),(3,9)],[(0,2),(9,11)],[(0,3),(1,9)],[(0,4),(1,3)],[(0,4),(1,11)],[(0,4),(2,6)],[(0,4),(2,9)],[(0,4),(3,11)],
   [(0,6),(1,9)],[(0,6),(2,4)],[(0,6),(3,11)],[(0,9),(1,6)],[(0,9),(2,11)],[(0,9),(4,6)],[(0,11),(1,9)],[(0,11),(2,6)],[(1,3),(2,4)],[(1,3),(2,11)],
   [(1,3),(4,6)],[(1,4),(2,6)],[(1,6),(2,9)],[(1,6),(2,11)],[(1,6),(9,11)],[(1,9),(2,4)],[(1,9),(2,6)],[(1,9),(3,6)],[(1,9),(3,11)],[(1,11),(2,6)],
   [(1,11),(3,9)],[(2,4),(9,11)],[(2,6),(3,9)],[(2,6),(4,11)],[(2,9),(3,11)],[(3,9),(4,6)],[(3,11),(4,6)],[(0,3),(1,11),(4,6)],[(0,6),(1,3),(2,9)],
   [(0,6),(1,3),(4,11)],[(0,6),(1,4),(3,9)],[(0,6),(2,11),(3,9)],[(0,9),(1,11),(2,4)],[(1,4),(2,9),(3,6)],[(1,11),(2,4),(3,6)],[(1,11),(2,9),(4,6)]]⟩
def C4 : Tree :=
  br 0 (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0])))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (lf 5 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (cs (lf 32 []) (fin (br 6 (sk (sk (sk (sk (cs (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0]))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0]))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 4 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 9 (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 40 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,0]))))))))))))))) (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,0])))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (cs (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0]))))))))))))))) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,2,1,0]))))))))))))))))))))))))))))) (fin (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,3,2,1,0]) (fin (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br
  2 (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [5,4,3,2,0,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 26 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,4,1,2,1,0]))))))))))))))) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 28 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 8 []) (sk (cs (br 2 (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,3,2,1,0]))))))))))))))))))))))))))))) (sk (sk (fin
  (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  4 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  35 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0]))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (sk (cs (br 9 (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,0,0]))))))))))))))) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,2,1,0,0,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 6 (sk (sk (cs (lf 37 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,1,2,1,0]) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,3,2,1,0])))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,0,1,2,1,0]))))))))))))))) (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,1,2,1,0])))))))))))))))
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 1 (sk (sk (cs (lf 2 [])
  (cs (lf 9 []) (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (cs (lf 27 []) (fin (br 9 (sk (sk (sk (cs (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,1,2,1,0]))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 10 []) (fin (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (sk (cs (lf 12 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,2,1,0]))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [0,4,3,2,1,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,2,1,0]))))))))))))))) (sk (cs (lf 13 []) (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (cs (lf 2 [])
  (cs (br 2 (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (sk (sk (cs (lf 42 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  43 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [1,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,1,0])))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0])))))))))))))))))))))))))))))
  (fin (br 9 (sk (sk (sk (cs (lf 44 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 [])
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 14 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 16 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [4,3,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk
  (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,1,2,1,0]) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [0,4,1,2,1,0]))))))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,4,1,2,1,0]))))))))))))))) (sk (cs (lf 16 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,3,2,1,0])
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,3,2,1,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 18 []) (fin
  (br 6 (sk (sk (sk (sk (cs (lf 19 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,1,2,1,0])
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 17 []) (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 46 []) (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk
  (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 2 (sk
  (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,0,0]))))))))))))))) (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,1,0,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk
  (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 37 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [3,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 18 []) (fin (br 6 (sk (sk (sk (cs (br
  4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,0,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [3,2,3,2,1,0]))))))))))))))))))))))))))))) (cs (lf 19 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk
  (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0]))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,1,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 22 []) (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,2,1,0]))))))))))))))))))))))))))))) (sk (sk (fin (br 4
  (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk
  (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,0]))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [2,4,3,2,1,0]))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [3,2,1,2,1,0]) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 20 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,0]))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk
  (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf
  21 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,3,2,1,0])))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,0,0]) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,0])))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,3,2,1,0])))))))))))))))
  (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,2,1,0]))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (cs (lf 2 []) (sk (sk (cs (br 3 (sk (cs (lf 22 []) (sk (sk (sk (sk (cs (br 9 (sk (cs (lf 29 []) (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 48 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,3,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 6 (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [2,4,3,2,0,0]))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  29 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 28 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [2,4,3,2,0,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 29 []) (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0]))))))))))))))) (fin (br 9
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 35 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 37 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [5,0,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 36 []) (sk (sk (fin (br 4 (sk (cs (lf 25 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 37 [])
  (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 30 []) (sk (cs (lf 33 []) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [0,0,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 0 [5,0,1,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 4 (sk (cs (lf 47 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [5,2,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 38 []) (fin (br 6 (sk (cs (lf 26 []) (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 49 []) (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin
  (br 1 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,0]))))))))))))))) (sk (sk (sk (sk (sk
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,3,2,1,0]))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [0,0,1,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (cs (lf 23 []) (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [5,2,1,2,1,0]))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 27 []) (sk (sk (sk
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (fin (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,2,1,2,1,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,1,0])
  (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 27 []) (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,1,0])))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (cs (br 6 (sk (sk (sk (cs (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,3,2,1,0])))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [3,2,1,2,1,0]))))))))))))))) (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0])))))))))))))))
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 3 []) (sk (sk (cs (br 9 (sk (cs (br 3 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,1,0])))))))))))))))))))))))))))))
  (sk (cs (lf 39 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0]))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 40 [])
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 6 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,1,2,1,0]) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,4,1,2,1,0]))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  31 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,0,0]))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,1,2,1,0])))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0]))))))))))))))) (sk (sk (fin (br 3 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,1,2,1,0]) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,1,2,1,0])))))))))))))))
  (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,0]))))))))))))))) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 28 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,3,2,1,0])))))))))))))))
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 1 (sk (sk (sk (cs (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,0,1,2,1,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0]))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 34 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,3,2,1,0])))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,1,2,1,0])))))))))))))))
  (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0]))))))))))))))) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [0,0,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T4_sound : T4.Sound := tab_sound (c := C4) (by decide +kernel)

def T5 : Tab := ⟨6, [(1,4),(5,8),(7,10)],
  [[(2,6)],[(6,9)],[(0,2),(9,11)],[(0,6),(3,9)],[(0,6),(3,11)],[(2,9),(3,6)],[(2,9),(3,11)]]⟩
def C5 : Tree :=
  br 0 (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0]))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0]))))))))))))))))))))))))))))) (fin (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 2 (sk (sk (sk
  (sk (sk (sk (cs (lf 2 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,2,1,2,1,0]))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (fin
  (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 3
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,1,0])))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0])))))))))))))))))))))))))))))
  (fin (br 9 (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,0]))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (cs (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,3,2,1,0]))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [3,2,1,2,1,0]) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (cs (br 6 (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,1,2,1,0])))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [5,4,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,3,2,1,0]))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,2,1,2,1,0]))))))))))))))) (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0])))))))))))))))
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,3,2,1,0]) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T5_sound : T5.Sound := tab_sound (c := C5) (by decide +kernel)

def T6 : Tab := ⟨7, [(7,10),(9,12)],
  [[(1,2)],[(3,4)],[(5,6)],[(8,11)],[(0,2),(1,6)],[(0,2),(3,5)],[(0,2),(4,8)],[(0,2),(5,11)],[(0,2),(11,13)],[(0,3),(1,5)],[(0,4),(1,3)],[(0,4),(1,11)],
   [(0,4),(2,5)],[(0,4),(2,6)],[(0,4),(3,11)],[(0,4),(5,13)],[(0,4),(6,8)],[(0,5),(1,6)],[(0,5),(2,11)],[(0,5),(4,6)],[(0,6),(1,5)],[(0,6),(2,4)],
   [(0,6),(3,11)],[(0,8),(1,11)],[(0,8),(2,6)],[(0,11),(1,5)],[(0,11),(2,6)],[(1,3),(2,4)],[(1,3),(2,11)],[(1,3),(4,6)],[(1,3),(5,13)],[(1,3),(6,8)],
   [(1,4),(2,6)],[(1,5),(2,4)],[(1,5),(2,6)],[(1,5),(2,8)],[(1,5),(3,6)],[(1,5),(3,11)],[(1,5),(4,8)],[(1,5),(11,13)],[(1,6),(2,5)],[(1,6),(2,11)],
   [(1,6),(3,8)],[(1,6),(5,11)],[(1,8),(2,6)],[(1,8),(2,11)],[(1,8),(3,11)],[(1,11),(2,6)],[(1,11),(2,8)],[(1,11),(3,5)],[(1,11),(4,8)],[(1,13),(2,8)],
   [(1,13),(3,11)],[(2,4),(3,8)],[(2,4),(5,11)],[(2,4),(11,13)],[(2,5),(3,11)],[(2,6),(3,5)],[(2,6),(3,13)],[(2,6),(4,8)],[(2,6),(4,11)],[(2,6),(5,13)],
   [(2,8),(3,11)],[(2,8),(4,6)],[(2,8),(5,13)],[(2,11),(3,8)],[(2,11),(4,13)],[(2,11),(6,8)],[(2,13),(3,11)],[(2,13),(4,8)],[(3,5),(4,6)],[(3,5),(4,13)],
   [(3,5),(6,8)],[(3,6),(4,8)],[(3,8),(4,11)],[(3,8),(4,13)],[(3,8),(11,13)],[(3,11),(4,6)],[(3,11),(4,8)],[(3,11),(5,8)],[(3,11),(5,13)],[(3,13),(4,8)],
   [(3,13),(5,11)],[(4,6),(11,13)],[(4,8),(5,11)],[(4,8),(6,13)],[(4,11),(5,13)],[(5,11),(6,8)],[(5,13),(6,8)],[(0,2),(1,4),(3,8)],[(0,2),(1,8),(4,6)],
   [(0,2),(1,8),(5,13)],[(0,2),(1,11),(3,8)],[(0,2),(1,11),(3,13)],[(0,2),(1,11),(4,13)],[(0,2),(1,11),(6,8)],[(0,2),(3,13),(4,11)],[(0,2),(3,13),(5,8)],
   [(0,2),(4,11),(5,8)],[(0,3),(1,4),(5,13)],[(0,3),(1,4),(6,8)],[(0,3),(1,8),(2,4)],[(0,3),(1,11),(4,6)],[(0,3),(1,11),(5,13)],[(0,3),(1,13),(4,11)],
   [(0,3),(1,13),(5,8)],[(0,4),(1,6),(2,8)],[(0,4),(1,8),(2,13)],[(0,4),(1,8),(3,13)],[(0,4),(1,8),(11,13)],[(0,4),(1,13),(3,6)],[(0,4),(1,13),(3,8)],
   [(0,4),(1,13),(5,11)],[(0,4),(2,8),(3,6)],[(0,4),(2,8),(5,11)],[(0,4),(2,8),(6,13)],[(0,4),(2,13),(5,8)],[(0,4),(5,8),(6,13)],[(0,5),(1,11),(2,4)],
   [(0,5),(1,11),(3,13)],[(0,5),(1,11),(6,8)],[(0,5),(1,13),(4,11)],[(0,5),(1,13),(6,8)],[(0,5),(2,8),(11,13)],[(0,5),(2,13),(6,8)],[(0,5),(4,11),(6,8)],
   [(0,6),(1,3),(2,5)],[(0,6),(1,3),(2,13)],[(0,6),(1,3),(4,8)],[(0,6),(1,3),(4,11)],[(0,6),(1,4),(2,8)],[(0,6),(1,4),(3,5)],[(0,6),(1,4),(11,13)],
   [(0,6),(1,8),(3,13)],[(0,6),(1,8),(5,11)],[(0,6),(1,8),(5,13)],[(0,6),(1,13),(3,5)],[(0,6),(1,13),(4,8)],[(0,6),(2,5),(4,8)],[(0,6),(2,5),(11,13)],
   [(0,6),(2,8),(3,5)],[(0,6),(2,8),(4,11)],[(0,6),(2,8),(4,13)],[(0,6),(2,8),(11,13)],[(0,6),(2,11),(3,5)],[(0,6),(2,11),(3,13)],[(0,6),(2,11),(4,8)],
   [(0,6),(2,13),(5,11)],[(0,8),(1,3),(4,11)],[(0,8),(1,3),(4,13)],[(0,8),(1,4),(2,5)],[(0,8),(1,4),(2,13)],[(0,8),(1,4),(3,11)],[(0,8),(1,4),(5,11)],
   [(0,8),(1,4),(6,13)],[(0,8),(1,5),(3,13)],[(0,8),(1,5),(4,11)],[(0,8),(1,6),(2,13)],[(0,8),(1,6),(3,5)],[(0,8),(1,6),(5,13)],[(0,8),(2,4),(3,6)],
   [(0,8),(2,4),(5,13)],[(0,8),(2,5),(4,6)],[(0,8),(2,5),(4,13)],[(0,8),(2,5),(6,13)],[(0,8),(2,11),(3,5)],[(0,8),(2,13),(3,5)],[(0,8),(2,13),(3,6)],
   [(0,8),(2,13),(4,11)],[(0,8),(2,13),(5,11)],[(0,8),(3,6),(4,11)],[(0,8),(3,6),(5,13)],[(0,8),(3,13),(4,6)],[(0,11),(1,3),(2,8)],[(0,11),(1,3),(4,13)],
   [(0,11),(1,4),(5,13)],[(0,11),(1,8),(2,4)],[(0,11),(1,8),(2,13)],[(0,11),(1,8),(3,5)],[(0,11),(1,8),(4,6)],[(0,11),(1,8),(5,13)],[(0,11),(1,13),(2,4)],
   [(0,11),(1,13),(2,5)],[(0,11),(1,13),(3,6)],[(0,11),(1,13),(3,8)],[(0,11),(1,13),(4,6)],[(0,11),(1,13),(5,8)],[(0,11),(2,4),(3,13)],[(0,11),(2,4),(6,8)],
   [(0,11),(2,13),(3,5)],[(0,11),(2,13),(4,6)],[(0,11),(3,13),(6,8)],[(0,11),(4,6),(5,8)],[(0,13),(1,3),(4,8)],[(0,13),(1,5),(4,11)],[(0,13),(1,5),(6,8)],
   [(0,13),(1,11),(2,4)],[(0,13),(1,11),(4,6)],[(0,13),(2,5),(4,8)],[(0,13),(2,8),(3,5)],[(0,13),(2,8),(5,11)],[(1,3),(2,5),(4,13)],[(1,3),(2,8),(4,11)],
   [(1,3),(2,8),(4,13)],[(1,3),(2,8),(11,13)],[(1,3),(2,13),(5,11)],[(1,3),(5,8),(6,13)],[(1,4),(2,5),(3,6)],[(1,4),(2,5),(11,13)],[(1,4),(2,8),(5,11)],
   [(1,4),(2,13),(3,5)],[(1,5),(2,11),(3,13)],[(1,5),(3,13),(4,11)],[(1,5),(3,13),(6,8)],[(1,6),(2,8),(3,5)],[(1,6),(2,8),(11,13)],[(1,6),(5,8),(11,13)],
   [(1,8),(2,4),(3,13)],[(1,8),(2,13),(3,5)],[(1,8),(2,13),(4,6)],[(1,8),(2,13),(5,11)],[(1,8),(3,5),(11,13)],[(1,8),(5,11),(6,13)],[(1,11),(2,4),(3,6)],
   [(1,11),(2,4),(5,8)],[(1,11),(2,4),(5,13)],[(1,11),(2,5),(3,13)],[(1,11),(2,5),(4,6)],[(1,11),(2,5),(6,8)],[(1,11),(2,13),(6,8)],[(1,11),(3,6),(5,13)],
   [(1,11),(3,8),(4,6)],[(1,11),(3,8),(5,13)],[(1,11),(3,13),(4,6)],[(1,11),(3,13),(5,8)],[(1,13),(2,4),(5,8)],[(1,13),(2,5),(3,6)],[(1,13),(2,5),(4,8)],
   [(1,13),(2,5),(6,8)],[(1,13),(2,6),(5,8)],[(1,13),(2,11),(4,6)],[(1,13),(3,5),(4,11)],[(1,13),(3,6),(5,11)],[(1,13),(3,8),(4,6)],[(1,13),(4,11),(5,8)],
   [(2,5),(3,13),(6,8)],[(2,8),(3,5),(4,11)],[(2,8),(3,5),(6,13)],[(2,8),(3,6),(5,11)],[(2,8),(4,13),(5,11)],[(2,11),(3,13),(4,6)],[(3,6),(4,11),(5,8)],
   [(3,13),(4,6),(5,8)],[(3,13),(4,11),(6,8)],[(0,3),(1,4),(2,8),(6,13)],[(0,3),(1,4),(5,8),(6,13)],[(0,3),(1,11),(5,8),(6,13)],[(0,5),(1,8),(2,13),(4,11)],
   [(0,5),(1,8),(3,6),(4,11)],[(0,6),(1,4),(3,13),(5,8)],[(0,6),(2,5),(3,13),(4,11)],[(0,6),(2,13),(4,11),(5,8)],[(0,11),(1,4),(2,5),(3,8)],
   [(0,11),(1,4),(2,5),(3,13)],[(0,11),(1,4),(2,13),(5,8)],[(0,11),(1,8),(2,5),(4,13)],[(1,6),(2,13),(4,11),(5,8)],[(1,8),(2,5),(3,6),(4,13)]]⟩
def C6 : Tree :=
  br 0 (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk
  (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 91 []) (sk (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (sk (sk (sk (cs (lf 82 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [3,2,1,0,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,5,4,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 38 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,0,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 76 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,0,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 39 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 98 [])
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 215 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,0,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,2,1,0,0,1,0]) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [1,2,1,0,0,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,0,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 6 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 7 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,2,1,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [5,4,3,2,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 93 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [5,4,3,2,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 48 []) (sk (sk (fin (br 4 (sk
  (sk (sk (sk (sk (sk (cs (lf 92 []) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,4,3,2,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [3,4,3,2,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 [])
  (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 9 []) (sk (cs (lf 93 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 7 []) (sk (sk (cs (lf 94 []) (sk (sk (sk (sk (cs (lf 95 []) (fin (br 4 (sk (sk (sk (sk
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,0,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,1,0,1,0]) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 8 [])
  (sk (sk (sk (sk (cs (lf 96 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,0,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,0,1,0]))))))))))))))))))))))))))))))))) (cs (lf 97 [])
  (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,1,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1
  [2,3,2,1,0,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 7 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (cs (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (cs (lf 54 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 8 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 100 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 1 [4,2,1,0,0,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,1,0])))))))))))))))))
  (sk (sk (cs (lf 9 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (lf 79 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 99 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk
  (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,0,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,0,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (sk (cs (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,0,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 8 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (cs (lf 100 []) (sk (sk (sk (sk (cs (lf 88 []) (fin (br 8 (sk
  (sk (sk (cs (lf 76 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 98 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk
  (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,2,1,0]))))))))))))))))) (sk (sk (sk (sk
  (sk (sk (cs (lf 98 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,0,1,0]) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,2,1,0,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 77 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [3,2,1,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk
  (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,5,4,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (lf 4 []) (sk (sk (cs (br 11 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 9 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [3,2,1,0,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,0,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 81 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,0,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 [])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,0,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 [])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (cs (lf 99 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,0,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 34 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk
  (cs (lf 211 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 256 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 101 []) (fin
  (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [1,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 102 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 102 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (lf 257 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0])))))))))))))))))
  (sk (cs (lf 101 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 11 []) (cs (br 2 (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 42 []) (sk (sk (cs (br 4 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,2,0,0]))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,0,0])))))))))))))))))))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 66 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 71 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin
  (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,2,0,0]))))))))))))))))) (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 218 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [1,5,4,3,2,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,0,3,2,1,0]) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 103 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,2,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 46 []) (sk (sk (sk (sk (cs (lf 47 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [5,5,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [5,5,2,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 224 [])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,0,1,2,1,0]))))))))))))))))))))))))))))))))) (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [5,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 2 (sk (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 226 []) (sk (sk (sk (sk (cs (lf 105 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,2,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,2,1,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 52 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 230 []) (sk (sk
  (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,4,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs
  (lf 50 []) (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 104 []) (sk (cs (lf 52 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,4,3,2,1,0]) (sk (sk (sk (sk (sk
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,4,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 104 []) (sk (cs (lf 52 []) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk
  (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,2,1,0,2,0,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk
  (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 258 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [2,2,4,3,2,1,0]))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 [])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (lf 105 []) (fin (br 6 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,4,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 2 (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin (br 6 (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0]))))))))))))))))) (sk (sk (sk
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [1,5,4,3,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 106 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  240 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (sk (sk (cs (lf 62 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (lf 107 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br
  4 (sk (sk (sk (sk (sk (sk (cs (lf 242 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 107 []) (sk (sk (sk (sk (sk (fin (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 107 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  86 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 106 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 89 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 107 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [2,2,4,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,2,1,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (cs (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (br 5 (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,0,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,3,2,1,0,0,0]) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (cs (br 8 (sk (sk (cs (lf 65 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 1 [1,3,2,1,0,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (cs (lf 65 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 85 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 86 []) (sk (sk (fin (br 6 (sk (sk (cs (lf 61 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 87 []) (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [3,3,0,3,2,1,0]))))))))))))))))) (sk (cs (lf 71 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 5 (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,0,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,2,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (cs (br 6 (sk (sk (cs (lf 62 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [0,0,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 88 []) (fin (br 8 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,4,3,2,2,0,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br
  2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,0,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [4,2,1,0,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 62
  []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))) (fin
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk
  (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk
  (cs (br 6 (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 251 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  68 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [5,4,3,2,2,0,0]))))))))))))))))) (sk (sk (cs (lf 68 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 63 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0
  [0,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (sk (cs (br 11 (sk (sk (cs (lf 69 []) (sk (sk (cs (lf 89 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk
  (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,0,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (br 2 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,0,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [2,3,2,1,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [0,0,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,0,4,1,2,1,0]))))))))))))))))) (sk (cs (lf 66 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [3,3,2,3,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,3,2,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,0,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br
  2 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,1,0,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,1,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,3,2,1,2,1,0])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (lf 12 []) (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 14 []) (sk (sk (cs (lf 108 []) (sk (sk (cs (lf
  43 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 118 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (lf 16 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [2,5,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 17 []) (fin (br 8 (sk (sk (sk (cs (lf 44 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,3,2,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 14 []) (cs (lf 15 []) (sk (sk (sk (sk (cs (lf 47 []) (sk (cs (lf 109 []) (fin (br 5 (sk (sk (sk (cs
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,5,0,1,2,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 111 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [4,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (br 6 (sk (sk
  (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,5,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (cs (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 111 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,5,0,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 16 []) (sk (cs (lf 110 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 111 []) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,5,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 13 []) (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 14 []) (cs (lf 15 []) (sk (cs (lf 53 []) (sk (sk (cs (br 3 (sk (sk (sk (sk
  (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,3,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 67 []) (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf
  4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin
  (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 114 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (lf 112 []) (sk (sk (sk (sk (cs (lf 18 []) (sk (sk
  (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 113 []) (sk (sk (cs (lf 16 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (sk (cs (lf 14 []) (cs (lf 15 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 117 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 115 [])
  (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 117 []) (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 116 []) (sk (cs (lf 17 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 67 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (cs
  (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,2,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 119 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (cs (lf 18 []) (sk (sk (sk (sk (sk (sk (sk (fin (br
  5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (lf 17 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [0,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 8 (sk (sk (sk (sk (sk (cs (lf 118 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [0,3,2,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 18 []) (sk (sk (sk (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 118 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,1,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk
  (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,4,3,2,1,0]) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [0,3,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 17 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,4,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 4 []) (sk (sk (cs (lf 18 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [0,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (cs (lf 119 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [0,1,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 0 [0,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,5,4,1,2,1,0]))))))))))))))))) (sk (cs (lf 17 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78
  []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,3,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,4,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 17
  []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (sk (sk (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [3,0,2,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 21
  []) (sk (sk (sk (sk (cs (lf 204 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 125 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 20 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 87 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (cs
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,0,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 19 []) (sk
  (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 48 [])
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,5,4,3,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (lf 46 []) (sk (sk (sk (sk (cs (lf 20 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (cs (lf 48 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 259 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (lf 260 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [5,4,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 48 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,0,0])))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 48 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,2,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 120 []) (sk (cs (lf 49 []) (sk (cs (lf 50 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3
  []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [5,2,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 52
  []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 122 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk
  (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 52 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [3,2,2,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  77 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,4,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 122 []) (sk (sk (sk (sk
  (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (lf 121 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,1,2,1,0]) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf
  54 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 124 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 62 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 53 []) (sk (sk (cs (lf 20 []) (sk (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (cs (lf 123 [])
  (sk (sk (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 124 []) (sk (sk (sk (sk
  (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))
  (sk (sk (cs (lf 54 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,1,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,2,1,0,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [3,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (lf 55 []) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,1,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (lf
  55 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (cs (lf 62 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [5,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 60 []) (fin (br 8 (sk (sk (sk (sk (cs (lf 61
  []) (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 62 []) (sk (cs (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (br 11 (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [6,3,2,1,1,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 1 [4,3,2,1,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 64 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,1,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,1,0,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 125 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 20 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 71 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,1,1,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 70 []) (sk (sk (fin
  (br 6 (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (cs (lf 126 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 71 [])
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,3,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [3,0,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk
  (sk (cs (lf 75 []) (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,0,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 21 []) (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,1,0,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (cs (lf 127 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [4,2,1,0,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,4,4,1,2,1,0]))))))))))))))))))))))))))))))))) (cs (lf 87 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,2,1,0,1,0,0]))))))))))))))))) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,2,1,0]) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (cs (lf 77 []) (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 80 []) (sk (cs (lf 83 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,2,3,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 23 []) (cs (lf 128 []) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 131 []) (sk (cs (lf 144 []) (fin (br 11 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,0,4,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 32 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 129 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 130 []) (sk (sk (cs (lf 131 []) (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [1,0,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 32 [])
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [1,5,4,3,1,1,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 134 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [1,5,4,3,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 132 []) (sk (sk (cs (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 67 []) (sk (sk (sk (sk (cs (lf 147 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,1,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 1 [1,4,3,2,1,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 133 []) (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [5,4,3,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (cs (lf 133 []) (sk (sk (sk (sk (cs
  (br 11 (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 261 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [2,5,4,3,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 134 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,4,3,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf
  22 []) (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 23 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 135
  []) (fin (br 11 (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,1,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,3,2,1,1,1,0]) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 47 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 220 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,1,1,0])))))))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 136 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [5,3,2,1,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs (lf 3 [])
  (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 135 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk
  (sk (cs (lf 73 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin
  (br 11 (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 136 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (lf 135 []) (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 137 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br
  2 (sk (sk (sk (sk (cs (lf 23 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs
  (lf 24 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (cs (lf 139 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 1 [1,3,2,1,1,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 53 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 138 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 139 []) (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,4,3,2,1,1,0]) (sk (sk (sk (sk
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 139 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 138 []) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (cs (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk
  (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 138 []) (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [3,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 2 (sk (sk (sk (sk
  (cs (lf 23 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (sk (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [3,5,4,3,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 24 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 262 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk
  (cs (lf 140 []) (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 141 [])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 142 []) (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 143 []) (sk (cs (lf 144 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,1,2,1,0]))))))))))))))))) (sk (cs (lf 66 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 145 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 148 []) (sk (sk (sk (sk (cs (lf 68 []) (fin (br 8 (sk (sk (sk (cs (lf 67
  []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 147 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [2,4,3,2,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf
  146 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 147 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,4,3,2,1,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5
  []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 71 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 263 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,1,0])))))))))))))))))
  (sk (sk (cs (lf 149 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [0,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 86 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 83 [])
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,5,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (cs
  (lf 76 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk
  (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,3,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 88 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (cs (lf 73 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (sk (sk (sk
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (sk (cs (lf 24 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,2,4,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 24 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,5,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk
  (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,3,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 29 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk
  (cs (lf 150 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 166 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 26 []) (sk (sk (sk (sk (cs (lf 30 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (cs (lf 150 []) (sk
  (cs (lf 151 []) (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [1,0,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,4,1,2,1,0])))))))))))))))))
  (sk (cs (lf 32 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 152 []) (cs (lf 26 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 167 []) (sk (sk (sk (sk (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 156 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 153 []) (fin (br 5 (sk (sk (sk (cs (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 156 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 155 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 0 [1,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 156 []) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 154 []) (sk (cs (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (lf 35 []) (sk (cs (lf 26 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 157 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,0,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,4,3,2,0,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 158 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 11 (sk (sk (sk (cs (lf 39 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 157 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 158 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,0,1,0])))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (cs (lf 157 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 41 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 161 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 42 []) (sk (sk (sk (sk (sk (cs (lf 43 []) (sk (cs
  (lf 159 []) (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 160 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,5,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (cs (lf 73
  []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,3,2,1,2,0,0]) (sk (sk (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin
  (br 11 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 45 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (cs (lf 160 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,5,2,3,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 161 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 25 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 162 []) (sk (sk (sk (sk (cs (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [2,3,2,1,2,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  56 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 [])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (cs (lf 163 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 165 []) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,4,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 58 []) (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 164
  []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,2,3,2,1,0]) (sk (sk (fin (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  6 (sk (sk (sk (sk (cs (lf 164 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 166 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,3,2,1,0]))))))))))))))))) (sk (cs (lf 165 []) (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,0,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 26 []) (sk (sk (sk (sk (cs
  (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 167 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 174 []) (sk (sk (sk
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,4,3,2,0,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [2,4,3,2,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 68 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs
  (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,1,0])))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,4,3,2,0,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 4 (sk
  (sk (sk (cs (lf 3 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 72 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 70 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 170 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (lf 169 []) (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3
  (sk (sk (sk (sk (sk (cs (lf 168 []) (sk (sk (sk (sk (sk (cs (lf 70 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  171 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 72 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,1,0])))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (sk (cs (lf 174 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 85 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,0,1,2,1,0]) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 88 []) (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 172 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,3,2,1,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0
  [0,5,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,2,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 73 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [5,3,2,1,2,0,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,2,1,2,1,0]) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,5,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 173 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [0,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [0,5,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [2,3,2,1,2,0,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,4,1,2,1,0]) (sk (sk (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin
  (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [0,2,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 29 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,0,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 176 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 175 []) (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (cs (lf 71 []) (sk (sk (sk (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,0,2,3,2,1,0]) (sk (sk
  (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [4,0,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 176 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 208 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [4,0,2,3,2,1,0]))))))))))))))))))))))))))))))))) (cs (lf 33 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf
  4 []) (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 264 []) (sk (sk (sk (sk (cs (lf 265 []) (fin (br 8 (sk (sk (sk
  (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,1,1,0]))))))))))))))))) (sk (sk (sk (sk (sk
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,1,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 28 []) (sk (cs (br
  3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0]))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 191 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 266 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,2,1,0,1,1,0])
  (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,4,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,2,3,2,1,0]) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (cs (lf 177 []) (fin (br 8 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,5,4,1,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (br 3
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 193 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [5,2,1,0,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,3,2,1,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [2,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 27 []) (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 178 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [4,2,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (cs (lf 181 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 267 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [4,2,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 28 []) (sk (sk (sk (sk (sk
  (sk (cs (lf 179 []) (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 181 []) (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 73 [])
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,5,2,1,2,1,0]) (sk (sk (sk (sk (sk (sk (sk (fin (br 6
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 182 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3
  (sk (sk (sk (sk (sk (cs (lf 180 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [4,2,2,3,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 182 []) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 183 []) (cs (lf 184 []) (cs (lf 28 []) (sk (cs (lf 53 []) (sk (sk (sk (sk (sk (fin (br 4 (sk
  (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 187 []) (sk (cs (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [4,3,0,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (sk
  (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (cs (lf 185 []) (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk
  (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,3,2,1,0]))))))))))))))))) (sk (sk (cs (lf 186 []) (sk (sk
  (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 188 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [4,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,1,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 1 [1,4,3,2,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 55 []) (sk (sk (sk (sk (cs (lf 189 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 1 [3,4,3,2,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,0,0])))))))))))))))))))))))))))))))))
  (cs (lf 190 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 1 [3,4,3,2,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,2,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,0,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,4,1,2,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,4,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs
  (br 4 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 193 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (cs (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [4,0,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,1,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0]))))))))))))))))) (fin (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 28 []) (sk (cs (br
  3 (sk (sk (sk (sk (cs (lf 3 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 65 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 249 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,2,1,0])))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [5,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk
  (cs (lf 65 []) (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf
  4 []) (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 191 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 71 []) (sk (sk (sk
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,4,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk
  (sk (sk (sk (sk (sk (cs (lf 192 []) (sk (cs (lf 71 []) (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (cs (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 1 [5,2,1,0,1,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk
  (cs (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,4,3,2,0,0,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,0,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 194 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 72 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,4,3,2,0,0,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,4,3,2,0,0,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (sk (sk (sk (sk (cs (lf 83 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 87 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 73 []) (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 77 []) (sk (sk (sk (sk
  (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,1,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (br
  5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [2,4,3,2,0,0,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,4,1,2,1,0]) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,4,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk
  (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,3,2,1,0]))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,3,2,1,0]))))))))))))))))) (fin (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,4,3,2,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [4,0,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 193 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0]))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 1 [1,4,3,2,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,0,0]))))))))))))))))) (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (lf 29 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk
  (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [4,0,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (fin
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [4,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  61 []) (sk (sk (cs (lf 62 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,0,4,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,0,2,1,2,1,0])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 30 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (cs (lf 195 []) (sk (sk (cs (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk
  (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [4,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk
  (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [1,0,2,3,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,1,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [4,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs
  (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 209 []) (sk (sk (sk (sk (cs (lf 58 []) (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0]))))))))))))))))) (sk (sk (sk (sk
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [3,2,1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 34 []) (sk (cs (br 3 (sk (sk (sk
  (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 64 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf
  4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 202 []) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 67 []) (sk (sk (sk (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (sk (sk (sk (sk (sk
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,5,4,1,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 1 [4,2,1,0,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [3,5,4,1,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs
  (br 2 (sk (sk (sk (sk (cs (lf 35 []) (sk (cs (lf 36 []) (sk (cs (lf 37 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (lf
  67 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br
  4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 8 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,0,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs
  (lf 196 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (cs (lf 197 []) (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,0,1,0]))))))))))))))))) (sk (sk (cs (lf 39
  []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 44 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 42 [])
  (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 201 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,2,0,0]))))))))))))))))) (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [2,4,3,2,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 43 []) (sk (sk (fin (br 4 (sk (sk (sk (cs
  (lf 3 []) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 80 []) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 5 (sk
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 44 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (cs (lf 44 [])
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [3,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 45 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 198 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,4,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 199 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 52 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [4,2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 49 []) (sk (cs (lf 50 [])
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 199 []) (sk (cs (lf 52 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,4,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [4,2,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk
  (sk (sk (sk (sk (cs (lf 51 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,4,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,4,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 55 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 1 [5,2,1,0,1,0,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0,0])))))))))))))))))
  (sk (sk (cs (lf 56 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 6 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 76 []) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 58 []) (sk
  (sk (fin (br 6 (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 1 [5,2,1,0,0,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,0,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 200 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [4,0,0,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 59 []) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 62 []) (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 61 []) (sk (sk (cs (lf 62 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,3,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [4,0,2,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 65 []) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 201 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,3,2,1,1,0,0]) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 202 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [5,3,2,1,1,0,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk
  (cs (lf 201 []) (sk (sk (sk (sk (sk (cs (lf 64 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 202 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 3 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (sk
  (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 67 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,3,2,1,0,0,0])
  (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,0,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,3,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (cs
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,0,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [4,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 4 (sk (sk (sk (cs (lf 3 [])
  (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 72 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,0,0])))))))))))))))))
  (sk (sk (cs (lf 79 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br
  6 (sk (sk (sk (cs (lf 75 []) (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 80 []) (sk (sk (fin (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 86 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk
  (cs (lf 253 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,1,0,0])))))))))))))))))
  (sk (cs (lf 76 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,2,1,0,0,0,0]) (sk (sk (sk (sk (sk (fin (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,2,4,3,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [4,2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 4 []) (sk (sk (cs (br 3 (sk (sk (sk (sk
  (sk (cs (lf 74 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0,0])))))))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 89 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [5,2,1,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [4,1,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,4,1,2,1,0])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [5,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,3,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (cs (lf 2 []) (sk (sk (cs (br 3 (sk (cs (lf 29 []) (sk (sk (sk (sk (cs (br 5 (sk (cs (lf 35 []) (sk (sk (sk (sk (sk (sk (cs (br
  11 (sk (cs (lf 225 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  237 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 225 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [2,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 225 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 55 []) (sk (sk (cs
  (br 5 (sk (cs (lf 35 []) (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (sk (sk (sk (cs (lf 82 []) (fin (br 8 (sk (cs (lf 48 []) (sk (sk (sk (sk
  (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [5,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (fin
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (cs
  (lf 35 []) (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin (br 6 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,2,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 219 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,0,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (cs (br
  8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [1,5,4,3,2,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (sk (cs (lf 4 []) (sk (sk (cs (br 11 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 56 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 35 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 [])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 226 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 35 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,0,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56
  []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [2,5,4,3,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 226 []) (sk (cs (lf 237 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 35 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 227 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 56 []) (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 57 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 87 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,0,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk
  (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,0,1,2,1,0])))))))))))))))))
  (sk (cs (lf 203 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 4 (sk (cs (lf 209 []) (sk (sk (sk (sk (sk (sk (cs (lf 75 []) (sk (sk (sk (sk (cs (br 8 (sk (cs (lf 269 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,2,2,1,2,1,0]) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,4,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br
  1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,2,1,2,1,0])))))))))))))))))
  (sk (cs (lf 238 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [4,5,4,3,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (cs (br 11 (sk (cs (lf 229 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 245 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 76 []) (sk (sk (fin (br 6 (sk (cs (lf 42 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,4,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,4,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,4,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,4,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 58 []) (sk (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 247 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,0,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 228 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (cs (br 6 (sk (cs (lf 42 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,2,2,3,2,1,0])
  (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (cs (lf 42 []) (sk (sk (sk (sk (sk (sk (cs (lf 247 []) (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,2,2,3,2,1,0]))))))))))))))))) (sk (sk (cs (lf 228 []) (sk (sk
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,2,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (cs (lf 42 [])
  (sk (sk (cs (br 8 (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk
  (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 229 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,5,4,3,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (br 11 (sk (cs (lf 230 []) (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 240 []) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 240 []) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,2,1,0,0,0,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,1,1,0]) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 87 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,4,4,1,2,1,0]))))))))))))))))) (sk (sk
  (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (cs (br 4 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,3,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [2,2,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 52
  []) (sk (cs (lf 239 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 210 []) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,2,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,2,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [1,3,2,1,1,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,0,0,0])))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 3
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (sk (sk (cs (lf 62 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [6,0,2,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,0,4,3,2,1,0]) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [4,0,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 32 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,0,4,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 3 []) (cs (lf 59 []) (sk (sk (cs (br 4 (sk (cs (lf 34 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 62 []) (sk (cs (lf 77
  []) (fin (br 11 (sk (cs (lf 49 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,2,4,1,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 36 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 63 []) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 60 []) (fin (br 4 (sk (cs (lf 34 []) (sk (sk (sk (sk (sk (sk (cs (lf 61 []) (sk (sk (cs (lf 62 []) (sk (cs (br 5 (sk
  (cs (lf 36 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 46 []) (sk (sk (sk (sk (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 1 (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 46 []) (sk (sk (cs (lf 49 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (cs (lf 46 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 49 []) (sk (cs (lf 241 []) (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [0,0,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk
  (sk (sk (sk (sk (cs (lf 36 []) (sk (sk (sk (sk (sk (cs (lf 49 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,4,1,2,1,0])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))
  (sk (cs (lf 63 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (cs (lf 204 []) (sk (cs (lf 205 []) (fin (br 6 (sk (sk (sk
  (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,0,4,1,2,1,0]) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,1,2,1,0])))))))))))))))))
  (sk (cs (lf 32 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 206 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (cs (lf 3 []) (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 249 []) (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 65 []) (sk (sk (sk (sk (cs (lf 248 []) (sk (sk (fin (br 6 (sk (cs (lf 216 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 249 []) (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 50 []) (sk (cs (lf 53 []) (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 4 (sk (cs (br 11 (sk (sk (sk (sk (sk (cs (lf 211 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 66 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (cs (lf 37 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 53 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (cs (lf 37 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 50 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 11 (sk (cs (lf 50 []) (sk (sk (sk (cs (lf 250 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 37 []) (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 53 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 64 []) (sk (sk (fin (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 211 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [2,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 211 []) (sk (cs (lf 66 [])
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [1,1,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 65 []) (sk
  (sk (sk (sk (cs (br 5 (sk (cs (lf 37 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 66 []) (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 53 [])
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 6 (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [5,4,3,2,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk
  (cs (lf 37 []) (sk (sk (sk (sk (sk (cs (lf 50 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 251 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (cs (lf 66 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 217 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (lf 37 []) (sk (sk (sk (sk (sk (cs (lf 50 []) (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,0,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 37 []) (sk
  (sk (sk (sk (sk (cs (lf 50 []) (sk (cs (lf 53 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,4,1,2,1,0]))))))))))))))))) (sk (cs (lf 66 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (cs (lf 30 []) (sk (sk (cs (lf 3 []) (cs (br 4 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 69 []) (sk (sk (sk (sk (sk
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (cs
  (lf 43 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,3,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 68 []) (fin (br 8 (sk (cs (lf 47 []) (sk (sk (sk (sk (cs (lf 69 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk
  (sk (sk (sk (cs (lf 43 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0])))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf
  67 []) (sk (sk (sk (sk (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [6,3,2,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [1,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 252 []) (sk (cs (lf 83 []) (sk (sk (sk (sk (sk (fin
  (br 6 (sk (cs (lf 43 []) (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 213 []) (sk (sk (cs
  (lf 47 []) (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,3,2,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,4,3,2,1,1,0]) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (cs (lf 69 []) (sk (sk
  (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,1,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (cs (lf 47 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 242 []) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,0,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 242 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,1,0,0,0]) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (cs (lf 40 []) (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 43 [])
  (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,3,2,1,0]))))))))))))))))) (fin (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [0,3,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 68 []) (fin (br 8 (sk (cs (lf
  47 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 43 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,1,1,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,0,0,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 69 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 1 [3,4,3,2,0,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,1,0])))))))))))))))))))))))))))))))))
  (cs (lf 43 []) (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf
  4 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0])))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (cs (lf 71 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [6,0,2,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [3,0,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 33 [])
  (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [4,0,2,3,2,1,0]))))))))))))))))) (sk (sk (cs (lf 207 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 3 []) (cs (br 4 (sk (cs (lf 212 []) (sk (sk (sk (sk (cs (lf 72 []) (sk (sk (sk (sk (cs (br 6 (sk (cs (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [6,3,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 220 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 220 []) (sk (sk (cs (lf 51 [])
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 4 (sk (cs (br
  8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,1,0]))))))))))))))))) (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,3,2,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (cs (lf 71 []) (sk (sk (cs (br 5 (sk (cs (lf 38 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 1 [2,4,3,2,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 8 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 222 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 0 [6,2,4,3,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,3,2,1,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0
  [0,3,2,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 70 []) (sk (sk (fin (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 89 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [5,4,3,2,1,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 5 (sk (cs (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [5,4,3,2,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [5,3,2,1,0,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 221 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [5,3,2,1,0,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 71 []) (sk (sk (cs (br 5 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,2,1,0,0,1,0]) (sk (sk (sk (sk (sk (fin (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 268 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,0,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))) (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,1,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,0,0,0])
  (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [2,5,4,3,2,0,0]))))))))))))))))) (sk (sk (cs (lf 45 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [5,2,1,0,0,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 231 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  89 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 222 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,1,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,4,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,3,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0
  [6,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,5,4,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,5,4,3,2,1,0]) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 4 []) (sk (sk (cs (br 11 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 89 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 [])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [2,1,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,4,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 78 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [4,3,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,4,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 84 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,3,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 3 []) (sk (sk
  (cs (br 5 (sk (cs (br 8 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,0,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 72 []) (sk (sk (sk (sk (cs (br 11 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 235 []) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,0,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 79 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,1,0]))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 254 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 48 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,0,0,0]))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 233 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,1,0]))))))))))))))))) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 79 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 48 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [2,5,4,3,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 233 []) (sk (cs (lf 245 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 78 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 235 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,1,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,0,0,0]))))))))))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 79 []) (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 85 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (cs (lf 40 []) (sk (cs (br 6 (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 51 []) (sk (cs (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [0,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 86 []) (sk (sk (fin (br 6 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 80
  []) (sk (cs (lf 83 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 75 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 87 []) (fin (br 1 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 52 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 80 []) (sk (cs (lf 83 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 5 (sk (cs (br 8 (sk (sk (sk (cs (lf 76 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 214
  []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (sk (sk (cs (lf 214 []) (fin (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,0,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 8 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (sk (sk
  (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (lf 243 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,0,1,2,1,0]) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 6 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,2,3,2,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 253 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 246 []) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,2,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 88 []) (fin (br 8 (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [2,4,3,2,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,2,2,3,2,1,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,0,1,2,1,0]) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs
  (lf 76 []) (sk (sk (cs (br 1 (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,1,0]))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 255 []) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (br 3
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,5,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,4,3,2,2,1,0])
  (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,0,1,0])))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,3,2,1,0]))))))))))))))))) (fin (br
  6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [0,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs
  (br 5 (sk (cs (br 6 (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (sk (cs (lf 39 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 73 []) (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (br 6 (sk (cs (lf 45 []) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [6,5,2,1,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [1,0,2,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (cs
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 44 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,2,0,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [5,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,1,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (cs (lf 33 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [5,2,1,0,2,0,0]))))))))))))))))) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,1,0,0]) (sk
  (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 48 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [2,2,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 77 []) (sk
  (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,1,0,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (cs (br 8 (sk (sk (sk (cs (lf 44 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (cs (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 218 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 45 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,3,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 8 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,5,2,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,0,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,5,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,4,3,2,1,0]))))))))))))))))) (sk (cs (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 38 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 232 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 244 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,4,4,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 4 []) (sk (sk (cs (br 11 (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 51 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,0,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 90 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 89 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (lf 33 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 215 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,0,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 74 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 3 (sk (sk (sk (sk (sk (cs (lf 74 []) (sk
  (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))) (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 90 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [3,2,1,0,0,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (cs (br
  3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,5,0,1,2,1,0]))))))))))))))))) (sk (sk
  (sk (sk (sk (cs (lf 48 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 224 []) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk
  (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,0,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,4,4,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,4,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (cs (lf 208 []) (sk (sk (sk (sk (sk (sk (sk (cs
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,0,1,0]))))))))))))))))) (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,0,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,4,1,2,1,0]) (sk
  (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,2,1,0,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 51 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,4,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0]))))))))))))))))) (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (cs (br
  3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 223 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 48 []) (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [3,2,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [3,5,4,3,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,4,4,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,0,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 234 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,4,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [3,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 78 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (br
  3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 236 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,2,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 54 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,0,1,0]))))))))))))))))))))))))))))))))) (fin (br 3 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 81 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,2,3,2,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,0,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 [])
  (sk (sk (fin (br 1 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,0,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 32 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 39 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,5,4,3,0,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 41 []) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,0,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 51 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [4,2,1,0,2,0,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,1,0,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 54 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,4,1,2,1,0]) (sk (sk (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin
  (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 82 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 84 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [0,2,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,0,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T6_sound : T6.Sound := tab_sound (c := C6) (by decide +kernel)

def T7 : Tab := ⟨7, [(2,6),(7,10),(9,12)],
  [[(0,4)],[(0,8)],[(0,11)],[(1,4)],[(1,5)],[(1,8)],[(1,11)],[(3,4)],[(3,5)],[(3,13)],[(4,8)],[(4,11)],[(5,13)],[(8,11)],[(1,13),(5,8)],[(3,8),(4,13)]]⟩
def C7 : Tree :=
  br 0 (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (lf 5 []) (cs (lf 6 []) (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 12 []) (sk (sk (cs (lf 13 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 12 []) (sk (sk (cs (lf 13 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 [])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0]) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 15 [])
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [0,0,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 14 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 2 []) (cs (br 1 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (lf 8 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 15 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 17 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [5,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 11 []) (fin (br 8 (sk (sk (sk (sk (cs (lf 12
  []) (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 4 []) (sk (cs (br 1 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (cs (lf
  13 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,0,2,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 5 []) (cs (lf 6 []) (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 9 []) (cs (lf 10 []) (sk (sk (cs (br
  4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,2,4,1,2,1,0])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (cs (lf 13 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,3,2,1,0]))))))))))))))))) (sk (sk (cs (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (cs (lf 13 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [6,0,2,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [3,0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,0,2,1,2,1,0]))))))))))))))))) (sk (cs (lf 14 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 9 []) (cs (lf 10 []) (sk (sk (cs (br 4 (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (lf 17 [])
  (fin (br 11 (sk (cs (lf 8 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,2,4,1,2,1,0]) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [5,2,4,1,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 14 []) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 11 []) (fin (br 4 (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (cs (lf 13 []) (sk (cs (br 5 (sk
  (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 1 (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (lf 8 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (cs (lf 7 []) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (cs (lf 16 []) (fin (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,0,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (fin (br 1 (sk (sk
  (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,2,4,1,2,1,0])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0])))))))))))))))))
  (sk (cs (lf 14 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T7_sound : T7.Sound := tab_sound (c := C7) (by decide +kernel)

def T8 : Tab := ⟨7, [(1,6),(7,10),(9,12)],
  [[(0,2)],[(0,5)],[(2,5)],[(2,11)],[(3,4)],[(3,8)],[(5,11)],[(8,11)],[(0,4),(2,8)],[(0,4),(3,11)],[(0,4),(5,13)],[(0,8),(2,13)],[(0,8),(3,5)],[(0,8),(5,13)],
   [(2,4),(11,13)],[(2,8),(3,5)],[(2,8),(3,11)],[(2,8),(5,13)],[(2,8),(11,13)],[(2,13),(3,11)],[(2,13),(4,8)],[(3,5),(4,13)],[(3,11),(4,8)],[(3,11),(5,8)],
   [(3,11),(5,13)],[(3,13),(4,8)],[(4,11),(5,13)],[(5,8),(11,13)],[(0,4),(2,13),(5,8)],[(2,13),(4,11),(5,8)]]⟩
def C8 : Tree :=
  br 0 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk
  (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 4 []) (sk (sk (cs (br 4 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,2,0,0]))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,0,0])))))))))))))))))))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 19 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 22 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin
  (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,2,0,0]))))))))))))))))) (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 28 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk
  (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 29 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,0,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 10 []) (sk (sk (cs (lf 5 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 30 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [2,5,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 12 []) (fin (br 8 (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 3 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,3,2,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 3 []) (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 4 []) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (cs
  (lf 13 []) (fin (br 4 (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,5,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (cs (lf 14
  []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,3,2,1,2,0,0]) (sk (sk (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin
  (br 11 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [3,5,2,3,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 4 [])
  (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 6 []) (cs (lf 17 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,2,0,0]))))))))))))))))) (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [2,4,3,2,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 5 []) (sk (sk (fin (br 4 (sk (sk (sk (cs (lf
  6 []) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 5 (sk
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (cs (lf 7 [])
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [3,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (lf 25 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 26 []) (fin (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk
  (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,0,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 4 []) (sk (sk (cs (br
  3 (sk (sk (sk (sk (cs (lf 6 []) (cs (lf 17 []) (sk (sk (sk (sk (sk (cs (lf 18 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [2,4,3,2,2,0,0]))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 [])
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,2,0,0]))))))))))))))))))))))))))))))))) (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (cs (lf 19 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 20 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,4,3,2,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 5 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 6 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [6,3,0,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 22 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,2,0,0])))))))))))))))))
  (sk (sk (cs (lf 8 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [6,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 27 []) (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (cs (lf
  7 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,5,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,2,3,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 28 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (cs (lf 23 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  7 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,3,2,1,2,0,0]))))))))))))))))) (sk (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [5,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (lf 7 []) (sk (cs (br 3 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,2,3,2,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 29 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [2,5,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 3 (sk (sk
  (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 26 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [2,5,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T8_sound : T8.Sound := tab_sound (c := C8) (by decide +kernel)

def T9 : Tab := ⟨7, [(1,4),(7,10),(9,12)],
  [[(2,6)],[(5,6)],[(8,11)],[(0,2),(3,8)],[(0,2),(5,11)],[(0,2),(11,13)],[(0,3),(5,13)],[(0,3),(6,8)],[(0,6),(2,8)],[(0,6),(3,5)],[(0,6),(3,11)],
   [(0,6),(11,13)],[(0,8),(2,5)],[(0,8),(2,13)],[(0,8),(3,11)],[(0,8),(5,11)],[(0,8),(6,13)],[(0,11),(5,13)],[(2,5),(3,6)],[(2,5),(3,11)],[(2,5),(11,13)],
   [(2,8),(3,11)],[(2,8),(5,11)],[(2,8),(5,13)],[(2,11),(3,8)],[(2,11),(6,8)],[(2,13),(3,5)],[(2,13),(3,11)],[(3,5),(6,8)],[(3,8),(11,13)],[(3,11),(5,8)],
   [(3,11),(5,13)],[(3,13),(5,11)],[(5,11),(6,8)],[(5,13),(6,8)],[(0,3),(2,8),(6,13)],[(0,3),(5,8),(6,13)],[(0,6),(2,11),(3,13)],[(0,6),(3,13),(5,8)],
   [(0,8),(2,11),(3,5)],[(0,11),(2,5),(3,8)],[(0,11),(2,5),(3,13)],[(0,11),(2,13),(5,8)],[(0,11),(3,13),(6,8)],[(2,5),(3,13),(6,8)],[(2,8),(3,5),(6,13)]]⟩
def C9 : Tree :=
  br 0 (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk
  (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 5 []) (sk (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (sk (sk (sk (sk (cs (lf 33 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 36 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [3,2,1,0,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,5,4,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 37 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [1,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 8 []) (fin (br
  8 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0
  [1,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (lf 38 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0])))))))))))))))))
  (sk (cs (lf 8 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,5,4,3,1,1,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,5,4,3,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 10 []) (sk (sk (cs (br 3 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 26 []) (sk (sk (sk (sk (cs (lf 39 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,1,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,4,3,2,1,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (lf 12 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 40 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [5,4,3,2,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,5,4,3,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 14 []) (cs (lf 2 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 41 []) (sk (sk (sk (sk
  (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 15 []) (fin (br 5 (sk (sk (sk (cs
  (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 17 []) (sk (sk (fin (br 6 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 0 [1,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (cs (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 42 []) (sk (sk (sk (sk (cs (lf 43 []) (fin (br 8 (sk
  (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,1,1,0]))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,1,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 2 []) (sk
  (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0]))))))))))))))))))))))))))))))))) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 28 []) (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 44 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [5,2,1,0,1,1,0])
  (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 30 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,4,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,2,3,2,1,0]) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (cs (lf 19 []) (fin (br 8 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,5,4,1,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (br 3
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 45 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [5,2,1,0,1,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,3,2,1,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [2,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (lf 20 []) (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (fin (br 6 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0]))))))))))))))))) (sk (sk
  (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (cs (lf 2 []) (sk (cs (br 3 (sk
  (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 23 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk
  (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 26 []) (sk (sk (sk (sk (sk (fin (br
  5 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 27 []) (sk (sk (sk (sk
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 30 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,5,4,1,2,1,0]) (sk (sk (sk (sk (sk (fin (br 8
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 1 [4,2,1,0,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [3,5,4,1,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin
  (br 2 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (lf 20 []) (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 46 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,2,1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 22 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (cs (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 22 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 2 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 47 []) (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [4,1,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (cs (br 11 (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 23 []) (sk (sk (fin (br
  6 (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 25 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 0 [1,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 27 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [4,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 26 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (cs
  (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,3,2,3,2,1,0]) (sk (sk (sk (sk (sk (fin (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br
  8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,4,3,2,1,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,3,2,1,0]))))))))))))))))))))))))))))))))) (cs (lf 27 []) (sk (sk (sk (sk (sk (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [1,4,3,2,1,1,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,1,2,1,0]) (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (cs (lf 28 []) (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [3,5,4,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [6,3,2,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 29 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 35 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [5,4,3,2,1,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk
  (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,4,3,2,1,0]) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 4 [])
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [4,3,2,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,1,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 3 []) (sk (sk (cs (br
  11 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 35 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  3 (sk (sk (sk (sk (sk (cs (lf 30 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [3,2,1,0,2,1,0]))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 36 []) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (cs (br 8 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 32 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [2,1,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0])))))))))))))))))
  (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,4,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,4,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [4,3,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,5,4,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 34 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,3,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,3,2,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T9_sound : T9.Sound := tab_sound (c := C9) (by decide +kernel)

def T10 : Tab := ⟨7, [(2,4),(7,10),(9,12)],
  [[(0,6)],[(1,3)],[(1,5)],[(3,8)],[(5,6)],[(5,11)],[(8,11)],[(11,13)],[(0,3),(1,8)],[(0,5),(1,6)],[(0,5),(1,11)],[(0,8),(1,11)],[(0,8),(3,6)],[(0,8),(5,13)],
   [(0,11),(1,8)],[(0,11),(1,13)],[(0,11),(3,13)],[(0,11),(6,8)],[(0,13),(1,11)],[(1,8),(3,11)],[(1,8),(3,13)],[(1,11),(3,6)],[(1,11),(5,8)],[(1,11),(5,13)],
   [(1,13),(3,11)],[(1,13),(5,8)],[(3,11),(5,8)],[(3,11),(5,13)],[(5,13),(6,8)],[(0,5),(1,13),(6,8)]]⟩
def C10 : Tree :=
  br 0 (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk
  (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 10 []) (sk (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (sk (cs (lf 25 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,2,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 30 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [3,2,1,0,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,5,4,3,2,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,1,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 12 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 26 [])
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,1,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,2,1,0,1,0,0]) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (sk (sk (cs (br 8 (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 1 [1,2,1,0,1,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 2 []) (sk (cs (br 1 (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 4 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (fin (br 3 (sk
  (sk (sk (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,2,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [2,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 6 (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 6 [])
  (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 7 []) (sk (cs (lf 15 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 1 (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 4 []) (sk (sk (cs (lf 16 []) (sk (sk (sk (sk (cs (lf 17 []) (fin (br 3 (sk (sk (sk (sk
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,4,3,2,1,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,4,3,2,1,0,0]) (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 5 [])
  (sk (sk (sk (sk (cs (lf 18 []) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,4,3,2,1,0,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,0,0]))))))))))))))))))))))))))))))))) (cs (lf 19 [])
  (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1
  [3,4,3,2,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 4 []) (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (cs (br 5 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,0,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk
  (sk (cs (lf 20 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 28 []) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 1 [5,2,1,0,1,0,0]) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0,0])))))))))))))))))
  (sk (sk (cs (lf 7 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (br 5 (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (cs (lf 23 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 27 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,4,3,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 23 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (cs (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 23 []) (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 5 []) (sk (sk (cs (br 5 (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (cs (lf 28 []) (sk (sk (sk (sk (cs (lf 29 []) (fin (br 8 (sk (cs
  (lf 21 []) (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 26 []) (fin (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [5,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk
  (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk
  (sk (cs (lf 26 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 6 (sk (cs (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,0,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,2,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 22 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,2,0,0])))))))))))))))))
  (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (cs (br
  8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,0,0])))))))))))))))))
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 6 []) (sk (sk (cs (br 11
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [4,2,1,0,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk
  (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,2,0,0])))))))))))))))))
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 30 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (cs (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [4,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [1,2,1,0,2,0,0]))))))))))))))))) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 1 [2,5,4,3,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,5,4,3,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk
  (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (cs (lf 27 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,4,3,2,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,2,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk
  (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,4,3,2,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T10_sound : T10.Sound := tab_sound (c := C10) (by decide +kernel)

def T11 : Tab := ⟨7, [(1,6),(3,5),(7,10),(9,12)],
  [[(0,2)],[(0,8)],[(2,8)],[(2,11)],[(4,13)],[(8,11)]]⟩
def C11 : Tree :=
  br 0 (sk (sk (cs (lf 2 []) (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 5 []) (sk (sk (fin (br 8 (sk
  (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 2 (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (cs (lf 5 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [6,3,0,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 7 [])
  (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [4,3,0,1,2,1,0]))))))))))))))))) (sk (cs (lf 6 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T11_sound : T11.Sound := tab_sound (c := C11) (by decide +kernel)

def T12 : Tab := ⟨7, [(1,4),(3,6),(7,10),(9,12)],
  [[(2,5)],[(8,11)],[(0,2),(11,13)],[(0,8),(2,13)],[(0,8),(5,11)],[(0,11),(5,13)],[(2,8),(5,11)],[(2,8),(5,13)]]⟩
def C12 : Tree :=
  br 0 (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 4 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (fin (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,5,4,3,2,1,0]) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,5,4,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 5 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,4,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br
  2 (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0]))))))))))))))))) (sk
  (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [4,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 2 (sk (sk (sk (sk (sk (cs (lf 2
  []) (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,3,2,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk
  (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,5,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (fin (br 5
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,2,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,5,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,3,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T12_sound : T12.Sound := tab_sound (c := C12) (by decide +kernel)

def T13 : Tab := ⟨7, [(1,6),(2,4),(7,10),(9,12)],
  [[(0,5)],[(3,8)],[(5,11)],[(8,11)],[(11,13)],[(0,8),(5,13)],[(3,11),(5,8)],[(3,11),(5,13)]]⟩
def C13 : Tree :=
  br 0 (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,0,0])))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 6 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 2 []) (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (sk (cs
  (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 3 []) (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,2,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,2,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 4 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (cs (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  [3,5,4,3,2,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (fin (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 4 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,2,0,0]))))))))))))))))) (fin (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,3,2,1,2,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T13_sound : T13.Sound := tab_sound (c := C13) (by decide +kernel)

def T14 : Tab := ⟨7, [(0,5),(2,6),(7,10),(9,12)],
  [[(1,8)],[(1,11)],[(3,4)],[(3,13)],[(4,8)],[(4,11)],[(8,11)],[(3,8),(4,13)]]⟩
def C14 : Tree :=
  br 1 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (cs (lf 3 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [5,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 5 []) (fin (br 8 (sk (sk (sk (sk (cs (lf 6 []) (sk
  (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T14_sound : T14.Sound := tab_sound (c := C14) (by decide +kernel)

def T15 : Tab := ⟨7, [(0,5),(7,10),(9,12)],
  [[(1,2)],[(1,6)],[(2,11)],[(3,4)],[(4,6)],[(8,11)],[(1,3),(6,8)],[(1,8),(2,6)],[(1,8),(3,11)],[(1,11),(2,4)],[(1,11),(2,6)],[(1,11),(2,8)],[(1,11),(3,13)],
   [(1,11),(4,8)],[(1,11),(6,8)],[(1,13),(2,8)],[(1,13),(3,11)],[(1,13),(4,11)],[(1,13),(6,8)],[(2,4),(3,8)],[(2,4),(11,13)],[(2,6),(3,13)],[(2,6),(4,8)],
   [(2,6),(4,11)],[(2,8),(3,11)],[(2,8),(11,13)],[(2,13),(3,11)],[(2,13),(4,8)],[(2,13),(6,8)],[(3,6),(4,8)],[(3,8),(4,11)],[(3,8),(4,13)],[(3,8),(11,13)],
   [(3,11),(4,8)],[(3,13),(4,8)],[(4,8),(6,13)],[(4,11),(6,8)],[(1,3),(2,8),(4,11)],[(1,8),(2,13),(4,11)],[(1,8),(3,6),(4,11)]]⟩
def C15 : Tree :=
  br 1 (sk (sk (cs (lf 2 []) (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (sk (sk (cs (br
  8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (lf 39 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 27 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 37 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (cs
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [1,0,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 4 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [1,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 3 []) (sk
  (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 10 [])
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [4,5,4,3,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 22 []) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (cs (lf 9 []) (sk (sk (sk (sk (cs (lf 4 []) (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (cs (lf 10 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 40 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,5,4,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (cs (lf 5 []) (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (lf 41 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,2,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (fin (br 6 (sk (sk (sk (cs (br
  11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 0 [5,4,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 10 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,5,4,3,1,0,0])))))))))))))))))))))))))))))))))
  (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [3,2,2,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 11 []) (sk (cs (lf 12 []) (sk (cs (lf 13 []) (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 5 [])
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [5,2,4,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 [])
  (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (cs
  (lf 5 []) (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [3,2,2,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33
  []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,4,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (cs (lf 16 []) (sk (sk (sk (sk (sk
  (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (lf 14 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,1,2,1,0]) (fin (br 13
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 2 (sk (sk (sk (sk (cs (br 3 (sk (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf
  18 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 20 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 4 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk
  (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 17 []) (sk (sk (cs (lf 4 []) (sk (sk (fin (br 4 (sk (sk (sk (cs (lf 5 []) (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (lf 19 []) (sk
  (sk (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 20 []) (sk (sk (sk (sk (sk (fin
  (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))
  (sk (sk (cs (lf 18 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 22 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [1,5,4,3,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [6,2,1,0,1,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [3,2,1,0,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 [3,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,2,1,0,1,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (cs (lf
  21 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 22 []) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (cs (lf 25 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br
  4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 33 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [5,2,4,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 23 []) (fin (br 8 (sk (sk (sk (sk (cs (lf 24
  []) (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (sk (cs (br 11 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [5,0,4,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (br 11 (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 [6,3,2,1,1,0,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 1 [4,3,2,1,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 26 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 [2,3,2,1,1,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [2,3,2,1,1,0,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,3,2,1,1,0,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 27 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,0,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (cs (br 3 (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 29 []) (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [1,3,2,1,1,0,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 28 []) (sk (sk (fin
  (br 6 (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (cs (lf 30 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 29 [])
  (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,3,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [3,0,2,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 6 (sk (sk (sk (cs (br 8 (sk (sk (sk
  (sk (cs (lf 31 []) (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,3,2,1,1,0,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [5,4,4,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (lf 6 []) (sk (sk (sk (cs (br 11 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,1,0,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [4,2,1,0,1,0,0]))))))))))))))))))))))))))))))))) (cs (lf 38 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0]))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  1 [4,2,1,0,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [3,2,1,0,1,0,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 8 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (sk (sk (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,4,4,1,2,1,0]))))))))))))))))))))))))))))))))) (cs (lf 37 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 [1,2,1,0,1,0,0]))))))))))))))))) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [1,0,0,1,2,1,0]) (sk (sk (fin
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 32 []) (sk (cs (lf 33 []) (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 34 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [5,2,4,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (cs (br 3 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 35 []) (sk (cs (lf 36 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (fin (br 3 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [4,2,1,0,1,0,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [1,2,1,0,1,0,0])))))))))))))))))))))))))))))))))
  (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [3,2,2,3,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [3,2,2,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0]))))))))))))))))) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [3,0,2,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [1,0,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [1,0,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T15_sound : T15.Sound := tab_sound (c := C15) (by decide +kernel)

def T16 : Tab := ⟨7, [(3,5),(7,10),(9,12)],
  [[(0,2)],[(1,2)],[(1,11)],[(2,6)],[(4,6)],[(4,13)],[(6,8)],[(8,11)],[(0,6),(1,4)],[(0,6),(1,13)],[(0,6),(2,8)],[(0,6),(2,11)],[(0,8),(1,6)],[(0,8),(2,11)],
   [(0,8),(2,13)],[(0,11),(1,8)],[(0,11),(2,13)],[(0,13),(2,8)],[(1,4),(2,13)],[(1,6),(2,8)],[(1,6),(2,11)],[(1,8),(2,11)],[(1,8),(2,13)],[(1,8),(11,13)],
   [(1,13),(2,8)],[(1,13),(4,11)],[(2,8),(4,11)],[(2,8),(6,13)],[(4,8),(6,13)],[(0,8),(1,4),(6,13)]]⟩
def C16 : Tree :=
  br 0 (sk (sk (cs (lf 2 []) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (cs
  (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [2,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [2,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 5
  []) (sk (sk (sk (sk (cs (lf 23 []) (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,5,0,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 25 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,5,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 4 []) (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (cs (br 8 (sk (sk (cs (lf 29 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (fin (br 8 (sk (sk (cs (br 11
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [0,1,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 2 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0])))))))))))))))))
  (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [0,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (cs
  (lf 3 []) (sk (cs (lf 10 []) (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (lf 24 []) (fin (br 11
  (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf
  11 []) (fin (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (cs (lf 13 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 9 [])
  (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0
  [0,3,0,1,2,1,0]))))))))))))))))) (sk (cs (lf 7 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (cs (lf 3 []) (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (fin (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 31 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 14 []) (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (cs (lf 15 []) (sk
  (cs (lf 16 []) (fin (br 6 (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 [0,5,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,1,2,1,0])))))))))))))))))
  (sk (cs (lf 7 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,5,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 1 (sk (sk (cs (lf 3 []) (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 18 []) (fin (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (lf 26 []) (sk (sk (sk (sk (sk (fin (br 6
  (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,0,3,2,1,0]) (sk
  (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 29 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [4,1,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 18 []) (fin (br 8 (sk (sk (sk (sk (cs (br 6 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 30 []) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  0 [4,3,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (cs (lf
  6 []) (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [2,1,0,1,2,1,0]) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 1 (sk (sk (cs (lf 3 []) (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (sk (sk (cs (lf 22 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [4,3,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [4,3,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 2 (sk
  (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (lf 19 []) (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  8 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0]))))))))))))))))) (sk (sk (cs (br 8 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 2 (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (br 4 (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 29 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 6 []) (sk (sk
  (sk (sk (cs (lf 28 []) (sk (sk (fin (br 6 (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 29 []) (fin (br 1 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (cs (lf 26 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0])
  (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (br 4 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 0 [6,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (cs (lf 22 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,3,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (lf 7 []) (fin (br 8 (sk (cs (lf 23 []) (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk
  (sk (sk (sk (cs (lf 22 []) (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0])))))))))))))))))
  (fin (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,1,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 4 (sk
  (cs (lf 20 []) (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (br 6 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [6,3,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  24 []) (sk (sk (sk (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (fin (br 6 (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk
  (fin (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 24 []) (sk (sk (cs (lf 4 []) (sk (sk (fin (br 8 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 9 []) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 6 (sk (cs (br 8 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [6,5,0,3,2,1,0]) (fin (br
  13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,3,2,1,0]))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (cs (lf 9 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 0 [4,3,0,1,2,1,0]))))))))))))))))) (sk (cs (lf 7 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0
  [4,5,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 6 []) (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (cs (br 8 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [6,5,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [4,5,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 30 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0]))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (fin (br 4 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 0 [0,5,0,1,2,1,0]) (sk (sk (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (fin (br 8 (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 0 [2,5,0,1,2,1,0]))))))))))))))))) (sk (cs (lf 7 []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 25 []) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,5,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 0 [4,3,0,3,2,1,0]))))))))))))))))) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,5,0,3,2,1,0]) (fin
  (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,3,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (fin (br 1 (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  0 [2,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,1,0,1,2,1,0])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 27 []) (sk (sk (fin (br 11 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [2,3,0,3,2,1,0]))))))))))))))))))))))))))))))))) (fin (br 4 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 0 [0,3,0,1,2,1,0]))))))))))))))))) (sk (cs (lf 7
  []) (fin (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 [0,1,0,3,2,1,0]) (fin (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 0 [0,1,0,1,2,1,0]))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem T16_sound : T16.Sound := tab_sound (c := C16) (by decide +kernel)

def tabs : List Tab := [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16]
theorem tabs_sound : ∀ T ∈ tabs, T.Sound := by
  intro T hT
  simp only [tabs, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact T0_sound
  · exact T1_sound
  · exact T2_sound
  · exact T3_sound
  · exact T4_sound
  · exact T5_sound
  · exact T6_sound
  · exact T7_sound
  · exact T8_sound
  · exact T9_sound
  · exact T10_sound
  · exact T11_sound
  · exact T12_sound
  · exact T13_sound
  · exact T14_sound
  · exact T15_sound
  · exact T16_sound

end Pancake.FT.SC
