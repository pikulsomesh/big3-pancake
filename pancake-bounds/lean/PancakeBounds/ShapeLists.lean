import PancakeBounds.ShapeTabs

/-!
# The 27 shapes are good

Written by a program (see SHAPES.md). `P_x` are the plans and `C_x` is the certificate for the shape `x`.
-/

set_option maxRecDepth 100000

namespace Pancake.FT.SC
open Tree

def P_pair : List Plan := [⟨[1], [[1,2]], [0]⟩]
def C_pair : Tree :=
  lf 1 []
theorem pair_good : Shape.pair.Good := good_of_cert (Ts := tabs) (Ps := P_pair) (c := C_pair) tabs_sound (by decide +kernel)

def P_cpair : List Plan := [⟨[1,3], [[3,0,7,4]], [1]⟩]
def C_cpair : Tree :=
  br 1 (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))
theorem cpair_good : Shape.cpair.Good := good_of_cert (Ts := tabs) (Ps := P_cpair) (c := C_cpair) tabs_sound (by decide +kernel)

def P_s0 : List Plan := [⟨[2,4], [[3,4], [1,7,8]], [0,2]⟩,
  ⟨[1,2,4], [[1,2], [5,7,8]], [0,2]⟩,
  ⟨[2,4], [[1,7,8], [3,4]], [2,0]⟩,
  ⟨[1,2,4], [[5,7,8], [1,2]], [2,0]⟩]
def C_s0 : Tree :=
  br 5 (cs (br 7 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (br 1 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))
  (sk (fin (lf 1 []))))))))))))) (sk (cs (br 1 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (br 7 (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 3 []))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))) (sk (fin (lf 1 []))))))))))))) (sk (sk (sk (sk
  (sk (cs (br 9 (cs (br 7 (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))) (sk (sk (sk (sk (sk (fin
  (lf 3 []))))))))))))) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))) (sk (fin (br 1 (sk (sk (cs (lf 1 []) (sk (cs
  (lf 1 []) (sk (sk (sk (cs (br 7 (cs (br 9 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))) (sk (sk (sk (cs (lf 1
  []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))) (sk (fin (lf 1 []))))))))))))))))))))))))
theorem s0_good : Shape.s0.Good := good_of_cert (Ts := tabs) (Ps := P_s0) (c := C_s0) tabs_sound (by decide +kernel)

def P_s0c : List Plan := [⟨[1,2,4,6], [[1,2], [5,11,12,7,8]], [0,3]⟩,
  ⟨[2,4,6], [[3,4], [1,11,12,7,8]], [0,3]⟩,
  ⟨[1,2,4,6], [[5,11,12,7,8], [1,2]], [3,0]⟩,
  ⟨[2,4,6], [[1,11,12,7,8], [3,4]], [3,0]⟩]
def C_s0c : Tree :=
  br 1 (sk (sk (cs (br 5 (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf
  1 []))))))))))))))))) (sk (cs (br 7 (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 3 []))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))) (sk (sk (sk (cs (br 13 (sk (sk (cs (lf 1 []) (sk
  (cs (br 7 (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))) (sk (sk (sk (sk (sk (fin (br
  5 (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (br 13 (cs (br 2 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 7 []))))))))))))))))) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))) (sk (sk (sk (sk
  (sk (fin (lf 3 []))))))))))))))))))))))))))))))))
theorem s0c_good : Shape.s0c.Good := good_of_cert (Ts := tabs) (Ps := P_s0c) (c := C_s0c) tabs_sound (by decide +kernel)

def P_s1 : List Plan := [⟨[2,5,7], [[3,4], [9,10], [1,7,13,14]], [0,0,1]⟩,
  ⟨[1,2,5,7], [[1,2], [9,10], [5,7,13,14]], [0,0,1]⟩,
  ⟨[1,2,4,5,7], [[1,2], [5,7,8], [11,13,14]], [0,2,2]⟩,
  ⟨[1,2,4,5,7], [[1,2], [11,13,14], [5,7,8]], [0,2,2]⟩,
  ⟨[2,5,7], [[3,4], [1,7,13,14], [9,10]], [0,1,0]⟩,
  ⟨[2,4,5,7], [[3,4], [1,7,8], [11,13,14]], [0,2,2]⟩,
  ⟨[2,4,5,7], [[3,4], [11,13,14], [1,7,8]], [0,2,2]⟩,
  ⟨[1,2,5,7], [[1,2], [5,7,13,14], [9,10]], [0,1,0]⟩,
  ⟨[2,5,7], [[9,10], [3,4], [1,7,13,14]], [0,0,1]⟩]
def C_s1 : Tree :=
  br 0 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 13 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk
  (cs (br 1 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))) (sk
  (fin (lf 1 []))))))))))))))))))) (sk (cs (lf 1 []) (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 14 (sk (cs (br 13 (sk (sk (cs (lf 3 []) (sk (cs (br
  15 (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))) (sk (sk (sk (sk (sk
  (cs (lf 3 []) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))) (cs (lf 3 []) (sk (cs (lf 3 []) (cs (lf 3 []) (sk (cs (br 15 (sk (sk (sk
  (sk (cs (br 8 (sk (cs (lf 9 []) (cs (lf 9 []) (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))
  (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))) (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (cs
  (lf 1 []) (sk (sk (fin (lf 3 []))))))))))))))))))) (sk (cs (br 5 (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk
  (sk (sk (cs (br 11 (sk (sk (cs (lf 3 []) (sk (cs (br 15 (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 13 []))))))))))))))))))) (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))) (sk (fin (lf 1 [])))))))))))))))))))
  (cs (lf 1 []) (cs (br 7 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (br 11 (sk (sk (cs (lf 3 [])
  (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (lf 15 []) (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))) (sk (sk
  (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))) (sk (fin (lf 17 []))))))))))))))))))) (fin (lf 17 []))))))))))))))))))
theorem s1_good : Shape.s1.Good := good_of_cert (Ts := tabs) (Ps := P_s1) (c := C_s1) tabs_sound (by decide +kernel)

def P_s1c : List Plan := [⟨[2,5,7,9], [[3,4], [9,10], [1,7,17,18,13,14]], [0,0,4]⟩,
  ⟨[1,2,5,7,9], [[1,2], [9,10], [5,7,17,18,13,14]], [0,0,4]⟩,
  ⟨[1,2,4,5,7,9], [[1,2], [5,7,8], [11,17,18,13,14]], [0,2,3]⟩,
  ⟨[1,2,4,5,7,9], [[1,2], [11,17,18,13,14], [5,7,8]], [0,3,2]⟩,
  ⟨[2,5,7,9], [[3,4], [1,7,17,18,13,14], [9,10]], [0,4,0]⟩,
  ⟨[2,4,5,7,9], [[3,4], [1,7,8], [11,17,18,13,14]], [0,2,3]⟩,
  ⟨[2,4,5,7,9], [[3,4], [11,17,18,13,14], [1,7,8]], [0,3,2]⟩,
  ⟨[1,2,5,7,9], [[1,2], [5,7,17,18,13,14], [9,10]], [0,4,0]⟩]
def C_s1c : Tree :=
  br 0 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 13 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk
  (cs (br 1 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))) (sk (cs (lf 1 []) (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 14 (sk (cs (br 13 (sk (sk
  (cs (lf 3 []) (sk (cs (br 19 (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7
  []))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))) (cs (lf
  3 []) (sk (cs (lf 3 []) (cs (lf 3 []) (sk (cs (br 19 (sk (sk (sk (sk (cs (br 1 (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))) (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))) (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))))
  (sk (cs (br 5 (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (br 11 (sk (sk (cs (lf 3 []) (sk (cs
  (br 19 (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 [])))))))))))))))))))))))
  (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 1 [])))))))))))))))))))))))
  (cs (lf 1 []) (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (br 11 (sk
  (sk (cs (lf 3 []) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (lf 15 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  13 []))))))))))))))))))))))) (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))) (sk
  (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))) (fin (lf 1 []))))))))))))))))))))))
theorem s1c_good : Shape.s1c.Good := good_of_cert (Ts := tabs) (Ps := P_s1c) (c := C_s1c) tabs_sound (by decide +kernel)

def P_s1m : List Plan := [⟨[2,5], [[9,10], [1,7,3,4]], [0,1]⟩,
  ⟨[1,2,5], [[9,10], [1,2,6,4]], [0,1]⟩]
def C_s1m : Tree :=
  br 7 (cs (lf 1 []) (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (cs (br 11 (cs (lf 3 []) (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 1 []))))))))))))))) (sk (fin (br 11 (cs (lf 3 []) (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))))))
theorem s1m_good : Shape.s1m.Good := good_of_cert (Ts := tabs) (Ps := P_s1m) (c := C_s1m) tabs_sound (by decide +kernel)

def P_s1y : List Plan := [⟨[1,2,4,5], [[3,0,10], [5,7,8]], [2,2]⟩,
  ⟨[2,4,5], [[3,4], [9,6,0,10]], [0,1]⟩,
  ⟨[1,2,4,5], [[5,7,8], [3,0,10]], [2,2]⟩,
  ⟨[1,2,5], [[9,10], [3,0,6,4]], [0,1]⟩]
def C_s1y : Tree :=
  br 11 (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (fin (lf 1 []))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (sk (cs (lf 16 []) (sk
  (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))))))) (sk
  (fin (br 8 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 1 []) (sk (fin (lf 3 []))))))))))))))))))))))))))))) (sk (cs
  (br 5 (sk (sk (cs (br 8 (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 1 []) (sk (fin (lf 3 []))))))))))))))) (sk (sk (sk (sk (sk
  (cs (br 1 (sk (sk (cs (lf 0 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (fin
  (lf 5 []))))))))))))))))))))))))))))) (sk (sk (sk (fin (br 8 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 5 []) (sk (fin
  (lf 3 []))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 2 (sk (cs (lf 7 []) (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 12 []) (sk (fin (lf 5 []))))))))))))))) (cs (lf 14 []) (sk (sk (sk (sk (cs (lf 7 []) (sk (fin (lf 7 []))))))))))))))) (sk (sk (sk (fin (br
  2 (sk (cs (lf 7 []) (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 5 []) (sk (fin (lf 5 []))))))))))))))) (cs (br
  8 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (cs (lf 3 []) (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (lf 10 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf
  1 []))))))))))))))) (sk (fin (lf 3 []))))))))))))))) (sk (sk (cs (lf 7 []) (sk (cs (lf 7 []) (sk (fin (lf 7 []))))))))))))))))))))))))))))
theorem s1y_good : Shape.s1y.Good := good_of_cert (Ts := tabs) (Ps := P_s1y) (c := C_s1y) tabs_sound (by decide +kernel)

def P_s1t : List Plan := [⟨[1,3,5], [[5,6], [3,0,9,10]], [0,1]⟩,
  ⟨[3,5], [[5,6], [3,1,9,10]], [0,1]⟩]
def C_s1t : Tree :=
  br 7 (sk (sk (cs (lf 1 []) (sk (cs (br 1 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 3 []))))))))))))))) (sk (fin (lf 3 []))))))))))))))) (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (cs (lf 3 []) (sk
  (cs (lf 3 []) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))) (sk (fin (br 1 (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs
  (br 11 (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))) (sk (fin (lf 3 []))))))))))))))))))))))))))))
theorem s1t_good : Shape.s1t.Good := good_of_cert (Ts := tabs) (Ps := P_s1t) (c := C_s1t) tabs_sound (by decide +kernel)

def P_s1tc : List Plan := [⟨[3,5,7], [[5,6], [3,1,13,14,9,10]], [0,5]⟩,
  ⟨[1,3,5,7], [[5,6], [3,0,13,14,9,10]], [0,5]⟩]
def C_s1tc : Tree :=
  br 2 (sk (cs (lf 1 []) (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (cs (lf 3 []) (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk
  (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))) (fin (lf 1 []))))))))))))))))))
theorem s1tc_good : Shape.s1tc.Good := good_of_cert (Ts := tabs) (Ps := P_s1tc) (c := C_s1tc) tabs_sound (by decide +kernel)

def P_s1tz : List Plan := [⟨[1,3], [[3,0,7,4]], [1]⟩]
def C_s1tz : Tree :=
  br 1 (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))
theorem s1tz_good : Shape.s1tz.Good := good_of_cert (Ts := tabs) (Ps := P_s1tz) (c := C_s1tz) tabs_sound (by decide +kernel)

def P_s2 : List Plan := [⟨[2,5,8,10], [[3,4], [9,10], [15,16], [1,7,13,19,20]], [0,0,0,3]⟩,
  ⟨[1,2,5,8,10], [[1,2], [9,10], [15,16], [5,7,13,19,20]], [0,0,0,3]⟩]
def C_s2 : Tree :=
  br 0 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 19 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk
  (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (br 1 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (cs
  (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))))) (sk (fin (lf 1 []))))))))))))))))))))))))) (sk (cs (lf
  1 []) (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 13 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (lf
  1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 3 []) (sk (fin (lf 1 []))))))))))))))))))))))))) (sk (cs (lf 1 []) (cs (lf 1 []) (sk (cs (lf 1 [])
  (cs (lf 1 []) (sk (cs (lf 1 []) (cs (lf 1 []) (cs (lf 1 []) (fin (lf 1 []))))))))))))))))))))))))
theorem s2_good : Shape.s2.Good := good_of_cert (Ts := tabs) (Ps := P_s2) (c := C_s2) tabs_sound (by decide +kernel)

def P_s2c : List Plan := [⟨[2,5,8,10,12], [[3,4], [9,10], [15,16], [1,7,13,23,24,19,20]], [0,0,0,6]⟩,
  ⟨[1,2,5,8,10,12], [[1,2], [9,10], [15,16], [5,7,13,23,24,19,20]], [0,0,0,6]⟩]
def C_s2c : Tree :=
  br 0 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 19 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk
  (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (br 1 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (cs
  (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 1 [])))))))))))))))))))))))))))))
  (sk (cs (lf 1 []) (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 13 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk
  (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))))))) (sk (cs (lf 1 [])
  (cs (lf 1 []) (sk (cs (lf 1 []) (cs (lf 1 []) (sk (cs (lf 1 []) (cs (lf 1 []) (sk (sk (sk (sk (cs (lf 1 []) (fin (lf 1 []))))))))))))))))))))))))))))
theorem s2c_good : Shape.s2c.Good := good_of_cert (Ts := tabs) (Ps := P_s2c) (c := C_s2c) tabs_sound (by decide +kernel)

def P_s2m : List Plan := [⟨[2,5,8], [[15,16], [1,7,13,3,4], [9,10]], [0,3,0]⟩,
  ⟨[1,2,4,5,8], [[1,2,12,10], [5,7,8], [15,16]], [1,2,0]⟩,
  ⟨[1,2,4,5,7,8], [[5,7,8], [11,13,14], [1,2,16]], [2,2,2]⟩,
  ⟨[2,5,8], [[1,7,13,3,4], [9,10], [15,16]], [3,0,0]⟩,
  ⟨[1,2,4,5,8], [[15,16], [5,7,8], [1,2,12,10]], [0,2,1]⟩,
  ⟨[2,5,8], [[9,10], [15,16], [1,7,13,3,4]], [0,0,3]⟩,
  ⟨[1,2,5,8], [[15,16], [1,2,12,6,4], [9,10]], [0,3,0]⟩,
  ⟨[2,4,5,8], [[1,7,8], [5,2,12,10], [15,16]], [2,1,0]⟩,
  ⟨[2,4,5,7,8], [[1,7,8], [11,13,14], [5,2,16]], [2,2,2]⟩,
  ⟨[2,4,5,8], [[15,16], [1,7,8], [5,2,12,10]], [0,2,1]⟩,
  ⟨[1,2,5,8], [[15,16], [9,10], [1,2,12,6,4]], [0,0,3]⟩]
def C_s2m : Tree :=
  br 11 (cs (br 13 (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (br 8 (sk (cs (lf 1 []) (sk (sk (sk (sk (sk
  (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (lf
  1 []) (sk (fin (lf 1 []))))))))))))))))))))) (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs
  (lf 11 []) (sk (sk (sk (cs (lf 11 []) (sk (cs (lf 11 []) (sk (fin (lf 11 []))))))))))))))))))))) (sk (sk (sk (cs (br 13 (cs (br 17 (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (br 8 (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (br 5 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 15 []))))))))))))))))))))) (sk
  (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (lf 13 []) (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk
  (sk (cs (lf 19 []) (sk (sk (sk (fin (lf 19 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (cs (lf 21
  []) (sk (cs (lf 21 []) (sk (fin (lf 21 []))))))))))))))))))))) (sk (sk (sk (cs (br 4 (cs (lf 21 []) (cs (lf 21 []) (sk (sk (sk (sk (sk (cs (lf
  21 []) (sk (sk (cs (lf 21 []) (sk (sk (cs (lf 11 []) (cs (lf 21 []) (sk (cs (lf 21 []) (cs (br 7 (cs (lf 11 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (fin (lf 21 []))))))))))))))))))))) (fin (lf 21 []))))))))))))))))))))) (sk (sk
  (sk (sk (sk (cs (br 4 (cs (lf 21 []) (cs (lf 21 []) (sk (sk (sk (sk (sk (cs (lf 21 []) (cs (lf 21 []) (sk (cs (lf 21 []) (sk (sk (cs (lf 11
  []) (sk (sk (cs (lf 21 []) (cs (br 7 (cs (lf 11 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk
  (fin (lf 21 []))))))))))))))))))))) (fin (lf 21 []))))))))))))))))))))) (sk (cs (br 4 (cs (lf 21 []) (cs (lf 21 []) (sk (sk (sk (sk (sk (cs
  (lf 21 []) (cs (lf 21 []) (sk (cs (lf 21 []) (sk (sk (cs (lf 11 []) (cs (lf 21 []) (sk (sk (cs (br 7 (cs (lf 11 []) (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 21 []) (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 21 []))))))))))))))))))))) (fin (lf 21 []))))))))))))))))))))) (sk
  (fin (br 4 (cs (lf 21 []) (cs (lf 21 []) (sk (sk (sk (sk (sk (cs (lf 21 []) (cs (lf 21 []) (sk (cs (lf 21 []) (sk (sk (cs (lf 11 []) (cs (lf
  21 []) (sk (cs (lf 21 []) (cs (br 7 (cs (lf 11 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (cs (lf
  21 []) (sk (fin (lf 21 []))))))))))))))))))))) (fin (lf 21 []))))))))))))))))))))))))))))))))))))))))
theorem s2m_good : Shape.s2m.Good := good_of_cert (Ts := tabs) (Ps := P_s2m) (c := C_s2m) tabs_sound (by decide +kernel)

def P_s2f : List Plan := [⟨[1,2,5,8], [[1,2], [15,16], [5,7,13,11,8]], [0,0,3]⟩,
  ⟨[1,2,5,7,8], [[1,2], [9,10,16], [5,7,13,14]], [0,2,1]⟩,
  ⟨[1,2,5,7,8], [[1,2], [5,7,13,14], [9,10,16]], [0,1,2]⟩,
  ⟨[2,4,5,7,8], [[3,4], [1,7,8], [15,12,10,16]], [0,2,1]⟩,
  ⟨[2,5,7,8], [[3,4], [1,7,13,14], [9,10,16]], [0,1,2]⟩,
  ⟨[1,2,5,8], [[15,16], [5,7,13,11,8], [1,2]], [0,3,0]⟩,
  ⟨[2,5,7,8], [[3,4], [9,10,16], [1,7,13,14]], [0,2,1]⟩,
  ⟨[1,2,4,5,7,8], [[1,2], [5,7,8], [15,12,10,16]], [0,2,1]⟩,
  ⟨[2,5,8], [[15,16], [3,4], [1,7,13,11,8]], [0,0,3]⟩,
  ⟨[2,5,8], [[3,4], [1,7,13,11,8], [15,16]], [0,3,0]⟩,
  ⟨[1,2,4,5,7,8], [[5,7,8], [15,12,10,16], [1,2]], [2,1,0]⟩,
  ⟨[1,2,5,8], [[1,2], [5,7,13,11,8], [15,16]], [0,3,0]⟩,
  ⟨[2,4,5,7,8], [[1,7,8], [15,12,10,16], [3,4]], [2,1,0]⟩]
def C_s2f : Tree :=
  br 5 (cs (br 1 (sk (sk (cs (br 8 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 4 []) (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 11
  (sk (sk (sk (sk (cs (br 14 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (cs (lf 3 []) (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 []) (sk (sk (sk (fin (lf 7 [])))))))))))))))))))))
  (sk (fin (br 13 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 2 []) (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))))))))))))))))))))) (fin
  (lf 1 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 [])
  (sk (cs (br 17 (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk
  (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (sk (fin (lf 11 []))))))))))))))))))))) (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (fin (lf 9
  []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 8 (sk (sk (cs (lf 9 []) (sk (cs (lf 9 []) (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 13
  []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (cs (lf 15 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 15 []))))))))))))))))))))) (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (lf 1 []) (cs (br 11
  (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (fin (lf 13 []))))))))))))))))))))) (fin (lf 1
  []))))))))))))))))))))) (sk (cs (br 8 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (cs (br 17 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 1 []) (sk (sk (cs
  (br 7 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (fin (lf
  1 []))))))))))))))))))))) (sk (fin (br 8 (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (cs (br 17 (sk (sk (cs (lf 3 []) (sk (cs (lf 3 [])
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 1
  []) (sk (cs (lf 1 []) (cs (br 11 (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk
  (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))
  (sk (cs (br 14 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (cs (lf 3 []) (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 []) (sk (sk (sk (fin
  (lf 7 []))))))))))))))))))))) (sk (fin (br 13 (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk
  (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (fin (lf
  3 []))))))))))))))))))))))))))))))))))))))))) (fin (lf 1 []))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 17 (cs (br 8 (sk (cs (br 7
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3
  []) (sk (fin (lf 5 []))))))))))))))))))))) (sk (cs (lf 3 []) (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (cs (lf 3 []) (sk (sk (cs (br 14
  (sk (cs (lf 7 []) (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (lf 3 []) (sk (fin (lf 3 [])))))))))))))))))))))
  (sk (sk (sk (cs (lf 17 []) (sk (sk (cs (lf 5 []) (sk (cs (lf 17 []) (sk (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (cs (br 7 (cs (lf 17
  []) (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (lf 3 []) (sk (fin (lf
  3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (cs (br 11 (cs (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (br 14 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 2 []) (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (cs (br 13 (cs (br
  7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))
  (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (cs (br 1 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 0 []) (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (fin (br 13 (cs (lf 3 []) (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 7 (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (fin (lf 7 [])))))))))))))))))))))
  (sk (sk (sk (fin (lf 13 []))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 7 (cs (lf 17 []) (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (fin (br 7 (cs (lf 17 []) (sk (sk
  (sk (sk (sk (sk (sk (cs (br 14 (cs (lf 7 []) (cs (lf 7 []) (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (lf
  13 []) (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (cs (lf 17 []) (sk (fin (lf 17 [])))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 4 (cs (lf 5 []) (cs (br 13 (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk
  (cs (br 17 (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 0 (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (cs (lf 11 [])
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 11 []))))))))))))))))))))) (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (fin (lf 5 [])))))))))))))))))))))
  (cs (lf 5 []) (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 5 []) (sk (cs (lf 5 []) (cs (br 1 (sk (sk (cs (br 7 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 [])
  (sk (fin (lf 5 []))))))))))))))))))))) (sk (cs (lf 5 []) (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 13 (cs (lf 5 []) (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk
  (cs (br 13 (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk
  (fin (br 7 (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (fin (lf 5 []))))))))))))))))))))) (sk (cs (lf 5 []) (sk (fin (lf 5 [])))))))))))))))))))))))))))))))))))))))))
  (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 17 (cs (br 8 (sk (cs (br 13 (sk (sk (cs (lf 9 []) (sk (cs (lf 9 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (cs (lf 5 []) (sk (cs (lf 17 []) (sk (sk (cs (br 13 (sk (sk (sk (sk
  (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (cs (lf 17 [])
  (sk (sk (sk (sk (cs (lf 13 []) (sk (fin (lf 13 []))))))))))))))))))))) (sk (cs (br 7 (cs (lf 17 []) (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (cs
  (br 13 (cs (br 1 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk
  (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 17 []))))))))))))))))))))) (sk (cs (br 7 (cs (lf 17 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (cs (br 1 (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 21 [])))))))))))))))))))))
  (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (fin (lf 13 [])))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (cs (br 11 (cs (br 1 (sk (sk (cs (lf 13 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (fin (lf 13 []))))))))))))))))))))) (sk (cs (br 13 (cs (lf 3 []) (sk (sk (sk
  (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 13 (cs (br 7 (sk (sk (sk (sk (cs (lf 23 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 15 [])))))))))))))))))))))
  (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (fin (br 13 (cs (lf 3 [])
  (sk (cs (lf 13 []) (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 [])))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 7 (cs (lf 17 []) (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (cs (br 13 (cs (br 1 (sk (sk (sk (sk (cs
  (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 3 []))))))))))))))))))))) (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (br 11 (cs (br 1 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))
  (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (fin (lf 13 [])))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (fin (lf 17 []))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 17 (cs (br 8 (sk (cs (br
  7 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (cs (lf 17
  []) (sk (cs (lf 17 []) (sk (sk (cs (br 1 (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (br
  2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 25 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (cs (lf 17 []) (sk (sk (cs
  (lf 17 []) (sk (sk (sk (fin (lf 17 []))))))))))))))))))))) (sk (cs (br 7 (cs (lf 17 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk
  (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (fin
  (lf 17 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 11 (cs (br 1 (sk (sk (cs (lf 5 []) (sk (cs (br 13 (sk (sk (cs (lf 3 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 5 []))))))))))))))))))))) (sk (cs (br 13 (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (fin
  (lf 3 []))))))))))))))))))))) (sk (cs (br 13 (cs (br 1 (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 13 []))))))))))))))))))))) (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 [])))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 7 []) (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 7 (cs (lf 17 []) (sk (sk (sk (cs
  (lf 17 []) (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (fin (br 7 (cs (lf
  17 []) (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (cs (br 1 (sk (sk (cs (lf 3 []) (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br
  11 (sk (sk (cs (lf 13 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk
  (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (fin (lf 17 [])))))))))))))))))))))))))))))))))))))))))
  (sk (fin (br 17 (cs (br 8 (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (sk (sk (cs (lf
  9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (fin (lf 9 []))))))))))))))))))))) (sk (cs (lf 3 []) (sk (fin (lf 3 [])))))))))))))))))))))
  (cs (lf 17 []) (sk (cs (lf 3 []) (sk (sk (cs (br 14 (sk (cs (lf 7 []) (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  7 []) (sk (sk (cs (lf 3 []) (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (cs (lf 17 []) (sk (sk (cs (lf 17 []) (sk (cs (lf 17 []) (sk
  (fin (lf 17 []))))))))))))))))))))) (sk (cs (br 7 (cs (lf 17 []) (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (cs (br 14 (cs (lf 3 []) (cs (lf 7 [])
  (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (lf 3 []) (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk
  (sk (sk (cs (lf 17 []) (sk (sk (sk (fin (lf 17 []))))))))))))))))))))) (sk (cs (br 7 (cs (lf 17 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 1 (sk
  (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (lf 3 []) (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk
  (sk (sk (sk (cs (lf 17 []) (sk (cs (lf 17 []) (sk (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (cs (br 11 (cs (br 7 (sk (sk (sk (sk (cs (lf
  9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (br 14 (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 2 []) (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (fin (lf 9 []))))))))))))))))))))) (sk (cs (br 13 (cs (lf 3 []) (sk (sk
  (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (cs (lf 9 []) (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (cs (br 13 (cs (br 7 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (lf 3 []) (sk (fin (lf 3 []))))))))))))))))))))) (sk (cs (lf 13 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (fin (lf 9
  []))))))))))))))))))))) (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (cs (br 1 (sk
  (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (cs
  (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 0 []) (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (fin (br 13 (cs (lf 3 []) (sk
  (cs (lf 3 []) (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (cs (lf 9 []) (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 7 (cs (lf 17 []) (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 17 [])
  (sk (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (fin (br 7 (cs (lf 17 []) (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (cs (br 14 (cs (lf 3 [])
  (cs (lf 7 []) (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (cs (lf 3 []) (sk (fin (lf 3 [])))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (cs (lf 17 []) (sk (fin (lf 17 []))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem s2f_good : Shape.s2f.Good := good_of_cert (Ts := tabs) (Ps := P_s2f) (c := C_s2f) tabs_sound (by decide +kernel)

def P_s2t : List Plan := [⟨[1,2,3,6,8], [[11,12], [5,15,16], [3,0,8,6]], [0,2,1]⟩,
  ⟨[2,3,6,8], [[3,4], [11,12], [7,9,1,15,16]], [0,0,3]⟩,
  ⟨[1,3,5,6,8], [[5,6], [3,0,12], [11,8,15,16]], [0,2,1]⟩,
  ⟨[2,3,5,6,8], [[3,4], [7,9,10], [13,1,15,16]], [0,2,1]⟩,
  ⟨[3,5,6,8], [[5,6], [3,9,10], [13,1,15,16]], [0,2,1]⟩,
  ⟨[1,2,3,6,8], [[3,0,8,6], [11,12], [5,15,16]], [1,0,2]⟩,
  ⟨[1,3,5,6,8], [[5,6], [11,8,15,16], [3,0,12]], [0,1,2]⟩,
  ⟨[3,6,8], [[11,12], [5,6], [3,9,1,15,16]], [0,0,3]⟩,
  ⟨[1,3,6,8], [[11,12], [3,0,8,15,16], [5,6]], [0,3,0]⟩,
  ⟨[2,3,5,6,8], [[3,4], [13,1,15,16], [7,9,10]], [0,1,2]⟩,
  ⟨[1,2,3,6,8], [[11,12], [3,0,8,6], [5,15,16]], [0,1,2]⟩,
  ⟨[1,3,5,6,8], [[3,0,12], [5,6], [11,8,15,16]], [2,0,1]⟩,
  ⟨[1,3,6,8], [[5,6], [11,12], [3,0,8,15,16]], [0,0,3]⟩]
def C_s2t : Tree :=
  br 2 (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 5 []) (sk (cs (lf 7 []) (cs (br 7 (sk (sk (sk (sk (cs (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf
  5 []) (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 11 []))))))))))))))))))))) (sk (fin (lf 11 []))))))))))))))))))))) (sk (sk (sk
  (cs (lf 13 []) (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (cs (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  11 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))
  (sk (fin (br 15 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 9 []) (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (fin (lf 9 [])))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 [])))))))))))))))))))))
  (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk
  (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))
  (sk (fin (lf 9 []))))))))))))))))))))) (cs (lf 7 []) (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 9 [])
  (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (fin (lf 1 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 15 (sk (sk (sk (sk (cs
  (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 1 []))))))))))))))))))))) (sk (fin (lf 1 []))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs
  (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))) (sk (fin (lf 13 [])))))))))))))))))))))
  (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 13 []) (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))) (sk (fin (lf 3 [])))))))))))))))))))))))))))))))))))))))))
  (sk (sk (cs (lf 15 []) (sk (cs (lf 15 []) (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk
  (sk (cs (lf 3 []) (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (lf 17 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 17 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))
  (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk
  (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 5 []) (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 19 []) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (fin (br 15 (sk (sk (sk (sk (cs (lf 7 [])
  (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (cs
  (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (fin (lf 7 []))))))))))))))))))))) (sk
  (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (fin (lf 7 [])))))))))))))))))))))))))))))))))))))))))
  (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk
  (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk
  (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (lf 9
  []))))))))))))))))))))) (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (cs
  (lf 9 []) (sk (cs (br 10 (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (cs (br 4 (sk (sk
  (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 21 []))))))))))))))))))))) (sk (sk (sk (sk (fin (lf 23 []))))))))))))))))))))) (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin
  (lf 7 []))))))))))))))))))))) (sk (fin (br 1 (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (cs
  (br 17 (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (lf 5 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (fin (lf 9
  []))))))))))))))))))))))))))))))))))))))))) (sk (cs (lf 15 []) (cs (lf 15 []) (sk (cs (lf 9 []) (cs (lf 25 []) (sk (sk (cs (lf 9 []) (cs (br
  16 (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (cs (br
  13 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 21 [])))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (cs
  (br 10 (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (lf 5 []) (sk (sk (cs (lf 13 []) (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (fin (lf 21 []))))))))))))))))))))) (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk
  (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (cs (lf 9 []) (sk (cs (lf 9 []) (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk
  (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (cs (br 13 (sk (sk
  (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))
  (sk (cs (lf 15 []) (cs (lf 9 []) (sk (cs (lf 9 []) (cs (lf 15 []) (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))) (fin (lf 15 []))))))))))))))))))))
theorem s2t_good : Shape.s2t.Good := good_of_cert (Ts := tabs) (Ps := P_s2t) (c := C_s2t) tabs_sound (by decide +kernel)

def P_s2tc : List Plan := [⟨[1,2,3,6,8,10], [[11,12], [5,19,20,15,16], [3,0,8,6]], [0,3,1]⟩,
  ⟨[2,3,6,8,10], [[3,4], [11,12], [7,9,1,19,20,15,16]], [0,0,7]⟩,
  ⟨[1,3,5,6,8,10], [[5,6], [3,0,12], [11,8,19,20,15,16]], [0,2,4]⟩,
  ⟨[2,3,5,6,8,10], [[3,4], [7,9,10], [13,1,19,20,15,16]], [0,2,4]⟩,
  ⟨[3,5,6,8,10], [[5,6], [3,9,10], [13,1,19,20,15,16]], [0,2,4]⟩,
  ⟨[1,2,3,6,8,10], [[3,0,8,6], [5,19,20,15,16], [11,12]], [1,3,0]⟩,
  ⟨[1,3,5,6,8,10], [[5,6], [11,8,19,20,15,16], [3,0,12]], [0,4,2]⟩,
  ⟨[1,2,3,6,8,10], [[11,12], [3,0,8,6], [5,19,20,15,16]], [0,1,3]⟩,
  ⟨[1,3,6,8,10], [[5,6], [11,12], [3,0,8,19,20,15,16]], [0,0,8]⟩,
  ⟨[3,6,8,10], [[5,6], [11,12], [3,9,1,19,20,15,16]], [0,0,8]⟩,
  ⟨[2,3,5,6,8,10], [[3,4], [13,1,19,20,15,16], [7,9,10]], [0,4,2]⟩]
def C_s2tc : Tree :=
  br 1 (sk (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 5 []) (sk (cs (lf 7 []) (cs (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 11 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 11 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 21 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 11 []))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))) (sk (sk (sk
  (cs (br 15 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13
  (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 21 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 13 [])))))))))))))))))))))))))
  (sk (sk (sk (cs (br 21 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))))))) (cs (lf 7 []) (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (br 7 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))))))
  (sk (cs (br 7 (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (fin
  (lf 9 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [])
  (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 15 (sk (sk (sk (sk (cs (lf 9
  []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))))))))))))))))))))))))))) (sk
  (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [])
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))))))) (fin (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 [])
  (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13
  []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 7 (sk (sk (cs (br
  9 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (br 21 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk
  (cs (br 10 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))))))) (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (cs (lf 17 []) (sk (sk (sk (cs (br 21 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk
  (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (cs (lf 19 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 19 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 17 []))))))))))))))))))))))))) (sk (cs
  (br 9 (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (cs (br 7 (sk (sk (cs (br 15 (sk (sk (sk
  (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (br 10 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 15 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (cs (lf 17 []) (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 17 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 21 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 21 (sk
  (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))))))) (sk (cs (lf 17 []) (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (sk (sk (cs (br
  21 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9
  []))))))))))))))))))))))))) (sk (cs (lf 19 []) (sk (sk (sk (sk (sk (cs (lf 19 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 19 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 19 []))))))))))))))))))))))))) (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 19 []) (sk (cs (lf 19 []) (cs (br
  9 (sk (sk (sk (sk (sk (sk (cs (br 21 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 5 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 9 []))))))))))))))))))))))))) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 21 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))) (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (cs (br 15 (sk
  (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (sk (sk (cs
  (lf 5 []) (sk (cs (lf 5 []) (sk (sk (sk (cs (br 21 (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 [])))))))))))))))))))))))))))))))))))))))))))))))))
  (sk (cs (lf 19 []) (cs (lf 19 []) (sk (cs (lf 19 []) (cs (lf 17 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 10 (sk (sk (sk (sk (cs (lf 13 []) (sk
  (cs (lf 13 []) (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 15 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 [])))))))))))))))))))))))))
  (sk (cs (lf 13 []) (sk (sk (cs (lf 7 []) (cs (br 15 (sk (sk (sk (sk (cs (lf 15 []) (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))))))) (fin (lf 13 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 7 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 7 [])
  (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (cs
  (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin
  (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (cs (br 21 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk
  (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (cs (br 13 (sk (sk (sk
  (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 21 (sk (sk
  (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 15 []))))))))))))))))))))))))) (sk (sk (sk
  (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (cs (lf 7 [])
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 5 [])))))))))))))))))))))))))
  (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 15 []) (sk (sk
  (sk (sk (sk (cs (lf 15 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 15 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (cs (lf 19 []) (sk (sk (sk (sk (sk
  (cs (lf 19 []) (sk (cs (lf 19 []) (sk (sk (sk (cs (br 21 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (cs (br 15 (sk
  (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (cs
  (br 13 (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 [])))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (cs (lf 19 []) (sk (sk (sk (sk (sk (cs (lf 19 []) (sk (cs (lf
  19 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 19 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 19 []))))))))))))))))))))))))))))))))))))))))))))))))
theorem s2tc_good : Shape.s2tc.Good := good_of_cert (Ts := tabs) (Ps := P_s2tc) (c := C_s2tc) tabs_sound (by decide +kernel)

def P_s2tf : List Plan := [⟨[1,2,3,6], [[3,0,8,6], [5,13,10]], [1,2]⟩,
  ⟨[1,3,5,6], [[3,0,12,9,10], [5,6]], [3,0]⟩,
  ⟨[3,6], [[3,9,1,13,10], [5,6]], [3,0]⟩,
  ⟨[3,6], [[5,6], [3,9,1,13,10]], [0,3]⟩,
  ⟨[1,2,3,6], [[5,13,10], [3,0,8,6]], [2,1]⟩,
  ⟨[1,3,5,6], [[5,6], [3,0,12,9,10]], [0,3]⟩,
  ⟨[1,2,3,5,6], [[7,9,10], [3,0,12,4]], [2,1]⟩]
def C_s2tf : Tree :=
  br 7 (sk (sk (cs (br 4 (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (br 10 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (fin (br 10 (sk (sk (sk (sk (sk (sk (cs (lf 0 []) (sk (sk (sk (sk (sk (sk (cs (lf 18 []) (fin (lf 1 [])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (fin (lf 1 []))))))))))))))))) (sk (sk (sk (cs
  (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))) (sk (sk (cs (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (fin (lf 3 []))))))))))))))))) (fin (br 1 (sk (sk (sk (sk (sk (sk (cs (br 10 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk
  (sk (cs (lf 5 []) (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))))))))))))))))))))))))))) (sk (cs (br 1 (sk (sk
  (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (fin (br 10 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 9 (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (fin (lf 7 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk
  (sk (sk (sk (sk (cs (lf 16 []) (sk (sk (sk (sk (sk (sk (sk (fin (br 2 (sk (sk (sk (sk (sk (sk (cs (lf 10 []) (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 9 []))))))))))))))))))))))))))))))))) (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (cs
  (br 4 (sk (cs (lf 2 []) (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))) (sk (sk (sk (cs (lf 11 [])
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 11 []))))))))))))))))) (sk (sk (sk (fin (br 1 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (sk
  (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))) (sk (sk (sk (fin (br 10
  (sk (sk (sk (sk (cs (lf 11 []) (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 11 []))))))))))))))))))))))))))))))))) (sk (cs (br 9
  (sk (sk (cs (lf 7 []) (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))) (sk (cs (br 9 (sk (sk (cs (lf 7 [])
  (sk (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))) (sk
  (sk (sk (fin (lf 7 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (cs (lf 7 []) (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (cs
  (br 4 (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 8 []) (fin (lf 9 []))))))))))))))))) (sk (sk (sk (cs (br
  2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk
  (sk (cs (lf 12 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))) (fin (lf 13 []))))))))))))))))) (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))))))))))))))))))))))))))
theorem s2tf_good : Shape.s2tf.Good := good_of_cert (Ts := tabs) (Ps := P_s2tf) (c := C_s2tf) tabs_sound (by decide +kernel)

def P_s2s : List Plan := [⟨[3,6,8], [[5,6], [11,12], [3,1,9,15,16]], [0,0,3]⟩,
  ⟨[2,3,6,8], [[3,4], [11,12], [7,1,9,15,16]], [0,0,3]⟩,
  ⟨[3,5,6,8], [[5,6], [13,15,16], [3,1,9,10]], [0,2,1]⟩,
  ⟨[2,3,6,8], [[3,4], [7,1,9,15,16], [11,12]], [0,3,0]⟩,
  ⟨[3,5,6,8], [[3,1,9,10], [5,6], [13,15,16]], [1,0,2]⟩,
  ⟨[1,3,5,6,8], [[5,6], [3,0,9,10], [13,15,16]], [0,1,2]⟩,
  ⟨[1,3,6,8], [[5,6], [11,12], [3,0,9,15,16]], [0,0,3]⟩,
  ⟨[3,6,8], [[5,6], [3,1,9,15,16], [11,12]], [0,3,0]⟩,
  ⟨[3,5,6,8], [[5,6], [3,1,9,10], [13,15,16]], [0,1,2]⟩,
  ⟨[3,6,8], [[11,12], [5,6], [3,1,9,15,16]], [0,0,3]⟩]
def C_s2s : Tree :=
  br 15 (sk (sk (cs (br 9 (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (br 6 (sk (cs (lf 3
  []) (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (cs (br 10 (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (cs (lf 5 []) (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 9 []) (sk (sk (sk (sk (sk
  (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (cs (br 7 (sk (sk (sk (sk
  (cs (lf 11 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 11 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 9 [])))))))))))))))))))))
  (fin (lf 3 []))))))))))))))))))))) (sk (fin (lf 1 []))))))))))))))))))))) (sk (cs (br 6 (sk (cs (lf 3 []) (cs (lf 3 []) (sk (sk (sk (sk (sk
  (sk (cs (lf 3 []) (cs (lf 3 []) (sk (cs (lf 3 []) (cs (br 2 (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 1 []) (sk (cs
  (lf 1 []) (sk (sk (sk (cs (lf 1 []) (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (fin
  (lf 1 []))))))))))))))))))))) (fin (lf 1 []))))))))))))))))))))) (sk (sk (cs (lf 1 []) (cs (br 1 (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk (fin (lf 1 []))))))))))))))))))))) (fin (lf 3 []))))))))))))))))))))) (sk (cs (br
  16 (sk (cs (lf 1 []) (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (cs (lf 13 []) (sk (cs (lf 3 []) (cs (lf 1 []) (sk (cs (lf 1 []) (cs (lf 3 [])
  (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 6 (sk (cs (lf 3 []) (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk
  (sk (cs (lf 3 []) (cs (lf 3 []) (sk (sk (cs (br 2 (sk (cs (lf 13 []) (sk (sk (cs (lf 13 []) (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 13 []) (sk
  (sk (sk (sk (sk (cs (lf 13 []) (cs (lf 5 []) (fin (lf 13 []))))))))))))))))))))) (sk (sk (cs (lf 13 []) (cs (br 7 (sk (sk (cs (lf 1 []) (sk
  (cs (lf 13 []) (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (fin (lf 3 [])))))))))))))))))))))
  (sk (sk (sk (cs (br 2 (sk (cs (lf 1 []) (sk (sk (cs (lf 13 []) (sk (cs (lf 13 []) (cs (lf 13 []) (sk (sk (cs (lf 13 []) (sk (cs (lf 13 []) (cs
  (br 10 (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 15 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (fin (lf 15 [])))))))))))))))))))))
  (sk (sk (cs (lf 5 []) (sk (cs (lf 5 []) (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (sk
  (fin (lf 5 []))))))))))))))))))))) (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (cs (lf 17 []) (sk (sk (sk (sk (sk
  (fin (lf 11 []))))))))))))))))))))) (sk (sk (cs (lf 11 []) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (cs (lf 13 [])
  (fin (lf 13 []))))))))))))))))))))) (sk (fin (br 6 (sk (cs (lf 3 []) (cs (lf 13 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 3 []) (cs (lf
  3 []) (sk (cs (lf 3 []) (cs (br 2 (sk (cs (lf 13 []) (sk (sk (cs (lf 13 []) (sk (sk (cs (lf 19 []) (sk (sk (cs (lf 13 []) (sk (cs (lf 13 [])
  (sk (sk (sk (cs (lf 13 []) (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (lf 13 []) (sk (sk (sk (cs (lf 19 []) (sk
  (fin (lf 13 []))))))))))))))))))))) (fin (lf 13 []))))))))))))))))))))) (sk (sk (cs (lf 13 []) (cs (br 7 (sk (sk (cs (lf 19 []) (sk (cs (lf
  13 []) (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (fin (lf 13 []))))))))))))))))))))) (fin (lf 3 []))))))))))))))))))))))))))))))))))))))))
theorem s2s_good : Shape.s2s.Good := good_of_cert (Ts := tabs) (Ps := P_s2s) (c := C_s2s) tabs_sound (by decide +kernel)

def P_s2sc : List Plan := [⟨[3,6,8,10], [[5,6], [11,12], [3,1,9,19,20,15,16]], [0,0,9]⟩,
  ⟨[2,3,6,8,10], [[3,4], [11,12], [7,1,9,19,20,15,16]], [0,0,10]⟩,
  ⟨[3,5,6,8,10], [[5,6], [13,19,20,15,16], [3,1,9,10]], [0,3,1]⟩,
  ⟨[1,3,5,6,8,10], [[5,6], [3,0,9,10], [13,19,20,15,16]], [0,1,3]⟩,
  ⟨[1,2,3,6,8,10], [[11,12], [3,0,6], [5,9,19,20,15,16]], [0,2,4]⟩,
  ⟨[2,3,5,6,8,10], [[3,4], [7,1,9,10], [13,19,20,15,16]], [0,1,3]⟩,
  ⟨[1,3,6,8,10], [[5,6], [11,12], [3,0,9,19,20,15,16]], [0,0,9]⟩,
  ⟨[3,5,6,8,10], [[5,6], [3,1,9,10], [13,19,20,15,16]], [0,1,3]⟩]
def C_s2sc : Tree :=
  br 15 (sk (sk (cs (br 9 (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (br 6 (sk (cs (lf 3
  []) (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 3 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (cs (br 21 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (cs (lf 5 [])
  (sk (cs (lf 9 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 11 []) (fin (lf 9 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (br
  7 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 [])))))))))))))))))))))))))
  (fin (lf 3 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (sk (cs (br 6 (sk (cs (lf 3 []) (cs (lf 3
  []) (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (cs (lf 3 []) (sk (cs (lf 3 []) (cs (br 2 (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk
  (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 [])
  (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (fin (lf 1 []))))))))))))))))))))))))) (sk (sk
  (cs (lf 1 []) (sk (sk (sk (sk (cs (br 1 (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk
  (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (fin (lf 3 []))))))))))))))))))))))))) (sk (cs (br 16 (sk (cs (lf 1 []) (cs (lf 1 [])
  (sk (cs (lf 1 []) (sk (sk (cs (lf 13 []) (sk (cs (lf 3 []) (cs (lf 3 []) (sk (cs (lf 3 []) (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 3 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 6 (sk (cs (lf 3 []) (cs (lf 3 []) (sk (cs (lf 3 []) (sk (sk (sk (sk (cs (lf 3
  []) (cs (lf 3 []) (sk (sk (cs (br 2 (sk (cs (lf 13 []) (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk
  (cs (lf 1 []) (sk (sk (sk (sk (cs (lf 5 []) (fin (lf 1 []))))))))))))))))))))))))) (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (br 1 (sk (sk (cs
  (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (fin (lf 1 [])))))))))))))))))))))))))
  (fin (lf 3 []))))))))))))))))))))))))) (sk (sk (sk (cs (br 2 (sk (cs (lf 1 []) (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (cs (lf 13 []) (sk (sk
  (cs (lf 1 []) (sk (cs (lf 1 []) (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 9 []) (cs (br 12 (sk (cs (lf 15 []) (sk (sk (sk (sk (cs (lf 7 [])
  (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (lf 7 []))))))))))))))))))))))))) (sk (cs (lf 9 []) (cs
  (lf 9 []) (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (cs (lf 9 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))))))) (fin (lf 9 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk
  (cs (lf 1 []) (fin (lf 1 []))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 6 (sk (cs (lf 3 []) (cs (lf 1 []) (sk (cs (lf 3 []) (sk (sk
  (sk (sk (cs (lf 3 []) (cs (lf 3 []) (sk (cs (lf 3 []) (cs (br 2 (sk (cs (lf 13 []) (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 1 []) (sk (sk (cs (lf
  1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs (lf 1 [])
  (sk (sk (sk (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (fin (lf 1 []))))))))))))))))))))))))) (sk (sk
  (cs (lf 1 []) (sk (sk (sk (sk (cs (br 1 (sk (sk (cs (lf 13 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (cs (lf
  1 []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))) (fin (lf 3 []))))))))))))))))))))))))))))))))))))))))))))))))
theorem s2sc_good : Shape.s2sc.Good := good_of_cert (Ts := tabs) (Ps := P_s2sc) (c := C_s2sc) tabs_sound (by decide +kernel)

def P_s2sm : List Plan := [⟨[1,3,5,6], [[3,0,9,10], [7,4,12]], [1,2]⟩,
  ⟨[3,5,6], [[7,4,12], [3,1,9,10]], [2,1]⟩,
  ⟨[3,6], [[11,12], [3,1,9,5,6]], [0,3]⟩,
  ⟨[3,6], [[3,1,9,5,6], [11,12]], [3,0]⟩]
def C_s2sm : Tree :=
  br 2 (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (br 10 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (cs (br 7 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))) (fin (lf 3 []))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk
  (fin (lf 5 []))))))))))))))))) (sk (sk (sk (sk (cs (lf 5 []) (cs (br 13 (sk (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))) (sk (fin (lf 1 [])))))))))))))))))
  (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (fin (lf 5 []))))))))))))))))) (sk (sk (cs (lf 5 []) (sk (cs (lf 5 []) (cs (br 1 (sk (sk (sk (sk (sk (sk
  (cs (br 10 (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 7 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [])))))))))))))))))
  (sk (sk (cs (lf 1 []) (sk (fin (lf 3 []))))))))))))))))) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (fin (lf 5 []))))))))))))))))) (fin (lf 5 []))))))))))))))))
theorem s2sm_good : Shape.s2sm.Good := good_of_cert (Ts := tabs) (Ps := P_s2sm) (c := C_s2sm) tabs_sound (by decide +kernel)

def P_s2tt : List Plan := [⟨[1,3,4,6], [[5,6], [3,0,9,11,12]], [0,3]⟩,
  ⟨[4,6], [[3,1,9,6], [5,11,12]], [1,2]⟩,
  ⟨[1,4,6], [[3,0,9,6], [5,11,12]], [1,2]⟩,
  ⟨[2,4,6], [[3,4], [7,8,0,11,12]], [0,3]⟩,
  ⟨[2,3,4,6], [[3,4], [7,1,9,11,12]], [0,3]⟩,
  ⟨[1,2,4,6], [[5,9,6], [3,0,11,12]], [2,1]⟩]
def C_s2tt : Tree :=
  br 1 (sk (sk (cs (br 11 (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk
  (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))) (fin (lf 3 [])))))))))))))))))
  (sk (fin (lf 1 []))))))))))))))))) (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (cs (br 11 (sk (sk (cs (lf 1 []) (sk (cs (br 9 (sk (sk (sk
  (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 9 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 13 (sk (sk (cs (lf 3 []) (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 []))))))))))))))))))))))))))))))))) (sk (fin (br 9 (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (cs
  (br 2 (sk (sk (sk (sk (cs (lf 1 []) (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (lf 11 []) (sk (sk (fin (lf 1 []))))))))))))))))) (sk (fin (lf 1 []))))))))))))))))))))))))))))))))
theorem s2tt_good : Shape.s2tt.Good := good_of_cert (Ts := tabs) (Ps := P_s2tt) (c := C_s2tt) tabs_sound (by decide +kernel)

def P_s2ttc : List Plan := [⟨[2,4,6,8], [[3,4], [7,8,0,15,16,11,12]], [0,11]⟩,
  ⟨[1,3,4,6,8], [[5,6], [3,0,9,15,16,11,12]], [0,12]⟩,
  ⟨[1,4,6,8], [[5,15,16,11,12], [3,0,9,6]], [3,1]⟩,
  ⟨[4,6,8], [[3,1,9,6], [5,15,16,11,12]], [1,3]⟩,
  ⟨[1,4,6,8], [[3,0,9,6], [5,15,16,11,12]], [1,3]⟩,
  ⟨[2,3,4,6,8], [[3,4], [7,1,9,15,16,11,12]], [0,13]⟩]
def C_s2ttc : Tree :=
  br 6 (sk (cs (lf 1 []) (cs (lf 3 []) (sk (cs (br 1 (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk
  (fin (lf 1 []))))))))))))))))))))) (sk (sk (sk (sk (cs (br 1 (sk (sk (cs (br 11 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 7 [])))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (sk
  (sk (fin (lf 9 []))))))))))))))))))))) (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (br 11 (sk (sk (cs (br 9 (sk (sk (sk (sk (cs (lf 3 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (fin (br 1 (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 11 []) (sk (sk (sk
  (sk (sk (fin (lf 1 []))))))))))))))))))))))))))))))))))))))))
theorem s2ttc_good : Shape.s2ttc.Good := good_of_cert (Ts := tabs) (Ps := P_s2ttc) (c := C_s2ttc) tabs_sound (by decide +kernel)

def P_s0x : List Plan := [⟨[1,4,6], [[7,8,11,12], [3,0,4]], [1,2]⟩,
  ⟨[1,2,4,6], [[3,0,11,12], [5,9,6]], [1,2]⟩,
  ⟨[1,4,6], [[3,0,4], [7,8,11,12]], [2,1]⟩,
  ⟨[1,2,4,6], [[5,9,6], [3,0,11,12]], [2,1]⟩,
  ⟨[4,6], [[5,1,9,6], [3,11,12]], [1,2]⟩]
def C_s0x : Tree :=
  br 11 (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (cs (br 9 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))) (fin (lf 1 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk
  (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 5 []))))))))))))))))))))))))))))))))) (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk
  (sk (sk (fin (lf 1 []))))))))))))))))) (sk (fin (lf 5 []))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (cs (br 1 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))))))
  (sk (fin (lf 1 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 12 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (br 1 (sk (sk (cs (lf 10 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))))))))))) (sk (fin (br 1
  (sk (sk (cs (br 13 (sk (sk (sk (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (br 13 (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))) (sk (fin (lf 7 [])))))))))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 0 []) (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))) (fin (lf 5 []))))))))))))))))) (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs
  (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [])))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (sk (sk (sk (sk (sk (fin (lf
  3 []))))))))))))))))) (sk (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))))))))))))) (sk (fin
  (br 1 (sk (sk (cs (lf 7 []) (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (br 13 (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))) (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (fin (lf 7 [])))))))))))))))))
  (sk (fin (br 9 (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (cs (lf 5 []) (sk (cs (lf 7 [])
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))) (sk (fin (lf 7 []))))))))))))))))))))))))))))))))))))))))))))))))
theorem s0x_good : Shape.s0x.Good := good_of_cert (Ts := tabs) (Ps := P_s0x) (c := C_s0x) tabs_sound (by decide +kernel)

def P_s0xc : List Plan := [⟨[1,4,6,8], [[7,8,15,16,11,12], [3,0,4]], [4,2]⟩,
  ⟨[1,2,4,6,8], [[3,0,15,16,11,12], [5,9,6]], [4,2]⟩,
  ⟨[1,4,6,8], [[3,0,4], [7,8,15,16,11,12]], [2,5]⟩,
  ⟨[1,2,4,6,8], [[5,9,6], [3,0,15,16,11,12]], [2,5]⟩]
def C_s0xc : Tree :=
  br 11 (sk (sk (cs (br 1 (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (br 9 (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (fin (lf 1 []))))))))))))))))))))) (sk
  (sk (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 14 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 9 (sk (sk (sk
  (sk (sk (sk (cs (lf 6 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk
  (sk (fin (br 9 (sk (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (cs (lf 4 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf
  3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 9 (sk (sk (sk (sk
  (cs (br 1 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (sk
  (sk (cs (lf 12 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (cs (lf 10 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 1 (sk (sk (cs (br 17 (sk (sk (sk
  (sk (cs (lf 8 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (cs (br 17 (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk
  (sk (sk (fin (lf 7 []))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 1 (sk (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 0 [])
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1
  []))))))))))))))))))))) (fin (lf 5 []))))))))))))))))))))) (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (br 2 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [])))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (br 4 (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (cs (lf 1 []) (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 3 []))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 2 (sk (cs (lf 7 []) (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk
  (cs (lf 5 []) (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))) (sk (cs (br 17 (sk (sk (sk (sk (cs (br
  9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))) (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (cs (lf 3 []) (sk (cs (lf 5 [])
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (cs (br 1 (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (sk (sk (sk (sk (cs (lf 5 []) (sk (sk
  (cs (lf 1 []) (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))) (fin (lf 7 []))))))))))))))))))))))))))))))))))))))))
theorem s0xc_good : Shape.s0xc.Good := good_of_cert (Ts := tabs) (Ps := P_s0xc) (c := C_s0xc) tabs_sound (by decide +kernel)

def P_dd : List Plan := [⟨[1,4,7,9], [[13,14], [7,8,11,17,18], [3,0,4]], [0,3,2]⟩,
  ⟨[1,2,4,7,9], [[3,0,11,17,18], [5,9,6], [13,14]], [3,2,0]⟩,
  ⟨[1,2,4,7,9], [[13,14], [3,0,11,17,18], [5,9,6]], [0,3,2]⟩,
  ⟨[1,4,7,9], [[13,14], [3,0,4], [7,8,11,17,18]], [0,2,3]⟩,
  ⟨[1,4,7,9], [[3,0,4], [7,8,11,17,18], [13,14]], [2,3,0]⟩]
def C_dd : Tree :=
  br 17 (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (cs (br 19 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))) (sk (fin (lf 1 [])))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (cs (lf 3 []) (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 5 [])))))))))))))))))))))))
  (fin (lf 3 []))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 19 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))) (sk (fin (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (cs (br 19 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 [])))))))))))))))))))))))
  (sk (fin (lf 7 []))))))))))))))))))))))))))))))))))))))))))))) (sk (sk (sk (cs (br 9 (sk (sk (sk (sk (sk (sk (cs (br 19 (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (br 15 (sk (sk (sk (sk (cs (lf 7 [])
  (sk (cs (lf 1 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))))))))))))))))))))))) (sk (fin (br
  9 (sk (sk (sk (sk (sk (sk (cs (br 19 (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs
  (lf 2 []) (sk (fin (lf 5 []))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 0 []) (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 []))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 19 (sk (sk
  (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))) (sk (fin (lf 7 [])))))))))))))))))))))))
  (sk (sk (sk (cs (br 19 (sk (sk (sk (sk (sk (sk (cs (lf 3 []) (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (fin (lf 7 [])))))))))))))))))))))))
  (sk (fin (lf 9 []))))))))))))))))))))))))))))))))))))))))))))
theorem dd_good : Shape.dd.Good := good_of_cert (Ts := tabs) (Ps := P_dd) (c := C_dd) tabs_sound (by decide +kernel)

def P_ddc : List Plan := [⟨[1,2,4,7,9,11], [[3,0,11,21,22,17,18], [5,9,6], [13,14]], [14,2,0]⟩,
  ⟨[1,2,4,7,9,11], [[13,14], [3,0,11,21,22,17,18], [5,9,6]], [0,15,2]⟩,
  ⟨[1,4,7,9,11], [[13,14], [7,8,11,21,22,17,18], [3,0,4]], [0,16,2]⟩,
  ⟨[1,4,7,9,11], [[13,14], [3,0,4], [7,8,11,21,22,17,18]], [0,2,9]⟩,
  ⟨[1,4,7,9,11], [[3,0,4], [7,8,11,21,22,17,18], [13,14]], [2,12,0]⟩]
def C_ddc : Tree :=
  br 9 (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (cs (br 14 (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 1 []) (sk (sk (sk (sk (cs (lf 0 []) (fin (lf 1 []))))))))))))))))))))))))))) (sk (sk
  (cs (lf 1 []) (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (lf 2 []) (sk (sk (sk (sk
  (sk (fin (lf 3 []))))))))))))))))))))))))))) (fin (lf 1 []))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk
  (sk (sk (cs (br 23 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 3 [])))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 23 (sk (sk (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (fin (lf 5 []))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))))) (sk (sk (sk (cs (br
  23 (sk (sk (sk (sk (sk (sk (cs (br 17 (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 4 (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 1 []))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin
  (lf 1 []))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 [])))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (br 17 (sk (sk (sk (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk
  (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (cs (br 6 (sk (sk (sk (sk (cs (lf 7 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk
  (sk (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))))) (sk (sk (sk (sk (sk (fin (lf 7 []))))))))))))))))))))))))))) (sk (sk (sk (cs
  (br 15 (sk (sk (sk (sk (cs (lf 7 []) (sk (cs (lf 5 []) (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (sk (fin (lf 7 [])))))))))))))))))))))))))))
  (sk (sk (sk (sk (sk (fin (lf 9 []))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ddc_good : Shape.ddc.Good := good_of_cert (Ts := tabs) (Ps := P_ddc) (c := C_ddc) tabs_sound (by decide +kernel)

end Pancake.FT.SC
