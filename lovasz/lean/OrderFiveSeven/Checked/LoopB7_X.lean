import OrderFiveSeven.Chunks

/-! Certificates for the closed walk with the letters `bc`, 7 times. Written by `certificates/loop.py`. -/

set_option maxRecDepth 100000

namespace OrderFiveSeven

/-- the exceptions -/
def loopB7_X : List (List ℕ) := [[0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0],
  [0, 1, 1, 2, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0],
  [0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0],
  [0, 1, 1, 2, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0]]

end OrderFiveSeven
