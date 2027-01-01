import OrderFiveSeven.Coset
import Lean.Elab.Term

/-! Reads large tables from a string.  `tab% "..."` is only a shorter way to write the term: the kernel sees the finished term and
checks it as usual. The string holds constructors in front of their arguments: `L` a leaf, `N` a node, `F` facts, `E` a word that is 1,
`C` an impossible table, `W` a table with two paths, `D` data for a finite group; the other parts are numbers in base 16. -/

namespace OrderFiveSeven.Read

open Lean Elab Term

/-- the constructor for a letter and the number of its arguments -/
def ctor : String → Option (Name × ℕ)
  | "L" => some (``OrderFive.Tr.leaf, 1)
  | "N" => some (``OrderFive.Tr.node, 2)
  | "F" => some (``OrderFive.Facts.mk, 6)
  | "D" => some (``OrderFive.Data.mk, 6)
  | "E" => some (``ED.mk, 3)
  | "C" => some (``CD.mk, 4)
  | "W" => some (``WD.mk, 5)
  | _ => none

def hex (s : String) : Option ℕ :=
  s.foldl (fun n c => n.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - 48)) else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 87)) else none) (some 0)

/-- reads the parts from the last to the first and keeps a stack of finished terms -/
def build (parts : Array String) : Except String Expr := do
  let mut st : List Expr := []
  for s in parts.reverse do
    match ctor s with
    | some (c, k) =>
      if st.length < k then throw "too few parts"
      st := mkAppN (mkConst c) (st.take k).toArray :: st.drop k
    | none =>
      match hex s with
      | some n => st := mkRawNatLit n :: st
      | none => throw s!"unknown part {s.take 20}"
  match st with
  | [e] => return e
  | _ => throw "too many parts"

elab "tab% " s:str : term => do
  match build ((s.getString.split Char.isWhitespace).toArray.map (·.toString) |>.filter (· ≠ "")) with
  | .ok e => return e
  | .error m => throwError m

end OrderFiveSeven.Read
