# The small lists in Lean

01 Jan 2027. This is one part of an attempt to get below 4n/3 flips for **every** stack. **It does not prove such a bound.** Other parts are not in Lean yet: the plan theorem with rows that are chosen late, and the count of the places.

## What is proved
A *shape* is a small set of blocks (2 to 13 letters in all), together with the letters that lie directly above the inner letters of the blocks (`Shape` in `lean/PancakeBounds/ShapeList.lean`). `Shape.Good S` says: take any state of the sort in which `S` lies, and in which none of the listed stuck patterns of `S` holds. Then there are rows of flips that make all blocks of `S`, one row after another.

`ShapeLists.lean` proves `Shape.Good` for the 27 shapes in `ShapeList.lean` (`pair_good`, `s0_good`, .., `ddc_good`). Nothing is assumed: the axioms are `propext`, `Classical.choice` and `Quot.sound`, there is no `native_decide`, and `leanchecker` accepts the files.

## How
| file | content |
|---|---|
| `ShapeList` | the statement and the 27 shapes |
| `ShapeTree` | *joinings*: which open ends lie on a common piece; decision trees through all joinings, `chk_sound` |
| `ShapeRow` | one row: tables of forbidden joinings (`tab_sound`), walking along pieces through other cuts (`walk_sound`), `rowOk_sound` |
| `ShapeReal` | a stack gives a joining (`jn_real`), a right order of the cuts gives a row that works (`works_arr`), later states (`path_iff`) |
| `ShapeCheck` | `good_of_cert`: a shape with an accepted certificate is good |
| `ShapeTabs`, `ShapeLists` | the tables and the certificates, checked by the kernel (about 75 and 95 seconds) |

The idea that makes the certificates small: whether a row of `n` cuts can be carried out depends only on how the `2n` ends at its cuts are joined, and it fails exactly if one of a few smallest forbidden joinings is present (1, 8, 48, 268 for n = 2, 3, 4, 5). Each table is proved once. For a shape one then only has to follow the cases until no forbidden joining is possible for some plan. That takes between 1 and 479 cases.

`python3 gen_shapes.py` (with `gen_shapes.cpp`) finds the certificates in a few seconds and writes the last two files. It need not be trusted.
