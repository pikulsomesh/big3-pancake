"""Writes lean/PancakeBounds/ShapeTabs.lean and ShapeLists.lean, the certificates for the shapes of ShapeList.lean.
Usage: python3 gen_shapes.py (needs g++; a few seconds). See SHAPES.md."""
import os, re, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "lean", "PancakeBounds")


def shapes():
    """the shapes as lines of numbers: name, k, blocks, letters above, stuck patterns"""
    text = open(os.path.join(LEAN, "ShapeList.lean")).read()
    for m in re.finditer(r"def (\w+) : Shape := ⟨(.*?)⟩\n", text, re.S):
        k, rest = m.group(2).split(",", 1)
        rest = rest.replace("(", "[").replace(")", "]").replace("true", "1").replace("false", "0")
        blk, up, stuck = eval("[" + rest + "]")
        out = [m.group(1), k, len(blk)]
        for b in blk:
            out += [len(b)] + b
        out.append(len(up))
        for q in up:
            out += q
        out.append(len(stuck))
        for p in stuck:
            out.append(len(p))
            for r in p:
                out += r
        yield " ".join(map(str, out))


def head(imp, title, note):
    return (f"import PancakeBounds.{imp}\n\n/-!\n# {title}\n\n{note}\n-/\n\nset_option maxRecDepth 100000\n\n"
            "namespace Pancake.FT.SC\nopen Tree\n\n")


with tempfile.TemporaryDirectory() as d:
    open(os.path.join(d, "shapes.txt"), "w").write("\n".join(shapes()) + "\n")
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", os.path.join(d, "gen"), os.path.join(HERE, "gen_shapes.cpp")], check=True)
    subprocess.run([os.path.join(d, "gen")], cwd=d, check=True)
    tabs = open(os.path.join(d, "ShapeTabs.body")).read()
    lists = open(os.path.join(d, "ShapeLists.body")).read()
open(os.path.join(LEAN, "ShapeTabs.lean"), "w").write(
    head("ShapeCheck", "Tables of forbidden joinings",
         "Written by a program (see SHAPES.md); every table is proved by the kernel with its certificate.")
    + tabs + "\nend Pancake.FT.SC\n")
open(os.path.join(LEAN, "ShapeLists.lean"), "w").write(
    head("ShapeTabs", "The 27 shapes are good",
         "Written by a program (see SHAPES.md). `P_x` are the plans and `C_x` is the certificate for the shape `x`.")
    + lists + "end Pancake.FT.SC\n")
