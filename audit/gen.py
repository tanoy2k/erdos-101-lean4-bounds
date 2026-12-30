"""Writes AxiomsAudit.lean: one `#print axioms` line per theorem declared in FourPointLines/*.lean."""
import re, pathlib
root = pathlib.Path(__file__).resolve().parent.parent
names = []
for f in ["Counting", "Obstructions", "Incidence", "Constructions", "ExactValues"]:
    ns = []
    for line in (root / "FourPointLines" / f"{f}.lean").read_text().splitlines():
        if m := re.match(r"namespace (\S+)", line): ns.append(m[1])
        elif re.match(r"end \S+", line): ns.pop()
        elif m := re.match(r"(?:@\[\w+\] )?theorem (\S+)", line): names.append(".".join(ns + [m[1]]))
(root / "audit" / "AxiomsAudit.lean").write_text(
    "import FourPointLines\n\n" + "".join(f"#print axioms {n}\n" for n in names))
print(len(names), "theorems")
