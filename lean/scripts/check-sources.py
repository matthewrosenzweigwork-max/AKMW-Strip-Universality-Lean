#!/usr/bin/env python3
"""Quick checks of the text of the sources, without a build. Exit status 0 if everything passes.
They do not replace the build, check-axioms.py and `lake comparator`, which check the proofs.

1. Every Lean file is a module of at most 10,000 lines. Outside the Challenges there is no `sorry`,
   axiom, `native_decide` or option that weakens the kernel.
2. Every Challenge has at most 1,000 lines and 100 KiB, imports only Mathlib and Tau Ceti, and its
   unproved theorems are exactly the theorem names in comparator.json.
3. A Solution contains the definitions and statements of its Challenge, word for word. Besides them it
   has only the theorems `lib_eq`, and every theorem of the Challenge is proved from the library theorem
   that scripts/theorems.json lists for it.
4. scripts/theorems.json lists the 89 theorems of AKMW/Frozen and the further theorems of the
   Challenges, each once, and the files of paper/ have the recorded hashes.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
TOKEN = re.compile(r'/-.*?-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
FORBIDDEN = re.compile(r"(?<![\w.])(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|csimp|opaque|"
                       r"skipKernelTC|bv_decide|reduceBool|ofReduceBool|run_cmd|run_tac|macro|macro_rules|elab|elab_rules|"
                       r"initialize)(?![\w'])")
OPTIONS = re.compile(r"set_option (\S+)")
START = re.compile(r"^(?=(?:open Classical in\s+)?(?:theorem|def|structure|abbrev) |namespace |end\b)", re.M)
errors = []


def strip(text):
    """the text without comments; strings are kept"""
    return TOKEN.sub(lambda m: m.group() if m.group()[0] == '"' else " ", text)


def fail(message):
    errors.append(message)


def declarations(text):
    """ordered list of (full name, kind, text without comments), and what comes before the first one"""
    chunks = START.split(re.sub(r"^open Classical in\s+", "open Classical in ", strip(text), flags=re.M))
    out, spaces = [], []
    for chunk in chunks[1:]:
        if chunk.startswith("namespace "):
            spaces.append(chunk.split()[1])
        elif chunk.startswith("end"):
            if spaces:
                spaces.pop()
        else:
            kind, name = re.match(r"(?:open Classical in\s+)?(theorem|def|structure|abbrev) ([^\s:({\[]+)", chunk).groups()
            out.append((".".join(spaces + [name]), kind, " ".join(chunk.split())))
    return out, " ".join(chunks[0].split())


def statement(kind, body):
    """a theorem without its proof; anything else entire"""
    if kind != "theorem":
        return body
    depth = 0
    for i, c in enumerate(body):
        depth += c in "([{⟨"
        depth -= c in ")]}⟩"
        if depth == 0 and (body.startswith(":= by", i) or body.startswith(":= sorry", i)):
            return body[:i].rstrip()
    return body


def main():
    files = sorted(p for p in LEAN.rglob("*.lean") if ".lake" not in p.parts)
    for path in files:
        name, text = path.relative_to(LEAN), path.read_text(encoding="utf-8")
        code = strip(text)
        if "/-" in code or "-/" in code:
            fail(f"{name}: comments cannot be parsed")
        if path.is_symlink() or not code.lstrip().startswith("module\n"):
            fail(f"{name}: not a module")
        if text.count("\n") > 10000:
            fail(f"{name}: more than 10,000 lines")
        for match in FORBIDDEN.finditer(code):
            if not (path.name == "Challenge.lean" and match.group(1) == "sorry"):
                fail(f"{name}: `{match.group(1)}`")
        for option in OPTIONS.findall(code):
            if not option.startswith("linter.") and option not in ("maxHeartbeats", "synthInstance.maxHeartbeats", "maxRecDepth"):
                fail(f"{name}: option {option}")

    listed = json.loads((LEAN / "scripts/theorems.json").read_text(encoding="utf-8"))
    for folder in sorted((LEAN / "AKMWComparator").iterdir()):
        texts = {k: (folder / f"{k}.lean").read_text(encoding="utf-8") for k in ("Challenge", "Solution")}
        (challenge, head), (solution, _) = declarations(texts["Challenge"]), declarations(texts["Solution"])
        if texts["Challenge"].count("\n") > 1000 or len(texts["Challenge"].encode()) > 102400:
            fail(f"{folder.name}: Challenge too large")
        for module in re.findall(r"\bimport (?:all )?(\S+)", head):
            if module.split(".")[0] not in ("Mathlib", "TauCeti"):
                fail(f"{folder.name}: Challenge imports {module}")
        theorems = [n for n, kind, _ in challenge if kind == "theorem"]
        holes = [n for n, _, text in challenge if text.endswith(":= by sorry")]
        config = {"challenge_module": f"AKMWComparator.{folder.name}.Challenge",
                  "solution_module": f"AKMWComparator.{folder.name}.Solution", "theorem_names": theorems,
                  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
        if holes != theorems or len(re.findall(r"\bsorry\b", strip(texts["Challenge"]))) != len(holes):
            fail(f"{folder.name}: a theorem of the Challenge has a proof, or a definition has none")
        if json.loads((folder / "comparator.json").read_text(encoding="utf-8")) != config:
            fail(f"{folder.name}: comparator.json does not list the theorems of the Challenge")
        mine = [(n, k, statement(k, t)) for n, k, t in challenge]
        other = [(n, k, statement(k, t)) for n, k, t in solution if not n.endswith(".lib_eq")]
        if mine != other:
            fail(f"{folder.name}: Challenge and Solution differ")
        rows = {r["name"]: r["library"] for r in listed if r["challenge"] == folder.name}
        proofs = {n: t[len(statement(k, t)):] for n, k, t in solution if k == "theorem"}
        if sorted(rows) != sorted(theorems):
            fail(f"{folder.name}: theorems.json lists other theorems")
        for name, source in rows.items():
            if not re.search(rf"(?<![\w.]){re.escape(source)}(?![\w.'])", proofs.get(name, "")):
                fail(f"{folder.name}: {name} is not proved from {source}")
        print(f"{folder.name}: {len(theorems)} theorems, {len(challenge) - len(theorems)} definitions")
    frozen = {n for p in (LEAN / "AKMW/Frozen").glob("*.lean")
              for n, k, _ in declarations(p.read_text(encoding="utf-8"))[0] if k == "theorem"}
    names = [r["library"] for r in listed]
    if len(set(names)) != len(names) or {r["library"] for r in listed if r["file"].startswith("AKMW/Frozen/")} != frozen:
        fail("theorems.json does not list every theorem of AKMW/Frozen exactly once")
    for row in listed:
        text = (LEAN / row["file"]).read_text(encoding="utf-8")
        if not re.search(rf"\b(?:theorem|lemma) (?:\S+\.)?{re.escape(row['library'].split('.')[-1])}(?![\w.'])", text):
            fail(f"theorems.json: {row['library']} is not in {row['file']}")

    for line in (ROOT / "paper/SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        if hashlib.sha256((ROOT / "paper" / name).read_bytes()).hexdigest() != digest:
            fail(f"paper/{name}: wrong hash")
    for message in errors:
        print("FAIL", message)
    print(f"check-sources: {'FAIL' if errors else 'PASS'} ({len(files)} Lean files, {len(frozen)} theorems in AKMW/Frozen, "
          f"{len(names)} in the Challenges)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
