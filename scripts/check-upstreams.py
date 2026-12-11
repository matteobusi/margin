#!/usr/bin/env python3
"""Check the pins of trusted upstreams (third_party/upstreams.json; see UPSTREAMS.md).

  check-upstreams.py            every lockfile uses exactly the pinned versions, and every
                                git pin appears where it is pinned (offline; CI runs it)
  check-upstreams.py --triage   list what upstream published since each pin (network),
                                as Markdown, for a triage issue; exit 0

A pin moves only for a soundness or security fix, or a change Margin needs.
"""
import json
import os
import pathlib
import re
import sys
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
CFG = json.loads((ROOT / "third_party/upstreams.json").read_text())


def lock_packages(path):
    """(name, version, source) for every package in a Cargo.lock."""
    text = (ROOT / path).read_text()
    for block in text.split("[[package]]")[1:]:
        name = re.search(r'^name = "([^"]+)"', block, re.M).group(1)
        version = re.search(r'^version = "([^"]+)"', block, re.M).group(1)
        source = re.search(r'^source = "([^"]+)"', block, re.M)
        yield name, version, source.group(1) if source else None


def pins_for(name, lock=None):
    """Pinned versions of a crate (in `lock`, if the pin is limited to some lockfiles)."""
    pin = CFG["crates"].get(name)
    if isinstance(pin, dict):
        if lock is not None and lock not in pin["lockfiles"]:
            return None
        return pin["versions"]
    return pin


def check():
    errors = []
    for lock in CFG["lockfiles"]:
        for name, version, source in lock_packages(lock):
            pins = pins_for(name, lock)
            if pins is not None and version not in pins:
                errors.append(f"{lock}: {name} {version} is not pinned (pins: {', '.join(pins)})")
            if source and source.startswith("git+"):
                rev = source.rsplit("#", 1)[-1]
                if not any(g["pin"] == rev for g in CFG["git"].values()):
                    errors.append(f"{lock}: {name} from unpinned git revision {source}")
    for key, g in CFG["git"].items():
        text = (ROOT / g["pinned_in"]).read_text()
        if g["pin"] not in text and g["pin"][:7] not in text:
            errors.append(f"{key}: pin {g['pin'][:12]} not found in {g['pinned_in']}")
    for e in errors:
        print("error:", e, file=sys.stderr)
    if errors:
        sys.exit(1)
    print(f"upstream pins OK ({len(CFG['crates'])} crates, {len(CFG['git'])} git pins)")


def get_json(url):
    headers = {"User-Agent": "margin-check-upstreams", "Accept": "application/json"}
    if url.startswith("https://api.github.com/") and os.environ.get("GITHUB_TOKEN"):
        headers["Authorization"] = f"Bearer {os.environ['GITHUB_TOKEN']}"
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.load(r)


def vkey(v):
    return [int(x) if x.isdigit() else x for x in re.split(r"[.+-]", v)]


def in_range(version, spec):
    """Whether `version` satisfies a GitHub advisory range such as ">= 3.0.0, < 3.0.3"."""
    ops = {">=": lambda a, b: a >= b, ">": lambda a, b: a > b, "<=": lambda a, b: a <= b,
           "<": lambda a, b: a < b, "=": lambda a, b: a == b}
    for part in spec.split(","):
        m = re.fullmatch(r"\s*(>=|<=|>|<|=)?\s*(\S+)\s*", part)
        if not m:
            return True  # unknown syntax: report it
        op, bound = m.group(1) or "=", m.group(2)
        if not ops[op](vkey(version.split("-")[0]), vkey(bound.split("-")[0])):
            return False
    return True


def triage():
    print("# Upstream changes since the pins\n")
    print("Classify each item: soundness, security, needed, or none (third_party/UPSTREAMS.md).\n")
    for name in sorted(CFG["crates"]):
        pins = pins_for(name)
        try:
            data = get_json(f"https://crates.io/api/v1/crates/{name}/versions")
        except Exception as e:  # noqa: BLE001
            print(f"- **{name}**: could not query crates.io ({e})")
            continue
        newest = max(pins, key=vkey)
        newer = [v["num"] for v in data["versions"]
                 if not v["yanked"] and "-" not in v["num"] and vkey(v["num"]) > vkey(newest)]
        yanked = [p for p in pins for v in data["versions"] if v["num"] == p and v["yanked"]]
        if newer or yanked:
            line = f"- **{name}** (pin {', '.join(pins)}):"
            if newer:
                line += f" newer releases {', '.join(sorted(newer, key=vkey))}."
            if yanked:
                line += f" **pinned version yanked: {', '.join(yanked)}**."
            print(line)
        try:
            advisories = get_json(f"https://api.github.com/advisories?ecosystem=rust&affects={name}&per_page=100")
        except Exception as e:  # noqa: BLE001
            print(f"- **{name}**: could not query GitHub advisories ({e})")
            continue
        for a in advisories:
            ranges = [v["vulnerable_version_range"] for v in a["vulnerabilities"]
                      if v["package"]["name"] == name and v["vulnerable_version_range"]]
            hit = [p for p in pins if any(in_range(p, r) for r in ranges)]
            if hit:
                print(f"- **{name} {', '.join(hit)} affected**: [{a['ghsa_id']}]({a['html_url']}) "
                      f"({a['severity']}) {a['summary']}")
    for key, g in sorted(CFG["git"].items()):
        if not g["branch"]:
            continue
        try:
            cmp = get_json(f"https://api.github.com/repos/{g['repo']}/compare/{g['pin']}...{g['branch']}")
        except Exception as e:  # noqa: BLE001
            print(f"- **{key}**: could not query GitHub ({e})")
            continue
        if cmp.get("ahead_by"):
            print(f"- **{key}** ({g['repo']} {g['branch']}): {cmp['ahead_by']} commits since {g['pin'][:12]}")
            for c in cmp["commits"]:
                msg = c["commit"]["message"].splitlines()[0]
                print(f"  - [`{c['sha'][:12]}`]({c['html_url']}) {msg}")
    print("\nAlso check by hand: Lean kernel issues and release notes for the toolchains in envs.json.")


if __name__ == "__main__":
    triage() if "--triage" in sys.argv[1:] else check()
