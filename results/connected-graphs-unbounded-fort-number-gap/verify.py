"""Finite cross-checks for the connected graphs H_k with Z*(H_k) = Z(H_k) = 2k+1 and ft(H_k) = k+1
(an affirmative answer to Question 6.2 of arXiv:2612.08785).

A fort is a nonempty vertex set F such that no vertex outside F has exactly one neighbour in F. The written
proof covers every k. This script checks the gadget and H_1 exhaustively and the certificates of the proof for
small k, with the Python standard library only, and prints one JSON object.
"""
from fractions import Fraction
import json

GADGET = ["a", "b", "c", "x1", "x2", "x3", "y1", "y2", "y3", "alpha", "beta"]
GADGET_EDGES = [("a", "b"), ("b", "c"), ("a", "c"), ("a", "x1"), ("x1", "x2"), ("x2", "x3"), ("x3", "c"),
                ("b", "y1"), ("y1", "y2"), ("y2", "y3"), ("y3", "c"), ("a", "alpha"), ("b", "beta")]
GADGET_FORTS = {
    "F_a": ["a", "alpha", "beta", "x2", "x3"],
    "F_b": ["b", "alpha", "beta", "y2", "y3"],
    "F_0": ["c", "x1", "y1", "x2", "y2"],
    "F_1": ["c", "x1", "y1", "x3", "y3"],
}
FORCES = [("alpha", "a"), ("x1", "x2"), ("x2", "x3"), ("x3", "c"), ("a", "b"), ("c", "y3"), ("y3", "y2"),
          ("y2", "y1"), ("b", "beta")]


def build(k):
    """H_k: k copies of the gadget, a hub h adjacent to every alpha_i and beta_i, and leaves u, v on h.
    k = 0 gives the gadget alone (no hub)."""
    names = []
    edges = []
    for i in range(max(k, 1)):
        names += [f"{v}_{i}" for v in GADGET]
        edges += [(f"{p}_{i}", f"{q}_{i}") for p, q in GADGET_EDGES]
    if k:
        names += ["h", "u", "v"]
        edges += [("h", "u"), ("h", "v")]
        for i in range(k):
            edges += [("h", f"alpha_{i}"), ("h", f"beta_{i}")]
    index = {name: j for j, name in enumerate(names)}
    adj = [0] * len(names)
    for p, q in edges:
        adj[index[p]] |= 1 << index[q]
        adj[index[q]] |= 1 << index[p]
    return names, index, adj


def mask(index, names):
    out = 0
    for name in names:
        out |= 1 << index[name]
    return out


def is_fort(adj, f):
    if not f:
        return False
    for w in range(len(adj)):
        if not f >> w & 1 and bin(adj[w] & f).count("1") == 1:
            return False
    return True


def closure(adj, blue):
    """Apply the colour-change rule until nothing changes."""
    full = (1 << len(adj)) - 1
    changed = True
    while changed:
        changed = False
        for w in range(len(adj)):
            if blue >> w & 1:
                white = adj[w] & ~blue
                if white and white & (white - 1) == 0:
                    blue |= white
                    changed = True
    return blue == full


def replay(adj, index, start, forces):
    """Check that each listed force is legal when it is applied, and that the result is all of the graph."""
    blue = mask(index, start)
    for source, target in forces:
        s, t = index[source], index[target]
        if not blue >> s & 1 or adj[s] & ~blue != 1 << t:
            return False
        blue |= 1 << t
    return blue == (1 << len(adj)) - 1


def forts(adj):
    return [f for f in range(1, 1 << len(adj)) if is_fort(adj, f)]


def max_disjoint(family):
    """Largest number of pairwise disjoint sets in the family (it suffices to use the minimal ones)."""
    minimal = [f for f in family if not any(g != f and g & f == g for g in family)]
    best = 0

    def grow(start, used, count):
        nonlocal best
        best = max(best, count)
        for j in range(start, len(minimal)):
            if not minimal[j] & used:
                grow(j + 1, used | minimal[j], count + 1)

    grow(0, 0, 0)
    return best, len(minimal)


def zero_forcing_number(adj):
    n = len(adj)
    size = 0
    while True:
        size += 1
        for s in range(1 << n):
            if bin(s).count("1") == size and closure(adj, s):
                return size


def main():
    report = {}

    # The gadget E (Mojallal's G_{2,2}).
    names, index, adj = build(0)
    named = {key: mask(index, [f"{v}_0" for v in fort]) for key, fort in GADGET_FORTS.items()}
    e_forts = forts(adj)
    e_pack, _ = max_disjoint(e_forts)
    swap = {"x1": "y1", "x2": "y2", "x3": "y3", "y1": "x1", "y2": "x2", "y3": "x3", "a": "b", "b": "a",
            "alpha": "beta", "beta": "alpha"}
    mirrored = [(swap.get(s, s), swap.get(t, t)) for s, t in FORCES]
    gadget_ok = (
        replay(adj, index, ["alpha_0", "x1_0"], [(f"{s}_0", f"{t}_0") for s, t in FORCES])
        and replay(adj, index, ["beta_0", "y1_0"], [(f"{s}_0", f"{t}_0") for s, t in mirrored])
        and all(is_fort(adj, f) for f in named.values())
        and all(sum(f >> w & 1 for f in named.values()) <= 2 for w in range(len(adj)))
        and e_pack == 1
        and zero_forcing_number(adj) == 2
    )
    report["gadget"] = {"vertices": len(adj), "forts": len(e_forts), "max_disjoint_forts": e_pack,
                        "zero_forcing_number": 2 if gadget_ok else None}

    # The certificates of the proof on H_k for small k.
    certificates_ok = True
    for k in range(1, 7):
        names, index, adj = build(k)
        start = ["u"] + [v for i in range(k) for v in (f"alpha_{i}", f"x1_{i}")]
        forces = [("u", "h")] + [(f"{s}_{i}", f"{t}_{i}") for i in range(k) for s, t in FORCES] + [("h", "v")]
        packing = {mask(index, ["u", "v"]): Fraction(1)}
        for i in range(k):
            for fort in GADGET_FORTS.values():
                packing[mask(index, [f"{v}_{i}" for v in fort])] = Fraction(1, 2)
        loads_ok = all(sum(wt for f, wt in packing.items() if f >> w & 1) <= 1 for w in range(len(adj)))
        disjoint = [mask(index, ["u", "v"])] + [mask(index, [f"{v}_{i}" for v in GADGET_FORTS["F_a"]])
                                                for i in range(k)]
        certificates_ok &= (
            len(adj) == 11 * k + 3
            and replay(adj, index, start, forces) and len(start) == 2 * k + 1
            and all(is_fort(adj, f) for f in packing) and loads_ok and sum(packing.values()) == 2 * k + 1
            and all(is_fort(adj, f) for f in disjoint)
            and all(not disjoint[i] & disjoint[j] for i in range(len(disjoint)) for j in range(i))
        )
    report["H_k_certificates_k"] = list(range(1, 7)) if certificates_ok else None

    # H_1 exhaustively: Z = 3 (with the packing, Z* = 3) and ft = 2.
    names, index, adj = build(1)
    h_forts = forts(adj)
    h_pack, h_minimal = max_disjoint(h_forts)
    h_z = zero_forcing_number(adj)
    report["H_1"] = {"vertices": len(adj), "forts": len(h_forts), "minimal_forts": h_minimal,
                     "max_disjoint_forts": h_pack, "zero_forcing_number": h_z}

    report["confirmed"] = bool(gadget_ok and certificates_ok and h_pack == 2 and h_z == 3)
    print(json.dumps({"confirmed": report.pop("confirmed"), **report}))


if __name__ == "__main__":
    main()
