from itertools import combinations
from math import comb
from pathlib import Path
from sys import argv

if len(argv) != 2:
    raise SystemExit("Usage: python verify.py n")

status = f"S(3,5,{argv[1]}) verification"

try:
    n = int(argv[1])
    if n < 5:
        raise ValueError("the order must be at least 5")

    path = Path(__file__).with_name(f"S-3-5-{n}.txt")
    triples = comb(n, 3)
    blocks = 0
    with path.open("rb") as lines:
        seen = bytearray(triples)
        for blocks, line in enumerate(lines, 1):
            fields = line.rstrip(b"\r\n").split(b",")
            if len(fields) != 5 or not all(field.isdigit() for field in fields):
                raise ValueError(f"line {blocks}: expected five comma-separated labels")
            points = sorted(map(int, fields))
            if points[-1] >= n:
                raise ValueError(f"line {blocks}: point outside 0..{n-1}")
            if len(set(points)) != 5:
                raise ValueError(f"line {blocks}: repeated point")
            for x, y, z in combinations(points, 3):
                index = comb(z, 3) + comb(y, 2) + x
                if seen[index]:
                    raise ValueError(f"line {blocks}: repeated triple {x},{y},{z}")
                seen[index] = 1

    if 10 * blocks != triples:
        raise ValueError(f"found {blocks} blocks covering {10 * blocks} of {triples} triples")
except (OSError, ValueError) as error:
    reason = error.strerror if isinstance(error, OSError) else str(error)
    print(f"{status} FAIL ({reason})")
    raise SystemExit(1)

print(f"{status} PASS")
