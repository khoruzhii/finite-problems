from itertools import combinations
from pathlib import Path
from sys import argv

n = int(argv[1])
status = f"S(2,6,{n}) verification"

try:
    if n < 6 or n % 15 not in (1, 6):
        raise ValueError("the order must be at least 6 and congruent to 1 or 6 modulo 15")

    path = Path(__file__).with_name(f"S-2-6-{n}.txt")
    pairs = n * (n - 1) // 2
    blocks = 0
    with path.open("rb") as lines:
        seen = bytearray((pairs + 7) // 8)
        for blocks, line in enumerate(lines, 1):
            fields = line.rstrip(b"\r\n").split(b",")
            if len(fields) != 6 or not all(field.isdigit() for field in fields):
                raise ValueError(f"line {blocks}: expected six comma-separated labels")
            points = sorted(map(int, fields))
            if points[-1] >= n:
                raise ValueError(f"line {blocks}: point outside 0..{n-1}")
            if len(set(points)) != 6:
                raise ValueError(f"line {blocks}: repeated point")
            for x, y in combinations(points, 2):
                index = y * (y - 1) // 2 + x
                byte, bit = divmod(index, 8)
                mask = 1 << bit
                if seen[byte] & mask:
                    raise ValueError(f"line {blocks}: repeated pair {x},{y}")
                seen[byte] |= mask

    if 15 * blocks != pairs:
        raise ValueError(f"found {blocks} blocks, expected {pairs // 15}")
except (OSError, ValueError) as error:
    reason = error.strerror if isinstance(error, OSError) else str(error)
    print(f"{status} FAIL ({reason})")
    raise SystemExit(1)

print(f"{status} PASS")
