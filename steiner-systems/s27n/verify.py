from itertools import combinations
from pathlib import Path
from sys import argv

n = int(argv[1])
status = f"S(2,7,{n}) verification"

try:
    if n < 7 or n % 42 not in (1, 7):
        raise ValueError("the order must be at least 7 and congruent to 1 or 7 modulo 42")

    path = Path(__file__).with_name(f"S-2-7-{n}.txt")
    pairs = n * (n - 1) // 2
    blocks = 0
    with path.open("rb") as lines:
        seen = bytearray((pairs + 7) // 8)
        for blocks, line in enumerate(lines, 1):
            row = line.rstrip(b"\r\n")
            fields = row.split(b"," if b"," in row else b" ")
            if len(fields) != 7 or not all(field.isdigit() for field in fields):
                raise ValueError(f"line {blocks}: expected seven comma- or space-separated labels")
            points = sorted(map(int, fields))
            if points[-1] >= n:
                raise ValueError(f"line {blocks}: point outside 0..{n-1}")
            if len(set(points)) != 7:
                raise ValueError(f"line {blocks}: repeated point")
            for x, y in combinations(points, 2):
                index = y * (y - 1) // 2 + x
                byte, bit = divmod(index, 8)
                mask = 1 << bit
                if seen[byte] & mask:
                    raise ValueError(f"line {blocks}: repeated pair {x},{y}")
                seen[byte] |= mask

    if 21 * blocks != pairs:
        raise ValueError(f"found {blocks} blocks, expected {pairs // 21}")
except (OSError, ValueError) as error:
    reason = error.strerror if isinstance(error, OSError) else str(error)
    print(f"{status} FAIL ({reason})")
    raise SystemExit(1)

print(f"{status} PASS")
