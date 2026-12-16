# GF(2^7) multiplication accumulator modulo t^7+t+1.
# (a, b, c) maps to (a, b, c + a*b) for arbitrary a, b and c.
# Bit i of each register is the coefficient of t^i.
# 82 CNOT, 21 Toffoli, 6 SWAP, 0 ancillas.

.v a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6
.i a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6
.o a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6

BEGIN
swap b2 b3
cnot c4 c1
cnot a1 a4
cnot c1 c0
swap b3 b4
cnot c5 c3
cnot b1 b3
cnot c3 c1
cnot c5 c6
tof a6 b6 c3
cnot b1 b6
swap a4 a6
cnot c3 c5
cnot a1 a4
tof a6 b3 c3
cnot a5 a6
cnot c3 c6
cnot b5 b3
tof a6 b3 c4
cnot a3 a6
cnot b2 b3
cnot c4 c1
tof a0 b0 c4
tof a4 b6 c3
cnot a1 a3
cnot c4 c5
tof a6 b3 c4
cnot b4 b3
cnot c1 c6
cnot a2 a6
cnot b1 b2
tof a3 b2 c1
cnot c4 c3
cnot a6 a3
cnot c1 c5
cnot b3 b2
cnot b4 b6
cnot c5 c2
cnot a2 a4
tof a6 b3 c1
tof a3 b2 c5
cnot a0 a3
cnot b5 b3
cnot c3 c1
cnot a5 a6
cnot b0 b2
cnot c5 c3
tof a3 b2 c2
tof a6 b3 c0
cnot a5 a3
cnot c2 c6
cnot b6 b3
cnot a4 a6
tof a6 b3 c4
tof a4 b6 c2
cnot c1 c0
cnot a3 a4
cnot b5 b2
cnot a2 a6
cnot c4 c1
cnot b2 b6
tof a4 b6 c5
cnot b1 b6
cnot c1 c2
cnot a1 a4
tof a3 b2 c1
cnot c1 c3
cnot b5 b6
cnot b2 b1
cnot b4 b3
cnot a3 a1
cnot a5 a4
tof a1 b1 c1
tof a4 b6 c4
cnot a3 a4
cnot c1 c5
cnot b2 b6
tof a6 b3 c1
cnot c4 c5
tof a4 b6 c4
cnot c4 c6
cnot a5 a6
cnot a2 a4
cnot b4 b6
cnot b0 b3
cnot c5 c2
cnot b5 b3
cnot a0 a6
cnot b2 b1
tof a6 b3 c4
cnot a3 a1
cnot b6 b3
cnot c4 c3
cnot a4 a6
tof a6 b3 c4
cnot c4 c2
cnot b2 b3
cnot b5 b6
cnot a3 a6
cnot c4 c3
cnot b0 b2
cnot a2 a3
swap a4 a6
cnot b4 b2
cnot a0 a3
cnot c2 c6
cnot a5 a6
swap a3 a4
swap b2 b4
END
