# GF(2^8) multiplication accumulator modulo t^8+t^4+t^3+t+1.
# (a, b, c) maps to (a, b, c + a*b) for arbitrary a, b and c.
# Bit i of each register is the coefficient of t^i.
# 103 CNOT, 24 Toffoli, 0 ancillas.

.v a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7
.i a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7
.o a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7

BEGIN
cnot a6 a7
cnot a5 a7
cnot a4 a7
cnot a0 a5
cnot a2 a0
cnot b7 b4
cnot b6 b5
cnot b0 b4
cnot b4 b1
cnot b2 b4
cnot c3 c1
cnot c0 c2
tof a5 b4 c0
cnot a0 a1
cnot a4 a5
cnot b1 b4
cnot b5 b2
cnot c0 c4
cnot c5 c0
cnot c3 c6
tof a4 b1 c5
cnot b5 b1
tof a7 b1 c3
cnot a7 a4
cnot a3 a7
cnot c3 c0
tof a5 b4 c3
cnot a3 a5
tof a5 b6 c0
cnot b6 b4
tof a3 b4 c4
cnot c3 c4
cnot c3 c5
tof a4 b5 c3
cnot b1 b4
cnot c3 c0
tof a7 b4 c3
cnot a6 a7
cnot a0 a6
cnot a1 a5
cnot a6 a1
cnot a2 a4
cnot b3 b1
cnot b7 b3
cnot b7 b4
cnot c5 c2
cnot c5 c1
cnot c0 c6
cnot c6 c7
tof a7 b3 c7
cnot a5 a7
tof a5 b2 c5
cnot b3 b2
cnot c5 c7
tof a1 b4 c6
tof a7 b2 c5
cnot a2 a7
cnot a7 a3
cnot b6 b2
cnot b0 b2
cnot b2 b4
cnot c5 c2
cnot c5 c4
tof a3 b4 c5
cnot a1 a3
cnot a6 a7
cnot c5 c6
cnot c6 c1
cnot c3 c5
tof a3 b2 c5
cnot b1 b2
cnot b5 b1
tof a7 b1 c2
cnot a0 a7
cnot b0 b1
tof a0 b1 c6
cnot b7 b1
cnot c6 c2
tof a7 b0 c6
cnot c6 c3
tof a4 b2 c6
cnot a6 a4
cnot c6 c0
tof a4 b1 c6
cnot b1 b2
cnot c6 c7
cnot c6 c4
tof a6 b2 c0
cnot a2 a5
cnot a5 a4
cnot a3 a5
cnot a1 a4
cnot a6 a3
cnot a0 a6
cnot b7 b1
cnot b4 b1
cnot b3 b2
cnot b6 b2
cnot b7 b3
cnot b3 b4
cnot b6 b5
cnot c0 c4
tof a5 b4 c6
cnot c0 c1
cnot c5 c0
tof a4 b5 c5
cnot a2 a4
cnot a6 a4
cnot c0 c2
tof a4 b2 c0
cnot a4 a5
cnot b4 b2
cnot c6 c0
tof a5 b2 c6
cnot a3 a5
cnot a7 a5
cnot a1 a7
cnot a3 a4
cnot a0 a3
cnot a7 a3
cnot a6 a1
cnot a2 a0
cnot b7 b4
cnot b4 b2
cnot c6 c3
cnot c0 c1
cnot c0 c6
END
