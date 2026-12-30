# CZZD

Code for *Universal Exact Unitary Synthesis with Programmable Multi-Qubit Gates*. CZZD compiles a three-qubit unitary into eight parallel ZZ layers and single-qubit gates.

## Build and compile

Use Python 3.10, a C++17 compiler, GMP with C++ bindings, MPFR and FLINT 3.x.

```sh
python3 -m pip install -r requirements.txt
sh build.sh
mkdir -p runs
sh reproduce.sh target 0 27 > runs/target.json
python3 compiler/compile8.py runs/target.json 27 runs/circuit.bits
python3 compiler/wire.py runs/target.json runs/circuit.bits 27
python3 compiler/gates.py runs/circuit.bits runs/gates.json
```

The example uses precision `p = 27`. Supply an 8 × 8 rational matrix in the same JSON format within operator distance `2^(-p-37)` of the target in SU(8). For 4–10 qubits, run `python3 compiler/recursion/compile_matrix.py matrix.npy tree.json` on a complex128 matrix.

## Reproduce the experiments

Figures and tables are written to `runs/`.

```sh
sh reproduce.sh timing       # Figure 4
sh reproduce.sh noise        # Figure 5 and Tables D.2, D.4
sh reproduce.sh gates        # Tables D.3–D.4 and the fidelity bounds
sh reproduce.sh four         # Table D.5
sh reproduce.sh selection    # 100 four-qubit targets for choosing the order
sh reproduce.sh independent  # 256 independent targets
sh reproduce.sh counts       # Table D.1
sh reproduce.sh blocks       # Table D.6
sh reproduce.sh blocks --input circuit.qasm --bqskit  # Compare on a supplied OpenQASM 2 circuit
sh reproduce.sh certificates # Residue calculations in Appendix C
```

## Lean proofs

```sh
cd lean
lake exe cache get
lake build
```
