# 第 7 节实验结果核验 / Recomputing the benchmark tables

从编译包根目录运行以下命令。只需 Python 3.10 或更新版本的标准库。

```sh
python3 -BS checks/results/check.py
```

脚本用四份逐目标记录重算 31 行、244 个数值，与 v8.2 论文中的汇总值 `v8_2.json` 比较。表号沿用 v8.2，输出五行 OK 表示全部吻合。这项核验复算统计量，不重新计时或运行噪声模拟。

Run the command above from the unpacked folder with Python 3.10 or later. The script checks target coverage, recomputes 244 entries in 31 rows from archived records and compares them with the printed values in `v8_2.json`. Table identifiers follow v8.2. It reuses the recorded timings and simulations.

在 v8.5 中，原表 C.2、C.3、C.6 的数据分别见现表 C.2、C.3、C.6。原表 C.4 和 C.5 按指标重新分列，调用次数与平均门保真度见表 C.4，其余开销和最低保真度区间见表 C.5。脚本另核对第 7.2 节的最低与平均保真度比较，以及第 7.3 节的四比特逐目标比较。分块重编译的次数和深度见正文表 1，每条电路的替换块数和误差上界见表 C.7。

In v8.5, Tables C.2, C.3 and C.6 use the original numbering. The original C.4 and C.5 are regrouped by metric. C.4 now lists counts and average fidelity. C.5 lists costs and intervals for minimum fidelity. The script also checks the target-by-target comparisons in Sections 7.2 and 7.3. For block recompilation, Table 1 gives counts and depth, and C.7 gives the number of block replacements and error bounds.

| v8.2 | File | Records and assumptions |
|---|---|---|
| C.2 | atom_drives.csv | 100 Haar targets × 2 methods. Pair drive without added errors, with local errors or with local and transport errors. The two zone columns drive all three atoms, without or with local errors. |
| C.3 | timing.csv | 64 matched targets at p = 27. Local CZZD and L-BFGS-B through the first success or all 16 starts, in seconds. The 95th percentile uses linear interpolation. |
| C.4–C.5 | three_qubit.csv | 100 Haar targets and 5 named gates × 3 methods at p2 = 0.005. The two platforms share each circuit. |
| C.6 | four_qubit.csv | 12 Haar targets × 5 circuits × 2 rates, p2 = 0.0008 and 0.005. The neutral-atom simulation uses κ = 0.5. |

CSV fidelities and error rates are fractions. The tables report percentages. In three-qubit data, qis denotes CZZD, zxz denotes serial Block-ZXZ and qsd denotes QSD. The numbers in the four-qubit method names count calls. The cost columns give calls, total rotation angle in reference units, drive cost and echo duration. The lo and hi columns give numerical estimates for the minimum pure-state fidelity. Their medians are rounded down and up, respectively, to three decimal places in percent. The reduction in median infidelity compares the two unrounded medians.

数据取自同一批实验的计时汇总、原子驱动附加场景记录及两种平台的三、四比特电路记录。只保留这些表所需的字段和样本。三比特主模拟的 22 档误差率另见 `../three_qubit/`。
