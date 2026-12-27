# SU8 v8.5 · 附录 B 的数值核验 / Checks for Appendix B

在本目录下使用 Python 3.10 或更新版本，只需标准库。保留断言，勿使用 `-O`。下列命令只读取随包提供的 JSON。全部通过时，终端显示三行 `OK`。

Run the commands below in this directory with Python 3.10 or later. Only the standard library is required. Keep assertions enabled. The commands compare fresh output to each supplied JSON file and print three `OK` lines on success.

```sh
python3 -BS - <<'PY'
from pathlib import Path
import json
import subprocess
import sys

for script, reference in (("certify.py", "residue.json"),
                          ("crosscheck.py", "direct.json"),
                          ("proxy.py", "examples.json")):
    output = subprocess.check_output([sys.executable, "-BS", script])
    expected = json.loads(Path(reference).read_text(encoding="utf-8"))
    if json.loads(output) != expected:
        raise SystemExit(f"{script} differs from {reference}")
    print(f"OK  {script}  {reference}")
PY
```

- **certify.py**　附录 B.1–B.2。检验两个剩余域中的 512 个行列式和模 1009 的 655 个采样点。核对 295 点插值、商的次数和互素条件。按文中有理系数的归一化方式，294 次多项式的常数项为 328，首项系数为 450。  
  Checks 512 determinants in the two residue fields and 655 sample points modulo 1009. Verifies the 295-point interpolation, degrees and coprimality tests. For the rational normalization in Appendix B.2, the degree-294 quotient has constant coefficient 328 and leading coefficient 450 modulo 1009.
- **crosscheck.py**　附录 B.2。直接构造 75 阶 Sylvester 行列式，验证坐标端点的值为 649，并在另外四个方向核对消元前后的结果。  
  Computes the 75-by-75 Sylvester determinant directly, checks the endpoint value 649 and compares the two calculations at four more directions.
- **proxy.py**　附录 B.1。对四个目标分别取精度 1、32、128，逐一检查酉性、行列式、两个剩余类及近似误差。  
  Tests four targets at precisions 1, 32 and 128. Checks unitarity, determinant, both residues and the approximation error.

模运算核验的是证明中固定的有限计算。由这些结果推出有理数域上的结论，以及保证实根选择成功的论证，见附录 B.2。

The modular checks reproduce the fixed finite computations in the proof. Appendix B.2 explains the implications over the rationals and proves that the real-root selection succeeds.
