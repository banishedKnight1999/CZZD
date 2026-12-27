# 图 3(b) 的两条根区间

运行 python3 -BS check.py 可从区间端点核算间距。运行 python3 -BS rootpair_data.py 从 target511/work 和 target511/verified 的原始记录出发，用两种十进制精度重算 359 个点，并与 rootpair.json 逐项比较。两种程序均只用 Python 标准库。

工作记录保存投影多项式的缩放系数和误差范围。负号和正号来自两个候选解各自的回代检验。两个实根都舍入到同一个双精度数，间距约为当地浮点间距的 0.01053028143 倍。图中显示四位小数。
