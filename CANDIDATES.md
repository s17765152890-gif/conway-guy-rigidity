# 候选登记
1. Erdős #1。设 f(n) 为所有子集和互异的 n 元正整数集中最小的最大元素。总问题问是否有绝对常数 c>0 使 f(n)≥c·2^n。Formal Conjectures 已登记总猜想被否证。有限维数仍有独立意义，OEIS A201052 明记 11 元精确值未定。首轮只尝试改进 OEIS 所列 f(11)≤594 的构造。先将种子全体减一，再遍历至多三个坐标、每个平移 1 或 2，保留严格递增且最大项 <594 的向量。每步将当前可达和位集平移 x 位，有交集即发生碰撞。阴性只排除这个邻域。已有下界见 [Costa–Della Fiore](https://arxiv.org/abs/2609.27941)，构造及更新见 [OEIS](https://oeis.org/A276661)、[Bloom](https://www.erdosproblems.com/1)、[形式陈述](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1.lean)。
2. Erdős #242。Formal Conjectures 的版本要求 n>2、三个正分母严格递增；常见计算版本允许分母重复。两种见证需分别标注。作者报告检验到 10^18。保留为证书练习：用正整数等式 4xyz=n(xy+xz+yz) 验证见证，不再小范围扫 n。[原论文](https://arxiv.org/abs/2509.00128)；[Bloom](https://www.erdosproblems.com/242)。

