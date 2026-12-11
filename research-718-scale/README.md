# 七元核心的尺度刚性 · 2026-12-11

## 已有结果及归属

本机 HEAD 与 v1.0.2 同指 4a0cab1b7e5aea86ea744ea0c8a5a69567f5e8fc。已有 Class718.complete718、classification、realized、fifteen、distinctClasses 和 Audit 已完成两项替换 15 类的完整证明。其共同十元部分是 {510,550,570,581,587,590,592,593,594,718}，余项为 285、287、288、290 至 300 或 302。PROGRESS、NOVELTY、ConwayGuy、probe3 和 paper/main.tex 已记载固定顶部两项扩展的维数一般定理、三项替换的有限诊断及三组新构造。本文只讨论额外的逆向约束。实验放在独立子目录。

## 命题与证明

取 K={510,550,587,590,593,594,718}。在 4d≤718 下，若加入 {d,2d,4d} 或 {2d,3d,4d} 后全部子集和互异，则 d=148。再加入任意 u≤718 时，第一种恰允许 u∈{433,581}，第二种恰允许 u=433。这里没有预先指定 d 与原种子的关系，没有要求补入项出自原种子。特别是给定 K，只要其余四项中有三项来自 {d,2d,3d,4d}，就已经覆盖所有可能的三项形状：另外两种均有内部碰撞 1+2=3 或 1+3=4。d=0 也显然碰撞。

设 D 是 K 的两个子集和之差所成的集合。任意无内部碰撞的系数块 H，如果它的子集和系数为 T，扩展的全部子集和就是原子集和各平移 td（t∈T）。不同平移必须两两不交，即对每一不同系数 s,t 排除 (s−t)d∈D。一般的三项形式等价于排除所有非零系数向量 ε∈{−1,0,1}³ 的线性组合落在 D，线性组合值为零也要排除，因为 0∈D。此基本准则只作工具。

对两种系数块，T 分别是 {0,1,…,7} 和 {0,2,3,4,5,6,7,9}。两者共同要求 D 避开 d,2d,…,7d；第二种还须避开 9d。有限部分只有一维尺度 1≤d≤179。Scale.lean 的 works_complete 与原项目的 works_sound 把精确的位掩码检查和子集和无重复联结起来；scaleRows 判定这两个块，均仅留下 148。随后 insertRows 在固定尺度检查末项 u。这替代了对三项任意取值的重新枚举。

为什么只有三种拼合：更换系数块时唯一额外的差值是 9d。对含 581 的核心，有
581+550+587+718 − (510+594) = 1332 = 9·148。
在第二种块中 9·148=(2+3+4)·148，左右两边形成真实的不同子集，堵住第四种拼合。含 433 的两种拼合均通过内核证明。

## 先找反例与最小性

对更强的猜想“七项中仍可删去一项而唯一强制 d=148”逐项构造反例。按 K 的升序分别删除一项，二进制块即可改用 d=16,23,5,5,5,5,32。eachCoordinateNeeded 核验全部七个反例。这是相对于此尺度断言的包含极小性，未断言所有七元核心的全局最小基数。

## 查重及边界

先对照 [v1.0.2](https://github.com/s17765152890-gif/conway-guy-rigidity/releases/tag/v1.0.2) 与正文 Three-Replacement Diagnostics：已有三个样例及 148=433−285 的观察。本笔记证明指定七元核心强制尺度并给出逐坐标极小性。[Lunnon 1988](https://doi.org/10.1090/S0025-5718-1988-0917837-5) §3.9、3.13、3.17 研究有偏置表示的谱与区间；本文保留该归属。[Bohman 1996](https://doi.org/10.1090/S0002-9939-96-03653-2) 给出序列族，[Notik](https://arxiv.org/abs/2611.17360) 处理固定子集和排序的区域，[Dyson](https://github.com/pwdyson/erdos_1) 处理 10 元全局搜索。另查 [OEIS A276661](https://oeis.org/A276661) 及关键词 148 / 718 / 433 / 581、fixed core、binary block、dissociated extension、subset sums、Conway–Guy rigidity。截至本次查阅未见相同的七元核心尺度唯一性和包含极小性结果。有限证书不能推出任意三替换解必然包含 K 或必有这种倍数块。

## 复核

从项目根目录用 PowerShell 运行：

~~~powershell
$env:ELAN_HOME = Join-Path $PWD '.elan'
& .\.elan\bin\lake.exe build Class718
& .\.elan\bin\lake.exe env lean research-718-scale/Scale.lean
~~~

三个声明是 Resonance.forcedScale、Resonance.fourthSlot、Resonance.eachCoordinateNeeded。各自的 #print axioms 均为 [propext, Quot.sound]。

下一步待证的是从较弱的保留条件推出系数块或共同核心；特别是设缺失一项 K 时，需要用剩余插槽的约束排除上面七个尺度反例。继续前应检查是否能用少数显式碰撞等式统一处理，而不是再运行 probe3 的完整搜索。
