# 每个奇圈至多含四条弦的 4-临界图

[English](README.md) · [英文论文草稿](paper/OddCycles.pdf) · [中文证明](docs/proof.zh-CN.md) · [Lean 源码](Wheel1091.lean)

**Pengxiang Bai + GPT**

**供同行复核的研究草稿 · Lean 4.28.0 · 仅依赖 Init**

从一个奇轮图出发，把每根辐条替换为一个菱形和一条连接边。得到的图可以任意大，需要四种颜色才能正确染色，删除任意一条边后就能用三种颜色染好。

| 外圈长度为任意奇数 $n\ge 5$ | 最大弦数 | 达到最大值的圈长 |
| --- | ---: | ---: |
| 只看奇圈 | **4** | $9$ |
| 考虑所有圈 | **5** | $n+7$，必为偶数 |

![外圈为五边形的同一张图。左侧九边形有四条弦，右侧十二边形有五条弦。](figures/extremal-cycles.png)

沿绿色实线绕一圈。虚线的两个端点都在圈上，但绕圈时没有走过这条边，这种边就是弦。左右两条路线穿过相同的菱形。右图沿外圈绕远路，多出一条弦，恰好是左图走过的那条短边。

## 结论的范围

这个图族的每张图都有 $4n+1$ 个顶点、$7n$ 条边，不含四阶完全图，每个真子图都是 2-退化的。上表的两个最大值在**本图族内**都能取到。

[Alexeev 等的定理 4.1](https://arxiv.org/abs/2604.06609) 已经否定了 [Erdős 第 1091 题](https://www.erdosproblems.com/1091)的第二问，给出了 10 的统一上界。本构造按 [Chen 和 Ning 的记号](https://arxiv.org/abs/2607.15501) 得到 $g_4(8s+5)\le 4$，其中 $s\ge 2$。两族图的顶点数落在不同子序列上。这里没有断言结果首创或常数在所有图族中最优。

## 本地复现

准备 Python 3.12 和 [指定版本的 Lean](lean-toolchain)，在仓库根目录运行以下命令。

~~~sh
python verification/verify_lean.py
~~~

脚本在临时目录中编译，核对公理依赖，再由 Lean 内核从空环境重放声明。[复现说明](verification/README.md)还列出了枚举与 Z3 求解两套有限检查，便于交叉核对。[相关文献](docs/related-work.md)列出了与已有工作的关系。

## 贡献与许可

Pengxiang Bai 提出了改进已有界的研究目标，要求进行形式化和计算复核，并维护本仓库。GPT 作为 AI 系统提出了构造，推导了证明，编写了 Lean 与 Python 代码，并起草了论文。欢迎通过 Issues 指出证明问题、形式化定义偏差，或提供更早的等价结果。

**仓库维护者** · Pengxiang Bai  
**论文署名** · Pengxiang Bai + GPT，见[引用信息](CITATION.cff)  
**许可** · Lean 证明及代码采用 [Apache-2.0](LICENSE)，论文和图采用 [CC BY 4.0](paper/CC-BY-4.0.txt)。详见[许可范围](LICENSING.md)。
