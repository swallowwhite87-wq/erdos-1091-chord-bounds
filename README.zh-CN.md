# 高点数受限的 4-临界图中的奇圈弦数

[英文论文](paper/OddCycles.pdf) · [LaTeX 源码](paper/OddCycles.tex) · [English](README.md) · [复现说明](verification/README.md)

Pengxiang Bai + GPT · 2026 年 12 月 28 日 · 研究草稿

记 $M(G)$ 为一个奇圈最多能有多少条弦，$S$ 为所有度数至少为 4 的顶点组成的集合。图是 4-临界的，指它需要四种颜色，而每个真子图均可三染。

**如果高点数有统一上界，那么对阶数无界的图族，奇圈弦数的最佳统一上界是 4。** 一边是只有一个高点的菱形扩张族，另一边是固定高点数时的阶数上界。高点数可以随阶数增长时，能否让每个奇圈至多有三条弦，本文仍未解决。

## 四个结果

| 定理 | 结论 | 中文证明与计算记录 |
| --- | --- | --- |
| 1.1 | 对奇数 $n\ge3$，将奇轮每条辐条替换为一个菱形和一条边，得到 $4n+1$ 阶图。奇圈最多 4 条弦，全部圈最多 5 条弦。 | [构造](docs/proof.zh-CN.md) · [枚举](verification/results/enumeration.txt) · [Z3](verification/results/solver.txt) |
| 1.2 | 至少 11 阶且至多一个高点时，$M(G)\ge4$，等号恰由上述图族达到。 | [分类](docs/classification.zh-CN.md) · [圈树核验](verification/part2/README.zh-CN.md) |
| 1.3 | 至多三个高点且 $M(G)\le3$ 时，只有 $K_4$、五边形轮和八阶图 $J$。因此从 9 阶起，三弦候选至少有四个高点。 | [端块引理](verification/two-high-sharp/end-blocks.md) · [两高点](verification/two-high-sharp/proof.zh-CN.md) · [三高点成三角形](verification/three-high/triangle.zh-CN.md) · [三高点一般情形](verification/three-high/closure/README.zh-CN.md) |
| 1.4 | 对任意整数 $h\ge1$，若高点至多 $h$ 个且 $M(G)\le3$，则 $N\le 2^{200h^2}$。 | [基本有限性](verification/fixed-high/fixed-high.zh-CN.md) · [分叉计数](verification/fixed-high/quantitative.zh-CN.md) · [18 区间证明](verification/fixed-high/routing18.zh-CN.md) |

八阶图 $J$ 由一条边 $uv$、一个三角形 $y_1y_2y_3$ 和三个新顶点组成。第 $i$ 个新顶点的邻居恰为 $u,v,y_i$。它的最大奇圈弦数是 3。

## 如何审查

- **固定高点数的结论**可以直接读论文第 3、7–9 节。第 8 节单独给出有限性，第 9 节再用分叉编码得到显式上界。这条证明不依赖两高点分类或三高点搜索。
- **三高点的一般情形**依赖计算。11 组部件表全都达到闭包，最大停止层 46 表示生成权重。另一个 Python 解码和搜圈程序逐一核对了拼接阶段 250,595 次判定，全部一致。两套程序共用候选表和拼接逻辑，生成规则与剪枝仍需独立审查。[搜索记录](verification/three-high/closure/results.txt) · [交叉检查](verification/three-high/closure/crosscheck.txt) · [拼接复核](verification/three-high/closure/assembly.txt)
- **原有 Lean 文件**只覆盖定理 1.1 中奇数 $n\ge5$ 的构造。三角形外圈已用枚举和 Z3 检查。后续结果没有 Lean 形式化。
- 中文笔记保留了推导过程和各自的局部编号。统一符号、定理编号和适用条件以合并论文为准。

## 复现

在仓库根目录使用 Python 3.12。闭包计算需要 C 编译器，Windows 支持 Zig 或 MinGW GCC。不要关闭 Python 断言。

~~~sh
python -m pip install -r verification/requirements.txt
python -B verification/check.py all
~~~

只复算三高点闭包时，将最后的 all 换成 closure。只检查固定高点数的局部构造时，换成 fixed 即可，这组检查只用 Python 标准库。论文可在 paper 目录用 pdfLaTeX 连续编译三次。

## 署名与范围

Pengxiang Bai 提出研究方向和验证要求并维护仓库。GPT 为 AI 系统，提出构造、推导论证、撰写文稿并编写程序。本稿尚待独立审阅，不主张首创或不受限制时的最优性。[相关工作](docs/related-work.md) · [引用信息](CITATION.cff) · [许可范围](LICENSING.md)
