# 每个子问题都有唯一的基，基的大小至多为二，局部比较还会循环吗？

**不会。** 在有限的非退化违约空间（violator space）中，如果每个基至多含两条约束，就能给所有子问题同时赋予整数值。沿任何一次局部比较，数值都不会下降。只要违反当前解的约束集合发生变化，数值就严格上升。因此，一条首尾相接的比较链上，所有子问题的违反集都相同。

**Hexagon 英文预印本**　[Acyclicity of Nondegenerate Violator Spaces in Dimension Two](https://hexagonmath.org/2701.00150v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2701.00150v1 · [阅读 PDF（8 页）](https://hexagonmath.org/pdf/2701.00150v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2701.00150v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2701.00150v1) · [引用信息](CITATION.cff)

[仓库版 PDF](manuscript/main.pdf) · [仓库版源码](manuscript/main.tex) · [原问题](https://people.inf.ethz.ch/emo/DoctThesisFiles/ruest07.pdf#page=85) · [形式化证明索引](#形式化证明索引) · [本地复现](#本地复现)

## 第三条约束怎样带来了循环

设想有一组约束 $H$，只保留其中的 $S$。求解后，把单独补回就会改变解的约束收集起来，得到违反集 $V(S)$。如果 $S$ 中没有一条约束属于 $V(T)$，就说 $S$ 在局部比较中不大于 $T$。

局部判断可能彼此矛盾。[Gärtner、Matoušek、Rüst 和 Škovroň 的三点例子](https://arxiv.org/pdf/cs/0606087v3#page=9)可以写成下面这张表。为简洁起见，用 $ab$ 表示由 $a,b$ 组成的集合。

| 保留的约束 | 唯一的基 | 补回后会改变解的约束 |
| --- | --- | --- |
| 空集 | 空集 | $a,b,c$ |
| $a$ 或 $ab$ | $a$ | $c$ |
| $b$ 或 $bc$ | $b$ | $a$ |
| $c$ 或 $ac$ | $c$ | $b$ |
| $abc$ | $abc$ | 无 |

于是 $a$ 在局部比较中不大于 $c$，$c$ 不大于 $b$，$b$ 又不大于 $a$。三者的违反集各不相同。若要沿比较方向严格递增，就会要求 $w(a)<w(c)<w(b)<w(a)$。留意最后一行，三条约束缺一不可。

**如果每个子问题仍有唯一的基，且大小都不超过二，这样的环还能出现吗？** 这就是论文回答的问题。“二维”指基的大小上限，与画图时的平面维数无关。

## 这个问题从哪里来

- 2007 年，Škovroň 在博士论文[第四章，猜想 4.1](https://dspace.cuni.cz/bitstream/handle/20.500.11956/12610/140038960.pdf?isAllowed=y&sequence=1#page=59)中追溯了 Gärtner 在 2004 年的提议。他预期二维的循环例子都具有退化性，写成猜想 4.1 时又加上了基正则性。在二维，这要求至少含两条约束的每个子问题，其每个基都恰有两个元素。
- 同年，Rüst 在博士论文[第 75 页](https://people.inf.ethz.ch/emo/DoctThesisFiles/ruest07.pdf#page=85)明确提出了省去正则性的问题。本文定理 1.1 回答了这个版本，允许单元素基和空基。
- 不能一并去掉唯一性。Škovroň 的命题 4.2 已给出有环的二维退化例子。三维即使有唯一性和正则性也可能有环。

[抽象线性规划与无环性的等价定理](https://arxiv.org/pdf/cs/0606087v3#page=7)说明了这个问题的意义。本文直接在原约束集上给出整数值。再加一条约束后，值严格增加当且仅当这条约束属于当前的违反集。

## 为什么是二

从子问题 $S$ 中逐条移除约束，保持违反集不变，直至不能再删。按包含关系极小的保留集 $b$ 称为基。唯一性保证由同一个基负责的全部子问题恰好填满一个布尔区间。

$$
[b,H\setminus V(b)]=\{S:b\subseteq S\subseteq H\setminus V(b)\}.
$$

[Matoušek 和 Škovroň](https://theoryofcomputing.org/articles/v003a008/v003a008.pdf#page=7) 在 2007 年就指出了这种对应。[Brise 和 Gärtner](https://arxiv.org/pdf/0906.4706v2#page=19)已经证明了这种区间表示。[Matoušek](https://www.research-collection.ethz.ch/server/api/core/bitstreams/5d75539f-0656-42b8-b425-63f7e849e441/content#page=9)刻画了布尔格上闭子族何时存在满足大小限制的无环划分。这里的难点在于，原问题已经指定了每个集合属于哪个区间。我们必须保留**全部原有的选择**，并证明它们能由同一个顺序给出。

先取全集 $H$ 的基。凡是含有该基的集合，都归入第一个区间。若基为 $\{x,y\}$，删掉这一区间，剩下的集合恰好分布在两个单纯形里，一个不含 $x$，另一个不含 $y$。两者交于一个公共面及其子面。论文证明，在递归拼接而成的这类空间里，总能选出下一个基，而且每次删除后仍可继续。把基按选出次序排列，对任一子问题 $S$ 从头查找，第一个包含在 $S$ 中的基正是原先指定的基。把它的序号取负，就得到了开头所说的整数值。

定理 2.1 还给出了逆向刻画。对于一个向下封闭的有限集合族，以下条件等价。

1. 限制到任意顶点子集后，只要仍有非空面，就存在一个只属于一个极大面的顶点。
2. 至少存在一种下端点大小至多为二的区间划分，且每一种这样的划分都能按上述方式排序。

在这些集合族里，排序结论还适用于任意上闭子族已有的这类划分。取补后得到推论 5.1，具有 $d+3$ 个顶点的纯 $d$ 维复形，只要给定一个以各极大面为上端点的区间划分，就能找到实现该划分的壳序，逐个保留指定的限制面。

## 形式化证明索引

下表按论文中的编号排列。原有的证明链接指向 Goldbach 首次公开这些文件的提交，补充证明指向本仓库的固定版本。每个链接都定位到对应行。

| 论文位置 | 对应的 Lean 定义和证明 |
| --- | --- |
| 定理 1.1 与式 (2) | [整数势函数](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Violators.lean#L39-L105)、[局部比较与无环性](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Violators.lean#L108-L144)、[单约束插入判据](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Consequences.lean#L65-L90) |
| 引理 2.2 | [基的定义](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Violators.lean#L34-L35)、[基的存在性与两种非退化定义](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Consequences.lean#L12-L43)、[同一基对应的布尔区间](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Consequences.lean#L46-L61) |
| 第 2 节的情景决策应用 | [情景决策的成功判据与有序性](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Consequences.lean#L93-L129) |
| 式 (3) 与 Matoušek 的比较关系 | [区间与优先级定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Priorities.lean#L106-L113)、[立方体无环性与优先级等价](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Cubes.lean#L92-L136) |
| 式 (5) 与并集封闭性 | [选择的稳定性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Priorities.lean#L67-L69)、[并集给出区间上端点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Priorities.lean#L154-L167)、[任意定义域上的区间判据](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Cubes.lean#L44-L77)、[指定划分与选择律等价](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Intervals.lean#L13-L39) |
| 定理 2.1 | [广义分类主定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority.lean#L55-L97)、[指定区间版本](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Intervals.lean#L42-L57)、[单纯形上闭子族](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Violators.lean#L12-L31) |
| 引理 3.1 | [拼接与分隔条件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Domains.lean#L13-L34)、[给定面之外的自由顶点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Domains.lean#L132-L158)、[诱导限制与拼接等价](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Domains.lean#L198-L256) |
| 引理 3.2 | [对诱导限制逐一验证的新证明](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Cubes.lean#L14-L41)、[重接引理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Domains.lean#L50-L101)、[删除至多二元的自由面](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Priorities.lean#L13-L52) |
| 引理 3.3 与充分性 | [第一个下端点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Priorities.lean#L186-L216)、[剩余区间与递归赋值](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Priorities.lean#L115-L140)、[优先级归纳](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Priorities.lean#L219-L248) |
| 引理 4.1 | [一般划分的最小优先级](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Cubes.lean#L79-L88)、[最小优先级与自由面](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Obstruction.lean#L223-L245)、[单点消去](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Obstruction.lean#L248-L259) |
| 引理 4.2 与必要性 | [指定单点区间](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Obstruction.lean#L116-L164)、[恢复二元区间](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Obstruction.lean#L180-L207)、[全域必要性](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ca63921056ed174199db937074f99d00fedc523d/lean/Conjectures/SampleCompression/RankTwoIntervalPriority/Obstruction.lean#L261-L290) |
| 推论 5.1 | [取补与首个包含该面的极大面](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Shelling.lean#L12-L85) |
| 式 (7) 的反例与维数界 | [三点构造与唯一基](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Sharp.lean#L10-L33)、[比较环与不可排序性](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Sharp.lean#L35-L54)、[三角形边界的两种划分](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Paper/Sharp.lean#L60-L66) |

情景决策的形式化从给定有限列表的成功判据出发。壳序推论在 Lean 中证明，每个面指定的极大面严格早于包含它的其他极大面。并列且互不约束的极大面可以任意排序。

[逐一定理的公理审计](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/blob/e6ac4791c09468c1cd87db1d28af13f6caaeff9b/Audit.lean#L1-L94)

## 本地复现

先安装 [Lean 工具链管理器](https://lean-lang.org/install/) 和 Git。项目使用 Lean 4.36.0，[依赖清单](lake-manifest.json)固定了 [Mathlib 版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)及其传递依赖。

```sh
git clone https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces.git
cd rank-two-violator-spaces
lake exe cache get
lake build
lake env lean Audit.lean
```

构建入口是 [Paper.lean](Paper.lean)。最后一条命令逐条列出 71 条定理的公理依赖。本版本的输出只包含 `propext`、`Classical.choice` 和 `Quot.sound`。原始模块沿用旧式导入，编译器可能提示采用新的模块系统。无需改写原文件。

论文为单文件 LaTeX 源码，使用 [Tectonic](https://tectonic-typesetting.github.io/) 可直接编译。

```sh
tectonic manuscript/main.tex
```

## 出处与许可

[Goldbach 原始提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ca63921056ed174199db937074f99d00fedc523d)对应题目 `L-sample-compression-rank-two-interval-priority`。本仓库逐字保留这四个模块，另在 [Paper](Paper) 中补充违约空间及应用的形式化证明。原题文献、相关工作及人工智能使用说明见论文。感谢 [Our Goldbach Community](https://www.goldbach.tech/) 和 Lean、Mathlib 社区。来源说明见 [NOTICE](NOTICE)。

英文预印本于 2027 年 1 月 1 日在 Hexagon 公开，采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。仓库代码采用 [Apache 2.0](LICENSE) 许可。引用形式化证明时，请注明所用的 Git 提交哈希。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/rank-two-violator-spaces/tree/a23d771b66df8b9b038020e864bdf0b4cb22290a)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
